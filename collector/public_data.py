"""Collects public positioning data and saves small dated JSON files: FINRA short interest, SEC 13D/13G
filings, SEC Form 4 insider trades and share counts. Standard library only, so the public GitHub Pages
repository can run a copy of this one file on a schedule (app/positioning.yml).

    python public_data.py --out data --symbols KO,PEP

What it relies on, and where that was checked (2026-12-22):
  FINRA  Public download files, one per settlement date, published on the 7th business day after it.
         https://www.finra.org/finra-data/browse-catalog/equity-short-interest/files
         Non-commercial use, with FINRA named as the source.
  SEC    data.sec.gov needs no key. At most 10 requests a second, and every request must name a contact.
         https://www.sec.gov/search-filings/edgar-search-assistance/accessing-edgar-data
         https://www.sec.gov/search-filings/edgar-application-programming-interfaces
         Insider history: https://www.sec.gov/data-research/sec-markets-data/insider-transactions-data-sets
The contact comes from the SEC_CONTACT environment variable and is never printed or saved. Without it no SEC
request is made, and those checks read "not checked".
"""
from __future__ import annotations

import argparse
import csv
import html
import io
import json
import os
import re
import time
import urllib.error
import urllib.request
import xml.etree.ElementTree as ET
import zipfile
from datetime import date, datetime, timedelta, timezone
from functools import lru_cache
from pathlib import Path

FINRA = "https://cdn.finra.org/equity/otcmarket/biweekly/shrt{:%Y%m%d}.csv"
SUBMISSIONS = "https://data.sec.gov/submissions/"
SHARES = "https://data.sec.gov/api/xbrl/companyconcept/CIK{:010d}/dei/EntityCommonStockSharesOutstanding.json"
TICKERS = "https://www.sec.gov/files/company_tickers.json"
ARCHIVE = "https://www.sec.gov/Archives/edgar/data/{}/{}/{}"
INSIDER_SETS = ("https://www.sec.gov/files/structureddata/data/insider-transactions-data-sets/{}q{}_form345.zip",
                "https://www.sec.gov/files/datastandardsinnovation/data/insider-transactions-data-sets/{}q{}_form345.zip")
AGENT = "research-script/1.0 (personal, non-commercial)"
# Companies that got a new SEC number: the ticker points to the new one, the history is under the old one.
FORMER_CIKS = {"XOM": [34088]}      # ExxonMobil Holdings Corp (2115436) replaced Exxon Mobil Corp in July 2026
MAX_13G = 60                        # information only, so a bank's flood of them is cut short
SEC_PAUSE = 0.25                    # seconds between SEC requests: 4 a second, well under the limit of 10
FORMS_13D = ("SC 13D", "SCHEDULE 13D")
FORMS_13G = ("SC 13G", "SCHEDULE 13G")
HISTORY_DAYS = 3 * 366 + 40         # insider trades kept: three full years, for the "routine" test
FINRA_START = date(2021, 5, 28)     # earliest file seen to include exchange-listed stocks


class DataError(RuntimeError):
    pass


# ---------------------------------------------------------------- calendar
def _nth(y: int, m: int, weekday: int, n: int) -> date:
    d = date(y, m, 1)
    return d + timedelta(days=(weekday - d.weekday()) % 7 + 7 * (n - 1))


@lru_cache(maxsize=None)
def holidays(y: int) -> frozenset[date]:
    """US market holidays plus the two bank holidays. Counting a day too many only makes a publication date
    later, so a backtest never sees a report early."""
    a, b, c = y % 19, y // 100, y % 100                             # Easter (anonymous Gregorian method)
    h = (19 * a + b - b // 4 - (b - (b + 8) // 25 + 1) // 3 + 15) % 30
    k = (32 + 2 * (b % 4) + 2 * (c // 4) - h - c % 4) % 7
    m = (a + 11 * h + 22 * k) // 451
    easter = date(y, (h + k - 7 * m + 114) // 31, (h + k - 7 * m + 114) % 31 + 1)
    last_monday = date(y, 5, 31) - timedelta(days=date(y, 5, 31).weekday())
    out = {_nth(y, 1, 0, 3), _nth(y, 2, 0, 3), easter - timedelta(days=2), last_monday, _nth(y, 9, 0, 1), _nth(y, 10, 0, 2), _nth(y, 11, 3, 4)}
    for mm, dd in ((1, 1), (7, 4), (11, 11), (12, 25)) + (((6, 19),) if y >= 2022 else ()):
        d = date(y, mm, dd)
        if d.weekday() == 6:
            d += timedelta(days=1)
        elif d.weekday() == 5 and mm != 1:                          # a Saturday January 1 isn't moved to December 31
            d -= timedelta(days=1)
        out.add(d)
    if y == 2025:
        out.add(date(2025, 1, 9))                                   # national day of mourning, markets closed
    return frozenset(out)


def is_business_day(d: date) -> bool:
    return d.weekday() < 5 and d not in holidays(d.year)


def add_business_days(d: date, n: int) -> date:
    while n > 0:
        d += timedelta(days=1)
        n -= is_business_day(d)
    return d


def settlement_dates(start: date, end: date) -> list[date]:
    """FINRA's two settlement dates a month: the 15th and the last business day, moved back off closed days."""
    out, y, m = [], start.year, start.month
    while date(y, m, 1) <= end:
        after = date(y + m // 12, m % 12 + 1, 1)
        for d in (date(y, m, 15), after - timedelta(days=1)):
            while not is_business_day(d):
                d -= timedelta(days=1)
            if start <= d <= end:
                out.append(d)
        y, m = after.year, after.month
    return out


def publication_date(settled: date) -> date:
    return add_business_days(settled, 7)


# ---------------------------------------------------------------- parsing (no network)
def _num(x) -> float | None:
    try:
        return float(x)
    except (TypeError, ValueError):
        return None


def parse_short_interest(text: str, symbols: set[str]) -> dict[str, dict]:
    """One FINRA file -> {symbol: record}. Files are pipe-delimited; newer ones quote every value.
    BRK.B is written "BRK B" or "BRKB" by some feeds, so punctuation is ignored when matching."""
    want = {re.sub(r"[^A-Z0-9]", "", s.upper()): s for s in symbols}
    out = {}
    for r in csv.DictReader(io.StringIO(text), delimiter="|"):
        s = want.get(re.sub(r"[^A-Z0-9]", "", (r.get("symbolCode") or "").upper()))
        short = _num(r.get("currentShortPositionQuantity"))
        if s is None or short is None or not r.get("settlementDate"):
            continue
        settled = date.fromisoformat(r["settlementDate"][:10])
        out[s] = {"settled": settled.isoformat(), "published": publication_date(settled).isoformat(), "short": short,
                  "prev": _num(r.get("previousShortPositionQuantity")), "adv": _num(r.get("averageDailyVolumeQuantity")),
                  "dtc": _num(r.get("daysToCoverQuantity")), "split": bool((r.get("stockSplitFlag") or "").strip()),
                  "revised": bool((r.get("revisionFlag") or "").strip())}
    return out


def _rows(columns: dict) -> list[dict]:
    keys = list(columns)
    return [dict(zip(keys, v)) for v in zip(*columns.values())]


def form_kind(form: str) -> str | None:
    """"13D", "13D/A", "13G", "13G/A" for both the older SC and the newer SCHEDULE names; None for anything else."""
    base, amended = form.strip().upper().removesuffix("/A"), form.strip().upper().endswith("/A")
    kind = "13D" if base in FORMS_13D else "13G" if base in FORMS_13G else None
    return kind and kind + ("/A" if amended else "")


def parse_ownership_filings(columns: dict, cik: int) -> list[dict]:
    """The filing list inside a submissions file -> 13D and 13G filings."""
    out = []
    for r in _rows(columns):
        kind = form_kind(r["form"])
        if kind:
            acc = r["accessionNumber"]
            out.append({"kind": kind, "filed": r["filingDate"], "id": acc,
                        "url": ARCHIVE.format(cik, acc.replace("-", ""), f"{acc}-index.htm")})
    return out


def subject_cik(header: str) -> int:
    """The company a 13D/13G is ABOUT, from the filing's header. A company's filing list also holds the ones it filed
    about others (banks file thousands), so the list alone would block the wrong stock."""
    text = html.unescape(header)
    m = (re.search(r"<SUBJECT-COMPANY>.*?<CIK>\s*(\d+)", text, re.S | re.I)
         or re.search(r"SUBJECT COMPANY:.*?CENTRAL INDEX KEY:\s*(\d+)", text, re.S | re.I))
    if not m:
        raise DataError("A 13D/13G header names no subject company")      # unknown: never guess
    return int(m[1])


def parse_share_counts(body: dict) -> list[dict]:
    """Shares outstanding with the date each count was filed. Later filings that repeat an old count are dropped."""
    seen, out = set(), []
    for r in sorted((r for u in body.get("units", {}).values() for r in u), key=lambda r: (r["filed"], r["end"])):
        if r["end"] not in seen and r["val"] > 0:
            seen.add(r["end"])
            out.append({"asof": r["end"], "filed": r["filed"], "shares": float(r["val"])})
    return out


def parse_form4(xml: str, filed: str, symbol: str, ciks: list[int]) -> list[dict]:
    """Open-market purchases (code P) and sales (S) from one Form 4. Grants, exercises and tax withholding have
    other codes and are left out. Joint filers count once, under the first owner. A form about another company's
    stock (filed by this one as an owner) gives nothing."""
    root = ET.fromstring(xml)
    if int((root.findtext("issuer/issuerCik") or "0").strip() or 0) not in ciks:
        return []
    owners = sorted(x.text.strip().lstrip("0") for x in root.iter("rptOwnerCik") if x.text)
    out = []
    for t in root.iter("nonDerivativeTransaction"):
        code = (t.findtext("transactionCoding/transactionCode") or "").strip()
        side = (t.findtext("transactionAmounts/transactionAcquiredDisposedCode/value") or "").strip()
        when = (t.findtext("transactionDate/value") or "")[:10]
        if (code, side) in (("P", "A"), ("S", "D")) and when and owners:
            out.append({"symbol": symbol, "owner": owners[0], "traded": when, "filed": filed, "code": code,
                        "shares": _num(t.findtext("transactionAmounts/transactionShares/value")) or 0.0,
                        "price": _num(t.findtext("transactionAmounts/transactionPricePerShare/value"))})
    return out


def _sec_date(s: str) -> str:
    return datetime.strptime(s.strip().title(), "%d-%b-%Y").date().isoformat()


def parse_insider_set(blob: bytes, symbols: dict[int, str]) -> list[dict]:
    """A quarterly SEC insider data set -> the same rows as parse_form4, for the issuers in {cik: symbol}."""
    z = zipfile.ZipFile(io.BytesIO(blob))

    def table(name: str):
        member = next(n for n in z.namelist() if n.upper().endswith(name + ".TSV"))
        return csv.DictReader(io.TextIOWrapper(z.open(member), "utf-8", errors="replace"), delimiter="\t")

    subs = {r["ACCESSION_NUMBER"]: (symbols[int(r["ISSUERCIK"])], _sec_date(r["FILING_DATE"])) for r in table("SUBMISSION")
            if r["ISSUERCIK"].strip().isdigit() and int(r["ISSUERCIK"]) in symbols and r["DOCUMENT_TYPE"].strip() in ("4", "4/A")}
    owners: dict[str, str] = {}
    for r in table("REPORTINGOWNER"):
        a, o = r["ACCESSION_NUMBER"], r["RPTOWNERCIK"].strip().lstrip("0")
        if a in subs:
            owners[a] = min(owners.get(a, o), o)
    out = []
    for r in table("NONDERIV_TRANS"):
        a = r["ACCESSION_NUMBER"]
        if a in owners and (r["TRANS_CODE"].strip(), r["TRANS_ACQUIRED_DISP_CD"].strip()) in (("P", "A"), ("S", "D")) and r["TRANS_DATE"]:
            out.append({"symbol": subs[a][0], "owner": owners[a], "traded": _sec_date(r["TRANS_DATE"]), "filed": subs[a][1],
                        "code": r["TRANS_CODE"].strip(), "shares": _num(r["TRANS_SHARES"]) or 0.0, "price": _num(r["TRANS_PRICEPERSHARE"])})
    return out


def tidy_insider(rows: list[dict]) -> list[dict]:
    """Oldest first. An amendment that repeats a trade counts once, from the date it was first filed."""
    seen, out = set(), []
    for r in sorted(rows, key=lambda r: (r["filed"], r["traded"], r["owner"], r["code"], r["shares"])):
        k = (r["symbol"], r["owner"], r["traded"], r["code"], r["shares"], r["price"])
        if k not in seen:
            seen.add(k)
            out.append(r)
    return out


# ---------------------------------------------------------------- network
def _fetch(url: str, agent: str, tries: int = 3) -> bytes | None:
    """None = no such file. Never puts the user agent (it holds the contact) in an error message."""
    for i in range(tries):
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": agent}), timeout=60) as r:
                return r.read()
        except urllib.error.HTTPError as e:
            if e.code == 404 or (e.code == 403 and "finra" in url):  # FINRA's file host answers 403 for a missing file
                return None
            if e.code not in (429, 500, 502, 503, 504) or i == tries - 1:
                raise DataError(f"HTTP {e.code} from {url.split('/')[2]}") from None
        except (urllib.error.URLError, TimeoutError, ConnectionError):
            if i == tries - 1:
                raise DataError(f"Couldn't reach {url.split('/')[2]}") from None
        time.sleep(5 * (i + 1))
    return None


def short_interest_file(settled: date) -> str | None:
    blob = _fetch(FINRA.format(settled), AGENT)
    return None if blob is None else blob.decode("utf-8", errors="replace")


def short_interest(symbols: set[str], start: date, end: date, pause: float = 1.0, log=print) -> dict[str, list[dict]]:
    out: dict[str, list[dict]] = {s: [] for s in symbols}
    for d in settlement_dates(max(start, FINRA_START), end):
        if publication_date(d) > end:
            continue
        text = short_interest_file(d)
        if text is None:
            log(f"FINRA: no file for {d}")
            continue
        for s, r in parse_short_interest(text, symbols).items():
            out[s].append(r)
        time.sleep(pause)
    return out


class Sec:
    """Read-only SEC access that keeps to the SEC's rules: a named contact and a slow, steady rate."""

    def __init__(self, contact: str, sleep=time.sleep):
        if not re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", contact.strip()):
            raise DataError("SEC_CONTACT must be an email address")
        self._agent, self._sleep = f"research script {contact.strip()}", sleep

    def get(self, url: str) -> bytes | None:
        self._sleep(SEC_PAUSE)
        return _fetch(url, self._agent)

    def json(self, url: str) -> dict | None:
        blob = self.get(url)
        return None if blob is None else json.loads(blob)

    def ciks(self, symbols: set[str]) -> dict[str, list[int]]:
        """Each symbol's SEC company numbers, the current one first."""
        table = {r["ticker"].upper().replace("-", "."): int(r["cik_str"]) for r in (self.json(TICKERS) or {}).values()}
        return {s: [table[s]] + [c for c in FORMER_CIKS.get(s, []) if c != table[s]] for s in symbols if s in table}

    def filing_lists(self, ciks: list[int], since: date) -> tuple[list[tuple[int, dict]], str]:
        """[(company number, filing list)] reaching back to `since`, and the date of the oldest filing the SEC has.
        A company whose record starts too late (a new number, a new listing) must read "not checked", not "nothing found"."""
        out, first = [], "9999"
        for cik in ciks:
            lists, start = self._filing_lists(cik, since)
            out += [(cik, x) for x in lists]
            first = min(first, start)
        return out, first

    def _filing_lists(self, cik: int, since: date) -> tuple[list[dict], str]:
        body = self.json(f"{SUBMISSIONS}CIK{cik:010d}.json")
        if body is None:
            raise DataError(f"No SEC filing list for CIK {cik}")
        out = [body["filings"]["recent"]]
        first = min(out[0]["filingDate"] + [f["filingFrom"] for f in body["filings"].get("files", [])], default="9999")
        for f in body["filings"].get("files", []):
            if f.get("filingTo", "9999") >= since.isoformat():
                older = self.json(SUBMISSIONS + f["name"])
                if older is None:
                    raise DataError("An older SEC filing list is missing")
                out.append(older)
        return out, first

    def about(self, ciks: list[int], filings: list[dict]) -> list[dict]:
        """Only the filings whose subject is this company."""
        out = []
        for f in filings:
            folder = f["url"].removesuffix("-index.htm")        # under the company number it was listed for
            try:
                blob = self.get(folder + "-index-headers.html")
            except DataError:                                   # a few of these pages always time out on the SEC's side
                blob = None
            blob = blob or self.get(folder + ".txt")            # the full filing starts with the same header
            if blob is None:
                raise DataError("A 13D/13G header is missing")
            if subject_cik(blob.decode("utf-8", errors="replace")) in ciks:
                out.append(f)
        return out

    def share_counts(self, ciks: list[int]) -> list[dict]:
        return sorted((x for c in ciks for x in parse_share_counts(self.json(SHARES.format(c)) or {})), key=lambda x: (x["filed"], x["asof"]))

    def insider_set(self, year: int, quarter: int, ciks: dict[str, list[int]]) -> list[dict] | None:
        symbols = {c: s for s, cs in ciks.items() for c in cs}
        for url in INSIDER_SETS:
            blob = self.get(url.format(year, quarter))
            if blob:
                return parse_insider_set(blob, symbols)
        return None

    def form4s(self, ciks: list[int], symbol: str, lists: list[tuple[int, dict]], after: date) -> list[dict]:
        """Form 4s filed after `after`, read one by one (used for the days the quarterly sets don't cover yet)."""
        out, done = [], set()
        for cik, columns in lists:
            for r in _rows(columns):
                if r["form"] in ("4", "4/A") and r["filingDate"] > after.isoformat() and r["accessionNumber"] not in done:
                    done.add(r["accessionNumber"])
                    doc = r["primaryDocument"].split("/")[-1]       # drop the xslF345X.. folder: that is the display version
                    blob = self.get(ARCHIVE.format(cik, r["accessionNumber"].replace("-", ""), doc)) if doc.endswith(".xml") else None
                    if blob:
                        out += parse_form4(blob.decode("utf-8", errors="replace"), r["filingDate"], symbol, ciks)
        return out


# ---------------------------------------------------------------- the scheduled job
def quarters(start: date, end: date) -> list[tuple[int, int, date]]:
    """Finished quarters covering start..end as (year, quarter, last day)."""
    out, y, q = [], start.year, (start.month + 2) // 3
    while True:
        last = date(y + (q == 4), q % 4 * 3 + 1, 1) - timedelta(days=1)
        if last >= end:
            return out
        out.append((y, q, last))
        y, q = y + (q == 4), q % 4 + 1


def collect(symbols: list[str], today: date, saved: dict, contact: str = "", log=print) -> dict:
    """One run. `saved` is the last result: anything that can't be refreshed keeps its old value AND its old
    "checked" date, so the page can see that it is out of date."""
    want, book = set(symbols), {s: dict(saved.get("stocks", {}).get(s, {})) for s in symbols}
    try:
        recent = short_interest(want, today - timedelta(days=75), today, log=log)
        for s in symbols:
            if recent[s]:
                book[s]["short_interest"] = recent[s][-3:]
                book[s]["short_interest_checked"] = today.isoformat()
    except DataError as e:
        log(f"Short interest not refreshed: {e}")
    if not contact:
        log("SEC_CONTACT isn't set, so no SEC data was requested")
    else:
        try:
            _collect_sec(Sec(contact), symbols, today, book, saved.get("insider_through"), log)
            saved = {**saved, "insider_through": today.isoformat()}
        except (DataError, KeyError, ValueError, ET.ParseError, zipfile.BadZipFile) as e:
            log(f"SEC data not refreshed: {type(e).__name__}: {e}")
    out = {"version": 1, "date": today.isoformat(), "made": datetime.now(timezone.utc).isoformat(timespec="minutes"),
           "sources": {"short_interest": "FINRA (non-commercial use only)", "filings": "SEC EDGAR", "insider": "SEC EDGAR"},
           "stocks": book}
    if saved.get("insider_through"):
        out["insider_through"] = saved["insider_through"]
    return out


def _collect_sec(sec: Sec, symbols: list[str], today: date, book: dict, through: str | None, log) -> None:
    ciks = sec.ciks(set(symbols))
    keep = (today - timedelta(days=HISTORY_DAYS)).isoformat()
    rows = {s: [r for r in book[s].get("insider", [])] for s in symbols}
    fresh = [s for s in ciks if "insider" not in book[s]]           # new to the list: needs its history first
    after = {s: date.fromisoformat(through) - timedelta(days=5) if through and s not in fresh else None for s in ciks}
    if fresh:
        covered = None
        for y, q, last in quarters(date.fromisoformat(keep), today):
            got = sec.insider_set(y, q, {s: ciks[s] for s in fresh})
            if got is None:
                log(f"SEC: no insider data set for {y} Q{q} yet")
                break                                               # later days are read form by form instead
            covered = last
            for r in got:
                rows[r["symbol"]].append(r)
        for s in fresh:
            after[s] = covered or date.fromisoformat(keep)
    updates = {}
    for s in symbols:
        if s not in ciks:
            log(f"SEC: no company number for {s}")
            continue
        # 13Ds and 13Gs of the last 90 days: keep the known ones, look at what is new since the last run
        first = (today - timedelta(days=90)).isoformat()
        seen = book[s].get("filings_checked")
        since = max(first, (date.fromisoformat(seen) - timedelta(days=5)).isoformat()) if seen else first
        old = [f for f in book[s].get("filings", []) if f["filed"] >= first]
        lists, start = sec.filing_lists(ciks[s], min(after[s], date.fromisoformat(since)))
        new = {f["id"]: f for c, x in lists for f in parse_ownership_filings(x, c) if f["filed"] >= since}
        new = [f for i, f in new.items() if i not in {o["id"] for o in old}]
        passive = sorted((f for f in new if f["kind"].startswith("13G")), key=lambda f: f["filed"])
        if len(passive) > MAX_13G:
            log(f"SEC: {s} lists {len(passive)} new 13Gs (mostly about other companies); only the latest {MAX_13G} were looked at")
        new = [f for f in new if f["kind"].startswith("13D")] + passive[-MAX_13G:]     # every 13D is looked at
        filings = sorted(old + sec.about(ciks[s], new), key=lambda f: f["filed"])
        recent = tidy_insider([{**r, "symbol": s} for r in rows[s]] + sec.form4s(ciks[s], s, lists, after[s]))
        major = [f for f in filings if f["kind"].startswith("13D")]
        shown = sorted(major + [f for f in filings if f not in major][-8:], key=lambda f: f["filed"])       # never drop a 13D
        updates[s] = {"shares": sec.share_counts(ciks[s])[-2:]}
        if start <= first:
            updates[s] |= {"filings": shown, "filings_checked": today.isoformat()}
        if start > keep:
            log(f"SEC: {s}'s record only starts {start}, too late for the insider check (a new company number? see FORMER_CIKS)")
            continue
        updates[s] |= {"insider": [{k: v for k, v in r.items() if k != "symbol"} for r in recent if r["traded"] >= keep],
                      "insider_checked": today.isoformat()}
    for s, u in updates.items():                                    # all or nothing: a half-finished run never looks complete
        book[s].update(u)


def save(result: dict, folder: Path) -> bool:
    """latest.json, plus a dated copy when the data itself changed (returned as True), not just the time it was checked."""
    folder.mkdir(parents=True, exist_ok=True)
    latest = folder / "latest.json"
    old = json.loads(latest.read_text(encoding="utf-8")) if latest.exists() else {}
    data = lambda r: {s: {k: v for k, v in rec.items() if not k.endswith("_checked")} for s, rec in r.get("stocks", {}).items()}
    changed = data(old) != data(result)
    text = json.dumps(result, separators=(",", ":"))
    latest.write_text(text, encoding="utf-8")
    if changed:
        (folder / f"{result['date']}.json").write_text(text, encoding="utf-8")
    return changed


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--out", default="data")
    ap.add_argument("--symbols", required=True)
    a = ap.parse_args()
    folder = Path(a.out)
    latest = folder / "latest.json"
    saved = json.loads(latest.read_text(encoding="utf-8")) if latest.exists() else {}
    today = (datetime.now(timezone.utc) - timedelta(hours=5)).date()    # New York date (an hour early in summer is harmless)
    symbols = [s.strip().upper() for s in a.symbols.split(",") if s.strip()]
    result = collect(symbols, today, saved, os.environ.get("SEC_CONTACT", "").strip())
    print("Saved" if save(result, folder) else "Saved (no new data)", f"{len(symbols)} stocks for {today}")


if __name__ == "__main__":
    main()
