"""Hedge fund holdings from public SEC Form 13F filings, saved as one small file. Read only: SEC and OpenFIGI, no keys.

A 13F lists a manager's long US stock positions on the last day of a quarter and is due 45 days later. It has no short
positions, no cash, no foreign listings, and nothing about what was bought and sold in between.

Runs in the page's public repository (next to public_data.py) with the SEC_CONTACT secret.
"""
from __future__ import annotations

import argparse
import json
import os
import time
import urllib.error
import urllib.request
import xml.etree.ElementTree as ET
from datetime import date, datetime, timedelta, timezone
from pathlib import Path

try:
    from .public_data import DataError, Sec
except ImportError:                                  # copied next to public_data.py in the public repository
    from public_data import DataError, Sec

FIGI = "https://api.openfigi.com/v3/mapping"
INDEX = "https://www.sec.gov/Archives/edgar/data/{}/{}/index.json"
FILE = "https://www.sec.gov/Archives/edgar/data/{}/{}/{}"
QUARTERS = 13            # three years of changes
TOP = 25                 # largest positions kept per filing
STALE_DAYS = 140         # a quarter plus 45 days, with slack: nothing newer than this means the manager stopped filing here

# (SEC number, name, a word its registered name must contain, style). "quant" funds trade in days: a quarterly list says little about them.
FUNDS = [
    (1067983, "Berkshire Hathaway", "BERKSHIRE", "picker"), (1336528, "Pershing Square", "PERSHING", "picker"),
    (1040273, "Third Point", "THIRD POINT", "picker"), (1656456, "Appaloosa", "APPALOOSA", "picker"),
    (1061768, "Baupost", "BAUPOST", "picker"), (1167483, "Tiger Global", "TIGER GLOBAL", "picker"),
    (1135730, "Coatue", "COATUE", "picker"), (1103804, "Viking Global", "VIKING", "picker"),
    (1061165, "Lone Pine", "LONE PINE", "picker"), (1536411, "Duquesne", "DUQUESNE", "picker"),
    (1029160, "Soros", "SOROS", "picker"), (1791786, "Elliott", "ELLIOTT", "picker"),
    (1350694, "Bridgewater", "BRIDGEWATER", "macro"),
    (1037389, "Renaissance", "RENAISSANCE", "quant"), (1179392, "Two Sigma", "TWO SIGMA", "quant"),
    (1009207, "D. E. Shaw", "SHAW", "quant"), (1423053, "Citadel", "CITADEL", "quant"),
    (1273087, "Millennium", "MILLENNIUM", "quant"), (1603466, "Point72", "POINT72", "quant"),
    (1167557, "AQR", "AQR", "quant"),
]


def parse_table(xml: str | bytes) -> dict:
    """{positions, value, holdings: {cusip: {name, value, shares}}} from an information table. Options are counted apart."""
    root, hold, options = ET.fromstring(xml), {}, 0
    tag = lambda e: e.tag.rsplit("}", 1)[-1]
    for row in root.iter():
        if tag(row) != "infoTable":
            continue
        f = {tag(e): (e.text or "").strip() for e in row.iter()}
        if f.get("putCall"):
            options += 1
            continue
        if f.get("sshPrnamtType", "SH").upper() != "SH":
            continue
        cusip = f["cusip"].upper().zfill(9)
        h = hold.setdefault(cusip, {"name": f.get("nameOfIssuer", ""), "value": 0.0, "shares": 0.0})
        h["value"] += float(f["value"].replace(",", "") or 0)
        h["shares"] += float(f["sshPrnamt"].replace(",", "") or 0)
    return {"holdings": hold, "options": options}


def pick_filings(columns: dict, quarters: int = QUARTERS) -> list[dict]:
    """The first full holdings report for each quarter, newest first: what a reader could have copied on the day."""
    out: dict[str, dict] = {}
    for form, acc, filed, period in zip(columns["form"], columns["accessionNumber"], columns["filingDate"], columns["reportDate"]):
        if form == "13F-HR" and period and (period not in out or filed < out[period]["filed"]):
            out[period] = {"period": period, "filed": filed, "acc": acc}
    return [out[p] for p in sorted(out, reverse=True)[:quarters]]


def summarize(f: dict, table: dict) -> dict:
    rows = sorted(table["holdings"].items(), key=lambda kv: -kv[1]["value"])
    total = sum(h["value"] for _, h in rows)
    return in_dollars({**f, "total": round(total), "count": len(rows), "options": table["options"],
            "top": [{"c": c, "n": h["name"][:40], "w": round(h["value"] / total, 5), "sh": round(h["shares"])} for c, h in rows[:TOP]] if total else []})


def in_dollars(f: dict) -> dict:
    """Some managers still report in thousands: then the typical holding seems to cost cents a share."""
    price = sorted(h["w"] * f["total"] / h["sh"] for h in f["top"] if h["sh"])
    return {**f, "total": f["total"] * 1000} if price and price[len(price) // 2] < 1.5 else f


def holdings_file(items: list[dict]) -> str | None:
    """Which file of a filing holds the table: the largest XML that isn't the cover page."""
    xml = [i for i in items if i["name"].lower().endswith(".xml") and i["name"].lower() != "primary_doc.xml"]
    return max(xml, key=lambda i: int(i.get("size") or 0))["name"] if xml else None


def choose_ticker(rows: list[dict]) -> str | None:
    """The US composite listing's ticker, written the way the price feed writes it."""
    us = [r for r in rows if r.get("exchCode") == "US" and r.get("ticker")]
    return us[0]["ticker"].replace("/", ".") if us else None


def tickers(cusips: list[str], saved: dict[str, str | None], post, sleep=time.sleep, log=print) -> dict[str, str | None]:
    """Ticker per CUSIP from OpenFIGI, ten at a time and under its 25 requests a minute. None = looked up, no US listing."""
    out, todo = dict(saved), [c for c in cusips if not saved.get(c)]
    for i in range(0, len(todo), 10):
        part = todo[i: i + 10]
        try:
            answer = post([{"idType": "ID_CINS" if c[0].isalpha() else "ID_CUSIP", "idValue": c, "exchCode": "US"} for c in part])
        except DataError as e:
            log(f"Ticker lookup stopped: {e}")
            break
        for c, a in zip(part, answer):
            if "error" not in a:
                out[c] = choose_ticker(a.get("data", []))
        sleep(2.6)
    return out


def post_figi(jobs: list[dict]) -> list[dict]:
    req = urllib.request.Request(FIGI, json.dumps(jobs).encode(), {"Content-Type": "application/json"})
    for wait in (0, 20, 65):
        time.sleep(wait)
        try:
            with urllib.request.urlopen(req, timeout=60) as r:
                return json.loads(r.read())
        except urllib.error.HTTPError as e:
            if e.code not in (429, 500, 503):
                raise DataError(f"OpenFIGI HTTP {e.code}") from None
        except (urllib.error.URLError, TimeoutError, ValueError):
            pass
    raise DataError("OpenFIGI didn't answer")


def collect(sec, saved: dict, post, now: str, log=print, sleep=time.sleep) -> dict:
    """Update the saved file: only filings it doesn't have yet are downloaded."""
    funds = dict(saved.get("funds", {}))
    for cik, name, word, style in FUNDS:
        old = funds.get(str(cik), {"filings": []})
        rec = {"name": name, "style": style, "filings": old["filings"], "checked": old.get("checked"), "problem": None}
        try:
            body = sec.json(f"https://data.sec.gov/submissions/CIK{cik:010d}.json")
            if body is None or word not in body["name"].upper():
                raise DataError(f"SEC number {cik} belongs to {body and body['name']!r}, not {name}")
            have = {f["acc"]: in_dollars(f) for f in old["filings"]}
            lists = [body["filings"]["recent"]]
            picked = pick_filings(lists[0])
            for more in body["filings"].get("files", []):       # busy filers: the quarter list continues in older files
                if len(picked) >= QUARTERS:
                    break
                lists.append(sec.json("https://data.sec.gov/submissions/" + more["name"]) or {k: [] for k in ("form", "accessionNumber", "filingDate", "reportDate")})
                picked = pick_filings({k: sum((x[k] for x in lists), []) for k in ("form", "accessionNumber", "filingDate", "reportDate")})
            out = []
            for f in picked:
                if f["acc"] not in have:
                    folder = f["acc"].replace("-", "")
                    file = holdings_file((sec.json(INDEX.format(cik, folder)) or {"directory": {"item": []}})["directory"]["item"])
                    blob = sec.get(FILE.format(cik, folder, file)) if file else None
                    if blob is None:
                        raise DataError(f"{name}: no holdings table in {f['acc']}")
                    have[f["acc"]] = summarize(f, parse_table(blob))
                out.append(have[f["acc"]])
            rec.update(filings=out, checked=now)
            if not out or (date.fromisoformat(now) - date.fromisoformat(out[0]["period"])).days > STALE_DAYS:
                rec["problem"] = f"No filing under this SEC number since {out[0]['filed'] if out else 'ever'}"
        except (DataError, KeyError, ValueError, ET.ParseError) as e:
            rec["problem"] = str(e)[:160]
            log(f"{name}: {e}")
        funds[str(cik)] = rec
        log(f"{name}: {len(rec['filings'])} quarters")
    cusips = sorted({h["c"] for f in funds.values() for q in f["filings"] for h in q["top"]})
    return {"v": 1, "at": now, "source": "SEC Form 13F filings; tickers from OpenFIGI", "funds": funds,
            "tickers": {c: t for c, t in tickers(cusips, saved.get("tickers", {}), post, sleep, log).items() if c in set(cusips)}}


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--out", default="data")
    path = Path(ap.parse_args().out) / "funds.json"
    saved = json.loads(path.read_text(encoding="utf-8")) if path.exists() else {}
    contact = os.environ.get("SEC_CONTACT", "").strip()
    if not contact:
        print("SEC_CONTACT isn't set: hedge fund filings not checked")
        return
    now = (datetime.now(timezone.utc) - timedelta(hours=5)).date().isoformat()
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(collect(Sec(contact), saved, post_figi, now), separators=(",", ":")), encoding="utf-8")


if __name__ == "__main__":
    main()
