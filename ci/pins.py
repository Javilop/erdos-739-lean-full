"""Fail unless every direct dependency in lake-manifest.json is at the commit pinned here."""
import json
import sys

PINS = {
    "mathlib": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842",
    "galvin": "e1705c529a4cf256f3156c6047acd2491be9e329",
    "FormalPapers": "73c76b4ba5589d4214cc55baeacc7d3984d29c86",
    "ZFCForcingLean": "4839a99fe7b0afa2ac5d9332e8f09bc7f34e6d0b",
    "YesMetaZFC": "fdf328e5e071457225cbe981b98f7091b7e341b5",
    "ForcingToolkitBV": "13c45a938639d88f9765f73043303199e23bb82e",
}

with open("lake-manifest.json", encoding="utf-8") as f:
    manifest = json.load(f)
revs = {p["name"]: p.get("rev") for p in manifest["packages"]}
bad = [(n, revs.get(n), r) for n, r in PINS.items() if revs.get(n) != r]
for p in manifest["packages"]:
    print(f'{p["name"]:24} {p.get("rev")} inherited={p.get("inherited")}')
if bad:
    print("pin mismatch:", bad)
    sys.exit(1)
print("all direct dependencies at their pinned commits")
