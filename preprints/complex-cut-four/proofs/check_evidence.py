"""Check the archived Lean replay inventories, using Python 3.10+.

This program reads the replay logs. To rebuild the proof, use lean/check.py.
"""
import json
from hashlib import sha256
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent / "lean"


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def inventory(log):
    text = (ROOT / log).read_text(encoding="utf-8")
    sources = [*ROOT.glob("*.lean"), *(ROOT / "CutFour").rglob("*.lean")]
    inputs = sources + [ROOT / x for x in ("check.py", "lean-toolchain", "lake-manifest.json", "lakefile.toml")]
    expected = sorted((sha256(x.read_bytes()).hexdigest(), x.relative_to(ROOT).as_posix()) for x in inputs)
    actual = sorted(re.findall(r"^SHA256 ([0-9a-f]{64}) (.+)$", text, re.M))
    check(expected == actual, f"Source digest mismatch in {log}")
    modules = sorted(".".join(x.relative_to(ROOT).with_suffix("").parts) for x in sources)
    check(len(modules) == 154, "Module count")
    check(sorted(re.findall(r"^replaying ([\w.]+)$", text, re.M)) == modules, f"Missing replay in {log}")
    rows = sorted(re.findall(r"^MODULE ([\w.]+) CONSTANTS (\d+) THEOREMS (\d+) FULL (\d+)$", text, re.M))
    check([x[0] for x in rows] == modules, f"Missing module audit in {log}")
    check([sum(int(x[i]) for x in rows) for i in (1, 2, 3)] == [1477, 1185, 1034], "Declaration count")
    for token in ("Lean (version 4.33.1,", "lake build EXIT 0", "AXIOM UNION OK",
                  "Exact union [propext, Classical.choice, Quot.sound].",
                  "KERNEL REPLAY 154 modules", "leanchecker EXIT 0"):
        check(token in text, f"{token} absent from {log}")
    deps = sorted(line for line in text.splitlines() if line.startswith("DEPENDENCY "))
    check(len(deps) == 9, "Dependency list")
    pins = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    check(sorted((x["name"], x["rev"]) for x in pins) ==
          sorted(tuple(line.split()[1:3]) for line in deps), "Dependency revision")
    check("819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in text, "Lean revision")
    check("0df444a360eaa60ab8c11dca51a86af692955474" in text, "Mathlib revision")
    if log != "AUDIT.log":
        check("FRESH SOURCE CHECK EXIT 0" in text, "Fresh-source run")
    reports = sorted(re.findall(r"^'([^']+)' depends on axioms: (.+)$", text, re.M))
    check(len(reports) == 92, "Headline reports")
    names = {name for name, _ in reports}
    required = {
        "CutFour.conjecture_one", "CutFour.lift_iff", "CutFour.minimum_sos",
        "CutFour.nonnegative_iff_sos", "CutTorus.four_iff", "CutTorus.membership",
        "CutTorus.rank_three_test", "CutTorus.length_three_iff",
        "CutTorus.length_three_connected", "CutExample.no_phase_in_range",
        "CutExample.rank_four_extreme", "CutExample.different_lifts",
        "CutFlat.counterexample", "CutFlat.no_rank_preserving",
    }
    check(required <= names, "Missing headline theorem")
    return actual, rows, deps, reports



if __name__ == "__main__":
    check(inventory("AUDIT.log") == inventory("CLEAN.log") == inventory("REPLAY.log"),
          "Different runs")
    print("Matched 158 input digests and three 154-module replay inventories.", flush=True)
