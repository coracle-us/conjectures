"""Check the archived Lean replay and computational certificates, using Python 3.10+.

This program reads the replay logs. To rebuild the proof, use lean/check.py.
"""
import subprocess
import sys
from hashlib import sha256
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent / "lean"


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def inventory(log):
    text = (ROOT / log).read_text(encoding="utf-8")
    sources = [*ROOT.glob("*.lean"), *(ROOT / "Pencils").rglob("*.lean")]
    inputs = sources + [ROOT / x for x in ("check.py", "lean-toolchain", "lake-manifest.json", "lakefile.toml")]
    expected = sorted((sha256(x.read_bytes()).hexdigest(), x.relative_to(ROOT).as_posix()) for x in inputs)
    actual = sorted(re.findall(r"^SHA256 ([0-9a-f]{64}) (.+)$", text, re.M))
    check(expected == actual, f"Source digest mismatch in {log}")
    modules = sorted(".".join(x.relative_to(ROOT).with_suffix("").parts) for x in sources)
    check(len(modules) == 91, "Module count")
    check(sorted(re.findall(r"^replaying ([\w.]+)$", text, re.M)) == modules, f"Missing replay in {log}")
    rows = sorted(re.findall(r"^MODULE ([\w.]+) CONSTANTS (\d+) THEOREMS (\d+) FULL (\d+)$", text, re.M))
    check([x[0] for x in rows] == modules, f"Missing module audit in {log}")
    check([sum(int(x[i]) for x in rows) for i in (1, 2)] == [931, 760], "Declaration count")
    for token in ("Lean (version 4.33.1,", "lake build EXIT 0", "AXIOM UNION OK",
                  "Exact union [propext, Classical.choice, Quot.sound].",
                  "KERNEL REPLAY 91 modules", "leanchecker EXIT 0"):
        check(token in text, f"{token} absent from {log}")
    deps = sorted(line for line in text.splitlines() if line.startswith("DEPENDENCY "))
    check(len(deps) == 9, "Dependency list")
    return actual, rows, deps



if __name__ == "__main__":
    check(inventory("AUDIT.log") == inventory("CLEAN.log") == inventory("REPLAY.log"),
          "Different runs")
    print("Matched 95 input digests and three 91-module replay inventories.", flush=True)
    for name, args, suffix in [
        ("pencils", [], ""),
        ("pencils", ["3", "2", "1", "--moments"], "_pair"),
        ("pencils", ["5", "1", "1", "--moments"], "_triple"),
        ("strictdual", [], ""),
        ("strictdual", ["3", "2", "--full"], "_pair"),
        ("strictdual", ["3", "1", "1", "--full"], "_triple"),
    ]:
        ref = ROOT.parent / "certs" / f"{name}{suffix}.json"
        script = ROOT.parent / "verify" / f"{name}.py"
        actual = subprocess.check_output([sys.executable, "-E", "-B", "-W", "error",
                                          str(script), *args], cwd=script.parent)
        check(actual == ref.read_bytes(), f"Mismatch in {ref.name}")
        print(f"Matched {ref.name} byte for byte.", flush=True)
