"""Regenerate the two finite checks and inspect archived Lean evidence offline."""
import hashlib
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def verify_layer(name, namespace, count):
    root = ROOT / "lean" / name
    src = [root / (namespace + ".lean"), *sorted((root / namespace).rglob("*.lean"))]
    modules = {".".join(p.relative_to(root).with_suffix("").parts) for p in src}
    require(len(modules) == count, (name, "module count"))
    inputs = [*src, *(root / f for f in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "check.py"))]
    actual = {p.relative_to(root).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs}
    for file in ("CLEAN.log", "AUDIT.log"):
        text = (root / file).read_text(encoding="utf-8")
        recorded = re.findall(r"^SHA256 ([a-f0-9]{64}) (.+)$", text, re.M)
        require(len(recorded) == len(actual) and {p: h for h,p in recorded} == actual, (name, file, "hashes"))
        rows = re.findall(r"^MODULE (\S+) CONSTANTS \d+ THEOREMS \d+ FULL \d+$", text, re.M)
        require(sorted(rows) == sorted(modules), (name, file, "axiom coverage"))
        for line in ("AXIOM UNION OK", "Exact union [propext, Classical.choice, Quot.sound].", "lake build EXIT 0"):
            require(line in text, (name, file, line))
        if file == "CLEAN.log":
            require(text.rstrip().endswith("FRESH SOURCE CHECK EXIT 0"), (name, "clean build"))
        else:
            require(text.rstrip().endswith("leanchecker EXIT 0"), (name, "kernel exit"))
            replay = re.findall(r"^replaying (\S+)$", text, re.M)
            require(sorted(replay) == sorted(modules), (name, "kernel coverage"))
    print(f"{namespace} matched {len(actual)} hashes and archived replay for {count} modules")


if __name__ == "__main__":
    for program, cert in (("multiplier.py", "multiplier.json"), ("independent.py", "independent.log")):
        result = subprocess.check_output([sys.executable, "-IB", str(ROOT / "verify" / program)])
        require(result == (ROOT / "certs" / cert).read_bytes(), (program, "certificate mismatch"))
        print(program, "reproduced", cert)
    verify_layer("wb_rect_kernel", "Rect", 10)
    verify_layer("wb_rect_kernel/schmidt", "Schmidt", 20)
    verify_layer("wb_multiplier_kernel", "Multiplier", 22)
