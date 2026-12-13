"""Recompute both finite checks and verify the archived Lean evidence."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def reproduce(source, expected):
    result = subprocess.run(
        [sys.executable, "-IB", "-W", "error", source],
        cwd=ROOT, check=True, capture_output=True,
    )
    require(not result.stderr, f"Unexpected stderr from {source}")
    require(result.stdout == (ROOT / expected).read_bytes(), f"Mismatch for {expected}")
    print(f"Reproduced {expected} exactly")


def inspect_package(folder, modules, constants, theorem_count, log_hashes):
    root = ROOT / folder
    source_names = {path.relative_to(root).as_posix() for path in root.glob("*.lean")}
    package_name = "TwoPoint" if folder.endswith("/exact") else "Hypertree"
    source_names.update(path.relative_to(root).as_posix() for path in (root / package_name).rglob("*.lean"))
    names = {f[:-5].replace("/", ".") for f in source_names}
    require(len(names) == modules, f"Module count for {folder}")
    inputs = source_names | {"lake-manifest.json", "lakefile.toml", "lean-toolchain", "check.py"}
    if folder == "lean":
        inputs.add("certificates.py")
    for filename, digest in zip(("AUDIT.log", "CLEAN.log"), log_hashes, strict=True):
        record = (root / filename).read_bytes()
        require(sha256(record).hexdigest() == digest, f"Changed record for {folder}/{filename}")
        log = record.decode()
        hashes = re.findall(r"^SHA256 ([0-9a-f]{64}) (\S+)$", log, re.M)
        require(len(hashes) == len(inputs) and {f for _, f in hashes} == inputs, "Incomplete inventory")
        for expected, name in hashes:
            require(sha256((root / name).read_bytes()).hexdigest() == expected, f"Changed {folder}/{name}")
        replay = re.findall(r"^replaying (\S+)$", log, re.M)
        require(set(replay) == names and len(replay) == modules, f"Replay coverage for {folder}")
        for marker in ("lake build EXIT 0", "AXIOM UNION OK", "Exact union [propext, Classical.choice, Quot.sound].",
                       f"AXIOM REPORT {modules} modules {constants} constants, {theorem_count} theorem constants,",
                       f"KERNEL REPLAY {modules} modules", "leanchecker EXIT 0"):
            require(marker in log, f"Missing {marker} from {folder}/{filename}")
    print(f"{folder} verified {len(inputs)} inputs against both archived runs covering {modules} modules")


if __name__ == "__main__":
    reproduce("verify/hypertree.py", "certs/hypertree.json")
    reproduce("verify/independent.py", "certs/independent.log")
    inspect_package("lean", 9, 234, 135, (
        "957ebd644d36601b8af3be58438e725940178fa6f319464e96067155f31029b9",
        "3e177b2c7b33403abb6e6ad0e59380a7089b7bad47ea49cc52c66945366ac34e"))
    inspect_package("lean/exact", 8, 74, 60, (
        "00ec918f7964e57078b12fe1477bd3738caa1ec7f2aa102b1201815096fe6cdd",
        "68029a5400d73a1486ab8b9d577b64d4991ae2610ab1d46543e03cb6a5a75359"))
    print("These record checks do not run Lean. See the proof guide for a fresh build and replay.")
