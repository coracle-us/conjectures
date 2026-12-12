"""Recompute the rational data, cross-checks and recorded Lean inventory offline."""
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def run(script):
    return subprocess.run(
        [sys.executable, "-IB", "-W", "error", str(HERE / script)],
        cwd=HERE, stdout=subprocess.PIPE, check=True,
    ).stdout


def main():
    if sys.version_info < (3, 11):
        raise SystemExit("Use Python 3.11 or newer.")
    if run("verify/boundary.py") != (HERE / "certs/boundary.json").read_bytes():
        raise SystemExit("The regenerated boundary data differ from certs/boundary.json.")
    print("Exact boundary data match byte for byte.")
    for script in ("verify/matrix_units.py", "verify/sharpness.py", "lean/inventory.py"):
        print(run(script).decode("utf-8"), end="")


if __name__ == "__main__":
    main()
