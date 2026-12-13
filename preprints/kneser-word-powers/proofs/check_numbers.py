"""Run the enumerator in isolation and require a byte-identical transcript."""
from pathlib import Path
import subprocess
import sys
folder = Path(__file__).resolve().parent
program = folder / "checks" / "kneser.py"
actual = subprocess.check_output([sys.executable, "-IB", str(program)])
if actual != (folder / "evidence" / "kneser.log").read_bytes():
    raise ValueError("The numerical output differs from evidence/kneser.log")
print("kneser.py reproduced the saved output")
