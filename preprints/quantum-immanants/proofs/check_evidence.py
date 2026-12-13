"""Re-run the small independent and symbolic checks and audit the saved transcripts."""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

base = Path(__file__).resolve().parent
logs = base / "evidence"
lean = base / "lean"

def require(test, detail):
    if not test:
        raise ValueError(detail)

for script, args in [("hook", ["5"]), ("independent", [])]:
    command = [sys.executable, "-BI", str(base/"checks"/(script+".py")), *args]
    result = subprocess.check_output(command, text=True)
    require(result == (logs/(script+".txt")).read_text(), script)
    print(result, end="")
files = {p.relative_to(lean).as_posix():hashlib.sha256(p.read_bytes()).hexdigest()
         for p in lean.rglob("*") if p.is_file() and ".lake" not in p.parts
         and p.suffix in (".lean",".json",".toml","")}
require(files == json.loads((logs/"inputs.json").read_text()),"Lean inputs")
modules = {".".join(Path(f).with_suffix("").parts) for f in files if f.endswith(".lean")}
rebuilt = set(re.findall(r"^(\S+) OK$", (logs/"rebuild.log").read_text(), re.M))
require(rebuilt == modules and "PASS 21" in (logs/"rebuild.log").read_text(),"rebuild")
modules.remove("Check")
built = (logs/"build.log").read_text()
require(set(re.findall(r"Built (\S+) ", built)) == modules and "Build completed successfully" in built,"build")
replay = (logs/"modules.log").read_text()
require(set(re.findall(r"^replaying (\S+)$", replay, re.M)) == modules and "Exit code 0" in replay,"replay")
fresh = (logs/"replay.log").read_text()
require("--fresh Immanant" in fresh and "Exit code 0" in fresh,"fresh replay")
expected = set(re.findall(r"^#print axioms ([\w.']+)", (lean/"Check.lean").read_text(), re.M))
names = {"Immanant."+n for p in (lean/"Immanant").glob("*.lean")
         for n in re.findall(r"^(?:@\[.*\]\s*)?(?:lemma|theorem) ([\w.']+)",p.read_text(),re.M)}
require(names == expected and len(names) == 106,"declaration coverage")
out = (logs/"axioms.log").read_text()
decls = re.findall(r"^'(.+?)' depends on axioms: \[([^\]]+)\]$",out,re.M)
decls.extend((n,'') for n in re.findall(r"^'(.+?)' does not depend on any axioms$",out,re.M))
require(len(decls) == len(names) and {n for n,_ in decls} == names,"axiom reports")
for name,used in decls:
    require(set(used.split(", ")) <= {"","propext","Classical.choice","Quot.sound"}, name)
print("Recorded Lean evidence:",len(modules),"modules and",len(decls),"axiom checks")
