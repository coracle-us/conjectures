"""Build and kernel-check every module, including generated and private names.

Requires Lean 4.33.1, the pinned Mathlib and its cached dependencies.
Use python3 -B check.py. The script prints a SHA256 inventory, headline
axiom reports and the complete count per installed project module.
The prerequisite projects have separate replays. Their inputs are hashed here.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import os,sys,subprocess,re,json,hashlib,tomllib


HERE=Path(__file__).resolve().parent
ENV=dict(os.environ, LEAN_NUM_THREADS="1")
PIN="0df444a360eaa60ab8c11dca51a86af692955474"
BLOCKED=re.compile(r"\b(sorry|sorryAx|admit|axiom|unsafe|implemented_by|native_decide|partial|ofReduceBool|ofReduceNat|trustCompiler)\b")


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def uncomment(s):
    i=level=0
    while i<len(s):
        if s.startswith("/-",i):
            level+=1
            i+=2
        elif level and s.startswith("-/",i):
            level-=1
            i+=2
        elif not level and s.startswith("--",i):
            i=s.find("\n",i)
            if i<0:
                break
        else:
            if not level:
                yield s[i]
            i+=1
    require(not level,"unclosed comment")


def command(*args):
    print("+"," ".join(str(a) for a in args),flush=True)
    proc=subprocess.run(args,cwd=HERE,env=ENV,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    t=proc.stdout
    issues=[l for l in t.splitlines() if re.search(
        r"(?:PANIC|^error:|^warning:|declaration uses .sorry.|uncaught exception)",l)]
    if proc.returncode or issues:
        print("\n".join(issues[:30]))
        print(t[-2400:])
        raise SystemExit(proc.returncode or 1)
    return t


def inputs():
    return {str(p.relative_to(HERE.parents[11])):hashlib.sha256(p.read_bytes()).hexdigest()
            for folder in (*HERE.parents[:12],HERE) for p in sorted(folder.iterdir())
            if p.is_file() and (p.suffix in (".lean",".toml",".json")
            or p.name in ("lean-toolchain","check.py"))}


AXIOMS="""
import WBIntervals

open Lean

-- All compiler-generated constants and private declarations are included.
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[MODULES]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : Array Name := #[]
  for name in targets do
    let some i := env.header.moduleNames.idxOf? name
      | throwError "Absent from imports {name}"
    let data := env.header.moduleData[i]!
    let mut count : Nat := 0
    let mut full : Nat := 0
    for n in data.constNames do
      let some info := env.find? n | throwError "Cannot load {n}"
      let axioms ← collectAxioms n
      for ax in axioms do
        unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
        unless seen.contains ax do seen := seen.push ax
      if info.isTheorem then
        count := count + 1
        if axioms.size == 3 then full := full + 1
    logInfo m!"MODULE {name} CONSTANTS {data.constNames.size} THEOREMS {count} FULL {full}"
  unless seen.size == 3 do throwError "Axiom union too small: {seen}"
  logInfo "AXIOM UNION OK"
"""


def main():
    before=inputs()
    for name,digest in before.items():
        print("SHA256",digest,name)
    files=sorted(HERE.glob("*.lean"))
    modules=[f.stem for f in files]
    lake=tomllib.loads((HERE/"lakefile.toml").read_text())
    require(sorted(lake["lean_lib"][0]["roots"])==modules,"all modules must be roots")
    packages=json.loads((HERE/"lake-manifest.json").read_text())["packages"]
    require([p["rev"] for p in packages if p["name"]=="mathlib"]==[PIN],"Mathlib revision")
    require([p["dir"] for p in packages if p["name"]=="wb_boundary_kernel"]==["../../../../../../../../../../../.."],"local dependency wb_boundary_kernel")
    require([p["dir"] for p in packages if p["name"]=="wb_exterior"]==["../../../../../../../../../../.."],"local dependency wb_exterior")
    require([p["dir"] for p in packages if p["name"]=="wb_moment_kernel"]==["../../../../../../../../../.."],"local dependency wb_moment_kernel")
    require([p["dir"] for p in packages if p["name"]=="wb_collective"]==["../../../../../../../../.."],"local dependency wb_collective")
    require([p["dir"] for p in packages if p["name"]=="wb_lift"]==["../../../../../../../.."],"local dependency wb_lift")
    require([p["dir"] for p in packages if p["name"]=="wb_production"]==["../../../../../../.."],"local dependency wb_production")
    require([p["dir"] for p in packages if p["name"]=="wb_projection"]==["../../../../../.."],"local dependency wb_projection")
    require([p["dir"] for p in packages if p["name"]=="wb_classification"]==["../../../../.."],"local dependency wb_classification")
    require([p["dir"] for p in packages if p["name"]=="wb_designs"]==["../../../.."],"local dependency wb_designs")
    require([p["dir"] for p in packages if p["name"]=="wb_attainment"]==["../../.."],"local dependency wb_attainment")
    require([p["dir"] for p in packages if p["name"]=="wb_marginals"]==["../.."],"local dependency wb_marginals")
    require([p["dir"] for p in packages if p["name"]=="wb_rational"]==[".."],"local dependency wb_rational")
    for f in files:
        m=BLOCKED.search("".join(uncomment(f.read_text())))
        require(not m,(f.name,m and m.group()))
    print("Clean source scan",len(files),"Lean modules")
    v=command("lake","env","lean","--version")
    print(v.strip())
    require("version 4.33.1," in v,"expected Lean 4.33.1")
    result=command("lake","build")
    print("lake build EXIT 0",result.strip().splitlines()[-1],flush=True)
    contents=AXIOMS.replace("MODULES",",".join("`"+s for s in modules))
    with TemporaryDirectory(prefix="audit-",dir=HERE/".lake") as work:
        code=Path(work)/"CheckAll.lean"
        code.write_text(contents)
        output=command("lake","env","lean","-DwarningAsError=true",str(code.relative_to(HERE)))
    print(output.strip())
    rows=re.findall(r"MODULE (\w+) CONSTANTS (\d+) THEOREMS (\d+) FULL (\d+)",output)
    require("AXIOM UNION OK" in output and sorted(x[0] for x in rows)==modules,"missing axiom report")
    sums=[sum(int(x[j]) for x in rows) for j in range(1,4)]
    print("AXIOM REPORT",len(modules),"modules",sums[0],"constants,",sums[1],
          "theorem constants,",sums[2],"using all three axioms.")
    print("Exact union [propext, Classical.choice, Quot.sound].",flush=True)
    if "--axioms-only" not in sys.argv:
        from concurrent.futures import ThreadPoolExecutor
        jobs=min(len(modules),max(1,int(os.environ.get("REPLAY_JOBS","1"))))
        # Disjoint batches of modules. The replay below also verifies the exact union.
        def run_one(batch):
            return command("lake","env","leanchecker","--verbose",*batch)
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            batches=[modules[j::jobs] for j in range(jobs)]
            replay="\n".join(pool.map(run_one,batches))
        print(replay.strip())
        rechecked=re.findall(r"^replaying (\w+)\s*$",replay,re.M)
        require(sorted(rechecked)==modules,"incomplete kernel replay")
        print("KERNEL REPLAY",len(rechecked),"modules")

    require(before==inputs(),"input changed while checking")
    if "--axioms-only" not in sys.argv:print("leanchecker EXIT 0",flush=True)


if __name__=="__main__":
    main()

