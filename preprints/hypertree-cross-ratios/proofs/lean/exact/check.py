"""Build and kernel-check every module, including generated and private names.

Requires Lean 4.33.1, the pinned Mathlib and its cached dependencies.
Use python3 -B check.py, optionally with --fresh-source. The script prints a SHA256 inventory, headline
axiom reports and the complete count per installed project module.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import os,sys,subprocess,re,json,hashlib,shutil


HERE=Path(__file__).resolve().parent
ENV=dict(os.environ, LEAN_NUM_THREADS="1", GIT_OPTIONAL_LOCKS="0")
PIN="0df444a360eaa60ab8c11dca51a86af692955474"
BLOCKED=re.compile(r"\b(sorry|sorryAx|admit|axiom|unsafe|implemented_by|native_decide|native|partial|ofReduceBool|ofReduceNat|trustCompiler)\b")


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


def sources():
    return sorted([*HERE.glob("*.lean"),*(HERE/"TwoPoint").rglob("*.lean")])


def inputs():
    return {str(p.relative_to(HERE)):hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(sources()+[HERE/n for n in ("check.py","lakefile.toml","lake-manifest.json","lean-toolchain")])}



PARENTS=[
    ("..","957ebd644d36601b8af3be58438e725940178fa6f319464e96067155f31029b9",9),
]


def frozen_parent():
    inventory=[]
    for folder,digest,count in PARENTS:
        root=HERE/folder
        path=root/"AUDIT.log"
        require(hashlib.sha256(path.read_bytes()).hexdigest()==digest,
                f"missing or changed historical audit log for {folder}")
        audit=path.read_text()
        require(audit.endswith("leanchecker EXIT 0\n") and
                f"KERNEL REPLAY {count} modules\n" in audit,
                f"upstream kernel replay incomplete for {folder}")
        files=re.findall(r"^SHA256 ([0-9a-f]{64}) (\S+)$",audit,re.M)
        require(len(files)==count+5,"incomplete upstream inventory")
        for sha,name in files:
            p=root/name
            require(hashlib.sha256(p.read_bytes()).hexdigest()==sha,f"{folder} changed: {name}")
        print("FROZEN PARENT",folder,digest,len(files),"inputs unchanged")
        inventory.append((folder,[n for _,n in files]+["AUDIT.log"]))
    return inventory


AXIOMS="""
import TwoPoint

#print Hypertree.Triple
#print Hypertree.Triple.vertices
#print Hypertree.covered
#print Hypertree.Twice
#print Hypertree.Irreducible
#print Hypertree.Edge
#print Hypertree.incidence
#print Hypertree.Balanced
#print Hypertree.Lattice
#print Hypertree.monomial
#print Hypertree.phi
#print Hypertree.SameEdges
#print Hypertree.wedge
#print Hypertree.Configuration
#print Hypertree.Configuration.rational
#print Hypertree.br
#print Hypertree.cross
#print Hypertree.Equivalent
#print Hypertree.projective
#print Hypertree.Moduli
#print Hypertree.point
#print Hypertree.Block17.triples
#print Hypertree.Block17.X
#print Hypertree.Block17.Y
#print Hypertree.Block17.Z
#print Hypertree.Block17.W
#print Hypertree.Block17.raw
#print Hypertree.Block17.candidate
#print Hypertree.Block17.P
#print Hypertree.Block17.Q
#print TwoPoint.Adds
#print TwoPoint.ratio
#print TwoPoint.atom
#print TwoPoint.unit
#print TwoPoint.Liftable
#print TwoPoint.Gauge
#print TwoPoint.scale
#print TwoPoint.normalize
#print TwoPoint.fiber

#check TwoPoint.add_test
#check TwoPoint.adds
#check TwoPoint.Adds.two
#check TwoPoint.Adds.four
#check TwoPoint.Adds.twelve
#check TwoPoint.Adds.zero
#check TwoPoint.Adds.determined
#check TwoPoint.in_triple
#check TwoPoint.plucker
#check TwoPoint.add_of_edges
#check TwoPoint.reconstruct
#check TwoPoint.monomial_nonzero
#check TwoPoint.monomial_atom
#check TwoPoint.monomial_add
#check TwoPoint.monomial_sub
#check TwoPoint.ratio_ne
#check TwoPoint.ratio_add
#check TwoPoint.ratio_eq
#check TwoPoint.Gauge.scalings
#check TwoPoint.atom_incidence
#check TwoPoint.Liftable.adjacent
#check TwoPoint.Liftable.triangle
#check TwoPoint.Liftable.self
#check TwoPoint.Liftable.step
#check TwoPoint.Gauge.weights
#check TwoPoint.scale_wedge
#check TwoPoint.point_normalize
#check TwoPoint.Gauge.representative
#check TwoPoint.edge_values
#check TwoPoint.line
#check TwoPoint.quadratic
#check TwoPoint.determined
#check TwoPoint.bracket_P
#check TwoPoint.bracket_Q
#check TwoPoint.fixed_edges
#check TwoPoint.edge17
#check TwoPoint.gauge17
#check TwoPoint.membership
#check TwoPoint.fiber_eq
#check TwoPoint.count
#check TwoPoint.rational_points
#check TwoPoint.nonzero_values
#check TwoPoint.exact_fiber

#print axioms TwoPoint.add_test
#print axioms TwoPoint.adds
#print axioms TwoPoint.Adds.two
#print axioms TwoPoint.Adds.four
#print axioms TwoPoint.Adds.twelve
#print axioms TwoPoint.Adds.zero
#print axioms TwoPoint.Adds.determined
#print axioms TwoPoint.in_triple
#print axioms TwoPoint.plucker
#print axioms TwoPoint.add_of_edges
#print axioms TwoPoint.reconstruct
#print axioms TwoPoint.monomial_nonzero
#print axioms TwoPoint.monomial_atom
#print axioms TwoPoint.monomial_add
#print axioms TwoPoint.monomial_sub
#print axioms TwoPoint.ratio_ne
#print axioms TwoPoint.ratio_add
#print axioms TwoPoint.ratio_eq
#print axioms TwoPoint.Gauge.scalings
#print axioms TwoPoint.atom_incidence
#print axioms TwoPoint.Liftable.adjacent
#print axioms TwoPoint.Liftable.triangle
#print axioms TwoPoint.Liftable.self
#print axioms TwoPoint.Liftable.step
#print axioms TwoPoint.Gauge.weights
#print axioms TwoPoint.scale_wedge
#print axioms TwoPoint.point_normalize
#print axioms TwoPoint.Gauge.representative
#print axioms TwoPoint.edge_values
#print axioms TwoPoint.line
#print axioms TwoPoint.quadratic
#print axioms TwoPoint.determined
#print axioms TwoPoint.bracket_P
#print axioms TwoPoint.bracket_Q
#print axioms TwoPoint.fixed_edges
#print axioms TwoPoint.edge17
#print axioms TwoPoint.gauge17
#print axioms TwoPoint.membership
#print axioms TwoPoint.fiber_eq
#print axioms TwoPoint.count
#print axioms TwoPoint.rational_points
#print axioms TwoPoint.nonzero_values
#print axioms TwoPoint.exact_fiber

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


def fresh():
    frozen_parent()
    before=inputs()
    with TemporaryDirectory(prefix="fresh-",dir=HERE/".lake") as tmp:
        root=Path(tmp)/"wb_hypertree_kernel"/"exact"
        root.mkdir(parents=True)
        for folder,names in frozen_parent():
            parent=root/folder
            for name in names:
                (parent/name).parent.mkdir(exist_ok=True,parents=True)
                shutil.copy2(HERE/folder/name,parent/name)
            (parent/".lake").mkdir()
            (parent/".lake"/"packages").symlink_to((HERE/".lake"/"packages").resolve())
        (root/".lake").mkdir()
        (root/".lake"/"packages").symlink_to((HERE/".lake"/"packages").resolve())
        for name in before:
            (root/name).parent.mkdir(exist_ok=True,parents=True)
            shutil.copy2(HERE/name,root/name)
        print("Fresh source copy with shared dependency cache and no project build outputs.",flush=True)
        flags=["--axioms-only"] if "--axioms-only" in sys.argv else []
        subprocess.run([sys.executable,"-B","check.py",*flags],cwd=root,env=ENV,check=True)
    frozen_parent()
    require(before==inputs(),"original input changed during fresh copy")
    print("FRESH SOURCE CHECK EXIT 0",flush=True)


def main():
    if "--fresh-source" in sys.argv:
        fresh()
        return
    frozen_parent()
    before=inputs()
    for name,digest in before.items():
        print("SHA256",digest,name)
    files=sources()
    modules=sorted(".".join(f.relative_to(HERE).with_suffix("").parts) for f in files)
    require("TwoPoint" in modules,"missing library root")
    packages=json.loads((HERE/"lake-manifest.json").read_text())["packages"]
    require([p["rev"] for p in packages if p["name"]=="mathlib"]==[PIN],"Mathlib revision")
    require([(p["name"],p["dir"]) for p in packages if p["type"]=="path"]==[('hypertree', '..')],
            "expected all frozen path dependencies")
    for dependency in packages:
        if dependency["type"]=="path":
            continue
        name=dependency["name"]
        path=Path(".lake/packages")/name
        require((HERE/path).is_dir(),f"missing locally cached dependency {name}")
        rev=command("git","-C",str(path),"rev-parse","HEAD").strip()
        require(rev==dependency["rev"],f"revision mismatch for {name}: {rev}")
        dirty=command("git","-C",str(path),"status","--porcelain","--untracked-files=no")
        require(not dirty.strip(),f"tracked changes in {name}")
        print("DEPENDENCY",name,rev,"clean tracked files")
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
    for theorem in re.findall(r"^#print axioms (\S+)",contents,re.M):
        require(("'" + theorem + "' depends on axioms:") in output or
                ("'" + theorem + "' does not depend on any axioms") in output,
                "missing dependency report for " + theorem)
    rows=re.findall(r"MODULE ([\w.]+) CONSTANTS (\d+) THEOREMS (\d+) FULL (\d+)",output)
    require("AXIOM UNION OK" in output and sorted(x[0] for x in rows)==modules,"missing axiom report")
    sums=[sum(int(x[j]) for x in rows) for j in range(1,4)]
    print("AXIOM REPORT",len(modules),"modules",sums[0],"constants,",sums[1],
          "theorem constants,",sums[2],"using all three axioms.")
    print("Exact union [propext, Classical.choice, Quot.sound].",flush=True)
    if "--axioms-only" not in sys.argv:
        replay=command("lake","env","leanchecker","--verbose","TwoPoint")
        print(replay.strip())
        rechecked=re.findall(r"^replaying ([\w.]+)\s*$",replay,re.M)
        require(sorted(rechecked)==modules,"incomplete kernel replay")
        print("KERNEL REPLAY",len(rechecked),"modules")

    frozen_parent()
    require(before==inputs(),"input changed while checking")
    if "--axioms-only" not in sys.argv:print("leanchecker EXIT 0",flush=True)


if __name__=="__main__":
    main()

