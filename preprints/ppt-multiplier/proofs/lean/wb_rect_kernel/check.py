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


def sources():
    return sorted([*HERE.glob("*.lean"),*(HERE/"Rect").rglob("*.lean")])


def inputs():
    return {str(p.relative_to(HERE)):hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(sources()+[HERE/n for n in ("check.py","lakefile.toml","lake-manifest.json","lean-toolchain")])}


AXIOMS="""
import Rect

#print Rect.Bip
#print Rect.firstMarginal
#print Rect.secondMarginal
#print Rect.Uniform
#print Rect.Frame
#print Rect.threshold
#print Rect.Admissible

#check Rect.minimum_rank
#check Rect.rank_lower
#check Rect.attained
#check Rect.matrix_iff
#check Rect.state_iff
#check Rect.feasible_iff
#check Rect.isometric_iff
#check Rect.threshold_edge
#check Rect.threshold_square
#check Rect.threshold_one
#check Rect.three_five

#print axioms Rect.threshold_le
#print axioms Rect.admissible_symm
#print axioms Rect.Admissible.width
#print axioms Rect.admissible_bulk
#print axioms Rect.admissible_edge
#print axioms Rect.gcd_shift
#print axioms Rect.admissible_shift
#print axioms Rect.threshold_three_five
#print axioms Rect.width_three_five
#print axioms Rect.flatten_pack
#print axioms Rect.flattenD_packD
#print axioms Rect.flatten_adjoint
#print axioms Rect.first_product
#print axioms Rect.second_product
#print axioms Rect.Uniform.feasible
#print axioms Rect.Frame.uniform
#print axioms Rect.build_rank
#print axioms Rect.build_positive
#print axioms Rect.Isometric.matrix
#print axioms Rect.Criterion.swap
#print axioms Rect.criterion_sorted
#print axioms Rect.criterion
#print axioms Rect.feasible_iff
#print axioms Rect.isometric_iff
#print axioms Rect.isometric_threshold
#print axioms Rect.image_frame
#print axioms Rect.rank_factor
#print axioms Rect.split_idempotent
#print axioms Rect.trace_idempotent
#print axioms Rect.split_by_trace
#print axioms Rect.first_smul
#print axioms Rect.second_smul
#print axioms Rect.second_sub
#print axioms Rect.second_one
#print axioms Rect.first_trace
#print axioms Rect.Uniform.trace
#print axioms Rect.Isometric.feasible
#print axioms Rect.Feasible.width
#print axioms Rect.overlap_swap
#print axioms Rect.overlap_row
#print axioms Rect.overlap_column
#print axioms Rect.overlap_hit
#print axioms Rect.overlap_gap
#print axioms Rect.match_row
#print axioms Rect.match_column
#print axioms Rect.tile_real
#print axioms Rect.tile_support
#print axioms Rect.tile_norm
#print axioms Rect.tile_row_zero
#print axioms Rect.tile_column_zero
#print axioms Rect.coloring_frame
#print axioms Rect.isometric_bulk
#print axioms Rect.complement_ratio
#print axioms Rect.Frame.reflect
#print axioms Rect.Feasible.reflect
#print axioms Rect.Isometric.reflect
#print axioms Rect.isometric_edge
#print axioms Rect.root_mul
#print axioms Rect.star_root
#print axioms Rect.root_zero
#print axioms Rect.turn_mul
#print axioms Rect.turn_mul'
#print axioms Rect.turn_adjoint
#print axioms Rect.Frame.swap
#print axioms Rect.Feasible.swap
#print axioms Rect.Isometric.swap
#print axioms Rect.Uniform.obstruction
#print axioms Rect.rank_lower
#print axioms Rect.attained
#print axioms Rect.minimum_rank
#print axioms Rect.matrix_iff
#print axioms Rect.state_iff
#print axioms Rect.threshold_symm
#print axioms Rect.threshold_edge
#print axioms Rect.threshold_square
#print axioms Rect.threshold_one
#print axioms Rect.three_five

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
    before=inputs()
    with TemporaryDirectory(prefix="fresh-",dir=HERE/".lake") as tmp:
        root=Path(tmp)
        (root/".lake").mkdir()
        (root/".lake"/"packages").symlink_to((HERE/".lake"/"packages").resolve())
        for name in before:
            (root/name).parent.mkdir(exist_ok=True,parents=True)
            shutil.copy2(HERE/name,root/name)
        print("Fresh source copy with shared dependency cache and no project build outputs.",flush=True)
        flags=["--axioms-only"] if "--axioms-only" in sys.argv else []
        subprocess.run([sys.executable,"-B","check.py",*flags],cwd=root,env=ENV,check=True)
    require(before==inputs(),"original input changed during fresh copy")
    print("FRESH SOURCE CHECK EXIT 0",flush=True)


def main():
    if "--fresh-source" in sys.argv:
        fresh()
        return
    before=inputs()
    for name,digest in before.items():
        print("SHA256",digest,name)
    files=sources()
    modules=sorted(".".join(f.relative_to(HERE).with_suffix("").parts) for f in files)
    require("Rect" in modules,"missing library root")
    packages=json.loads((HERE/"lake-manifest.json").read_text())["packages"]
    require([p["rev"] for p in packages if p["name"]=="mathlib"]==[PIN],"Mathlib revision")
    for dependency in packages:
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
        replay=command("lake","env","leanchecker","--verbose","Rect")
        print(replay.strip())
        rechecked=re.findall(r"^replaying ([\w.]+)\s*$",replay,re.M)
        require(sorted(rechecked)==modules,"incomplete kernel replay")
        print("KERNEL REPLAY",len(rechecked),"modules")

    require(before==inputs(),"input changed while checking")
    if "--axioms-only" not in sys.argv:print("leanchecker EXIT 0",flush=True)


if __name__=="__main__":
    main()

