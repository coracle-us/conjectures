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
    return sorted([*HERE.glob("*.lean"),*(HERE/"Schmidt").rglob("*.lean")])


def inputs():
    return {str(p.relative_to(HERE)):hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(sources()+[HERE/n for n in ("check.py","lakefile.toml","lake-manifest.json","lean-toolchain")])}


PARENT_LOG="0b61f9889619d50c28ba7f8694a503eccb0800d023e36f9c2a42b89864d00e4b"


def frozen_parent():
    path=HERE.parent/"AUDIT.log"
    require(hashlib.sha256(path.read_bytes()).hexdigest()==PARENT_LOG,
            "missing or changed historical Rect audit log")
    audit=path.read_text()
    require(audit.endswith("KERNEL REPLAY 10 modules\nleanchecker EXIT 0\n"),
            "standalone audit incomplete")
    files=re.findall(r"^SHA256 ([0-9a-f]{64}) (\S+)$",audit,re.M)
    require(len(files)==14,"incomplete standalone inventory")
    for digest,name in files:
        p=HERE.parent/name
        require(hashlib.sha256(p.read_bytes()).hexdigest()==digest,f"Rect changed: {name}")
    print("FROZEN PARENT",PARENT_LOG,len(files),"inputs unchanged")
    return [n for _,n in files]+["AUDIT.log"]


AXIOMS="""
import Schmidt

#print Schmidt.Sq
#print Schmidt.Op
#print Schmidt.Site
#print Schmidt.vector
#print Schmidt.pureOp
#print Schmidt.pt
#print Schmidt.Bound
#print Schmidt.Exact
#print Schmidt.Ensemble
#print Schmidt.number
#print Schmidt.Werner
#print Schmidt.Moments
#print Schmidt.P
#print Schmidt.Q
#print Schmidt.line
#print Schmidt.limitP
#print Schmidt.PPT

#check Schmidt.finite_twirl
#check Schmidt.bound_iff_ensemble
#check Schmidt.normalized_iff
#check Schmidt.Moments.unique
#check Schmidt.ensemble_support
#check Schmidt.ensemble_nonzero
#check Schmidt.line_lower
#check Schmidt.line_upper
#check Schmidt.transpose_upper
#check Schmidt.line_nonnegative
#check Schmidt.line_limit
#check Schmidt.line_positive
#check Schmidt.ppt_iff
#check Schmidt.line_exact
#check Schmidt.line_zero_exact
#check Schmidt.transpose_exact_two
#check Schmidt.equal_dimensions
#check Schmidt.positive_line_pair
#check Schmidt.schmidt_numbers
#check Schmidt.three_five

#print axioms Schmidt.box_apply
#print axioms Schmidt.box_entry
#print axioms Schmidt.join_ext
#print axioms Schmidt.pt_box
#print axioms Schmidt.box_one
#print axioms Schmidt.box_adjoint
#print axioms Schmidt.box_left_add
#print axioms Schmidt.box_right_add
#print axioms Schmidt.box_left_scale
#print axioms Schmidt.box_right_scale
#print axioms Schmidt.localW_box
#print axioms Schmidt.sum_join
#print axioms Schmidt.box_trace
#print axioms Schmidt.box_mul
#print axioms Schmidt.PairInv.box
#print axioms Schmidt.flip_apply
#print axioms Schmidt.flip_adjoint
#print axioms Schmidt.flip_square
#print axioms Schmidt.pair_one
#print axioms Schmidt.pair_flip
#print axioms Schmidt.PairInv.support
#print axioms Schmidt.PairInv.permute
#print axioms Schmidt.PairInv.diagonal
#print axioms Schmidt.PairInv.form
#print axioms Schmidt.pure_apply
#print axioms Schmidt.pure_zero
#print axioms Schmidt.pt_apply
#print axioms Schmidt.pt_pt
#print axioms Schmidt.pt_smul
#print axioms Schmidt.pure_scaled
#print axioms Schmidt.rank_scale_le
#print axioms Schmidt.pure_trace
#print axioms Schmidt.pt_trace
#print axioms Schmidt.Bound.zero
#print axioms Schmidt.Bound.mono
#print axioms Schmidt.Bound.positive
#print axioms Schmidt.Bound.convex
#print axioms Schmidt.Bound.ensemble
#print axioms Schmidt.Bound.sum
#print axioms Schmidt.bound_iff_ensemble
#print axioms Schmidt.Bound.zero_rank
#print axioms Schmidt.Bound.at_least_one
#print axioms Schmidt.cap_swap
#print axioms Schmidt.cap_pure
#print axioms Schmidt.reduceA_apply
#print axioms Schmidt.reduceB_apply
#print axioms Schmidt.reduceA_box
#print axioms Schmidt.reduceB_box
#print axioms Schmidt.reduceA_pure
#print axioms Schmidt.reduceB_pure
#print axioms Schmidt.reduceA_line
#print axioms Schmidt.reduceB_line
#print axioms Schmidt.conjugate_pure
#print axioms Schmidt.conjugate_pt
#print axioms Schmidt.Bound.local_action
#print axioms Schmidt.Bound.pt_action
#print axioms Schmidt.factor_one
#print axioms Schmidt.pt_pure_one
#print axioms Schmidt.Bound.transpose
#print axioms Schmidt.separable_pt
#print axioms Schmidt.Bound.orbit
#print axioms Schmidt.Bound.orbit_pt
#print axioms Schmidt.threshold_positive
#print axioms Schmidt.threshold_two
#print axioms Schmidt.limit_den_pos
#print axioms Schmidt.limit_pos
#print axioms Schmidt.le_limit
#print axioms Schmidt.mass_le_one
#print axioms Schmidt.limit_le_one
#print axioms Schmidt.line_zero
#print axioms Schmidt.line_zero_separable_pt
#print axioms Schmidt.line_zero_separable
#print axioms Schmidt.line_positive
#print axioms Schmidt.cap_nonnegative
#print axioms Schmidt.line_nonnegative
#print axioms Schmidt.line_limit
#print axioms Schmidt.tr_energy
#print axioms Schmidt.energy_sum
#print axioms Schmidt.energy_cast
#print axioms Schmidt.energy_nonneg
#print axioms Schmidt.energy_eq_zero
#print axioms Schmidt.energy_para
#print axioms Schmidt.energy_smul
#print axioms Schmidt.energy_rigid
#print axioms Schmidt.continuous_energy
#print axioms Schmidt.conjugate_apply
#print axioms Schmidt.conjugate_mul
#print axioms Schmidt.Unitary.left
#print axioms Schmidt.Unitary.right
#print axioms Schmidt.Unitary.kron
#print axioms Schmidt.Unitary.preserves_trace
#print axioms Schmidt.Unitary.preserves_energy
#print axioms Schmidt.compact_unitaries
#print axioms Schmidt.finite_mixture
#print axioms Schmidt.convexHull_mixtures
#print axioms Schmidt.compact_convexHull
#print axioms Schmidt.PairInv.scaled
#print axioms Schmidt.PairInv.sub
#print axioms Schmidt.moments_box
#print axioms Schmidt.pt_P
#print axioms Schmidt.pt_Q
#print axioms Schmidt.P_inv
#print axioms Schmidt.Q_inv
#print axioms Schmidt.line_pt
#print axioms Schmidt.line_werner
#print axioms Schmidt.trace_flip
#print axioms Schmidt.P_trace
#print axioms Schmidt.P_swap
#print axioms Schmidt.Q_trace
#print axioms Schmidt.Q_swap
#print axioms Schmidt.line_moments
#print axioms Schmidt.line_trace
#print axioms Schmidt.Moments.add
#print axioms Schmidt.Moments.scale
#print axioms Schmidt.Moments.congr
#print axioms Schmidt.moments_convex
#print axioms Schmidt.Werner.pairing
#print axioms Schmidt.Moments.orbit
#print axioms Schmidt.Moments.zero
#print axioms Schmidt.Moments.unique
#print axioms Schmidt.Moments.hull
#print axioms Schmidt.Moments.transfer
#print axioms Schmidt.Moments.transfer_pt
#print axioms Schmidt.unitKet_rank
#print axioms Schmidt.unitKet_norm
#print axioms Schmidt.unitKet_restore
#print axioms Schmidt.Bound.normalize
#print axioms Schmidt.Ensemble.bound
#print axioms Schmidt.normalized_iff
#print axioms Schmidt.Exact.least
#print axioms Schmidt.Exact.number
#print axioms Schmidt.perm_apply
#print axioms Schmidt.perm_adjoint
#print axioms Schmidt.perm_kron
#print axioms Schmidt.move_two
#print axioms Schmidt.phase_one
#print axioms Schmidt.perm_left
#print axioms Schmidt.perm_right
#print axioms Schmidt.unitary_perm
#print axioms Schmidt.unitary_phase
#print axioms Schmidt.unitary_mixer
#print axioms Schmidt.mixer_nonzero
#print axioms Schmidt.positive_test
#print axioms Schmidt.flip_trace_product
#print axioms Schmidt.antisym_square
#print axioms Schmidt.sym_square
#print axioms Schmidt.state_energy
#print axioms Schmidt.mixed_adjoint
#print axioms Schmidt.mixed_square
#print axioms Schmidt.mixed_formula
#print axioms Schmidt.Moments.positive_inequality
#print axioms Schmidt.swap_both
#print axioms Schmidt.swapA_left
#print axioms Schmidt.swapB_left
#print axioms Schmidt.moment_first
#print axioms Schmidt.moment_second
#print axioms Schmidt.pt_pure_moments
#print axioms Schmidt.identity_energy
#print axioms Schmidt.pt_uniform_moments
#print axioms Schmidt.squares_zero
#print axioms Schmidt.scalar_summands
#print axioms Schmidt.second_trace
#print axioms Schmidt.ensemble_support
#print axioms Schmidt.ensemble_nonzero
#print axioms Schmidt.Supported.normalize
#print axioms Schmidt.line_lower
#print axioms Schmidt.continuous_kron
#print axioms Schmidt.continuous_localW
#print axioms Schmidt.unitary_localW
#print axioms Schmidt.localW_mul
#print axioms Schmidt.localW_one
#print axioms Schmidt.orbit_self
#print axioms Schmidt.orbit_compact
#print axioms Schmidt.orbit_preserved
#print axioms Schmidt.twirl
#print axioms Schmidt.finite_twirl
#print axioms Schmidt.line_upper
#print axioms Schmidt.transpose_upper
#print axioms Schmidt.atom_apply
#print axioms Schmidt.cross_apply
#print axioms Schmidt.cross_atom
#print axioms Schmidt.pure_atom
#print axioms Schmidt.pure_pair
#print axioms Schmidt.atom_rank
#print axioms Schmidt.pair_rank
#print axioms Schmidt.atom_probe
#print axioms Schmidt.pair_probe
#print axioms Schmidt.atom_moments
#print axioms Schmidt.pair_moments
#print axioms Schmidt.vertex00
#print axioms Schmidt.vertex11
#print axioms Schmidt.vertex01
#print axioms Schmidt.vertexPair
#print axioms Schmidt.Werner.left
#print axioms Schmidt.Werner.right
#print axioms Schmidt.Werner.two_blocks
#print axioms Schmidt.Werner.form
#print axioms Schmidt.Werner.add
#print axioms Schmidt.Werner.sub
#print axioms Schmidt.Werner.scale
#print axioms Schmidt.swapA_werner
#print axioms Schmidt.swapB_werner
#print axioms Schmidt.swapAB_werner
#print axioms Schmidt.swapA_adjoint
#print axioms Schmidt.swapB_adjoint
#print axioms Schmidt.swapAB_adjoint
#print axioms Schmidt.ppt_iff
#print axioms Schmidt.line_exact
#print axioms Schmidt.line_zero_exact
#print axioms Schmidt.transpose_exact_two
#print axioms Schmidt.equal_dimensions
#print axioms Schmidt.positive_line_pair
#print axioms Schmidt.schmidt_numbers
#print axioms Schmidt.three_five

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
        root=Path(tmp)/"rect"/"schmidt"
        root.mkdir(parents=True)
        for name in frozen_parent():
            (root.parent/name).parent.mkdir(exist_ok=True,parents=True)
            shutil.copy2(HERE.parent/name,root.parent/name)
        (root.parent/".lake").mkdir()
        (root.parent/".lake"/"packages").symlink_to((HERE/".lake"/"packages").resolve())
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
    require("Schmidt" in modules,"missing library root")
    packages=json.loads((HERE/"lake-manifest.json").read_text())["packages"]
    require([p["rev"] for p in packages if p["name"]=="mathlib"]==[PIN],"Mathlib revision")
    require([(p["name"],p["dir"]) for p in packages if p["type"]=="path"]==[("rect","..")],
            "expected a single path dependency")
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
        replay=command("lake","env","leanchecker","--verbose","Schmidt")
        print(replay.strip())
        rechecked=re.findall(r"^replaying ([\w.]+)\s*$",replay,re.M)
        require(sorted(rechecked)==modules,"incomplete kernel replay")
        print("KERNEL REPLAY",len(rechecked),"modules")

    frozen_parent()
    require(before==inputs(),"input changed while checking")
    if "--axioms-only" not in sys.argv:print("leanchecker EXIT 0",flush=True)


if __name__=="__main__":
    main()

