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
    return sorted([*HERE.glob("*.lean"),*(HERE/"Multiplier").rglob("*.lean")])


def inputs():
    return {str(p.relative_to(HERE)):hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(sources()+[HERE/n for n in ("check.py","lakefile.toml","lake-manifest.json","lean-toolchain")])}



PARENTS=[
    ("wb_rect_kernel","0b61f9889619d50c28ba7f8694a503eccb0800d023e36f9c2a42b89864d00e4b",10),
    ("wb_rect_kernel/schmidt","8dffb684306ff4a8ea0cd1fb28eb42a9374906180b015db0a0eb9292626aba87",20),
]


def frozen_parent():
    inventory=[]
    for folder,digest,count in PARENTS:
        root=HERE.parent/folder
        path=root/"AUDIT.log"
        require(hashlib.sha256(path.read_bytes()).hexdigest()==digest,
                f"missing or changed historical audit log for {folder}")
        audit=path.read_text()
        require(audit.endswith("leanchecker EXIT 0\n") and
                f"KERNEL REPLAY {count} modules\n" in audit,
                f"upstream kernel replay incomplete for {folder}")
        files=re.findall(r"^SHA256 ([0-9a-f]{64}) (\S+)$",audit,re.M)
        require(len(files)==count+4,"incomplete upstream inventory")
        for sha,name in files:
            p=root/name
            require(hashlib.sha256(p.read_bytes()).hexdigest()==sha,f"{folder} changed: {name}")
        print("FROZEN PARENT",folder,digest,len(files),"inputs unchanged")
        inventory.append((folder,[n for _,n in files]+["AUDIT.log"]))
    return inventory


AXIOMS="""
import Multiplier

#print Multiplier.Ket
#print Multiplier.Op
#print Multiplier.Joint
#print Multiplier.vector
#print Multiplier.pureOp
#print Multiplier.pt
#print Multiplier.Bound
#print Multiplier.Exact
#print Multiplier.number
#print Multiplier.State
#print Multiplier.PPT
#print Multiplier.par
#print Multiplier.expect
#print Multiplier.BP
#print Multiplier.Negative
#print Multiplier.Width
#print Multiplier.act
#print Multiplier.bell
#print Multiplier.P
#print Multiplier.Converts
#print Multiplier.Site
#print Multiplier.tau
#print Multiplier.endpoint
#print Multiplier.Admissible
#print Multiplier.Levels
#print Multiplier.copies
#print Multiplier.Distillable
#print Multiplier.Assisted
#print Multiplier.FirstNegative
#print Multiplier.Gain
#print Multiplier.TraceBound
#print Multiplier.family
#print Multiplier.OneWay
#print Multiplier.Separable
#print Multiplier.localWeights
#print Multiplier.separableWeights
#print Multiplier.coneWeights

#check Multiplier.rank_kronecker
#check Multiplier.bound_iff_ensemble
#check Multiplier.exact_number
#check Multiplier.bell_lower
#check Multiplier.P_multiplicative
#check Multiplier.Width.rank
#check Multiplier.converts_iff
#check Multiplier.BP.par
#check Multiplier.bp_bell
#check Multiplier.exact_output_criterion
#check Multiplier.tau_costs
#check Multiplier.tau_converts
#check Multiplier.multiplier_and_test
#check Multiplier.universal_multiplier
#check Multiplier.tensor_test
#check Multiplier.tau_zero
#check Multiplier.auxiliary_posDef
#check Multiplier.separable_limit
#check Multiplier.activation
#check Multiplier.universal_auxiliary
#check Multiplier.optimal_costs
#check Multiplier.all_good_only
#check Multiplier.success_upper
#check Multiplier.OneWay.separable
#check Multiplier.Separable.gain
#check Multiplier.alice_complete
#check Multiplier.bob_complete
#check Multiplier.raw_branch
#check Multiplier.protocol
#check Multiplier.optimal_success

#print axioms Multiplier.Width.localMap
#print axioms Multiplier.Width.adjoint
#print axioms Multiplier.Width.left
#print axioms Multiplier.act_apply
#print axioms Multiplier.act_pure
#print axioms Multiplier.send_local
#print axioms Multiplier.send_sum
#print axioms Multiplier.Width.rank
#print axioms Multiplier.Bound.act
#print axioms Multiplier.act_dual
#print axioms Multiplier.act_par
#print axioms Multiplier.Bound.pt_one
#print axioms Multiplier.probe_necessary
#print axioms Multiplier.Assisted.necessary
#print axioms Multiplier.separable_insufficient
#print axioms Multiplier.fixed_activation
#print axioms Multiplier.activation
#print axioms Multiplier.product_pt
#print axioms Multiplier.product_activation
#print axioms Multiplier.universal_auxiliary
#print axioms Multiplier.Negative.mono
#print axioms Multiplier.optimal_costs
#print axioms Multiplier.P_schmidt
#print axioms Multiplier.bell_bound
#print axioms Multiplier.P_bound
#print axioms Multiplier.bell_trace
#print axioms Multiplier.P_state
#print axioms Multiplier.bell_slice
#print axioms Multiplier.bell_lower
#print axioms Multiplier.bell_exact
#print axioms Multiplier.Bound.cancel_scale
#print axioms Multiplier.Exact.scale
#print axioms Multiplier.P_exact
#print axioms Multiplier.P_multiplicative
#print axioms Multiplier.OneWay.single
#print axioms Multiplier.OneWay.scale
#print axioms Multiplier.OneWay.trans
#print axioms Multiplier.OneWay.left
#print axioms Multiplier.act_par_both
#print axioms Multiplier.OneWay.right
#print axioms Multiplier.OneWay.refl
#print axioms Multiplier.pure_apply
#print axioms Multiplier.pure_zero
#print axioms Multiplier.pt_apply
#print axioms Multiplier.pt_pt
#print axioms Multiplier.pt_smul
#print axioms Multiplier.pure_scaled
#print axioms Multiplier.rank_scale_le
#print axioms Multiplier.pt_trace
#print axioms Multiplier.Bound.zero
#print axioms Multiplier.Bound.mono
#print axioms Multiplier.Bound.positive
#print axioms Multiplier.Bound.convex
#print axioms Multiplier.Bound.ensemble
#print axioms Multiplier.Bound.sum
#print axioms Multiplier.bound_iff_ensemble
#print axioms Multiplier.Bound.zero_rank
#print axioms Multiplier.Bound.at_least_one
#print axioms Multiplier.positive_bound
#print axioms Multiplier.exact_number
#print axioms Multiplier.Exact.eq
#print axioms Multiplier.Bound.le
#print axioms Multiplier.square_iff
#print axioms Multiplier.square_exact_iff
#print axioms Multiplier.Converts.lower
#print axioms Multiplier.Converts.exact
#print axioms Multiplier.Converts.multiplicative
#print axioms Multiplier.Converts.bp_reverse
#print axioms Multiplier.Converts.bp_iff
#print axioms Multiplier.exact_output_criterion
#print axioms Multiplier.pt_Q_posDef
#print axioms Multiplier.auxiliary_posDef
#print axioms Multiplier.separable_limit
#print axioms Multiplier.OneWay.relabel
#print axioms Multiplier.OneWay.assoc
#print axioms Multiplier.P_split
#print axioms Multiplier.P_join
#print axioms Multiplier.P_cast
#print axioms Multiplier.enlarge_seed
#print axioms Multiplier.raw_bob
#print axioms Multiplier.raw_alice
#print axioms Multiplier.raw_contract
#print axioms Multiplier.alice_complete
#print axioms Multiplier.bob_complete
#print axioms Multiplier.family_apply
#print axioms Multiplier.family_gain
#print axioms Multiplier.Separable.gain
#print axioms Multiplier.act_trace
#print axioms Multiplier.bob_complement
#print axioms Multiplier.branch_trace
#print axioms Multiplier.family_trace
#print axioms Multiplier.OneWay.separable
#print axioms Multiplier.copies_pt
#print axioms Multiplier.State.copies
#print axioms Multiplier.PPT.copies
#print axioms Multiplier.Bound.copies
#print axioms Multiplier.Converts.copies_exact
#print axioms Multiplier.Converts.copies_bp
#print axioms Multiplier.universal_multiplier
#print axioms Multiplier.tensor_test
#print axioms Multiplier.multiplier_and_test
#print axioms Multiplier.negative_iff
#print axioms Multiplier.BP.add
#print axioms Multiplier.BP.scale
#print axioms Multiplier.BP.cancel_scale
#print axioms Multiplier.BP.act
#print axioms Multiplier.bra_act
#print axioms Multiplier.bra_width
#print axioms Multiplier.bra_send
#print axioms Multiplier.lift_probe
#print axioms Multiplier.BP.par
#print axioms Multiplier.bp_bell
#print axioms Multiplier.act_sqrt
#print axioms Multiplier.raw_branch
#print axioms Multiplier.branch
#print axioms Multiplier.single_seed
#print axioms Multiplier.arbitrary_seed
#print axioms Multiplier.protocol
#print axioms Multiplier.split
#print axioms Multiplier.rank_through
#print axioms Multiplier.rank_kronecker
#print axioms Multiplier.factor
#print axioms Multiplier.factor_fin
#print axioms Multiplier.Admissible.a_pos
#print axioms Multiplier.Admissible.s_pos
#print axioms Multiplier.dim_lt
#print axioms Multiplier.endpoint_pos
#print axioms Multiplier.Admissible.le_one
#print axioms Multiplier.tau_costs
#print axioms Multiplier.tau_zero
#print axioms Multiplier.insertBell_width
#print axioms Multiplier.contract_first
#print axioms Multiplier.contract_tau
#print axioms Multiplier.tau_converts
#print axioms Multiplier.act_comp
#print axioms Multiplier.insertBell_act
#print axioms Multiplier.inserted
#print axioms Multiplier.width_iff_seed
#print axioms Multiplier.converts_iff
#print axioms Multiplier.signs_square
#print axioms Multiplier.signs_orthogonal
#print axioms Multiplier.star_shift
#print axioms Multiplier.shift_orthogonal
#print axioms Multiplier.shift_frame
#print axioms Multiplier.local_subset
#print axioms Multiplier.separable_subset
#print axioms Multiplier.tau_mix
#print axioms Multiplier.tau_upper
#print axioms Multiplier.optimal_success
#print axioms Multiplier.par_apply
#print axioms Multiplier.par_adjoint
#print axioms Multiplier.par_mul
#print axioms Multiplier.par_one
#print axioms Multiplier.par_add_left
#print axioms Multiplier.par_add_right
#print axioms Multiplier.par_scale_left
#print axioms Multiplier.par_scale_right
#print axioms Multiplier.par_pure
#print axioms Multiplier.par_local
#print axioms Multiplier.par_pt
#print axioms Multiplier.par_trace
#print axioms Multiplier.par_positive
#print axioms Multiplier.State.par
#print axioms Multiplier.PPT.par
#print axioms Multiplier.Bound.par
#print axioms Multiplier.PPT.pt
#print axioms Multiplier.all_good_summand
#print axioms Multiplier.all_good_only
#print axioms Multiplier.success_upper
#print axioms Multiplier.vanishes
#print axioms Multiplier.zero_of_positive_add
#print axioms Multiplier.Gain.positive
#print axioms Multiplier.Gain.append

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
        root=Path(tmp)/"wb_multiplier_kernel"
        root.mkdir(parents=True)
        for folder,names in frozen_parent():
            parent=root.parent/folder
            for name in names:
                (parent/name).parent.mkdir(exist_ok=True,parents=True)
                shutil.copy2(HERE.parent/folder/name,parent/name)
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
    require("Multiplier" in modules,"missing library root")
    packages=json.loads((HERE/"lake-manifest.json").read_text())["packages"]
    require([p["rev"] for p in packages if p["name"]=="mathlib"]==[PIN],"Mathlib revision")
    require([(p["name"],p["dir"]) for p in packages if p["type"]=="path"]==[("rect","../wb_rect_kernel"),("schmidt","../wb_rect_kernel/schmidt")],
            "expected both frozen path dependencies")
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
        replay=command("lake","env","leanchecker","--verbose","Multiplier")
        print(replay.strip())
        rechecked=re.findall(r"^replaying ([\w.]+)\s*$",replay,re.M)
        require(sorted(rechecked)==modules,"incomplete kernel replay")
        print("KERNEL REPLAY",len(rechecked),"modules")

    frozen_parent()
    require(before==inputs(),"input changed while checking")
    if "--axioms-only" not in sys.argv:print("leanchecker EXIT 0",flush=True)


if __name__=="__main__":
    main()

