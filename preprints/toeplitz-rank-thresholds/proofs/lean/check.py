"""Build and kernel-check every module, including generated and private names.

Requires Lean 4.33.1, the pinned Mathlib and its cached dependencies.
Use python3 -B check.py, optionally with --fresh-source. The script prints a SHA256 inventory, headline
axiom reports and the complete count per installed project module.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import os,sys,subprocess,re,json,hashlib,shutil,struct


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


FINGERPRINTS={'Cli': (12,
         '828b9dcd2853ad94d4fdd5d76118d5702503c276dcae73e1cabfc48e628f32d5'),
 'LeanSearchClient': (15,
                      'ef6798353d9ca2302bc1204a60c55f3c9f25d39009305661af981d902ae5322c'),
 'Qq': (35, 'c3685fec05af7e6ef792c6025ece70792dd187722e03430788e994a616890627'),
 'aesop': (258,
           'efb174c04d00a3bd4882bc7eb4d8d7b171202d0be3247441dccc74418b83b0a7'),
 'batteries': (290,
               'd2f85476a6cb03e7042e71fb07a8d15e01a6e480ec13e13cfccd21bf42b02247'),
 'importGraph': (56,
                 '29f73da6ef1a3536e0de522e7a13667fb5f70bf4709477ffde48b1040e262585'),
 'mathlib': (9032,
             'c271fbfc2c15efec72a164f58978dcc708ad541a4addd24dca55a4ad9f5b9be8'),
 'plausible': (35,
               'ee2e0aa6812fb1ccc8a2e98659ade51cf70e823398a1b50b7d59697c8dddb766'),
 'proofwidgets': (111,
                  '9f885320dd4e1ba2848bd57e6bd718cbc5a2209101860bbfa5fcdfa0f64fb1a5')}


def check_dependency(path,rev):
    """Check a cached dependency without invoking Git or touching its index."""
    root=path/".git"
    head=(root/"HEAD").read_text().strip()
    if head.startswith("ref: "):
        ref=head[5:]
        item=root/ref
        if item.is_file():
            head=item.read_text().strip()
        else:
            head=next(x.split()[0] for x in (root/"packed-refs").read_text().splitlines()
                      if x.endswith(" "+ref))
    require(head==rev,f"revision mismatch at {path.name}")
    index=(root/"index").read_bytes()
    require(hashlib.sha1(index[:-20]).digest()==index[-20:],f"invalid index {path.name}")
    tag,version,count=struct.unpack_from(">4sII",index)
    require(tag==b"DIRC" and version in (2,3),f"expected a v2/v3 dependency index for {path.name}")
    offset=12
    full=hashlib.sha256()
    for _ in range(count):
        meta=index[offset:offset+62]
        mode=struct.unpack_from(">I",meta,24)[0]
        flags=struct.unpack_from(">H",meta,60)[0]
        begin=offset+62+(2 if flags&0x4000 else 0)
        name=index[begin:index.index(b"\0",begin)]
        offset+=((begin-offset+len(name)+8)//8)*8
        source=path/os.fsdecode(name)
        require(not flags&0x3000 and mode in (0o100755,0o100644,0o120000),source)
        require(source.is_symlink()==(mode==0o120000),source)
        data=os.fsencode(os.readlink(source)) if mode==0o120000 else source.read_bytes()
        blob=hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).digest()
        require(meta[40:60]==blob,f"modified tracked source {source}")
        full.update(meta[24:28]+name+b"\0"+hashlib.sha256(data).digest())
    return count,full.hexdigest()


def sources():
    return sorted([*HERE.glob("*.lean"),*(HERE/"Pencils").rglob("*.lean")])


def inputs():
    return {str(p.relative_to(HERE)):hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(sources()+[HERE/n for n in ("check.py","lakefile.toml","lake-manifest.json","lean-toolchain")])}


AXIOMS="""
import Pencils

#print Pencils.box
#print Pencils.TwoShiftBound
#print Pencils.minor
#print Pencils.picked
#print Pencils.Good
#print Pencils.rect
#print Pencils.east
#print Pencils.north
#print Pencils.Horizontal
#print Pencils.Vertical
#print Pencils.advance
#print Pencils.vanish
#print Pencils.first
#print Pencils.second
#print Pencils.residual

#check Pencils.common_coordinate
#print axioms Pencils.common_coordinate
#check Pencils.double_coordinate
#print axioms Pencils.double_coordinate
#check Pencils.project_lists
#print axioms Pencils.project_lists
#check Pencils.border_coordinates
#print axioms Pencils.border_coordinates
#check Pencils.middle
#print axioms Pencils.middle
#check Pencils.all_zero
#print axioms Pencils.all_zero
#check Pencils.two_monomials
#print axioms Pencils.two_monomials
#check Pencils.advance_apply
#print axioms Pencils.advance_apply
#check Pencils.advance_mem
#print axioms Pencils.advance_mem
#check Pencils.lose_two
#print axioms Pencils.lose_two
#check Pencils.triangular
#print axioms Pencils.triangular
#check Pencils.lower_first
#print axioms Pencils.lower_first
#check Pencils.first_bound
#print axioms Pencils.first_bound
#check Pencils.lower_second
#print axioms Pencils.lower_second
#check Pencils.second_bound
#print axioms Pencils.second_bound
#check Pencils.field_rank_bound
#print axioms Pencils.field_rank_bound
#check Pencils.rank_bound
#print axioms Pencils.rank_bound
#check Pencils.two_shift_bound
#print axioms Pencils.two_shift_bound

#print Pencils.inc
#print Pencils.Short
#print Pencils.Along
#print Pencils.Full
#print Pencils.Hankel
#print Pencils.Shifts
#print Pencils.Below
#print Pencils.Charts
#print Pencils.domain
#print Pencils.corner
#print Pencils.Narrow
#print Pencils.FilterOf
#print Pencils.Moving
#print Pencils.Cuts
#print Pencils.OneRow
#print Pencils.Factors
#print Pencils.GramThreshold
#print Pencils.Grid
#print Pencils.evalReal
#print Pencils.MatrixHankel
#print Pencils.RealAtoms
#check Pencils.charts
#print axioms Pencils.charts
#check Pencils.narrow_pair
#print axioms Pencils.narrow_pair
#check Pencils.narrow_single
#print axioms Pencils.narrow_single
#check Pencils.one_more
#print axioms Pencils.one_more
#check Pencils.FilterOf.preserve
#print axioms Pencils.FilterOf.preserve
#check Pencils.FilterOf.transfer
#print axioms Pencils.FilterOf.transfer
#check Pencils.last_along
#print axioms Pencils.last_along
#check Pencils.choose_filter
#print axioms Pencils.choose_filter
#check Pencils.proper_projection
#print axioms Pencils.proper_projection
#check Pencils.split_off
#print axioms Pencils.split_off
#check Pencils.Cuts.join
#print axioms Pencils.Cuts.join
#check Pencils.gram_threshold
#print axioms Pencils.gram_threshold
#check Pencils.real_atoms
#print axioms Pencils.real_atoms
#check Pencils.real_threshold
#print axioms Pencils.real_threshold

#print Pencils.evalPhase
#print Pencils.MatrixToeplitz
#print Pencils.CircleAtoms
#check Pencils.Cayley.pullback
#print axioms Pencils.Cayley.pullback
#check Pencils.Cayley.transfer_atoms
#print axioms Pencils.Cayley.transfer_atoms
#check Pencils.toeplitz_of_real
#print axioms Pencils.toeplitz_of_real
#check Pencils.toeplitz_threshold
#print axioms Pencils.toeplitz_threshold
#check Pencils.minimum_length
#print axioms Pencils.minimum_length
#check Pencils.phase_independent
#print axioms Pencils.phase_independent
#check Pencils.CircleAtoms.distinct
#print axioms Pencils.CircleAtoms.distinct
#check Pencils.vandermonde_below_threshold
#print axioms Pencils.vandermonde_below_threshold

#print Pencils.RealTerms
#print Pencils.RealSum
#print Pencils.CircleTerms
#print Pencils.CircleSum
#print Pencils.Cayley.equivalence
#print Pencils.Sharp.AtRank
#check Pencils.Cayley.forward_rank
#print axioms Pencils.Cayley.forward_rank
#check Pencils.Cayley.forward_pos_iff
#print axioms Pencils.Cayley.forward_pos_iff
#check Pencils.Cayley.forward_toeplitz_iff
#print axioms Pencils.Cayley.forward_toeplitz_iff
#check Pencils.Cayley.forward_terms_iff
#print axioms Pencils.Cayley.forward_terms_iff
#check Pencils.Cayley.forward_sum_iff
#print axioms Pencils.Cayley.forward_sum_iff
#check Pencils.Cayley.forward_atoms_iff
#print axioms Pencils.Cayley.forward_atoms_iff
#check Pencils.toeplitz_sharp
#print axioms Pencils.toeplitz_sharp
#check Pencils.toeplitz_at_rank
#print axioms Pencils.toeplitz_at_rank
#check Pencils.Sharp.pair_grid
#print axioms Pencils.Sharp.pair_grid
#check Pencils.Sharp.triple_grid
#print axioms Pencils.Sharp.triple_grid
#check Pencils.Sharp.lift_rank
#print axioms Pencils.Sharp.lift_rank
#check Pencils.Sharp.pair_at
#print axioms Pencils.Sharp.pair_at
#check Pencils.Sharp.triple_at
#print axioms Pencils.Sharp.triple_at
#check Pencils.obstruction_in_box
#print axioms Pencils.obstruction_in_box
#check Pencils.obstruction_not_below
#print axioms Pencils.obstruction_not_below
#check Pencils.real_failure_le
#print axioms Pencils.real_failure_le
#check Pencils.real_first_failure
#print axioms Pencils.real_first_failure
#check Pencils.first_failure
#print axioms Pencils.first_failure
#check Pencils.exact_threshold
#print axioms Pencils.exact_threshold
#check Pencils.exact_real_threshold
#print axioms Pencils.exact_real_threshold

#print Pencils.RealInRange
#print Pencils.CircleInRange
#print Pencils.Extreme.DecompositionRay
#check Pencils.Reduction.subtract_rank
#print axioms Pencils.Reduction.subtract_rank
#check Pencils.CircleTerms.rank_le
#print axioms Pencils.CircleTerms.rank_le
#check Pencils.RealTerms.rank_le
#print axioms Pencils.RealTerms.rank_le
#check Pencils.Cayley.forward_range_iff
#print axioms Pencils.Cayley.forward_range_iff
#check Pencils.at_most_first
#print axioms Pencils.at_most_first
#check Pencils.real_at_most_first
#print axioms Pencils.real_at_most_first
#check Pencils.range_test
#print axioms Pencils.range_test
#check Pencils.real_range_test
#print axioms Pencils.real_range_test
#check Pencils.range_test_exact
#print axioms Pencils.range_test_exact
#check Pencils.Extreme.descent
#print axioms Pencils.Extreme.descent
#check Pencils.Extreme.positive_iff_hermitian
#print axioms Pencils.Extreme.positive_iff_hermitian
#check Pencils.Extreme.positive_iff_decomposition
#print axioms Pencils.Extreme.positive_iff_decomposition
#check Pencils.supported_test
#print axioms Pencils.supported_test
#check Pencils.real_supported_test
#print axioms Pencils.real_supported_test
#check Pencils.extreme_iff_failure
#print axioms Pencils.extreme_iff_failure
#check Pencils.real_extreme_iff_failure
#print axioms Pencils.real_extreme_iff_failure
#check Pencils.no_higher_extreme_iff
#print axioms Pencils.no_higher_extreme_iff
#check Pencils.hankel_index
#print axioms Pencils.hankel_index

#print Pencils.Exposure.Certificate
#print Pencils.Exposure.pairing
#print Pencils.Exposure.phaseSOS
#print Pencils.NonSOS.Certificate
#print Pencils.NonSOS.shifted
#print Pencils.BoxGram
#print Pencils.BoxSOS
#print Pencils.PhaseGram
#check Pencils.Exposure.Certificate.fixed_trace
#print axioms Pencils.Exposure.Certificate.fixed_trace
#check Pencils.real_exposed
#print axioms Pencils.real_exposed
#check Pencils.first_exposed
#print axioms Pencils.first_exposed
#check Pencils.NonSOS.gram_iff_sos
#print axioms Pencils.NonSOS.gram_iff_sos
#check Pencils.NonSOS.obstruction
#print axioms Pencils.NonSOS.obstruction
#check Pencils.NonSOS.of_range
#print axioms Pencils.NonSOS.of_range
#check Pencils.NonSOS.Certificate.strict
#print axioms Pencils.NonSOS.Certificate.strict
#check Pencils.NonSOS.Certificate.non_sos
#print axioms Pencils.NonSOS.Certificate.non_sos
#check Pencils.strict_non_sos
#print axioms Pencils.strict_non_sos
#check Pencils.first_separation
#print axioms Pencils.first_separation
#check Pencils.phase_test_of_sum
#print axioms Pencils.phase_test_of_sum
#check Pencils.exact_dual_threshold
#print axioms Pencils.exact_dual_threshold

#print Pencils.binaryValue
#print Pencils.BinaryGram
#print Pencils.BinarySOS
#print Pencils.RealNonSOS.polynomial
#print Pencils.RealNonSOS.SupportedSOS
#print Pencils.RealNonSOS.Certificate
#check Pencils.RealNonSOS.of_range
#print axioms Pencils.RealNonSOS.of_range
#check Pencils.RealNonSOS.Certificate.strict
#print axioms Pencils.RealNonSOS.Certificate.strict
#check Pencils.RealNonSOS.Certificate.symbolic
#print axioms Pencils.RealNonSOS.Certificate.symbolic
#check Pencils.RealNonSOS.midpoint
#print axioms Pencils.RealNonSOS.midpoint
#check Pencils.RealNonSOS.corner
#print axioms Pencils.RealNonSOS.corner
#check Pencils.RealNonSOS.survives
#print axioms Pencils.RealNonSOS.survives
#check Pencils.RealNonSOS.half_weight
#print axioms Pencils.RealNonSOS.half_weight
#check Pencils.RealNonSOS.support_polynomial
#print axioms Pencils.RealNonSOS.support_polynomial
#check Pencils.RealNonSOS.factor_of_weights
#print axioms Pencils.RealNonSOS.factor_of_weights
#check Pencils.RealNonSOS.unrestricted_iff
#print axioms Pencils.RealNonSOS.unrestricted_iff
#check Pencils.RealNonSOS.Certificate.not_sum_sq
#print axioms Pencils.RealNonSOS.Certificate.not_sum_sq
#check Pencils.real_positive_non_sos
#print axioms Pencils.real_positive_non_sos
#check Pencils.positivstellensatz
#print axioms Pencils.positivstellensatz
#check Pencils.binary_test_of_sum
#print axioms Pencils.binary_test_of_sum
#check Pencils.exact_real_dual_threshold
#print axioms Pencils.exact_real_dual_threshold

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
    require("Pencils" in modules,"missing library root")
    packages=json.loads((HERE/"lake-manifest.json").read_text())["packages"]
    require([p["rev"] for p in packages if p["name"]=="mathlib"]==[PIN],"Mathlib revision")
    for dependency in packages:
        name=dependency["name"]
        path=Path(".lake/packages")/name
        require((HERE/path).is_dir(),f"missing locally cached dependency {name}")
        files_count,fingerprint=check_dependency(HERE/path,dependency["rev"])
        require((files_count,fingerprint)==FINGERPRINTS[name],f"dependency tree mismatch: {name}")
        print("DEPENDENCY",name,dependency["rev"],files_count,"tracked entries SHA256",fingerprint)
    for f in files:
        m=BLOCKED.search("".join(uncomment(f.read_text())))
        require(not m,(f.name,m and m.group()))
    print("Clean source scan",len(files),"Lean modules")
    v=command("lake","env","lean","--version")
    print(v.strip())
    require("version 4.33.1," in v and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in v,"expected Lean 4.33.1 at its pinned commit")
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
        replay=command("lake","env","leanchecker","--verbose","Pencils")
        print(replay.strip())
        rechecked=re.findall(r"^replaying ([\w.]+)\s*$",replay,re.M)
        require(sorted(rechecked)==modules,"incomplete kernel replay")
        print("KERNEL REPLAY",len(rechecked),"modules")

    require(before==inputs(),"input changed while checking")
    if "--axioms-only" not in sys.argv:print("leanchecker EXIT 0",flush=True)


if __name__=="__main__":
    main()

