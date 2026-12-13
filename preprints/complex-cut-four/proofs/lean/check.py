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
    return sorted([*HERE.glob("*.lean"),*(HERE/"CutFour").rglob("*.lean")])


def inputs():
    return {str(p.relative_to(HERE)):hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(sources()+[HERE/n for n in ("check.py","lakefile.toml","lake-manifest.json","lean-toolchain")])}


AXIOMS="""
import CutFour

#print CutShort.Paired
#print CutShort.phase
#print CutShort.atoms
#print CutShort.ordinaryAtoms
#print CutFour.pick
#print CutFour.project
#print CutFour.Sparse
#print CutFour.Contact
#print CutFour.feasible
#print CutFour.cut
#print CutFour.atom
#print CutFour.B₁
#print CutFour.front
#print CutFour.Moment
#print CutFour.lifting
#print CutFour.HasSymbol
#print CutExample.H
#print CutExample.A
#print CutExample.T
#print CutExample.pick
#print CutExample.vertex
#print CutFlat.X
#print CutFlat.atom
#print CutFlat.Represents
#print CutFlat.first
#print CutFlat.Difference
#print CutFlat.HomDifference
#print CutFlat.homFirst
#print CutDisks.Completes
#print CutDisks.raw
#print CutDisks.cycle
#print CutNoise.minor
#print CutPauli.o
#print CutTorus.Brahmagupta
#print CutTorus.areaTest
#print CutTorus.Test
#print CutLever.solver
#print CutLever.cost
#print CutTorus.weight
#print CutTorus.UnitPhase
#print CutTorus.edge
#print CutTorus.mates
#print CutTorus.value
#print CutTorus.FourTerms
#print CutTorus.ThreeTerms
#print CutTorus.Supported
#print CutTorus.signed
#print CutTorus.Straddles
#print CutNoise.lam
#print CutNoise.shift
#print CutTorus.equi
#print CutTorus.vis
#print CutTorus.mix
#print CutTorus.includes
#print CutSic.H
#print CutSic.M
#print CutSic.rad
#print CutSic.F
#print CutSic.path
#print CutSic.score
#print CutSic.vertex
#print CutTorus.Domination
#print CutTorus.SharpPair
#print CutTorus.TetrahedralPair
#print CutTorus.link
#print CutTorus.BoxIncludes
#check CutShort.ordinary
#print axioms CutShort.ordinary
#check CutShort.short
#print axioms CutShort.short
#check CutShort.two
#print axioms CutShort.two
#check CutShort.paired_contact
#print axioms CutShort.paired_contact
#check CutContact.supported_connected
#print axioms CutContact.supported_connected
#check CutContact.contact
#print axioms CutContact.contact
#check CutContact.Sharp.rank_two_fails
#print axioms CutContact.Sharp.rank_two_fails
#check CutSlater.positive_extension
#print axioms CutSlater.positive_extension
#check CutSlater.zero_mul
#print axioms CutSlater.zero_mul
#check CutFour.omitted
#print axioms CutFour.omitted
#check CutFour.optimal_contact
#print axioms CutFour.optimal_contact
#check CutFour.dual
#print axioms CutFour.dual
#check CutFour.optimal_atom
#print axioms CutFour.optimal_atom
#check CutFour.paired_exact
#print axioms CutFour.paired_exact
#check CutFour.moment_of_paired
#print axioms CutFour.moment_of_paired
#check CutFour.paired_of_moment
#print axioms CutFour.paired_of_moment
#check CutFour.conjecture_one
#print axioms CutFour.conjecture_one
#check CutFour.moment_iff_symbol
#print axioms CutFour.moment_iff_symbol
#check CutFour.lift_iff
#print axioms CutFour.lift_iff
#check CutFour.minimum_sos
#print axioms CutFour.minimum_sos
#check CutFour.nonnegative_iff_sos
#print axioms CutFour.nonnegative_iff_sos
#check CutExample.rank_four_extreme
#print axioms CutExample.rank_four_extreme
#check CutExample.rank_three_bound_false
#print axioms CutExample.rank_three_bound_false
#check CutExample.no_phase_in_range
#print axioms CutExample.no_phase_in_range
#check CutExample.different_lifts
#print axioms CutExample.different_lifts
#check CutFlat.counterexample
#print axioms CutFlat.counterexample
#check CutFlat.no_rank_preserving
#print axioms CutFlat.no_rank_preserving
#check CutFlat.least_length
#print axioms CutFlat.least_length
#check CutFlat.extension_not_flat
#print axioms CutFlat.extension_not_flat
#check CutFlat.least_extension_rank
#print axioms CutFlat.least_extension_rank
#check CutFlat.least_homogeneous_rank
#print axioms CutFlat.least_homogeneous_rank
#check CutDisks.cut_iff
#print axioms CutDisks.cut_iff
#check CutDisks.disks_iff
#print axioms CutDisks.disks_iff
#check CutDisks.disks_pd_iff
#print axioms CutDisks.disks_pd_iff
#check CutDisks.degenerate
#print axioms CutDisks.degenerate
#check CutDisks.boundary_rank
#print axioms CutDisks.boundary_rank
#check CutDisks.boundary_unique
#print axioms CutDisks.boundary_unique
#check CutDisks.tangent_unique
#print axioms CutDisks.tangent_unique
#check CutTorus.link_modulus
#print axioms CutTorus.link_modulus
#check CutTorus.scalar_iff
#print axioms CutTorus.scalar_iff
#check CutTorus.membership
#print axioms CutTorus.membership
#check CutPauli.orientation_average
#print axioms CutPauli.orientation_average
#check CutPauli.positive_two_phase
#print axioms CutPauli.positive_two_phase
#check CutPauli.orientation_zero_of_two_phase
#print axioms CutPauli.orientation_zero_of_two_phase
#check CutLever.sub_psd_iff
#print axioms CutLever.sub_psd_iff
#check CutLever.sub_rank_add_one
#print axioms CutLever.sub_rank_add_one
#check CutLever.cost_sum
#print axioms CutLever.cost_sum
#check CutLever.sub_pair
#print axioms CutLever.sub_pair
#check CutPolygon.disconnected_iff
#print axioms CutPolygon.disconnected_iff
#check CutDominance.no_fixed_shortest
#print axioms CutDominance.no_fixed_shortest
#check CutTorus.mates_connected
#print axioms CutTorus.mates_connected
#check CutTorus.maximal
#print axioms CutTorus.maximal
#check CutTorus.orientation_zero
#print axioms CutTorus.orientation_zero
#check CutTorus.four_of_zero
#print axioms CutTorus.four_of_zero
#check CutTorus.four_iff
#print axioms CutTorus.four_iff
#check CutTorus.rank_three_test
#print axioms CutTorus.rank_three_test
#check CutTorus.length_three_iff
#print axioms CutTorus.length_three_iff
#check CutTorus.length_three_connected
#print axioms CutTorus.length_three_connected
#check CutNoise.bloch_realization
#print axioms CutNoise.bloch_realization
#check CutNoise.contrasts
#print axioms CutNoise.contrasts
#check CutNoise.radius
#print axioms CutNoise.radius
#check CutTorus.low_hull
#print axioms CutTorus.low_hull
#check CutTorus.weighted_shift
#print axioms CutTorus.weighted_shift
#check CutTorus.universal
#print axioms CutTorus.universal
#check CutSic.tetrahedral_line
#print axioms CutSic.tetrahedral_line
#check CutSic.classification
#print axioms CutSic.classification
#check CutSic.path_hasDerivAt
#print axioms CutSic.path_hasDerivAt
#check CutSic.negative_near_zero
#print axioms CutSic.negative_near_zero
#check CutSic.nonzero_segment
#print axioms CutSic.nonzero_segment
#check CutTorus.sharp
#print axioms CutTorus.sharp
#check CutTorus.exact_interval
#print axioms CutTorus.exact_interval
#check CutTorus.tetra_equiv
#print axioms CutTorus.tetra_equiv
#check CutTorus.classified
#print axioms CutTorus.classified
#check CutSic.support_sos
#print axioms CutSic.support_sos
#check CutSic.phase_equality
#print axioms CutSic.phase_equality
#check CutSic.vertex_average
#print axioms CutSic.vertex_average
#check CutSic.hollow_ratio
#print axioms CutSic.hollow_ratio
#check CutSic.correlation_equality
#print axioms CutSic.correlation_equality
#check CutSic.vertices_independent
#print axioms CutSic.vertices_independent
#check CutSic.phase_face
#print axioms CutSic.phase_face
#check CutSic.M_half_weights
#print axioms CutSic.M_half_weights
#check CutSic.normal_ray_iff
#print axioms CutSic.normal_ray_iff
#check CutSic.sharp_direction_iff
#print axioms CutSic.sharp_direction_iff
#check CutTorus.optimal_domination
#print axioms CutTorus.optimal_domination
#check CutTorus.sharp_pair_iff
#print axioms CutTorus.sharp_pair_iff
#check CutTorus.corner_link
#print axioms CutTorus.corner_link
#check CutTorus.corner_estimate
#print axioms CutTorus.corner_estimate
#check CutTorus.completion_no_psd
#print axioms CutTorus.completion_no_psd
#check CutTorus.half_completion
#print axioms CutTorus.half_completion
#check CutTorus.half_mem
#print axioms CutTorus.half_mem
#check CutTorus.product_mem
#print axioms CutTorus.product_mem
#check CutTorus.sharp_box
#print axioms CutTorus.sharp_box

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
    require("CutFour" in modules,"missing library root")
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
        replay=command("lake","env","leanchecker","--verbose","CutFour")
        print(replay.strip())
        rechecked=re.findall(r"^replaying ([\w.]+)\s*$",replay,re.M)
        require(sorted(rechecked)==modules,"incomplete kernel replay")
        print("KERNEL REPLAY",len(rechecked),"modules")

    require(before==inputs(),"input changed while checking")
    if "--axioms-only" not in sys.argv:print("leanchecker EXIT 0",flush=True)


if __name__=="__main__":
    main()


