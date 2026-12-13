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
    return sorted([*HERE.glob("*.lean"),*(HERE/"PhaseOne").rglob("*.lean")])


def inputs():
    return {str(p.relative_to(HERE)):hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(sources()+[HERE/n for n in ("check.py","lakefile.toml","lake-manifest.json","lean-toolchain")])}


AXIOMS="""
import PhaseOne

#print PhaseOne.Low
#print PhaseOne.space
#print PhaseOne.Long
#print PhaseOne.wave
#print PhaseOne.turn
#print PhaseOne.step
#print PhaseOne.build
#print PhaseOne.pulse
#print PhaseOne.Admissible
#check PhaseOne.binomial_solution
#check PhaseOne.multiplicity_at_one
#check PhaseOne.pulse_obstruction
#check PhaseOne.upper_bound
#check PhaseOne.multiplicity_upper
#check PhaseOne.optimal_order
#print axioms PhaseOne.Low.front_drop
#print axioms PhaseOne.Low.back_drop
#print axioms PhaseOne.Low.split
#print axioms PhaseOne.joint_identity
#print axioms PhaseOne.trace_bound
#print axioms PhaseOne.diff_bound
#print axioms PhaseOne.all_points
#print axioms PhaseOne.point_norm
#print axioms PhaseOne.quarter_bound
#print axioms PhaseOne.mirror_bound
#print axioms PhaseOne.err_lip
#print axioms PhaseOne.step_le
#print axioms PhaseOne.step_lip
#print axioms PhaseOne.solve
#print axioms PhaseOne.moment_zero
#print axioms PhaseOne.binomial_solution
#print axioms PhaseOne.multiplicity_at_one
#print axioms PhaseOne.pulse_obstruction
#print axioms PhaseOne.upper_bound
#print axioms PhaseOne.multiplicity_upper
#print axioms PhaseOne.optimal_order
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
    require("PhaseOne" in modules,"missing library root")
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
        replay=command("lake","env","leanchecker","--verbose","PhaseOne")
        print(replay.strip())
        rechecked=re.findall(r"^replaying ([\w.]+)\s*$",replay,re.M)
        require(sorted(rechecked)==modules,"incomplete kernel replay")
        print("KERNEL REPLAY",len(rechecked),"modules")

    require(before==inputs(),"input changed while checking")
    if "--axioms-only" not in sys.argv:print("leanchecker EXIT 0",flush=True)


if __name__=="__main__":
    main()

