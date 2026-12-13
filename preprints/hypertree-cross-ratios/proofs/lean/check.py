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
    return sorted([*HERE.glob("*.lean"),*(HERE/"Hypertree").rglob("*.lean")])


def inputs():
    return {str(p.relative_to(HERE)):hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(sources()+[HERE/n for n in ("check.py","certificates.py","lakefile.toml","lake-manifest.json","lean-toolchain")])}


AXIOMS="""
import Hypertree

#print Hypertree.Block17.triples
#print Hypertree.Block17.coordinate
#print Hypertree.Block17.columns
#print Hypertree.Block22.triples
#print Hypertree.Block22.coordinate
#print Hypertree.Block22.columns
#print Hypertree.Triple
#print Hypertree.Triple.vertices
#print Hypertree.covered
#print Hypertree.Twice
#print Hypertree.Irreducible
#print Hypertree.Triple.row
#print Hypertree.Triple.diff
#print Hypertree.ExpansionCertificate
#print Hypertree.first
#print Hypertree.second
#print Hypertree.third
#print Hypertree.rows
#print Hypertree.affine
#print Hypertree.Edge
#print Hypertree.Edge.incident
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
#print Hypertree.Block17.X
#print Hypertree.Block17.Y
#print Hypertree.Block17.Z
#print Hypertree.Block17.W
#print Hypertree.Block17.raw
#print Hypertree.Block17.projection
#print Hypertree.Block17.minor
#print Hypertree.Block17.candidate
#print Hypertree.Block17.P
#print Hypertree.Block17.Q

#check Hypertree.Block17.size_three
#check Hypertree.Block17.degree_two
#check Hypertree.Block17.certificate
#check Hypertree.Block22.size_three
#check Hypertree.Block22.degree_two
#check Hypertree.Block22.certificate
#check Hypertree.covered_univ
#check Hypertree.Irreducible.distinct
#check Hypertree.Irreducible.of_proper
#check Hypertree.rows_apply
#check Hypertree.rows_affine
#check Hypertree.affine_zero_diff
#check Hypertree.solve_two
#check Hypertree.ExpansionCertificate.onto
#check Hypertree.ExpansionCertificate.ker
#check Hypertree.ExpansionCertificate.independent
#check Hypertree.ExpansionCertificate.expand
#check Hypertree.ExpansionCertificate.irreducible
#check Hypertree.Block17.irreducible
#check Hypertree.Block22.irreducible
#check Hypertree.Block17.distinct
#check Hypertree.Block22.distinct
#check Hypertree.Balanced.at_label
#check Hypertree.Balanced.total
#check Hypertree.product_zpow
#check Hypertree.Edge.prod_incident
#check Hypertree.Balanced.prod_scalings
#check Hypertree.Equivalent.monomial_eq
#check Hypertree.phi_point
#check Hypertree.SameEdges.image
#check Hypertree.noninjective_of_cross
#check Hypertree.br_ne
#check Hypertree.br_swap
#check Hypertree.br_self
#check Hypertree.Equivalent.refl
#check Hypertree.Equivalent.symm
#check Hypertree.Equivalent.trans
#check Hypertree.point_eq_iff
#check Hypertree.Equivalent.brackets
#check Hypertree.Equivalent.cross_eq
#check Hypertree.point_ne_of_cross
#check Hypertree.Block17.wedge_projection
#check Hypertree.Block17.full
#check Hypertree.Block17.vertices_nonzero
#check Hypertree.Block17.candidate_rational
#check Hypertree.Block17.br_P
#check Hypertree.Block17.br_Q
#check Hypertree.Block17.edge_minors
#check Hypertree.Block17.same
#check Hypertree.Block17.cross_P
#check Hypertree.Block17.cross_Q
#check Hypertree.Block17.mismatch
#check Hypertree.Block17.distinct_points
#check Hypertree.Block17.all_balanced
#check Hypertree.Block17.noninjective
#check Hypertree.Block17.counterexample

#print axioms Hypertree.Block17.size_three
#print axioms Hypertree.Block17.degree_two
#print axioms Hypertree.Block17.certificate
#print axioms Hypertree.Block22.size_three
#print axioms Hypertree.Block22.degree_two
#print axioms Hypertree.Block22.certificate
#print axioms Hypertree.covered_univ
#print axioms Hypertree.Irreducible.distinct
#print axioms Hypertree.Irreducible.of_proper
#print axioms Hypertree.rows_apply
#print axioms Hypertree.rows_affine
#print axioms Hypertree.affine_zero_diff
#print axioms Hypertree.solve_two
#print axioms Hypertree.ExpansionCertificate.onto
#print axioms Hypertree.ExpansionCertificate.ker
#print axioms Hypertree.ExpansionCertificate.independent
#print axioms Hypertree.ExpansionCertificate.expand
#print axioms Hypertree.ExpansionCertificate.irreducible
#print axioms Hypertree.Block17.irreducible
#print axioms Hypertree.Block22.irreducible
#print axioms Hypertree.Block17.distinct
#print axioms Hypertree.Block22.distinct
#print axioms Hypertree.Balanced.at_label
#print axioms Hypertree.Balanced.total
#print axioms Hypertree.product_zpow
#print axioms Hypertree.Edge.prod_incident
#print axioms Hypertree.Balanced.prod_scalings
#print axioms Hypertree.Equivalent.monomial_eq
#print axioms Hypertree.phi_point
#print axioms Hypertree.SameEdges.image
#print axioms Hypertree.noninjective_of_cross
#print axioms Hypertree.br_ne
#print axioms Hypertree.br_swap
#print axioms Hypertree.br_self
#print axioms Hypertree.Equivalent.refl
#print axioms Hypertree.Equivalent.symm
#print axioms Hypertree.Equivalent.trans
#print axioms Hypertree.point_eq_iff
#print axioms Hypertree.Equivalent.brackets
#print axioms Hypertree.Equivalent.cross_eq
#print axioms Hypertree.point_ne_of_cross
#print axioms Hypertree.Block17.wedge_projection
#print axioms Hypertree.Block17.full
#print axioms Hypertree.Block17.vertices_nonzero
#print axioms Hypertree.Block17.candidate_rational
#print axioms Hypertree.Block17.br_P
#print axioms Hypertree.Block17.br_Q
#print axioms Hypertree.Block17.edge_minors
#print axioms Hypertree.Block17.same
#print axioms Hypertree.Block17.cross_P
#print axioms Hypertree.Block17.cross_Q
#print axioms Hypertree.Block17.mismatch
#print axioms Hypertree.Block17.distinct_points
#print axioms Hypertree.Block17.all_balanced
#print axioms Hypertree.Block17.noninjective
#print axioms Hypertree.Block17.counterexample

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
    require("Hypertree" in modules,"missing library root")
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
    print(command(sys.executable,"-B","certificates.py").strip(),flush=True)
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
        replay=command("lake","env","leanchecker","--verbose","Hypertree")
        print(replay.strip())
        rechecked=re.findall(r"^replaying ([\w.]+)\s*$",replay,re.M)
        require(sorted(rechecked)==modules,"incomplete kernel replay")
        print("KERNEL REPLAY",len(rechecked),"modules")

    require(before==inputs(),"input changed while checking")
    if "--axioms-only" not in sys.argv:print("leanchecker EXIT 0",flush=True)


if __name__=="__main__":
    main()

