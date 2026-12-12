"""Exact triangle supplied as an untrusted witness. The kernel checks the recurrence."""
from pathlib import Path
import tri
from math import factorial,comb
root=Path.cwd()
def simpler(N):
    g=tri.triangle(N)
    with (root/'TableData.lean').open('w') as f:
        f.write("""import PlusFour.Table

/-! Automatically generated exact values. All rows are checked. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace PlusFour.Values

def addRow (n : ℕ) (L : Triangle) :=
  (List.range (n+2)).map (fun k => nextG (lookup n L) (n+1-k) k)

theorem addRow_ok (n : ℕ) {P : Triangle} {r : List ℤ}
    (h : triangle n = P) (he : addRow n P = r) :
    triangle (n+1) = r::P := by
  rw [triangle,h,← he]
  rfl

""")
        for d in range(N+1):
            f.write(f'def r{d} : List ℤ := [\n  '+',\n  '.join(str(g[d-k,k]) for k in range(d+1))+']\n')
            if d==0:f.write('def p0 : Triangle := [r0]\ntheorem h0 : triangle 0 = p0 := by decide +kernel\n\n')
            else:
                f.write(f'def p{d} : Triangle := r{d} :: p{d-1}\n')
                f.write(f'theorem h{d} : triangle {d} = p{d} :=\n  addRow_ok {d-1} (r := r{d}) h{d-1} (by decide +kernel)\n\n')
        f.write('end PlusFour.Values\n')
if __name__=='__main__':simpler(93)

