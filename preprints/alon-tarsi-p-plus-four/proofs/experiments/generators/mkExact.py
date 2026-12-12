from pathlib import Path
from digits import coeffs,compute_B,digit
root=Path.cwd()
P=coeffs(93)
primes=[5,7,11,47,53,61,73,89]
def generate():
    with (root/'Exact.lean').open('w') as f:
        f.write("""import PlusFour.TableData
import PlusFour.Eval

/-! The final arithmetic certificates. Every integer is checked by the kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace PlusFour
open Values

theorem evaluated (n : ℕ) (hn : n ≤ 93) : run rows n vacuum = evaluate (lookup 93 p93) n := by
  have h := triangle_ok 93
  rw [h93] at h
  exact eval_run h hn

""")
        for p in primes:
            n=p+4
            f.write(f'''theorem exact{n} : run rows {n} vacuum =
    ({compute_B(n,P)} : ℤ) := by
  rw [evaluated {n} (by decide)]
  decide +kernel

''')
        f.write('end PlusFour\n')
    with (root/'Result.lean').open('w') as f:
        f.write("""import PlusFour.Exact

/-!
# The five orders

AT uses row and column signs of unipotent Latin squares whose first
row is in order. Its diagonal symbol is automatically 0. The nonzero
congruences below are modulo the square of the indicated prime.
-/
set_option autoImplicit false
namespace PlusFour

theorem B_computable (n : ℕ) : B 3 n = fastB n := by
  rw [B_small,← rows,fastB_correct]

theorem plus_four_criterion {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    96 * AT (p+4) ≡ (-1:ℤ)^((p+4)*(p+3)/2) * fastB (p+4) [ZMOD (p:ℤ)^2] := by
  rw [← B_computable]
  exact four_digit hp h5

private theorem use_exact {p : ℕ} {b u c : ℤ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hb : run rows (p+4) vacuum = b)
    (hu : u * 96 ≡ 1 [ZMOD (p:ℤ)^2])
    (hc : u * ((-1:ℤ)^((p+4)*(p+3)/2) * b) ≡ c [ZMOD (p:ℤ)^2]) :
    AT (p+4) ≡ c [ZMOD (p:ℤ)^2] := by
  have h := (four_digit hp h5).mul_left u
  rw [B_small, ← rows, hb, ← mul_assoc] at h
  have hh := (hu.mul_right (AT (p+4))).symm.trans (h.trans hc)
  rw [one_mul] at hh
  exact hh

""")
        for p in primes:
            n=p+4
            c=p*digit(p,P)[1]
            u=pow(96,-1,p*p)
            f.write(f'''theorem residue{n} : AT {n} ≡ {c} [ZMOD ({p}:ℤ)^2] :=
  use_exact (p := {p}) (u := {u}) (by decide) (by decide) exact{n}
    (by decide +kernel) (by decide +kernel)

''')
            if p>=47:
                f.write(f'''theorem nonzero{n} : AT {n} ≠ 0 := by
  intro h
  have hh := residue{n}
  rw [h] at hh
  exact (by decide : ¬ (0 : ℤ) ≡ {c} [ZMOD ({p}:ℤ)^2]) hh

''')
        f.write("""theorem five_orders :
    AT 51 ≠ 0 ∧ AT 57 ≠ 0 ∧ AT 65 ≠ 0 ∧ AT 77 ≠ 0 ∧ AT 93 ≠ 0 :=
  ⟨nonzero51,nonzero57,nonzero65,nonzero77,nonzero93⟩

end PlusFour
""")
if __name__=='__main__':generate()
