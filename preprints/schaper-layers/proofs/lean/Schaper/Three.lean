import Schaper.Capelli
/-! # The signed third derivatives of the width-four flag -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
noncomputable section
namespace Schaper

variable {n : ℕ}
theorem pencil {F R : ZPoly (n+1)} {f r : Fin (n+1) → ℤ}
    (hf : Semi F f) (hr : Semi R r)
    (i j : Fin (n+1)) (A B G T : ℤ)
    (hy : ∀ l : Fin (n+1),
      eigen (wt (n+1) (n+1) + (f+r)) l.succAbove =
      T * (A - B * (f+r) l - G * f l)) :
    op (co i j) (headD (n+1) (n+1) * (F*R)) =
      C T * (C A * (X (i,j) * (F*R)) - C B * raise i j (F*R) -
        C G * (raise i j F * R)) := by
  have hp := (semi_head (Nat.le_refl (n+1))).mul (hf.mul hr)
  apply mul_left_cancel₀ (full_ne (n+1))
  apply sub_eq_zero.mp
  apply test_triangular
  intro L U hl hu
  have ha : along L U i j (fun l => eigen (wt (n+1) (n+1) + (f+r)) l.succAbove) =
       T * (A * (L*U) i j - B * along L U i j (f+r) - G * along L U i j f) := by
    simp only [along,hy,Matrix.mul_apply, mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun l _ => by ring
  rw [map_sub,map_mul,at_full,co_formula hp L U hl hu,ha]
  simp only [map_mul,map_sub,at_full,atX,atC,along_weight (hf.mul hr) L U hl hu,
    along_weight hf L U hl hu]
  ring

lemma four_weights (a b c : ℕ) (l : Fin 4) :
    let A : ℤ := a+1
    let N : ℤ := A+b+c
    let f := b • wt 4 3
    let r := a • wt 4 4 + c • wt 4 2
    eigen (wt 4 4 + (f+r)) l.succAbove =
      (N+2) * (((N+1)*(A+b)+A*a) - A * (f+r) l - (N+1-A) * f l) := by
  fin_cases l <;> norm_num [eigen,Fin.prod_univ_succ,Fin.succAbove,wt] <;> ring

local notation "D₄" => headD 4 4
local notation "D₃" => headD 4 3
local notation "D₂" => headD 4 2

theorem signed_third (a b c : ℕ) (i j : Fin 4) :
    let A : ℤ := a+1
    let N : ℤ := A+b+c
    let F := D₃^b
    let R := D₄^a * D₂^c
    op (co i j) (D₄ * (F*R)) =
      C (N+2) * (C ((N+1)*(A+b)+A*a) * (X (i,j)*(F*R))
       - C A * raise i j (F*R) - C (N+1-A) * (raise i j F * R)) :=
  pencil ((semi_head (by decide : 3 ≤ 4)).pow b)
    (((semi_head (by decide : 4 ≤ 4)).pow a).mul ((semi_head (by decide : 2 ≤ 4)).pow c))
    i j _ _ _ _ (four_weights a b c)

lemma full_two (a b : ℕ) :
    op (headD 2 2) (headD 2 2 * (headD 2 2^a * headD 2 1^b)) =
    C (((a:ℤ)+b+2)*(a+1)) * (headD 2 2^a * headD 2 1^b) := by
  have h := full_lower _ ((semi_head (le_refl 2)).mul
    (((semi_head (le_refl 2)).pow a).mul ((semi_head (by decide : 1 ≤ 2)).pow b)))
  rw [h]
  congr 2
  norm_num [eigen,Fin.prod_univ_succ,wt]
  ring

lemma full_three (a b c : ℕ) :
    op (headD 3 3) (headD 3 3 * (headD 3 3^a * headD 3 2^b * headD 3 1^c)) =
    C (((a:ℤ)+b+c+3)*(a+b+2)*(a+1)) * (headD 3 3^a * headD 3 2^b * headD 3 1^c) := by
  have h := full_lower _ ((semi_head (le_refl 3)).mul
    ((((semi_head (le_refl 3)).pow a).mul ((semi_head (by decide : 2 ≤ 3)).pow b)).mul
      ((semi_head (by decide : 1 ≤ 3)).pow c)))
  rw [h]
  congr 2
  norm_num [eigen,Fin.prod_univ_succ,wt]
  ring
end Schaper
end
