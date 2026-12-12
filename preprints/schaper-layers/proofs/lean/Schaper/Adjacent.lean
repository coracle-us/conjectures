import Schaper.Layers
/-! # Two adjacent runs of length p
We transfer one box at a time from the longest row class.
-/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
noncomputable section
namespace Schaper


local notation "U" => headD 3 3
local notation "V" => headD 3 2
lemma last_cell :
    pderiv (2,2) U = V ∧ pderiv (2,2) V = 0 := by
  rw [head_full, Matrix.det_fin_three,headD,dite_eq_left (by decide : 2 ≤ 3),
    cut,Matrix.det_fin_two]
  norm_num [gen,pderiv_mul,pderiv_X, Pi.single_apply, Fin.ext_iff]


lemma transfer_one (a b : ℕ) (M : Table 3) :
    pair (M + Finsupp.single (2,2) 1) (U^(a+1)*V^b) =
    ((a+1:ℕ):ℤ) * pair M (U^a * V^(b+1)) := by
  rw [pair_diff,pderiv_mul,pderiv_pow,pderiv_pow,last_cell.1,last_cell.2,
    mul_zero,mul_zero,add_zero,Nat.add_sub_cancel,pow_succ' V]
  have he : ((a+1:ℕ):ZPoly 3) * U^a * V * V^b =
      C ((a+1:ℕ):ℤ) * (U^a * (V * V^b)) := by rw [map_natCast];ring
  rw [he,pair,pair,coeff_C_mul];ring

theorem adjacent {p : ℕ} [hp : Fact p.Prime] (ho : 2 < p) :
    Bound p 3 (run p 3 ++ run p 2) := by
  have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out)
  have hh : Depth p 3 (headD 2 2 ^ (2*p)) := by simpa [run] using thick (p:=p) 2
  have hd : ∀ b a : ℕ, 1 ≤ b → b ≤ p → a+b = 2*p →
      ∀ M : Table 3, p ≤ M (2,2)+b → (p:ℤ)^3 ∣ pair M (U^a * V^b) := by
    intro b
    induction b with
    | zero => intros; omega
    | succ b ih =>
      intro a hb hb' ha M hm
      have e := transfer_one a b M
      by_cases hz : b=0
      · subst b
        let N := M + Finsupp.single (2,2) 1
        have h4 : (p:ℤ) * (p:ℤ)^3 ∣ pair N (U^(2*p)) := by
          have q : p ≤ N (2,2) := by simpa [N] using hm
          have hw : (p:ℤ) ∣ ∏ j, ((N (2,j))! : ℤ) := by
            exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.out.pos q))
              (dvd_prod_of_mem _ (mem_univ _))
          rw [head_full] at hh ⊢
          exact any_row hh N 2 hw
        rw [←ha] at h4
        change (p:ℤ) * (p:ℤ)^3 ∣ pair (M + Finsupp.single (2,2) 1) (U^(a+1)) at h4
        rw [pow_zero,mul_one] at e
        rw [e,show ((a+1:ℕ):ℤ) = p * 2 by omega,mul_assoc,
          mul_dvd_mul_iff_left pp.ne_zero] at h4
        exact pp.pow_dvd_of_dvd_mul_left _ (Int.natCast_dvd_natCast.not.mpr
          (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) ho)) h4
      · have h := ih (a+1) (by omega) (by omega) (by omega)
          (M + Finsupp.single (2,2) 1) (by simp;omega)
        rw [e] at h
        apply pp.pow_dvd_of_dvd_mul_left _ _ h
        rw [Int.natCast_dvd_natCast]
        have hq : a+1=p+(a+1-p) := by omega
        rw [hq,Nat.dvd_add_right (dvd_refl _)]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  refine Bound.of_at (n:=3) (by simp [run];omega) ?_
  intro M; simpa [run] using hd p p (by omega) le_rfl (by omega) M (by omega)
end Schaper
end
