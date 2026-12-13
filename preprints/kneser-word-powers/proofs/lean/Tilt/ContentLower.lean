import Tilt.Expansion
set_option autoImplicit false
noncomputable section
namespace Tilt.Kneser
open Finset Equiv

variable {I : Type} [Fintype I] [DecidableEq I] {a t p r m : ℕ}


variable {g : ℕ}

def good (g t r : ℕ) := ∀ j, 1 ≤ j → j ≤ r → g ∣ (t+j).choose j

lemma gcd_good : good (baseGcd t r) t r := fun _ hj h => gcd_dvd (mem_Icc.mpr ⟨hj,h⟩)

lemma gcd_pos (hr : 0<r) : 0 < baseGcd t r := by
  apply Nat.pos_of_ne_zero
  apply gcd_ne_zero_iff.mpr
  exact ⟨1,mem_Icc.mpr ⟨le_rfl,hr⟩,Nat.ne_of_gt (Nat.choose_pos (by omega))⟩

lemma good.coeff_dvd (hg : good g t r) {j : ℕ} (h : j < r) : (g:ℤ) ∣ coeff t r j :=
  dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (hg _ (by omega) (by omega))) _

lemma sum_step (n : Fintype.card I=t+2*r) (x : Bin I) (hx : #(fiber x 1)=r)
    (R : Finset I) (hr : R.card < r) {D : ℤ} (hc : D ∣ coeff t r R.card)
    (h : ∀ Q, Q ⊆ R → (g:ℤ)^m ∣ walk r (inc Q) m x) :
    D * (g:ℤ)^m ∣ walk r (inc R) (m+1) x := by
  rw [inc_walk n x hx R hr.le]
  apply mul_dvd_mul hc
  exact dvd_sum fun Q hQ => dvd_mul_of_dvd_right (h Q (mem_powerset.mp hQ)) _

lemma lower_inc (n : Fintype.card I=t+2*r) (hg : good g t r)
    (x : Bin I) (hx : #(fiber x 1)=r) (R : Finset I) (hr : R.card < r) :
    (g:ℤ)^m ∣ walk r (inc R) m x := by
  induction m generalizing R with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    exact sum_step n x hx R hr (hg.coeff_dvd hr) (fun Q hQ =>
       ih Q (lt_of_le_of_lt (card_le_card hQ) hr))

lemma lower_col (n : Fintype.card I=t+2*r) (hg : good g t r)
    (x : Bin I) (hx : #(fiber x 1)=r) (R : Finset I) (hr : R.card = r) :
    (g:ℤ)^m ∣ walk r (inc R) (m+1) x - walk r (inc R) m x := by
  rw [column n x hx R hr]
  apply dvd_mul_of_dvd_right
  apply dvd_sum
  intro Q hQ
  have hh : Q ⊂ R := Finset.ssubset_iff_subset_ne.mpr
    ⟨mem_powerset.mp (mem_erase.mp hQ).2, (mem_erase.mp hQ).1⟩
  exact dvd_mul_of_dvd_right (lower_inc n hg x hx Q ((card_lt_card hh).trans_eq hr)) _

lemma lower_content (hg : good g t r) : rung ((g:ℤ)^m) t r m := by
  intro I _ _ n F x hx
  rw [columns x hx,columns (m:=m) x hx F,←sum_sub_distrib]
  apply dvd_sum
  intro y hy
  rw [←mul_sub]
  exact dvd_mul_of_dvd_right (lower_col n hg x hx _ (mem_filter.mp hy).2) _

lemma descend {D : ℤ} {j : ℕ} (h : rung D t r m) (hj : j ≤ r) : rung D t j m := by
  have ih (k : ℕ) : rung D t (j+k) m → rung D t j m := by
    induction k with
    | zero => exact id
    | succ k hk => exact fun g => hk (lower g)
  apply ih (r-j)
  rw [Nat.add_sub_of_le hj]
  exact h
end Tilt.Kneser
