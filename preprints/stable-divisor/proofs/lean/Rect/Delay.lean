/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.Penalty

/-!
# Delaying stabilization with one larger multiplicity

For r=b+(l+1)(p−1), 1≤b<p and l≥1 use the chain
p+b, p−1,...,p−1, p−2. Only the first residual factorial has a p-factor.
Its denominator factorials skip the first stable term; the numerator
factorials skip the last.
-/

open Finset AlonTarsiConstants
open scoped Nat
noncomputable section
namespace Rect

variable {p b l r s m : ℕ} [hp : Fact p.Prime]

def late (p b l j : ℕ) := if j = l then p-2 else levels p (p+b) j

lemma late_partial (p b : ℕ) {j l : ℕ} (hj : j < l) :
    totalTo (late p b l) (j+1) = p+b+j*(p-1) := by
  rw [←total_levels]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  exact ite_eq_right (by omega)

lemma late_total (hl : 0 < l) (b : ℕ) :
    totalTo (late p b l) (l+1) = b+(l+1)*(p-1) := by
  have hp1 := hp.out.one_lt
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  rw [total_succ,late_partial _ _ (by omega : k < k+1),
    show late p b (k+1) (k+1) = p-2 by simp [late],Nat.succ_mul,Nat.succ_mul]
  omega

lemma late_fees (hl : 0 < l) (hb : b < p) (m : ℕ) :
    padicValNat p (fees m (l+1) (late p b l)) = m := by
  have hp1 := hp.out.one_lt
  have hh : padicValNat p (p+b)! = 1 := by
    have H := padicValNat_factorial_mul_add 1 hb
    rw [padicValNat_factorial_mul] at H
    simpa using H
  have hz : ∀ i, padicValNat p (late p b l (i+1))! = 0 := by
    intro i
    apply fac_small
    simp only [late,levels,Nat.add_one_ne_zero,ite_false]
    split <;> omega
  rw [val_fees,sum_range_succ']
  simp [hz,show late p b l 0 = p+b by simp [late,levels,hl.ne],hh]

theorem late_value (hl : 0 < l) (hb₀ : 0 < b) (hb : b < p)
    (hr : r = b+(l+1)*(p-1)) (m : ℕ) :
    padicValNat p (witness m l (late p b l)) + (l+1+padicValNat p (l+1)!) =
      stable p r + m := by
  have hp1 := hp.out.one_lt
  let n := late p b l
  have H := val_content p n l
  have hn : totalTo n (l+1) = r := (late_total hl b).trans hr.symm
  rw [hn] at H
  have he : ∑ j ∈ range l, padicValNat p (totalTo n (j+1)+j)! =
      ∑ j ∈ range l, padicValNat p (p*(j+1))! := by
    refine sum_congr rfl fun j hj => ?_
    change padicValNat p (totalTo (late p b l) (j+1)+j)! = _
    rw [late_partial _ _ (mem_range.mp hj),add_assoc,add_back,
      show p+b+p*j=b+p*(j+1) by ring,digit_free _ hb]
  rw [he] at H
  have hlast : padicValNat p (r+l)! = padicValNat p (l+1)! + (l+1) := by
    have h : r+l=(b-1)+p*(l+1) := by rw [← add_back,hr]; omega
    rw [h,digit_free _ (by omega),padicValNat_factorial_mul]
  have HS := stable_row (l+1) b hb
  rw [←hr,sum_range_succ' (fun j => padicValNat p (p*j)!),
    sum_range_succ (fun j => padicValNat p (r+j)!),hlast] at HS
  simp only [mul_zero,Nat.factorial_zero,padicValNat_one_right] at HS
  rw [witness,padicValNat.mul (content_ne _ _) (fees_ne _ _ _), late_fees hl hb]
  unfold n at H
  omega

def onset (p s : ℕ) := s/(p-1) + padicValNat p (s/(p-1))!

theorem necessary (hm : 0 < m)
    (hd : ∀ M : Table m, (p : ℤ)^stable p (s+1) ∣ signed (s+1) M) :
    onset p s ≤ m := by
  have hp1 := hp.out.one_lt
  unfold onset
  generalize ha : s/(p-1) = a
  by_cases ha' : a ≤ 1
  · have hsmall := fac_small (p := p) (x := a) (by omega)
    omega
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have hl : 0 < l := by omega
  let b := s%(p-1)+1
  have hb₀ : 0 < b := Nat.succ_pos _
  have hb : b < p := by
    have := Nat.mod_lt s (by omega : 0 < p-1)
    unfold b
    omega
  have hr : s+1=b+(l+1)*(p-1) := by
    have H := Nat.mod_add_div s (p-1)
    rw [ha,mul_comm] at H
    change s%(p-1)+(l+1)*(p-1)=s at H
    unfold b
    omega
  let w := max m l
  obtain ⟨D,hD⟩ := upper p w l (late p b l) (le_max_right _ _)
  rw [late_total hl b,←hr] at hD
  have HH := late_value hl hb₀ hb hr w
  have H := preserve_width hd (le_max_left m l) D
  by_contra! hh
  apply hD
  apply Dvd.dvd.trans _ H
  apply pow_dvd_pow
  unfold w at HH ⊢
  change l+1+padicValNat p (l+1)! > m at hh
  omega

end Rect
end
