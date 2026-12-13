import Terraces.Ideals
/-! The loss in the number of residual bundles pays for exceptional factors. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Terraces
open Finset Equiv Polynomial AlonTarsiOrders Voltage
open Rotation (routes jet)


variable {p a m r s u v h b t : ℕ}

lemma packet_expand (p r : ℕ) :
    packet p ^ r ≤ ⨆ b : ℕ, ⨆ _ : b ≤ r, term p (r-b) (r-b+p*b) := by
  induction r with
  | zero =>
    refine le_iSup_of_le 0 (le_iSup_of_le le_rfl ?_)
    simp [term]
  | succ r ih =>
    have H : packet p = term p 1 1 ⊔ term p 0 p := by simp [packet,term]
    rw [pow_succ]
    refine (Ideal.mul_mono ih (le_of_eq H)).trans ?_
    rw [Ideal.iSup_mul]
    apply iSup_le; intro b
    rw [Ideal.iSup_mul]
    apply iSup_le; intro hb
    rw [Ideal.mul_sup,term_mul,term_mul]
    refine sup_le (le_iSup_of_le b (le_iSup_of_le (by omega : b ≤ r+1) ?_))
      (le_iSup_of_le (b+1) (le_iSup_of_le (by omega : b+1 ≤ r+1) ?_))
    · apply term_le <;> omega
    · rw [mul_add,mul_one]
      apply term_le <;> omega

lemma removed_expand (hr : 2*r ≤ h) :
    removed p h r ≤ ⨆ b : ℕ, ⨆ _ : b ≤ r, term p (h-r-b) (r-b+p*b) := by
  unfold removed
  refine (Ideal.mul_mono le_rfl (packet_expand p r)).trans ?_
  rw [Ideal.mul_iSup]
  apply iSup_le; intro b
  rw [Ideal.mul_iSup]
  apply iSup_le; intro hb
  refine le_iSup_of_le b (le_iSup_of_le hb ?_)
  simp only [term,← mul_assoc,← pow_add,show h-2*r+(r-b) = h-r-b by omega]
  exact le_rfl

lemma spend (hp : 2 ≤ p) (ha : 1 ≤ a)
    (hr : 2*r ≤ h) (hh : a*(a-1) ≤ h+t*(t+1)) (ht : t ≤ v)
    (hv : h+v = a*(a-1)+a*m) :
    removed p h r * term p t (v-t) ≤ steps p a m := by
  refine (Ideal.mul_mono (removed_expand hr) le_rfl).trans ?_
  rw [Ideal.iSup_mul]
  apply iSup_le; intro b
  rw [Ideal.iSup_mul]
  apply iSup_le; intro hb
  rw [term_mul]
  apply term_steps (b:=b) hp ha
  · have : p*b = (p-2)*b+2*b := by rw [← add_mul, Nat.sub_add_cancel hp]
    omega
  · have hu : h-r-b+t = t+(h-r-b) := by omega
    rw [hu]
    have : h ≤ 2*(h-r-b)+2*b := by omega
    have H : h-r-b ≤ (h-r-b)^2 := Nat.le_self_pow (by decide) _
    nlinarith [Nat.zero_le (t*(h-r-b))]

lemma combine_removed (hr : 2*r ≤ h) (hs : 2*s ≤ u) :
    removed p h r * removed p u s = removed p (h+u) (r+s) := by
  have H : h+u-2*(r+s) = h-2*r+(u-2*s) := by omega
  simp only [removed,H,pow_add]
  ac_rfl

end Terraces

