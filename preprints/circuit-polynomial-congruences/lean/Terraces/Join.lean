import Terraces.Spend
/-! Restoring fixed blocks in the independent rotation identity. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Terraces
open Finset Equiv Polynomial AlonTarsiOrders Voltage
open Rotation (routes jet)


variable {p q t r s m : ℕ}

lemma triangular (q t : ℕ) : (q+t).choose 2 = q.choose 2+t.choose 2+q*t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, Nat.choose_succ_succ (q+t) 1, Nat.choose_succ_succ t 1,
      Nat.choose_one_right,Nat.choose_one_right,ih]
    ring

lemma lost_pair (hr : r < q) (hs : s < t) :
    lost (q+t) (r+s) + r*s = lost q r + lost t s + q*t := by
  have h₁ : (r+1).choose 2 ≤ q.choose 2 := Nat.choose_le_choose _ hr
  have h₂ : (s+1).choose 2 ≤ t.choose 2 := Nat.choose_le_choose _ hs
  have h₃ : (r+s+1).choose 2 ≤ (q+t).choose 2 := Nat.choose_le_choose _ (by omega)
  have e : (r+s+1).choose 2 = (r+1).choose 2 + (s+1).choose 2 + r*s := by
    rw [show r+s+1 = (r+1)+s by omega, triangular,Nat.choose_succ_succ s 1,
      Nat.choose_one_right]
    ring
  unfold lost
  have := triangular q t
  omega

lemma lost_pure (hr : r < q) : lost (q+t) (r+t) + r*t + t = lost q r + q*t := by
  have h₁ : (r+1).choose 2 ≤ q.choose 2 := Nat.choose_le_choose _ hr
  have h₂ : (r+t+1).choose 2 ≤ (q+t).choose 2 := Nat.choose_le_choose _ (by omega)
  have e : (r+t+1).choose 2 = (r+1).choose 2 + t.choose 2 + r*t + t := by
    rw [show r+t+1 = (r+1)+t by omega, triangular]
    ring
  unfold lost
  have := triangular q t
  omega

lemma join_both (hp : 2 ≤ p) (hr : r < q) (hs : s < t) :
    threshold p (q+t) m (r+s) ≤ threshold p q (p*t+m) r + threshold p t m s := by
  have h := congrArg (p * ·) (lost_pair hr hs)
  unfold threshold
  nlinarith only [h,Nat.mul_le_mul_right (r*s) hp]

lemma level_full (p q m r : ℕ) :
    level p q m r ≤ threshold p q m r := by
  unfold level threshold
  exact Nat.add_le_add_right (Nat.add_le_add_right (min_le_left _ _) _) _

lemma level_early (h : r+m ≤ p) : level p q m r = threshold p q m r := by
  have e : r^2 ≤ r*(p-m) := by rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
  unfold level threshold
  rw [min_eq_left e]

lemma join_used (hp : 2 ≤ p) (hr : r < q) (hs : s < t) (hm : m < p) :
    level p (q+t) m (r+s) ≤ threshold p q (p*t+m) r + level p t m s := by
  by_cases hw : s+m ≤ p
  · rw [level_early hw]
    exact (level_full _ _ _ _).trans (join_both hp hr hs)
  have he : s*(p-m) ≤ s^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
  have hx := congrArg (p * ·) (lost_pair hr hs)
  have h₁ : 1 ≤ s := by omega
  have h₂ := Nat.mul_le_mul_left (p*r) h₁
  have h₃ := Nat.mul_le_mul_left r (Nat.sub_le p m)
  unfold level threshold
  rw [min_eq_right he]
  refine (Nat.add_le_add_right (Nat.add_le_add_right (min_le_right _ _) _) _).trans ?_
  nlinarith only [hx,h₂,h₃,Nat.zero_le (r^2)]

lemma join_pure (hr : r < q) (hm : m < p) :
    level p (q+t) m (r+t) ≤ threshold p q (p*t+m) r := by
  have h := congrArg (p * ·) (lost_pure (t:=t) hr)
  have he : p-m+m = p := Nat.sub_add_cancel hm.le
  by_cases ht : t = 0
  · subst t; simpa using level_full p q m r
  have h₁ := Nat.mul_le_mul_left (p*r) (by omega : 1 ≤ t)
  have h₂ := Nat.mul_le_mul_left r (Nat.sub_le p m)
  unfold level threshold
  refine (Nat.add_le_add_right (Nat.add_le_add_right (min_le_right _ _) _) _).trans ?_
  nlinarith only [h,h₁,h₂,congrArg (t * ·) he,Nat.zero_le (r^2)]

lemma stairs_le (hr : r < q) : term p r (level p q m r) ≤ stairs p q m :=
  le_iSup_of_le r (le_iSup_of_le hr le_rfl)

lemma join (hp : 2 ≤ p) (hm : m < p) :
    steps p q (p*t+m) * target p t m ≤ target p (q+t) m := by
  refine le_trans ?_ (le_sup_right : stairs p (q+t) m ≤ target p (q+t) m)
  unfold steps
  rw [Ideal.iSup_mul]
  apply iSup_le; intro r
  rw [Ideal.iSup_mul]
  apply iSup_le; intro hr
  unfold target stairs
  rw [Ideal.mul_sup]
  apply sup_le
  · rw [show prime p ^ t = term p t 0 by simp [term],term_mul]
    have h := join_pure (t:=t) hr hm
    exact (term_le le_rfl (by omega)).trans (stairs_le (by omega : r+t < q+t))
  · rw [Ideal.mul_iSup]
    apply iSup_le; intro s
    rw [Ideal.mul_iSup]
    apply iSup_le; intro hs
    rw [term_mul]
    have h := join_used hp hr hs hm
    exact (term_le le_rfl (by omega)).trans (stairs_le (by omega : r+s < q+t))

end Terraces
