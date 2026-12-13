import Leading.Mixed
/-! Multiplicative Newton formula and its two-variable specialization. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Leading
open Finset
open Ring (inverse)
open Cumulants (mDiff mDiff_unit)
variable {R : Type} [CommRing R] {x a b : R} {F : ℕ → R}
variable {m n i k r u v p : ℕ}

def newton (F : ℕ → R) (k m n : ℕ) :=
  ∏ i ∈ range n, H F (k+i+1) m ^ n.choose (i+1)

lemma newton_next (F : ℕ → R) (k m n : ℕ) :
    newton F k m (n+1) = newton F (k+1) m n * H F (k+1) m * newton F k m n := by
  unfold newton
  simp only [Nat.choose_succ_succ,pow_add,prod_mul_distrib]
  rw [prod_range_succ',prod_range_succ (fun i => H F (k+i+1) m ^ n.choose (i+1))]
  simp only [Nat.choose_zero_right,add_zero,pow_one,Nat.choose_eq_zero_of_lt n.lt_succ_self,
    pow_zero,mul_one,Nat.add_right_comm k 1,← Nat.add_assoc]

lemma H_step (hu : ∀ n, IsUnit (F n)) (k m : ℕ) :
    H F k (m+1) = H F (k+1) m * H F k m := by
  rw [H,mDiff,mul_assoc,Ring.inverse_mul_cancel _ (H_unit hu k m),mul_one]

lemma H_expand (hu : ∀ n, IsUnit (F n)) (k m n : ℕ) :
    H F k (m+n) = newton F k m n * H F k m := by
  induction n generalizing k with
  | zero => simp [newton]
  | succ n ih =>
    rw [← Nat.add_assoc,H_step hu,ih,ih,newton_next]
    ring

theorem md_expand (hu : ∀ n, IsUnit (F n)) (k m n : ℕ) :
    mDiff n (H F k) m = newton F k m n := by
  rw [mDiff,H_expand hu,Ring.mul_inverse_cancel_right _ _ (H_unit hu k m)]

lemma md_comm (hu : ∀ n, IsUnit (F n)) (u v : ℕ) :
    mDiff u (mDiff v F) = mDiff v (mDiff u F) := by
  funext m
  simp only [mDiff,Ring.inverse_mul (.inl (hu _)),Ring.inverse_inverse (hu _)]
  rw [Nat.add_right_comm m u v]
  ring

lemma H_mv (hu : ∀ n, IsUnit (F n)) (u k : ℕ) :
    H (mDiff u F) k = mDiff u (H F k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [H,ih,md_comm (H_unit hu k),H]

def stepPower (u v i j : ℕ) := u.choose (i+1) * v.choose (j+1)
def quad (F : ℕ → R) (m u v : ℕ) := mDiff u (mDiff v F) m

lemma quad_clear (hu : ∀ n, IsUnit (F n)) (m u v : ℕ) :
    F (m+(u+v))*F m = quad F m u v * (F (m+u)*F (m+v)) := by
  unfold quad mDiff
  rw [Ring.inverse_mul (.inl (hu _)),Ring.inverse_inverse (hu m),Nat.add_assoc]
  calc
    _ = F (m+(u+v))*F m * ((inverse (F (m+u))*F (m+u))*(inverse (F (m+v))*F (m+v))) := by
      rw [Ring.inverse_mul_cancel _ (hu _),Ring.inverse_mul_cancel _ (hu _),one_mul,mul_one]
    _ = _ := by ring

theorem quad_prod (hu : ∀ n, IsUnit (F n)) (m u v : ℕ) :
    quad F m u v = ∏ i ∈ range u, ∏ j ∈ range v, H F (i+j+2) m ^ stepPower u v i j := by
  have he : quad F m u v = newton (mDiff v F) 0 m u := md_expand (mDiff_unit hu v) 0 _ _
  rw [he,newton]
  apply prod_congr rfl
  intro i _
  rw [H_mv hu,md_expand hu,newton,← prod_pow]
  apply prod_congr rfl
  intro j _
  rw [← pow_mul,stepPower,Nat.mul_comm,show 0+i+1+j+1=i+j+2 by omega]

lemma quad_pad (hu : ∀ n, IsUnit (F n)) {U V : ℕ} (he : ∀ i j, U ≤ i ∨ V ≤ j →
    H F (i+j+2) m ^ stepPower u v i j = 1) :
    quad F m u v = ∏ i ∈ range U, ∏ j ∈ range V, H F (i+j+2) m ^ stepPower u v i j := by
  rw [quad_prod hu]
  let g (i j) := H F (i+j+2) m ^ stepPower u v i j
  have h₁ : (∏ i ∈ range u, ∏ j ∈ range v, g i j) =
      ∏ i ∈ range (max u U), ∏ j ∈ range (max v V), g i j := by
    have expand (i : ℕ) : (∏ j ∈ range v, g i j) = ∏ j ∈ range (max v V), g i j := by
      apply prod_subset (range_mono (le_max_left ..))
      intro j _ hj
      simp [g,stepPower,Nat.choose_eq_zero_of_lt
        (Nat.lt_succ_of_le (Nat.le_of_not_gt (mt mem_range.mpr hj)))]
    simp_rw [expand]
    apply prod_subset (range_mono (le_max_left ..))
    intro i _ hi
    apply prod_eq_one
    intro j _
    simp [g,stepPower,Nat.choose_eq_zero_of_lt
      (Nat.lt_succ_of_le (Nat.le_of_not_gt (mt mem_range.mpr hi)))]
  apply Eq.trans h₁
  symm
  have shrink (i : ℕ) : (∏ j ∈ range V, g i j) = ∏ j ∈ range (max v V), g i j := by
    apply prod_subset (range_mono (le_max_right ..))
    exact fun j _ hj => he i j (.inr (Nat.le_of_not_gt (mt mem_range.mpr hj)))
  change (∏ i ∈ range U, ∏ j ∈ range V, g i j) = _
  simp_rw [shrink]
  apply prod_subset (range_mono (le_max_right ..))
  intro i _ hi
  exact prod_eq_one fun j _ => he i j (.inl (Nat.le_of_not_gt (mt mem_range.mpr hi)))

lemma Profile.truncate (h : Profile x F) (hx : x^r = 0) (hi : r+2 ≤ i) (m : ℕ) :
    H F i m = 1 := by
  have hd := (pow_dvd_pow x (by omega : r ≤ i-2)).trans (h.order i m)
  rwa [hx,zero_dvd_iff,sub_eq_zero] at hd

lemma Profile.constant (h : Profile x F) (hx : x^r = 0) (hi : r+1 ≤ i) (m : ℕ) :
    H F i m = H F i 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [H_step h.unit,h.truncate hx (by omega),one_mul,ih]

end Leading
