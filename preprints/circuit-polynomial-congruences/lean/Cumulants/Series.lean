import Cumulants.Scales
/-! Replacing a unit pair factor and clearing denominators in a discrete rectangle. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Cumulants
open Finset
variable {R : Type} [CommRing R]

open Ring (inverse)
variable {p : ℕ} {A : ℕ → R} {β γ : R}

def normed (A : ℕ → R) (β : R) (b : ℕ) : R :=
  A b * inverse (A 0) * inverse β ^ b.choose 2

def next (A : ℕ → R) (β : R) (b : ℕ) : R :=
  A (b+1) * inverse (A b) * inverse β ^ b

lemma norm_zero (hA : IsUnit (A 0)) (β : R) : normed A β 0 = 1 := by
  simp [normed,Ring.mul_inverse_cancel _ hA]

lemma norm_unit (hA : ∀ n, IsUnit (A n)) (hβ : IsUnit β) (n : ℕ) :
    IsUnit (normed A β n) :=
  ((hA _).mul (hA 0).ringInverse).mul (hβ.ringInverse.pow _)

lemma next_unit (hA : ∀ n, IsUnit (A n)) (hβ : IsUnit β) (n : ℕ) :
    IsUnit (next A β n) :=
  ((hA _).mul (hA n).ringInverse).mul (hβ.ringInverse.pow _)

lemma norm_step (hA : ∀ b, IsUnit (A b)) (β : R) (b : ℕ) :
    next A β b * normed A β b = normed A β (b+1) := by
  unfold next normed
  rw [Nat.choose_succ_succ b 1,Nat.choose_one_right,pow_add]
  have h := Ring.inverse_mul_cancel _ (hA b)
  linear_combination A (b+1) * inverse (A 0) * inverse β ^ b * inverse β ^ b.choose 2 * h

lemma from_log (hA : ∀ b, IsUnit (A b)) (hβ : IsUnit β)
    (hk : ∀ n, (p:R)^n ∣ logD (normed A β) n) : Smooth (p:R) 0 (next A β) := by
  let z := normed A β
  have hx (b : ℕ) : IsUnit (z b) := norm_unit hA hβ b
  apply smooth_ratio (logD_law (norm_zero (hA 0) β)) hx (norm_step hA β)
    (F:=fun i b => z b * inverse (z (b+i))) _ hk
  exact fun i b => Ring.inverse_mul_cancel_right _ _ (hx (b+i))

lemma scale_ratio (hβ : IsUnit β) (hγ : IsUnit γ)
    (hc : (p:R) ∣ β-γ) (hs : Smooth (p:R) 0 (next A β)) :
    Smooth (p:R) 0 (next A γ) := by
  have hx : (p:R) ∣ β*inverse γ-1 := by
    have ht := dvd_mul_of_dvd_left hc (inverse γ)
    rwa [sub_mul,Ring.mul_inverse_cancel _ hγ] at ht
  convert hs.mul (Smooth.geom _ _ hx) using 1
  funext b
  unfold next
  rw [mul_pow,show A (b+1) * inverse (A b) * inverse β ^ b * (β^b*inverse γ^b) =
    A (b+1)*inverse (A b)*(inverse β ^ b*β^b)*inverse γ^b by ring,
    ← mul_pow,Ring.inverse_mul_cancel _ hβ,one_pow,mul_one]

lemma telescope (hA : ∀ b, IsUnit (A b)) (hβ : IsUnit β) (u b : ℕ) :
    blockProd u (next A β) b * (A b * β^(b*u+u.choose 2)) = A (b+u) := by
  induction u with
  | zero => simp [blockProd]
  | succ u ih =>
    have hs : blockProd (u+1) (next A β) b = blockProd u (next A β) b * next A β (b+u) :=
      prod_range_succ _ _
    have he : b*(u+1)+(u+1).choose 2 = b*u+u.choose 2+(b+u) := by
      rw [Nat.choose_succ_succ u 1,Nat.choose_one_right]
      ring
    rw [hs,he,pow_add,show blockProd u (next A β) b * next A β (b+u) *
        (A b * (β ^ (b*u+u.choose 2) * β ^ (b+u))) =
      next A β (b+u) * β^(b+u) * (blockProd u (next A β) b * (A b * β^(b*u+u.choose 2))) by ring,
      ih,next]
    rw [mul_assoc (A _ * inverse _),← mul_pow,Ring.inverse_mul_cancel _ hβ,one_pow,
        mul_one,Ring.inverse_mul_cancel_right _ _ (hA _),add_assoc]

theorem four (hA : ∀ b, IsUnit (A b)) (hβ : IsUnit β)
    (hs : Smooth (p:R) 0 (next A β)) {u v s t : ℕ} (hu : p^s ∣ u) (hv : p^t ∣ v) :
    (p:R)^(1+s+t) ∣ A (u+v)*A 0 - β^(u*v)*A u*A v := by
  let W := blockProd u (next A β)
  have h₁ : W v * (A v * β^(v*u+u.choose 2)) = A (v+u) := telescope hA hβ _ _
  have h₂ : W 0 * (A 0 * β^(u.choose 2)) = A u := by
    simpa only [zero_mul,zero_add] using telescope hA hβ u 0
  have he : A (u+v)*A 0 - β^(u*v)*A u*A v =
      (W v - W 0)*(A 0*A v*β^(v*u+u.choose 2)) := by
    rw [add_comm u v,← h₁,← h₂,mul_comm u v,pow_add]
    ring
  rw [he]
  exact dvd_mul_of_dvd_left (rectangular hs (next_unit hA hβ) hu hv) _

end Cumulants
