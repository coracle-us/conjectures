import Cumulants.Reconstruct
/-! Multiplicative mixed differences and the extra factor per side. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Cumulants
open Finset
variable {R : Type} [CommRing R]
open Ring (inverse)
variable {p k n u v s t : ℕ} {A f g : ℕ → R} {β c : R}

def mDiff (u : ℕ) (f : ℕ → R) (b : ℕ) := f (b+u) * inverse (f b)

lemma mDiff_unit (hu : ∀ b, IsUnit (f b)) (u b : ℕ) : IsUnit (mDiff u f b) :=
  (hu _).mul (hu _).ringInverse

lemma mDiff_close (hf : Smooth (p:R) 0 f) (hu : ∀ b, IsUnit (f b))
    (hd : Smooth (p:R) n (diff 1 f)) (ht : p^t ∣ v) :
    Smooth (p:R) (n+t) (fun b => mDiff v f b - 1) := by
  convert (big_step hd ht).mul (hf.inverse hu) using 1
  funext b
  rw [mDiff,diff,sub_mul,Ring.mul_inverse_cancel _ (hu b)]

lemma Smooth.lower {r : R} (h : Smooth r n f) : Smooth r 0 f :=
  fun k b => (pow_dvd_pow r (Nat.add_le_add_right (Nat.zero_le n) k)).trans (h k b)

lemma smooth_of_close {r : R} (h : Smooth r n (fun i => f i - c)) : Smooth r 0 f := by
  simpa only [sub_add_cancel] using h.lower.add (Smooth.const c)

lemma mDiff_later (hu : ∀ b, IsUnit (f b)) (h : Smooth (p:R) n (fun i => f i - c))
    (ht : p^t ∣ v) : Smooth (p:R) (n+1+t) (fun b => mDiff v f b - 1) := by
  apply mDiff_close (smooth_of_close h) hu _ ht
  convert h.deriv using 1
  funext b
  unfold diff
  ring

lemma mDiff_first (hA : ∀ b, IsUnit (A b)) (hβ : IsUnit β) (u b : ℕ) :
    mDiff u A b = blockProd u (next A β) b * β^(b*u+u.choose 2) := by
  rw [mDiff,← telescope hA hβ u b,mul_comm (A b) _,← mul_assoc,
    Ring.mul_inverse_cancel_right _ _ (hA b)]

lemma mDiff_pair (hA : ∀ b, IsUnit (A b)) (hβ : IsUnit β) (u v b : ℕ) :
    mDiff v (mDiff u A) b =
      β^(u*v)*mDiff v (blockProd u (next A β)) b := by
  let W := blockProd u (next A β)
  have he : (b+v)*u+u.choose 2 = u*v+(b*u+u.choose 2) := by ring
  rw [mDiff,mDiff_first hA hβ,mDiff_first hA hβ,he,pow_add,
      Ring.inverse_mul (.inr (hβ.pow _)),mDiff]
  change W (b+v)*(β^(u*v)*β^(b*u+u.choose 2)) *
    (inverse (β^(b*u+u.choose 2))*inverse (W b)) = _
  linear_combination β^(u*v) * W (b+v) * inverse (W b) *
    (Ring.mul_inverse_cancel _ (hβ.pow (b*u+u.choose 2)))

lemma two_scale (hA : ∀ b, IsUnit (A b)) (hβ : IsUnit β)
    (hr : Smooth (p:R) 0 (next A β)) (hs : p^s ∣ u) (ht : p^t ∣ v) :
    Smooth (p:R) (1+s+t) (fun b => mDiff v (mDiff u A) b - β^(u*v)) := by
  let W := blockProd u (next A β)
  have he (b : ℕ) : IsUnit (W b) := by
    unfold W blockProd
    clear hs
    induction u with
    | zero => simp
    | succ u ih =>
      rw [prod_range_succ]
      exact ih.mul (next_unit hA hβ _)
  have hw := mDiff_close (hr.blockProd u) he (smooth_slide hr (next_unit hA hβ) hs) ht
  convert ((Smooth.const (β^(u*v))).mul hw).congr_cost (zero_add _) using 1
  funext b
  rw [mDiff_pair hA hβ,mul_sub,mul_one]

def cost : List (ℕ × ℕ) → ℕ
  | [] => 0
  | x :: l => 1 + x.2 + cost l

def admissible (p : ℕ) (l : List (ℕ × ℕ)) : Prop := ∀ x ∈ l, p^x.2 ∣ x.1

def multiple (f : ℕ → R) : List (ℕ × ℕ) → ℕ → R
  | [] => f
  | x :: l => multiple (mDiff x.1 f) l

lemma more (hu : ∀ b, IsUnit (f b)) (h : Smooth (p:R) n (fun i => f i - 1))
    {l : List (ℕ × ℕ)} (hl : admissible p l) :
    Smooth (p:R) (n+cost l) (fun b => multiple f l b - 1) := by
  induction l generalizing n f with
  | nil => exact h
  | cons x l ih =>
    have h₁ := mDiff_later hu h (hl x List.mem_cons_self)
    have h₂ := ih (mDiff_unit hu _) h₁ (fun y hy => hl _ (List.mem_cons_of_mem _ hy))
    rw [cost,multiple]
    exact h₂.congr_cost (by omega)

theorem many (hA : ∀ b, IsUnit (A b)) (hβ : IsUnit β)
    (hr : Smooth (p:R) 0 (next A β)) (hs : p^s ∣ u) (ht : p^t ∣ v)
    {x : ℕ × ℕ} {l : List (ℕ × ℕ)} (hl : admissible p (x::l)) (b : ℕ) :
    (p:R)^(1+s+t+cost (x::l)) ∣ multiple A ((u,s)::(v,t)::x::l) b - 1 := by
  have h₁ := two_scale hA hβ hr hs ht
  have h₂ := mDiff_later (mDiff_unit (mDiff_unit hA _) _) h₁ (hl x List.mem_cons_self)
  have h₃ := more (mDiff_unit (mDiff_unit (mDiff_unit hA _) _) _) h₂
    (l:=l) (fun y hy => hl _ (List.mem_cons_of_mem _ hy)) 0 b
  rw [cost,show 1+s+t+(1+x.2+cost l)=1+s+t+1+x.2+cost l by omega]
  exact h₃

end Cumulants
