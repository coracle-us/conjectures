import Pencils.Chains

/-!
# Two-shift rank threshold

The proof works for arbitrary commuting fields, arbitrary spectator
types and shifts not assumed to commute away from the given array.
The outer real statement keeps the short-box dimensions in the form
needed by the real multilevel Hankel application.
-/
noncomputable section
namespace Pencils
open Module

variable {K H J : Type*} [Field K] [AddCommGroup H] [Module K H]

theorem field_rank_bound [FiniteDimensional K H] {a b : ℕ} (ha : 2 ≤ a)
    (A B : Module.End K H) (g : ℕ → ℕ → J → H)
    (hA : Horizontal a b A g) (hB : Vertical a b B g)
    (hx : finrank K (rect K g a b) + 2 ≤ finrank K (rect K g (a+1) b))
    (hy : finrank K (rect K g a b) + 2 ≤ finrank K (rect K g a (b+1))) :
    2*(a+b)-2 ≤ finrank K H := by
  obtain ⟨F,G,hF,hG,⟨q,r,h,k,hq,hr,hd⟩,⟨p,s,j,l,hp,hs,he⟩⟩ := border_coordinates hx hy
  have h₁ := first_bound hA hF hG hq hr hd
  have hw := two_monomials (y := fun p ↦ g p b) (h := j) (k := l) ha hp hs he
  have h₂ := second_bound hA hB hF hG hw
  omega

theorem rank_bound [Module ℝ H] [FiniteDimensional ℝ H] {a b : ℕ} (ha : 2 ≤ a)
    (A B : Module.End ℝ H) (g : ℕ → ℕ → J → H)
    (hA : ∀ p q h, p < a → q ≤ b → A (g p q h) = g (p+1) q h)
    (hB : ∀ p q h, p ≤ a → q < b → B (g p q h) = g p (q+1) h)
    (hx : finrank ℝ (box g a b) + 2 ≤ finrank ℝ (box g (a+1) b))
    (hy : finrank ℝ (box g a b) + 2 ≤ finrank ℝ (box g a (b+1))) :
    2*(a+b)-2 ≤ finrank ℝ H :=
  field_rank_bound ha A B g hA hB hx hy

theorem two_shift_bound (H J : Type*) [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] :
    TwoShiftBound H J := by
  intro a b ha _ A B g hA hB hx hy
  exact rank_bound ha A B g hA hB hx hy

end Pencils
