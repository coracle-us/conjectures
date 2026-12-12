import MaximalColors
import Kober

/-!
# Orbit products and the coherence bound

For each block of the factorization choose a representative. The orbit
seen from that block differs from the list of constant words only by
a permutation of the colors. This suffices even for a strict refinement
of the maximal partition, without changing the factorization.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Finset

variable {α : Type} [Fintype α] {q : ℕ} {H : Ideal α} {P : Setoid α}
  {x : Color α q → ℂ}

theorem orbit_product [NeZero q] (f : Fits H q) {σ : Peak H} (hp : P ≤ σ.val)
    (hx : BlockProduct (d := uniform α q) P x) :
    (∏ a, x (orbit f σ a)) = ∏ a, x (solid α a) := by
  classical
  obtain ⟨g, hg, he⟩ := hx
  simp only [he]
  rw [prod_comm, prod_comm (s := univ) (f := fun a b => g b (solid α a))]
  apply prod_congr rfl
  intro b _
  obtain ⟨i, rfl⟩ := Quotient.mk_surjective b
  let e := Equiv.addLeft (base f σ i)
  refine Eq.trans ?_ (Equiv.prod_comp e (fun a => g (Quotient.mk P i) (solid α a)))
  apply prod_congr rfl
  intro a _
  apply hg
  intro j hj
  have hji : base f σ j = base f σ i := by
    rw [← Setoid.ker_def, base_ker]
    exact hp (Quotient.eq.mp hj)
  exact congrArg (· + a) hji

theorem orbit_squares [NeZero q] (f : Fits H q) {σ : Peak H} (hp : P ≤ σ.val)
    (hx : BlockProduct (d := uniform α q) P x) :
    (∏ a, ‖x (orbit f σ a)‖^2) = ∏ a, ‖x (solid α a)‖^2 := by
  rw [prod_pow, prod_pow, ← norm_prod, ← norm_prod, orbit_product f hp hx]

theorem coherence_bound (h : Proper H) (f : Fits H q) (hp : P ∈ H.val)
    (hx : BlockProduct (d := uniform α q) P x) :
    ‖∑ a, x (solid α a)‖^2 ≤
      ((q:ℝ)-1) * (∑ a, ‖x (solid α a)‖^2) +
        ∑ σ : Peak H, ∑ a, ‖x (orbit f σ a)‖^2 := by
  have hq := f.two h
  let : NeZero q := ⟨by omega⟩
  obtain ⟨σ, hσ⟩ := peak_above hp
  have hs := Kober.scalar_sum (ι := Fin q) (by simpa using hq)
    (x := fun a => ‖x (solid α a)‖) (z := fun a => ‖x (orbit f σ a)‖^2)
    (fun _ => norm_nonneg _) (fun _ => sq_nonneg _) (orbit_squares f hσ hx)
  rw [Fintype.card_fin] at hs
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (hs.trans ?_)
  exact add_le_add le_rfl (single_le_sum
    (f := fun τ => ∑ a, ‖x (orbit f τ a)‖^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ σ))

end
end PartitionClasses.Labels
