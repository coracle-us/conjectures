import WBAssembly

/-!
# Bounded parameters for product amplitudes

Choose a word maximizing the modulus of a normalized product vector.
Dividing each block factor by its value at that word normalizes the
factor at the pivot. Splicing any other block into the pivot shows
that the normalized factor has modulus at most one everywhere.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset

variable {ι : Type} [Fintype ι]

theorem projector_norm_sum {x : ι → ℂ} (ht : (projector x).trace = 1) :
    ∑ w, ‖x w‖^2 = 1 := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_one, trace, diag_apply, projector_entry,
    Complex.star_def, Complex.mul_conj, Complex.sq_norm] using ht

theorem projector_pivot {x : ι → ℂ} (ht : (projector x).trace = 1) :
    ∃ v, x v ≠ 0 ∧ ‖x v‖ ≤ 1 ∧ ∀ w, ‖x w‖ ≤ ‖x v‖ := by
  have hs := projector_norm_sum ht
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    simp [h] at hs
  obtain ⟨v, _, hv⟩ := univ.exists_max_image (fun w => ‖x w‖) ⟨i, mem_univ _⟩
  have hp := lt_of_lt_of_le (norm_pos_iff.mpr hi) (hv i (mem_univ _))
  refine ⟨v, norm_pos_iff.mp hp, ?_, fun w => hv w (mem_univ w)⟩
  have hsq : ‖x v‖^2 ≤ 1 :=
    (single_le_sum (f := fun w => ‖x w‖^2) (fun _ _ => sq_nonneg _) (mem_univ v)).trans_eq hs
  simpa only [abs_of_nonneg hp.le] using (sq_le_one_iff_abs_le_one _).mp hsq

variable {α : Type} {d : α → ℕ} {P : Setoid α}

abbrev Params (d : α → ℕ) (P : Setoid α) := ℂ × (Quotient P → Word d → ℂ)

def box (d : α → ℕ) (P : Setoid α) : Set (Params d P) :=
  {z | ‖z‖ ≤ 1} ×ˢ {a | ∀ b w, ‖a b w‖ ≤ 1}

def localParams (d : α → ℕ) (P : Setoid α) : Set (Params d P) :=
  {p | ∀ b u v, (∀ i, Quotient.mk P i = b → u i = v i) → p.2 b u = p.2 b v}

variable [Fintype α]

def evaluate (p : Params d P) (w : Word d) : ℂ := by
  classical
  exact p.1 * ∏ b, p.2 b w

theorem evaluate_product [Nonempty α] {p : Params d P} (h : p ∈ localParams d P) :
    BlockProduct P (evaluate p) := by
  classical
  have he : BlockProduct P (fun w => ∏ b, p.2 b w) := ⟨p.2, h, fun _ => rfl⟩
  exact scalar_factor he p.1

theorem bounded_products [DecidableEq α] {x : Word d → ℂ} (hx : BlockProduct P x)
    (ht : (projector x).trace = 1) :
    ∃ p ∈ box d P ∩ localParams d P, evaluate p = x := by
  classical
  obtain ⟨v, hv, hv1, hmax⟩ := projector_pivot ht
  obtain ⟨a, ha, he⟩ := hx
  have han : ∀ b, a b v ≠ 0 := by
    have hp : ∏ b, a b v ≠ 0 := by rwa [← he v]
    exact fun b => prod_ne_zero_iff.mp hp b (mem_univ _)
  let p : Params d P := (x v, fun b w => a b w / a b v)
  refine ⟨p, ⟨⟨hv1, ?_⟩, ?_⟩, ?_⟩
  · intro b w
    let u : Word d := fun i => if Quotient.mk P i = b then w i else v i
    have he' : x u / x v = a b w / a b v := by
      rw [he u, he v, ← prod_div_distrib, Fintype.prod_eq_single b]
      · rw [ha b u w (fun i hi => if_pos hi)]
      · intro c hc
        rw [ha c u v (fun i hi => if_neg (fun h => hc (hi.symm.trans h))), div_self (han c)]
    change ‖a b w / a b v‖ ≤ 1
    rw [← he', norm_div]
    exact div_le_one_of_le₀ (hmax _) (norm_nonneg _)
  · intro b u w h
    exact congrArg (· / a b v) (ha b u w h)
  · funext w
    change x v * ∏ b, a b w / a b v = x w
    rw [prod_div_distrib, ← he w, ← he v, mul_div_cancel₀ _ hv]

end
end PartitionClasses.Labels
