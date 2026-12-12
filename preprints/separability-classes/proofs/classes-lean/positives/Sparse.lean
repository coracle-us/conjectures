import Atom
import MaximalColors

/-!
# The sparse diagonal projector

The diagonal projector onto an image has a trace pairing given by
summing over the domain whenever the image map is injective. We use
this for both the constant words and the disjoint color orbits.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset
open scoped ComplexOrder

variable {ι β : Type} [DecidableEq ι]

def onImage (e : β → ι) : Operator ι :=
  diagonal fun i => (mark (i ∈ Set.range e) : ℂ)

theorem onImage_psd (e : β → ι) : (onImage e).PosSemidef :=
  PosSemidef.diagonal fun _ => Complex.nonneg_iff.mpr ⟨mark_nonneg _, rfl⟩

theorem onImage_square [Fintype ι] (e : β → ι) : onImage e * onImage e = onImage e := by
  rw [onImage, diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i ∈ Set.range e <;> simp [mark, hi]

theorem onImage_pair [Fintype ι] [Fintype β] {e : β → ι} (he : Function.Injective e)
    (B : Operator ι) : (onImage e * B).trace = ∑ b, B (e b) (e b) := by
  simp only [trace, diag_apply, onImage, diagonal_mul]
  symm
  apply Fintype.sum_of_injective e he
  · intro i hi
    rw [mark_not hi, Complex.ofReal_zero, zero_mul]
  · intro b
    rw [mark_of (Set.mem_range_self b), Complex.ofReal_one, one_mul]

variable {α : Type} {q : ℕ}

theorem solid_range [Nonempty α] (w : Color α q) :
    w ∈ Set.range (solid α) ↔ monoColor w := by
  constructor
  · rintro ⟨a, rfl⟩
    exact solid_mono _ _
  · intro hw
    obtain ⟨i⟩ := ‹Nonempty α›
    exact ⟨w i, funext fun j => hw i j⟩

variable [Fintype α] {H : Ideal α}

def C (α : Type) [Fintype α] (q : ℕ) : Space α q := onImage (solid α)

def F (f : Fits H q) : Space α q :=
  onImage (fun p : Peak H × Fin q => orbit f p.1 p.2)

theorem F_projector [DecidableEq α] (f : Fits H q) :
    (F f).PosSemidef ∧ F f * F f = F f := ⟨onImage_psd _, onImage_square _⟩

variable [DecidableEq α] [Nonempty α]

theorem C_pair (B : Space α q) : (C α q * B).trace =
    ∑ a : Fin q, B (solid α a) (solid α a) :=
  onImage_pair solid_injective B

theorem F_pair (f : Fits H q) (B : Space α q) : (F f * B).trace =
    ∑ σ : Peak H, ∑ a : Fin q, B (orbit f σ a) (orbit f σ a) := by
  rw [F, onImage_pair (orbit_injective f), Fintype.sum_prod_type]

theorem F_trace (f : Fits H q) : (F f).trace = (q : ℂ) * (width H : ℂ) := by
  have he := F_pair f 1
  rw [mul_one] at he
  rw [he]
  simp [width, mul_comm]

theorem coherent_pair (B : Space α q) : (projector (coherent α q) * B).trace =
    ∑ a : Fin q, ∑ b : Fin q, B (solid α a) (solid α b) := by
  simp only [trace, diag_apply, Matrix.mul_apply, coherent_entry]
  rw [sum_comm]
  symm
  apply Fintype.sum_of_injective (solid α) solid_injective
  · intro w hw
    have hn : ¬ monoColor w := mt (solid_range w).mpr hw
    exact sum_eq_zero fun u _ => by
      rw [mark_not (fun h => hn h.2), Complex.ofReal_zero, zero_mul]
  · intro a
    apply Fintype.sum_of_injective (solid α) solid_injective
    · intro u hu
      have hn : ¬monoColor u := mt (solid_range u).mpr hu
      rw [mark_not (fun h => hn h.1), Complex.ofReal_zero, zero_mul]
    · intro b
      rw [mark_of ⟨solid_mono _ b, solid_mono _ a⟩, Complex.ofReal_one, one_mul]

end
end PartitionClasses.Labels
