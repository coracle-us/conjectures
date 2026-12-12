import MinorTests
import Mathlib.LinearAlgebra.Vandermonde

/-! # A singleton coordinate summand and auxiliary Vandermonde directions -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise
namespace WBBoundary.Production
variable {ι β : Type} [Fintype ι]
  [Fintype β] [DecidableEq β] {q i j : ι}

def rest (S : Finset ι) : ℕ := Fintype.card ι - S.card - 2

abbrev Aux (S : Finset ι) := Option (Fin (rest S))
abbrev Levels (S : Finset ι) := ↥S ⊕ Aux S

variable {S : Finset ι}

theorem card_levels (h : S.card + 2 ≤ Fintype.card ι) :
    Fintype.card (Levels S) = Fintype.card ι - 1 := by
  change Fintype.card (↥S ⊕ Option (Fin (rest S))) = _
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_option,Fintype.card_fin,
    rest]
  omega

def coordinate (S : Finset ι) : Local S →ₗ[ℂ] Local (Levels S) where
  toFun x := WithLp.toLp 2 (Sum.elim x.ofLp (fun _ => 0))
  map_add' x y := by ext (a|a) <;> simp
  map_smul' c x := by ext (a|a) <;> simp

theorem coord_left (x : Local S) (a : S) : coordinate S x (.inl a) = x a := rfl
theorem coord_right (x : Local S) (a : Aux S) : coordinate S x (.inr a) = 0 := rfl

theorem coord_inner (x y : Local S) : inner ℂ (coordinate S x) (coordinate S y) =
    inner ℂ x y := by
  simp [PiLp.inner_apply,Fintype.sum_sum_type,coord_left,coord_right]

theorem coord_inj : Function.Injective (coordinate S) := by
  intro x y h
  ext a
  exact congrArg (fun v : Local (Levels S) => v (.inl a)) h

theorem coord_dot (x : Local S) (u : Levels S → ℂ) :
    (coordinate S x).ofLp ⬝ᵥ u = x.ofLp ⬝ᵥ (u ∘ Sum.inl) := by
  simp [dotProduct,Fintype.sum_sum_type,coord_left,coord_right]

def spike (S : Finset ι) : Local (Levels S) := 
  WithLp.toLp 2 (Sum.elim (fun _ => 0) (Option.elim · 1 (fun _ => 0)))

theorem spike_dot (u : Levels S → ℂ) :
    (spike S).ofLp ⬝ᵥ u = u (.inr none) := by simp [spike,dotProduct,Fintype.sum_sum_type,Fintype.sum_option]

def number (i : ι) : ℂ := (Fintype.equivFin ι i).val

theorem number_injective : Function.Injective (number (ι:=ι)) := by
  intro i j h
  apply (Fintype.equivFin ι).injective
  unfold number at h
  exact Fin.ext (by exact_mod_cast h)

def extra (S : Finset ι) (i : ι) : Local (Levels S) :=
  WithLp.toLp 2 (Sum.elim (fun _ => 0) (Option.elim · 0 (fun a => number i ^ a.val)))

theorem extra_left (i : ι) (a : S) : extra S i (.inl a) = 0 := rfl
theorem extra_spike (i : ι) : extra S i (.inr none) = 0 := rfl
theorem extra_aux (i : ι) (a : Fin (rest S)) : extra S i (.inr (some a)) = number i ^ a.val := rfl

theorem extra_dot (i : ι) (u : Levels S → ℂ) :
    (extra S i).ofLp ⬝ᵥ u = ∑ a : Fin (rest S), number i ^ a.val * u (.inr (some a)) := by
  simp [dotProduct,Fintype.sum_sum_type,Fintype.sum_option,extra_left,extra_spike,extra_aux]

theorem auxiliary_zero (T : Finset ι) (hT : T.card = rest S) (u : Levels S → ℂ)
    (hu : ∀ i ∈ T, (extra S i).ofLp ⬝ᵥ u = 0) :
    ∀ a : Fin (rest S), u (.inr (some a)) = 0 := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card T = rest S by simpa)).symm
  let f := fun j => number (e j).val
  have hf : Function.Injective f :=
    number_injective.comp (Subtype.val_injective.comp e.injective)
  have he : Matrix.vandermonde f *ᵥ (fun a => u (.inr (some a))) = 0 := by
    funext j
    exact (extra_dot (e j).val u).symm.trans (hu _ (e j).property)
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hf) he)

end WBBoundary.Production
