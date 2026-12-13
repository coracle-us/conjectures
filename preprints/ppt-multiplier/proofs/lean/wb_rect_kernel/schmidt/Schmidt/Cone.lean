import Schmidt.Energy
import Rect.Factor
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Analysis.Convex.Hull

/-!
# Schmidt-number cones and genuine finite ensembles

Matrix row and column indices are the two parties. The vectorization
therefore has coordinates M i j at (i,j). A nonnegative weight can
always be absorbed into the corresponding vector.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Schmidt
open Matrix Finset
open scoped ComplexOrder

variable {I : Type}

def vector (M : Sq I) := Mᵀ.vec

def pureOp (M : Sq I) : Op I := vecMulVec (vector M) (star (vector M))

theorem pure_apply (M : Sq I) (i j k l : I) :
    pureOp M (i,j) (k,l) = M i j * star (M k l) := rfl

theorem pure_zero : pureOp (0 : Sq I) = 0 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [pure_apply]

def pt : Op I →ₗ[ℝ] Op I where
  toFun X := of fun ij kl => X (ij.1,kl.2) (kl.1,ij.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pt_apply (X : Op I) (i j k l : I) : pt X (i,j) (k,l) = X (i,l) (k,j) := rfl

@[simp] theorem pt_pt (X : Op I) : pt (pt X) = X := rfl

theorem pt_smul (c : ℂ) (X : Op I) : pt (c • X) = c • pt X := rfl

theorem pure_scaled {c : ℝ} (hc : 0 ≤ c) (M : Sq I) :
    pureOp ((Real.sqrt c:ℂ) • M) = c • pureOp M := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [pure_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.smul_apply,pure_apply,
    smul_eq_mul,smul_eq_mul,Complex.real_smul,star_mul',Complex.star_def,Complex.conj_ofReal]
  have h : (Real.sqrt c : ℂ) * Real.sqrt c = (c:ℂ) := by
    rw [←Complex.ofReal_mul,Real.mul_self_sqrt hc]
  linear_combination M i j * (starRingEnd ℂ) (M k l) * h

variable [Fintype I]

theorem rank_scale_le (z : ℂ) (M : Sq I) : (z • M).rank ≤ M.rank := by
  classical
  have he : z • M = (z • (1 : Sq I)) * M := by rw [Matrix.smul_mul,one_mul]
  rw [he]
  exact rank_mul_le_right _ _

theorem pure_trace (M : Sq I) : (pureOp M).trace = (energy M:ℂ) := by
  rw [energy_sum]
  simp only [Matrix.trace,diag_apply,Fintype.sum_prod_type,pure_apply,Complex.star_def,
    Complex.mul_conj,Complex.ofReal_sum]
  rw [sum_comm]

theorem pt_trace (X : Op I) : (pt X).trace = X.trace := rfl

inductive Bound (r : ℕ) : Op I → Prop
  | ket (M : Sq I) (hr : M.rank ≤ r) : Bound r (pureOp M)
  | add {X Y : Op I} (hx : Bound r X) (hy : Bound r Y) : Bound r (X+Y)
  | scale {X : Op I} {c : ℝ} (hc : 0 ≤ c) (hx : Bound r X) : Bound r (c • X)

def Exact (r : ℕ) (X : Op I) : Prop := Bound r X ∧ ∀ k, Bound k X → r ≤ k

variable {r s : ℕ} {X : Op I}

theorem Bound.zero (r : ℕ) : Bound r (0 : Op I) := by
  rw [←pure_zero]
  exact .ket _ (by rw [rank_zero]; omega)

theorem Bound.mono (h : Bound r X) (hrs : r ≤ s) : Bound s X := by
  induction h with
  | ket M hr => exact .ket M (hr.trans hrs)
  | add _ _ i j => exact .add i j
  | scale hc _ i => exact .scale hc i

theorem Bound.positive (h : Bound r X) : X.PosSemidef := by
  induction h with
  | ket M _ => exact posSemidef_vecMulVec_self_star (vector M)
  | add _ _ i j => exact i.add j
  | scale hc _ i => exact i.smul hc

theorem Bound.convex (r : ℕ) : Convex ℝ {X : Op I | Bound r X} :=
  fun _ hx _ hy _ _ ha hb _ => .add (.scale ha hx) (.scale hb hy)

theorem Bound.ensemble (h : Bound r X) :
    ∃ n : ℕ, ∃ M : Fin n → Sq I, (∀ i, (M i).rank ≤ r) ∧ ∑ i, pureOp (M i) = X := by
  induction h with
  | ket M hr => exact ⟨1,fun _ => M,fun _ => hr,by simp⟩
  | add _ _ ix iy =>
    obtain ⟨m,M,hm,rfl⟩ := ix
    obtain ⟨n,N,hn,rfl⟩ := iy
    refine ⟨m+n,Fin.append M N,?_,?_⟩
    · intro i
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · rw [Fin.append_left]; exact hm k
      · rw [Fin.append_right]; exact hn k
    · simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right]
  | @scale X c hc _ ix =>
    obtain ⟨n,M,hm,rfl⟩ := ix
    exact ⟨n,fun i => (Real.sqrt c:ℂ) • M i,fun i => (rank_scale_le _ _).trans (hm i),
      by simp_rw [pure_scaled hc,smul_sum]⟩

theorem Bound.sum {α : Type} (s : Finset α) (f : α → Op I)
    (h : ∀ i ∈ s, Bound r (f i)) : Bound r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero _
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact .add (h _ (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem bound_iff_ensemble :
    Bound r X ↔ ∃ n : ℕ, ∃ M : Fin n → Sq I,
      (∀ i, (M i).rank ≤ r) ∧ ∑ i, pureOp (M i) = X := by
  refine ⟨Bound.ensemble,?_⟩
  rintro ⟨n,M,hm,rfl⟩
  exact Bound.sum _ _ fun i _ => .ket _ (hm i)

theorem Bound.zero_rank (h : Bound 0 X) : X = 0 := by
  classical
  obtain ⟨n,M,hm,rfl⟩ := h.ensemble
  apply sum_eq_zero
  intro i _
  obtain ⟨U,V,he⟩ := Rect.rank_factor (M i) (Nat.eq_zero_of_le_zero (hm i))
  have hz : M i = 0 := by rw [←he]; ext; simp [mul_apply]
  rw [hz,pure_zero]

theorem Bound.at_least_one (h : Bound r X) (ht : X.trace = 1) : 1 ≤ r := by
  by_contra! hr
  have hz := (show Bound 0 X from (show r = 0 by omega) ▸ h).zero_rank
  simp [hz] at ht

end Schmidt
