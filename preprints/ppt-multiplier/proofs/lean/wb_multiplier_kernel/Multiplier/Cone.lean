import Multiplier.Rank
import Mathlib.Analysis.Matrix.Order

/-! The finite Schmidt cones for rectangular bipartite systems.
Definitions and finite-ensemble lemmas extend the square case from Schmidt.Cone. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Multiplier
open Matrix Finset
open scoped ComplexOrder

variable {A B : Type}

abbrev Op (A B : Type) := Matrix (A × B) (A × B) ℂ

def vector (M : Ket A B) := Mᵀ.vec

def pureOp (M : Ket A B) : Op A B := vecMulVec (vector M) (star (vector M))

theorem pure_apply (M : Ket A B) (i k : A) (j l : B) :
    pureOp M (i,j) (k,l) = M i j * star (M k l) := rfl

theorem pure_zero : pureOp (0 : Ket A B) = 0 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [pure_apply]

def pt : Op A B →ₗ[ℝ] Op A B where
  toFun X := of fun ij kl => X (ij.1,kl.2) (kl.1,ij.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pt_apply (X : Op A B) (i k : A) (j l : B) : pt X (i,j) (k,l) = X (i,l) (k,j) := rfl

@[simp] theorem pt_pt (X : Op A B) : pt (pt X) = X := rfl

theorem pt_smul (c : ℂ) (X : Op A B) : pt (c • X) = c • pt X := rfl

theorem pure_scaled {c : ℝ} (hc : 0 ≤ c) (M : Ket A B) :
    pureOp ((Real.sqrt c:ℂ) • M) = c • pureOp M := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [pure_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.smul_apply,pure_apply,
    smul_eq_mul,smul_eq_mul,Complex.real_smul,star_mul',Complex.star_def,Complex.conj_ofReal]
  have h : (Real.sqrt c : ℂ) * Real.sqrt c = (c:ℂ) := by
    rw [←Complex.ofReal_mul,Real.mul_self_sqrt hc]
  linear_combination M i j * (starRingEnd ℂ) (M k l) * h

variable [Fintype A] [Fintype B]

theorem rank_scale_le (z : ℂ) (M : Ket A B) : (z • M).rank ≤ M.rank := by
  classical
  have he : z • M = (z • (1 : Ket A A)) * M := by rw [Matrix.smul_mul,Matrix.one_mul]
  rw [he]
  exact rank_mul_le_right _ _

theorem pt_trace (X : Op A B) : (pt X).trace = X.trace := rfl

inductive Bound (r : ℕ) : Op A B → Prop
  | ket (M : Ket A B) (hr : M.rank ≤ r) : Bound r (pureOp M)
  | add {X Y : Op A B} (hx : Bound r X) (hy : Bound r Y) : Bound r (X+Y)
  | scale {X : Op A B} {c : ℝ} (hc : 0 ≤ c) (hx : Bound r X) : Bound r (c • X)

def Exact (r : ℕ) (X : Op A B) : Prop := Bound r X ∧ ∀ k, Bound k X → r ≤ k

variable {r s : ℕ} {X : Op A B}

omit [Fintype A] in theorem Bound.zero (r : ℕ) : Bound r (0 : Op A B) := by
  rw [←pure_zero]
  exact .ket _ (by rw [rank_zero]; omega)

omit [Fintype A] in theorem Bound.mono (h : Bound r X) (hrs : r ≤ s) : Bound s X := by
  induction h with
  | ket M hr => exact .ket M (hr.trans hrs)
  | add _ _ i j => exact .add i j
  | scale hc _ i => exact .scale hc i

theorem Bound.positive (h : Bound r X) : X.PosSemidef := by
  induction h with
  | ket M _ => exact posSemidef_vecMulVec_self_star (vector M)
  | add _ _ i j => exact i.add j
  | scale hc _ i => exact i.smul hc

omit [Fintype A] in theorem Bound.convex (r : ℕ) : Convex ℝ {X : Op A B | Bound r X} :=
  fun _ hx _ hy _ _ ha hb _ => .add (.scale ha hx) (.scale hb hy)

theorem Bound.ensemble (h : Bound r X) :
    ∃ n : ℕ, ∃ M : Fin n → Ket A B, (∀ i, (M i).rank ≤ r) ∧ ∑ i, pureOp (M i) = X := by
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

omit [Fintype A] in theorem Bound.sum {α : Type} (s : Finset α) (f : α → Op A B)
    (h : ∀ i ∈ s, Bound r (f i)) : Bound r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero _
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact .add (h _ (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem bound_iff_ensemble :
    Bound r X ↔ ∃ n : ℕ, ∃ M : Fin n → Ket A B,
      (∀ i, (M i).rank ≤ r) ∧ ∑ i, pureOp (M i) = X := by
  refine ⟨Bound.ensemble,?_⟩
  rintro ⟨n,M,hm,rfl⟩
  exact Bound.sum _ _ fun i _ => .ket _ (hm i)

theorem Bound.zero_rank (h : Bound 0 X) : X = 0 := by
  classical
  obtain ⟨n,M,hm,rfl⟩ := h.ensemble
  apply sum_eq_zero
  intro i _
  obtain ⟨U,V,he⟩ := factor_fin (hm i)
  have hz : M i = 0 := by rw [←he]; ext; simp [mul_apply]
  rw [hz,pure_zero]

theorem Bound.at_least_one (h : Bound r X) (ht : X.trace = 1) : 1 ≤ r := by
  by_contra! hr
  have hz := (show Bound 0 X from (show r = 0 by omega) ▸ h).zero_rank
  simp [hz] at ht


def State (X : Op A B) : Prop := X.PosSemidef ∧ X.trace = 1

def PPT (X : Op A B) : Prop := State X ∧ (pt X).PosSemidef

def number (X : Op A B) := sInf {r | Bound r X}

open scoped MatrixOrder in
theorem positive_bound (hx : X.PosSemidef) : Bound (Fintype.card B) X := by
  classical
  obtain ⟨Y,rfl⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hx.nonneg
  let M (i : A × B) : Ket A B := Matrix.of fun a b => Y (a,b) i
  have he : ∑ i, pureOp (M i) = Y * star Y := by
    ext ⟨a,b⟩ ⟨c,d⟩
    rw [Matrix.sum_apply,Matrix.mul_apply]
    rfl
  rw [←he]
  exact Bound.sum _ _ fun _ _ => .ket _ (rank_le_card_width _)

theorem exact_number (hx : X.PosSemidef) : Exact (number X) X := by
  have hn : {r | Bound r X}.Nonempty := ⟨_,positive_bound hx⟩
  exact ⟨Nat.sInf_mem hn,fun _ h => Nat.sInf_le h⟩

theorem Exact.eq (h : Exact r X) : number X = r := by
  have ht := exact_number h.1.positive
  exact Nat.le_antisymm (ht.2 _ h.1) (h.2 _ ht.1)

theorem Bound.le (h : Bound r X) : number X ≤ r := (exact_number h.positive).2 _ h

theorem square_iff {X : Op A A} : Bound r X ↔ Schmidt.Bound r X := by
  rw [bound_iff_ensemble,Schmidt.bound_iff_ensemble]
  rfl

theorem square_exact_iff {X : Op A A} : Exact r X ↔ Schmidt.Exact r X := by
  simp only [Exact,Schmidt.Exact,square_iff]

end Multiplier
