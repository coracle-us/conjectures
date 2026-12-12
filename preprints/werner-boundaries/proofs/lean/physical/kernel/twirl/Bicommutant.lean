import WMomentKernel
import Mathlib.LinearAlgebra.Projection

/-!
# A finite-group bicommutant argument

Average a linear projection onto the representation span so it intertwines
left multiplication by the group. Every column block of the averaged map
then belongs to the commutant. A matrix commuting with all these blocks
therefore belongs to the original span. No unitarity is required.
-/

set_option autoImplicit false
noncomputable section
open Finset Matrix
namespace WBBoundary.Collective

abbrev Square (n : Type) := Matrix n n ℂ

variable {n : Type} [DecidableEq n] [Fintype n]

def columnBlock (P : Square n →ₗ[ℂ] Square n) (a b : n) : Square n :=
  Matrix.of fun i j => P (Matrix.single j a 1) i b

theorem unit_column_expansion (X : Square n) (j a : n) :
    X * Matrix.single j a 1 = ∑ k, X k j • Matrix.single k a (1:ℂ) := by
  ext i b
  by_cases hab : a = b
  · subst b
    simp [Matrix.mul_apply,Matrix.sum_apply,Matrix.single_apply,mul_ite]
  · simp [Matrix.mul_apply,Matrix.sum_apply,hab]

theorem identity_columns (n : Type) [DecidableEq n] [Fintype n] :
    (1 : Square n) = ∑ j : n, Matrix.single j j (1:ℂ) := by
  ext i b
  by_cases he : i = b
  · subst b
    simp [Matrix.sum_apply,Matrix.single_apply]
  · have h (j : n) : ¬(j = i ∧ j = b) := fun h => he (h.1.symm.trans h.2)
    simp [Matrix.sum_apply,h,he]

theorem block_right (P : Square n →ₗ[ℂ] Square n) (X : Square n) (a b i j : n) :
    (columnBlock P a b * X) i j = P (X * Matrix.single j a 1) i b := by
  rw [unit_column_expansion,map_sum]
  simp only [Matrix.mul_apply,columnBlock,Matrix.of_apply,Matrix.sum_apply,map_smul,
    Matrix.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro k _
  rw [mul_comm]

theorem block_left (P : Square n →ₗ[ℂ] Square n) (X : Square n) (a b i j : n) :
    (X * columnBlock P a b) i j = (X * P (Matrix.single j a 1)) i b := by
  simp only [Matrix.mul_apply,columnBlock,Matrix.of_apply]

theorem block_commute {P : Square n →ₗ[ℂ] Square n} {X : Square n}
    (hp : ∀ A, P (X*A) = X * P A) (a b : n) :
    X * columnBlock P a b = columnBlock P a b * X := by
  ext i j
  rw [block_left,block_right,hp]

theorem block_commute_eval {P : Square n →ₗ[ℂ] Square n} {X : Square n}
    (h : ∀ a b, X * columnBlock P a b = columnBlock P a b * X) :
    P X = X * P 1 := by
  have hcol (j : n) : P (X * Matrix.single j j 1) = X * P (Matrix.single j j 1) := by
    ext i b
    rw [← block_right,← block_left,h]
  calc
    P X = P (X*1) := by rw [Matrix.mul_one]
    _ = X * P 1 := by
      rw [identity_columns,Finset.mul_sum,map_sum,map_sum,Finset.mul_sum]
      exact sum_congr rfl (fun j _ => hcol j)

variable {G : Type} [Group G] [Fintype G]

def averageLeft (V : G → Square n) (P : Square n →ₗ[ℂ] Square n) :
    Square n →ₗ[ℂ] Square n :=
  ∑ g, (LinearMap.mulLeft ℂ (V g)).comp (P.comp (LinearMap.mulLeft ℂ (V g⁻¹)))

theorem average_eval (V : G → Square n) (P : Square n →ₗ[ℂ] Square n) (A : Square n) :
    averageLeft V P A = ∑ g, V g * P (V g⁻¹ * A) := by
  rw [averageLeft,LinearMap.sum_apply]
  rfl

theorem average_intertwines {V : G → Square n} (hm : ∀ g h, V g * V h = V (g*h))
    (P : Square n →ₗ[ℂ] Square n) (h : G) (A : Square n) :
    averageLeft V P (V h * A) = V h * averageLeft V P A := by
  rw [average_eval,average_eval,Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft h) (fun g => V g * P (V g⁻¹ * (V h * A)))]
  apply sum_congr rfl
  intro g _
  change V (h*g) * P (V (h*g)⁻¹ * (V h * A)) = _
  rw [← Matrix.mul_assoc _ (V h) A, hm, _root_.mul_inv_rev, _root_.mul_assoc,inv_mul_cancel,mul_one,
    ← Matrix.mul_assoc (V h),hm]

omit [Fintype G] in
theorem left_stable {V : G → Square n} (hm : ∀ g h, V g * V h = V (g*h))
    (g : G) {A : Square n} (h : A ∈ Submodule.span ℂ (Set.range V)) :
    V g * A ∈ Submodule.span ℂ (Set.range V) := by
  induction h using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨k,rfl⟩ := hA
    exact Submodule.subset_span ⟨g*k,(hm _ _).symm⟩
  | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
  | add A B _ _ ih ik => rw [Matrix.mul_add]; exact Submodule.add_mem _ ih ik
  | smul z A _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ih

theorem finite_bicommutant {V : G → Square n} (h₁ : V 1 = 1)
    (hm : ∀ g h, V g * V h = V (g*h)) {X : Square n}
    (h : ∀ Y : Square n, (∀ g, V g * Y = Y * V g) → X*Y = Y*X) :
    X ∈ Submodule.span ℂ (Set.range V) := by
  let S := Submodule.span ℂ (Set.range V)
  obtain ⟨W,hW⟩ := S.exists_isCompl
  let P := S.projection W hW
  have hFix (g : G) : P (V g) = V g :=
    Submodule.projection_apply_of_mem_left hW (Submodule.subset_span ⟨g,rfl⟩)
  have hBlock (a b : n) : X * columnBlock (averageLeft V P) a b =
      columnBlock (averageLeft V P) a b * X :=
    h _ (fun g => block_commute (average_intertwines hm P g) a b)
  have hId : averageLeft V P 1 = (Fintype.card G : ℂ) • (1 : Square n) := by
    rw [average_eval]
    simp only [Matrix.mul_one,hFix,hm,mul_inv_cancel,h₁,sum_const,card_univ,Nat.cast_smul_eq_nsmul]
  have hIn : averageLeft V P X ∈ S := by
    rw [average_eval]
    apply Submodule.sum_mem
    exact fun g _ => left_stable hm g (Submodule.projection_apply_mem hW _)
  rw [block_commute_eval hBlock,hId,mul_smul_comm,Matrix.mul_one] at hIn
  have hn : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simpa only [inv_smul_smul₀ hn] using S.smul_mem (Fintype.card G : ℂ)⁻¹ hIn

end WBBoundary.Collective
