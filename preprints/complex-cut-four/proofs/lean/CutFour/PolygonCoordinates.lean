import CutFour.PolygonTriangle
import Mathlib.Tactic.LinearCombination

/-! # Pair the two shorter edges against the two longer edges -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutPolygon
open scoped Matrix ComplexConjugate
noncomputable section

abbrev Vec := Fin 4 → ℂ
abbrev Perm := Equiv.Perm (Fin 4)
abbrev Quad := Pair × Pair

def torus : Set Vec := {x | ∀ i, ‖x i‖ = 1}

def fiber (p : Vec) : Set Vec := {x | x ∈ torus ∧ star p ⬝ᵥ x = 0}

def four : Set Quad := circles ×ˢ circles

def split (e : Perm) (x : Vec) : Quad := ((x (e 0), x (e 1)), (x (e 2), x (e 3)))

def join (e : Perm) (z : Quad) : Vec := fun i ↦ ![z.1.1,z.1.2,z.2.1,z.2.2] (e.symm i)

theorem split_join (e : Perm) (z : Quad) : split e (join e z) = z := by
  simp [split, join, Matrix.cons_val]

theorem join_split (e : Perm) (x : Vec) : join e (split e x) = x := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  fin_cases j <;> simp [split, join, Matrix.cons_val]

theorem continuous_join (e : Perm) : Continuous (join e) := by
  apply continuous_pi
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  fin_cases j <;> simp [join, Matrix.cons_val] <;> fun_prop

theorem split_four (e : Perm) (x : Vec) : split e x ∈ four ↔ x ∈ torus := by
  constructor
  · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ i
    obtain ⟨j,rfl⟩ := e.surjective i
    fin_cases j
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
  · exact fun h ↦ ⟨⟨h _,h _⟩,⟨h _,h _⟩⟩

theorem join_torus (e : Perm) (z : Quad) : join e z ∈ torus ↔ z ∈ four := by
  rw [← split_four e, split_join]

theorem torus_image (e : Perm) : torus = join e '' four := by
  ext x
  constructor
  · exact fun h ↦ ⟨split e x, (split_four _ _).mpr h, join_split _ _⟩
  · rintro ⟨z,hz,rfl⟩
    exact (join_torus _ _).mpr hz

theorem torus_compact : IsCompact torus := by
  rw [torus_image (Equiv.refl _)]
  exact (circles_compact.prod circles_compact).image (continuous_join _)

theorem torus_preconnected : IsPreconnected torus := by
  rw [torus_image (Equiv.refl _)]
  exact (circles_preconnected.prod circles_preconnected).image _ (continuous_join _).continuousOn

def left (e : Perm) (p : Vec) : Pair := (conj (p (e 0)), conj (p (e 1)))

def right (e : Perm) (p : Vec) : Pair := (-conj (p (e 2)), -conj (p (e 3)))

def closedQuad (a b : Pair) : Set Quad := {z | z ∈ four ∧ total a z.1 = total b z.2}

theorem split_equation (e : Perm) (p x : Vec) :
    star p ⬝ᵥ x = 0 ↔ total (left e p) (split e x).1 = total (right e p) (split e x).2 := by
  unfold dotProduct
  rw [← Equiv.sum_comp e (fun i ↦ star p i * x i), Fin.sum_univ_four]
  simp only [Pi.star_apply, Complex.star_def, total, left, right, split, neg_mul]
  constructor <;> intro h <;> linear_combination h

theorem split_closed (e : Perm) (p x : Vec) :
    split e x ∈ closedQuad (left e p) (right e p) ↔ x ∈ fiber p :=
  and_congr (split_four _ _) (split_equation _ _ _).symm

theorem fiber_image (e : Perm) (p : Vec) :
    fiber p = join e '' closedQuad (left e p) (right e p) := by
  ext x
  constructor
  · exact fun h ↦ ⟨split e x, (split_closed _ _ _).mpr h, join_split _ _⟩
  · rintro ⟨z,hz,rfl⟩
    rw [← split_closed e, split_join]
    exact hz

def order (p : Vec) : Perm := Tuple.sort (fun i ↦ ‖p i‖)

theorem sorted (p : Vec) {i j : Fin 4} (h : i ≤ j) : ‖p (order p i)‖ ≤ ‖p (order p j)‖ :=
  Tuple.monotone_sort (fun i ↦ ‖p i‖) h

theorem high_order (p : Vec) : high (left (order p) p) ≤ high (right (order p) p) := by
  simp only [high, left, right, norm_neg, Complex.norm_conj]
  exact add_le_add (sorted _ (by decide)) (sorted _ (by decide))

theorem left_low (p : Vec) : low (left (order p) p) = ‖p (order p 1)‖ - ‖p (order p 0)‖ := by
  simp only [low, left, Complex.norm_conj]
  exact abs_of_nonneg (sub_nonneg.mpr (sorted _ (by decide)))

theorem right_low (p : Vec) : low (right (order p) p) = ‖p (order p 3)‖ - ‖p (order p 2)‖ := by
  simp only [low, right, norm_neg, Complex.norm_conj]
  exact abs_of_nonneg (sub_nonneg.mpr (sorted _ (by decide)))

end
end CutPolygon
