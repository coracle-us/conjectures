import WBClassification
import Mathlib.LinearAlgebra.Lagrange

/-! # Integer nodes and the exact binomial weights -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Explicit
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β]
  {n r : ℕ} {e : ι ≃ Fin n} {i j : ι} {U : Finset ι}

def node (e : ι ≃ Fin n) (i : ι) : ℂ := ((e i).val : ℂ) + 1

def weight (e : ι ≃ Fin n) (i : ι) : ℂ :=
  (-1 : ℂ)^(n-1-(e i).val) * (Nat.choose (n-1) (e i).val : ℂ)

def denominator (e : ι ≃ Fin n) (U : Finset ι) (i : ι) : ℂ :=
  ∏ j ∈ U.erase i, (node e i - node e j)

def outside (e : ι ≃ Fin n) (U : Finset ι) (i : ι) : ℂ :=
  ∏ j ∈ Uᶜ, (node e i - node e j)

omit [Fintype ι] [DecidableEq ι] in
theorem node_injective (e : ι ≃ Fin n) : Function.Injective (node e) := by
  intro i j h
  apply e.injective
  unfold node at h
  exact Fin.ext (by exact_mod_cast (add_right_cancel h))

theorem falling_product (k : ℕ) :
    ∏ j ∈ range k, ((k : ℂ) - j) = (k.factorial : ℂ) := by
  rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod,← prod_range_reflect]
  apply prod_congr rfl
  intro j hj
  have he : k - (k-1-j) = j+1 := by have := mem_range.mp hj; omega
  rw [← Nat.cast_sub (by omega),he]

theorem erased_product (k m : ℕ) :
    ∏ j ∈ (range (k+m+1)).erase k, ((k : ℂ) - j) =
      (k.factorial:ℂ) * (-1)^m * (m.factorial:ℂ) := by
  induction m with
  | zero =>
    rw [Nat.add_zero,range_add_one,erase_insert (by simp),falling_product]
    simp
  | succ m ih =>
    rw [show k+m.succ+1 = (k+m+1)+1 by omega,range_add_one,
      erase_insert_of_ne (by omega),prod_insert (by simp),ih,Nat.factorial_succ,pow_succ]
    push_cast
    ring

theorem denom_full (e : ι ≃ Fin n) (i : ι) :
    denominator e univ i =
      ((e i).val.factorial:ℂ) * (-1)^(n-1-(e i).val) * ((n-1-(e i).val).factorial:ℂ) := by
  have he : (e i).val + (n-1-(e i).val) + 1 = n := by have := (e i).isLt; omega
  rw [denominator,← erased_product,he]
  apply prod_bij (fun j _ => (e j).val)
  · intro j hj
    exact mem_erase.mpr ⟨fun h => (mem_erase.mp hj).1 (e.injective (Fin.ext h)),
      mem_range.mpr (e j).isLt⟩
  · exact fun _ _ _ _ h => e.injective (Fin.ext h)
  · intro k hk
    obtain ⟨hne,hlt⟩ := mem_erase.mp hk
    let x : Fin n := ⟨k,mem_range.mp hlt⟩
    refine ⟨e.symm x,mem_erase.mpr ⟨?_,mem_univ _⟩,by rw [e.apply_symm_apply]⟩
    intro h
    apply hne
    rw [← h,e.apply_symm_apply]
  intro j _
  unfold node
  ring

theorem weight_product (e : ι ≃ Fin n) (i : ι) :
    weight e i * denominator e univ i = ((n-1).factorial : ℂ) := by
  have hk : (e i).val ≤ n - 1 := by have := (e i).isLt; omega
  have h : ∀ a : ℕ, (-1:ℂ)^a * (-1)^a = 1 := fun a => by rw [← mul_pow]; simp
  rw [weight,denom_full]
  calc
    _ = ((-1:ℂ)^(n-1-(e i).val) * (-1)^(n-1-(e i).val)) *
        (↑((n-1).choose (e i).val) * ↑(e i).val.factorial * ↑(n-1-(e i).val).factorial) := by ring
    _ = _ := by rw [h,one_mul]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

theorem weight_ne (e : ι ≃ Fin n) (i : ι) : weight e i ≠ 0 := by
  apply left_ne_zero_of_mul (b := denominator e univ i)
  rw [weight_product]
  exact_mod_cast (Nat.factorial_pos _).ne'

end WBBoundary.Explicit
