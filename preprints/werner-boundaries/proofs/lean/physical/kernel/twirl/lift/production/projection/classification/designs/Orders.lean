import ShortFamily

/-! # Integer data for all admissible orders -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Explicit
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β]
  {n r : ℕ} {e : ι ≃ Fin n} {i j : ι} {U : Finset ι}

def shortData (e : ι ≃ Fin n) (q : ι) (hn : 3 ≤ Fintype.card ι) :
    Circuits ι 1 (limit 1 (shortCoeff e q)) :=
  build 1 le_rfl (shortCoeff e q) (fun _ h _ hi => short_good e q hn h hi)

theorem short_independent (q : ι) (hn : 3 ≤ Fintype.card ι) (hs : U.card ≤ 1) :
    IndependentOn (shortColumn q) U := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have he := short_ne hn q i.val
  have hu : rowVector (1 : Mat (Fin 1)) 0 ≠ 0 := norm_ne_zero_iff.mp
    ((row_unit _).trans_ne one_ne_zero)
  rw [sum_eq_single i (fun j _ h => False.elim (h (Subtype.ext
    (card_le_one.mp hs _ j.property _ i.property)))) (by simp)] at ha
  exact (smul_eq_zero.mp ha).resolve_right (smul_ne_zero he hu)

theorem short_design (e : ι ≃ Fin n) (q : ι) (hn : 3 ≤ Fintype.card ι) :
    Design (shortData e q hn) (shortColumn q) := by
  have hi := fun (U : Finset ι) (h : U.card ≤ 1) => short_independent q hn h
  have hu := row_unit (0 : Fin 1)
  refine ⟨hn,short_center q,positive_of_independent hi zero_lt_one (by omega),
    fun _ h => short_cancel e q h,hi,?_⟩
  exact fun _ => ⟨short q,(gram_scalar hu (short q)).symm,short_sum q,
    fun _ _ h => short_pair hn q h⟩

theorem short_column_integral (q i : ι) (k : Fin 1) :
    Integral (shortColumn q i k) := by
  have hk : k = 0 := Subsingleton.elim _ _
  simpa [shortColumn,rowVector,Matrix.one_apply,hk] using short_integral q i

structure Data (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) where
  C : ℝ
  circuits : Circuits ι r C
  columns : ι → Local (Fin r)
  design : Design circuits columns
  integer : ∀ i k, Integral (columns i k)
  integer_circuits : ∀ U : Finset ι, U.card = r+1 → ∀ i ∈ U, Integral (circuits.coeff U i)
  maximum : C = limit r circuits.coeff

def orderOne (e : ι ≃ Fin n) (q : ι) (hn : 3 ≤ Fintype.card ι) : Data ι 1 :=
  ⟨_,shortData e q hn,shortColumn q,short_design e q hn,short_column_integral q,
    fun _ h _ hi => (short_good e q hn h hi).1,rfl⟩

def orderHigher (e : ι ≃ Fin n) (hr : 2 ≤ r) (hn : r+1 < Fintype.card ι) : Data ι r :=
  ⟨_,longData e (by omega),longColumn r e,long_design e hr hn,long_integral e,
    fun _ _ _ hi => (outside_good e hi).1,rfl⟩

omit [DecidableEq ι] in
theorem site_count (e : ι ≃ Fin n) : Fintype.card ι = n :=
  (Fintype.card_congr e).trans (Fintype.card_fin _)

def data (e : ι ≃ Fin n) (hr : 1 ≤ r) (hn : r+1 < n) : Data ι r := by
  have := site_count e
  by_cases h : r = 1
  · subst r
    exact orderOne e (e.symm ⟨n-1,by omega⟩) (by omega)
  exact orderHigher e (by omega) (by omega)

end WBBoundary.Explicit
