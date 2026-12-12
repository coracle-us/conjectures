import LongFamily

/-! # The centered rank-one choice and oriented two-point relations -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Explicit
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β]
  {n r : ℕ} {e : ι ≃ Fin n} {i j : ι} {U : Finset ι}

variable {q : ι}

def short (q i : ι) : ℂ := 1 - if i = q then (Fintype.card ι:ℂ) else 0

def shortCoeff (e : ι ≃ Fin n) (q : ι) (U : Finset ι) (i : ι) :=
  ∑ j ∈ U, if e i < e j then short q j else if e j < e i then -short q j else 0

def shortColumn (q i : ι) : Local (Fin 1) := short q i • rowVector 1 0

theorem short_sum (q : ι) : ∑ i, short q i = 0 := by simp [short,sum_sub_distrib]

theorem short_center (q : ι) : ∑ i, shortColumn q i = 0 := by
  unfold shortColumn
  rw [← Finset.sum_smul,short_sum,zero_smul]

theorem short_integral (q i : ι) : Integral (short q i) := by
  refine ⟨1 - if i = q then (Fintype.card ι : ℤ) else 0,?_⟩
  by_cases h : i = q <;> simp [short,h]

theorem short_ne (hn : 3 ≤ Fintype.card ι) (q i : ι) : short q i ≠ 0 := by
  unfold short
  split
  · intro h
    have he := sub_eq_zero.mp h
    have : 1 = Fintype.card ι := by exact_mod_cast he
    omega
  simp

theorem short_pair (hn : 3 ≤ Fintype.card ι) (q : ι) (_hne : i ≠ j) :
    short q i + short q j ≠ 0 := by
  have h : 3 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast hn
  intro he
  have hg := congrArg Complex.re he
  unfold short at hg
  split_ifs at hg <;> simp at hg <;> linarith

omit [Fintype ι] in
theorem order_pair (e : ι ≃ Fin n) (h : U.card = 2) :
    ∃ i j, e i < e j ∧ U = {i,j} := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h
  rcases lt_or_gt_of_ne (e.injective.ne hij) with h|h
  · exact ⟨i,j,h,rfl⟩
  exact ⟨j,i,h,pair_comm _ _⟩

theorem short_coeff (q : ι) (h : e i < e j) :
    shortCoeff e q {i,j} i = short q j ∧ shortCoeff e q {i,j} j = -short q i := by
  have hij := fun he : i = j => h.ne (congrArg e he)
  simp only [shortCoeff,sum_pair hij]
  simp [h,not_lt.mpr h.le]

theorem short_good (e : ι ≃ Fin n) (q : ι) (hn : 3 ≤ Fintype.card ι)
    (h : U.card = 2) (hi : i ∈ U) :
    Integral (shortCoeff e q U i) ∧ shortCoeff e q U i ≠ 0 := by
  obtain ⟨a,b,hab,rfl⟩ := order_pair e h
  simp only [mem_insert,mem_singleton] at hi
  obtain rfl|rfl := hi
  · rw [(short_coeff q hab).1]
    exact ⟨short_integral _ _,short_ne hn _ _⟩
  rw [(short_coeff q hab).2]
  obtain ⟨z,hz⟩ := short_integral q a
  exact ⟨⟨-z,by rw [Int.cast_neg,hz]⟩,neg_ne_zero.mpr (short_ne hn _ _)⟩

theorem short_cancel (e : ι ≃ Fin n) (q : ι) (h : U.card = 2) :
    ∑ i ∈ U, shortCoeff e q U i • shortColumn q i = 0 := by
  obtain ⟨i,j,he,rfl⟩ := order_pair e h
  have hij := fun h : i = j => he.ne (congrArg e h)
  rw [sum_pair hij,(short_coeff q he).1,(short_coeff q he).2,
    shortColumn,shortColumn,smul_smul,smul_smul,neg_mul,mul_comm (short q j),neg_smul,
    add_neg_cancel]

end WBBoundary.Explicit
