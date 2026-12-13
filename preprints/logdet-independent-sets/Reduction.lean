import GraphBound

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace LogDet

open Matrix

variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

variable [Fintype V]

def input (t : ℚ) : Matrix V V ℚ :=
  Kq G (1 / (1-t^2)) (1/(1-t^2)*t)

def matrix (t : ℚ) : Matrix V V ℝ :=
  (input G t).map (fun z => (z : ℝ))

def base (t : ℚ) : ℝ := 1/(1-(t:ℝ)^2)

lemma matrix_eq (t : ℚ) : matrix G t = K G (base t) (base t * t) := by
  rw [matrix, input, rational_input]
  simp [base]

structure Good (t : ℚ) : Prop where
  pos : 0 < t
  lt : t < 1
  bound : ∀ i, t * (G.degree i : ℚ) < 1

variable {G} {t : ℚ}

lemma Good.denom (ht : Good G t) : 0 < 1 - (t : ℝ)^2 := by
  have hp : (0 : ℝ) < t := by exact_mod_cast ht.pos
  have hl : (t : ℝ) < 1 := by exact_mod_cast ht.lt
  nlinarith

lemma Good.rate (ht : Good G t) : base t * (1 - (t : ℝ)^2) = 1 :=
  div_mul_cancel₀ _ ht.denom.ne'

lemma Good.gain (ht : Good G t) : 1 < base t := by
  have hp : (0 : ℝ) < t := by exact_mod_cast ht.pos
  rw [base, lt_div_iff₀ ht.denom]
  nlinarith

theorem Good.spd (ht : Good G t) : (matrix G t).PosDef := by
  rw [matrix_eq]
  apply K_pos
  intro i
  have hp : (0 : ℝ) < t := by exact_mod_cast ht.pos
  have hd : 0 < base t := zero_lt_one.trans ht.gain
  have h : (t:ℝ) * (G.degree i : ℝ) < 1 := by exact_mod_cast ht.bound i
  rw [abs_of_pos (mul_pos hd hp), mul_assoc]
  exact (mul_lt_mul_of_pos_left h hd).trans_eq (mul_one _)

theorem Good.round (ht : Good G t) {S T : Finset V} (hc : Covers G T S) :
    minor (matrix G t) S ≤ (base t) ^ T.card := by
  have hk := ht.spd
  rw [matrix_eq] at hk ⊢
  have hl := cover_bound G hk (show 0 ≤ base t * (1-(t:ℝ)^2) by rw [ht.rate]; exact zero_le_one) hc
  simpa only [ht.rate, one_pow, mul_one] using hl

theorem Good.optimum (ht : Good G t) :
    IsGreatest (Set.range (minor (matrix G t))) ((base t) ^ G.indepNum) := by
  constructor
  · obtain ⟨S, h⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G)
    exact ⟨S, by rw [matrix_eq, minor_indep G _ _ h.isIndepSet, h.card_eq]⟩
  · rintro _ ⟨S, rfl⟩
    obtain ⟨T, hc⟩ := exists_covers G S
    exact (ht.round hc).trans (pow_le_pow_right₀ ht.gain.le hc.2.1.card_le_indepNum)

def objective (A : Matrix V V ℚ) (S : Finset V) : ℝ :=
  Real.log (minor (A.map (fun z => (z : ℝ))) S)

theorem Good.log_upper (ht : Good G t) {S T : Finset V} (hc : Covers G T S) :
    objective (input G t) S ≤ T.card * Real.log (base t) := by
  rw [← Real.log_pow]
  exact Real.log_le_log (minor_pos ht.spd S) (ht.round hc)

theorem Good.log_optimum (ht : Good G t) :
    IsGreatest (Set.range (objective (input G t))) ((G.indepNum : ℝ) * Real.log (base t)) := by
  rw [← Real.log_pow]
  constructor
  · obtain ⟨S, h⟩ := ht.optimum.1
    exact ⟨S, congrArg Real.log h⟩
  · rintro _ ⟨S, rfl⟩
    exact Real.log_le_log (minor_pos ht.spd S) (ht.optimum.2 ⟨S, rfl⟩)

theorem Good.transfer (ht : Good G t) {S T : Finset V} (hc : Covers G T S)
    {C : ℝ} (hC : 0 ≤ C) (hsol : ∀ B, objective (input G t) B ≤ C * objective (input G t) S) :
    G.IsIndepSet T ∧ (G.indepNum : ℝ) ≤ C * T.card := by
  refine ⟨hc.2.1, ?_⟩
  obtain ⟨B,hb⟩ := ht.log_optimum.1
  apply le_of_mul_le_mul_right _ (Real.log_pos ht.gain)
  rw [← hb, mul_assoc]
  exact (hsol B).trans (mul_le_mul_of_nonneg_left (ht.log_upper hc) hC)

def scale (V : Type*) [Fintype V] : ℚ := 1 / ((Fintype.card V : ℚ) + 2)

theorem standard (G : SimpleGraph V) [DecidableRel G.Adj] : Good G (scale V) := by
  unfold scale
  have hp : 0 < (Fintype.card V : ℚ) + 2 := by positivity
  constructor
  · positivity
  · rw [div_lt_iff₀ hp]
    linarith [Nat.cast_nonneg (α := ℚ) (Fintype.card V)]
  · intro i
    have h : (G.degree i : ℚ) < Fintype.card V :=
      by exact_mod_cast SimpleGraph.degree_lt_card_verts (G := G) i
    rw [div_mul_eq_mul_div, div_lt_iff₀ hp]
    linarith

end LogDet

