import MomentOperators

/-! # The explicit physical separator and its noise and error budgets -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations
open scoped ComplexConjugate ComplexOrder MatrixOrder
namespace WBBoundary.Physical

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty β]
  {r : ℕ} {C s : ℝ} {L : Set (Setoid α)} {X Z : Operator α β}

def white (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] : Operator α β :=
  (Fintype.card (Word α β) : ℝ)⁻¹ • (1 : Operator α β)

def bstar (α : Type*) [Fintype α] (r : ℕ) (C : ℝ) := B (Fintype.card α) r C (H α)
def cap (α : Type*) [Fintype α] (r : ℕ) (C : ℝ) := Kmax (Fintype.card α) r C (H α)

def fraction (α : Type*) [Fintype α] (r : ℕ) (C s : ℝ) :=
  delta (bstar α r C) (cap α r C) s

def witness (β : Type*) [DecidableEq β] (c : Circuits α r C) (s : ℝ) : Operator α β :=
  Wop β c (bstar α r C) s

theorem white_trace (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Nonempty β] : (white α β).trace = 1 := by
  have h : (Fintype.card (Word α β) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Word α β)).ne'
  rw [white,trace_smul,trace_one,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast,inv_mul_cancel₀ h]

theorem white_positive (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    (white α β).PosSemidef := Matrix.PosSemidef.one.smul (by positivity : 0 ≤
      (Fintype.card (Word α β):ℝ)⁻¹)

theorem white_bounds (c : Circuits α r C) (q : α) :
    (observables β c).mass (white α β) = 1 ∧ 0 ≤ (observables β c).R (white α β) ∧
      (observables β c).K (white α β) ≤ cap α r C := by
  obtain ⟨hr,_,_,hk⟩ := positive_bounds c q (white_positive α β)
  rw [white_trace,Complex.one_re,mul_one] at hk
  exact ⟨by rw [mass_apply,white_trace,Complex.one_re],hr,hk⟩

omit [DecidableEq α] in
theorem bstar_pos (c : Circuits α r C) (hn : 0 < Fintype.card α) : 0 < bstar α r C := by
  have hh := H_pos α
  have hc := zero_lt_one.trans_le c.size
  unfold bstar B WBBoundary.factor
  positivity

theorem cap_nonneg (α : Type*) [Fintype α] (r : ℕ) (C : ℝ) : 0 ≤ cap α r C := by
  have hh := H_pos α
  unfold cap Kmax
  positivity

theorem witness_valid (c : Circuits α r C) (hL : AtLeast (r+1) L)
    (hn : r+1 < Fintype.card α) (s : ℝ) (hx : X ∈ tested β L) :
    0 ≤ (trace (X * witness β c s)).re := by
  rw [witness,Wop_read]
  exact Readings.W_nonneg ((generated c hL (by omega)).quadratic hn hx)
    (bstar_pos c (by omega)) s

theorem witness_margin (c : Circuits α r C) (q : α) (hs : 0 < s)
    (ht : X.trace = 1) (hr : (observables β c).R X = s) (hk : (observables β c).K X = 0) :
    let d := fraction α r C s
    0 < d ∧ d < 1 ∧ (trace (mix X (white α β) d * witness β c s)).re ≤ -d*s^2 := by
  have hb := (bstar_pos c (Fintype.card_pos_iff.mpr (Nonempty.intro q))).le
  have hm := cap_nonneg α r C
  obtain ⟨hw,hwr,hwk⟩ := white_bounds (β:=β) c q
  obtain ⟨hd,hd'⟩ := delta_range hb hm hs
  refine ⟨hd,hd',?_⟩
  rw [witness,Wop_read]
  exact Readings.W_noise (by rw [mass_apply,ht,Complex.one_re]) hr hk hw hwr hwk hb hm hs

theorem robust (c : Circuits α r C) (hL : AtLeast (r+1) L)
    (hn : r+1 < Fintype.card α) (hs : 0 < s)
    (ht : X.trace = 1) (hr : (observables β c).R X = s) (hk : (observables β c).K X = 0)
    {eT eR eK : ℝ}
    (ht' : Z.trace.re ≤ (mix X (white α β) (fraction α r C s)).trace.re + eT)
    (hr' : (observables β c).R (mix X (white α β) (fraction α r C s)) - eR ≤ (observables β c).R Z)
    (hk' : (observables β c).K Z ≤ (observables β c).K (mix X (white α β) (fraction α r C s)) + eK)
    (he : bstar α r C * eK + 2*s*eR + s^2*eT < fraction α r C s * s^2) :
    Z ∉ tested β L := by
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card α by omega)
  obtain ⟨hw,hwr,hwk⟩ := white_bounds (β:=β) c q
  exact (generated c hL (by omega)).robust_exclusion hn (H_pos _)
    (by rw [mass_apply,ht,Complex.one_re]) hr hk hw hwr hwk (cap_nonneg _ _ _) hs rfl rfl
    ht' hr' hk' he

end WBBoundary.Physical
