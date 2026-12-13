import Pencils.AtomGram

/-!
A single row satisfying the local Hankel identities is a scalar multiple
of a product of homogeneous binary evaluations. The two possible choices in
one direction are (1, r) for a finite ratio r, and (0, 1) for a row supported
on the upper face. This also covers factors at infinity.
-/

noncomputable section
namespace Pencils

variable {ι : Type} [DecidableEq ι] {m : ι → ℕ} {w : (ι → ℕ) → ℝ}

namespace Atom

private theorem update_le {x : ι → ℕ} {i : ι} {k : ℕ} (hx : x ≤ m) (hk : k ≤ m i) :
    Function.update x i k ≤ m := by
  intro j
  by_cases h : j = i
  · subst j; simpa using hk
  simpa [h] using hx j

/-- A nonzero value in the shorter box determines a common ratio for every
line in this direction. Otherwise the whole row is supported at the top. -/
private theorem one_coordinate (h : OneRow m w) (i : ι) :
    ∃ (b : ℕ) (u v : ℝ), b ≤ m i ∧ (u ≠ 0 ∨ v ≠ 0) ∧
      ∀ x, x ≤ m → w x = (u ^ (m i - x i) * v ^ x i) * w (Function.update x i b) := by
  by_cases he : ∃ y, Short m i y ∧ w y ≠ 0
  · obtain ⟨y, hy, hn⟩ := he
    let r := w (inc i y) / w y
    have step (z) (hz : Short m i z) : w (inc i z) = r * w z := by
      unfold r
      rw [div_mul_eq_mul_div, eq_div_iff hn, mul_comm (w (inc i y))]
      exact h i z y hz hy
    refine ⟨0, 1, r, Nat.zero_le _, Or.inl one_ne_zero, ?_⟩
    intro x hx
    have recLine (k : ℕ) (hk : k ≤ m i) :
        w (Function.update x i k) = r ^ k * w (Function.update x i 0) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hkm : k ≤ m i := by omega
        have hz : Short m i (Function.update x i k) :=
          ⟨update_le hx hkm, by simpa using hk⟩
        have hs := step _ hz
        simp only [inc, Function.update_self, Function.update_idem] at hs
        rw [hs, ih hkm, pow_succ]
        ring
    simpa only [Function.update_eq_self, one_pow, one_mul] using recLine (x i) (hx i)
  · refine ⟨m i, 0, 1, le_rfl, Or.inr one_ne_zero, ?_⟩
    intro x hx
    rcases (hx i).eq_or_lt with htop | hlt
    · rw [← htop, Function.update_eq_self]
      simp
    · have hz : w x = 0 := by
        by_contra hn
        exact he ⟨x, ⟨hx, hlt⟩, hn⟩
      rw [zero_pow (Nat.sub_pos_of_lt hlt).ne', hz, zero_mul, zero_mul]

/-- Evaluate at a common corner b by replacing one coordinate at a time. -/
private theorem collect (b : ι → ℕ) (u v : ι → ℝ) (hb : b ≤ m)
    (h : ∀ (i : ι) (x : ι → ℕ), x ≤ m →
      w x = (u i ^ (m i - x i) * v i ^ x i) * w (Function.update x i (b i)))
    (x : ι → ℕ) (hx : x ≤ m) (s : Finset ι) :
    w x = (∏ i ∈ s, u i ^ (m i - x i) * v i ^ x i) *
      w (fun j => if j ∈ s then b j else x j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let z := fun j => if j ∈ s then b j else x j
    have hz : z ≤ m := by
      intro j
      unfold z
      split
      · exact hb j
      · exact hx j
    have hz' : z i = x i := if_neg hi
    have hz'' : Function.update z i (b i) = fun j => if j ∈ insert i s then b j else x j := by
      funext j
      by_cases hji : j = i
      · subst j; simp
      simp [hji, z]
    have hs := h i z hz
    rw [hz', hz''] at hs
    rw [ih, hs, Finset.prod_insert hi]
    ring

variable [Fintype ι]

/-- The common corner coefficient cannot vanish for a nonzero row. -/
theorem one_row_eval (h : OneRow m w) (hne : ∃ x : Grid m, w (coords x) ≠ 0) :
    ∃ (c : ℝ) (u v : ι → ℝ), c ≠ 0 ∧ (∀ i, u i ≠ 0 ∨ v i ≠ 0) ∧
      ∀ x : Grid m, w (coords x) = c * evalReal m u v x := by
  choose b u v hb huv hs using one_coordinate h
  have he (x : Grid m) : w (coords x) = w b * evalReal m u v x := by
    rw [mul_comm]
    simpa only [Finset.mem_univ, if_true, evalReal, coords] using
      collect b u v hb hs (coords x) (coords_le x) Finset.univ
  refine ⟨w b, u, v, ?_, huv, he⟩
  obtain ⟨x, hx⟩ := hne
  intro hz
  exact hx (by rw [he, hz, zero_mul])

end Atom

/-- A real positive semidefinite multihankel matrix below the threshold
admits precisely rank many strictly positive weighted binary evaluations. -/
theorem real_atoms {ι : Type} [Fintype ι] [DecidableEq ι] (h : GramThreshold ι)
    (m : ι → ℕ) (M : Matrix (Grid m) (Grid m) ℝ) (hm : ∀ i, 1 ≤ m i)
    (hpsd : M.PosSemidef) (hh : MatrixHankel m M) (hb : Below m M.rank) : RealAtoms m M := by
  obtain ⟨w, hw, hs⟩ := Atom.matrix_rows h m M hm hpsd hh hb
  have hn := Atom.row_nonzero M (fun t x => w t (Atom.coords x)) hs
  choose c u v hc huv he using fun t => Atom.one_row_eval (hw t) (hn t)
  refine ⟨fun t => c t ^ 2, u, v, fun t => sq_pos_of_ne_zero (hc t), huv, ?_⟩
  intro x y
  rw [hs]
  apply Finset.sum_congr rfl
  intro t _
  rw [he, he]
  ring

end Pencils
