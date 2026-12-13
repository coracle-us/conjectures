import Pencils.Model

/-!
Action of a real shear on homogeneous monomials. A row of degree n represents
n factors of the new first coordinate. The triangular recursion below and its
reverse transport linear conditions both on columns and on adjacent pairs.
-/

noncomputable section
namespace Pencils.Chart

variable {ι E : Type} [DecidableEq ι] [AddCommGroup E] [Module ℝ E]

/-- One step replaces an old first factor by a new one. -/
private def row (i : ι) (t : ℝ) (g : (ι → ℕ) → E) : ℕ → (ι → ℕ) → E
  | 0, x => g x
  | n + 1, x => row i t g n x + t • row i t g n (inc i x)

/-- Shear the first binary variable in coordinate i by t times the second. -/
def shear (m : ι → ℕ) (i : ι) (t : ℝ) (g : (ι → ℕ) → E) (x : ι → ℕ) : E :=
  row i t g (m i - x i) x

/-- Closure under the operations needed in a shear and in its inverse. -/
def Closed (P : E → Prop) : Prop :=
  ∀ a b, P a → P b → ∀ c : ℝ, P (a + c • b)

/-- Forwards, form the rows from the original columns. Backwards, undo one
factor at a time, using the next column of the preceding degree. -/
private theorem row_iff (i : ι) (t : ℝ) (g : (ι → ℕ) → E)
    (s : (ι → ℕ) → Prop) (d : (ι → ℕ) → ℕ)
    (step : ∀ x, s x → 0 < d x → s (inc i x) ∧ d (inc i x) + 1 = d x)
    (P : E → Prop) (hp : Closed P) :
    (∀ x, s x → P (row i t g (d x) x)) ↔ ∀ x, s x → P (g x) := by
  constructor
  · intro h
    have back (n : ℕ) (x) (hx : s x) (hn : n ≤ d x) : P (row i t g (d x - n) x) := by
      induction n generalizing x with
      | zero => simpa using h x hx
      | succ n ih =>
        obtain ⟨hy, hd⟩ := step x hx (by omega)
        have a := ih x hx (by omega)
        have b := ih (inc i x) hy (by omega)
        rw [show d x - n = d x - (n + 1) + 1 by omega, row] at a
        rw [show d (inc i x) - n = d x - (n + 1) by omega] at b
        simpa only [neg_smul, add_neg_cancel_right] using hp _ _ a b (-t)
    intro x hx
    simpa only [Nat.sub_self, row] using back (d x) x hx le_rfl
  · intro h
    have forward (n : ℕ) (x) (hx : s x) (hn : n ≤ d x) : P (row i t g n x) := by
      induction n generalizing x with
      | zero => exact h x hx
      | succ n ih =>
        obtain ⟨hy, hd⟩ := step x hx (by omega)
        rw [row]
        exact hp _ _ (ih x hx (by omega)) (ih (inc i x) hy (by omega)) t
    exact fun x hx => forward (d x) x hx le_rfl

private theorem inc_le {m x : ι → ℕ} {i : ι} (hx : Short m i x) : inc i x ≤ m := by
  intro j
  by_cases h : j = i
  · subst j
    simpa [inc] using hx.2
  simpa [inc, h] using hx.1 j

/-- The transformed columns still span. -/
theorem full_shear {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ι → ℕ} {g : (ι → ℕ) → H} (hg : Full m g) (i : ι) (t : ℝ) :
    Full m (shear m i t g) := by
  let S := Submodule.span ℝ (shear m i t g '' Set.Iic m)
  have hp : Closed (fun x => x ∈ S) :=
    fun _ _ ha hb t => S.add_mem ha (S.smul_mem t hb)
  have step (x : ι → ℕ) (hx : x ≤ m) (hd : 0 < m i - x i) :
      inc i x ≤ m ∧ m i - inc i x i + 1 = m i - x i := by
    refine ⟨inc_le ⟨hx, by omega⟩, ?_⟩
    simp only [inc, Function.update_self]
    omega
  have hall := (row_iff i t g (fun x => x ≤ m) (fun x => m i - x i) step _ hp).mp
    (fun x hx => Submodule.subset_span (s := shear m i t g '' Set.Iic m) ⟨x, hx, rfl⟩)
  unfold Full at hg ⊢
  apply top_unique
  rw [← hg, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact hall x hx

private theorem inc_comm (i j : ι) (x : ι → ℕ) : inc i (inc j x) = inc j (inc i x) := by
  by_cases h : i = j
  · subst j; rfl
  simp only [inc, Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
  exact Function.update_comm (Ne.symm h) _ _ _

/-- The first component of a pair has one additional first factor precisely
when the shear and the step are in the same direction. -/
private theorem row_pair (i j : ι) (t : ℝ) (g : (ι → ℕ) → E) (n : ℕ) (x : ι → ℕ) :
    row i t (fun z => (g z + (if i = j then t else 0) • g (inc j z), g (inc j z))) n x =
      (row i t g (n + if i = j then 1 else 0) x, row i t g n (inc j x)) := by
  induction n generalizing x with
  | zero =>
    by_cases h : i = j
    · subst j; simp [row]
    · simp [row, h]
  | succ n ih =>
    simp only [row, ih, Nat.succ_add]
    rw [inc_comm j i]
    rfl

/-- A linear law on adjacent pairs holds after a shear iff it holds for the
old pairs with the same two-by-two change in that direction. -/
theorem pair_iff (m : ι → ℕ) (i j : ι) (t : ℝ) (g : (ι → ℕ) → E)
    (P : E × E → Prop) (hp : Closed P) :
    (∀ x, Short m j x → P (shear m i t g x, shear m i t g (inc j x))) ↔
      ∀ x, Short m j x → P (g x + (if i = j then t else 0) • g (inc j x), g (inc j x)) := by
  let d := fun x : ι → ℕ => m i - x i - (if i = j then 1 else 0)
  have step (x : ι → ℕ) (hx : Short m j x) (hd : 0 < d x) :
      Short m j (inc i x) ∧ d (inc i x) + 1 = d x := by
    dsimp [d] at hd ⊢
    refine ⟨⟨inc_le ⟨hx.1, by omega⟩, ?_⟩, ?_⟩
    · by_cases h : i = j
      · subst j
        simp only [inc, Function.update_self, if_true] at hd ⊢
        omega
      · simpa [inc, Ne.symm h] using hx.2
    · simp only [inc, Function.update_self]
      omega
  rw [← row_iff i t (fun z => (g z + (if i = j then t else 0) • g (inc j z), g (inc j z)))
    (Short m j) d step P hp]
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro hx
  rw [row_pair]
  by_cases h : i = j
  · subst j
    have hx' := hx.2
    simp only [shear, d, inc, Function.update_self, if_true]
    rw [show m i - x i - 1 + 1 = m i - x i by omega, Nat.sub_sub]
  · simp [shear, d, inc, h]

end Pencils.Chart
