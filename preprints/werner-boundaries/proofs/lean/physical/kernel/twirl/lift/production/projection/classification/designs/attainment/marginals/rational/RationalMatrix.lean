import RationalReadings

/-! # Arithmetic for matrices with real rational entries -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit WBBoundary.Attainment WBBoundary.Marginals
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Rational
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {S : Finset ι}
  {A : Matrix β α ℂ} {X : Operator ι β}


namespace Q

variable {x y : ℂ}

theorem zero : Q 0 := ⟨0,by simp⟩
theorem one : Q 1 := ⟨1,by simp⟩
theorem two : Q 2 := ⟨2,by simp⟩
theorem three : Q 3 := ⟨3,by simp⟩
theorem nat (n : ℕ) : Q n := ⟨n,by simp⟩
theorem int (n : ℤ) : Q n := ⟨n,by simp⟩
theorem rat (n : ℚ) : Q n := ⟨n,rfl⟩
theorem integral (h : Explicit.Integral x) : Q x := by obtain ⟨n,rfl⟩ := h; exact int _
theorem add (h : Q x) (g : Q y) : Q (x+y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a+b,by simp⟩
theorem mul (h : Q x) (g : Q y) : Q (x*y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a*b,by simp⟩
theorem sub (h : Q x) (g : Q y) : Q (x-y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a-b,by simp⟩
theorem div (h : Q x) (g : Q y) : Q (x/y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a/b,by simp⟩
theorem inv (h : Q x) : Q x⁻¹ := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨a⁻¹,by simp⟩
theorem pow (h : Q x) (n : ℕ) : Q (x^n) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨a^n,by simp⟩
theorem conjugate (h : Q x) : Q (star x) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨a,by simp⟩
theorem sum {γ : Type} {s : Finset γ} {f : γ → ℂ} (h : ∀ i ∈ s, Q (f i)) :
    Q (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h _ (mem_insert_self _ _)).add (ih (fun _ h' => h _ (mem_insert_of_mem h')))
theorem select (p : Prop) [Decidable p] (h : Q x) (g : Q y) :
    Q (if p then x else y) := by split <;> assumption
theorem real {t : ℝ} (h : Q t) : ∃ q : ℚ, t = q := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,Complex.ofReal_injective (by simpa using ha)⟩

end Q

namespace Entries
variable {a : ℝ} {b : ℂ} {M N : Matrix α β ℂ}

theorem one (α : Type) [DecidableEq α] : Entries (1 : Mat α) := by
  intro i j
  rw [Matrix.one_apply]
  exact Q.select _ Q.one Q.zero

omit [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β] in
theorem add (h : Entries M) (g : Entries N) : Entries (M + N) :=
  fun i j => (h i j).add (g i j)

omit [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β] in
theorem sub (h : Entries M) (g : Entries N) : Entries (M - N) :=
  fun i j => (h i j).sub (g i j)

omit [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β] in
theorem smul (ha : Q a) (h : Entries M) : Entries (a • M) :=
  fun i j => (ha.mul (h i j))

omit [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β] in
theorem cmul (hb : Q b) (h : Entries M) : Entries (b • M) :=
  fun i j => (hb.mul (h i j))

omit [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β] in
theorem sum {γ : Type} {s : Finset γ} {F : γ → Matrix α β ℂ} (h : ∀ i ∈ s, Entries (F i)) :
    Entries (∑ i ∈ s, F i) := by
  intro u v
  rw [Matrix.sum_apply]
  exact Q.sum (fun i hi => h i hi u v)

omit [DecidableEq ι] [Fintype β] [Nonempty β] in
theorem permutation (σ : Perm ι) : Entries (P β σ) := by
  intro u v
  rw [P,Matrix.of_apply]
  exact Q.select _ Q.one Q.zero

omit [Nonempty β] in
theorem read (h : Entries X) (σ : Perm ι) : Q (readings X σ) := by
  rw [read_entries]
  exact Q.sum (fun _ _ => h _ _)

omit [Nonempty β] in
theorem uniform : Entries (white ι β) := by
  rw [white]
  apply smul _ (one _)
  rw [Complex.ofReal_inv,Complex.ofReal_natCast]
  exact (Q.nat _).inv

omit [Nonempty α] in
theorem reference (ha : Aᴴ * A = 1) : Entries (base ι A) := by
  apply rational_invariant (base_werner A)
  intro σ
  rw [base,lift_read ha]
  exact uniform.read σ

theorem gram {r : ℕ} (D : Data ι r) : Entries (gramOf D.columns) := by
  intro i j
  rw [gramOf,Matrix.of_apply,PiLp.inner_apply]
  apply Q.sum
  intro k _
  rw [RCLike.inner_apply]
  exact (Q.integral (D.integer _ _)).mul (Q.integral (D.integer _ _)).conjugate

end Entries
end WBBoundary.Rational
