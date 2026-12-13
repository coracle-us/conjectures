import Pencils.Model

noncomputable section
open scoped RealInnerProductSpace
open Module (finrank)
namespace Pencils

variable {ι H : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]


variable {m x y : ι → ℕ} {g : (ι → ℕ) → H} {i : ι} {T : Module.End ℝ H}
open Function
omit [Fintype ι] [FiniteDimensional ℝ H] in
theorem Along.walk (h : Along m g T i) (hx : x ≤ m) (hy : y ≤ m)
    (p q n : ℕ) (hp : p+n ≤ m i) (hq : q+n ≤ m i) :
    ⟪T (g (update x i (p+n))),g (update y i q)⟫ =
      ⟪T (g (update x i p)),g (update y i (q+n))⟫ := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    have hu {z : ι → ℕ} (hz : z ≤ m) {k : ℕ} (hk : k < m i) :
        Short m i (update z i k) := by
      refine ⟨?_,by simpa using hk⟩
      intro j
      by_cases he : j = i
      · subst j; simpa using hk.le
      · simpa [he] using hz j
    have step := h _ _ (hu hx (show p + n < m i by omega))
                        (hu hy (show q < m i by omega))
    simp only [inc, update_self, update_idem] at step
    rw [Nat.add_succ, step, ih (q+1) (by omega) (by omega)]
    rw [show q+1+n = q+(n+1) by omega]

omit [Fintype ι] [FiniteDimensional ℝ H] in
theorem Along.swap (h : Along m g T i) (hx : x ≤ m) (hy : y ≤ m) :
    ⟪T (g x),g y⟫ =
      ⟪T (g (update x i (y i))),g (update y i (x i))⟫ := by
  rcases le_total (x i) (y i) with hxy | hyx
  · have eq := h.walk hx hy (x i) (x i) (y i - x i)
      (by rw [Nat.add_sub_of_le hxy]; exact hy i) (by rw [Nat.add_sub_of_le hxy]; exact hy i)
    simpa only [Nat.add_sub_of_le hxy,update_eq_self] using eq.symm
  · have eq := h.walk hx hy (y i) (y i) (x i - y i)
      (by rw [Nat.add_sub_of_le hyx]; exact hx i) (by rw [Nat.add_sub_of_le hyx]; exact hx i)
    simpa only [Nat.add_sub_of_le hyx,update_eq_self] using eq

omit [Fintype ι] [FiniteDimensional ℝ H] in
theorem along_set (hx : x ≤ m) (hy : y ≤ m) (s : Finset ι)
    (hs : ∀ j ∈ s, Along m g T j) :
    ⟪T (g x),g y⟫ =
      ⟪T (g (fun j => if j ∈ s then y j else x j)),
        g (fun j => if j ∈ s then x j else y j)⟫ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))]
    have hu {v w : ι → ℕ} (hv : v ≤ m) (hw : w ≤ m) :
        (fun j => if j ∈ s then v j else w j) ≤ m := by
      intro j
      change (if j ∈ s then v j else w j) ≤ m j
      split
      · exact hv j
      · exact hw j
    have turn (v w : ι → ℕ) :
        update (fun j => if j ∈ s then v j else w j) a
          (if a ∈ s then w a else v a) =
          (fun j => if j ∈ insert a s then v j else w j) := by
      funext j
      by_cases he : j = a
      · subst j; simp [ha]
      · simp [he]
    have he := (hs a (by simp)).swap (hu hy hx) (hu hx hy)
    rw [turn, turn] at he
    exact he

omit [FiniteDimensional ℝ H] in
theorem last_along (ht : T.IsSymmetric) (hi : m i = 1)
    (hs : ∀ j, j ≠ i → Along m g T j) : Along m g T i := by
  intro x y hx hy
  have hx0 : x i = 0 := by have := hx.2; omega
  have hy0 : y i = 0 := by have := hy.2; omega
  have h := along_set (T:=T) (g:=g) (x:=inc i x) (y:=y)
    (by
      intro j
      by_cases he : j = i
      · subst j; simp [inc,hx0,hi]
      · simpa [inc,he] using hx.1 j)
    hy.1 (Finset.univ.erase i) (fun j hj => hs j (Finset.mem_erase.mp hj).1)
  have hl : (fun j => if j ∈ Finset.univ.erase i then y j else inc i x j) = inc i y := by
    funext j
    by_cases he : j = i
    · subst j; simp [inc,hx0,hy0]
    · simp [inc,he]
  have hr : (fun j => if j ∈ Finset.univ.erase i then inc i x j else y j) = x := by
    funext j
    by_cases he : j = i
    · subst j; simp [hx0,hy0]
    · simp [inc,he]
  rw [hl,hr,ht (g (inc i y)) (g x), real_inner_comm (T (g x))] at h
  exact h

end Pencils
