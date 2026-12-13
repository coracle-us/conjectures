import Pencils.SharpGrid

/-!
Pull an obstruction back along the projection onto selected coordinates.
This repeats rows and columns and leaves the rank fixed. A representation
on the larger box would restrict to one on the selected grid, after deleting
terms whose coefficients vanish on the chosen section.
-/

noncomputable section
namespace Pencils.Sharp

variable {κ ι : Type}

/-- Extend a grid point by setting all unused exponents to zero. -/
private def sectionGrid (m : ι → ℕ) (e : κ ↪ ι) (x : Grid (m ∘ e)) : Grid m :=
  fun i => ⟨min (Function.extend e (fun j => (x j).val) (fun _ => 0) i) (m i),
    Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem section_on (m : ι → ℕ) (e : κ ↪ ι) (x : Grid (m ∘ e)) (j : κ) :
    (sectionGrid m e x (e j)).val = (x j).val := by
  simp only [sectionGrid, e.injective.extend_apply]
  exact min_eq_left (Nat.le_of_lt_succ (x j).isLt)

private theorem section_off (m : ι → ℕ) (e : κ ↪ ι) (x : Grid (m ∘ e))
    (i : ι) (hi : i ∉ Set.range e) : (sectionGrid m e x i).val = 0 := by
  simp [sectionGrid, Function.extend_apply' _ _ _ hi]

variable [Fintype ι] [Fintype κ]

/-- Restriction of an evaluation is a scalar times evaluation on the
selected coordinates. The scalar can vanish. -/
private theorem eval_section (m : ι → ℕ) (e : κ ↪ ι) (u v : ι → ℝ) :
    ∃ c : ℝ, ∀ x : Grid (m ∘ e), evalReal m u v (sectionGrid m e x) =
      c * evalReal (m ∘ e) (u ∘ e) (v ∘ e) x := by
  classical
  refine ⟨∏ i, if i ∈ Set.range e then 1 else u i ^ m i, ?_⟩
  intro x
  let f := fun i => u i ^ (m i - (sectionGrid m e x i).val) * v i ^ (sectionGrid m e x i).val
  have he : evalReal (m ∘ e) (u ∘ e) (v ∘ e) x =
      ∏ i, if i ∈ Set.range e then f i else 1 := by
    apply Fintype.prod_of_injective e e.injective
    · exact fun _ hi => if_neg hi
    · intro j
      simp only [f, if_pos (Set.mem_range_self j), Function.comp_apply, section_on]
  rw [he, ← Finset.prod_mul_distrib]
  change (∏ i, f i) = _
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i ∈ Set.range e
  · simp [h]
  simp [f, h, section_off m e x i h]

/-- Discard exactly the terms with zero weight and reindex the surviving
terms by a finite ordinal. -/
private theorem sum_of_nonneg {m : κ → ℕ} {M : Matrix (Grid m) (Grid m) ℝ}
    {n : ℕ} (d : Fin n → ℝ) (u v : Fin n → κ → ℝ) (hd : ∀ t, 0 ≤ d t)
    (hn : ∀ t i, u t i ≠ 0 ∨ v t i ≠ 0)
    (he : ∀ x y, M x y = ∑ t, d t * evalReal m (u t) (v t) x * evalReal m (u t) (v t) y) :
    RealSum m M := by
  classical
  let T := {t : Fin n // 0 < d t}
  let e := (Fintype.equivFin T).symm
  let j : Fin (Fintype.card T) → Fin n := fun q => (e q).val
  have hj : Function.Injective j := Subtype.val_injective.comp e.injective
  refine ⟨_, d ∘ j, u ∘ j, v ∘ j, fun q => (e q).property, fun q i => hn (j q) i, ?_⟩
  intro x y
  rw [he]
  symm
  apply Fintype.sum_of_injective j hj
  · intro t ht
    have hz : d t = 0 := by
      by_contra h
      let s : T := ⟨t, lt_of_le_of_ne (hd t) (Ne.symm h)⟩
      exact ht ⟨e.symm s, congrArg Subtype.val (e.apply_symm_apply s)⟩
    rw [hz, zero_mul, zero_mul]
  · intro q; rfl

variable [DecidableEq ι] [DecidableEq κ]

/-- Adding coordinates of arbitrary degrees preserves a sharpness witness
of the same rank. No positivity assumption is needed for the new degrees. -/
theorem lift_rank (m : ι → ℕ) (e : κ ↪ ι) {r : ℕ} (h : AtRank (m ∘ e) r) : AtRank m r := by
  obtain ⟨M, hp, hh, hr, hn⟩ := h
  let π : Grid m → Grid (m ∘ e) := fun x j => x (e j)
  have hsec : π ∘ sectionGrid m e = id := by
    funext x j
    exact Fin.ext (section_on m e x j)
  refine ⟨M.submatrix π π, hp.submatrix π, ?_, ?_, ?_⟩
  · intro x y z w he
    exact hh (π x) (π y) (π z) (π w) (fun j => he (e j))
  · have hback := (M.submatrix π π).rank_submatrix_le (sectionGrid m e) (sectionGrid m e)
    rw [Matrix.submatrix_submatrix, hsec, Matrix.submatrix_id_id] at hback
    exact (le_antisymm (M.rank_submatrix_le π π) hback).trans hr
  · rintro ⟨n, d, u, v, hd, huv, he⟩
    apply hn
    choose c hc using fun t => eval_section m e (u t) (v t)
    refine sum_of_nonneg (fun t => d t * c t ^ 2) (fun t => u t ∘ e) (fun t => v t ∘ e)
      (fun t => mul_nonneg (hd t).le (sq_nonneg _)) (fun t j => huv t (e j)) ?_
    intro x y
    have hxy := he (sectionGrid m e x) (sectionGrid m e y)
    change M ((π ∘ sectionGrid m e) x) ((π ∘ sectionGrid m e) y) = _ at hxy
    rw [hsec, id_eq, id_eq] at hxy
    rw [hxy]
    apply Finset.sum_congr rfl
    intro t _
    rw [hc, hc]
    ring

omit [Fintype ι] [DecidableEq ι] in
private def pairEmbed (i j : ι) (hij : i ≠ j) : Fin 2 ↪ ι where
  toFun := ![i, j]
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hij, Ne.symm hij]

omit [Fintype ι] [DecidableEq ι] in
private def tripleEmbed (i j k : ι) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : Fin 3 ↪ ι where
  toFun := ![i, j, k]
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [hij, Ne.symm hij, hjk, Ne.symm hjk, hik, Ne.symm hik]

theorem pair_at (m : ι → ℕ) (i j : ι) (hij : i ≠ j) (hi : 2 ≤ m i) (hj : 2 ≤ m j) :
    AtRank m (2 * (m i + m j) - 2) := by
  apply lift_rank m (pairEmbed i j hij)
  have he : m ∘ pairEmbed i j hij = ![m i, m j] := by funext t; fin_cases t <;> rfl
  rw [he]
  exact pair_grid _ _ hi hj

theorem triple_at (m : ι → ℕ) (i j k : ι) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : 1 ≤ m i) (hj : m j = 1) (hk : m k = 1) : AtRank m (2 * m i + 2) := by
  apply lift_rank m (tripleEmbed i j k hij hjk hik)
  have he : m ∘ tripleEmbed i j k hij hjk hik = ![m i, m j, m k] := by
    funext t; fin_cases t <;> rfl
  rw [he, hj, hk]
  exact triple_grid _ hi

end Pencils.Sharp
