import Colors

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Corr.Pair


variable {α : Type*} [DecidableEq α] [Fintype α] {d : Pair α}
  {i j X Y Z : Finset α} {w g : α → ℝ} {l : ℝ}

/-- All four families are stripped of the marked labels. The equations are on Q and I,
i.e. the tested minor is contraction by d.f. Flip d to test contraction by d.e. -/
def coin (w : α → ℝ) (X : Finset α) := ∏ x ∈ X, w x
def volume (w : α → ℝ) (A : Finset (Finset α)) := ∑ X ∈ A, coin w X
def step (g : α → ℝ) (X i : Finset α) := ∑ x ∈ X \ i, g x

structure Port (d : Pair α) (w g : α → ℝ) (l : ℝ) : Prop where
  pos : ∀ x, 0 < w x
  row : ∀ i ∈ d.I, ∑ X ∈ d.C i, step g X i = 1
  col : ∀ X ∈ d.Q, ∑ i ∈ d.rows X, step (g/w) X i = l

omit [Fintype α] in
lemma coin_pos (hw : ∀ x, 0 < w x) (X : Finset α) : 0 < coin w X :=
  prod_pos (fun _ _ => hw _)

omit [Fintype α] in
lemma volume_nn (hw : ∀ x, 0 < w x) (A : Finset (Finset α)) :
    0 ≤ volume w A := sum_nonneg fun _ _ => (coin_pos hw _).le

omit [Fintype α] in
lemma volume_pos (hw : ∀ x, 0 < w x) {A : Finset (Finset α)} (h : A.Nonempty) :
    0 < volume w A := sum_pos (fun _ _ => coin_pos hw _) h

omit [Fintype α] in
lemma step_eq (hw : ∀ x, 0 < w x) (g : α → ℝ) (h : i ⊆ X) (hc : i.card + 1 = X.card) :
    coin w X * step (g/w) X i = coin w i * step g X i := by
  obtain ⟨y,hy,rfl⟩ := exists_eq_insert_iff.mpr ⟨h,hc⟩
  have he : insert y i \ i = {y} := by ext a; simp; grind
  simp only [step, he, sum_singleton, coin, prod_insert hy, Pi.div_apply]
  field_simp [(hw y).ne']

omit [Fintype α] in
lemma step_other (g : α → ℝ) (h : i ⊆ X) :
    step g (other X i j) i = step g j X := by
  unfold step; congr 1
  ext x; simp only [other,mem_sdiff,mem_union]; grind

omit [Fintype α] in
lemma step_inv (g : α → ℝ) (h' : X ⊆ j) :
    step g j (other X i j) = step g X i := by
  unfold step; congr 1
  ext x; simp only [other,mem_sdiff,mem_union]; grind

lemma split_mid (hx : X ∈ d.Q) (hi : i ∈ d.rows X) (hj : j ∈ d.cols X) :
    other X i j ∈ d.Q ∨ other X i j ∈ d.P \ d.Q := by
  obtain ⟨h0,h1⟩ := mem_filter.mp hi
  obtain ⟨h2,h3⟩ := mem_filter.mp hj
  have hX := intermem.mpr ⟨hx,h1,h3⟩
  rcases classify h0 h2 with h|h|⟨A,hA,hiA,hjA⟩
  · rw [h] at hX; exact (notMem_empty _ hX).elim
  · obtain ⟨Y,hY,hne⟩ := exists_mem_ne (by omega : 1 < (d.C i ∩ d.D j).card) X
    obtain ⟨hy,h4,h5⟩ := intermem.mp hY
    exact .inl (two_mid h1 h3 (iq h0 hx) (qs hx h2) h4 h5 (iq h0 hy) hne ▸ hy)
  have hP := (mem_sdiff.mp hA).1
  have hne : A ≠ X := fun he => (mem_sdiff.mp hA).2 (he ▸ hx)
  have he := two_mid h1 h3 (iq h0 hx) (qs hx h2) (mem_filter.mp hiA).2
    (mem_filter.mp hjA).2 (ip h0 hP) hne
  exact .inr (he ▸ hA)


lemma lower_bij (hx : X ∈ d.Q) (hi : i ∈ d.rows X) :
    Lists ((d.cols X).filter (fun j => other X i j ∈ d.Q))
      ((d.C i).filter (fun Y => X ∪ Y ∈ d.S)) (other X i) := by
  obtain ⟨h0,h1⟩ := mem_filter.mp hi
  have he : ∀ j ∈ d.cols X, X ∪ other X i j = j :=
    fun _ hj => (union_comm _ _).trans (other_cup h1 (mem_filter.mp hj).2)
  constructor
  · intro j hj
    obtain ⟨hj,hq⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨memC.mpr ⟨hq,subset_union_left⟩,
      by rw [he j hj]; exact (mem_filter.mp hj).1⟩
  constructor
  · intro j hj k hk heq
    exact ((he _ (mem_filter.mp hj).1).symm.trans (congrArg (fun Z => X ∪ Z) heq)).trans
      (he _ (mem_filter.mp hk).1)
  intro Y hy
  obtain ⟨hy,hj⟩ := mem_filter.mp hy
  obtain ⟨hq,hy⟩ := memC.mp hy
  have hne : Y ≠ X := by
    intro h; rw [h, union_idempotent] at hj
    have hb := qs hx hj; omega
  have h := two_mid h1 subset_union_left (iq h0 hx) (qs hx hj) hy subset_union_right
    (iq h0 hq) hne
  exact ⟨X ∪ Y,mem_filter.mpr ⟨mem_filter.mpr ⟨hj,subset_union_left⟩,h ▸ hq⟩,h.symm⟩

lemma upper_bij (hx : X ∈ d.Q) (hj : j ∈ d.cols X) :
    Lists ((d.rows X).filter (fun i => other X i j ∈ d.Q))
      ((d.D j).filter (fun Y => X ∩ Y ∈ d.I)) (fun i => other X i j) := by
  obtain ⟨h2,h3⟩ := mem_filter.mp hj
  have he : ∀ i ∈ d.rows X, X ∩ other X i j = i :=
    fun _ hi => (inter_comm _ _).trans (other_cap (mem_filter.mp hi).2)
  constructor
  · intro i hi
    obtain ⟨hi,hq⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨memD.mpr ⟨hq, union_subset ((mem_filter.mp hi).2.trans h3)
      sdiff_subset⟩,by rw [he i hi]; exact (mem_filter.mp hi).1⟩
  constructor
  · intro i hi k hk heq
    exact ((he _ (mem_filter.mp hi).1).symm.trans (congrArg (fun Z => X ∩ Z) heq)).trans
      (he _ (mem_filter.mp hk).1)
  intro Y hy
  obtain ⟨hy,hi⟩ := mem_filter.mp hy
  obtain ⟨hq,hy⟩ := memD.mp hy
  have hne : Y ≠ X := by
    intro h; rw [h, inter_self] at hi
    have hb := iq hi hx; omega
  have h := two_mid inter_subset_left h3 (iq hi hx) (qs hx h2) inter_subset_right hy
    (iq hi hq) hne
  exact ⟨X ∩ Y,mem_filter.mpr ⟨mem_filter.mpr ⟨hi,inter_subset_left⟩,h ▸ hq⟩,h.symm⟩

def missingD (d : Pair α) (j : Finset α) := (d.P \ d.Q).filter fun Y => Y ⊆ j

lemma missing_bij (hx : X ∈ d.Q) (hj : j ∈ d.cols X) :
    Lists ((d.rows X).filter (fun i => other X i j ∉ d.Q))
      (d.missingD j) (fun i => other X i j) := by
  obtain ⟨h2,h3⟩ := mem_filter.mp hj
  have he : ∀ i ∈ d.rows X, X ∩ other X i j = i :=
    fun _ hi => (inter_comm _ _).trans (other_cap (mem_filter.mp hi).2)
  constructor
  · intro i hi
    obtain ⟨hi,hq⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(split_mid hx hi hj).resolve_left hq,
      union_subset ((mem_filter.mp hi).2.trans h3) sdiff_subset⟩
  constructor
  · intro i hi k hk heq
    exact ((he _ (mem_filter.mp hi).1).symm.trans (congrArg (fun Z => X ∩ Z) heq)).trans
      (he _ (mem_filter.mp hk).1)
  intro Y hy
  obtain ⟨hm,hy⟩ := mem_filter.mp hy
  obtain ⟨i,hi,eq⟩ := (tile_along hm (j := j) (mem_filter.mpr ⟨h2,hy⟩)).2.2 X
    (memD.mpr ⟨hx,h3⟩)
  change other Y i j = X at eq
  have h : other X i j = Y := by rw [← eq,inv_other (mem_filter.mp hi).2 hy]
  refine ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hi).1,?_⟩,
    by rw [h]; exact (mem_sdiff.mp hm).2⟩,h⟩
  rw [← eq]
  exact subset_union_left

end Corr.Pair
