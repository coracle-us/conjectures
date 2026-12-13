import Laws

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Cart


variable {V W : Type*} [Fintype V] [Fintype W]

def clip (b x : ℝ) := max (-b) (min b x)

def extend (s x : ℝ) : ℝ := if s < x then 1 else if x < -s then -1 else x

def modify (s x : ℝ) (b : Bool) : Bool :=
  if s < x then true else if x < -s then false else b

theorem modified {G : V → V → Prop} {A : V → Bool} (hs : Stable G A)
    {g : V → ℝ} (hedge : ∀ i j, G i j → g i + g j ≤ 0) {u : ℝ} (hu : 0 ≤ u) :
    Stable G (fun i => modify u (g i) (A i)) := by
  intro i j e xi xj
  have hij := hedge i j e
  dsimp [modify] at xi xj
  by_cases h : u < g i
  · rw [if_neg (show ¬u < g j by linarith), if_pos (show g j < -u by linarith)] at xj
    cases xj
  rw [if_neg h] at xi
  by_cases k : g i < -u
  · rw [if_pos k] at xi
    cases xi
  rw [if_neg k] at xi
  rw [if_neg (show ¬u < g j by linarith)] at xj
  split at xj
  · cases xj
  exact hs i j e xi xj

theorem extend_bound (G : V → V → Prop) (p : Law V) (q : Law W)
    (A : V → W → Bool) (hs : ∀ j, Stable G (fun i => A i j))
    {K : ℝ} (hk : ∀ D, Stable G D → p.avg (fun i => spin (D i)) ≤ K)
    {u : ℝ} (hu : 0 ≤ u) :
    p.avg (fun i => extend u (q.avg (fun j => spin (A i j)))) ≤ K := by
  let g := fun i => q.avg (fun j => spin (A i j))
  have hedge : ∀ i j, G i j → g i + g j ≤ 0 := by
    intro i j e
    unfold g
    rw [← Law.add]
    exact q.le fun k => (hs k).sign e
  have eq : (fun i => extend u (g i)) =
      (fun i => q.avg (fun j => spin (modify u (g i) (A i j)))) := by
    funext i
    unfold extend modify
    by_cases h : u < g i
    · simp only [if_pos h, spin_on, Law.const]
    by_cases k : g i < -u
    · simp only [if_neg h, if_pos k, spin_off, Law.const]
    simp only [if_neg h, if_neg k]
    rfl
  change p.avg (fun i => extend u (g i)) ≤ K
  rw [eq, Law.comm p q]
  exact q.le fun j => hk _ (modified (hs j) hedge hu)

lemma clip_zero (x : ℝ) : clip 0 x = 0 := by
  rw [clip, neg_zero, max_eq_left (min_le_left _ _)]

lemma interpolate {u v x : ℝ} (hu : 0 ≤ u) (huv : u < v) (gap : |x| < v → |x| ≤ u) :
    (1-u) * clip v x = (1-v) * clip u x + (v-u) * extend u x := by
  unfold extend clip
  by_cases h : u < x
  · have hx : v ≤ x := by
      have := mt gap (not_le.mpr (lt_of_lt_of_le h (le_abs_self _)))
      rw [abs_of_pos (show 0 < x by linarith)] at this
      exact le_of_not_gt this
    rw [if_pos h, min_eq_left hx, min_eq_left h.le,
      max_eq_right (by linarith : -v ≤ v), max_eq_right (by linarith : -u ≤ u)]
    ring
  rw [if_neg h, min_eq_right (show x ≤ v by linarith), min_eq_right (le_of_not_gt h)]
  by_cases k : x < -u
  · have hx : x ≤ -v := by
      by_contra! hn
      have := gap (abs_lt.mpr ⟨hn, by linarith⟩)
      linarith [neg_le_abs x]
    rw [if_pos k, max_eq_left hx, max_eq_left k.le]
    ring
  rw [if_neg k, max_eq_right (le_of_not_gt k), max_eq_right (by linarith : -v ≤ x)]
  ring


lemma clip_step (p : Law V) {g : V → ℝ} {u v K : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (gap : ∀ i, |g i| < v → |g i| ≤ u)
    (h : p.avg (fun i => extend u (g i)) ≤ K)
    (prev : p.avg (fun i => clip u (g i)) ≤ u*K) :
    p.avg (fun i => clip v (g i)) ≤ v*K := by
  apply le_of_mul_le_mul_left _ (show 0 < 1-u by linarith)
  have e : (fun i => (1-u) * clip v (g i)) =
      (fun i => (1-v) * clip u (g i) + (v-u) * extend u (g i)) :=
    funext fun i => interpolate hu huv (gap i)
  rw [← Law.mul, e, Law.add, Law.mul, Law.mul]
  linarith [mul_le_mul_of_nonneg_left prev (sub_nonneg.mpr hv),
    mul_le_mul_of_nonneg_left h (sub_nonneg.mpr huv.le)]

theorem clip_induction (p : Law V) {g : V → ℝ} {K : ℝ}
    (hw : ∀ u, 0 ≤ u → p.avg (fun i => extend u (g i)) ≤ K)
    {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    p.avg (fun i => clip b (g i)) ≤ b * K := by
  classical
  have base : p.avg (fun i => clip 0 (g i)) ≤ (0:ℝ)*K := by simp [clip_zero]
  let U := fun v => univ.filter (fun i => |g i| < v)
  suffices claim : ∀ S : Finset V, ∀ v : ℝ, U v = S → 0 ≤ v → v ≤ 1 →
      p.avg (fun i => clip v (g i)) ≤ v * K from claim (U b) b rfl hb hb1
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro v hS hv hv1
    by_cases ht : v = 0
    · subst v; exact base
    by_cases he : S.Nonempty
    · obtain ⟨j, hj, hmax⟩ := exists_max_image S (fun i => |g i|) he
      have mem : ∀ i, i ∈ S ↔ |g i| < v := by simp [← hS, U]
      have hjv := (mem j).mp hj
      have lt : U |g j| ⊂ S := by
        refine ⟨?_, ?_⟩
        · intro i hi
          exact (mem i).mpr (lt_trans (mem_filter.mp hi).2 hjv)
        · intro h
          exact (lt_irrefl _ (mem_filter.mp (h hj)).2)
      exact clip_step p (abs_nonneg _) hjv hv1 (fun i hi => hmax i ((mem i).mpr hi))
        (hw _ (abs_nonneg _)) (ih _ lt _ rfl (abs_nonneg _) (hjv.le.trans hv1))
    · apply clip_step p le_rfl (lt_of_le_of_ne hv (Ne.symm ht)) hv1 _ (hw 0 le_rfl) base
      intro i hi
      exact (he ⟨i, hS ▸ mem_filter.mpr ⟨mem_univ _,hi⟩⟩).elim

theorem clip_bound (G : V → V → Prop) (p : Law V) (q : Law W)
    (A : V → W → Bool) (hs : ∀ j, Stable G (fun i => A i j))
    {K : ℝ} (hk : ∀ D, Stable G D → p.avg (fun i => spin (D i)) ≤ K)
    {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    p.avg (fun i => clip b (q.avg (fun j => spin (A i j)))) ≤ b*K :=
  clip_induction p (fun _ hu => extend_bound G p q A hs hk hu) hb hb1

end Cart
