import Balance
/-!
# A universal correlation bound for finite matroids

The main statement `Corr.correlation` uses the four ordinary basis counts in
Mathlib's Matroid. It is unconditional, including zero cells.
-/
open Finset
noncomputable section
namespace Corr
variable {α : Type*} [DecidableEq α] [Fintype α]

open scoped Classical in
/-- Count bases of M on which the membership of e and f is u and v. -/
def cell (M : Matroid α) (e f : α) (u v : Bool) : ℕ :=
  (univ.filter fun B : Finset α =>
    M.IsBase (B : Set α) ∧ (e ∈ B ↔ u = true) ∧ (f ∈ B ↔ v = true)).card

namespace Pair
variable (d : Pair α)

lemma nonemptyQ (hi : d.I.Nonempty) (hs : d.S.Nonempty) : d.Q.Nonempty := by
  obtain ⟨a,ha⟩ := hi
  obtain ⟨B,hb⟩ := Cne hs a ha
  exact ⟨B,(memC.mp hb).1⟩

lemma oriented (ho : d.Q.card ≤ d.P.card) :
    4*(d.I.card:ℝ)*d.S.card ≤ (3+2*Real.sqrt 2)*d.Q.card*d.P.card := by
  by_cases hi : d.I.Nonempty
  · by_cases hs : d.S.Nonempty
    · have hq := d.nonemptyQ hi hs
      exact frame_bound (chart hq) (Cne hs) (Dne hi) (compatible hi hs hq)
        (fun i _ => filter_subset _ _) d.lower_colors d.upper_colors ho
    · rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero,mul_zero]; positivity
  · rw [not_nonempty_iff_eq_empty.mp hi,card_empty,Nat.cast_zero,mul_zero,zero_mul]; positivity

lemma overall :
    4*(d.I.card:ℝ)*d.S.card ≤ (3+2*Real.sqrt 2)*d.P.card*d.Q.card := by
  rcases le_total d.Q.card d.P.card with h|h
  · rw [mul_right_comm (3 + _)]
    exact d.oriented h
  · have hf := d.flip.oriented (by rwa [flip_Q,flip_P])
    rwa [flip_I,flip_S,flip_Q,flip_P] at hf

/-- In particular, this handles the added pair of the free construction. -/
theorem comparable (ho : d.Q ⊆ d.P) :
    (d.I.card:ℝ)*d.S.card ≤ d.Q.card *
      ((d.P.card:ℝ)-d.Q.card+Real.sqrt ((d.I.card:ℝ)*d.S.card)) := by
  have hle : 0 ≤ (d.P.card:ℝ)-d.Q.card :=
    sub_nonneg.mpr (by exact_mod_cast card_le_card ho)
  by_cases hi : d.I.Nonempty
  · by_cases hs : d.S.Nonempty
    · have hq := d.nonemptyQ hi hs
      exact frame_comparable (chart hq) (Cne hs) (Dne hi) (compatible hi hs hq)
        (fun i _ => filter_subset _ _) d.lower_colors d.upper_colors ho
    · rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero,mul_zero]; positivity
  · rw [not_nonempty_iff_eq_empty.mp hi,card_empty,Nat.cast_zero,zero_mul]; positivity

lemma c00 : cell d.M d.e d.f false false = d.S.card := by
  unfold cell
  apply congrArg Finset.card
  ext B
  simp [Clean,Base]
  tauto

lemma c01 : cell d.M d.e d.f false true = d.Q.card := by
  classical
  symm
  apply card_bij (fun B _ => insert d.f B)
  · intro B hb
    obtain ⟨⟨he,hf⟩,ha⟩ := memQ.mp hb
    simp [d.ne,he,Base] at ha ⊢
    exact ha
  · intro A ha B hb h
    have h1 := (memQ.mp ha).1.2
    have h2 := (memQ.mp hb).1.2
    simpa only [erase_insert h1,erase_insert h2] using congrArg (fun s => erase s d.f) h
  intro B hb
  simp only [mem_filter, mem_univ,true_and,Bool.false_eq_true,iff_false,iff_true] at hb
  obtain ⟨h,he,hf⟩ := hb
  exact ⟨B.erase d.f,memQ.mpr ⟨by unfold Clean; grind,by rwa [insert_erase hf, Base]⟩,
    insert_erase hf⟩

lemma c10 : cell d.M d.e d.f true false = d.P.card := by
  rw [← flip_Q d, ← c01]
  change cell d.M d.e d.f true false = cell d.M d.f d.e false true
  unfold cell
  apply congrArg Finset.card
  ext B
  simp only [mem_filter]
  tauto

lemma c11 : cell d.M d.e d.f true true = d.I.card := by
  classical
  symm
  apply card_bij (fun B _ => insert d.e (insert d.f B))
  · intro B hb
    obtain ⟨_,ha⟩ := memI.mp hb
    simpa [Base] using ha
  · intro A ha B hb h
    obtain ⟨he,hf⟩ := (memI.mp ha).1
    obtain ⟨he',hf'⟩ := (memI.mp hb).1
    simpa only [erase_insert (show d.e ∉ insert d.f A by simp [d.ne,he]),
       erase_insert (show d.e ∉ insert d.f B by simp [d.ne,he']),erase_insert hf,erase_insert hf'] using
      congrArg (fun s : Finset α => (s.erase d.e).erase d.f) h
  intro B hb
  simp only [mem_filter, mem_univ,true_and,iff_true] at hb
  obtain ⟨h,he,hf⟩ := hb
  let A := (B.erase d.e).erase d.f
  have h1 : insert d.e (insert d.f A) = B := by
    unfold A
    rw [insert_erase (by simp [d.ne.symm,hf]),insert_erase he]
  exact ⟨A,memI.mpr ⟨by unfold Clean A; grind,by rwa [h1, Base]⟩,h1⟩

end Pair

/-- The odds ratio is at most (3+2√2)/4. No connectivity, rank, field or
positivity hypothesis is needed for the cross-multiplied inequality. -/
theorem correlation (M : Matroid α) (e f : α) (hne : e ≠ f) :
    4*(cell M e f true true : ℝ)*cell M e f false false ≤
      (3+2*Real.sqrt 2)*cell M e f true false*cell M e f false true := by
  let d : Pair α := ⟨M,e,f,hne⟩
  simpa only [← d.c11,← d.c00,← d.c10,← d.c01] using d.overall

end Corr
#print axioms Corr.correlation
#print axioms Corr.Pair.comparable
