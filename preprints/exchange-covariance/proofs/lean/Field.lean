import Spectrum
/-!
# Finite alphabets and representable matroids

An information set for a code is a set of coordinates on which the restriction
map is bijective. The bound uses only this property for the bases, so in
particular it applies to finite-field representations.
-/
open Finset
noncomputable section
namespace Corr
variable {α κ V : Type*}

def readOn (v : α → V → κ) (A : Set α) : V → A → κ := fun x i => v i x

def Code (M : Matroid α) (v : α → V → κ) :=
  ∀ A : Set α, M.IsBase A → Function.Bijective (readOn v A)

lemma Code.unique {M : Matroid α} {v : α → V → κ} (hc : Code M v)
    {A : Finset α} (ha : M.IsBase (A : Set α)) {x y : V}
    (h : ∀ i ∈ A, v i x = v i y) : x = y :=
  (hc _ ha).1 (funext fun i => h i i.2)

namespace Pair
variable [DecidableEq α] [Fintype α] {d : Pair α} {v : α → V → κ}

lemma labels [Zero κ] [One κ] [NeZero (1:κ)]
    (hc : Code d.M v) (x₀ : V) (h₀ : ∀ i, v i x₀ = 0) :
    ∃ tag : Finset α → κ, (∀ X ∈ d.Q, tag X = 0 ↔ X ∈ d.Q \ d.P) ∧
      ∀ i ∈ d.I, ∀ j ∈ d.S, ∀ X ∈ d.C i, X ∈ d.D j →
      ∀ Y ∈ d.C i, Y ∈ d.D j → X ≠ Y → tag X ≠ tag Y := by
  have h (X : Finset α) : ∃ w : V, X ∈ d.Q → v d.f w = 1 ∧ ∀ i ∈ X, v i w = 0 := by
    by_cases hX : X ∈ d.Q
    · obtain ⟨⟨_,hf⟩,hb⟩ := memQ.mp hX
      obtain ⟨w,hw⟩ := (hc _ hb).2 (fun i => if i.val = d.f then 1 else 0)
      refine ⟨w,fun _ => ⟨?_,?_⟩⟩
      · simpa [readOn] using congrFun hw ⟨d.f,mem_insert_self _ _⟩
      intro i hi
      have hn : i ≠ d.f := fun he => hf (he ▸ hi)
      simpa [readOn,hn] using congrFun hw ⟨i,mem_insert_of_mem hi⟩
    · exact ⟨x₀,by simp [hX]⟩
  choose w hw using h
  let tag (X : Finset α) := if X ∈ d.P then v d.e (w X) else 0
  have hn (X) (hx : X ∈ d.Q) : w X ≠ x₀ := by
    intro he
    have he' := (hw X hx).1
    rw [he,h₀] at he'
    exact zero_ne_one he'
  have hz (X) (hx : X ∈ d.Q) : tag X = 0 ↔ X ∈ d.Q \ d.P := by
    by_cases hp : X ∈ d.P
    · simp only [tag,hp,if_true,mem_sdiff,hx,not_true_eq_false,and_false,iff_false]
      intro heq
      apply hn X hx
      apply hc.unique (A := insert d.e X) (memP.mp hp).2
      intro i hi
      rw [h₀]
      rcases mem_insert.mp hi with rfl|hi'
      · exact heq
      · exact (hw X hx).2 _ hi'
    simp [tag,hp,hx]
  refine ⟨tag,hz,?_⟩
  intro i hi j hj X hx hx' Y hy hy' hne eq
  have hxq := (memC.mp hx).1
  have hyq := (memC.mp hy).1
  have hp : X ∈ d.P := by
    by_contra hp
    have hl : X ∈ d.Q \ d.P := mem_sdiff.mpr ⟨hxq,hp⟩
    exact (exclusive hi hj hx hx' hy hy' hne hl)
      ((hz Y hyq).mp (eq.symm.trans ((hz X hxq).mpr hl)))
  have hp' : Y ∈ d.P := by
    by_contra hp'
    exact (mem_sdiff.mp ((hz X hxq).mp
      (eq.trans ((hz Y hyq).mpr (mem_sdiff.mpr ⟨hyq,hp'⟩))))).2 hp
  simp only [tag,hp,hp',if_true] at eq
  have he : w X = w Y := by
    apply hc.unique (A := insert d.e (insert d.f i)) (memI.mp hi).2
    intro k hk
    simp only [mem_insert] at hk
    rcases hk with rfl|rfl|hk
    · exact eq
    · exact (hw X hxq).1.trans (hw Y hyq).1.symm
    exact ((hw X hxq).2 _ ((memC.mp hx).2 hk)).trans ((hw Y hyq).2 _ ((memC.mp hy).2 hk)).symm
  apply hn X hxq
  apply hc.unique (A := j) (memS.mp hj).2
  intro k hk
  rw [h₀]
  rw [← (cap_cup hi hj hx hx' hy hy' hne).2] at hk
  rcases mem_union.mp hk with h|h
  · exact (hw X hxq).2 _ h
  · rw [he]
    exact (hw Y hyq).2 _ h

theorem code_bound [Fintype κ] [Zero κ] [One κ] [NeZero (1:κ)]
    (hc : Code d.M v) (x₀ : V) (h₀ : ∀ i, v i x₀ = 0) :
    (factor (Fintype.card κ))^2 * ((d.I.card:ℝ)*d.S.card) ≤ (d.Q.card:ℝ)*d.P.card := by
  by_cases hi : d.I.Nonempty
  · by_cases hs : d.S.Nonempty
    · obtain ⟨tag,hz,hh⟩ := labels hc x₀ h₀
      have hq := d.nonemptyQ hi hs
      have hp := d.flip.nonemptyQ (by rwa [flip_I]) (by rwa [flip_S])
      rw [flip_Q] at hp
      have hC : ∀ i ∈ d.I, d.C i ⊆ d.Q := fun _ _ => filter_subset _ _
      have pl (i) (hi' : i ∈ d.I) : Palette (d.C i) (d.Q \ d.P) d.S d.D tag 0 := by
        refine ⟨fun X hx => hz X (hC _ hi' hx),?_⟩
        rintro X hx Y hy ⟨hne,j,hj,hx',hy'⟩
        exact hh _ hi' _ hj _ hx hx' _ hy hy' hne
      have pu (j) (hj : j ∈ d.S) : Palette (d.D j) (d.Q \ d.P) d.I d.C tag 0 := by
        refine ⟨fun X hx => hz X (memD.mp hx).1,?_⟩
        rintro X hx Y hy ⟨hne,i,hi',hx',hy'⟩
        exact hh _ hi' _ hj _ hx' hx _ hy' hy hne
      obtain ⟨s,t,hst,h₁,h₂,⟨F⟩⟩ := transfers hi hs (Cne hs) (Dne hi) (compatible hi hs hq)
      let z := Real.sqrt ((d.I.card:ℝ)*d.S.card)
      have z₂ : z^2 = (d.I.card:ℝ)*d.S.card := Real.sq_sqrt (by positivity)
      have hsum : ∑ x ∈ d.Q, s*loadAt d.I d.C F.a x = z := by
        rw [← mul_sum,loadAt_sum hC,sum_congr rfl F.massA,sum_const,nsmul_eq_mul]
        unfold z
        linarith only [h₁]
      have hκ : (1:ℝ) ≤ Fintype.card κ := by
        exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty κ from ⟨0⟩))
      rw [← z₂]
      exact palette_finish _ (Real.sqrt_nonneg _) hκ hq hp hsum
        (palette_energy (chart hq) F hst hC d.lower_colors d.upper_colors pl pu h₁ h₂)
    · rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero,mul_zero,mul_zero]; positivity
  · rw [not_nonempty_iff_eq_empty.mp hi,card_empty,Nat.cast_zero,zero_mul,mul_zero]; positivity

end Pair

theorem code_correlation [DecidableEq α] [Fintype α] [Fintype κ] [Zero κ] [One κ]
    [NeZero (1:κ)] (M : Matroid α) {v : α → V → κ}
    (hv : Code M v) (x₀ : V) (h₀ : ∀ i, v i x₀ = 0) (e f : α) (hne : e ≠ f) :
    (factor (Fintype.card κ))^2 *
       ((cell M e f true true : ℝ)*cell M e f false false) ≤
      (cell M e f true false:ℝ)*cell M e f false true := by
  let d : Pair α := ⟨M,e,f,hne⟩
  have hb := d.code_bound (v := v) hv x₀ h₀
  rw [mul_comm (d.Q.card:ℝ)] at hb
  simpa only [← d.c11,← d.c00,← d.c10,← d.c01] using hb

end Corr
