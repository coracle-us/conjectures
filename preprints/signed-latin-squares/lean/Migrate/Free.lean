import Migrate.Weight
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Migrate
open Finset Equiv Trail Pivot
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}


variable [Fact p.Prime] {g : H p} {t : Box (Nodes p)}

lemma avoidsX (h : spin g t = t) (ho : regular (p-2) t.2)
    (b : Bool) (hb : g.2 b ≠ 0) (i : Nodes p) (hi : rot g.1 i = i) :
    line t.2 i ⊆ (blk p b)ᶜ := by
  intro j e
  rw [mem_compl]
  intro hj
  obtain ⟨x,_,rfl⟩ := mem_image.mp hj
  have hsub : blk p b ⊆ line t.2 i := by
    intro k hk
    obtain ⟨y,_,rfl⟩ := mem_image.mp hk
    refine propagate hb (fun z => pt b z ∈ line t.2 i) ?_ e y
    intro z hz
    rw [mem_line] at hz ⊢
    simpa only [hi,rot_pt] using (fixedD h i (pt b z)).mpr hz
  have hc := card_le_card hsub
  change #(blk p b) ≤ row t.2 i at hc
  rw [card_blk,(ho i).1] at hc
  have hp := (Fact.out : Nat.Prime p).two_le
  omega

lemma axis_free (hp : 5 ≤ p) (h : spin g t = t) (ho : regular (p-2) t.2)
    (b : Bool) (hb : g.2 b ≠ 0) : g.2 (!b) = 0 := by
  by_contra hc
  have hs : line t.2 none ⊆ {none} := by
    intro j hj
    rcases j with _|⟨c,u⟩
    · simp
    · change pt c u ∈ line t.2 none at hj
      have hv : g.2 c ≠ 0 := by cases b <;> cases c <;> first | exact hb | exact hc
      exact ((mem_compl.mp (avoidsX h ho c hv none rfl hj)) (by simp)).elim
  have ht := card_le_card hs
  change row t.2 none ≤ _ at ht
  rw [(ho none).1,card_singleton] at ht
  omega

variable {j : Nodes p}

lemma spare_row (hjne : j ≠ none) (hf : fits none j t) (hp : 5 ≤ p) (h : spin g t = t) (ho : regular (p-2) t.2)
    (b : Bool) (hb : g.2 b ≠ 0) :
    ∃ i, rot g.1 i = i ∧ i ≠ none ∧ ∀ k, t.1 k i ≠ j := by
  let bad := univ.image (fun k : K => (t.1 k).symm j)
  have big : ¬ blk p (!b) ⊆ bad.image (t.1 0) := by
    intro f
    have hc := (card_le_card f).trans (card_image_le.trans
      (show #bad ≤ 4 from card_image_le.trans (by simp [K])))
    rw [card_blk] at hc
    omega
  obtain ⟨j,hj,hn⟩ := not_subset.mp big
  obtain ⟨i,rfl⟩ := (t.1 0).surjective j
  refine ⟨i,(t.1 0).injective ?_,?_,?_⟩
  · rw [fixedP h]
    obtain ⟨x,_,hx⟩ := mem_image.mp hj
    rw [← hx,rot_pt,axis_free hp h ho b hb,add_zero]
  · intro e
    subst i
    rw [fits_join hjne hf 0] at hj
    simp [blk,pt] at hj
  · intro k e
    have hi : i ∈ bad := mem_image.mpr ⟨k,mem_univ _,(t.1 k).symm_apply_eq.mpr e.symm⟩
    exact hn (mem_image_of_mem _ hi)

theorem free_x (hp : 5 ≤ p) (he : diff p none j t ≠ 0)
    (h : spin g t = t) : g=0 := by
  by_contra gn
  obtain ⟨b,hb⟩ : ∃ b, g.2 b ≠ 0 := by
    by_contra! E
    exact right_ne_zero h gn (funext E)
  obtain ⟨hjne,ho,hf⟩ := need he
  obtain ⟨i,hi,hi0,hs⟩ := spare_row hjne hf hp h ho b hb
  let A := univ.image (arm t.1 i)
  have na : #A = 4 := by
    have hu : Function.Injective (arm t.1 i) := fun k l => (hf i hi0).1 k l (hs k)
    rw [show A = _ from rfl,card_image_of_injective _ hu,card_univ]
    rfl
  have sa : A ⊆ (blk p b)ᶜ := by
    intro y hy
    obtain ⟨k,_,rfl⟩ := mem_image.mp hy
    rw [mem_compl]
    apply fixed_notin b hb
    simpa only [hi,arm] using (fixedP h k i).symm
  have da : Disjoint A (line t.2 i) := by
    rw [disjoint_left]
    intro y hy
    obtain ⟨k,_,rfl⟩ := mem_image.mp hy
    exact fun h0 => (hf i hi0).2 k (hs k) (mem_insert_of_mem h0)
  have endgame := card_le_card (union_subset sa (avoidsX h ho b hb i hi))
  rw [card_union_of_disjoint da,na,card_rest,show #(line t.2 i) = p-2 from (ho i).1] at endgame
  omega

end Migrate
