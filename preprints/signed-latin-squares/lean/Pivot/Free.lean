import Pivot.Rotation
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Pivot
open Finset Equiv Trail
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}

variable [Fact p.Prime] {g : H p} {t : Box (Nodes p)}

lemma has_empty_axis (hp : 5 ≤ p) (h : spin g t = t) (ho : openBox p none t)
    (b : Bool) (hb : g.2 b ≠ 0) : g.2 (!b) = 0 := by
  by_contra hc
  have hs : line t.2 none ⊆ {none} := by
    intro j hj
    rcases j with _|⟨c,u⟩
    · simp
    · change pt c u ∈ line t.2 none at hj
      have hv : g.2 c ≠ 0 := by cases b <;> cases c <;> first | exact hb | exact hc
      exact ((mem_compl.mp (avoids h ho c hv none rfl hj)) (by simp)).elim
  have ht := card_le_card hs
  change row t.2 none ≤ _ at ht
  rw [(ho.1 none).1,card_singleton] at ht
  omega

lemma good_row (hp : 5 ≤ p) (h : spin g t = t) (ho : openBox p none t)
    (b : Bool) (hb : g.2 b ≠ 0) :
    ∃ i, rot g.1 i = i ∧ ∀ k, t.1 k i ≠ none := by
  let bad := univ.image (fun k : K => (t.1 k).symm none)
  have big : ¬ blk p (!b) ⊆ bad.image (t.1 0) := by
    intro f
    have hc := (card_le_card f).trans (card_image_le.trans
      (show #bad ≤ 4 from card_image_le.trans (by simp [K])))
    rw [card_blk] at hc
    omega
  obtain ⟨j,hj,hn⟩ := not_subset.mp big
  obtain ⟨i,rfl⟩ := (t.1 0).surjective j
  refine ⟨i,(t.1 0).injective ?_,?_⟩
  · rw [fixedP h]
    obtain ⟨x,_,hx⟩ := mem_image.mp hj
    rw [← hx,rot_pt,has_empty_axis hp h ho b hb,add_zero]
  · intro k e
    have hi : i ∈ bad := mem_image.mpr ⟨k,mem_univ _,(t.1 k).symm_apply_eq.mpr e.symm⟩
    exact hn (mem_image_of_mem _ hi)

theorem free_spin (hp : 5 ≤ p) (ho : openBox p none t)
    (h : spin g t = t) : g=0 := by
  by_contra gn
  obtain ⟨b,hb⟩ : ∃ b, g.2 b ≠ 0 := by
    by_contra! E
    exact right_ne_zero h gn (funext E)
  obtain ⟨i,hi,hs⟩ := good_row hp h ho b hb
  let A := univ.image (arm t.1 i)
  have na : #A = 4 := by
    have hu : Function.Injective (arm t.1 i) := fun k l => (ho.2 i).1 k l (hs k)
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
    exact (ho.2 i).2 k (hs k)
  have endgame := card_le_card (union_subset sa (avoids h ho b hb i hi))
  rw [card_union_of_disjoint da,na,card_rest,show #(line t.2 i) = p-2 from (ho.1 i).1] at endgame
  omega

end Pivot
