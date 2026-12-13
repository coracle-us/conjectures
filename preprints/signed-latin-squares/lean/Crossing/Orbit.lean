import Migrate.Result
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Crossing
open Finset Equiv Trail Pivot Migrate
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}


def gap (p : ℕ) (z j : V) (t : Box V) :=
   signP t.1 * br (regular (p-2) t.2) *
   (changed z j t - ordinary z (exchange z j t))

lemma sup {z j : V} {t : Box V} (hj : j ≠ z) (h : gap p z j t ≠ 0) :
    regular (p-2) t.2 ∧ fits z j t := by
  obtain ⟨he,h0⟩ := mul_ne_zero_iff.mp h
  refine ⟨by by_contra e; exact (mul_ne_zero_iff.mp he).2 (brF e),?_⟩
  by_contra hf
  rw [not_not.mp (mt fit_changed hf),not_not.mp (mt (fit_ex hj) hf),sub_zero] at h0
  exact h0 rfl

lemma gain_gap (hp : 5 ≤ p) (hv : Fintype.card V = 2*p+1)
    (z j : V) (hj : j ≠ z) (t : Box V) : (p:ℤ) ∣ gap p z j t := by
  by_cases h : gap p z j t = 0
  · rw [h]
    exact dvd_zero _
  obtain ⟨hr,_⟩ := sup hj h
  apply dvd_mul_of_dvd_right
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub]
  exact sub_eq_zero.mpr (compare_rows hp hv hj hr)

section
variable [Fact p.Prime] {g : H p} {t : Box (Nodes p)} {j : Nodes p}

lemma free_sup (hp : 5 ≤ p) (hjne : j ≠ none) (ho : regular (p-2) t.2)
    (hf : fits none j t)
    (h : spin g t = t) : g=0 := by
  by_contra gn
  obtain ⟨b,hb⟩ : ∃ b, g.2 b ≠ 0 := by
    by_contra! E
    exact right_ne_zero h gn (funext E)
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



lemma move_gap (p : ℕ) (a b : Perm V) (z j : V) (t : Box V) (ha : a z=z) (hb : b z=z) :
    gap p z (b j) (shift a b t) = gap p z j t := by
  simp only [gap,shift_sgn,shift_regular,move_changed a b z j t ha hb,
    exchange_comm a b z j t hb,move_ord a b z _ ha hb]

theorem sum_weighted (hp : 5 ≤ p) (w : Nodes p → Edges (Nodes p) → ℤ)
    (h0 : ∀ D, w none D = 0)
    (hw : ∀ g : H p, ∀ t : Box (Nodes p), ∀ j, w (rot g.2 j) (spin g t).2 = w j t.2) :
    (p:ℤ)^5 ∣ ∑ t : Box (Nodes p), ∑ j, w j t.2 * gap p none j t := by
  classical
  rw [pow_succ]
  apply sum_mem_of_fixed univ (fun g : H p => spin g) (spin_add (p:=p)) (spin_zero (p:=p))
    (fun _ _ _ => mem_univ _) (fun t => ∑ j, w j t.2 * gap p none j t)
  · intro t _
    have im (g : H p) :
        (∑ j, w j (spin g t).2 * gap p none j (spin g t)) = ∑ j, w j t.2 * gap p none j t := by
      symm
      refine Fintype.sum_equiv (rot g.2) _ _ fun j => ?_
      rw [hw]
      unfold Pivot.spin
      rw [move_gap p (rot g.1) (rot g.2) none j t rfl rfl]
    simp_rw [im]
    rw [sum_const,card_univ,nsmul_eq_mul,cardH]
    refine mul_dvd_mul dvd_rfl (dvd_sum fun j _ => ?_)
    by_cases hj : j = none
    · simp [hj,h0]
    · exact dvd_mul_of_dvd_right (gain_gap hp size none j hj t) _
  · intro g gn
    unfold fixedSum
    apply dvd_sum
    intro t _
    split_ifs with h
    · apply dvd_sum
      intro j _
      by_cases hj : j = none
      · simp [hj,h0]
      · have he : gap p none j t = 0 := by
          by_contra hn
          obtain ⟨ho,hf⟩ := sup hj hn
          exact gn (free_sup hp hj ho hf h)
        simp [he]
    · exact dvd_zero _

end
end Crossing
