import Tilt.Words
set_option autoImplicit false
noncomputable section
namespace Tilt
open Finset Equiv

variable {I : Type} [Fintype I] [DecidableEq I] {a t p : ℕ}


def hit (U : Finset I) (i : Fin a) (x : Word I a) := U.filter (fun u => x u=i)

lemma hit_split (U : Finset I) (i : Fin a) (x : Word I a) :
    (fiber x i).card = (hit U i x).card + (hit (univ \ U) i x).card := by
  simp only [fiber,hit,card_filter]
  exact (sum_add_sum_compl U _).symm

lemma outside_same {U : Finset I} {i j : Fin a} {w x y : Word I a}
    (hx : x ∈ slab U i j w) (hy : y ∈ slab U i j w) (c : Fin a) :
    hit (univ \ U) c x = hit (univ \ U) c y := by
  refine filter_congr (fun u hu => ?_)
  have hn := (mem_sdiff.mp hu).2
  rw [(mem_filter.mp hx).2.1 u hn,(mem_filter.mp hy).2.1 u hn]

lemma count_same {U : Finset I} {i j : Fin a} {w x y : Word I a}
    (hx : x ∈ slab U i j w) (hy : y ∈ slab U i j w) (bx : balanced t x)
    (byy : balanced t y) (c : Fin a) :
    (hit U c x).card = (hit U c y).card := by
  have h := (bx c).trans (byy c).symm
  rw [hit_split U,hit_split U c y,outside_same hx hy] at h
  exact Nat.add_right_cancel h

lemma hit_pair {U : Finset I} {i j : Fin a} {w x : Word I a} (ne : i≠j)
    (hx : x ∈ slab U i j w) : (hit U i x).card + (hit U j x).card = U.card := by
  have e : hit U j x = U.filter fun u => ¬x u=i := by
    refine filter_congr fun u hu => ?_
    rcases (mem_filter.mp hx).2.2 u hu with h|h <;> simp [h,ne,ne.symm]
  rw [e]
  exact card_filter_add_card_filter_not _

lemma hit_else {U : Finset I} {i j c : Fin a} {w x : Word I a}
    (hi : c ≠ i) (hj : c ≠ j) (hx : x ∈ slab U i j w) : hit U c x = ∅ := by
  ext u
  simp only [hit,mem_filter,notMem_empty,iff_false]
  intro h
  rcases (mem_filter.mp hx).2.2 u h.1 with g|g
  · exact hi (h.2.symm.trans g)
  · exact hj (h.2.symm.trans g)

lemma bal_of_hits {U : Finset I} {i j : Fin a} {w x y : Word I a} (ne : i≠j)
    (hx : x ∈ slab U i j w) (hy : y ∈ slab U i j w) (bx : balanced t x)
    (cnt : (hit U i x).card=(hit U i y).card) : balanced t y := by
  intro c
  rw [← bx c,hit_split U,hit_split U c x,outside_same hx hy]
  congr 1
  by_cases hi : c=i
  · subst c; exact cnt.symm
  by_cases hj : c=j
  · subst c
    exact Nat.add_left_cancel (cnt ▸ ((hit_pair ne hy).trans (hit_pair ne hx).symm))
  rw [hit_else hi hj hy,hit_else hi hj hx]

lemma hit_inj {U : Finset I} {i j : Fin a} {w x y : Word I a}
    (hx : x ∈ slab U i j w) (hy : y ∈ slab U i j w) (e : hit U i x=hit U i y) :
    x=y := by
  funext u
  by_cases hu : u ∈ U
  · have h : x u=i ↔ y u=i := by
      simpa [hit,hu] using (show u ∈ hit U i x ↔ u ∈ hit U i y by rw [e])
    rcases (mem_filter.mp hx).2.2 u hu with A|A <;>
      rcases (mem_filter.mp hy).2.2 u hu with B|B <;> grind
  · rw [(mem_filter.mp hx).2.1 u hu,(mem_filter.mp hy).2.1 u hu]

lemma slab_card {U : Finset I} {i j : Fin a} {w x : Word I a} (ne : i≠j)
    (hx : x ∈ slab U i j w) (bx : balanced t x) :
    #((slab U i j w).filter (balanced t)) = U.card.choose (hit U i x).card := by
  rw [← card_powersetCard]
  refine card_bij (fun y _ => hit U i y) ?_ ?_ ?_
  · intro y hy
    obtain ⟨h,b⟩ := mem_filter.mp hy
    exact mem_powersetCard.mpr ⟨filter_subset _ _,count_same h hx b bx _⟩
  · intro y hy z hz h
    exact hit_inj (mem_filter.mp hy).1 (mem_filter.mp hz).1 h
  · intro A hA
    obtain ⟨sub,cnt⟩ := mem_powersetCard.mp hA
    let y : Word I a := fun u => if u∈U then (if u ∈ A then i else j) else w u
    have eq : hit U i y=A := by
      ext u
      have := @sub u
      simp only [hit,mem_filter,y]
      split_ifs <;> grind
    have h : y ∈ slab U i j w := by
      refine mem_filter.mpr ⟨mem_univ _,fun u hu => by simp [y,hu],fun u hu => ?_⟩
      by_cases e : u ∈ A <;> simp [y,hu,e]
    exact ⟨y,mem_filter.mpr ⟨h,bal_of_hits ne hx h bx (by rw [eq,cnt])⟩,eq⟩

def uniform (t : ℕ) (x : Word I a) : ℤ := if balanced t x then 1 else 0

lemma uniform_rule (a t : ℕ) (hp : p.Prime) {s : ℕ} (pow : t+1=p^s) :
    rule p t (uniform (I:=I) (a:=a) t) := by
  refine ⟨fun w hw => by by_contra b; simp [uniform,b] at hw,?_⟩
  intro U hU i j hij w
  unfold uniform
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  by_cases hx : ((slab U i j w).filter (balanced t)).Nonempty
  · obtain ⟨x,hx⟩ := hx
    obtain ⟨h,b⟩ := mem_filter.mp hx
    have he := hit_pair hij.ne h
    have bd (c : Fin a) : (hit U c x).card ≤ t := by
      have g := b c
      rw [hit_split U] at g
      omega
    have := bd i
    have := bd j
    rw [slab_card hij.ne h b,hU,pow]
    exact_mod_cast hp.dvd_choose_pow (n:=s) (k:=(hit U i x).card) (by omega) (by omega)
  · rw [not_nonempty_iff_eq_empty.mp hx]
    simp
end Tilt
