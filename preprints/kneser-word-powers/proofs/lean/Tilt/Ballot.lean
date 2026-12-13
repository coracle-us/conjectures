import Tilt.Choose
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
set_option autoImplicit false
noncomputable section
namespace Tilt
open Finset Equiv

variable {I : Type} [Fintype I] [LinearOrder I] {a t p : ℕ}

variable {w : Word I a}

def occ (bw : balanced t w) (d : Fin t) (i : Fin a) : I :=
  ((fiber w i).orderIsoOfFin (bw i) d).val

lemma occ_letter (bw : balanced t w) (d : Fin t) (i : Fin a) :
    w (occ bw d i) = i :=
  mem_fiber.mp (((fiber w i).orderIsoOfFin (bw i) d).property)

lemma occ_mono (bw : balanced t w) (i : Fin a) : StrictMono (fun d => occ bw d i) :=
  fun _ _ h => ((fiber w i).orderIsoOfFin (bw i)).strictMono h

def layout (bw : balanced t w) : Slot I a t := Equiv.symm (ofBijective
    (fun q : Fin t × Fin a => occ bw q.1 q.2) (by
      constructor
      · intro x y h
        change occ bw x.1 x.2 = occ bw y.1 y.2 at h
        have eq : x.2=y.2 := by simpa only [occ_letter bw] using congrArg w h
        rw [eq] at h
        exact Prod.ext ((occ_mono bw y.2).injective h) eq
      · intro x
        let y : fiber w (w x) := ⟨x,mem_fiber.mpr rfl⟩
        obtain ⟨d,hd⟩ := ((fiber w (w x)).orderIsoOfFin (bw _)).surjective y
        exact ⟨(d,w x),congrArg Subtype.val hd⟩))

@[simp] lemma layout_occ (bw : balanced t w) (d : Fin t) (i : Fin a) :
    layout bw (occ bw d i) = (d,i) := (layout bw).apply_symm_apply (d,i)

@[simp] lemma paint_occ (bw : balanced t w) (σ : Rot a t) (d : Fin t) (i : Fin a) :
    paint (layout bw) σ (occ bw d i) = σ d i := by simp [paint]

lemma normal (bw : balanced t w) : vol (layout bw) w = 1 := by
  have hp : paint (layout bw) (fun _ => 1) = w := by
    funext z
    obtain ⟨⟨d,i⟩,rfl⟩ := (layout bw).symm.surjective z
    change paint (layout bw) _ (occ bw d i) = w (occ bw d i)
    rw [paint_occ,occ_letter bw]
    rfl
  exact (congrArg (vol (layout bw)) hp.symm).trans ((vol_paint ..).trans (by simp [eps]))

def ballot (bw : balanced t w) := ∀ d : Fin t, StrictMono (occ bw d)

lemma minimal {bw : balanced t w} (b : ballot bw) {x : Word I a} (lt : toLex x < toLex w) :
    vol (layout bw) x = 0 := by
  by_contra nz
  obtain ⟨σ,rfl⟩ := vol_supported _ nz
  obtain ⟨z,earlier,bad⟩ := lt
  obtain ⟨⟨d,j⟩,rfl⟩ := (layout bw).symm.surjective z
  change paint (layout bw) σ (occ bw d j) < w (occ bw d j) at bad
  rw [paint_occ,occ_letter bw] at bad
  have hi := earlier (occ bw d (σ d j)) (b d bad)
  change paint (layout bw) σ _ = w _ at hi
  rw [paint_occ,occ_letter bw] at hi
  exact bad.ne ((σ d).injective hi)

lemma slab_le {U : Finset I} {i j : Fin a} (ij : i < j) {x : Word I a}
    (bw : balanced t w) (bx : balanced t x) (hw : w ∈ slab U i j w)
    (hx : x ∈ slab U i j w)
    (ord : ∀ v ∈ U, ∀ u ∈ U, w v = j → w u = i → v < u) :
    toLex x ≤ toLex w := by
  by_contra! lt
  obtain ⟨u,prev,bad⟩ := lt
  have hu : u ∈ U := by
    by_contra h
    exact bad.ne ((mem_filter.mp hx).2.1 u h).symm
  have hw' := (mem_filter.mp hw).2.2 u hu
  have hx' := (mem_filter.mp hx).2.2 u hu
  change w u < x u at bad
  have wi : w u=i := by grind
  have hh : hit U i x ⊂ hit U i w := by
    have sub : hit U i x ⊆ hit U i w := by
      intro v hv
      obtain ⟨hv,hvi⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨hv,?_⟩
      rcases (mem_filter.mp hw).2.2 v hv with he|he
      · exact he
      exact (prev v (ord _ hv _ hu he wi)).trans hvi
    exact (ssubset_iff_of_subset sub).mpr
      ⟨u,mem_filter.mpr ⟨hu,wi⟩,fun h => bad.ne (wi.trans (mem_filter.mp h).2.symm)⟩
  exact (card_lt_card hh).ne (count_same hx hw bx bw i)

lemma locate {F : Word I a → ℤ} (h : rule p t F) (bw : balanced t w)
    (nz : ¬ (p:ℤ) ∣ F w) (first : ∀ x, toLex x < toLex w → (p:ℤ) ∣ F x) :
    ballot bw := by
  intro d i j ij
  by_contra! reverse
  let A := (Iic d).image (fun c => occ bw c j)
  let B := (Ici d).image (fun c => occ bw c i)
  have left (v : I) (hv : v ∈ A) :
      w v=j ∧ v ≤ occ bw d j := by
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
    exact ⟨occ_letter ..,(occ_mono bw j).monotone (mem_Iic.mp hc)⟩
  have right (v : I) (hv : v ∈ B) :
      w v=i ∧ occ bw d i ≤ v := by
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
    exact ⟨occ_letter ..,(occ_mono bw i).monotone (mem_Ici.mp hc)⟩
  have dis : Disjoint A B :=
    disjoint_left.mpr (fun v ha hb => ij.ne ((right _ hb).1.symm.trans (left _ ha).1))
  have card : (A ∪ B).card=t+1 := by
    rw [card_union_of_disjoint dis,show A.card=(Iic d).card from
      card_image_of_injective _ (occ_mono bw j).injective,show B.card=(Ici d).card from
      card_image_of_injective _ (occ_mono bw i).injective]
    simp only [Fin.card_Iic,Fin.card_Ici]
    omega
  have hw : w ∈ slab (A ∪ B) i j w := by
    refine mem_filter.mpr ⟨mem_univ _,by simp,fun v hv => ?_⟩
    exact (mem_union.mp hv).elim (fun ha => Or.inr (left v ha).1)
      (fun hb => Or.inl (right v hb).1)
  have ord : ∀ v ∈ A ∪ B, ∀ u ∈ A ∪ B, w v = j → w u = i → v < u := by
    intro v hv u hu hj hi
    have ha : v ∈ A := (mem_union.mp hv).resolve_right
      (fun hb => ij.ne ((right v hb).1.symm.trans hj))
    have hb : u ∈ B := (mem_union.mp hu).resolve_left
      (fun hc => ij.ne (hi.symm.trans (left u hc).1))
    exact lt_of_le_of_ne ((left v ha).2.trans (reverse.trans (right u hb).2))
      (fun e => ij.ne (hi.symm.trans ((congrArg w e).symm.trans hj)))
  have hh := h.2 _ card i j ij w
  rw [← add_sum_erase _ F hw] at hh
  have div : (p:ℤ) ∣ ∑ x ∈ (slab (A ∪ B) i j w).erase w, F x := by
    apply dvd_sum
    intro x hx
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    by_cases z : F x=0
    · rw [z]; exact dvd_zero _
    exact first x (lt_of_le_of_ne (slab_le ij bw (h.1 x z) hw hx ord)
      (fun e => ne (toLex.injective e)))
  exact nz ((dvd_add_left div).mp hh)
end Tilt
