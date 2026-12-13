import Connected.Deletion
/-! Deletion when the component need only pay for vertices outside a given edge. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Leading
open Finset
open Ring (inverse)
open Connected
variable {A R : Type} [DecidableEq A] [CommRing R]
variable {p : R} {B L : Finset A} {d : ℕ} {f g : Finset A → R}
structure Assembly (p : R) (U : Pile A) (W w : Pile A → R) : Prop where
  unit : ∀ G ⊆ U, IsUnit (W G)
  split : ∀ G ⊆ U, ∀ t ∈ U, t ∉ G →
    W (insert t G) = ∑ H ∈ G.powerset, w (insert t H) * W (G \ H)
  charge : ∀ {H : Pile A} {t : Finset A}, H ⊆ U → 2 ≤ #H → t ∈ H → p^#(area H \ t) ∣ w H
variable {U G H : Pile A} {t : Finset A} {W w : Pile A → R}

lemma Assembly.units (h : Assembly p U W w) (hG : G ⊆ U) (X : Finset A) :
    IsUnit (onSet W G X) := h.unit _ ((filter_subset ..).trans hG)

lemma Assembly.locate (h : Assembly p U W w) (hG : G ⊆ U) (ht : t ∈ U) (hn : t ∉ G)
    (X : Finset A) (hx : t ⊆ X) :
    onSet W (insert t G) X = ∑ H ∈ G.powerset,
      mark (area (insert t H)) (w (insert t H)) X * onSet W (G \ H) X := by
  have hs : present G X ⊆ G := filter_subset ..
  unfold onSet
  rw [present_insert,ite_eq_left hx,h.split _ (hs.trans hG) _ ht (fun e => hn (hs e))]
  simp_rw [present_sdiff]
  refine Eq.trans ?_ (sum_subset (powerset_mono.mpr hs) ?_)
  · apply sum_congr rfl
    intro H hH
    have he : area (insert t H) ⊆ X := by
      unfold area
      rw [biUnion_insert]
      exact union_subset hx (mem_present.mp (mem_powerset.mp hH)).2
    simp only [mark,ite_eq_left he]
  · intro H hH he
    have hc : ¬ area (insert t H) ⊆ X := by
      intro e
      exact he (mem_powerset.mpr (mem_present.mpr ⟨mem_powerset.mp hH,
        area_subset.mpr fun u hu => area_subset.mp e u (mem_insert_of_mem hu)⟩))
    simp [mark,hc]

lemma Assembly.expand (h : Assembly p U W w) (hG : G ⊆ U) (ht : t ∈ U) (hn : t ∉ G)
    (c : R) (X : Finset A) :
    gain W G t c X = (1 + mark t (w {t} * c - 1) X) +
      ∑ H ∈ G.powerset.erase ∅, summand W w G t c H X := by
  have hu := h.units hG X
  by_cases hx : t ⊆ X
  · rw [gain,ite_eq_left hx,h.locate hG ht hn X hx,
      ← add_sum_erase _ _ (mem_powerset.mpr (empty_subset G)),mul_add,add_mul,
      sdiff_empty,show insert t (∅ : Pile A) = {t} from rfl,mark,ite_eq_left (by simpa [area] using hx : area {t} ⊆ X),
      mark,ite_eq_left hx,mul_sum,sum_mul]
    congr 1
    · rw [mul_assoc c _ _,mul_assoc,Ring.mul_inverse_cancel _ hu]
      ring
    · apply sum_congr rfl
      intro H _
      simp only [summand,mark]
      split <;> ring
  · have h0 (H : Pile A) : summand W w G t c H X = 0 := by
      have hh : ¬ area (insert t H) ⊆ X := fun e => hx (area_subset.mp e _ (mem_insert_self ..))
      simp [summand,mark,hh]
    have he : onSet W (insert t G) X = onSet W G X := by simp [onSet,present_insert,hx]
    simp [gain,he,hx,Ring.mul_inverse_cancel _ hu,mark,h0]


variable [Fintype A]
lemma Assembly.deletion (h : Assembly p U W w) (hG : G ⊆ U) (prior : Prior p W G) (hH : H ⊆ G)
    (ha : area H ⊆ L) :
    Good p L 0 (fun X => onSet W (G \ H) X * inverse (onSet W G X)) := by
  induction H using Finset.induction_on with
  | empty =>
    apply (Good.const 1).congr
    intro X
    rw [sdiff_empty,Ring.mul_inverse_cancel _ (h.units hG X)]
  | @insert u H hu ih =>
    have ha' := area_subset.mp ha
    have go := ih ((subset_insert ..).trans hH)
      (area_subset.mpr fun j hj => ha' _ (mem_insert_of_mem hj))
    have hj : u ∈ G \ H := mem_sdiff.mpr ⟨hH (mem_insert_self ..),hu⟩
    have hi := (prior (G \ H) sdiff_subset _ hj).mono (ha' _ (mem_insert_self ..))
    have hut (X) := h.units ((sdiff_subset (s:=G) (t:=H)).trans hG) X
    have hue (X) := h.units ((erase_subset u (G \ H)).trans (sdiff_subset.trans hG)) X
    have e : ∀ X, IsUnit (gain W ((G \ H).erase u) u 1 X) := by
      intro X
      simp only [gain,ite_self,one_mul,insert_erase hj]
      exact (hut X).mul (hue X).ringInverse
    apply ((hi.inv e).mul go).congr
    intro X
    simp only [gain,ite_self,one_mul,insert_erase hj,sdiff_insert]
    rw [Ring.inverse_mul (.inl (hut X)),Ring.inverse_inverse (hue X),
        ← mul_assoc,Ring.inverse_mul_cancel_right _ _ (hut X)]

lemma Assembly.grow (h : Assembly p U W w) (hG : G ⊆ U) (prior : Prior p W G)
    (ht : t ∈ U) (hn : t ∉ G)
    (c : R) (hc : p^#(t \ t) ∣ w {t} * c - 1) :
    Good p t 0 (gain W G t c) := by
  have h₁ := (Good.const (p:=p) (L:=t) 1).add
    (Good.basis t _ (show p^(0+#(t \ t)) ∣ w {t} * c - 1 by simpa only [zero_add] using hc))
  have h₂ : ∀ H ∈ G.powerset.erase ∅, Good p t 0 (summand W w G t c H) := by
    intro H hH
    obtain ⟨hh,h₀⟩ := mem_erase.mp hH
    have hs := mem_powerset.mp h₀
    have ha : area H ⊆ area (insert t H) :=
      area_subset.mpr fun u hu => subset_area (mem_insert_of_mem hu)
    have hd := h.deletion hG prior hs ha
    have hm := Good.mark_one.mul ((Good.const c).mul hd)
    have hq : 2 ≤ #(insert t H) := by
      rw [card_insert_of_notMem (fun e => hn (hs e))]
      have hx := card_pos.mpr (nonempty_iff_ne_empty.mpr hh)
      omega
    exact hm.pay _ (h.charge (insert_subset ht (hs.trans hG)) hq (mem_insert_self ..))
  exact (h₁.add (Good.sum _ _ h₂)).congr fun X => (h.expand hG ht hn c X).symm

theorem Assembly.prior (h : Assembly p U W w) (hG : G ⊆ U) : Prior p W G := by
  have main (J : Pile A) (hJ : J ⊆ U) (s : Finset A) (hs : s ∈ J) :
      Good p s 0 (gain W (J.erase s) s 1) := by
    induction J using Finset.strongInductionOn generalizing s with
    | _ J ih =>
      have hp : Prior p W (J.erase s) := by
        intro I hI u hu
        have hsub := hI.trans (erase_subset _ _)
        exact ih I ⟨hsub,fun hc => notMem_erase _ _ (hI (hc hs))⟩ (hsub.trans hJ) u hu
      exact h.grow ((erase_subset _ _).trans hJ) hp (hJ hs) (notMem_erase _ _)
        1 (by simp)
  exact fun J hJ s hs => main J (hJ.trans hG) s hs

end Leading
