import Connected.Family
/-! Deletion of inactive types and the price of changing one type. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Connected
open Finset
open Ring (inverse)
variable {A R : Type} [DecidableEq A] [CommRing R]
variable {p : R} {B L : Finset A} {d : ℕ} {f g : Finset A → R}

variable {U G H : Pile A} {t : Finset A} {W w : Pile A → R}

variable [Fintype A]

def Prior (p : R) (W : Pile A → R) (G : Pile A) : Prop :=
  ∀ J ⊆ G, ∀ u ∈ J, Good p u 0 (gain W (J.erase u) u 1)

lemma Model.deletion (h : Model p U W w) (hG : G ⊆ U) (prior : Prior p W G) (hH : H ⊆ G)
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

omit [Fintype A] in
lemma Model.charge (h : Model p U W w) (hH : H ⊆ U) (hh : 2 ≤ #H)
    (ht : t ∈ H) (he : B ⊆ t) (hb : B = ∅ → t = ∅) :
    p^#(area H \ B) ∣ w H := by
  by_cases hB : B = ∅
  · rw [hB,sdiff_empty]
    exact h.core _ hH hh (hb hB ▸ ht)
  · have : 0 < #B := card_pos.mpr (nonempty_iff_ne_empty.mpr hB)
    rw [card_sdiff_of_subset (he.trans (subset_area ht))]
    exact (pow_dvd_pow p (Nat.sub_le_sub_left this _)).trans (h.cost _ hH hh)

lemma Model.grow (h : Model p U W w) (hG : G ⊆ U) (prior : Prior p W G)
    (ht : t ∈ U) (hn : t ∉ G) (he : B ⊆ t) (hb : B = ∅ → t = ∅)
    (c : R) (hc : p^#(t \ B) ∣ w {t} * c - 1) :
    Good p B 0 (gain W G t c) := by
  have h₁ := (Good.const (p:=p) (L:=B) 1).add
    (Good.basis t _ (show p^(0+#(t \ B)) ∣ w {t} * c - 1 by simpa only [zero_add] using hc))
  have h₂ : ∀ H ∈ G.powerset.erase ∅, Good p B 0 (summand W w G t c H) := by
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
    exact hm.pay _ (h.charge (insert_subset ht (hs.trans hG)) hq (mem_insert_self ..) he hb)
  exact (h₁.add (Good.sum _ _ h₂)).congr fun X => (h.expand hG ht hn c X).symm

theorem Model.prior (h : Model p U W w) (hG : G ⊆ U) : Prior p W G := by
  have main (J : Pile A) (hJ : J ⊆ U) (s : Finset A) (hs : s ∈ J) :
      Good p s 0 (gain W (J.erase s) s 1) := by
    induction J using Finset.strongInductionOn generalizing s with
    | _ J ih =>
      have hp : Prior p W (J.erase s) := by
        intro I hI u hu
        have hsub := hI.trans (erase_subset _ _)
        exact ih I ⟨hsub,fun hc => notMem_erase _ _ (hI (hc hs))⟩ (hsub.trans hJ) u hu
      exact h.grow ((erase_subset _ _).trans hJ) hp (hJ hs) (notMem_erase _ _)
        Subset.rfl id 1 (by simp)
  exact fun J hJ s hs => main J (hJ.trans hG) s hs

lemma Model.one (h : Model p U W w) (hG : G ⊆ U) (ht : t ∈ U) (hn : t ∉ G)
    {a : A} (ha : a ∈ t) (c : R) (hc : p^(#t-1) ∣ w {t} * c - 1) :
    Good p {a} 0 (gain W G t c) := by
  apply h.grow hG (h.prior hG) ht hn (singleton_subset_iff.mpr ha) (by simp)
  rwa [card_sdiff_of_subset (singleton_subset_iff.mpr ha),card_singleton]

end Connected
