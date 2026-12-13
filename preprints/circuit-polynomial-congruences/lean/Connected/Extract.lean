import Connected.Block
/-! Smoothness of the normalized successive ratios for a symmetric full graph. -/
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

open Cumulants (fd Smooth)
variable [Fintype A]

theorem Model.extract (h : Model p (types A) W w) {F : ℕ → R}
    (hs : ∀ X : Finset A, onSet W (types A) X = F #X)
    (β : R) (hc : ∀ t : Finset A, #t = 2 → p ∣ w {t} * inverse β - 1)
    (k b : ℕ) (hn : Fintype.card A = 1+b+k) :
    p^k ∣ fd (Cumulants.next F β) k b := by
  obtain ⟨X,_,hx⟩ := exists_subset_card_eq
    (show b+1 ≤ #(univ : Finset A) by rw [card_univ,hn];omega)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #X by omega)
  let S := univ \ X
  have hs' : #S = k := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hn,hx]
    omega
  have hx' : ∀ i ∈ S, i ∉ X ∧ i ∉ ({a} : Finset A) := by
    intro i hi
    have he := (mem_sdiff.mp hi).2
    exact ⟨he,fun e => he ((mem_singleton.mp e).symm ▸ ha)⟩
  have r := (h.block a _ hc).read X S b (Cumulants.next F β) hx' (by
    intro Y hY
    have hya : a ∈ Y ∪ X := mem_union_right _ ha
    have hd : Disjoint Y X := disjoint_left.mpr fun _ hi => (hx' _ (hY hi)).1
    rw [addBlock,factor _ _ _ hya,hs,hs,card_erase_of_mem hya,
      card_union_of_disjoint hd,hx,Cumulants.next,
      show #Y+(b+1)=b+#Y+1 by omega,Nat.add_sub_cancel]
    ring)
  rwa [zero_add,hs'] at r

theorem interpolation {F : ℕ → R} (β : R)
    (h : ∀ n, ∃ W w : Pile (Fin n) → R, Model p (types (Fin n)) W w ∧
        (∀ X, onSet W (types (Fin n)) X = F #X) ∧
        ∀ t : Finset (Fin n), #t = 2 → p ∣ w {t} * inverse β - 1) :
    Smooth p 0 (Cumulants.next F β) := by
  intro k b
  rw [zero_add]
  obtain ⟨W,w,hm,hs,hc⟩ := h (1+b+k)
  exact hm.extract hs β hc k b (Fintype.card_fin _)

end Connected
