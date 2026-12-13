import Connected.Subsets
/-! Reading univariate differences from the subset expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Connected
open Finset
open Ring (inverse)
variable {A R : Type} [DecidableEq A] [CommRing R]
variable {p : R} {B L : Finset A} {d : ℕ} {f g : Finset A → R}

open Cumulants (fd)

lemma Good.value (hf : Good p L d f) (X : Finset A) : p^d ∣ f X := by
  induction hf with
  | basis U c hc =>
    unfold mark
    split
    · exact (pow_dvd_pow p (Nat.le_add_right _ _)).trans hc
    · exact dvd_zero _
  | add _ _ hf hg => exact dvd_add hf hg

lemma Good.step (hf : Good p L d f) {a : A} (ha : a ∉ L) :
    ∃ g, Good p L (d+1) g ∧ ∀ X, a ∉ X → g X = f (insert a X) - f X := by
  induction hf with
  | basis U c hc =>
    by_cases hu : a ∈ U
    · have hmem := mem_sdiff.mpr (And.intro hu ha)
      have hh : d+1+#(U.erase a \ L) = d+#(U \ L) := by
        have eq : U.erase a \ L = (U \ L).erase a := by
          rw [erase_sdiff_distrib,erase_eq_of_notMem ha]
        rw [eq,card_erase_of_mem hmem]
        have : 0 < #(U \ L) := card_pos.mpr ⟨_,hmem⟩
        omega
      refine ⟨_,Good.basis (U.erase a) c (hh ▸ hc),?_⟩
      intro X hX
      have hn : ¬ U ⊆ X := fun e => hX (e hu)
      simp [mark,subset_insert_iff,hn]
    · refine ⟨_,Good.zero,?_⟩
      intro X _
      simp [mark,subset_insert_iff,erase_eq_of_notMem hu]
  | add _ _ hf hg =>
    obtain ⟨u,hu,eu⟩ := hf
    obtain ⟨v,hv,ev⟩ := hg
    refine ⟨_,hu.add hv,fun X hX => ?_⟩
    rw [eu X hX,ev X hX]
    ring

lemma Good.read (hf : Good p L d f) (X S : Finset A) (b : ℕ) (h : ℕ → R)
    (h₀ : ∀ a ∈ S, a ∉ X ∧ a ∉ L)
    (he : ∀ Y ⊆ S, f (Y ∪ X) = h (b+#Y)) :
    p^(d+#S) ∣ fd h #S b := by
  induction S using Finset.induction_on generalizing d f h with
  | empty =>
    simpa only [empty_union,card_empty,add_zero,Cumulants.fd_zero] using
      (show p^d ∣ h (b+#(∅:Finset A)) by rw [← he _ Subset.rfl];exact hf.value _)
  | @insert a S ha ih =>
    obtain ⟨hx,hl⟩ := h₀ a (mem_insert_self ..)
    obtain ⟨g,hg,eg⟩ := hf.step hl
    have hi := ih hg (fun n => h (n+1) - h n)
      (fun i hi => h₀ _ (mem_insert_of_mem hi)) (by
        intro Y hY
        have hy : a ∉ Y := fun e => ha (hY e)
        rw [eg _ (by simp [hy,hx]),← insert_union,
            he _ (insert_subset_insert a hY),he _ (hY.trans (subset_insert ..)),
            card_insert_of_notMem hy,add_assoc])
    rw [card_insert_of_notMem ha,Cumulants.fd_succ,← add_assoc,add_right_comm d #S 1]
    rwa [Cumulants.fd_sub,Cumulants.fd_shift] at hi

end Connected
