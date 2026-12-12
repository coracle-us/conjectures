import Seven
import Profiles

/-!
# Uniform block-count layers

Merging two blocks strictly coarsens a partition and lowers the block
count by one. This identifies every maximal element of each threshold
down-set, including the seven-block layer of the seventeen-site example.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace PartitionClasses
noncomputable section

variable {α : Type} [Finite α] {P : Setoid α} {k : ℕ}

theorem merge_blocks (h : 1 < blocks P) :
    ∃ Q : Setoid α, P ≤ Q ∧ blocks Q = blocks P - 1 := by
  classical
  let _ : Fintype (Quotient P) := Fintype.ofFinite _
  have ht : Nontrivial (Quotient P) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by simpa [blocks,Nat.card_eq_fintype_card] using h)
  obtain ⟨a,b,hab⟩ := exists_pair_ne (Quotient P)
  let f : Quotient P → {x : Quotient P // x ≠ a} :=
    fun x => if hx : x ≠ a then ⟨x,hx⟩ else ⟨b,hab.symm⟩
  have hf : Function.Surjective f := by
    rintro ⟨x,hx⟩
    exact ⟨x,by simp only [f,dif_pos hx]⟩
  let g := f ∘ Quotient.mk P
  refine ⟨Setoid.ker g,fun x y hxy => congrArg f (Quotient.eq.mpr hxy),?_⟩
  have hg : Function.Surjective g := hf.comp Quotient.mk_surjective
  rw [blocks,Nat.card_congr (Setoid.quotientKerEquivOfSurjective g hg),blocks,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_compl (fun x => x = a)).trans (by rw [Fintype.card_subtype_eq])

theorem maximal_blocks (hk : 1 ≤ k) :
    Maximal (· ∈ atLeast α k) P ↔ blocks P = k := by
  refine ⟨fun hp => ?_,maximal_atLeast⟩
  have hh : k ≤ blocks P := hp.1
  by_contra h
  obtain ⟨Q,hq,hb⟩ := merge_blocks (P := P) (by omega)
  have hmem : Q ∈ atLeast α k := show k ≤ blocks Q by omega
  have he := antitone_blocks (hp.2 hmem hq)
  omega

theorem layer_antichain (α : Type) [Finite α] (k : ℕ) :
    IsAntichain (· ≤ ·) {P : Setoid α | blocks P = k} := by
  intro P hp Q hq hne hle
  exact hne (eq_of_refinement hle (Eq.trans hp (Eq.symm hq)))

def threshold : Downset (Setoid (Fin 17)) := by
  have h : 0 < Nat.card {P : Setoid (Fin 17) // blocks P = 7} := by
    rw [seventeen_seven]
    decide
  obtain ⟨P,hp⟩ := (Nat.card_pos_iff.mp h).1.some
  exact ⟨atLeast _ 7,⟨P,show 7 ≤ blocks P from hp.ge⟩⟩

theorem threshold_maxima :
    maxima threshold = {P : Setoid (Fin 17) | blocks P = 7} := by
  ext P
  exact maximal_blocks (by decide)

theorem threshold_count : (maxima threshold).ncard = 25708104786 := by
  rw [threshold_maxima,← Nat.card_coe_set_eq]
  exact seventeen_seven

end
end PartitionClasses
