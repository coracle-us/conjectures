import Immanant.Lift
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Immanant
open Finset Equiv
variable {K : Type} [Field K] {v : K} {n r : ℕ}


def descentBelow (v : K) (F : U → V K) (a : U) :=
  ∀ b, weight b < weight a → ∀ i, drop b i → F b = op v i (F (flipAt b i))

lemma diamond {F : U → V K} {a : U} {i j : I} (hv : v ≠ 0)
    (ih : descentBelow v F a) (hi : drop a i) (hj : drop a j) (h : i.val+1=j.val) :
    op v i (F (flipAt a i)) = op v j (F (flipAt a j)) := by
  obtain ⟨u₁,u₂,u₃,u₄,u₅,u₆,u₇,u₈⟩ := adjacent_move h a
  have hp : a j.succ < a i.castSucc := by
    have hi' : a j.castSucc < a i.castSucc := (adjacent_indices h).1 ▸ hi
    exact lt_trans hj hi'
  have hj' : drop (flipAt a i) j := by rwa [drop,u₁,u₂]
  have hi' : drop (flipAt a j) i := by rwa [drop,u₃,u₄]
  have hi'' : drop (flipAt (flipAt a i) j) i := by
    rw [drop,u₅,u₆,(adjacent_indices h).1]
    exact hj
  have hj'' : drop (flipAt (flipAt a j) i) j := by
    rw [drop,u₇,u₈,← (adjacent_indices h).1]
    exact hi
  rw [ih _ (lower hi) _ hj',ih _ (lower hj) _ hi',ih _ ((lower hj').trans (lower hi)) _ hi'',
    ih _ ((lower hi').trans (lower hj)) _ hj'',op_braid hv i j h,flip_braid a i j h]

lemma unique_step {F : U → V K} {a : U} {i j : I} (hv : v ≠ 0)
    (ih : descentBelow v F a) (hi : drop a i) (hj : drop a j) :
    op v i (F (flipAt a i)) = op v j (F (flipAt a j)) := by
  by_cases e : i = j
  · rw [e]
  by_cases h : i.val+1=j.val
  · exact diamond hv ih hi hj h
  by_cases h' : j.val+1=i.val
  · exact (diamond hv ih hj hi h').symm
  have hn : i.val ≠ j.val := fun q => e (Fin.ext q)
  have hd : i.val+1 < j.val ∨ j.val+1 < i.val := by omega
  rw [ih _ (lower hi) j ((distant hd.symm a).mpr hj),ih _ (lower hj) i ((distant hd a).mpr hi),
    flip_comm a i j hd,op_comm v i j hd]

lemma move_drop (hv : v ≠ 0) (g : U → V K) (a : U) (i : I) (hi : drop a i) :
    extendF v g a = op v i (extendF v g (flipAt a i)) := by
  rw [extendF]
  split
  next h =>
    refine unique_step hv ?_ h.choose_spec hi
    exact fun b _ j hj => move_drop hv g b j hj
  next h => exact (h ⟨i,hi⟩).elim
termination_by weight a

lemma flat_adj {a : U} {i j : I} (hi : flat a i) (hj : drop a j)
    (h : i.val+1=j.val ∨ j.val+1=i.val) :
    drop (flipAt a j) i ∧ flat (flipAt (flipAt a j) i) j := by
  unfold flat at hi
  unfold drop at hj
  rcases h with h|h
  · obtain ⟨_,_,e,f,_,_,k,l⟩ := adjacent_move h a
    rw [drop,flat,e,f,k,l,← (adjacent_indices h).1]
    rw [← (adjacent_indices h).1] at hj
    exact ⟨hj.trans_eq hi.symm,hi⟩
  · obtain ⟨e,f,_,_,k,l,_,_⟩ := adjacent_move h a
    rw [drop,flat,e,f,k,l,(adjacent_indices h).1]
    rw [(adjacent_indices h).1] at hj
    exact ⟨hi.symm.trans_lt hj,hi⟩

def compatible (v : K) (g : U → V K) : Prop :=
  ∀ (a : U), Monotone a → ∀ i, flat a i → op v i (g a) = v • g a

lemma move_flat (hv : v≠0) (g : U → V K) (hg : compatible v g) (a : U) (i : I)
    (hi : flat a i) : op v i (extendF v g a) = v • extendF v g a := by
  by_cases ha : Monotone a
  · rw [sorted_value _ _ ha]
    exact hg _ ha _ hi
  rw [Fin.monotone_iff_le_succ] at ha
  push Not at ha
  obtain ⟨j,h⟩ := ha
  have hj : drop a j := h
  have ne : i ≠ j := by rintro rfl;exact h.ne' hi
  rw [move_drop hv g a j hj]
  by_cases hab : i.val+1=j.val ∨ j.val+1=i.val
  · obtain ⟨h1,h2⟩ := flat_adj hi hj hab
    have he (f : V K) : op v i (op v j (op v i f)) = op v j (op v i (op v j f)) :=
      hab.elim (fun p => op_braid hv i j p f) (fun p => (op_braid hv j i p f).symm)
    have hs := (lower h1).trans (lower hj)
    rw [move_drop hv g _ i h1, he, move_flat hv g hg _ j h2, op_smul, op_smul]
  · have hn : i.val ≠ j.val := fun q => ne (Fin.ext q)
    have hd : i.val+1 < j.val ∨ j.val+1 < i.val := by omega
    have hs := lower hj
    rw [op_comm v i j hd,move_flat hv g hg _ i ((distant_flat hd a).mpr hi),op_smul]
termination_by weight a

end Immanant
