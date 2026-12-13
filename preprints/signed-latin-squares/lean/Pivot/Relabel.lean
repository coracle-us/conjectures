import Pivot.Value
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Pivot
open Finset Equiv Trail
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}

def shift (a b : V ≃ W) : Box V ≃ Box W :=
  (Equiv.piCongrRight fun _ : K =>
     a.permCongr.trans (Equiv.mulLeft (a.symm.trans b : Perm W))).prodCongr
     (a.prodCongr b).finsetCongr

variable (a b : V ≃ W) (t : Box V) (z : V)
omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
@[simp] lemma shift_P (i : V) (k : K) :
   (shift a b t).1 k (a i) = b (t.1 k i) := by
  change b (a.symm (a (t.1 k (a.symm (a i))))) = _
  simp

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
@[simp] lemma shift_D (i j : V) :
    (a i,b j) ∈ (shift a b t).2 ↔ (i,j) ∈ t.2 := by
  change (a.prodCongr b).toEmbedding (i,j) ∈ t.2.map (a.prodCongr b).toEmbedding ↔ _
  rw [mem_map']

@[simp] lemma shift_sgn : signP (shift a b t).1 = signP t.1 := by
  let m : Perm W := a.symm.trans b
  have he : (shift a b t).1 = (fun _ : K => m) * (fun i => a.permCongr (t.1 i)) := rfl
  rw [he,signP_mul]
  have hm : signP (fun _ : K => m) = 1 := by
    rw [signP,prod_const,card_univ,show Fintype.card K = 4 by decide]
    rcases Int.units_eq_one_or (Perm.sign m) with h|h <;> simp [h]
  rw [hm,one_mul]
  exact prod_congr rfl fun i _ => congrArg (fun u : ℤˣ => (u:ℤ)) (Perm.sign_permCongr a (t.1 i))

@[simp] lemma shift_row (i : V) : row (shift a b t).2 (a i) = row t.2 i := by
  rw [row,row,card_filter,card_filter]
  exact (Fintype.sum_equiv b _ _ fun _ => by simp).symm

@[simp] lemma shift_col (j : V) : col (shift a b t).2 (b j) = col t.2 j := by
  rw [col,col,card_filter,card_filter]
  exact (Fintype.sum_equiv a _ _ fun _ => by simp).symm

@[simp] lemma shift_regular : regular d (shift a b t).2 ↔ regular d t.2 := by
  rw [regular,regular,forall_and,forall_and,← a.forall_congr_right (q:=fun i =>
    row (shift a b t).2 i = d),← b.forall_congr_right (q:=fun j => col (shift a b t).2 j = d)]
  simp

@[simp] lemma shift_open : openBox p (b z) (shift a b t) ↔ openBox p z t := by
  rw [openBox,openBox,shift_regular]
  apply and_congr_right
  intro _
  rw [← a.forall_congr_right]
  simp only [clear,arm,shift_P,ne_eq,b.apply_eq_iff_eq,mem_line,shift_D]

@[simp] lemma shift_valid : valid d (shift a b t) ↔ valid d t := by
  rw [valid,valid,shift_regular]
  apply and_congr_right
  intro _
  rw [← a.forall_congr_right]
  simp only [ok,Function.Injective,arm,shift_P,b.apply_eq_iff_eq,mem_line,shift_D]

@[simp] lemma shift_weight : weight p (b z) (shift a b t) = weight p z t := by
  rw [weight,weight,shift_sgn]
  congr 1
  have he (i : V) : marks (b z) (arm (shift a b t).1 (a i)) = marks z (arm t.1 i) := by
    ext k
    simp [arm]
  exact (Fintype.prod_equiv a _ _ fun i => by rw [he]).symm

include a b in
lemma total_transfer (d : ℕ) : total V d = total W d :=
  Fintype.sum_equiv (shift a b) _ _ fun _ => by simp

end Pivot
