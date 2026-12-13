import Schmidt.Line

/-!
# Four explicit Werner-side mixtures

Three vertices use a single matrix unit. The remaining vertex is a
half-weight projector of the sum of two exchanged matrix units.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Schmidt
open Matrix Finset

variable {I J : Type} [DecidableEq I] [DecidableEq J]

def atom (x y : I) : Sq I := Matrix.single x y 1

theorem atom_apply (x y i j : I) :
    atom x y i j = if x = i ∧ y = j then 1 else 0 := Matrix.single_apply _ _ _ _ _

def cross (M N : Sq I) : Op I := vecMulVec (vector M) (star (vector N))

omit [DecidableEq I] in
theorem cross_apply (M N : Sq I) (i j k l : I) :
    cross M N (i,j) (k,l) = M i j * star (N k l) := rfl

theorem cross_atom (x y u v : I) : cross (atom x y) (atom u v) = atom (x,y) (u,v) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [cross_apply,atom_apply,atom_apply,atom_apply]
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

theorem pure_atom (x y : I) : pureOp (atom x y) = atom (x,y) (x,y) := cross_atom x y x y

theorem pure_pair (x y : I) : pureOp (atom x y + atom y x) =
    atom (x,y) (x,y) + atom (x,y) (y,x) + atom (y,x) (x,y) + atom (y,x) (y,x) := by
  rw [←cross_atom,←cross_atom,←cross_atom,←cross_atom]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [pure_apply,cross_apply,Matrix.add_apply,star_add]
  ring

variable [Fintype I]

theorem atom_rank (x y : I) : (atom x y).rank ≤ 1 := by
  have he : atom x y = vecMulVec (fun i => if x = i then 1 else 0)
      (fun j => if y = j then 1 else 0) := by
    ext i j
    rw [atom_apply,vecMulVec_apply]
    split_ifs <;> simp_all
  rw [he]
  exact rank_vecMulVec_le _ _

theorem pair_rank (x y : I) : (atom x y + atom y x).rank ≤ 2 := by
  let C : Matrix I (Fin 2) ℂ := of fun i t =>
    ![if x = i then 1 else 0,if y = i then 1 else 0] t
  let D : Matrix (Fin 2) I ℂ := of fun t j =>
    ![if y = j then 1 else 0,if x = j then 1 else 0] t
  have he : atom x y + atom y x = C * D := by
    ext i j
    rw [Matrix.add_apply,atom_apply,atom_apply,mul_apply,Fin.sum_univ_two]
    simp [C,D]; grind
  rw [he]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (Fintype.card_fin 2).le)

theorem atom_probe (W : Sq I) (x y : I) : (W * atom x y).trace = W y x := by
  rw [atom,trace_mul_single]
  simp

theorem pair_probe (W : Op I) (x y : I) :
    (W * pureOp (atom x y + atom y x)).trace =
      W (x,y) (x,y) + W (y,x) (x,y) + W (x,y) (y,x) + W (y,x) (y,x) := by
  simp only [pure_pair,mul_add,trace_add,atom_probe]

variable [Fintype J]

theorem atom_moments (i k : I) (j l : J) :
    Moments (pureOp (atom (i,j) (k,l))) 1
      (if i = k then 1 else 0) (if j = l then 1 else 0)
      (if i = k ∧ j = l then 1 else 0) := by
  rw [pure_atom]
  constructor
  · rw [←one_mul (atom _ _),atom_probe]
    simp
  all_goals
    rw [atom_probe]
    by_cases hi : i = k <;> by_cases hj : j = l <;>
      simp [swapA,swapB,swapAB,box_entry,flip_apply,hi,hj,eq_comm]

theorem pair_moments {i k : I} {j l : J} (hi : i ≠ k) (hj : j ≠ l) :
    Moments (pureOp (atom (i,j) (k,l) + atom (k,l) (i,j))) 2 0 0 2 := by
  constructor
  · rw [←one_mul (pureOp _),pair_probe]
    norm_num [Matrix.one_apply,hi,Ne.symm hi]
  all_goals
    rw [pair_probe]
    norm_num [swapA,swapB,swapAB,box_entry,flip_apply,Matrix.one_apply,
      hi,hj,Ne.symm hi,Ne.symm hj]

variable [Nontrivial I] [Nontrivial J]

theorem vertex00 : ∃ X : Op (I × J), Bound 1 X ∧ Moments X 1 0 0 0 := by
  obtain ⟨i,k,hi⟩ := exists_pair_ne I
  obtain ⟨j,l,hj⟩ := exists_pair_ne J
  exact ⟨_,.ket _ (atom_rank (i,j) (k,l)),by simpa [hi,hj] using atom_moments i k j l⟩

theorem vertex11 : ∃ X : Op (I × J), Bound 1 X ∧ Moments X 1 1 1 1 := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  exact ⟨_,.ket _ (atom_rank (i,j) (i,j)),by simpa using atom_moments i i j j⟩

theorem vertex01 : ∃ X : Op (I × J), Bound 1 X ∧ Moments X 1 0 1 0 := by
  obtain ⟨i,k,hi⟩ := exists_pair_ne I
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  exact ⟨_,.ket _ (atom_rank (i,j) (k,j)),by simpa [hi] using atom_moments i k j j⟩

theorem vertexPair : ∃ X : Op (I × J), Bound 2 X ∧ Moments X 1 0 0 1 := by
  obtain ⟨i,k,hi⟩ := exists_pair_ne I
  obtain ⟨j,l,hj⟩ := exists_pair_ne J
  exact ⟨_,.scale (show (0:ℝ) ≤ 2⁻¹ by norm_num) (.ket _ (pair_rank (i,j) (k,l))),
    ((pair_moments hi hj).scale 2⁻¹).congr (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Schmidt
