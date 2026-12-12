import Schaper.Roots
/-! # Flag products as triangular relative invariants -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
noncomputable section
namespace Schaper

variable {n k : ℕ}

lemma at_cut (A : Square n) (v u : Fin k → Fin n) :
    atM A (cut v u) = (A.submatrix v u).det := by
  rw [cut,RingHom.map_det]
  congr 1
  ext i j
  change eval _ (X _) = _
  rw [eval_X]; rfl

lemma at_head (A : Square n) (h : k ≤ n) :
    atM A (headD n k) = (A.submatrix (Fin.castLE h) (Fin.castLE h)).det := by
  rw [headD,dite_eq_left h,at_cut]

lemma partial_sum (h : k ≤ n) (F : Fin n → ℤ) (hf : ∀ i, k ≤ i.val → F i = 0) :
    ∑ i, F i = ∑ i : Fin k, F (Fin.castLE h i) := by
  rw [←sum_image (f := F) (s := univ) (Fin.castLE_injective h).injOn]
  refine (sum_subset (subset_univ _) ?_).symm
  intro i _ hi; apply hf
  by_contra! hlt
  exact hi (mem_image.mpr ⟨⟨i,hlt⟩,mem_univ _,rfl⟩)

lemma tri_left (L A : Square n) (h : k ≤ n) (hl : Lower L) :
    (L * A).submatrix (Fin.castLE h) (Fin.castLE h) =
    L.submatrix (Fin.castLE h) (Fin.castLE h) * A.submatrix (Fin.castLE h) (Fin.castLE h) := by
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.mul_apply]
  apply partial_sum h
  intro t ht; rw [hl (Fin.castLE h i) t (by change i.val < t.val; omega), zero_mul]
lemma tri_right (A U : Square n) (h : k ≤ n) (hu : Upper U) :
    (A * U).submatrix (Fin.castLE h) (Fin.castLE h) =
    A.submatrix (Fin.castLE h) (Fin.castLE h) * U.submatrix (Fin.castLE h) (Fin.castLE h) := by
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.mul_apply]
  apply partial_sum h
  intro t ht; rw [hu t (Fin.castLE h j) (by change j.val < t.val; omega), mul_zero]

structure Semi (P : ZPoly n) (w : Fin n → ℤ) : Prop where
  lie : ∀ i j, i ≤ j → root i j P = (if i=j then C (w i) else 0) * P
  unit : atM 1 P = 1
  symm : ∀ A : Square n, atM A.transpose P = atM A P
  tri : ∀ L U A : Square n, Lower L → Upper U →
    atM (L*A*U) P = atM (L*U) P * atM A P

def wt (n k : ℕ) (i : Fin n) : ℤ := if i.val < k then 1 else 0

lemma semi_head (h : k ≤ n) : Semi (headD n k) (wt n k) where
  lie := fun i j h' => root_headD h i j h'
  unit := by rw [at_head _ h,Matrix.submatrix_one _ (Fin.castLE_injective h),Matrix.det_one]
  symm := by
    intro A; rw [at_head _ h,at_head _ h]
    exact Matrix.det_transpose _
  tri := by
    intro L U A hl hu
    rw [at_head _ h,at_head _ h,at_head _ h,tri_right _ _ h hu,
      tri_left _ _ h hl,tri_left _ _ h hl,Matrix.det_mul,Matrix.det_mul,Matrix.det_mul]
    ring

variable {P Q : ZPoly n} {w z : Fin n → ℤ}
lemma Semi.mul (hp : Semi P w) (hq : Semi Q z) : Semi (P*Q) (w+z) where
  lie := by
    intro i j e
    rw [root_mul,hp.lie i j e,hq.lie i j e,Pi.add_apply,map_add]
    split <;> ring
  unit := by rw [map_mul,hp.unit,hq.unit,one_mul]
  symm := fun A => by rw [map_mul,hp.symm,hq.symm,map_mul]
  tri := fun L U A hl hu => by
    rw [map_mul,map_mul,map_mul,hp.tri L U A hl hu,hq.tri L U A hl hu]
    ring

lemma semi_one (n : ℕ) : Semi (1 : ZPoly n) 0 where
  lie := by intro i j _; simp [root]
  unit := map_one _
  symm := fun _ => by simp
  tri := by intros; simp

lemma Semi.pow (hp : Semi P w) (a : ℕ) : Semi (P^a) (a • w) := by
  induction a with
  | zero => rw [zero_smul,pow_zero]; exact semi_one n
  | succ t ih => rw [succ_nsmul, pow_succ]; exact ih.mul hp

lemma Semi.shift (hp : Semi P w) (L U : Square n) (hl : Lower L) (hu : Upper U) :
    action L U (translate (L*U) P) = C (atM (L*U) P) * translate 1 P := by
  apply check_all
  intro A
  rw [act_ev,translated,map_mul,translated,show ∀ a, atM A (C a) = a from fun _ => eval_C _,
    ←hp.tri L U (A+1) hl hu,mul_add,mul_one,add_mul]

lemma transfer (hp : Semi P w) (L U : Square n) (hl : Lower L) (hu : Upper U) (F : ZPoly n) :
    atM (L*U) (op (action L.transpose U.transpose F) P) =
      atM (L*U) P * atM 1 (op F P) := by
  unfold atM
  rw [ev_op,ev_op,action_fis]
  change fis F (action L U (translate (L*U) P)) = _
  rw [hp.shift L U hl hu, fis_C_mul_right]; rfl
end Schaper
end
