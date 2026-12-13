import Ladder.Weight
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset Equiv Matrix Flags Socle
variable {r m n t i j k p d h q b a z e : ℕ}
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {A B : Grid m} {w : R} {Y : Matrix (Fin m) (Fin m) R}
open MvPolynomial
variable {F : R →ₗ[K] K}

def vars (m : ℕ) (R : Type) [CommRing R] : Mat m (RingX m R) :=
  of fun i j => X (i,j)

def affine (U V : Mat m R) := U.map C + vars m R * V.map C

def chooseRow (U V : Mat m R) (i : Fin m) (x : Option (Fin m)) (j : Fin m) : R :=
  match x with
  | none => U i j
  | some l => V l j

def segment (U V : Mat m R) (k : Fin m) (g : Pick k) :
    Mat (k.val+1) R := of fun i j =>
  chooseRow U V (Fin.castLE k.isLt i) (g i) (Fin.castLE k.isLt j)

lemma affine_entry (U V : Mat m R) (i j : Fin m) :
    affine U V i j =
      ∑ x : Option (Fin m), monomial (address i x) 1 * C (chooseRow U V i x j) := by
  rw [Fintype.sum_option]
  simp only [affine,Matrix.add_apply,Matrix.map_apply,Matrix.mul_apply,vars,of_apply,
    chooseRow,address,monomial_zero',map_one,one_mul,X]

lemma det_pick {n : ℕ} {I : Type} [Fintype I] (g : Fin n → I → Fin n → R) :
    (of (fun i j => ∑ x, g i x j)).det =
      ∑ r : Fin n → I, (of fun i j => g i (r i) j).det := by
  have he := Matrix.detRowAlternating.toMultilinearMap.map_sum g
  have hs : (fun i j => ∑ x, g i x j) = fun i => ∑ x, g i x := by
    funext i j
    rw [Finset.sum_apply]
  rw [hs]
  exact he

lemma head_affine (U V : Mat m R) (k : Fin m) :
    head (affine U V) k =
      ∑ g : Pick k, monomial (mark k g) (segment U V k g).det := by
  let q := Fin.castLE k.isLt
  let g (i : Fin (k.val+1)) (x : Option (Fin m)) (j : Fin (k.val+1)) :=
    (monomial (address (q i) x) 1 : RingX m R) * C (chooseRow U V (q i) x (q j))
  have he : (affine U V).submatrix q q = of (fun i j => ∑ x, g i x j) := by
    apply Matrix.ext
    intro i j
    exact affine_entry U V (q i) (q j)
  rw [head,he,det_pick]
  apply sum_congr rfl
  intro r _
  change (of (fun i j => monomial (address (q i) (r i)) 1 *
    ((segment U V k r).map (C : R →+* RingX m R)) i j)).det = _
  rw [Matrix.det_mul_column,mark,monomial_sum_index,mul_comm]
  exact congrArg (fun x : RingX m R => x * ∏ i, monomial (address (q i) (r i)) 1)
    (RingHom.map_det C (segment U V k r)).symm

lemma segment_inj (U V : Mat m R) (k : Fin m) (g : Pick k)
    (hn : (segment U V k g).det ≠ 0) :
    Function.Injective (fun i => label (Fin.castLE k.isLt i) (g i)) := by
  intro i j hij
  by_contra! hne
  apply hn
  apply Matrix.det_zero_of_row_eq hne
  funext l
  simp only [segment,of_apply]
  cases hi : g i <;> cases hj : g j <;> simp only [hi,hj,label,Fin.val_castLE] at hij
  all_goals first | omega | simp only [chooseRow]; congr 2; omega

lemma segment_back (U V : Mat m R) (k : Fin m) :
    (segment U V k (deflect k)).det =
      ((Perm.sign (Fin.revPerm (n:=k.val+1)) : ℤ) : R) * head V k :=
  Matrix.det_permute Fin.revPerm (V.submatrix (Fin.castLE k.isLt) (Fin.castLE k.isLt))

lemma mark_back (k : Fin m) : mark k (deflect k) = tab (back k) := by
  have he (a b : Fin m) : tab (point a b 1) = Finsupp.single (a,b) 1 := by
    ext ⟨i,j⟩
    simp [point,oneRow,Finsupp.single_apply,ite_and]
  rw [back,route,tab_sum]
  unfold mark
  rw [←Equiv.sum_comp (Fin.revPerm (n:=k.val+1))]
  apply sum_congr rfl
  intro i _
  simp [deflect,address,he]
end Ladder
