import Socle.Shear
import Socle.Positive
set_option autoImplicit false
noncomputable section
namespace Socle
open Finset Equiv Matrix Flags
variable {r m n t i j k p d h : ℕ}
universe u
variable {R : Type u} [CommRing R] {A B : Grid m}
variable {Y : Matrix (Fin m) (Fin m) R} {a b : Fin m} {s : ℕ}

def value (Y : Matrix (Fin m) (Fin m) R) (A : Grid m) : R :=
  ∏ i, ∏ j, Y i j ^ A i j

def score (W A : Grid m) : ℕ := ∑ i, ∑ j, W i j * A i j
def first (A : Grid m) : ℕ := score (fun i j => i.val + j.val) A
def second (A : Grid m) : ℕ := score (fun i j => i.val * j.val) A

lemma value_add (Y : Matrix (Fin m) (Fin m) R) (A B : Grid m) :
    value Y (A+B) = value Y A * value Y B := by
  simp only [value,Pi.add_apply,pow_add,prod_mul_distrib]

lemma area_add (A B : Grid m) : area (A+B) = area A + area B := by
  simp only [area,Pi.add_apply,sum_add_distrib]

lemma score_add (W A B : Grid m) : score W (A+B) = score W A + score W B := by
  simp only [score,Pi.add_apply,mul_add,sum_add_distrib]

lemma first_add (A B : Grid m) : first (A+B) = first A + first B := score_add _ _ _
lemma second_add (A B : Grid m) : second (A+B) = second A + second B := score_add _ _ _

lemma value_tr (Y : Matrix (Fin m) (Fin m) R) (A : Grid m) : value Yᵀ (tr A) = value Y A := by
  simp only [value,transpose_apply,tr_apply]
  rw [prod_comm]

lemma area_tr (A : Grid m) : area (tr A) = area A := by
  simp only [area,tr_apply]
  rw [sum_comm]

lemma first_tr (A : Grid m) : first (tr A) = first A := by
  simp only [first,score,tr_apply]
  rw [sum_comm]
  simp only [add_comm]

lemma second_tr (A : Grid m) : second (tr A) = second A := by
  simp only [second,score,tr_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [mul_comm b.val]

def oneRow (a : Fin m) (x : Fin m → ℕ) : Grid m := fun i j => if a=i then x j else 0
lemma oneRow_at (a : Fin m) (x : Fin m → ℕ) (i j : Fin m) :
    oneRow a x i j = if a=i then x j else 0 := rfl

lemma value_row (Y : Matrix (Fin m) (Fin m) R) (a : Fin m) (x : Fin m → ℕ) :
    value Y (oneRow a x) = ∏ j, Y a j ^ x j := by
  unfold value
  rw [prod_eq_single_of_mem a (mem_univ _)]
  · simp [oneRow]
  intro i _ h
  simp [oneRow,h.symm]

lemma area_row (a : Fin m) (x : Fin m → ℕ) : area (oneRow a x) = ∑ j, x j := by
  unfold area
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · simp [oneRow]
  intro i _ h
  simp [oneRow,h.symm]

lemma score_row (W : Grid m) (a : Fin m) (x : Fin m → ℕ) :
    score W (oneRow a x) = ∑ j, W a j * x j := by
  unfold score
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · simp [oneRow]
  intro i _ h
  simp [oneRow,h.symm]

def point (a b : Fin m) (t : ℕ) : Grid m := oneRow a (fun j => if b=j then t else 0)

lemma value_point (Y : Matrix (Fin m) (Fin m) R) (a b : Fin m) (t : ℕ) :
    value Y (point a b t) = Y a b ^ t := by
  rw [point,value_row,prod_eq_single_of_mem b (mem_univ _)]
  · simp
  intro j _ h
  simp [h.symm]

lemma area_point (a b : Fin m) (t : ℕ) : area (point a b t) = t := by simp [point,area_row]
lemma first_point (a b : Fin m) (t : ℕ) : first (point a b t) = (a.val+b.val)*t := by
  simp [first,point,score_row]
lemma second_point (a b : Fin m) (t : ℕ) : second (point a b t) = (a.val*b.val)*t := by
  simp [second,point,score_row]

lemma area_le {t : ℕ} (h : ∀ i j, A i j ≤ t) : area A ≤ m*m*t := by
  have H := sum_le_sum (s:=univ)
    (fun i _ => sum_le_sum (s:=univ) (fun j _ => h i j))
  simpa [area,mul_assoc] using H

lemma cell_le (A : Grid m) (i j : Fin m) : A i j ≤ area A := by
  refine le_trans (single_le_sum (f:=A i) (s:=univ) (fun _ _ => Nat.zero_le _) (mem_univ j)) ?_
  exact single_le_sum (f:=fun a => ∑ b, A a b) (s:=univ) (fun _ _ => Nat.zero_le _) (mem_univ i)

end Socle
