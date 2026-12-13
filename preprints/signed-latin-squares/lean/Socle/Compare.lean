import Socle.Choose
set_option autoImplicit false
noncomputable section
namespace Socle
open Finset Equiv Matrix Flags
variable {r m n t i j k p d h : ℕ}
universe u
variable {R : Type u} [CommRing R] {A B : Grid m}
variable {Y : Matrix (Fin m) (Fin m) R} {a b : Fin m} {s : ℕ}

def pair (W : Grid m) (a b : Fin m) (x y : Fin m → ℕ) :=
  W + oneRow a x + oneRow b y

def moment (x : Fin m → ℕ) := ∑ i, i.val * x i

lemma total_pair (W : Grid m) (a b : Fin m) (x y : Fin m → ℕ) :
    area (pair W a b x y) = area W + ∑ i, (x i + y i) := by
  simp only [pair,area_add,area_row,sum_add_distrib,add_assoc]

lemma first_pair (W : Grid m) (hab : a < b) (x y : Fin m → ℕ) :
    first (pair W a b x y) =
    first W + (∑ j, (a.val+j.val) * (x j + y j)) + (b.val-a.val)*(∑ j, y j) := by
  simp only [pair,first,score_add,score_row]
  rw [add_assoc,add_assoc,mul_sum,←sum_add_distrib,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  have he : b.val = a.val + (b.val-a.val) := by omega
  conv => lhs; rhs; rw [he]
  ring

lemma second_pair (W : Grid m) (hab : a < b) (x y : Fin m → ℕ) :
    second (pair W a b x y) =
    second W + (∑ j, (a.val*j.val) * (x j + y j)) + (b.val-a.val)*moment y := by
  simp only [pair,second,score_add,score_row,moment]
  rw [add_assoc,add_assoc,mul_sum,←sum_add_distrib,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  have he : b.val = a.val + (b.val-a.val) := by omega
  conv => lhs; rhs; rw [he]
  ring

lemma value_pair (Y : Matrix (Fin m) (Fin m) R) (W : Grid m) (a b : Fin m)
    (x y : Fin m → ℕ) :
    value Y (pair W a b x y) = value Y W * ∏ j, (Y a j ^ x j * Y b j ^ y j) := by
  rw [pair,value_add,value_add,value_row,value_row,prod_mul_distrib,mul_assoc]

lemma first_lt {W : Grid m} {x y u v : Fin m → ℕ}
    (ha : Extreme.{u} p k h s (pair W a b x y)) (hab : a < b)
    (he : ∀ j, u j + v j = x j + y j) (ht : ∑ j, v j < ∑ j, y j) :
    ¬ Live.{u} p k h s (pair W a b u v) := by
  intro hv
  have hh := ha.min _ hv (by simp only [total_pair,he])
  simp only [first_pair W hab,he] at hh
  have hl := Nat.mul_lt_mul_of_pos_left ht (show 0 < b.val-a.val by omega)
  omega

lemma second_gt {W : Grid m} {x y u v : Fin m → ℕ}
    (ha : Extreme.{u} p k h s (pair W a b x y)) (hab : a < b)
    (he : ∀ j, u j + v j = x j + y j) (ht : ∑ j, v j = ∑ j, y j)
    (hm : moment y < moment v) :
    ¬ Live.{u} p k h s (pair W a b u v) := by
  intro hv
  have hh := ha.max _ hv (by simp only [total_pair,he]) (by simp only [first_pair W hab,he,ht])
  simp only [second_pair W hab,he] at hh
  have hl := Nat.mul_lt_mul_of_pos_left hm (show 0 < b.val-a.val by omega)
  omega

lemma moment_strict {y v : Fin m → ℕ} (c : Fin m)
    (lo : ∀ j, j < c → v j ≤ y j) (hi : ∀ j, c < j → y j ≤ v j)
    (he : ∑ j, v j = ∑ j, y j) (hne : v ≠ y) :
    moment y < moment v := by
  have hw : ∃ j, j ≠ c ∧ v j ≠ y j := by
    by_contra! hn
    apply hne
    funext j
    by_cases h : j = c
    · subst j
      have ht : ∑ i ∈ univ.erase c, v i = ∑ i ∈ univ.erase c, y i :=
        sum_congr rfl fun _ hi => hn _ (mem_erase.mp hi).1
      rw [←sum_erase_add _ v (mem_univ c),←sum_erase_add _ y (mem_univ c),ht] at he
      omega
    exact hn _ h
  have h' : ∑ j, (j.val*y j + c.val*v j) < ∑ j, (j.val*v j + c.val*y j) := by
    apply sum_lt_sum
    · intro j _
      rcases le_total j c with h | h
      · rcases h.eq_or_lt with rfl | h
        · omega
        have := lo j h
        nlinarith [show j.val ≤ c.val by omega]
      · rcases h.eq_or_lt with rfl | h
        · omega
        have := hi j h
        nlinarith [show c.val ≤ j.val by omega]
    obtain ⟨j,hj,hy⟩ := hw
    refine ⟨j,mem_univ _,?_⟩
    rcases lt_or_gt_of_ne hj with h|h
    · have h1 : v j < y j := lt_of_le_of_ne (lo _ h) hy
      nlinarith [show j.val < c.val by omega]
    · have h1 : y j < v j := lt_of_le_of_ne (hi _ h) hy.symm
      nlinarith [show c.val < j.val by omega]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,he] at h'
  exact Nat.add_lt_add_iff_right.mp h'

def rest (A : Grid m) (a b : Fin m) : Grid m := fun i j => if i=a ∨ i=b then 0 else A i j

lemma restore (A : Grid m) (hab : a ≠ b) :
    pair (rest A a b) a b (A a) (A b) = A := by
  funext i j
  by_cases h : i = a
  · subst i
    simp [pair,rest,oneRow,hab.symm]
  by_cases h' : i = b
  · subst i
    simp [pair,rest,oneRow,hab]
  simp [pair,rest,oneRow,h,h',Ne.symm h,Ne.symm h']

end Socle
