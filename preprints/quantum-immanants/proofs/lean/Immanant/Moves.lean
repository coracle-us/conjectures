import Immanant.StatementX

/-! Adjacent row moves on words and the column operators. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Immanant
open Finset Equiv
variable {K : Type} [Field K] {v : K} {n r : ℕ}

abbrev U := Row 5
abbrev I := Fin 4
abbrev V (K : Type) := U → K

def rise (a : U) (i : I) : Prop := a i.castSucc < a i.succ
def drop (a : U) (i : I) : Prop := a i.succ < a i.castSucc
def flat (a : U) (i : I) : Prop := a i.castSucc = a i.succ

def rate (v : K) (a b : Ix) := if a=b then v-1 else if a<b then 0 else v-v⁻¹

def op (v : K) (i : I) (f : V K) : V K := fun c =>
  f (flipAt c i) + rate v (c i.castSucc) (c i.succ) * f c

@[simp] lemma rate_eq (v : K) (a : Ix) : rate v a a = v-1 := ite_eq_left rfl
lemma rate_lt (v : K) {a b : Ix} (h : a < b) : rate v a b = 0 := by
  simp [rate,h,h.ne]
lemma rate_gt (v : K) {a b : Ix} (h : b < a) : rate v a b = v-v⁻¹ := by
  simp [rate,h.ne',h.not_gt]

@[simp] lemma flip_left (a : U) (i : I) : flipAt a i i.castSucc = a i.succ := by
  simp [flipAt]
@[simp] lemma flip_right (a : U) (i : I) : flipAt a i i.succ = a i.castSucc := by
  simp [flipAt]
@[simp] lemma flip_twice (a : U) (i : I) : flipAt (flipAt a i) i = a := by
  funext k
  simp [flipAt]

lemma flip_same {a : U} {i : I} (h : flat a i) : flipAt a i = a := by
  funext k
  by_cases e : k=i.castSucc
  · rw [e,flip_left]; exact h.symm
  by_cases e' : k=i.succ
  · rw [e',flip_right]; exact h
  simp [flipAt,swap_apply_of_ne_of_ne e e']

lemma flip_ne (a : U) (i : I) (k : Ix) (h : k≠i.castSucc) (g : k≠i.succ) :
    flipAt a i k = a k := by simp [flipAt,swap_apply_of_ne_of_ne h g]

lemma flip_comm (a : U) (i j : I) (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    flipAt (flipAt a i) j = flipAt (flipAt a j) i := by
  funext k
  apply congrArg a
  exact (by decide : ∀ i j : I, i.val + 1 < j.val ∨ j.val + 1 < i.val → ∀ k : Ix,
    Equiv.swap i.castSucc i.succ (Equiv.swap j.castSucc j.succ k) =
    Equiv.swap j.castSucc j.succ (Equiv.swap i.castSucc i.succ k)) i j h k

lemma flip_braid (a : U) (i j : I) (h : i.val+1=j.val) :
    flipAt (flipAt (flipAt a i) j) i = flipAt (flipAt (flipAt a j) i) j := by
  funext k
  apply congrArg a
  exact (by decide : ∀ i j : I, i.val+1=j.val → ∀ k : Ix,
    Equiv.swap i.castSucc i.succ (Equiv.swap j.castSucc j.succ (Equiv.swap i.castSucc i.succ k)) =
    Equiv.swap j.castSucc j.succ (Equiv.swap i.castSucc i.succ (Equiv.swap j.castSucc j.succ k))) i j h k

lemma op_square (hv : v ≠ 0) (i : I) (f : V K) :
    op v i (op v i f) = f + (v-v⁻¹) • op v i f := by
  funext c
  simp only [op,flip_left,flip_right,flip_twice,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rcases lt_trichotomy (c i.castSucc) (c i.succ) with h|h|h
  · rw [rate_lt v h,rate_gt v h]; ring
  · rw [flip_same h,h,rate_eq];field_simp;ring
  · rw [rate_lt v h,rate_gt v h]; ring

lemma op_comm (v : K) (i j : I) (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) (f : V K) :
    op v i (op v j f) = op v j (op v i f) := by
  obtain ⟨e1,e2,e3,e4⟩ := (by decide : ∀ i j : I, i.val+1 < j.val ∨ j.val+1 < i.val →
    i.castSucc ≠ j.castSucc ∧ i.castSucc ≠ j.succ ∧ i.succ ≠ j.castSucc ∧
    i.succ ≠ j.succ) i j h
  funext c
  simp only [op,flip_ne c i j.castSucc e1.symm e3.symm,flip_ne c i j.succ e2.symm e4.symm,
    flip_ne c j i.castSucc e1 e2,flip_ne c j i.succ e3 e4,flip_comm c i j h]
  ring

end Immanant
