import Multiplier.Operations

/-! A finite real frame of signed cyclic shifts in every positive dimension. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Multiplier
open Matrix Finset

abbrev Signs (a : ℕ) := Fin a → Bool
abbrev Outcome (a : ℕ) := Fin a × Signs a

variable {a b : ℕ}

def flipSign (u : Fin a) : Equiv.Perm (Signs a) where
  toFun e i := if i = u then !(e i) else e i
  invFun e i := if i = u then !(e i) else e i
  left_inv e := by funext i; by_cases hi : i = u <;> simp [hi]
  right_inv e := by funext i; by_cases hi : i = u <;> simp [hi]

def signAt (e : Signs a) (i : Fin a) : ℂ := if e i then -1 else 1

theorem signs_square (e : Signs a) (i : Fin a) : signAt e i * signAt e i = 1 := by
  simp [signAt]; split <;> simp

theorem signs_orthogonal (i j : Fin a) :
    ∑ e : Signs a, signAt e i * signAt e j =
      if i = j then (Fintype.card (Signs a) : ℂ) else 0 := by
  by_cases h : i = j
  · subst j
    simp [signs_square]
  · rw [if_neg h]
    let f := fun e : Signs a => signAt e i * signAt e j
    have he : ∑ e, f e = -∑ e, f e := by
      conv_lhs => rw [←Equiv.sum_comp (flipSign i) f]
      rw [←Finset.sum_neg_distrib]
      refine sum_congr rfl fun e _ => ?_
      have hi : signAt (flipSign i e) i = -signAt e i := by
        simp [signAt,flipSign]
        cases e i <;> simp
      have hj : signAt (flipSign i e) j = signAt e j := by simp [signAt,flipSign,Ne.symm h]
      dsimp [f]
      rw [hi,hj,neg_mul]
    change ∑ e, f e = 0
    linear_combination (1/2:ℂ) * he

def shift (t : Outcome a) (i u : Fin a) : ℂ :=
  if i = t.1 + u then signAt t.2 u else 0

@[simp] theorem star_shift (t : Outcome a) (i u : Fin a) : star (shift t i u) = shift t i u := by
  by_cases h : i = t.1 + u <;> by_cases h' : t.2 u = true <;> simp [shift,signAt,h,h']

theorem shift_orthogonal [NeZero a] (t : Outcome a) (u v : Fin a) :
    ∑ i, shift t i u * shift t i v = if u = v then 1 else 0 := by
  by_cases h : u = v
  · subst v
    simp [shift,signs_square]
  · simp [shift,h,Ne.symm h]

theorem shift_frame [NeZero a] (i u j v : Fin a) :
    ∑ t : Outcome a, shift t i u * shift t j v =
      if i = j ∧ u = v then (Fintype.card (Signs a) : ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  have he (k : Fin a) : ∑ e : Signs a, shift (k,e) i u * shift (k,e) j v =
      if k + u = i then if k + v = j then
        if u = v then (Fintype.card (Signs a) : ℂ) else 0 else 0 else 0 := by
    simp only [shift,eq_comm (a:=i) (b:=k + u),eq_comm (a:=j) (b:=k + v)]
    by_cases hi : k + u = i <;> by_cases hj : k + v = j <;>
      simp [hi,hj,signs_orthogonal]
  simp_rw [he,←eq_sub_iff_add_eq]
  by_cases h : u = v
  · subst v; simp
  · simp [h]

end Multiplier
