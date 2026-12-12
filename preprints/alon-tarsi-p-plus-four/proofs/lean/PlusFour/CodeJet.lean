import PlusFour.Sparse
import PlusFour.Jet
import Mathlib.Data.Nat.Factorization.Defs

/-!
# Sparse expressions with five variables

Keys 2,3,5,7,11 denote T,S,R,lin,den respectively. Multiplication of
keys corresponds to multiplication of monomials, without collisions.
-/
set_option autoImplicit false
namespace PlusFour

def tag (t s r h d : ℕ) : ℕ := 2^t*3^s*5^r*7^h*11^d

noncomputable def mono (k : ℕ) : Jet :=
  if k = 0 then 0 else
  T^(k.factorization 2) * S^(k.factorization 3) * R^(k.factorization 5) *
  lin^(k.factorization 7) * den^(k.factorization 11)

lemma mono_mul (k l : ℕ) : mono (k*l) = mono k * mono l := by
  by_cases hk : k = 0
  · simp [mono,hk]
  by_cases hl : l = 0
  · simp [mono,hl]
  simp only [mono,ite_eq_right hk,ite_eq_right hl,ite_eq_right (mul_ne_zero hk hl),
    Nat.factorization_mul hk hl,Finsupp.add_apply,pow_add]
  ring

@[simp] lemma mono_one : mono 1 = 1 := by simp [mono]

theorem mono_tag (t s r h d : ℕ) :
    mono (tag t s r h d) = T^t * S^s * R^r * lin^h * den^d := by
  have hf : (tag t s r h d).factorization =
      Finsupp.single 2 t + Finsupp.single 3 s + Finsupp.single 5 r +
      Finsupp.single 7 h + Finsupp.single 11 d := by
    unfold tag
    simp (disch := positivity) only [Nat.factorization_mul,
      Nat.Prime.factorization_pow (by decide : Nat.Prime 2),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 3),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 5),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 7),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 11)]
  rw [mono,ite_eq_right (show tag t s r h d ≠ 0 by unfold tag; positivity),hf]
  norm_num [Finsupp.single_apply]

@[simp] lemma mono2 : mono 2 = T := by simpa [tag] using mono_tag 1 0 0 0 0
@[simp] lemma mono3 : mono 3 = S := by simpa [tag] using mono_tag 0 1 0 0 0
@[simp] lemma mono5 : mono 5 = R := by simpa [tag] using mono_tag 0 0 1 0 0
@[simp] lemma mono7 : mono 7 = lin := by simpa [tag] using mono_tag 0 0 0 1 0
@[simp] lemma mono11 : mono 11 = den := by simpa [tag] using mono_tag 0 0 0 0 1

@[simp] lemma mono_pow (k d : ℕ) : mono (k^d) = mono k ^ d := by
  induction d <;> simp_all [pow_succ,mono_mul]

noncomputable def poly (p : Sparse) : Jet := Sparse.val mono p

@[simp] lemma poly_nil : poly [] = 0 := rfl
@[simp] lemma poly_cons (t : Term) (p : Sparse) :
    poly (t::p) = (t.2:Jet)*mono t.1 + poly p := Sparse.val_cons _ _ _

@[simp] lemma poly_plus (p q : Sparse) :
    poly (Sparse.plus p q) = poly p + poly q := Sparse.val_plus _ _ _

@[simp] lemma poly_shift (k : ℕ) (c : ℤ) (p : Sparse) :
    poly (Sparse.shift (k,c) p) = (c:Jet)*mono k*poly p := by
  induction p with
  | nil => simp [Sparse.shift]
  | cons x p ih =>
    change poly ((k*x.1,c*x.2)::Sparse.shift (k,c) p) = _
    rw [poly_cons,poly_cons,ih,mono_mul]
    simp only [Int.cast_mul]
    ring

@[simp] lemma poly_mul (p q : Sparse) : poly (Sparse.mul p q) = poly p * poly q := by
  induction p with
  | nil => simp [Sparse.mul,Sparse.total]
  | cons x p ih =>
    change poly (Sparse.plus (Sparse.shift (x.1,x.2) q) (Sparse.mul p q)) = _
    rw [poly_plus,poly_shift,ih,poly_cons,add_mul]

end PlusFour
