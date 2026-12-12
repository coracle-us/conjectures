/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.Partial
import Rect.Rows

/-!
# Differentiation of the rank-one substitution

The divided coefficient of a monomial is its pairing against the polynomial.
The substitution is the one in AlonTarsiConstants.Transport.
-/

open Finset MvPolynomial Equiv AlonTarsiConstants
noncomputable section
namespace Rect

variable {m n : ℕ}

abbrev ZPoly (m : ℕ) := MvPolynomial (Cell m) ℤ
def pair (d : Table m) (P : ZPoly m) : ℤ := (mfact d : ℤ) * P.coeff d

lemma as_fis (d : Table m) (P : ZPoly m) : pair d P = fis (monomial d 1) P := by
  rw [pair, fis_monomial, mul_one]

lemma pair_diff (d : Table m) (P : ZPoly m) (w : Cell m) :
    pair (d + Finsupp.single w 1) P = pair d (pderiv w P) := by
  rw [as_fis,as_fis,←fis_X_mul, mul_comm (X _), X, monomial_mul_monomial, one_mul]

lemma pair_var (d : Table m) (P : ZPoly m) (w : Cell m) :
    pair d (X w * P) = d w * pair (d - Finsupp.single w 1) P := by
  rw [as_fis,fis_comm,fis_X_mul,pderiv_monomial, fis_comm, fis_monomial, pair]
  ring

def inside (B : Table m) : Table (m+1) :=
  Finsupp.equivFunOnFinite.symm (fun w => Fin.cases 0 (fun i =>
    Fin.cases 0 (fun j => B (i,j)) w.2) w.1)

def arm (f : Fin n → Cell m) : Table m :=
  ∑ i, Finsupp.single (f i) 1

def vert (v : Fin n → Fin m) : Table (m+1) := arm (fun i => ((v i).succ,0))
def horiz (u : Fin n → Fin m) : Table (m+1) := arm (fun i => (0,(u i).succ))
def links (v u : Fin n → Fin m) (τ : Perm (Fin n)) : Table m :=
  arm (fun i => (v i,u (τ i)))

lemma inside_diff (w : Cell m) (P : ZPoly m) :
    pderiv (w.1.succ,w.2.succ) (sigma m P) = sigma m (pderiv w P) := by
  induction P using MvPolynomial.induction_on with
  | C x => simp [sigma]
  | add p q ih ih' => rw [map_add,map_add, map_add, map_add, ih,ih']
  | mul_X p u ih =>
    rw [map_mul,pderiv_mul,ih,pderiv_mul,map_add,map_mul,map_mul]
    congr 2
    rcases w with ⟨i,j⟩
    rcases u with ⟨a,b⟩
    simp [sigma,sigmaVal,pderiv_X,Pi.single_apply,apply_ite]

lemma vert_diff (i : Fin m) (P : ZPoly m) :
    pderiv (i.succ,0) (sigma m P) =
      ∑ j : Fin m, X (0,j.succ) * sigma m (pderiv (i,j) P) := by
  induction P using MvPolynomial.induction_on with
  | C x => simp [sigma]
  | add p q ih ih' =>
    simp only [map_add, ih, ih',mul_add,sum_add_distrib]
  | mul_X p u ih =>
    rcases u with ⟨a,b⟩
    rw [map_mul,pderiv_mul,ih,sum_mul]
    simp only [pderiv_mul,map_add,map_mul,mul_add,sum_add_distrib,mul_assoc]
    congr 1
    have hd : pderiv (i.succ,0) (sigma m (X (a,b))) =
        if a = i then X (0,b.succ) else 0 := by
      simp [sigma,sigmaVal,pderiv_X,Pi.single_apply]
    rw [hd]
    by_cases he : a = i
    · subst a
      simp [pderiv_X,Pi.single_apply,apply_ite,mul_comm]
    · simp [pderiv_X,he]

lemma inside_pair (B : Table m) (P : ZPoly m) :
    pair (inside B) (sigma m P) = pair B P := by
  induction B using Finsupp.induction₂ generalizing P with
  | zero =>
    have hz : inside (0 : Table m) = 0 := by
      ext ⟨i,j⟩
      cases i using Fin.cases <;> cases j using Fin.cases <;> rfl
    simp only [pair,hz,mfact,Finsupp.coe_zero,Pi.zero_apply,Nat.factorial_zero,
      prod_const_one,Nat.cast_one,one_mul,←constantCoeff_eq]
    induction P using MvPolynomial.induction_on with
    | C x => simp [sigma]
    | add p q ih ih' => rw [map_add,map_add,ih,ih',map_add]
    | mul_X p u ih => simp [sigma,sigmaVal]
  | add_single w b f _ _ ih =>
    clear * - w b f ih P
    induction b generalizing P with
    | zero => simpa using ih P
    | succ b hb =>
      have he : inside (f + Finsupp.single w (b+1)) =
          inside (f + Finsupp.single w b) + Finsupp.single (w.1.succ,w.2.succ) 1 := by
        ext ⟨i,j⟩
        rcases w with ⟨a,c⟩
        cases i using Fin.cases <;> cases j using Fin.cases <;>
          simp [inside,Finsupp.single_apply]
        split <;> omega
      rw [he,pair_diff,inside_diff,hb,Finsupp.single_add,←add_assoc,pair_diff]

end Rect
end
