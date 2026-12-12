import PlusFour.CodeJet

/-!
# Expanding lin and den

A second short certificate computes the final bivariate numerator.
All input tags are checked by re-encoding. This part does not use the
size or shape of the input expression.
-/
set_option autoImplicit false
namespace PlusFour
open Sparse

def raisePoly (p : Sparse) : ℕ → Sparse
  | 0 => [(1,1)]
  | n+1 => Sparse.mul p (raisePoly p n)

def littleH : Sparse := [(1,1),(2,-2)]
def littleD : Sparse := [(1,1),(2,-4),(4,4),(15,1)]

lemma poly_pow (p : Sparse) (n : ℕ) : poly (raisePoly p n) = poly p ^ n := by
  induction n with
  | zero => simp [raisePoly]
  | succ n ih => rw [raisePoly,poly_mul,ih,pow_succ']

lemma littleH_eq : poly littleH = lin := by
  simp [littleH,lin]
  ring

lemma littleD_eq : poly littleD = den := by
  have he : mono 4 = T^2 := by simpa [tag] using mono_tag 2 0 0 0 0
  have hf : mono 15 = S*R := by simpa [tag] using mono_tag 0 1 1 0 0
  simp [littleD,den,lin,he,hf]
  ring

structure Hat where
  t : ℕ
  s : ℕ
  r : ℕ
  h : ℕ
  d : ℕ
  c : ℤ

def Hat.asTerm (x : Hat) : Term := (tag x.t x.s x.r x.h x.d,x.c)
def Hat.expand (x : Hat) : Sparse :=
  shift (tag x.t x.s x.r 0 0, x.c)
    (Sparse.mul (raisePoly littleH x.h) (raisePoly littleD x.d))

lemma hat_ok (x : Hat) :
    poly x.expand = (x.c : Jet) * mono (tag x.t x.s x.r x.h x.d) := by
  simp only [Hat.expand,poly_shift,poly_mul,poly_pow,littleH_eq,littleD_eq,mono_tag]
  ring

def expoSmall (p : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,k => if k%p = 0 then 1 + expoSmall p n (k/p) else 0

def Hat.read (z : Term) : Hat :=
  ⟨expoSmall 2 12 z.1,expoSmall 3 12 z.1,expoSmall 5 12 z.1,
    expoSmall 7 12 z.1,expoSmall 11 12 z.1,z.2⟩

theorem expand_ok (P : List Hat) :
    poly (P.map Hat.asTerm) = poly (total (P.map Hat.expand)) := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [List.map_cons,List.map_cons,total,poly_plus,hat_ok,poly_cons,ih]
    rfl

/-- A coefficient c of T^t (SR)^r. -/
structure Entry where
  t : ℕ
  r : ℕ
  c : ℤ
  deriving Repr, DecidableEq

def Entry.asTerm (x : Entry) : Term := (tag x.t x.r x.r 0 0,x.c)
noncomputable def Entry.jet (x : Entry) : Jet :=
  (x.c : Jet) * (T^x.t * (S^x.r * R^x.r))

theorem entries_ok (L : List Entry) :
    poly (L.map Entry.asTerm) = (L.map Entry.jet).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons,List.map_cons,poly_cons,List.sum_cons,ih]
    simp [Entry.asTerm,Entry.jet,mono_tag,mul_assoc]

end PlusFour
