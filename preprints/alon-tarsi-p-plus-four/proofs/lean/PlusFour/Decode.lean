import PlusFour.Cover
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Decoding the compiled expression

Unique factorization separates the fifteen exponents. A second,
bounded decoder is used only for computation, with a checked reverse
encoding for every term. No a priori exponent bound is assumed.
-/
set_option autoImplicit false
namespace PlusFour

abbrev Mon := ℕ × Expo
abbrev Shift := Mon × ℤ

def readExps (v : ℕ → ℕ) : Mon :=
  (v 2, (v 3,(v 5,v 7),(v 11,v 13),(v 17,v 19)),
        (v 23,(v 29,v 31),(v 37,v 41),(v 43,v 47)))

set_option maxHeartbeats 3000000 in
lemma recover (d : ℕ) (e : Expo) : readExps (encodeMon d e).factorization = (d,e) := by
  have hf : (encodeMon d e).factorization =
    Finsupp.single 2 d +
    Finsupp.single 3 e.1.1 +
    Finsupp.single 5 e.1.2.1.1 +
    Finsupp.single 7 e.1.2.1.2 +
    Finsupp.single 11 e.1.2.2.1.1 +
    Finsupp.single 13 e.1.2.2.1.2 +
    Finsupp.single 17 e.1.2.2.2.1 +
    Finsupp.single 19 e.1.2.2.2.2 +
    Finsupp.single 23 e.2.1 +
    Finsupp.single 29 e.2.2.1.1 +
    Finsupp.single 31 e.2.2.1.2 +
    Finsupp.single 37 e.2.2.2.1.1 +
    Finsupp.single 41 e.2.2.2.1.2 +
    Finsupp.single 43 e.2.2.2.2.1 +
    Finsupp.single 47 e.2.2.2.2.2 := by
    unfold encodeMon
    simp (disch := positivity) only [Nat.factorization_mul,
      Nat.Prime.factorization_pow (by decide : Nat.Prime 2),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 3),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 5),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 7),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 11),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 13),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 17),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 19),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 23),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 29),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 31),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 37),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 41),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 43),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 47)]
    ac_rfl
  rw [hf]
  norm_num [readExps,Finsupp.single_apply]

def shortV (k p : ℕ) : ℕ :=
  if k%p ≠ 0 then 0 else
  if k/p%p ≠ 0 then 1 else
  if k/(p*p)%p ≠ 0 then 2 else
  if k/(p*p*p)%p ≠ 0 then 3 else
  if k/p^4%p ≠ 0 then 4 else
  if k/p^5%p ≠ 0 then 5 else
  if k/p^6%p ≠ 0 then 6 else 7

def shortRead (z : Term) : Shift := (readExps (shortV z.1),z.2)

def reencode (b : Shift) : Term := (encodeMon b.1.1 b.1.2, b.2)

def effect (n : ℕ) (m : Mon) : ℤ :=
  (n.descFactorial m.1 : ℤ) * freeRun (n - m.1) m.2

theorem extract {P : Sparse} (hp : Compiles ([],[]) P)
    {grid : List Shift} (hgrid : grid.map reencode = P) (n : ℕ) :
    run rows n vacuum = (grid.map (fun s => s.2 * effect n s.1)).sum := by
  let f := fun k : ℕ => effect n (readExps k.factorization)
  have h := hp n 0 f 1 (by
    intro d v
    simp [f,recover,effect])
  rw [one_mul,← hgrid] at h
  change run rows n (prefixW ([],[]) 0) = _
  rw [← h,Sparse.val,List.map_map]
  simp only [Function.comp_def,reencode,f,recover,Int.cast_id]

end PlusFour
