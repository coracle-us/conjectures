import Ladder.Mass
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset Equiv Matrix Flags Socle
variable {r m n t i j k p d h q b a z e : ℕ}
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {A B : Grid m} {w : R} {Y : Matrix (Fin m) (Fin m) R}
open scoped Nat
variable {F : R →ₗ[K] K} {S T : Rates m}
variable [Fact p.Prime]
variable [CharP R p] [CharP K p] [PerfectRing K p]

omit [CharP R p] [CharP K p] [PerfectRing K p] in
lemma Mass.any_pow (h : Mass K p n 0 Y w) (d : ℕ) : Mass K p (n*d) 0 Y (w^d) := by
  induction d with
  | zero => rw [pow_zero,mul_zero]; exact Mass.one K p Y
  | succ d ih => rw [pow_succ,mul_add,mul_one]; exact ih.mul h

lemma Mass.pow (h : Mass K p n 0 Y w) (d : ℕ) :
    Mass K p (n*d) (n*padicValNat p (d)!) Y (w^d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hz : d=0
    · subst d
      simpa using h.any_pow 0
    have hp := (Fact.out : p.Prime).one_lt
    have hl := (ih (d/p) (Nat.div_lt_self (by omega) hp)).frob.mul (h.any_pow (d%p))
    rw [←pow_mul,Nat.mul_comm (d/p),←pow_add,Nat.div_add_mod,add_zero,←mul_add n, mul_left_comm p n,←mul_add n,Nat.div_add_mod] at hl
    have hv : padicValNat p (d)! = padicValNat p (d/p)! + d/p := by
      conv => lhs; rw [←Nat.div_add_mod d p]
      rw [padicValNat_factorial_mul_add _ (Nat.mod_lt _ (by omega)),padicValNat_factorial_mul]
    rwa [hv]

omit [Fact p.Prime] [CharP R p] [CharP K p] [PerfectRing K p] in
lemma mass_point (K : Type) [Field K] [Algebra K R] (p : ℕ) (Y : Mat m R)
    (i j : Fin m) : Mass K p 1 0 Y (Y i j) := by
  have h := (Mass.value K p Y (point i j 1)).mono (Nat.zero_le _)
  rwa [area_point,value_point,pow_one] at h

omit [Fact p.Prime] [CharP R p] [CharP K p] [PerfectRing K p] in
lemma mass_entry (p : ℕ) (Y : Mat m R) (U V : Mat m K) (i j : Fin m) :
    Mass K p 1 0 Y (act U Y V i j) := by
  rw [act,Matrix.mul_apply]
  apply Mass.sum
  intro l
  rw [mul_comm]
  apply Mass.shift (V l j)
  rw [Matrix.mul_apply]
  apply Mass.sum
  intro a
  exact Mass.shift (U i a) (mass_point K p Y a l)

theorem mass_act (Y : Mat m R) (U V : Mat m K) (A : Grid m) :
    Mass K p (area A) (fee p A) Y (value (act U Y V) A) := by
  refine Mass.prod univ fun i => ?_
  apply Mass.prod univ
  intro j
  simpa only [one_mul] using (mass_entry p Y U V i j).pow (A i j)

omit [CharP R p] [CharP K p] [PerfectRing K p] in
lemma mass_head (Y : Mat m R) (U V : Mat m K) (i : Fin m) :
    Mass K p (i.val+1) 0 Y (head (act U Y V) i) := by
  rw [head,det_apply']
  apply Mass.sum
  intro σ
  rw [←show algebraMap K R ((Perm.sign σ : ℤ) : K) = ((Perm.sign σ : ℤ) : R) by simp]
  apply Mass.shift
  let f (j : Fin (i.val+1)) := (act U Y V) (Fin.castLE i.isLt (σ j)) (Fin.castLE i.isLt j)
  have he := Mass.prod univ (D:=fun _ => 1) (A:=fun _ => 0) (Z:=f) fun _ =>
    mass_entry p Y U V _ _
  simpa [f] using he

def paid (p : ℕ) (T : Rates m) := ∑ k, (k.val+1) * padicValNat p (T k)!

theorem mass_flag (Y : Mat m R) (U V : Mat m K) (T : Rates m) :
    Mass K p (size T) (paid p T) Y (flag (act U Y V) T) := by
  refine Mass.prod univ ?_
  exact fun k => (mass_head (p:=p) Y U V k).pow (T k)

end Ladder
