import Insertion.BaseChange
/-! Lifting the pth power of each operator before multiplying them together. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Insertion
open MvPolynomial Finset Equiv Matrix
open scoped Nat
variable {R S : Type} [CommRing R] [CommRing S] {m n k p : ℕ}
open Ladder (Mat RingX Cell vars)
open scoped Polynomial

def Detect (p : ℕ) (a : R →+* S) := ∀ x, a x = 0 → (p:R) ∣ x

lemma detect_map (σ : Type) {a : R →+* S} (ha : Detect p a) :
    Detect p (MvPolynomial.map (σ:=σ) a) := by
  intro f hf
  rw [← map_natCast (C : R →+* MvPolynomial σ R),C_dvd_iff_dvd_coeff]
  intro i
  apply ha
  rw [← coeff_map,hf]
  rfl

lemma detect_poly (p : ℕ) : Detect p (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) := by
  intro f hf
  rw [← Polynomial.C_eq_natCast,Polynomial.C_dvd_iff_dvd_coeff]
  intro i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change f.map (Int.castRingHom (ZMod p))=0 at hf
  simpa only [Polynomial.coeff_map,Polynomial.coeff_zero,Int.coe_castRingHom] using
    (congrArg (fun g => Polynomial.coeff g i) hf)

def Sends (p : ℕ) (T : R) (k : ℕ) (P : RingX m R) :=
  ∀ f, (p:RingX m R)^k ∣ applyOp T P f

lemma Sends.cell [IsDomain S] [Fact p.Prime] [CharP S p]
    {a : R →+* S} (ha : Detect p a) {T : R} {r : ℕ} (ht : a T = -(r:S)) (v : Cell m) :
    Sends p T 1 (X v ^ p) := by
  intro f
  rw [pow_one]
  apply detect_map _ ha
  rw [map_op,ht,map_pow,map_X,map_pow,op_X]
  exact frobenius .. 

lemma op_factor (T : R) (P f : RingX m R) (b : R) :
    applyOp T P (C b * f) = C b * applyOp T P f := by
  rw [← smul_eq_C_mul,map_smul,smul_eq_C_mul]

variable {T : R} {P Q : RingX m R}

lemma Sends.one (p : ℕ) (T : R) : Sends p T 0 (1:RingX m R) := by
  intro f
  simp

lemma Sends.mul (hp : Sends p T n P) (hq : Sends p T k Q) : Sends p T (n+k) (P*Q) := by
  intro f
  rw [map_mul (applyOp T),Module.End.mul_apply,pow_add,mul_comm]
  obtain ⟨s,hs⟩ := hq f
  rw [hs,← map_natCast (C : R →+* RingX m R),← map_pow,op_factor,map_pow,map_natCast]
  exact mul_dvd_mul (dvd_refl _) (hp s)

lemma Sends.pow (hp : Sends p T 1 P) (n : ℕ) : Sends p T n (P^n) := by
  induction n with
  | zero => rw [pow_zero];exact Sends.one _ _
  | succ n ih => rw [pow_succ];exact ih.mul hp

lemma Sends.prod {A : Type} (s : Finset A) (g : A → RingX m R) (b : A → ℕ)
    (h : ∀ i, Sends p T (b i) (g i)) : Sends p T (∑ i ∈ s, b i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty];exact Sends.one _ _
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi];exact (h i).mul ih

theorem packets [IsDomain S] [Fact p.Prime] [CharP S p]
    {a : R →+* S} (ha : Detect p a) {r : ℕ} (ht : a T = -(r:S)) (A : Flags.Grid m) :
    Sends p T (Socle.area A) (Socle.value (Ladder.vars m R) A ^ p) := by
  simp only [Socle.area,Socle.value,Ladder.vars,Matrix.of_apply,← Finset.prod_pow]
  apply Sends.prod
  intro i
  apply Sends.prod
  intro j
  rw [← pow_mul,mul_comm,pow_mul]
  exact (Sends.cell ha ht _).pow _

end Insertion
