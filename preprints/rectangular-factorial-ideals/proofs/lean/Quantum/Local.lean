import Quantum.Specialize

/-!
# Realization at the kernel of T ↦ 1 in characteristic p

Use T = −Q so that the distinguished prime is the ordinary p-th cyclotomic
in T for odd p, and the fourth cyclotomic in T at 2.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Quantum
open Finset
variable {m r p e n i j k a b : ℕ}
variable {R S : Type} [CommRing R] [CommRing S]
variable {x y : R} {c : ℕ → R} {z : ℕ → ℕ}
variable {Q : R} {ρ : R →+* ZMod p}

open Polynomial

def residue (p : ℕ) : ℤ[X] →+* ZMod p :=
  eval₂RingHom (Int.castRingHom _) 1

def center (p : ℕ) : Ideal ℤ[X] := RingHom.ker (residue p)

lemma res_X (p : ℕ) : residue p X = 1 := eval₂_X _ _

def order (p : ℕ) := if p = 2 then 4 else p

lemma order_pos (hp : Nat.Prime p) : 0 < order p := by
  have := hp.pos
  unfold order;split <;> omega

lemma root_large (hp : Nat.Prime p) : 1 < (order p).totient := by
  unfold order
  split
  · decide
  rw [Nat.totient_prime hp]
  have := hp.two_le
  omega

lemma not_linear (hp : Nat.Prime p) :
    ¬ cyclotomic (order p) ℤ ∣ 1-X := by
  have hz : (1-X : ℤ[X]) ≠ 0 := by
    rw [← neg_sub, neg_ne_zero]
    simpa using X_sub_C_ne_zero (1:ℤ)
  have hd : (1-X : ℤ[X]).natDegree = 1 := by
    rw [← neg_sub,natDegree_neg]
    simpa using natDegree_X_sub_C (1:ℤ)
  intro he
  have h := natDegree_le_of_dvd he hz
  rw [natDegree_cyclotomic,hd] at h
  exact (root_large hp).not_ge h

lemma res_y (hp : Nat.Prime p) : residue p (cyclotomic (order p) ℤ) = 0 := by
  unfold order
  split
  next h =>
    subst p
    rw [show cyclotomic 4 ℤ = qnum ((X:ℤ[X])^2) 2 from
      cyclotomic_prime_pow_eq_geom_sum (n:=1) Nat.prime_two,
      map_num,map_pow,res_X,one_pow,num_one,ZMod.natCast_eq_zero_iff]
  next =>
    have : Fact (Nat.Prime p) := ⟨hp⟩
    rw [show cyclotomic p ℤ = qnum X p from cyclotomic_prime _ _,map_num,
      res_X,num_one,ZMod.natCast_eq_zero_iff]

instance center_prime [Fact p.Prime] : (center p).IsPrime :=
  RingHom.ker_isPrime (residue p)

variable [Fact p.Prime] [Algebra ℤ[X] R] [IsLocalization.AtPrime R (center p)]

def parameter (R : Type) [CommRing R] [Algebra ℤ[X] R] := -(algebraMap ℤ[X] R X)

lemma denom_unit (d : (center p).primeCompl) : IsUnit (residue p d.val) :=
  isUnit_iff_ne_zero.mpr (fun h => d.property (RingHom.mem_ker.mpr h))

def reduceAt (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Algebra ℤ[X] R]
    [IsLocalization.AtPrime R (center p)] : R →+* ZMod p :=
  IsLocalization.lift (M:=(center p).primeCompl) (denom_unit (p:=p))

lemma reduction (f : ℤ[X]) :
    reduceAt p R (algebraMap ℤ[X] R f) = residue p f :=
  IsLocalization.lift_eq (M:=(center p).primeCompl) _ f

theorem local_spot : Spot (reduceAt p R) (parameter R) where
  sign := by rw [parameter,map_neg,reduction,res_X]
  units a ha := by
    obtain ⟨⟨u,v⟩,he⟩ := IsLocalization.surj (center p).primeCompl a
    have hv := IsLocalization.map_units R v
    apply isUnit_of_mul_isUnit_left (y:=algebraMap ℤ[X] R v.val)
    change a * algebraMap ℤ[X] R v.val = algebraMap ℤ[X] R u at he
    rw [he, IsLocalization.AtPrime.isUnit_to_map_iff R (center p)]
    intro hu
    have hw : residue p u = 0 := RingHom.mem_ker.mp hu
    rw [← reduction (R:=R), ← he, map_mul] at hw
    exact mul_ne_zero ha (hv.map _).ne_zero hw

lemma lifted_prime (hp : Nat.Prime p) :
    Prime (algebraMap ℤ[X] R (cyclotomic (order p) ℤ)) ∧
    ¬algebraMap ℤ[X] R (cyclotomic (order p) ℤ) ∣ base (parameter R) := by
  let I : Ideal ℤ[X] := Ideal.span {cyclotomic (order p) ℤ}
  have hh : Prime (cyclotomic (order p) ℤ) :=
    (cyclotomic.irreducible (order_pos hp)).prime
  have hi : I.IsPrime := (Ideal.span_singleton_prime hh.ne_zero).mpr hh
  have hle : I ≤ center p := (Ideal.span_singleton_le_iff_mem _).mpr
    (RingHom.mem_ker.mpr (res_y hp))
  have hd : Disjoint ((center p).primeCompl : Set ℤ[X]) (I : Set ℤ[X]) :=
    Set.disjoint_left.mpr fun _ h h' => h (hle h')
  have hm : I.map (algebraMap ℤ[X] R) =
      Ideal.span {algebraMap ℤ[X] R (cyclotomic (order p) ℤ)} := by
    rw [show I = _ from rfl,Ideal.map_span,Set.image_singleton]
  constructor
  · have hn := (IsLocalization.injective R (center p).primeCompl_le_nonZeroDivisors).ne
      hh.ne_zero
    rw [map_zero] at hn
    rw [← Ideal.span_singleton_prime hn,← hm]
    exact IsLocalization.isPrime_of_isPrime_disjoint (center p).primeCompl R I hi hd
  · intro hv
    have hz : base (parameter R) ∈ I.map (algebraMap ℤ[X] R) := by
      rw [hm,Ideal.mem_span_singleton]; exact hv
    have he : base (parameter R) = algebraMap ℤ[X] R (1-X) := by
      rw [base,parameter,map_sub,map_one,sub_eq_add_neg]
    rw [he] at hz
    have hc : 1-X ∈ Ideal.under ℤ[X] (I.map (algebraMap ℤ[X] R)) := hz
    rw [IsLocalization.under_map_of_isPrime_disjoint (center p).primeCompl R hi hd] at hc
    exact not_linear hp (Ideal.mem_span_singleton.mp hc)

lemma local_associate (hp : Nat.Prime p) :
    Associated (algebraMap ℤ[X] R (cyclotomic (order p) ℤ)) (next (parameter R) p) := by
  let T := algebraMap ℤ[X] R X
  have ht : reduceAt p R T = 1 := by rw [show T = _ from rfl,reduction,res_X]
  have he : next (parameter R) p = qnum (T^2) p := by
    rw [next,parameter,neg_sq]
  rw [he,order]
  split
  next h =>
    subst p
    rw [show cyclotomic 4 ℤ = qnum ((X:ℤ[X])^2) 2 from
      cyclotomic_prime_pow_eq_geom_sum (n:=1) Nat.prime_two,
      map_num,map_pow]
  next h =>
    rw [show cyclotomic p ℤ = qnum X p from cyclotomic_prime _ _,map_num]
    have hl : Spot (reduceAt p R) (parameter R) := local_spot
    have hd : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le;omega)
    have hx := hl.num_unit ht hd
    have hy := hl.num_unit (show reduceAt p R (T^p) = 1 by simp [ht]) hd
    have hz : qnum T p * qnum (T^p) 2 = qnum T 2 * qnum (T^2) p := by
      rw [← num_mul,← num_mul,mul_comm]
    exact (associated_mul_unit_right _ _ hy).trans
      ((Associated.of_eq hz).trans (associated_unit_mul_left _ _ hx))

theorem local_prime :
    Prime (next (parameter R) p) ∧ ¬next (parameter R) p ∣ base (parameter R) := by
  have hp : Nat.Prime p := Fact.out
  have h := local_associate (R:=R) hp
  have hf := lifted_prime (R:=R) hp
  exact ⟨h.prime hf.1,fun hd => hf.2 (dvd_trans h.dvd hd)⟩

end Quantum
