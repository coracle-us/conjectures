import Quantum.Local

/-!
# A conditional obstruction over the integral Laurent ring

No Hecke representation is defined in this module. The inputs on two
matrices are entry-ideal information and a two-sided hook relation.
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

open Matrix Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma chain_map (f : R →+* S) (Q : R) (r m : ℕ) :
    Ideal.map f (chainIdeal Q r m) = chainIdeal (f Q) r m := by
  have he (z : ℕ → ℕ) : f (chain Q r m z) = chain (f Q) r m z := by
    simp only [chain,segment,map_prod,map_mul,map_num]
  rw [chainIdeal,chainIdeal,Ideal.map_span]
  congr 1
  ext t
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨z,hz,he z⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,⟨z,hz,rfl⟩,he z⟩

lemma entries_map (f : R →+* S) (G : Matrix ι ι R) :
    entries (f.mapMatrix G) = Ideal.map f (entries G) := by
  rw [entries,entries,Ideal.map_span]
  congr 1
  ext t
  constructor
  · rintro ⟨i,j,rfl⟩
    exact ⟨_,⟨i,j,rfl⟩,rfl⟩
  · rintro ⟨_,⟨i,j,rfl⟩,rfl⟩
    exact ⟨i,j,rfl⟩

def lift_unit (f : R →+* S) (U : (Matrix ι ι R)ˣ) :=
  Units.map (f.mapMatrix (m:=ι)).toMonoidHom U

lemma Diag.map {G : Matrix ι ι R} (f : R →+* S) (h : Diag G) :
    Diag (f.mapMatrix G) := by
  obtain ⟨U,V,d,hd⟩ := h
  refine ⟨lift_unit f U,lift_unit f V,fun i => f (d i),?_⟩
  change f.mapMatrix U.val * f.mapMatrix G * f.mapMatrix V.val = _
  rw [← map_mul,← map_mul,hd]
  ext i j
  by_cases h : i = j <;> simp [h]

/-- The product identity in Künzer–Mathas, Proposition 5.9(1),
as a hypothesis on abstract matrices. -/
def HookPair (Q : R) (r m : ℕ) (G H : Matrix ι ι R) : Prop :=
  ∃ U V : (Matrix ι ι R)ˣ, G * U.val * H * V.val = hook Q r m • (1 : Matrix ι ι R)

lemma HookPair.map {G H : Matrix ι ι R} (f : R →+* S) (h : HookPair Q r m G H) :
    HookPair (f Q) r m (f.mapMatrix G) (f.mapMatrix H) := by
  obtain ⟨U,V,he⟩ := h
  refine ⟨lift_unit f U,lift_unit f V,?_⟩
  change f.mapMatrix G * f.mapMatrix U.val * f.mapMatrix H * f.mapMatrix V.val = _
  rw [← map_mul,← map_mul,← map_mul,he,RingHom.mapMatrix_apply,Matrix.map_smul' _ _ _ (map_mul f),
      Matrix.map_one _ (map_zero f) (map_one f)]
  simp only [hook,segment,map_prod,map_num]

theorem local_obstruction [Fact p.Prime] [Algebra ℤ[X] R] [IsLocalization.AtPrime R (center p)]
    (lo : p < r) (hi : r < 2*p) (hm : r ≤ m) {G H : Matrix ι ι R}
    (ha : entries G = chainIdeal (parameter R) r m)
    (hb : entries H ≤ chainIdeal (parameter R) m r)
    (hh : HookPair (parameter R) r m G H) :
    ¬Diag G ∧ ¬Diag H := by
  have hp : Nat.Prime p := Fact.out
  have h := local_prime (p:=p) (R:=R)
  have t := local_spot (p:=p) (R:=R)
  have : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R
    (center p).primeCompl_le_nonZeroDivisors
  have : (Ideal.span {next (parameter R) p}).IsPrime :=
    (Ideal.span_singleton_prime h.1.ne_zero).mpr h.1
  have hk := cutoff hp (r+m)
  rw [t.chain_profile hp hk] at ha
  rw [t.chain_profile hp (by rwa [add_comm m r] : m+r < idx p (r+m+2))] at hb
  obtain ⟨U,V,he⟩ := hh
  exact both_obstructed (t.at_root hp h.1 h.2) hp lo hi hm ha hb (t.hooks hp hk)
      U V (by simpa only [mul_assoc] using he)

def indet : LaurentPolynomial ℤ := LaurentPolynomial.T 1

theorem laurent_obstruction (hr : 3 ≤ r) (hm : r ≤ m)
    {G H : Matrix ι ι (LaurentPolynomial ℤ)}
    (ha : entries G = chainIdeal indet r m)
    (hb : entries H ≤ chainIdeal indet m r)
    (hh : HookPair indet r m G H) :
    ¬Diag G ∧ ¬Diag H := by
  obtain ⟨p,hp,lo,hi⟩ := bertrand hr
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let A := Localization.AtPrime (center p)
  have hu : IsUnit (parameter A) := (local_spot (p:=p) (R:=A)).parameter_unit hp
  let f := LaurentPolynomial.eval₂ (Int.castRingHom A) hu.unit
  have he : f indet = parameter A := by
    rw [show f = _ from rfl,indet,LaurentPolynomial.eval₂_T,zpow_one,hu.unit_spec]
  have ha' : entries (f.mapMatrix G) = chainIdeal (parameter A) r m := by
    rw [entries_map,ha,chain_map,he]
  have hb' : entries (f.mapMatrix H) ≤ chainIdeal (parameter A) m r := by
    rw [entries_map,← he,← chain_map]
    exact Ideal.map_mono hb
  have hh' := hh.map f
  rw [he] at hh'
  have hn := local_obstruction lo hi hm ha' hb' hh'
  exact ⟨fun h => hn.1 (h.map f),fun h => hn.2 (h.map f)⟩
end Quantum
