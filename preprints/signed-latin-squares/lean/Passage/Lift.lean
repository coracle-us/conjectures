import Passage.Prime
/-! Lifting with a uniform exponent bound uses no infinitary completeness. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Passage
open MvPolynomial Finset Equiv Matrix
open scoped Nat
variable {R S : Type} [CommRing R] [CommRing S] {m n k p : ℕ}
open Ladder (Mat RingX Cell vars)
open scoped Polynomial
open Insertion (weigh model)
open Flags (Grid)
open Socle (value area)
open Ladder (Ex)
variable [hp : Fact p.Prime]

lemma reduce_step (hp5 : 5 ≤ p) (hm : 0 < m) {P : RingX m ℤ} (hP : IsHomogeneous P (m*(m-1))) :
    ∃ G ∈ good p m, ∃ Q : RingX m ℤ, IsHomogeneous Q (m*(m-1)) ∧ P=G+C (p:ℤ)*Q := by
  obtain ⟨G,hG,he⟩ := reduce_good hp5 hm hP
  have hd : C (p:ℤ) ∣ P-G := by
    have h : MvPolynomial.map (Int.castRingHom (ZMod p)) (P-G)=0 := by
      rw [map_sub,he,sub_self]
    rw [C_dvd_iff_dvd_coeff]
    intro D
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (show Int.castRingHom (ZMod p) ((P-G).coeff D)=0 by
      rw [← coeff_map,h];rfl)
  obtain ⟨Q,hQ⟩ := hd
  refine ⟨G,hG,Q,?_,by rw [← hQ];ring⟩
  have hh := hP.sub (mem_good.mp hG).1
  rw [hQ] at hh
  intro D hu
  apply hh
  rw [coeff_C_mul]
  exact mul_ne_zero (by exact_mod_cast hp.out.ne_zero) hu

theorem lift_all (hp5 : 5 ≤ p) (hm : 0 < m) (P : RingX m ℤ) (hh : IsHomogeneous P (m*(m-1))) :
    measure p P ∈ Summit.precision p m := by
  suffices h : ∀ i, (∀ Q : RingX m ℤ, IsHomogeneous Q (m*(m-1)) →
      (p:ℤ[X])^i * measure p Q ∈ Summit.precision p m) → measure p P ∈ Summit.precision p m by
    exact h _ (fun Q _ => Ideal.mul_mem_right _ _ (Summit.high_error p m))
  intro i
  induction i with
  | zero =>
    intro ih
    simpa using ih P hh
  | succ i ih =>
    intro hi
    apply ih
    intro Q hQ
    obtain ⟨G,hG,Y,hY,rfl⟩ := reduce_step hp5 hm hQ
    rw [measure_add,measure_left,mul_add,Polynomial.C_eq_natCast,← mul_assoc,← pow_succ]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (mem_good.mp hG).2) (hi Y hY)

lemma map_board (m : ℕ) :
    MvPolynomial.map Polynomial.C (Insertion.board m ℤ)=Insertion.board m ℤ[X] := by
  simp only [Insertion.board,map_prod,map_X]

theorem flags (hp5 : 5 ≤ p) : Summit.FlagClaim p := by
  intro m
  by_cases hm : 0 < m
  · have h := lift_all hp5 hm _ (board_degree m ℤ)
    rw [measure,map_board,weigh,Insertion.at_order p m hm] at h
    exact h
  · rw [show m=0 by omega]
    apply (le_sup_left : Ideal.span {Summit.layers p 0 * (p:ℤ[X])^Summit.power p 0} ≤ Summit.precision p 0)
    simp [Summit.layers,Summit.power]

end Passage
