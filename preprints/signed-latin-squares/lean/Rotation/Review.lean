import AlonTarsiOrders.Janssen
import Rotation.Statement
import Rotation.TwoPlus
/-!
# The separate statement sheet follows from the proofs
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Rotation
open AlonTarsiOrders LatinSquare DeterminantFormula Finset
lemma sameLatin {n : ℕ} (L : SpinSheet.Square n) : SpinSheet.Latin L ↔ IsLatin L :=
  ⟨fun h => ⟨fun i => (h.1 i).1, fun j => (h.2 j).1⟩,
    fun h => ⟨h.row_bij rfl, h.col_bij rfl⟩⟩

lemma sameU (n : ℕ) [NeZero n] : SpinSheet.U n = unipotentSignedCount n := by
  classical
  have e : SpinSheet.AT n = (-1:ℤ)^(n*(n-1)/2) * unipotentSignedCount n := by
    unfold SpinSheet.AT unipotentSignedCount
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun L =>
      and_congr_left' (sameLatin L)) _ _ fun L => ?_
    exact rowColSign_eq ((sameLatin L.val).mp L.property.1)
  rw [SpinSheet.U,e,← mul_assoc,← mul_pow]
  simp

lemma same_j (n : ℕ) : SpinSheet.j n = circuitPolyStar n := by
  rw [← poly_fin]
  unfold SpinSheet.j poly
  refine sum_congr rfl fun T _ => ?_
  unfold SpinSheet.route term valid routes
  split_ifs <;> rfl

lemma same_fixed (p a m : ℕ) [Fact p.Prime] :
    SpinSheet.restricted p a m = fixed (spin p (Fin a) (Fin m)) := by
  classical
  unfold SpinSheet.restricted fixed
  refine sum_congr rfl fun T _ => ?_
  apply if_congr
  · exact ⟨fun h => Equiv.ext h, fun h e => Equiv.congr_fun h e⟩
  · unfold SpinSheet.route term valid routes
    split_ifs <;> rfl
  · rfl

lemma same_Cterm (p a m : ℕ) : SpinSheet.Cterm p a m = moment p a m := by
  rw [SpinSheet.Cterm,same_j]
  rfl

theorem review_fixed : SpinSheet.Fixed := by
  intro p a m hp
  rw [same_fixed]
  simpa [SpinSheet.I,jet] using fixed_spin (p:=p) (A:=Fin a) (M:=Fin m)

theorem review_congruence : SpinSheet.Congruence := by
  intro p a m hp
  let _ : Fact p.Prime := ⟨hp⟩
  rw [same_j]
  exact circuit_jet p a m

theorem review_derivative : SpinSheet.HighDerivative := by
  intro p n b u hp h
  rw [same_j]
  exact derivative_star p n b u hp h

theorem review_polynomial : SpinSheet.Polynomial := by
  intro p a m r hp ha hm hn ho hl
  let _ : Fact p.Prime := ⟨hp⟩
  rw [same_j]
  exact interpolate ha hm hn ho hl

theorem review_first : SpinSheet.First := by
  intro p a m r h hp ha hm hn ho hl
  let _ : Fact p.Prime := ⟨hp⟩
  rw [sameU,same_Cterm]
  exact leading ha hm hn ho hl

theorem review_divisor : SpinSheet.Divisor := by
  intro p a m h hp hl ha hm hu he
  let _ : Fact p.Prime := ⟨hp⟩
  have hd := bound hl ha hm hu he
  rw [← sameU,SpinSheet.U] at hd
  have d := dvd_mul_of_dvd_right hd ((-1:ℤ)^((a*p+m)*(a*p+m-1)/2))
  rw [← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul] at d
  exact d

theorem review_digit : SpinSheet.Digit := by
  intro p a m h hp ha hl hm ho
  let _ : Fact p.Prime := ⟨hp⟩
  rw [same_Cterm,sameU]
  exact ⟨moment_dvd (Nat.le_of_succ_le ho),normalized ha hl hm ho⟩

theorem review_even : SpinSheet.EvenOffset := by
  intro p hp h
  let _ : Fact p.Prime := ⟨hp⟩
  have hr := cubic h
  have he : Even ((2*p+2)*(2*p+2-1)/2) := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    refine ⟨(k+1)*(2*p+2-1),?_⟩
    rw [show (2*p+2)*(2*p+2-1) = 2*((k+1)*(2*p+2-1)+(k+1)*(2*p+2-1)) by
      rw [← add_mul,← mul_assoc,show 2*(k+1+(k+1))=2*p+2 by omega]]
    omega
  have eq : moment p 2 2 = (Polynomial.taylor (-1:ℤ) (SpinSheet.j (2*p+2))).coeff 3 := by
    rw [moment,same_j,show 1-((2:ℕ):ℤ) = -1 by decide]
    rfl
  rw [← sameU,SpinSheet.U,he.neg_one_pow,one_mul,eq] at hr
  exact hr

end Rotation
