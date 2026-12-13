import Rotation.Review
import Trail.Statement
import Trail.Digit
/-! # Link to the standalone statement -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

lemma sameF (p : ℕ) : FourSheet.signedSum (2*p+1) (p-2) = F p := by
  classical
  unfold FourSheet.signedSum F four groupSum
  refine sum_congr rfl fun m _ => sum_congr rfl fun r _ => ?_
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd h₁ h₂
  · exact absurd h₂ h₁
  · rfl

theorem fourMatchings : FourSheet.FourMatchings := by
  intro p hp h
  let _ : Fact p.Prime := ⟨hp⟩
  have hr := matchings h
  have he : Even ((2*p+2)*(2*p+2-1)/2) := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    refine ⟨(k+1)*(2*p+2-1),?_⟩
    rw [show (2*p+2)*(2*p+2-1) = 2*((k+1)*(2*p+2-1)+(k+1)*(2*p+2-1)) by
      rw [← add_mul,← mul_assoc,show 2*(k+1+(k+1))=2*p+2 by omega]]
    omega
  rw [← Rotation.sameU,SpinSheet.U,he.neg_one_pow,one_mul] at hr
  have e : FourSheet.AT (2*p+2) = SpinSheet.AT (2*p+2) := rfl
  dsimp only
  rw [sameF,e]
  obtain ⟨hd,heq⟩ := hr
  refine ⟨hd,heq,?_,?_⟩
  · apply Int.ModEq.mul_left_cancel' (pow_ne_zero _ (show (p:ℤ) ≠ 0 by omega))
    rw [← pow_add,Int.mul_ediv_cancel' ((pow_dvd_pow _ (show 2 ≤ 5 by decide)).trans hd)]
    exact heq
  · intro hn hz
    rw [hz,mul_zero] at heq
    exact hn (Int.modEq_zero_iff_dvd.mp heq.symm)

end Trail
