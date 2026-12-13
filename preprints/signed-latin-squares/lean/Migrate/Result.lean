import Migrate.Tally
import Migrate.Statement
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Migrate
open Finset Equiv Trail Pivot
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}

open MigrateSheet
open PivotSheet hiding K

lemma bit_eq (p : ℕ) (a : Fin 2) : Kbit p a = smallK p a := by
  unfold Kbit smallK
  refine sum_congr rfl fun t _ => ?_
  by_cases h : allowed (p-2) t ∧ PivotSheet.bit t = a
  · rw [ite_eq_left h,brT h,mul_one]
  · rw [ite_eq_right h,brF h,mul_zero]

lemma black_eq [Fact p.Prime] :
    black p (none : Nodes p) = Kbit p 1 := by
  classical
  rw [bit_eq]
  let e : Nodes p ≃ Fin (2*p+1) := Fintype.equivFinOfCardEq size
  let f := e.trans (swap (e none) 0)
  have hf : f none = 0 := by simp [f]
  unfold black smallK
  refine Fintype.sum_equiv (shift f f) _ _ fun t => ?_
  have hx : (0,0) ∈ (shift f f t).2 ↔ (none,none) ∈ t.2 := by
    simpa only [hf] using shift_D f f t none none
  have hc : fixed p 0 (shift f f t) 0 ↔ fixed p none t none := by
    simpa only [hf] using shift_fixed (p:=p) f f none none t
  have he : PivotSheet.bit (shift f f t) = 1 ↔ (none,none) ∈ t.2 := by
    unfold PivotSheet.bit
    split <;> simp_all
  change _ = signP (shift f f t).1 * _
  rw [shift_sgn,←form,hc,he,br_and,stamp]
  ring

theorem moment : Moment := by
  intro p hp h
  let _ : Fact p.Prime := ⟨hp⟩
  have hd (a : Fin 2) : (p:ℤ)^4 ∣ Kbit p a := by
    rw [bit_eq]
    obtain ⟨w,e,_⟩ := together h a
    exact ⟨w,e⟩
  refine ⟨hd 0,hd 1,Int.modEq_iff_dvd.mpr ?_⟩
  have he := five h
  rw [tally,transfer,black_eq,size,Nat.cast_sub (show 2 ≤ p by omega)] at he
  push_cast at he
  exact he

theorem either_triple : EitherTriple := by
  intro p hp h
  let _ : Fact p.Prime := ⟨hp⟩
  have hc := (moment p hp h).2.2
  obtain ⟨_,ha,hh⟩ := reduction p hp h
  obtain ⟨u,hu,eu⟩ := together h 0
  obtain ⟨v,hv,ev⟩ := together h 1
  have hn := pow_ne_zero 4 (show (p:ℤ) ≠ 0 by omega)
  rw [bit_eq,←smallK_sum,hu,hv,←mul_add,mul_left_comm,mul_left_comm ((p:ℤ)-2),pow_succ] at hc
  have hf := Int.ModEq.mul_left_cancel' hn hc
  rw [←smallK_sum,hu,hv,←mul_add,Int.mul_ediv_cancel_left _ hn] at hh
  refine ⟨ha,?_⟩
  simp only [←ZMod.intCast_eq_intCast_iff] at hf hh ⊢
  norm_num at eu ev
  push_cast at hf hh ⊢
  simp only [ZMod.natCast_self] at hf
  constructor
  · linear_combination -eu - 72*hh - 144*hf
  · linear_combination -ev + 108*hh + 324*hf

end Migrate
