import Terraces.Orbit
import Terraces.Join
import Rotation.Jet
import Rotation.Zoom
/-! Use all nonidentity translations, retaining the unrestricted polynomial on fixed vertices. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Terraces
open Finset Equiv Polynomial AlonTarsiOrders Voltage
open Rotation (routes jet)


open Module
open Rotation (Arc Shifts Params Forms States Other Space choice offset ends remaining cross
  translate step weight Live Stay)
variable {p : ℕ} [Fact p.Prime] {A B M : Type}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype M] [DecidableEq M]
open Rotation (poly spin fixed move)

lemma poly_card (U : Type) [Fintype U] [DecidableEq U] (n : ℕ) (he : Fintype.card U = n) :
    poly U = circuitPolyStar n := by
  rw [← Rotation.poly_fin,Rotation.poly_congr (Fintype.equivFinOfCardEq he)]

lemma moved_part (hp : 3 ≤ p) (hm : Fintype.card M < p) (d : A → ZMod p) (hd : d ≠ 0)
    (ih : ∀ t < Fintype.card A,
      circuitPolyStar (t*p+Fintype.card M) ∈ target p t (Fintype.card M)) :
    fixed (move (R:=M) d) ∈ target p (Fintype.card A) (Fintype.card M) := by
  obtain ⟨i,hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! hj
    exact hd (funext hj)
  have hq : 1 ≤ Fintype.card (Live d) := Fintype.card_pos_iff.mpr ⟨i,hi⟩
  have he : Fintype.card A = Fintype.card (Live d) + Fintype.card (Stay d) := by
    unfold Live Stay
    rw [Fintype.card_subtype_compl (fun i => d i≠0),Nat.add_sub_of_le (Fintype.card_subtype_le _)]
  have h := ih (Fintype.card (Stay d)) (by omega)
  have hc : Fintype.card (Space p (Stay d) M) = p * Fintype.card (Stay d)+Fintype.card M := by
    simp [Space,ZMod.card]
  rw [← poly_card (Space p (Stay d) M) _ (by rw [hc,mul_comm p])] at h
  have hf := complete p hp _ (Space p (Stay d) M) hq
  rw [hc] at hf
  rw [Rotation.fixed_congr (Rotation.parts M d) _ _ (Rotation.parts_comm d),Rotation.fixed_spin_eq,he]
  exact join (by omega : 2 ≤ p) hm (Ideal.mul_mem_mul hf h)

lemma together (hp : 3 ≤ p) (hm : Fintype.card M < p)
    (ih : ∀ t < Fintype.card A,
      circuitPolyStar (t*p+Fintype.card M) ∈ target p t (Fintype.card M)) :
    poly (Space p A M) ∈ target p (Fintype.card A) (Fintype.card M) := by
  let g (d : A → ZMod p) := fixed (move (R:=M) d)
  have h : ∑ d, g d ∈ prime p ^ Fintype.card A := by
    rw [prime,Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton.mpr Rotation.norm_dvd
  have he : poly (Space p A M) = ∑ d, g d - ∑ d ∈ univ.erase 0, g d := by
    rw [← add_sum_erase _ g (mem_univ 0),add_sub_cancel_right]
    simp [g,poly,Rotation.fixed,Rotation.move_zero,Commute,SemiconjBy]
  rw [he]
  exact Ideal.sub_mem _ ((le_sup_left : prime p ^ Fintype.card A ≤
    target p (Fintype.card A) (Fintype.card M)) h)
    (Ideal.sum_mem _ fun d hd => moved_part hp hm d (mem_erase.mp hd).1 ih)

theorem all_orders (hp : 3 ≤ p) (a m : ℕ) (hm : m < p) :
    circuitPolyStar (a*p+m) ∈ target p a m := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    have ht := together (A:=Fin a) (M:=Fin m) hp (by simpa using hm) (by simpa using ih)
    rw [poly_card _ (a*p+m) (by simp [Space,ZMod.card,mul_comm]),Fintype.card_fin,Fintype.card_fin] at ht
    exact ht

end Terraces
