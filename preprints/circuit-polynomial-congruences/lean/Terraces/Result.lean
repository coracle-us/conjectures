import Terraces.Statement
import Terraces.Endpoint
import Rotation.Review
/-! Identify the answers with the questions as stated. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Terraces
open Finset Equiv Polynomial AlonTarsiOrders Voltage
open Rotation (routes jet)

open TerraceSheet (B E)

lemma arithmetic (p a m r : ℕ) :
    E p a m r = level p a m r ∧ B p a m r + r*r = threshold p a m r := by
  unfold E B level threshold lost
  simp only [sq]
  constructor <;> omega

theorem fixed_test : TerraceSheet.Fixed := by
  intro p a f _ hp ha
  rw [Rotation.same_fixed,Rotation.fixed_spin_eq]
  simp_rw [(arithmetic p a f _).2]
  have h := complete p hp (Fin a) (Fin f) (by simpa using ha)
  rw [Fintype.card_fin,Fintype.card_fin] at h
  exact Ideal.mul_mem_right _ _ h

theorem full_test : TerraceSheet.Full := by
  intro p a m _ hp hm
  rw [Rotation.same_j]
  simp_rw [(arithmetic p a m _).1]
  exact all_orders hp a m hm

theorem taylor_test : TerraceSheet.Taylor := by
  intro p a m r _ hp hm hr z i hi
  rw [Rotation.same_j]
  rw [(arithmetic p a m r).1] at hi
  exact taylor_bound p hp a m hm z hr hi

theorem sharp_test : TerraceSheet.Sharp := by
  intro p a m _ hp
  rw [Rotation.same_j,Rotation.same_j]
  exact endpoint hp a m

theorem multiple_test : TerraceSheet.Multiple := by
  intro p a _ hp
  rw [Rotation.same_j]
  simpa [limit,circuitPolyStar_eval_one] using endpoint hp a 0

end Terraces
