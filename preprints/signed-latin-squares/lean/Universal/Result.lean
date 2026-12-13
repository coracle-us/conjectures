import Universal.Statement
import Passage.Lift
import Summit.Conditional
import Bridge.Jump
/-! All-order conclusions for the rooted circuit and Latin sums. -/
set_option autoImplicit false
noncomputable section
namespace Universal
open Polynomial
lemma same (p n : ℕ) : scaled p n=Summit.liftAt p n := by
  rw [scaled,Rotation.same_j,Summit.liftAt,Rotation.zoom_apply]

theorem two : TwoEstimates := by
  intro p n hp hp5
  let _ : Fact p.Prime := ⟨hp⟩
  rw [same]
  obtain ⟨Q,E,h,hd,he⟩ := Summit.descend hp5 (Passage.flags hp5) n
  have := Summit.room_le p n
  obtain ⟨he1,he2⟩ := Summit.error_mem.mp he
  refine ⟨Q,E,h,hd,dvd_trans (pow_dvd_pow _ ?_) he1,dvd_trans (pow_dvd_pow _ ?_) he2⟩ <;>
    simp only [V,H,B,Summit.fac,Summit.power,Summit.tailCost] at * <;> omega

theorem coefficients : AllCoefficients := by
  intro p n hp hp5
  let _ : Fact p.Prime := ⟨hp⟩
  rw [same]
  exact Summit.all_scaled hp5 (Passage.flags hp5) n

theorem orders : AllOrders := by
  intro p n _ hp hp5
  let _ : Fact p.Prime := ⟨hp⟩
  exact Summit.latin hp5 (Passage.flags hp5) n

theorem beyond : Beyond := by
  intro p n _ hp hp5 hn
  let _ : Fact p.Prime := ⟨hp⟩
  exact Summit.beyond hp5 (Passage.flags hp5) hn

theorem comparison : Comparison := by
  intro p n h hp hp5 hl z hz
  let _ : Fact p.Prime := ⟨hp⟩
  have hm := (Bridge.common (p:=p) (by omega) (Nat.pos_of_ne_zero h.out) (Nat.sub_le n 1) z).mp hz
  have hd := orders p n hp hp5
  rw [hl,Nat.sub_zero] at hd
  exact dvd_trans (pow_dvd_pow _ (Nat.add_le_add_right hm _)) hd

end Universal
