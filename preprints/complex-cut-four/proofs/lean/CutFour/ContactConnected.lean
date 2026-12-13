import CutFour.ContactAverage
import CutFour.ContactCircle
import CutFour.ContactNormal

/-! Connectedness of unit paired vectors lying in the range of a rank ≥ 3 paired block. -/

open scoped Matrix ComplexConjugate
open CutShort

namespace CutContact

noncomputable section

private def unit (z : ℂ) (h : ‖z‖ = 1) : Circle :=
  ⟨z, by
    change z ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, h]⟩

private def params (p : Circle × Circle × Circle) : I 2 → ℂ :=
  rows p.2.1 (p.1 : ℂ) ((p.2.2 : ℂ) * (p.1 : ℂ))

private theorem continuous_params : Continuous params := by
  apply continuous_pi
  intro i
  unfold params rows
  split <;> split <;> fun_prop

private theorem unit_params (p : Circle × Circle × Circle) :
    ∃ (s : ℂ) (u : Fin 2 → ℂ), ‖s‖ = 1 ∧ (∀ i, ‖u i‖ = 1) ∧ params p = phase s u := by
  let u (i : Fin 2) := (if i = 0 then (1 : ℂ) else (p.2.1 : ℂ)) * (p.1 : ℂ)
  refine ⟨(p.2.2 : ℂ), u, Circle.norm_coe _, ?_, ?_⟩
  · intro i
    unfold u
    split <;> simp only [norm_mul, Circle.norm_coe, one_mul]
  · funext i
    unfold params rows phase u
    split_ifs <;> ring

private theorem all_params (s : ℂ) (u : Fin 2 → ℂ) (hs : ‖s‖ = 1) (hu : ∀ i, ‖u i‖ = 1) :
    ∃ p, params p = phase s u := by
  have hn : u 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hr : ‖u 1 / u 0‖ = 1 := by rw [norm_div, hu, hu, div_one]
  refine ⟨(unit _ (hu 0), unit _ hr, unit _ hs), ?_⟩
  funext i
  rcases i with ⟨b,i⟩
  cases b <;> fin_cases i <;> simp [params, phase, rows, unit, div_mul_cancel₀ _ hn]
  rw [mul_left_comm, div_mul_cancel₀ _ hn]

private theorem dot_params (R : I 2 → ℂ) (p : Circle × Circle × Circle) :
    R ⬝ᵥ params p = 0 ↔
      coeff R false p.2.1 + (p.2.2 : ℂ) * coeff R true p.2.1 = 0 := by
  have he : R ⬝ᵥ params p =
      (coeff R false p.2.1 + (p.2.2 : ℂ) * coeff R true p.2.1) * (p.1 : ℂ) := by
    rw [params, dot_rows]
    ring
  rw [he, mul_eq_zero, or_iff_left (Circle.coe_ne_zero _)]

/-- The full paired support is connected. A global phase is free, and for
each ratio between labels the remaining phase has a connected nonempty fibre. -/
theorem supported_connected (G : Matrix (I 2) (I 2) ℂ)
    (hh : G.IsHermitian) (ht : Paired G) (hr : 3 ≤ G.rank) :
    IsConnected (supported G) := by
  obtain ⟨R, hn⟩ := normal G hr
  have h := connected_equation (coeff R false) (coeff R true)
    (by unfold coeff; fun_prop) (by unfold coeff; fun_prop) (coeff_norm G hh ht R hn)
  have he : supported G =
      params '' ((Set.univ : Set Circle) ×ˢ
        {p : Circle × Circle | coeff R false p.1 + (p.2 : ℂ) * coeff R true p.1 = 0}) := by
    ext w
    constructor
    · rintro ⟨hw, s, u, hs, hu, rfl⟩
      obtain ⟨p, hp⟩ := all_params s u hs hu
      refine ⟨p, ⟨Set.mem_univ _, (dot_params R p).mp ?_⟩, hp⟩
      rw [hp]
      exact (hn _).mp hw
    · rintro ⟨p, ⟨_, hp⟩, rfl⟩
      exact ⟨(hn _).mpr ((dot_params R p).mpr hp), unit_params p⟩
  rw [he]
  exact (isConnected_univ.prod h).image params continuous_params.continuousOn

end
end CutContact
