import PhaseOne.Small

/-! # Summation at quarter turns -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PhaseOne

variable {m n : ℕ} {p q : ℕ → ℂ}

open Complex (I)

def wave (n : ℕ) (z : ℂ) (p : ℕ → ℂ) : ℂ := ∑ j ∈ range n, z^j*p j

lemma wave_step (n : ℕ) (z : ℂ) (p : ℕ → ℂ) :
    (1-z)*wave (n+1) z p = p 0 - z^(n+1)*p n + z * wave n z (diff p) := by
  induction n with
  | zero => simp [wave]; ring
  | succ n ih =>
    rw [show wave (n+1+1) z p = wave (n+1) z p + z^(n+1)*p (n+1) from sum_range_succ _ _,
      mul_add,ih,show wave (n+1) z (diff p) = wave n z (diff p) + z^n*diff p n from
        sum_range_succ _ _]
    simp only [diff,pow_succ]; ring

private lemma wave_norm (n : ℕ) (p : ℕ → ℂ) :
    ‖(1-I) * wave (n+1) I p‖ ≤
      ‖p 0‖ + ‖p n‖ + ‖wave n I (diff p)‖ := by
  rw [wave_step]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sub_le _ _).trans ?_
    simp [norm_pow]
  · simp

private lemma score {a b c d t : ℝ} (he : 16*(a^2+b^2+d) ≤ t)
    (hc : c^2 ≤ (13/50)^2*d) (ht : 0 ≤ t) :
    (a+b+c)^2 ≤ 2*(13/50)^2*t := by
  linarith [sq_nonneg (a-b),sq_nonneg ((13/50)^2*a-c),sq_nonneg ((13/50)^2*b-c)]

lemma wave_bound (hn : Long m n) (hp : Low m p) :
    ‖wave n I p‖^2 ≤ (13/50:ℝ)^2 * mass n p := by
  induction m generalizing n p with
  | zero =>
    rw [Low] at hp
    simp [wave,hp,mass]
  | succ m ih =>
    cases n with
    | zero => simp [wave,mass]
    | succ n =>
      have hs := score (hn.energy hp) (ih hn.down (p:=diff p) hp) (mass_nonneg _ _)
      have h := (pow_le_pow_left₀ (norm_nonneg _) (wave_norm n p) 2).trans hs
      have h2 : ‖(1:ℂ)-I‖^2 = 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        norm_num [Complex.normSq_apply]
      rw [norm_mul,mul_pow,h2] at h
      linarith

def quarter (n : ℕ) : Vec n := takeV n (fun j ↦ I^j)

@[simp] lemma quarter_unit (j : Fin n) : ‖quarter n j‖ = 1 := by
  simp [quarter,norm_pow]

lemma quarter_bound (hn : Long m n) :
    ‖proj m n (quarter n)‖ ≤ 13/50 := by
  apply proj_bound (by norm_num)
  rintro _ ⟨p,hp,rfl⟩
  rw [quarter,takeV_inner]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,takeV_sq,mul_comm]
  have he := wave_bound hn hp.bar
  simpa only [wave,mass,Complex.norm_conj,mul_comm] using he

end PhaseOne
