import PhaseOne.Carrier

/-! # Alternating bilinear compression using both endpoint contributions -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PhaseOne

variable {m n : ℕ} {p q : ℕ → ℂ}

private def prepend (a : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => a
  | j+1 => g j

private lemma cs (n : ℕ) (u v : ℝ) (f g : ℕ → ℝ) :
    (u*v + ∑ j ∈ range n, f j*g j)^2 ≤
      (u^2 + ∑ j ∈ range n, f j^2)*(v^2 + ∑ j ∈ range n, g j^2) := by
  have h := sum_mul_sq_le_sq_mul_sq (range (n+1)) (prepend u f) (prepend v g)
  simpa only [sum_range_succ' _ n,prepend,add_comm] using h

private lemma cs_bound {a b : ℝ} {f g : ℕ → ℝ} {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h1 : 16*(a^2 + ∑ j ∈ range n, f j^2) ≤ A^2)
    (h2 : b^2 + ∑ j ∈ range n, g j^2 = B^2) :
    a*b + ∑ j ∈ range n, f j*g j ≤ A*B/4 := by
  apply le_of_sq_le_sq _ (by positivity)
  have h := cs n a b f g
  rw [h2] at h
  linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg B)]

private lemma alt_split (p q : ℕ → ℂ) (n : ℕ) :
    2 * ‖wave (n+1) (-1) (fun j ↦ p j * q j)‖ ≤
      (‖p 0‖*‖q 0‖ + ∑ j ∈ range n, ‖diff p j‖*‖q (j+1)‖)
      + (‖q n‖*‖p n‖ + ∑ j ∈ range n, ‖diff q j‖*‖p j‖) := by
  let r := fun j ↦ p j * q j
  have hd : ‖wave n (-1) (diff r)‖ ≤
      ∑ j ∈ range n, (‖diff p j‖*‖q (j+1)‖ + ‖diff q j‖*‖p j‖) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
    have hj : diff r j = diff p j*q (j+1)+diff q j*p j := by unfold diff r; ring
    rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,hj]
    simpa only [norm_mul] using norm_add_le (diff p j*q (j+1)) (diff q j*p j)
  rw [sum_add_distrib] at hd
  have he := congrArg (fun z : ℂ ↦ ‖z‖) (wave_step n (-1) r)
  have ht := norm_sub_le (r 0) ((-1:ℂ)^(n+1)*r n)
  have hu := norm_add_le (r 0 - (-1:ℂ)^(n+1)*r n) ((-1:ℂ) * wave n (-1) (diff r))
  have h2 : (1:ℂ) - -1 = 2 := by norm_num
  rw [h2,norm_mul,Complex.norm_ofNat] at he
  rw [norm_mul,norm_neg,norm_one,one_mul] at hu
  dsimp only [r] at he hu ht hd
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at ht
  linarith

theorem alt_bound (hn : Long m n) (hp : Low m p) (hq : Low m q) :
    ‖wave n (-1) (fun j ↦ p j*q j)‖ ≤ ‖takeV n p‖ * ‖takeV n q‖/4 := by
  cases n with
  | zero => simp [wave]; positivity
  | succ n =>
    have ha : 16*(‖p 0‖^2 + mass n (diff p)) ≤ ‖takeV (n+1) p‖^2 := by
      rw [takeV_sq]; linarith [hn.energy hp,sq_nonneg ‖p n‖]
    have hb : 16*(‖q n‖^2 + mass n (diff q)) ≤ ‖takeV (n+1) q‖^2 := by
      rw [takeV_sq]; linarith [hn.energy hq,sq_nonneg ‖q 0‖]
    have h0 : ‖q 0‖^2 + (∑ j ∈ range n, ‖q (j+1)‖^2) = ‖takeV (n+1) q‖^2 := by
      rw [takeV_sq,mass,sum_range_succ',add_comm]
    have h1 : ‖p n‖^2 + (∑ j ∈ range n, ‖p j‖^2) = ‖takeV (n+1) p‖^2 := by
      rw [takeV_sq,mass,sum_range_succ,add_comm]
    have he := cs_bound (n:=n) (f:=fun j ↦ ‖diff p j‖) (g:=fun j ↦ ‖q (j+1)‖)
      (norm_nonneg _) (norm_nonneg _) ha h0
    have hf := cs_bound (n:=n) (f:=fun j ↦ ‖diff q j‖) (g:=fun j ↦ ‖p j‖)
      (norm_nonneg _) (norm_nonneg _) hb h1
    linarith [alt_split p q n]

def mirror (w : Vec n) : Vec n :=
  WithLp.toLp 2 (fun j : Fin n ↦ (-1:ℂ)^j.val * conj (w j))

lemma mirror_sub (w v : Vec n) : mirror (w-v) = mirror w - mirror v := by
  ext j; simp [mirror,mul_sub]

theorem mirror_bound (hn : Long m n) {w : Vec n} (hw : w ∈ space m n) :
    ‖proj m n (mirror w)‖ ≤ ‖w‖/4 := by
  obtain ⟨q,hq,rfl⟩ := hw
  apply proj_bound (by positivity)
  rintro _ ⟨p,hp,rfl⟩
  have he := alt_bound hn hq.bar hp.bar
  have hbar (f : ℕ → ℂ) : ‖takeV n (fun j ↦ conj (f j))‖ = ‖takeV n f‖ := by
    apply le_antisymm
    all_goals
      apply le_of_sq_le_sq _ (norm_nonneg _)
      simp [takeV_sq,mass]
  rw [hbar,hbar,mul_comm ‖takeV n q‖] at he
  change ‖⟪takeV n p,takeV n (fun j ↦ (-1:ℂ)^j*conj (q j))⟫_ℂ‖ ≤ _
  rw [takeV_inner,← mul_div_assoc]
  simpa only [wave,mul_assoc] using he

end PhaseOne
