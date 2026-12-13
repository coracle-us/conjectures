import Cumulants.Ratio
/-! A rectangular congruence with arbitrary p-divisible sides. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Cumulants
open Finset
variable {R : Type} [CommRing R]

variable {p n u v s t : ℕ} {f : ℕ → R}
def diff (u : ℕ) (f : ℕ → R) (b : ℕ) := f (b+u) - f b

lemma diff_smooth {c : R} (hf : Smooth c n (diff 1 f)) (u : ℕ) :
    Smooth c n (diff u f) := by
  induction u with
  | zero =>
    rw [show diff 0 f = (fun _ => 0) by funext b;simp [diff]]
    exact Smooth.const_dvd _ (dvd_zero _)
  | succ u ih =>
    convert (hf.shift u).add ih using 1
    funext b
    unfold diff
    rw [add_assoc b u 1,sub_add_sub_cancel]

lemma reduce_step (h : Smooth (p:R) n (diff u f)) (a : ℕ) :
    Smooth (p:R) (n+1) (fun b => diff (a*u) f b - (a:R)*diff u f b) := by
  induction a with
  | zero =>
    simp only [zero_mul,Nat.cast_zero,sub_zero]
    rw [show diff 0 f = (fun _ => 0) by funext b;simp [diff]]
    exact Smooth.const_dvd _ (dvd_zero _)
  | succ a ih =>
    convert ih.add (h.delta (a*u)) using 1
    funext b
    unfold diff
    rw [Nat.succ_mul,← add_assoc,Nat.cast_succ]
    ring

lemma Smooth.congr_cost {c : R} {m : ℕ} (h : Smooth c n f) (e : n=m) :
    Smooth c m f := e ▸ h

lemma big_step (h : Smooth (p:R) n (diff 1 f)) (hv : p^t ∣ v) :
    Smooth (p:R) (n+t) (diff v f) := by
  induction t generalizing v with
  | zero => exact diff_smooth h _
  | succ t ih =>
    rw [pow_succ'] at hv
    obtain ⟨a,rfl⟩ := hv
    rw [mul_assoc p (p^t)]
    have hu := ih (dvd_mul_right (p^t) a)
    have ht := (reduce_step hu p).add
      ((Smooth.const_dvd (p:=(p:R)) (n:=1) (p:R) (by simp)).mul hu |>.congr_cost
        (show 1+(n+t)=n+t+1 by omega))
    rw [← add_assoc]
    simpa only [sub_add_cancel] using ht

lemma Smooth.deriv {c : R} (h : Smooth c n f) : Smooth c (n+1) (diff 1 f) := h.delta 1

lemma Smooth.inverse {c : R} (h : Smooth c 0 f) (hu : ∀ i, IsUnit (f i)) :
    Smooth c 0 (fun i => Ring.inverse (f i)) := by
  intro k b
  rw [zero_add]
  have th : Thru c k f := by
    intro j _ t
    simpa only [zero_add] using h j t
  exact th.inverse (g:=fun i => Ring.inverse (f i)) (fun i => Ring.inverse_mul_cancel _ (hu i)) k le_rfl b

def blockProd (u : ℕ) (f : ℕ → R) (b : ℕ) := ∏ i ∈ range u, f (b+i)

lemma Smooth.blockProd {c : R} (h : Smooth c 0 f) (u : ℕ) :
    Smooth c 0 (Cumulants.blockProd u f) := by
  induction u with
  | zero =>
    unfold Cumulants.blockProd
    simp only [range_zero,prod_empty]
    exact Smooth.const _
  | succ u ih =>
    unfold Cumulants.blockProd
    simp only [prod_range_succ]
    exact ih.mul (h.shift u)

lemma block_slide (u : ℕ) (b : ℕ) (f : ℕ → R) :
    blockProd u f (b+1) * f b = blockProd u f b * f (b+u) := by
  unfold blockProd
  have h := Finset.prod_range_succ' (fun i => f (b+i)) u
  rw [prod_range_succ] at h
  simpa only [add_zero, add_comm _ 1, ← add_assoc] using h.symm

lemma smooth_slide (hf : Smooth (p:R) 0 f) (hu : ∀ b, IsUnit (f b)) (hs : p^s ∣ u) :
    Smooth (p:R) (1+s) (diff 1 (blockProd u f)) := by
  have hm : Smooth (p:R) (1+s) (diff u f) := big_step hf.deriv hs
  convert ((hf.blockProd u).mul (hf.inverse hu)).mul hm using 1
  · omega
  · funext b
    apply (hu b).mul_left_inj.mp
    unfold diff
    rw [sub_mul,block_slide]
    have h := Ring.inverse_mul_cancel _ (hu b)
    linear_combination -blockProd u f b * (f (b+u) - f b) * h

theorem rectangular (hf : Smooth (p:R) 0 f) (hu : ∀ b, IsUnit (f b))
    (hs : p^s ∣ u) (ht : p^t ∣ v) :
    (p:R)^(1+s+t) ∣ blockProd u f v - blockProd u f 0 := by
  have h := big_step (smooth_slide hf hu hs) ht 0 0
  simpa only [add_zero,fd_zero,diff,zero_add] using h

end Cumulants
