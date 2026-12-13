import Cumulants.Split
/-! Forward differences over an arbitrary ring. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Cumulants
open Finset
variable {R : Type} [CommRing R]

def fd (f : ℕ → R) : ℕ → ℕ → R
  | 0 => f
  | n+1 => fun b => fd f n (b+1) - fd f n b

@[simp] lemma fd_zero (f : ℕ → R) (b : ℕ) : fd f 0 b = f b := rfl

lemma fd_succ (f : ℕ → R) (n b : ℕ) :
    fd f (n+1) b = fd f n (b+1) - fd f n b := rfl

lemma fd_shift (f : ℕ → R) (m n b : ℕ) :
    fd (fun i => f (i+m)) n b = fd f n (b+m) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [fd_succ,fd_succ,ih,ih,add_right_comm]

lemma fd_sub (f g : ℕ → R) (n b : ℕ) :
    fd (fun i => f i - g i) n b = fd f n b - fd g n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [fd_succ,fd_succ,fd_succ,ih,ih]
    ring

lemma fd_cut (f : ℕ → ℕ → ℕ → R) (q n b : ℕ) :
    fd (fun i => cut q (f i)) n b = cut q fun j k => fd (fun i => f i j k) n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [fd_succ,ih,ih,← cut_sub]
    rfl

lemma fd_mul (f g : ℕ → R) (n b : ℕ) :
    fd (fun i => f i * g i) n b = cut n fun j k => fd f j b * fd g k (b+j) := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [fd_succ,ih,ih,← cut_sub,cut_succ,← cut_add]
    apply cut_congr
    intro i j _
    rw [fd_succ,fd_succ,add_right_comm b 1 i,← add_assoc b i 1]
    ring

lemma fd_const (x : R) (n b : ℕ) :
    fd (fun _ => x) (n+1) b = 0 := by
  induction n generalizing b with
  | zero => simp [fd_succ]
  | succ n ih => rw [fd_succ,ih,ih,sub_self]

lemma newton (f : ℕ → R) (b m : ℕ) : f (b+m) = cut m fun i _ => fd f i b := by
  induction m generalizing b with
  | zero => simp
  | succ m ih =>
    rw [show b+(m+1)=b+1+m by omega,ih,cut_succ,← cut_add]
    exact cut_congr fun i j _ => by rw [fd_succ,sub_add_cancel]

def Smooth (p : R) (n : ℕ) (f : ℕ → R) : Prop := ∀ k b, p^(n+k) ∣ fd f k b

variable {p : R} {m n : ℕ} {f g : ℕ → R}

lemma Smooth.const (x : R) : Smooth p 0 (fun _ => x) := by
  intro k b
  cases k with
  | zero => simp
  | succ k => rw [fd_const]; exact dvd_zero _

lemma Smooth.const_dvd (x : R) (h : p^n ∣ x) : Smooth p n (fun _ => x) := by
  intro k b
  cases k with
  | zero => exact h
  | succ k => rw [fd_const]; exact dvd_zero _

lemma Smooth.shift (hf : Smooth p n f) (d : ℕ) : Smooth p n (fun i => f (i+d)) := by
  intro k b; rw [fd_shift]; exact hf _ _

lemma Smooth.delta (hf : Smooth p n f) (d : ℕ) :
    Smooth p (n+1) (fun i => f (i+d)-f i) := by
  intro k b
  rw [fd_sub,fd_shift]
  induction d with
  | zero => simp
  | succ d ih =>
    have hh := hf (k+1) (b+d)
    rw [fd_succ,← add_assoc,add_right_comm n k 1] at hh
    rw [← add_assoc,← sub_add_sub_cancel _ (fd f k (b+d))]
    exact dvd_add hh ih

lemma Smooth.add (hf : Smooth p n f) (hg : Smooth p n g) :
    Smooth p n (fun i => f i + g i) := by
  intro k b
  have h : fd (fun i => f i + g i) k b = fd f k b + fd g k b := by
    induction k generalizing b with
    | zero => rfl
    | succ k ih => rw [fd_succ,fd_succ,fd_succ,ih,ih]; ring
  rw [h]
  exact dvd_add (hf k b) (hg k b)

lemma Smooth.mul (hf : Smooth p n f) (hg : Smooth p m g) :
    Smooth p (n+m) (fun i => f i * g i) := by
  intro k b
  rw [fd_mul]
  apply cut_dvd
  intro i j h
  rw [show n+m+k = n+i+(m+j) by omega,pow_add]
  exact mul_dvd_mul (hf _ _) (hg _ _)

lemma Smooth.pow (hf : Smooth p 0 f) (k : ℕ) :
    Smooth p 0 (fun i => f i^k) := by
  induction k with
  | zero => simp only [pow_zero];exact Smooth.const _
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul hf

lemma Smooth.geom (p v : R) (h : p ∣ v-1) : Smooth p 0 fun i => v^i := by
  intro k b
  have hh : fd (fun i => v^i) k b = (v-1)^k*v^b := by
    induction k generalizing b with
    | zero => simp
    | succ k ih =>
      rw [fd_succ,ih,ih,pow_succ,pow_succ]
      ring
  rw [hh,zero_add]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h _) _

lemma smooth_cut (F : ℕ → ℕ → ℕ → R) (r : ℕ)
    (hf : ∀ i j, i+j=r → Smooth p n (fun b => F b i j)) :
    Smooth p n (fun b => cut r (F b)) := by
  intro k b
  rw [fd_cut]
  exact cut_dvd fun i j h => hf i j h k b

end Cumulants
