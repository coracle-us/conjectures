import Mathlib
/-! Divided powers. A split carries a binomial coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Cumulants
open Finset
variable {R : Type} [CommRing R]

def cut (n : ℕ) (f : ℕ → ℕ → R) : R :=
  ∑ i ∈ range (n+1), (n.choose i:R) * f i (n-i)

variable {n : ℕ} {f g : ℕ → ℕ → R}

@[simp] lemma cut_zero (f : ℕ → ℕ → R) : cut 0 f = f 0 0 := by simp [cut]

lemma cut_congr (h : ∀ i j, i+j=n → f i j = g i j) : cut n f = cut n g := by
  apply sum_congr rfl
  intro i hi
  rw [h _ _ (Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi)))]

lemma cut_dvd {d : R} (h : ∀ i j, i+j=n → d ∣ f i j) : d ∣ cut n f := by
  refine dvd_sum fun i hi => dvd_mul_of_dvd_right (h _ _ ?_) _
  exact Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))

lemma cut_add (n : ℕ) (f g : ℕ → ℕ → R) :
    cut n (fun i j => f i j + g i j) = cut n f + cut n g := by
  simp [cut,mul_add,sum_add_distrib]

lemma cut_sub (n : ℕ) (f g : ℕ → ℕ → R) :
    cut n (fun i j => f i j - g i j) = cut n f - cut n g := by
  simp [cut,mul_sub,sum_sub_distrib]

lemma mul_cut (a : R) (n : ℕ) (f : ℕ → ℕ → R) :
    a * cut n f = cut n fun i j => a * f i j := by
  unfold cut
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm ..

lemma cut_mul (n : ℕ) (f : ℕ → ℕ → R) (a : R) :
    cut n f * a = cut n fun i j => f i j * a := by
  simp only [cut,sum_mul,mul_assoc]

lemma cut_flip (n : ℕ) (f : ℕ → ℕ → R) :
    cut n f = cut n fun i j => f j i := by
  unfold cut
  rw [← sum_range_reflect _ (n+1)]
  refine sum_congr rfl fun i hi => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.add_sub_cancel,Nat.choose_symm h,Nat.sub_sub_self h]

lemma cut_succ (n : ℕ) (f : ℕ → ℕ → R) :
    cut (n+1) f = (cut n fun i j => f (i+1) j) + (cut n fun i j => f i (j+1)) := by
  unfold cut
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ,Nat.add_sub_add_right,Nat.cast_add,add_mul,
    Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,sum_add_distrib]
  rw [add_assoc]
  congr 1
  rw [← add_zero (∑ i ∈ range (n+1), (n.choose i.succ:R)* f i.succ (n-i))] -- align if necessary
  have eq (i : ℕ) (hi : i ∈ range (n+1)) : n-i+1 = n+1-i := by
    have := mem_range.mp hi; omega
  have hh : (∑ i ∈ range (n+1), (n.choose i:R) * f i (n-i+1)) =
      ∑ i ∈ range (n+1), (n.choose i:R)*f i (n+1-i) := by
    exact sum_congr rfl fun i hi => by rw [eq i hi]
  rw [hh,sum_range_succ' (fun i => (n.choose i:R)*f i (n+1-i)) n]
  rw [sum_range_succ]
  simp

lemma reassoc (n : ℕ) (f : ℕ → ℕ → ℕ → R) :
    (cut n fun i j => cut i fun a b => f a b j) =
    cut n fun i j => cut j fun a b => f i a b := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [cut_succ,cut_succ n (fun i j => cut j fun a b => f i a b)]
    simp only [cut_succ,cut_add,add_assoc]
    rw [ih (fun i j k => f (i+1) j k),ih (fun i j k => f i (j+1) k),
      ih (fun i j k => f i j (k+1))]

lemma switch (n : ℕ) (f : ℕ → ℕ → ℕ → R) :
    (cut n fun i j => cut j fun a b => f i a b) =
    cut n fun a b => cut b fun i j => f i a j := by
  rw [← reassoc,← reassoc n (fun i j k => f j i k)]
  exact cut_congr (fun i j _ => cut_flip i (fun a b => f a b j))

end Cumulants
