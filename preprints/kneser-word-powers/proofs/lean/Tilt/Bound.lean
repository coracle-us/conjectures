import Tilt.First
import Tilt.Lift
import Tilt.Inter
set_option autoImplicit false
noncomputable section
namespace Tilt
open Finset Equiv

variable {I : Type} [Fintype I] [LinearOrder I] {a t p : ℕ}


/-- After the first a−1 steps in rank a, one more power of p is gained at every step.
The rank is written as a+1 in this statement. -/
theorem bound (hp : p.Prime) {s : ℕ} (pow : t+1=p^s) (m : ℕ)
    (F : Word I (a+1) → ℤ) {x : Word I (a+1)} (hx : valid t x) :
    (p:ℤ)^(m+2-(a+1)) ∣ err t F m x := by
  induction m generalizing I a with
  | zero =>
    cases a with
    | zero => rw [one_err hx]; exact dvd_zero _
    | succ a => simp [show 0+2-(a+1+1)=0 by omega]
  | succ m ih =>
    cases a with
    | zero => rw [one_err hx]; exact dvd_zero _
    | succ a =>
      by_cases hle : m+1+2 ≤ a+1+1
      · simp [Nat.sub_eq_zero_of_le hle]
      have sub : m+1+2-(a+1+1)=m+2-(a+1+1)+1 := by omega
      rw [err,first hx,sub,pow_succ]
      apply dvd_mul_of_dvd_right
      refine lift _ hp pow (fun u => err t F m (join (cut x) u (shift x))) ?_ ?_
      · intro u hu
        exact ih F ((join_valid (cut x) hu).2 (shift_valid hx))
      · intro d
        change _ ∣ alt (cut x) d (err t F m) (shift x)
        rw [intertwine_err,←pow_succ,←sub,show m+1+2-(a+1+1) = m+2-(a+1) by omega]
        exact ih _ (shift_valid hx)

lemma diff (t : ℕ) (F : Word I a → ℤ) (m : ℕ) (x : Word I a) :
    run t F (m+1) x - run t F m x = err t F m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [run,show run t F (m+1) x = trans t (run t F m) x from rfl, err,trans,trans,
      ← mul_sub,← sum_sub_distrib,trans]
    congr 1
    exact sum_congr rfl fun y _ => by split <;> simp [ih]

/-- Integer word form of the uniform entrywise bound. -/
theorem transfer (hp : p.Prime) {s : ℕ} (pow : t+1=p^s) (m : ℕ)
    (F : Word I (a+1) → ℤ) {x : Word I (a+1)} (hx : valid t x) :
    (p:ℤ)^(m+2-(a+1)) ∣ run t F (m+1) x - run t F m x := by
  rw [diff]
  exact bound hp pow _ _ hx
end Tilt
