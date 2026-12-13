import Pivot.Switch
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Pivot
open Finset Equiv Trail
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}

lemma byMask (A : V → V → Prop) (g : V → Word V) :
    (∑ P : Pack V, signP P * br (∀ i k, A (P k i) (g i k)))
      = ∏ k, ∑ s : Perm V, (Perm.sign s : ℤ) * br (∀ i, A (s i) (g i k)) := by
  rw [Fintype.prod_sum (κ:=fun _ : K => Perm V)]
  refine sum_congr rfl fun P _ => ?_
  rw [prod_mul_distrib,←br_all]
  congr 1
  exact congrArg br (propext forall_comm)

lemma drop (z : V) (g : V → Word V) :
    (∑ P : Pack V, signP P * br (hit z P g))
    = ∑ P : Pack V, signP P * br (∀ i, arm P i = g i) := by
  calc
   _ = ∏ k, ∑ s : Perm V, (Perm.sign s : ℤ) * br (∀ i, s i = z ∨ s i = g i k) :=
     byMask (fun a b => a = z ∨ a = b) g
   _ = ∏ k, ∑ s : Perm V, (Perm.sign s : ℤ) * br (∀ i, s i = g i k) :=
     prod_congr rfl fun k _ => oneColumn _ (fun i => g i k)
   _ = _ := by
     rw [← byMask Eq g]
     refine sum_congr rfl fun P _ => ?_
     simp only [funext_iff,arm]

def expanded (z : V) (M : V → Word V → ℤ) (i : V) (w : Word V) :=
  ∑ g, M i g * br (allow z w g)

theorem replace (z : V) (M : V → Word V → ℤ) :
   (∑ P : Pack V, signP P * ∏ i, expanded z M i (arm P i)) =
    ∑ P : Pack V, signP P * ∏ i, M i (arm P i) := by
  have slice (P : Pack V) : signP P * ∏ i, expanded z M i (arm P i) =
      ∑ g : V → Word V, (∏ i, M i (g i)) * (signP P * br (hit z P g)) := by
    unfold expanded
    rw [Fintype.prod_sum (κ:=fun _ : V => Word V),mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [prod_mul_distrib,←br_all,mul_left_comm]
    rfl
  simp_rw [slice]
  rw [sum_comm]
  simp_rw [← mul_sum,drop,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_eq_single (arm P)]
  · rw [brT (fun _ => rfl),mul_one,mul_comm]
  · intro g _ hn
    rw [brF (fun h => hn (funext h).symm),mul_zero,mul_zero]
  · simp

end Pivot
