import Imports

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Cart


variable {V W : Type*} [Fintype V] [Fintype W]

structure Law (V : Type*) [Fintype V] where
  wt : V → ℝ
  nonneg : ∀ i, 0 ≤ wt i
  total : ∑ i, wt i = 1

def Law.avg (p : Law V) (f : V → ℝ) := ∑ i, p.wt i * f i

@[simp]
theorem Law.const (p : Law V) (x : ℝ) : p.avg (fun _ => x) = x := by
  rw [Law.avg, ← sum_mul, p.total, one_mul]

theorem Law.mono (p : Law V) {f g : V → ℝ} (h : ∀ i, f i ≤ g i) :
    p.avg f ≤ p.avg g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nonneg i)

theorem Law.le (p : Law V) {f : V → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) :
    p.avg f ≤ a := by
  simpa only [p.const] using p.mono (g := fun _ => a) h

theorem Law.ge (p : Law V) {f : V → ℝ} {a : ℝ} (h : ∀ i, a ≤ f i) :
    a ≤ p.avg f := by
  simpa only [p.const] using p.mono (f := fun _ => a) h

theorem Law.add (p : Law V) (f g : V → ℝ) :
    p.avg (fun i => f i + g i) = p.avg f + p.avg g := by
  simp only [Law.avg, mul_add, sum_add_distrib]

theorem Law.sub (p : Law V) (f g : V → ℝ) :
    p.avg (fun i => f i - g i) = p.avg f - p.avg g := by
  simp only [Law.avg, mul_sub, sum_sub_distrib]

theorem Law.mul (p : Law V) (x : ℝ) (f : V → ℝ) :
    p.avg (fun i => x * f i) = x * p.avg f := by
  unfold Law.avg
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem Law.comm (p : Law V) (q : Law W) (f : V → W → ℝ) :
    p.avg (fun i => q.avg (f i)) = q.avg (fun j => p.avg (fun i => f i j)) := by
  simp only [Law.avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

def Law.tensor (p : Law V) (q : Law W) : Law (V × W) where
  wt x := p.wt x.1 * q.wt x.2
  nonneg x := mul_nonneg (p.nonneg x.1) (q.nonneg x.2)
  total := by simp only [Fintype.sum_prod_type, ← mul_sum, q.total, mul_one, p.total]

theorem Law.nest (p : Law V) (q : Law W) (f : V × W → ℝ) :
    (p.tensor q).avg f = p.avg (fun i => q.avg (fun j => f (i,j))) := by
  simp only [Law.avg, Fintype.sum_prod_type, Law.tensor, mul_sum, mul_assoc]

def Stable (G : V → V → Prop) (A : V → Bool) : Prop :=
  ∀ i j, G i j → A i = true → A j = true → False

def square (G : V → V → Prop) (H : W → W → Prop) (x y : V × W) : Prop :=
    (G x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ H x.2 y.2)

def bit (b : Bool) : ℝ := if b then 1 else 0

def spin (b : Bool) : ℝ := 2 * bit b - 1

@[simp] theorem spin_on : spin true = 1 := by norm_num [spin, bit]
@[simp] theorem spin_off : spin false = -1 := by norm_num [spin, bit]

theorem Stable.sign {G : V → V → Prop} {A : V → Bool} (h : Stable G A) {i j} (e : G i j) :
    spin (A i) + spin (A j) ≤ 0 := by
  cases hi : A i <;> cases hj : A j <;> first | exact (h i j e hi hj).elim | norm_num

end Cart

