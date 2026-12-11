import FourMove.Statements

namespace FourMove
namespace Balance

/- Summing over one period. No coprimality, minimality or distinct-residue
   assumption on any shift is needed. -/
private theorem step (n : Nat) (f : Int → Int) :
    total (n+1) f = total n f + f n := by
  simp [total, List.range_succ, List.sum_append]

private theorem sum_add (p : Nat) (f h : Int → Int) :
    total p (fun x => f x + h x) = total p f + total p h := by
  induction p with
  | zero => simp [total]
  | succ p ih => rw [step, step p f, step p h, ih]; omega

private theorem sum_sub (p : Nat) (f h : Int → Int) :
    total p (fun x => f x - h x) = total p f - total p h := by
  induction p with
  | zero => simp [total]
  | succ p ih => rw [step, step p f, step p h, ih]; omega

private theorem sum_triple (p : Nat) (f : Int → Int) :
    total p (fun x => 3 * f x) = 3 * total p f := by
  induction p with
  | zero => simp [total]
  | succ p ih => rw [step, step p f, ih]; omega

private theorem telescope (n : Nat) (f : Int → Int) :
    total n (fun x => f (x+1)) + f 0 = total n f + f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [step, step n f, Int.natCast_succ]; omega

private theorem shift_nat {p : Nat} {f : Int → Int} (hf : Periodic p f) (a : Nat) :
    total p (fun x => f (x+(a:Int))) = total p f := by
  induction a with
  | zero => simp
  | succ a ih =>
    have htt := telescope p (fun x => f (x+(a:Int)))
    simp only [Int.zero_add, Int.add_right_comm _ 1 (a:Int), Int.add_comm (p:Int) (a:Int),
      hf (a:Int)] at htt
    rw [show (fun x : Int => f (x+(a.succ:Int))) = (fun x => f (x+(a:Int)+1)) from by
      funext x; congr 1; omega]
    omega

private theorem shift {p : Nat} {f : Int → Int} (hf : Periodic p f) (a : Int) :
    total p (fun x => f (x+a)) = total p f := by
  cases a with
  | ofNat a => exact shift_nat hf a
  | negSucc a =>
    have hf' : Periodic p (fun x => f (x+Int.negSucc a)) := by
      intro x
      dsimp only
      rw [Int.add_right_comm, hf]
    have h := (shift_nat hf' (a+1)).symm
    rw [show (fun x : Int => f (x+↑(a+1 : Nat)+Int.negSucc a)) = f from by
      funext x; congr 1; omega] at h
    exact h

private theorem sum_nonneg {f : Int → Int} (hf : ∀ x, 0 ≤ f x) (p : Nat) : 0 ≤ total p f := by
  induction p with
  | zero => simp [total]
  | succ n ih => rw [step]; have := hf n; omega

private theorem vanish {f : Int → Int} {p : Nat} (hp : 0 < p) (hf : Periodic p f)
    (hn : ∀ x, 0 ≤ f x) (h : total p f = 0) (x : Int) : f x = 0 := by
  cases p with
  | zero => omega
  | succ p =>
    have ht := shift hf (x - p)
    rw [step, h, show (p:Int) + (x - p) = x from by omega] at ht
    have := sum_nonneg (f := fun y => f (y + (x-p))) (fun _ => hn _) p
    have := hn x
    omega

/- This weight depends only on the number of zero neighbors. It can also be
   expressed using only singleton and pair intersections. -/
def weight (n : Nat) : Int :=
  1 - (if n = 0 then 1 else 0) - (if n = 3 then 1 else 0) - 3*(if n = 4 then 1 else 0)

private theorem expand (a b c d : Nat) :
    weight (zbit a + zbit b + zbit c + zbit d) =
      let A : Int := zbit a
      let B : Int := zbit b
      let C : Int := zbit c
      let D : Int := zbit d
      A + B + C + D - (A*B + A*C + A*D + B*C + B*D + C*D) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    by_cases hc : c = 0 <;> by_cases hd : d = 0 <;>
    simp only [zbit, ha, hb, hc, hd, if_true, if_false] <;> decide

private theorem single {p : Nat} {g : Int → Nat} (hg : Periodic p g) (a : Nat) :
    total p (fun x => (zbit (g (x+a)) : Int)) =
    total p (fun x => (zbit (g (x-a)) : Int)) := by
  have hf : Periodic p (fun x => (zbit (g x) : Int)) := by intro x; dsimp only; rw [hg]
  simp only [Int.sub_eq_add_neg]
  exact (shift hf a).trans (shift hf (-(a:Int))).symm

private theorem pair {p : Nat} {g : Int → Nat} (hg : Periodic p g) (a b : Nat) :
    total p (fun x => (zbit (g (x+a)) : Int) * zbit (g (x+b))) =
    total p (fun x => (zbit (g (x-a)) : Int) * zbit (g (x-b))) := by
  have hf : Periodic p (fun x => (zbit (g (x-a)) : Int) * zbit (g (x-b))) := by
    intro x
    dsimp only
    rw [show x+p-a = x-a+p from by omega, show x+p-b = x-b+p from by omega, hg, hg]
  refine Eq.trans ?_ (shift hf ((a:Int)+b))
  apply congrArg (total p)
  funext x
  rw [show x+((a:Int)+b)-a = x+b from by omega,
      show x+((a:Int)+b)-b = x+a from by omega, Int.mul_comm]

private theorem weight_eq {p : Nat} {g : Int → Nat} (hg : Periodic p g) (s : Steps) :
    total p (fun x => weight (plus s g x)) =
    total p (fun x => weight (minus s g x)) := by
  simp only [plus, minus, expand, sum_sub, sum_add, single hg, pair hg]

private theorem counts {p : Nat} {g : Int → Nat} (hg : Periodic p g) (s : Steps) :
    count p (minus s g) 3 - count p (plus s g) 3 =
      count p (plus s g) 0 - count p (minus s g) 0 +
      3 * (count p (plus s g) 4 - count p (minus s g) 4) := by
  have he := weight_eq hg s
  simp only [weight, sum_sub, sum_triple] at he
  unfold count
  omega

private theorem plus_zero {s : Steps} {g : Int → Nat} {x : Int} :
    plus s g x = 0 ↔ ∀ u, s.Has u → g (x+u) ≠ 0 := by
  simp only [plus, zbit, Steps.Has]
  grind (splits := 25)

private theorem minus_zero {s : Steps} {g : Int → Nat} {x : Int} :
    minus s g x = 0 ↔ ∀ u, s.Has u → g (x-u) ≠ 0 := by
  simp only [minus, zbit, Steps.Has]
  grind (splits := 25)

private theorem plus_all {s : Steps} {g : Int → Nat} {x : Int} :
    plus s g x = 4 ↔ ∀ u, s.Has u → g (x+u) = 0 := by
  simp only [plus, zbit, Steps.Has]
  grind (splits := 25)

private theorem minus_all {s : Steps} {g : Int → Nat} {x : Int} :
    minus s g x = 4 ↔ ∀ u, s.Has u → g (x-u) = 0 := by
  simp only [minus, zbit, Steps.Has]
  grind (splits := 25)

theorem forward_exclusion {s : Steps} {g : Int → Nat} (hr : ZeroRule s g)
    (x : Int) (h : g x = 0) : plus s g x = 0 := by
  apply plus_zero.mpr
  intro u hu he
  have hc := minus_zero.mp ((hr _).mp he) u hu
  rw [Int.add_sub_cancel] at hc
  exact hc h

theorem all_backward {s : Steps} {g : Int → Nat} (hr : ZeroRule s g)
    (x : Int) (h : minus s g x = 4) : plus s g x = 4 := by
  apply plus_all.mpr
  intro u hu
  apply (hr _).mpr
  apply minus_zero.mpr
  intro v hv
  have h0 := minus_all.mp h v hv
  have hne := plus_zero.mp (forward_exclusion hr _ h0) u hu
  rw [show x+(u:Int)-v = x-v+u from by omega]
  exact hne

theorem all_forward {s : Steps} {g : Int → Nat} (hr : ZeroRule s g)
    (hz : ∀ x, g x = 0 ↔ plus s g x = 0)
    (x : Int) (h : plus s g x = 4) : minus s g x = 4 := by
  apply minus_all.mpr
  intro u hu
  apply (hz _).mpr
  apply plus_zero.mpr
  intro v hv
  have h0 := plus_all.mp h v hv
  have hne := minus_zero.mp ((hr _).mp h0) u hu
  rw [show x-(u:Int)+v = x+v-u from by omega]
  exact hne

private theorem diff0 {s : Steps} {g : Int → Nat} (hr : ZeroRule s g) (p : Nat) :
    count p (plus s g) 0 - count p (minus s g) 0 =
    total p (fun x => if plus s g x = 0 ∧ g x ≠ 0 then 1 else 0) := by
  unfold count
  rw [← sum_sub]
  apply congrArg (total p)
  funext x
  have h1 := hr x
  have h2 := forward_exclusion hr x
  grind

private theorem diff4 {s : Steps} {g : Int → Nat} (hr : ZeroRule s g) (p : Nat) :
    count p (plus s g) 4 - count p (minus s g) 4 =
    total p (fun x => if plus s g x = 4 ∧ minus s g x ≠ 4 then 1 else 0) := by
  unfold count
  rw [← sum_sub]
  apply congrArg (total p)
  funext x
  have h1 := all_backward hr x
  grind

end Balance

open Balance

theorem balance : BalanceClaim := by
  intro s g p hp hg hr
  dsimp only
  have hcount := counts hg s
  rw [diff0 hr, diff4 hr] at hcount
  refine ⟨all_backward hr, forward_exclusion hr, hcount, ?_⟩
  let H : Int → Int := fun x => if plus s g x = 0 ∧ g x ≠ 0 then 1 else 0
  let E : Int → Int := fun x => if plus s g x = 4 ∧ minus s g x ≠ 4 then 1 else 0
  change count p (minus s g) 3 - count p (plus s g) 3 = total p H + 3 * total p E at hcount
  constructor
  · intro heq
    have hH : ∀ x, 0 ≤ H x := by intro x; unfold H; split <;> omega
    have hE : ∀ x, 0 ≤ E x := by intro x; unfold E; split <;> omega
    have hper : Periodic p H := by
      intro x
      unfold H plus
      simp only [Int.add_right_comm x (p:Int), hg _]
    have nh := sum_nonneg hH p
    have ne := sum_nonneg hE p
    intro x
    refine ⟨forward_exclusion hr x, ?_⟩
    have hh := vanish hp hper hH (by omega) x
    unfold H at hh
    grind
  · intro hz
    have hh : H = fun _ => 0 := by
      funext x
      have h := hz x
      unfold H
      grind
    have he : E = fun _ => 0 := by
      funext x
      have h := all_forward hr hz x
      unfold E
      grind
    have hn : ∀ n, total n (fun _ => 0) = 0 := by
      intro n
      induction n with
      | zero => simp [total]
      | succ n ih => rw [step, ih]; omega
    rw [hh, he, hn] at hcount
    omega

end FourMove
