import PlusFour.Canonical
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Algebra.Order.Sub.Basic

/-!
# Ordinary exponents and the factorial contraction

The seven variables on each side are the full subset, followed by the
pairs 01,23,02,13,03,12. Adjacent pairs of variables are complementary.
-/
set_option autoImplicit false
namespace PlusFour
open scoped Nat

abbrev Var := Bool × Fin 7
def left (i : Fin 7) : Var := (false,i)
def right (i : Fin 7) : Var := (true,i)
def dualV (p : Var) : Var := (!p.1,p.2)
def mate (i : Fin 7) : Fin 7 := ![0,2,1,4,3,6,5] i
def phase (i : Fin 7) : ℤ := ![0,1,1,-1,-1,1,1] i

@[simp] lemma mate_mate (i : Fin 7) : mate (mate i) = i := by revert i; decide +kernel
@[simp] lemma phase_mate (i : Fin 7) : phase (mate i) = phase i := by revert i; decide +kernel
@[simp] lemma mate_zero (i : Fin 7) : mate i = 0 ↔ i = 0 := by revert i; decide +kernel
lemma phase_sq (i : Fin 7) (h : i ≠ 0) : phase i * phase i = 1 := by revert h i; decide +kernel

def pick (i : Fin 7) (a : Seven) : ℕ :=
  ![a.1, a.2.1.1, a.2.1.2, a.2.2.1.1, a.2.2.1.2, a.2.2.2.1, a.2.2.2.2] i

def basis (i : Fin 7) : Seven :=
  ![(1,(0,0),(0,0),(0,0)),(0,(1,0),(0,0),(0,0)),(0,(0,1),(0,0),(0,0)),
    (0,(0,0),(1,0),(0,0)),(0,(0,0),(0,1),(0,0)),
    (0,(0,0),(0,0),(1,0)),(0,(0,0),(0,0),(0,1))] i

def power (p : Var) (e : Expo) : ℕ := pick p.2 (if p.1 then e.2 else e.1)
def unitE (p : Var) : Expo := if p.1 then (0,basis p.2) else (basis p.2,0)

@[simp] lemma power_zero (p : Var) : power p 0 = 0 := by revert p; decide +kernel

@[simp] lemma power_unit (p q : Var) : power p (unitE q) = if p = q then 1 else 0 := by
  revert p q
  decide +kernel

lemma pick_add (i : Fin 7) (u v : Seven) : pick i (u+v) = pick i u + pick i v := by
  fin_cases i <;> rfl

lemma pick_sub (i : Fin 7) (u v : Seven) : pick i (u-v) = pick i u - pick i v := by
  fin_cases i <;> rfl

@[simp] lemma power_add (p : Var) (e v : Expo) :
    power p (e+v) = power p e + power p v := by
  rcases p with ⟨b,i⟩
  cases b <;> simp [power,pick_add]

@[simp] lemma power_sub (p : Var) (e v : Expo) :
    power p (e-v) = power p e - power p v := by
  rcases p with ⟨b,i⟩
  cases b <;> simp [power,pick_sub]

lemma eq_powers {e v : Expo} (h : ∀ p, power p e = power p v) : e = v := by
  have hi (u w : Seven) (hh : ∀ i, pick i u = pick i w) : u = w := by
    ext
    · exact hh 0
    · exact hh 1
    · exact hh 2
    · exact hh 3
    · exact hh 4
    · exact hh 5
    · exact hh 6
  exact Prod.ext (hi _ _ fun i => h (left i)) (hi _ _ fun i => h (right i))

lemma drop_add (p : Var) (e v : Expo) (he : 0 < power p e) :
    (e+v)-unitE p = (e-unitE p)+v := by
  apply eq_powers
  intro q
  simp only [power_sub,power_add,power_unit]
  by_cases h : q = p
  · subst q; simp; omega
  · simp [h]

lemma drop_unit (p : Var) (e : Expo) : e + unitE p - unitE p = e := by
  apply eq_powers
  intro q
  simp

lemma restore (p : Var) (e : Expo) (he : 0 < power p e) :
    (e-unitE p)+unitE p = e := by
  apply eq_powers
  intro q
  by_cases h : q = p
  · subst q; simp; omega
  · simp [h]

lemma multi_step (a : Seven) (i : Fin 7) :
    multi (a + basis i) = (pick i a + 1) * multi a := by
  fin_cases i <;>
    simp [multi, basis, pick, Nat.factorial_succ] <;> ring

def base (e : Expo) : ℤ := ordinary e.1 e.2

lemma pair_step (u v : Seven) (i : Fin 7) :
    ordinary (u + basis i) v = pick i v * ordinary u (v - basis i) := by
  by_cases h : u + basis i = v
  · subst v
    have he : u + basis i - basis i = u :=
      congrArg Prod.fst (drop_unit (left i) (u,0))
    have hb : pick i (basis i) = 1 :=
      (power_unit (left i) (left i)).trans (ite_eq_left rfl)
    simp [ordinary,he,pick_add,hb,multi_step]
  · by_cases hv : 0 < pick i v
    · have hn : u ≠ v - basis i := by
        intro hu
        apply h
        rw [hu]
        exact congrArg Prod.fst (restore (left i) (v,0) hv)
      simp [ordinary,h,hn]
    · simp [ordinary,h,show pick i v = 0 by omega]

lemma ordinary_comm (u v : Seven) : ordinary u v = ordinary v u := by
  by_cases h : u = v
  · rw [h]
  · simp [ordinary,h,Ne.symm h]

/-- The identity underlying the two-sided derivative rule. -/
theorem base_raise (p : Var) (e : Expo) :
    base (e+unitE p) = (power (dualV p) e : ℤ) * base (e-unitE (dualV p)) := by
  rcases p with ⟨b,i⟩
  cases b
  · change (ordinary (e.1+basis i) (e.2 + 0) : ℤ) =
      (pick i e.2 : ℤ) * (ordinary (e.1-0) (e.2-basis i) : ℤ)
    simp [pair_step]
  · change (ordinary (e.1+0) (e.2+basis i) : ℤ) =
      (pick i e.1 : ℤ) * (ordinary (e.1-basis i) (e.2-0) : ℤ)
    rw [ordinary_comm,ordinary_comm (e.1-basis i),pair_step]
    simp

end PlusFour
