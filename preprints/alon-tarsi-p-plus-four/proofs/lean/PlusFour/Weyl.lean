import PlusFour.Action
import Mathlib.Tactic.LinearCombination

/-!
# Factorial moments and differentiation

The raising operator minus the derivative in the dual variable kills
the base contraction. Its commutator with multiplication by a form is
multiplication by the corresponding derivative.
-/
set_option autoImplicit false
namespace PlusFour

def ann (p : Var) (f : Func) : Func := fun e =>
  f (e+unitE p) - (power (dualV p) e : ℤ) * f (e-unitE (dualV p))

lemma ann_base (p : Var) : ann p base = 0 := by
  funext e
  simp only [ann,base_raise,sub_self,Pi.zero_apply]

def diff (p : Var) : Form → Form
  | [] => []
  | t::L => if power p t.2 = 0 then diff p L
    else (t.1 * power p t.2, t.2 - unitE p) :: diff p L

lemma rule (p : Var) (e v : Expo) (f : Func) :
    (power p (e+v) : ℤ) * f (e+v-unitE p) =
      (power p e : ℤ)*f (e-unitE p+v) + (power p v : ℤ)*f (e+(v-unitE p)) := by
  rw [power_add,Nat.cast_add,add_mul]
  congr 1
  · by_cases h : power p e = 0
    · simp [h]
    · rw [drop_add _ _ _ (Nat.pos_of_ne_zero h)]
  · by_cases h : power p v = 0
    · simp [h]
    · rw [add_comm e v,drop_add _ _ _ (Nat.pos_of_ne_zero h),add_comm e]

lemma ann_act (p : Var) (L : Form) (f : Func) :
    ann p (act L f) = act L (ann p f) + act (diff (dualV p) L) f := by
  induction L with
  | nil => funext e; simp [ann,diff]
  | cons t L ih =>
    funext e
    have h := congrFun ih e
    simp only [ann,Pi.add_apply] at h
    simp only [ann, Pi.add_apply,act_cons, add_right_comm e (unitE p)]
    rw [diff]
    split_ifs with hz
    · have hr := rule (dualV p) e t.2 f
      rw [hz,Nat.cast_zero,zero_mul,add_zero] at hr
      rw [hr]
      linear_combination h
    · rw [act_cons,rule]
      linear_combination h

lemma op_swap (L M : Form) (n : ℕ) (f : Func) :
    (act L ^ n) (act M f) = act M ((act L ^ n) f) := by
  rw [← Module.End.mul_apply, ((act_comm L M).pow_left n).eq, Module.End.mul_apply]

lemma ann_pow (p : Var) (L : Form) (f : Func) (n : ℕ) :
    ann p ((act L ^ n) f) =
      (act L ^ n) (ann p f) + n • act (diff (dualV p) L) ((act L ^ (n-1)) f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_sub_one,pow_succ',Module.End.mul_apply,ann_act,ih,map_add,map_nsmul,
      Module.End.mul_apply,succ_nsmul,← add_assoc]
    congr 2
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.succ_sub_one,pow_succ',Module.End.mul_apply]
      rw [← Module.End.mul_apply, (act_comm _ _).eq, Module.End.mul_apply]

lemma moment_def (i j k : ℕ) :
    moment i j k = (act A ^ j) ((act E ^ k) ((act H₀ ^ i) base)) := rfl

lemma moment_i (i j k : ℕ) :
    moment (i+1) j k = act H₀ (moment i j k) := by
  rw [moment_def,moment_def,pow_succ' (act H₀),Module.End.mul_apply,op_swap,op_swap]

lemma moment_j (i j k : ℕ) :
    moment i (j+1) k = act A (moment i j k) := by
  rw [moment_def,moment_def,pow_succ' (act A),Module.End.mul_apply]

lemma moment_k (i j k : ℕ) :
    moment i j (k+1) = act E (moment i j k) := by
  rw [moment_def,moment_def,pow_succ' (act E),Module.End.mul_apply,op_swap]

lemma ann_moment (p : Var) (i j k : ℕ) :
    ann p (moment i j k) =
      i • act (diff (dualV p) H₀) (moment (i-1) j k) +
      k • act (diff (dualV p) E) (moment i j (k-1)) +
      j • act (diff (dualV p) A) (moment i (j-1) k) := by
  simp only [moment_def,ann_pow,map_add,map_nsmul,ann_base,map_zero,zero_add,op_swap]

def oneForm (c : ℤ) (p : Var) : Form := [(c,unitE p)]

def dH (p : Var) : Form := if p.2 = 0 then [] else oneForm 2 p
def dA (p : Var) : Form := if p.1 then
    if p.2 = 0 then [(6,0)] else oneForm (-phase p.2) (left (mate p.2))
  else []
def dE (p : Var) : Form := if p.1 then [] else
    if p.2 = 0 then [(1,0)] else oneForm (phase p.2) (right (mate p.2))

set_option maxHeartbeats 1500000 in
lemma diff_forms (p : Var) :
    diff (dualV p) H₀ = dH p ∧ diff (dualV p) A = dA p ∧ diff (dualV p) E = dE p := by
  rcases p with ⟨b,i⟩
  cases b <;> fin_cases i <;> exact ⟨rfl,rfl,rfl⟩

theorem raw_parts (p : Var) (e : Expo) (i j k : ℕ) :
    moment i j k (e + unitE p) =
      (power (dualV p) e : ℤ) * moment i j k (e - unitE (dualV p)) +
      (i : ℤ) * act (dH p) (moment (i-1) j k) e +
      (k : ℤ) * act (dE p) (moment i j (k-1)) e +
      (j : ℤ) * act (dA p) (moment i (j-1) k) e := by
  have h := congrFun (ann_moment p i j k) e
  obtain ⟨hh,ha,he⟩ := diff_forms p
  simp only [hh,ha,he,ann,Pi.add_apply,Pi.smul_apply] at h
  simp only [nsmul_eq_mul] at h
  linear_combination h

end PlusFour
