import PlusFour.Coordinates
import PlusFour.Jet
import Mathlib.Algebra.Module.End
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Module.Pi

/-!
# The 23 ordinary rows

The operator is a sum of H₀ and a product A E. The three commuting
operators are recorded as lists of integer-weighted translations.
-/
set_option autoImplicit false
namespace PlusFour
open Finset

abbrev Form := List (ℤ × Expo)
abbrev Func := Expo → ℤ
abbrev Op := Module.End ℤ Func

def translate (v : Expo) : Op where
  toFun f e := f (e+v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def act : Form → Op
  | [] => 0
  | x::xs => x.1 • translate x.2 + act xs

def crossForm (L M : Form) : Form :=
  L.flatMap fun a => M.map fun b => (a.1*b.1, a.2+b.2)

def liftForm (x : ℤ × Expo) : Atom := ⟨x.1,prefixW ([],[]) x.2⟩

@[simp] lemma act_nil (f : Func) (e : Expo) : act [] f e = 0 := rfl

@[simp] lemma act_cons (x : ℤ × Expo) (L : Form) (f : Func) (e : Expo) :
    act (x::L) f e = x.1 * f (e+x.2) + act L f e := rfl

lemma act_def (L : Form) (f : Func) (e : Expo) :
    act L f e = (L.map (fun a => a.1 * f (e+a.2))).sum := by
  induction L <;> simp_all

lemma act_shift (L : Form) (v : Expo) (f : Func) (e : Expo) :
    act L (translate v f) e = act L f (e+v) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [act_cons,act_cons,ih]
    change x.1*f (e+x.2+v) + _ = _
    rw [add_right_comm e]

lemma act_comm (L M : Form) : Commute (act L) (act M) := by
  induction M with
  | nil => exact Commute.zero_right _
  | cons x M ih =>
    rw [act]
    apply Commute.add_right _ ih
    ext f e
    simp only [Module.End.mul_apply,LinearMap.smul_apply,map_smul,Pi.smul_apply,act_shift]
    rfl

lemma act_append (L M : Form) : act (L ++ M) = act L + act M := by
  induction L <;> simp_all [act,add_assoc]

lemma act_cross (L M : Form) : act (crossForm L M) = act L * act M := by
  induction L with
  | nil => simp [crossForm,act]
  | cons x L ih =>
    rw [crossForm,List.flatMap_cons,act_append,← crossForm,ih]
    ext f e
    simp only [LinearMap.add_apply,Pi.add_apply,Module.End.mul_apply,act_cons]
    rw [act_def,act_def M,← List.sum_map_mul_left,List.map_map]
    simp only [Function.comp_def,mul_assoc,add_assoc]

def Y (i : Fin 7) : Expo := unitE (left i)
def Z (i : Fin 7) : Expo := unitE (right i)

def H₀ : Form := [(-24,0),(2,Y 1+Z 1),(2,Y 2+Z 2),(2,Y 3+Z 3),
  (2,Y 4+Z 4),(2,Y 5+Z 5),(2,Y 6+Z 6)]

def A : Form := [(6,Y 0),(-1,Y 1+Y 2),(1,Y 3+Y 4),(-1,Y 5+Y 6)]
def E : Form := [(1,Z 0),(1,Z 1+Z 2),(-1,Z 3+Z 4),(1,Z 5+Z 6)]

def plain : Form := crossForm A E ++ H₀

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma plain_eq : Hrows.Perm (plain.map liftForm) := by decide +kernel

lemma run_plain (L : Form) (n : ℕ) (e : Expo) :
    run (L.map liftForm) n (prefixW ([],[]) e) = (act L ^ n) base e := by
  induction n generalizing e with
  | zero =>
    rw [run, pow_zero, Module.End.one_apply]
    simp only [value,prefixW,show ferm [] [] = 1 by decide,one_mul,base]
  | succ n ih =>
    rw [run,pow_succ',Module.End.mul_apply,act_def,List.map_map]
    apply congrArg List.sum
    refine List.map_congr_left fun x _ => ?_
    exact congrArg (x.1*·) (ih (e+x.2))

def moment (i j k : ℕ) : Func := (act A ^ j * act E ^ k * act H₀ ^ i) base

theorem free_moment (n : ℕ) (e : Expo) :
    freeRun n e = ∑ k ∈ range (n+1), (n.choose k : ℤ) * moment (n-k) k k e := by
  have hc := (act_comm A H₀).mul_left (act_comm E H₀)
  rw [freeRun,run_perm plain_eq,run_plain,plain,act_append,act_cross,hc.add_pow]
  rw [LinearMap.sum_apply,Finset.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [(act_comm A E).mul_pow,Module.End.mul_apply,Module.End.natCast_apply,
    map_nsmul,Pi.smul_apply,nsmul_eq_mul]
  rfl

end PlusFour
