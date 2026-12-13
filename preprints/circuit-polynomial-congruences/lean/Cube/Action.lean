import Cube.Operator
/-! Shift operators acting on sequences with values in any abelian group. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Cube
open Finset
open Polynomial
variable {p k j n m s : ℕ}
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
variable {f : ℕ → M} {g : ℕ → N} {a b : ℤ[X]}

def shift (M : Type) [AddCommGroup M] : Module.End ℤ (ℕ → M) where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def act (a : ℤ[X]) (f : ℕ → M) : ℕ → M :=
  aeval (shift M - 1) a f

lemma act_one (f : ℕ → M) : act 1 f=f := by
  rw [act,_root_.map_one,Module.End.one_apply]

lemma act_C (c : ℤ) (f : ℕ → M) : act (C c) f=c • f := by
  rw [act,aeval_C,Module.algebraMap_end_apply]

lemma act_add (a b : ℤ[X]) (f : ℕ → M) : act (a+b) f=act a f + act b f := by
  unfold act
  rw [_root_.map_add,LinearMap.add_apply]

lemma act_sub (a b : ℤ[X]) (f : ℕ → M) : act (a-b) f=act a f - act b f := by
  unfold act
  rw [_root_.map_sub,LinearMap.sub_apply]

lemma act_mul (a b : ℤ[X]) (f : ℕ → M) : act (a*b) f = act a (act b f) := by
  unfold act
  rw [_root_.map_mul,Module.End.mul_apply]

lemma act_sum {I : Type} (t : Finset I) (P : I → ℤ[X]) (f : ℕ → M) :
    act (∑ i ∈ t, P i) f = ∑ i ∈ t, act (P i) f := by
  unfold act
  rw [_root_.map_sum,LinearMap.sum_apply]

lemma act_zero (a : ℤ[X]) : act a (0 : ℕ → M) = 0 :=
  _root_.map_zero _

lemma act_X (f : ℕ → M) (n : ℕ) : act X f n = f (n+1) - f n := by
  rw [act,aeval_X]
  rfl

lemma act_X_const (v : M) : act X (fun _ => v) = 0 := by
  funext n
  rw [act_X,sub_self]
  rfl

lemma act_E (p : ℕ) (f : ℕ → M) (n : ℕ) : act ((X+1)^p) f n = f (n+p) := by
  induction p generalizing n with
  | zero => rw [pow_zero,act_one,Nat.add_zero]
  | succ p ih =>
    rw [pow_succ',act_mul,act_add,Pi.add_apply,act_X,act_one,sub_add_cancel,ih]
    congr 1
    omega

lemma act_A (p : ℕ) (f : ℕ → M) (n : ℕ) : act (A p) f n = f (n+p)-f n := by
  rw [A,act_sub,Pi.sub_apply,act_E,act_one]

lemma act_kill (h : act a f = 0) (hd : a ∣ b) : act b f = 0 := by
  obtain ⟨c,rfl⟩ := hd
  rw [mul_comm,act_mul,h,act_zero]

lemma act_congr (h : act a f = 0) {b c : ℤ[X]} (hd : a ∣ b-c) : act b f = act c f := by
  have he := act_kill h hd
  rwa [act_sub,sub_eq_zero] at he

lemma act_power (a : ℤ[X]) (f : ℕ → M) (k : ℕ) :
    act (a^(k+1)) f = act a (act (a^k) f) := by
  rw [pow_succ',act_mul]

lemma act_map (π : M →+ N) (a : ℤ[X]) (f : ℕ → M) :
    π ∘ act a f = act a (π ∘ f) := by
  have sx (k : ℕ) : π ∘ act (X^k) f = act (X^k) (π ∘ f) := by
    induction k with
    | zero => rw [pow_zero,act_one,act_one]
    | succ k ih =>
      rw [act_power,act_power,← ih]
      funext n
      rw [Function.comp_apply,act_X,act_X,map_sub]
      rfl
  induction a using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [act_add,act_add,← ha,← hb]
    funext n
    exact _root_.map_add π _ _
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial,act_mul,act_mul,act_C,act_C,← sx]
    funext n
    exact map_zsmul π _ _

end Cube
