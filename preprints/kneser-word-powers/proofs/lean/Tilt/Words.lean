import Tilt.Statement
import Mathlib.Order.PiLex
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
set_option autoImplicit false
noncomputable section
namespace Tilt
open Finset Equiv


abbrev Slot (I : Type) (a t : ℕ) := I ≃ Fin t × Fin a
abbrev Rot (a t : ℕ) := Fin t → Perm (Fin a)

variable {I : Type} [Fintype I] [DecidableEq I] {a t p : ℕ}



omit [DecidableEq I] in
@[simp] lemma mem_fiber {x : Word I a} {i : Fin a} {s : I} :
    s ∈ fiber x i ↔ x s = i := by simp [fiber]

def balanced (t : ℕ) (x : Word I a) : Prop := ∀ i, (fiber x i).card=t
instance (t : ℕ) : DecidablePred (balanced (I:=I) (a:=a) t) := fun _ => by
  unfold balanced
  infer_instance

def paint (e : Slot I a t) (σ : Rot a t) (s : I) := σ (e s).1 (e s).2

def eps (σ : Rot a t) : ℤ := ∏ j, (Perm.sign (σ j) : ℤ)

def vol (e : Slot I a t) (x : Word I a) : ℤ :=
  ∑ σ, if paint e σ=x then eps σ else 0

omit [Fintype I] [DecidableEq I] in
lemma paint_inj (e : Slot I a t) : Function.Injective (paint e) := by
  intro σ τ h
  funext j
  apply Equiv.ext
  intro i
  simpa [paint] using congrFun h (e.symm (j,i))

omit [DecidableEq I] in
lemma vol_paint (e : Slot I a t) (σ : Rot a t) : vol e (paint e σ) = eps σ := by
  simp [vol,(paint_inj e).eq_iff]

lemma vol_sum (e : Slot I a t) (G : Word I a → ℤ) :
    ∑ x, vol e x * G x = ∑ σ, eps σ * G (paint e σ) := by
  simp only [vol,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

omit [DecidableEq I] in
lemma paint_bal (e : Slot I a t) (σ : Rot a t) : balanced t (paint e σ) := by
  intro i
  trans #(univ : Finset (Fin t))
  · refine card_bij (fun s _ => (e s).1) (fun _ _ => mem_univ _) ?_ ?_
    · intro s hs u hu he
      apply e.injective
      refine Prod.ext he ((σ (e s).1).injective ?_)
      exact (mem_fiber.mp hs).trans (by rw [he]; exact (mem_fiber.mp hu).symm)
    · intro j _
      refine ⟨e.symm (j,(σ j).symm i),?_,?_⟩ <;> simp [paint]
  · simp

omit [DecidableEq I] in
lemma vol_supported (e : Slot I a t) {x : Word I a} (hx : vol e x ≠ 0) :
    ∃ σ, paint e σ=x := by
  by_contra! h
  exact hx (by simp [vol,h])

def slab (U : Finset I) (i j : Fin a) (w : Word I a) :=
  univ.filter fun x : Word I a =>
    (∀ s, s ∉ U → x s = w s) ∧ (∀ s ∈ U, x s=i ∨ x s=j)

def rule (p t : ℕ) (F : Word I a → ℤ) :=
  (∀ w, F w ≠ 0 → balanced t w) ∧
  ∀ (U : Finset I) (_ : U.card = t+1) (i j : Fin a) (_ : i < j) (w : Word I a),
    (p : ℤ) ∣ ∑ x ∈ slab U i j w, F x

lemma swap_sum (σ : Rot a t) (j : Fin t) (u v : Fin a) (ne : u ≠ v) :
    eps (Function.update σ j (σ j * Equiv.swap u v)) = -eps σ := by
  unfold eps
  rw [prod_eq_mul_prod_sdiff_singleton j _ (by simp),prod_eq_mul_prod_sdiff_singleton j
      (fun j => (Perm.sign (σ j) : ℤ)) (by simp)]
  rw [Function.update_self,map_mul,Perm.sign_swap ne]
  have hh : ∀ k ∈ (univ \ {j} : Finset (Fin t)), k ≠ j := by simp
  have e : ∀ k ∈ (univ \ {j} : Finset (Fin t)),
      (Function.update σ j (σ j * Equiv.swap u v)) k = σ k :=
    fun k hk => Function.update_of_ne (hh k hk) _ _
  simp
  exact prod_congr rfl (fun k hk => by rw [e k hk])
end Tilt
