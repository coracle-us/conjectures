import Tilt.Split
import Mathlib.GroupTheory.Perm.Fin
set_option autoImplicit false
noncomputable section
namespace Tilt
open Finset Equiv

variable {I : Type} [Fintype I] [DecidableEq I] {a t p : ℕ}


def turn (τ : Rot (a+1) t) : Rot (a+1) t := fun j => finRotate (a+1) * τ j

lemma turn_sign (τ : Rot (a+1) t) : sign (a+1) t * eps (turn τ) = sign a t * eps τ := by
  have h : eps (turn τ) = (-1:ℤ)^(a*t) * eps τ := by
    simp [eps,turn,map_mul,sign_finRotate,prod_mul_distrib,pow_mul]
  rw [h,sign,sign,Nat.choose_succ_succ,Nat.choose_one_right,mul_add,pow_add,mul_comm t a]
  rw [show (-1 : ℤ) ^ (a*t) * (-1)^ (t*a.choose 2) * ((-1)^ (a*t) * eps τ) =
    ((-1 : ℤ)^(a*t) * (-1)^ (a*t)) * (-1)^(t*a.choose 2) * eps τ by ring]
  simp [←mul_pow]

omit [Fintype I] [DecidableEq I] in
lemma paint_perm (e : Slot I a t) (u : Word I a)
    (h : ∀ i j, (e i).1 = (e j).1 → u i = u j → i = j) :
    ∃ τ : Rot a t, paint e τ = u := by
  let f (j : Fin t) (c : Fin a) := u (e.symm (j,c))
  have inj (j : Fin t) : Function.Injective (f j) := by
    intro i k hik
    have g := h (e.symm (j,i)) (e.symm (j,k)) (by simp) hik
    simpa using congrArg Prod.snd (e.symm.injective g)
  exact ⟨fun j => Equiv.ofBijective (f j) (inj j).bijective_of_finite,
    funext fun s => by simp [paint,ofBijective,f]⟩

omit [Fintype I] [DecidableEq I] in
lemma turn_align (e : Slot I (a+1) t) (σ τ : Rot (a+1) t) :
    align (paint e σ) (paint e τ) ↔ σ = turn τ := by
  constructor
  · intro h
    funext j
    have hc (k : Fin (a+1)) (hk : σ j k ≠ 0) :
        σ j k = finRotate (a+1) (τ j k) := by
      have he := h (e.symm (j,k))
      simp only [paint,e.apply_symm_apply] at he
      have hx := he.resolve_left (fun hv => hk (Fin.ext hv))
      have lt : (τ j k).val < a := by omega
      exact (Fin.ext hx).trans (finRotate_of_lt lt).symm
    apply Equiv.ext
    intro k
    change σ j k = finRotate (a+1) (τ j k)
    by_cases hk : σ j k ≠ 0
    · exact hc k hk
    have he := not_not.mp hk
    let u := (σ j).symm (finRotate (a+1) (τ j k))
    have hu : σ j u = finRotate (a+1) (τ j k) := (σ j).apply_symm_apply _
    by_contra hh
    have hne : σ j u ≠ 0 := fun g => hh (he.trans (g.symm.trans hu))
    have hu' := (τ j).injective ((finRotate _).injective ((hc u hne).symm.trans hu))
    exact hh (hu' ▸ hu)
  · rintro rfl i
    change (finRotate (a+1) (paint e τ i)).val = 0 ∨
      (finRotate (a+1) (paint e τ i)).val = (paint e τ i).val + 1
    generalize paint e τ i = k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp
    · right
      exact congrArg Fin.val (finRotate_of_lt j.isLt)
end Tilt
