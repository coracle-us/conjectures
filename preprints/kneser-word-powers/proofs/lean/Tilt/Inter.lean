import Tilt.Good
set_option autoImplicit false
noncomputable section
namespace Tilt
open Finset Equiv

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq A] [DecidableEq B] {a t p : ℕ}


def alt (e : A ⊕ B ≃ I) (d : Slot A (a+1) t)
    (F : Word I (a+1) → ℤ) (v : Word B a) : ℤ :=
  ∑ σ, eps σ * F (join e (paint d σ) v)

def amp (e : A ⊕ B ≃ I) (d : Slot A (a+1) t)
    (F : Word I (a+1) → ℤ) (v : Word B a) (y : Word I (a+1)) : ℤ :=
  ∑ σ, eps σ * (if follow t (join e (paint d σ) v) y then F y else 0)

omit [DecidableEq I] [DecidableEq B] in
lemma bad_amp (e : A ⊕ B ≃ I) (d : Slot A (a+1) t)
    (F : Word I (a+1) → ℤ) (v : Word B a) (y : Word I (a+1))
    (h : y ∉ Set.range (pad e d)) : amp e d F v y = 0 := by
  by_cases hy : valid t y
  case neg => simp [amp,follow,hy]
  have hq : ¬ ∀ i j, (d i).1 = (d j).1 → y (e (.inl i)) = y (e (.inl j)) → i = j :=
    fun hi => h (pad_range e d hy hi)
  push Not at hq
  obtain ⟨i,j,hd,he,ne⟩ := hq
  have u : (d i).2 ≠ (d j).2 := fun g => ne (d.injective (Prod.ext hd g))
  unfold amp
  refine sum_involution (fun σ _ => twist d i j σ) ?_ ?_ (fun _ _ => mem_univ _)
    (fun σ _ => twist_twice d i j σ)
  · intro σ _
    have iff : align (join e (paint d (twist d i j σ)) v) y ↔
        align (join e (paint d σ) v) y :=
      ⟨fun g => by simpa [twist_twice] using same_align hd he g,same_align hd he⟩
    simp only [follow,iff,show eps (twist d i j σ) = -eps σ from swap_sum _ _ _ _ u]
    rw [neg_mul,add_neg_cancel]
  · intro σ _ _ eq
    have hu : σ (d i).1 * Equiv.swap (d i).2 (d j).2 = σ (d i).1 := by
      simpa only [twist,Function.update_self] using congrFun eq (d i).1
    have hw := DFunLike.congr_fun hu (d i).2
    rw [Perm.mul_apply,Equiv.swap_apply_left] at hw
    exact u ((σ _).injective hw).symm

omit [DecidableEq I] [DecidableEq A] [DecidableEq B] in
lemma good_amp (e : A ⊕ B ≃ I) (d : Slot A (a+1) t)
    (F : Word I (a+1) → ℤ) (v w : Word B a) (τ : Rot (a+1) t) :
    amp e d F v (pad e d (τ,w)) = eps (turn τ) *
      (if follow t v w then F (join e (paint d τ) w) else 0) := by
  unfold amp pad
  simp only [pad_follow]
  rw [sum_eq_single (turn τ)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma intertwine (e : A ⊕ B ≃ I) (d : Slot A (a+1) t)
    (F : Word I (a+1) → ℤ) (v : Word B a) :
    alt e d (trans t F) v = trans t (alt e d F) v := by
  have hs : alt e d (trans t F) v = sign (a+1) t * ∑ y, amp e d F v y := by
    simp only [alt,trans,amp,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hs,← Fintype.sum_of_injective (pad e d) (pad_inj e d)
    (fun c => amp e d F v (pad e d c)) _ (bad_amp e d F v) (fun _ => rfl),
    Fintype.sum_prod_type,sum_comm]
  simp only [trans,good_amp,mul_sum,alt]
  apply sum_congr rfl
  intro w _
  by_cases h : follow t v w
  · simp only [h,ite_true,mul_sum,←mul_assoc,turn_sign]
  · simp [h]

lemma intertwine_err (e : A ⊕ B ≃ I) (d : Slot A (a+1) t)
    (F : Word I (a+1) → ℤ) (m : ℕ) :
    alt e d (err t F m) = err t (alt e d F) m := by
  induction m with
  | zero =>
    funext v
    simp only [err,←intertwine,alt,mul_sub,sum_sub_distrib]
  | succ m ih =>
    funext v
    rw [err,intertwine,ih,err]
end Tilt
