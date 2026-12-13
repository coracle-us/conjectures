import Tilt.Turn
import Tilt.Antisym
set_option autoImplicit false
noncomputable section
namespace Tilt
open Finset Equiv

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq A] [DecidableEq B] {a t p : ℕ}


def pad (e : A ⊕ B ≃ I) (d : Slot A (a+1) t)
    (c : Rot (a+1) t × Word B a) := join e (paint d c.1) c.2

omit [Fintype I] [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq A] [DecidableEq B] in
lemma pad_inj (e : A ⊕ B ≃ I) (d : Slot A (a+1) t) : Function.Injective (pad e d) := by
  intro c b h
  exact Prod.ext (paint_inj d (join_inj e h).1) (join_inj e h).2

omit [Fintype I] [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq A] [DecidableEq B] in
lemma align_split (e : A ⊕ B ≃ I) (u : Word A (a+1)) (v : Word B a) (y : Word I (a+1)) :
    align (join e u v) y ↔ align u (fun s => y (e (.inl s))) ∧
    ∀ b, (v b).val=0 ∨ (v b).val = (y (e (.inr b))).val+1 := by
  constructor
  · intro h
    exact ⟨fun s => by simpa using h (e (.inl s)),fun b => by simpa using h (e (.inr b))⟩
  · rintro ⟨h,g⟩ i
    obtain ⟨s,rfl⟩ := e.surjective i
    cases s with
    | inl b => simpa using h b
    | inr b => simpa using g b

omit [DecidableEq I] [DecidableEq A] [DecidableEq B] in
lemma pad_follow (e : A ⊕ B ≃ I) (d : Slot A (a+1) t) (σ τ : Rot (a+1) t)
    (v w : Word B a) :
    follow t (join e (paint d σ) v) (join e (paint d τ) w) ↔
      σ = turn τ ∧ follow t v w := by
  rw [follow,align_split,join_valid e (paint_bal d τ)]
  simp only [join_left,join_right,turn_align,Fin.val_castSucc,follow]
  exact and_left_comm

omit [DecidableEq I] [DecidableEq A] [DecidableEq B] in
lemma pad_range (e : A ⊕ B ≃ I) (d : Slot A (a+1) t) {y : Word I (a+1)}
    (hy : valid t y)
    (hi : ∀ i j, (d i).1 = (d j).1 → y (e (.inl i)) = y (e (.inl j)) → i = j) :
    y ∈ Set.range (pad e d) := by
  obtain ⟨τ,hτ⟩ := paint_perm d (fun i => y (e (.inl i))) hi
  have h := hy (Fin.last a)
  rw [fiber_split e,←hτ,paint_bal d τ] at h
  simp only [Fin.val_last,Nat.add_sub_cancel_left,one_mul] at h
  have he : fiber (fun b => y (e (.inr b))) (Fin.last a) = ∅ := card_eq_zero.mp (by omega)
  have ht (b : B) : ∃ i : Fin a, i.castSucc = y (e (.inr b)) := by
    apply Fin.eq_castSucc_of_ne_last
    intro hh
    have hm : b ∈ fiber (fun b => y (e (.inr b))) (Fin.last a) := mem_fiber.mpr hh
    simp [he] at hm
  choose w hw using ht
  refine ⟨(τ,w),?_⟩
  funext i
  obtain ⟨s,rfl⟩ := e.surjective i
  cases s with
  | inl b => simp [pad,hτ]
  | inr b => simp [pad,hw]

omit [Fintype I] [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq B] in
lemma same_align {u v : A} {e : A ⊕ B ≃ I} {d : Slot A (a+1) t} {y : Word I (a+1)}
    (hd : (d u).1=(d v).1) (he : y (e (.inl u)) = y (e (.inl v)))
    {σ : Rot (a+1) t} {w : Word B a} (h : align (join e (paint d σ) w) y) :
    align (join e (paint d (twist d u v σ)) w) y := by
  rw [align_split] at h ⊢
  refine ⟨?_,h.2⟩
  intro i
  rw [paint_twist d hd]
  have hv := h.1 (Equiv.swap u v i)
  by_cases h' : i=u
  · subst i; simpa [he] using hv
  by_cases h'' : i=v
  · subst i; simpa [he] using hv
  simpa [Equiv.swap_apply_of_ne_of_ne h' h''] using hv
end Tilt
