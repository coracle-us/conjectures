import Tilt.Words
set_option autoImplicit false
noncomputable section
namespace Tilt
open Finset Equiv

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq A] [DecidableEq B] {a t p : ℕ}


def err (t : ℕ) (F : Word I a → ℤ) : ℕ → Word I a → ℤ
  | 0 => fun x => trans t F x - F x
  | m+1 => trans t (err t F m)


def join (e : A ⊕ B ≃ I) (u : Word A (a+1)) (v : Word B a) (s : I) : Fin (a+1) :=
  Sum.elim u (fun b => (v b).castSucc) (e.symm s)

omit [Fintype I] [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq A] [DecidableEq B] in
@[simp] lemma join_left (e : A ⊕ B ≃ I) (u : Word A (a+1)) (v : Word B a) (s : A) :
    join e u v (e (.inl s)) = u s := by simp [join]

omit [Fintype I] [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq A] [DecidableEq B] in
@[simp] lemma join_right (e : A ⊕ B ≃ I) (u : Word A (a+1)) (v : Word B a) (s : B) :
    join e u v (e (.inr s)) = (v s).castSucc := by simp [join]

omit [Fintype I] [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq A] [DecidableEq B] in
lemma join_inj (e : A ⊕ B ≃ I) {u w : Word A (a+1)} {v z : Word B a}
    (h : join e u v = join e w z) : u = w ∧ v = z := by
  constructor <;> funext s
  · simpa using congrFun h (e (.inl s))
  · simpa using congrFun h (e (.inr s))

omit [DecidableEq I] [DecidableEq A] [DecidableEq B] in
lemma fiber_split (e : A ⊕ B ≃ I) (x : Word I a) (i : Fin a) :
    #(fiber x i) = #(fiber (fun s => x (e (.inl s))) i)
      + #(fiber (fun s => x (e (.inr s))) i) := by
  simp only [fiber,card_filter]
  rw [←e.sum_comp (fun s => if x s=i then (1 : ℕ) else 0),Fintype.sum_sum_type]

omit [DecidableEq I] [DecidableEq A] [DecidableEq B] in
lemma low_count (e : A ⊕ B ≃ I) (u : Word A (a+1)) (v : Word B a) (i : Fin a) :
    #(fiber (join e u v) i.castSucc) = #(fiber u i.castSucc)+#(fiber v i) := by
  rw [fiber_split e]
  simp [fiber]

omit [DecidableEq I] [DecidableEq A] [DecidableEq B] in
lemma high_count (e : A ⊕ B ≃ I) (u : Word A (a+1)) (v : Word B a) :
    #(fiber (join e u v) (Fin.last a)) = #(fiber u (Fin.last a)) := by
  rw [fiber_split e]
  simp [fiber,Fin.castSucc_ne_last]

omit [DecidableEq I] [DecidableEq A] [DecidableEq B] in
lemma step_count (i : Fin a) : (a+1-i.castSucc.val)*t = t+(a-i.val)*t := by
  rw [show a+1-i.castSucc.val = 1+(a-i.val) by simp only [Fin.val_castSucc]; omega,add_mul,one_mul]

omit [DecidableEq I] [DecidableEq A] [DecidableEq B] in
lemma join_valid (e : A ⊕ B ≃ I) {u : Word A (a+1)} {v : Word B a}
    (hu : balanced t u) : valid t (join e u v) ↔ valid t v := by
  constructor
  · intro h i
    have hh := h i.castSucc
    rw [low_count,hu,step_count] at hh
    exact Nat.add_left_cancel hh
  · intro h i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [high_count,hu]; simp
    · rw [low_count,hu,h,step_count]

omit [DecidableEq I] [DecidableEq A] [DecidableEq B] in
lemma join_balanced (e : A ⊕ B ≃ I) {u : Word A (a+1)} {v : Word B a}
    (hv : valid t v) : valid t (join e u v) ↔ balanced t u := by
  refine ⟨fun h i => ?_,fun hu => (join_valid e hu).2 hv⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [high_count] using h (Fin.last a)
  · have hh := h j.castSucc
    rw [low_count,hv,step_count] at hh
    exact Nat.add_right_cancel hh
end Tilt
