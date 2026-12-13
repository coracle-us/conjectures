import Cumulants.Higher
/-! A recursive denominator-free statement for the cube of any dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Cumulants
open Finset
variable {R : Type} [CommRing R]
open Ring (inverse)
variable {p k n u v s t : ℕ} {A f g : ℕ → R} {β c : R}

variable {S : Type} [CommRing S]

def push (P : ℕ → S × S) (u b : ℕ) : S × S :=
  ((P (b+u)).1 * (P b).2,(P (b+u)).2 * (P b).1)

def products (P : ℕ → S × S) : List (ℕ × ℕ) → ℕ → S × S
  | [] => P
  | x :: l => products (push P x.1) l

def parity (F : ℕ → S) (l : List (ℕ × ℕ)) (b : ℕ) := products (fun j => (F j,1)) l b

def represents (φ : S →+* R) (P : ℕ → S × S) (f : ℕ → R) :=
  ∀ b, IsUnit (φ (P b).2) ∧ φ (P b).1 = f b * φ (P b).2

variable {φ : S →+* R} {P : ℕ → S × S} {F : ℕ → S}

lemma represents.push (h : represents φ P f) (hf : ∀ b, IsUnit (f b)) (u : ℕ) :
    represents φ (Cumulants.push P u) (mDiff u f) := by
  intro b
  obtain ⟨ha,h₁⟩ := h b
  obtain ⟨hb,h₂⟩ := h (b+u)
  simp only [Cumulants.push,map_mul,h₁,h₂,mDiff]
  refine ⟨hb.mul ((hf b).mul ha),?_⟩
  linear_combination - f (b+u) * φ (P b).2 * φ (P (b+u)).2 *
    (Ring.inverse_mul_cancel _ (hf b))

lemma represents.products (h : represents φ P f) (hf : ∀ b, IsUnit (f b))
    (l : List (ℕ × ℕ)) : represents φ (Cumulants.products P l) (multiple f l) := by
  induction l generalizing P f with
  | nil => exact h
  | cons x l ih => exact ih (h.push hf _) (mDiff_unit hf _)

lemma represents_parity (hf : ∀ b, IsUnit (φ (F b))) (l : List (ℕ × ℕ)) :
    represents φ (parity F l) (multiple (φ ∘ F) l) := by
  have h : represents φ (fun j => (F j,1)) (φ ∘ F) := fun _ => by simp
  exact h.products hf l

theorem many_prod (hf : ∀ b, IsUnit (φ (F b))) (hβ : IsUnit β)
    (hr : Smooth (p:R) 0 (next (φ ∘ F) β)) (hs : p^s ∣ u) (ht : p^t ∣ v)
    {x : ℕ × ℕ} {l : List (ℕ × ℕ)} (hl : admissible p (x::l)) (b : ℕ) :
    let Y := parity F ((u,s)::(v,t)::x::l) b
    (p:R)^(1+s+t+cost (x::l)) ∣ φ (Y.1 - Y.2) := by
  have hh := many (A:=φ ∘ F) hf hβ hr hs ht hl b
  dsimp only
  rw [map_sub,(represents_parity hf _ b).2,← sub_one_mul]
  exact dvd_mul_of_dvd_left hh _

end Cumulants
