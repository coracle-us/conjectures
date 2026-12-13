import Rotation.Statement
/-! Proof-free statement sheet. Its only dependencies are another statement sheet and Mathlib. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace ProgressionSheet
open Finset SpinSheet Polynomial

def P (p : ℕ) : Ideal ℤ[X] := Ideal.span {(p:ℤ[X])}
abbrev R (p : ℕ) [(P p).IsPrime] := Localization.AtPrime (P p)
abbrev cast (p : ℕ) [(P p).IsPrime] : ℤ[X] →+* R p := algebraMap _ _

def A (p m : ℕ) (b : ℕ) := j (p*b+m)
def B (p : ℕ) : ℤ[X] := (X^p-X)^p

def Rectangle : Prop :=
  ∀ (p m u v s t : ℕ) [Fact p.Prime], p^s ∣ u → p^t ∣ v →
    (p:ℤ[X])^(1+s+t) ∣ j (p*(u+v)+m) * j m - (X^p-X)^(p*(u*v))*j (p*u+m)*j (p*v+m)

def weight : List (ℕ × ℕ) → ℕ
  | [] => 0
  | x :: l => 1 + x.2 + weight l

def corner (f : ℕ → ℤ[X] × ℤ[X]) : List (ℕ × ℕ) → ℕ → ℤ[X] × ℤ[X]
  | [] => f
  | x :: l => corner (fun b =>
    ((f (b+x.1)).1*(f b).2,(f (b+x.1)).2*(f b).1)) l

def Cube : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (l : List (ℕ × ℕ)), 3 ≤ l.length →
    (∀ x ∈ l, p^x.2 ∣ x.1) →
    let Y := corner (fun i => (A p m i,1)) l 0
    (p:ℤ[X])^(weight l - 1) ∣ Y.1 - Y.2

def RingTests : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], (P p).IsPrime ∧
    ∀ [_hp : (P p).IsPrime], IsUnit (cast p (B p)) ∧ ∀ n, IsUnit (cast p (j n))

def shift {S : Type} [CommRing S] (f : ℕ → S) : ℕ → ℕ → S
  | 0 => f
  | k+1 => fun b => shift f k (b+1) - shift f k b

def ratio (p : ℕ) [(P p).IsPrime] (F : ℕ → R p) (b : ℕ) :=
  F (b+1) * Ring.inverse (F b) * Ring.inverse (cast p (B p)) ^ b

def Smooth : Prop :=
  ∀ (p m k b : ℕ) [Fact p.Prime] [(P p).IsPrime],
    (p:R p)^k ∣ shift (ratio p (cast p ∘ A p m)) k b

def prediction (p : ℕ) [(P p).IsPrime] (F : ℕ → R p) (k a : ℕ) :=
  (∏ b ∈ range a, ∑ i ∈ range k, (b.choose i:R p) * shift (ratio p F) i 0) *
    (F 0 * cast p (B p) ^ a.choose 2)

def Recovery : Prop :=
  ∀ (p m k a : ℕ) [Fact p.Prime] [(P p).IsPrime] (F : ℕ → R p),
    (∀ i, IsUnit (F i)) → (∀ i ≤ k, (p:R p)^k ∣ cast p (A p m i) - F i) →
    (p:R p)^k ∣ cast p (A p m a) - prediction p F k a

def norm (p m : ℕ) [(P p).IsPrime] (b : ℕ) :=
  cast p (A p m b) * Ring.inverse (cast p (A p m 0)) *
    Ring.inverse (cast p (B p)) ^ b.choose 2

def Cumulants : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] [(P p).IsPrime], ∃ K : ℕ → R p,
    norm p m 0 = 1 ∧
    (∀ n, norm p m (n+1) = ∑ i ∈ range (n+1),
      (n.choose i:R p) * (K i * norm p m (n-i))) ∧
    (∀ i, (p:R p)^i ∣ K i)

end ProgressionSheet
