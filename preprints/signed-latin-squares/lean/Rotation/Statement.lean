import Mathlib

/-!
Proof-free statement sheet. The only import is Mathlib.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace SpinSheet
open Classical Finset Equiv
open scoped Nat

abbrev Square (n : ℕ) := Fin n → Fin n → Fin n

def Latin {n : ℕ} (L : Square n) : Prop :=
  (∀ i, Function.Bijective (L i)) ∧ (∀ j, Function.Bijective fun i => L i j)

def sign {n : ℕ} {L : Square n} (h : Latin L) : ℤ :=
  (∏ i, ((Perm.sign (Equiv.ofBijective (L i) (h.1 i)) : ℤˣ) : ℤ)) *
    ∏ j, ((Perm.sign (Equiv.ofBijective (fun i => L i j) (h.2 j)) : ℤˣ) : ℤ)

def AT (n : ℕ) [NeZero n] : ℤ :=
  ∑ L : {L : Square n // Latin L ∧ (∀ i, L i i = 0) ∧ ∀ j, L 0 j = j}, sign L.2.1

def U (n : ℕ) [NeZero n] : ℤ :=
  (-1:ℤ)^(n*(n-1)/2) * AT n


open Polynomial

abbrev Arc (V : Type) := {x : V × V // x.1 ≠ x.2}

def route {V : Type} (T : Perm (Arc V)) : ℤ[X] :=
  if ∀ x, x.val.2 = (T x).val.1 then X^(Nat.card (Quotient (Perm.SameCycle.setoid T))) else 0

def j (n : ℕ) : ℤ[X] := ∑ T : Perm (Arc (Fin n)), route T

abbrev Vertices (p a m : ℕ) := (ZMod p × Fin a) ⊕ Fin m

def rot (p a m : ℕ) : Perm (Vertices p a m) :=
  Perm.sumCongr ((Equiv.addRight (1:ZMod p)).prodCongr (Equiv.refl _)) 1

def action (p a m : ℕ) (e : Arc (Vertices p a m)) : Arc (Vertices p a m) :=
  ⟨(rot p a m e.val.1,rot p a m e.val.2), (rot p a m).injective.ne e.property⟩

def restricted (p a m : ℕ) [Fact p.Prime] : ℤ[X] :=
  ∑ T : Perm (Arc (Vertices p a m)),
    if ∀ e, action p a m (T e) = T (action p a m e) then route T else 0

def I (p : ℕ) : Ideal ℤ[X] := Ideal.span {(p:ℤ[X]),X^p-X}
def μ (p a m : ℕ) := min ((a-1)*p+m) (a*(a-1+m))
def L (a : ℕ) := (a+1)*a/2
def Cterm (p a m : ℕ) : ℤ :=
  (taylor (1-(m:ℤ)) (j (a*p+m))).coeff (L a)
def W (a : ℕ) : ℤ := ∏ i ∈ range a, ((i:ℤ)-a)^(a-i)

def Fixed : Prop :=
  ∀ (p a m : ℕ) [Fact p.Prime], restricted p a m ∈ I p ^ (a*(a-1+m))

def Congruence : Prop :=
  ∀ p a m : ℕ, Nat.Prime p → ∃ R : ℤ[X],
    j (a*p+m) - (p:ℤ[X])^a * R ∈ I p ^ μ p a m

def HighDerivative : Prop :=
  ∀ p n b u : ℕ, 0 < p → b+u*p < n-1 →
    (p:ℤ)^n ∣ (derivative^[u] (j n)).eval (-(b:ℤ))

def Polynomial : Prop :=
  ∀ p a m r : ℕ, Nat.Prime p → a ≤ p → 1 ≤ m → r ≤ a*p+m →
    r ≤ μ p a m → r ≤ a+L a+1 →
    let H := (j (a*p+m)).comp (C (p:ℤ) * X + C (1-(m:ℤ)))
    let Q := ∏ i ∈ range a, (X-C (-(i:ℤ)))^(a-i)
    H.map (Int.castRingHom (ZMod (p^r))) =
      (C (H.coeff (L a)) * Q).map (Int.castRingHom (ZMod (p^r)))

def First : Prop :=
  ∀ (p a m r : ℕ) [NeZero (a*p+m)], Nat.Prime p → a ≤ p → 1 ≤ m → r ≤ a*p+m →
    r ≤ μ p a m → r ≤ a+L a+1 →
    (((a*p+m-1)!:ℕ):ℤ) * U (a*p+m) ≡
    (p:ℤ)^(L a) * Cterm p a m * W a [ZMOD (p:ℤ)^r]

def Divisor : Prop :=
  ∀ (p a m : ℕ) [NeZero (a*p+m)], Nat.Prime p → 1 ≤ a → a < p → 1 ≤ m → m ≤ p →
    (3 ≤ a ∨ 2 ≤ m) → (p:ℤ)^(L a) ∣ AT (a*p+m)

def Digit : Prop :=
  ∀ (p a m : ℕ) [NeZero (a*p+m)], Nat.Prime p → a < p → 1 ≤ m → m ≤ p →
    a+L a+1 ≤ μ p a m →
    (p:ℤ)^a ∣ Cterm p a m ∧
    (-1:ℤ)^a * (a ! : ℤ) * ((m-1)!:ℤ) * U (a*p+m) ≡
    (p:ℤ)^(L a) * (Cterm p a m / (p:ℤ)^a) * W a [ZMOD (p:ℤ)^(L a+1)]

def EvenOffset : Prop :=
  ∀ p : ℕ, Nat.Prime p → 5 ≤ p →
    let c := (taylor (-1:ℤ) (j (2*p+2))).coeff 3
    (p:ℤ)^2 ∣ c ∧
    AT (2*p+2) ≡ -2 * (p:ℤ)^3 * (c / (p:ℤ)^2) [ZMOD (p:ℤ)^4]

end SpinSheet
