import Mathlib

/-!
Proof-free statement sheet. The only import is Mathlib.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace PivotSheet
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


abbrev Grid (N : ℕ) := Finset (Fin N × Fin N)

abbrev Packet (N : ℕ) := (Fin 4 → Perm (Fin N)) × Grid N

def allowed {N : ℕ} [NeZero N] (d : ℕ) (t : Packet N) : Prop :=
   (∀ i, #(univ.filter fun j => (i,j) ∈ t.2) = d ∧ #(univ.filter fun j => (j,i) ∈ t.2) = d) ∧
   (∀ k, t.1 k 0 = 0) ∧
   ∀ i, i ≠ 0 → Function.Injective (fun k => t.1 k i) ∧ ∀ k, (i,t.1 k i) ∉ t.2

def sgn {N : ℕ} (t : Packet N) : ℤ := ∏ k, (Perm.sign (t.1 k) : ℤ)

def K (p : ℕ) : ℤ :=
   ∑ t : Packet (2*p+1), if allowed (p-2) t then sgn t else 0

def Reduction : Prop :=
   ∀ p : ℕ, p.Prime → 5 ≤ p →
     (p:ℤ)^4 ∣ K p ∧ (p:ℤ)^3 ∣ AT (2*p+2) ∧
     AT (2*p+2) / (p:ℤ)^3 ≡ 6 * (K p / (p:ℤ)^4) [ZMOD (p:ℤ)]

end PivotSheet

noncomputable section
namespace PivotSheet
open Classical Finset Equiv
variable {N : ℕ} [NeZero N]

def crossing (t : Packet N) (i j : Fin N) : Fin 3 :=
  if ∃ k, t.1 k i = j then 2 else if (i,j) ∈ t.2 then 1 else 0

def tags (s : Fin N) (f : Fin N → Fin 3) (x : Fin N) : Fin 5 :=
  if x=0 then 0 else if x=s then 1 else if f x=2 then 2 else if f x=1 then 3 else 4

def ordered (t : Packet N) (i j : Fin N) : Prop :=
  Monotone (tags i (fun x => crossing t x j)) ∧ Monotone (tags j (fun x => crossing t i x))

def marked (t : Packet N) (i j : Fin N) : Prop :=
  (i ≠ 0 ∧ (i,0) ∈ t.2) ∧ (j ≠ 0 ∧ (0,j) ∈ t.2)

def bit (t : Packet N) : Fin 2 := if (0,0) ∈ t.2 then 1 else 0

def D (p : ℕ) (a : Fin 2) (z : Fin 3) : ℤ :=
  ∑ t : Packet (2*p+1), ∑ i, ∑ j,
    if (allowed (p-2) t ∧ bit t = a ∧ marked t i j ∧ crossing t i j = z) ∧ ordered t i j
    then sgn t else 0

def E (p : ℕ) (a : Fin 2) : ℤ := D p a 0 + 9*D p a 1 + 16*D p a 2

def FieldTest : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    (p:ℤ)^3 ∣ AT (2*p+2) ∧
    216 * (AT (2*p+2) / (p:ℤ)^3) ≡ 9 * E p 0 + 4 * E p 1 [ZMOD (p:ℤ)]

end PivotSheet
end
end
