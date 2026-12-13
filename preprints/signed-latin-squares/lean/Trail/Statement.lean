import Mathlib

/-!
Proof-free statement sheet. The only import is Mathlib.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourSheet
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
abbrev Two (N : ℕ) := Fin 2 → Perm (Fin N)
abbrev Data (N : ℕ) := (Two N × Grid N) × Perm (Fin N)

def admissible {N : ℕ} (d : ℕ) (m : Perm (Fin N)) (P : Two N)
    (D : Grid N) (q : Perm (Fin N)) : Prop :=
  (∀ v, (∀ k, P k v ≠ m v) ∧ P 0 v ≠ P 1 v ∧ q v ≠ m v ∧ ∀ k, q v ≠ P k v) ∧
  (∀ v w, (v,w) ∈ D → m v ≠ w ∧ (∀ k, P k v ≠ w) ∧ q v ≠ w) ∧
  (∀ v, #(univ.filter fun w => (v,w) ∈ D) = d ∧ #(univ.filter fun w => (w,v) ∈ D) = d)

def signedSum (N d : ℕ) : ℤ :=
  ∑ m : Perm (Fin N), ∑ r : Data N,
    if admissible d m r.1.1 r.1.2 r.2 then
      (Perm.sign m : ℤ) * (∏ k, (Perm.sign (r.1.1 k) : ℤ)) * (Perm.sign r.2 : ℤ)
    else 0

def FourMatchings : Prop :=
  ∀ p : ℕ, Nat.Prime p → 5 ≤ p →
    let F := signedSum (2*p+1) (p-2)
    (p:ℤ)^5 ∣ F ∧
    (p:ℤ)^2 * AT (2*p+2) ≡ F [ZMOD (p:ℤ)^6] ∧
    AT (2*p+2) ≡ F / (p:ℤ)^2 [ZMOD (p:ℤ)^4] ∧
    (¬(p:ℤ)^6 ∣ F → AT (2*p+2) ≠ 0)

end FourSheet
