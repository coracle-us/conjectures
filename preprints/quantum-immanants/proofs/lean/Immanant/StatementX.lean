import Immanant.Statement

/-! Proof-free formulation for the reading suggested by (5.10).
We use words in the 25 entries of x. Equality in quantum coordinates
means equality modulo the span of all contextual instances of (4.3).
Rows and columns may each repeat, in their original order. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Immanant
open Finset Equiv
variable {K : Type} [Field K] {v : K} {n r : ℕ}


abbrev Ix := Fin 5
abbrev Row (n : ℕ) := Fin n → Ix
abbrev WordX := List (Ix × Ix)
abbrev FreeX (K : Type) [Zero K] := WordX →₀ K

def mono (K : Type) [Field K] (a b : Row n) : FreeX K :=
  Finsupp.single (List.ofFn (fun i => (a i,b i))) 1

def flipAt (a : Row (n+1)) (i : Fin n) : Row (n+1) :=
  a ∘ Equiv.swap i.castSucc i.succ

/-- Every relation in (4.3), in any left and right context.
Start with both index pairs increasing, allowing equality in at most one.
For distinct pairs we have two relations. -/
def relX (v : K) : Set (FreeX K) :=
  {p | ∃ (n : ℕ) (a b : Row (n+1)) (i : Fin n),
    let A := flipAt a i
    let B := flipAt b i
    let m := mono K a b
    let m' := mono K A B
    (a i.castSucc = a i.succ ∧ b i.castSucc < b i.succ ∧ p = m' - v • m) ∨
    (a i.castSucc < a i.succ ∧ b i.castSucc = b i.succ ∧ p = m' - v • m) ∨
    (a i.castSucc < a i.succ ∧ b i.castSucc < b i.succ ∧
      (p = mono K A b - mono K a B ∨ p = m' - m - (v-v⁻¹) • mono K a B))}

def imX (a b : Row r) (f : W r → K) : FreeX K :=
  ∑ w : W r, f w • mono K a (b ∘ w)

def admissibleX (v : K) : Set (FreeX K) :=
  {g | ∃ (r : ℕ) (a b : Row r) (f : W r → K),
    Monotone a ∧ Monotone b ∧ Cyclic v f ∧ g = imX a b f}

/-- α₄ α₁. The four indices are all indices except i, in order.
The singleton j is appended on the right. -/
def fourOne (c : Ix → W 4 → K) : FreeX K :=
  ∑ i : Ix, ∑ j : Ix, ∑ w : W 4, c i w •
    mono K (Fin.snoc i.succAbove j) (Fin.snoc (i.succAbove ∘ w) j)

/-- α₅. -/
def fullX (v : K) : FreeX K :=
  ∑ w : W 5, (-v⁻¹)^invs w • mono K id w

/-- Classical determinant for λ=(2,1,1,1), λ'=(4,1).
Only the leading principal four-set can contribute to our obstruction. -/
def jtX (v : K) (c : Ix → W 4 → K) := fourOne c - fullX v

/-- The nonleading four-sets can even have arbitrary weights. -/
def OriginalX : Prop :=
  ∀ (K : Type) [Field K] (v : K), v ≠ 0 → v ≠ 1 →
    ∀ (c : Ix → W 4 → K), (∀ w, c 4 w = (-v⁻¹)^invs w) →
      jtX v c ∉ Submodule.span K (relX v ∪ admissibleX v)

end Immanant
