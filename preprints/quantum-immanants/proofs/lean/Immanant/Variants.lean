import Immanant.StatementX

/-! Proof-free specializations. The two choices differ only on noninitial subsets. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Immanant
open Finset Equiv
variable {K : Type} [Field K] {v : K} {n r : ℕ}


def fixedPoint (i : Ix) (w : W 4) : Row 5 :=
  Fin.insertNth i i (i.succAbove ∘ w)

def ambientWeight (v : K) (i : Ix) (w : W 4) : K :=
  (-v⁻¹)^((univ : Finset (Ix × Ix)).filter fun p =>
    p.1 < p.2 ∧ fixedPoint i w p.1 > fixedPoint i w p.2).card

def minorWeight (v : K) (_ : Ix) (w : W 4) := (-v⁻¹)^invs w

def BothConventions : Prop :=
  ∀ (K : Type) [Field K] (v : K), v ≠ 0 → v ≠ 1 →
    jtX v (ambientWeight v) ∉ Submodule.span K (relX v ∪ admissibleX v) ∧
    jtX v (minorWeight v) ∉ Submodule.span K (relX v ∪ admissibleX v)

end Immanant
