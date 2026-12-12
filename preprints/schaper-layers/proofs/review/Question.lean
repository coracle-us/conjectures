import Mathlib

/-!
# Jolliffe and Martin, Conjecture 4.2

Independent statement sheet. Young diagrams use a list of positive row lengths
in decreasing order, allowing ties. Positions, rows and columns are numbered
from zero. A tableau sends a label to its box. A tabloid records the row for
each label. The integral Specht lattice is spanned by the signed column sums
of such row records, with the row records orthonormal.
-/
open Finset Equiv
noncomputable section
namespace SchaperQuestion

abbrev Box (l : List ℕ) := Σ i : Fin l.length, Fin (l.get i)
abbrev Label (l : List ℕ) := Fin (Fintype.card (Box l))
abbrev Tableau (l : List ℕ) := Label l ≃ Box l
abbrev Record (l : List ℕ) := Label l → Fin l.length
abbrev Ambient (l : List ℕ) := Record l → ℤ
def column {l : List ℕ} (x : Box l) := x.2.val

abbrev ColGroup (l : List ℕ) := {g : Perm (Box l) // ∀ x, column (g x) = column x}

def columnSum {l : List ℕ} (s : Tableau l) : Ambient l :=
  fun u => ∑ g : ColGroup l, if (fun i => (g.val (s i)).1) = u
    then (Perm.sign g.val : ℤ) else 0

def specht (l : List ℕ) : Submodule ℤ (Ambient l) :=
  Submodule.span ℤ (Set.range (columnSum (l:=l)))

def divisibleLayer (l : List ℕ) (p i : ℕ) : Set (Ambient l) :=
  {x | x ∈ specht l ∧ ∀ y ∈ specht l, (p:ℤ)^i ∣ ∑ u, x u * y u}

def reduced (l : List ℕ) (p i : ℕ) : Set (Record l → ZMod p) :=
  (fun (x : Ambient l) u => (x u : ZMod p)) '' divisibleLayer l p i

def AtLeastThree (l : List ℕ) (p : ℕ) : Prop :=
  divisibleLayer l p 3 = (specht l : Set (Ambient l)) ∧
    ∀ i : ℕ, i < 3 → reduced l p i = reduced l p (i+1)

def Diagram (l : List ℕ) : Prop :=
  (∀ k ∈ l, 0 < k) ∧ l.Pairwise (· ≥ ·)

def Block (l w : List ℕ) : Prop := ∃ u v, l = u ++ w ++ v

def Spread (w : List ℕ) (d : ℕ) : Prop :=
  ∀ x ∈ w, ∀ y ∈ w, x ≤ y + d

/-- There are three disjoint consecutive runs of p equal parts. -/
def First (l : List ℕ) (p : ℕ) : Prop :=
  ∃ a b c u v w z, l = u ++ List.replicate p a ++ v ++ List.replicate p b ++
    w ++ List.replicate p c ++ z

/-- The window of 2p−1 rows and the constant run of p rows may be in either order. -/
def Second (l : List ℕ) (p : ℕ) : Prop :=
  ∃ w : List ℕ, w.length = 2*p-1 ∧ Spread w 1 ∧
    p ≤ (w.filter (fun k => 2 ≤ k)).length ∧
    ∃ k u v z, (l = u ++ w ++ v ++ List.replicate p k ++ z ∨
                  l = u ++ List.replicate p k ++ v ++ w ++ z)

def Third (l : List ℕ) (p : ℕ) : Prop :=
  ∃ k ≥ 2, Block l (List.replicate (2*p) k)

def Fourth (l : List ℕ) (p : ℕ) : Prop :=
  ∃ k ≥ 3, Block l (List.replicate p k ++ List.replicate p (k-1))

/-- In a partition the parts at least two form a prefix. All parts equal to k
form a single contiguous run. -/
def Fifth (l : List ℕ) (p : ℕ) : Prop :=
  ∃ w : List ℕ, Block l w ∧ w.length = 3*p-2 ∧ Spread w 2 ∧
    2*p-1 ≤ (w.filter (fun k => 2 ≤ k)).length ∧ ∃ k ≥ 3, p ≤ w.count k

def Criterion (l : List ℕ) (p : ℕ) : Prop :=
  First l p ∨ Second l p ∨ Third l p ∨ Fourth l p ∨ Fifth l p

def Conjecture42 : Prop :=
  ∀ (p : ℕ), p.Prime → Odd p → ∀ l : List ℕ, Diagram l → Criterion l p → AtLeastThree l p

def RemainingFamily : Prop :=
  ∀ (p : ℕ), p.Prime → Odd p → ∀ a b c : ℕ, a < p → b < p → a+b+c = 3*p-2 →
    AtLeastThree (List.replicate a 5 ++ List.replicate b 4 ++ List.replicate c 3) p

end SchaperQuestion
end
