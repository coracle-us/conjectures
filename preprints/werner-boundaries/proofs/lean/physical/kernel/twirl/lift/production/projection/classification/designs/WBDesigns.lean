import Orders

/-! # The theorem for every n ≥ 3, d ≥ n−1 and 1 ≤ r ≤ n−2 -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Explicit
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β]
  {n r : ℕ} {e : ι ≃ Fin n} {i j : ι} {U : Finset ι}

theorem boundary {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (e : ι ≃ Fin n) (hr : 1 ≤ r) (hn : r+1 < n)
    (hm : Fintype.card α + 2 = n) (hd : n-1 ≤ Fintype.card β) {A : Matrix β α ℂ}
    (ha : Aᴴ * A = 1) :
    BoundaryLaw (data e hr hn).circuits (data e hr hn).columns (base ι A) :=
  (data e hr hn).design.boundary ha (by rw [hm,site_count e]) (by rw [site_count e]; exact hd)

def firstSlots (n d : ℕ) (hd : n-1 ≤ d) : Fin (n-2) ↪ Fin d where
  toFun x := ⟨x.val,by have := x.isLt; omega⟩
  inj' _ _ h := Fin.ext (congrArg (fun a : Fin d => a.val) h)

def reference (n d : ℕ) (hn : 3 ≤ n) (hd : n-1 ≤ d) : Operator (Fin n) (Fin d) := by
  have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  exact base (Fin n) (embedding (firstSlots n d hd))

def concrete (n r : ℕ) (hr : 1 ≤ r) (hn : r+1 < n) : Data (Fin n) r :=
  data (Equiv.refl _) hr hn

theorem all_n (n d r : ℕ) (hr : 1 ≤ r) (hn : r+1 < n) (hd : n-1 ≤ d) :
    let F := concrete n r hr hn
    BoundaryLaw F.circuits F.columns (reference n d (by omega) hd) := by
  have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have : Nonempty (Fin (n-2)) := ⟨⟨0,by omega⟩⟩
  exact boundary (Equiv.refl _) hr hn (by rw [Fintype.card_fin];omega)
    (by rw [Fintype.card_fin];exact hd) (embedding_isometry (firstSlots n d hd))

end WBBoundary.Explicit
#print axioms WBBoundary.Explicit.weight_product
#print axioms WBBoundary.Explicit.weighted_cancel
#print axioms WBBoundary.Explicit.full_spark
#print axioms WBBoundary.Explicit.long_design
#print axioms WBBoundary.Explicit.short_design
#print axioms WBBoundary.Explicit.boundary
#print axioms WBBoundary.Explicit.all_n
