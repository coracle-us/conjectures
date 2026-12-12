import PlusFour.Rows

/-!
# The explicit list of weighted rows

The displayed data are a certificate. The Lean kernel compares them to
the partition construction. Removing zero weights and unmatched occurrences
of the first odd variable leaves 23 ordinary and 148 other terms.
-/
set_option autoImplicit false
namespace PlusFour
open AlonTarsiOrders

def table : List Data := [
  ⟨15,-24,1,[],(0,(0,0),(0,0),(0,0))⟩,
  ⟨7,6,1,[20],(0,(0,0),(0,0),(0,0))⟩,
  ⟨11,6,-1,[18],(0,(0,0),(0,0),(0,0))⟩,
  ⟨3,2,1,[],(0,(0,1),(0,0),(0,0))⟩,
  ⟨3,-2,1,[18, 20],(0,(0,0),(0,0),(0,0))⟩,
  ⟨13,6,1,[17],(0,(0,0),(0,0),(0,0))⟩,
  ⟨5,2,-1,[],(0,(0,0),(0,1),(0,0))⟩,
  ⟨5,-2,-1,[17, 20],(0,(0,0),(0,0),(0,0))⟩,
  ⟨9,2,1,[],(0,(0,0),(0,0),(0,1))⟩,
  ⟨1,2,1,[23],(0,(0,0),(0,0),(0,0))⟩,
  ⟨1,-1,1,[20],(0,(0,0),(0,0),(0,1))⟩,
  ⟨9,-2,1,[17, 18],(0,(0,0),(0,0),(0,0))⟩,
  ⟨1,-1,-1,[18],(0,(0,0),(0,1),(0,0))⟩,
  ⟨1,-1,1,[17],(0,(0,1),(0,0),(0,0))⟩,
  ⟨1,1,1,[17, 18, 20],(0,(0,0),(0,0),(0,0))⟩,
  ⟨0,6,-1,[],(1,(0,0),(0,0),(0,0))⟩,
  ⟨8,2,1,[19],(0,(0,0),(0,0),(0,0))⟩,
  ⟨0,-2,-1,[19, 20],(0,(0,0),(0,0),(0,0))⟩,
  ⟨4,2,-1,[21],(0,(0,0),(0,0),(0,0))⟩,
  ⟨12,2,-1,[],(0,(1,0),(0,0),(0,0))⟩,
  ⟨4,-1,-1,[20],(0,(1,0),(0,0),(0,0))⟩,
  ⟨0,-2,-1,[18, 21],(0,(0,0),(0,0),(0,0))⟩,
  ⟨8,-1,1,[18],(0,(1,0),(0,0),(0,0))⟩,
  ⟨0,-1,-1,[],(0,(1,1),(0,0),(0,0))⟩,
  ⟨0,1,-1,[18, 20],(0,(1,0),(0,0),(0,0))⟩,
  ⟨2,2,1,[22],(0,(0,0),(0,0),(0,0))⟩,
  ⟨10,2,1,[],(0,(0,0),(1,0),(0,0))⟩,
  ⟨2,-1,1,[20],(0,(0,0),(1,0),(0,0))⟩,
  ⟨6,2,-1,[],(0,(0,0),(0,0),(1,0))⟩,
  ⟨14,0,1,[16],(0,(0,0),(0,0),(0,0))⟩,
  ⟨6,0,-1,[16, 20],(0,(0,0),(0,0),(0,0))⟩,
  ⟨2,-1,-1,[18],(0,(0,0),(0,0),(1,0))⟩,
  ⟨10,0,1,[16, 18],(0,(0,0),(0,0),(0,0))⟩,
  ⟨2,0,1,[16],(0,(0,1),(0,0),(0,0))⟩,
  ⟨2,0,1,[16, 18, 20],(0,(0,0),(0,0),(0,0))⟩,
  ⟨0,-2,1,[17, 22],(0,(0,0),(0,0),(0,0))⟩,
  ⟨8,-1,-1,[17],(0,(0,0),(1,0),(0,0))⟩,
  ⟨0,-1,1,[],(0,(0,0),(1,1),(0,0))⟩,
  ⟨0,1,1,[17, 20],(0,(0,0),(1,0),(0,0))⟩,
  ⟨4,-1,1,[17],(0,(0,0),(0,0),(1,0))⟩,
  ⟨12,0,-1,[16, 17],(0,(0,0),(0,0),(0,0))⟩,
  ⟨4,0,-1,[16],(0,(0,0),(0,1),(0,0))⟩,
  ⟨4,0,-1,[16, 17, 20],(0,(0,0),(0,0),(0,0))⟩,
  ⟨0,-1,-1,[],(0,(0,0),(0,0),(1,1))⟩,
  ⟨8,0,1,[16],(0,(0,0),(0,0),(0,1))⟩,
  ⟨0,0,-1,[16, 23],(0,(0,0),(0,0),(0,0))⟩,
  ⟨0,0,-1,[16, 20],(0,(0,0),(0,0),(0,1))⟩,
  ⟨0,1,-1,[17, 18],(0,(0,0),(0,0),(1,0))⟩,
  ⟨8,0,1,[16, 17, 18],(0,(0,0),(0,0),(0,0))⟩,
  ⟨0,0,1,[16, 18],(0,(0,0),(0,1),(0,0))⟩,
  ⟨0,0,-1,[16, 17],(0,(0,1),(0,0),(0,0))⟩,
  ⟨0,0,-1,[16, 17, 18, 20],(0,(0,0),(0,0),(0,0))⟩]

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def ordered (b : Block) := (List.finRange 5).filter fun i => decide (i ∈ b)

lemma ordered_eq (b : Block) : b.sort (· ≤ ·) = ordered b := by
  apply List.Perm.eq_of_pairwise' (b.pairwise_sort (· ≤ ·))
    ((List.pairwise_le_finRange 5).filter _)
  apply (List.perm_ext_iff_of_nodup (b.sort_nodup _)
    ((List.nodup_finRange 5).filter _)).mpr
  intro i
  simp

def dataFast (τ : Part) : Data :=
  ⟨ord.idx (marked τ), rowWeight τ,
    (-1:ℤ)^invCount ((partBlocks ord τ).flatMap ordered), rowOdd τ, rowEven τ⟩

lemma fast_eq : data = dataFast := by
  funext τ
  simp only [data, dataFast, shuffleSign, partWord, ordered_eq]

theorem table_check : partsList.map data = table := by
  rw [fast_eq]
  decide +kernel

def nzRows := (allRows table).filter (fun a => decide (a.c ≠ 0))
def smallRows := nzRows.filter (fun a => decide (16 ∉ a.w.r))
def high (a : Atom) : Bool := !(a.w.l.isEmpty && a.w.r.isEmpty)
def Rrows := smallRows.filter high
def Hrows := smallRows.filter (fun a => !(high a))

lemma absent : ∀ a ∈ nzRows, 16 ∉ a.w.l := by decide +kernel

lemma sizes : (nzRows.length, Rrows.length, Hrows.length) = (242,148,23) := by decide +kernel

lemma run_nz (L : List Atom) (n : ℕ) (m : Word) :
    run L n m = run (L.filter fun a => decide (a.c ≠ 0)) n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [run, run]
    simp_rw [ih]
    generalize run (L.filter fun a => decide (a.c ≠ 0)) n = g
    clear ih
    induction L with
    | nil => rfl
    | cons a l h =>
      by_cases ha : a.c = 0 <;> simp [ha,h]

lemma vanish (L : List Atom) (hl : ∀ a ∈ L, 16 ∉ a.w.l) (n : ℕ) (m : Word)
    (hm : 16 ∉ m.l) (hr : 16 ∈ m.r) : run L n m = 0 := by
  induction n generalizing m with
  | zero =>
    have hn : ¬m.l.Perm m.r := fun h => hm (h.mem_iff.mpr hr)
    simp [run, value, ferm, hn]
  | succ n ih =>
    rw [run]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨a,h₁,rfl⟩ := List.mem_map.mp hx
    rw [ih _ (by simp [join, hm, hl a h₁]) (by simp [join,hr]), mul_zero]

lemma trim (L : List Atom) (hl : ∀ a ∈ L, 16 ∉ a.w.l) (n : ℕ) (m : Word)
    (hm : 16 ∉ m.l) :
    run L n m = run (L.filter fun a => decide (16 ∉ a.w.r)) n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [run, run]
    suffices ∀ M : List Atom, M ⊆ L →
        (M.map fun a => a.c * run L n (join m a.w)).sum =
        ((M.filter fun a => decide (16 ∉ a.w.r)).map fun a =>
          a.c * run (L.filter fun a => decide (16 ∉ a.w.r)) n (join m a.w)).sum from
      this _ (List.Subset.refl L)
    intro M
    induction M with
    | nil => intro; rfl
    | cons a t h =>
      intro hM
      have ht : t ⊆ L := fun x hx => hM (by simp [hx])
      have h' : 16 ∉ (join m a.w).l := by simp [join, hm, hl a (hM (by simp))]
      by_cases ha : 16 ∈ a.w.r
      · simp only [List.map_cons, List.sum_cons, List.filter_cons]
        rw [vanish _ hl n _ h' (by simp [join,ha]), mul_zero, zero_add, h ht]
        simp [ha]
      · simp only [List.map_cons, List.sum_cons, List.filter_cons, ih (join m a.w) h', h ht]
        simp [ha]

lemma run_perm {L T : List Atom} (h : L.Perm T) (n : ℕ) (m : Word) :
    run L n m = run T n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [run, run]
    simp_rw [ih]
    exact (h.map _).sum_eq

theorem B_small (n : ℕ) : B 3 n = run (Rrows ++ Hrows) n vacuum := by
  rw [B_alphabet, alphabet, table_check, run_nz]
  refine (trim nzRows absent n vacuum (by simp [vacuum])).trans ?_
  apply run_perm
  exact (List.filter_append_perm high smallRows).symm

end PlusFour
