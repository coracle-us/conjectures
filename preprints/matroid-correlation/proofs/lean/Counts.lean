import Blocks
/-! The four cell counts for the Divoux–Wang construction. -/
open Finset
noncomputable section
namespace Corr.DW
variable {r : ℕ} {M : Matroid (Ground r)}

def e (r : ℕ) : Ground r := .inr true
def f (r : ℕ) : Ground r := .inr false

lemma pack_surj (U : Finset (Ground r)) : ∃ A B T, pack (r := r) A B T = U := by
  obtain ⟨⟨W,T⟩,he⟩ := (sumEquiv (α := Block r ⊕ Block r) (β := Bool)).symm.surjective U
  obtain ⟨⟨A,B⟩,he'⟩ := (sumEquiv (α := Block r) (β := Block r)).symm.surjective W
  exact ⟨A,B,T,by simpa only [sumEquiv_symm_apply,← he',pack] using he⟩

abbrev Product (r : ℕ) := Finset (Block r) × Finset (Block r)

def shell (r a b : ℕ) : Finset (Product r) :=
  (powersetCard a univ) ×ˢ (powersetCard b univ)

lemma mem_shell {x : Product r} {a b : ℕ} :
    x ∈ shell r a b ↔ x.1.card = a ∧ x.2.card = b := by
  simp [shell]

lemma size_shell (r a b : ℕ) :
    (shell r a b).card = (2*r).choose a * (2*r).choose b := by
  rw [shell,card_product,card_powersetCard,card_powersetCard]
  simp [Block]

lemma apart {a b c d : ℕ} (hne : a ≠ c) : Disjoint (shell r a b) (shell r c d) := by
  exact disjoint_left.mpr fun _ hx hy =>
    hne ((mem_shell.mp hx).1.symm.trans (mem_shell.mp hy).1)

def Shape (M : Matroid (Ground r)) :=
  ∀ (A B : Finset (Block r)) T, M.IsBase ↑(pack A B T) ↔ Counts A B T

lemma count_cell (h : Shape M) (T : Finset Bool) (u v : Bool)
    (ht : true ∈ T ↔ u=true) (hf : false ∈ T ↔ v=true) (H : Finset (Product r))
    (he : ∀ x, x ∈ H ↔ Counts x.1 x.2 T) :
    cell M (e r) (f r) u v = H.card := by
  classical
  symm
  unfold cell
  apply card_bij (fun x _ => pack x.1 x.2 T)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(h _ _ _).mpr ((he _).mp hx),by simpa [pack,e],
      by simpa [pack,f]⟩
  · intro x _ y _ eq
    exact Prod.ext ((disjSum_inj.mp (disjSum_inj.mp eq).1).1)
      ((disjSum_inj.mp (disjSum_inj.mp eq).1).2)
  intro U hu
  obtain ⟨A,B,T',rfl⟩ := pack_surj U
  obtain ⟨hb,he',hf'⟩ := (mem_filter.mp hu).2
  have hu' : true ∈ T' ↔ u = true := by simpa [pack,e] using he'
  have hv' : false ∈ T' ↔ v = true := by simpa [pack,f] using hf'
  have hT : T' = T := by
    ext b
    cases b
    · exact hv'.trans hf.symm
    · exact hu'.trans ht.symm
  subst T'
  exact ⟨(A,B),(he _).mpr ((h _ _ _).mp hb),rfl⟩

lemma c01 (h : Shape M) :
    cell M (e r) (f r) false true = ((2*r).choose r)^2 := by
  rw [count_cell h {false} _ _ (by simp) (by simp) (shell r r r),size_shell,sq]
  intro x
  simp [mem_shell,Counts]
  omega

lemma c00 (h : Shape M) :
    cell M (e r) (f r) false false = 2 * (2*r).choose r * (2*r).choose (r+1) := by
  rw [count_cell h ∅ _ _ (by simp) (by simp) (shell r r (r+1) ∪ shell r (r+1) r),
    card_union_of_disjoint (apart (by omega)),size_shell,size_shell]
  · ring
  intro x
  simp [mem_shell,Counts]
  omega

lemma c11 (hr : 1 ≤ r) (h : Shape M) :
    cell M (e r) (f r) true true = 2 * (2*r).choose r * (2*r).choose (r-1) := by
  rw [count_cell h {true,false} _ _ (by simp) (by simp) (shell r r (r-1) ∪ shell r (r-1) r),
    card_union_of_disjoint (apart (by omega)),size_shell,size_shell]
  · ring
  intro x
  simp [mem_shell,Counts]
  omega

lemma c10 (hr : 1 ≤ r) (h : Shape M) :
    cell M (e r) (f r) true false =
      ((2*r).choose r)^2 + 2 * (2*r).choose (r-1) * (2*r).choose (r+1) := by
  rw [count_cell h {true} _ _ (by simp) (by simp)
    (shell r r r ∪ shell r (r-1) (r+1) ∪ shell r (r+1) (r-1)),
    card_union_of_disjoint (disjoint_union_left.mpr ⟨apart (by omega),apart (by omega)⟩),
    card_union_of_disjoint (apart (by omega)),size_shell,size_shell,size_shell]
  · ring
  intro x
  simp [mem_shell,Counts]
  omega

end Corr.DW
