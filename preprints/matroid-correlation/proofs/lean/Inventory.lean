import Crossed

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Twin

open Module
open scoped Classical
variable {K : Type} [Field K] [Fintype K] {r : ℕ}

lemma realization (K : Type) [Field K] [Fintype K] (r : ℕ) :
    ∃ M : Matroid (Ground K r), Corr.Represents M cols := by
  obtain ⟨A,hA⟩ := card_pos.mp (mid_pos K r)
  have hx := (model A A {false}).mpr ((with_f A A).mpr ⟨hA,hA⟩)
  exact ⟨_,Corr.represented_ok _ ⟨_,hx⟩⟩

lemma split (Y : Finset (Ground K r)) : ∃ A B T, pack A B T=Y := by
  obtain ⟨⟨X,T⟩,he⟩ := (sumEquiv (α := Pt K r ⊕ Pt K r) (β := Bool)).symm.surjective Y
  obtain ⟨⟨A,B⟩,he'⟩ := (sumEquiv (α := Pt K r) (β := Pt K r)).symm.surjective X
  exact ⟨A,B,T,by simpa only [sumEquiv_symm_apply,← he',pack] using he⟩

variable {M : Matroid (Ground K r)}
abbrev Twins (K : Type) [Field K] (r : ℕ) := Finset (Deck K r × Deck K r)

lemma count (h : Corr.Represents M cols) (T : Finset Bool) (u v : Bool)
    (ht : true ∈ T ↔ u=true) (hf : false ∈ T ↔ v=true) (H : Twins K r)
    (he : ∀ x, x ∈ H ↔ Works x.1 x.2 T) :
    Corr.cell M (e K r) (f K r) u v = H.card := by
  have hm (A B : Deck K r) (T : Finset Bool) :
      M.IsBase (pack A B T : Set (Ground K r)) ↔ Works A B T := (h _).trans (model _ _ _)
  symm
  unfold Corr.cell
  apply card_bij (fun x _ => pack x.1 x.2 T)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(hm _ _ _).mpr ((he _).mp hx),by simpa [pack,e],
      by simpa [pack,f]⟩
  · intro x _ y _ eq
    exact Prod.ext ((disjSum_inj.mp (disjSum_inj.mp eq).1).1)
      ((disjSum_inj.mp (disjSum_inj.mp eq).1).2)
  intro Y hy
  obtain ⟨A,B,T',rfl⟩ := split Y
  obtain ⟨hb,he',hf'⟩ := (mem_filter.mp hy).2
  have hu' : true ∈ T' ↔ u = true := by simpa [pack,e] using he'
  have hv' : false ∈ T' ↔ v = true := by simpa [pack,f] using hf'
  have hT : T' = T := by
    ext b
    cases b
    · exact hv'.trans hf.symm
    · exact hu'.trans ht.symm
  subst T'
  exact ⟨(A,B),(he _).mpr ((hm _ _ _).mp hb),rfl⟩

def lr (X Y : Worlds K r) := X ×ˢ Y ∪ Y ×ˢ X

lemma lr_card {X Y : Worlds K r} (h : ∀ A ∈ X, A ∉ Y) :
    (lr X Y).card = 2*X.card*Y.card := by
  have hh : Disjoint (X ×ˢ Y) (Y ×ˢ X) := disjoint_left.mpr
    fun x hx hy => h _ (mem_product.mp hx).1 (mem_product.mp hy).1
  rw [lr,card_union_of_disjoint hh,card_product,card_product]
  ring

theorem c11 (h : Corr.Represents M cols) :
    Corr.cell M (e K r) (f K r) true true = 2*(low K r).card*(mid K r).card := by
  rw [count h {true,false} _ _ (by simp) (by simp) (lr (low K r) (mid K r))
    (by intro x; simp [lr,with_both,and_comm])]
  exact lr_card (fun A ha hb => by
    have := (mem_tests.mp ha).1
    have := (mem_tests.mp hb).1
    omega)

theorem c00 (h : Corr.Represents M cols) :
    Corr.cell M (e K r) (f K r) false false = 2*(mid K r).card*(upper K r).card := by
  rw [count h ∅ _ _ (by simp) (by simp) (lr (mid K r) (upper K r))
    (by intro x; simp [lr,with_neither,and_comm])]
  exact lr_card (fun A ha hb => by
    have := (mem_tests.mp ha).1
    have := (mem_tests.mp hb).1
    omega)

theorem c01 (h : Corr.Represents M cols) :
    Corr.cell M (e K r) (f K r) false true = (mid K r).card^2 := by
  rw [count h {false} _ _ (by simp) (by simp) (mid K r ×ˢ mid K r)
    (by intro x; simp [with_f]),card_product,sq]

def good (K : Type) [Field K] [Fintype K] (r : ℕ) : Twins K r :=
  (mid K r).biUnion fun A => {A} ×ˢ (alt r (slope A))

lemma mem_good (x : Deck K r × Deck K r) :
    x ∈ good K r ↔ x.1 ∈ mid K r ∧ x.2 ∈ alt r (slope x.1) := by cases x; simp [good]

lemma good_card : (good K r).card = (mid K r).card^2 := by
  rw [good,card_biUnion]
  · simp [alt_eq,sq]
  intro x _ y _ h
  exact disjoint_left.mpr fun z hx hy => h ((mem_singleton.mp (mem_product.mp hx).1).symm.trans
    (mem_singleton.mp (mem_product.mp hy).1))

theorem c10 (h : Corr.Represents M cols) : Corr.cell M (e K r) (f K r) true false =
    2*(low K r).card*(upper K r).card+(mid K r).card^2+(extra K r).card*(mid K r).card := by
  let X := lr (low K r) (upper K r)
  let Y := good K r
  let Z' := extra K r ×ˢ mid K r
  have hx : X.card = 2*(low K r).card*(upper K r).card := lr_card fun A ha hb => by
    have := (mem_tests.mp ha).1
    have := (mem_tests.mp hb).1
    omega
  have h0 {A B : Deck K r} (h : (A,B) ∈ X) : A.card ≠ r+1 := by
    simp [X,lr] at h
    rcases h with ⟨ha,_⟩|⟨ha,_⟩ <;> have := (mem_tests.mp ha).1 <;> omega
  have h1 : Disjoint X Y := disjoint_left.mpr fun p hp hq =>
    h0 hp (mem_tests.mp ((mem_good _).mp hq).1).1
  have h2 : Disjoint (X ∪ Y) Z' := by
    apply disjoint_left.mpr
    rintro ⟨A,B⟩ hxy hz
    obtain ⟨h3,h4⟩ := mem_sdiff.mp (mem_product.mp hz).1
    rcases mem_union.mp hxy with ha|ha
    · exact h0 ha (mem_tests.mp h3).1
    exact h4 ((mem_good _).mp ha).1
  rw [count h {true} _ _ (by simp) (by simp) (X ∪ Y ∪ Z') (by
    intro x
    simp [X,Y,Z',lr,mem_good,cross]
    tauto),card_union_of_disjoint h2,card_union_of_disjoint h1,hx]
  rw [show Y=good K r by rfl,good_card,show Z'=extra K r ×ˢ mid K r by rfl,card_product]

end Twin
