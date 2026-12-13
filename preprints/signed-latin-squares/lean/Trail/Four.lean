import Trail.Determinant
/-! # A signed count with four disjoint labelled matchings -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {V : Type} [Fintype V] [DecidableEq V] {p : ℕ} {a : Table V}


def signed4 (m : Perm V) (a : Table V) (q : Perm V) : ℤ :=
  (Perm.sign m : ℤ) * pairSign a.1 * (Perm.sign q : ℤ)

def filling (d : ℕ) (m : Perm V) (a : Table V) (q : Perm V) : Prop :=
  (∀ v, (∀ k, a.1 k v ≠ m v) ∧ a.1 0 v ≠ a.1 1 v ∧ q v ≠ m v ∧ ∀ k, q v ≠ a.1 k v) ∧
  (∀ v w, (v,w) ∈ a.2 → m v ≠ w ∧ (∀ k, a.1 k v ≠ w) ∧ q v ≠ w) ∧
  (∀ v, row a.2 v = d ∧ col a.2 v = d)

open Classical in
def groupSum (d : ℕ) (m : Perm V) :=
  ∑ w : Table V × Perm V, if filling d m w.1 w.2 then signed4 m w.1 w.2 else 0

def four (V : Type) [Fintype V] [DecidableEq V] (d : ℕ) : ℤ :=
  ∑ m : Perm V, groupSum d m

def trio (P : Pair V) := (∀ v k, P k v ≠ v) ∧ ∀ v, P 0 v ≠ P 1 v

omit [Fintype V] [DecidableEq V] in
lemma trio_sep {P : Pair V} (h : trio P) : separate P := by
  intro i j hij v _
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h.2 v
  · exact (h.2 v).symm
  · exact absurd rfl hij

def flip (a : Table V) : Table V := (a.1,univ.filter fun e =>
  e.1 ≠ e.2 ∧ (∀ k, a.1 k e.1 ≠ e.2) ∧ e ∉ a.2)

@[simp] lemma mem_flip (v w : V) :
    (v,w) ∈ (flip a).2 ↔ v ≠ w ∧ (∀ k, a.1 k v ≠ w) ∧ (v,w) ∉ a.2 := by simp [flip]

lemma flip_fit (a : Table V) : fits (flip a).1 (flip a).2 := by
  intro i j h
  exact ⟨((mem_flip _ _).mp h).1,((mem_flip _ _).mp h).2.1⟩
lemma flip_flip (hf : fits a.1 a.2) : flip (flip a) = a := by
  refine Prod.ext rfl (Finset.ext fun ⟨v,w⟩ => ?_)
  simp only [mem_flip,show (flip a).1 = a.1 from rfl]
  constructor
  · rintro ⟨h1,h2,h3⟩
    exact by_contra fun hn => h3 ⟨h1,h2,hn⟩
  · intro h
    exact ⟨(hf v w h).1,(hf v w h).2,fun e => e.2.2 h⟩

lemma leftover (U W : Finset V) (x y z : V) (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z)
    (h : ∀ v, v ∈ U ↔ x ≠ v ∧ y ≠ v ∧ z ≠ v ∧ v ∉ W)
    (f : ∀ v ∈ W, x ≠ v ∧ y ≠ v ∧ z ≠ v) : #U + #W + 3 = Fintype.card V := by
  let S : Finset V := {x,y,z}
  have e : #S = 3 := by simp [S,h1,h2,h3]
  have hf : W ⊆ Sᶜ := by
    intro v hv
    obtain ⟨hx,hy,hz⟩ := f v hv
    simp [S,hx.symm,hy.symm,hz.symm]
  have eu : U = Sᶜ \ W := by
    ext v
    simp only [h,mem_sdiff,mem_compl,S,mem_insert,mem_singleton]
    tauto
  rw [eu,card_sdiff_add_card_eq_card hf,← e,card_compl]
  exact Nat.sub_add_cancel (card_le_univ S)

lemma flip_rows (ht : trio a.1) (hf : fits a.1 a.2) (v : V) :
    row (flip a).2 v + row a.2 v + 3 = Fintype.card V := by
  apply leftover _ _ v (a.1 0 v) (a.1 1 v) (ht.1 v 0).symm (ht.1 v 1).symm (ht.2 v)
  · intro w; simp [and_assoc]
  · intro w hw
    have he := hf v w (mem_filter.mp hw).2
    exact ⟨he.1,he.2 0,he.2 1⟩

lemma flip_cols (ht : trio a.1) (hf : fits a.1 a.2) (v : V) :
    col (flip a).2 v + col a.2 v + 3 = Fintype.card V := by
  have h1 (k) : v ≠ (a.1 k).symm v := fun h => ht.1 v k ((a.1 k).eq_symm_apply.mp h)
  have h3 : (a.1 0).symm v ≠ (a.1 1).symm v := by
    intro h
    apply ht.2 ((a.1 0).symm v)
    rw [Equiv.apply_symm_apply,h,Equiv.apply_symm_apply]
  apply leftover _ _ v _ _ (h1 0) (h1 1) h3
  · intro w
    simp only [mem_filter,mem_univ,true_and,mem_flip,Fin.forall_fin_two,
      and_assoc]
    grind
  · intro w hw
    obtain ⟨he,hk⟩ := hf w v (mem_filter.mp hw).2
    refine ⟨he.symm,?_,?_⟩
    · exact fun e => hk 0 ((a.1 0).symm_apply_eq.mp e).symm
    · exact fun e => hk 1 ((a.1 1).symm_apply_eq.mp e).symm

end Trail
