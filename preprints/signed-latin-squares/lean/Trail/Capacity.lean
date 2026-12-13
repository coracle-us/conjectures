import Trail.Blocks
/-! # Capacity and equality on whole blocks -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {p : ℕ} [Fact p.Prime] {a : Table (Nodes p)} {g : Trans p}

def blk (p : ℕ) [Fact p.Prime] (b : Bool) := univ.image (@pt p b)
def out (a : Table (Nodes p)) (v : Nodes p) := univ.filter fun x => (v,x) ∈ a.2
def into (a : Table (Nodes p)) (v : Nodes p) := univ.filter fun x => (x,v) ∈ a.2

@[simp] lemma mem_out (v w : Nodes p) : w ∈ out a v ↔ (v,w) ∈ a.2 := by simp [out]
@[simp] lemma mem_into (v w : Nodes p) : w ∈ into a v ↔ (w,v) ∈ a.2 := by simp [into]
@[simp] lemma card_out (v : Nodes p) : #(out a v) = row a.2 v := rfl
lemma card_into (ha : good a) (v : Nodes p) : #(into a v) = row a.2 v := (ha.2.2 v).symm
@[simp] lemma mem_blk (b c : Bool) (x : ZMod p) : pt c x ∈ blk p b ↔ c=b := by
  simp [blk,eq_comm]
@[simp] lemma none_blk (b : Bool) : (none : Nodes p) ∉ blk p b := by simp [blk]
@[simp] lemma card_blk (b : Bool) : #(blk p b) = p := by
  rw [blk,card_image_of_injective _ (show Function.Injective (@pt p b) by
        intro x y h; exact ((pt_inj _ _ _ _).mp h).2),card_univ,ZMod.card p]
@[simp] lemma card_rest (b : Bool) : #(blk p b)ᶜ = p+1 := by
  rw [card_compl,size,card_blk]
  omega

lemma capacity (ha : good a) {v : Nodes p} {b : Bool}
    (hv : normal p a v) (v1 : v ∉ blk p b) (v2 : a.1 0 v ∉ blk p b) :
    ∃ x : ZMod p, (v,pt b x) ∈ a.2 := by
  have hd := (occ_all _ _).mp hv.1 0
  have e1 := mem_compl.mpr v1
  have e2 := mem_erase.mpr ⟨hd,mem_compl.mpr v2⟩
  by_contra! h
  have he : out a v ⊆ ((blk p b)ᶜ.erase v).erase (a.1 0 v) := by
    intro w hw
    have e := (mem_out v w).mp hw
    obtain ⟨h1,h2⟩ := ha.2.1 _ _ e
    refine mem_erase.mpr ⟨(h2 0).symm,mem_erase.mpr ⟨h1.symm,mem_compl.mpr ?_⟩⟩
    intro hx
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    exact h x e
  have hle := card_le_card he
  rw [card_erase_of_mem e2,card_erase_of_mem e1,card_rest,card_out,hv.2] at hle
  have := (Fact.out (p:=p.Prime)).pos
  omega

lemma full_out {v : Nodes p} {b : Bool} (hv : normal p a v)
    (h : ∀ x : ZMod p, (v,pt b x) ∈ a.2) : out a v = blk p b := by
  symm
  apply eq_of_subset_of_card_le _ (by rw [card_out,hv.2,card_blk])
  intro w hw
  obtain ⟨x,_,rfl⟩ := mem_image.mp hw
  exact (mem_out _ _).mpr (h x)

lemma full_twins {S : Finset (Nodes p)} {b : Bool} (hc : 2 < #S)
    (e : ∀ v ∈ S, out a v = blk p b) : twins p a := by
  obtain ⟨i,j,r,hi,hj,hr,hij,hir,hjr⟩ := two_lt_card_iff.mp hc
  have er (v) (h : v ∈ S) : row a.2 v = p := by rw [← card_out,e v h,card_blk]
  refine ⟨i,j,r,hij,hir,hjr,er i hi,er j hj,?_,?_⟩
  · rw [er r hr]; exact (Fact.out (p:=p.Prime)).pos
  · intro x; rw [← mem_out,e i hi,← mem_out j,e j hj]

lemma moving_normal (hp : 3 ≤ p) (h : turn g a = a) {b : Bool} (hb : g b ≠ 0)
    (few : #(deviations p a) < 3) (x : ZMod p) : normal p a (pt b x) := by
  classical
  by_contra hn
  have hh : blk p b ⊆ deviations p a := by
    intro w hw
    obtain ⟨y,_,rfl⟩ := mem_image.mp hw
    have e := t_norm (turn_scale h ((y-x)/g b)) (pt b x)
    rw [rot_pt,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hb,add_sub_cancel] at e
    exact mem_filter.mpr ⟨mem_univ _,e.not.mpr hn⟩
  have := card_le_card hh
  rw [card_blk] at this
  omega

end Trail
