import Summit.Precision
import Ladder.Fill
/-! Which linear factors of a flag give a root, with multiplicity. -/
set_option autoImplicit false
noncomputable section
namespace Retain
open Finset Polynomial Summit
open scoped Nat
variable {p n m k l r h d x w j u i : ℕ}

abbrev Pair := Σ _ : ℕ, ℕ

def kept (p r l w : ℕ) := Bridge.h p r w - l
def entries (p h : ℕ) : Finset Pair :=
  (range h).sigma fun u => range (u/(p-1)+1)
def roots (p r l : ℕ) : Finset Pair :=
  (range r).sigma fun j => range (kept p r l (j+1))

/-- Enumerate i from the top of the interval, not from zero. -/
def place (p e l : ℕ) (q : Pair) : Pair :=
  ⟨p*(q.1+1)-e-(q.1-l-q.2)-1,q.1-l-q.2⟩

variable {e : ℕ}

lemma allowed (hp : 2 ≤ p) (hr : r=e+h) (hl : l=e/p)
    (hz : i < kept p r l (j+1)) :
    j-l-i+l+i=j ∧ e+(p*(j+1)-e-(j-l-i)-1)+1+(j-l-i)=p*(j+1) ∧
    p*(j+1)-e-(j-l-i)-1 < h ∧
    j-l-i ≤ (p*(j+1)-e-(j-l-i)-1)/(p-1) := by
  unfold kept Bridge.h at hz
  have h0 : i+l < j+1 := by omega
  have h1 : (j+1)*(p-1)+(j+1)=p*(j+1) := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega),mul_comm]
  have hp0 : 0 < p := by omega
  have h2 : e < p*(l+1) := by rw [hl];exact Nat.lt_mul_div_succ _ hp0
  have h3 : p*(j-l-i)+(p*(l+1)) ≤ p*(j+1) := by
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have h4 : (j-l-i)*(p-1)+(j-l-i)=p*(j-l-i) := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega),mul_comm]
  rw [Nat.le_div_iff_mul_le (by omega)]
  omega

lemma info (hp : 2 ≤ p) (hr : r=e+h) (hl : l=e/p)
    {q : Pair} (hq : q ∈ roots p r l) :
    place p e l q ∈ entries p h ∧
    e+(place p e l q).1+1+(place p e l q).2=p*(q.1+1) ∧
    (place p e l q).2+l+q.2=q.1 := by
  obtain ⟨j,i⟩ := q
  simp only [roots,mem_sigma,mem_range] at hq
  obtain ⟨h0,h1,h2,h3⟩ := allowed hp hr hl hq.2
  exact ⟨mem_sigma.mpr ⟨mem_range.mpr h2,mem_range.mpr (Nat.lt_succ_of_le h3)⟩,h1,h0⟩

lemma distinct (hp : 2 ≤ p) (hr : r=e+h) (hl : l=e/p) :
    Set.InjOn (place p e l) (roots p r l : Set Pair) := by
  rintro ⟨j,i⟩ h1 ⟨j',i'⟩ h2 he
  obtain ⟨_,hu,hv⟩ := info hp hr hl h1
  obtain ⟨_,hu',hv'⟩ := info hp hr hl h2
  rw [he] at hu hv
  have heq : j+1=j'+1 := Nat.eq_of_mul_eq_mul_left (show 0 < p by omega) (hu.symm.trans hu')
  have hj : j=j' := Nat.succ.inj heq
  subst j'
  have hi : i=i' := Nat.add_left_cancel (hv.trans hv'.symm)
  rw [hi]

end Retain
