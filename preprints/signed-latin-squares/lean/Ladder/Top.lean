import Ladder.Stain
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset Equiv Matrix Flags Socle
variable {r m n t i j k p d h q b a z e : ℕ}
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {A B : Grid m} {w : R} {Y : Matrix (Fin m) (Fin m) R}
open MvPolynomial
variable {F : R →ₗ[K] K}

abbrev Cell (m : ℕ) := Fin m × Fin m
abbrev Ex (m : ℕ) := Cell m →₀ ℕ
abbrev RingX (m : ℕ) (S : Type) [CommRing S] := MvPolynomial (Cell m) S

def tab (D : Grid m) : Ex m := Finsupp.equivFunOnFinite.symm (fun s => D s.1 s.2)

@[simp] lemma tab_apply (D : Grid m) (i j : Fin m) : tab D (i,j) = D i j := rfl

lemma tab_add (A B : Grid m) : tab (A+B) = tab A + tab B := by
  ext ⟨i,j⟩
  rfl

lemma tab_smul (a : ℕ) (A : Grid m) : tab (a • A) = a • tab A := by
  ext ⟨i,j⟩
  simp

lemma tab_sum {ι : Type} (S : Finset ι) (A : ι → Grid m) :
    tab (∑ i ∈ S, A i) = ∑ i ∈ S, tab (A i) := by
  ext ⟨i,j⟩
  simp [Finset.sum_apply,Finsupp.finsetSum_apply]

def wt (D : Ex m) : ℤ :=
  D.sum (fun u d => (d : ℤ) * ((3*(m:ℤ))^2 - ((u.1.val:ℤ)+u.2.val)^2))

lemma wt_add (A B : Ex m) : wt (A+B) = wt A + wt B :=
  Finsupp.sum_add_index' (by simp) (by simp [add_mul])

lemma wt_sum {ι : Type} (S : Finset ι) (A : ι → Ex m) :
    wt (∑ u ∈ S, A u) = ∑ u ∈ S, wt (A u) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [wt]
  | insert i S hi ih => rw [sum_insert hi,sum_insert hi,wt_add,ih]

def Top (P : RingX m R) (D : Ex m) (w : R) : Prop :=
  P.coeff D = w ∧ ∀ b, P.coeff b ≠ 0 → b = D ∨ wt b < wt D

variable {P Q : RingX m R} {D E : Ex m} {z : R}

lemma Top.mul (h : Top P D w) (g : Top Q E z) :
    Top (P*Q) (D+E) (w*z) := by
  have key : ∀ a b, P.coeff a ≠ 0 → Q.coeff b ≠ 0 →
      (a = D ∧ b = E) ∨ wt (a+b) < wt (D+E) := by
    intro a b ha hb
    rw [wt_add,wt_add]
    rcases h.2 _ ha with rfl|h₁ <;> rcases g.2 _ hb with rfl|h₂
    · exact Or.inl ⟨rfl,rfl⟩
    all_goals right; omega
  constructor
  · rw [coeff_mul, sum_eq_single_of_mem (D,E) (HasAntidiagonal.mem_antidiagonal.mpr rfl)]
    · exact congrArg₂ (· * ·) h.1 g.1
    · rintro ⟨a,b⟩ hab hn
      have he : a + b = D + E := HasAntidiagonal.mem_antidiagonal.mp hab
      by_contra h₀
      have ha : P.coeff a ≠ 0 := left_ne_zero_of_mul h₀
      have hb : Q.coeff b ≠ 0 := right_ne_zero_of_mul h₀
      rcases key a b ha hb with ⟨rfl,rfl⟩|hlt
      · exact hn rfl
      · rw [he] at hlt
        exact lt_irrefl _ hlt
  · intro f hf
    rw [coeff_mul] at hf
    obtain ⟨⟨a,b⟩,hab,h₀⟩ := exists_ne_zero_of_sum_ne_zero hf
    have he : a + b = f := HasAntidiagonal.mem_antidiagonal.mp hab
    rw [← he]
    rcases key a b (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀) with ⟨rfl,rfl⟩|hlt
    · exact Or.inl rfl
    · exact Or.inr hlt

lemma Top.one : Top (1 : RingX m R) 0 1 := by
  refine ⟨by simp, fun a ha => Or.inl ?_⟩
  by_contra h
  simp [coeff_one, Ne.symm h] at ha

lemma Top.pow (h : Top P D w) (k : ℕ) : Top (P^k) (k • D) (w^k) := by
  induction k with
  | zero => simpa using (Top.one (m:=m) (R:=R))
  | succ a ih => rw [pow_succ,pow_succ,succ_nsmul]; exact ih.mul h

lemma Top.prod {ι : Type} (s : Finset ι) (f : ι → RingX m R) (d : ι → Ex m) (w : ι → R)
    (h : ∀ i, Top (f i) (d i) (w i)) :
    Top (∏ i ∈ s, f i) (∑ i ∈ s, d i) (∏ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Top.one (m:=m) (R:=R))
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi,prod_insert hi]
    exact (h i).mul ih

end Ladder
