import Insertion.Chosen
/-! Taking parameter coefficients without changing the arc degree. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Passage
open MvPolynomial Finset Equiv Matrix
open scoped Nat
variable {R S : Type} [CommRing R] [CommRing S] {m n k p : ℕ}
open Ladder (Mat RingX Cell vars)
open scoped Polynomial
open Insertion (weigh model)
open Flags (Grid)
open Socle (value area)
open Ladder (Ex)
variable {ι : Type}

def rebase (a : R →+ S) : MvPolynomial ι R →+ MvPolynomial ι S :=
  AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom a).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

lemma rebase_coeff (a : R →+ S) (P : MvPolynomial ι R) (j : ι →₀ ℕ) :
    (rebase a P).coeff j=a (P.coeff j) := rfl

lemma rebase_homogeneous (a : R →+ S) {P : MvPolynomial ι R} (h : P.IsHomogeneous n) :
    (rebase a P).IsHomogeneous n := fun d hd => h (d:=d) (fun he => hd (by
      rw [rebase_coeff,he,map_zero]))

lemma rebase_monomial (a : R →+ S) (j : ι →₀ ℕ) (x : R) :
    rebase a (monomial j x)=monomial j (a x) := by
  classical
  ext u
  rw [rebase_coeff,coeff_monomial,coeff_monomial]
  split <;> simp

def measure (p : ℕ) (P : RingX m ℤ) : ℤ[X] :=
  weigh (Retain.centre p (m-1)) (MvPolynomial.map Polynomial.C P)

lemma measure_zero (p m : ℕ) : measure p (0:RingX m ℤ)=0 := by
  simp [measure,weigh,Insertion.moment]
lemma measure_add (p : ℕ) (P Q : RingX m ℤ) :
    measure p (P+Q)=measure p P+measure p Q := by
  simp only [measure,map_add,Insertion.weigh_add]
lemma measure_left (p : ℕ) (a : ℤ) (P : RingX m ℤ) :
    measure p (C a*P)=Polynomial.C a*measure p P := by
  simp only [measure,map_mul,map_C,Insertion.weigh_mul]

def good (p m : ℕ) : Submodule ℤ (RingX m ℤ) where
  carrier := {P | IsHomogeneous P (m*(m-1)) ∧ measure p P ∈ Summit.precision p m}
  zero_mem' := by
    refine ⟨(mem_homogeneousSubmodule ..).mp (Submodule.zero_mem _),?_⟩
    rw [measure_zero]; exact Ideal.zero_mem _
  add_mem' := by
    rintro P Q ⟨hP,eP⟩ ⟨hQ,eQ⟩
    exact ⟨hP.add hQ,by rw [measure_add]; exact Ideal.add_mem _ eP eQ⟩
  smul_mem' := by
    rintro a P ⟨hP,eP⟩
    refine ⟨?_,?_⟩
    · exact (mem_homogeneousSubmodule ..).mp (Submodule.smul_mem _ a
        ((mem_homogeneousSubmodule ..).mpr hP))
    · rw [smul_eq_C_mul,measure_left]
      exact Ideal.mul_mem_left _ _ eP

lemma mem_good {P : RingX m ℤ} : P ∈ good p m ↔
    IsHomogeneous P (m*(m-1)) ∧ measure p P ∈ Summit.precision p m := Iff.rfl

end Passage
