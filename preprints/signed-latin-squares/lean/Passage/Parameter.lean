import Passage.Coordinates
/-! Coefficientwise extraction from the universal parameter polynomial. -/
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

abbrev Family (m : ℕ) (ι : Type) := RingX m (MvPolynomial ι ℤ)
def measured (p : ℕ) (P : Family m ι) : MvPolynomial ι ℤ[X] :=
  weigh (C (Retain.centre p (m-1))) (MvPolynomial.map (MvPolynomial.map Polynomial.C) P)

lemma measured_one (p : ℕ) (j : Ex m) :
    measured p (monomial j (1:MvPolynomial ι ℤ)) = C (measure p (monomial j 1)) := by
  unfold measured measure
  rw [Insertion.map_weigh C]
  simp only [map_monomial,map_one]

lemma measured_single (p : ℕ) (j : Ex m) (a : MvPolynomial ι ℤ) :
    measured p (monomial j a) =
    MvPolynomial.map Polynomial.C a*C (measure p (monomial j 1)) := by
  rw [← measured_one,show monomial j a = C a * monomial j (1:MvPolynomial ι ℤ) by
    rw [C_mul_monomial,mul_one]]
  rw [measured,map_mul,map_C,Insertion.weigh_mul]
  rfl

def piece (j : ι →₀ ℕ) : Family m ι →+ RingX m ℤ :=
  rebase (coeffAddMonoidHom j)

lemma piece_coeff (j : ι →₀ ℕ) (P : Family m ι) (D : Ex m) :
    (piece j P).coeff D=(P.coeff D).coeff j := rfl

lemma extracted (p : ℕ) (j : ι →₀ ℕ) (P : Family m ι) :
    (measured p P).coeff j = measure p (piece j P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q h h' =>
    rw [map_add,measure_add,← h,← h']
    simp only [measured,map_add,Insertion.weigh_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  | monomial D a =>
    rw [piece,rebase_monomial,measured_single,mul_comm _ (C _),coeff_C_mul,coeff_map,mul_comm]
    change _=measure p (monomial D (a.coeff j))
    rw [show monomial D (a.coeff j)=C (a.coeff j)*monomial D 1 by rw [C_mul_monomial,mul_one],
      measure_left]

variable {d : ℕ}

lemma extract_model [Fact p.Prime] (hp : 5 ≤ p) (hm : 0 < m)
    (A B : Grid m) (hd : d+p*area A=m*(m-1))
    (U V : Mat m (MvPolynomial ι ℤ)) (j : ι →₀ ℕ) :
    measure p (piece j (model p d A B U V)) ∈ Summit.precision p m := by
  rw [← extracted,measured,Insertion.model_map]
  obtain ⟨c,hc,t,he⟩ := Insertion.model_price C
    (Insertion.detect_map ι (Insertion.detect_poly p)) hm hp A B hd
    (U.map (MvPolynomial.map Polynomial.C)) (V.map (MvPolynomial.map Polynomial.C))
  rw [he,coeff_C_mul]
  exact Ideal.mul_mem_right _ _ hc

end Passage
