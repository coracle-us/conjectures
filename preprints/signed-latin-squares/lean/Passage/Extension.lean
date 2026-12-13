import Passage.Degree
import Passage.Parameter
/-! Evaluations in an extension field are spanned by integral coefficient vectors. -/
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

variable {K ι : Type} [Field K] {d : ℕ}

def base (K : Type) [Field K] (p m : ℕ) : Submodule K (RingX m K) :=
  Submodule.span K ((MvPolynomial.map (Int.castRingHom K)) '' (good p m : Set (RingX m ℤ)))

lemma combine (a : MvPolynomial ι ℤ →+* K) (P : Family m ι) (L : Submodule K (RingX m K))
    (h : ∀ j, MvPolynomial.map (Int.castRingHom K) (piece j P) ∈ L) :
    MvPolynomial.map a P ∈ L := by
  classical
  let T := P.support.biUnion fun D => (P.coeff D).support
  have h1 (D : Ex m) : (P.coeff D).support ⊆ T := by
    intro j hj
    have hd : D ∈ P.support := mem_support_iff.mpr (by
      intro h0
      rw [h0] at hj
      simp at hj)
    exact mem_biUnion.mpr ⟨D,hd,hj⟩
  let f (j : ι →₀ ℕ) := a (monomial j 1) • MvPolynomial.map (Int.castRingHom K) (piece j P)
  have h2 : MvPolynomial.map a P = ∑ j ∈ T, f j := by
    ext D
    rw [coeff_map,MvPolynomial.coeff_sum,as_sum (P.coeff D),map_sum]
    refine Eq.trans ?_ (sum_subset (h1 D) ?_)
    · refine sum_congr rfl fun j _ => ?_
      rw [show monomial j ((P.coeff D).coeff j) =
          (monomial j 1)*C ((P.coeff D).coeff j) by rw [mul_comm,C_mul_monomial,mul_one]]
      simp only [f,coeff_smul,coeff_map,piece_coeff,smul_eq_mul,map_mul,Int.coe_castRingHom]
      have hz (x : ℤ) : a (C x)=(x:K) := by
        have h := map_intCast (a.comp (C : ℤ →+* MvPolynomial ι ℤ)) x
        simpa only [Int.cast_id,RingHom.comp_apply] using h
      rw [hz]
    · intro j _ hj
      have hj' := not_not.mp (mt mem_support_iff.mpr hj)
      simp only [f,coeff_smul,coeff_map,piece_coeff,hj',map_zero,smul_zero]
  rw [h2]
  exact L.sum_mem fun i _ => L.smul_mem _ (h i)

lemma model_mem [Fact p.Prime] (hp : 5 ≤ p) (hm : 0 < m)
    (A B : Grid m) (hd : d+p*area A=m*(m-1))
    (hB : area B+Ladder.size (Ladder.load m (p-1) d)=d) (U V : Mat m K) :
    model p d A B U V ∈ base K p m := by
  let a := eval₂Hom (Int.castRingHom K) (id : K → K)
  let F (W : Mat m K) := W.map (X : K → MvPolynomial K ℤ)
  have he (W : Mat m K) : (F W).map a = W := by
    ext i j
    simp only [F,a,Matrix.map_apply,eval₂Hom_X',id_eq]
  rw [← he U,← he V,← Insertion.model_map]
  refine combine _ _ _ fun j => Submodule.subset_span ?_
  refine ⟨_,mem_good.mpr ⟨?_,extract_model hp hm A B hd (F U) (F V) j⟩,rfl⟩
  exact rebase_homogeneous _ (model_degree A B hd hB _ _)

end Passage
