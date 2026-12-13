import Ladder.Affine
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset Equiv Matrix Flags Socle
variable {r m n t i j k p d h q b a z e : ℕ}
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {A B : Grid m} {w : R} {Y : Matrix (Fin m) (Fin m) R}
open MvPolynomial
variable {F : R →ₗ[K] K}

def sgn (k : Fin m) : ℤˣ := Perm.sign (Fin.revPerm (n:=k.val+1))

lemma top_head (U V : Mat m R) (k : Fin m) :
    Top (head (affine U V) k) (tab (back k)) (((sgn k : ℤ) : R) * head V k) := by
  rw [head_affine,←mark_back]
  constructor
  · rw [coeff_sum,sum_eq_single_of_mem (deflect k) (mem_univ _)]
    · rw [coeff_monomial,ite_eq_left rfl,segment_back]
      rfl
    intro g _ hn
    rw [coeff_monomial]
    by_cases hh : (segment U V k g).det = 0
    · simp [hh]
    exact ite_eq_right (fun he => (mark_strict k g (segment_inj U V k g hh) hn).ne (congrArg wt he))
  intro d hd
  rw [coeff_sum] at hd
  obtain ⟨g,_,hg⟩ := exists_ne_zero_of_sum_ne_zero hd
  rw [coeff_monomial] at hg
  split at hg
  next he =>
    subst d
    by_cases h : g = deflect k
    · exact Or.inl (by rw [h])
    exact Or.inr (mark_strict k g (segment_inj U V k g hg) h)
  next => exact False.elim (hg rfl)

def flagSign (N : Rates m) : ℤˣ := ∏ i, sgn i ^ N i

theorem coeff_flag (U V : Mat m R) (N : Rates m) :
    (flag (affine U V) N).coeff (tab (stain N)) = ((flagSign N : ℤ) : R) * flag V N := by
  have h := Top.prod univ (fun i => head (affine U V) i ^ N i)
    (fun i => N i • tab (back i)) (fun i => (((sgn i : ℤ) : R)*head V i) ^ N i)
    (fun i => (top_head U V i).pow (N i))
  have he := h.1
  simp only [mul_pow,prod_mul_distrib] at he
  have hs : ((flagSign N : ℤ) : R) = ∏ i, ((sgn i : ℤ) : R) ^ N i := by
    let g := (Int.castRingHom R).toMonoidHom.comp (Units.coeHom ℤ)
    change g (∏ i, sgn i ^ N i) = ∏ i, g (sgn i) ^ N i
    simp only [map_prod,map_pow]
  simp only [flag,stain,tab_sum,tab_smul,he,hs]

lemma digit_below (N : Rates m) (hn : ∀ i, N i < p) (hp : 0 < p) (s : Cell m) :
    tab (stain N) s < p := by
  obtain ⟨i,j⟩ := s
  rw [tab_apply,stain_apply]
  split <;> first | apply hn | exact hp

end Ladder
