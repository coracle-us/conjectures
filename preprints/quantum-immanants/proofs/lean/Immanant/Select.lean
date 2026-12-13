import Immanant.Variables

/-! Projecting a multiset immanant to an exponent vector of a permutation. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Immanant
open Finset Equiv
variable {K : Type} [Field K] {v : K} {n r : ℕ}

open MvPolynomial

def expnt (a b : Fin r → Fin 3) (s : W r) : Fin 9 →₀ ℕ :=
  ∑ i, Finsupp.single (slot (a i) (b (s i))) 1

def permVec (s : W 3) := expnt id id s

lemma mass (a b : Fin r → Fin 3) (s : W r) :
    Finsupp.degree (expnt a b s) = r := by
  simp [expnt,map_sum]

lemma hit {a b : Fin r → Fin 3} {s : W r} {w : W 3}
    (h : expnt a b s = permVec w) (i : Fin 3) :
    ∃ j, a j = i ∧ b (s j) = w i := by
  have he : 1 ≤ (permVec w) (slot i (w i)) := by
    rw [permVec,expnt,Finsupp.finsetSum_apply]
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
    simp
  rw [← h,expnt,Finsupp.finsetSum_apply] at he
  by_contra! hn
  rw [sum_eq_zero] at he
  · omega
  intro j _
  have hx : slot (a j) (b (s j)) ≠ slot i (w i) :=
    fun hz => hn j (unique_slot hz).1 (unique_slot hz).2
  simp [hx]

lemma sorted_id {a : Fin 3 → Fin 3} (ha : Monotone a) (he : Function.Surjective a) :
    a = id := by
  have hf := ha.strictMono_of_injective he.bijective_of_finite.1
  have h0 : a 0 < a 1 := hf (by decide)
  have h1 : a 1 < a 2 := hf (by decide)
  funext i
  fin_cases i <;> simp <;> omega

lemma sorted_hit {a b : Fin 3 → Fin 3} (ha : Monotone a) (hb : Monotone b)
    {s w : W 3} (h : expnt a b s = permVec w) :
    a = id ∧ b = id ∧ s = w := by
  have he : a = id := sorted_id ha (fun i => (hit h i).imp fun _ hi => hi.1)
  have hg : b = id := by
    apply sorted_id hb
    intro i
    obtain ⟨j,_,hj⟩ := hit h (w.symm i)
    exact ⟨s j,by simpa using hj⟩
  subst a b
  refine ⟨rfl,rfl,Equiv.ext fun i => ?_⟩
  obtain ⟨j,hj,hj'⟩ := hit h i
  change j=i at hj
  exact hj ▸ hj'

lemma prod_vars {ι : Type} (f : ι → Fin 9) (J : Finset ι) :
    (∏ i ∈ J, X (f i) : Grid K) = monomial (∑ i ∈ J, Finsupp.single (f i) 1) 1 := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J h ih =>
    rw [prod_insert h,sum_insert h,ih,X,monomial_mul_monomial,one_mul]

def coord (w : W 3) (A : Grid K) := A.coeff (permVec w)

lemma coord_im (a b : Fin r → Fin 3) (f : W r → K) (w : W 3) :
    coord w (im (fresh K) a b f) =
      ∑ s : W r, if expnt a b s = permVec w then f s else 0 := by
  rw [coord,im,coeff_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [fresh]
  simp only [Matrix.of_apply,algebraMap_eq,coeff_C_mul,prod_vars,coeff_monomial,expnt]
  split <;> rename_i h <;> simp [h]

lemma select_size {a b : Fin r → Fin 3} (h : r ≠ 3) (f : W r → K) (w : W 3) :
    coord w (im (fresh K) a b f) = 0 := by
  rw [coord_im]
  refine sum_eq_zero fun s _ => ite_eq_right ?_
  intro he
  apply h
  rw [← mass a b s,he,permVec,mass]

lemma select_order {a b : Fin 3 → Fin 3} (ha : Monotone a) (hb : Monotone b)
    (f : W 3 → K) (w : W 3) :
    coord w (im (fresh K) a b f) = if a = id ∧ b = id then f w else 0 := by
  classical
  rw [coord_im,sum_eq_single w]
  · split
    next he => exact (ite_eq_left ⟨(sorted_hit ha hb he).1,(sorted_hit ha hb he).2.1⟩).symm
    next he => exact (ite_eq_right (by rintro ⟨rfl,rfl⟩;exact he rfl)).symm
  · exact fun s _ h => ite_eq_right fun he => h (sorted_hit ha hb he).2.2
  simp

end Immanant
