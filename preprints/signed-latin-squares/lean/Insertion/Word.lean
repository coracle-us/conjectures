import Insertion.Raising
import AlonTarsiOrders.CircuitPolynomial
/-! Two elementary decompositions of products and permutations. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Insertion
open MvPolynomial Finset Equiv Matrix
open scoped Nat
variable {R S : Type} [CommRing R] [CommRing S] {m n k p : ℕ}
open Ladder (Mat RingX Cell vars)
open AlonTarsiOrders

variable {A : Type} [DecidableEq A]

lemma join_prod (v : Cell m) (s : Finset A) (f : A → RingX m R) :
    join R v (∏ a ∈ s, f a) = ∑ a ∈ s, (join R v (f a)) * ∏ b ∈ s.erase a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,sum_insert ha,erase_insert ha,join_mul,ih,add_comm, mul_comm (∏ i ∈ s, f i) (join R v (f a))]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [erase_insert_of_ne (show a ≠ b by rintro rfl;contradiction),
      prod_insert (fun h => ha (mem_of_mem_erase h))]
    ring

variable [Fintype A]

abbrev Less (a : A) := {x // x ≠ a}

lemma split_prod (a : A) (f : A → R) :
    (∏ i, f i) = f a * ∏ j : Less a, f j := by
  rw [← mul_prod_erase _ _ (mem_univ a),prod_subtype (p:=fun x => x ≠ a) _ (by simp)]

lemma card_less (a : A) : Fintype.card (Less a)+1 = Fintype.card A := by
  have : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨a⟩
  rw [show Fintype.card (Less a)=Fintype.card {x // ¬ x=a} from rfl,
    Fintype.card_subtype_compl,Fintype.card_subtype_eq]
  omega

def put (a : A) (z : Perm (Less a) × Option (Less a)) : Perm A :=
  match z.2 with
  | none => Perm.ofSubtype z.1
  | some b => Perm.ofSubtype z.1 * swap b.val a

omit [Fintype A] in
lemma put_surj (a : A) : Function.Surjective (put a) := by
  intro σ
  by_cases he : σ a=a
  · exact ⟨(skip σ a,none),ofSubtype_skip_of_apply_eq _ he⟩
  have hb : σ⁻¹ a ≠ a := fun h => he (by rw [Perm.inv_eq_iff_eq] at h;exact h.symm)
  exact ⟨(skip σ a,some ⟨σ⁻¹ a,hb⟩),ofSubtype_skip_mul_swap _ he⟩

lemma by_insert {B : Type} [AddCommMonoid B] (a : A) (f : Perm A → B) :
    (∑ σ, f σ) = ∑ τ : Perm (Less a),
      (f (Perm.ofSubtype τ) + ∑ b : Less a, f (Perm.ofSubtype τ * swap (b:A) a)) := by
  have hs : Fintype.card (Perm (Less a) × Option (Less a)) = Fintype.card (Perm A) := by
    rw [Fintype.card_prod,Fintype.card_option,Fintype.card_perm,Fintype.card_perm,
      ← card_less a,Nat.factorial_succ,mul_comm]
  have hb := (Fintype.bijective_iff_surjective_and_card (put a)).mpr ⟨put_surj a,hs⟩
  rw [← Equiv.sum_comp (Equiv.ofBijective _ hb),Fintype.sum_prod_type]
  simp only [Fintype.sum_option]
  rfl

lemma fixed_count (a : A) (τ : Perm (Less a)) :
    numCycles (Perm.ofSubtype τ) = numCycles τ + 1 := by
  rw [numCycles_eq_numCycles_skip_add _ a,skip_ofSubtype,ite_eq_left (ofSubtype_apply_self ..)]

lemma spliced_count (a : A) (τ : Perm (Less a)) (b : Less a) :
    numCycles (Perm.ofSubtype τ * swap (b:A) a) = numCycles τ := by
  rw [numCycles_eq_numCycles_skip_add _ a,skip_ofSubtype_mul_swap,ofSubtype_mul_swap_apply_self,
    ite_eq_right (τ b).2,add_zero]

end Insertion
