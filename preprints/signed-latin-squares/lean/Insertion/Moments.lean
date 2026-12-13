import Insertion.Word
/-! The matrix insertion moment is a cycle-weighted permutation sum. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Insertion
open MvPolynomial Finset Equiv Matrix
open scoped Nat
variable {R S : Type} [CommRing R] [CommRing S] {m n k p : ℕ}
open Ladder (Mat RingX Cell vars)
open AlonTarsiOrders
variable {A : Type} [DecidableEq A] [Fintype A]

def wire (v : A → Cell m) (σ : Perm A) (i : A) : Cell m := ((v i).1,(v (σ i)).2)
def strip (a : A) (v : A → Cell m) : Less a → Cell m := fun i => v i
def score (T : R) (v : A → Cell m) (σ : Perm A) : RingX m R :=
  C (T^numCycles σ) * ∏ i, X (wire v σ i)

lemma alone (T : R) (v : A → Cell m) (a : A) (τ : Perm (Less a)) :
    score T v (Perm.ofSubtype τ) = C T * X (v a) * score T (strip a v) τ := by
  rw [score,score,fixed_count,pow_succ,map_mul,split_prod a]
  simp only [wire,ofSubtype_apply_self,Perm.ofSubtype_apply_coe,strip,Prod.mk.eta]
  ring

lemma splice (v : A → Cell m) (a : A) (τ : Perm (Less a)) (b : Less a) :
    (∏ i, X (wire v (Perm.ofSubtype τ * swap (b:A) a) i) : RingX m R) =
    join R (v a) (X (wire (strip a v) τ b)) *
      ∏ i ∈ univ.erase b, X (wire (strip a v) τ i) := by
  let σ := Perm.ofSubtype τ * swap (b:A) a
  rw [split_prod a,← mul_prod_erase _ (fun i : Less a => X (wire v σ i)) (mem_univ b)]
  have ht : (∏ i ∈ univ.erase b, X (wire v σ i) : RingX m R) =
      ∏ i ∈ univ.erase b, X (wire (strip a v) τ i) := by
    apply prod_congr rfl
    intro i hi
    rw [wire,ofSubtype_mul_swap_apply_of_ne a τ b i (mem_erase.mp hi).1]
    rfl
  rw [ht,join_X]
  simp only [wire,σ,ofSubtype_mul_swap_apply_self,ofSubtype_mul_swap_apply_arc,strip]
  ring

lemma attach (T : R) (v : A → Cell m) (a : A) (τ : Perm (Less a)) :
    push T (v a) (score T (strip a v) τ) =
      score T v (Perm.ofSubtype τ) +
      ∑ b : Less a, score T v (Perm.ofSubtype τ * swap (b:A) a) := by
  rw [push_apply,alone,add_comm]
  congr 1
  rw [score,join_mul,join_C,mul_zero,add_zero,join_prod,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [score,spliced_count,splice]

omit [DecidableEq A] [Fintype A] in
lemma empty_cycles [IsEmpty A] (σ : Perm A) : numCycles σ=0 := by
  rw [numCycles]
  simp

theorem expand (T : R) (v : A → Cell m) :
    moment T (∏ a, X (v a)) = ∑ σ, score T v σ := by
  suffices h : ∀ n : ℕ, ∀ {B : Type} [DecidableEq B] [Fintype B], Fintype.card B=n →
      ∀ w : B → Cell m, moment T (∏ a, X (w a)) = ∑ σ, score T w σ from h _ rfl v
  intro n
  induction n with
  | zero =>
    intro B _ _ h w
    let _ := Fintype.card_eq_zero_iff.mp h
    simp [moment,score,empty_cycles]
  | succ n ih =>
    intro B _ _ h w
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card B by omega)
    have ha : Fintype.card (Less a)=n := by have := card_less a;omega
    rw [split_prod a,moment_X,ih ha (fun j => w j.val),map_sum,by_insert a]
    exact sum_congr rfl fun τ _ => attach .. 

end Insertion
