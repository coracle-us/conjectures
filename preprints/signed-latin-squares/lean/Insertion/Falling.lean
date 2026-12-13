import Insertion.Moments
/-! The sign-weighted cycle enumerator and principal minors. -/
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

def falling (T : R) (k : ℕ) := ∏ i ∈ range k, (T-i)
def sgn (R : Type) [CommRing R] (σ : Perm A) : R := ((Perm.sign σ : ℤ):R)

lemma sgn_mul (σ τ : Perm A) : sgn R (σ*τ)=sgn R σ * sgn R τ := by
  simp [sgn]

lemma signed_cycles (T : R) (A : Type) [DecidableEq A] [Fintype A] :
    ∑ σ : Perm A, sgn R σ * T^numCycles σ = falling T (Fintype.card A) := by
  suffices h : ∀ n : ℕ, ∀ B : Type, [DecidableEq B] → [Fintype B] → Fintype.card B=n →
      (∑ σ : Perm B, sgn R σ * T^numCycles σ) = falling T n from h _ A rfl
  intro n
  induction n with
  | zero =>
    intro B _ _ h
    let _ := Fintype.card_eq_zero_iff.mp h
    simp [sgn,empty_cycles,falling,show (default : Perm B)=1 from Subsingleton.elim _ _]
  | succ n ih =>
    intro B _ _ h
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card B by omega)
    have ha : Fintype.card (Less a)=n := by have := card_less a;omega
    rw [falling,prod_range_succ,← falling,← ih _ ha,sum_mul,by_insert a]
    refine sum_congr rfl fun τ _ => ?_
    have hc (b : Less a) : sgn R (Perm.ofSubtype τ * swap (b:B) a) = -sgn R τ := by
      simp [sgn,Perm.sign_ofSubtype,Perm.sign_swap b.2]
    have ht : sgn R (Perm.ofSubtype τ)=sgn R τ := by simp [sgn,Perm.sign_ofSubtype]
    simp only [fixed_count,spliced_count,ht,hc,pow_succ,sum_const,card_univ,ha,nsmul_eq_mul]
    ring

def box (R : Type) [CommRing R] (u w : A → Fin m) : RingX m R := ((vars m R).submatrix u w).det

lemma box_sum (R : Type) [CommRing R] (u w : A → Fin m) :
    box R u w = ∑ σ : Perm A, C (sgn R σ)* ∏ i, X (u (σ i),w i) := by
  simp only [box,Matrix.det_apply',Matrix.submatrix_apply,Ladder.vars,Matrix.of_apply,sgn,map_intCast]

lemma signed_wires (T : R) (u w : A → Fin m) (τ : Perm A) :
    (∑ σ : Perm A, C (sgn R σ) * score T (fun i => (u (σ i),w i)) τ) =
    C (sgn R τ*T^numCycles τ) * box R u w := by
  rw [box_sum,mul_sum,← Equiv.sum_comp (Equiv.mulRight τ)]
  refine sum_congr rfl fun σ _ => ?_
  change C (sgn R (σ*τ)) * score T (fun i => (u ((σ*τ) i),w i)) τ=_
  have he : (∏ i, X (wire (fun j => (u ((σ*τ) j),w j)) τ i) : RingX m R)=
      ∏ i, X (u (σ i),w i) :=
    Fintype.prod_equiv τ _ _ (fun _ => rfl)
  rw [score,he,sgn_mul,map_mul,map_mul]
  ring

theorem box_eigen (T : R) (u w : A → Fin m) :
    moment T (box R u w) = C (falling T (Fintype.card A)) * box R u w := by
  have hm (σ : Perm A) :
      moment T (C (sgn R σ)*∏ i, X (u (σ i),w i)) =
        ∑ τ : Perm A, C (sgn R σ) * score T (fun i => (u (σ i),w i)) τ := by
    rw [moment,map_mul,Module.End.mul_apply,op_C,← moment,expand T (fun i => (u (σ i),w i)),mul_sum]
  conv => lhs; rw [box_sum]
  rw [show ∀ f : Perm A → RingX m R, moment T (∑ σ, f σ) = ∑ σ, moment T (f σ) by
    intro f; rw [moment,map_sum,LinearMap.sum_apply]; rfl]
  simp_rw [hm]
  rw [sum_comm,← signed_cycles T A,map_sum,sum_mul]
  exact sum_congr rfl fun τ _ => signed_wires .. 

end Insertion
