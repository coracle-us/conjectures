import Summit.Factor
/-! The longest-length part belongs to its high-displacement ideal. -/
set_option synthInstance.maxSize 4096
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Delta Space Arc arcs encode fixed valid term Forms ends routes)
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] [st : Stage p]
variable {A M : Type}

def together (p : ℕ) [Fact p.Prime] [Stage p] (U : Type) :
    ((U → ZMod (H p)) × (U → ZMod p)) ≃ (U → Big p) :=
  (Equiv.arrowProdEquivProdArrow U (fun _ => ZMod (H p)) (fun _ => ZMod p)).symm.trans
    (Equiv.arrowCongr (Equiv.refl U) (join p))

lemma together_ok (a : A × M → ZMod (H p)) (b : A × M → ZMod p) :
    disps (together p _ (a,b)) = volts first (residual a) steps b := by
  funext q
  rcases q with ⟨u,i⟩|⟨v,i⟩|(⟨i,w⟩|⟨i,w⟩)
  · rfl
  · simp [disps,volts,residual,steps]
  · rfl
  · simp [disps,volts,residual,steps]

lemma together_ends (σ : Perm M) (a : A × M → ZMod (H p)) (b : A × M → ZMod p) :
    endsOf σ (together p _ (a,b)) =
      ends p (pair M) (other σ (fun z => rep (a z))) := by
  funext q
  rcases q with ⟨u,i⟩|⟨v,i⟩|(⟨i,w⟩|⟨i,w⟩)
  · rfl
  · rfl
  · have ha : together p _ (a,b) (i,w) = rep (a (i,w)) + up p (b (i,w)) := rfl
    simp [endsOf,ends,other,ha,roll]
  · rfl

lemma card_Delta (s : ℕ) [NeZero s] : Fintype.card (Delta s) = s-1 := by
  rw [show Fintype.card (Delta s) = Fintype.card {x : ZMod s // ¬ x=0} from rfl,
    Fintype.card_subtype_compl,Fintype.card_subtype_eq,ZMod.card]

variable [Fintype A] [Fintype M] [DecidableEq A] [DecidableEq M]

lemma amount (p : ℕ) [Fact p.Prime] [Stage p] (A M : Type)
    [Fintype A] [DecidableEq A] [Fintype M] (hA : 0 < Fintype.card A) :
    Fintype.card (Families p A) + Fintype.card (A × M) =
      Fintype.card A * (Fintype.card A * H p-1 + Fintype.card M) := by
  rw [Fintype.card_prod,mul_add]
  congr 1
  simp only [Families,Fintype.card_sum,Fintype.card_prod,ZMod.card,Rotation.arc_card,card_Delta]
  have hh := NeZero.pos (H p)
  generalize Fintype.card A = q at *
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hA.ne'
  generalize H p = l at *
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  rw [Nat.succ_sub_one,Nat.succ_sub_one,
    show (j+1)*(h+1)-1=j*h+j+h by rw [Nat.succ_mul,mul_add,mul_one];omega]
  simp only [Nat.succ_eq_add_one]
  ring

theorem high_bound (hp2 : p ≠ 2) (hA : 0 < Fintype.card A) (σ : Perm M) :
    high p A σ ∈ jet p ^ (Fintype.card A * (Fintype.card A * H p-1+Fintype.card M)) := by
  rw [high,sum_comm,← Equiv.sum_comp (together p (A × M)),Fintype.sum_prod_type,
    ← amount p _ _ hA]
  refine Ideal.sum_mem _ fun a _ => ?_
  have h := bundles hp2 (first (p:=p) (A:=A))
    (pair (p:=p) M) (other σ (fun z => rep (a z))) (residual a) steps
  rw [Fintype.sum_prod_type,sum_comm] at h
  simp_rw [together_ok,together_ends]
  exact h

end Summit
