import Rotation.Labels
/-!
# Removing exactly the parallel families moved by a translation
-/
set_option autoImplicit false
noncomputable section
namespace Rotation
open Finset Equiv Polynomial AlonTarsiOrders
variable {p : ℕ} [Fact p.Prime] {B R F V : Type}

abbrev Live (d : B → ZMod p) := {i // d i ≠ 0}
abbrev Stay (d : B → ZMod p) := {i // ¬ d i ≠ 0}

def scale (d : B → ZMod p) : Perm (ZMod p × Live d) where
  toFun z := (d z.2 * z.1,z.2)
  invFun z := (z.1 / d z.2,z.2)
  left_inv z := by simp [z.2.property]
  right_inv z := Prod.ext (mul_div_cancel₀ _ z.2.property) rfl

def parts (R : Type) (d : B → ZMod p) :
    Space p (Live d) (Space p (Stay d) R) ≃ Space p B R :=
  (Equiv.sumCongr (scale d) (Equiv.refl _)).trans
  ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr
    ((Equiv.prodSumDistrib _ _ _).symm.trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.sumCompl (fun i => d i ≠ 0))))
    (Equiv.refl _)))

lemma parts_comm (d : B → ZMod p) (z : Space p (Live d) (Space p (Stay d) R)) :
    move d (parts R d z) = parts R d (spin p (Live d) (Space p (Stay d) R) z) := by
  rcases z with ⟨u,i⟩|(⟨u,i⟩|r)
  · change Sum.inl (α:=ZMod p × B) (β:=R) (d i*u+d i,(i:B)) = Sum.inl (d i*(u+1),(i:B))
    rw [mul_add,mul_one]
  · change Sum.inl (α:=ZMod p × B) (β:=R) (u+d i,(i:B)) = Sum.inl (u,(i:B))
    rw [not_ne_iff.mp i.property,add_zero]
  · rfl

variable [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]

def liveWeight (g : B → V × V) (d : B → ZMod p)
    (π : Perm (Live d)) (s : Live d → ZMod p) : ℤ[X] :=
  signed (fun z => g (z.2: B)) (fun z => d (z.2:B) * z.1) (skew π s)

lemma parts_weight (g : B → V × V) (e : R → V × V) (b : R → ZMod p)
    (l : Forms p R F) (d : B → ZMod p) (π : Perm (Live d)) (s : Live d → ZMod p)
    (τ : Perm (Space p (Stay d) R)) (a : Params p F) :
    weight g e b l ((parts R d).permCongr (encode π s τ),a) =
      liveWeight g d π s * weight (fun i : Stay d => g i) e b l (τ,a) := by
  change signed _ (volts B b l a) ((parts R d).permCongr (encode π s τ)) = _
  rw [signed_congr,encode,signed_split]
  have hG : (ends p g e ∘ parts R d) ∘ Sum.inr = ends p (fun i : Stay d => g i) e := by
    funext z
    rcases z with ⟨u,i⟩|r <;> rfl
  have hv : (volts B b l a ∘ parts R d) ∘ Sum.inr = volts (Stay d) b l a := by
    funext z
    rcases z with ⟨u,i⟩|r <;> rfl
  rw [hG,hv]
  rfl

variable [Fintype F] [DecidableEq F]

lemma parts_sum (g : B → V × V) (e : R → V × V) (b : R → ZMod p)
    (l : Forms p R F) (d : B → ZMod p) :
    fixedSum univ translate (weight g e b l) (d,0) =
      (∑ π, ∑ s, liveWeight g d π s) *
        ∑ z, weight (fun i : Stay d => g i) e b l z := by
  classical
  rw [fixedSum, Fintype.sum_prod_type, sum_comm]
  have h (a : Params p F) :
      (∑ T, if translate (d,0) (T,a) = (T,a) then weight g e b l (T,a) else 0) =
        (∑ π, ∑ s, liveWeight g d π s) *
          ∑ τ, weight (fun i : Stay d => g i) e b l (τ,a) := by
    refine Eq.trans ?_ ((sum_spin (move d) (parts R d) (parts_comm d)
      (fun T => weight g e b l (T,a))).trans ?_)
    · refine sum_congr rfl fun T _ => ?_
      split_ifs with hh hh' hh'
      · rfl
      · exact (hh' (translate_fixed _ _ |>.mp hh).1).elim
      · exact (hh (translate_fixed _ _ |>.mpr ⟨hh',rfl⟩)).elim
      · rfl
    · simp only [parts_weight,← mul_sum,← sum_mul]
  have hr : (∑ z, weight (fun i : Stay d => g i) e b l z) =
      ∑ a : Params p F, ∑ τ, weight (fun i : Stay d => g i) e b l (τ,a) := by
    rw [Fintype.sum_prod_type,sum_comm]
  rw [hr,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  refine Eq.trans ?_ (h a)
  refine sum_congr rfl fun T _ => ?_
  split_ifs <;> rfl

lemma live_mass (g : B → V × V) (d : B → ZMod p) :
    ∑ π, ∑ s, liveWeight g d π s ∈ jet p ^ Fintype.card (Live d) := by
  apply Ideal.sum_mem
  intro π _
  exact signed_skew_sum π (fun i : Live d => d i) (fun i : Live d => g i)

end Rotation
