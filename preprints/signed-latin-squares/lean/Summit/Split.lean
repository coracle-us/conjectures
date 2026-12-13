import Summit.Labels
/-! Separating the stationary part of a commuting routing. -/
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] [st : Stage p]

open Rotation (Params Forms Space ends translate move parts Live Stay encode
  fixedSum translate_fixed parts_comm sum_spin)
variable {B R F V : Type}
variable [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]

def liveWeight (c : B → Big p) (g : B → V × V) (d : B → ZMod p)
    (π : Perm (Live d)) (s : Live d → ZMod p) : ℤ[X] :=
  signed (fun z => g (z.2: B)) (fun z => c (z.2:B) + up p (d (z.2:B) * z.1)) (skew π s)

lemma parts_weight (c : B → Big p) (g : B → V × V) (e : R → V × V) (b : R → Big p)
    (l : Forms p R F) (d : B → ZMod p) (π : Perm (Live d)) (s : Live d → ZMod p)
    (τ : Perm (Space p (Stay d) R)) (a : Params p F) :
    weight c g e b l ((parts R d).permCongr (encode π s τ),a) =
      liveWeight c g d π s * weight (fun i : Stay d => c i) (fun i : Stay d => g i) e b l (τ,a) := by
  change signed _ (volts c b l a) ((parts R d).permCongr (encode π s τ)) = _
  rw [signed_congr,encode,signed_split]
  have hG : (ends p g e ∘ parts R d) ∘ Sum.inr = ends p (fun i : Stay d => g i) e := by
    funext z
    rcases z with ⟨u,i⟩|r <;> rfl
  have hv : (volts c b l a ∘ parts R d) ∘ Sum.inr = volts (fun i : Stay d => c i) b l a := by
    funext z
    rcases z with ⟨u,i⟩|r <;> rfl
  rw [hG,hv]
  rfl

variable [Fintype F] [DecidableEq F]

lemma parts_sum (c : B → Big p) (g : B → V × V) (e : R → V × V) (b : R → Big p)
    (l : Forms p R F) (d : B → ZMod p) :
    fixedSum univ Rotation.translate (weight c g e b l) (d,0) =
      (∑ π, ∑ s, liveWeight c g d π s) *
        ∑ z, weight (fun i : Stay d => c i) (fun i : Stay d => g i) e b l z := by
  classical
  rw [fixedSum, Fintype.sum_prod_type, sum_comm]
  have h (a : Params p F) :
      (∑ T, if translate (d,0) (T,a) = (T,a) then weight c g e b l (T,a) else 0) =
        (∑ π, ∑ s, liveWeight c g d π s) *
          ∑ τ, weight (fun i : Stay d => c i) (fun i : Stay d => g i) e b l (τ,a) := by
    refine Eq.trans ?_ ((sum_spin (move d) (parts R d) (parts_comm d)
      (fun T => weight c g e b l (T,a))).trans ?_)
    · refine sum_congr rfl fun T _ => ?_
      split_ifs with hh hh' hh'
      · rfl
      · exact (hh' (translate_fixed _ _ |>.mp hh).1).elim
      · exact (hh (translate_fixed _ _ |>.mpr ⟨hh',rfl⟩)).elim
      · rfl
    · simp only [parts_weight,← mul_sum,← sum_mul]
  have hr : (∑ z, weight (fun i : Stay d => c i) (fun i : Stay d => g i) e b l z) =
      ∑ a : Params p F, ∑ τ, weight (fun i : Stay d => c i) (fun i : Stay d => g i) e b l (τ,a) := by
    rw [Fintype.sum_prod_type,sum_comm]
  rw [hr,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  refine Eq.trans ?_ (h a)
  refine sum_congr rfl fun T _ => ?_
  split_ifs <;> rfl

lemma live_mass (hp2 : p ≠ 2) (c : B → Big p) (g : B → V × V) (d : B → ZMod p) :
    ∑ π, ∑ s, liveWeight c g d π s ∈ jet p ^ Fintype.card (Live d) := by
  apply Ideal.sum_mem
  intro π _
  exact signed_skew_sum hp2 π (fun i : Live d => c i) (fun i : Live d => d i) (fun i : Live d => g i)


end Summit

