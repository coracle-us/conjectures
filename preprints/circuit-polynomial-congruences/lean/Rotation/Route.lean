import Rotation.Fibers
import Rotation.Centralizer

/-!
# Reindexing and splitting voltage-weighted routings
-/
set_option autoImplicit false
noncomputable section
namespace Rotation
open Finset Equiv AlonTarsiOrders Polynomial
variable {p : ℕ} [Fact p.Prime] {E F V : Type}

def routes (G : E → V × V) (T : Perm E) : Prop :=
  ∀ x, (G x).2 = (G (T x)).1

open Classical in
def signed [Fintype E] [DecidableEq E]
    (G : E → V × V) (v : E → ZMod p) (T : Perm E) : ℤ[X] :=
  if routes G T then tour T v else 0

theorem routes_congr (e : E ≃ F) (G : F → V × V) (π : Perm E) :
    routes G (e.permCongr π) ↔ routes (G ∘ e) π := by
  unfold routes
  rw [← Equiv.forall_congr_right e]
  simp

variable [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

lemma tour_congr (e : E ≃ F) (v : F → ZMod p) (π : Perm E) :
    tour (e.permCongr π) v = tour π (v ∘ e) := by
  unfold tour
  rw [cycleSets_permCongr,prod_image]
  · apply prod_congr rfl
    intro i _
    rw [sum_map]
    rfl
  · exact (Finset.map_injective _).injOn

lemma signed_congr (e : E ≃ F) (G : F → V × V) (v : F → ZMod p) (π : Perm E) :
    signed G v (e.permCongr π) = signed (G ∘ e) (v ∘ e) π := by
  classical
  exact if_congr (routes_congr e G π) (tour_congr e v π) rfl

lemma tour_split (π : Perm E) (τ : Perm F) (v : E ⊕ F → ZMod p) :
    tour (Perm.sumCongr π τ) v = tour π (v ∘ Sum.inl) * tour τ (v ∘ Sum.inr) := by
  let e := Equiv.prodSumDistrib (ZMod p) E F
  have hp : e.permCongr (skew (Perm.sumCongr π τ) v) =
      Perm.sumCongr (skew π (v ∘ Sum.inl)) (skew τ (v ∘ Sum.inr)) := by
    ext x
    obtain ⟨⟨u,y⟩,rfl⟩ := e.surjective x
    rcases y with i|j <;> simp [e]
  rw [tour_eq,tour_eq,tour_eq,← numCycles_permCongr e,hp,numCycles_sumCongr,pow_add]

lemma signed_split (π : Perm E) (τ : Perm F) (G : E ⊕ F → V × V) (v : E ⊕ F → ZMod p) :
    signed G v (Perm.sumCongr π τ) =
    signed (G ∘ Sum.inl) (v ∘ Sum.inl) π * signed (G ∘ Sum.inr) (v ∘ Sum.inr) τ := by
  have h : routes G (Perm.sumCongr π τ) ↔
      routes (G ∘ Sum.inl) π ∧ routes (G ∘ Sum.inr) τ := by
    unfold routes
    rw [Sum.forall]
    simp only [Perm.sumCongr_apply,Sum.map_inl,Sum.map_inr,Function.comp_apply]
  simp only [signed,h,tour_split]
  split_ifs <;> simp_all

omit [Fintype E] [DecidableEq E] in
lemma routes_skew (π : Perm E) (b : E → ZMod p) (G : E → V × V) :
    routes (fun u => G u.2) (skew π b) ↔ routes G π := by
  constructor
  · intro h i
    exact h (0,i)
  · intro h i
    exact h i.2

theorem signed_skew_sum (π : Perm E) (d : E → ZMod p) (G : E → V × V) :
    ∑ b : E → ZMod p, signed (fun u => G u.2) (fun u => d u.2 * u.1) (skew π b) ∈
    jet p ^ Fintype.card E := by
  classical
  simp only [signed,routes_skew]
  by_cases h : routes G π
  · simpa only [h,ite_true] using sum_tour_skew π d
  · simp [h]

end Rotation
