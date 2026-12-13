import Rotation.Route
import Rotation.Orbit
/-!
# Affine averaging on labelled parallel arcs

A bundle consists of p arcs with common ends, labelled by residues.
All other arcs may have affine voltages in independently summed parameters.
-/
set_option autoImplicit false
noncomputable section
namespace Rotation
open Finset Equiv AlonTarsiOrders Polynomial
variable {p : ℕ} [Fact p.Prime] {B R F V E : Type}

abbrev Params (p : ℕ) (F : Type) := F → ZMod p
abbrev Shifts (p : ℕ) (B F : Type) := Params p B × Params p F
abbrev Forms (p : ℕ) (E F : Type) := E → (Params p F →ₗ[ZMod p] ZMod p)

def ends (p : ℕ) (g : B → V × V) (e : R → V × V) : Space p B R → V × V :=
  Sum.elim (fun z => g z.2) e

def volts (B : Type) (b : R → ZMod p) (l : Forms p R F) (a : Params p F) :
    Space p B R → ZMod p :=
  Sum.elim Prod.fst (fun r => b r + l r a)

def offset (l : Forms p R F) : Space p B R → (Shifts p B F →ₗ[ZMod p] ZMod p)
  | .inl (_,i) => (LinearMap.proj i : Params p B →ₗ[ZMod p] ZMod p).comp
      (LinearMap.fst (ZMod p) (Params p B) (Params p F))
  | .inr r => (l r).comp (LinearMap.snd (ZMod p) (Params p B) (Params p F))

lemma volts_move (b : R → ZMod p) (l : Forms p R F) (a : Params p F)
    (z : Shifts p B F) :
    volts B b l (a+z.2) ∘ move z.1 =
      fun u => volts B b l a u + offset l u z := by
  funext x
  rcases x with ⟨u,i⟩|r
  · rfl
  · simp [volts,offset,add_assoc]

abbrev States (p : ℕ) (B R F : Type) := Perm (Space p B R) × Params p F

def translate (z : Shifts p B F) (s : States p B R F) : States p B R F :=
  ((move z.1).permCongr s.1, s.2+z.2)

lemma translate_zero (s : States p B R F) : translate 0 s = s := by
  unfold translate
  simp only [Prod.fst_zero,Prod.snd_zero,move_zero,add_zero]
  exact Prod.ext (Equiv.ext fun _ => rfl) rfl

lemma translate_add (z t : Shifts p B F) (s : States p B R F) :
    translate (z+t) s = translate z (translate t s) := by
  unfold translate
  simp only [Prod.fst_add,Prod.snd_add,move_add]
  exact Prod.ext (Equiv.ext fun _ => rfl) (by simp [add_comm,add_left_comm])

lemma translate_fixed (z : Shifts p B F) (s : States p B R F) :
    translate z s = s ↔ Commute (move z.1) s.1 ∧ z.2 = 0 := by
  rw [Prod.ext_iff]
  change (move z.1).permCongr s.1 = s.1 ∧ s.2 + z.2 = s.2 ↔ _
  have eq : (move z.1).permCongr s.1 = (move z.1) * s.1 * (move z.1)⁻¹ :=
    Equiv.ext fun _ => rfl
  rw [eq,mul_inv_eq_iff_eq_mul,add_eq_left]
  rfl

lemma tour_affine [Fintype E] [DecidableEq E] {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    (T : Perm E) (b : E → ZMod p) (l : E → U →ₗ[ZMod p] ZMod p) :
    Acts p (fun u : U => tour T (fun i => b i + l i u)) := by
  unfold tour
  apply acts_prod
  intro C _
  simp only [Finset.sum_add_distrib]
  simpa only [LinearMap.sum_apply] using acts_wt (∑ i ∈ C, l i) (∑ i ∈ C, b i)

variable [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]

def weight (g : B → V × V) (e : R → V × V) (b : R → ZMod p)
    (l : Forms p R F) (s : States p B R F) : ℤ[X] :=
  signed (ends p g e) (volts B b l s.2) s.1

lemma translate_weight (g : B → V × V) (e : R → V × V) (b : R → ZMod p)
    (l : Forms p R F) (s : States p B R F) (z : Shifts p B F) :
    weight g e b l (translate z s) =
    signed (ends p g e) (fun u => volts B b l s.2 u + offset l u z) s.1 := by
  have he : ends p g e ∘ move z.1 = ends p g e := by
    funext x
    rcases x with ⟨u,i⟩|r <;> rfl
  unfold weight translate
  dsimp only
  rw [signed_congr,he,volts_move]

lemma translate_mass [Fintype F] [DecidableEq F] (g : B → V × V) (e : R → V × V) (b : R → ZMod p)
    (l : Forms p R F) (s : States p B R F) :
    ∑ z, weight g e b l (translate z s) ∈ jet p ^ (Fintype.card B + Fintype.card F) := by
  classical
  simp only [translate_weight,signed]
  by_cases h : routes (ends p g e) s.1
  · have ht := (tour_affine s.1 (volts B b l s.2) (offset l)).total
    rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi] at ht
    simpa only [h,ite_true] using ht
  · simp [h]

end Rotation
