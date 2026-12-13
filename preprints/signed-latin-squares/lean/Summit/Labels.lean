import Summit.Route
/-! Shifting high digits with each low residue fixed. -/
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] [st : Stage p]

open Rotation (Params Forms Shifts Space ends offset translate move States routes)
variable {B R F V E : Type}

def volts (c : B → Big p) (b : R → Big p) (l : Forms p R F) (a : Params p F) :
    Space p B R → Big p :=
  Sum.elim (fun z => c z.2 + up p z.1) (fun r => b r + up p (l r a))

lemma volts_move (c : B → Big p) (b : R → Big p) (l : Forms p R F) (a : Params p F)
    (z : Shifts p B F) :
    volts c b l (a+z.2) ∘ move z.1 =
      fun u => volts c b l a u + up p (offset l u z) := by
  funext x
  rcases x with ⟨u,i⟩|r
  · simp [volts,offset,add_assoc]
  · simp [volts,offset,add_assoc]

lemma tour_affine [Fintype E] [DecidableEq E] {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    (T : Perm E) (b : E → Big p) (l : E → U →ₗ[ZMod p] ZMod p) :
    Acts p (fun u : U => tour T (fun i => b i + up p (l i u))) := by
  unfold tour
  apply acts_prod
  intro C _
  simp only [Finset.sum_add_distrib,←map_sum]
  simpa only [LinearMap.sum_apply] using acts_W (∑ i ∈ C, b i) (∑ i ∈ C, l i)

variable [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]

def weight (c : B → Big p) (g : B → V × V) (e : R → V × V) (b : R → Big p)
    (l : Forms p R F) (s : States p B R F) : ℤ[X] :=
  signed (ends p g e) (volts c b l s.2) s.1

lemma translate_weight (c : B → Big p) (g : B → V × V) (e : R → V × V) (b : R → Big p)
    (l : Forms p R F) (s : States p B R F) (z : Shifts p B F) :
    weight c g e b l (translate z s) =
    signed (ends p g e) (fun u => volts c b l s.2 u + up p (offset l u z)) s.1 := by
  have he : ends p g e ∘ move z.1 = ends p g e := by
    funext x
    rcases x with ⟨u,i⟩|r <;> rfl
  unfold weight Rotation.translate
  dsimp only
  rw [signed_congr,he,volts_move]

lemma translate_mass [Fintype F] [DecidableEq F] (c : B → Big p) (g : B → V × V) (e : R → V × V) (b : R → Big p)
    (l : Forms p R F) (s : States p B R F) :
    ∑ z, weight c g e b l (translate z s) ∈ jet p ^ (Fintype.card B + Fintype.card F) := by
  classical
  simp only [translate_weight,signed]
  by_cases h : routes (ends p g e) s.1
  · have ht := (tour_affine s.1 (volts c b l s.2) (offset l)).total
    rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi] at ht
    simpa only [h,ite_true] using ht
  · simp [h]


end Summit

