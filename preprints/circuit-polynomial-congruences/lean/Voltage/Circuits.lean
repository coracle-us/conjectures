import Voltage.Fibres
/-! Change of labels and local coordinates for arbitrary weight functions. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Voltage
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (routes)
variable {p : ℕ} [Fact p.Prime]

variable {E F V A : Type} [CommRing A]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

abbrev Rings (π : Perm E) := ↥(cycleSets π)

lemma card_rings (π : Perm E) : Fintype.card (Rings π) = numCycles π := by
  rw [numCycles_eq_card_cycleSets]; exact Fintype.card_coe _

def mark (π : Perm E) (C : Rings π) : E := (nonempty_of_mem_cycleSets C.2).choose

lemma mark_mem (π : Perm E) (C : Rings π) : mark π C ∈ C.val :=
  (nonempty_of_mem_cycleSets C.2).choose_spec

def own (π : Perm E) (i : E) : Rings π := ⟨cycleSet π i,cycleSet_mem_cycleSets ..⟩

lemma own_eq (π : Perm E) (C : Rings π) {i : E} (hi : i ∈ C.val) : own π i = C :=
  Subtype.ext (eq_cycleSet_of_mem C.2 hi).symm

lemma own_next (π : Perm E) (i : E) : own π (π i) = own π i :=
  Subtype.ext (cycleSet_eq_iff.mpr (Perm.sameCycle_apply_left.2 (.refl _ _)))

lemma map_cycle (f : E ↪ F) (π : Perm E) (σ : Perm F)
    (h : ∀ i, σ (f i) = f (π i)) (i : E) :
    cycleSet σ (f i) = (cycleSet π i).map f := by
  have pow (n : ℕ) : (σ^n) (f i) = f ((π^n) i) := by
    induction n with
    | zero => rfl
    | succ k ih => rw [pow_succ',pow_succ' π,Perm.mul_apply,Perm.mul_apply,ih,h]
  ext y
  rw [mem_cycleSet,mem_map]
  constructor
  · intro hy
    obtain ⟨n,rfl⟩ := hy.exists_nat_pow_eq
    exact ⟨_,mem_cycleSet.mpr (Perm.sameCycle_pow_right.2 (.refl _ _)),(pow n).symm⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨n,rfl⟩ := (mem_cycleSet.mp hx).exists_nat_pow_eq
    rw [← pow]
    exact Perm.sameCycle_pow_right.2 (.refl _ _)

lemma sum_next {M : Type} [AddCommMonoid M] (π : Perm E) (C : Rings π) (f : E → M) :
    ∑ i ∈ C.val, f (π i) = ∑ i ∈ C.val, f i := by
  have hm (x : E) : π x ∈ C.val ↔ x ∈ C.val := by
    obtain ⟨z,hz⟩ := mem_cycleSets.mp C.property
    rw [← hz,mem_cycleSet,mem_cycleSet,Perm.sameCycle_apply_right]
  refine sum_bij (fun i _ => π i) (fun i hi => (hm i).mpr hi)
    (fun _ _ _ _ eq => π.injective eq) ?_ (fun _ _ => rfl)
  intro j hj
  obtain ⟨i,rfl⟩ := π.surjective j
  exact ⟨i,(hm _).mp hj,rfl⟩

def wire (π : Perm E) (d : E → ZMod p) :
    (E → ZMod p) →ₗ[ZMod p] (Rings π → ZMod p) :=
  LinearMap.pi fun C => ∑ i ∈ C.val, d i • LinearMap.proj i

lemma wire_eval (π : Perm E) (d s : E → ZMod p) (C : Rings π) :
    wire π d s C = ∑ i ∈ C.val, d i * s i := by
  simp [wire,LinearMap.sum_apply]

lemma wire_onto (π : Perm E) (d : E → ZMod p) (hd : ∀ i, d i ≠ 0) :
    Function.Surjective (wire π d) := by
  intro u
  refine ⟨fun i => if mark π (own π i) = i then u (own π i) / d i else 0, ?_⟩
  funext C
  rw [wire_eval,sum_eq_single_of_mem (mark π C) (mark_mem _ _)]
  · rw [own_eq π C (mark_mem π C),ite_eq_left rfl,mul_div_cancel₀ _ (hd _)]
  · intro i hi hne
    rw [own_eq _ _ hi,ite_eq_right (Ne.symm hne),mul_zero]

def circles (W : ZMod p → A) (π : Perm E) (b : E → ZMod p) : A :=
  ∏ C ∈ cycleSets π, W (∑ i ∈ C, b i)

open Classical in
def route (W : ZMod p → A) (g : E → V × V) (b : E → ZMod p) (π : Perm E) : A :=
  if routes g π then circles W π b else 0

def total (W : ZMod p → A) (g : E → V × V) (b : E → ZMod p) : A :=
  ∑ π, route W g b π

lemma circles_congr (W : ZMod p → A) (e : E ≃ F) (b : F → ZMod p) (π : Perm E) :
    circles W (e.permCongr π) b = circles W π (b ∘ e) := by
  rw [circles,circles,cycleSets_permCongr,prod_image]
  · apply prod_congr rfl
    intro C _
    rw [sum_map]
    rfl
  · exact (map_injective _).injOn

lemma route_congr (W : ZMod p → A) (e : E ≃ F) (G : F → V × V)
    (b : F → ZMod p) (π : Perm E) :
    route W G b (e.permCongr π) = route W (G ∘ e) (b ∘ e) π := by
  classical
  exact if_congr (Rotation.routes_congr e G π) (circles_congr W e b π) rfl

lemma total_congr (W : ZMod p → A) (e : E ≃ F) (G : F → V × V) (b : F → ZMod p) :
    total W G b = total W (G ∘ e) (b ∘ e) := by
  rw [total,← Equiv.sum_comp e.permCongr]
  simp only [total,route_congr]

lemma circles_split (W : ZMod p → A) (π : Perm E) (τ : Perm F) (b : E ⊕ F → ZMod p) :
    circles W (Perm.sumCongr π τ) b =
    circles W π (b ∘ Sum.inl) * circles W τ (b ∘ Sum.inr) := by
  let l : E ↪ E ⊕ F := Function.Embedding.inl
  let r : F ↪ E ⊕ F := Function.Embedding.inr
  have hl := map_cycle l π (Perm.sumCongr π τ) (fun _ => rfl)
  have hr := map_cycle r τ (Perm.sumCongr π τ) (fun _ => rfl)
  have h : cycleSets (Perm.sumCongr π τ) =
      (cycleSets π).image (map l) ∪ (cycleSets τ).image (map r) := by
    ext C
    simp only [mem_union,mem_image,mem_cycleSets]
    constructor
    · rintro ⟨i|i,rfl⟩
      · exact Or.inl ⟨_,⟨i,rfl⟩,(hl i).symm⟩
      · exact Or.inr ⟨_,⟨i,rfl⟩,(hr i).symm⟩
    · rintro (⟨_,⟨i,rfl⟩,rfl⟩|⟨_,⟨i,rfl⟩,rfl⟩)
      · exact ⟨_,hl i⟩
      · exact ⟨_,hr i⟩
  have hd : Disjoint ((cycleSets π).image (map l)) ((cycleSets τ).image (map r)) := by
    rw [disjoint_left]
    intro C h₁ h₂
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h₁
    obtain ⟨D,_,he⟩ := mem_image.mp h₂
    obtain ⟨i,hi⟩ := nonempty_of_mem_cycleSets hB
    have hj : l i ∈ D.map r := by rw [he]; exact mem_map.mpr ⟨_,hi,rfl⟩
    obtain ⟨x,_,hx⟩ := mem_map.mp hj
    exact Sum.inr_ne_inl hx
  rw [circles,h,prod_union hd,prod_image (map_injective _).injOn,prod_image (map_injective _).injOn]
  simp only [sum_map,circles]; rfl

lemma route_split (W : ZMod p → A) (π : Perm E) (τ : Perm F) (G : E ⊕ F → V × V)
    (b : E ⊕ F → ZMod p) :
    route W G b (Perm.sumCongr π τ) =
    route W (G ∘ Sum.inl) (b ∘ Sum.inl) π * route W (G ∘ Sum.inr) (b ∘ Sum.inr) τ := by
  have h : routes G (Perm.sumCongr π τ) ↔
      routes (G ∘ Sum.inl) π ∧ routes (G ∘ Sum.inr) τ := by
    unfold routes
    rw [Sum.forall]
    simp only [Perm.sumCongr_apply,Sum.map_inl,Sum.map_inr,Function.comp_apply]
  simp only [route,h,circles_split]
  split_ifs <;> simp_all

end Voltage
