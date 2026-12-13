import Mathlib
/-! Euler's inequality for a connected permutation of darts, with arbitrary vertex
identifications. The proof uses orthogonal gradients and face boundaries over ℚ. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Connected
open Finset
open Equiv Module
namespace Euler
variable {D A C : Type} {r d : Perm D} {v : D → A} {f : D → C}

structure MapData (r d : Perm D) (v : D → A) (f : D → C) : Prop where
  rev : ∀ e, r (r e) = e
  ne : ∀ e, e ≠ r e
  step : ∀ e, v (d e) = v (r e)
  face : ∀ e, f (d e) = f e
  source : Function.Surjective v
  faces : Function.Surjective f
  linked : ∀ g : D → ℚ, (∀ e, g (r e) = g e) → (∀ e, g (d e) = g e) →
    ∀ e j, g e = g j

abbrev Pot (A C : Type) := (A → ℚ) × (C → ℚ)
def flux (r : Perm D) (v : D → A) (f : D → C) (x : Pot A C) (e : D) :=
  x.1 (v e) - x.1 (v (r e)) + (x.2 (f e) - x.2 (f (r e)))

variable [Fintype D]

lemma MapData.orthogonal (h : MapData r d v f) (a : A → ℚ) (b : C → ℚ) :
    ∑ e, (a (v e)-a (v (r e))) * (b (f e)-b (f (r e))) = 0 := by
  let g (e : D) := (a (v e)-a (v (r e))) * b (f e)
  have hz : ∑ e, g e = 0 := by
    simp only [g,sub_mul,sum_sub_distrib,sub_eq_zero]
    symm
    exact Fintype.sum_equiv d _ _ (fun e => by rw [h.step,h.face])
  have he (e : D) :
      (a (v e)-a (v (r e))) * (b (f e)-b (f (r e))) = g e + g (r e) := by
    simp only [g,h.rev]
    ring
  simp_rw [he]
  rw [sum_add_distrib,Equiv.sum_comp r,hz,add_zero]

lemma MapData.key (h : MapData r d v f) (o : D) (x : Pot A C)
    (hx : ∀ e, flux r v f x e = 0) (ha : x.1 (v o) = 0) (hb : x.2 (f o) = 0) : x = 0 := by
  have hz := h.orthogonal x.1 x.2
  have he (e : D) : x.2 (f e)-x.2 (f (r e)) = -(x.1 (v e)-x.1 (v (r e))) :=
    (eq_neg_iff_add_eq_zero.mpr (by rw [add_comm];exact hx e))
  simp_rw [he,mul_neg,← pow_two] at hz
  rw [sum_neg_distrib,neg_eq_zero] at hz
  have eq (e : D) : x.1 (v (r e)) = x.1 (v e) := by
    have hu := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz e (mem_univ _)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hu)).symm
  have ef (e : D) : x.2 (f (r e)) = x.2 (f e) := by
    have hh := he e
    rw [eq,sub_self,neg_zero] at hh
    exact (sub_eq_zero.mp hh).symm
  apply Prod.ext
  · funext i
    obtain ⟨e,rfl⟩ := h.source i
    exact (h.linked (fun j => x.1 (v j)) eq (fun j => by rw [h.step,eq]) e o).trans ha
  · funext i
    obtain ⟨e,rfl⟩ := h.faces i
    exact (h.linked (fun j => x.2 (f j)) ef (fun j => by rw [h.face]) e o).trans hb

def install (r : Perm D) (v : D → A) (f : D → C) (o : D) (i : D ≃ Fin (Fintype.card D)) :
    (Pot A C × Pot A C) →ₗ[ℚ] ((D → ℚ) × (ℚ × ℚ) × (ℚ × ℚ)) where
  toFun x := ((fun e => if i e < i (r e) then flux r v f x.1 e else flux r v f x.2 e),
              (x.1.1 (v o),x.1.2 (f o)),(x.2.1 (v o),x.2.2 (f o)))
  map_add' x y := by
    apply Prod.ext
    · funext e
      simp only [Pi.add_apply,flux,Prod.fst_add,Prod.snd_add]
      split <;> ring
    · rfl
  map_smul' t x := by
    apply Prod.ext
    · funext e
      simp only [Pi.smul_apply,flux,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,smul_eq_mul]
      split <;> ring
    · rfl

lemma MapData.install_inj (h : MapData r d v f) (o : D) (i : D ≃ Fin (Fintype.card D)) :
    Function.Injective (install r v f o i) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  have hg (e : D) :
      (if i e < i (r e) then flux r v f x.1 e else flux r v f x.2 e) = 0 :=
    congrFun (congrArg Prod.fst hx) e
  have hr (x : Pot A C) (e : D) : flux r v f x (r e) = -flux r v f x e := by
    simp only [flux,h.rev];ring
  have hz (e : D) : flux r v f x.1 e = 0 ∧ flux r v f x.2 e = 0 := by
    have hx₁ := hg e
    have hx₂ := hg (r e)
    rw [h.rev,hr,hr] at hx₂
    rcases lt_or_gt_of_ne (show i e ≠ i (r e) from fun he => h.ne e (i.injective he)) with he|he
    · simp only [he,ite_true,not_lt.mpr he.le,ite_false,neg_eq_zero] at hx₁ hx₂
      exact ⟨hx₁,hx₂⟩
    · simp only [he,ite_true,not_lt.mpr he.le,ite_false,neg_eq_zero] at hx₁ hx₂
      exact ⟨hx₂,hx₁⟩
  have he := congrArg Prod.snd hx
  exact Prod.ext
    (h.key o _ (fun e => (hz e).1) (congrArg Prod.fst (congrArg Prod.fst he))
      (congrArg Prod.snd (congrArg Prod.fst he)))
    (h.key o _ (fun e => (hz e).2) (congrArg Prod.fst (congrArg Prod.snd he))
      (congrArg Prod.snd (congrArg Prod.snd he)))

theorem MapData.ineq [Fintype A] [Fintype C] (h : MapData r d v f) (o : D) :
    2*(Fintype.card A + Fintype.card C) ≤ Fintype.card D + 4 := by
  have he := LinearMap.finrank_le_finrank_of_injective (h.install_inj o (Fintype.equivFin D))
  simp only [Pot,finrank_prod,finrank_pi,finrank_self] at he
  omega

end Euler
end Connected
