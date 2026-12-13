import Tilt.Bound
set_option autoImplicit false
noncomputable section
namespace Tilt
open Finset Equiv

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq A] [DecidableEq B] {a t p : ℕ}


lemma inter_run (e : A ⊕ B ≃ I) (d : Slot A (a+1) t)
    (F : Word I (a+1) → ℤ) (m : ℕ) :
    alt e d (run t F m) = run t (alt e d F) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext v
    rw [run,intertwine,ih,run]

omit [Fintype A] [DecidableEq I] [DecidableEq A] in
lemma onto (e : A ⊕ B ≃ I) (d : Slot A (a+1) t)
    (G : Word B a → ℤ) : ∃ F, alt e d F = G := by
  let F (x : Word I (a+1)) := ∑ w, if pad e d (1,w) = x then G w else 0
  refine ⟨F,funext fun v => ?_⟩
  have eq (w : Word B a) (σ : Rot (a+1) t) :
      pad e d (1,w) = join e (paint d σ) v ↔ 1=σ ∧ w=v := by
    change pad e d (1,w) = pad e d (σ,v) ↔ _
    rw [(pad_inj _ _).eq_iff,Prod.mk.injEq]
  unfold alt
  rw [sum_eq_single (1 : Rot (a+1) t)]
  · simp [F,eq,eps]
  · intro σ _ h
    simp [F,eq,h.symm]
  · simp

abbrev Bigger (a t : ℕ) (B : Type) := (Fin t × Fin (a+1)) ⊕ B

lemma down {D : ℤ} {m : ℕ} (h : divides D (a+1) t m) : divides D a t m := by
  intro B _ _ G v hv
  let e : (Fin t × Fin (a+1)) ⊕ B ≃ Bigger a t B := Equiv.refl _
  let d : Slot (Fin t × Fin (a+1)) (a+1) t := Equiv.refl _
  obtain ⟨F,rfl⟩ := onto e d G
  rw [←inter_run,←inter_run,alt,alt,←sum_sub_distrib]
  apply dvd_sum
  intro σ _
  rw [←mul_sub]
  exact dvd_mul_of_dvd_right (h _ F _ ((join_valid e (paint_bal d σ)).mpr hv)) _

def dies (D : ℤ) (a t m : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (F : Word I a → ℤ)
    (x : Word I a), valid t x → D ∣ run t F m x

lemma dies_down {D : ℤ} {m : ℕ} (h : dies D (a+1) t m) : dies D a t m := by
  intro B _ _ G v hv
  let e : (Fin t × Fin (a+1)) ⊕ B ≃ Bigger a t B := Equiv.refl _
  let d : Slot (Fin t × Fin (a+1)) (a+1) t := Equiv.refl _
  obtain ⟨F,rfl⟩ := onto e d G
  rw [←inter_run,alt]
  apply dvd_sum
  intro σ _
  exact dvd_mul_of_dvd_right (h _ F _ ((join_valid e (paint_bal d σ)).mpr hv)) _

theorem never_dies {D : ℤ} (nd : ¬ D ∣ 1) {m : ℕ} (ha : 0<a) : ¬ dies D a t m := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases he : a = 0
    case neg => exact fun h => ih (by omega) (dies_down h)
    subst a
    intro h
    let x : Word (Fin t) 1 := fun _ => 0
    have hx : valid t x := by
      intro i
      fin_cases i
      simp [fiber,x]
    let F : Word (Fin t) 1 → ℤ := fun _ => 1
    have eq : run t F m x = 1 := by
      clear h ih
      induction m with
      | zero => rfl
      | succ m ih => rw [run,one_trans hx,ih]
    exact nd (eq ▸ h _ F x hx)
end Tilt
