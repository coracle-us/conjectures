import GaugeTensor

/-! # Closure properties of finite sums of products -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell.Gauge

variable {β ι κ : Type} [Fintype ι] {X Y : Full β ι}

theorem Separable.product {A : Lab β} {D : ι → Small} (ha : A.PosSemidef)
    (hd : ∀ i, (D i).PosSemidef) : Separable (A ⊗ₖ singletons D) :=
  ⟨Unit,inferInstance,fun _ => A,fun _ => D,fun _ => ha,fun _ => hd,by simp⟩

theorem Separable.identity {A : Lab β} (ha : A.PosSemidef) :
    Separable (A ⊗ₖ (1 : Singles ι)) := by
  rw [← singletons_one]
  exact Separable.product ha (fun _ => PosSemidef.one)

theorem Separable.zero : Separable (0 : Full β ι) := by
  simpa using (Separable.identity (ι := ι) (PosSemidef.zero : (0 : Lab β).PosSemidef))

theorem Separable.add (hx : Separable X) (hy : Separable Y) : Separable (X+Y) := by
  obtain ⟨J,_,A,D,ha,hd,rfl⟩ := hx
  obtain ⟨K,_,B,E,hb,he,rfl⟩ := hy
  refine ⟨J ⊕ K,inferInstance,Sum.elim A B,Sum.elim D E,?_,?_,?_⟩
  · rintro (j|k)
    · exact ha j
    exact hb k
  · rintro (j|k)
    · exact hd j
    exact he k
  rw [Fintype.sum_sum_type]
  rfl

theorem Separable.smul (hx : Separable X) {r : ℝ} (hr : 0 ≤ r) : Separable (r • X) := by
  obtain ⟨J,_,A,D,ha,hd,rfl⟩ := hx
  refine ⟨J,inferInstance,fun j => r • A j,D,fun j => (ha j).smul hr,hd,?_⟩
  simp only [Finset.smul_sum,smul_kronecker]

theorem Separable.smul_iff {r : ℝ} (hr : 0 < r) : Separable (r • X) ↔ Separable X := by
  refine ⟨fun h => ?_,fun h => h.smul hr.le⟩
  simpa only [inv_smul_smul₀ hr.ne'] using h.smul (inv_pos.mpr hr).le

theorem Separable.sum [Fintype κ] {Z : κ → Full β ι} (h : ∀ j, Separable (Z j)) :
    Separable (∑ j, Z j) := by
  classical
  induction (univ : Finset κ) using Finset.induction_on with
  | empty => rw [sum_empty]; exact Separable.zero
  | @insert j s hj ih => rw [sum_insert hj]; exact (h j).add ih

variable [DecidableEq ι] [Fintype β]

theorem Separable.psd (hx : Separable X) : X.PosSemidef := by
  obtain ⟨J,_,A,D,ha,hd,rfl⟩ := hx
  exact posSemidef_sum _ (fun j _ => (ha j).kronecker (singletons_psd (hd j)))

theorem body_trace [Nonempty ι] (B : (ι → Fin 3) → Lab β) :
    (body B).trace = 0 := by
  rw [body,trace_sum]
  simp [trace_kronecker,word_trace]

theorem state_trace [Nonempty ι] [DecidableEq β] (l : ℝ) (B : (ι → Fin 3) → Lab β) :
    (state l B).trace = (l:ℂ) * Fintype.card β * 2 ^ Fintype.card ι := by
  rw [state,trace_add,body_trace,add_zero,trace_smul,trace_one,Complex.real_smul]
  simp [Fintype.card_prod,mul_assoc]

end Bell.Gauge
