import Assignments

/-! # Exactly one change contributes at each nonsingleton site -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise
namespace WBBoundary.Production
variable {ι β : Type} [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] {q i j : ι}

variable {S : Finset ι} {P : Mat S} {k : ι} {e : Others q ≃ Levels S}

open scoped Classical
variable {π : Setoid ι} {f : ι → ι} {y : ι → Local S}

theorem changed {m : Choice π} {b : Quotient π} (hc : cost e f m ≠ 0)
    (hb : m b = some j) : j ∉ S ∧ Quotient.mk π j = b := by
  by_contra h
  apply hc
  exact prod_eq_zero (mem_univ b) (by rw [hb,price,if_neg h])

theorem has_other {m : Choice π} (hc : cost e f m ≠ 0)
    (h : m ≠ single π i) (h' : ¬∀ b, m b = none) :
    ∃ j, j ∉ S ∧ j ≠ i ∧ m (Quotient.mk π j) = some j := by
  by_contra hn
  have hall : ∀ b j, m b = some j → j = i ∧ Quotient.mk π i = b := by
    intro b j hj
    obtain ⟨hjS,hjb⟩ := changed hc hj
    have he : j = i := by
      by_contra hne
      exact hn ⟨j,hjS,hne,by rw [hjb,hj]⟩
    exact ⟨he,he ▸ hjb⟩
  apply h
  funext b
  by_cases hb : b = Quotient.mk π i
  · rw [hb,single_at]
    push Not at h'
    obtain ⟨a,ha⟩ := h'
    cases hma : m a with
    | none => exact False.elim (ha hma)
    | some j =>
      obtain ⟨rfl,he⟩ := hall a j hma
      rw [he,hma]
  rw [single,Function.update_of_ne hb]
  cases hmb : m b with
  | none => rfl
  | some j => exact False.elim (hb (hall b j hmb).2.symm)

theorem change_at {m : Choice π} (f : ι → ι) (P : Mat S) (y : ι → Local S)
    (hj : j ∉ S) (hm : m (Quotient.mk π j) = some j) :
    pieces f P y m j = coordinate S (y j) := by
  rw [pieces,template.eq_def,dif_neg hj,hm]
  simp

theorem other_zero (e : Others q ≃ Levels S) (f : ι → ι) (hP : P.det ≠ 0)
    (y : ι → Local S) (hi : i ∉ S) (m : Choice π) (h : m ≠ single π i) :
    amplitude e i (cost e f m • simple (pieces f P y m)) = 0 := by
  rw [map_smul,simple_amplitude]
  by_cases hc : cost e f m = 0
  · rw [hc,zero_smul]
  have hz : cofactor e i (pieces f P y m) = 0 := by
    by_cases h0 : ∀ b, m b = none
    · apply missing_zero
      intro j
      rw [pieces,template.eq_def,h0]
      split <;> rfl
    obtain ⟨j,hj,hne,hm⟩ := has_other hc h h0
    exact dependent_zero e hP (pieces_on _ _ _ _) hi hj hne _ (change_at _ _ _ hj hm)
  rw [hz,zero_smul,smul_zero]

theorem one_change (e : Others q ≃ Levels S) (hf : Partners π S f) (hP : P.det ≠ 0)
    (y : ι → Local S) (hi : i ∉ S) :
    amplitude e i (built π e f P y) = P.det • coordinate S (y i) := by
  rw [built,map_sum,sum_eq_single (single π i)]
  · rw [map_smul,simple_amplitude,single_price _ _ _ hi,
      cofactor_congr e (fun _ h => single_piece hf P y hi h),skeleton_cofactor e P,
      change_at _ _ _ hi (single_at _ _),smul_smul,
      inv_mul_cancel_left₀ (reference_ne e hi (hf i hi).1 (hf i hi).2.1)]
  · exact fun m _ h => other_zero e f hP y hi m h
  simp

theorem proportional (π : Setoid ι) (e : Others q ≃ Levels S)
    (f : ι → ι) (P : Mat S) (y : ι → Local S) (s : S) :
    ∃ c : ℂ, amplitude e s (built π e f P y) = c • coordinate S (rowVector P s) := by
  refine ⟨∑ m : Choice π, cost e f m * cofactor e s (pieces f P y m),?_⟩
  rw [built,map_sum,Finset.sum_smul]
  apply sum_congr rfl
  intro m _
  rw [map_smul,simple_amplitude,pieces_on,smul_smul]

theorem built_amplitude (e : Others q ≃ Levels S) (hf : Partners π S f) (hP : P.det ≠ 0)
    (hy : ∑ i, y i = 0) (hp : ∀ s : S, ∃ c : ℂ, y s = c • rowVector P s) :
    ∀ i, amplitude e i (built π e f P y) = P.det • coordinate S (y i) :=
  force_outputs e hP _ _ hy (fun _ hi => one_change e hf hP y hi)
    (proportional π e f P y) hp

end WBBoundary.Production
