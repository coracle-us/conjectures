import Nodes

/-! # A finite maximum for integer circuit coefficients -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Explicit
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β]
  {n r : ℕ} {e : ι ≃ Fin n} {i j : ι} {U : Finset ι}

def Integral (z : ℂ) : Prop := ∃ k : ℤ, z = k

theorem Integral.minor {z : ℂ} (h : Integral z) (hz : z ≠ 0) : 1 ≤ ‖z‖ := by
  obtain ⟨k,rfl⟩ := h
  have hk : k ≠ 0 := fun e => hz (by rw [e]; simp)
  rw [Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hk

def score (r : ℕ) (F : Finset ι → ι → ℂ) : Finset ι × Option ι → ℝ
  | (_,none) => 1
  | (U,some i) => if U.card = r+1 ∧ i ∈ U then ‖F U i‖ else 1

def limit (r : ℕ) (F : Finset ι → ι → ℂ) : ℝ :=
  univ.sup' univ_nonempty (score r F)

theorem limit_one (r : ℕ) (F : Finset ι → ι → ℂ) : 1 ≤ limit r F :=
  le_sup' (score r F) (mem_univ (∅,none))

theorem limit_bound (F : Finset ι → ι → ℂ) (hU : U.card = r+1) (hi : i ∈ U) :
    ‖F U i‖ ≤ limit r F := by
  have h : score r F (U,some i) = ‖F U i‖ := by rw [score,if_pos ⟨hU,hi⟩]
  exact h.ge.trans (le_sup' (score r F) (mem_univ _))

theorem limit_le (F : Finset ι → ι → ℂ) {D : ℝ} (hD : 1 ≤ D)
    (hF : ∀ U : Finset ι, U.card = r+1 → ∀ i ∈ U, ‖F U i‖ ≤ D) : limit r F ≤ D := by
  apply (sup'_le_iff _ _).mpr
  rintro ⟨U,_|i⟩ _
  · exact hD
  rw [score]
  split
  · rename_i h; exact hF U h.1 i h.2
  exact hD

def build (r : ℕ) (hr : 1 ≤ r) (F : Finset ι → ι → ℂ)
    (hF : ∀ U : Finset ι, U.card = r+1 → ∀ i ∈ U, Integral (F U i) ∧ F U i ≠ 0) :
    Circuits ι r (limit r F) where
  coeff := F
  order := hr
  size := limit_one _ _
  lower := fun U h i hi => (hF U h i hi).1.minor (hF U h i hi).2
  upper := fun _ h _ hi => limit_bound _ h hi

omit [Fintype ι] [DecidableEq ι] in
theorem node_integral (e : ι ≃ Fin n) (i : ι) : Integral (node e i) :=
  ⟨((e i).val:ℤ)+1,by simp [node]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem weight_integral (e : ι ≃ Fin n) (i : ι) : Integral (weight e i) :=
  ⟨(-1:ℤ)^(n-1-(e i).val) * Nat.choose (n-1) (e i).val,by simp [weight]⟩

theorem outside_good (e : ι ≃ Fin n) (hi : i ∈ U) :
    Integral (outside e U i) ∧ outside e U i ≠ 0 := by
  constructor
  · refine ⟨∏ j ∈ Uᶜ, (((e i).val:ℤ) - (e j).val),?_⟩
    rw [outside,Int.cast_prod]
    apply prod_congr rfl
    intro j _
    simp [node]
  apply prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun h => mem_compl.mp hj ((node_injective e h) ▸ hi))

end WBBoundary.Explicit
