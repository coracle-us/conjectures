import WhiteBall

/-! # The reference density and absorption along the moment kernel -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical WBBoundary.Collective
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
namespace WBBoundary.Lift
variable {ι α β : Type} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
  {A : Matrix β α ℂ} {L : Set (Setoid ι)} {X : Operator ι β}

omit [Nonempty β] in
theorem werner_add {Z : Operator ι β} (hx : Werner X) (hz : Werner Z) : Werner (X+Z) := by
  intro U hU
  rw [Matrix.mul_add,Matrix.add_mul,hx U hU,hz U hU]

omit [Nonempty β] in
theorem werner_sub {Z : Operator ι β} (hx : Werner X) (hz : Werner Z) : Werner (X-Z) := by
  intro U hU
  rw [Matrix.mul_sub,Matrix.sub_mul,hx U hU,hz U hU]

omit [Nonempty β] in
theorem werner_smul (c : ℝ) (hx : Werner X) : Werner (c • X) := by
  intro U hU
  rw [Matrix.mul_smul,Matrix.smul_mul,hx U hU]

omit [Nonempty β] in
theorem Y_real (c : ℝ) (X : Operator ι β) : Y (c • X) = (c:ℂ) • Y X := by
  rw [← Complex.coe_smul,Y_smul]

omit [Nonempty β] in
theorem Y_sub (X Z : Operator ι β) : Y (X - Z) = Y X - Y Z :=
  map_sub (Ymap ι β) X Z

def nullSpace (ι β : Type) [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] :
    Submodule ℝ (Operator ι β) where
  carrier := {X | Werner X ∧ X.IsHermitian ∧ Y X = 0}
  zero_mem' := ⟨fun _ _ => by simp,PosSemidef.zero.isHermitian,map_zero (Ymap ι β)⟩
  add_mem' := by
    rintro X Z ⟨hx,hX,h0⟩ ⟨hz,hZ,h1⟩
    exact ⟨werner_add hx hz,hX.add hZ,by rw [Y_add,h0,h1,add_zero]⟩
  smul_mem' := by
    rintro c X ⟨hx,hX,h0⟩
    exact ⟨werner_smul c hx,hX.smul (by simp [IsSelfAdjoint]),by rw [Y_real,h0,smul_zero]⟩

def base (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix β α ℂ) : Operator ι β :=
  liftMap ι A (white ι α)

theorem base_mem (hL : L.Nonempty) : base ι A ∈ tested β L :=
  lift_tested (white_mem hL) _

theorem base_trace (ha : Aᴴ * A = 1) : (base ι A).trace = 1 := by
  rw [base,lift_trace ha,white_trace]

omit [Nonempty α] in
theorem base_zero (ha : Aᴴ * A = 1) (hd : Fintype.card α + 2 ≤ Fintype.card ι) :
    Y (base ι A) = 0 := by
  rw [base,lift_Y ha,Kernel.Y_zero (by omega)]

omit [Nonempty α] in
theorem base_werner (A : Matrix β α ℂ) : Werner (base ι A) := invariant _

theorem absorbs (ha : Aᴴ * A = 1) (hd : Fintype.card α + 2 = Fintype.card ι) :
    ∃ r : ℝ, 0 < r ∧ ∀ L : Set (Setoid ι), L.Nonempty →
      Absorbs (tested β L) (base ι A) (nullSpace ι β) r := by
  obtain ⟨c,hc,h⟩ := bounded_recovery (ι:=ι) ha (by omega) (by omega)
  refine ⟨whiteRad ι α/c,div_pos whiteRad_pos hc,?_⟩
  rintro L hL X ⟨hx,hX,h0⟩ hb
  obtain ⟨R,hR,rfl,hb'⟩ := h X hx hX h0
  have he := white_ball hL hR (hb'.trans (by rw [mul_comm]; exact (le_div_iff₀ hc).mp hb))
  rw [base,← map_add]
  exact lift_tested he A

end WBBoundary.Lift
