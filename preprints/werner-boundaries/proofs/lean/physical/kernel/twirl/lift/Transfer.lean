import Relative

/-! # Transferring low-dimensional realizations to the prescribed line -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical WBBoundary.Collective
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
namespace WBBoundary.Lift
variable {ι α β : Type} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
  {A : Matrix β α ℂ} {L : Set (Setoid ι)} {X : Operator ι β}

variable {γ J : Type} [Fintype γ] [DecidableEq γ] [Nonempty γ]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] {v : ι → J}
  {r a : ℕ} {C M : ℝ} {B : Matrix β γ ℂ} {K : Mat ι}

def Makes (γ : Type) [Fintype γ] [DecidableEq γ] (L : Set (Setoid ι)) (G : Mat ι) : Prop :=
  ∃ X ∈ tested γ L, Y X = G

def Produces (γ : Type) [Fintype γ] [DecidableEq γ] (L : Set (Setoid ι))
    (G K : Mat ι) (a : ℕ) (M : ℝ) : Prop :=
  ∀ ε : ℝ, ε ∈ Set.Ioc 0 1 →
    ∃ X ∈ tested γ L, Y X = G + (ε:ℂ) • K ∧ ε^a * X.trace.re ≤ M

theorem transfer_exact (hb : Bᴴ * B = 1) (hd : Fintype.card ι - 1 ≤ Fintype.card β)
    {G : Mat ι} (hg : Centered G) (hp : Makes γ L G) :
    ∃ Z ∈ tested β L, E β G - Z ∈ nullSpace ι β := by
  obtain ⟨T,ht,hy⟩ := hp
  refine ⟨_,lift_tested ht B,werner_sub (E_werner _) (invariant _),
    (E_hermitian hg.hermitian).sub (lift_hermitian (tested_positive ht).isHermitian B),?_⟩
  rw [Y_sub,inverse hd hg,lift_Y hb,hy,sub_self]

theorem transfer_approximation (hb : Bᴴ * B = 1) (hd : Fintype.card ι - 1 ≤ Fintype.card β)
    {G : Mat ι} (hg : Centered G) (hk : Centered K) (hp : Produces γ L G K a M) :
    Approximation (tested β L) (nullSpace ι β) (E β G) (E β K) a M := by
  intro ε he
  obtain ⟨T,ht,hy,hM⟩ := hp ε he
  have hm := lift_tested ht B
  have hw := werner_add (E_werner (δ:=β) G) (werner_smul ε (E_werner K))
  have hh := (E_hermitian (δ:=β) hg.hermitian).add
    ((E_hermitian hk.hermitian).smul (k:=ε) (by simp [IsSelfAdjoint]))
  refine ⟨_,hm,⟨werner_sub hw (invariant _),hh.sub (tested_positive hm).isHermitian,?_⟩,?_⟩
  · rw [Y_sub,Y_add,Y_real,inverse hd hg,inverse hd hk,lift_Y hb,hy,sub_self]
  refine (mul_le_mul_of_nonneg_left (norm_le_trace (tested_positive hm))
    (pow_nonneg he.1.le a)).trans ?_
  rw [lift_trace hb]
  exact hM

theorem exact (c : Circuits ι r C)
    (ha : Aᴴ * A = 1) (hd : Fintype.card α + 2 = Fintype.card ι)
    (hb : Bᴴ * B = 1) (hβ : Fintype.card ι - 1 ≤ Fintype.card β)
    (hL : L.Nonempty) (hv : ∑ i, v i = 0) (hp : Makes γ L (gramOf v)) :
    Sharp (observables β c) (tested β L) (base ι A) (E β (gramOf v))
      (white ι β) (massSlope v) 0 := by
  obtain ⟨s,hs,h⟩ := absorbs ha hd
  obtain ⟨T,ht,he⟩ := transfer_exact hb hβ (gram_centered hv) hp
  apply exact_ray hs (h L hL) ht he
  have hn : 1 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card ι by omega)
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hn) (H_pos _).le) (signal_nonneg v)

theorem rate (c : Circuits ι r C)
    (ha : Aᴴ * A = 1) (hd : Fintype.card α + 2 = Fintype.card ι)
    (hb : Bᴴ * B = 1) (hβ : Fintype.card ι - 1 ≤ Fintype.card β)
    (hL : L.Nonempty) (hk : AtLeast (r+a) L) (hn : r+a < Fintype.card ι) (ha0 : 0 < a)
    (hv : ∑ i, v i = 0) (hs : 0 < signal v)
    (hc : ∀ U : Finset ι, U.card = r+1 → ∑ i ∈ U, c.coeff U i • v i = 0)
    (hK : Centered K) (hp : Produces γ L (gramOf v) K a M) :
    Sharp (observables β c) (tested β L) (base ι A) (E β (gramOf v))
      (white ι β) (massSlope v) a := by
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  have p := section_path c hβ q (base_trace ha) (base_zero ha hd.le) hv hs hc
  have h := transfer_approximation hb hβ (gram_centered hv) hK hp
  obtain ⟨s,hs',hsb⟩ := absorbs ha hd
  have hw := white_direction (β:=β) hL (E_hermitian hK.hermitian)
  obtain ⟨l,u,δ,hl,hu,hδ,H⟩ := sharp_relative ha0 (Da_pos c (by omega) a)
    (fun _ hx => (generated c hk (by omega)).power hn hx) p hw hs' (hsb L hL) h
  exact ⟨l,u,δ,hl,hu,hδ,fun t ht => by rw [if_neg ha0.ne']; exact H t ht⟩

end WBBoundary.Lift
