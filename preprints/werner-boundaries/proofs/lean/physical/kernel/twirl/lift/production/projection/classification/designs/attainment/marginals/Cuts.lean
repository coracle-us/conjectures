import TraceActions

/-! # Bipartitions and the partial transpose in the word basis -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit WBBoundary.Attainment
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Marginals
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {S : Finset ι}
  {A : Matrix β α ℂ} {X : Operator ι β}


def cut (S : Finset ι) : Setoid ι where
  r i j := i ∈ S ↔ j ∈ S
  iseqv := ⟨fun _ => Iff.rfl,Iff.symm,Iff.trans⟩

theorem cut_allowed {r : ℕ} (hr : 1 ≤ r) (hn : 3 ≤ Fintype.card ι) (S : Finset ι) :
    Allowed r {cut S} := by
  refine ⟨cut S,Set.mem_singleton _,le_trans ?_ hr⟩
  apply card_le_one.mpr
  intro i hi j hj
  by_contra hne
  have hsep : ¬ (i ∈ S ↔ j ∈ S) :=
    fun h => hne (mem_singles.mp hj i (Quotient.sound h))
  have hh : (univ : Finset ι) ⊆ {i,j} := by
    intro k _
    have hh' : (k ∈ S ↔ i ∈ S) ∨ (k ∈ S ↔ j ∈ S) := by tauto
    rcases hh' with h|h
    · simp [mem_singles.mp hi k (Quotient.sound h)]
    · simp [mem_singles.mp hj k (Quotient.sound h)]
  have h := card_le_card hh
  rw [card_univ,card_pair hne] at h
  omega

def swapWord (S : Finset ι) (u v : Word ι β) : Word ι β :=
  fun i => if i ∈ S then v i else u i

def pt (S : Finset ι) : Operator ι β →ₗ[ℝ] Operator ι β where
  toFun X := Matrix.of fun u v => X (swapWord S u v) (swapWord S v u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] [Fintype β] [DecidableEq β] [Nonempty β] in
theorem pt_entry (S : Finset ι) (X : Operator ι β) (u v : Word ι β) :
    pt S X u v = X (swapWord S u v) (swapWord S v u) := rfl

omit [Fintype β] [Nonempty β] in
theorem pt_one (S : Finset ι) : pt S (1 : Operator ι β) = 1 := by
  ext u v
  have h : swapWord S u v = swapWord S v u ↔ u = v := by
    refine ⟨fun h => ?_,fun h => h ▸ rfl⟩
    funext i
    by_cases hi : i ∈ S
    · simpa [swapWord,hi] using (congrFun h i).symm
    · simpa [swapWord,hi] using congrFun h i
  simp [pt_entry,Matrix.one_apply,h]

omit [Nonempty β] in
theorem pt_white (S : Finset ι) : pt S (white ι β) = white ι β := by
  rw [white,map_smul,pt_one]

def leftClass (S : Finset ι) (b : Quotient (cut S)) : Prop :=
  ∃ i ∈ S, Quotient.mk (cut S) i = b

omit [Fintype ι] [DecidableEq ι] in
theorem leftClass_iff {b : Quotient (cut S)} {i : ι} (hi : Quotient.mk (cut S) i = b) :
    leftClass S b ↔ i ∈ S := by
  refine ⟨?_,fun h => ⟨i,h,hi⟩⟩
  rintro ⟨j,hj,he⟩
  exact (show j ∈ S ↔ i ∈ S from Quotient.exact (he.trans hi.symm)).mp hj

omit [Fintype β] [DecidableEq β] [Nonempty β] in
theorem pt_product {x : Ket ι β} (hx : BlockProduct (cut S) x) :
    ∃ y : Ket ι β, pt S (proj x) = proj y := by
  obtain ⟨a,ha,hx⟩ := hx
  let g (u : Word ι β) (b : Quotient (cut S)) :=
    if leftClass S b then conj (a b u) else a b u
  refine ⟨WithLp.toLp 2 (fun u => ∏ b, g u b),?_⟩
  ext u v
  change x (swapWord S u v) * conj (x (swapWord S v u)) =
    (∏ b, g u b) * conj (∏ b, g v b)
  rw [hx,hx,map_prod,map_prod,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro b _
  by_cases h : leftClass S b
  · have he (u v : Word ι β) : a b (swapWord S u v) = a b v := by
      apply ha
      intro i hi
      exact if_pos ((leftClass_iff hi).mp h)
    rw [he,he]
    simp [g,h,mul_comm]
  have he (u v : Word ι β) : a b (swapWord S u v) = a b u := by
    apply ha
    intro i hi
    exact if_neg (mt (leftClass_iff hi).mpr h)
  rw [he,he]
  simp [g,h]

omit [DecidableEq β] [Nonempty β] in
theorem pt_positive (S : Finset ι) (hx : X ∈ tested β {cut S}) : (pt S X).PosSemidef := by
  induction hx using Submodule.span_induction with
  | mem X h =>
    obtain ⟨π,hπ,x,hx,rfl⟩ := h
    obtain rfl := Set.mem_singleton_iff.mp hπ
    obtain ⟨y,he⟩ := pt_product hx
    rw [he]
    exact proj_psd y
  | zero => rw [map_zero]; exact Matrix.PosSemidef.zero
  | add X Y _ _ hX hY => rw [map_add]; exact hX.add hY
  | smul c X _ hX =>
    change (pt S (c.val • X)).PosSemidef
    rw [map_smul]
    exact hX.smul c.property

theorem pt_definite (S : Finset ι) {z : ℝ} (hz : 0 < z) (hz' : z < 1)
    (hx : X ∈ tested β {cut S}) : (pt S (mix X (white ι β) z)).PosDef := by
  rw [mix,map_add,map_smul,map_smul,pt_white]
  exact noisy_definite hz hz' (pt_positive S hx)

end WBBoundary.Marginals
