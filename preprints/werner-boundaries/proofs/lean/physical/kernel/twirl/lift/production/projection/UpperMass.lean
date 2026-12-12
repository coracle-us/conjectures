import Triangular

/-! # Upper trace bounds for mixed and fully discrete partitions -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Projection
variable {ι β J : Type} [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] [Nonempty β] {q i j : ι}
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [FiniteDimensional ℂ J]
  {S : Finset ι} {π : Setoid ι} {f : ι → ι} {w : ι → J} {R : ℝ}

variable {T : Finset ι}

theorem label_exists (hs : S.card + 2 ≤ Fintype.card ι) (q : ι) :
    Nonempty (Others q ≃ Levels S) :=
  ⟨Fintype.equivOfCardEq ((others_card q).trans (card_levels hs).symm)⟩

omit [Nonempty β] in
theorem partition_exact (hf : Partners π S f) (hs : S.card + 2 ≤ Fintype.card ι)
    (s : S) (hd : Fintype.card ι - 1 ≤ Fintype.card β)
    (hw : ∑ i, w i = 0) (hi : IndependentOn w S) : Makes β {π} (gramOf w) := by
  obtain ⟨e⟩ := label_exists hs s.val
  exact raise_makes ((card_levels hs).le.trans hd) (mixed_exact e hf s hw hi)

omit [Nonempty β] in
theorem partition_upper (hf : Partners π S f) (hs : S.card + 2 ≤ Fintype.card ι)
    (s : S) (hd : Fintype.card ι - 1 ≤ Fintype.card β)
    (hw : ∑ i, w i = 0) (h : T ⊆ S) (hi : IndependentOn w T) :
    ∃ M, Produces β {π} (gramOf w) (Pzero ι) (S.card-T.card) M := by
  obtain ⟨q,hq⟩ := exists_mem_notMem_of_card_lt_card (s:=S) (t:=univ)
    (by rw [card_univ]; omega)
  obtain ⟨e⟩ := label_exists hs q
  obtain ⟨A,hA⟩ := sample_power h hq.2 hi
  refine ⟨budget π e f A (size w),fun ε he => ?_⟩
  have hm : ε^(S.card-T.card) ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨pow_pos he.1 _,pow_le_one₀ he.1.le he.2⟩
  have hx := mixed_upper e hf s (one_le_size w) (augmented_sum q hw ε)
    (augmented_bound w he) hm A (hA ε he.1.le).ge
  obtain ⟨X,hX,hY,hB⟩ := raise_upper ((card_levels hs).le.trans hd) hx
  exact ⟨X,hX,hY.trans (gram_augmented w he.1.le),by rw [mul_comm]; exact hB⟩

theorem card_without (q : ι) : (without q).card = Fintype.card ι - 1 :=
  by rw [without,card_erase_of_mem (mem_univ q),card_univ]

omit [Nonempty β] in
theorem discrete_upper (π : Setoid ι) (hn : 2 ≤ Fintype.card ι)
    (hd : Fintype.card ι - 1 ≤ Fintype.card β)
    (hw : ∑ i, w i = 0) (h : T ⊆ without q) (hi : IndependentOn w T) :
    ∃ M, Produces β {π} (gramOf w) (Pzero ι) (Fintype.card ι-1-T.card) M := by
  have hc : Fintype.card ↥(without q) = Fintype.card ι - 1 := by rw [Fintype.card_coe,card_without]
  have : Nonempty ↥(without q) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨A,hA⟩ := sample_power h (show q ∉ without q by simp [without]) hi
  rw [card_without] at hA
  refine ⟨fullBudget A (size w),fun ε he => ?_⟩
  have hm : ε^(Fintype.card ι-1-T.card) ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨pow_pos he.1 _,pow_le_one₀ he.1.le he.2⟩
  have hx := full_upper π (augmented_sum q hw ε)
    (augmented_bound w he) hm A (hA ε he.1.le).ge
  obtain ⟨X,hX,hY,hB⟩ := raise_upper (hc.le.trans hd) hx
  exact ⟨X,hX,hY.trans (gram_augmented w he.1.le),by rw [mul_comm]; exact hB⟩

end WBBoundary.Projection
