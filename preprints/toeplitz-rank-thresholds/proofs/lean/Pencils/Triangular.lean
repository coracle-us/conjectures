import Pencils.Borders

/-! Dimension accounting for a sequence of two independent equations per step. -/
noncomputable section
namespace Pencils
open Module Submodule

variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H]

def vanish (U : Submodule K H) (F G : ℕ → H →ₗ[K] K) (m : ℕ) : Submodule K H where
  carrier := {x | x ∈ U ∧ ∀ i, i < m → F i x = 0 ∧ G i x = 0}
  zero_mem' := ⟨U.zero_mem,fun i _ ↦ by simp⟩
  add_mem' := by
    rintro x y ⟨hx,hf⟩ ⟨hy,hg⟩
    exact ⟨U.add_mem hx hy,fun i hi ↦ by simp [(hf i hi).1,(hf i hi).2,(hg i hi).1,(hg i hi).2]⟩
  smul_mem' := by
    rintro c x ⟨hx,hf⟩
    exact ⟨U.smul_mem c hx,fun i hi ↦ by simp [(hf i hi).1,(hf i hi).2]⟩

variable {U : Submodule K H} {F G : ℕ → H →ₗ[K] K} {m : ℕ}

theorem mem_vanish {x : H} : x ∈ vanish U F G m ↔
    x ∈ U ∧ ∀ i, i < m → F i x = 0 ∧ G i x = 0 := Iff.rfl

theorem vanish_zero (U : Submodule K H) (F G : ℕ → H →ₗ[K] K) : vanish U F G 0 = U := by
  ext x
  simp [mem_vanish]

theorem vanish_succ (U : Submodule K H) (F G : ℕ → H →ₗ[K] K) (m : ℕ) :
    vanish U F G (m+1) = vanish U F G m ⊓ (F m).ker ⊓ (G m).ker := by
  ext x
  simp only [mem_vanish,Submodule.mem_inf,LinearMap.mem_ker]
  constructor
  · rintro ⟨hu,h⟩
    exact ⟨⟨⟨hu,fun i hi ↦ h i (by omega)⟩,(h m (by omega)).1⟩,(h m (by omega)).2⟩
  · rintro ⟨⟨⟨hu,h⟩,hx⟩,hy⟩
    refine ⟨hu,fun i hi ↦ ?_⟩
    by_cases he : i=m
    · exact he.symm ▸ And.intro hx hy
    · exact h i (by omega)

variable [FiniteDimensional K H]

theorem lose_two {f g : H →ₗ[K] K} {x y : H} (hx : x ∈ U) (hy : y ∈ U)
    (h : minor f g x y ≠ 0) : finrank K (U ⊓ f.ker ⊓ g.ker : Submodule K H) + 2 ≤ finrank K U := by
  have h₁ : U ⊓ f.ker < U := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro hu
    have hx' := LinearMap.mem_ker.mp (Submodule.mem_inf.mp (hu hx)).2
    have hy' := LinearMap.mem_ker.mp (Submodule.mem_inf.mp (hu hy)).2
    exact h (by simp [minor,hx',hy'])
  have h₂ : U ⊓ f.ker ⊓ g.ker < U ⊓ f.ker := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro hu
    have hm : f x • y - f y • x ∈ U ⊓ f.ker := by
      refine ⟨U.sub_mem (U.smul_mem _ hy) (U.smul_mem _ hx),LinearMap.mem_ker.mpr ?_⟩
      simp [mul_comm]
    have hz := LinearMap.mem_ker.mp (Submodule.mem_inf.mp (hu hm)).2
    exact h (by simpa only [minor,map_sub,map_smul,smul_eq_mul] using hz)
  have ha := Submodule.finrank_lt_finrank_of_lt h₁
  have hb := Submodule.finrank_lt_finrank_of_lt h₂
  omega

theorem triangular (h : ∀ i, i < m → ∃ x ∈ vanish U F G i, ∃ y ∈ vanish U F G i,
    minor (F i) (G i) x y ≠ 0) :
    finrank K (vanish U F G m) + 2*m ≤ finrank K U := by
  induction m with
  | zero => exact Submodule.finrank_mono (show vanish U F G 0 ≤ U from fun _ hx ↦ hx.1)
  | succ m ih =>
    obtain ⟨x,hx,y,hy,he⟩ := h m (by omega)
    have hp := lose_two hx hy he
    have hq := ih fun i hi ↦ h i (by omega)
    rw [vanish_succ]
    omega

end Pencils
