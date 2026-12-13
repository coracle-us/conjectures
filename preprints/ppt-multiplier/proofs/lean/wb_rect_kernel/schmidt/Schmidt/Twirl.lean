import Schmidt.Hull
import Schmidt.Energy

/-!
# Existence of an exact finite two-pair twirl

Work on the Werner side. The unique minimizer of squared Frobenius
norm in the convex hull of the compact orbit is invariant under
every allowed conjugation. It is an actual finite convex combination.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Schmidt
open Matrix Set
open scoped Kronecker

variable {I J : Type}

def localW (U : Sq I) (V : Sq J) : Op (I × J) := (U ⊗ₖ V) ⊗ₖ (U ⊗ₖ V)

theorem continuous_kron {T : Type} [TopologicalSpace T] {f : T → Sq I} {g : T → Sq J}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun t => f t ⊗ₖ g t) := by
  apply continuous_matrix
  rintro ⟨i,j⟩ ⟨k,l⟩
  exact (hf.matrix_elem i k).mul (hg.matrix_elem j l)

theorem continuous_localW :
    Continuous (fun p : Sq I × Sq J => localW p.1 p.2) :=
  continuous_kron (continuous_kron continuous_fst continuous_snd)
    (continuous_kron continuous_fst continuous_snd)

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem unitary_localW {U : Sq I} {V : Sq J} (hu : Unitary U) (hv : Unitary V) :
    Unitary (localW U V) := (hu.kron hv).kron (hu.kron hv)

omit [DecidableEq I] [DecidableEq J] in
theorem localW_mul (U M : Sq I) (V N : Sq J) :
    localW (U*M) (V*N) = localW U V * localW M N := by
  simp only [localW,mul_kronecker_mul]

omit [Fintype I] [Fintype J] in
theorem localW_one : localW (1 : Sq I) (1 : Sq J) = 1 := by
  simp only [localW,one_kronecker_one]

def Werner (X : Op (I × J)) : Prop :=
  ∀ U : Sq I, ∀ V : Sq J, Unitary U → Unitary V → localW U V * X = X * localW U V

def orbit (X : Op (I × J)) : Set (Op (I × J)) :=
  (fun p : Sq I × Sq J => conjugate (localW p.1 p.2) X) ''
    ({U | Unitary U} ×ˢ {V | Unitary V})

theorem orbit_self (X : Op (I × J)) : X ∈ orbit X := by
  refine ⟨(1,1),⟨(unitary _).one_mem,(unitary _).one_mem⟩,?_⟩
  simp [localW_one,conjugate_apply]

theorem orbit_compact (X : Op (I × J)) : IsCompact (orbit X) := by
  exact ((compact_unitaries I).prod (compact_unitaries J)).image
    ((continuous_localW.matrix_mul continuous_const).matrix_mul continuous_localW.matrix_conjTranspose)

theorem orbit_preserved {U : Sq I} {V : Sq J} (hu : Unitary U) (hv : Unitary V)
    {X Y : Op (I × J)} (hy : Y ∈ convexHull ℝ (orbit X)) :
    conjugate (localW U V) Y ∈ convexHull ℝ (orbit X) := by
  let f := conjugate (localW U V)
  have hs : f '' orbit X ⊆ orbit X := by
    rintro _ ⟨_,⟨⟨M,N⟩,⟨hm,hn⟩,rfl⟩,rfl⟩
    refine ⟨(U*M,V*N),⟨(unitary _).mul_mem hu hm,(unitary _).mul_mem hv hn⟩,?_⟩
    exact (congrArg (fun W => conjugate W X) (localW_mul _ _ _ _)).trans (conjugate_mul _ _ _)
  apply convexHull_mono hs
  rw [←f.image_convexHull]
  exact mem_image_of_mem f hy

theorem twirl (X : Op (I × J)) :
    ∃ Y ∈ convexHull ℝ (orbit X), Werner Y := by
  have hn : (convexHull ℝ (orbit X)).Nonempty :=
    ⟨X,subset_convexHull _ _ (orbit_self X)⟩
  obtain ⟨Y,hy,hmin⟩ := (compact_convexHull (orbit_compact X)).exists_isMinOn hn
    continuous_energy.continuousOn
  refine ⟨Y,hy,?_⟩
  intro U V hu hv
  have hw := unitary_localW hu hv
  have hm := (convex_convexHull ℝ (orbit X)) hy (orbit_preserved hu hv hy)
    (show (0:ℝ) ≤ 2⁻¹ by norm_num) (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
  have he := energy_rigid (hw.preserves_energy Y) (hmin hm)
  calc
    localW U V * Y = conjugate (localW U V) Y * localW U V := by
      rw [conjugate_apply,Matrix.mul_assoc _ _ (localW U V),hw.left,mul_one]
    _ = Y * localW U V := by rw [←he]

theorem finite_twirl (X : Op (I × J)) :
    ∃ n : ℕ, ∃ w : Fin n → ℝ, ∃ U : Fin n → Sq I, ∃ V : Fin n → Sq J,
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ (∀ i, Unitary (U i) ∧ Unitary (V i)) ∧
      Werner (∑ i, w i • conjugate (localW (U i) (V i)) X) := by
  obtain ⟨Y,hy,hw⟩ := twirl X
  obtain ⟨n,_,w,z,hp,hs,hz,he⟩ := finite_mixture hy
  choose g hg h using hz
  refine ⟨n,w,fun i => (g i).1,fun i => (g i).2,hp,hs,hg,?_⟩
  have ht (i : Fin n) : conjugate (localW (g i).1 (g i).2) X = z i := h i
  simp_rw [ht,he]
  exact hw

end Schmidt
