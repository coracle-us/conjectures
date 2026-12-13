import Socle.Result
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset Equiv Matrix Flags Socle
variable {r m n t i j k p d h q b a z e : ℕ}
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {A B : Grid m} {w : R} {Y : Matrix (Fin m) (Fin m) R}
abbrev Mat (m : ℕ) (S : Type) := Matrix (Fin m) (Fin m) S

def liftM (R : Type) [CommRing R] [Algebra K R] (U : Mat m K) : Mat m R :=
  U.map (algebraMap K R)

def act (U : Mat m K) (Y : Mat m R) (V : Mat m K) : Mat m R :=
  liftM R U * Y * liftM R V

lemma act_id (K : Type) [Field K] [Algebra K R] (Y : Mat m R) :
    act (1 : Mat m K) Y (1 : Mat m K) = Y := by
  simp only [act,liftM,Matrix.map_one _ (map_zero _) (map_one _),one_mul,mul_one]

lemma act_mul (U W V : Mat m K) (Y : Mat m R) :
    act (W*U) Y V = liftM R W * act U Y V := by
  simp only [act,liftM,Matrix.map_mul,Matrix.mul_assoc]

lemma act_flip (U V : Mat m K) (Y : Mat m R) :
    (act U Y V)ᵀ = act Vᵀ Yᵀ Uᵀ := by
  simp only [act,liftM,transpose_mul,mul_assoc]
  rfl

def Live (F : R →ₗ[K] K) (Y : Mat m R) (A : Grid m) : Prop :=
  ∃ U V : Mat m K, F (value (act U Y V) A) ≠ 0

variable {F : R →ₗ[K] K}

lemma Live.flip (ha : Live F Y A) : Live F Yᵀ (tr A) := by
  obtain ⟨U,V,h⟩ := ha
  exact ⟨Vᵀ,Uᵀ,by rwa [←act_flip,value_tr]⟩

structure Best (p : ℕ) (F : R →ₗ[K] K) (Y : Mat m R) (A : Grid m) : Prop where
  live : Live F Y A
  small : ∀ i j, A i j ≤ p-1
  min : ∀ B : Grid m, Live F Y B → area B = area A → first A ≤ first B
  max : ∀ B : Grid m, Live F Y B → area B = area A → first B = first A → second B ≤ second A

lemma Best.flip (ha : Best p F Y A) : Best p F Yᵀ (tr A) := by
  refine ⟨ha.live.flip,fun i j => ha.small j i,?_,?_⟩
  · intro B hB hA
    rw [area_tr] at hA
    rw [first_tr,←first_tr B]
    exact ha.min _ hB.flip (by rwa [area_tr])
  · intro B hB hA hf
    rw [area_tr] at hA
    rw [first_tr] at hf
    rw [second_tr,←second_tr B]
    exact ha.max _ hB.flip (by rwa [area_tr]) (by rwa [first_tr])

theorem get_best (ha : Live F Y A)
    (hs : ∀ B : Grid m, Live F Y B → area B = area A → ∀ i j, B i j < p) :
    ∃ B : Grid m, Best p F Y B ∧ area B = area A := by
  classical
  let T := (Fintype.piFinset (fun _ : Fin m =>
    Fintype.piFinset (fun _ : Fin m => range (area A + 1)))).filter
      (fun B => Live F Y B ∧ area B = area A)
  have ht (B : Grid m) : B ∈ T ↔ Live F Y B ∧ area B = area A := by
    refine ⟨fun hb => (mem_filter.mp hb).2,fun hb => mem_filter.mpr ⟨?_,hb⟩⟩
    simp only [Fintype.mem_piFinset,mem_range]
    intro i j
    have := cell_le B i j
    omega
  obtain ⟨Z,hz,hm⟩ := exists_min_image T first ⟨A,(ht _).mpr ⟨ha,rfl⟩⟩
  obtain ⟨B,hb,hb'⟩ := exists_max_image (T.filter (fun b => first b = first Z))
    second ⟨Z,mem_filter.mpr ⟨hz,rfl⟩⟩
  obtain ⟨hB,hf⟩ := mem_filter.mp hb
  obtain ⟨hl,he⟩ := (ht _).mp hB
  refine ⟨B,⟨hl,fun i j => Nat.le_sub_one_of_lt (hs _ hl he i j),?_,?_⟩,he⟩
  · intro C hC ha
    rw [hf]
    exact hm _ ((ht _).mpr ⟨hC,ha.trans he⟩)
  · intro C hC ha hf'
    exact hb' _ (mem_filter.mpr ⟨(ht _).mpr ⟨hC,ha.trans he⟩,hf'.trans hf⟩)

end Ladder
