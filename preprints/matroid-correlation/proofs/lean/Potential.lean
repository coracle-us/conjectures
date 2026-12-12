import Imports
/-!
Signed transfers on two families of cliques. The solvability condition is stated
against functions constant on every clique. This also handles disconnected graphs.
-/
noncomputable section
open Finset
namespace Corr
variable {ι : Type*}

def av (A : Finset ι) (h : ι → ℝ) := (∑ x ∈ A, h x) / (A.card:ℝ)

lemma av_mul (A : Finset ι) (h : ι → ℝ) (ha : A.Nonempty) :
    (A.card:ℝ)*av A h = ∑ x ∈ A, h x := by
  have h0 : (A.card:ℝ) ≠ 0 := by exact_mod_cast ha.card_pos.ne'
  unfold av
  field_simp

def Flat (I : Finset ι) (C : ι → Finset ι) (k : ι → ℝ) : Prop :=
  ∀ i ∈ I, ∀ x ∈ C i, ∀ y ∈ C i, k x = k y

def Compatible (I S : Finset ι) (C D : ι → Finset ι) : Prop :=
  ∀ k : ι → ℝ, Flat I C k → Flat S D k →
    (S.card:ℝ)*(∑ i ∈ I, av (C i) k) = (I.card:ℝ)*(∑ j ∈ S, av (D j) k)

variable [DecidableEq ι]

def loadAt (I : Finset ι) (C : ι → Finset ι) (f : ι → ι → ℝ) (x : ι) : ℝ :=
  ∑ i ∈ I, if x ∈ C i then f i x else 0

lemma loadAt_sum {I Q : Finset ι} {C : ι → Finset ι} (hc : ∀ i ∈ I, C i ⊆ Q)
    (f : ι → ι → ℝ) :
    ∑ x ∈ Q, loadAt I C f x = ∑ i ∈ I, ∑ x ∈ C i, f i x := by
  unfold loadAt
  rw [sum_comm]
  exact sum_congr rfl fun i hi => by
    rw [sum_ite_mem, inter_eq_right.mpr (hc i hi)]

lemma loadAt_subsum {I L : Finset ι} {C : ι → Finset ι} (f : ι → ι → ℝ) :
    ∑ x ∈ L, loadAt I C f x = ∑ i ∈ I, ∑ x ∈ C i ∩ L, f i x := by
  unfold loadAt
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [sum_ite_mem, inter_comm]

def delta (I : Finset ι) (C : ι → Finset ι) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun h := loadAt I C fun i x => h x - av (C i) h
  map_add' h k := by
    ext x
    simp only [loadAt, Pi.add_apply, av, sum_add_distrib, add_div]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split <;> ring
  map_smul' a h := by
    ext x
    simp only [loadAt, Pi.smul_apply, smul_eq_mul, av, RingHom.id_apply, ← mul_sum]
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by split <;> ring

def source (I : Finset ι) (C : ι → Finset ι) (s : ℝ) :=
  loadAt I C fun i _ => s^2 / (C i).card

variable [Fintype ι]

lemma dot_load (I : Finset ι) (C : ι → Finset ι) (k : ι → ℝ)
    (f : ι → ι → ℝ) :
    ∑ x, k x * loadAt I C f x = ∑ i ∈ I, ∑ x ∈ C i, k x * f i x := by
  have h := loadAt_sum (Q := univ) (I := I) (C := C) (fun i _ => subset_univ _)
    (fun i x => k x * f i x)
  simpa [loadAt, mul_sum, mul_ite] using h

lemma dot_source (I : Finset ι) (C : ι → Finset ι) (k : ι → ℝ) (s : ℝ) :
    ∑ x, k x * source I C s x = s^2 * ∑ i ∈ I, av (C i) k := by
  rw [source, dot_load, mul_sum]
  exact sum_congr rfl fun _ _ => by rw [← sum_mul, av]; ring

lemma dot_delta (I : Finset ι) (C : ι → Finset ι) (k : ι → ℝ) :
    ∑ x, k x * delta I C k x =
       ∑ i ∈ I, ∑ x ∈ C i, (k x - av (C i) k)^2 := by
  change (∑ x, k x * loadAt I C (fun i z => k z - av (C i) k) x) = _
  rw [dot_load]
  apply sum_congr rfl
  intro i _
  by_cases hi : (C i).Nonempty
  · have hz : ∑ x ∈ C i, (k x - av (C i) k) = 0 := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, av_mul _ _ hi, sub_self]
    have aux : ∀ x, (k x - av (C i) k)^2 = k x*(k x-av (C i) k) -
         av (C i) k * (k x-av (C i) k) := fun x => by ring
    simp_rw [aux]
    rw [sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero]
  · simp [not_nonempty_iff_eq_empty.mp hi]

lemma delta_pos (I : Finset ι) (C : ι → Finset ι) (k : ι → ℝ) :
    0 ≤ ∑ x, k x * delta I C k x := by
  rw [dot_delta]
  exact sum_nonneg fun i _ => sum_nonneg fun x _ => sq_nonneg _

lemma delta_zero {I : Finset ι} {C : ι → Finset ι} {k : ι → ℝ}
    (hz : ∑ x, k x * delta I C k x = 0) : Flat I C k := by
  rw [dot_delta] at hz
  have h := (sum_eq_zero_iff_of_nonneg (fun i _ =>
    sum_nonneg fun x _ => sq_nonneg _)).mp hz
  intro i hi x hx y hy
  have hi' := (sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg _)).mp (h i hi)
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (hi' x hx))).trans
    (sub_eq_zero.mp (sq_eq_zero_iff.mp (hi' y hy))).symm

lemma repr_dual (f : (ι → ℝ) →ₗ[ℝ] ℝ) : ∃ k : ι → ℝ, ∀ z, f z = ∑ x, k x * z x := by
  let d (i j : ι) : ℝ := if j = i then 1 else 0
  refine ⟨fun x => f (d x), fun z => ?_⟩
  have hd : ∑ i, z i • d i = z := by
    ext j
    simp [sum_apply, d]
  calc
    f z = f (∑ i, z i • d i) := congrArg f hd.symm
    _ = _ := by simp [mul_comm]

lemma solve {I S : Finset ι} {C D : ι → Finset ι}
    (hc : Compatible I S C D)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hI : 0 < (I.card:ℝ))
    (he : (I.card:ℝ)*s^2 = S.card*t^2) :
    ∃ h : ι → ℝ, ∀ x, s * delta I C h x + t * delta S D h x =
      source I C s x - source S D t x := by
  let L := s • delta I C + t • delta S D
  let v := source I C s - source S D t
  suffices v ∈ LinearMap.range L by
    obtain ⟨h, hL⟩ := this
    exact ⟨h, fun x => congrFun hL x⟩
  by_contra bad
  obtain ⟨f,hf,ker⟩ := Submodule.exists_le_ker_of_notMem bad
  obtain ⟨k,rep⟩ := repr_dual f
  have hk : f (L k) = 0 := ker (LinearMap.mem_range_self _ _)
  rw [rep] at hk
  simp only [L, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mul_add, mul_left_comm (k _) s, mul_left_comm (k _) t, sum_add_distrib,
    ← mul_sum] at hk
  have a := delta_pos I C k
  have b := delta_pos S D k
  have h0 := hc k (delta_zero (show ∑ x, k x * delta I C k x = 0 by nlinarith))
                  (delta_zero (show ∑ x, k x * delta S D k x = 0 by nlinarith))
  apply hf
  rw [rep]
  simp only [v, Pi.sub_apply, mul_sub, sum_sub_distrib, dot_source]
  apply (mul_eq_zero.mp (show (I.card:ℝ) * _ = 0 from ?_)).resolve_left hI.ne'
  linear_combination (∑ i ∈ I, av (C i) k) * he + t^2*h0

end Corr

namespace Corr
variable {ι : Type*} [DecidableEq ι]
structure Flows (I S : Finset ι) (C D : ι → Finset ι) (s t : ℝ) where
  a : ι → ι → ℝ
  b : ι → ι → ℝ
  u : ι → ℝ
  v : ι → ℝ
  massA : ∀ i ∈ I, ∑ x ∈ C i, a i x = s
  massB : ∀ j ∈ S, ∑ x ∈ D j, b j x = t
  additive : ∀ i j x, a i x + b j x = u i + v j
  balance : ∀ x, s * loadAt I C a x = t * loadAt S D b x

lemma existsFlows [Fintype ι] {I S : Finset ι} {C D : ι → Finset ι}
    (hC : ∀ i ∈ I, (C i).Nonempty) (hD : ∀ j ∈ S, (D j).Nonempty)
    (hc : Compatible I S C D)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hI : 0 < (I.card:ℝ))
    (he : (I.card:ℝ)*s^2 = S.card*t^2) :
    Nonempty (Flows I S C D s t) := by
  obtain ⟨h,hh⟩ := solve hc hs ht hI he
  let u := fun i => s / (C i).card + av (C i) h
  let v := fun j => t / (D j).card - av (D j) h
  let a := fun i x => u i - h x
  let b := fun j x => v j + h x
  refine ⟨⟨a,b,u,v,?_,?_,?_,?_⟩⟩
  · intro i hi
    have hn : ((C i).card:ℝ) ≠ 0 := by exact_mod_cast (hC i hi).card_pos.ne'
    simp only [a, u, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_add, av_mul _ _ (hC i hi)]
    field_simp
    ring
  · intro j hj
    have hn : ((D j).card:ℝ) ≠ 0 := by exact_mod_cast (hD j hj).card_pos.ne'
    simp only [b, v, sum_add_distrib, sum_const, nsmul_eq_mul, mul_sub, av_mul _ _ (hD j hj)]
    field_simp
    ring
  · intro i j x
    dsimp [a,b]
    ring
  · intro x
    have e1 : s*loadAt I C a x = source I C s x - s*delta I C h x := by
      change s*loadAt I C a x = loadAt I C (fun i _ => s^2/(C i).card) x -
          s*loadAt I C (fun i z => h z-av (C i) h) x
      simp only [loadAt, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by dsimp [a,u]; split <;> ring
    have e2 : t*loadAt S D b x = source S D t x + t*delta S D h x := by
      change t*loadAt S D b x = loadAt S D (fun j _ => t^2/(D j).card) x +
          t*loadAt S D (fun j z => h z-av (D j) h) x
      simp only [loadAt, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by dsimp [b,v]; split <;> ring
    linarith only [e1,e2,hh x]

end Corr
