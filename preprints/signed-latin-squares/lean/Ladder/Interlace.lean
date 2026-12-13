import Ladder.Mix
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset Equiv Matrix Flags Socle
variable {r m n t i j k p d h q b a z e : ℕ}
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {A B : Grid m} {w : R} {Y : Matrix (Fin m) (Fin m) R}
variable {F : R →ₗ[K] K} {l u v c : Fin m} {x y : Fin m → ℕ} {W : Grid m}

lemma slide_subst (hab : u ≠ v) (W : Grid m) (Z : Mat m R) (z : K)
    (wa : ∀ j, W u j = 0) (wb : ∀ j, W v j = 0) (f g d : Fin m → ℕ) :
    let T := liftM R (slide u v z) * Z
    value T W * factors (T u) (T v) d g f (-1) =
      ∑ a ∈ choices d, (factor (1:K) d a * z^(∑ j, (g+a) j)) •
        value Z (pair W u v (bin f d a) (g+a)) := by
  dsimp only
  have ha : value (liftM R (slide u v z) * Z) W = value Z W := by
    apply prod_congr rfl
    intro i _
    by_cases hi : i = u
    · subst i
      simp [wa]
    by_cases hj : i = v
    · subst i
      simp [wb]
    simp only [slide_same hi hj]
  have hb : factors ((liftM R (slide u v z) * Z) u) ((liftM R (slide u v z) * Z) v)
        d g f (-1) = factors (Z u) (fun j => algebraMap K R z * Z v j) f g d 1 := by
    unfold factors
    apply prod_congr rfl
    intro j _
    rw [slide_a hab,slide_b hab,neg_one_mul,neg_add_eq_sub,add_sub_cancel_right,
      one_mul,add_comm (algebraMap K R z * Z v j)]
    ring
  rw [ha,hb,expand_factors,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [value_pair,Algebra.smul_def]
  simp only [factor,one_pow,one_mul,mul_pow,prod_mul_distrib,map_mul,map_prod,
    map_natCast,map_pow,←prod_pow_eq_pow_sum]
  ring

open Polynomial
lemma relation [Infinite K] (ha : Best p F Y (pair W u v x y)) (hab : u < v)
    (P : Plan x y c p) (U V : Mat m K)
    (wa : ∀ j, W u j = 0) (wb : ∀ j, W v j = 0) :
    ∑ z ∈ choices P.d,
      C (factor 1 P.d z * F (value (act U Y V) (pair W u v (bin P.f P.d z) (P.g+z)))) *
        X ^ (∑ j, (P.g+z) j) = 0 := by
  apply Polynomial.funext
  intro a
  have h0 := vanish ha hab P (slide u v a * U) V
  dsimp only at h0
  rw [act_mul,slide_subst hab.ne _ _ _ wa wb,map_sum] at h0
  rw [eval_finsetSum,eval_zero]
  refine Eq.trans ?_ h0
  apply sum_congr rfl
  intro z _
  rw [eval_mul,eval_C,eval_pow,eval_X,map_smul,smul_eq_mul]
  ring

lemma clash [Fact p.Prime] [CharP K p] [Infinite K]
    (ha : Best p F Y (pair W u v x y)) (hab : u < v)
    (P : Plan x y c p) (wa : ∀ j, W u j = 0) (wb : ∀ j, W v j = 0) : False := by
  obtain ⟨U,V,hv⟩ := ha.live
  have hh := congrArg (fun L : K[X] => L.coeff (∑ i, y i))
    (relation ha hab P U V wa wb)
  simp only [finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at hh
  rw [sum_eq_single_of_mem P.z (choice_iff.mpr P.below)] at hh
  · rw [P.bottom,P.top,ite_eq_left rfl] at hh
    exact hv ((factor_unit P.small P.below).mul_right_eq_zero.mp hh)
  intro a hvc hvz
  split
  next ht =>
    have hl := choice_iff.mp hvc
    have hn := second_gt (u:=bin P.f P.d a) (v:=P.g+a) ha hab
      (P.balance_after hl) ht.symm (P.better hl hvz ht)
    have hz : F (value (act U Y V) (pair W u v (bin P.f P.d a) (P.g+a))) = 0 :=
      Classical.byContradiction fun h0 => hn ⟨U,V,h0⟩
    rw [hz,mul_zero]
  next => rfl

theorem ordered [Fact p.Prime] [CharP K p] [Infinite K] (ha : Best p F Y A) :
    Interlace (p-1) A := by
  intro u v hab c
  by_contra! ht
  obtain ⟨P⟩ := make_plan (Fact.out : p.Prime).pos (ha.small u) (ha.small v) ht
  have hh : Best p F Y (pair (rest A u v) u v (A u) (A v)) := by
    rwa [restore _ hab.ne]
  exact clash hh hab P (by simp [rest]) (by simp [rest])

end Ladder
