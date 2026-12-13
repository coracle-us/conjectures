import Ladder.Orbit
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset Equiv Matrix Flags Socle
variable {r m n t i j k p d h q b a z e : ℕ}
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {A B : Grid m} {w : R} {Y : Matrix (Fin m) (Fin m) R}
variable {F : R →ₗ[K] K} {l u v c : Fin m} {x y : Fin m → ℕ} {W : Grid m}

lemma first_lt {a b : Fin m} {W : Grid m} {x y u v : Fin m → ℕ}
    (ha : Best p F Y (pair W a b x y)) (hab : a < b)
    (he : ∀ j, u j + v j = x j + y j) (ht : ∑ j, v j < ∑ j, y j) :
    ¬ Live F Y (pair W a b u v) := by
  intro hv
  have hh := ha.min _ hv (by simp only [total_pair,he])
  simp only [first_pair W hab,he] at hh
  have hl := Nat.mul_lt_mul_of_pos_left ht (show 0 < b.val-a.val by omega)
  omega

lemma second_gt {a b : Fin m} {W : Grid m} {x y u v : Fin m → ℕ}
    (ha : Best p F Y (pair W a b x y)) (hab : a < b)
    (he : ∀ j, u j + v j = x j + y j) (ht : ∑ j, v j = ∑ j, y j)
    (hm : moment y < moment v) :
    ¬ Live F Y (pair W a b u v) := by
  intro hv
  have hh := ha.max _ hv (by simp only [total_pair,he]) (by simp only [first_pair W hab,he,ht])
  simp only [second_pair W hab,he] at hh
  have hl := Nat.mul_lt_mul_of_pos_left hm (show 0 < b.val-a.val by omega)
  omega


lemma apply_factor (F : R →ₗ[K] K) (ε : K) (a b : Fin m → ℕ) (y : R) :
    F (factor (algebraMap K R ε) a b * y) = factor ε a b * F y := by
  have he : factor (algebraMap K R ε) a b = algebraMap K R (factor ε a b) := by
    simp [factor]
  rw [he,←Algebra.smul_def,map_smul,smul_eq_mul]

lemma vanish (ha : Best p F Y (pair W u v x y)) (hab : u < v)
    (P : Plan x y c p) (U V : Mat m K) :
    let Z := act U Y V
    F (value Z W * factors (Z u) (Z v) P.d P.g P.f (-1)) = 0 := by
  dsimp only
  rw [expand_factors,mul_sum,map_sum]
  apply sum_eq_zero
  intro a hv
  have hv' := choice_iff.mp hv
  have hn := first_lt (u:=bin P.d P.f a) (v:=P.g+a) ha hab
    (P.balance_before hv') (P.sum_before hv')
  have hz : F (value (act U Y V) (pair W u v (bin P.d P.f a) (P.g+a))) = 0 :=
    Classical.byContradiction fun hh => hn ⟨U,V,hh⟩
  rw [value_pair] at hz
  rw [mul_left_comm,←show algebraMap K R (-1) = -1 by simp,apply_factor,hz,mul_zero]

def slide (u v : Fin m) (z : K) : Mat m K :=
  1 + Matrix.single u v z + Matrix.single v v (z-1)

lemma step_row (u v : Fin m) (z : K) (Z : Mat m R) :
    liftM R (slide u v z) * Z =
      Z + Matrix.single u v (algebraMap K R z) * Z +
        Matrix.single v v (algebraMap K R z - 1) * Z := by
  simp only [slide,liftM,Matrix.map_add _ (map_add _),Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_single,map_sub,map_one,add_mul,one_mul]

lemma slide_a (hu : u ≠ v) (z : K) (Z : Mat m R) (j : Fin m) :
    (liftM R (slide u v z) * Z) u j = Z u j + algebraMap K R z * Z v j := by
  rw [step_row,Matrix.add_apply,Matrix.add_apply,single_mul_apply_same,
    single_mul_apply_of_ne _ _ _ _ _ hu,add_zero]

lemma slide_b (hu : u ≠ v) (z : K) (Z : Mat m R) (j : Fin m) :
    (liftM R (slide u v z) * Z) v j = algebraMap K R z * Z v j := by
  rw [step_row,Matrix.add_apply,Matrix.add_apply,single_mul_apply_same,
    single_mul_apply_of_ne _ _ _ _ _ hu.symm]
  ring

lemma slide_same (hu : l ≠ u) (hv : l ≠ v) (z : K) (Z : Mat m R) (j : Fin m) :
    (liftM R (slide u v z) * Z) l j = Z l j := by
  rw [step_row,Matrix.add_apply,Matrix.add_apply,single_mul_apply_of_ne _ _ _ _ _ hu,
    single_mul_apply_of_ne _ _ _ _ _ hv,add_zero,add_zero]
end Ladder
