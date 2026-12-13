import Socle.Weights
set_option autoImplicit false
noncomputable section
namespace Socle
open Finset Equiv Matrix Flags
variable {r m n t i j k p d h : ℕ}
universe u
variable {R : Type u} [CommRing R] {A B : Grid m}
variable {Y : Matrix (Fin m) (Fin m) R} {a b : Fin m} {s : ℕ}

def bin (u v : Fin m → ℕ) (z : Fin m → ℕ) : Fin m → ℕ := fun j => u j + (v j - z j)

def choices (u : Fin m → ℕ) := Fintype.piFinset (fun i => range (u i + 1))

lemma choice_iff {u z : Fin m → ℕ} : z ∈ choices u ↔ z ≤ u := by
  simp [choices,Fintype.mem_piFinset,Pi.le_def]

def factors (L V : Fin m → R) (f g d : Fin m → ℕ) (ε : R) :=
  ∏ i, (L i ^ f i * V i ^ g i * (ε * V i + L i) ^ d i)

def factor (ε : R) (d z : Fin m → ℕ) : R := ∏ i, (ε ^ z i * (d i).choose (z i))

lemma expand_factors (L V : Fin m → R) (f g d : Fin m → ℕ) (ε : R) :
    factors L V f g d ε =
    ∑ z ∈ choices d, factor ε d z *
        ∏ j, (L j ^ bin f d z j * V j ^ (g+z) j) := by
  have he (i : Fin m) :
      L i ^ f i * V i ^ g i * (ε * V i + L i) ^ d i =
      ∑ r ∈ range (d i+1), ε^r * (d i).choose r *
        (L i ^ (f i + (d i-r)) * V i ^ (g i+r)) := by
    rw [add_pow,mul_sum]
    apply sum_congr rfl
    intro r _
    rw [mul_pow,pow_add,pow_add]
    ring
  simp only [factors,he]
  rw [prod_univ_sum]
  simp only [factor,choices,bin,Pi.add_apply,prod_mul_distrib]

lemma unit_choose [Fact p.Prime] [CharP R p] (hj : j ≤ i) (hi : i < p) :
    IsUnit ((i.choose j : ℕ) : R) := by
  have hp : p.Prime := Fact.out
  have hc : (i.choose j).Coprime p := by
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd,hp.dvd_choose_iff (lt_of_le_of_lt hj hi) hj]
    rintro ⟨l,hl,hd⟩
    have := Nat.le_of_dvd (show 0 < i-l by omega) hd
    omega
  have hu := ((ZMod.isUnit_iff_coprime _ _).mpr hc).map (ZMod.castHom (dvd_refl p) R)
  rwa [map_natCast] at hu

lemma factor_unit [Fact p.Prime] [CharP R p] {d z : Fin m → ℕ}
    (hd : ∀ i, d i < p) (hz : z ≤ d) : IsUnit (factor (1:R) d z) := by
  unfold factor
  refine prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one ?_
  intro i _
  rw [one_pow,one_mul]
  exact unit_choose (hz _) (hd _)

open Polynomial

lemma subst_factors (Y : Matrix (Fin m) (Fin m) R) (a b : Fin m) (hab : a ≠ b)
    (f g d : Fin m → ℕ) :
    factors (shear Y a b a) (shear Y a b b) d g f (-1) =
      factors (fun j => C (Y a j)) (fun j => X*C (Y b j)) f g d 1 := by
  unfold factors
  apply prod_congr rfl
  intro j _
  rw [shear_a _ hab,shear_b _ hab,neg_one_mul,neg_add_eq_sub,add_sub_cancel_right,
    one_mul,add_comm (X * C (Y b j))]
  ring

lemma expand_subst (Y : Matrix (Fin m) (Fin m) R) (a b : Fin m)
    (f g d : Fin m → ℕ) :
    factors (fun j => C (Y a j)) (fun j => X*C (Y b j)) f g d 1 =
      ∑ z ∈ choices d, C (factor 1 d z *
        ∏ j, (Y a j ^ bin f d z j * Y b j ^ (g+z) j)) * X ^ (∑ j, (g+z) j) := by
  rw [expand_factors]
  apply sum_congr rfl
  intro z _
  simp only [factor,one_pow,one_mul,mul_pow,prod_mul_distrib,map_mul,map_prod,
    map_natCast,map_pow,←prod_pow_eq_pow_sum]
  ring

lemma rest_map (Y : Matrix (Fin m) (Fin m) R) (a b : Fin m) (W : Grid m)
    (ha : ∀ j, W a j = 0) (hb : ∀ j, W b j = 0) :
    value (shear Y a b) W = C (value Y W) := by
  simp only [value,map_prod,map_pow]
  apply prod_congr rfl
  intro i _
  by_cases hi : i = a
  · subst i
    simp [ha]
  by_cases hj : i = b
  · subst i
    simp [hb]
  simp only [shear_other _ hi hj]
end Socle
