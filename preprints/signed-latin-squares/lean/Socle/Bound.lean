import Socle.Reverse
set_option autoImplicit false
noncomputable section
namespace Socle
open Finset Equiv Matrix Flags
variable {r m n t i j k p d h : ℕ}
universe u
variable {R : Type u} [CommRing R] {A B : Grid m}
variable {Y : Matrix (Fin m) (Fin m) R} {a b : Fin m} {s : ℕ}

lemma no_route (ha : Extreme.{u} p k h s A) (hk : k+1 ≤ m)
    (hl : route hk Fin.revPerm ≤ A) : False := by
  obtain ⟨B,hb⟩ := exists_add_of_le hl
  rw [add_comm] at hb
  subst A
  obtain ⟨S,ringS,charS,J,w,Z,hJ,hw,hZ,hm,hv⟩ := ha.live
  have kill (σ : Perm (Fin (k+1))) (hn : σ ≠ Fin.revPerm) :
      w * value Z (B + route hk σ) = 0 := by
    by_contra! hh
    have he : Live.{u} p k h s (B + route hk σ) :=
      ⟨S,ringS,charS,J,w,Z,hJ,hw,hZ,hm,hh⟩
    have hb := ha.max _ he (by rw [area_add,area_add,(route_scores hk σ).1,
      (route_scores hk Fin.revPerm).1]) (by rw [first_add,first_add,
      (route_scores hk σ).2.1,(route_scores hk Fin.revPerm).2.1])
    rw [second_add,second_add,(route_scores hk σ).2.2,
      (route_scores hk Fin.revPerm).2.2] at hb
    exact (reverse_strict σ hn).not_ge (Nat.le_of_add_le_add_left hb)
  have hh : ∑ σ : Perm (Fin (k+1)), ((Perm.sign σ : ℤ) : S) *
      (w * value Z (B + route hk σ)) = 0 := by
    have he := hZ (Fin.castLE hk) (Fin.castLE hk)
    rw [det_apply'] at he
    apply Eq.trans _ (show w * value Z B * (∑ σ : Perm (Fin (k+1)), ((Perm.sign σ : ℤ) : S) *
      ∏ i, Z (Fin.castLE hk (σ i)) (Fin.castLE hk i)) = 0 from by
        simp only [submatrix_apply] at he
        rw [he,mul_zero])
    rw [mul_sum]
    apply sum_congr rfl
    intro σ _
    rw [value_add,value_route]
    ring
  rw [sum_eq_single_of_mem Fin.revPerm (mem_univ _)] at hh
  · have hu : IsUnit (((Perm.sign (Fin.revPerm (n:=k+1))) : ℤ) : S) := by
      exact (Perm.sign (Fin.revPerm (n:=k+1))).isUnit.map (Int.castRingHom S)
    exact hv (hu.mul_right_eq_zero.mp hh)
  intro σ _ hn
  rw [kill σ hn,mul_zero]

theorem Extreme.density [Fact p.Prime] (ha : Extreme.{u} p k h s A) :
    area A ≤ m*k*(p-1) := by
  by_contra! hg
  have hk : k+1 ≤ m := by
    by_contra! he
    have h1 := area_le ha.small
    exact hg.not_ge (h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))))
  refine no_route ha hk (route_le hk ?_)
  intro i j hij
  have hp := (Fact.out : p.Prime).one_lt
  apply positive (by omega : 0 < p-1) ha.small (interlace ha) (interlace ha.flip)
  rw [hij,mul_comm k m]
  exact hg

theorem Live.bound [Fact p.Prime] (ha : Live.{u} p k h 0 A) :
    area A ≤ m*k*(p-1)+p*h := by
  obtain ⟨s,B,hb,he⟩ := Socle.choose ha
  have hx := hb.density
  have hs := Nat.mul_le_mul_left p hb.live.le
  omega
end Socle
