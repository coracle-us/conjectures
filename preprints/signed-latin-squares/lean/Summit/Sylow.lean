import Summit.Short
/-! The group argument separated from the scalar inequalities. -/
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Space encode fixed zoom)
open scoped Nat
variable {p i δ : ℕ} [hp : Fact p.Prime]

lemma maximal {G D : Type} [Group G] [Group D] (hh : IsPGroup p G)
    (ff : G →* D) (hi : Function.Injective ff) {y : G} (hy : y ≠ 1) :
    ∃ k : ℕ, (ff y)^(p^k*p)=1 ∧ (ff y)^(p^k)≠1 := by
  obtain ⟨k,hk⟩ := IsPGroup.iff_orderOf.mp hh y
  cases k with
  | zero =>
    rw [pow_zero,orderOf_eq_one_iff] at hk
    exact (hy hk).elim
  | succ k =>
    rw [pow_succ] at hk
    refine ⟨k,?_,?_⟩
    · rw [← map_pow,← hk,pow_orderOf_eq_one,map_one]
    · rw [← map_pow,← map_one ff,Ne,hi.eq_iff,← orderOf_dvd_iff_pow_eq_one,hk]
      exact Nat.not_dvd_of_pos_of_lt (pow_pos hp.out.pos _) (by
        simpa using Nat.mul_lt_mul_of_pos_left hp.out.one_lt (pow_pos hp.out.pos k))

lemma by_group {V : Type} [Fintype V] [DecidableEq V] {G : Type} [Group G] [Fintype G]
    (hp2 : p ≠ 2) (sc : Scaled p) (st : Step p)
    (gap : Gap p (Fintype.card V) δ)
    (ff : G →* Perm V) (hi : Function.Injective ff)
    (hh : IsPGroup p G) (hsize : Nat.card G=p^fac p (Fintype.card V))
    (hl : power p (Fintype.card V) ≤ i) :
    (p:ℤ)^(fac p (Fintype.card V)+power p (Fintype.card V)-δ) ∣
      (liftAt p (Fintype.card V)).coeff i := by
  classical
  let n := Fintype.card V
  let c : ℤ := 1-n
  let w (y : G) := (zoom p c (fixed (ff y))).coeff i
  have hw (g : G) (z : ConjAct G) : w (z • g) = w g := by unfold w;rw [fixed_smul]
  let m := (p:ℤ)^(fac p n+power p n-δ)
  have hne : m ∣ ∑ g ∈ univ.erase (1:G), w g := by
    apply sum_classes w hw
    intro y hy
    obtain ⟨k,hg,hn⟩ := maximal hh ff hi hy
    exact class_coeff hp2 sc st gap ff hi hsize y hg hn hl
  have ht := total ff
  rw [hsize,Nat.cast_pow] at ht
  have hz : m ∣ ∑ g, w g := by
    apply dvd_trans (pow_dvd_pow (p:ℤ) (show fac p n+power p n-δ ≤ fac p n+i by
      unfold n;omega))
    simpa only [map_sum,finsetSum_coeff] using scaled_coefficient ht c i
  rw [← add_sum_erase _ _ (mem_univ 1),dvd_add_left hne] at hz
  unfold w at hz
  rw [map_one,fixed_one] at hz
  exact hz

theorem upper {n : ℕ} (hp2 : p ≠ 2) (sc : Scaled p) (st : Step p) (gap : Gap p n δ)
    (hl : power p n ≤ i) : (p:ℤ)^(fac p n+power p n-δ) ∣ (liftAt p n).coeff i := by
  classical
  let P : Sylow p (Perm (Fin n)) := Classical.choice Sylow.nonempty
  have hs := P.card_eq_multiplicity
  rw [Nat.card_perm,Nat.card_eq_fintype_card (α:=Fin n),Nat.factorization_def _ hp.out] at hs
  rw [← Fintype.card_fin n] at gap hl ⊢
  exact by_group hp2 sc st gap P.toSubgroup.subtype Subtype.val_injective P.isPGroup' hs hl

end Summit
