import Summit.Parameters
/-! Every shorter length contributes, down to the fixed vertices. -/
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Space encode fixed zoom)
open scoped Nat
variable {p k u i δ : ℕ} [hp : Fact p.Prime]
variable {V : Type} [Fintype V] [DecidableEq V] {g : Perm V}

lemma shorter (hp2 : p ≠ 2) (sc : Scaled p) (st : Step p)
    (hg : g^(p^k)=1) (hu : ∀ j < k, p^j ≤ u+1)
    (c : ℤ) (hc : ∃ y : ℤ, c=p*y+(1-(Fintype.card V:ℤ))) :
    Depth p c u (power p (Fintype.card V)) (fixed g) := by
  classical
  induction k generalizing V with
  | zero =>
    rw [pow_zero,pow_one] at hg
    rw [hg,fixed_one]
    exact start sc hc
  | succ k ih =>
    have hu' : ∀ j < k, p^j ≤ u+1 := fun j hj => hu j (Nat.lt_succ_of_lt hj)
    by_cases hn : g^(p^k)=1
    · exact ih hn hu' hc
    rw [pow_succ] at hg
    obtain ⟨A,M,hf,hf',σ,e,hA,hs,he⟩ := split_top hg hn
    let _ : Stage p := ⟨k⟩
    let _ : DecidableEq A := Classical.typeDecidableEq _
    let _ : DecidableEq M := Classical.typeDecidableEq _
    have hsize := top_size (p:=p) e
    have hw := ih hs hu' (shift_down hsize hc)
    have ha : 0 < H p * Fintype.card A := Nat.mul_pos (NeZero.pos _) hA
    apply (extend (p:=p) hp2 (hu k (Nat.lt_succ_self _)) hA hs e he hw).weaken le_rfl
    rw [hsize]
    exact st _ _ ha

variable {G : Type} [Group G] [Fintype G]

lemma class_coeff (hp2 : p ≠ 2) (sc : Scaled p) (st : Step p)
    (gap : Gap p (Fintype.card V) δ) (ff : G →* Perm V) (hi : Function.Injective ff)
    (hsize : Nat.card G=p^fac p (Fintype.card V)) (y : G)
    (hg : (ff y)^(p^k*p)=1) (hn : (ff y)^(p^k)≠1) (hl : power p (Fintype.card V) ≤ i) :
    (p:ℤ)^(fac p (Fintype.card V)+power p (Fintype.card V)-δ) ∣
      copies y * (zoom p (1-(Fintype.card V:ℤ)) (fixed (ff y))).coeff i := by
  classical
  obtain ⟨A,M,hf,hf',σ,e,hA,hs,he⟩ := split_top hg hn
  let _ : Stage p := ⟨k⟩
  let _ : DecidableEq A := Classical.typeDecidableEq _
  let _ : DecidableEq M := Classical.typeDecidableEq _
  have hv := top_size (p:=p) e
  have hu : H p ≤ H p-1+1 := by omega
  have ht (j) (hj : j < k) : p^j ≤ H p-1+1 :=
    (Nat.pow_le_pow_right hp.out.pos hj.le).trans hu
  have hc := shift_down hv (show ∃ z : ℤ, 1-(Fintype.card V:ℤ)=p*z+(1-(Fintype.card V:ℤ))
    from ⟨0,by simp⟩)
  have hw := shorter hp2 sc st hs ht _ hc
  have hd := size_of_class ff hi y (proper p) hs e he
  rw [hsize] at hd
  exact (extend hp2 hu hA hs e he hw).extract (copies_dvd (k:=k) _ hd) (gap k _ _ hA hv) hl

end Summit
