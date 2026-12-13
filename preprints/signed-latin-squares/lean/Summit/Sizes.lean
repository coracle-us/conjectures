import Summit.Cycles
/-! Controlling the multiplicity of a nontrivial fixed polynomial. -/
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Space encode fixed zoom)
open scoped Nat

variable {G D : Type} [Group G] [Group D]
abbrev Cent (g : G) := Subgroup.centralizer ({g} : Set G)
def copies (g : G) := Nat.card (MulAction.orbit (ConjAct G) g)

lemma group_dvd [Finite G] (ff : G →* D) (hi : Function.Injective ff) (g : G) :
    Nat.card G ∣ copies g * Nat.card (Cent (ff g)) := by
  classical
  let _ := Fintype.ofFinite G
  let S := MulAction.stabilizer (ConjAct G) g
  let m := ff.comp (ConjAct.ofConjAct.toMonoidHom.comp S.subtype)
  have hm (z : S) : m z ∈ Cent (ff g) := by
    have h := MulAction.mem_stabilizer_iff.mp z.2
    rw [ConjAct.smul_def,mul_inv_eq_iff_eq_mul] at h
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact (map_mul ff _ _).symm.trans ((congrArg ff h).trans (map_mul ff _ _))
  have hd : Nat.card S ∣ Nat.card (Cent (ff g)) := by
    apply Subgroup.card_dvd_of_injective (m.codRestrict _ hm)
    intro x y e
    exact Subtype.ext (ConjAct.ofConjAct.injective (hi (congrArg Subtype.val e)))
  have h : copies g * Nat.card S = Nat.card G := by
    let _ := Fintype.ofFinite (MulAction.orbit (ConjAct G) g)
    let _ := Fintype.ofFinite (MulAction.stabilizer (ConjAct G) g)
    unfold copies S
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
      MulAction.card_orbit_mul_card_stabilizer_eq_card_group,← Nat.card_eq_fintype_card]
    exact Nat.card_congr ConjAct.ofConjAct.toEquiv
  rw [← h]
  exact Nat.mul_dvd_mul_left _ hd

variable {A M V : Type} [Fintype A] [Fintype M] {N k : ℕ} [NeZero N] {σ : Perm M}
lemma turn_cent (hk : (k:ZMod N) ≠ 0) (hs : σ^k=1) :
    Nat.card (Cent (turn N A σ)) ∣ (Fintype.card A)! * N^Fintype.card A * (Fintype.card M)! := by
  classical
  let C := Cent (turn N A σ)
  let T := Perm A × (A → ZMod N) × Cent σ
  have ok (τ : Perm M) : τ ∈ Cent σ ↔ Commute σ τ := by
    rw [Subgroup.mem_centralizer_singleton_iff,eq_comm]
    rfl
  have ok' (τ : Perm (Space N A M)) : τ ∈ C ↔ Commute (turn N A σ) τ := by
    rw [Subgroup.mem_centralizer_singleton_iff,eq_comm]
    rfl
  let m : T → C := fun z => ⟨encode z.1 z.2.1 z.2.2.val,
    (ok' _).mpr ((encode_comm ..).mpr ((ok _).mp z.2.2.2))⟩
  have hb : Function.Bijective m := by
    constructor
    · rintro ⟨π,d,τ⟩ ⟨π',d',τ'⟩ e
      obtain ⟨a,b,c⟩ := encode_inj (congrArg Subtype.val e)
      exact Prod.ext a (Prod.ext b (Subtype.ext c))
    · rintro ⟨g,hg⟩
      have hc := (ok' _).mp hg
      obtain ⟨π,d,τ,rfl⟩ := turn_decompose hk hs g hc
      exact ⟨(π,d,⟨τ,(ok _).mpr ((encode_comm ..).mp hc)⟩),rfl⟩
  have hd := Subgroup.card_subgroup_dvd_card (Cent σ)
  rw [Nat.card_perm,Nat.card_eq_fintype_card (α:=M)] at hd
  rw [← Nat.card_congr (Equiv.ofBijective m hb)]
  unfold T
  rw [Nat.card_prod,Nat.card_prod,
    Nat.card_perm,Nat.card_fun,Nat.card_zmod,Nat.card_eq_fintype_card,← mul_assoc]
  exact Nat.mul_dvd_mul_left _ hd

lemma size_of_class [Finite G] (ff : G →* Perm V) (hi : Function.Injective ff) (g : G)
    (hk : (k:ZMod N) ≠ 0) (hs : σ^k=1) (e : Space N A M ≃ V)
    (he : ∀ z, ff g (e z) = e (turn N A σ z)) :
    Nat.card G ∣ copies g * ((Fintype.card A)! * N^Fintype.card A * (Fintype.card M)!) := by
  let ψ : G →* Perm (Space N A M) := e.symm.permCongrHom.toMonoidHom.comp ff
  have hh : ψ g = turn N A σ := by
    ext x
    change e.symm (ff g (e x)) = _
    rw [he,e.symm_apply_apply]
  have hd := group_dvd ψ (e.symm.permCongr.injective.comp hi) g
  rw [hh] at hd
  exact hd.trans (Nat.mul_dvd_mul_left _ (turn_cent hk hs))

end Summit
