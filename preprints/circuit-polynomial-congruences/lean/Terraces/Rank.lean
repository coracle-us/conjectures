import Terraces.Ideals
/-! A simple digraph of incidence rank t has at most t(t+1) arcs. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Terraces
open Finset Equiv Polynomial AlonTarsiOrders Voltage
open Rotation (routes jet)

open Rotation (Arc)
open Module
variable {p : ℕ} [Fact p.Prime] {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]

omit [Fintype A] in
lemma test_eq (hp : 3 ≤ p) (u v : Arc A)
    (h : ∀ i : A, (Pi.single i 1 : A → ZMod p) u.val.1 - (Pi.single i 1 : A → ZMod p) u.val.2 =
      (Pi.single i 1 : A → ZMod p) v.val.1 - (Pi.single i 1 : A → ZMod p) v.val.2) : u = v := by
  have hn : (1:ZMod p) ≠ -1 := by
    intro he
    have ht : ((2:ℕ):ZMod p) = 0 := by
      simpa only [Nat.cast_ofNat,one_add_one_eq_two] using (eq_neg_iff_add_eq_zero.mp he)
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp ((ZMod.natCast_eq_zero_iff ..).mp ht)
  have e₁ := h u.val.1
  have e₂ := h u.val.2
  simp only [Pi.single_apply,ite_true,ite_eq_right u.property,ite_eq_right u.property.symm,
    sub_zero,zero_sub] at e₁ e₂
  apply Subtype.ext
  apply Prod.ext
  · by_contra hh
    rw [ite_eq_right (Ne.symm hh),zero_sub] at e₁
    split at e₁
    · exact hn e₁
    · simp at e₁
  · by_contra hh
    rw [ite_eq_right (Ne.symm hh),sub_zero] at e₂
    split at e₂
    · exact hn e₂.symm
    · simp at e₂

lemma rank_bound (hp : 3 ≤ p) (j : B → Arc A) (inj : Function.Injective j) :
    let t := finrank (ZMod p) (grad p (fun i => (j i).val)).range
    Fintype.card B ≤ t*(t+1) := by
  classical
  let D := grad p (fun i => (j i).val)
  let v : A → D.range := fun a => D.rangeRestrict (Pi.single a 1)
  obtain ⟨κ,a,ha,hs,hl⟩ := exists_linearIndependent' (ZMod p) v
  let := Fintype.ofInjective a ha
  let e := Function.partialInv a
  have key (x y : A) (h : e x = e y) (k : κ) :
      (Pi.single (a k) 1 : A → ZMod p) x = (Pi.single (a k) 1 : A → ZMod p) y := by
    have h' : x = a k ↔ y = a k := by
      have he : Function.IsPartialInv a e := ha.isPartialInv
      rw [eq_comm,← he k x,h,he k y,eq_comm]
    simp only [Pi.single_apply,h']
  have extend (f : D.range →ₗ[ZMod p] ZMod p) (hf : ∀ k, f (v (a k)) = 0)
      (x : A) : f (v x) = 0 := by
    have sp : Submodule.span (ZMod p) (Set.range (v ∘ a)) ≤ f.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact LinearMap.mem_ker.mpr (hf k)
    rw [hs] at sp
    exact LinearMap.mem_ker.mp (sp (Submodule.subset_span (Set.mem_range_self x)))
  let row (i : B) : D.range →ₗ[ZMod p] ZMod p :=
    (LinearMap.proj i).comp D.range.subtype
  have val (i : B) (x : A) : row i (v x) =
      (Pi.single x 1 : A → ZMod p) (j i).val.1 - (Pi.single x 1 : A → ZMod p) (j i).val.2 := rfl
  have ne (i : B) : e (j i).val.1 ≠ e (j i).val.2 := by
    intro h
    have hw := extend (row i) (fun k => by rw [val,key _ _ h,sub_self]) (j i).val.1
    simp [val,(j i).property.symm] at hw
  let c : B → Arc (Option κ) := fun i => ⟨(e (j i).val.1,e (j i).val.2), ne i⟩
  have hc : Function.Injective c := by
    intro i k hik
    have h₁ : e (j i).val.1 = e (j k).val.1 := congrArg Prod.fst (congrArg Subtype.val hik)
    have h₂ : e (j i).val.2 = e (j k).val.2 := congrArg Prod.snd (congrArg Subtype.val hik)
    have hh := extend (row i - row k) (fun b => by
      rw [LinearMap.sub_apply,val,val,key _ _ h₁,key _ _ h₂,sub_self])
    apply inj
    apply test_eq hp
    intro x
    exact sub_eq_zero.mp (hh x)
  have H := Fintype.card_le_of_injective c hc
  rw [Rotation.arc_card,Fintype.card_option,Nat.add_sub_cancel,mul_comm] at H
  have ht := hl.fintype_card_le_finrank
  exact H.trans (Nat.mul_le_mul ht (Nat.add_le_add_right ht 1))

end Terraces
