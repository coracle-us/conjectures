import Voltage.Circuits
/-! Quotient out all vertex gradients. Each removed bundle cycle costs one dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Voltage
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (routes)
variable {p : ℕ} [Fact p.Prime]

open Module
open Rotation (Live Stay)
variable {B V : Type}

def grad (p : ℕ) [Fact p.Prime] (g : B → V × V) :
    (V → ZMod p) →ₗ[ZMod p] (B → ZMod p) :=
  LinearMap.funLeft (ZMod p) (ZMod p) (fun i => (g i).1) -
  LinearMap.funLeft (ZMod p) (ZMod p) (fun i => (g i).2)

lemma grad_eval (g : B → V × V) (x : V → ZMod p) (i : B) :
    grad p g x i = x (g i).1 - x (g i).2 := rfl

abbrev Residual (p : ℕ) [Fact p.Prime] (g : B → V × V) :=
  (B → ZMod p) ⧸ (grad p g).range

def cap (p : ℕ) [Fact p.Prime] (g : B → V × V) := finrank (ZMod p) (Residual p g)

def robust (p : ℕ) [Fact p.Prime] (g : B → V × V) :=
  (∀ i, (g i).1 ≠ (g i).2) ∧
  (∀ (i j : B) (x : V → ZMod p),
    (∀ k, k ≠ i → k ≠ j → grad p g x k = 0) → grad p g x i = 0)

variable [Fintype B]

lemma cap_rank (p : ℕ) [Fact p.Prime] (g : B → V × V) :
    cap p g + finrank (ZMod p) (grad p g).range = Fintype.card B := by
  simpa only [cap,finrank_pi] using (grad p g).range.finrank_quotient_add_finrank

lemma cap_le {E : Type} [AddCommGroup E] [Module (ZMod p) E]
    (g : B → V × V) (F : (B → ZMod p) →ₗ[ZMod p] E)
    (onto : Function.Surjective F) (kill : (grad p g).range ≤ F.ker) :
    finrank (ZMod p) E ≤ cap p g := by
  have h := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_pi] at h
  have := Submodule.finrank_mono kill
  have := cap_rank p g
  omega

lemma cap_lt {E : Type} [AddCommGroup E] [Module (ZMod p) E]
    (g : B → V × V) (F : (B → ZMod p) →ₗ[ZMod p] E)
    (onto : Function.Surjective F) (kill : (grad p g).range < F.ker) :
    finrank (ZMod p) E < cap p g := by
  have h := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_pi] at h
  have := Submodule.finrank_lt_finrank_of_lt kill
  have := cap_rank p g
  omega

variable [DecidableEq B]

lemma sum_flow (g : B → V × V) (π : Perm B) (h : routes g π)
    (x : V → ZMod p) (C : Rings π) :
    ∑ i ∈ C.val, grad p g x i = 0 := by
  unfold routes at h
  simp only [grad_eval,h,sum_sub_distrib]
  exact sub_eq_zero.mpr (sum_next π C (fun i => x (g i).1)).symm

def bank (g : B → V × V) (d : B → ZMod p) (π : Perm (Live d)) :
    (B → ZMod p) →ₗ[ZMod p] (Rings π → ZMod p) × Residual p (fun i : Stay d => g i) :=
  ((wire π (fun _ => (1:ZMod p))).comp
    (LinearMap.funLeft _ _ (fun x : Live d => x.val))).prod
  ((grad p (fun i : Stay d => g i)).range.mkQ.comp
    (LinearMap.funLeft _ _ (fun x : Stay d => x.val)))

lemma bank_first (g : B → V × V) (d : B → ZMod p) (π : Perm (Live d))
    (x : B → ZMod p) (C : Rings π) :
    (bank g d π x).1 C = ∑ i ∈ C.val, x i.val := by
  change wire π (fun _ => (1:ZMod p)) (fun i => x i.val) C = _
  simp only [wire_eval,one_mul]

lemma bank_onto (g : B → V × V) (d : B → ZMod p) (π : Perm (Live d)) :
    Function.Surjective (bank g d π) := by
  rintro ⟨u,v⟩
  obtain ⟨a,rfl⟩ := wire_onto π (fun _ => (1:ZMod p)) (fun _ => one_ne_zero) u
  obtain ⟨b,rfl⟩ := (grad p (fun i : Stay d => g i)).range.mkQ_surjective v
  obtain ⟨x,he⟩ := (Equiv.piEquivPiSubtypeProd (fun i => d i ≠ 0)
    (fun _ => ZMod p)).surjective (a,b)
  have ha : (fun i : Live d => x i.val) = a := congrArg Prod.fst he
  have hb : (fun i : Stay d => x i.val) = b := congrArg Prod.snd he
  refine ⟨x,?_⟩
  rw [← ha,← hb]; rfl

lemma bank_kills (g : B → V × V) (d : B → ZMod p) (π : Perm (Live d))
    (h : routes (fun i : Live d => g i) π) : (grad p g).range ≤ (bank g d π).ker := by
  rintro _ ⟨x,rfl⟩
  rw [LinearMap.mem_ker]
  apply Prod.ext
  · funext C
    rw [bank_first]
    exact sum_flow (fun i : Live d => g i) π h x C
  · let G := grad p (fun i : Stay d => g i)
    change G.range.mkQ (G x) = 0
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact LinearMap.mem_range_self _ _

lemma bank_strict (g : B → V × V) (d : B → ZMod p) (π : Perm (Live d))
    (h : routes (fun i : Live d => g i) π) (hd : d ≠ 0) (hg : robust p g) :
    (grad p g).range < (bank g d π).ker := by
  obtain ⟨i,hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! hn; exact hd (funext hn)
  let a : Live d := ⟨i,hi⟩
  let b := π a
  have hn : a.val ≠ b.val := by
    intro eq
    exact hg.1 a (by rw [h a]; exact congrArg (fun x => (g x).1) eq)
  let x (t : Live d) : ZMod p := if t = a then 1 else 0
  let y (t : B) : ZMod p := if h : d t ≠ 0 then x ⟨t,h⟩ - x (π.symm ⟨t,h⟩) else 0
  have live (t : Live d) : y t.val = x t - x (π.symm t) := by
    simp only [y,dite_eq_left t.property]
  have zero (t : B) (ha : t ≠ a.val) (hb : t ≠ b.val) : y t = 0 := by
    unfold y; split_ifs with hh
    · have ht : (⟨t,hh⟩:Live d) ≠ a := fun eq => ha (congrArg Subtype.val eq)
      have hs : π.symm (⟨t,hh⟩:Live d) ≠ a :=
        fun eq => hb (congrArg Subtype.val (π.symm_apply_eq.mp eq))
      simp [x,ht,hs]
    · rfl
  have hy : y ∈ (bank g d π).ker := by
    rw [LinearMap.mem_ker]; apply Prod.ext
    · funext C
      rw [bank_first,← sum_next π C (fun i => y i.val)]
      simp only [live,Equiv.symm_apply_apply,sum_sub_distrib,sum_next,sub_self,Prod.fst_zero,Pi.zero_apply]
    · let G := grad p (fun i : Stay d => g i)
      change G.range.mkQ (fun t : Stay d => y t.val) = 0
      have e : (fun t : Stay d => y t.val) = 0 := by
        funext t; exact dite_eq_right t.property
      rw [e,map_zero]
  refine lt_of_le_not_ge (bank_kills g d π h) fun hle => ?_
  obtain ⟨z,hz⟩ := hle hy
  have hza := hg.2 a.val b.val z (by rw [hz]; exact zero)
  have hne : π.symm a ≠ a := fun eq => hn (congrArg Subtype.val (π.symm_apply_eq.mp eq))
  rw [hz,live] at hza
  simp [x,hne] at hza

lemma bank_degree (g : B → V × V) (d : B → ZMod p) (π : Perm (Live d))
    (h : routes (fun i : Live d => g i) π) :
    numCycles π + cap p (fun i : Stay d => g i) ≤ cap p g := by
  have H := cap_le _ _ (bank_onto g d π) (bank_kills g d π h)
  rw [finrank_prod,finrank_pi,card_rings] at H
  exact H

lemma bank_degree_lt (g : B → V × V) (d : B → ZMod p) (π : Perm (Live d))
    (h : routes (fun i : Live d => g i) π) (hd : d ≠ 0) (hg : robust p g) :
    numCycles π + cap p (fun i : Stay d => g i) < cap p g := by
  have H := cap_lt _ _ (bank_onto g d π) (bank_strict g d π h hd hg)
  rw [finrank_prod,finrank_pi,card_rings] at H
  exact H

end Voltage
