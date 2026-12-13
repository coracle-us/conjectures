import Rotation.Review
/-! Commuting permutations above a maximal cycle and a shorter permutation. -/
set_option autoImplicit false
noncomputable section
namespace Summit
open Equiv AlonTarsiOrders Finset Polynomial
open Rotation (Space encode encode_inr)
variable {p : ℕ} {B R : Type}

def turn (p : ℕ) (B : Type) (σ : Perm R) : Perm (Space p B R) :=
  encode 1 (fun _ => 1) σ

@[simp] lemma turn_left (σ : Perm R) (x : ZMod p) (i : B) :
    turn p B σ (.inl (x,i)) = .inl (x+1,i) := rfl
@[simp] lemma turn_right (σ : Perm R) (r : R) :
    turn p B σ (.inr r) = .inr (σ r) := rfl

lemma left_pow (σ : Perm R) (k : ℕ) (x : ZMod p) (i : B) :
    (turn p B σ ^ k) (.inl (x,i)) = .inl (x+k,i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',Perm.mul_apply,ih,turn_left,Nat.cast_succ,add_assoc]

lemma right_pow (σ : Perm R) (k : ℕ) (r : R) :
    (turn p B σ ^ k) (.inr r) = .inr ((σ^k) r) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',pow_succ' σ,Perm.mul_apply,Perm.mul_apply,ih,turn_right]

@[simp] lemma encode_inl (π : Perm B) (d : B → ZMod p) (τ : Perm R) (b : ZMod p) (i : B) :
    encode π d τ (.inl (b,i)) = .inl (b+d i,π i) := rfl


lemma encode_comm {σ : Perm R} (π : Perm B) (d : B → ZMod p) (τ : Perm R) :
    Commute (turn p B σ) (encode π d τ) ↔ Commute σ τ := by
  rw [Commute,SemiconjBy,Commute,SemiconjBy]
  constructor
  · intro h
    ext r
    exact Sum.inr.inj (show (Sum.inr ((σ*τ) r) : Space p B R) = .inr ((τ*σ) r) from
      DFunLike.congr_fun h (.inr r))
  intro h
  have ht (r) : σ (τ r) = τ (σ r) := DFunLike.congr_fun h r
  ext x
  rcases x with ⟨u,i⟩|r <;> simp [add_right_comm,ht]

lemma encode_inj {π π' : Perm B} {d d' : B → ZMod p} {τ τ' : Perm R}
    (e : encode π d τ = encode π' d' τ') : π=π' ∧ d=d' ∧ τ=τ' := by
  have h (i : B) := DFunLike.congr_fun e (.inl (0,i))
  have g (r : R) := DFunLike.congr_fun e (.inr r)
  simp only [encode_inl,encode_inr,zero_add,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at h g
  exact ⟨Equiv.ext (fun i => (h i).2),funext (fun i => (h i).1),Equiv.ext g⟩

variable [Fintype B] [Fintype R]


variable [NeZero p] {σ : Perm R} {k : ℕ}

lemma turn_decompose (hk : (k:ZMod p) ≠ 0) (hs : σ^k=1)
    (T : Perm (Space p B R)) (hT : Commute (turn p B σ) T) :
    ∃ (π : Perm B) (d : B → ZMod p) (τ : Perm R), T = encode π d τ := by
  have h (x : Space p B R) : (turn p B σ^k) (T x) = T ((turn p B σ^k) x) :=
    DFunLike.congr_fun (hT.pow_left k).eq x
  have h1 (i : B) : ∃ y : ZMod p × B, T (.inl (0,i)) = .inl y := by
    cases hx : T (.inl (0,i)) with
    | inl y => exact ⟨_,rfl⟩
    | inr y =>
      have hc := h (.inl (0,i))
      rw [hx,right_pow,hs,Perm.one_apply,← hx,left_pow,zero_add] at hc
      exact (hk (Prod.mk.inj (Sum.inl.inj (T.injective hc))).1.symm).elim
  have h2 (r : R) : ∃ y : R, T (.inr r) = .inr y := by
    cases hx : T (.inr r) with
    | inr y => exact ⟨_,rfl⟩
    | inl y =>
      obtain ⟨u,i⟩ := y
      have hc := h (.inr r)
      rw [right_pow,hs,Perm.one_apply,hx,left_pow] at hc
      exact (hk (add_eq_left.mp (Prod.mk.inj (Sum.inl.inj hc)).1)).elim
  choose f hf using h1
  choose g hg using h2
  have gen (u : ZMod p) (i : B) :
      T (.inl (u,i)) = .inl (u+(f i).1,(f i).2) := by
    have ht := DFunLike.congr_fun (hT.pow_left u.val).eq (.inl (0,i))
    simp only [Perm.mul_apply,left_pow,zero_add,ZMod.natCast_zmod_val,hf] at ht
    rw [← ht]
    cases f i
    simp [left_pow,add_comm]
  have hinj : Function.Injective (fun i => (f i).2) := by
    intro i j hij
    have e : T (.inl (-(f i).1,i)) = T (.inl (-(f j).1,j)) := by simp [gen,hij]
    exact (Prod.mk.inj (Sum.inl.inj (T.injective e))).2
  have ginj : Function.Injective g := by
    intro i j e
    exact Sum.inr.inj (T.injective (show T (.inr i) = T (.inr j) by rw [hg,hg,e]))
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj),fun i => (f i).1,
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp ginj),Equiv.ext ?_⟩
  rintro (⟨u,i⟩|r)
  · exact gen u i
  · exact hg _


open Classical in
/-- Reindex all commuting permutations in specified coordinates. -/
theorem sum_turn {E : Type} [Fintype E] [DecidableEq E] [DecidableEq B] [DecidableEq R] (hk : (k:ZMod p) ≠ 0) (hs : σ^k=1) (P : Perm E) (e : Space p B R ≃ E)
    (he : ∀ z, P (e z) = e (turn p B σ z)) (w : Perm E → ℤ[X]) :
    (∑ T, if Commute P T then w T else 0) =
    ∑ π : Perm B, ∑ d : B → ZMod p, ∑ τ : Perm R, if Commute σ τ then w (e.permCongr (encode π d τ)) else 0 := by
  classical
  have ep : P = e.permCongr (turn p B σ) := by
    ext x
    obtain ⟨z,rfl⟩ := e.surjective x
    simp [he]
  have iff (U : Perm (Space p B R)) :
      Commute P (e.permCongr U) ↔ Commute (turn p B σ) U := by
    rw [ep,Commute,Commute,SemiconjBy,SemiconjBy,
        ← permCongr_mul,← permCongr_mul,e.permCongr.injective.eq_iff]
  rw [← Equiv.sum_comp e.permCongr,← Finset.sum_filter]
  symm
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun z _ => encode z.1.1 z.1.2 z.2) ?_ ?_ ?_ (fun z _ => rfl)
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,(iff _).mpr ((encode_comm ..).mpr (mem_filter.mp hz).2)⟩
  · rintro ⟨⟨π,d⟩,τ⟩ _ ⟨⟨π',d'⟩,τ'⟩ _ h
    obtain ⟨e1,e2,e3⟩ := encode_inj h
    exact Prod.ext (Prod.ext e1 e2) e3
  · intro U hU
    obtain ⟨π,d,τ,eq⟩ := turn_decompose hk hs U ((iff _).mp (mem_filter.mp hU).2)
    have hm := (iff _).mp (mem_filter.mp hU).2
    rw [eq,encode_comm] at hm
    exact ⟨((π,d),τ),mem_filter.mpr ⟨mem_univ _,hm⟩,eq.symm⟩


end Summit
