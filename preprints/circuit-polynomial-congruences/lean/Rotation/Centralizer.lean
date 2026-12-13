import Rotation.Lift
/-!
# Coordinates for permutations commuting with a rotation
-/
set_option autoImplicit false
noncomputable section
namespace Rotation
open Finset Equiv AlonTarsiOrders Polynomial
variable {p : ℕ} [Fact p.Prime] {B R : Type}

abbrev Space (p : ℕ) (B R : Type) := (ZMod p × B) ⊕ R

def move (d : B → ZMod p) : Perm (Space p B R) :=
  Perm.sumCongr (skew 1 d) 1

abbrev spin (p : ℕ) (B R : Type) := move (R:=R) (fun _ : B => (1:ZMod p))

@[simp] lemma move_inl (d : B → ZMod p) (x : ZMod p) (i : B) :
    move (R:=R) d (.inl (x,i)) = .inl (x+d i,i) := rfl
omit [Fact p.Prime] in
@[simp] lemma move_inr (d : B → ZMod p) (r : R) :
    move d (.inr r) = .inr r := rfl

lemma move_zero : move (R:=R) (0 : B → ZMod p) = 1 := by
  ext x
  rcases x with ⟨u,i⟩|r <;> simp

lemma move_add (d e : B → ZMod p) : move (R:=R) (d+e) = move d * move e := by
  ext x
  rcases x with ⟨u,i⟩|r <;> simp [add_comm,add_left_comm]

lemma spin_pow (k : ℕ) (i : B) :
    (spin p B R ^ k) (.inl (0,i)) = .inl (k,i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply,ih,move_inl,Nat.cast_succ]

def encode (π : Perm B) (d : B → ZMod p) (τ : Perm R) : Perm (Space p B R) :=
  Perm.sumCongr (skew π d) τ

@[simp] lemma encode_inl (π : Perm B) (d : B → ZMod p) (τ : Perm R) (b : ZMod p) (i : B) :
    encode π d τ (.inl (b,i)) = .inl (b+d i,π i) := rfl
omit [Fact p.Prime] in
@[simp] lemma encode_inr (π : Perm B) (d : B → ZMod p) (τ : Perm R) (r : R) :
    encode π d τ (.inr r) = .inr (τ r) := rfl

lemma encode_comm (π : Perm B) (d : B → ZMod p) (τ : Perm R) :
    Commute (spin p B R) (encode π d τ) := by
  show _ * _ = _ * _
  ext x
  rcases x with ⟨u,i⟩|r <;> simp [spin,add_right_comm]

lemma encode_inj {π π' : Perm B} {d d' : B → ZMod p} {τ τ' : Perm R}
    (e : encode π d τ = encode π' d' τ') : π=π' ∧ d=d' ∧ τ=τ' := by
  have h (i : B) := DFunLike.congr_fun e (.inl (0,i))
  have g (r : R) := DFunLike.congr_fun e (.inr r)
  simp only [encode_inl,encode_inr,zero_add,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at h g
  exact ⟨Equiv.ext (fun i => (h i).2),funext (fun i => (h i).1),Equiv.ext g⟩

variable [Fintype B] [Fintype R]

lemma spin_decompose (T : Perm (Space p B R)) (hT : Commute (spin p B R) T) :
    ∃ (π : Perm B) (d : B → ZMod p) (τ : Perm R), T = encode π d τ := by
  have h (x : Space p B R) : spin p B R (T x) = T (spin p B R x) :=
    DFunLike.congr_fun hT.eq x
  have h1 (i : B) : ∃ y : ZMod p × B, T (.inl (0,i)) = .inl y := by
    cases hx : T (.inl (0,i)) with
    | inl y => exact ⟨_,rfl⟩
    | inr y =>
      have hc := h (.inl (0,i))
      rw [hx,move_inr,← hx] at hc
      simpa [spin] using T.injective hc
  have h2 (r : R) : ∃ y : R, T (.inr r) = .inr y := by
    cases hx : T (.inr r) with
    | inr y => exact ⟨_,rfl⟩
    | inl y =>
      obtain ⟨u,i⟩ := y
      have hc := h (.inr r)
      rw [move_inr,hx] at hc
      simp [spin] at hc
  choose f hf using h1
  choose g hg using h2
  have gen (u : ZMod p) (i : B) :
      T (.inl (u,i)) = .inl (u+(f i).1,(f i).2) := by
    have ht := DFunLike.congr_fun (hT.pow_left u.val).eq (.inl (0,i))
    simp only [Perm.mul_apply,spin_pow,ZMod.natCast_zmod_val,hf] at ht
    rw [← ht]
    have pk (k : ℕ) (b : ZMod p) (j : B) :
        (spin p B R ^ k) (.inl (b,j)) = .inl (k+b,j) := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Perm.mul_apply,ih,move_inl,Nat.cast_succ,add_right_comm]
    rw [pk,ZMod.natCast_zmod_val]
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
theorem sum_spin {E : Type} [Fintype E] [DecidableEq E] [DecidableEq B] [DecidableEq R] (P : Perm E) (e : Space p B R ≃ E)
    (he : ∀ z, P (e z) = e (spin p B R z)) (w : Perm E → ℤ[X]) :
    (∑ T, if Commute P T then w T else 0) =
    ∑ π : Perm B, ∑ d : B → ZMod p, ∑ τ : Perm R, w (e.permCongr (encode π d τ)) := by
  classical
  have ep : P = e.permCongr (spin p B R) := by
    ext x
    obtain ⟨z,rfl⟩ := e.surjective x
    simp [he]
  have iff (U : Perm (Space p B R)) :
      Commute P (e.permCongr U) ↔ Commute (spin p B R) U := by
    rw [ep,Commute,Commute,SemiconjBy,SemiconjBy,
        ← permCongr_mul,← permCongr_mul,e.permCongr.injective.eq_iff]
  rw [← Equiv.sum_comp e.permCongr,← Finset.sum_filter]
  symm
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  refine Finset.sum_bij (fun z _ => encode z.1.1 z.1.2 z.2) ?_ ?_ ?_ (fun z _ => rfl)
  · intro z _
    exact mem_filter.mpr ⟨mem_univ _,(iff _).mpr (encode_comm ..)⟩
  · rintro ⟨⟨π,d⟩,τ⟩ _ ⟨⟨π',d'⟩,τ'⟩ _ h
    obtain ⟨e1,e2,e3⟩ := encode_inj h
    exact Prod.ext (Prod.ext e1 e2) e3
  · intro U hU
    obtain ⟨π,d,τ,eq⟩ := spin_decompose U ((iff _).mp (mem_filter.mp hU).2)
    exact ⟨((π,d),τ),mem_univ _,eq.symm⟩

end Rotation
