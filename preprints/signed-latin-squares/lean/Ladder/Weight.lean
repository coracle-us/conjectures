import Ladder.Top
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset Equiv Matrix Flags Socle
variable {r m n t i j k p d h q b a z e : ℕ}
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {A B : Grid m} {w : R} {Y : Matrix (Fin m) (Fin m) R}
open MvPolynomial
variable {F : R →ₗ[K] K}

lemma sum_lower {f : Fin n → ℕ} (hf : Function.Injective f) :
    (∑ i : Fin n, (i.val:ℤ)) ≤ ∑ i, (f i : ℤ) := by
  let g : Fin n → ℤ := fun i => (f i:ℤ)
  have hi : Function.Injective g := fun i j he => hf (Int.ofNat_injective he)
  have hh : ∀ z ∈ univ.image g, 0 ≤ z := by
    rintro _ hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact Int.natCast_nonneg _
  have hl := sum_range_le_sum hh
  rw [sum_image hi.injOn,card_image_of_injective _ hi,card_univ,Fintype.card_fin,
    ←Fin.sum_univ_eq_sum_range] at hl
  simpa only [zero_add] using hl

lemma square_strict {f : Fin (k+1) → ℕ} (hf : Function.Injective f)
    (hne : ∃ i, i.val + f i ≠ k) :
    (∑ _i : Fin (k+1), (k:ℤ)^2) < ∑ i, ((i.val:ℤ)+f i)^2 := by
  have hl : (∑ _i : Fin (k+1), (k:ℤ)) ≤ ∑ i, ((i.val:ℤ)+f i) := by
    have hc : (∑ i : Fin (k+1), (k:ℤ)) =
        ∑ i : Fin (k+1), ((i.val:ℤ)+(Fin.revPerm i).val) := by
      apply sum_congr rfl
      intro i _
      rw [Fin.revPerm_apply,Fin.val_rev]
      omega
    rw [hc,sum_add_distrib,sum_add_distrib,Equiv.sum_comp Fin.revPerm
      (fun i : Fin (k+1) => (i.val:ℤ))]
    exact add_le_add_right (sum_lower hf) _
  have hm := mul_le_mul_of_nonneg_left hl (show (0:ℤ) ≤ 2*k by positivity)
  have he : (∑ i : Fin (k+1), (k:ℤ)^2) + (2*(k:ℤ)) * (∑ i, ((i.val:ℤ)+f i)) <
      (∑ i, ((i.val:ℤ)+f i)^2) + (2*(k:ℤ)) * (∑ _i : Fin (k+1), (k:ℤ)) := by
    rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_lt_sum
    · intro i _
      nlinarith [sq_nonneg ((i.val:ℤ)+f i-k)]
    obtain ⟨i,hi⟩ := hne
    refine ⟨i,mem_univ _,?_⟩
    nlinarith [sq_pos_of_ne_zero (show (i.val:ℤ)+f i-k ≠ 0 by omega)]
  omega

abbrev Pick (k : Fin m) := Fin (k.val+1) → Option (Fin m)
def deflect (k : Fin m) : Pick k := fun i => some (Fin.castLE k.isLt (Fin.revPerm i))
def address (i : Fin m) (u : Option (Fin m)) : Ex m :=
  match u with
  | none => 0
  | some l => Finsupp.single (i,l) 1
def mark (k : Fin m) (g : Pick k) : Ex m :=
  ∑ i, address (Fin.castLE k.isLt i) (g i)
def label (i : Fin m) (u : Option (Fin m)) : ℕ :=
  match u with
  | none => m+i.val
  | some l => l.val

lemma reverse_value (k : Fin m) (i : Fin (k.val+1)) :
    wt (address (Fin.castLE k.isLt i) (deflect k i)) = (3*(m:ℤ))^2 - (k.val:ℤ)^2 := by
  simp [wt,deflect,address,Finsupp.sum_single_index]
  congr 1
  omega

lemma addr_le (i : Fin m) (x : Option (Fin m)) :
    wt (address i x) ≤ (3*(m:ℤ))^2 - ((i.val:ℤ) + label i x)^2 := by
  cases x with
  | some l => simp [address,wt,label,Finsupp.sum_single_index]
  | none =>
    simp only [address,wt,Finsupp.sum_zero_index,label,Nat.cast_add]
    have hi : (i.val:ℤ) < m := by omega
    nlinarith [mul_nonneg (show (0:ℤ) ≤ 3*m - (i.val+((m:ℤ)+i.val)) by omega)
      (show (0:ℤ) ≤ 3*m + (i.val+((m:ℤ)+i.val)) by omega)]

lemma mark_strict (k : Fin m) (g : Pick k)
    (hinj : Function.Injective (fun i => label (Fin.castLE k.isLt i) (g i)))
    (hne : g ≠ deflect k) : wt (mark k g) < wt (mark k (deflect k)) := by
  let f (i : Fin (k.val+1)) := label (Fin.castLE k.isLt i) (g i)
  have he : ∃ i, i.val+f i ≠ k.val := by
    by_contra! hh
    apply hne
    funext i
    have hg := hh i
    unfold f at hg
    unfold deflect
    cases h : g i with
    | none => simp only [h,label,Fin.val_castLE] at hg; omega
    | some l =>
      simp only [h,label] at hg
      congr 1
      ext
      rw [Fin.val_castLE,Fin.revPerm_apply,Fin.val_rev]
      omega
  simp only [mark,wt_sum,reverse_value]
  refine lt_of_le_of_lt (sum_le_sum (fun i _ => addr_le _ _)) ?_
  rw [sum_sub_distrib,sum_sub_distrib]
  exact sub_lt_sub_left (square_strict (f:=f) hinj he) _
end Ladder
