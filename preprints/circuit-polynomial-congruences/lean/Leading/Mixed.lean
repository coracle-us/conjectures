import Leading.Differences
import Leading.Graph
/-! Price of multiplicative differences, one edge at a time. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Leading
open Finset
open Ring (inverse)
open Cumulants (mDiff mDiff_unit)
variable {R : Type} [CommRing R] {x a b : R} {F : ℕ → R}
variable {m n i k r u v p : ℕ}

lemma close_prod (ha : x ∣ a - 1) (hb : x ∣ b - 1) : x ∣ a*b-1 := by
  rw [show a*b-1 = a*(b-1)+(a-1) by ring]
  exact dvd_add (dvd_mul_of_dvd_right hb _) ha

lemma close_inv (hb : x ∣ b - 1) (hu : IsUnit b) : x ∣ inverse b - 1 := by
  rw [show inverse b - 1 = -(b-1)*inverse b by
      rw [neg_mul,sub_mul,one_mul,Ring.mul_inverse_cancel _ hu];ring]
  exact dvd_mul_of_dvd_left (dvd_neg.mpr hb) _

def H (F : ℕ → R) : ℕ → ℕ → R
  | 0 => F
  | i+1 => mDiff 1 (H F i)

lemma H_unit (hu : ∀ n, IsUnit (F n)) (k n : ℕ) : IsUnit (H F k n) := by
  induction k generalizing n with
  | zero => exact hu _
  | succ k ih => exact mDiff_unit ih _ _

lemma H_close (hu : ∀ n, IsUnit (F n)) (hc : ∀ n, x ∣ F n - 1) (k n : ℕ) :
    x ∣ H F k n - 1 := by
  induction k generalizing n with
  | zero => exact hc _
  | succ k ih => exact close_prod (ih _) (close_inv (ih _) (H_unit hu _ _))

variable {A : Type} [DecidableEq A]
lemma read_mixed {f : Finset A → R} (he : ∀ S, f S = F #S)
    {l : List A} (hl : l.Nodup) {X : Finset A} (heX : ∀ a ∈ l, a ∉ X) :
    mixed l f X = H F l.length #X := by
  induction l generalizing X with
  | nil => exact he _
  | cons a l ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hl
    have hx := heX a (by simp)
    have ht := fun i hi => heX i (List.mem_cons_of_mem a hi)
    have hi : ∀ i ∈ l, i ∉ insert a X := by
      intro i h
      simp [ht i h,show i ≠ a from fun e => ha (e ▸ h)]
    rw [mixed,coord,erase_eq_of_notMem hx,ih hn hi,ih hn ht,
      card_insert_of_notMem hx,List.length_cons,H,mDiff]

lemma mixed_one (l : List A) (X : Finset A) : mixed l (fun _ => (1:R)) X = 1 := by
  induction l generalizing X with
  | nil => rfl
  | cons a l ih => rw [mixed,coord,ih,ih,Ring.inverse_one,mul_one]

open Connected
variable [Fintype A] {U G : Pile A} {W w : Pile A → R}

lemma Assembly.coarse (h : Assembly x U W w) (he : W ∅ = 1) (hh : pairs U)
    (hg : G ⊆ U) {l : List A} (hl : l.Nodup) (X : Finset A) :
    x^(l.length-2) ∣ mixed l (onSet W G) X - 1 := by
  induction G using Finset.induction_on with
  | empty =>
    have h₀ : onSet W ∅ = fun _ => 1 := by funext Y;simp [onSet,present,he]
    rw [h₀,mixed_one,sub_self]
    exact dvd_zero _
  | @insert t G ht ih =>
    have hu := hg (mem_insert_self ..)
    have hs := (subset_insert t G).trans hg
    have heq : onSet W (insert t G) = fun X => onSet W G X * gain W G t 1 X := by
      funext Y
      simp only [gain,ite_self,one_mul]
      rw [mul_comm (onSet W (insert t G) Y),Ring.mul_inverse_cancel_left _ _ (h.units hs Y)]
    rw [heq,mixed_mul (h.units hs)]
    apply close_prod (ih hs)
    have hv : ∀ Y, IsUnit (gain W G t 1 Y) := by
      intro Y
      simp only [gain,ite_self,one_mul]
      exact (h.units hg Y).mul (h.units hs Y).ringInverse
    have h₁ := h.grow hs (h.prior hs) hu ht 1 (by simp)
    have h₂ := (mixed_bound h₁ hv hl).value X
    have hc := card_le_card_sdiff_add_card (s:=l.toFinset) (t:=t)
    rw [List.toFinset_card_of_nodup hl,hh _ hu] at hc
    exact (pow_dvd_pow x (by omega)).trans h₂

lemma Assembly.coarse_card (h : Assembly x U W w) (he : W ∅ = 1) (hh : pairs U)
    (hs : ∀ S, onSet W U S = F #S)
    (hn : Fintype.card A = m+k) : x^(k-2) ∣ H F k m - 1 := by
  obtain ⟨X,_,hx⟩ := exists_subset_card_eq
    (show m ≤ #(univ : Finset A) by rw [card_univ,hn];omega)
  let S := univ \ X
  have ht : S.toList.length = k := by
    unfold S
    rw [length_toList,card_sdiff_of_subset (subset_univ _),card_univ,hn,hx]
    omega
  have hX : ∀ i ∈ S.toList, i ∉ X := fun i hi => (mem_sdiff.mp (mem_toList.mp hi)).2
  have he' := h.coarse he hh Subset.rfl S.nodup_toList X
  rwa [read_mixed hs S.nodup_toList hX,ht,hx] at he'

structure Profile (x : R) (F : ℕ → R) : Prop where
  unit : ∀ n, IsUnit (F n)
  close : ∀ n, x ∣ F n - 1
  start : ∀ i, i ≤ 2 → F i = 1
  order : ∀ k m, x^(k-2) ∣ H F k m - 1

lemma Profile.near (h : Profile x F) (k m : ℕ) : x ∣ H F k m - 1 :=
  H_close h.unit h.close _ _

lemma Profile.units (h : Profile x F) (k m : ℕ) : IsUnit (H F k m) :=
  H_unit h.unit _ _

open Polynomial
theorem profile {φ : ℤ[X] →+* R} (hx : IsNilpotent (φ X)) : Profile (φ X) (φ ∘ P) := by
  constructor
  · intro n
    exact unit_of hx (head_one n)
  · intro n
    simpa only [Function.comp_apply,map_sub,map_one] using map_dvd φ (head_one n)
  · intro i hi
    rw [Function.comp_apply,tiny hi,map_one]
  · intro k m
    apply (edge_model (A:=Fin (m+k)) hx).coarse_card _ pair_edges _ (Fintype.card_fin _)
    · rw [Function.comp_apply,norm_empty,map_one]
    · exact edge_eval φ

end Leading
