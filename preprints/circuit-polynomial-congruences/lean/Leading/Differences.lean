import Leading.Assembly
import Connected.Reading
/-! Boolean multiplicative derivatives preserve the filtration. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Leading
open Finset
open Ring (inverse)
open Connected
variable {A R : Type} [DecidableEq A] [CommRing R]
variable {p : R} {B L : Finset A} {d : ℕ} {f g : Finset A → R}

lemma ignore (hf : Good p L d f) (a : A) : Good p L d (fun X => f (X.erase a)) := by
  induction hf with
  | basis U c hc =>
    by_cases h : a ∈ U
    · apply Good.zero.congr
      intro X
      have hh : ¬ U ⊆ X.erase a := fun e => notMem_erase _ _ (e h)
      simp [mark,hh]
    · apply (Good.basis _ _ hc).congr
      intro X
      have he : U ⊆ X.erase a ↔ U ⊆ X :=
        ⟨fun e => e.trans (erase_subset ..),fun e i hi => mem_erase.mpr
          ⟨fun hh => h (hh ▸ hi),e hi⟩⟩
      simp only [mark,he]
  | add _ _ hf hg => exact hf.add hg

lemma lower (hf : Good p L d f) : Good p L 0 f := by
  induction hf with
  | basis U c hc => exact Good.basis _ _ ((pow_dvd_pow p (by omega)).trans hc)
  | add _ _ hf hg => exact hf.add hg

lemma times (hf : Good p L d f) (hg : Good p L 0 g) :
    Good p L d (fun X => f X * g X) := by
  induction hf with
  | add _ _ hf hg => simp only [add_mul]; exact hf.add hg
  | basis U c hc =>
    induction hg with
    | add _ _ hf hg => simp only [mul_add]; exact hf.add hg
    | basis V x hx =>
      have h : p^(d + #((U ∪ V) \ L)) ∣ c*x := by
        rw [union_sdiff_distrib]
        have h' := mul_dvd_mul hc hx
        rw [← pow_add,zero_add,add_assoc] at h'
        exact (pow_dvd_pow p (Nat.add_le_add_left (card_union_le ..) _)).trans h'
      apply (Good.basis (U ∪ V) _ h).congr
      intro X
      simp only [mark,union_subset_iff]
      split_ifs <;> simp_all

lemma force (hf : Good p L d f) (a : A) : Good p L d (fun X => f (insert a X)) := by
  induction hf with
  | basis U c hc =>
    have hh : U.erase a \ L ⊆ U \ L := sdiff_subset_sdiff_left L (erase_subset ..)
    apply (Good.basis (U.erase a) c ((pow_dvd_pow p
      (Nat.add_le_add_left (card_le_card hh) _)).trans hc)).congr
    intro X
    simp only [mark,subset_insert_iff]
  | add _ _ hf hg => exact hf.add hg

lemma changeBy (hf : Good p L d f) (a : A) :
    Good p L (if a ∈ L then d else d+1) (fun X => f (insert a X) - f (X.erase a)) := by
  by_cases ha : a ∈ L
  · rw [ite_eq_left ha]
    simpa only [mul_neg_one,sub_eq_add_neg] using
      (force hf a).add (times (ignore hf a) (Good.const (-1)))
  · obtain ⟨g,hg,eq⟩ := hf.step ha
    rw [ite_eq_right ha]
    apply (ignore hg a).congr
    intro X
    rw [eq (X.erase a) (notMem_erase _ _),insert_erase_eq_insert]

def coord (a : A) (f : Finset A → R) (X : Finset A) :=
  f (insert a X) * inverse (f (X.erase a))

variable [Fintype A]

lemma update (hf : Good p L d (fun X => f X - 1)) (hu : ∀ X, IsUnit (f X)) (a : A) :
    Good p L (if a ∈ L then d else d+1) (fun X => coord a f X - 1) := by
  have h₀ : Good p L 0 f := ((lower hf).add (Good.const 1)).congr fun X => sub_add_cancel ..
  apply (times (changeBy hf a) (ignore (h₀.inv hu) a)).congr
  intro X
  rw [sub_sub_sub_cancel_right,sub_mul,Ring.mul_inverse_cancel _ (hu _)]
  rfl

def mixed : List A → (Finset A → R) → Finset A → R
  | [], f => f
  | a :: l, f => coord a (mixed l f)

omit [Fintype A] in
lemma mixed_unit (hu : ∀ X, IsUnit (f X)) (l : List A) (X : Finset A) :
    IsUnit (mixed l f X) := by
  induction l generalizing X with
  | nil => exact hu X
  | cons a l ih => exact (ih _).mul (ih _).ringInverse

lemma mixed_bound (hf : Good p L 0 f) (hu : ∀ X, IsUnit (f X)) {l : List A} (hl : l.Nodup) :
    Good p L #(l.toFinset \ L) (fun X => mixed l f X - 1) := by
  induction l with
  | nil => simpa only [mixed,List.toFinset_nil,empty_sdiff,card_empty] using hf.sub (Good.const 1)
  | cons a l ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hl
    have eq : #((a :: l).toFinset \ L) =
        if a ∈ L then #(l.toFinset \ L) else #(l.toFinset \ L) + 1 := by
      rw [List.toFinset_cons]
      by_cases h : a ∈ L
      · rw [ite_eq_left h]
        congr 1
        ext i
        by_cases e : i = a <;> simp [e,h]
      · rw [ite_eq_right h]
        have ee : insert a l.toFinset \ L = insert a (l.toFinset \ L) := by
          ext i
          by_cases e : i = a <;> simp [e,h]
        rw [ee,card_insert_of_notMem (by simp [ha])]
    rw [eq]
    exact update (ih hn) (mixed_unit hu l) a

omit [Fintype A] in
lemma mixed_mul (hu : ∀ X, IsUnit (f X)) (l : List A) (X : Finset A) (g : Finset A → R) :
    mixed l (fun Y => f Y * g Y) X = mixed l f X * mixed l g X := by
  induction l generalizing X with
  | nil => rfl
  | cons a l ih =>
    simp only [mixed,coord,ih,Ring.inverse_mul (.inl (mixed_unit hu l _))]
    ring

end Leading
