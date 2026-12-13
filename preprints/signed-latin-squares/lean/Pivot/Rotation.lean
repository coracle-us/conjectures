import Pivot.Relabel
import Trail.Free
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Pivot
open Finset Equiv Trail
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}


omit [Fintype V] [DecidableEq V] in
lemma box_ext {t u : Box V}
    (h : ∀ k x, t.1 k x = u.1 k x)
    (e : ∀ x y, (x,y) ∈ t.2 ↔ (x,y) ∈ u.2) : t=u :=
  Prod.ext (funext fun k => Equiv.ext (h k)) (Finset.ext fun ⟨i,j⟩ => e i j)

abbrev H (p : ℕ) := Trans p × Trans p

def spin (g : H p) [Fact p.Prime] (t : Box (Nodes p)) : Box (Nodes p) :=
  shift (rot g.1) (rot g.2) t

variable [Fact p.Prime] {g : H p} {t : Box (Nodes p)}

lemma spin_zero (t : Box (Nodes p)) : spin 0 t = t := by
  apply box_ext
  · intro k x
    simpa only [spin,Prod.fst_zero,Prod.snd_zero,rot_zero] using shift_P (rot 0) (rot 0) t x k
  · intro x y
    simpa only [spin,Prod.fst_zero,Prod.snd_zero,rot_zero] using shift_D (rot 0) (rot 0) t x y

lemma spin_add (g h : H p) (t : Box (Nodes p)) :
    spin (g+h) t = spin g (spin h t) := by
  apply box_ext
  · intro k i
    obtain ⟨x,rfl⟩ := (rot (g.1+h.1)).surjective i
    change (shift (rot (g.1+h.1)) (rot (g.2+h.2)) t).1 k _ = _
    rw [shift_P,rot_add,rot_add]
    simp only [spin,shift_P]
  · intro i j
    obtain ⟨x,rfl⟩ := (rot (g.1+h.1)).surjective i
    obtain ⟨y,rfl⟩ := (rot (g.2+h.2)).surjective j
    change (_ , _) ∈ (shift (rot (g.1+h.1)) (rot (g.2+h.2)) t).2 ↔ _
    rw [shift_D,rot_add,rot_add]
    simp only [spin,shift_D]

lemma fixedP (h : spin g t = t) (k : K) (x : Nodes p) :
    t.1 k (rot g.1 x) = rot g.2 (t.1 k x) := by
  have e := shift_P (rot g.1) (rot g.2) t x k
  unfold spin at h
  rw [h] at e
  exact e

lemma fixedD (h : spin g t = t) (x y : Nodes p) :
    (rot g.1 x,rot g.2 y) ∈ t.2 ↔ (x,y) ∈ t.2 := by
  have e := shift_D (rot g.1) (rot g.2) t x y
  unfold spin at h
  rwa [h] at e

lemma right_ne_zero (h : spin g t = t) (gn : g ≠ 0) : g.2 ≠ 0 := by
  intro e
  apply gn
  refine Prod.ext ?_ e
  funext b
  have eq := fixedP h 0 (pt b 0)
  rw [e,rot_zero] at eq
  have ea := (t.1 0).injective eq
  simpa using ((pt_inj ..).mp ea).2

lemma avoids (h : spin g t = t) (ho : openBox p none t)
    (b : Bool) (hb : g.2 b ≠ 0) (i : Nodes p) (hi : rot g.1 i = i) :
    line t.2 i ⊆ (blk p b)ᶜ := by
  intro j e
  rw [mem_compl]
  intro hj
  obtain ⟨x,_,rfl⟩ := mem_image.mp hj
  have hsub : blk p b ⊆ line t.2 i := by
    intro k hk
    obtain ⟨y,_,rfl⟩ := mem_image.mp hk
    refine propagate hb (fun z => pt b z ∈ line t.2 i) ?_ e y
    intro z hz
    rw [mem_line] at hz ⊢
    simpa only [hi,rot_pt] using (fixedD h i (pt b z)).mpr hz
  have hc := card_le_card hsub
  change #(blk p b) ≤ row t.2 i at hc
  rw [card_blk,(ho.1 i).1] at hc
  have hp := (Fact.out : Nat.Prime p).two_le
  omega

lemma fixed_notin (b : Bool) (hb : g.2 b ≠ 0) {j : Nodes p} (h : rot g.2 j = j) :
    j ∉ blk p b := by
  intro hj
  obtain ⟨x,_,rfl⟩ := mem_image.mp hj
  rw [rot_pt,pt_inj] at h
  exact hb (add_eq_left.mp h.2)

end Pivot
