import Crossing.Block
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Crossing
open Finset Equiv Trail Pivot Migrate
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}


lemma shift_thru (f : V ≃ W) (z i j : V) (t : Box V) :
  thru p (f z) (f i) (f j) (shift f f t) = thru p z i j t := by
  simp only [thru,stamp,frame,through,shift_D,shift_P,shift_sgn,shift_fixed,
    ne_eq,f.apply_eq_iff_eq]

lemma pass_thru (p : ℕ) (f : V ≃ W) (z : V) :
   (∑ j, ∑ i, ∑ t, thru p z i j t) = (∑ j, ∑ i, ∑ t, thru p (f z) i j t) := by
  exact Fintype.sum_equiv f _ _ fun j =>
    Fintype.sum_equiv f _ _ fun i =>
       Fintype.sum_equiv (shift f f) _ _ fun t => (shift_thru f z i j t).symm

lemma eq_raw {N : ℕ} [NeZero N] (p : ℕ) (t : Box (Fin N)) (i j : Fin N) :
    thru p 0 i j t = Pivot.raw p 0 2 (t,i,j) := by
  classical
  rw [thru,stamp,form]
  have he : (frame 0 i j t.2 ∧ through i j t) ∧ PivotSheet.allowed (p-2) t ↔
    good p 0 2 (t,i,j) := by
    simp only [Pivot.good,PivotSheet.marked,cross_marks,through,frame]
    constructor
    · rintro ⟨⟨⟨hi,hj,h00,h0j,hi0,_⟩,h⟩,ha⟩
      exact ⟨ha,by simp [PivotSheet.bit,h00],⟨⟨hi,hi0⟩,hj,h0j⟩,h⟩
    · rintro ⟨ha,h0,⟨⟨hi,hi0⟩,hj,h0j⟩,⟨k,rfl⟩⟩
      have hn : (0,0) ∉ t.2 := fun h => by simp [PivotSheet.bit,h] at h0
      exact ⟨⟨⟨hi,hj,hn,h0j,hi0,(ha.2.2 i hi).2 k⟩,k,rfl⟩,ha⟩
  rw [Pivot.raw,←he,br_and (_ ∧ _) _]
  change _ = signP t.1 * _
  ring

theorem vanishing [Fact p.Prime] (hp : 5 ≤ p) :
    (p:ℤ)^5 ∣ crossSum p 0 2 := by
  have h0 (D : Edges (Nodes p)) : ticket none none D = 0 := by
    simp [ticket,mirror]
  have hv (g : H p) (t : Box (Nodes p)) (j : Nodes p) :
     ticket none (rot g.2 j) (Pivot.spin g t).2 = ticket none j t.2 := by
    symm
    refine Fintype.sum_equiv (rot g.1) _ _ fun i => ?_
    simpa only [Pivot.spin,rot_none] using congrArg br
       (propext (equiv_mirror (rot g.1) (rot g.2) none i j t rfl)).symm
  have hd := duality hp (ticket none) h0 hv
  simp_rw [sum_thru,sum_neg_distrib,dvd_neg] at hd
  let e : Nodes p ≃ Fin (2*p+1) := Fintype.equivFinOfCardEq size
  let f := e.trans (swap (e none) 0)
  have hf : f none = 0 := by simp [f]
  rw [pass_thru p f none,hf] at hd
  simp_rw [eq_raw] at hd
  rw [crossSum,Fintype.sum_prod_type]
  conv_rhs => enter [2,t]; rw [Fintype.sum_prod_type]
  rw [sum_comm] at hd
  simp_rw [sum_comm (s:=(univ : Finset (Fin (2*p+1)))) (t:=(univ : Finset (Box (Fin (2*p+1)))))] at hd
  rw [sum_comm] at hd
  rw [sum_comm]
  exact hd

end Crossing
