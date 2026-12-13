import Schmidt.Domain

/-!
# Exact rank-bounded ensembles at the endpoint and beyond

Use an unnormalized vectorization of the positive rectangular witness.
Its squared norm is at most one. Give it coefficient p a b and place
the unused trace on the separable zero endpoint before twirling.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Schmidt
open Matrix

variable {a b : ℕ} {p : ℝ}

theorem line_upper (ha : 2 ≤ a) (hb : 2 ≤ b) (hp : 0 ≤ p) (hl : p*a*b ≤ 1) :
    Bound (Rect.threshold a b) (line a b p) := by
  let _ : Nontrivial (Fin a) := Fin.nontrivial_iff_two_le.mpr ha
  let _ : Nontrivial (Fin b) := Fin.nontrivial_iff_two_le.mpr hb
  have ha' : 0 < a := by omega
  have hb' : 0 < b := by omega
  obtain ⟨M,hm,hpos,ht,hr⟩ := Rect.attained ha' hb'
  have he := state_energy hpos ht
  let m := p*a*b
  have h₁ : 0 ≤ m := by unfold m; positivity
  have h₂ : 0 ≤ 1-m*energy M :=
    sub_nonneg.mpr ((mul_le_of_le_one_right h₁ he).trans hl)
  let X := m • pt (pureOp M) + (1-m*energy M) • pt (line a b 0)
  have hx : Bound (Rect.threshold a b) (pt X) := by
    unfold X
    rw [map_add,map_smul,map_smul,pt_pt,pt_pt]
    exact .add (.scale h₁ (.ket M hr.le))
      (.scale h₂ ((line_zero_separable ha hb).mono (threshold_positive ha' hb')))
  have hs := pt_uniform_moments ha' hb' hm
  have hzero := line_moments ha hb 0
  have haR : (a:ℝ) ≠ 0 := by exact_mod_cast ha'.ne'
  have hbR : (b:ℝ) ≠ 0 := by exact_mod_cast hb'.ne'
  have hmx : Moments X 1 (p*a) (p*b) (p*a*b) := by
    refine ((hs.scale m).add (hzero.scale (1-m*energy M))).congr ?_ ?_ ?_ ?_ <;>
      unfold m <;> field_simp <;> ring
  have hf := hmx.transfer_pt (line_moments ha hb p) (line_werner a b p) hx
  rwa [pt_pt] at hf

theorem transpose_upper (ha : 2 ≤ a) (hab : a ≤ b) (hp : 0 ≤ p) (hl : p ≤ limitP a b) :
    Bound 2 (pt (line a b p)) := by
  have hb := ha.trans hab
  let _ : Nontrivial (Fin a) := Fin.nontrivial_iff_two_le.mpr ha
  let _ : Nontrivial (Fin b) := Fin.nontrivial_iff_two_le.mpr hb
  obtain ⟨A,hA,mA⟩ := vertex11 (I := Fin a) (J := Fin b)
  obtain ⟨B,hB,mB⟩ := vertex01 (I := Fin a) (J := Fin b)
  obtain ⟨C,hC,mC⟩ := vertexPair (I := Fin a) (J := Fin b)
  obtain ⟨D,hD,mD⟩ := vertex00 (I := Fin a) (J := Fin b)
  let x := p*a
  let y := p*((b:ℝ)-a)
  let z := p*((a:ℝ)*b-a)
  let t := 1-p*((a:ℝ)*b+b-a)
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := mul_nonneg hp (sub_nonneg.mpr (by exact_mod_cast hab))
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hz : 0 ≤ z := mul_nonneg hp (sub_nonneg.mpr (le_mul_of_one_le_right (by positivity) hbR))
  have ht : 0 ≤ t := sub_nonneg.mpr ((le_limit ha hab).mp hl)
  let X := (x • A + y • B) + (z • C + t • D)
  have hX : Bound 2 X :=
    .add (.add (.scale hx (hA.mono (by decide))) (.scale hy (hB.mono (by decide))))
      (.add (.scale hz hC) (.scale ht (hD.mono (by decide))))
  have hm : Moments X 1 (p*a) (p*b) (p*a*b) := by
    refine (((mA.scale x).add (mB.scale y)).add ((mC.scale z).add (mD.scale t))).congr
        ?_ ?_ ?_ ?_ <;> unfold x y z t <;> ring
  exact hm.transfer (line_moments ha hb p) (line_werner a b p) hX

end Schmidt
