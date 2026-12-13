import CutFour.DisksTwo

/-! # A three-row block with one unspecified entry -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutDisks
open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section

def triple (a b c : ℝ) (u v z : ℂ) : Sq 3 :=
  !![(a : ℂ),z,u;conj z,(b : ℂ),conj v;conj u,v,(c : ℂ)]

theorem triple_hermitian (a b c : ℝ) (u v z : ℂ) : (triple a b c u v z).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [triple]

theorem triple_schur (a b c : ℝ) (u v z : ℂ) :
    schur (n := 2) (triple a b c u v z) c =
      two (a - ‖u‖ ^ 2 / c) (b - ‖v‖ ^ 2 / c) (z - u * v / c) := by
  ext i j
  fin_cases i <;> fin_cases j
  · change (a : ℂ) - u * conj u / (c : ℂ) = ((a - ‖u‖ ^ 2 / c : ℝ) : ℂ)
    rw [Complex.mul_conj',Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_pow]
  · rfl
  · change conj z - conj v * conj u / (c : ℂ) = conj (z - u * v / c)
    rw [map_sub,map_div₀,map_mul,Complex.conj_ofReal,mul_comm (conj v)]
  · change (b : ℂ) - conj v * v / (c : ℂ) = ((b - ‖v‖ ^ 2 / c : ℝ) : ℂ)
    rw [Complex.conj_mul',Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_pow]

theorem triple_iff (a b c : ℝ) (u v z : ℂ) (hc : 0 < c) :
    (triple a b c u v z).PosSemidef ↔
      (two (a - ‖u‖ ^ 2 / c) (b - ‖v‖ ^ 2 / c) (z - u * v / c)).PosSemidef := by
  rw [← triple_schur]
  exact (pivot (n := 2) (triple_hermitian _ _ _ _ _ _) hc rfl).1

theorem triple_pd_iff (a b c : ℝ) (u v z : ℂ) (hc : 0 < c) :
    (triple a b c u v z).PosDef ↔
      (two (a - ‖u‖ ^ 2 / c) (b - ‖v‖ ^ 2 / c) (z - u * v / c)).PosDef := by
  rw [← triple_schur]
  exact pivot_pd (n := 2) (triple_hermitian _ _ _ _ _ _) hc rfl

theorem principal_triple {n : ℕ} {C : Sq n} (hh : C.IsHermitian) (hc : ∀ i, C i i = 1)
    (i j k : Fin n) :
    C.submatrix ![i,j,k] ![i,j,k] = triple 1 1 1 (C i k) (C k j) (C i j) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [triple,hc,← Complex.star_def,hh.apply]

theorem principal_det {n : ℕ} {C : Sq n} (hh : C.IsHermitian) (hc : ∀ i, C i i = 1)
    (i j k : Fin n) :
    (C.submatrix ![i,j,k] ![i,j,k]).det =
      (((1 - ‖C i k‖ ^ 2) * (1 - ‖C k j‖ ^ 2) -
        ‖C i j - C i k * C k j‖ ^ 2 : ℝ) : ℂ) := by
  rw [principal_triple hh hc]
  have hd := (pivot (n := 2) (triple_hermitian 1 1 1 (C i k) (C k j) (C i j))
    (r := 1) (by norm_num) rfl).2
  simpa only [triple_schur, two_det, Complex.ofReal_one, div_one, one_mul] using hd

end
end CutDisks
