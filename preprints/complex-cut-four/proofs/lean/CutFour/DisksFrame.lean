import CutFour.DisksDeletion
import CutFour.DisksMinors

/-! # Elimination of label 14

The two affine shifts in the unspecified entries make the parameters z and w
exactly the free entries after the unit pivot.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutDisks
open CutFour (Out)
open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section

def raw (C : Out) (x y : ℂ) : Five :=
  !![1,x,C 1 2,C 0 3,C 1 3;
    conj x,1,conj (C 0 3),conj (C 1 2),conj (C 0 2);
    conj (C 1 2),C 0 3,1,y,C 2 3;
    conj (C 0 3),C 1 2,conj y,1,conj (C 0 1);
    conj (C 1 3),C 0 2,conj (C 2 3),C 0 1,1]

def fill (C : Out) (z w : ℂ) : Five := raw C (z + C 1 3 * C 0 2) (w + C 2 3 * C 0 1)

def cycle (C : Out) (z w : ℂ) : Out :=
  !![(A C : ℂ),z,g C,k C;
    conj z,(E C : ℂ),conj (h C),conj (l C);
    conj (g C),h C,(B C : ℂ),w;
    conj (k C),l C,conj w,(D₀ C : ℂ)]

variable {C : Out} {D : Five} {x y z w : ℂ}

set_option maxHeartbeats 500000 in
theorem raw_hermitian (C : Out) (x y : ℂ) : (raw C x y).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [raw]

theorem raw_completes (hh : C.IsHermitian) (hp : (raw C x y).PosSemidef) :
    Completes C (raw C x y) := by
  exact ⟨hp,by intro i; fin_cases i <;> rfl,rfl,rfl,rfl,hh.apply 3 0,hh.apply 2 1,
    hh.apply 2 0,rfl,hh.apply 1 0⟩

private theorem hermitian_ext {n : ℕ} {X Y : Sq n} (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (he : ∀ i j, i ≤ j → X i j = Y i j) : X = Y := by
  ext i j
  rcases le_total i j with h | h
  · exact he _ _ h
  · rw [← hx.apply,he _ _ h,hy.apply]

theorem raw_unique (hh : C.IsHermitian) (hd : Completes C D) :
    D = raw C (D 0 1) (D 2 3) := by
  apply hermitian_ext hd.psd.isHermitian (raw_hermitian _ _ _)
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  · exact hd.diag 0
  · rfl
  · exact hd.e02
  · exact hd.e03
  · exact hd.e04
  · exact hd.diag 1
  · exact hd.e12.trans (hh.apply 3 0).symm
  · exact hd.e13.trans (hh.apply 2 1).symm
  · exact hd.e14.trans (hh.apply 2 0).symm
  · exact hd.diag 2
  · rfl
  · exact hd.e24
  · exact hd.diag 3
  · exact hd.e34.trans (hh.apply 1 0).symm
  · exact hd.diag 4

theorem fill_unique (hh : C.IsHermitian) (hd : Completes C D) :
    D = fill C (D 0 1 - C 1 3 * C 0 2) (D 2 3 - C 2 3 * C 0 1) := by
  rw [fill,sub_add_cancel,sub_add_cancel]
  exact raw_unique hh hd

set_option maxHeartbeats 600000 in
theorem fill_schur (C : Out) (z w : ℂ) : schur (n := 4) (fill C z w) 1 = cycle C z w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schur,fill,raw,cycle,A,E,B,D₀,g,h,k,l,Fin.last,Matrix.cons_val,
      Complex.mul_conj',Complex.conj_mul'] <;> ring

theorem fill_psd (C : Out) (z w : ℂ) : (fill C z w).PosSemidef ↔ (cycle C z w).PosSemidef := by
  rw [← fill_schur]
  exact (pivot (n := 4) (M := fill C z w) (raw_hermitian _ _ _) (r := 1) (by norm_num)
    (by rw [Complex.ofReal_one]; rfl)).1

theorem fill_pd (C : Out) (z w : ℂ) : (fill C z w).PosDef ↔ (cycle C z w).PosDef := by
  rw [← fill_schur]
  exact pivot_pd (n := 4) (M := fill C z w) (raw_hermitian _ _ _) (r := 1) (by norm_num)
    (by rw [Complex.ofReal_one]; rfl)

theorem exists_cycle (hh : C.IsHermitian) :
    (∃ D, Completes C D) ↔ ∃ z w, (cycle C z w).PosSemidef := by
  constructor
  · rintro ⟨D,hd⟩
    have h := hd.psd
    rw [fill_unique hh hd,fill_psd] at h
    exact ⟨_,_,h⟩
  · rintro ⟨z,w,hp⟩
    exact ⟨_,raw_completes hh ((fill_psd _ _ _).mpr hp)⟩

theorem exists_cycle_pd (hh : C.IsHermitian) :
    (∃ D, Completes C D ∧ D.PosDef) ↔ ∃ z w, (cycle C z w).PosDef := by
  constructor
  · rintro ⟨D,hd,hp⟩
    rw [fill_unique hh hd,fill_pd] at hp
    exact ⟨_,_,hp⟩
  · rintro ⟨z,w,hp⟩
    have h := (fill_pd _ _ _).mpr hp
    exact ⟨_,raw_completes hh h.posSemidef,h⟩

end
end CutDisks
