import Trail.Costs

/-! # Normal tables. The fourth determinant -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

open Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {p : ℕ} {a : Table V}

lemma sum_row (R : Type) [CommRing R] (D : Edges V) (i : V) :
    ∑ j, mat R D i j = (row D i : R) := by
  simp [mat,row]

lemma sum_col (R : Type) [CommRing R] (D : Edges V) (j : V) :
    ∑ i, mat R D i j = (col D j : R) := by
  simp [mat,col]

def cof (D : Edges V) (r : V) := ∑ j, (mat ℤ D).adjugate r j

lemma det_factor {D : Edges V} (h : ∀ i, row D i = p) (r : V) :
    (mat ℤ D).det = (p:ℤ) * cof D r := by
  let A := mat ℤ D
  have e := congrArg (fun M : Matrix V V ℤ => ∑ j, M r j) (adjugate_mul A)
  simp only [Matrix.mul_apply,Matrix.smul_apply,one_apply,smul_eq_mul,mul_ite,mul_one,
    mul_zero,sum_ite_eq,mem_univ,ite_true] at e
  rw [sum_comm] at e
  simp_rw [← mul_sum, A, sum_row,h, ← sum_mul] at e
  rw [← e,mul_comm]
  rfl

lemma cast_adj (R : Type) [CommRing R] (A : Matrix V V ℤ) (i j : V) :
    (A.adjugate i j : R) = (A.map (fun a => (a:R))).adjugate i j :=
  congrArg (fun B : Matrix V V R => B i j) ((Int.castRingHom R).map_adjugate A)

lemma pad_reg {D : Edges V} (h : ∀ i, row D i = p) (hp : 0 < p) :
    (pad ℤ D).map (fun a => (a : ZMod p)) = (-1:ZMod p) • mat (ZMod p) D := by
  ext i j
  simp [pad,mat,h,hp.ne']
  split <;> simp

lemma cof_mod {D : Edges V} (hc : Fintype.card V = 2*p+1) (hp : 0 < p)
    (he : IsEulerianArcSet D) (h : ∀ i, row D i = p) (r : V) :
    (cof D r:ZMod p) = ((pad ℤ D).adjugate r r:ZMod p) := by
  have hr : mat (ZMod p) D *ᵥ 1 = 0 := by
    ext i
    simp [mulVec,dotProduct,sum_row,h]
  have hh (j) : col D j = p := (he j).symm.trans (h j)
  have hl : 1 ᵥ* mat (ZMod p) D = 0 := by
    ext j
    simp [vecMul,dotProduct,sum_col,hh]
  have hm : (mat ℤ D).map (fun a => (a:ZMod p)) = mat (ZMod p) D := by
    ext i j; simp [mat]
  unfold cof
  rw [Int.cast_sum,cast_adj,pad_reg h hp,adjugate_smul,hc,Nat.add_sub_cancel,
    pow_mul,neg_one_sq,one_pow,one_smul]
  have ha (j : V) : ((mat ℤ D).adjugate r j:ZMod p) = (mat (ZMod p) D).adjugate r r := by
    rw [cast_adj,hm]
    exact adjugate_apply_eq_of_rowSum_colSum hr hl _ _ _ _
  simp_rw [ha]
  simp [hc,nsmul_eq_mul]

lemma side_full (a : Table V) (hg : good a) (h : plain p a) :
    #(side a.1) = 2 * Fintype.card V := by
  have he (i : V) (k) : a.1 k i ≠ i := (occ_all _ _).mp (h i).1 k
  rw [← Fintype.card_fin 2,← Fintype.card_prod,← card_univ]
  symm
  refine card_bij (fun x _ => (x.2, a.1 x.1 x.2)) ?_ ?_ ?_
  · intro x _
    exact mem_filter.mpr ⟨mem_univ _,(he _ _).symm,⟨_,rfl⟩⟩
  · rintro ⟨k,i⟩ _ ⟨l,j⟩ _ eq
    obtain ⟨(hij : i=j), (hkl : a.1 k i = a.1 l j)⟩ := Prod.mk.inj eq
    subst j
    have e : k=l := by_contra fun hn => hg.1 k l hn i (he _ _) hkl
    rw [e]
  · rintro ⟨i,j⟩ hy
    obtain ⟨k,hk⟩ := (mem_filter.mp hy).2.2
    exact ⟨(k,i),mem_univ _,Prod.ext rfl hk⟩

theorem plain_dvd [Fact p.Prime] (hc : Fintype.card V = 2*p+1)
    (hg : good a) (h : plain p a) : (p:ℤ)^2 ∣ err p a := by
  have hp := (Fact.out (p:=p.Prime)).pos
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have hr (i : V) := (h i).2
  have hu : unit a = pairSign a.1 := by
    rw [unit,side_full _ hg h,pow_mul,neg_one_sq,one_pow,one_mul]
  have hbill (i : V) : (bill a i : ZMod p) = 1 := by
    rw [bill,hc,(h i).1,hr,show 2*p+1-(2+p)=p-1 by omega]
    push_cast
    rw [ZMod.wilsons_lemma]
    ring
  rw [err,target,ite_eq_left h, mass_eq hg (v:=r) (by rw [hr]; exact hp),
    hu, det_factor hr r, mul_left_comm (pairSign _) (p:ℤ),← mul_sub, sq]
  apply mul_dvd_mul dvd_rfl
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [cof_mod hc hp hg.2.2 hr, hbill]

theorem base_dvd [Fact p.Prime] (hc : Fintype.card V = 2*p+1)
    (hg : good a) : (p:ℤ)^2 ∣ err p a := by
  classical
  by_cases h : plain p a
  · exact plain_dvd hc hg h
  unfold plain at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact away hc (Fact.out (p:=p.Prime)).pos 1 (by decide)
    (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)

end Trail
