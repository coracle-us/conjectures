import Tilt.ContentLower
set_option autoImplicit false
noncomputable section
namespace Tilt.Kneser
open Finset Equiv

variable {I : Type} [Fintype I] [DecidableEq I] {a t p r m : ℕ}


variable {g : ℕ}

lemma first_unit (hp : p.Prime) (hr : 0 < r) (hg : g = baseGcd t r) :
    ∃ j, 1 ≤ j ∧ j ≤ r ∧ ¬ p*g ∣ (t+j).choose j ∧ good (p*g) t (j-1) := by
  have gn : 0<g := hg.symm ▸ gcd_pos hr
  let S := (Icc 1 r).filter fun j => ¬ p*g ∣ (t+j).choose j
  have hw : S.Nonempty := by
    by_contra hs
    have h : p*g ∣ baseGcd t r := dvd_gcd (fun i hi => by
      by_contra hn
      exact hs ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩)
    rw [←hg] at h
    have hlt := Nat.mul_lt_mul_of_pos_right hp.one_lt gn
    rw [one_mul] at hlt
    exact hlt.not_ge (Nat.le_of_dvd gn h)
  obtain ⟨j,hj,hmin⟩ := exists_min_image S id hw
  obtain ⟨ha,hb⟩ := mem_filter.mp hj
  obtain ⟨lo,up⟩ := mem_Icc.mp ha
  refine ⟨j,lo,up,hb,?_⟩
  intro i hi hic
  by_contra h
  have hle : j ≤ i := hmin _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,by omega⟩,h⟩)
  omega

lemma extra_inc (n : Fintype.card I=t+2*r) (hg : good g t r)
    (hp : good (p*g) t (r-1)) (x : Bin I) (hx : #(fiber x 1)=r)
    (Q : Finset I) (hq : Q ≠ ∅) (hr : Q.card < r) :
    (p:ℤ)*g^(m+1) ∣ walk r (inc Q) (m+1) x := by
  have nh := card_pos.mpr (nonempty_iff_ne_empty.mpr hq)
  have hc : (↑(p*g):ℤ) ∣ coeff t r Q.card :=
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (hp _ (by omega) (by omega))) _
  rw [pow_succ',←mul_assoc,←Nat.cast_mul]
  exact sum_step n x hx Q hr hc (fun R hR =>
    lower_inc n hg x hx R (lt_of_le_of_lt (card_le_card hR) hr))

lemma constant_forced (n : Fintype.card I=t+2*r) (hr : 0<r) (hg : good g t r)
    (hp : good (p*g) t (r-1)) (x : Bin I) (hx : #(fiber x 1)=r)
    (h : rung ((p:ℤ)*g^(m+1)) t r (m+1)) :
    p * g^(m+1) ∣ ((t+r).choose r)^(m+1) := by
  let R := fiber x 1
  have h₁ := h I n (inc R) x hx
  rw [column n x hx R hx] at h₁
  have ne : ∅ ≠ R := fun e => by rw [←show #R=r from hx,←e,card_empty] at hr; omega
  have hm : ∅ ∈ R.powerset.erase R := mem_erase.mpr ⟨ne,by simp⟩
  rw [←sum_erase_add _ _ hm,mul_add] at h₁
  have hh : (p:ℤ)*g^(m+1) ∣ (-1:ℤ)^r *
      ∑ Q ∈ (R.powerset.erase R).erase ∅, (-1)^#Q * walk r (inc Q) (m+1) x := by
    apply dvd_mul_of_dvd_right
    apply dvd_sum
    intro Q hQ
    obtain ⟨neq,hm'⟩ := mem_erase.mp hQ
    obtain ⟨hn,hsub⟩ := mem_erase.mp hm'
    have hq : Q ⊂ R := Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hsub,hn⟩
    exact dvd_mul_of_dvd_right (extra_inc n hg hp x hx Q neq
      ((card_lt_card hq).trans_eq hx)) _
  have h₂ := (dvd_add_right hh).mp h₁
  have hi : inc (∅ : Finset I) = fun _ => 1 := by funext z; simp [inc]
  rw [hi,constant_walk n x hx,←Int.natAbs_dvd_natAbs] at h₂
  simpa [Int.natAbs_mul,Int.natAbs_pow,eigen] using h₂

lemma witness (t r : ℕ) : ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
    (x : Bin I), Fintype.card I=t+2*r ∧ #(fiber x 1)=r := by
  let J := Fin r ⊕ Fin (t+r)
  let x : Bin J := Sum.elim (fun _ => 1) (fun _ => 0)
  refine ⟨J,inferInstance,inferInstance,x,?_,?_⟩
  · simp only [J,Fintype.card_sum,Fintype.card_fin]; omega
  · unfold fiber
    rw [card_filter,Fintype.sum_sum_type]
    simp [x]

lemma start_unit {D : ℤ} (hr : 0<r) (h : rung D t r 0) : D ∣ 1 := by
  obtain ⟨I,_,_,x,n,hx⟩ := witness t r
  have hs : ¬ any r x x := by
    obtain ⟨i,hi⟩ := card_pos.mp (hr.trans_eq hx.symm)
    exact fun hq => (bit_disjoint x i).mp ((align_iff x x).mp hq.2 hi) hi
  have hh := h I n (fun y => if y=x then 1 else 0) x hx
  simpa [walk,move,ite_and,←sum_filter,hs] using hh
end Tilt.Kneser

