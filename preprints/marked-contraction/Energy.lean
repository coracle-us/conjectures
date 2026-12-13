import Swap
import Rectangle
import Scalar
/-! The exchange estimate for finite incidence data. -/
noncomputable section
open Finset
namespace Corr
variable {ι : Type*} [DecidableEq ι]

/-- Rows of a missing cell map bijectively to a lower clique, and similarly for columns. -/
def Lists (X Y : Finset ι) (f : ι → ι) : Prop :=
  (∀ x ∈ X, f x ∈ Y) ∧
  (∀ x ∈ X, ∀ y ∈ X, f x = f y → x = y) ∧
  (∀ y ∈ Y, ∃ x ∈ X, f x = y)

omit [DecidableEq ι] in
lemma Lists.sum {X Y : Finset ι} {f : ι → ι} (h : Lists X Y f) (a : ι → ℝ) :
    ∑ x ∈ X, a (f x) = ∑ y ∈ Y, a y :=
  sum_bij (fun x _ => f x) h.1 h.2.1 (by
    intro b hb
    obtain ⟨x,hx,he⟩ := h.2.2 b hb
    exact ⟨x,hx,he⟩) (fun _ _ => rfl)

/-- Local conditions on the squares and rectangles of the incidence diagram. -/
structure Chart (I S Q P : Finset ι) (C D : ι → Finset ι) where
  row : ι → Finset ι
  col : ι → Finset ι
  pt : ι → ι → ι → ι
  missing : ι → ι → ι
  row_sub : ∀ r ∈ P \ Q, row r ⊆ I
  col_sub : ∀ r ∈ P \ Q, col r ⊆ S
  row_ne : ∀ r ∈ P \ Q, (row r).Nonempty
  across : ∀ r ∈ P \ Q, ∀ i ∈ row r, Lists (col r) (C i) (pt r i)
  along : ∀ r ∈ P \ Q, ∀ j ∈ col r, Lists (row r) (D j) (fun i => pt r i j)
  tile : ∀ r ∈ P \ Q, ∀ i ∈ row r, ∀ j ∈ col r,
    C i ∩ D j = {pt r i j} ∧ missing i j = r
  classify : ∀ i ∈ I, ∀ j ∈ S, C i ∩ D j = ∅ ∨ (C i ∩ D j).card = 2 ∨
    ∃ r ∈ P \ Q, i ∈ row r ∧ j ∈ col r

variable {I S Q P : Finset ι} {C D : ι → Finset ι} {s t : ℝ}

def tileCost (T : Chart I S Q P C D) (F : Flows I S C D s t) (r i j : ι) : ℝ :=
  if i ∈ T.row r ∧ j ∈ T.col r then F.a i (T.pt r i j) * F.b j (T.pt r i j) else 0

lemma tile_total (T : Chart I S Q P C D) (F : Flows I S C D s t) (hst : s*t=1)
    (r : ι) (hr : r ∈ P \ Q) :
    ∑ i ∈ I, ∑ j ∈ S, tileCost T F r i j ≤ 1 := by
  let a i j := F.a i (T.pt r i j)
  let b i j := F.b j (T.pt r i j)
  have e : (∑ i ∈ I, ∑ j ∈ S, tileCost T F r i j) =
      ∑ i ∈ T.row r, ∑ j ∈ T.col r, a i j*b i j := by
    rw [← sum_subset (T.row_sub r hr) (f := fun i => ∑ j ∈ S, tileCost T F r i j)
      (fun i _ hi => by simp [tileCost,hi])]
    apply sum_congr rfl
    intro i hi
    simp only [tileCost, hi, true_and, sum_ite_mem, inter_eq_right.mpr (T.col_sub r hr)]
    rfl
  rw [e]
  exact rectangular (T.row_ne r hr) hst (a := a) (b := b) (u := F.u) (v := F.v)
    (fun i hi => ((T.across r hr i hi).sum (F.a i)).trans (F.massA i (T.row_sub r hr hi)))
    (fun j hj => ((T.along r hr j hj).sum (F.b j)).trans (F.massB j (T.col_sub r hr hj)))
    (fun i _ j _ => F.additive _ _ _)

lemma cell_bound (T : Chart I S Q P C D) (F : Flows I S C D s t)
    (i) (hi : i ∈ I) (j) (hj : j ∈ S) :
    2*(∑ x ∈ C i ∩ D j, F.a i x * F.b j x) ≤
      off (C i ∩ D j) (F.a i) + off (D j ∩ C i) (F.b j) +
      2*(∑ r ∈ P \ Q, tileCost T F r i j) := by
  have h0 : (C i ∩ D j).card ≠ 1 → ∑ r ∈ P \ Q, tileCost T F r i j = 0 := by
    intro h
    apply sum_eq_zero
    intro r hr
    exact if_neg fun hrc => h (by rw [(T.tile r hr i hrc.1 j hrc.2).1, card_singleton])
  rw [inter_comm (D j) (C i)]
  rcases T.classify i hi j hj with he|he|⟨r,hr,hr1,hr2⟩
  · rw [h0 (by simp [he]), he]
    simp [off]
  · rw [h0 (by simp [he]), mul_zero, add_zero]
    exact two_cell (v := F.u i + F.v j) he (fun x _ => F.additive i j x)
  · obtain ⟨hx,hm⟩ := T.tile r hr i hr1 j hr2
    rw [sum_eq_single_of_mem r hr]
    · simp [hx,off,tileCost,hr1,hr2]
    intro r' hr' hne
    exact if_neg fun hrc => hne ((T.tile r' hr' i hrc.1 j hrc.2).2.symm.trans hm)

lemma gather (hC : ∀ i ∈ I, C i ⊆ Q) (F : Flows I S C D s t) (hst : s*t=1) :
    ∑ x ∈ Q, (s * loadAt I C F.a x)^2 =
    ∑ i ∈ I, ∑ j ∈ S, ∑ x ∈ C i ∩ D j, F.a i x * F.b j x := by
  have hx (x : ι) : (s * loadAt I C F.a x)^2 = loadAt I C F.a x * loadAt S D F.b x := by
    rw [sq]
    conv_lhs => rhs; rw [F.balance x]
    rw [mul_mul_mul_comm, hst, one_mul]
  simp_rw [hx, loadAt, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← inter_eq_right.mpr (hC i hi), ← sum_ite_mem, ← sum_ite_mem]
  exact sum_congr rfl fun x hQ => by
    by_cases hc : x ∈ C i <;> by_cases hd : x ∈ D j <;> simp [hc,hd,hQ]


lemma all_cliques {L : Finset ι} (a : ι → ι → ℝ) (ha : ∀ i ∈ I, ∑ x ∈ C i, a i x = s)
    (hc : ∀ i ∈ I, Colored (C i) L S D) :
    (∑ i ∈ I, ∑ j ∈ S, off (C i ∩ D j) (a i)) +
    (∑ i ∈ I, (∑ x ∈ C i ∩ L, a i x)^2) ≤ I.card*s^2 := by
  have h := sum_le_sum (s := I) fun i hi => clique_bound (hc i hi) (a i)
  rw [sum_add_distrib, sum_congr rfl (show ∀ i ∈ I, (∑ x ∈ C i, a i x)^2 = s^2 from
    fun i hi => by rw [ha i hi]), sum_const, nsmul_eq_mul] at h
  exact h

lemma energy (T : Chart I S Q P C D) (F : Flows I S C D s t) (hst : s*t=1)
    (hC : ∀ i ∈ I, C i ⊆ Q) (hL : ∀ i ∈ I, Colored (C i) (Q \ P) S D)
    (hR : ∀ j ∈ S, Colored (D j) (Q \ P) I C) :
    2*(∑ x ∈ Q, (s*loadAt I C F.a x)^2) +
      (∑ i ∈ I, (∑ x ∈ C i ∩ (Q \ P), F.a i x)^2) +
      (∑ j ∈ S, (∑ x ∈ D j ∩ (Q \ P), F.b j x)^2) ≤
        (I.card:ℝ)*s^2 + S.card*t^2 + 2*(P \ Q).card := by
  rw [gather hC F hst]
  have he := sum_le_sum (s := I) fun i hi =>
      sum_le_sum (s := S) fun j hj => cell_bound T F i hi j hj
  simp only [sum_add_distrib, ← mul_sum] at he
  have hl := all_cliques F.a F.massA hL
  have hr := all_cliques F.b F.massB hR
  rw [sum_comm (s := S) (t := I)] at hr
  have et : (∑ i ∈ I, ∑ j ∈ S, ∑ r ∈ P \ Q, tileCost T F r i j) ≤ ((P \ Q).card:ℝ) := by
    have ha := sum_le_sum (s := P \ Q) fun r hr' => tile_total T F hst r hr'
    rw [sum_comm, sum_const, nsmul_eq_mul, mul_one] at ha
    apply le_trans _ ha
    exact le_of_eq (sum_congr rfl fun i _ => sum_comm)
  linarith only [he,hl,hr,et]

lemma pay {L : Finset ι} (f : ι → ι → ℝ) (I : Finset ι) (C : ι → Finset ι)
    (s x : ℝ) :
    16*x*(∑ j ∈ L, s*loadAt I C f j) - 4*(I.card:ℝ)*s^2 ≤
      16*x^2*(∑ i ∈ I, (∑ j ∈ C i ∩ L, f i j)^2) := by
  have h := lineSq I (fun i => ∑ j ∈ C i ∩ L, f i j) (4*x) (2*s)
  rw [← mul_sum, loadAt_subsum]
  linarith only [h]

lemma numeric (T : Chart I S Q P C D) (F : Flows I S C D s t) (hst : s*t=1)
    (hC : ∀ i ∈ I, C i ⊆ Q) (hL : ∀ i ∈ I, Colored (C i) (Q \ P) S D)
    (hR : ∀ j ∈ S, Colored (D j) (Q \ P) I C)
    {z : ℝ} (hs : I.card*s^2=z) (ht : S.card*t^2=z)
    (hb : 0 < (Q.card:ℝ)) (hz : (Q.card:ℝ) ≤ z) :
    4*z^2 ≤ (3+2*Real.sqrt 2)*Q.card*P.card := by
  let x := z/Q.card
  have he : z=(Q.card:ℝ)*x := by unfold x; field_simp
  have hx : 1 ≤ x := (one_le_div hb).mpr hz
  have hsum : ∑ j ∈ Q, s*loadAt I C F.a j = Q.card*x := by
    rw [← mul_sum, loadAt_sum hC, sum_congr rfl F.massA, sum_const, nsmul_eq_mul]
    linarith only [hs,he]
  have h1 := shifted Q (Q \ P) sdiff_subset (fun j => s*loadAt I C F.a j) x hsum
  have h2 := pay (L := Q \ P) F.a I C s x
  have h3 := pay (L := Q \ P) F.b S D t x
  simp_rw [← F.balance] at h3
  have h4 := energy T F hst hC hL hR
  rw [hs,ht] at h4
  have hcard : ((P \ Q).card:ℝ) = P.card - (Q.card:ℝ) + (Q \ P).card := by
    have ha := card_sdiff_add_card_inter P Q
    have hb' := card_sdiff_add_card_inter Q P
    rw [inter_comm Q P] at hb'
    have h : (P \ Q).card + Q.card = P.card + (Q \ P).card := by omega
    have h' := congrArg Nat.cast (α := ℕ) (β := ℝ) h
    push_cast at h'
    linarith only [h']
  rw [hcard] at h4
  apply conclude hb hx he
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left h4 (sq_nonneg x),hs,ht]

end Corr

namespace Corr
open Finset
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
  {I S Q P : Finset ι} {C D : ι → Finset ι}

lemma transfers (hI : I.Nonempty) (hS : S.Nonempty)
    (hc : ∀ i ∈ I, (C i).Nonempty) (hd : ∀ j ∈ S, (D j).Nonempty)
    (hk : Compatible I S C D) :
    ∃ s t : ℝ, s*t=1 ∧ I.card*s^2=Real.sqrt ((I.card:ℝ)*S.card) ∧
       S.card*t^2=Real.sqrt ((I.card:ℝ)*S.card) ∧ Nonempty (Flows I S C D s t) := by
  have hi : 0 < (I.card:ℝ) := by exact_mod_cast hI.card_pos
  have hj : 0 < (S.card:ℝ) := by exact_mod_cast hS.card_pos
  let z := Real.sqrt ((I.card:ℝ)*S.card)
  have hz : 0 < z := by unfold z; positivity
  have hz2 : z^2 = (I.card:ℝ)*S.card := Real.sq_sqrt (by positivity)
  let s := Real.sqrt (z/I.card)
  let t := Real.sqrt (z/S.card)
  have hp : 0 < s := by unfold s; positivity
  have hq : 0 < t := by unfold t; positivity
  have hs : s^2=z/I.card := Real.sq_sqrt (by positivity)
  have ht : t^2=z/S.card := Real.sq_sqrt (by positivity)
  have h1 : I.card*s^2=z := by rw [hs]; field_simp
  have h2 : S.card*t^2=z := by rw [ht]; field_simp
  have h3 : (s*t)^2=1 := by
    rw [mul_pow,hs,ht,div_mul_div_comm,← sq,hz2,div_self (by positivity)]
  exact ⟨s,t,by nlinarith [mul_pos hp hq],h1,h2,existsFlows hc hd hk hp hq hi
    (h1.trans h2.symm)⟩

theorem frame_bound (T : Chart I S Q P C D)
    (hc : ∀ i ∈ I, (C i).Nonempty) (hd : ∀ j ∈ S, (D j).Nonempty)
    (hk : Compatible I S C D) (hC : ∀ i ∈ I, C i ⊆ Q)
    (hL : ∀ i ∈ I, Colored (C i) (Q \ P) S D)
    (hR : ∀ j ∈ S, Colored (D j) (Q \ P) I C)
    (hb : Q.card ≤ P.card) :
    4*(I.card:ℝ)*S.card ≤ (3+2*Real.sqrt 2)*Q.card*P.card := by
  by_cases hi : I.Nonempty
  · by_cases hj : S.Nonempty
    · have hq : 0 < (Q.card:ℝ) := by
        obtain ⟨i,h⟩ := hi
        exact_mod_cast ((hc i h).mono (hC i h)).card_pos
      let z := Real.sqrt ((I.card:ℝ)*S.card)
      have hz : z^2 = (I.card:ℝ)*S.card := Real.sq_sqrt (by positivity)
      rw [mul_assoc, ← hz]
      by_cases hx : (Q.card:ℝ) ≤ z
      · obtain ⟨s,t,hst,h1,h2,⟨F⟩⟩ := transfers hi hj hc hd hk
        exact numeric T F hst hC hL hR h1 h2 hq hx
      · have hqp : (Q.card:ℝ) ≤ P.card := by exact_mod_cast hb
        have hz0 : 0 ≤ z := Real.sqrt_nonneg _
        have hu : z^2 ≤ (Q.card:ℝ)*P.card := by
          nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hqp)]
        calc
          _ ≤ 4*((Q.card:ℝ)*P.card) := by gcongr
          _ ≤ _ := by
            rw [mul_assoc (3 + _)]
            gcongr
            nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    · rw [not_nonempty_iff_eq_empty.mp hj,card_empty,Nat.cast_zero,mul_zero]; positivity
  · rw [not_nonempty_iff_eq_empty.mp hi,card_empty,Nat.cast_zero,mul_zero,zero_mul]; positivity

theorem frame_comparable (T : Chart I S Q P C D)
    (hc : ∀ i ∈ I, (C i).Nonempty) (hd : ∀ j ∈ S, (D j).Nonempty)
    (hk : Compatible I S C D) (hC : ∀ i ∈ I, C i ⊆ Q)
    (hL : ∀ i ∈ I, Colored (C i) (Q \ P) S D)
    (hR : ∀ j ∈ S, Colored (D j) (Q \ P) I C)
    (hb : Q ⊆ P) :
    (I.card:ℝ)*S.card ≤ Q.card*((P.card:ℝ)-Q.card+Real.sqrt ((I.card:ℝ)*S.card)) := by
  have hqp : (Q.card:ℝ) ≤ P.card := by exact_mod_cast card_le_card hb
  have he : 0 ≤ (P.card:ℝ)-Q.card := sub_nonneg.mpr hqp
  by_cases hi : I.Nonempty
  · by_cases hj : S.Nonempty
    · obtain ⟨s,t,hst,h1,h2,⟨F⟩⟩ := transfers hi hj hc hd hk
      let z := Real.sqrt ((I.card:ℝ)*S.card)
      have hz : z^2 = (I.card:ℝ)*S.card := Real.sq_sqrt (by positivity)
      let W j := s * loadAt I C F.a j
      have hW : ∑ j ∈ Q, W j = z := by
        unfold W
        rw [← mul_sum, loadAt_sum hC, sum_congr rfl F.massA, sum_const, nsmul_eq_mul]
        unfold z
        linarith only [h1]
      have h0 : 2*(∑ j ∈ Q, W j^2) ≤ 2*z+2*((P.card:ℝ)-Q.card) := by
        have h := energy T F hst hC hL hR
        rw [card_sdiff_of_subset hb,Nat.cast_sub (card_le_card hb),h1,h2] at h
        simp only [sdiff_eq_empty_iff_subset.mpr hb,inter_empty,sum_empty,zero_pow
          (by decide : (2:ℕ) ≠ 0),sum_const_zero,add_zero] at h
        unfold z W
        linarith only [h]
      have hcau := lineSq Q W (Q.card:ℝ) z
      rw [hW] at hcau
      have hpos : 0 < (Q.card:ℝ) := by
        obtain ⟨i,h⟩ := hi
        exact_mod_cast ((hc i h).mono (hC i h)).card_pos
      apply (mul_le_mul_iff_right₀ hpos).mp
      change (Q.card:ℝ)*((I.card:ℝ)*S.card) ≤ Q.card*(Q.card*((P.card:ℝ)-Q.card+z))
      rw [← hz]
      linarith only [hcau,mul_le_mul_of_nonneg_left h0 (sq_nonneg (Q.card:ℝ))]
    · rw [not_nonempty_iff_eq_empty.mp hj,card_empty,Nat.cast_zero,mul_zero]; positivity
  · rw [not_nonempty_iff_eq_empty.mp hi,card_empty,Nat.cast_zero,zero_mul]; positivity

end Corr
