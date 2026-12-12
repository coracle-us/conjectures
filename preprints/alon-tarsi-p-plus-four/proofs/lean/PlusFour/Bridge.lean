import PlusFour.Marker
import AlonTarsiOrders.Janssen
import AlonTarsiOrders.Pairing

/-!
# The odd-order reduction with one unsigned permutation

The label fixed to the identity is unsigned. Labels 1 through k are the
derangements, while label 0 comes from expanding the determinant.
-/

set_option autoImplicit false

namespace PlusFour

open Finset Equiv Polynomial AlonTarsiOrders WeightedPermanent DeterminantFormula LatinSquare
open scoped Nat

variable {k n p : ℕ}

open Classical in
/-- Row-column sign difference for unipotent squares with first row fixed. -/
noncomputable def AT (n : ℕ) [NeZero n] : ℤ :=
  ∑ L : {L : Fin n → Fin n → Fin n // IsLatin L ∧ (∀ i, L i i = 0) ∧ ∀ j, L 0 j = j},
    (∏ i, ((Perm.sign (rowPerm L.2.1 i) : ℤˣ) : ℤ)) *
      ∏ j, ((Perm.sign (colPerm L.2.1 j) : ℤˣ) : ℤ)

theorem AT_eq (n : ℕ) [NeZero n] :
    AT n = (-1 : ℤ) ^ (n * (n-1) / 2) * unipotentSignedCount n := by
  unfold AT unipotentSignedCount
  rw [mul_sum]
  exact sum_congr rfl fun L _ => rowColSign_eq L.2.1

/-- Insert the value of the fixed permutation as label 1. -/
def insertId {α : Type} (v : α) (r : Fin (k+1) → α) : Fin (k+2) → α :=
  Fin.cons (r 0) (Fin.cons v (fun i : Fin k => r i.succ))

/-- The signed auxiliary count B. There are k+1 signed labels. The identity
used by Section 7.1 of the upstream paper has already been fixed. -/
noncomputable def B (k n : ℕ) : ℤ :=
  ∑ π : Fin (k+1) → Perm (Fin n),
    (∏ v, if RowCond (insertId v (fun i => π i v)) then (1 : ℤ) else 0) *
      ∏ i, sgnW (π i)

lemma row_cons (π : Perm (Fin n)) (σ : Fin k → Perm (Fin n)) :
    (∀ v : Fin n, RowCond (insertId v
      (fun i => (Fin.cons π σ : Fin (k+1) → Perm (Fin n)) i v))) ↔
      LayerRowCond π (Fin.cons 1 σ) := by
  have h : ∀ v : Fin n,
      (fun i : Fin (k+1) => insertId v
        (fun i => (Fin.cons π σ : Fin (k+1) → Perm (Fin n)) i v) i.succ) =
      (fun i => (Fin.cons 1 σ : Fin (k+1) → Perm (Fin n)) i v) := by
    intro v
    funext j
    induction j using Fin.cases <;> simp [insertId]
  simp only [RowCond, LayerRowCond, forall_and]
  apply and_congr
  · exact forall_congr' fun v => by rw [h]
  · refine forall_congr' fun v => ?_
    refine exists_congr fun j => ?_
    rw [show insertId v (fun i => (Fin.cons π σ : Fin (k+1) → Perm (Fin n)) i v) j.succ =
        (Fin.cons 1 σ : Fin (k+1) → Perm (Fin n)) j v from congrFun (h v) j]
    simp [insertId]

lemma B_eq_layer (k n : ℕ) :
    B k n = ∑ σ ∈ univ.filter (fun σ : Fin k → Perm (Fin n) => IsFullLayerTuple σ),
      (∏ i, sgnW (σ i)) * (layerMatrix (1 : ℤ) σ).det := by
  unfold B
  rw [← (Fin.consEquiv fun _ => Perm (Fin n)).sum_comp, Fintype.sum_prod_type, sum_comm,
    sum_filter]
  refine sum_congr rfl fun σ _ => ?_
  by_cases h : IsFullLayerTuple σ
  · rw [ite_eq_left h, fl_det_layer h, mul_sum]
    refine sum_congr rfl fun π _ => ?_
    have he : Fin.consEquiv (fun _ => Perm (Fin n)) (π, σ) = Fin.cons π σ := rfl
    rw [he, Fintype.prod_boole, Fin.prod_univ_succ (fun i =>
      sgnW ((Fin.cons π σ : Fin (k+1) → Perm (Fin n)) i))]
    simp only [row_cons, LayerRowCond, (fl_cons_rowInj_iff σ).mpr h, implies_true, true_and,
      Fin.cons_zero, Fin.cons_succ]
    ring
  · rw [ite_eq_right h]
    refine sum_eq_zero fun π _ => ?_
    have he : Fin.consEquiv (fun _ => Perm (Fin n)) (π, σ) = Fin.cons π σ := rfl
    rw [he, Fintype.prod_boole, ite_eq_right, zero_mul]
    exact fun heq => h ((fl_cons_rowInj_iff σ).mp ((row_cons π σ).mp heq).1)

theorem fullLayer_B (k n : ℕ) :
    (fullLayerPoly k n).eval 1 = (-1 : ℤ)^(n*k) * B k n := by
  rw [fullLayerPoly_eval, B_eq_layer, mul_sum]
  refine sum_congr rfl fun σ hσ => ?_
  have h := (mem_filter.mp hσ).2
  rw [prod_congr rfl fun i _ => fl_neg_one_pow_cycleType (σ i) (h.1 i), prod_mul_distrib,
    prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_assoc]

/-- Integer form, valid without division. -/
theorem reduction (hp : p.Prime) [NeZero n] (hn : n = p+k+1) (hk : 2 ≤ k)
    (ho : Odd n) :
    (n:ℤ)^2 * (k ! : ℤ) * unipotentSignedCount n ≡
      ((p-1)! : ℤ)^(n-1) * B k n [ZMOD (p:ℤ)^2] := by
  have : Fact p.Prime := ⟨hp⟩
  have hn' : n = p + (k+1) := by omega
  have he : Even (n-1) := by obtain ⟨u,hu⟩ := ho; exact ⟨u, by omega⟩
  have h0 := (unipotentSignedCount_modEq p hn' (by omega)).1
  rw [he.neg_one_pow, one_mul, show 1 - ((k+1 : ℕ):ℤ) = -(k:ℤ) by push_cast; ring] at h0
  have h := ladderPoly_fullLayer_modEq_of_eq hp hn
  have h1 := marker_modEq hp hn hk
  rw [fullLayer_B] at h1
  apply (h0.mul_left _).trans
  apply h.trans
  have hs : (-1:ℤ)^k * (-1:ℤ)^(n*k) = 1 := by
    rw [← pow_add, ← one_add_mul, ((odd_one.add_odd ho).mul_right k).neg_one_pow]
  apply (h1.mul_left _).trans
  have heq : (-1:ℤ)^k * ((p-1)! : ℤ)^(n-1) * ((-1:ℤ)^(n*k) * B k n) =
      ((p-1)! : ℤ)^(n-1) * B k n := by
    linear_combination ((p-1)! : ℤ)^(n-1) * B k n * hs
  rw [heq]

/-- Multiplying by a multiple of p turns a congruence modulo p into one modulo p². -/
lemma precision {a b c p : ℤ} (h : a ≡ b [ZMOD p]) (hc : p ∣ c) :
    a*c ≡ b*c [ZMOD p^2] := by
  obtain ⟨d, rfl⟩ := hc
  rw [sq, mul_left_comm a, mul_left_comm b]
  exact (h.mul_right d).mul_left'

/-- A form of the auxiliary count criterion without any quotients mod p. -/
theorem odd_digit (hp : p.Prime) [NeZero n] (hn : n = p+k+1) (hk : 2 ≤ k)
    (ho : Odd n) :
    ((k:ℤ)+1)^2 * (k ! : ℤ) * AT n ≡
      (-1:ℤ)^(n*(n-1)/2) * B k n [ZMOD (p:ℤ)^2] := by
  have : Fact p.Prime := ⟨hp⟩
  have hpred : Even (n-1) := by obtain ⟨u,hu⟩ := ho; exact ⟨u, by omega⟩
  have hu := dvd_unipotentSignedCount p (show n = p + (k+1) by omega) (by omega)
  have hw : ((p-1)! : ℤ)^(n-1) ≡ 1 [ZMOD (p:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [ZMod.wilsons_lemma, hpred.neg_one_pow]
  have hr := reduction hp hn hk ho
  have hb : (p:ℤ) ∣ B k n := by
    have h := (hr.of_dvd (dvd_pow_self (p:ℤ) two_ne_zero)).trans (hw.mul_right _)
    rw [one_mul] at h
    exact h.dvd_iff.mp (dvd_mul_of_dvd_right hu _)
  have hnk : (k:ℤ)+1 ≡ (n:ℤ) [ZMOD (p:ℤ)] := by
    rw [Int.modEq_iff_dvd, hn]
    exact ⟨1, by push_cast; ring⟩
  have hh := (precision ((hnk.pow 2).mul_right (k ! : ℤ)) hu).trans
    (hr.trans (precision hw hb))
  rw [one_mul] at hh
  rw [AT_eq, mul_left_comm]
  exact hh.mul_left _

/-- The case k = 3. The variables in B correspond to four signed permutations. -/
theorem four_digit (hp : p.Prime) (h5 : 5 ≤ p) :
    96 * AT (p+4) ≡ (-1:ℤ)^((p+4)*(p+3)/2) * B 3 (p+4) [ZMOD (p:ℤ)^2] := by
  have ho : Odd (p+4) := (hp.odd_of_ne_two (by omega)).add_even (by decide)
  have h := odd_digit (k := 3) hp (n := p+4) rfl (by decide) ho
  rw [show (((3:ℕ):ℤ)+1)^2 * ((3:ℕ) ! : ℤ) = 96 by decide] at h
  exact h

/-- A verified nonzero residue for B suffices for this order. -/
theorem four_nonzero (hp : p.Prime) (h5 : 5 ≤ p) (hB : ¬ (p:ℤ)^2 ∣ B 3 (p+4)) :
    AT (p+4) ≠ 0 := by
  intro hz
  have he := (four_digit hp h5).dvd_iff.mp (by rw [hz, mul_zero]; exact dvd_zero _)
  apply hB
  have he' := dvd_mul_of_dvd_right he ((-1:ℤ)^((p+4)*(p+3)/2))
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at he'
  exact he'

/-- The divisibility part of the question at 2p-1 follows directly from the
published general Lucas reduction. -/
theorem two_mul_sub_one_dvd (hp : p.Prime) (h3 : 3 ≤ p) [NeZero (2*p-1)] :
    (p:ℤ) ∣ AT (2*p-1) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [AT_eq]
  exact dvd_mul_of_dvd_right
    (dvd_unipotentSignedCount p (show 2*p-1 = p+(p-1) by omega) (by omega)) _

end PlusFour
