/-
  AdditiveSub.Duality
  Theorem 5: Pure periodicity of both Wall (from x = 0) and Sink (from y = 1)
  with exact period p(m, delta), complete proof of the Bhagat–Larsson–Manabe–Yamashita
  Additive Sink–Wall Duality Conjecture (arXiv:2601.18715v3, eq:conj) for ALL m, delta >= 1,
  corrected Section 3 nimber-2 partition W_2, and formal counterexamples to Section 3 typos.
-/

import AdditiveSub.WinningWaysFormula

namespace AdditiveSub

/-! ## Period Bounds and Tail Exclusion -/

private theorem gcd_pos_left {a b : Nat} (ha : 0 < a) : 0 < Nat.gcd a b :=
  Nat.pos_of_ne_zero (fun h0 => by
    have h := Nat.gcd_dvd_left a b
    rw [h0] at h
    exact Nat.ne_of_gt ha (Nat.eq_zero_of_zero_dvd h))

theorem pPeriod_ge_s3_add_one (hm : 0 < m) (hdel : 0 < delta) :
    2 * m + delta + 1 ≤ pPeriod m delta := by
  unfold pPeriod
  dsimp only
  split
  · omega
  · rename_i hdm
    have hg_pos : 0 < Nat.gcd m (delta % (2 * m)) := gcd_pos_left hm
    have hg_m : Nat.gcd m (delta % (2 * m)) ∣ m := Nat.gcd_dvd_left m _
    have hg_le : Nat.gcd m (delta % (2 * m)) ≤ m := Nat.le_of_dvd hm hg_m
    have hMpos : 0 < m / Nat.gcd m (delta % (2 * m)) := Nat.div_pos hg_le hg_pos
    have hM_mul : (m / Nat.gcd m (delta % (2 * m))) * Nat.gcd m (delta % (2 * m)) = m :=
      Nat.div_mul_cancel hg_m
    have hp_eq :
        (m * (m + 2 * delta + delta % (2 * m))) / Nat.gcd m (delta % (2 * m)) =
          (m / Nat.gcd m (delta % (2 * m))) * (m + 2 * delta + delta % (2 * m)) := by
      apply Nat.div_eq_of_eq_mul_right hg_pos
      calc m * (m + 2 * delta + delta % (2 * m))
          = ((m / Nat.gcd m (delta % (2 * m))) * Nat.gcd m (delta % (2 * m))) *
              (m + 2 * delta + delta % (2 * m)) := by rw [hM_mul]
        _ = Nat.gcd m (delta % (2 * m)) *
              ((m / Nat.gcd m (delta % (2 * m))) * (m + 2 * delta + delta % (2 * m))) := by ac_rfl
    rw [hp_eq]
    have h1 : m + 2 * delta + delta % (2 * m) ≤
        (m / Nat.gcd m (delta % (2 * m))) * (m + 2 * delta + delta % (2 * m)) := by
      calc m + 2 * delta + delta % (2 * m)
          = 1 * (m + 2 * delta + delta % (2 * m)) := (Nat.one_mul _).symm
        _ ≤ (m / Nat.gcd m (delta % (2 * m))) * (m + 2 * delta + delta % (2 * m)) :=
            Nat.mul_le_mul_right _ hMpos
    omega

theorem pPeriod_pos (hm : 0 < m) (hdel : 0 < delta) : 0 < pPeriod m delta := by
  have := pPeriod_ge_s3_add_one hm hdel
  omega

theorem wSeq_zero (m delta : Nat) : wSeq m delta 0 = 0 := by
  unfold wSeq
  simp

theorem wSeq_pred_nPeriod (hm : 0 < m) (delta : Nat) :
    wSeq m delta (nPeriod m delta - 1) = pPeriod m delta - (2 * m + delta) - 1 := by
  have hNpos := nPeriod_pos hm delta
  have hpal := wSeq_palindromic hm delta 0 hNpos
  simp only [Nat.sub_zero, wSeq_zero, Nat.zero_add] at hpal
  exact hpal

theorem wSeq_ne_in_tail (hm : 0 < m) (hdel : 0 < delta) {z : Nat}
    (hlo : pPeriod m delta - (2 * m + delta) ≤ z) (hhi : z < pPeriod m delta) (n : Nat) :
    wSeq m delta n ≠ z := by
  intro heq
  have hp_ge := pPeriod_ge_s3_add_one hm hdel
  by_cases hn : n < nPeriod m delta
  · have hle : n ≤ nPeriod m delta - 1 := by omega
    have hw_le : wSeq m delta n ≤ wSeq m delta (nPeriod m delta - 1) := wSeq_mono hm delta hle
    rw [wSeq_pred_nPeriod hm delta] at hw_le
    omega
  · have hle : nPeriod m delta ≤ n := by omega
    have hw_ge : wSeq m delta (nPeriod m delta) ≤ wSeq m delta n := wSeq_mono hm delta hle
    rw [wSeq_at_nPeriod hm delta] at hw_ge
    omega

theorem vWall_ne_zero_in_tail (hm : 0 < m) (hdel : 0 < delta) {z : Nat}
    (hlo : pPeriod m delta - (2 * m + delta) ≤ z) (hhi : z < pPeriod m delta) :
    vWall m (m + delta) z ≠ 0 := by
  intro hv0
  obtain ⟨n, hn⟩ := (vWall_eq_zero_iff_mem_wSeq hm hdel z).1 hv0
  exact wSeq_ne_in_tail hm hdel hlo hhi n hn

/-! ## Pure Periodicity of Wall (from x = 0) and Sink (from y = 1) -/

theorem vWall_eq_zero_add_pPeriod (hm : 0 < m) (hdel : 0 < delta) (x : Nat) :
    vWall m (m + delta) (x + pPeriod m delta) = 0 ↔ vWall m (m + delta) x = 0 := by
  rw [vWall_eq_zero_iff_mem_wSeq hm hdel, vWall_eq_zero_iff_mem_wSeq hm hdel]
  constructor
  · rintro ⟨k, hk⟩
    have hNk : nPeriod m delta ≤ k := by
      by_cases hlt : k < nPeriod m delta
      · exfalso
        have hmono := wSeq_strictMono hm delta hlt
        rw [wSeq_at_nPeriod hm delta, hk] at hmono
        omega
      · omega
    refine ⟨k - nPeriod m delta, ?_⟩
    have hsum : k = (k - nPeriod m delta) + nPeriod m delta := by omega
    have hadd := wSeq_add_nPeriod hm delta (k - nPeriod m delta)
    rw [← hsum] at hadd
    omega
  · rintro ⟨n, hn⟩
    refine ⟨n + nPeriod m delta, ?_⟩
    rw [wSeq_add_nPeriod hm delta n, hn]

theorem vWall_periodic (hm : 0 < m) (hdel : 0 < delta) (x : Nat) :
    vWall m (m + delta) (x + pPeriod m delta) = vWall m (m + delta) x := by
  have hs1 : 0 < m := hm
  have hs2 : 0 < m + delta := by omega
  have hlt : m < m + delta := by omega
  have hp_ge := pPeriod_ge_s3_add_one hm hdel
  have heq0 : vWall m (m + delta) (x + pPeriod m delta) = 0 ↔ vWall m (m + delta) x = 0 :=
    vWall_eq_zero_add_pPeriod hm hdel x
  have heq1 : vWall m (m + delta) (x + pPeriod m delta) = 1 ↔ vWall m (m + delta) x = 1 := by
    rw [vWall_eq_one_iff hs1 hs2 hlt, vWall_eq_one_iff hs1 hs2 hlt]
    constructor
    · rintro ⟨_, hv⟩
      by_cases hmx : m ≤ x
      · refine ⟨hmx, ?_⟩
        have hsub : x + pPeriod m delta - m = (x - m) + pPeriod m delta := by omega
        rw [hsub, vWall_eq_zero_add_pPeriod hm hdel] at hv
        exact hv
      · exfalso
        exact vWall_ne_zero_in_tail hm hdel (by omega) (by omega) hv
    · rintro ⟨hmx, hv⟩
      refine ⟨by omega, ?_⟩
      have hsub : x + pPeriod m delta - m = (x - m) + pPeriod m delta := by omega
      rw [hsub, vWall_eq_zero_add_pPeriod hm hdel]
      exact hv
  have heq2 : vWall m (m + delta) (x + pPeriod m delta) = 2 ↔ vWall m (m + delta) x = 2 := by
    rw [vWall_eq_two_iff hs1 hs2 hlt, vWall_eq_two_iff hs1 hs2 hlt]
    have hadd : x + pPeriod m delta + (m + delta) = (x + (m + delta)) + pPeriod m delta := by omega
    rw [hadd]
    exact vWall_eq_zero_add_pPeriod hm hdel (x + (m + delta))
  have hltL := vWall_lt_four hs1 hs2 (x + pPeriod m delta)
  have hltR := vWall_lt_four hs1 hs2 x
  omega

theorem vWall_add_mul_pPeriod (hm : 0 < m) (hdel : 0 < delta) (x k : Nat) :
    vWall m (m + delta) (x + k * pPeriod m delta) = vWall m (m + delta) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : x + (k + 1) * pPeriod m delta = (x + k * pPeriod m delta) + pPeriod m delta := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hadd, vWall_periodic hm hdel, ih]

theorem vWall_mod_pPeriod (hm : 0 < m) (hdel : 0 < delta) (x : Nat) :
    vWall m (m + delta) x = vWall m (m + delta) (x % pPeriod m delta) := by
  have hdiv := Nat.div_add_mod x (pPeriod m delta)
  have hadd : x = x % pPeriod m delta + (x / pPeriod m delta) * pPeriod m delta := by
    have : pPeriod m delta * (x / pPeriod m delta) = (x / pPeriod m delta) * pPeriod m delta :=
      Nat.mul_comm _ _
    omega
  calc vWall m (m + delta) x
      = vWall m (m + delta) (x % pPeriod m delta + (x / pPeriod m delta) * pPeriod m delta) :=
        congrArg (vWall m (m + delta)) hadd
    _ = vWall m (m + delta) (x % pPeriod m delta) :=
        vWall_add_mul_pPeriod hm hdel (x % pPeriod m delta) (x / pPeriod m delta)

theorem vSink_periodic (hm : 0 < m) (hdel : 0 < delta) (y : Nat) (hy : 0 < y) :
    vSink m (m + delta) (y + pPeriod m delta) = vSink m (m + delta) y := by
  have hs1 : 0 < m := hm
  have hs2 : 0 < m + delta := by omega
  have hlt : m < m + delta := by omega
  have hp_ge := pPeriod_ge_s3_add_one hm hdel
  have hyp : 0 < y + pPeriod m delta := by omega
  have hs3_eq : m + (m + delta) = 2 * m + delta := by omega
  have heq0 : vSink m (m + delta) (y + pPeriod m delta) = 0 ↔ vSink m (m + delta) y = 0 := by
    rw [vSink_eq_zero_iff hs1 hs2 _ hyp, vSink_eq_zero_iff hs1 hs2 y hy, hs3_eq]
    constructor
    · rintro ⟨_, hv⟩
      by_cases hy_big : 2 * m + delta + 1 ≤ y
      · refine ⟨hy_big, ?_⟩
        have hsub : y + pPeriod m delta - (2 * m + delta) - 1 =
            (y - (2 * m + delta) - 1) + pPeriod m delta := by omega
        rw [hsub, vWall_eq_zero_add_pPeriod hm hdel] at hv
        exact hv
      · exfalso
        exact vWall_ne_zero_in_tail hm hdel (by omega) (by omega) hv
    · rintro ⟨hy_big, hv⟩
      refine ⟨by omega, ?_⟩
      have hsub : y + pPeriod m delta - (2 * m + delta) - 1 =
          (y - (2 * m + delta) - 1) + pPeriod m delta := by omega
      rw [hsub, vWall_eq_zero_add_pPeriod hm hdel]
      exact hv
  have heq1 : vSink m (m + delta) (y + pPeriod m delta) = 1 ↔ vSink m (m + delta) y = 1 := by
    rw [vSink_eq_one_iff hs1 hs2 _ hyp, vSink_eq_one_iff hs1 hs2 y hy]
    have hsub : y + pPeriod m delta - 1 = (y - 1) + pPeriod m delta := by omega
    rw [hsub]
    exact vWall_eq_zero_add_pPeriod hm hdel (y - 1)
  have heq2 : vSink m (m + delta) (y + pPeriod m delta) = 2 ↔ vSink m (m + delta) y = 2 := by
    rw [vSink_eq_two_iff hs1 hs2 hlt _ hyp, vSink_eq_two_iff hs1 hs2 hlt y hy]
    constructor
    · rintro ⟨_, hv⟩
      by_cases hy_big : m + 1 ≤ y
      · refine ⟨hy_big, ?_⟩
        have hsub : y + pPeriod m delta - m - 1 = (y - m - 1) + pPeriod m delta := by omega
        rw [hsub, vWall_eq_zero_add_pPeriod hm hdel] at hv
        exact hv
      · exfalso
        exact vWall_ne_zero_in_tail hm hdel (by omega) (by omega) hv
    · rintro ⟨hy_big, hv⟩
      refine ⟨by omega, ?_⟩
      have hsub : y + pPeriod m delta - m - 1 = (y - m - 1) + pPeriod m delta := by omega
      rw [hsub, vWall_eq_zero_add_pPeriod hm hdel]
      exact hv
  have hltL := vSink_lt_four m (m + delta) (y + pPeriod m delta)
  have hltR := vSink_lt_four m (m + delta) y
  omega

theorem vSink_add_mul_pPeriod (hm : 0 < m) (hdel : 0 < delta) (y : Nat) (hy : 0 < y) (k : Nat) :
    vSink m (m + delta) (y + k * pPeriod m delta) = vSink m (m + delta) y := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : y + (k + 1) * pPeriod m delta = (y + k * pPeriod m delta) + pPeriod m delta := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    have hyk : 0 < y + k * pPeriod m delta := by omega
    rw [hadd, vSink_periodic hm hdel _ hyk, ih]

/-! ## Palindromic Reflection & Full Sink–Wall Duality (`eq:conj`) -/

private theorem vWall_eq_zero_mirror_imp (hm : 0 < m) (hdel : 0 < delta) (r : Nat)
    (hr : r ≤ pPeriod m delta - (2 * m + delta) - 1)
    (hv : vWall m (m + delta) r = 0) :
    vWall m (m + delta) (pPeriod m delta - (2 * m + delta) - 1 - r) = 0 := by
  obtain ⟨n, hn⟩ := (vWall_eq_zero_iff_mem_wSeq hm hdel r).1 hv
  have hp_ge := pPeriod_ge_s3_add_one hm hdel
  have hn_lt : n < nPeriod m delta := by
    by_cases hge : nPeriod m delta ≤ n
    · exfalso
      have hmono := wSeq_mono hm delta hge
      rw [wSeq_at_nPeriod hm delta, hn] at hmono
      omega
    · omega
  have hpal := wSeq_palindromic hm delta n hn_lt
  rw [vWall_eq_zero_iff_mem_wSeq hm hdel]
  refine ⟨nPeriod m delta - 1 - n, ?_⟩
  omega

theorem vWall_eq_zero_mirror (hm : 0 < m) (hdel : 0 < delta) (r : Nat)
    (hr : r ≤ pPeriod m delta - (2 * m + delta) - 1) :
    vWall m (m + delta) r = 0 ↔
      vWall m (m + delta) (pPeriod m delta - (2 * m + delta) - 1 - r) = 0 := by
  constructor
  · exact vWall_eq_zero_mirror_imp hm hdel r hr
  · intro hv
    have hsym := vWall_eq_zero_mirror_imp hm hdel (pPeriod m delta - (2 * m + delta) - 1 - r) (by omega) hv
    have heq : pPeriod m delta - (2 * m + delta) - 1 - (pPeriod m delta - (2 * m + delta) - 1 - r) = r := by
      omega
    rw [heq] at hsym
    exact hsym

theorem vWall_eq_zero_of_sum_mod_eq_B (hm : 0 < m) (hdel : 0 < delta) (a b : Nat)
    (hsum : (a + b) % pPeriod m delta = pPeriod m delta - (2 * m + delta) - 1) :
    vWall m (m + delta) a = 0 ↔ vWall m (m + delta) b = 0 := by
  rw [vWall_mod_pPeriod hm hdel a, vWall_mod_pPeriod hm hdel b]
  have hp_ge := pPeriod_ge_s3_add_one hm hdel
  have hp : 0 < pPeriod m delta := by omega
  have ha' : a % pPeriod m delta < pPeriod m delta := Nat.mod_lt a hp
  have hb' : b % pPeriod m delta < pPeriod m delta := Nat.mod_lt b hp
  have hmod : (a % pPeriod m delta + b % pPeriod m delta) % pPeriod m delta =
      pPeriod m delta - (2 * m + delta) - 1 := by
    rw [← Nat.add_mod a b (pPeriod m delta)]
    exact hsum
  by_cases hlt : a % pPeriod m delta + b % pPeriod m delta < pPeriod m delta
  · rw [Nat.mod_eq_of_lt hlt] at hmod
    have hr : a % pPeriod m delta ≤ pPeriod m delta - (2 * m + delta) - 1 := by omega
    have hbm : b % pPeriod m delta = pPeriod m delta - (2 * m + delta) - 1 - a % pPeriod m delta := by
      omega
    rw [hbm]
    exact vWall_eq_zero_mirror hm hdel (a % pPeriod m delta) hr
  · have hge : pPeriod m delta ≤ a % pPeriod m delta + b % pPeriod m delta := by omega
    have hdiv : (a % pPeriod m delta + b % pPeriod m delta) / pPeriod m delta = 1 := by
      rw [div_eq_iff_bounds hp]
      constructor <;> omega
    have hdm := Nat.div_add_mod (a % pPeriod m delta + b % pPeriod m delta) (pPeriod m delta)
    rw [hdiv, Nat.mul_one, hmod] at hdm
    have hna := vWall_ne_zero_in_tail hm hdel (z := a % pPeriod m delta) (by omega) ha'
    have hnb := vWall_ne_zero_in_tail hm hdel (z := b % pPeriod m delta) (by omega) hb'
    exact ⟨fun ha0 => absurd ha0 hna, fun hb0 => absurd hb0 hnb⟩

private theorem add_mod_eq_B_of_cong (hm : 0 < m) (hdel : 0 < delta) (A C x y : Nat)
    (hcong : (x + y + (m + delta)) % pPeriod m delta = 0)
    (hsum : A + C = x + y + (m + delta) + (pPeriod m delta - (2 * m + delta) - 1)) :
    (A + C) % pPeriod m delta = pPeriod m delta - (2 * m + delta) - 1 := by
  have hp_ge := pPeriod_ge_s3_add_one hm hdel
  have hB_lt : pPeriod m delta - (2 * m + delta) - 1 < pPeriod m delta := by omega
  rw [hsum, Nat.add_mod, hcong, Nat.zero_add, Nat.mod_mod]
  exact Nat.mod_eq_of_lt hB_lt

theorem duality_rel (hm : 0 < m) (hdel : 0 < delta) (x y : Nat) (hy : 0 < y)
    (hcong : (x + y + (m + delta)) % pPeriod m delta = 0) :
    vWall m (m + delta) x = sigma (vSink m (m + delta) y) := by
  have hs1 : 0 < m := hm
  have hs2 : 0 < m + delta := by omega
  have hlt : m < m + delta := by omega
  have hp_ge := pPeriod_ge_s3_add_one hm hdel
  have hs3_eq : m + (m + delta) = 2 * m + delta := by omega
  have heq0 : vWall m (m + delta) x = 0 ↔ vSink m (m + delta) y = 2 := by
    rw [← vSink_periodic hm hdel y hy, vSink_eq_two_iff hs1 hs2 hlt _ (by omega)]
    have hbig : m + 1 ≤ y + pPeriod m delta := by omega
    have hm0 : (x + (y + pPeriod m delta - m - 1)) % pPeriod m delta =
        pPeriod m delta - (2 * m + delta) - 1 :=
      add_mod_eq_B_of_cong hm hdel x (y + pPeriod m delta - m - 1) x y hcong (by omega)
    have hiff := vWall_eq_zero_of_sum_mod_eq_B hm hdel x (y + pPeriod m delta - m - 1) hm0
    constructor
    · intro hwx; exact ⟨hbig, hiff.1 hwx⟩
    · rintro ⟨_, hwy⟩; exact hiff.2 hwy
  have heq1 : vWall m (m + delta) x = 1 ↔ vSink m (m + delta) y = 1 := by
    rw [← vWall_periodic hm hdel x, vWall_eq_one_iff hs1 hs2 hlt, vSink_eq_one_iff hs1 hs2 y hy]
    have hbig : m ≤ x + pPeriod m delta := by omega
    have hm1 : ((x + pPeriod m delta - m) + (y - 1)) % pPeriod m delta =
        pPeriod m delta - (2 * m + delta) - 1 :=
      add_mod_eq_B_of_cong hm hdel (x + pPeriod m delta - m) (y - 1) x y hcong (by omega)
    have hiff := vWall_eq_zero_of_sum_mod_eq_B hm hdel (x + pPeriod m delta - m) (y - 1) hm1
    constructor
    · rintro ⟨_, hwx⟩; exact hiff.1 hwx
    · intro hwy; exact ⟨hbig, hiff.2 hwy⟩
  have heq2 : vWall m (m + delta) x = 2 ↔ vSink m (m + delta) y = 0 := by
    rw [vWall_eq_two_iff hs1 hs2 hlt, ← vSink_periodic hm hdel y hy,
      vSink_eq_zero_iff hs1 hs2 _ (by omega), hs3_eq]
    have hbig : 2 * m + delta + 1 ≤ y + pPeriod m delta := by omega
    have hm2 : ((x + (m + delta)) + (y + pPeriod m delta - (2 * m + delta) - 1)) % pPeriod m delta =
        pPeriod m delta - (2 * m + delta) - 1 :=
      add_mod_eq_B_of_cong hm hdel (x + (m + delta))
        (y + pPeriod m delta - (2 * m + delta) - 1) x y hcong (by omega)
    have hiff := vWall_eq_zero_of_sum_mod_eq_B hm hdel (x + (m + delta))
      (y + pPeriod m delta - (2 * m + delta) - 1) hm2
    constructor
    · intro hwx; exact ⟨hbig, hiff.1 hwx⟩
    · rintro ⟨_, hwy⟩; exact hiff.2 hwy
  have hltW := vWall_lt_four hs1 hs2 x
  have hltS := vSink_lt_four m (m + delta) y
  by_cases hw0 : vWall m (m + delta) x = 0
  · rw [hw0, heq0.1 hw0]; rfl
  · by_cases hw1 : vWall m (m + delta) x = 1
    · rw [hw1, heq1.1 hw1]; rfl
    · by_cases hw2 : vWall m (m + delta) x = 2
      · rw [hw2, heq2.1 hw2]; rfl
      · have hw3 : vWall m (m + delta) x = 3 := by omega
        have hs0 : vSink m (m + delta) y ≠ 0 := fun h => hw2 (heq2.2 h)
        have hs1' : vSink m (m + delta) y ≠ 1 := fun h => hw1 (heq1.2 h)
        have hs2' : vSink m (m + delta) y ≠ 2 := fun h => hw0 (heq0.2 h)
        have hs3 : vSink m (m + delta) y = 3 := by omega
        rw [hw3, hs3]; rfl

/-- Complete resolution of Conjecture `eq:conj` (arXiv:2601.18715v3) for all `m, delta >= 1`
    and all `x : Nat`. Note `p - (x + s2) % p` lies in `{1, ..., p}`, representing `[-s2 - x]_p`
    in the purely periodic Sink domain `[1, p]`. -/
theorem duality_eq_conj (hm : 0 < m) (hdel : 0 < delta) (x : Nat) :
    vWall m (m + delta) x =
      sigma (vSink m (m + delta) (pPeriod m delta - (x + (m + delta)) % pPeriod m delta)) := by
  have hp := pPeriod_pos hm hdel
  have hrem_lt : (x + (m + delta)) % pPeriod m delta < pPeriod m delta := Nat.mod_lt _ hp
  have hy : 0 < pPeriod m delta - (x + (m + delta)) % pPeriod m delta := by omega
  have hcong : (x + (pPeriod m delta - (x + (m + delta)) % pPeriod m delta) + (m + delta)) %
      pPeriod m delta = 0 := by
    have hdm := Nat.div_add_mod (x + (m + delta)) (pPeriod m delta)
    have heq : x + (pPeriod m delta - (x + (m + delta)) % pPeriod m delta) + (m + delta) =
        ((x + (m + delta)) / pPeriod m delta + 1) * pPeriod m delta := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (pPeriod m delta)]
      omega
    rw [heq, Nat.mul_mod_left]
  exact duality_rel hm hdel x (pPeriod m delta - (x + (m + delta)) % pPeriod m delta) hy hcong

/-- Dual formulation expressing `vSink m (m + delta) y` in terms of `sigma (vWall m (m + delta) _)`,
    for all `y >= 1`. -/
theorem duality_eq_conj_inv (hm : 0 < m) (hdel : 0 < delta) (y : Nat) (hy : 0 < y) :
    vSink m (m + delta) y =
      sigma (vWall m (m + delta) ((pPeriod m delta - (y + (m + delta)) % pPeriod m delta) % pPeriod m delta)) := by
  have hp := pPeriod_pos hm hdel
  have hrem_lt : (y + (m + delta)) % pPeriod m delta < pPeriod m delta := Nat.mod_lt _ hp
  have hcong :
      ((pPeriod m delta - (y + (m + delta)) % pPeriod m delta) % pPeriod m delta + y + (m + delta)) %
        pPeriod m delta = 0 := by
    have hdm := Nat.div_add_mod (y + (m + delta)) (pPeriod m delta)
    have heq1 : ((pPeriod m delta - (y + (m + delta)) % pPeriod m delta) % pPeriod m delta + y + (m + delta)) %
        pPeriod m delta =
        ((pPeriod m delta - (y + (m + delta)) % pPeriod m delta) + (y + (m + delta))) % pPeriod m delta := by
      rw [Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have heq2 : (pPeriod m delta - (y + (m + delta)) % pPeriod m delta) + (y + (m + delta)) =
        ((y + (m + delta)) / pPeriod m delta + 1) * pPeriod m delta := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (pPeriod m delta)]
      omega
    rw [heq1, heq2, Nat.mul_mod_left]
  have hrel := duality_rel hm hdel
    ((pPeriod m delta - (y + (m + delta)) % pPeriod m delta) % pPeriod m delta) y hy hcong
  calc vSink m (m + delta) y
      = sigma (sigma (vSink m (m + delta) y)) := (sigma_invol _).symm
    _ = sigma (vWall m (m + delta) ((pPeriod m delta - (y + (m + delta)) % pPeriod m delta) % pPeriod m delta)) := by
        rw [hrel]

/-! ## Corrected Section 3 Nimber-2 Classification & Refutation of Section 3 Typos -/

/-- Exact closed-form membership criterion for Wall nimber 2 (`W_2 = {w_n - s_2 : w_n >= s_2}`),
    correcting the typo in Section 3 (`sec:final`) of `arXiv:2601.18715v3`. -/
theorem vWall_eq_two_iff_mem_wSeq (hm : 0 < m) (hdel : 0 < delta) (x : Nat) :
    vWall m (m + delta) x = 2 ↔ ∃ n, wSeq m delta n = x + (m + delta) := by
  have hs1 : 0 < m := hm
  have hs2 : 0 < m + delta := by omega
  have hlt : m < m + delta := by omega
  rw [vWall_eq_two_iff hs1 hs2 hlt x, vWall_eq_zero_iff_mem_wSeq hm hdel (x + (m + delta))]

private theorem wSeq_2_3_ne_of_between {n a b z : Nat} (hlt_a : a < z) (hlt_b : z < b)
    (hba : ∀ k, k ≤ n → wSeq 2 3 k ≤ a) (hab : ∀ k, n + 1 ≤ k → b ≤ wSeq 2 3 k) :
    ∀ k, wSeq 2 3 k ≠ z := by
  intro k heq
  by_cases hk : k ≤ n
  · have := hba k hk; omega
  · have := hab k (by omega); omega

/-- Counterexample refuting the Section 3 typo `W_2 = {[-w_n - s_1]_p + kp}` at `S = {2, 5, 7}`
    (`m = 2, delta = 3, p = 22, s_1 = 2, w_0 = 0`): position `20 = [-0 - 2]_22` has Wall nimber `3 != 2`. -/
theorem sec3_W2_typo_counterexample :
    vWall 2 5 ((22 - (wSeq 2 3 0 + 2) % 22) % 22) = 3 ∧
      vWall 2 5 ((22 - (wSeq 2 3 0 + 2) % 22) % 22) ≠ 2 := by
  have hidx : (22 - (wSeq 2 3 0 + 2) % 22) % 22 = 20 := by decide
  rw [hidx]
  have hm : (0 : Nat) < 2 := by decide
  have hdel : (0 : Nat) < 3 := by decide
  have hw5 : wSeq 2 3 5 = 14 := rfl
  have hw6 : wSeq 2 3 (5 + 1) = 22 := rfl
  have hw7 : wSeq 2 3 7 = 23 := rfl
  have hw8 : wSeq 2 3 (7 + 1) = 26 := rfl
  have hne18 : vWall 2 5 18 ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := (vWall_eq_zero_iff_mem_wSeq hm hdel 18).1 h0
    exact wSeq_2_3_ne_of_between (n := 5) (a := 14) (b := 22) (z := 18)
      (by omega) (by omega)
      (fun j hj => by have := wSeq_mono hm 3 hj; omega)
      (fun j hj => by have := wSeq_mono hm 3 hj; omega) k hk
  have hne20 : vWall 2 5 20 ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := (vWall_eq_zero_iff_mem_wSeq hm hdel 20).1 h0
    exact wSeq_2_3_ne_of_between (n := 5) (a := 14) (b := 22) (z := 20)
      (by omega) (by omega)
      (fun j hj => by have := wSeq_mono hm 3 hj; omega)
      (fun j hj => by have := wSeq_mono hm 3 hj; omega) k hk
  have hne25 : vWall 2 5 25 ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := (vWall_eq_zero_iff_mem_wSeq hm hdel 25).1 h0
    exact wSeq_2_3_ne_of_between (n := 7) (a := 23) (b := 26) (z := 25)
      (by omega) (by omega)
      (fun j hj => by have := wSeq_mono hm 3 hj; omega)
      (fun j hj => by have := wSeq_mono hm 3 hj; omega) k hk
  have h3 : vWall 2 5 20 = 3 := by
    rw [vWall_eq_three_iff (by omega) (by omega) (by omega)]
    exact ⟨hne20, fun ⟨_, h18⟩ => hne18 h18, hne25⟩
  exact ⟨h3, by omega⟩

/-- Counterexample refuting the sign slip in Section 3 summary item 4 (`v_w(14 + 3 - 7)` vs
    true dual `v_w(14 - 3 - 7)` = `v_w(4) = 2`) for `S = {2, 3, 5}` (`m = 2, delta = 1, p = 7`). -/
theorem sec3_item4_sign_typo_counterexample :
    vSink 2 3 7 = 0 ∧ sigma (vSink 2 3 7) = 2 ∧
      vWall 2 3 (14 + 3 - 7) = 1 ∧ vWall 2 3 (14 + 3 - 7) ≠ sigma (vSink 2 3 7) := by
  have hm : (0 : Nat) < 2 := by decide
  have hdel : (0 : Nat) < 1 := by decide
  have hs7 : vSink 2 3 7 = 0 := by
    rw [vSink_eq_zero_iff (by omega) (by omega) 7 (by omega)]
    refine ⟨by omega, ?_⟩
    rw [vWall_eq_zero_iff_mem_wSeq hm hdel 1]
    exact ⟨1, rfl⟩
  have hw10 : vWall 2 3 (14 + 3 - 7) = 1 := by
    rw [vWall_eq_one_iff (by omega) (by omega) (by omega)]
    refine ⟨by omega, ?_⟩
    rw [vWall_eq_zero_iff_mem_wSeq hm hdel 8]
    exact ⟨3, rfl⟩
  exact ⟨hs7, by rw [hs7]; rfl, hw10, by rw [hs7, hw10]; decide⟩

end AdditiveSub
