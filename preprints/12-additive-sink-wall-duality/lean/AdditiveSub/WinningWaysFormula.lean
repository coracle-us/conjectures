/-
  AdditiveSub.WinningWaysFormula
  Theorems 3 & 4: Unconditional proof of the Winning Ways (1982) / Flammenkamp (1997)
  closed-form P-position sequence w_n for ALL additive 3-move subtraction games
  S(m, delta) = {m, m + delta, 2m + delta} (m, delta >= 1), together with
  exact shift-periodicity w_{n+N} = w_n + p and palindromicity w_n + w_{N-1-n} = p - s_3 - 1.
-/

import AdditiveSub.Defs
import AdditiveSub.UniversalNimbers

namespace AdditiveSub

/-! ## Elementary division/modulo helper lemmas in core Lean 4 -/

theorem div_eq_iff_bounds {a b q : Nat} (hb : 0 < b) :
    a / b = q ↔ q * b ≤ a ∧ a < (q + 1) * b := by
  constructor
  · intro h
    subst h
    have hdiv := Nat.div_add_mod a b
    have hmod := Nat.mod_lt a hb
    have hm : b * (a / b) = (a / b) * b := Nat.mul_comm _ _
    constructor
    · omega
    · rw [Nat.add_mul, Nat.one_mul]; omega
  · rintro ⟨h1, h2⟩
    have hdiv := Nat.div_add_mod a b
    have hmod := Nat.mod_lt a hb
    have hm : b * (a / b) = (a / b) * b := Nat.mul_comm _ _
    have hlt1 : q < a / b + 1 := by
      by_cases hge : a / b + 1 ≤ q
      · exfalso
        have : (a / b + 1) * b ≤ q * b := Nat.mul_le_mul_right b hge
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      · omega
    have hlt2 : a / b < q + 1 := by
      by_cases hge : q + 1 ≤ a / b
      · exfalso
        have : (q + 1) * b ≤ (a / b) * b := Nat.mul_le_mul_right b hge
        omega
      · omega
    omega

theorem div_sub_from_mul_sub_one {K b n : Nat} (hb : 0 < b) (hn : n < K * b) :
    (K * b - 1 - n) / b = K - 1 - n / b := by
  have hK : 1 ≤ K := by
    by_cases hk0 : K = 0
    · subst hk0; simp at hn
    · omega
  rw [div_eq_iff_bounds hb]
  have hdiv := (div_eq_iff_bounds hb).1 (rfl : n / b = n / b)
  have hle : n / b ≤ K - 1 := by
    by_cases hgt : K ≤ n / b
    · exfalso
      have : K * b ≤ (n / b) * b := Nat.mul_le_mul_right b hgt
      omega
    · omega
  constructor
  · have : (K - 1 - n / b) * b + (n / b + 1) * b = K * b := by
      rw [← Nat.add_mul]
      have : (K - 1 - n / b) + (n / b + 1) = K := by omega
      rw [this]
    omega
  · have : (K - 1 - n / b + 1) * b + (n / b) * b = K * b := by
      rw [← Nat.add_mul]
      have : (K - 1 - n / b + 1) + n / b = K := by omega
      rw [this]
    omega

theorem div_step_eq_ite (n b : Nat) (hb : 0 < b) :
    (n + 1) / b = n / b + (if n % b = b - 1 then 1 else 0) := by
  have hdiv := Nat.div_add_mod n b
  have hmod := Nat.mod_lt n hb
  have hm : b * (n / b) = (n / b) * b := Nat.mul_comm _ _
  split
  · rename_i heq
    rw [div_eq_iff_bounds hb]
    constructor
    · rw [Nat.add_mul, Nat.one_mul]; omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]; omega
  · rename_i hne
    rw [div_eq_iff_bounds hb]
    constructor
    · simp only [Nat.add_zero]; omega
    · simp only [Nat.add_zero]; rw [Nat.add_mul, Nat.one_mul]; omega

/-! ## Structure of `dJump`, `nPeriod`, and `pPeriod` -/

theorem dJump_ge_m (_hm : 0 < m) (delta : Nat) : m ≤ dJump m delta := by
  unfold dJump
  dsimp only
  split
  · calc m = 1 * m := (Nat.one_mul m).symm
      _ ≤ (delta / (2 * m) + 1) * m := Nat.mul_le_mul_right m (Nat.le_add_left 1 _)
  · rename_i hnot
    exact Nat.le_trans (by omega : m ≤ delta % (2 * m)) (Nat.le_add_left _ _)

theorem dJump_pos (hm : 0 < m) (delta : Nat) : 0 < dJump m delta :=
  Nat.lt_of_lt_of_le hm (dJump_ge_m hm delta)

private theorem gcd_pos_of_pos_left {a b : Nat} (ha : 0 < a) : 0 < Nat.gcd a b :=
  Nat.pos_of_ne_zero (fun h0 => by
    have h := Nat.gcd_dvd_left a b
    rw [h0] at h
    exact Nat.ne_of_gt ha (Nat.eq_zero_of_zero_dvd h))

theorem m_dvd_nPeriod (hm : 0 < m) (delta : Nat) : m ∣ nPeriod m delta := by
  unfold nPeriod
  dsimp only
  split
  · exact ⟨delta / (2 * m) + 1, Nat.mul_comm _ _⟩
  · have hg_pos : 0 < Nat.gcd m (delta % (2 * m)) := gcd_pos_of_pos_left hm
    have hg_m : Nat.gcd m (delta % (2 * m)) ∣ m := Nat.gcd_dvd_left m _
    have hg_d : Nat.gcd m (delta % (2 * m)) ∣ delta % (2 * m) := Nat.gcd_dvd_right m _
    have hg_D : Nat.gcd m (delta % (2 * m)) ∣ (delta / (2 * m)) * m + delta % (2 * m) :=
      Nat.dvd_add (Nat.dvd_mul_left_of_dvd hg_m _) hg_d
    obtain ⟨K, hK⟩ := hg_D
    refine ⟨K, ?_⟩
    calc (m / Nat.gcd m (delta % (2 * m))) * ((delta / (2 * m)) * m + delta % (2 * m))
        = (m / Nat.gcd m (delta % (2 * m))) * (Nat.gcd m (delta % (2 * m)) * K) := by rw [hK]
      _ = ((m / Nat.gcd m (delta % (2 * m))) * Nat.gcd m (delta % (2 * m))) * K := by rw [Nat.mul_assoc]
      _ = m * K := by rw [Nat.div_mul_cancel hg_m]

theorem dJump_dvd_nPeriod (_hm : 0 < m) (delta : Nat) : dJump m delta ∣ nPeriod m delta := by
  unfold dJump nPeriod
  dsimp only
  split
  · exact ⟨1, (Nat.mul_one _).symm⟩
  · exact ⟨m / Nat.gcd m (delta % (2 * m)), Nat.mul_comm _ _⟩

theorem nPeriod_pos (hm : 0 < m) (delta : Nat) : 0 < nPeriod m delta := by
  unfold nPeriod
  dsimp only
  split
  · exact Nat.mul_pos (Nat.succ_pos _) hm
  · have hg_pos : 0 < Nat.gcd m (delta % (2 * m)) := gcd_pos_of_pos_left hm
    have hle : Nat.gcd m (delta % (2 * m)) ≤ m := Nat.le_of_dvd hm (Nat.gcd_dvd_left m _)
    have hMpos : 0 < m / Nat.gcd m (delta % (2 * m)) := Nat.div_pos hle hg_pos
    rename_i hnot
    exact Nat.mul_pos hMpos (Nat.lt_of_lt_of_le (by omega : 0 < delta % (2 * m)) (Nat.le_add_left _ _))

theorem wSeq_at_nPeriod (hm : 0 < m) (delta : Nat) :
    wSeq m delta (nPeriod m delta) = pPeriod m delta := by
  unfold wSeq nPeriod pPeriod dJump
  dsimp only
  have h2m : 0 < 2 * m := by omega
  have hdiv_d := Nat.div_add_mod delta (2 * m)
  have hm_del : delta / (2 * m) * m * 2 = 2 * m * (delta / (2 * m)) := by ac_rfl
  split
  · rename_i hdm
    have h1 : ((delta / (2 * m) + 1) * m) / m = delta / (2 * m) + 1 := Nat.mul_div_cancel _ hm
    have h2 : ((delta / (2 * m) + 1) * m) / ((delta / (2 * m) + 1) * m) = 1 :=
      Nat.div_self (Nat.mul_pos (Nat.succ_pos _) hm)
    rw [h1, h2, Nat.mul_one]
    have hmod_le := Nat.mod_lt delta h2m
    calc (delta / (2 * m) + 1) * m + m * (delta / (2 * m) + 1) + (m + delta)
        = (delta / (2 * m) * m + m) + (delta / (2 * m) * m + m) + (m + delta) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m (delta / (2 * m) + 1), Nat.add_mul, Nat.one_mul]
      _ = 3 * m + (2 * m * (delta / (2 * m)) + delta) := by
            have : delta / (2 * m) * m + delta / (2 * m) * m = 2 * m * (delta / (2 * m)) := by
              calc delta / (2 * m) * m + delta / (2 * m) * m = 2 * (delta / (2 * m) * m) := by omega
                _ = 2 * m * (delta / (2 * m)) := by ac_rfl
            omega
      _ = 3 * m + 2 * delta - delta % (2 * m) := by omega
  · rename_i hdm
    have hg_pos : 0 < Nat.gcd m (delta % (2 * m)) := gcd_pos_of_pos_left hm
    have hg_m : Nat.gcd m (delta % (2 * m)) ∣ m := Nat.gcd_dvd_left m _
    have hg_d : Nat.gcd m (delta % (2 * m)) ∣ delta % (2 * m) := Nat.gcd_dvd_right m _
    have hg_D : Nat.gcd m (delta % (2 * m)) ∣ (delta / (2 * m)) * m + delta % (2 * m) :=
      Nat.dvd_add (Nat.dvd_mul_left_of_dvd hg_m _) hg_d
    have hM_mul : (m / Nat.gcd m (delta % (2 * m))) * Nat.gcd m (delta % (2 * m)) = m :=
      Nat.div_mul_cancel hg_m
    have hDpos : 0 < (delta / (2 * m)) * m + delta % (2 * m) := by
      have : 0 ≤ (delta / (2 * m)) * m := Nat.zero_le _
      omega
    have hdiv_D :
        ((m / Nat.gcd m (delta % (2 * m))) * ((delta / (2 * m)) * m + delta % (2 * m))) /
          ((delta / (2 * m)) * m + delta % (2 * m)) = m / Nat.gcd m (delta % (2 * m)) :=
      Nat.mul_div_cancel _ hDpos
    have hdiv_m :
        ((m / Nat.gcd m (delta % (2 * m))) * ((delta / (2 * m)) * m + delta % (2 * m))) / m =
          ((delta / (2 * m)) * m + delta % (2 * m)) / Nat.gcd m (delta % (2 * m)) := by
      apply Nat.div_eq_of_eq_mul_right hm
      calc ((m / Nat.gcd m (delta % (2 * m))) * ((delta / (2 * m)) * m + delta % (2 * m)))
          = (m / Nat.gcd m (delta % (2 * m))) *
              ((((delta / (2 * m)) * m + delta % (2 * m)) / Nat.gcd m (delta % (2 * m))) *
                Nat.gcd m (delta % (2 * m))) := by rw [Nat.div_mul_cancel hg_D]
        _ = ((m / Nat.gcd m (delta % (2 * m))) * Nat.gcd m (delta % (2 * m))) *
              (((delta / (2 * m)) * m + delta % (2 * m)) / Nat.gcd m (delta % (2 * m))) := by ac_rfl
        _ = m * (((delta / (2 * m)) * m + delta % (2 * m)) / Nat.gcd m (delta % (2 * m))) := by
              rw [hM_mul]
    rw [hdiv_D, hdiv_m]
    have hm_times_div :
        m * (((delta / (2 * m)) * m + delta % (2 * m)) / Nat.gcd m (delta % (2 * m))) =
          (m / Nat.gcd m (delta % (2 * m))) * ((delta / (2 * m)) * m + delta % (2 * m)) := by
      calc m * (((delta / (2 * m)) * m + delta % (2 * m)) / Nat.gcd m (delta % (2 * m)))
          = ((m / Nat.gcd m (delta % (2 * m))) * Nat.gcd m (delta % (2 * m))) *
              (((delta / (2 * m)) * m + delta % (2 * m)) / Nat.gcd m (delta % (2 * m))) := by rw [hM_mul]
        _ = (m / Nat.gcd m (delta % (2 * m))) *
              ((((delta / (2 * m)) * m + delta % (2 * m)) / Nat.gcd m (delta % (2 * m))) *
                Nat.gcd m (delta % (2 * m))) := by ac_rfl
        _ = (m / Nat.gcd m (delta % (2 * m))) * ((delta / (2 * m)) * m + delta % (2 * m)) := by
              rw [Nat.div_mul_cancel hg_D]
    rw [hm_times_div]
    have hrhs :
        (m * (m + 2 * delta + delta % (2 * m))) / Nat.gcd m (delta % (2 * m)) =
          (m / Nat.gcd m (delta % (2 * m))) * (m + 2 * delta + delta % (2 * m)) := by
      apply Nat.div_eq_of_eq_mul_right hg_pos
      calc m * (m + 2 * delta + delta % (2 * m))
          = ((m / Nat.gcd m (delta % (2 * m))) * Nat.gcd m (delta % (2 * m))) *
              (m + 2 * delta + delta % (2 * m)) := by rw [hM_mul]
        _ = Nat.gcd m (delta % (2 * m)) *
              ((m / Nat.gcd m (delta % (2 * m))) * (m + 2 * delta + delta % (2 * m))) := by ac_rfl
    rw [hrhs]
    have h2qm : (delta / (2 * m)) * m + (delta / (2 * m)) * m = 2 * m * (delta / (2 * m)) := by
      calc (delta / (2 * m)) * m + (delta / (2 * m)) * m = 2 * ((delta / (2 * m)) * m) := by omega
        _ = 2 * m * (delta / (2 * m)) := by ac_rfl
    have hsum :
        ((delta / (2 * m)) * m + delta % (2 * m)) +
          ((delta / (2 * m)) * m + delta % (2 * m)) + (m + delta) =
            m + 2 * delta + delta % (2 * m) := by omega
    calc (m / Nat.gcd m (delta % (2 * m))) * ((delta / (2 * m)) * m + delta % (2 * m)) +
          (m / Nat.gcd m (delta % (2 * m))) * ((delta / (2 * m)) * m + delta % (2 * m)) +
          (m + delta) * (m / Nat.gcd m (delta % (2 * m)))
        = (m / Nat.gcd m (delta % (2 * m))) *
            (((delta / (2 * m)) * m + delta % (2 * m)) +
              ((delta / (2 * m)) * m + delta % (2 * m)) + (m + delta)) := by
          rw [Nat.mul_comm (m + delta), ← Nat.mul_add, ← Nat.mul_add]
      _ = (m / Nat.gcd m (delta % (2 * m))) * (m + 2 * delta + delta % (2 * m)) := by rw [hsum]

theorem wSeq_add_nPeriod (hm : 0 < m) (delta n : Nat) :
    wSeq m delta (n + nPeriod m delta) = wSeq m delta n + pPeriod m delta := by
  obtain ⟨Km, hKm⟩ := m_dvd_nPeriod hm delta
  obtain ⟨KD, hKD⟩ := dJump_dvd_nPeriod hm delta
  have hDpos := dJump_pos hm delta
  have hdiv_m : (n + nPeriod m delta) / m = n / m + Km := by
    rw [hKm, Nat.mul_comm m Km, Nat.add_mul_div_right _ _ hm]
  have hdiv_D : (n + nPeriod m delta) / dJump m delta = n / dJump m delta + KD := by
    rw [hKD, Nat.mul_comm (dJump m delta) KD, Nat.add_mul_div_right _ _ hDpos]
  have hKm_eq : nPeriod m delta / m = Km := by
    rw [hKm, Nat.mul_div_cancel_left Km hm]
  have hKD_eq : nPeriod m delta / dJump m delta = KD := by
    rw [hKD, Nat.mul_div_cancel_left KD hDpos]
  have hp := wSeq_at_nPeriod hm delta
  unfold wSeq at hp ⊢
  rw [hdiv_m, hdiv_D]
  rw [hKm_eq, hKD_eq] at hp
  rw [Nat.mul_add, Nat.mul_add]
  omega

theorem wSeq_palindromic (hm : 0 < m) (delta n : Nat) (hn : n < nPeriod m delta) :
    wSeq m delta n + wSeq m delta (nPeriod m delta - 1 - n) =
      pPeriod m delta - (2 * m + delta) - 1 := by
  obtain ⟨Km, hKm⟩ := m_dvd_nPeriod hm delta
  obtain ⟨KD, hKD⟩ := dJump_dvd_nPeriod hm delta
  have hDpos := dJump_pos hm delta
  have hNpos := nPeriod_pos hm delta
  have hKpos_m : 1 ≤ Km := by
    by_cases h0 : Km = 0
    · rw [h0, Nat.mul_zero] at hKm; omega
    · omega
  have hKpos_D : 1 ≤ KD := by
    by_cases h0 : KD = 0
    · rw [h0, Nat.mul_zero] at hKD; omega
    · omega
  have hn_lt_Km : n < Km * m := by rw [Nat.mul_comm, ← hKm]; exact hn
  have hn_lt_KD : n < KD * dJump m delta := by rw [Nat.mul_comm, ← hKD]; exact hn
  have hdiv_m : (nPeriod m delta - 1 - n) / m = Km - 1 - n / m := by
    have := div_sub_from_mul_sub_one hm hn_lt_Km
    rw [Nat.mul_comm Km m, ← hKm] at this
    exact this
  have hdiv_D : (nPeriod m delta - 1 - n) / dJump m delta = KD - 1 - n / dJump m delta := by
    have := div_sub_from_mul_sub_one hDpos hn_lt_KD
    rw [Nat.mul_comm KD (dJump m delta), ← hKD] at this
    exact this
  have hn_div_m_le : n / m ≤ Km - 1 := by
    by_cases hge : Km ≤ n / m
    · exfalso
      have : Km * m ≤ (n / m) * m := Nat.mul_le_mul_right m hge
      have := Nat.div_add_mod n m
      rw [Nat.mul_comm m (n / m)] at this
      omega
    · omega
  have hn_div_D_le : n / dJump m delta ≤ KD - 1 := by
    by_cases hge : KD ≤ n / dJump m delta
    · exfalso
      have : KD * dJump m delta ≤ (n / dJump m delta) * dJump m delta := Nat.mul_le_mul_right _ hge
      have := Nat.div_add_mod n (dJump m delta)
      rw [Nat.mul_comm (dJump m delta) (n / dJump m delta)] at this
      omega
    · omega
  have hp := wSeq_at_nPeriod hm delta
  unfold wSeq at hp ⊢
  have hKm_eq : nPeriod m delta / m = Km := by rw [hKm, Nat.mul_div_cancel_left Km hm]
  have hKD_eq : nPeriod m delta / dJump m delta = KD := by rw [hKD, Nat.mul_div_cancel_left KD hDpos]
  rw [hKm_eq, hKD_eq] at hp
  rw [hdiv_m, hdiv_D]
  have h1 : n / m + (Km - 1 - n / m) = Km - 1 := by omega
  have h2 : n / dJump m delta + (KD - 1 - n / dJump m delta) = KD - 1 := by omega
  have hm_sum : m * (n / m) + m * (Km - 1 - n / m) = m * Km - m := by
    rw [← Nat.mul_add, h1, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hD_sum : (m + delta) * (n / dJump m delta) + (m + delta) * (KD - 1 - n / dJump m delta) =
      (m + delta) * KD - (m + delta) := by
    rw [← Nat.mul_add, h2, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hm_ge : m ≤ m * Km := by
    calc m = m * 1 := (Nat.mul_one m).symm
      _ ≤ m * Km := Nat.mul_le_mul_left m hKpos_m
  have hD_ge : m + delta ≤ (m + delta) * KD := by
    calc m + delta = (m + delta) * 1 := (Nat.mul_one _).symm
      _ ≤ (m + delta) * KD := Nat.mul_le_mul_left _ hKpos_D
  omega

/-! ## Strict monotonicity, Anti-Collision, and Constructive Reachability -/

theorem wSeq_strictMono (_hm : 0 < m) (delta : Nat) {a b : Nat} (hab : a < b) :
    wSeq m delta a < wSeq m delta b := by
  unfold wSeq
  have h1 : a / m ≤ b / m := Nat.div_le_div_right (Nat.le_of_lt hab)
  have h2 : a / dJump m delta ≤ b / dJump m delta := Nat.div_le_div_right (Nat.le_of_lt hab)
  have hm1 : m * (a / m) ≤ m * (b / m) := Nat.mul_le_mul_left m h1
  have hm2 : (m + delta) * (a / dJump m delta) ≤ (m + delta) * (b / dJump m delta) :=
    Nat.mul_le_mul_left _ h2
  omega

theorem wSeq_mono (hm : 0 < m) (delta : Nat) {a b : Nat} (hab : a ≤ b) :
    wSeq m delta a ≤ wSeq m delta b := by
  by_cases heq : a = b
  · subst heq; exact Nat.le_refl _
  · exact Nat.le_of_lt (wSeq_strictMono hm delta (by omega))

theorem n_le_wSeq (m delta n : Nat) : n ≤ wSeq m delta n := by
  unfold wSeq; omega

theorem div_step_le_of_eq {a b d : Nat} (hd : 0 < d) (hab : a ≤ b) (heq : a / d = b / d) :
    b - a ≤ d - 1 := by
  have ha := Nat.div_add_mod a d
  have hb := Nat.div_add_mod b d
  have hmb := Nat.mod_lt b hd
  rw [← heq] at hb
  omega

/-- Key universal observation: (b - a) + m*(b/m - a/m) never equals m for a < b. -/
theorem step_plus_m_div_ne_m (hm : 0 < m) {a b : Nat} (hab : a < b) :
    (b - a) + m * (b / m - a / m) ≠ m := by
  by_cases heq : a / m = b / m
  · have hlt : b - a ≤ m - 1 := div_step_le_of_eq hm (Nat.le_of_lt hab) heq
    rw [heq, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    omega
  · have hdiv : a / m ≤ b / m := Nat.div_le_div_right (Nat.le_of_lt hab)
    have hge : 1 ≤ b / m - a / m := by omega
    have : m ≤ m * (b / m - a / m) := by
      calc m = m * 1 := (Nat.mul_one m).symm
        _ ≤ m * (b / m - a / m) := Nat.mul_le_mul_left m hge
    omega

theorem wSeq_anticollision (hm : 0 < m) (hdel : 0 < delta) {a b : Nat} (hab : a < b) :
    wSeq m delta b ≠ wSeq m delta a + m ∧
    wSeq m delta b ≠ wSeq m delta a + (m + delta) ∧
    wSeq m delta b ≠ wSeq m delta a + (2 * m + delta) := by
  have hDpos : 0 < dJump m delta := dJump_pos hm delta
  have hDge : m ≤ dJump m delta := dJump_ge_m hm delta
  have hdiv_m : a / m ≤ b / m := Nat.div_le_div_right (Nat.le_of_lt hab)
  have hdiv_D : a / dJump m delta ≤ b / dJump m delta := Nat.div_le_div_right (Nat.le_of_lt hab)
  have hm_eq : m * (b / m) = m * (a / m) + m * (b / m - a / m) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hdiv_m]
  have hD_eq : (m + delta) * (b / dJump m delta) =
      (m + delta) * (a / dJump m delta) + (m + delta) * (b / dJump m delta - a / dJump m delta) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hdiv_D]
  have hsum_eq : wSeq m delta b = wSeq m delta a +
      ((b - a) + m * (b / m - a / m) + (m + delta) * (b / dJump m delta - a / dJump m delta)) := by
    unfold wSeq
    omega
  -- First, wSeq b != wSeq a + m
  have hne1 : wSeq m delta b ≠ wSeq m delta a + m := by
    intro heq
    have h1 : (b - a) + m * (b / m - a / m) + (m + delta) * (b / dJump m delta - a / dJump m delta) = m := by
      omega
    by_cases hD0 : a / dJump m delta = b / dJump m delta
    · rw [hD0, Nat.sub_self, Nat.mul_zero, Nat.add_zero] at h1
      exact step_plus_m_div_ne_m hm hab h1
    · have hD1 : 1 ≤ b / dJump m delta - a / dJump m delta := by omega
      have : m + delta ≤ (m + delta) * (b / dJump m delta - a / dJump m delta) := by
        calc m + delta = (m + delta) * 1 := (Nat.mul_one _).symm
          _ ≤ (m + delta) * (b / dJump m delta - a / dJump m delta) := Nat.mul_le_mul_left _ hD1
      omega
  have h2m : 0 < 2 * m := by omega
  have hdel_eq := Nat.div_add_mod delta (2 * m)
  have hd_lt := Nat.mod_lt delta h2m
  have hdel_decomp : delta = 2 * (delta / (2 * m)) * m + delta % (2 * m) := by
    have : 2 * m * (delta / (2 * m)) = 2 * (delta / (2 * m)) * m := by ac_rfl
    omega
  by_cases hdm : delta % (2 * m) ≤ m
  · have hD_def : dJump m delta = (delta / (2 * m) + 1) * m := by
      unfold dJump; dsimp only; simp [hdm]
    have hcase1_small : a / dJump m delta = b / dJump m delta →
        (b - a) + m * (b / m - a / m) < m + delta := by
      intro hDeq
      have hba : b - a ≤ dJump m delta - 1 := div_step_le_of_eq hDpos (Nat.le_of_lt hab) hDeq
      have hqm1 : (delta / (2 * m) + 1) * m = (delta / (2 * m)) * m + m := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hD_def, hqm1] at hba
      have ha_eq : a / dJump m delta = (a / m) / (delta / (2 * m) + 1) := by
        rw [hD_def, Nat.mul_comm (delta / (2 * m) + 1) m, Nat.div_div_eq_div_mul]
      have hb_eq : b / dJump m delta = (b / m) / (delta / (2 * m) + 1) := by
        rw [hD_def, Nat.mul_comm (delta / (2 * m) + 1) m, Nat.div_div_eq_div_mul]
      have hqm : b / m - a / m ≤ delta / (2 * m) := by
        have hqpos : 0 < delta / (2 * m) + 1 := Nat.succ_pos _
        have hle := div_step_le_of_eq hqpos hdiv_m (by rw [← ha_eq, ← hb_eq, hDeq])
        omega
      have hmul : m * (b / m - a / m) ≤ (delta / (2 * m)) * m := by
        calc m * (b / m - a / m) ≤ m * (delta / (2 * m)) := Nat.mul_le_mul_left m hqm
          _ = (delta / (2 * m)) * m := Nat.mul_comm _ _
      have h2qm : 2 * (delta / (2 * m)) * m = (delta / (2 * m)) * m + (delta / (2 * m)) * m := by
        have : 2 * (delta / (2 * m)) = delta / (2 * m) + delta / (2 * m) := by omega
        rw [this, Nat.add_mul]
      have hdel_le : (delta / (2 * m)) * m + (delta / (2 * m)) * m ≤ delta := by
        rw [← h2qm]; omega
      have hsum_le : (b - a) + m * (b / m - a / m) ≤ ((delta / (2 * m)) * m + m - 1) + (delta / (2 * m)) * m :=
        Nat.add_le_add hba hmul
      have : 0 ≤ (delta / (2 * m)) * m := Nat.zero_le _
      omega
    have hne2 : wSeq m delta b ≠ wSeq m delta a + (m + delta) := by
      intro heq
      have h2 : (b - a) + m * (b / m - a / m) + (m + delta) * (b / dJump m delta - a / dJump m delta) = m + delta := by
        omega
      by_cases hDeq : a / dJump m delta = b / dJump m delta
      · have hsm := hcase1_small hDeq
        rw [hDeq, Nat.sub_self, Nat.mul_zero, Nat.add_zero] at h2
        omega
      · have hD1 : 1 ≤ b / dJump m delta - a / dJump m delta := by omega
        have : m + delta ≤ (m + delta) * (b / dJump m delta - a / dJump m delta) := by
          calc m + delta = (m + delta) * 1 := (Nat.mul_one _).symm
            _ ≤ (m + delta) * (b / dJump m delta - a / dJump m delta) := Nat.mul_le_mul_left _ hD1
        omega
    have hne3 : wSeq m delta b ≠ wSeq m delta a + (2 * m + delta) := by
      intro heq
      have h3 : (b - a) + m * (b / m - a / m) + (m + delta) * (b / dJump m delta - a / dJump m delta) = 2 * m + delta := by
        omega
      by_cases hDeq : a / dJump m delta = b / dJump m delta
      · have hsm := hcase1_small hDeq
        rw [hDeq, Nat.sub_self, Nat.mul_zero, Nat.add_zero] at h3
        omega
      · by_cases hD1 : b / dJump m delta - a / dJump m delta = 1
        · rw [hD1, Nat.mul_one] at h3
          have : (b - a) + m * (b / m - a / m) = m := by omega
          exact step_plus_m_div_ne_m hm hab this
        · have hD2 : 2 ≤ b / dJump m delta - a / dJump m delta := by omega
          have : (m + delta) * 2 ≤ (m + delta) * (b / dJump m delta - a / dJump m delta) :=
            Nat.mul_le_mul_left _ hD2
          omega
    exact ⟨hne1, hne2, hne3⟩
  · -- Case 2: m < delta % (2*m) < 2m
    have hd_gt : m < delta % (2 * m) := by omega
    have hD_def : dJump m delta = (delta / (2 * m)) * m + delta % (2 * m) := by
      unfold dJump; dsimp only; simp [hdm]
    have h2qm : 2 * (delta / (2 * m)) * m = (delta / (2 * m)) * m + (delta / (2 * m)) * m := by
      have : 2 * (delta / (2 * m)) = delta / (2 * m) + delta / (2 * m) := by omega
      rw [this, Nat.add_mul]
    have hs2_eq : m + delta = (delta / (2 * m) + 1) * m + dJump m delta := by
      have : (delta / (2 * m) + 1) * m = (delta / (2 * m)) * m + m := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hne2 : wSeq m delta b ≠ wSeq m delta a + (m + delta) := by
      intro heq
      have h2 : (b - a) + m * (b / m - a / m) + (m + delta) * (b / dJump m delta - a / dJump m delta) = m + delta := by
        omega
      by_cases hDeq : a / dJump m delta = b / dJump m delta
      · rw [hDeq, Nat.sub_self, Nat.mul_zero, Nat.add_zero] at h2
        have hba : b - a ≤ dJump m delta - 1 := div_step_le_of_eq hDpos (Nat.le_of_lt hab) hDeq
        rw [hD_def] at hba
        by_cases hqm : b / m - a / m ≤ delta / (2 * m) + 1
        · have hmul : m * (b / m - a / m) ≤ (delta / (2 * m) + 1) * m := by
            calc m * (b / m - a / m) ≤ m * (delta / (2 * m) + 1) := Nat.mul_le_mul_left m hqm
              _ = (delta / (2 * m) + 1) * m := Nat.mul_comm _ _
          omega
        · have hqm2 : delta / (2 * m) + 2 ≤ b / m - a / m := by omega
          have ha_dm := Nat.div_add_mod a m
          have hb_dm := Nat.div_add_mod b m
          have hma := Nat.mod_lt a hm
          have hge_mul : (a / m + (delta / (2 * m) + 2)) * m ≤ (b / m) * m :=
            Nat.mul_le_mul_right m (by omega)
          rw [Nat.add_mul] at hge_mul
          have hbm : b / m * m = m * (b / m) := Nat.mul_comm _ _
          have ham : a / m * m = m * (a / m) := Nat.mul_comm _ _
          have hqm2_mul : (delta / (2 * m) + 2) * m = (delta / (2 * m) + 1) * m + m := by
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
          rw [hbm, ham, hqm2_mul] at hge_mul
          have hba_ge : (delta / (2 * m) + 1) * m + 1 ≤ b - a := by omega
          have hmul_ge : (delta / (2 * m) + 2) * m ≤ m * (b / m - a / m) := by
            calc (delta / (2 * m) + 2) * m = m * (delta / (2 * m) + 2) := Nat.mul_comm _ _
              _ ≤ m * (b / m - a / m) := Nat.mul_le_mul_left m hqm2
          rw [hqm2_mul] at hmul_ge
          have hm_q1 : (delta / (2 * m) + 1) * m = (delta / (2 * m)) * m + m := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
      · have hD1 : 1 ≤ b / dJump m delta - a / dJump m delta := by omega
        have : m + delta ≤ (m + delta) * (b / dJump m delta - a / dJump m delta) := by
          calc m + delta = (m + delta) * 1 := (Nat.mul_one _).symm
            _ ≤ (m + delta) * (b / dJump m delta - a / dJump m delta) := Nat.mul_le_mul_left _ hD1
        omega
    have hne3 : wSeq m delta b ≠ wSeq m delta a + (2 * m + delta) := by
      intro heq
      have h3 : (b - a) + m * (b / m - a / m) + (m + delta) * (b / dJump m delta - a / dJump m delta) = 2 * m + delta := by
        omega
      by_cases hDeq : a / dJump m delta = b / dJump m delta
      · rw [hDeq, Nat.sub_self, Nat.mul_zero, Nat.add_zero] at h3
        have hba : b - a ≤ dJump m delta - 1 := div_step_le_of_eq hDpos (Nat.le_of_lt hab) hDeq
        rw [hD_def] at hba
        have hqm2 : b / m - a / m ≤ delta / (2 * m) + 2 := by
          by_cases hge3 : delta / (2 * m) + 3 ≤ b / m - a / m
          · exfalso
            have ha_dm := Nat.div_add_mod a m
            have hb_dm := Nat.div_add_mod b m
            have hma := Nat.mod_lt a hm
            have hge_mul : (a / m + (delta / (2 * m) + 3)) * m ≤ (b / m) * m :=
              Nat.mul_le_mul_right m (by omega)
            rw [Nat.add_mul] at hge_mul
            have hbm : b / m * m = m * (b / m) := Nat.mul_comm _ _
            have ham : a / m * m = m * (a / m) := Nat.mul_comm _ _
            have hq3 : (delta / (2 * m) + 3) * m = (delta / (2 * m)) * m + 3 * m := by
              rw [Nat.add_mul]
            rw [hbm, ham, hq3] at hge_mul
            omega
          · omega
        have hq2m : (delta / (2 * m) + 2) * m = (delta / (2 * m) + 1) * m + m := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
        have hmul : m * (b / m - a / m) ≤ (delta / (2 * m) + 1) * m + m := by
          calc m * (b / m - a / m) ≤ m * (delta / (2 * m) + 2) := Nat.mul_le_mul_left m hqm2
            _ = (delta / (2 * m) + 2) * m := Nat.mul_comm _ _
            _ = (delta / (2 * m) + 1) * m + m := hq2m
        omega
      · by_cases hD1 : b / dJump m delta - a / dJump m delta = 1
        · rw [hD1, Nat.mul_one] at h3
          have : (b - a) + m * (b / m - a / m) = m := by omega
          exact step_plus_m_div_ne_m hm hab this
        · have hD2 : 2 ≤ b / dJump m delta - a / dJump m delta := by omega
          have : (m + delta) * 2 ≤ (m + delta) * (b / dJump m delta - a / dJump m delta) :=
            Nat.mul_le_mul_left _ hD2
          omega
    exact ⟨hne1, hne2, hne3⟩

/-! ## Unified Constructive Reachability -/

theorem wSeq_sub_within_D (hm : 0 < m) (delta n u : Nat)
    (hu_le_D : u ≤ n % dJump m delta) :
    u ≤ n ∧
    wSeq m delta n = wSeq m delta (n - u) + u + m * ((u + (m - 1 - n % m)) / m) := by
  have hDpos := dJump_pos hm delta
  have hdiv_D := Nat.div_add_mod n (dJump m delta)
  have hD0 : 0 ≤ dJump m delta * (n / dJump m delta) := Nat.zero_le _
  have hu_le_n : u ≤ n := by omega
  refine ⟨hu_le_n, ?_⟩
  have hDeq : (n - u) / dJump m delta = n / dJump m delta := by
    rw [div_eq_iff_bounds hDpos]
    have hcomm : dJump m delta * (n / dJump m delta) = (n / dJump m delta) * dJump m delta :=
      Nat.mul_comm _ _
    constructor
    · omega
    · rw [Nat.add_mul, Nat.one_mul]
      have := Nat.mod_lt n hDpos
      omega
  have ha := Nat.mod_lt n hm
  have hdiv_m := Nat.div_add_mod n m
  have hsub_m : n / m = (n - u) / m + (u + (m - 1 - n % m)) / m := by
    by_cases hua : u ≤ n % m
    · have h1 : (n - u) / m = n / m := by
        rw [div_eq_iff_bounds hm]
        have hcomm : m * (n / m) = (n / m) * m := Nat.mul_comm _ _
        constructor
        · omega
        · rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (u + (m - 1 - n % m)) / m = 0 := Nat.div_eq_of_lt (by omega)
      omega
    · have htdm := Nat.div_add_mod (u + (m - 1 - n % m)) m
      have htmod := Nat.mod_lt (u + (m - 1 - n % m)) hm
      have hk_ge_t : (u + (m - 1 - n % m)) / m ≤ n / m := by
        by_cases hlt : n / m < (u + (m - 1 - n % m)) / m
        · exfalso
          have hmul : (n / m + 1) * m ≤ ((u + (m - 1 - n % m)) / m) * m :=
            Nat.mul_le_mul_right m (by omega)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / m) m] at hmul
          have htm : ((u + (m - 1 - n % m)) / m) * m = m * ((u + (m - 1 - n % m)) / m) :=
            Nat.mul_comm _ _
          omega
        · omega
      have hnu : (n - u) / m = n / m - (u + (m - 1 - n % m)) / m := by
        rw [div_eq_iff_bounds hm]
        have htm : ((u + (m - 1 - n % m)) / m) * m = m * ((u + (m - 1 - n % m)) / m) :=
          Nat.mul_comm _ _
        have hm_nm : (n / m) * m = m * (n / m) := Nat.mul_comm _ _
        have hk_mul : (n / m - (u + (m - 1 - n % m)) / m) * m + ((u + (m - 1 - n % m)) / m) * m =
            (n / m) * m := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hk_ge_t]
        have hk_mul2 : (n / m - (u + (m - 1 - n % m)) / m + 1) * m + ((u + (m - 1 - n % m)) / m) * m =
            (n / m) * m + m := by
          rw [← Nat.add_mul]
          have : (n / m - (u + (m - 1 - n % m)) / m + 1) + (u + (m - 1 - n % m)) / m = n / m + 1 := by omega
          rw [this, Nat.add_mul, Nat.one_mul]
        constructor <;> omega
      omega
  unfold wSeq
  rw [hDeq, hsub_m, Nat.mul_add]
  omega

/-- Evaluating `u = (F / m / 2) * m + F % m` inside `u + m * ((u + (m - 1 - a)) / m)`. -/
theorem eval_f_witness (hm : 0 < m) (a F : Nat) (ha : a < m)
    (hpar : (F / m % 2 = 0) ↔ F % m ≤ a) :
    ((F / m / 2) * m + F % m) + m * (((F / m / 2) * m + F % m + (m - 1 - a)) / m) = F := by
  have hc : F % m < m := Nat.mod_lt F hm
  have hF : m * (F / m) + F % m = F := Nat.div_add_mod F m
  have hb2 : 2 * (F / m / 2) + (F / m) % 2 = F / m := Nat.div_add_mod (F / m) 2
  have hb_lt2 : (F / m) % 2 < 2 := Nat.mod_lt (F / m) (by omega)
  by_cases heven : (F / m) % 2 = 0
  · have hca : F % m ≤ a := hpar.1 heven
    have hdiv_u : ((F / m / 2) * m + F % m + (m - 1 - a)) / m = F / m / 2 := by
      rw [div_eq_iff_bounds hm]
      constructor
      · omega
      · rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hdiv_u]
    have hbm : F / m = 2 * (F / m / 2) := by omega
    have hmt : m * (F / m / 2) = (F / m / 2) * m := Nat.mul_comm _ _
    have hmb : m * (F / m) = m * (2 * (F / m / 2)) := congrArg (m * ·) hbm
    have h2t : m * (2 * (F / m / 2)) = 2 * ((F / m / 2) * m) := by ac_rfl
    omega
  · have hca : a < F % m := by
      by_cases hle : F % m ≤ a
      · exact absurd (hpar.2 hle) heven
      · omega
    have hdiv_u : ((F / m / 2) * m + F % m + (m - 1 - a)) / m = F / m / 2 + 1 := by
      rw [div_eq_iff_bounds hm]
      constructor
      · rw [Nat.add_mul, Nat.one_mul]; omega
      · rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]; omega
    rw [hdiv_u]
    have hbm : F / m = 2 * (F / m / 2) + 1 := by omega
    have hmt : m * (F / m / 2 + 1) = (F / m / 2) * m + m := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm m (F / m / 2)]
    have hmb : m * (F / m) = m * (2 * (F / m / 2) + 1) := congrArg (m * ·) hbm
    have h2t : m * (2 * (F / m / 2) + 1) = 2 * ((F / m / 2) * m) + m := by
      rw [Nat.mul_add, Nat.mul_one]; ac_rfl
    omega

/-- Gap between wSeq n and wSeq (n+1) is 1, m+1, s2+1, or s3+1. -/
theorem wSeq_step_diff (hm : 0 < m) (delta n : Nat) :
    wSeq m delta (n + 1) = wSeq m delta n +
      1 + (if n % m = m - 1 then m else 0) +
        (if n % dJump m delta = dJump m delta - 1 then m + delta else 0) := by
  have hDpos := dJump_pos hm delta
  have hm_step := div_step_eq_ite n m hm
  have hD_step := div_step_eq_ite n (dJump m delta) hDpos
  unfold wSeq
  rw [hm_step, hD_step, Nat.mul_add, Nat.mul_add]
  split <;> split <;> omega

private theorem wSeq_sub_cross_D (m delta n r : Nat)
    (hk_div_m : (n - r) / m = n / m)
    (hk_div_D : (n - r) / dJump m delta + 1 = n / dJump m delta)
    (hle : r ≤ n) :
    wSeq m delta n = wSeq m delta (n - r) + r + (m + delta) := by
  unfold wSeq
  rw [hk_div_m, ← hk_div_D, Nat.mul_add, Nat.mul_one]
  omega

theorem wSeq_reach (hm : 0 < m) (_hdel : 0 < delta) (x : Nat)
    (hnot : ∀ n, wSeq m delta n ≠ x) :
    (m ≤ x ∧ ∃ k, wSeq m delta k = x - m) ∨
    (m + delta ≤ x ∧ ∃ k, wSeq m delta k = x - (m + delta)) ∨
    (2 * m + delta ≤ x ∧ ∃ k, wSeq m delta k = x - (2 * m + delta)) := by
  have hex_gap : ∃ n, wSeq m delta n < x ∧ x < wSeq m delta (n + 1) := by
    suffices h : ∀ N, x < wSeq m delta N → ∃ n, n < N ∧ wSeq m delta n < x ∧ x < wSeq m delta (n + 1) by
      have hxlt : x < wSeq m delta (x + 1) := by
        have := n_le_wSeq m delta (x + 1); omega
      obtain ⟨n, _, h1, h2⟩ := h (x + 1) hxlt
      exact ⟨n, h1, h2⟩
    intro N
    induction N with
    | zero =>
      intro h0
      have : wSeq m delta 0 = 0 := by unfold wSeq; simp
      omega
    | succ N ih =>
      intro hlt
      by_cases hN : x < wSeq m delta N
      · obtain ⟨n, hnN, h1, h2⟩ := ih hN
        exact ⟨n, by omega, h1, h2⟩
      · have hne : wSeq m delta N ≠ x := hnot N
        exact ⟨N, by omega, by omega, hlt⟩
  obtain ⟨n, hlt1, hlt2⟩ := hex_gap
  have hDpos := dJump_pos hm delta
  have hDge := dJump_ge_m hm delta
  have hstep := wSeq_step_diff hm delta n
  have hm_lt : n % m < m := Nat.mod_lt n hm
  have hD_lt : n % dJump m delta < dJump m delta := Nat.mod_lt n hDpos
  by_cases hD_end : n % dJump m delta = dJump m delta - 1
  · -- Case B/C: n % D = D - 1
    by_cases hrs1 : m - (n % m) ≤ x - wSeq m delta n ∧ x - wSeq m delta n ≤ m
    · have hu_le : m - (x - wSeq m delta n) ≤ n % dJump m delta := by omega
      obtain ⟨hle_n, hdiff⟩ := wSeq_sub_within_D hm delta n (m - (x - wSeq m delta n)) hu_le
      have hdiv_zero : (m - (x - wSeq m delta n) + (m - 1 - n % m)) / m = 0 :=
        Nat.div_eq_of_lt (by omega)
      rw [hdiv_zero, Nat.mul_zero, Nat.add_zero] at hdiff
      left
      refine ⟨by omega, n - (m - (x - wSeq m delta n)), ?_⟩
      omega
    · have hrs1_or : x - wSeq m delta n < m - (n % m) ∨ m < x - wSeq m delta n := by omega
      have hr_bound : x - wSeq m delta n ≤ (m + delta) + (if n % m = m - 1 then m else 0) := by
        rw [hD_end] at hstep
        simp only [ite_true] at hstep
        split at hstep <;> split <;> omega
      by_cases hr_gt_s2 : m + delta < x - wSeq m delta n
      · have ha_max : n % m = m - 1 := by
          by_cases ha_eq : n % m = m - 1
          · exact ha_eq
          · simp [ha_eq] at hr_bound; omega
        have hr_le_s3 : x - wSeq m delta n ≤ 2 * m + delta := by
          simp [ha_max] at hr_bound; omega
        have hF2_lt : (2 * m + delta) - (x - wSeq m delta n) < m := by omega
        have hpar : (((2 * m + delta) - (x - wSeq m delta n)) / m % 2 = 0) ↔
            ((2 * m + delta) - (x - wSeq m delta n)) % m ≤ n % m := by
          rw [Nat.div_eq_of_lt hF2_lt, Nat.mod_eq_of_lt hF2_lt]; omega
        have hu_def :
            (((2 * m + delta) - (x - wSeq m delta n)) / m / 2) * m +
              ((2 * m + delta) - (x - wSeq m delta n)) % m =
              (2 * m + delta) - (x - wSeq m delta n) := by
          rw [Nat.div_eq_of_lt hF2_lt, Nat.mod_eq_of_lt hF2_lt]; omega
        have hu_le_D :
            (((2 * m + delta) - (x - wSeq m delta n)) / m / 2) * m +
              ((2 * m + delta) - (x - wSeq m delta n)) % m ≤ n % dJump m delta := by
          rw [hu_def]; omega
        obtain ⟨hle_n, hdiff⟩ := wSeq_sub_within_D hm delta n _ hu_le_D
        have heval := eval_f_witness hm (n % m) ((2 * m + delta) - (x - wSeq m delta n)) hm_lt hpar
        rw [Nat.add_assoc, heval] at hdiff
        right; right
        refine ⟨by omega, n - ((((2 * m + delta) - (x - wSeq m delta n)) / m / 2) * m +
          ((2 * m + delta) - (x - wSeq m delta n)) % m), ?_⟩
        omega
      · -- x - wSeq n <= m + delta
        have hr_le_s2 : x - wSeq m delta n ≤ m + delta := by omega
        have hF2_eq : (2 * m + delta) - (x - wSeq m delta n) = ((m + delta) - (x - wSeq m delta n)) + m := by
          omega
        have hF2_div :
            ((2 * m + delta) - (x - wSeq m delta n)) / m =
              ((m + delta) - (x - wSeq m delta n)) / m + 1 := by
          rw [hF2_eq, Nat.add_div_right _ hm]
        have hF2_mod :
            ((2 * m + delta) - (x - wSeq m delta n)) % m =
              ((m + delta) - (x - wSeq m delta n)) % m := by
          rw [hF2_eq, Nat.add_mod_right]
        have h2m : 0 < 2 * m := by omega
        have hdel_eq := Nat.div_add_mod delta (2 * m)
        have hd_lt := Nat.mod_lt delta h2m
        have hdel_decomp : delta = 2 * (delta / (2 * m)) * m + delta % (2 * m) := by
          have : 2 * m * (delta / (2 * m)) = 2 * (delta / (2 * m)) * m := by ac_rfl
          omega
        by_cases hmatch1 :
            (((m + delta) - (x - wSeq m delta n)) / m % 2 = 0) ↔
              ((m + delta) - (x - wSeq m delta n)) % m ≤ n % m
        · -- F1 = (m + delta) - (x - wSeq n) matches!
          have hu1_bound :
              (((m + delta) - (x - wSeq m delta n)) / m / 2) * m +
                ((m + delta) - (x - wSeq m delta n)) % m ≤ dJump m delta - 1 := by
            by_cases hdm : delta % (2 * m) ≤ m
            · have hD_def : dJump m delta = (delta / (2 * m) + 1) * m := by
                unfold dJump; dsimp only; simp [hdm]
              rw [hD_def]
              have ha_case1 : n % m = m - 1 := by
                have hn1 : n + 1 = (n / dJump m delta + 1) * dJump m delta := by
                  have := Nat.div_add_mod n (dJump m delta)
                  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / dJump m delta) (dJump m delta)]; omega
                have h_mod_eq : (n + 1) % m = 0 := by
                  rw [hn1, hD_def, ← Nat.mul_assoc, Nat.mul_mod_left]
                have hm_div := Nat.div_add_mod n m
                by_cases ha_eq : n % m = m - 1
                · exact ha_eq
                · exfalso
                  have h1 : n + 1 = m * (n / m) + (n % m + 1) := by omega
                  have h2 : (n + 1) % m = n % m + 1 := by
                    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                  omega
              have hm_lt_r : m < x - wSeq m delta n := by rcases hrs1_or with h | h <;> omega
              have hF1_lt : (m + delta) - (x - wSeq m delta n) < (2 * (delta / (2 * m)) + 2) * m := by
                have h2q2 : (2 * (delta / (2 * m)) + 2) * m = 2 * (delta / (2 * m)) * m + 2 * m := by
                  rw [Nat.add_mul]
                omega
              have hF1_div_le : ((m + delta) - (x - wSeq m delta n)) / m ≤ 2 * (delta / (2 * m)) + 1 := by
                by_cases hge : 2 * (delta / (2 * m)) + 2 ≤ ((m + delta) - (x - wSeq m delta n)) / m
                · exfalso
                  have : (2 * (delta / (2 * m)) + 2) * m ≤
                      (((m + delta) - (x - wSeq m delta n)) / m) * m := Nat.mul_le_mul_right m hge
                  have := Nat.div_add_mod ((m + delta) - (x - wSeq m delta n)) m
                  rw [Nat.mul_comm m _] at this
                  omega
                · omega
              have hF1_div2 : ((m + delta) - (x - wSeq m delta n)) / m / 2 ≤ delta / (2 * m) := by omega
              have hmul : (((m + delta) - (x - wSeq m delta n)) / m / 2) * m ≤ (delta / (2 * m)) * m :=
                Nat.mul_le_mul_right m hF1_div2
              have hmod : ((m + delta) - (x - wSeq m delta n)) % m < m := Nat.mod_lt _ hm
              have hq1 : (delta / (2 * m) + 1) * m = (delta / (2 * m)) * m + m := by
                rw [Nat.add_mul, Nat.one_mul]
              omega
            · -- Case 2: m < d < 2m
              have hD_def : dJump m delta = (delta / (2 * m)) * m + delta % (2 * m) := by
                unfold dJump; dsimp only; simp [hdm]
              rw [hD_def]
              have h2qm : 2 * (delta / (2 * m)) * m = (delta / (2 * m)) * m + (delta / (2 * m)) * m := by
                have : 2 * (delta / (2 * m)) = delta / (2 * m) + delta / (2 * m) := by omega
                rw [this, Nat.add_mul]
              have hF1_lt : (m + delta) - (x - wSeq m delta n) < (2 * (delta / (2 * m)) + 1) * m + delta % (2 * m) := by
                have h2q1 : (2 * (delta / (2 * m)) + 1) * m = 2 * (delta / (2 * m)) * m + m := by
                  rw [Nat.add_mul, Nat.one_mul]
                omega
              by_cases hdiv_big : ((m + delta) - (x - wSeq m delta n)) / m = 2 * (delta / (2 * m)) + 2
              · have ht_eq : ((m + delta) - (x - wSeq m delta n)) / m / 2 = delta / (2 * m) + 1 := by
                  rw [hdiv_big]; omega
                have hF1_dm := Nat.div_add_mod ((m + delta) - (x - wSeq m delta n)) m
                rw [hdiv_big] at hF1_dm
                have h2q2 : m * (2 * (delta / (2 * m)) + 2) = 2 * (delta / (2 * m)) * m + 2 * m := by
                  rw [Nat.mul_comm, Nat.add_mul]
                have hq1 : (delta / (2 * m) + 1) * m = (delta / (2 * m)) * m + m := by
                  rw [Nat.add_mul, Nat.one_mul]
                rw [ht_eq]; omega
              · have hF1_div_le : ((m + delta) - (x - wSeq m delta n)) / m ≤ 2 * (delta / (2 * m)) + 1 := by
                  by_cases hgt : 2 * (delta / (2 * m)) + 3 ≤ ((m + delta) - (x - wSeq m delta n)) / m
                  · exfalso
                    have : (2 * (delta / (2 * m)) + 3) * m ≤
                        (((m + delta) - (x - wSeq m delta n)) / m) * m := Nat.mul_le_mul_right m hgt
                    have := Nat.div_add_mod ((m + delta) - (x - wSeq m delta n)) m
                    rw [Nat.mul_comm m _] at this
                    have h2q3 : (2 * (delta / (2 * m)) + 3) * m = 2 * (delta / (2 * m)) * m + 3 * m := by
                      rw [Nat.add_mul]
                    omega
                  · omega
                have hdiv2 : ((m + delta) - (x - wSeq m delta n)) / m / 2 ≤ delta / (2 * m) := by omega
                have hmul : (((m + delta) - (x - wSeq m delta n)) / m / 2) * m ≤ (delta / (2 * m)) * m :=
                  Nat.mul_le_mul_right m hdiv2
                have hmod : ((m + delta) - (x - wSeq m delta n)) % m < m := Nat.mod_lt _ hm
                omega
          have hu1_le :
              (((m + delta) - (x - wSeq m delta n)) / m / 2) * m +
                ((m + delta) - (x - wSeq m delta n)) % m ≤ n % dJump m delta := by omega
          obtain ⟨hle_n, hdiff⟩ := wSeq_sub_within_D hm delta n _ hu1_le
          have heval := eval_f_witness hm (n % m) ((m + delta) - (x - wSeq m delta n)) hm_lt hmatch1
          rw [Nat.add_assoc, heval] at hdiff
          right; left
          refine ⟨by omega, n - ((((m + delta) - (x - wSeq m delta n)) / m / 2) * m +
            ((m + delta) - (x - wSeq m delta n)) % m), ?_⟩
          omega
        · -- F2 = (2 * m + delta) - (x - wSeq n) matches!
          have hmatch2 :
              (((2 * m + delta) - (x - wSeq m delta n)) / m % 2 = 0) ↔
                ((2 * m + delta) - (x - wSeq m delta n)) % m ≤ n % m := by
            rw [hF2_div, hF2_mod]
            have hlt2 : ((m + delta) - (x - wSeq m delta n)) / m % 2 < 2 := Nat.mod_lt _ (by omega)
            omega
          have hu2_bound :
              (((2 * m + delta) - (x - wSeq m delta n)) / m / 2) * m +
                ((2 * m + delta) - (x - wSeq m delta n)) % m ≤ dJump m delta - 1 := by
            by_cases hdm : delta % (2 * m) ≤ m
            · have hD_def : dJump m delta = (delta / (2 * m) + 1) * m := by
                unfold dJump; dsimp only; simp [hdm]
              rw [hD_def]
              have ha_case1 : n % m = m - 1 := by
                have hn1 : n + 1 = (n / dJump m delta + 1) * dJump m delta := by
                  have := Nat.div_add_mod n (dJump m delta)
                  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / dJump m delta) (dJump m delta)]; omega
                have h_mod_eq : (n + 1) % m = 0 := by
                  rw [hn1, hD_def, ← Nat.mul_assoc, Nat.mul_mod_left]
                have hm_div := Nat.div_add_mod n m
                by_cases ha_eq : n % m = m - 1
                · exact ha_eq
                · exfalso
                  have h1 : n + 1 = m * (n / m) + (n % m + 1) := by omega
                  have h2 : (n + 1) % m = n % m + 1 := by
                    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                  omega
              have hm_lt_r : m < x - wSeq m delta n := by rcases hrs1_or with h | h <;> omega
              have hF1_lt : (m + delta) - (x - wSeq m delta n) < (2 * (delta / (2 * m)) + 1) * m := by
                have h2q1 : (2 * (delta / (2 * m)) + 1) * m = 2 * (delta / (2 * m)) * m + m := by
                  rw [Nat.add_mul, Nat.one_mul]
                omega
              have hF1_div_le : ((m + delta) - (x - wSeq m delta n)) / m ≤ 2 * (delta / (2 * m)) := by
                by_cases hgt : 2 * (delta / (2 * m)) + 1 ≤ ((m + delta) - (x - wSeq m delta n)) / m
                · exfalso
                  have : (2 * (delta / (2 * m)) + 1) * m ≤
                      (((m + delta) - (x - wSeq m delta n)) / m) * m := Nat.mul_le_mul_right m hgt
                  have := Nat.div_add_mod ((m + delta) - (x - wSeq m delta n)) m
                  rw [Nat.mul_comm m _] at this
                  omega
                · omega
              have hF2_div_le : ((2 * m + delta) - (x - wSeq m delta n)) / m ≤ 2 * (delta / (2 * m)) + 1 := by
                rw [hF2_div]; omega
              have hdiv2 : ((2 * m + delta) - (x - wSeq m delta n)) / m / 2 ≤ delta / (2 * m) := by omega
              have hmul : (((2 * m + delta) - (x - wSeq m delta n)) / m / 2) * m ≤ (delta / (2 * m)) * m :=
                Nat.mul_le_mul_right m hdiv2
              have hmod : ((2 * m + delta) - (x - wSeq m delta n)) % m < m := Nat.mod_lt _ hm
              have hq1 : (delta / (2 * m) + 1) * m = (delta / (2 * m)) * m + m := by
                rw [Nat.add_mul, Nat.one_mul]
              omega
            · -- Case 2: m < d < 2m
              have hD_def : dJump m delta = (delta / (2 * m)) * m + delta % (2 * m) := by
                unfold dJump; dsimp only; simp [hdm]
              rw [hD_def]
              have h2qm : 2 * (delta / (2 * m)) * m = (delta / (2 * m)) * m + (delta / (2 * m)) * m := by
                have : 2 * (delta / (2 * m)) = delta / (2 * m) + delta / (2 * m) := by omega
                rw [this, Nat.add_mul]
              by_cases hdiv3 : ((2 * m + delta) - (x - wSeq m delta n)) / m = 2 * (delta / (2 * m)) + 3
              · have ht_eq : ((2 * m + delta) - (x - wSeq m delta n)) / m / 2 = delta / (2 * m) + 1 := by
                  rw [hdiv3]; omega
                have hF2_dm := Nat.div_add_mod ((2 * m + delta) - (x - wSeq m delta n)) m
                rw [hdiv3] at hF2_dm
                have h2q3 : m * (2 * (delta / (2 * m)) + 3) = 2 * (delta / (2 * m)) * m + 3 * m := by
                  rw [Nat.mul_comm, Nat.add_mul]
                have hq1 : (delta / (2 * m) + 1) * m = (delta / (2 * m)) * m + m := by
                  rw [Nat.add_mul, Nat.one_mul]
                rw [ht_eq]; omega
              · by_cases hdiv2 : ((2 * m + delta) - (x - wSeq m delta n)) / m = 2 * (delta / (2 * m)) + 2
                · have ht_eq : ((2 * m + delta) - (x - wSeq m delta n)) / m / 2 = delta / (2 * m) + 1 := by
                    rw [hdiv2]; omega
                  have heven2 : ((2 * m + delta) - (x - wSeq m delta n)) / m % 2 = 0 := by
                    rw [hdiv2]; omega
                  have hca : ((2 * m + delta) - (x - wSeq m delta n)) % m ≤ n % m := hmatch2.1 heven2
                  have hF2_dm := Nat.div_add_mod ((2 * m + delta) - (x - wSeq m delta n)) m
                  rw [hdiv2] at hF2_dm
                  have h2q2 : m * (2 * (delta / (2 * m)) + 2) = 2 * (delta / (2 * m)) * m + 2 * m := by
                    rw [Nat.mul_comm, Nat.add_mul]
                  have hc_lt : ((2 * m + delta) - (x - wSeq m delta n)) % m < delta % (2 * m) - m := by
                    by_cases hc_ge : delta % (2 * m) - m ≤ ((2 * m + delta) - (x - wSeq m delta n)) % m
                    · exfalso
                      have hr_le_m : x - wSeq m delta n ≤ m := by omega
                      have hm_a_le_r : m - n % m ≤ x - wSeq m delta n := by omega
                      exact hrs1 ⟨hm_a_le_r, hr_le_m⟩
                    · omega
                  have hq1 : (delta / (2 * m) + 1) * m = (delta / (2 * m)) * m + m := by
                    rw [Nat.add_mul, Nat.one_mul]
                  rw [ht_eq]; omega
                · have hF2_div_le : ((2 * m + delta) - (x - wSeq m delta n)) / m ≤ 2 * (delta / (2 * m)) + 1 := by
                    by_cases hgt : 2 * (delta / (2 * m)) + 4 ≤ ((2 * m + delta) - (x - wSeq m delta n)) / m
                    · exfalso
                      have : (2 * (delta / (2 * m)) + 4) * m ≤
                          (((2 * m + delta) - (x - wSeq m delta n)) / m) * m := Nat.mul_le_mul_right m hgt
                      have := Nat.div_add_mod ((2 * m + delta) - (x - wSeq m delta n)) m
                      rw [Nat.mul_comm m _] at this
                      have h2q4 : (2 * (delta / (2 * m)) + 4) * m = 2 * (delta / (2 * m)) * m + 4 * m := by
                        rw [Nat.add_mul]
                      omega
                    · omega
                  have hdiv_t : ((2 * m + delta) - (x - wSeq m delta n)) / m / 2 ≤ delta / (2 * m) := by omega
                  have hmul : (((2 * m + delta) - (x - wSeq m delta n)) / m / 2) * m ≤ (delta / (2 * m)) * m :=
                    Nat.mul_le_mul_right m hdiv_t
                  have hmod : ((2 * m + delta) - (x - wSeq m delta n)) % m < m := Nat.mod_lt _ hm
                  omega
          have hu2_le :
              (((2 * m + delta) - (x - wSeq m delta n)) / m / 2) * m +
                ((2 * m + delta) - (x - wSeq m delta n)) % m ≤ n % dJump m delta := by omega
          obtain ⟨hle_n, hdiff⟩ := wSeq_sub_within_D hm delta n _ hu2_le
          have heval := eval_f_witness hm (n % m) ((2 * m + delta) - (x - wSeq m delta n)) hm_lt hmatch2
          rw [Nat.add_assoc, heval] at hdiff
          right; right
          refine ⟨by omega, n - ((((2 * m + delta) - (x - wSeq m delta n)) / m / 2) * m +
            ((2 * m + delta) - (x - wSeq m delta n)) % m), ?_⟩
          omega
  · -- Case A: n % D < D - 1, so gap <= m + 1, hence 1 <= r <= m and n % m = m - 1
    have hm_end : n % m = m - 1 := by
      by_cases hmeq : n % m = m - 1
      · exact hmeq
      · exfalso
        simp [hD_end, hmeq] at hstep
        omega
    have hr_le_m : x - wSeq m delta n ≤ m := by
      simp [hD_end, hm_end] at hstep
      omega
    by_cases hD_fit : m - (x - wSeq m delta n) ≤ n % dJump m delta
    · obtain ⟨hle_n, hdiff⟩ := wSeq_sub_within_D hm delta n (m - (x - wSeq m delta n)) hD_fit
      have hdiv0 : (m - (x - wSeq m delta n) + (m - 1 - n % m)) / m = 0 := by
        rw [hm_end]; exact Nat.div_eq_of_lt (by omega)
      rw [hdiv0, Nat.mul_zero, Nat.add_zero] at hdiff
      left
      refine ⟨by omega, n - (m - (x - wSeq m delta n)), ?_⟩
      omega
    · have hj_lt : n % dJump m delta < m - (x - wSeq m delta n) := by omega
      have hD_div := Nat.div_add_mod n (dJump m delta)
      have hn_ge_D : dJump m delta ≤ n := by
        by_cases h0 : n / dJump m delta = 0
        · rw [h0, Nat.mul_zero, Nat.zero_add] at hD_div
          rw [hD_div] at hj_lt
          have hm_div := Nat.div_add_mod n m
          have hm0 : 0 ≤ m * (n / m) := Nat.zero_le _
          omega
        · have : 1 ≤ n / dJump m delta := Nat.pos_of_ne_zero h0
          have : dJump m delta * 1 ≤ dJump m delta * (n / dJump m delta) := Nat.mul_le_mul_left _ this
          omega
      have hle_n : m - (x - wSeq m delta n) ≤ n := by omega
      have hk_div_m : (n - (m - (x - wSeq m delta n))) / m = n / m := by
        rw [div_eq_iff_bounds hm]
        have hdm := Nat.div_add_mod n m
        rw [hm_end] at hdm
        have hcomm : m * (n / m) = (n / m) * m := Nat.mul_comm _ _
        constructor
        · omega
        · rw [Nat.add_mul, Nat.one_mul]; omega
      have hk_div_D : (n - (m - (x - wSeq m delta n))) / dJump m delta + 1 = n / dJump m delta := by
        have hpos : 1 ≤ n / dJump m delta := Nat.div_pos hn_ge_D hDpos
        have hkD : (n - (m - (x - wSeq m delta n))) / dJump m delta = n / dJump m delta - 1 := by
          rw [div_eq_iff_bounds hDpos]
          have hcomm : dJump m delta * (n / dJump m delta) = (n / dJump m delta) * dJump m delta :=
            Nat.mul_comm _ _
          have h1 : (n / dJump m delta - 1) * dJump m delta + dJump m delta =
              dJump m delta * (n / dJump m delta) := by
            have hadd : (n / dJump m delta - 1) * dJump m delta + 1 * dJump m delta =
                (n / dJump m delta - 1 + 1) * dJump m delta := (Nat.add_mul _ 1 _).symm
            rw [Nat.one_mul] at hadd
            have hsub : n / dJump m delta - 1 + 1 = n / dJump m delta := by omega
            rw [hsub] at hadd
            rw [hcomm]; exact hadd
          have h2 : (n / dJump m delta - 1 + 1) * dJump m delta =
              dJump m delta * (n / dJump m delta) := by
            have hsub : n / dJump m delta - 1 + 1 = n / dJump m delta := by omega
            rw [hsub, hcomm]
          omega
        omega
      have hw_diff := wSeq_sub_cross_D m delta n (m - (x - wSeq m delta n)) hk_div_m hk_div_D hle_n
      right; right
      refine ⟨by omega, n - (m - (x - wSeq m delta n)), ?_⟩
      omega

/-! ## Theorem 3: Exact Equality W = W_0 (Unconditional Winning Ways Theorem) -/

theorem vWall_eq_zero_iff_mem_wSeq (hm : 0 < m) (hdel : 0 < delta) (x : Nat) :
    vWall m (m + delta) x = 0 ↔ ∃ n, wSeq m delta n = x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have hs1 : 0 < m := hm
    have hs2 : 0 < m + delta := by omega
    constructor
    · intro hv0
      by_cases hex : ∃ n, wSeq m delta n = x
      · exact hex
      exfalso
      have hnot : ∀ n, wSeq m delta n ≠ x := fun n heq => hex ⟨n, heq⟩
      have hreach := wSeq_reach hm hdel x hnot
      have h0spec := (vWall_eq_zero_iff hs1 hs2 x).1 hv0
      rcases hreach with ⟨hle, k, hk⟩ | ⟨hle, k, hk⟩ | ⟨hle, k, hk⟩
      · have hlt : x - m < x := by omega
        have hv_sub : vWall m (m + delta) (x - m) = 0 := (ih (x - m) hlt).2 ⟨k, hk⟩
        exact h0spec.1 hle hv_sub
      · have hlt : x - (m + delta) < x := by omega
        have hv_sub : vWall m (m + delta) (x - (m + delta)) = 0 := (ih (x - (m + delta)) hlt).2 ⟨k, hk⟩
        exact h0spec.2.1 hle hv_sub
      · have hlt : x - (2 * m + delta) < x := by omega
        have hv_sub : vWall m (m + delta) (x - (2 * m + delta)) = 0 := (ih (x - (2 * m + delta)) hlt).2 ⟨k, hk⟩
        have heq_s3 : m + (m + delta) = 2 * m + delta := by omega
        rw [heq_s3] at h0spec
        exact h0spec.2.2 hle hv_sub
    · rintro ⟨n, hwn⟩
      subst hwn
      rw [vWall_eq_zero_iff hs1 hs2]
      refine ⟨?_, ?_, ?_⟩
      · intro hle h0
        have hlt : wSeq m delta n - m < wSeq m delta n := by omega
        obtain ⟨k, hk⟩ := (ih (wSeq m delta n - m) hlt).1 h0
        have hkn : k < n := by
          by_cases hge : n ≤ k
          · exfalso
            by_cases heq : n = k
            · subst heq; omega
            · have := wSeq_strictMono hm delta (by omega : n < k); omega
          · omega
        have hanti := (wSeq_anticollision hm hdel hkn).1
        omega
      · intro hle h0
        have hlt : wSeq m delta n - (m + delta) < wSeq m delta n := by omega
        obtain ⟨k, hk⟩ := (ih (wSeq m delta n - (m + delta)) hlt).1 h0
        have hkn : k < n := by
          by_cases hge : n ≤ k
          · exfalso
            by_cases heq : n = k
            · subst heq; omega
            · have := wSeq_strictMono hm delta (by omega : n < k); omega
          · omega
        have hanti := (wSeq_anticollision hm hdel hkn).2.1
        omega
      · intro hle h0
        have heq_s3 : m + (m + delta) = 2 * m + delta := by omega
        rw [heq_s3] at hle h0
        have hlt : wSeq m delta n - (2 * m + delta) < wSeq m delta n := by omega
        obtain ⟨k, hk⟩ := (ih (wSeq m delta n - (2 * m + delta)) hlt).1 h0
        have hkn : k < n := by
          by_cases hge : n ≤ k
          · exfalso
            by_cases heq : n = k
            · subst heq; omega
            · have := wSeq_strictMono hm delta (by omega : n < k); omega
          · omega
        have hanti := (wSeq_anticollision hm hdel hkn).2.2
        omega

end AdditiveSub
