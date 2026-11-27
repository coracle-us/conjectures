import Conjectures.CholletOrder10.BernsteinReal

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace CholletOrder10.CertsN10P3

open Polynomial CholletOrder10

noncomputable def schedN10P3 : RealSchedule where
  t1 := Polynomial.C (161 / 100 : ℝ)
  t2 := Polynomial.C (103 / 100 : ℝ)
  mu := Polynomial.C (21 / 20 : ℝ) + Polynomial.C (1 / 2 : ℝ) * Polynomial.X

private def t1_s : ScaledIPoly := ⟨[1], 161, 100⟩
private def t2_s : ScaledIPoly := ⟨[1], 103, 100⟩
private def mu_s : ScaledIPoly := ⟨[21, 10], 1, 20⟩

private theorem t1_s_eq : t1_s.toRealPoly = schedN10P3.t1 := by
  simpa [t1_s, schedN10P3] using ScaledIPoly.toRealPoly_const 1 161 100 (161 / 100 : ℝ) (by norm_num)
private theorem t2_s_eq : t2_s.toRealPoly = schedN10P3.t2 := by
  simpa [t2_s, schedN10P3] using ScaledIPoly.toRealPoly_const 1 103 100 (103 / 100 : ℝ) (by norm_num)
private theorem mu_s_eq : mu_s.toRealPoly = schedN10P3.mu := by
  simpa [mu_s, schedN10P3] using ScaledIPoly.toRealPoly_lin 21 10 1 20 (21 / 20 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)

private def t1m1_s : ScaledIPoly := ⟨[1], 61, 100⟩
private theorem t1m1_s_eq : t1m1_s.toRealPoly = schedN10P3.t1 - 1 := by
  have h := ScaledIPoly.recurrence_eq 61 161 100 t1m1_s t1_s ScaledIPoly.one ScaledIPoly.one ScaledIPoly.one rfl
  simpa [t1_s_eq] using h
private def t2m1_s : ScaledIPoly := ⟨[1], 3, 100⟩
private theorem t2m1_s_eq : t2m1_s.toRealPoly = schedN10P3.t2 - 1 := by
  have h := ScaledIPoly.recurrence_eq 3 103 100 t2m1_s t2_s ScaledIPoly.one ScaledIPoly.one ScaledIPoly.one rfl
  simpa [t2_s_eq] using h
private def t1sq_s : ScaledIPoly := ⟨[1], 25921, 10000⟩
private theorem t1sq_s_eq : t1sq_s.toRealPoly = schedN10P3.t1 ^ 2 := by
  have h := ScaledIPoly.mul_eq 1 1 t1sq_s t1_s t1_s rfl
  simpa [t1_s_eq, sq] using h
private def t2sq_s : ScaledIPoly := ⟨[1], 10609, 10000⟩
private theorem t2sq_s_eq : t2sq_s.toRealPoly = schedN10P3.t2 ^ 2 := by
  have h := ScaledIPoly.mul_eq 1 1 t2sq_s t2_s t2_s rfl
  simpa [t2_s_eq, sq] using h
private def mu2_s : ScaledIPoly := ⟨[441, 420, 100], 1, 400⟩
private theorem mu2_s_eq : mu2_s.toRealPoly = schedN10P3.mu ^ 2 := by
  have h := ScaledIPoly.mul_eq 1 1 mu2_s mu_s mu_s rfl
  simpa [mu_s_eq, sq] using h
private def w2_s : ScaledIPoly := ⟨[1], 16583, 10000⟩
private theorem w2_s_eq : w2_s.toRealPoly = schedN10P3.t1 * schedN10P3.t2 := by
  have h := ScaledIPoly.mul_eq 1 1 w2_s t1_s t2_s rfl
  simpa [t1_s_eq, t2_s_eq] using h
private def t1sq_t2sq_s : ScaledIPoly := ⟨[1], 274995889, 100000000⟩
private theorem t1sq_t2sq_s_eq : t1sq_t2sq_s.toRealPoly = schedN10P3.t1 ^ 2 * schedN10P3.t2 ^ 2 := by
  have h := ScaledIPoly.mul_eq 1 1 t1sq_t2sq_s t1sq_s t2sq_s rfl
  simpa [t1sq_s_eq, t2sq_s_eq] using h
private def sum_detD_s : ScaledIPoly := ⟨[18265, 15312, 18265], 1, 20000⟩
private theorem sum_detD_s_eq : sum_detD_s.toRealPoly = cPoly ^ 2 * schedN10P3.t1 ^ 2 + sPoly ^ 2 * schedN10P3.t2 ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 25921 10609 sum_detD_s cSq_s t1sq_s sSq_s t2sq_s rfl
  simpa [cSq_s_eq, sSq_s_eq, t1sq_s_eq, t2sq_s_eq] using h
private def sum_quad_s : ScaledIPoly := ⟨[18265, -15312, 18265], 1, 20000⟩
private theorem sum_quad_s_eq : sum_quad_s.toRealPoly = cPoly ^ 2 * schedN10P3.t2 ^ 2 + sPoly ^ 2 * schedN10P3.t1 ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 10609 25921 sum_quad_s cSq_s t2sq_s sSq_s t1sq_s rfl
  simpa [cSq_s_eq, sSq_s_eq, t1sq_s_eq, t2sq_s_eq] using h
private def d00_s : ScaledIPoly := ⟨[20921, 10000, 20921], 1, 20000⟩
private theorem d00_s_eq : d00_s.toRealPoly = d00Poly schedN10P3 := by
  have h := ScaledIPoly.recurrence_eq 1 25921 5000 d00_s c2_s t1sq_s sSq_s ScaledIPoly.one rfl
  simpa [d00Poly, c2_s_eq, t1sq_s_eq, sSq_s_eq] using h
private def d11_s : ScaledIPoly := ⟨[5609, -10000, 5609], 1, 20000⟩
private theorem d11_s_eq : d11_s.toRealPoly = d11Poly schedN10P3 := by
  have h := ScaledIPoly.recurrence_eq 1 10609 5000 d11_s c2_s t2sq_s cSq_s ScaledIPoly.one rfl
  simpa [d11Poly, c2_s_eq, t2sq_s_eq, cSq_s_eq] using h
private def detD_s : ScaledIPoly := ⟨[1061447, -1760000, 1061447], 87, 200000000⟩
private theorem detD_s_eq : detD_s.toRealPoly = detDPoly schedN10P3 := by
  have h := ScaledIPoly.recurrence_eq 87 274995889 10000 detD_s c2_s t1sq_t2sq_s sum_detD_s ScaledIPoly.one rfl
  simpa [detDPoly, c2_s_eq, t1sq_t2sq_s_eq, sum_detD_s_eq] using h
private def quad_s : ScaledIPoly := ⟨[95, -176, 95], 87, 20000⟩
private theorem quad_s_eq : quad_s.toRealPoly = quadPoly schedN10P3 := by
  have h := ScaledIPoly.recurrence_eq 87 1 10000 quad_s sum_quad_s ScaledIPoly.one c2_s ScaledIPoly.one rfl
  simpa [quadPoly, sum_quad_s_eq, c2_s_eq] using h
private def lam00_s : ScaledIPoly := ⟨[1, -2, 2, -2, 1], 253478241, 800000000⟩
private theorem lam00_s_eq : lam00_s.toRealPoly = d00Poly schedN10P3 * quadPoly schedN10P3 - detDPoly schedN10P3 * cPoly ^ 2 := by
  have h := ScaledIPoly.recurrence_eq 2913543 2 1 lam00_s d00_s quad_s detD_s cSq_s rfl
  simpa [d00_s_eq, quad_s_eq, detD_s_eq, cSq_s_eq] using h
private def lam11_s : ScaledIPoly := ⟨[1, 2, 2, 2, 1], 370881, 800000000⟩
private theorem lam11_s_eq : lam11_s.toRealPoly = d11Poly schedN10P3 * quadPoly schedN10P3 - detDPoly schedN10P3 * sPoly ^ 2 := by
  have h := ScaledIPoly.recurrence_eq 4263 2 1 lam11_s d11_s quad_s detD_s sSq_s rfl
  simpa [d11_s_eq, quad_s_eq, detD_s_eq, sSq_s_eq] using h
private def trLam_s : ScaledIPoly := ⟨[16769, -33440, 33538, -33440, 16769], 7569, 400000000⟩
private theorem trLam_s_eq : trLam_s.toRealPoly = trLamPoly schedN10P3 := by
  have h := ScaledIPoly.addProd_eq 2 33489 49 trLam_s lam00_s ScaledIPoly.one lam11_s ScaledIPoly.one rfl
  simpa [trLamPoly, lam00_s_eq, lam11_s_eq] using h

theorem param_t1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (schedN10P3.t1 - 1).eval r := by
  intro r hr
  rw [← t1m1_s_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 t1m1_s
    [(7, 10, 10, 1, [1])]
    rfl rfl rfl r (by simpa using hr)

theorem param_t2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (schedN10P3.t2 - 1).eval r := by
  intro r hr
  rw [← t2m1_s_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 t2m1_s
    [(7, 10, 10, 1, [1])]
    rfl rfl rfl r (by simpa using hr)

theorem param_c2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (c2Poly).eval r := by
  intro r hr
  rw [← c2_s_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 c2_s
    [(7, 10, 10, 1, [149, 340, 200])]
    rfl rfl rfl r (by simpa using hr)

theorem param_d00_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (d00Poly schedN10P3).eval r := by
  intro r hr
  rw [← d00_s_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 d00_s
    [(7, 10, 10, 1, [3817229, 8813140, 5184200])]
    rfl rfl rfl r (by simpa using hr)

theorem param_detD_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (detDPoly schedN10P3).eval r := by
  intro r hr
  rw [← detD_s_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 detD_s
    [(7, 10, 10, 1, [34955603, 61691980, 36289400])]
    rfl rfl rfl r (by simpa using hr)

theorem param_quad_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (quadPoly schedN10P3).eval r := by
  intro r hr
  rw [← quad_s_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 quad_s
    [(7, 10, 10, 5, [367, 476, 280])]
    rfl rfl rfl r (by simpa using hr)

theorem param_trLam_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (trLamPoly schedN10P3).eval r := by
  intro r hr
  rw [← trLam_s_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 trLam_s
    [(7, 10, 10, 1, [23509369, 56127880, 38680800, 6664000, 1960000])]
    rfl rfl rfl r (by simpa using hr)

private def t1Pow0_s : ScaledIPoly := ScaledIPoly.one
private theorem t1Pow0_s_eq : t1Pow0_s.toRealPoly = (schedN10P3.t1) ^ 0 := by simp [t1Pow0_s]
private def t1Pow1_s : ScaledIPoly := ⟨[1], 161, 100⟩
private theorem t1Pow1_s_eq : t1Pow1_s.toRealPoly = (schedN10P3.t1) ^ 1 := by
  have h := ScaledIPoly.mul_eq 1 1 t1Pow1_s t1Pow0_s t1_s rfl
  simpa [t1Pow0_s_eq, t1_s_eq, pow_succ] using h
private def t1Pow2_s : ScaledIPoly := ⟨[1], 25921, 10000⟩
private theorem t1Pow2_s_eq : t1Pow2_s.toRealPoly = (schedN10P3.t1) ^ 2 := by
  have h := ScaledIPoly.mul_eq 1 1 t1Pow2_s t1Pow1_s t1_s rfl
  simpa [t1Pow1_s_eq, t1_s_eq, pow_succ] using h
private def t1Pow3_s : ScaledIPoly := ⟨[1], 4173281, 1000000⟩
private theorem t1Pow3_s_eq : t1Pow3_s.toRealPoly = (schedN10P3.t1) ^ 3 := by
  have h := ScaledIPoly.mul_eq 1 1 t1Pow3_s t1Pow2_s t1_s rfl
  simpa [t1Pow2_s_eq, t1_s_eq, pow_succ] using h
private def t1Pow4_s : ScaledIPoly := ⟨[1], 671898241, 100000000⟩
private theorem t1Pow4_s_eq : t1Pow4_s.toRealPoly = (schedN10P3.t1) ^ 4 := by
  have h := ScaledIPoly.mul_eq 1 1 t1Pow4_s t1Pow3_s t1_s rfl
  simpa [t1Pow3_s_eq, t1_s_eq, pow_succ] using h
private def t1Pow5_s : ScaledIPoly := ⟨[1], 108175616801, 10000000000⟩
private theorem t1Pow5_s_eq : t1Pow5_s.toRealPoly = (schedN10P3.t1) ^ 5 := by
  have h := ScaledIPoly.mul_eq 1 1 t1Pow5_s t1Pow4_s t1_s rfl
  simpa [t1Pow4_s_eq, t1_s_eq, pow_succ] using h
private def t1Pow6_s : ScaledIPoly := ⟨[1], 17416274304961, 1000000000000⟩
private theorem t1Pow6_s_eq : t1Pow6_s.toRealPoly = (schedN10P3.t1) ^ 6 := by
  have h := ScaledIPoly.mul_eq 1 1 t1Pow6_s t1Pow5_s t1_s rfl
  simpa [t1Pow5_s_eq, t1_s_eq, pow_succ] using h
private def t1Pow7_s : ScaledIPoly := ⟨[1], 2804020163098721, 100000000000000⟩
private theorem t1Pow7_s_eq : t1Pow7_s.toRealPoly = (schedN10P3.t1) ^ 7 := by
  have h := ScaledIPoly.mul_eq 1 1 t1Pow7_s t1Pow6_s t1_s rfl
  simpa [t1Pow6_s_eq, t1_s_eq, pow_succ] using h
private def t1Pow8_s : ScaledIPoly := ⟨[1], 451447246258894081, 10000000000000000⟩
private theorem t1Pow8_s_eq : t1Pow8_s.toRealPoly = (schedN10P3.t1) ^ 8 := by
  have h := ScaledIPoly.mul_eq 1 1 t1Pow8_s t1Pow7_s t1_s rfl
  simpa [t1Pow7_s_eq, t1_s_eq, pow_succ] using h

private def t2Pow0_s : ScaledIPoly := ScaledIPoly.one
private theorem t2Pow0_s_eq : t2Pow0_s.toRealPoly = (schedN10P3.t2) ^ 0 := by simp [t2Pow0_s]
private def t2Pow1_s : ScaledIPoly := ⟨[1], 103, 100⟩
private theorem t2Pow1_s_eq : t2Pow1_s.toRealPoly = (schedN10P3.t2) ^ 1 := by
  have h := ScaledIPoly.mul_eq 1 1 t2Pow1_s t2Pow0_s t2_s rfl
  simpa [t2Pow0_s_eq, t2_s_eq, pow_succ] using h
private def t2Pow2_s : ScaledIPoly := ⟨[1], 10609, 10000⟩
private theorem t2Pow2_s_eq : t2Pow2_s.toRealPoly = (schedN10P3.t2) ^ 2 := by
  have h := ScaledIPoly.mul_eq 1 1 t2Pow2_s t2Pow1_s t2_s rfl
  simpa [t2Pow1_s_eq, t2_s_eq, pow_succ] using h
private def t2Pow3_s : ScaledIPoly := ⟨[1], 1092727, 1000000⟩
private theorem t2Pow3_s_eq : t2Pow3_s.toRealPoly = (schedN10P3.t2) ^ 3 := by
  have h := ScaledIPoly.mul_eq 1 1 t2Pow3_s t2Pow2_s t2_s rfl
  simpa [t2Pow2_s_eq, t2_s_eq, pow_succ] using h
private def t2Pow4_s : ScaledIPoly := ⟨[1], 112550881, 100000000⟩
private theorem t2Pow4_s_eq : t2Pow4_s.toRealPoly = (schedN10P3.t2) ^ 4 := by
  have h := ScaledIPoly.mul_eq 1 1 t2Pow4_s t2Pow3_s t2_s rfl
  simpa [t2Pow3_s_eq, t2_s_eq, pow_succ] using h
private def t2Pow5_s : ScaledIPoly := ⟨[1], 11592740743, 10000000000⟩
private theorem t2Pow5_s_eq : t2Pow5_s.toRealPoly = (schedN10P3.t2) ^ 5 := by
  have h := ScaledIPoly.mul_eq 1 1 t2Pow5_s t2Pow4_s t2_s rfl
  simpa [t2Pow4_s_eq, t2_s_eq, pow_succ] using h
private def t2Pow6_s : ScaledIPoly := ⟨[1], 1194052296529, 1000000000000⟩
private theorem t2Pow6_s_eq : t2Pow6_s.toRealPoly = (schedN10P3.t2) ^ 6 := by
  have h := ScaledIPoly.mul_eq 1 1 t2Pow6_s t2Pow5_s t2_s rfl
  simpa [t2Pow5_s_eq, t2_s_eq, pow_succ] using h
private def t2Pow7_s : ScaledIPoly := ⟨[1], 122987386542487, 100000000000000⟩
private theorem t2Pow7_s_eq : t2Pow7_s.toRealPoly = (schedN10P3.t2) ^ 7 := by
  have h := ScaledIPoly.mul_eq 1 1 t2Pow7_s t2Pow6_s t2_s rfl
  simpa [t2Pow6_s_eq, t2_s_eq, pow_succ] using h
private def t2Pow8_s : ScaledIPoly := ⟨[1], 12667700813876161, 10000000000000000⟩
private theorem t2Pow8_s_eq : t2Pow8_s.toRealPoly = (schedN10P3.t2) ^ 8 := by
  have h := ScaledIPoly.mul_eq 1 1 t2Pow8_s t2Pow7_s t2_s rfl
  simpa [t2Pow7_s_eq, t2_s_eq, pow_succ] using h

private def detDPow0_s : ScaledIPoly := ScaledIPoly.one
private theorem detDPow0_s_eq : detDPow0_s.toRealPoly = (detDPoly schedN10P3) ^ 0 := by simp [detDPow0_s]
private def detDPow1_s : ScaledIPoly := ⟨[1061447, -1760000, 1061447], 87, 200000000⟩
private theorem detDPow1_s_eq : detDPow1_s.toRealPoly = (detDPoly schedN10P3) ^ 1 := by
  have h := ScaledIPoly.mul_eq 1 1 detDPow1_s detDPow0_s detD_s rfl
  simpa [detDPow0_s_eq, detD_s_eq, pow_succ] using h
private def detDPow2_s : ScaledIPoly := ⟨[1126669733809, -3736293440000, 5350939467618, -3736293440000, 1126669733809], 7569, 40000000000000000⟩
private theorem detDPow2_s_eq : detDPow2_s.toRealPoly = (detDPoly schedN10P3) ^ 2 := by
  have h := ScaledIPoly.mul_eq 1 1 detDPow2_s detDPow1_s detD_s rfl
  simpa [detDPow1_s_eq, detD_s_eq, pow_succ] using h
private def detDPow3_s : ScaledIPoly := ⟨[1195900208942361623, -5948816194511520000, 13451515308427084869, -17349408389023040000, 13451515308427084869, -5948816194511520000, 1195900208942361623], 658503, 8000000000000000000000000⟩
private theorem detDPow3_s_eq : detDPow3_s.toRealPoly = (detDPoly schedN10P3) ^ 3 := by
  have h := ScaledIPoly.mul_eq 1 1 detDPow3_s detDPow2_s detD_s rfl
  simpa [detDPow2_s_eq, detD_s_eq, pow_succ] using h
private def detDPow4_s : ScaledIPoly := ⟨[1269384689081242917648481, -8419137470954225825920000, 26017371761005522070593924, -48404497532350677477760000, 59091099903848558305890886, -48404497532350677477760000, 26017371761005522070593924, -8419137470954225825920000, 1269384689081242917648481], 57289761, 1600000000000000000000000000000000⟩
private theorem detDPow4_s_eq : detDPow4_s.toRealPoly = (detDPoly schedN10P3) ^ 4 := by
  have h := ScaledIPoly.mul_eq 1 1 detDPow4_s detDPow3_s detD_s rfl
  simpa [detDPow3_s_eq, detD_s_eq, pow_succ] using h
private def detDPow5_s : ScaledIPoly := ⟨[1347384570071218051209227212007, -11170585263914937675306632800000, 43781127722554683890094136060035, -106105851202722698541226531200000, 175530047580181561414236272120070, -206757953215215521731839796800000, 175530047580181561414236272120070, -106105851202722698541226531200000, 43781127722554683890094136060035, -11170585263914937675306632800000, 1347384570071218051209227212007], 4984209207, 320000000000000000000000000000000000000000⟩
private theorem detDPow5_s_eq : detDPow5_s.toRealPoly = (detDPoly schedN10P3) ^ 5 := by
  have h := ScaledIPoly.mul_eq 1 1 detDPow5_s detDPow4_s detD_s rfl
  simpa [detDPow4_s_eq, detD_s_eq, pow_succ] using h
private def detDPow6_s : ScaledIPoly := ⟨[1430177309748384186801880596503194129, -14228381059952062620769439358793920000, 67561754051961176046430304763019164774, -201537506449899362695696156793969600000, 419533487208355428802104293683547911935, -641021230349126818183241273587939200000, 736525682486461273884951739034063882580, -641021230349126818183241273587939200000, 419533487208355428802104293683547911935, -201537506449899362695696156793969600000, 67561754051961176046430304763019164774, -14228381059952062620769439358793920000, 1430177309748384186801880596503194129], 433626201009, 64000000000000000000000000000000000000000000000000⟩
private theorem detDPow6_s_eq : detDPow6_s.toRealPoly = (detDPoly schedN10P3) ^ 6 := by
  have h := ScaledIPoly.mul_eq 1 1 detDPow6_s detDPow5_s detD_s rfl
  simpa [detDPow5_s_eq, detD_s_eq, pow_succ] using h
private def detDPow7_s : ScaledIPoly := ⟨[1518057414900493149928295753516525898644663, -17619784456100093181399168948919351669280000, 98273229233608157793437816724786228490512641, -347932741131120935689603794022476110015680000, 871731793901862157611087739874699779871537923, -1632710380985821497307109055549630275039200000, 2355292902909517304619572206274783878452563205, -2657105324956951069597808860952147033385600000, 2355292902909517304619572206274783878452563205, -1632710380985821497307109055549630275039200000, 871731793901862157611087739874699779871537923, -347932741131120935689603794022476110015680000, 98273229233608157793437816724786228490512641, -17619784456100093181399168948919351669280000, 1518057414900493149928295753516525898644663], 37725479487783, 12800000000000000000000000000000000000000000000000000000000⟩
private theorem detDPow7_s_eq : detDPow7_s.toRealPoly = (detDPoly schedN10P3) ^ 7 := by
  have h := ScaledIPoly.mul_eq 1 1 detDPow7_s detDPow6_s detD_s rfl
  simpa [detDPow6_s_eq, detD_s_eq, pow_succ] using h
private def detDPow8_s : ScaledIPoly := ⟨[1611337488873883752511939742682855865538681607361, -21374248401798943550990404209512684652916855040000, 136933982481935726017145667341855082676040652858888, -560975515078129357148490039472722560762417985280000, 1641970546182848406688890115955412578745470285006108, -3636595657308939592072576286219235218671253955840000, 6298885953891394131306859245627880264746134170012216, -8698727520746588568953971490760681644772089926400000, 9676542543753430711365205714543279825622331712515270, -8698727520746588568953971490760681644772089926400000, 6298885953891394131306859245627880264746134170012216, -3636595657308939592072576286219235218671253955840000, 1641970546182848406688890115955412578745470285006108, -560975515078129357148490039472722560762417985280000, 136933982481935726017145667341855082676040652858888, -21374248401798943550990404209512684652916855040000, 1611337488873883752511939742682855865538681607361], 3282116715437121, 2560000000000000000000000000000000000000000000000000000000000000000⟩
private theorem detDPow8_s_eq : detDPow8_s.toRealPoly = (detDPoly schedN10P3) ^ 8 := by
  have h := ScaledIPoly.mul_eq 1 1 detDPow8_s detDPow7_s detD_s rfl
  simpa [detDPow7_s_eq, detD_s_eq, pow_succ] using h

private def w2Pow0_s : ScaledIPoly := ScaledIPoly.one
private theorem w2Pow0_s_eq : w2Pow0_s.toRealPoly = (schedN10P3.t1 * schedN10P3.t2) ^ 0 := by simp [w2Pow0_s]
private def w2Pow1_s : ScaledIPoly := ⟨[1], 16583, 10000⟩
private theorem w2Pow1_s_eq : w2Pow1_s.toRealPoly = (schedN10P3.t1 * schedN10P3.t2) ^ 1 := by
  have h := ScaledIPoly.mul_eq 1 1 w2Pow1_s w2Pow0_s w2_s rfl
  simpa [w2Pow0_s_eq, w2_s_eq, pow_succ] using h
private def w2Pow2_s : ScaledIPoly := ⟨[1], 274995889, 100000000⟩
private theorem w2Pow2_s_eq : w2Pow2_s.toRealPoly = (schedN10P3.t1 * schedN10P3.t2) ^ 2 := by
  have h := ScaledIPoly.mul_eq 1 1 w2Pow2_s w2Pow1_s w2_s rfl
  simpa [w2Pow1_s_eq, w2_s_eq, pow_succ] using h
private def w2Pow3_s : ScaledIPoly := ⟨[1], 4560256827287, 1000000000000⟩
private theorem w2Pow3_s_eq : w2Pow3_s.toRealPoly = (schedN10P3.t1 * schedN10P3.t2) ^ 3 := by
  have h := ScaledIPoly.mul_eq 1 1 w2Pow3_s w2Pow2_s w2_s rfl
  simpa [w2Pow2_s_eq, w2_s_eq, pow_succ] using h
private def w2Pow4_s : ScaledIPoly := ⟨[1], 75622738966900321, 10000000000000000⟩
private theorem w2Pow4_s_eq : w2Pow4_s.toRealPoly = (schedN10P3.t1 * schedN10P3.t2) ^ 4 := by
  have h := ScaledIPoly.mul_eq 1 1 w2Pow4_s w2Pow3_s w2_s rfl
  simpa [w2Pow3_s_eq, w2_s_eq, pow_succ] using h
private def w2Pow5_s : ScaledIPoly := ⟨[1], 1254051880288108023143, 100000000000000000000⟩
private theorem w2Pow5_s_eq : w2Pow5_s.toRealPoly = (schedN10P3.t1 * schedN10P3.t2) ^ 5 := by
  have h := ScaledIPoly.mul_eq 1 1 w2Pow5_s w2Pow4_s w2_s rfl
  simpa [w2Pow4_s_eq, w2_s_eq, pow_succ] using h
private def w2Pow6_s : ScaledIPoly := ⟨[1], 20795942330817695347780369, 1000000000000000000000000⟩
private theorem w2Pow6_s_eq : w2Pow6_s.toRealPoly = (schedN10P3.t1 * schedN10P3.t2) ^ 6 := by
  have h := ScaledIPoly.mul_eq 1 1 w2Pow6_s w2Pow5_s w2_s rfl
  simpa [w2Pow5_s_eq, w2_s_eq, pow_succ] using h
private def w2Pow7_s : ScaledIPoly := ⟨[1], 344859111671949841952241859127, 10000000000000000000000000000⟩
private theorem w2Pow7_s_eq : w2Pow7_s.toRealPoly = (schedN10P3.t1 * schedN10P3.t2) ^ 7 := by
  have h := ScaledIPoly.mul_eq 1 1 w2Pow7_s w2Pow6_s w2_s rfl
  simpa [w2Pow6_s_eq, w2_s_eq, pow_succ] using h
private def w2Pow8_s : ScaledIPoly := ⟨[1], 5718798648855944229094026749903041, 100000000000000000000000000000000⟩
private theorem w2Pow8_s_eq : w2Pow8_s.toRealPoly = (schedN10P3.t1 * schedN10P3.t2) ^ 8 := by
  have h := ScaledIPoly.mul_eq 1 1 w2Pow8_s w2Pow7_s w2_s rfl
  simpa [w2Pow7_s_eq, w2_s_eq, pow_succ] using h

private def quadPow0_s : ScaledIPoly := ScaledIPoly.one
private theorem quadPow0_s_eq : quadPow0_s.toRealPoly = (quadPoly schedN10P3) ^ 0 := by simp [quadPow0_s]
private def quadPow1_s : ScaledIPoly := ⟨[95, -176, 95], 87, 20000⟩
private theorem quadPow1_s_eq : quadPow1_s.toRealPoly = (quadPoly schedN10P3) ^ 1 := by
  have h := ScaledIPoly.mul_eq 1 1 quadPow1_s quadPow0_s quad_s rfl
  simpa [quadPow0_s_eq, quad_s_eq, pow_succ] using h
private def quadPow2_s : ScaledIPoly := ⟨[9025, -33440, 49026, -33440, 9025], 7569, 400000000⟩
private theorem quadPow2_s_eq : quadPow2_s.toRealPoly = (quadPoly schedN10P3) ^ 2 := by
  have h := ScaledIPoly.mul_eq 1 1 quadPow2_s quadPow1_s quad_s rfl
  simpa [quadPow1_s_eq, quad_s_eq, pow_succ] using h
private def quadPow3_s : ScaledIPoly := ⟨[857375, -4765200, 11400285, -14982176, 11400285, -4765200, 857375], 658503, 8000000000000⟩
private theorem quadPow3_s_eq : quadPow3_s.toRealPoly = (quadPoly schedN10P3) ^ 3 := by
  have h := ScaledIPoly.mul_eq 1 1 quadPow3_s quadPow2_s quad_s rfl
  simpa [quadPow2_s_eq, quad_s_eq, pow_succ] using h
private def quadPow4_s : ScaledIPoly := ⟨[81450625, -603592000, 2003152900, -3882450880, 4802917126, -3882450880, 2003152900, -603592000, 81450625], 57289761, 160000000000000000⟩
private theorem quadPow4_s_eq : quadPow4_s.toRealPoly = (quadPoly schedN10P3) ^ 4 := by
  have h := ScaledIPoly.mul_eq 1 1 quadPow4_s quadPow3_s quad_s rfl
  simpa [quadPow3_s_eq, quad_s_eq, pow_succ] using h
private def quadPow5_s : ScaledIPoly := ⟨[7737809375, -71676550000, 304269526875, -778728984000, 1329888007350, -1582979081376, 1329888007350, -778728984000, 304269526875, -71676550000, 7737809375], 4984209207, 3200000000000000000000⟩
private theorem quadPow5_s_eq : quadPow5_s.toRealPoly = (quadPoly schedN10P3) ^ 5 := by
  have h := ScaledIPoly.mul_eq 1 1 quadPow5_s quadPow4_s quad_s rfl
  simpa [quadPow4_s_eq, quad_s_eq, pow_succ] using h
private def quadPow6_s : ScaledIPoly := ⟨[735091890625, -8171126700000, 42255769743750, -134339962460000, 292301266935375, -458422555504320, 531283039718676, -458422555504320, 292301266935375, -134339962460000, 42255769743750, -8171126700000, 735091890625], 433626201009, 64000000000000000000000000⟩
private theorem quadPow6_s_eq : quadPow6_s.toRealPoly = (quadPoly schedN10P3) ^ 6 := by
  have h := ScaledIPoly.mul_eq 1 1 quadPow6_s quadPow5_s quad_s rfl
  simpa [quadPow5_s_eq, quad_s_eq, pow_succ] using h
private def quadPow7_s : ScaledIPoly := ⟨[69833729609375, -905633209250000, 5522250154465625, -20975568945100000, 55426751877476875, -107757462187236400, 158922878900895165, -180606100536307776, 158922878900895165, -107757462187236400, 55426751877476875, -20975568945100000, 5522250154465625, -905633209250000, 69833729609375], 37725479487783, 1280000000000000000000000000000⟩
private theorem quadPow7_s_eq : quadPow7_s.toRealPoly = (quadPoly schedN10P3) ^ 7 := by
  have h := ScaledIPoly.mul_eq 1 1 quadPow7_s quadPow6_s quad_s rfl
  simpa [quadPow6_s_eq, quad_s_eq, pow_succ] using h
private def quadPow8_s : ScaledIPoly := ⟨[6634204312890625, -98325891290000000, 690639413815125000, -3050630231849200000, 9481855327372137500, -21984746288007888000, 39328528268898950200, -55364965145294245760, 61982020685560249926, -55364965145294245760, 39328528268898950200, -21984746288007888000, 9481855327372137500, -3050630231849200000, 690639413815125000, -98325891290000000, 6634204312890625], 3282116715437121, 25600000000000000000000000000000000⟩
private theorem quadPow8_s_eq : quadPow8_s.toRealPoly = (quadPoly schedN10P3) ^ 8 := by
  have h := ScaledIPoly.mul_eq 1 1 quadPow8_s quadPow7_s quad_s rfl
  simpa [quadPow7_s_eq, quad_s_eq, pow_succ] using h
private def quadPow9_s : ScaledIPoly := ⟨[630249409724609375, -10508579631618750000, 83546350589201484375, -420703368529686000000, 1503297921218249137500, -4047167307003919560000, 8506301788335141619500, -14270043561489917942400, 19368736016245411265730, -21428179018264510681376, 19368736016245411265730, -14270043561489917942400, 8506301788335141619500, -4047167307003919560000, 1503297921218249137500, -420703368529686000000, 83546350589201484375, -10508579631618750000, 630249409724609375], 285544154243029527, 512000000000000000000000000000000000000⟩
private theorem quadPow9_s_eq : quadPow9_s.toRealPoly = (quadPoly schedN10P3) ^ 9 := by
  have h := ScaledIPoly.mul_eq 1 1 quadPow9_s quadPow8_s quad_s rfl
  simpa [quadPow8_s_eq, quad_s_eq, pow_succ] using h
private def quadPow10_s : ScaledIPoly := ⟨[59873693923837890625, -1109238961115312500000, 9846287015062878906250, -55669292779023412500000, 224793998682932545078125, -689028148310104376400000, 1663213418440261964475000, -3237244147253899487760000, 5159656258257378081959250, -6800228683935863102027200, 7451419350301182020410876, -6800228683935863102027200, 5159656258257378081959250, -3237244147253899487760000, 1663213418440261964475000, -689028148310104376400000, 224793998682932545078125, -55669292779023412500000, 9846287015062878906250, -1109238961115312500000, 59873693923837890625], 24842341419143568849, 10240000000000000000000000000000000000000000⟩
private theorem quadPow10_s_eq : quadPow10_s.toRealPoly = (quadPoly schedN10P3) ^ 10 := by
  have h := ScaledIPoly.mul_eq 1 1 quadPow10_s quadPow9_s quad_s rfl
  simpa [quadPow9_s_eq, quad_s_eq, pow_succ] using h
private def quadPow11_s : ScaledIPoly := ⟨[5688000922764599609375, -115915471436550156250000, 1136311324510033095703125, -7126907029964245562500000, 32088622670417685878515625, -110310000671663267879250000, 300629658729281848653946875, -665721429724066472842800000, 1217927589202962114257013750, -1861659420416325988454612000, 2394892431185775115681949170, -2603493255600822024977482176, 2394892431185775115681949170, -1861659420416325988454612000, 1217927589202962114257013750, -665721429724066472842800000, 300629658729281848653946875, -110310000671663267879250000, 32088622670417685878515625, -7126907029964245562500000, 1136311324510033095703125, -115915471436550156250000, 5688000922764599609375], 2161283703465490489863, 204800000000000000000000000000000000000000000000⟩
private theorem quadPow11_s_eq : quadPow11_s.toRealPoly = (quadPoly schedN10P3) ^ 11 := by
  have h := ScaledIPoly.mul_eq 1 1 quadPow11_s quadPow10_s quad_s rfl
  simpa [quadPow10_s_eq, quad_s_eq, pow_succ] using h
private def quadPow12_s : ScaledIPoly := ⟨[540360087662636962890625, -12013057948878834375000000, 128891058888948608554687500, -888058930746841418125000000, 4410704366791840521550781250, -16804103821648126491585000000, 51022796851184190927331937500, -126633805823947930731689400000, 261429910184998875696874059375, -454456436463058615932488560000, 670869959930203410812213189400, -845690572110325481636072000640, 913244374911041948375607205276, -845690572110325481636072000640, 670869959930203410812213189400, -454456436463058615932488560000, 261429910184998875696874059375, -126633805823947930731689400000, 51022796851184190927331937500, -16804103821648126491585000000, 4410704366791840521550781250, -888058930746841418125000000, 128891058888948608554687500, -12013057948878834375000000, 540360087662636962890625], 188031682201497672618081, 4096000000000000000000000000000000000000000000000000⟩
private theorem quadPow12_s_eq : quadPow12_s.toRealPoly = (quadPoly schedN10P3) ^ 12 := by
  have h := ScaledIPoly.mul_eq 1 1 quadPow12_s quadPow11_s quad_s rfl
  simpa [quadPow11_s_eq, quad_s_eq, pow_succ] using h
private def quadPow13_s : ScaledIPoly := ⟨[51334208327950511474609375, -1236343880572113371093750000, 14410283001780743174169921875, -108191665290548379093125000000, 587559937251119056950019531250, -2457039430032885883215387500000, 8223704888317793250162818281250, -22606613662140043039421489000000, 51970556993452227138076904103125, -101215237209825424055746740650000, 168552820478442533622481275193625, -241587078762187289571962774595200, 299332402501335593890791609606860, -321412218685305224424960548250176, 299332402501335593890791609606860, -241587078762187289571962774595200, 168552820478442533622481275193625, -101215237209825424055746740650000, 51970556993452227138076904103125, -22606613662140043039421489000000, 8223704888317793250162818281250, -2457039430032885883215387500000, 587559937251119056950019531250, -108191665290548379093125000000, 14410283001780743174169921875, -1236343880572113371093750000, 51334208327950511474609375], 16358756351530297517773047, 81920000000000000000000000000000000000000000000000000000⟩
private theorem quadPow13_s_eq : quadPow13_s.toRealPoly = (quadPoly schedN10P3) ^ 13 := by
  have h := ScaledIPoly.mul_eq 1 1 quadPow13_s quadPow12_s quad_s rfl
  simpa [quadPow12_s_eq, quad_s_eq, pow_succ] using h
private def quadPow14_s : ScaledIPoly := ⟨[4876749791155298590087890625, -126487489320070060273437500000, 1591450157941017853448730468750, -12931870679569857582754687500000, 76228904015161995732187998046875, -347107503011923208942512125000000, 1269509098114834584621627792187500, -3828419104100359859679159285000000, 9697218883304799511820955690515625, -20909893863684311350342516938900000, 38763602608759276906064453387591250, -62231516421547093712189108382372000, 86968422045223885078426372384801275, -106167436097746853354487038961118080, 113441706963867482338043462317334376, -106167436097746853354487038961118080, 86968422045223885078426372384801275, -62231516421547093712189108382372000, 38763602608759276906064453387591250, -20909893863684311350342516938900000, 9697218883304799511820955690515625, -3828419104100359859679159285000000, 1269509098114834584621627792187500, -347107503011923208942512125000000, 76228904015161995732187998046875, -12931870679569857582754687500000, 1591450157941017853448730468750, -126487489320070060273437500000, 4876749791155298590087890625], 1423211802583135884046255089, 1638400000000000000000000000000000000000000000000000000000000⟩
private theorem quadPow14_s_eq : quadPow14_s.toRealPoly = (quadPoly schedN10P3) ^ 14 := by
  have h := ScaledIPoly.mul_eq 1 1 quadPow14_s quadPow13_s quad_s rfl
  simpa [quadPow13_s_eq, quad_s_eq, pow_succ] using h
private def quadPow15_s : ScaledIPoly := ⟨[463291230159753366058349609375, -12874619448649988277832031250000, 173912854354888780051812744140625, -1520639253842162268294648437500000, 9668942886049081225200314208984375, -47620027607360352568765434843750000, 188936030732448159907494634072265625, -620108628943877778412465275375000000, 1715640920556528574465577465016796875, -4056850255401188479032547442801250000, 8283919361754526057359396843666553125, -14720828036238616216407848201736900000, 22897289232320688881871911523674761875, -31304342769292328745137275537356582000, 37724431009067126094954353153859668925, -40137553284212579028848186770463285376, 37724431009067126094954353153859668925, -31304342769292328745137275537356582000, 22897289232320688881871911523674761875, -14720828036238616216407848201736900000, 8283919361754526057359396843666553125, -4056850255401188479032547442801250000, 1715640920556528574465577465016796875, -620108628943877778412465275375000000, 188936030732448159907494634072265625, -47620027607360352568765434843750000, 9668942886049081225200314208984375, -1520639253842162268294648437500000, 173912854354888780051812744140625, -12874619448649988277832031250000, 463291230159753366058349609375], 123819426824732821912024192743, 32768000000000000000000000000000000000000000000000000000000000000⟩
private theorem quadPow15_s_eq : quadPow15_s.toRealPoly = (quadPoly schedN10P3) ^ 15 := by
  have h := ScaledIPoly.mul_eq 1 1 quadPow15_s quadPow14_s quad_s rfl
  simpa [quadPow14_s_eq, quad_s_eq, pow_succ] using h
private def quadPow16_s : ScaledIPoly := ⟨[44012666865176569775543212890625, -1304628104129865478820312500000000, 18831666853542008611596191406250000, -176292480329087589663504687500000000, 1202703804014597709718810185546875000, -6370097299758877205155963212500000000, 27248597352652659959708736619218750000, -96686963781278498586935973067500000000, 290073929066575278766035737879460937500, -746263896030730323563217842069700000000, 1663963871770159362333100909257938250000, -3241849245374578032162091430716437600000, 5553080550815141873314755578403119325000, -8402314131413881014556243183380638880000, 11268627750327292281942655638940529358000, -13426479982678780431240585074322189131520, 14231851269744167867118607970834875321926, -13426479982678780431240585074322189131520, 11268627750327292281942655638940529358000, -8402314131413881014556243183380638880000, 5553080550815141873314755578403119325000, -3241849245374578032162091430716437600000, 1663963871770159362333100909257938250000, -746263896030730323563217842069700000000, 290073929066575278766035737879460937500, -96686963781278498586935973067500000000, 27248597352652659959708736619218750000, -6370097299758877205155963212500000000, 1202703804014597709718810185546875000, -176292480329087589663504687500000000, 18831666853542008611596191406250000, -1304628104129865478820312500000000, 44012666865176569775543212890625], 10772290133751755506346104768641, 655360000000000000000000000000000000000000000000000000000000000000000⟩
private theorem quadPow16_s_eq : quadPow16_s.toRealPoly = (quadPoly schedN10P3) ^ 16 := by
  have h := ScaledIPoly.mul_eq 1 1 quadPow16_s quadPow15_s quad_s rfl
  simpa [quadPow15_s_eq, quad_s_eq, pow_succ] using h

private def lg_0_e_0 : ScaledIPoly := ⟨[1, 0, 1], 1, 1⟩
private theorem lg_0_e_0_eq : lg_0_e_0.toRealPoly = Polynomial.C ((2 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((2 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 1 1 lg_0_e_0 (ScaledIPoly.ofNat 2) cSq_s (ScaledIPoly.ofNat 2) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_0_e_0 : ScaledIPoly := ⟨[1], 1, 1⟩
private theorem lsh_0_e_0_eq : lsh_0_e_0.toRealPoly = schedN10P3.t1 ^ 0 * schedN10P3.t2 ^ 0 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_0_e_0 t1Pow0_s t2Pow0_s rfl
  simpa [t1Pow0_s_eq, t2Pow0_s_eq] using h
private def ld_0_e_0 : ScaledIPoly := ⟨[-1, -10, 20], 1, 20⟩
private theorem ld_0_e_0_eq : ld_0_e_0.toRealPoly = lowerDiag schedN10P3 0 0 := by
  have h := ScaledIPoly.recurrence_eq 1 20 1 ld_0_e_0 lg_0_e_0 ScaledIPoly.one mu_s lsh_0_e_0 rfl
  rw [lg_0_e_0_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_0_e_0_eq] at h; exact h
private theorem lm_0_e_0_eq : ScaledIPoly.one.toRealPoly = lowerMinor schedN10P3 0 0 0 := ScaledIPoly.one_toRealPoly
private theorem lm_0_e_1_eq : ld_0_e_0.toRealPoly = lowerMinor schedN10P3 0 0 1 := ld_0_e_0_eq
theorem lower_0_e_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 0 0 1).eval r := by
  intro r hr
  rw [← lm_0_e_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ld_0_e_0
    [(7, 10, 10, 180, [1, 5, 5])]
    rfl rfl rfl r (by simpa using hr)

private def ug2_0_e_0 : ScaledIPoly := ⟨[1, 0, 0, 0, 1], 1, 1⟩
private theorem ug2_0_e_0_eq : ug2_0_e_0.toRealPoly = Polynomial.C ((2 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((2 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 1 1 ug2_0_e_0 (ScaledIPoly.ofNat 2) c2Sq_s (ScaledIPoly.ofNat 2) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_0_e_0 : ScaledIPoly := ⟨[1], 1, 1⟩
private theorem udw_0_e_0_eq : udw_0_e_0.toRealPoly = (detDPoly schedN10P3) ^ 0 * (schedN10P3.t1 * schedN10P3.t2) ^ 0 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_0_e_0 detDPow0_s w2Pow0_s rfl
  simpa [detDPow0_s_eq, w2Pow0_s_eq] using h
private def ud_0_e_0 : ScaledIPoly := ⟨[41, 420, 100, 0, -400], 1, 400⟩
private theorem ud_0_e_0_eq : ud_0_e_0.toRealPoly = upperDiag schedN10P3 0 0 := by
  have h := ScaledIPoly.recurrence_eq 1 1 400 ud_0_e_0 mu2_s udw_0_e_0 quadPow0_s ug2_0_e_0 rfl
  rw [mu2_s_eq, udw_0_e_0_eq, quadPow0_s_eq, ug2_0_e_0_eq] at h; exact h
private theorem um_0_e_0_eq : ScaledIPoly.one.toRealPoly = upperMinor schedN10P3 0 0 0 := ScaledIPoly.one_toRealPoly
private theorem um_0_e_1_eq : ud_0_e_0.toRealPoly = upperMinor schedN10P3 0 0 1 := ud_0_e_0_eq
theorem upper_0_e_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 0 0 1).eval r := by
  intro r hr
  rw [← um_0_e_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ud_0_e_0
    [(7, 10, 10, 400, [7199, 28880, 41025, 23450, 4025])]
    rfl rfl rfl r (by simpa using hr)

private def lg_1_e_0 : ScaledIPoly := ⟨[1, -1, 1], 2, 1⟩
private theorem lg_1_e_0_eq : lg_1_e_0.toRealPoly = Polynomial.C ((2 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((6 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 4 1 3 lg_1_e_0 (ScaledIPoly.ofNat 2) cSq_s (ScaledIPoly.ofNat 6) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_1_e_0 : ScaledIPoly := ⟨[1], 103, 100⟩
private theorem lsh_1_e_0_eq : lsh_1_e_0.toRealPoly = schedN10P3.t1 ^ 0 * schedN10P3.t2 ^ 1 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_1_e_0 t1Pow0_s t2Pow1_s rfl
  simpa [t1Pow0_s_eq, t2Pow1_s_eq] using h
private def ld_1_e_0 : ScaledIPoly := ⟨[1837, -5030, 4000], 1, 2000⟩
private theorem ld_1_e_0_eq : ld_1_e_0.toRealPoly = lowerDiag schedN10P3 1 0 := by
  have h := ScaledIPoly.recurrence_eq 1 4000 103 ld_1_e_0 lg_1_e_0 ScaledIPoly.one mu_s lsh_1_e_0 rfl
  rw [lg_1_e_0_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_1_e_0_eq] at h; exact h
private theorem lm_1_e_0_eq : ScaledIPoly.one.toRealPoly = lowerMinor schedN10P3 1 0 0 := ScaledIPoly.one_toRealPoly
private theorem lm_1_e_1_eq : ld_1_e_0.toRealPoly = lowerMinor schedN10P3 1 0 1 := ld_1_e_0_eq
theorem lower_1_e_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 1 0 1).eval r := by
  intro r hr
  rw [← lm_1_e_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ld_1_e_0
    [(7, 10, 10, 300, [92, 241, 269])]
    rfl rfl rfl r (by simpa using hr)

private def ug2_1_e_0 : ScaledIPoly := ⟨[1, 0, -1, 0, 1], 2, 1⟩
private theorem ug2_1_e_0_eq : ug2_1_e_0.toRealPoly = Polynomial.C ((2 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((6 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 4 1 3 ug2_1_e_0 (ScaledIPoly.ofNat 2) c2Sq_s (ScaledIPoly.ofNat 6) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_1_e_0 : ScaledIPoly := ⟨[1], 16583, 10000⟩
private theorem udw_1_e_0_eq : udw_1_e_0.toRealPoly = (detDPoly schedN10P3) ^ 0 * (schedN10P3.t1 * schedN10P3.t2) ^ 1 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_1_e_0 detDPow0_s w2Pow1_s rfl
  simpa [detDPow0_s_eq, w2Pow1_s_eq] using h
private def ud_1_e_0 : ScaledIPoly := ⟨[-686897, 6964860, 9658300, 0, -8000000], 1, 4000000⟩
private theorem ud_1_e_0_eq : ud_1_e_0.toRealPoly = upperDiag schedN10P3 1 0 := by
  have h := ScaledIPoly.recurrence_eq 1 16583 8000000 ud_1_e_0 mu2_s udw_1_e_0 quadPow0_s ug2_1_e_0 rfl
  rw [mu2_s_eq, udw_1_e_0_eq, quadPow0_s_eq, ug2_1_e_0_eq] at h; exact h
private theorem um_1_e_0_eq : ScaledIPoly.one.toRealPoly = upperMinor schedN10P3 1 0 0 := ScaledIPoly.one_toRealPoly
private theorem um_1_e_1_eq : ud_1_e_0.toRealPoly = upperMinor schedN10P3 1 0 1 := ud_1_e_0_eq
theorem upper_1_e_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 1 0 1).eval r := by
  intro r hr
  rw [← um_1_e_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ud_1_e_0
    [(7, 10, 10, 90000, [777808, 3428248, 5479279, 3717846, 881807])]
    rfl rfl rfl r (by simpa using hr)

private def lg_1_o_0 : ScaledIPoly := ⟨[1, 1, 1], 2, 1⟩
private theorem lg_1_o_0_eq : lg_1_o_0.toRealPoly = Polynomial.C ((6 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((2 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 4 3 1 lg_1_o_0 (ScaledIPoly.ofNat 6) cSq_s (ScaledIPoly.ofNat 2) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_1_o_0 : ScaledIPoly := ⟨[1], 161, 100⟩
private theorem lsh_1_o_0_eq : lsh_1_o_0.toRealPoly = schedN10P3.t1 ^ 1 * schedN10P3.t2 ^ 0 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_1_o_0 t1Pow1_s t2Pow0_s rfl
  simpa [t1Pow1_s_eq, t2Pow0_s_eq] using h
private def ld_1_o_0 : ScaledIPoly := ⟨[619, 2390, 4000], 1, 2000⟩
private theorem ld_1_o_0_eq : ld_1_o_0.toRealPoly = lowerDiag schedN10P3 1 1 := by
  have h := ScaledIPoly.recurrence_eq 1 4000 161 ld_1_o_0 lg_1_o_0 ScaledIPoly.one mu_s lsh_1_o_0 rfl
  rw [lg_1_o_0_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_1_o_0_eq] at h; exact h
private theorem lm_1_o_0_eq : ScaledIPoly.one.toRealPoly = lowerMinor schedN10P3 1 1 0 := ScaledIPoly.one_toRealPoly
private theorem lm_1_o_1_eq : ld_1_o_0.toRealPoly = lowerMinor schedN10P3 1 1 1 := ld_1_o_0_eq
theorem lower_1_o_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 1 1 1).eval r := by
  intro r hr
  rw [← lm_1_o_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ld_1_o_0
    [(7, 10, 10, 100, [4252, 10901, 7009])]
    rfl rfl rfl r (by simpa using hr)

private def ug2_1_o_0 : ScaledIPoly := ⟨[1, 0, 1, 0, 1], 2, 1⟩
private theorem ug2_1_o_0_eq : ug2_1_o_0.toRealPoly = Polynomial.C ((6 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((2 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 4 3 1 ug2_1_o_0 (ScaledIPoly.ofNat 6) c2Sq_s (ScaledIPoly.ofNat 2) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_1_o_0 : ScaledIPoly := ⟨[1061447, -1760000, 1061447], 87, 200000000⟩
private theorem udw_1_o_0_eq : udw_1_o_0.toRealPoly = (detDPoly schedN10P3) ^ 1 * (schedN10P3.t1 * schedN10P3.t2) ^ 0 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_1_o_0 detDPow1_s w2Pow0_s rfl
  simpa [detDPow1_s_eq, w2Pow0_s_eq] using h
private def ud_1_o_0 : ScaledIPoly := ⟨[-291901873, 1077647740, -1684957173, 1677807740, -1413855300, 1408000000, -760000000], 87, 80000000000⟩
private theorem ud_1_o_0_eq : ud_1_o_0.toRealPoly = upperDiag schedN10P3 1 1 := by
  have h := ScaledIPoly.recurrence_eq 1 1 8000000 ud_1_o_0 mu2_s udw_1_o_0 quadPow1_s ug2_1_o_0 rfl
  rw [mu2_s_eq, udw_1_o_0_eq, quadPow1_s_eq, ug2_1_o_0_eq] at h; exact h
private theorem um_1_o_0_eq : ScaledIPoly.one.toRealPoly = upperMinor schedN10P3 1 1 0 := ScaledIPoly.one_toRealPoly
private theorem um_1_o_1_eq : ud_1_o_0.toRealPoly = upperMinor schedN10P3 1 1 1 := ud_1_o_0_eq
theorem upper_1_o_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 1 1 1).eval r := by
  intro r hr
  rw [← um_1_o_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ud_1_o_0
    [(7, 10, 10, 10000, [2007324752, 17119360632, 53452972371, 81157233034, 62159397123, 20672617980, 1274113400])]
    rfl rfl rfl r (by simpa using hr)

private def lg_2_e_0 : ScaledIPoly := ⟨[7, -10, 7], 1, 2⟩
private theorem lg_2_e_0_eq : lg_2_e_0.toRealPoly = Polynomial.C ((2 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((12 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 1 6 lg_2_e_0 (ScaledIPoly.ofNat 2) cSq_s (ScaledIPoly.ofNat 12) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_2_e_0 : ScaledIPoly := ⟨[1], 10609, 10000⟩
private theorem lsh_2_e_0_eq : lsh_2_e_0.toRealPoly = schedN10P3.t1 ^ 0 * schedN10P3.t2 ^ 2 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_2_e_0 t1Pow0_s t2Pow2_s rfl
  simpa [t1Pow0_s_eq, t2Pow2_s_eq] using h
private def ld_2_e_0 : ScaledIPoly := ⟨[477211, -1106090, 700000], 1, 200000⟩
private theorem ld_2_e_0_eq : ld_2_e_0.toRealPoly = lowerDiag schedN10P3 2 0 := by
  have h := ScaledIPoly.recurrence_eq 1 100000 10609 ld_2_e_0 lg_2_e_0 ScaledIPoly.one mu_s lsh_2_e_0 rfl
  rw [lg_2_e_0_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_2_e_0_eq] at h; exact h
private def lg_2_e_1 : ScaledIPoly := ⟨[7, 10, 7], 1, 2⟩
private theorem lg_2_e_1_eq : lg_2_e_1.toRealPoly = Polynomial.C ((12 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((2 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 6 1 lg_2_e_1 (ScaledIPoly.ofNat 12) cSq_s (ScaledIPoly.ofNat 2) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_2_e_1 : ScaledIPoly := ⟨[1], 25921, 10000⟩
private theorem lsh_2_e_1_eq : lsh_2_e_1.toRealPoly = schedN10P3.t1 ^ 2 * schedN10P3.t2 ^ 0 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_2_e_1 t1Pow2_s t2Pow0_s rfl
  simpa [t1Pow2_s_eq, t2Pow0_s_eq] using h
private def ld_2_e_1 : ScaledIPoly := ⟨[155659, 740790, 700000], 1, 200000⟩
private theorem ld_2_e_1_eq : ld_2_e_1.toRealPoly = lowerDiag schedN10P3 2 2 := by
  have h := ScaledIPoly.recurrence_eq 1 100000 25921 ld_2_e_1 lg_2_e_1 ScaledIPoly.one mu_s lsh_2_e_1 rfl
  rw [lg_2_e_1_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_2_e_1_eq] at h; exact h
private def le2_2_e_0 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 1, 4⟩
private theorem le2_2_e_0_eq : le2_2_e_0.toRealPoly = lowerOffSq 2 0 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_2_e_0 (ScaledIPoly.ofNat 4) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private theorem lm_2_e_0_eq : ScaledIPoly.one.toRealPoly = lowerMinor schedN10P3 2 0 0 := ScaledIPoly.one_toRealPoly
private theorem lm_2_e_1_eq : ld_2_e_0.toRealPoly = lowerMinor schedN10P3 2 0 1 := ld_2_e_0_eq
private def lm_2_e_2 : ScaledIPoly := ⟨[64282187049, 181340273380, -356371411100, -255710000000, 480000000000], 1, 40000000000⟩
private theorem lm_2_e_2_eq : lm_2_e_2.toRealPoly = lowerMinor schedN10P3 2 0 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 10000000000 lm_2_e_2 ld_2_e_1 ld_2_e_0 le2_2_e_0 ScaledIPoly.one rfl
  rw [ld_2_e_1_eq, lm_2_e_1_eq, le2_2_e_0_eq, lm_2_e_0_eq] at h; exact h
theorem lower_2_e_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 2 0 1).eval r := by
  intro r hr
  rw [← lm_2_e_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ld_2_e_0
    [(7, 10, 10, 300, [15316, 18023, 23707])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_2_e_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 2 0 2).eval r := by
  intro r hr
  rw [← lm_2_e_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_2_e_2
    [(7, 10, 10, 30000, [14712618992, 55359135752, 93336820971, 89241320654, 37847016443])]
    rfl rfl rfl r (by simpa using hr)

private def ug2_2_e_0 : ScaledIPoly := ⟨[7, 0, -10, 0, 7], 1, 2⟩
private theorem ug2_2_e_0_eq : ug2_2_e_0.toRealPoly = Polynomial.C ((2 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((12 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 1 6 ug2_2_e_0 (ScaledIPoly.ofNat 2) c2Sq_s (ScaledIPoly.ofNat 12) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_2_e_0 : ScaledIPoly := ⟨[1], 274995889, 100000000⟩
private theorem udw_2_e_0_eq : udw_2_e_0.toRealPoly = (detDPoly schedN10P3) ^ 0 * (schedN10P3.t1 * schedN10P3.t2) ^ 2 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_2_e_0 detDPow0_s w2Pow2_s rfl
  simpa [detDPow0_s_eq, w2Pow2_s_eq] using h
private def ud_2_e_0 : ScaledIPoly := ⟨[-18726812951, 115498273380, 227499588900, 0, -140000000000], 1, 40000000000⟩
private theorem ud_2_e_0_eq : ud_2_e_0.toRealPoly = upperDiag schedN10P3 2 0 := by
  have h := ScaledIPoly.recurrence_eq 1 274995889 20000000000 ud_2_e_0 mu2_s udw_2_e_0 quadPow0_s ug2_2_e_0 rfl
  rw [mu2_s_eq, udw_2_e_0_eq, quadPow0_s_eq, ug2_2_e_0_eq] at h; exact h
private def ug2_2_e_1 : ScaledIPoly := ⟨[7, 0, 10, 0, 7], 1, 2⟩
private theorem ug2_2_e_1_eq : ug2_2_e_1.toRealPoly = Polynomial.C ((12 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((2 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 6 1 ug2_2_e_1 (ScaledIPoly.ofNat 12) c2Sq_s (ScaledIPoly.ofNat 2) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_2_e_1 : ScaledIPoly := ⟨[1126669733809, -3736293440000, 5350939467618, -3736293440000, 1126669733809], 7569, 40000000000000000⟩
private theorem udw_2_e_1_eq : udw_2_e_1.toRealPoly = (detDPoly schedN10P3) ^ 2 * (schedN10P3.t1 * schedN10P3.t2) ^ 0 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_2_e_1 detDPow2_s w2Pow0_s rfl
  simpa [detDPow2_s_eq, w2Pow0_s_eq] using h
private def ud_2_e_1 : ScaledIPoly := ⟨[-766638647390231, 3507095881159780, -7765451966199562, 11595659825359560, -12869487945428431, 11469171944199780, -8555973026619100, 4681600000000000, -1263500000000000], 7569, 16000000000000000000⟩
private theorem ud_2_e_1_eq : ud_2_e_1.toRealPoly = upperDiag schedN10P3 2 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 20000000000 ud_2_e_1 mu2_s udw_2_e_1 quadPow2_s ug2_2_e_1 rfl
  rw [mu2_s_eq, udw_2_e_1_eq, quadPow2_s_eq, ug2_2_e_1_eq] at h; exact h
private def uc2e_2_e_0 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 1, 4⟩
private theorem uc2e_2_e_0_eq : uc2e_2_e_0.toRealPoly = Polynomial.C ((4 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_2_e_0 (ScaledIPoly.ofNat 4) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_2_e_0 : ScaledIPoly := ⟨[9025, -33440, 49026, -33440, -9025, 66880, -98052, 66880, -9025, -33440, 49026, -33440, 9025], 7569, 1600000000⟩
private theorem ue2_2_e_0_eq : ue2_2_e_0.toRealPoly = upperOffSq schedN10P3 2 0 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_2_e_0 quadPow2_s uc2e_2_e_0 rfl
  rw [quadPow2_s_eq, uc2e_2_e_0_eq] at h; exact h
private theorem um_2_e_0_eq : ScaledIPoly.one.toRealPoly = upperMinor schedN10P3 2 0 0 := ScaledIPoly.one_toRealPoly
private theorem um_2_e_1_eq : ud_2_e_0.toRealPoly = upperMinor schedN10P3 2 0 1 := ud_2_e_0_eq
private def um_2_e_2 : ScaledIPoly := ⟨[10746698550684500241681681, -140846168647652048583661560, 356465308186929023436747962, -302807175507576132737479120, -75414537238415669789139119, 419077745247582760387066440, -316523478533825481472195400, -116784032393235139459116000, 423236010984042833112010000, -673178065209359200000000000, 890780093151524000000000000, -642048000000000000000000000, 173280000000000000000000000], 7569, 640000000000000000000000000000⟩
private theorem um_2_e_2_eq : um_2_e_2.toRealPoly = upperMinor schedN10P3 2 0 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 400000000000000000000 um_2_e_2 ud_2_e_1 ud_2_e_0 ue2_2_e_0 ScaledIPoly.one rfl
  rw [ud_2_e_1_eq, um_2_e_1_eq, ue2_2_e_0_eq, um_2_e_0_eq] at h; exact h
theorem upper_2_e_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 2 0 1).eval r := by
  intro r hr
  rw [← um_2_e_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ud_2_e_0
    [(7, 10, 10, 10000, [139982776976, 632506417256, 1041053552913, 733934961962, 184271049329])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_2_e_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 2 0 2).eval r := by
  intro r hr
  rw [← um_2_e_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_2_e_2
    [(7, 10, 10, 100000000, [5294636077980585627541965056, 147542499862149407183000155392, 1265811919748043852883198127712, 5695120092255225947100026207120, 16020167139857979117609366613401, 30533527728748521828913058055180, 41007757079887432813388887987638, 39398340636477040796053346059236, 26969979712572144144993622118841, 12835456217591136846943170654920, 4021212953541958908524816575200, 740079331777494248193981096000, 59843985906994451359148840000])]
    rfl rfl rfl r (by simpa using hr)

private def lg_2_o_0 : ScaledIPoly := ⟨[1, 0, 1], 3, 1⟩
private theorem lg_2_o_0_eq : lg_2_o_0.toRealPoly = Polynomial.C ((6 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((6 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 1 1 lg_2_o_0 (ScaledIPoly.ofNat 6) cSq_s (ScaledIPoly.ofNat 6) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_2_o_0 : ScaledIPoly := ⟨[1], 16583, 10000⟩
private theorem lsh_2_o_0_eq : lsh_2_o_0.toRealPoly = schedN10P3.t1 ^ 1 * schedN10P3.t2 ^ 1 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_2_o_0 t1Pow1_s t2Pow1_s rfl
  simpa [t1Pow1_s_eq, t2Pow1_s_eq] using h
private def ld_2_o_0 : ScaledIPoly := ⟨[251757, -165830, 600000], 1, 200000⟩
private theorem ld_2_o_0_eq : ld_2_o_0.toRealPoly = lowerDiag schedN10P3 2 1 := by
  have h := ScaledIPoly.recurrence_eq 1 600000 16583 ld_2_o_0 lg_2_o_0 ScaledIPoly.one mu_s lsh_2_o_0 rfl
  rw [lg_2_o_0_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_2_o_0_eq] at h; exact h
private theorem lm_2_o_0_eq : ScaledIPoly.one.toRealPoly = lowerMinor schedN10P3 2 1 0 := ScaledIPoly.one_toRealPoly
private theorem lm_2_o_1_eq : ld_2_o_0.toRealPoly = lowerMinor schedN10P3 2 1 1 := ld_2_o_0_eq
theorem lower_2_o_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 2 1 1).eval r := by
  intro r hr
  rw [← lm_2_o_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ld_2_o_0
    [(7, 10, 10, 100, [429676, 1061603, 685927])]
    rfl rfl rfl r (by simpa using hr)

private def ug2_2_o_0 : ScaledIPoly := ⟨[1, 0, 0, 0, 1], 3, 1⟩
private theorem ug2_2_o_0_eq : ug2_2_o_0.toRealPoly = Polynomial.C ((6 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((6 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 1 1 ug2_2_o_0 (ScaledIPoly.ofNat 6) c2Sq_s (ScaledIPoly.ofNat 6) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_2_o_0 : ScaledIPoly := ⟨[1061447, -1760000, 1061447], 1442721, 2000000000000⟩
private theorem udw_2_o_0_eq : udw_2_o_0.toRealPoly = (detDPoly schedN10P3) ^ 1 * (schedN10P3.t1 * schedN10P3.t2) ^ 1 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_2_o_0 detDPow1_s w2Pow1_s rfl
  simpa [detDPow1_s_eq, w2Pow1_s_eq] using h
private def ud_2_o_0 : ScaledIPoly := ⟨[-3637528759959, 15641768472420, -14135484799859, 4474221752420, -9639802439900, 21120000000000, -11400000000000], 87, 800000000000000⟩
private theorem ud_2_o_0_eq : ud_2_o_0.toRealPoly = upperDiag schedN10P3 2 1 := by
  have h := ScaledIPoly.recurrence_eq 1 16583 120000000000 ud_2_o_0 mu2_s udw_2_o_0 quadPow1_s ug2_2_o_0 rfl
  rw [mu2_s_eq, udw_2_o_0_eq, quadPow1_s_eq, ug2_2_o_0_eq] at h; exact h
private theorem um_2_o_0_eq : ScaledIPoly.one.toRealPoly = upperMinor schedN10P3 2 1 0 := ScaledIPoly.one_toRealPoly
private theorem um_2_o_1_eq : ud_2_o_0.toRealPoly = upperMinor schedN10P3 2 1 1 := ud_2_o_0_eq
theorem upper_2_o_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 2 1 1).eval r := by
  intro r hr
  rw [← um_2_o_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ud_2_o_0
    [(7, 10, 10, 10000, [181390291406416, 1180200511872456, 3164882943628293, 4492802776202822, 3554458474490709, 1470876903962340, 242317422512200])]
    rfl rfl rfl r (by simpa using hr)

private def lg_3_e_0 : ScaledIPoly := ⟨[11, -18, 11], 1, 2⟩
private theorem lg_3_e_0_eq : lg_3_e_0.toRealPoly = Polynomial.C ((2 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((20 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 1 10 lg_3_e_0 (ScaledIPoly.ofNat 2) cSq_s (ScaledIPoly.ofNat 20) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_3_e_0 : ScaledIPoly := ⟨[1], 1092727, 1000000⟩
private theorem lsh_3_e_0_eq : lsh_3_e_0.toRealPoly = schedN10P3.t1 ^ 0 * schedN10P3.t2 ^ 3 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_3_e_0 t1Pow0_s t2Pow3_s rfl
  simpa [t1Pow0_s_eq, t2Pow3_s_eq] using h
private def ld_3_e_0 : ScaledIPoly := ⟨[87052733, -190927270, 110000000], 1, 20000000⟩
private theorem ld_3_e_0_eq : ld_3_e_0.toRealPoly = lowerDiag schedN10P3 3 0 := by
  have h := ScaledIPoly.recurrence_eq 1 10000000 1092727 ld_3_e_0 lg_3_e_0 ScaledIPoly.one mu_s lsh_3_e_0 rfl
  rw [lg_3_e_0_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_3_e_0_eq] at h; exact h
private def lg_3_e_1 : ScaledIPoly := ⟨[3, 2, 3], 3, 2⟩
private theorem lg_3_e_1_eq : lg_3_e_1.toRealPoly = Polynomial.C ((12 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((6 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 2 1 lg_3_e_1 (ScaledIPoly.ofNat 12) cSq_s (ScaledIPoly.ofNat 6) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_3_e_1 : ScaledIPoly := ⟨[1], 2669863, 1000000⟩
private theorem lsh_3_e_1_eq : lsh_3_e_1.toRealPoly = schedN10P3.t1 ^ 2 * schedN10P3.t2 ^ 1 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_3_e_1 t1Pow2_s t2Pow1_s rfl
  simpa [t1Pow2_s_eq, t2Pow1_s_eq] using h
private def ld_3_e_1 : ScaledIPoly := ⟨[33932877, 33301370, 90000000], 1, 20000000⟩
private theorem ld_3_e_1_eq : ld_3_e_1.toRealPoly = lowerDiag schedN10P3 3 2 := by
  have h := ScaledIPoly.recurrence_eq 1 30000000 2669863 ld_3_e_1 lg_3_e_1 ScaledIPoly.one mu_s lsh_3_e_1 rfl
  rw [lg_3_e_1_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_3_e_1_eq] at h; exact h
private def le2_3_e_0 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 3, 4⟩
private theorem le2_3_e_0_eq : le2_3_e_0.toRealPoly = lowerOffSq 3 0 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_3_e_0 (ScaledIPoly.ofNat 12) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private theorem lm_3_e_0_eq : ScaledIPoly.one.toRealPoly = lowerMinor schedN10P3 3 0 0 := ScaledIPoly.one_toRealPoly
private theorem lm_3_e_1_eq : ld_3_e_0.toRealPoly = lowerMinor schedN10P3 3 0 1 := ld_3_e_0_eq
private def lm_3_e_2 : ScaledIPoly := ⟨[2653949681402841, -3579736297711580, 5809222778640100, -13520303600000000, 9600000000000000], 1, 400000000000000⟩
private theorem lm_3_e_2_eq : lm_3_e_2.toRealPoly = lowerMinor schedN10P3 3 0 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 300000000000000 lm_3_e_2 ld_3_e_1 ld_3_e_0 le2_3_e_0 ScaledIPoly.one rfl
  rw [ld_3_e_1_eq, lm_3_e_1_eq, le2_3_e_0_eq, lm_3_e_0_eq] at h; exact h
theorem lower_3_e_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 3 0 1).eval r := by
  intro r hr
  rw [← lm_3_e_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ld_3_e_0
    [(7, 10, 10, 900, [811516, 392123, 680607])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_3_e_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 3 0 2).eval r := by
  intro r hr
  rw [← lm_3_e_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_3_e_2
    [(7, 10, 10, 90000, [73572144415376, 222606221007656, 282791648717113, 232132301272762, 107014729147929])]
    rfl rfl rfl r (by simpa using hr)

private def ug2_3_e_0 : ScaledIPoly := ⟨[11, 0, -18, 0, 11], 1, 2⟩
private theorem ug2_3_e_0_eq : ug2_3_e_0.toRealPoly = Polynomial.C ((2 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((20 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 1 10 ug2_3_e_0 (ScaledIPoly.ofNat 2) c2Sq_s (ScaledIPoly.ofNat 20) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_3_e_0 : ScaledIPoly := ⟨[1], 4560256827287, 1000000000000⟩
private theorem udw_3_e_0_eq : udw_3_e_0.toRealPoly = (detDPoly schedN10P3) ^ 0 * (schedN10P3.t1 * schedN10P3.t2) ^ 3 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_3_e_0 detDPow0_s w2Pow3_s rfl
  simpa [detDPow0_s_eq, w2Pow3_s_eq] using h
private def ud_3_e_0 : ScaledIPoly := ⟨[-188926739166433, 1915307867460540, 4056025682728700, 0, -2200000000000000], 1, 400000000000000⟩
private theorem ud_3_e_0_eq : ud_3_e_0.toRealPoly = upperDiag schedN10P3 3 0 := by
  have h := ScaledIPoly.recurrence_eq 1 4560256827287 200000000000000 ud_3_e_0 mu2_s udw_3_e_0 quadPow0_s ug2_3_e_0 rfl
  rw [mu2_s_eq, udw_3_e_0_eq, quadPow0_s_eq, ug2_3_e_0_eq] at h; exact h
private def ug2_3_e_1 : ScaledIPoly := ⟨[3, 0, 2, 0, 3], 3, 2⟩
private theorem ug2_3_e_1_eq : ug2_3_e_1.toRealPoly = Polynomial.C ((12 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((6 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 2 1 ug2_3_e_1 (ScaledIPoly.ofNat 12) c2Sq_s (ScaledIPoly.ofNat 6) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_3_e_1 : ScaledIPoly := ⟨[1126669733809, -3736293440000, 5350939467618, -3736293440000, 1126669733809], 125516727, 400000000000000000000⟩
private theorem udw_3_e_1_eq : udw_3_e_1.toRealPoly = (detDPoly schedN10P3) ^ 2 * (schedN10P3.t1 * schedN10P3.t2) ^ 1 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_3_e_1 detDPow2_s w2Pow1_s rfl
  simpa [detDPow2_s_eq, w2Pow1_s_eq] using h
private def ud_3_e_1 : ScaledIPoly := ⟨[-8005548189672200673, 40715198197272631740, -84099232835487336646, 104068750083937583480, -100231045999039671273, 101971201550664951740, -97208443580424535300, 60192000000000000000, -16245000000000000000], 7569, 160000000000000000000000⟩
private theorem ud_3_e_1_eq : ud_3_e_1.toRealPoly = upperDiag schedN10P3 3 2 := by
  have h := ScaledIPoly.recurrence_eq 1 16583 600000000000000 ud_3_e_1 mu2_s udw_3_e_1 quadPow2_s ug2_3_e_1 rfl
  rw [mu2_s_eq, udw_3_e_1_eq, quadPow2_s_eq, ug2_3_e_1_eq] at h; exact h
private def uc2e_3_e_0 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 3, 4⟩
private theorem uc2e_3_e_0_eq : uc2e_3_e_0.toRealPoly = Polynomial.C ((12 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_3_e_0 (ScaledIPoly.ofNat 12) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_3_e_0 : ScaledIPoly := ⟨[9025, -33440, 49026, -33440, -9025, 66880, -98052, 66880, -9025, -33440, 49026, -33440, 9025], 22707, 1600000000⟩
private theorem ue2_3_e_0_eq : ue2_3_e_0.toRealPoly = upperOffSq schedN10P3 3 0 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_3_e_0 quadPow2_s uc2e_3_e_0 rfl
  rw [quadPow2_s_eq, uc2e_3_e_0_eq] at h; exact h
private theorem um_3_e_0_eq : ScaledIPoly.one.toRealPoly = upperMinor schedN10P3 3 0 0 := ScaledIPoly.one_toRealPoly
private theorem um_3_e_1_eq : ud_3_e_0.toRealPoly = upperMinor schedN10P3 3 0 1 := ud_3_e_0_eq
private def um_3_e_2 : ScaledIPoly := ⟨[429462114714509753955208721609409, -19012479060939398853624001567326840, 55516904196826004443060661079128218, -11582602334162389936632274223337680, -104153421784848885864707474574081791, 113268089512315394277883319769865160, 3916374308692306272754917195289400, -20935012853548072053737783574124000, -54333316506454935911170933473110000, -7297721823553455728000000000000000, 142085318661006246160000000000000000, -128409600000000000000000000000000000, 34656000000000000000000000000000000], 7569, 64000000000000000000000000000000000000⟩
private theorem um_3_e_2_eq : um_3_e_2.toRealPoly = upperMinor schedN10P3 3 0 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 120000000000000000000000000000 um_3_e_2 ud_3_e_1 ud_3_e_0 ue2_3_e_0 ScaledIPoly.one rfl
  rw [ud_3_e_1_eq, um_3_e_1_eq, ue2_3_e_0_eq, um_3_e_0_eq] at h; exact h
theorem upper_3_e_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 3 0 1).eval r := by
  intro r hr
  rw [← um_3_e_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ud_3_e_0
    [(7, 10, 10, 30000, [870340450864336, 3938896185785416, 6522286622652093, 4653806491405282, 1194135603674269])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_3_e_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 3 0 2).eval r := by
  intro r hr
  rw [← um_3_e_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_3_e_2
    [(7, 10, 10, 300000000, [5483485155248162824443431699585884928, 73351858922946621396276594026152394496, 445348054424375485426238263334841658656, 1626363260003394366592448193841498176560, 3985651177560216132572843738419270436163, 6914288935848626778607945595642731718340, 8714802800803088196458669574319844273394, 8045393822607401572915386534898750160268, 5399899720517767054360893293726914814883, 2568641866902544335635556682509479207960, 821120699541852049857667326886353117600, 158092780425726828219080825314571448000, 13826648100157741865938797846372920000])]
    rfl rfl rfl r (by simpa using hr)

private def lg_3_o_0 : ScaledIPoly := ⟨[3, -2, 3], 3, 2⟩
private theorem lg_3_o_0_eq : lg_3_o_0.toRealPoly = Polynomial.C ((6 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((12 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 1 2 lg_3_o_0 (ScaledIPoly.ofNat 6) cSq_s (ScaledIPoly.ofNat 12) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_3_o_0 : ScaledIPoly := ⟨[1], 1708049, 1000000⟩
private theorem lsh_3_o_0_eq : lsh_3_o_0.toRealPoly = schedN10P3.t1 ^ 1 * schedN10P3.t2 ^ 2 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_3_o_0 t1Pow1_s t2Pow2_s rfl
  simpa [t1Pow1_s_eq, t2Pow2_s_eq] using h
private def ld_3_o_0 : ScaledIPoly := ⟨[54130971, -77080490, 90000000], 1, 20000000⟩
private theorem ld_3_o_0_eq : ld_3_o_0.toRealPoly = lowerDiag schedN10P3 3 1 := by
  have h := ScaledIPoly.recurrence_eq 1 30000000 1708049 ld_3_o_0 lg_3_o_0 ScaledIPoly.one mu_s lsh_3_o_0 rfl
  rw [lg_3_o_0_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_3_o_0_eq] at h; exact h
private def lg_3_o_1 : ScaledIPoly := ⟨[11, 18, 11], 1, 2⟩
private theorem lg_3_o_1_eq : lg_3_o_1.toRealPoly = Polynomial.C ((20 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((2 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 10 1 lg_3_o_1 (ScaledIPoly.ofNat 20) cSq_s (ScaledIPoly.ofNat 2) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_3_o_1 : ScaledIPoly := ⟨[1], 4173281, 1000000⟩
private theorem lsh_3_o_1_eq : lsh_3_o_1.toRealPoly = schedN10P3.t1 ^ 3 * schedN10P3.t2 ^ 0 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_3_o_1 t1Pow3_s t2Pow0_s rfl
  simpa [t1Pow3_s_eq, t2Pow0_s_eq] using h
private def ld_3_o_1 : ScaledIPoly := ⟨[22361099, 138267190, 110000000], 1, 20000000⟩
private theorem ld_3_o_1_eq : ld_3_o_1.toRealPoly = lowerDiag schedN10P3 3 3 := by
  have h := ScaledIPoly.recurrence_eq 1 10000000 4173281 ld_3_o_1 lg_3_o_1 ScaledIPoly.one mu_s lsh_3_o_1 rfl
  rw [lg_3_o_1_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_3_o_1_eq] at h; exact h
private def le2_3_o_0 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 3, 4⟩
private theorem le2_3_o_0_eq : le2_3_o_0.toRealPoly = lowerOffSq 3 1 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_3_o_0 (ScaledIPoly.ofNat 12) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private theorem lm_3_o_0_eq : ScaledIPoly.one.toRealPoly = lowerMinor schedN10P3 3 1 0 := ScaledIPoly.one_toRealPoly
private theorem lm_3_o_1_eq : ld_3_o_0.toRealPoly = lowerMinor schedN10P3 3 1 1 := ld_3_o_0_eq
private def lm_3_o_2 : ScaledIPoly := ⟨[910428001497129, 5760932784282980, -2090797036123100, 3965193200000000, 9600000000000000], 1, 400000000000000⟩
private theorem lm_3_o_2_eq : lm_3_o_2.toRealPoly = lowerMinor schedN10P3 3 1 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 300000000000000 lm_3_o_2 ld_3_o_1 ld_3_o_0 le2_3_o_0 ScaledIPoly.one rfl
  rw [ld_3_o_1_eq, lm_3_o_1_eq, le2_3_o_0_eq, lm_3_o_0_eq] at h; exact h
theorem lower_3_o_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 3 1 1).eval r := by
  intro r hr
  rw [← lm_3_o_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ld_3_o_0
    [(7, 10, 10, 100, [44274628, 103225109, 67050481])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_3_o_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 3 1 2).eval r := by
  intro r hr
  rw [← lm_3_o_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_3_o_2
    [(7, 10, 10, 10000, [7583611670394896, 36884601962892776, 68253545647857873, 57020552305017002, 18145756949657009])]
    rfl rfl rfl r (by simpa using hr)

private def ug2_3_o_0 : ScaledIPoly := ⟨[3, 0, -2, 0, 3], 3, 2⟩
private theorem ug2_3_o_0_eq : ug2_3_o_0.toRealPoly = Polynomial.C ((6 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((12 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 1 2 ug2_3_o_0 (ScaledIPoly.ofNat 6) c2Sq_s (ScaledIPoly.ofNat 12) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_3_o_0 : ScaledIPoly := ⟨[1061447, -1760000, 1061447], 23924642343, 20000000000000000⟩
private theorem udw_3_o_0_eq : udw_3_o_0.toRealPoly = (detDPoly schedN10P3) ^ 1 * (schedN10P3.t1 * schedN10P3.t2) ^ 2 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_3_o_0 detDPow1_s w2Pow2_s rfl
  simpa [detDPow1_s_eq, w2Pow2_s_eq] using h
private def ud_3_o_0 : ScaledIPoly := ⟨[-42274939426400097, 225954486578140860, -102362544436061797, -137003980679619140, -27810643860861700, 316800000000000000, -171000000000000000], 87, 8000000000000000000⟩
private theorem ud_3_o_0_eq : ud_3_o_0.toRealPoly = upperDiag schedN10P3 3 1 := by
  have h := ScaledIPoly.recurrence_eq 1 274995889 600000000000000 ud_3_o_0 mu2_s udw_3_o_0 quadPow1_s ug2_3_o_0 rfl
  rw [mu2_s_eq, udw_3_o_0_eq, quadPow1_s_eq, ug2_3_o_0_eq] at h; exact h
private def ug2_3_o_1 : ScaledIPoly := ⟨[11, 0, 18, 0, 11], 1, 2⟩
private theorem ug2_3_o_1_eq : ug2_3_o_1.toRealPoly = Polynomial.C ((20 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((2 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 10 1 ug2_3_o_1 (ScaledIPoly.ofNat 20) c2Sq_s (ScaledIPoly.ofNat 2) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_3_o_1 : ScaledIPoly := ⟨[1195900208942361623, -5948816194511520000, 13451515308427084869, -17349408389023040000, 13451515308427084869, -5948816194511520000, 1195900208942361623], 658503, 8000000000000000000000000⟩
private theorem udw_3_o_1_eq : udw_3_o_1.toRealPoly = (detDPoly schedN10P3) ^ 3 * (schedN10P3.t1 * schedN10P3.t2) ^ 0 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_3_o_1 detDPow3_s w2Pow0_s rfl
  simpa [detDPow3_s_eq, w2Pow0_s_eq] using h
private def ud_3_o_1 : ScaledIPoly := ⟨[-1358833007856418524257, 8362290145976211561660, -24613971529784257810471, 47519172910529063004980, -68017359741530623885871, 76193981248857491324980, -68633837278708548437357, 50022903668304639881660, -28047586979105763837700, 10483440000000000000000, -1886225000000000000000], 658503, 3200000000000000000000000000⟩
private theorem ud_3_o_1_eq : ud_3_o_1.toRealPoly = upperDiag schedN10P3 3 3 := by
  have h := ScaledIPoly.recurrence_eq 1 1 200000000000000 ud_3_o_1 mu2_s udw_3_o_1 quadPow3_s ug2_3_o_1 rfl
  rw [mu2_s_eq, udw_3_o_1_eq, quadPow3_s_eq, ug2_3_o_1_eq] at h; exact h
private def uc2e_3_o_0 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 3, 4⟩
private theorem uc2e_3_o_0_eq : uc2e_3_o_0.toRealPoly = Polynomial.C ((12 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_3_o_0 (ScaledIPoly.ofNat 12) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_3_o_0 : ScaledIPoly := ⟨[81450625, -603592000, 2003152900, -3882450880, 4640015876, -2675266880, -2003152900, 7161309760, -9442933002, 7161309760, -2003152900, -2675266880, 4640015876, -3882450880, 2003152900, -603592000, 81450625], 171869283, 640000000000000000⟩
private theorem ue2_3_o_0_eq : ue2_3_o_0.toRealPoly = upperOffSq schedN10P3 3 1 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_3_o_0 quadPow4_s uc2e_3_o_0 rfl
  rw [quadPow4_s_eq, uc2e_3_o_0_eq] at h; exact h
private theorem um_3_o_0_eq : ScaledIPoly.one.toRealPoly = upperMinor schedN10P3 3 1 0 := ScaledIPoly.one_toRealPoly
private theorem um_3_o_1_eq : ud_3_o_0.toRealPoly = upperMinor schedN10P3 3 1 1 := ud_3_o_0_eq
private def um_3_o_2 : ScaledIPoly := ⟨[47670508097723140228213316138781652929, -588118684022754661814537537360218322040, 2828766388164157648259993313766492953116, -7774433115946168987825079282850028852160, 14467469913230050589717608507778448573174, -20423901853853503277759503735825629468240, 24376420095414246035599636984978750620116, -27512153199322764106878625643914898512160, 31363086677471997525783182019215165158529, -35150066671537775503026146932951932418040, 36384557119956756978974430522608097901400, -33499189106348209807626803279372852844000, 26563667383453488148366096978220946090000, -17006628859480096771448720000000000000000, 7929369949143539476329200000000000000000, -2317793280000000000000000000000000000000, 312770400000000000000000000000000000000], 57289761, 25600000000000000000000000000000000000000000000⟩
private theorem um_3_o_2_eq : um_3_o_2.toRealPoly = upperMinor schedN10P3 3 1 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 120000000000000000000000000000 um_3_o_2 ud_3_o_1 ud_3_o_0 ue2_3_o_0 ScaledIPoly.one rfl
  rw [ud_3_o_1_eq, um_3_o_1_eq, ue2_3_o_0_eq, um_3_o_0_eq] at h; exact h
theorem upper_3_o_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 3 1 1).eval r := by
  intro r hr
  rw [← um_3_o_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ud_3_o_0
    [(7, 10, 10, 10000, [4519245044052596528, 28644673746060937848, 75425092798187982819, 106082377397771397226, 84212190082479427347, 35672180498407484220, 6230237817519812600])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_3_o_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 3 1 2).eval r := by
  intro r hr
  rw [← um_3_o_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_3_o_2
    [(7, 10, 10, 100000000, [25107151675801616567182706108734092798927104, 536259861113794783632654330640177396728651008, 4950423374316033474666684263710520068841782368, 27143670657585596950540115007967993111417876240, 100680331393254309879330272130830593270900329409, 270570108655182849192998352264847977915515488500, 548426343747591678863561376349266357070644880742, 858841652850688706160571705950512123482285218164, 1053178789977392789827085604986440069311585045249, 1016685669884055200176389031776988459645866790160, 771064077594498050926552458667910612055259059200, 454943335568848815729010741281513872779716240000, 204776984190004612825471408979606951086540240000, 67963407086718692762638570807040133849808000000, 15673815084248956765584759636478027241088000000, 2241134256219819652349099343953379278720000000, 149366442068642687894523043112253262400000000])]
    rfl rfl rfl r (by simpa using hr)

private def lg_4_e_0 : ScaledIPoly := ⟨[4, -7, 4], 2, 1⟩
private theorem lg_4_e_0_eq : lg_4_e_0.toRealPoly = Polynomial.C ((2 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((30 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 4 1 15 lg_4_e_0 (ScaledIPoly.ofNat 2) cSq_s (ScaledIPoly.ofNat 30) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_4_e_0 : ScaledIPoly := ⟨[1], 112550881, 100000000⟩
private theorem lsh_4_e_0_eq : lsh_4_e_0.toRealPoly = schedN10P3.t1 ^ 0 * schedN10P3.t2 ^ 4 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_4_e_0 t1Pow0_s t2Pow4_s rfl
  simpa [t1Pow0_s_eq, t2Pow4_s_eq] using h
private def ld_4_e_0 : ScaledIPoly := ⟨[13636431499, -29125508810, 16000000000], 1, 2000000000⟩
private theorem ld_4_e_0_eq : ld_4_e_0.toRealPoly = lowerDiag schedN10P3 4 0 := by
  have h := ScaledIPoly.recurrence_eq 1 4000000000 112550881 ld_4_e_0 lg_4_e_0 ScaledIPoly.one mu_s lsh_4_e_0 rfl
  rw [lg_4_e_0_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_4_e_0_eq] at h; exact h
private def lg_4_e_1 : ScaledIPoly := ⟨[1, 0, 1], 6, 1⟩
private theorem lg_4_e_1_eq : lg_4_e_1.toRealPoly = Polynomial.C ((12 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((12 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 1 1 lg_4_e_1 (ScaledIPoly.ofNat 12) cSq_s (ScaledIPoly.ofNat 12) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_4_e_1 : ScaledIPoly := ⟨[1], 274995889, 100000000⟩
private theorem lsh_4_e_1_eq : lsh_4_e_1.toRealPoly = schedN10P3.t1 ^ 2 * schedN10P3.t2 ^ 2 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_4_e_1 t1Pow2_s t2Pow2_s rfl
  simpa [t1Pow2_s_eq, t2Pow2_s_eq] using h
private def ld_4_e_1 : ScaledIPoly := ⟨[6225086331, -2749958890, 12000000000], 1, 2000000000⟩
private theorem ld_4_e_1_eq : ld_4_e_1.toRealPoly = lowerDiag schedN10P3 4 2 := by
  have h := ScaledIPoly.recurrence_eq 1 12000000000 274995889 ld_4_e_1 lg_4_e_1 ScaledIPoly.one mu_s lsh_4_e_1 rfl
  rw [lg_4_e_1_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_4_e_1_eq] at h; exact h
private def lg_4_e_2 : ScaledIPoly := ⟨[4, 7, 4], 2, 1⟩
private theorem lg_4_e_2_eq : lg_4_e_2.toRealPoly = Polynomial.C ((30 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((2 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 4 15 1 lg_4_e_2 (ScaledIPoly.ofNat 30) cSq_s (ScaledIPoly.ofNat 2) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_4_e_2 : ScaledIPoly := ⟨[1], 671898241, 100000000⟩
private theorem lsh_4_e_2_eq : lsh_4_e_2.toRealPoly = schedN10P3.t1 ^ 4 * schedN10P3.t2 ^ 0 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_4_e_2 t1Pow4_s t2Pow0_s rfl
  simpa [t1Pow4_s_eq, t2Pow0_s_eq] using h
private def ld_4_e_2 : ScaledIPoly := ⟨[1890136939, 21281017590, 16000000000], 1, 2000000000⟩
private theorem ld_4_e_2_eq : ld_4_e_2.toRealPoly = lowerDiag schedN10P3 4 4 := by
  have h := ScaledIPoly.recurrence_eq 1 4000000000 671898241 ld_4_e_2 lg_4_e_2 ScaledIPoly.one mu_s lsh_4_e_2 rfl
  rw [lg_4_e_2_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_4_e_2_eq] at h; exact h
private def le2_4_e_0 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 3, 2⟩
private theorem le2_4_e_0_eq : le2_4_e_0.toRealPoly = lowerOffSq 4 0 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_4_e_0 (ScaledIPoly.ofNat 24) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private def le2_4_e_1 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 3, 2⟩
private theorem le2_4_e_1_eq : le2_4_e_1.toRealPoly = lowerOffSq 4 2 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_4_e_1 (ScaledIPoly.ofNat 24) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private theorem lm_4_e_0_eq : ScaledIPoly.one.toRealPoly = lowerMinor schedN10P3 4 0 0 := ScaledIPoly.one_toRealPoly
private theorem lm_4_e_1_eq : ld_4_e_0.toRealPoly = lowerMinor schedN10P3 4 0 1 := ld_4_e_0_eq
private def lm_4_e_2 : ScaledIPoly := ⟨[78887963328042740169, -218808432805102152220, 355332511161832820900, -393505447960000000000, 186000000000000000000], 1, 4000000000000000000⟩
private theorem lm_4_e_2_eq : lm_4_e_2.toRealPoly = lowerMinor schedN10P3 4 0 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 6000000000000000000 lm_4_e_2 ld_4_e_1 ld_4_e_0 le2_4_e_0 ScaledIPoly.one rfl
  rw [ld_4_e_1_eq, lm_4_e_1_eq, le2_4_e_0_eq, lm_4_e_0_eq] at h; exact h
private def lm_4_e_3 : ScaledIPoly := ⟨[67290464534810957764206002691, 1439991286673729528228865718130, -2654994411154418078711016324700, 2967617206845262968252219631000, -2227129299548264482000000000000, -2163064842760000000000000000000, 2880000000000000000000000000000], 1, 8000000000000000000000000000⟩
private theorem lm_4_e_3_eq : lm_4_e_3.toRealPoly = lowerMinor schedN10P3 4 0 3 := by
  have h := ScaledIPoly.recurrence_eq 1 1 6000000000000000000 lm_4_e_3 ld_4_e_2 lm_4_e_2 le2_4_e_1 ld_4_e_0 rfl
  rw [ld_4_e_2_eq, lm_4_e_2_eq, le2_4_e_1_eq, lm_4_e_1_eq] at h; exact h
theorem lower_4_e_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 4 0 1).eval r := by
  intro r hr
  rw [← lm_4_e_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ld_4_e_0
    [(7, 10, 10, 300, [362858444, 53166007, 170307563])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_4_e_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 4 0 2).eval r := by
  intro r hr
  rw [← lm_4_e_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_4_e_2
    [(7, 10, 10, 30000, [3173740727829771952, 8234570343345467512, 7935598776432755451, 5008100402508196174, 2635531241591136283])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_4_e_3_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 4 0 3).eval r := by
  intro r hr
  rw [← lm_4_e_3_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_4_e_3
    [(7, 10, 10, 3000000, [77592957581490154979441779904, 399284271729589121082671251536, 831994470082051378047888906132, 939999251609392502721548683927, 687678676036545811910998431789, 360519541891479352312200858069, 103236801530373631178091675707])]
    rfl rfl rfl r (by simpa using hr)

private def ug2_4_e_0 : ScaledIPoly := ⟨[4, 0, -7, 0, 4], 2, 1⟩
private theorem ug2_4_e_0_eq : ug2_4_e_0.toRealPoly = Polynomial.C ((2 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((30 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 4 1 15 ug2_4_e_0 (ScaledIPoly.ofNat 2) c2Sq_s (ScaledIPoly.ofNat 30) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_4_e_0 : ScaledIPoly := ⟨[1], 75622738966900321, 10000000000000000⟩
private theorem udw_4_e_0_eq : udw_4_e_0.toRealPoly = (detDPoly schedN10P3) ^ 0 * (schedN10P3.t1 * schedN10P3.t2) ^ 4 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_4_e_0 detDPow0_s w2Pow4_s rfl
  simpa [detDPow0_s_eq, w2Pow4_s_eq] using h
private def ud_4_e_0 : ScaledIPoly := ⟨[1349627884403041561, 31761550366098134820, 63562273896690032100, 0, -32000000000000000000], 1, 4000000000000000000⟩
private theorem ud_4_e_0_eq : ud_4_e_0.toRealPoly = upperDiag schedN10P3 4 0 := by
  have h := ScaledIPoly.recurrence_eq 1 75622738966900321 8000000000000000000 ud_4_e_0 mu2_s udw_4_e_0 quadPow0_s ug2_4_e_0 rfl
  rw [mu2_s_eq, udw_4_e_0_eq, quadPow0_s_eq, ug2_4_e_0_eq] at h; exact h
private def ug2_4_e_1 : ScaledIPoly := ⟨[1, 0, 0, 0, 1], 6, 1⟩
private theorem ug2_4_e_1_eq : ug2_4_e_1.toRealPoly = Polynomial.C ((12 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((12 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 1 1 ug2_4_e_1 (ScaledIPoly.ofNat 12) c2Sq_s (ScaledIPoly.ofNat 12) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_4_e_1 : ScaledIPoly := ⟨[1126669733809, -3736293440000, 5350939467618, -3736293440000, 1126669733809], 2081443883841, 4000000000000000000000000⟩
private theorem udw_4_e_1_eq : udw_4_e_1.toRealPoly = (detDPoly schedN10P3) ^ 2 * (schedN10P3.t1 * schedN10P3.t2) ^ 2 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_4_e_1 detDPow2_s w2Pow2_s rfl
  simpa [detDPow2_s_eq, w2Pow2_s_eq] using h
private def ud_4_e_1 : ScaledIPoly := ⟨[-79965170629334103760359, 479576195705372052144420, -928251003710886503600618, 864725522641936946848840, -580951976202074868720159, 829941875314676894704420, -1145641045494180068879900, 802560000000000000000000, -216600000000000000000000], 7569, 1600000000000000000000000000⟩
private theorem ud_4_e_1_eq : ud_4_e_1.toRealPoly = upperDiag schedN10P3 4 2 := by
  have h := ScaledIPoly.recurrence_eq 1 274995889 24000000000000000000 ud_4_e_1 mu2_s udw_4_e_1 quadPow2_s ug2_4_e_1 rfl
  rw [mu2_s_eq, udw_4_e_1_eq, quadPow2_s_eq, ug2_4_e_1_eq] at h; exact h
private def ug2_4_e_2 : ScaledIPoly := ⟨[4, 0, 7, 0, 4], 2, 1⟩
private theorem ug2_4_e_2_eq : ug2_4_e_2.toRealPoly = Polynomial.C ((30 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((2 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 4 15 1 ug2_4_e_2 (ScaledIPoly.ofNat 30) c2Sq_s (ScaledIPoly.ofNat 2) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_4_e_2 : ScaledIPoly := ⟨[1269384689081242917648481, -8419137470954225825920000, 26017371761005522070593924, -48404497532350677477760000, 59091099903848558305890886, -48404497532350677477760000, 26017371761005522070593924, -8419137470954225825920000, 1269384689081242917648481], 57289761, 1600000000000000000000000000000000⟩
private theorem udw_4_e_2_eq : udw_4_e_2.toRealPoly = (detDPoly schedN10P3) ^ 4 * (schedN10P3.t1 * schedN10P3.t2) ^ 0 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_4_e_2 detDPow4_s w2Pow0_s rfl
  simpa [detDPow4_s_eq, w2Pow0_s_eq] using h
private def ud_4_e_2 : ScaledIPoly := ⟨[-2046621352115171873317019879, 16135245944723308436181642020, -60597566122289215321989631416, 146778579140760247919365288080, -260145307161889518120701926874, 359602050234614677973006012120, -400112262682598993476938190916, 363344628201696437932642728080, -268850832345815394513144027479, 157730807982318699442820362020, -68535189331091875708235151900, 19314944000000000000000000000, -2606420000000000000000000000], 57289761, 640000000000000000000000000000000000⟩
private theorem ud_4_e_2_eq : ud_4_e_2.toRealPoly = upperDiag schedN10P3 4 4 := by
  have h := ScaledIPoly.recurrence_eq 1 1 8000000000000000000 ud_4_e_2 mu2_s udw_4_e_2 quadPow4_s ug2_4_e_2 rfl
  rw [mu2_s_eq, udw_4_e_2_eq, quadPow4_s_eq, ug2_4_e_2_eq] at h; exact h
private def uc2e_4_e_0 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 3, 2⟩
private theorem uc2e_4_e_0_eq : uc2e_4_e_0.toRealPoly = Polynomial.C ((24 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_4_e_0 (ScaledIPoly.ofNat 24) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_4_e_0 : ScaledIPoly := ⟨[9025, -33440, 49026, -33440, -9025, 66880, -98052, 66880, -9025, -33440, 49026, -33440, 9025], 22707, 800000000⟩
private theorem ue2_4_e_0_eq : ue2_4_e_0.toRealPoly = upperOffSq schedN10P3 4 0 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_4_e_0 quadPow2_s uc2e_4_e_0 rfl
  rw [quadPow2_s_eq, uc2e_4_e_0_eq] at h; exact h
private def uc2e_4_e_1 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 3, 2⟩
private theorem uc2e_4_e_1_eq : uc2e_4_e_1.toRealPoly = Polynomial.C ((24 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_4_e_1 (ScaledIPoly.ofNat 24) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_4_e_1 : ScaledIPoly := ⟨[735091890625, -8171126700000, 42255769743750, -134339962460000, 290831083154125, -442080302104320, 446771500231176, -189742630584320, -291566175044750, 774334021848640, -978054539949852, 774334021848640, -291566175044750, -189742630584320, 446771500231176, -442080302104320, 290831083154125, -134339962460000, 42255769743750, -8171126700000, 735091890625], 1300878603027, 128000000000000000000000000⟩
private theorem ue2_4_e_1_eq : ue2_4_e_1.toRealPoly = upperOffSq schedN10P3 4 2 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_4_e_1 quadPow6_s uc2e_4_e_1 rfl
  rw [quadPow6_s_eq, uc2e_4_e_1_eq] at h; exact h
private theorem um_4_e_0_eq : ScaledIPoly.one.toRealPoly = upperMinor schedN10P3 4 0 0 := ScaledIPoly.one_toRealPoly
private theorem um_4_e_1_eq : ud_4_e_0.toRealPoly = upperMinor schedN10P3 4 0 1 := ud_4_e_0_eq
private def um_4_e_2 : ScaledIPoly := ⟨[-324523224062396421983207929820467061280399, -1090008388057326112548145486744437719360760, 7719897978207299291515652615182563653895802, 2969880176725563710354318419861470141202480, -29545304828949071056103830348244518474757199, 20680539497985322777597044462385345084327240, 19944703059794185504709301654039995165276600, -11827522340484141654306775566855826776236000, -28814266220470983230485206339797742044790000, 18377406719161035529622560000000000000000000, 21716300929790701251296800000000000000000000, -24879360000000000000000000000000000000000000, 6714600000000000000000000000000000000000000], 7569, 6400000000000000000000000000000000000000000000⟩
private theorem um_4_e_2_eq : um_4_e_2.toRealPoly = upperMinor schedN10P3 4 0 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 24000000000000000000000000000000000000 um_4_e_2 ud_4_e_1 ud_4_e_0 ue2_4_e_0 ScaledIPoly.one rfl
  rw [ud_4_e_1_eq, um_4_e_1_eq, ue2_4_e_0_eq, um_4_e_0_eq] at h; exact h
private def um_4_e_3 : ScaledIPoly := ⟨[640365747306891426675558122264540648202182315605442290507924676051721, -3301099858034216503325603642578107745494877261488240590882135368217940, -9983368532752270264205772350426889768123820072358765570695873548368174, 121508844255563920183826578470506628310723053242311006103467442461992360, -405898353048900723087646543614749505866364144604447570148782889912345185, 592248508338178060095998525517652215912327357699483497011059338183050900, 160043455170373730851689348229857141536390901305940029790526114632756920, -2685286126490677860421477423080929723839858229457499559267692008529658800, 6747304246270910311415667798979073786861325192257956820629089457933455815, -10857193353070842819725939149565680074933884362317548449030989913449069100, 13415037231080080663503911948899523639770372588092140695111500496812132826, -13821112133444939397843093381397658294474335974037099578631652871628607640, 12292725500117783020553114356001948923821709120735926218596996256004230721, -8989799247903318685410107416199581088029611226761588880834313210221817940, 3917733204379342534044169239668961623963168003773774895468317706516021500, 2332377507868436752176340370506726014498226120621071789055859432212820000, -8292258010100438325743034444202771891354288774971868122949300050687850000, 12227200056496205221388718350258876594428959098930597730705107915372600000, -12971284136811717307926354762570867008450226004526244066381137746399000000, 10602133953253152017974278651046064943313137932560672000000000000000000000, -6622635310478643471885415448079292198599327668183920000000000000000000000, 3044492401716102585641696829160776000000000000000000000000000000000000000, -966000576034801995264944298941240000000000000000000000000000000000000000, 188262759168000000000000000000000000000000000000000000000000000000000000, -16936517160000000000000000000000000000000000000000000000000000000000000], 433626201009, 4096000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem um_4_e_3_eq : um_4_e_3.toRealPoly = upperMinor schedN10P3 4 0 3 := by
  have h := ScaledIPoly.recurrence_eq 1 1 24000000000000000000000000000000000000 um_4_e_3 ud_4_e_2 um_4_e_2 ue2_4_e_1 ud_4_e_0 rfl
  rw [ud_4_e_2_eq, um_4_e_2_eq, ue2_4_e_1_eq, um_4_e_1_eq] at h; exact h
theorem upper_4_e_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 4 0 1).eval r := by
  intro r hr
  rw [← um_4_e_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ud_4_e_0
    [(7, 10, 10, 10000, [47045027350049851664, 211233529546638660584, 348683829190318974657, 249427979140921374218, 64673452147191208481])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_4_e_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 4 0 2).eval r := by
  intro r hr
  rw [← um_4_e_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_4_e_2
    [(7, 10, 10, 100000000, [7632012061549906636688146482561159912881182976, 97354605168398659020444384265007105561718680832, 568370827692691328091589927882497037309023795552, 2010136349529232700666193963699078011344988485520, 4800554149948863897778358896302492161532185801721, 8161331209309751567242246576805834772220217712780, 10133151472360588847072610275033765142910626231798, 9260908947789738625474340070147828855935373414756, 6183525435334071574079570245102840388238063047961, 2941061839816376369257835346810586957159928229320, 945304114696403965419037755244818832627000639200, 184168458392936107313480019120702839990331816000, 16423433596401895896685114800063819682777640000])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_4_e_3_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 4 0 3).eval r := by
  intro r hr
  rw [← um_4_e_3_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_4_e_3
    [(7, 10, 10, 1000000000000, [3100229183207536707278829449145962166106189083194541435200015275099952936751104, 83558306565579382728350028095778202025630638186273180272794310383318667187648512, 1062155633807429816706840039357610908592801783939431221751790873232528772344817408, 8511233830507257576673770185018468265407322282462478266939742745340552894929800960, 48418051669982332761936281068976268655851413199655890831011017596103766467122603120, 208583742667642311571005984273169246488443594420109826746505240847949665836539663672, 708312187322625482910870158967235762842231982022052009704053523662504754515134937001, 1947490255618208446856123886116810126160635328719463218586522858312413443548060854454, 4417010399038064697741063639524943472990938869394773082346741555874749468897176469095, 8373555323623124700087230506102269624894509751041951057161938754134094125223726285540, 13391671710518788178446233241849256644175379379437782151593176615133823739701605965383, 18180074546720538478015205998042676795831103225706218590193614816511045826823144138934, 21027614909285028740802718727780856818796831954436304614362253785037056540714778000121, 20751130908643221881374745401389946966990137546496238804310658074061676049814957647960, 17459913924153361889818954564830338008108033264925605797892809423332147911696256656800, 12488710093810011370485443924646525951860287091710223038954775232011343951048702760000, 7552985592485553422216886874171122768790794965983448492554961541149493811760446200000, 3830042942857504173400583760067968010483938474380763898629876446168461813667529600000, 1608663756360959186261435421117662151414781912706759436717886085056324640761856000000, 549908825946875636191947045592318203407854649841447056438860083321629988986880000000, 149149172978112342212249331008956956264031241428682174925795850875532106232000000000, 30885431478236863989400644618411152491675229566222099844064838929079522240000000000, 4587240597203146955983274568961520643910343166540977989412432439617998080000000000, 435137696606777103890775212878034480552859212757803724245324752622092800000000000, 19800926368635180543311216457270003026469341416891356985385060177984000000000000])]
    rfl rfl rfl r (by simpa using hr)

private def lg_4_o_0 : ScaledIPoly := ⟨[13, -14, 13], 1, 2⟩
private theorem lg_4_o_0_eq : lg_4_o_0.toRealPoly = Polynomial.C ((6 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((20 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 3 10 lg_4_o_0 (ScaledIPoly.ofNat 6) cSq_s (ScaledIPoly.ofNat 20) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_4_o_0 : ScaledIPoly := ⟨[1], 175929047, 100000000⟩
private theorem lsh_4_o_0_eq : lsh_4_o_0.toRealPoly = schedN10P3.t1 ^ 1 * schedN10P3.t2 ^ 3 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_4_o_0 t1Pow1_s t2Pow3_s rfl
  simpa [t1Pow1_s_eq, t2Pow3_s_eq] using h
private def ld_4_o_0 : ScaledIPoly := ⟨[9305490013, -15759290470, 13000000000], 1, 2000000000⟩
private theorem ld_4_o_0_eq : ld_4_o_0.toRealPoly = lowerDiag schedN10P3 4 1 := by
  have h := ScaledIPoly.recurrence_eq 1 1000000000 175929047 ld_4_o_0 lg_4_o_0 ScaledIPoly.one mu_s lsh_4_o_0 rfl
  rw [lg_4_o_0_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_4_o_0_eq] at h; exact h
private def lg_4_o_1 : ScaledIPoly := ⟨[13, 14, 13], 1, 2⟩
private theorem lg_4_o_1_eq : lg_4_o_1.toRealPoly = Polynomial.C ((20 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((6 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 10 3 lg_4_o_1 (ScaledIPoly.ofNat 20) cSq_s (ScaledIPoly.ofNat 6) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_4_o_1 : ScaledIPoly := ⟨[1], 429847943, 100000000⟩
private theorem lsh_4_o_1_eq : lsh_4_o_1.toRealPoly = schedN10P3.t1 ^ 3 * schedN10P3.t2 ^ 1 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_4_o_1 t1Pow3_s t2Pow1_s rfl
  simpa [t1Pow3_s_eq, t2Pow1_s_eq] using h
private def ld_4_o_1 : ScaledIPoly := ⟨[3973193197, 9701520570, 13000000000], 1, 2000000000⟩
private theorem ld_4_o_1_eq : ld_4_o_1.toRealPoly = lowerDiag schedN10P3 4 3 := by
  have h := ScaledIPoly.recurrence_eq 1 1000000000 429847943 ld_4_o_1 lg_4_o_1 ScaledIPoly.one mu_s lsh_4_o_1 rfl
  rw [lg_4_o_1_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_4_o_1_eq] at h; exact h
private def le2_4_o_0 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 9, 4⟩
private theorem le2_4_o_0_eq : le2_4_o_0.toRealPoly = lowerOffSq 4 1 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_4_o_0 (ScaledIPoly.ofNat 36) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private theorem lm_4_o_0_eq : ScaledIPoly.one.toRealPoly = lowerMinor schedN10P3 4 1 0 := ScaledIPoly.one_toRealPoly
private theorem lm_4_o_1_eq : ld_4_o_0.toRealPoly = lowerMinor schedN10P3 4 1 1 := ld_4_o_0_eq
private def lm_4_o_2 : ScaledIPoly := ⟨[27972509614403041561, 27662697090098134820, 37733801066690032100, -78751008700000000000, 160000000000000000000], 1, 4000000000000000000⟩
private theorem lm_4_o_2_eq : lm_4_o_2.toRealPoly = lowerMinor schedN10P3 4 1 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 9000000000000000000 lm_4_o_2 ld_4_o_1 ld_4_o_0 le2_4_o_0 ScaledIPoly.one rfl
  rw [ld_4_o_1_eq, lm_4_o_1_eq, le2_4_o_0_eq, lm_4_o_0_eq] at h; exact h
theorem lower_4_o_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 4 1 1).eval r := by
  intro r hr
  rw [← lm_4_o_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ld_4_o_0
    [(7, 10, 10, 100, [4643986684, 10020186227, 6546199543])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_4_o_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 4 1 2).eval r := by
  intro r hr
  rw [← lm_4_o_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_4_o_2
    [(7, 10, 10, 10000, [77230364116049851664, 364195267202538660584, 660051718363018974657, 546408814347721374218, 174617999071191208481])]
    rfl rfl rfl r (by simpa using hr)

private def ug2_4_o_0 : ScaledIPoly := ⟨[13, 0, -14, 0, 13], 1, 2⟩
private theorem ug2_4_o_0_eq : ug2_4_o_0.toRealPoly = Polynomial.C ((6 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((20 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 3 10 ug2_4_o_0 (ScaledIPoly.ofNat 6) c2Sq_s (ScaledIPoly.ofNat 20) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_4_o_0 : ScaledIPoly := ⟨[1061447, -1760000, 1061447], 396742343973969, 200000000000000000000⟩
private theorem udw_4_o_0_eq : udw_4_o_0.toRealPoly = (detDPoly schedN10P3) ^ 1 * (schedN10P3.t1 * schedN10P3.t2) ^ 3 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_4_o_0 detDPow1_s w2Pow3_s rfl
  simpa [detDPow1_s_eq, w2Pow3_s_eq] using h
private def ud_4_o_0 : ScaledIPoly := ⟨[-335352320507992808551, 3069508850925309881380, -562247074383212779651, -3697607411610124198620, 674047092855330428900, 4576000000000000000000, -2470000000000000000000], 87, 80000000000000000000000⟩
private theorem ud_4_o_0_eq : ud_4_o_0.toRealPoly = upperDiag schedN10P3 4 1 := by
  have h := ScaledIPoly.recurrence_eq 1 4560256827287 2000000000000000000 ud_4_o_0 mu2_s udw_4_o_0 quadPow1_s ug2_4_o_0 rfl
  rw [mu2_s_eq, udw_4_o_0_eq, quadPow1_s_eq, ug2_4_o_0_eq] at h; exact h
private def ug2_4_o_1 : ScaledIPoly := ⟨[13, 0, 14, 0, 13], 1, 2⟩
private theorem ug2_4_o_1_eq : ug2_4_o_1.toRealPoly = Polynomial.C ((20 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((6 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 10 3 ug2_4_o_1 (ScaledIPoly.ofNat 20) c2Sq_s (ScaledIPoly.ofNat 6) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_4_o_1 : ScaledIPoly := ⟨[1195900208942361623, -5948816194511520000, 13451515308427084869, -17349408389023040000, 13451515308427084869, -5948816194511520000, 1195900208942361623], 10919955249, 80000000000000000000000000000⟩
private theorem udw_4_o_1_eq : udw_4_o_1.toRealPoly = (detDPoly schedN10P3) ^ 3 * (schedN10P3.t1 * schedN10P3.t2) ^ 1 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_4_o_1 detDPow3_s w2Pow1_s rfl
  simpa [detDPow3_s_eq, w2Pow1_s_eq] using h
private def ud_4_o_1 : ScaledIPoly := ⟨[-13546008594282988387753831, 88720171970723516327007780, -261491103687412347271040593, 479907164477703451811583340, -638064375719802335899398793, 688704419421003778642143340, -648287422718823858736691131, 521426531633895843157567780, -318430748683510881720579100, 123895200000000000000000000, -22291750000000000000000000], 658503, 32000000000000000000000000000000⟩
private theorem ud_4_o_1_eq : ud_4_o_1.toRealPoly = upperDiag schedN10P3 4 3 := by
  have h := ScaledIPoly.recurrence_eq 1 16583 2000000000000000000 ud_4_o_1 mu2_s udw_4_o_1 quadPow3_s ug2_4_o_1 rfl
  rw [mu2_s_eq, udw_4_o_1_eq, quadPow3_s_eq, ug2_4_o_1_eq] at h; exact h
private def uc2e_4_o_0 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 9, 4⟩
private theorem uc2e_4_o_0_eq : uc2e_4_o_0.toRealPoly = Polynomial.C ((36 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_4_o_0 (ScaledIPoly.ofNat 36) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_4_o_0 : ScaledIPoly := ⟨[81450625, -603592000, 2003152900, -3882450880, 4640015876, -2675266880, -2003152900, 7161309760, -9442933002, 7161309760, -2003152900, -2675266880, 4640015876, -3882450880, 2003152900, -603592000, 81450625], 515607849, 640000000000000000⟩
private theorem ue2_4_o_0_eq : ue2_4_o_0.toRealPoly = upperOffSq schedN10P3 4 1 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_4_o_0 quadPow4_s uc2e_4_o_0 rfl
  rw [quadPow4_s_eq, uc2e_4_o_0_eq] at h; exact h
private theorem um_4_o_0_eq : ScaledIPoly.one.toRealPoly = upperMinor schedN10P3 4 1 0 := ScaledIPoly.one_toRealPoly
private theorem um_4_o_1_eq : ud_4_o_0.toRealPoly = upperMinor schedN10P3 4 1 1 := ud_4_o_0_eq
private def um_4_o_2 : ScaledIPoly := ⟨[1610462915714013842832105567914308024099808881, -49602796821112260479561553694637550703478093560, 295521700835226778653953822806164668054369740124, -823613842116108561544450202634566937875388770240, 1329854681356341805257224546711293880420765681686, -1398313183720401714814714877881690924603256065360, 1250928877225984069272389151640735172888100703124, -1542745297069814410209610773730715756696216510240, 2277047346894378400356608984159285425051508287281, -2813773926295203711382668224845240849566829437560, 3001446835019278571687338260866976480994527344600, -3180540058106778495591704238158686630301958316000, 3160057512347798786216050038369142708440624010000, -2439357068034978806693323713200000000000000000000, 1266329190766114065761398802000000000000000000000, -386298880000000000000000000000000000000000000000, 52128400000000000000000000000000000000000000000], 57289761, 2560000000000000000000000000000000000000000000000000000⟩
private theorem um_4_o_2_eq : um_4_o_2.toRealPoly = upperMinor schedN10P3 4 1 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 36000000000000000000000000000000000000 um_4_o_2 ud_4_o_1 ud_4_o_0 ue2_4_o_0 ScaledIPoly.one rfl
  rw [ud_4_o_1_eq, um_4_o_1_eq, ue2_4_o_0_eq, um_4_o_0_eq] at h; exact h
theorem upper_4_o_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 4 1 1).eval r := by
  intro r hr
  rw [← um_4_o_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ud_4_o_0
    [(7, 10, 10, 10000, [90985746350424208223824, 569145375996128532333384, 1485030742052351319087477, 2078287531267243080198758, 1650159499337756343695301, 704358057205091310820260, 125434913727931052345800])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_4_o_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 4 1 2).eval r := by
  intro r hr
  rw [← um_4_o_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_4_o_2
    [(7, 10, 10, 900000000, [2716586914311830476120035077384429393221673023408384, 46162653267324579271749435921145096127987941746189568, 365712417731050321173307423494755542345679415848076128, 1797133456170328770504119336707996185112464947456753040, 6142348480054662792130040061786960807735613324024533289, 15505390979887199119906177778082899379509189317036308500, 29938530570310867484872884918680220661128813420327252182, 45144871466703325897167870351480935658840248813396458644, 53767552025231804706472868985376199379631305279705997929, 50774751615415551752733277392834586451489751459513961360, 37906490717651890249290766929004616996652231345556403200, 22142440326510685105730562043301843275076774287393040000, 9921540476495804952132743909350069521846961025897040000, 3296232249037222433865524531390231407411882604368000000, 765492830659446465687409834274586658903245765248000000, 110956413303121823435995982613756478811753909120000000, 7555057738205892575134755288599934742982030400000000])]
    rfl rfl rfl r (by simpa using hr)

private def lg_5_e_0 : ScaledIPoly := ⟨[11, -20, 11], 1, 1⟩
private theorem lg_5_e_0_eq : lg_5_e_0.toRealPoly = Polynomial.C ((2 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((42 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 1 21 lg_5_e_0 (ScaledIPoly.ofNat 2) cSq_s (ScaledIPoly.ofNat 42) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_5_e_0 : ScaledIPoly := ⟨[1], 11592740743, 10000000000⟩
private theorem lsh_5_e_0_eq : lsh_5_e_0.toRealPoly = schedN10P3.t1 ^ 0 * schedN10P3.t2 ^ 5 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_5_e_0 t1Pow0_s t2Pow5_s rfl
  simpa [t1Pow0_s_eq, t2Pow5_s_eq] using h
private def ld_5_e_0 : ScaledIPoly := ⟨[1956552444397, -4115927407430, 2200000000000], 1, 200000000000⟩
private theorem ld_5_e_0_eq : ld_5_e_0.toRealPoly = lowerDiag schedN10P3 5 0 := by
  have h := ScaledIPoly.recurrence_eq 1 200000000000 11592740743 ld_5_e_0 lg_5_e_0 ScaledIPoly.one mu_s lsh_5_e_0 rfl
  rw [lg_5_e_0_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_5_e_0_eq] at h; exact h
private def lg_5_e_1 : ScaledIPoly := ⟨[2, -1, 2], 4, 1⟩
private theorem lg_5_e_1_eq : lg_5_e_1.toRealPoly = Polynomial.C ((12 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((20 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 4 3 5 lg_5_e_1 (ScaledIPoly.ofNat 12) cSq_s (ScaledIPoly.ofNat 20) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_5_e_1 : ScaledIPoly := ⟨[1], 28324576567, 10000000000⟩
private theorem lsh_5_e_1_eq : lsh_5_e_1.toRealPoly = schedN10P3.t1 ^ 2 * schedN10P3.t2 ^ 3 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_5_e_1 t1Pow2_s t2Pow3_s rfl
  simpa [t1Pow2_s_eq, t2Pow3_s_eq] using h
private def ld_5_e_1 : ScaledIPoly := ⟨[1005183892093, -1083245765670, 1600000000000], 1, 200000000000⟩
private theorem ld_5_e_1_eq : ld_5_e_1.toRealPoly = lowerDiag schedN10P3 5 2 := by
  have h := ScaledIPoly.recurrence_eq 1 800000000000 28324576567 ld_5_e_1 lg_5_e_1 ScaledIPoly.one mu_s lsh_5_e_1 rfl
  rw [lg_5_e_1_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_5_e_1_eq] at h; exact h
private def lg_5_e_2 : ScaledIPoly := ⟨[3, 4, 3], 3, 1⟩
private theorem lg_5_e_2_eq : lg_5_e_2.toRealPoly = Polynomial.C ((30 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((6 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 5 1 lg_5_e_2 (ScaledIPoly.ofNat 30) cSq_s (ScaledIPoly.ofNat 6) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_5_e_2 : ScaledIPoly := ⟨[1], 69205518823, 10000000000⟩
private theorem lsh_5_e_2_eq : lsh_5_e_2.toRealPoly = schedN10P3.t1 ^ 4 * schedN10P3.t2 ^ 1 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_5_e_2 t1Pow4_s t2Pow1_s rfl
  simpa [t1Pow4_s_eq, t2Pow1_s_eq] using h
private def ld_5_e_2 : ScaledIPoly := ⟨[346684104717, 1707944811770, 1800000000000], 1, 200000000000⟩
private theorem ld_5_e_2_eq : ld_5_e_2.toRealPoly = lowerDiag schedN10P3 5 4 := by
  have h := ScaledIPoly.recurrence_eq 1 600000000000 69205518823 ld_5_e_2 lg_5_e_2 ScaledIPoly.one mu_s lsh_5_e_2 rfl
  rw [lg_5_e_2_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_5_e_2_eq] at h; exact h
private def le2_5_e_0 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 5, 2⟩
private theorem le2_5_e_0_eq : le2_5_e_0.toRealPoly = lowerOffSq 5 0 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_5_e_0 (ScaledIPoly.ofNat 40) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private def le2_5_e_1 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 9, 2⟩
private theorem le2_5_e_1_eq : le2_5_e_1.toRealPoly = lowerOffSq 5 2 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_5_e_1 (ScaledIPoly.ofNat 72) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private theorem lm_5_e_0_eq : ScaledIPoly.one.toRealPoly = lowerMinor schedN10P3 5 0 0 := ScaledIPoly.one_toRealPoly
private theorem lm_5_e_1_eq : ld_5_e_0.toRealPoly = lowerMinor schedN10P3 5 0 1 := ld_5_e_0_eq
private def lm_5_e_2 : ScaledIPoly := ⟨[1866695001143049430452921, -6256691081677076732901980, 10000449409543448396928100, -8968624536362000000000000, 3420000000000000000000000], 1, 40000000000000000000000⟩
private theorem lm_5_e_2_eq : lm_5_e_2.toRealPoly = lowerMinor schedN10P3 5 0 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 100000000000000000000000 lm_5_e_2 ld_5_e_1 ld_5_e_0 le2_5_e_0 ScaledIPoly.one rfl
  rw [ld_5_e_1_eq, lm_5_e_1_eq, le2_5_e_0_eq, lm_5_e_0_eq] at h; exact h
private def lm_5_e_3 : ScaledIPoly := ⟨[294974045259517383443847672702528357, 1759983629554609824290885589575040510, -3550676339442361858482953795440456900, 1227158302772975312484954000723737000, 4308373389726287503889840000000000000, -9561485975860800000000000000000000000, 5760000000000000000000000000000000000], 1, 8000000000000000000000000000000000⟩
private theorem lm_5_e_3_eq : lm_5_e_3.toRealPoly = lowerMinor schedN10P3 5 0 3 := by
  have h := ScaledIPoly.recurrence_eq 1 1 180000000000000000000000 lm_5_e_3 ld_5_e_2 lm_5_e_2 le2_5_e_1 ld_5_e_0 rfl
  rw [ld_5_e_2_eq, lm_5_e_2_eq, le2_5_e_1_eq, lm_5_e_1_eq] at h; exact h
theorem lower_5_e_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 5 0 1).eval r := by
  intro r hr
  rw [← lm_5_e_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ld_5_e_0
    [(14, 17, 20, 600, [102268839464, 100944938185, 31676098721]), (17, 20, 20, 600, [31676098721, 25759456699, 27083357978])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_5_e_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 5 0 2).eval r := by
  intro r hr
  rw [← lm_5_e_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_5_e_2
    [(7, 10, 10, 30000, [44045079557739810638768, 101410320554120344834808, 76594620811419622579659, 30604977364179453209966, 20609597549140364826347])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_5_e_3_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 5 0 3).eval r := by
  intro r hr
  rw [← lm_5_e_3_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_5_e_3
    [(7, 10, 10, 3000000, [104382073460824818552370010629158208, 509690744374464210024669377477178672, 971974128909157598612944104130901964, 932206843719082608162871408341498929, 531535865214948471032595783573498603, 244037150161460125219226935035164163, 79442350670076055208857822520282989])]
    rfl rfl rfl r (by simpa using hr)

private def ug2_5_e_0 : ScaledIPoly := ⟨[11, 0, -20, 0, 11], 1, 1⟩
private theorem ug2_5_e_0_eq : ug2_5_e_0.toRealPoly = Polynomial.C ((2 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((42 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 1 21 ug2_5_e_0 (ScaledIPoly.ofNat 2) c2Sq_s (ScaledIPoly.ofNat 42) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_5_e_0 : ScaledIPoly := ⟨[1], 1254051880288108023143, 100000000000000000000⟩
private theorem udw_5_e_0_eq : udw_5_e_0.toRealPoly = (detDPoly schedN10P3) ^ 0 * (schedN10P3.t1 * schedN10P3.t2) ^ 5 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_5_e_0 detDPow0_s w2Pow5_s rfl
  simpa [detDPow0_s_eq, w2Pow5_s_eq] using h
private def ud_5_e_0 : ScaledIPoly := ⟨[113036879207055638206063, 526701789721005369720060, 925405188028810802314300, 0, -440000000000000000000000], 1, 40000000000000000000000⟩
private theorem ud_5_e_0_eq : ud_5_e_0.toRealPoly = upperDiag schedN10P3 5 0 := by
  have h := ScaledIPoly.recurrence_eq 1 1254051880288108023143 40000000000000000000000 ud_5_e_0 mu2_s udw_5_e_0 quadPow0_s ug2_5_e_0 rfl
  rw [mu2_s_eq, udw_5_e_0_eq, quadPow0_s_eq, ug2_5_e_0_eq] at h; exact h
private def ug2_5_e_1 : ScaledIPoly := ⟨[2, 0, -1, 0, 2], 4, 1⟩
private theorem ug2_5_e_1_eq : ug2_5_e_1.toRealPoly = Polynomial.C ((12 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((20 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 4 3 5 ug2_5_e_1 (ScaledIPoly.ofNat 12) c2Sq_s (ScaledIPoly.ofNat 20) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_5_e_1 : ScaledIPoly := ⟨[1126669733809, -3736293440000, 5350939467618, -3736293440000, 1126669733809], 34516583925735303, 40000000000000000000000000000⟩
private theorem udw_5_e_1_eq : udw_5_e_1.toRealPoly = (detDPoly schedN10P3) ^ 2 * (schedN10P3.t1 * schedN10P3.t2) ^ 3 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_5_e_1 detDPow2_s w2Pow3_s rfl
  simpa [detDPow2_s_eq, w2Pow3_s_eq] using h
private def ud_5_e_1 : ScaledIPoly := ⟨[-622184624546247442658033297, 5344759573382184740710916860, -10125550602537630889209048294, 6381290861971240389594313720, -382011021359007547986396697, 5804473638343286944883396860, -13730529665429988082235381700, 10700800000000000000000000000, -2888000000000000000000000000], 7569, 16000000000000000000000000000000⟩
private theorem ud_5_e_1_eq : ud_5_e_1.toRealPoly = upperDiag schedN10P3 5 2 := by
  have h := ScaledIPoly.recurrence_eq 1 4560256827287 160000000000000000000000 ud_5_e_1 mu2_s udw_5_e_1 quadPow2_s ug2_5_e_1 rfl
  rw [mu2_s_eq, udw_5_e_1_eq, quadPow2_s_eq, ug2_5_e_1_eq] at h; exact h
private def ug2_5_e_2 : ScaledIPoly := ⟨[3, 0, 4, 0, 3], 3, 1⟩
private theorem ug2_5_e_2_eq : ug2_5_e_2.toRealPoly = Polynomial.C ((30 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((6 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 5 1 ug2_5_e_2 (ScaledIPoly.ofNat 30) c2Sq_s (ScaledIPoly.ofNat 6) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_5_e_2 : ScaledIPoly := ⟨[1269384689081242917648481, -8419137470954225825920000, 26017371761005522070593924, -48404497532350677477760000, 59091099903848558305890886, -48404497532350677477760000, 26017371761005522070593924, -8419137470954225825920000, 1269384689081242917648481], 950036106663, 16000000000000000000000000000000000000⟩
private theorem udw_5_e_2_eq : udw_5_e_2.toRealPoly = (detDPoly schedN10P3) ^ 4 * (schedN10P3.t1 * schedN10P3.t2) ^ 1 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_5_e_2 detDPow4_s w2Pow1_s rfl
  simpa [detDPow4_s_eq, w2Pow1_s_eq] using h
private def ud_5_e_2 : ScaledIPoly := ⟨[-20039084022125895175216140653457, 164564187149346623797200169617660, -626496717698522057684554057771528, 1500665296897947191246834572230640, -2581732423471757878995600053351542, 3455856842901095204826358698985960, -3796542366715091108828066019960028, 3517920013329212030237014359750640, -2726096147596800687211467407684257, 1682286107777510992860290063377660, -758126323370096574869663523957700, 217293120000000000000000000000000, -29322225000000000000000000000000], 57289761, 6400000000000000000000000000000000000000⟩
private theorem ud_5_e_2_eq : ud_5_e_2.toRealPoly = upperDiag schedN10P3 5 4 := by
  have h := ScaledIPoly.recurrence_eq 1 16583 120000000000000000000000 ud_5_e_2 mu2_s udw_5_e_2 quadPow4_s ug2_5_e_2 rfl
  rw [mu2_s_eq, udw_5_e_2_eq, quadPow4_s_eq, ug2_5_e_2_eq] at h; exact h
private def uc2e_5_e_0 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 5, 2⟩
private theorem uc2e_5_e_0_eq : uc2e_5_e_0.toRealPoly = Polynomial.C ((40 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_5_e_0 (ScaledIPoly.ofNat 40) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_5_e_0 : ScaledIPoly := ⟨[9025, -33440, 49026, -33440, -9025, 66880, -98052, 66880, -9025, -33440, 49026, -33440, 9025], 7569, 160000000⟩
private theorem ue2_5_e_0_eq : ue2_5_e_0.toRealPoly = upperOffSq schedN10P3 5 0 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_5_e_0 quadPow2_s uc2e_5_e_0 rfl
  rw [quadPow2_s_eq, uc2e_5_e_0_eq] at h; exact h
private def uc2e_5_e_1 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 9, 2⟩
private theorem uc2e_5_e_1_eq : uc2e_5_e_1.toRealPoly = Polynomial.C ((72 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_5_e_1 (ScaledIPoly.ofNat 72) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_5_e_1 : ScaledIPoly := ⟨[735091890625, -8171126700000, 42255769743750, -134339962460000, 290831083154125, -442080302104320, 446771500231176, -189742630584320, -291566175044750, 774334021848640, -978054539949852, 774334021848640, -291566175044750, -189742630584320, 446771500231176, -442080302104320, 290831083154125, -134339962460000, 42255769743750, -8171126700000, 735091890625], 3902635809081, 128000000000000000000000000⟩
private theorem ue2_5_e_1_eq : ue2_5_e_1.toRealPoly = upperOffSq schedN10P3 5 2 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_5_e_1 quadPow6_s uc2e_5_e_1 rfl
  rw [quadPow6_s_eq, uc2e_5_e_1_eq] at h; exact h
private theorem um_5_e_0_eq : ScaledIPoly.one.toRealPoly = upperMinor schedN10P3 5 0 0 := ScaledIPoly.one_toRealPoly
private theorem um_5_e_1_eq : ud_5_e_0.toRealPoly = upperMinor schedN10P3 5 0 1 := ud_5_e_0_eq
private def um_5_e_2 : ScaledIPoly := ⟨[-106429808249321436597218503204260949912020801279711, 410209187001755945276234645913295633559255292084360, 898656913098043050377517367776991989302164384357978, 468003818057083845747064759791200238326931516604720, -5742519840382798682682592518570632947342779998154911, 3740979154575876982954692697941705032036349330716360, 5999105714530448414844455802199586912030940547897400, -3726107472148471586843074416638677019161022893804000, -7192438533077881899664805317004548153799703868310000, 5961252666473388869904633541600000000000000000000000, 3172758869761989159099869548000000000000000000000000, -4574592000000000000000000000000000000000000000000000, 1234620000000000000000000000000000000000000000000000], 7569, 640000000000000000000000000000000000000000000000000000⟩
private theorem um_5_e_2_eq : um_5_e_2.toRealPoly = upperMinor schedN10P3 5 0 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 4000000000000000000000000000000000000000000000 um_5_e_2 ud_5_e_1 ud_5_e_0 ue2_5_e_0 ScaledIPoly.one rfl
  rw [ud_5_e_1_eq, um_5_e_1_eq, ue2_5_e_0_eq, um_5_e_0_eq] at h; exact h
private def um_5_e_3 : ScaledIPoly := ⟨[1534489918590917176330257926540643676157617639481914356319123162942398477376110927, -21872207226909141753474026736903417911218128173998988168707731374837192559554928780, 107874013409828858214332980491358307466769061872289323107715348271535604098594436062, -274668210508413777347716326740595409752656980041076903383186788708774496301566472680, 512981663483898051983575022893147728623323109369540546401622897631737749118328936905, -1265356214645087120703886797826491114677033413505794811933079836826466327527970091700, 3805950527149864590784899195197085378136090780960233170237441066805695337161094076040, -8953714774122532977730503697472549937394616349123672678352945463300546381128639675600, 15052318391193314309548893287248349203775181008722848413784030130071319866483500823905, -19043055936481690094086981104957596737608438009735291167819349226966150585229628531700, 20258690209106677774894963321098960347047663635174252935832829590378421098782385223062, -20746747411230370582694960307372454326345134578809410418007956542645796972971768672680, 21004010128608478278582788952486026668395756183760766916857028783802070811796596483927, -18641816301572250792483940371095560377146467518805392237922265014369779336569738128780, 12538155883324342176769579302690348482169361637537334765906130979224076612023878670500, -4771722691391402550080892051054249910296456986152821820902627381560112221032780660000, -2759504604027907957286817644237521725699321558839074237083821710683163122999362950000, 9814727122163983502482406638341755272244075096647735313540365633322003370452136200000, -14981187499601682370881680718629249758241818558067707902822249760694820949189513000000, 15519559294232614332889899811240989336147056275547990624607360000000000000000000000000, -11290385038230075948821311420157570481294336107864086480369600000000000000000000000000, 5685791056585218958732738387788432297600000000000000000000000000000000000000000000000, -1894089217182623807313705374075568624000000000000000000000000000000000000000000000000, 376525518336000000000000000000000000000000000000000000000000000000000000000000000000, -33873034320000000000000000000000000000000000000000000000000000000000000000000000000], 433626201009, 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem um_5_e_3_eq : um_5_e_3.toRealPoly = upperMinor schedN10P3 5 0 3 := by
  have h := ScaledIPoly.recurrence_eq 1 1 7200000000000000000000000000000000000000000000 um_5_e_3 ud_5_e_2 um_5_e_2 ue2_5_e_1 ud_5_e_0 rfl
  rw [ud_5_e_2_eq, um_5_e_2_eq, ue2_5_e_1_eq, um_5_e_1_eq] at h; exact h
theorem upper_5_e_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 5 0 1).eval r := by
  intro r hr
  rw [← um_5_e_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ud_5_e_0
    [(7, 10, 10, 30000, [276510891381958896714704, 1227902470823969636154824, 2013596219821019852245677, 1438440592697966382885698, 375047952318957270080141])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_5_e_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 5 0 2).eval r := by
  intro r hr
  rw [← um_5_e_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_5_e_2
    [(7, 10, 10, 300000000, [908879837146633204559918765096982267732374487952261888, 11362274877777874646387104076849810938176291001101033216, 65192290807507633773205738842515711844136922126658828576, 227183659002280308018208087923727258937009864756778675760, 535916510420291779280339112465086148363361278885814708323, 902069645820534638587280075026237143687867757899827587140, 1111437037575020304323589136560727874465066569386670359474, 1010257687447199440725997954271268198412333646245930646028, 672427312992567692927954888886092922172210430504028277443, 319585730907739658580134501562778412165333126199349755160, 102912737871442956699004713836154807840734748726790749600, 20147431493486497125368378520829158595988683048634808000, 1811662232133708874722592026015535783467045033707320000])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_5_e_3_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 5 0 3).eval r := by
  intro r hr
  rw [← um_5_e_3_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_5_e_3
    [(7, 10, 10, 3000000000000, [10574009165058711916691468466267553495411691161721506267563732791449185773831335902878191616, 262648617343349449193049538409731177210989825745376748679283731613843088926869424802415515648, 3122469572440100208499357390136323930373408674794168339513471172051572229682723646854469004032, 23662956172223624703486226031596535691105676983863940959115055218119795306664757731478668931840, 128420769117931800472227955451344006689652548126854369250754418576725873792288464433351895778480, 531486961957780768896885083530884188602511368922994227718799998979298218494346985803869590739288, 1743819178622968277311137855545505633046543633155879048357087598004331882523441770343622960915429, 4654588981500567224094428240132392194609420159328585273286721326012397369309773906277866774228766, 10289861866758499578902875696860674671065419649388903016342796848173322393253808060729239302731755, 19079340025629895654161899161236251652830742642236104980245514110496454714840891913984115275176660, 29933813016981562998180982180666444810134218661200566802213769391011127533867587119932037443935307, 39970801298466649046890025617391430016018654913117058637660620195523174217446006977825684123430686, 45580580859046284995016233010411254325006430450708511751849261809283237711189804354008779454033909, 44442572495894589514342201125639067341361335304408811162030573623874785345365664575707448489294840, 37018220938015337243793937509765389135515284354844585210983792676789837132231658006724407211367200, 26260146504570319013466963508039961646468849271530199468654505015760990592760752094911573404040000, 15778002180811015342527632947287401188343537122746180210362504323991316841714910798697151819800000, 7961787473960741100059890270165823172646430564705322249472929787130543997705500769049053398400000, 3333123529151133335713533742043234842226415483311331163953072860841463332324580492363188224000000, 1137524925640242202662997124660665817232247145635661850127043421185307639319554046756331520000000, 308526932774341224089042681675305566184346269927461670271872053690485141301148320117528000000000, 63999002045487234053339556146461269667884540483124153073934038083033622964501385120960000000000, 9539081005021687156757683199407792295888326008010173023335139532855203042187752536320000000000, 909840400487641843441522468857583989858148644816745763943663983611797682076695411200000000000, 41718990621543624845772348893948304645406038048759288351365179785087627789283136000000000000])]
    rfl rfl rfl r (by simpa using hr)

private def lg_5_o_0 : ScaledIPoly := ⟨[3, -4, 3], 3, 1⟩
private theorem lg_5_o_0_eq : lg_5_o_0.toRealPoly = Polynomial.C ((6 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((30 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 1 5 lg_5_o_0 (ScaledIPoly.ofNat 6) cSq_s (ScaledIPoly.ofNat 30) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_5_o_0 : ScaledIPoly := ⟨[1], 18120691841, 10000000000⟩
private theorem lsh_5_o_0_eq : lsh_5_o_0.toRealPoly = schedN10P3.t1 ^ 1 * schedN10P3.t2 ^ 4 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_5_o_0 t1Pow1_s t2Pow4_s rfl
  simpa [t1Pow1_s_eq, t2Pow4_s_eq] using h
private def ld_5_o_0 : ScaledIPoly := ⟨[1419465471339, -2581206918410, 1800000000000], 1, 200000000000⟩
private theorem ld_5_o_0_eq : ld_5_o_0.toRealPoly = lowerDiag schedN10P3 5 1 := by
  have h := ScaledIPoly.recurrence_eq 1 600000000000 18120691841 ld_5_o_0 lg_5_o_0 ScaledIPoly.one mu_s lsh_5_o_0 rfl
  rw [lg_5_o_0_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_5_o_0_eq] at h; exact h
private def lg_5_o_1 : ScaledIPoly := ⟨[2, 1, 2], 4, 1⟩
private theorem lg_5_o_1_eq : lg_5_o_1.toRealPoly = Polynomial.C ((20 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((12 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 4 5 3 lg_5_o_1 (ScaledIPoly.ofNat 20) cSq_s (ScaledIPoly.ofNat 12) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_5_o_1 : ScaledIPoly := ⟨[1], 44274338129, 10000000000⟩
private theorem lsh_5_o_1_eq : lsh_5_o_1.toRealPoly = schedN10P3.t1 ^ 3 * schedN10P3.t2 ^ 2 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_5_o_1 t1Pow3_s t2Pow2_s rfl
  simpa [t1Pow3_s_eq, t2Pow2_s_eq] using h
private def ld_5_o_1 : ScaledIPoly := ⟨[670238899291, 357256618710, 1600000000000], 1, 200000000000⟩
private theorem ld_5_o_1_eq : ld_5_o_1.toRealPoly = lowerDiag schedN10P3 5 3 := by
  have h := ScaledIPoly.recurrence_eq 1 800000000000 44274338129 ld_5_o_1 lg_5_o_1 ScaledIPoly.one mu_s lsh_5_o_1 rfl
  rw [lg_5_o_1_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_5_o_1_eq] at h; exact h
private def lg_5_o_2 : ScaledIPoly := ⟨[11, 20, 11], 1, 1⟩
private theorem lg_5_o_2_eq : lg_5_o_2.toRealPoly = Polynomial.C ((42 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((2 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 21 1 lg_5_o_2 (ScaledIPoly.ofNat 42) cSq_s (ScaledIPoly.ofNat 2) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_5_o_2 : ScaledIPoly := ⟨[1], 108175616801, 10000000000⟩
private theorem lsh_5_o_2_eq : lsh_5_o_2.toRealPoly = schedN10P3.t1 ^ 5 * schedN10P3.t2 ^ 0 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_5_o_2 t1Pow5_s t2Pow0_s rfl
  simpa [t1Pow5_s_eq, t2Pow0_s_eq] using h
private def ld_5_o_2 : ScaledIPoly := ⟨[-71687952821, 2918243831990, 2200000000000], 1, 200000000000⟩
private theorem ld_5_o_2_eq : ld_5_o_2.toRealPoly = lowerDiag schedN10P3 5 5 := by
  have h := ScaledIPoly.recurrence_eq 1 200000000000 108175616801 ld_5_o_2 lg_5_o_2 ScaledIPoly.one mu_s lsh_5_o_2 rfl
  rw [lg_5_o_2_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_5_o_2_eq] at h; exact h
private def le2_5_o_0 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 9, 2⟩
private theorem le2_5_o_0_eq : le2_5_o_0.toRealPoly = lowerOffSq 5 1 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_5_o_0 (ScaledIPoly.ofNat 72) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private def le2_5_o_1 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 5, 2⟩
private theorem le2_5_o_1_eq : le2_5_o_1.toRealPoly = lowerOffSq 5 3 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_5_o_1 (ScaledIPoly.ofNat 40) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private theorem lm_5_o_0_eq : ScaledIPoly.one.toRealPoly = lowerMinor schedN10P3 5 1 0 := ScaledIPoly.one_toRealPoly
private theorem lm_5_o_1_eq : ld_5_o_0.toRealPoly = lowerMinor schedN10P3 5 1 1 := ld_5_o_0_eq
private def lm_5_o_2 : ScaledIPoly := ⟨[771380975091831867920649, -1222911849171264887694620, 2915421517004184550548900, -3486869155778000000000000, 2700000000000000000000000], 1, 40000000000000000000000⟩
private theorem lm_5_o_2_eq : lm_5_o_2.toRealPoly = lowerMinor schedN10P3 5 1 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 180000000000000000000000 lm_5_o_2 ld_5_o_1 ld_5_o_0 le2_5_o_0 ScaledIPoly.one rfl
  rw [ld_5_o_1_eq, lm_5_o_1_eq, le2_5_o_0_eq, lm_5_o_0_eq] at h; exact h
private def lm_5_o_3 : ScaledIPoly := ⟨[-197245270083300219089959788883700829, 2596866511464801677607500073023284530, -1976824321606023073555183698560340700, 5551229919322021078280551793879311000, -3737111089146720958530640000000000000, 466266895502400000000000000000000000, 5760000000000000000000000000000000000], 1, 8000000000000000000000000000000000⟩
private theorem lm_5_o_3_eq : lm_5_o_3.toRealPoly = lowerMinor schedN10P3 5 1 3 := by
  have h := ScaledIPoly.recurrence_eq 1 1 100000000000000000000000 lm_5_o_3 ld_5_o_2 lm_5_o_2 le2_5_o_1 ld_5_o_0 rfl
  rw [ld_5_o_2_eq, lm_5_o_2_eq, le2_5_o_1_eq, lm_5_o_1_eq] at h; exact h
theorem lower_5_o_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 5 1 1).eval r := by
  intro r hr
  rw [← lm_5_o_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ld_5_o_0
    [(7, 10, 10, 100, [494620628452, 970879181381, 638258552929])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_5_o_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 5 1 2).eval r := by
  intro r hr
  rw [← lm_5_o_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_5_o_2
    [(7, 10, 10, 10000, [796173103572142876303376, 3615906598980851550135656, 6388470841598032002136113, 5223888833336074859078762, 1677021487146751530774929])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_5_o_3_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 5 1 3).eval r := by
  intro r hr
  rw [← lm_5_o_3_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_5_o_3
    [(7, 10, 10, 1000000, [2414732577305523544900272851238635072, 17257562454741462390781221893044228848, 51960206476385147201949867108814377276, 84555764823993605782641365044022663461, 78586561168167109470768920457044489127, 39607156548575890548908741859489163167, 8463182645453178504712268379458554001])]
    rfl rfl rfl r (by simpa using hr)

private def ug2_5_o_0 : ScaledIPoly := ⟨[3, 0, -4, 0, 3], 3, 1⟩
private theorem ug2_5_o_0_eq : ug2_5_o_0.toRealPoly = Polynomial.C ((6 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((30 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 1 5 ug2_5_o_0 (ScaledIPoly.ofNat 6) c2Sq_s (ScaledIPoly.ofNat 30) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_5_o_0 : ScaledIPoly := ⟨[1061447, -1760000, 1061447], 6579178290120327927, 2000000000000000000000000⟩
private theorem udw_5_o_0_eq : udw_5_o_0.toRealPoly = (detDPoly schedN10P3) ^ 1 * (schedN10P3.t1 * schedN10P3.t2) ^ 4 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_5_o_0 detDPow1_s w2Pow4_s rfl
  simpa [detDPow1_s_eq, w2Pow4_s_eq] using h
private def ud_5_o_0 : ScaledIPoly := ⟨[1198862469015955255798767, 38377857274894413762924540, -1074513234496817524952533, -64076399706730689585715460, 19426952940819944502448700, 63360000000000000000000000, -34200000000000000000000000], 87, 800000000000000000000000000⟩
private theorem ud_5_o_0_eq : ud_5_o_0.toRealPoly = upperDiag schedN10P3 5 1 := by
  have h := ScaledIPoly.recurrence_eq 1 75622738966900321 120000000000000000000000 ud_5_o_0 mu2_s udw_5_o_0 quadPow1_s ug2_5_o_0 rfl
  rw [mu2_s_eq, udw_5_o_0_eq, quadPow1_s_eq, ug2_5_o_0_eq] at h; exact h
private def ug2_5_o_1 : ScaledIPoly := ⟨[2, 0, 1, 0, 2], 4, 1⟩
private theorem ug2_5_o_1_eq : ug2_5_o_1.toRealPoly = Polynomial.C ((20 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((12 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 4 5 3 ug2_5_o_1 (ScaledIPoly.ofNat 20) c2Sq_s (ScaledIPoly.ofNat 12) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_5_o_1 : ScaledIPoly := ⟨[1195900208942361623, -5948816194511520000, 13451515308427084869, -17349408389023040000, 13451515308427084869, -5948816194511520000, 1195900208942361623], 181085617894167, 800000000000000000000000000000000⟩
private theorem udw_5_o_1_eq : udw_5_o_1.toRealPoly = (detDPoly schedN10P3) ^ 3 * (schedN10P3.t1 * schedN10P3.t2) ^ 2 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_5_o_1 detDPow3_s w2Pow2_s rfl
  simpa [detDPow3_s_eq, w2Pow2_s_eq] using h
private def ud_5_o_1 : ScaledIPoly := ⟨[-129329370268994796434121779473, 941556510190508071250770015740, -2808154302918358954795666153719, 4842747063925756341391486527220, -5749104239941482136219730184319, 5801969455034505661222663007220, -5918633028326256049430549025373, 5531262729476894767081946495740, -3752384435888660951572363215300, 1524864000000000000000000000000, -274360000000000000000000000000], 658503, 320000000000000000000000000000000000⟩
private theorem ud_5_o_1_eq : ud_5_o_1.toRealPoly = upperDiag schedN10P3 5 3 := by
  have h := ScaledIPoly.recurrence_eq 1 274995889 160000000000000000000000 ud_5_o_1 mu2_s udw_5_o_1 quadPow3_s ug2_5_o_1 rfl
  rw [mu2_s_eq, udw_5_o_1_eq, quadPow3_s_eq, ug2_5_o_1_eq] at h; exact h
private def ug2_5_o_2 : ScaledIPoly := ⟨[11, 0, 20, 0, 11], 1, 1⟩
private theorem ug2_5_o_2_eq : ug2_5_o_2.toRealPoly = Polynomial.C ((42 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((2 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 21 1 ug2_5_o_2 (ScaledIPoly.ofNat 42) c2Sq_s (ScaledIPoly.ofNat 2) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_5_o_2 : ScaledIPoly := ⟨[1347384570071218051209227212007, -11170585263914937675306632800000, 43781127722554683890094136060035, -106105851202722698541226531200000, 175530047580181561414236272120070, -206757953215215521731839796800000, 175530047580181561414236272120070, -106105851202722698541226531200000, 43781127722554683890094136060035, -11170585263914937675306632800000, 1347384570071218051209227212007], 4984209207, 320000000000000000000000000000000000000000⟩
private theorem udw_5_o_2_eq : udw_5_o_2.toRealPoly = (detDPoly schedN10P3) ^ 5 * (schedN10P3.t1 * schedN10P3.t2) ^ 0 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_5_o_2 detDPow5_s w2Pow0_s rfl
  simpa [detDPow5_s_eq, w2Pow0_s_eq] using h
private def ud_5_o_2 : ScaledIPoly := ⟨[-2810439529598592839416730799504913, 27177355418043424066697650364242940, -125318269353190536422976349052323865, 370460327696680763409627973606014700, -794748574609027996414627533493045630, 1322963442500933940856115230781629400, -1774816305548512294402270891439042130, 1957918915302553993564114354351229400, -1790643696360478761650360001889517565, 1353882925427254209864906658960414700, -831690317302187398274036102969501413, 399430835953038417813977212149042940, -139934100867992878194879077278799300, 31537682000000000000000000000000000, -3404636125000000000000000000000000], 4984209207, 128000000000000000000000000000000000000000000⟩
private theorem ud_5_o_2_eq : ud_5_o_2.toRealPoly = upperDiag schedN10P3 5 5 := by
  have h := ScaledIPoly.recurrence_eq 1 1 40000000000000000000000 ud_5_o_2 mu2_s udw_5_o_2 quadPow5_s ug2_5_o_2 rfl
  rw [mu2_s_eq, udw_5_o_2_eq, quadPow5_s_eq, ug2_5_o_2_eq] at h; exact h
private def uc2e_5_o_0 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 9, 2⟩
private theorem uc2e_5_o_0_eq : uc2e_5_o_0.toRealPoly = Polynomial.C ((72 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_5_o_0 (ScaledIPoly.ofNat 72) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_5_o_0 : ScaledIPoly := ⟨[81450625, -603592000, 2003152900, -3882450880, 4640015876, -2675266880, -2003152900, 7161309760, -9442933002, 7161309760, -2003152900, -2675266880, 4640015876, -3882450880, 2003152900, -603592000, 81450625], 515607849, 320000000000000000⟩
private theorem ue2_5_o_0_eq : ue2_5_o_0.toRealPoly = upperOffSq schedN10P3 5 1 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_5_o_0 quadPow4_s uc2e_5_o_0 rfl
  rw [quadPow4_s_eq, uc2e_5_o_0_eq] at h; exact h
private def uc2e_5_o_1 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 5, 2⟩
private theorem uc2e_5_o_1_eq : uc2e_5_o_1.toRealPoly = Polynomial.C ((40 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_5_o_1 (ScaledIPoly.ofNat 40) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_5_o_1 : ScaledIPoly := ⟨[6634204312890625, -98325891290000000, 690639413815125000, -3050630231849200000, 9468586918746356250, -21788094505427888000, 37947249441268700200, -49263704681595845760, 43024944235128865551, -11493798460568469760, -38637888855083825200, 85694553770731403520, -105000330716376224852, 85694553770731403520, -38637888855083825200, -11493798460568469760, 43024944235128865551, -49263704681595845760, 37947249441268700200, -21788094505427888000, 9468586918746356250, -3050630231849200000, 690639413815125000, -98325891290000000, 6634204312890625], 3282116715437121, 10240000000000000000000000000000000⟩
private theorem ue2_5_o_1_eq : ue2_5_o_1.toRealPoly = upperOffSq schedN10P3 5 3 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_5_o_1 quadPow8_s uc2e_5_o_1 rfl
  rw [quadPow8_s_eq, uc2e_5_o_1_eq] at h; exact h
private theorem um_5_o_0_eq : ScaledIPoly.one.toRealPoly = upperMinor schedN10P3 5 1 0 := ScaledIPoly.one_toRealPoly
private theorem um_5_o_1_eq : ud_5_o_0.toRealPoly = upperMinor schedN10P3 5 1 1 := ud_5_o_0_eq
private def um_5_o_2 : ScaledIPoly := ⟨[-741492628156965778986098896058107969092839632039309791, 511275048889583687916847423077670595514466269442625160, 18484595803327678013378913841362058932001307020098350236, -66736265513454048769696149925083827547050306092765543360, 85727128106302187422971683739222706366568152695932588854, -9590530162132932146724243779591382698504373988315305040, -64607874965797548556851491512398093318068049622890542764, -25973122300617848600438776048676005382983762169926403360, 201546625567665987026153683023518137086782392251705987809, -237611128400850593824483267179532657581745526093182190840, 171474523490712079397309649232119109093181651263086349400, -218442992255503550825062970374127542988301365549362924000, 349159554237952159569457571278295722375497203344694890000, -351763154677326263077308675393316000000000000000000000000, 205194251058548844570082996631260000000000000000000000000, -65187936000000000000000000000000000000000000000000000000, 8796667500000000000000000000000000000000000000000000000], 57289761, 256000000000000000000000000000000000000000000000000000000000000⟩
private theorem um_5_o_2_eq : um_5_o_2.toRealPoly = upperMinor schedN10P3 5 1 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 7200000000000000000000000000000000000000000000 um_5_o_2 ud_5_o_1 ud_5_o_0 ue2_5_o_0 ScaledIPoly.one rfl
  rw [ud_5_o_1_eq, um_5_o_1_eq, ue2_5_o_0_eq, um_5_o_0_eq] at h; exact h
private def um_5_o_3 : ScaledIPoly := ⟨[2052106198828253805092715865271439587430267996141419684710968080432367154743817033503183, -22135625604987637263458141982373139811466528746267447287565980230109694619294930882036620, 66678573443876483140240691396771565530925298136704227634055607982797293278226491917123147, 261040837043895432428821251916871698225245266498606814471376030068732015159199314227490420, -3192244469627657084445014425085398131407408657727281666295916967990478359736254680978484912, 15001379895256165521446496867351825919370998825950188481862754383649469249704354633531101680, -45849868137502964005692855481068376497660542972576678044701641647685514339573138226119480628, 103203969730750024417991239755690462932028759309367935136477309681645330430857901667944563920, -181561055073521269381151511055047132632653551361160535070279102971187847295727733533508660942, 261058723199456379016467693326492150406554911125923625495202969114908157704063210282807785880, -324387923078938156831724219028275354184575976769401900286694313946655908824343661484102291942, 381286842946332082282354062989645796703302271561999179291561902147651779213351236438545345880, -475438808372471675641349958813124863773466444237033419719222869770640593191080907112274125628, 661910383594279987030558965610309564133386536229418136090188153526459667659106297525113843920, -971482222238214083345570055807011824484684698936055054114475560984980623379005928674681647412, 1388160734307108872528781866061629311204427812563270379812646381336450977032371684835615801680, -1849682767468600706071753387895118757906743751459375643704008009762144199381288221871776469353, 2263112214334679863343157329028211812414816560080501161401010924590976324747400418455077110420, -2527847492430469022224814457232337129079129378409818147633930964033917698526507351061013146317, 2565038313031782517698057360519851583952380613120534648876969900199877079263203320729381063380, -2348310346154747924092806022144330091298563066775534745052592908684961271384890904608029755500, 1921100516948199157071640466177447072179881318427713265751304908788620272461753843485796260000, -1386397912283197288426986285713989280066241642945875551918549226448178839923692549081111550000, 868212805757854662929252339754166920716369122403758405115755096311889884172465486465729800000, -462290463312085299919227009714867583793707858317216112937318101632591830454275124045577000000, 204098108513110870484031706917346175198457855048536666651599821283200000000000000000000000000, -72360790346653613420480643903976358869838378838465817599314547368000000000000000000000000000, 19721631251503953099607661042760250145514000000000000000000000000000000000000000000000000000, -3866558256649300171695052764600128492694000000000000000000000000000000000000000000000000000, 484235349424992000000000000000000000000000000000000000000000000000000000000000000000000000, -29041892800110000000000000000000000000000000000000000000000000000000000000000000000000000], 285544154243029527, 32768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem um_5_o_3_eq : um_5_o_3.toRealPoly = upperMinor schedN10P3 5 1 3 := by
  have h := ScaledIPoly.recurrence_eq 1 1 4000000000000000000000000000000000000000000000 um_5_o_3 ud_5_o_2 um_5_o_2 ue2_5_o_1 ud_5_o_0 rfl
  rw [ud_5_o_2_eq, um_5_o_2_eq, ue2_5_o_1_eq, um_5_o_1_eq] at h; exact h
theorem upper_5_o_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 5 1 1).eval r := by
  intro r hr
  rw [← um_5_o_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ud_5_o_0
    [(7, 10, 10, 10000, [1684837677822084644975673392, 10436347865307799451684506872, 27049878260454141924427631091, 37711449830204691998936003914, 29917745145518013447499176483, 12808432542632029207332371580, 2301275974350280641050401400])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_5_o_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 5 1 2).eval r := by
  intro r hr
  rw [← um_5_o_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_5_o_2
    [(7, 10, 10, 100000000, [10520480138804789410788766643384244376729660860255557313200384, 171307868813766225935792046933324408982233910619962513532173568, 1310046990139272254769047306677148121029136520237281453831340128, 6251217090785575510149738115964980729694195485340872821594273040, 20848756476407747751441288778344165017523970089913344306567840289, 51567117747839636606514072068914360435459058508081322511121808500, 97901170348453110200095318013700906617660386358102210462446518182, 145598850421380766913386243123075385370170821603590388288326630644, 171489847766137698370584254623240946901624231404608301032057624929, 160547743878080021257764449609430076614606241792982803808943641360, 119098828368535181044027392147362836821051619844344543678638003200, 69281930712162392577844349454512899114366689795725914744913040000, 30983849188168283982805698183190114023647229723384176835417040000, 10297503939155862072186505132868283654012566613566320988368000000, 2398206216440574158781686848149981469241740507798731589248000000, 349566563371851282883617321617351585243131368989116469120000000, 24012390955876810771967206007178696379894969647857230400000000])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_5_o_3_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 5 1 3).eval r := by
  intro r hr
  rw [← um_5_o_3_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_5_o_3
    [(7, 10, 10, 1000000000000, [224726340430397163886896839780860402663262114319614306516683130218365795267132291323433717628845764608, 7003226997121266539729632752147065448511090083738901466635797853222369732989800892020161461349653080064, 105030333446936350421143385195116840667084208697377182625005082188936191626902087063397909086167747988736, 1010961198171865101049529841598235859965589841219269105293428927556556761993110851710192459126607626502400, 7025014447584253744070072235490429256853632656226081359699661180707481424591013448416940792499262693625040, 37574103489170858322316658547904244942939656465234736945024426488560161325391638802159724425661880482088744, 161019841508211550118965942133499208872545353015430368106225413758285139202241379464089122716828829109581347, 568119507930807278964514211042490478963242050899733881190672866087547744284271241920514396080510493283755318, 1682704852297236509494720047121605754284483319053921021801882889993536595335817053438828169321429661319359805, 4244290846547515536456997637939054682826079569950360784465319165705457767200757566110352173064040344773533880, 9215157256101272901962258764277382668305112864455248802912527636292693089812827117315956221930221724841178341, 17363230737252856027405113823748148190379975520215268210380036139222442488757515761449657168051310677058805198, 28565140475965450026991959849946425430452428768172803633535706803238965022519526963018863510287851053507220307, 41215051395559478117979127931382764843489592528412699670384652852139550516675763662919725139778377626810205180, 52314637623695252348009537361089175991998454274377047653195618044389841348423087071537676576096440293036532600, 58524983583920592528028265707903669128987822363206769642068437785939289472316740432550758241074917443657600000, 57745809193281488008090335208274528036025696046299206453207657222126203436811977632043902030195699057223520000, 50233323628985476053987366139683814085259401450293760282441265053715209910999071060751454772886991026211200000, 38467735537157031338858701663780370628319817641096425892969716449069208754705547449907620010814910141152000000, 25861202526663436917856904588881962765289483274976281941155477364900634554052056671627105808968943077120000000, 15200854149972805614335279689838146012320358893871327334714035013556212913861315096807056615045526019200000000, 7767330997461509872518441840587953680602027131483391213960237066496662625650276156633537954251985472000000000, 3423802192687238173342912074378394657092791361638048423724666130792899408846256045155528127434360960000000000, 1288552393883841503264373547650544881564900166841069703086174782580172992855435858511973726311628800000000000, 408363977135696325859913106976304057540496546834923724713943313032272705546831056176935702210304000000000000, 106942361344387750234213336552894481452915200579145621664508206042113067159989568560715164523520000000000000, 22535484262059934019789726987694533593318235822112219732024885597946076869645599869679284889600000000000000, 3673671350995169221004376611277088345962092564751505864481397617365275916413316694076636160000000000000000, 434904574466441647843037513372177921361252727554341217635260109270589512709134449010449920000000000000000, 33274672413536358521290880867543468837541289206818074756845538934216233240577334428620800000000000000000, 1235342069337761410589267188258656193320617889371699533772295988855128854832666144256000000000000000000])]
    rfl rfl rfl r (by simpa using hr)

private def lg_6_e_0 : ScaledIPoly := ⟨[29, -54, 29], 1, 2⟩
private theorem lg_6_e_0_eq : lg_6_e_0.toRealPoly = Polynomial.C ((2 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((56 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 1 28 lg_6_e_0 (ScaledIPoly.ofNat 2) cSq_s (ScaledIPoly.ofNat 56) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_6_e_0 : ScaledIPoly := ⟨[1], 1194052296529, 1000000000000⟩
private theorem lsh_6_e_0_eq : lsh_6_e_0.toRealPoly = schedN10P3.t1 ^ 0 * schedN10P3.t2 ^ 6 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_6_e_0 t1Pow0_s t2Pow6_s rfl
  simpa [t1Pow0_s_eq, t2Pow6_s_eq] using h
private def ld_6_e_0 : ScaledIPoly := ⟨[264924901772891, -551940522965290, 290000000000000], 1, 20000000000000⟩
private theorem ld_6_e_0_eq : ld_6_e_0.toRealPoly = lowerDiag schedN10P3 6 0 := by
  have h := ScaledIPoly.recurrence_eq 1 10000000000000 1194052296529 ld_6_e_0 lg_6_e_0 ScaledIPoly.one mu_s lsh_6_e_0 rfl
  rw [lg_6_e_0_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_6_e_0_eq] at h; exact h
private def lg_6_e_1 : ScaledIPoly := ⟨[7, -6, 7], 3, 2⟩
private theorem lg_6_e_1_eq : lg_6_e_1.toRealPoly = Polynomial.C ((12 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((30 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 2 5 lg_6_e_1 (ScaledIPoly.ofNat 12) cSq_s (ScaledIPoly.ofNat 30) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_6_e_1 : ScaledIPoly := ⟨[1], 2917431386401, 1000000000000⟩
private theorem lsh_6_e_1_eq : lsh_6_e_1.toRealPoly = schedN10P3.t1 ^ 2 * schedN10P3.t2 ^ 4 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_6_e_1 t1Pow2_s t2Pow4_s rfl
  simpa [t1Pow2_s_eq, t2Pow4_s_eq] using h
private def ld_6_e_1 : ScaledIPoly := ⟨[148733940885579, -209174313864010, 210000000000000], 1, 20000000000000⟩
private theorem ld_6_e_1_eq : ld_6_e_1.toRealPoly = lowerDiag schedN10P3 6 2 := by
  have h := ScaledIPoly.recurrence_eq 1 30000000000000 2917431386401 ld_6_e_1 lg_6_e_1 ScaledIPoly.one mu_s lsh_6_e_1 rfl
  rw [lg_6_e_1_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_6_e_1_eq] at h; exact h
private def lg_6_e_2 : ScaledIPoly := ⟨[7, 6, 7], 3, 2⟩
private theorem lg_6_e_2_eq : lg_6_e_2.toRealPoly = Polynomial.C ((30 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((12 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 5 2 lg_6_e_2 (ScaledIPoly.ofNat 30) cSq_s (ScaledIPoly.ofNat 12) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_6_e_2 : ScaledIPoly := ⟨[1], 7128168438769, 1000000000000⟩
private theorem lsh_6_e_2_eq : lsh_6_e_2.toRealPoly = schedN10P3.t1 ^ 4 * schedN10P3.t2 ^ 2 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_6_e_2 t1Pow4_s t2Pow2_s rfl
  simpa [t1Pow4_s_eq, t2Pow2_s_eq] using h
private def ld_6_e_2 : ScaledIPoly := ⟨[60308462785851, 108718315612310, 210000000000000], 1, 20000000000000⟩
private theorem ld_6_e_2_eq : ld_6_e_2.toRealPoly = lowerDiag schedN10P3 6 4 := by
  have h := ScaledIPoly.recurrence_eq 1 30000000000000 7128168438769 ld_6_e_2 lg_6_e_2 ScaledIPoly.one mu_s lsh_6_e_2 rfl
  rw [lg_6_e_2_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_6_e_2_eq] at h; exact h
private def lg_6_e_3 : ScaledIPoly := ⟨[29, 54, 29], 1, 2⟩
private theorem lg_6_e_3_eq : lg_6_e_3.toRealPoly = Polynomial.C ((56 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((2 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 28 1 lg_6_e_3 (ScaledIPoly.ofNat 56) cSq_s (ScaledIPoly.ofNat 2) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_6_e_3 : ScaledIPoly := ⟨[1], 17416274304961, 1000000000000⟩
private theorem lsh_6_e_3_eq : lsh_6_e_3.toRealPoly = schedN10P3.t1 ^ 6 * schedN10P3.t2 ^ 0 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_6_e_3 t1Pow6_s t2Pow0_s rfl
  simpa [t1Pow6_s_eq, t2Pow0_s_eq] using h
private def ld_6_e_3 : ScaledIPoly := ⟨[-75741760404181, 365837256950390, 290000000000000], 1, 20000000000000⟩
private theorem ld_6_e_3_eq : ld_6_e_3.toRealPoly = lowerDiag schedN10P3 6 6 := by
  have h := ScaledIPoly.recurrence_eq 1 10000000000000 17416274304961 ld_6_e_3 lg_6_e_3 ScaledIPoly.one mu_s lsh_6_e_3 rfl
  rw [lg_6_e_3_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_6_e_3_eq] at h; exact h
private def le2_6_e_0 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 15, 4⟩
private theorem le2_6_e_0_eq : le2_6_e_0.toRealPoly = lowerOffSq 6 0 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_6_e_0 (ScaledIPoly.ofNat 60) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private def le2_6_e_1 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 9, 1⟩
private theorem le2_6_e_1_eq : le2_6_e_1.toRealPoly = lowerOffSq 6 2 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_6_e_1 (ScaledIPoly.ofNat 144) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private def le2_6_e_2 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 15, 4⟩
private theorem le2_6_e_2_eq : le2_6_e_2.toRealPoly = lowerOffSq 6 4 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_6_e_2 (ScaledIPoly.ofNat 60) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private theorem lm_6_e_0_eq : ScaledIPoly.one.toRealPoly = lowerMinor schedN10P3 6 0 0 := ScaledIPoly.one_toRealPoly
private theorem lm_6_e_1_eq : ld_6_e_0.toRealPoly = lowerMinor schedN10P3 6 0 1 := ld_6_e_0_eq
private def lm_6_e_2 : ScaledIPoly := ⟨[37903324679406993207675038889, -137507773668909722659357105820, 217218852414132409843010212900, -176568060843273800000000000000, 59400000000000000000000000000], 1, 400000000000000000000000000⟩
private theorem lm_6_e_2_eq : lm_6_e_2.toRealPoly = lowerMinor schedN10P3 6 0 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 1500000000000000000000000000 lm_6_e_2 ld_6_e_1 ld_6_e_0 le2_6_e_0 ScaledIPoly.one rfl
  rw [ld_6_e_1_eq, lm_6_e_1_eq, le2_6_e_0_eq, lm_6_e_0_eq] at h; exact h
private def lm_6_e_3 : ScaledIPoly := ⟨[1332161599505636835035993210430415703959539, -2185110953149991800716180115790834708629230, 6973679015760631034242998154942935853033700, -19883484808654149556389250480747153039201000, 31136369884252351912440164231000000000000000, -28634438947041240000000000000000000000000000, 11430000000000000000000000000000000000000000], 1, 8000000000000000000000000000000000000000⟩
private theorem lm_6_e_3_eq : lm_6_e_3.toRealPoly = lowerMinor schedN10P3 6 0 3 := by
  have h := ScaledIPoly.recurrence_eq 1 1 3600000000000000000000000000 lm_6_e_3 ld_6_e_2 lm_6_e_2 le2_6_e_1 ld_6_e_0 rfl
  rw [ld_6_e_2_eq, lm_6_e_2_eq, le2_6_e_1_eq, lm_6_e_1_eq] at h; exact h
private def lm_6_e_4 : ScaledIPoly := ⟨[-157755251708516961067756149061232814734510302290710432559, 859120156151189035932219846170619455417949294684361080840, -1153385163106394600055111607487011004191526646654027799400, 3275888338200304012149666958155846574768905985189197524000, -7104374523847913048546474097237012243740679049382238390000, 7470013847346398900360683124275723438131800000000000000000, -2459353932306786381472831775960000000000000000000000000000, -3857615356434091200000000000000000000000000000000000000000, 3225600000000000000000000000000000000000000000000000000000], 1, 160000000000000000000000000000000000000000000000000000⟩
private theorem lm_6_e_4_eq : lm_6_e_4.toRealPoly = lowerMinor schedN10P3 6 0 4 := by
  have h := ScaledIPoly.recurrence_eq 1 1 1500000000000000000000000000 lm_6_e_4 ld_6_e_3 lm_6_e_3 le2_6_e_2 lm_6_e_2 rfl
  rw [ld_6_e_3_eq, lm_6_e_3_eq, le2_6_e_2_eq, lm_6_e_2_eq] at h; exact h
theorem lower_6_e_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 6 0 1).eval r := by
  intro r hr
  rw [← lm_6_e_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ld_6_e_0
    [(14, 17, 20, 1800, [4592563488264, 4320442877685, 1177879389421]), (17, 20, 20, 1800, [1177879389421, 391074679999, 663195290578])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_6_e_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 6 0 2).eval r := by
  intro r hr
  rw [← lm_6_e_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_6_e_2
    [(7, 10, 10, 90000, [198246213872461641022229904, 410997197865285401450826024, 254133556793660656649200777, 37516192951490273034843098, 49593620150653376814238441])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_6_e_3_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 6 0 3).eval r := by
  intro r hr
  rw [← lm_6_e_3_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_6_e_3
    [(7, 10, 10, 9000000, [45292409559416330094345193585077387051072, 212388228205314980672728642155896339572848, 379638075524703735832461856848460036805276, 316716411314242817884794505634583033396461, 130250619669058104692917041403691469320127, 43947945308424641463725944028456610114167, 18797310074804269401524999981707089907001])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_6_e_4_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 6 0 4).eval r := by
  intro r hr
  rw [← lm_6_e_4_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_6_e_4
    [(7, 10, 10, 8100000000, [1614103824088523932675101463919962292279203534457876736, 11981900913878889161644806651908366869808139504716389632, 37138673864143781428201132944609893014858892587149185632, 61954324159698377108432626894354094570531432069131672080, 59957418074441443323746330973459759592486468886504617681, 34665285850272383276424406695178312589303875862252922660, 13345536921364037328389352233502050777576976786033631878, 4663190682141096433181636619198217643261048451212006356, 1211581657952959966671559245147325995702954093167678801])]
    rfl rfl rfl r (by simpa using hr)

private def ug2_6_e_0 : ScaledIPoly := ⟨[29, 0, -54, 0, 29], 1, 2⟩
private theorem ug2_6_e_0_eq : ug2_6_e_0.toRealPoly = Polynomial.C ((2 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((56 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 1 28 ug2_6_e_0 (ScaledIPoly.ofNat 2) c2Sq_s (ScaledIPoly.ofNat 56) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_6_e_0 : ScaledIPoly := ⟨[1], 20795942330817695347780369, 1000000000000000000000000⟩
private theorem udw_6_e_0_eq : udw_6_e_0.toRealPoly = (detDPoly schedN10P3) ^ 0 * (schedN10P3.t1 * schedN10P3.t2) ^ 6 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_6_e_0 detDPow0_s w2Pow6_s rfl
  simpa [detDPow0_s_eq, w2Pow6_s_eq] using h
private def ud_6_e_0 : ScaledIPoly := ⟨[3371010567890603648371142729, 8734295778943432046067754980, 12879594233081769534778036900, 0, -5800000000000000000000000000], 1, 400000000000000000000000000⟩
private theorem ud_6_e_0_eq : ud_6_e_0.toRealPoly = upperDiag schedN10P3 6 0 := by
  have h := ScaledIPoly.recurrence_eq 1 20795942330817695347780369 200000000000000000000000000 ud_6_e_0 mu2_s udw_6_e_0 quadPow0_s ug2_6_e_0 rfl
  rw [mu2_s_eq, udw_6_e_0_eq, quadPow0_s_eq, ug2_6_e_0_eq] at h; exact h
private def ug2_6_e_1 : ScaledIPoly := ⟨[7, 0, -6, 0, 7], 3, 2⟩
private theorem ug2_6_e_1_eq : ug2_6_e_1.toRealPoly = Polynomial.C ((12 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((30 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 2 5 ug2_6_e_1 (ScaledIPoly.ofNat 12) c2Sq_s (ScaledIPoly.ofNat 30) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_6_e_1 : ScaledIPoly := ⟨[1126669733809, -3736293440000, 5350939467618, -3736293440000, 1126669733809], 572388511240468529649, 400000000000000000000000000000000⟩
private theorem udw_6_e_1_eq : udw_6_e_1.toRealPoly = (detDPoly schedN10P3) ^ 2 * (schedN10P3.t1 * schedN10P3.t2) ^ 4 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_6_e_1 detDPow2_s w2Pow4_s rfl
  simpa [detDPow2_s_eq, w2Pow4_s_eq] using h
private def ud_6_e_1 : ScaledIPoly := ⟨[-330983628850421341598166164151, 51628781605396769555209134289380, -105117647081881533035753647859402, 37159263164069079380642504418760, 60052413952803577831741583573649, 27593903144646727407001370129380, -164899014881825492367709334731100, 140448000000000000000000000000000, -37905000000000000000000000000000], 7569, 160000000000000000000000000000000000⟩
private theorem ud_6_e_1_eq : ud_6_e_1.toRealPoly = upperDiag schedN10P3 6 2 := by
  have h := ScaledIPoly.recurrence_eq 1 75622738966900321 600000000000000000000000000 ud_6_e_1 mu2_s udw_6_e_1 quadPow2_s ug2_6_e_1 rfl
  rw [mu2_s_eq, udw_6_e_1_eq, quadPow2_s_eq, ug2_6_e_1_eq] at h; exact h
private def ug2_6_e_2 : ScaledIPoly := ⟨[7, 0, 6, 0, 7], 3, 2⟩
private theorem ug2_6_e_2_eq : ug2_6_e_2.toRealPoly = Polynomial.C ((30 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((12 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 5 2 ug2_6_e_2 (ScaledIPoly.ofNat 30) c2Sq_s (ScaledIPoly.ofNat 12) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_6_e_2 : ScaledIPoly := ⟨[1269384689081242917648481, -8419137470954225825920000, 26017371761005522070593924, -48404497532350677477760000, 59091099903848558305890886, -48404497532350677477760000, 26017371761005522070593924, -8419137470954225825920000, 1269384689081242917648481], 15754448756792529, 160000000000000000000000000000000000000000⟩
private theorem udw_6_e_2_eq : udw_6_e_2.toRealPoly = (detDPoly schedN10P3) ^ 4 * (schedN10P3.t1 * schedN10P3.t2) ^ 2 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_6_e_2 detDPow4_s w2Pow2_s rfl
  simpa [detDPow4_s_eq, w2Pow2_s_eq] using h
private def ud_6_e_2 : ScaledIPoly := ⟨[-188150298163913719690609260456277431, 1660682506537615062428970412769655780, -6488743122042591282582959940025248824, 15382495909684258272446257711300703120, -25434697843756280907384035684728620986, 32441851808715261781635506305284174680, -34927431355312515857695818808997144324, 33471045363924723097420409127744863120, -27828681480921865796027764021628033831, 18394313816500064794602190120991735780, -8671556872894311501063630217790539100, 2535086400000000000000000000000000000, -342092625000000000000000000000000000], 57289761, 64000000000000000000000000000000000000000000⟩
private theorem ud_6_e_2_eq : ud_6_e_2.toRealPoly = upperDiag schedN10P3 6 4 := by
  have h := ScaledIPoly.recurrence_eq 1 274995889 600000000000000000000000000 ud_6_e_2 mu2_s udw_6_e_2 quadPow4_s ug2_6_e_2 rfl
  rw [mu2_s_eq, udw_6_e_2_eq, quadPow4_s_eq, ug2_6_e_2_eq] at h; exact h
private def ug2_6_e_3 : ScaledIPoly := ⟨[29, 0, 54, 0, 29], 1, 2⟩
private theorem ug2_6_e_3_eq : ug2_6_e_3.toRealPoly = Polynomial.C ((56 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((2 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 28 1 ug2_6_e_3 (ScaledIPoly.ofNat 56) c2Sq_s (ScaledIPoly.ofNat 2) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_6_e_3 : ScaledIPoly := ⟨[1430177309748384186801880596503194129, -14228381059952062620769439358793920000, 67561754051961176046430304763019164774, -201537506449899362695696156793969600000, 419533487208355428802104293683547911935, -641021230349126818183241273587939200000, 736525682486461273884951739034063882580, -641021230349126818183241273587939200000, 419533487208355428802104293683547911935, -201537506449899362695696156793969600000, 67561754051961176046430304763019164774, -14228381059952062620769439358793920000, 1430177309748384186801880596503194129], 433626201009, 64000000000000000000000000000000000000000000000000⟩
private theorem udw_6_e_3_eq : udw_6_e_3.toRealPoly = (detDPoly schedN10P3) ^ 6 * (schedN10P3.t1 * schedN10P3.t2) ^ 0 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_6_e_3 detDPow6_s w2Pow0_s rfl
  simpa [detDPow6_s_eq, w2Pow0_s_eq] using h
private def ud_6_e_3 : ScaledIPoly := ⟨[-3632824772025962573620370656942091389111, 41718493282655461742697467093303222814180, -229060625709790149245567212070551675321766, 805495008879422868728621778918448063605080, -2048848503868176870625821361862720686359265, 4030474902751610417008504786015411975812700, -6385846519833389098973487188624557500588720, 8351534504665148126394546201383231723483600, -9139113606051153192146738167489083446578665, 8412210104887902979329757670842155609412700, -6496276448235328110815506192084620989141166, 4159062421362450898054171789563842970485080, -2154562230869684711269700504711333621311711, 866597786992099115096379845914651949534180, -252879439201525161581319811940349680587100, 47392534860000000000000000000000000000000, -4263532965625000000000000000000000000000], 433626201009, 25600000000000000000000000000000000000000000000000000⟩
private theorem ud_6_e_3_eq : ud_6_e_3.toRealPoly = upperDiag schedN10P3 6 6 := by
  have h := ScaledIPoly.recurrence_eq 1 1 200000000000000000000000000 ud_6_e_3 mu2_s udw_6_e_3 quadPow6_s ug2_6_e_3 rfl
  rw [mu2_s_eq, udw_6_e_3_eq, quadPow6_s_eq, ug2_6_e_3_eq] at h; exact h
private def uc2e_6_e_0 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 15, 4⟩
private theorem uc2e_6_e_0_eq : uc2e_6_e_0.toRealPoly = Polynomial.C ((60 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_6_e_0 (ScaledIPoly.ofNat 60) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_6_e_0 : ScaledIPoly := ⟨[9025, -33440, 49026, -33440, -9025, 66880, -98052, 66880, -9025, -33440, 49026, -33440, 9025], 22707, 320000000⟩
private theorem ue2_6_e_0_eq : ue2_6_e_0.toRealPoly = upperOffSq schedN10P3 6 0 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_6_e_0 quadPow2_s uc2e_6_e_0 rfl
  rw [quadPow2_s_eq, uc2e_6_e_0_eq] at h; exact h
private def uc2e_6_e_1 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 9, 1⟩
private theorem uc2e_6_e_1_eq : uc2e_6_e_1.toRealPoly = Polynomial.C ((144 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_6_e_1 (ScaledIPoly.ofNat 144) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_6_e_1 : ScaledIPoly := ⟨[735091890625, -8171126700000, 42255769743750, -134339962460000, 290831083154125, -442080302104320, 446771500231176, -189742630584320, -291566175044750, 774334021848640, -978054539949852, 774334021848640, -291566175044750, -189742630584320, 446771500231176, -442080302104320, 290831083154125, -134339962460000, 42255769743750, -8171126700000, 735091890625], 3902635809081, 64000000000000000000000000⟩
private theorem ue2_6_e_1_eq : ue2_6_e_1.toRealPoly = upperOffSq schedN10P3 6 2 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_6_e_1 quadPow6_s uc2e_6_e_1 rfl
  rw [quadPow6_s_eq, uc2e_6_e_1_eq] at h; exact h
private def uc2e_6_e_2 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 15, 4⟩
private theorem uc2e_6_e_2_eq : uc2e_6_e_2.toRealPoly = Polynomial.C ((60 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_6_e_2 (ScaledIPoly.ofNat 60) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_6_e_2 : ScaledIPoly := ⟨[59873693923837890625, -1109238961115312500000, 9846287015062878906250, -55669292779023412500000, 224674251295084869296875, -686809670387873751400000, 1643520844410136206662500, -3125905561695852662760000, 4710128134585436829693625, -5423281626276769661727200, 4134838800435720970367126, -381409682207087539007200, -4934862259574445536881125, 9674185072307722339894400, -11576411863721840111871752, 9674185072307722339894400, -4934862259574445536881125, -381409682207087539007200, 4134838800435720970367126, -5423281626276769661727200, 4710128134585436829693625, -3125905561695852662760000, 1643520844410136206662500, -686809670387873751400000, 224674251295084869296875, -55669292779023412500000, 9846287015062878906250, -1109238961115312500000, 59873693923837890625], 74527024257430706547, 8192000000000000000000000000000000000000000⟩
private theorem ue2_6_e_2_eq : ue2_6_e_2.toRealPoly = upperOffSq schedN10P3 6 4 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_6_e_2 quadPow10_s uc2e_6_e_2 rfl
  rw [quadPow10_s_eq, uc2e_6_e_2_eq] at h; exact h
private theorem um_6_e_0_eq : ScaledIPoly.one.toRealPoly = upperMinor schedN10P3 6 0 0 := ScaledIPoly.one_toRealPoly
private theorem um_6_e_1_eq : ud_6_e_0.toRealPoly = upperMinor schedN10P3 6 0 1 := ud_6_e_0_eq
private def um_6_e_2 : ScaledIPoly := ⟨[-6530749310653551632335040267605127029040632034406464108079, 191214259486740900977373946014172921670445643224693241196040, 62909815225805427793649682050259449444027184500659854352442, -107842594552731978206695541234867536884273594949166762003920, -819540618638774928876060282165010726007217973324028110160879, 756556183055500511116218641828376709460609364514900425044040, 1127101267463559196489206857612108553906713291475192593788600, -867078527936750845369483076536296852268055524830983571756000, -1367785184053931442453263415393748887117458293202647377590000, 1337859131108066556953699527263896000000000000000000000000000, 438797666909623381516952652745880000000000000000000000000000, -794534400000000000000000000000000000000000000000000000000000, 214434000000000000000000000000000000000000000000000000000000], 7569, 64000000000000000000000000000000000000000000000000000000000000⟩
private theorem um_6_e_2_eq : um_6_e_2.toRealPoly = upperMinor schedN10P3 6 0 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 600000000000000000000000000000000000000000000000000000 um_6_e_2 ud_6_e_1 ud_6_e_0 ue2_6_e_0 ScaledIPoly.one rfl
  rw [ud_6_e_1_eq, um_6_e_1_eq, ue2_6_e_0_eq, um_6_e_0_eq] at h; exact h
private def um_6_e_3 : ScaledIPoly := ⟨[-2339561215568044879578948872445103674231521132711939071752363170409688468026716735432007534951, -16403321048220920862360094982911866602546445205279456681226598610426259887802242315086045619860, 232103686274552513227622488302465989487259002498649658589314029521656664198115176532247098423794, -944235502738480948584193422484629643498246975515551813343161703080276739922123038271828564019160, 2174674285288064434447781501045967161643019262091946991716830014180054486870781499349638905326735, -3999834437507503335862246996154186475163759437562846421563334648188238251964239480127268452217900, 7885049827350167987613909357960240376132674554381003265350828550996587525464180620815901124903480, -15215212039942516243833086690787531600797978557938018381240523618792700373739279857261884908097200, 22817143224050933126901425407236111289220798176436047588771449355118569762002581916753665785895735, -25223381239962930905932802149464624700645939951466140851873845792948206501942744092319814304497900, 24538841410222451667820003884170486142807919306788657553671243576021812989161820456162947903292794, -28998924238361742138204425722799141427911373579581776220842851133807815976589786299096595995419160, 37133272852628742245473137888054443711385660367480477132788584669617625570144055574177920710516049, -36535458512314535569471531364237966601513367820347948292313231817686703601999805732966715024019860, 24198759854170721063182597340364116140339204541161891237238053056995477386670232981818161681933500, -11992754568826055598352469841396581018057627780253560840253234660303651280558623202994973869420000, 6189338296018357583365535130123816612923623244419980468885804832641341592541446574310823183350000, 730369130097697055958771343975542443556386667433021648375619816710894084984779150103600489400000, -12586522069548285885402807090864017554422894285630540285809243369503402186403510387472641231000000, 20894897464119196052887862688829392159044839093370200984770358760752800000000000000000000000000000, -18783369013729933937533398610183134479746236659352481076751171230158000000000000000000000000000000, 10509228627534729302092781580402046963558560000000000000000000000000000000000000000000000000000000, -3684512701867969144601647637021995708754400000000000000000000000000000000000000000000000000000000, 747167825448000000000000000000000000000000000000000000000000000000000000000000000000000000000000, -67216802478750000000000000000000000000000000000000000000000000000000000000000000000000000000000], 433626201009, 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem um_6_e_3_eq : um_6_e_3.toRealPoly = upperMinor schedN10P3 6 0 3 := by
  have h := ScaledIPoly.recurrence_eq 1 1 1440000000000000000000000000000000000000000000000000000 um_6_e_3 ud_6_e_2 um_6_e_2 ue2_6_e_1 ud_6_e_0 rfl
  rw [ud_6_e_2_eq, um_6_e_2_eq, ue2_6_e_1_eq, um_6_e_1_eq] at h; exact h
private def um_6_e_4 : ScaledIPoly := ⟨[8733827990778398148730067856035265216324086539265241047915127368383934311014271963361646837728212494836895425121145849149406473318561, -49228297184786684300812571098305739733877692760857516214864694969109805275569412144322441456501646087786726954243253612571982479060720, -828028926821014548234226470032679151410752520829008585115219839619870732270303672730005716835659749726168334823772969009487610316478468, 13684064068733086886368307553521971876668247630073111834162158636482970123187428776640060831187802209429936202852294321231026047830687360, -102024252581788296300557673386744574624158556220095935070984386869977018259998531321210626933732843775808291168250757056079737537911089374, 506376741624742618158146630842002955361873369170682539134284046744748378755020308393756067699291815311386103904655172383173630709130024480, -1902480909799458913194637044433719679937391903182784488849605567533053061102463876375463784852550506319099491667947105262701197094040595780, 5816006415483503137966257703965147677655711537167976203025600599364455158471377025734424156475171322397523618629813556974200207335655137600, -15205561235971250212685777627179393270153323628054786862419298311824644856548389810172244678597894875575487655109474457272098077170971376305, 35203324812110582732147429337037635586405668169946826163223321631455734838527359055187973124179747637850514640632927124168880547056421263600, -73710845051227784585029905735907557986203065484730755869784579991376741389010267243284633574797645580068188978716781412088615751103906793688, 140901561786684763093571473551614220791704976240681126774488835807200417938814296693383801217426180680727778101199384188566527098887444429760, -246492795008479645528903965094336738362114793007788306725225754458887703164925480983072834287789825729650521285763414612637576716250593700036, 395054441647198697551239999844285345162822329975424132922718715515832697946255336687198123043619834683012900750934203782277088517652172566720, -581967065890067157423383958462502102329967529220557736116298816547249440943165857723557181510368116462547376803513996656405782558375002008488, 793079009620262154968199415044091278690856376813190874117947137751595501207463512455788810153164556787283856292926654186671055635856800773760, -1008106059943597782394735034116870945964433487051060060932908658681815067859720128866680945878934992776690230115038682962330535993993485462705, 1204305389715071853070901461843272411927239302192644824158435477395247983834471290664097383677891366940886540480789697863548325805629930095600, -1357423090830758420963886375832465702855194660986043105561479441108101888119083293567059789608968860206585117837411638344383884089935036610580, 1441235945554903319097648574945202616322504121039469757114067404903811379666316852367779906075643345673130961242865139130753545016683399961600, -1429949307256126092664271842325142838795884573231420598100204572963656004104145599250286152052360479310319540102807188852388935316329512738974, 1305536305378668220261703929778336088883679302369333721521500312395803267647037737146096316148496672326579796559537637677539576043578523112480, -1067222260889429590865029187687702568058665710155381180805851163012382467148339201271769365098022422078340560520830006987054609911892158056468, 737774754734588119597617075593951402297518888342605775270727503362713496763137206027081632301759545858900738980912730422291882137058783927360, -362645937102775105373304825797133609058038277925596034951403942552485297552341296597156607911072872545638909458407599570368526144637843295839, 1104515670080791397380266503363206298802348802458125652136704879422410095015063953100720580896148192800609923280565233131107940923807371280, 288668480359776467838751777885052013921501676148579358861142155675949743198862278572071148429243546123387286439089989799850125041245920898800, -466098017039623084323839664938367069728892557762684120829441547879405911819895803871102783132040967001099394399922365246041216343516547944000, 520211464772247372278700344257309060684961247355707309738767176985579243676045664976774765934384982742059768221217595885774960087868352700000, -471537372452506828597281130665919101232934687418978716087553992685326519207469757721765036771289642547140842141482208965630317086316458400000, 362209415032704699583990374004453290012547526301694478490490017352731035513733707110110342421957191110309914529653416752992378952839148000000, -238511054757952556929098026823877399935980660274432027970064754355845498826353523734902519198688313765142719561943684889373001951102320000000, 134484007661664952698288874321511777188162174833608866071810172537053765297128120404494594633251335710815501818449802479810843746720100000000, -64400980483115459382850293116111221528641052928290508476723928975312020894844983207573517834481255189246644320000000000000000000000000000000, 25837941045549845380883025927665921337675788063677835195199244563631625439898502291312158729119051359350136800000000000000000000000000000000, -8517868749371364919176840770519804270033824561531750766867098132628984156448145968000000000000000000000000000000000000000000000000000000000, 2245098614111687694860231887462595982837702571164108125164944708279003696476683240000000000000000000000000000000000000000000000000000000000, -454517813263515064857719891640942557542739155533423600000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 66305578100588397993229806079230337018215069706026000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, -6199891155184570905600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 278877679802336286000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000], 188031682201497672618081, 104857600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem um_6_e_4_eq : um_6_e_4.toRealPoly = upperMinor schedN10P3 6 0 4 := by
  have h := ScaledIPoly.recurrence_eq 1 1 600000000000000000000000000000000000000000000000000000 um_6_e_4 ud_6_e_3 um_6_e_3 ue2_6_e_2 um_6_e_2 rfl
  rw [ud_6_e_3_eq, um_6_e_3_eq, ue2_6_e_2_eq, um_6_e_2_eq] at h; exact h
theorem upper_6_e_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 6 0 1).eval r := by
  intro r hr
  rw [← um_6_e_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ud_6_e_0
    [(7, 10, 10, 10000, [14403438787361073152659809296, 63256193461021665429066339176, 102972431139875916629370185073, 73351557046131129582180589802, 19184900579915805229216934609])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_6_e_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 6 0 2).eval r := by
  intro r hr
  rw [← um_6_e_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_6_e_2
    [(7, 10, 10, 100000000, [875222158707691429432408401954738422223300561186056142354135296, 10806152399769229730813668662092016086501161339711435824157347072, 61333658245578207001452234271106426433957509369832945491867172192, 211757809190188342070744049289899676697720102145680362150591851920, 495619345735016584479454127990228655977356069414144635613677252441, 828862036630722163494431614324490900940899209314299580816867802380, 1016020364557033645847659591533639459098713523678002800760506607158, 920031450327519600976112896980709249024255294842033631910442536676, 610878112611925089704375305263631651960314295294583922709729295481, 290033902038196245225462932451117060609861794061018131426469611720, 93443457482342294454719488979152938694593067917946320909685183200, 18334411552182269762620634250576612279677699186695677786912936000, 1655602487564532283092639519171645051757494653742138287622440000])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_6_e_3_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 6 0 3).eval r := by
  intro r hr
  rw [← um_6_e_3_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_6_e_3
    [(7, 10, 10, 1000000000000, [212078841519346724749860299794871192148007064640171214450349460184554954786226173908672227011212610277376, 5123635255460775884718939250586793911708094753155439994187297888659423670572092602453874018728431745660928, 59435565415623507054891977420754806068429529658271720755489005066624922614663320429572177113232153391863552, 440731590797419731170856039158776963196724792214437784732301310751489520796660654243887134810691606965354240, 2346147517583619756357391955487336378600498075693285647920652134354687914151283881194362527528733681314151280, 9544600751109752516298713439113792423189155046022411592976306583378517425333998285544361587336733954984054968, 30841489849056202146708387318206223357917244568451860744234342089592329635772684674137584570551477169999533369, 81211608201662157305988264053469066421027786650060394598310212332336068617519765939329411713824836726467413526, 177381316757058407355155487686991680543346924692624748814706592783800860471857046818282534678685491504976196055, 325400532696335372247599984904657022343264452453592243086431278897544278579150769095491610657478365440100564260, 505725590724772283193370977476803734768481393370028216821048599532908950252278754233594524299438324718500966327, 669715184969196775728047862598423362061842092455745449542493955957056317600900226169482876927368803508653786646, 758194464846324073832663538763354691161763928620260658719450029726485347298345452173290045518387957730163424649, 734652395638101444709775489895106211280335189610999791502799984287755842226260313788229688183857004726900897240, 608673410381083861719134205138875204741356229349196477923675256937856447261464967939062027223285632020610359200, 429870394682700972606638650890248812747939283412282335860273833697795778262630383977712171284973982844118440000, 257357277975093590668651425465264414122339588915943798919566738915026890824852210133880666072773519040647800000, 129510162739193791749095996480961543401997855449739985561157212375052090004100597514553524335974687606422400000, 54114799791369249088808013717555698598911583294702677503724721310005056347758685359762215189870720804864000000, 18448579130650755369439807971252404318991274803143438514543558609082924756843952606402250092923062558720000000, 5002738940985638923563530654215711852509037866150689770020723677312985797304955575926904216712159608000000000, 1038465489838469959901592026842753763371916231087964957305524653877640876212726209818877874970906560000000000, 155040093100646112938996912302026127880002924875778118168910493876955747524611932377943191303691520000000000, 14827469503482294750907537802753899360911417084517383882660679534702936022188835163841151536243200000000000, 682473661120359450880041215462809311341202075020950414509726306989200562052900462666481196096000000000000])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_6_e_4_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 6 0 4).eval r := by
  intro r hr
  rw [← um_6_e_4_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_6_e_4
    [(7, 10, 10, 10000000000000000, [202112692483646531081675868612974074717645629669146849286842102248658939129103346231147746082691227542474501524581398849079467649727442329030631437172736, 8125087177854011504469996052046864538956332636972927076421995785049177246861612739185692272243702467337466562365412760290730529150655658402674673948688384, 159192333041890223882493622111042191227620225384024015683045711223964573474146315535807294305407956338746493741078499165540356575240391889584130797859094528, 2026353982508496338238588113239418460210080305385550834185926058203091167171467933420262584547186547001234389263962774594775559237712099262306241494393151488, 18846119958839425088464046944614714671254749386453672471628610162788434723398251595584499473570869783332816249413439322938120594494604989942317003096195032576, 136551491954239732179016395384092496877344122671058948539416247630486328549680207944614478811094485245056152619698938149969300622386133058799682834939518037504, 802525106365396042004848852285142886448268272932408778891757367638730225579153871080702179951792167136010552948129786541829793677126736479584097723628420073920, 3932785509376558957814272208686079315508663399365338889479267982093604271405208073642746982804958155497661263274422230727118626854477060653980505473732889540384, 16394570220750142408661956006699745990686260922758842124524369290098203783984436236001763196047270026438793597083218331166144091890807157705054933698399621709649, 59018402345801664915130219513271351560542959519516538032689380311851909709967126383199161274398756818846672785036559470177392052224951903939242051597027565902648, 185614973261112404442532513739683469192362411945009954295746588640580273600056692416727712172078363209548029046626535626952574961137911267723484701250465069510620, 514708181182786766482644711453625892386519739473511342831113937699121267402959737210876742335803031170210868785807819623847954434594908706222830346698985846338872, 1267703108422071700690657545536287717025395304572725208832678385051993544043640833452990405462386369873507071436744906529332586291412715586225002686218541898679846, 2789655356576636153804191412393801396396351778729961993553949838080093996869849494599564691680091501750131572780449546525540895835023142211111464082359086417929816, 5511070902524603146957280642263429151027463326909162155391783930907187411405882631896163399383296693561722840874584096819885241906233318716911891703872199416356892, 9811764271884149951113582051615689411580975636360216505981862638498929361683282996719750603765488960892939423178551946202409442840690992759340727794863465915142632, 15791339789524387894974720618965980323020137134173783043279820964930316084598240613813222163127767491987805089869797686215375587888289356077230545704038447831420881, 23030087881543790928861470274355830419550209776492804928264000082355918902469358337255424051661050752545882840548364032921833620947162738120293261419407492623651120, 30490446998915911331620055519318711447042341632125425341779742999997798644077439515275018175247791434972642597336929495816539104312947638658997122234544657022707200, 36692497600525156778602691603518423921728433967955684722480769555738824338977776276321538090305509170316257885937962784429830946308634765706038420043903418120816000, 40167299942578197505258147509963502333140285501003806168708833718086310869838778348522466104583835217677670796686195317769891951622356277088396800338396890966640000, 40010926789675049745703154092042701531125838671551063253022983101450213093788969998416195595854837181643752790710626093948269120608090501879151646237005539683200000, 36259281662673623918083995157395330809378384569800506990860313147077748742506723763918408893084000996833558439694774005947393878982259229528492731706197409024000000, 29875208904692594181407371035931523884226413762825486295736102519413873944509723896465069220283708185382524598895351517157525693564610784854070988938431495040000000, 22353944441951369824276612878159106349445177735961046182484145482280572890488484357668948602756991778764890699467858294552625408398605681056388128486694475200000000, 15164122918905109823586924134931082970567406673720698722529700132667490149087553615062439685475948014120354286820785475602625103024223181355516966501387008000000000, 9304936057887162876049965262733299659704011246317553356048608327041633334294349416810634937735696876577169578241449828538786973187189144370024277340037120000000000, 5149518495741143966006537054230428964920688212529363091630915678732181665671095034361112614697384014949013334525405469303422227398026415015715365807462400000000000, 2560741852734390033236427001412873623224905066557685645362328210857223731226661490204437024801554494558203295983827744497598175330442357001130079239424000000000000, 1138938692931168494271951806659716466996871595773796208640025968366866642134056332066754606448268110365903843178638387885614017445059962713167098910720000000000000, 450475826132503915539946323319296243866582353474962997248090956873372021926894519569822223570262070601425381626099284455226444001848811836976461004800000000000000, 157313972098687962014861112415545840443699938294244896431395620002252663749973878073479269223817221325921739633516504468690443321814936453874231296000000000000000, 48070965847618036170560733814829003671728976366955344895326501229052873242875474300966650672773977827185633294301479153359274318613592482425157120000000000000000, 12707304764551647422333275624464056678444431541231996136502950706789479024350787116310583843708771127162574083935692872456192781091692368678707200000000000000000, 2863141608837400092336588607225854557346084231911483250187653033159852891937880582695690545599614058911295629510092763179376000313713758928896000000000000000000, 539106043439199487365505959399919836696218104303004806300531318596687894935272189422916038597482087328626861679835979306499968889313526538240000000000000000000, 82540634602073044886238955102525447261485308655834812023631031197708850059142427720808308786635195914510534754900270937923639905501373030400000000000000000000, 9872513272085831889071312988220108681655405663208897659426065911252111617594229451496490501321395672520430129637013098287162918665084928000000000000000000000, 865441116746565928804498160489287422741799690184059863587715427049972856867817561744003271910497506022218208273599723665034084694753280000000000000000000000, 49458099876305765549071252159675568394109021254968234955311887196072400591719458457409134178479655578330391533499455012235725489766400000000000000000000000, 1382810791604527260578032892263475886248833350804750490944552548275769324489299840328130915690884358277471837684247650651310657536000000000000000000000000])]
    rfl rfl rfl r (by simpa using hr)

private def lg_6_o_0 : ScaledIPoly := ⟨[2, -3, 2], 6, 1⟩
private theorem lg_6_o_0_eq : lg_6_o_0.toRealPoly = Polynomial.C ((6 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((42 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 4 1 7 lg_6_o_0 (ScaledIPoly.ofNat 6) cSq_s (ScaledIPoly.ofNat 42) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_6_o_0 : ScaledIPoly := ⟨[1], 1866431259623, 1000000000000⟩
private theorem lsh_6_o_0_eq : lsh_6_o_0.toRealPoly = schedN10P3.t1 ^ 1 * schedN10P3.t2 ^ 5 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_6_o_0 t1Pow1_s t2Pow5_s rfl
  simpa [t1Pow1_s_eq, t2Pow5_s_eq] using h
private def ld_6_o_0 : ScaledIPoly := ⟨[200804943547917, -378664312596230, 240000000000000], 1, 20000000000000⟩
private theorem ld_6_o_0_eq : ld_6_o_0.toRealPoly = lowerDiag schedN10P3 6 1 := by
  have h := ScaledIPoly.recurrence_eq 1 120000000000000 1866431259623 ld_6_o_0 lg_6_o_0 ScaledIPoly.one mu_s lsh_6_o_0 rfl
  rw [lg_6_o_0_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_6_o_0_eq] at h; exact h
private def lg_6_o_1 : ScaledIPoly := ⟨[1, 0, 1], 10, 1⟩
private theorem lg_6_o_1_eq : lg_6_o_1.toRealPoly = Polynomial.C ((20 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((20 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 1 1 lg_6_o_1 (ScaledIPoly.ofNat 20) cSq_s (ScaledIPoly.ofNat 20) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_6_o_1 : ScaledIPoly := ⟨[1], 4560256827287, 1000000000000⟩
private theorem lsh_6_o_1_eq : lsh_6_o_1.toRealPoly = schedN10P3.t1 ^ 3 * schedN10P3.t2 ^ 3 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_6_o_1 t1Pow3_s t2Pow3_s rfl
  simpa [t1Pow3_s_eq, t2Pow3_s_eq] using h
private def ld_6_o_1 : ScaledIPoly := ⟨[104234606626973, -45602568272870, 200000000000000], 1, 20000000000000⟩
private theorem ld_6_o_1_eq : ld_6_o_1.toRealPoly = lowerDiag schedN10P3 6 3 := by
  have h := ScaledIPoly.recurrence_eq 1 200000000000000 4560256827287 ld_6_o_1 lg_6_o_1 ScaledIPoly.one mu_s lsh_6_o_1 rfl
  rw [lg_6_o_1_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_6_o_1_eq] at h; exact h
private def lg_6_o_2 : ScaledIPoly := ⟨[2, 3, 2], 6, 1⟩
private theorem lg_6_o_2_eq : lg_6_o_2.toRealPoly = Polynomial.C ((42 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((6 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 4 7 1 lg_6_o_2 (ScaledIPoly.ofNat 42) cSq_s (ScaledIPoly.ofNat 6) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_6_o_2 : ScaledIPoly := ⟨[1], 11142088530503, 1000000000000⟩
private theorem lsh_6_o_2_eq : lsh_6_o_2.toRealPoly = schedN10P3.t1 ^ 5 * schedN10P3.t2 ^ 1 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_6_o_2 t1Pow5_s t2Pow1_s rfl
  simpa [t1Pow5_s_eq, t2Pow1_s_eq] using h
private def ld_6_o_2 : ScaledIPoly := ⟨[6016140859437, 248579114694970, 240000000000000], 1, 20000000000000⟩
private theorem ld_6_o_2_eq : ld_6_o_2.toRealPoly = lowerDiag schedN10P3 6 5 := by
  have h := ScaledIPoly.recurrence_eq 1 120000000000000 11142088530503 ld_6_o_2 lg_6_o_2 ScaledIPoly.one mu_s lsh_6_o_2 rfl
  rw [lg_6_o_2_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_6_o_2_eq] at h; exact h
private def le2_6_o_0 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 15, 2⟩
private theorem le2_6_o_0_eq : le2_6_o_0.toRealPoly = lowerOffSq 6 1 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_6_o_0 (ScaledIPoly.ofNat 120) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private def le2_6_o_1 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 15, 2⟩
private theorem le2_6_o_1_eq : le2_6_o_1.toRealPoly = lowerOffSq 6 3 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_6_o_1 (ScaledIPoly.ofNat 120) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private theorem lm_6_o_0_eq : ScaledIPoly.one.toRealPoly = lowerMinor schedN10P3 6 1 0 := ScaledIPoly.one_toRealPoly
private theorem lm_6_o_1_eq : ld_6_o_0.toRealPoly = lowerMinor schedN10P3 6 1 1 := ld_6_o_0_eq
private def lm_6_o_2 : ScaledIPoly := ⟨[17930824299468648486770165241, -48627146814814862393552223580, 88445359467725886096773280100, -86677478904734800000000000000, 45000000000000000000000000000], 1, 400000000000000000000000000⟩
private theorem lm_6_o_2_eq : lm_6_o_2.toRealPoly = lowerMinor schedN10P3 6 1 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 3000000000000000000000000000 lm_6_o_2 ld_6_o_1 ld_6_o_0 le2_6_o_0 ScaledIPoly.one rfl
  rw [ld_6_o_1_eq, lm_6_o_1_eq, le2_6_o_0_eq, lm_6_o_0_eq] at h; exact h
private def lm_6_o_3 : ScaledIPoly := ⟨[-70648637990333120232909384080388536538669, 757239086153030401670872695828016376373330, -966766553041093190806000334194277916012700, 1074529160257281885501883331429479695871000, 112712401450601737119263324000000000000000, -1211505976867716000000000000000000000000000, 1440000000000000000000000000000000000000000], 7, 8000000000000000000000000000000000000000⟩
private theorem lm_6_o_3_eq : lm_6_o_3.toRealPoly = lowerMinor schedN10P3 6 1 3 := by
  have h := ScaledIPoly.recurrence_eq 7 1 3000000000000000000000000000 lm_6_o_3 ld_6_o_2 lm_6_o_2 le2_6_o_1 ld_6_o_0 rfl
  rw [ld_6_o_2_eq, lm_6_o_2_eq, le2_6_o_1_eq, lm_6_o_1_eq] at h; exact h
theorem lower_6_o_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 6 1 1).eval r := by
  intro r hr
  rw [← lm_6_o_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ld_6_o_0
    [(7, 10, 10, 100, [53339924730556, 93880555682243, 62140630951687])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_6_o_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 6 1 2).eval r := by
  intro r hr
  rw [← lm_6_o_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_6_o_2
    [(7, 10, 10, 10000, [8304172403959892598702515984, 36072828350851937037389174504, 61878489467896908068662022817, 49816891568649735819966586058, 16071558047644872189991221761])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_6_o_3_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 6 1 3).eval r := by
  intro r hr
  rw [← lm_6_o_3_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_6_o_3
    [(7, 10, 10, 1000000, [347125611351032633131242446016738283760192, 2423456788216466848254815677806038436626928, 7149062998696537923934514693872204576810236, 11448164243779149151249518075006195567964021, 10530095627064949021191652182519069352897047, 5289172925078675292006185202578607828569487, 1135559479961771713253109632982829619692961])]
    rfl rfl rfl r (by simpa using hr)

private def ug2_6_o_0 : ScaledIPoly := ⟨[2, 0, -3, 0, 2], 6, 1⟩
private theorem ug2_6_o_0_eq : ug2_6_o_0.toRealPoly = Polynomial.C ((6 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((42 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 4 1 7 ug2_6_o_0 (ScaledIPoly.ofNat 6) c2Sq_s (ScaledIPoly.ofNat 42) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_6_o_0 : ScaledIPoly := ⟨[1061447, -1760000, 1061447], 109102513585065398013441, 20000000000000000000000000000⟩
private theorem udw_6_o_0_eq : udw_6_o_0.toRealPoly = (detDPoly schedN10P3) ^ 1 * (schedN10P3.t1 * schedN10P3.t2) ^ 5 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_6_o_0 detDPow1_s w2Pow5_s rfl
  simpa [detDPow1_s_eq, w2Pow5_s_eq] using h
private def ud_6_o_0 : ScaledIPoly := ⟨[131019336323691586006910953161, 430521127189574063430577646820, 21135147032339274983712145261, -928847096336715025399919473180, 361110960617617139684106792100, 844800000000000000000000000000, -456000000000000000000000000000], 87, 8000000000000000000000000000000⟩
private theorem ud_6_o_0_eq : ud_6_o_0.toRealPoly = upperDiag schedN10P3 6 1 := by
  have h := ScaledIPoly.recurrence_eq 1 1254051880288108023143 2400000000000000000000000000 ud_6_o_0 mu2_s udw_6_o_0 quadPow1_s ug2_6_o_0 rfl
  rw [mu2_s_eq, udw_6_o_0_eq, quadPow1_s_eq, ug2_6_o_0_eq] at h; exact h
private def ug2_6_o_1 : ScaledIPoly := ⟨[1, 0, 0, 0, 1], 10, 1⟩
private theorem ug2_6_o_1_eq : ug2_6_o_1.toRealPoly = Polynomial.C ((20 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((20 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 1 1 ug2_6_o_1 (ScaledIPoly.ofNat 20) c2Sq_s (ScaledIPoly.ofNat 20) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_6_o_1 : ScaledIPoly := ⟨[1195900208942361623, -5948816194511520000, 13451515308427084869, -17349408389023040000, 13451515308427084869, -5948816194511520000, 1195900208942361623], 3002942801538971361, 8000000000000000000000000000000000000⟩
private theorem udw_6_o_1_eq : udw_6_o_1.toRealPoly = (detDPoly schedN10P3) ^ 3 * (schedN10P3.t1 * schedN10P3.t2) ^ 3 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_6_o_1 detDPow3_s w2Pow3_s rfl
  simpa [detDPow3_s_eq, w2Pow3_s_eq] using h
private def ud_6_o_1 : ScaledIPoly := ⟨[-1024457067170740709267041469000759, 9387811896489195345551519171016420, -29397610495695146547376531827122177, 48088752830520817409295021080889260, -49073879176549598264931785646561977, 44010112111557207380055420648729260, -51885175074334304067706794487760459, 59506408112355345922519918738856420, -45055778790741664559924499199319900, 19060800000000000000000000000000000, -3429500000000000000000000000000000], 658503, 3200000000000000000000000000000000000000⟩
private theorem ud_6_o_1_eq : ud_6_o_1.toRealPoly = upperDiag schedN10P3 6 3 := by
  have h := ScaledIPoly.recurrence_eq 1 4560256827287 4000000000000000000000000000 ud_6_o_1 mu2_s udw_6_o_1 quadPow3_s ug2_6_o_1 rfl
  rw [mu2_s_eq, udw_6_o_1_eq, quadPow3_s_eq, ug2_6_o_1_eq] at h; exact h
private def ug2_6_o_2 : ScaledIPoly := ⟨[2, 0, 3, 0, 2], 6, 1⟩
private theorem ug2_6_o_2_eq : ug2_6_o_2.toRealPoly = Polynomial.C ((42 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((6 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 4 7 1 ug2_6_o_2 (ScaledIPoly.ofNat 42) c2Sq_s (ScaledIPoly.ofNat 6) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_6_o_2 : ScaledIPoly := ⟨[1347384570071218051209227212007, -11170585263914937675306632800000, 43781127722554683890094136060035, -106105851202722698541226531200000, 175530047580181561414236272120070, -206757953215215521731839796800000, 175530047580181561414236272120070, -106105851202722698541226531200000, 43781127722554683890094136060035, -11170585263914937675306632800000, 1347384570071218051209227212007], 82653141279681, 3200000000000000000000000000000000000000000000⟩
private theorem udw_6_o_2_eq : udw_6_o_2.toRealPoly = (detDPoly schedN10P3) ^ 5 * (schedN10P3.t1 * schedN10P3.t2) ^ 1 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_6_o_2 detDPow5_s w2Pow1_s rfl
  simpa [detDPow5_s_eq, w2Pow1_s_eq] using h
private def ud_6_o_2 : ScaledIPoly := ⟨[-27287922858458465056047646848189972279, 271740144291414101298047135990240674020, -1271597254657483665502216796334686653295, 3764412508138377099621860686308541770100, -7994085350936714264543768387915175682290, 13083740381612576021216958872051760340200, -17284439219779542378072858192733635641790, 18976960106931526475273708338206437140200, -17546904841614382304447919911333869780395, 13596478166979745042189747125540556970100, -8606690270017376625578340695543241931779, 4244830446553556082609184109067579074020, -1513971588667450899105679738514328791900, 344047440000000000000000000000000000000, -37141485000000000000000000000000000000], 4984209207, 1280000000000000000000000000000000000000000000000⟩
private theorem ud_6_o_2_eq : ud_6_o_2.toRealPoly = upperDiag schedN10P3 6 5 := by
  have h := ScaledIPoly.recurrence_eq 1 16583 2400000000000000000000000000 ud_6_o_2 mu2_s udw_6_o_2 quadPow5_s ug2_6_o_2 rfl
  rw [mu2_s_eq, udw_6_o_2_eq, quadPow5_s_eq, ug2_6_o_2_eq] at h; exact h
private def uc2e_6_o_0 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 15, 2⟩
private theorem uc2e_6_o_0_eq : uc2e_6_o_0.toRealPoly = Polynomial.C ((120 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_6_o_0 (ScaledIPoly.ofNat 120) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_6_o_0 : ScaledIPoly := ⟨[81450625, -603592000, 2003152900, -3882450880, 4640015876, -2675266880, -2003152900, 7161309760, -9442933002, 7161309760, -2003152900, -2675266880, 4640015876, -3882450880, 2003152900, -603592000, 81450625], 171869283, 64000000000000000⟩
private theorem ue2_6_o_0_eq : ue2_6_o_0.toRealPoly = upperOffSq schedN10P3 6 1 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_6_o_0 quadPow4_s uc2e_6_o_0 rfl
  rw [quadPow4_s_eq, uc2e_6_o_0_eq] at h; exact h
private def uc2e_6_o_1 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 15, 2⟩
private theorem uc2e_6_o_1_eq : uc2e_6_o_1.toRealPoly = Polynomial.C ((120 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_6_o_1 (ScaledIPoly.ofNat 120) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_6_o_1 : ScaledIPoly := ⟨[6634204312890625, -98325891290000000, 690639413815125000, -3050630231849200000, 9468586918746356250, -21788094505427888000, 37947249441268700200, -49263704681595845760, 43024944235128865551, -11493798460568469760, -38637888855083825200, 85694553770731403520, -105000330716376224852, 85694553770731403520, -38637888855083825200, -11493798460568469760, 43024944235128865551, -49263704681595845760, 37947249441268700200, -21788094505427888000, 9468586918746356250, -3050630231849200000, 690639413815125000, -98325891290000000, 6634204312890625], 9846350146311363, 10240000000000000000000000000000000⟩
private theorem ue2_6_o_1_eq : ue2_6_o_1.toRealPoly = upperOffSq schedN10P3 6 3 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_6_o_1 quadPow8_s uc2e_6_o_1 rfl
  rw [quadPow8_s_eq, uc2e_6_o_1_eq] at h; exact h
private theorem um_6_o_0_eq : ScaledIPoly.one.toRealPoly = upperMinor schedN10P3 6 1 0 := ScaledIPoly.one_toRealPoly
private theorem um_6_o_1_eq : ud_6_o_0.toRealPoly = upperMinor schedN10P3 6 1 1 := ud_6_o_0_eq
private def um_6_o_2 : ScaledIPoly := ⟨[-231964435032825979224822387737029998136069958147082878922449199, 1513244872893998346645429215728453146492580064125888240367967240, -2235439587871119431589055818628804703914310026846113309417820196, -546818113890432423555274478705146908056748251702177064851247040, -1005529374876663447913166652560729751039830970294271044022778794, 18695982609266305768034247585107356667223330704694757078219019440, -33369000187376655127665416543696036051679083068542899557078697196, 11626976855931307589945313051440038275783354849516519643444212960, 25381414741540348450764980877625990040189794106804599884159117201, -23536182679630191260378482760865921994237661119767333409013456760, -5242958927330711745369971306579975445008527972419596462982383400, 1573839334516010471441415086697661549812269380838969330980564000, 34315447074912390766309675459357328410500045250788144709307210000, -50470558050625555005193453292373489040000000000000000000000000000, 33005785449140081058778927391382924400000000000000000000000000000, -10864656000000000000000000000000000000000000000000000000000000000, 1466111250000000000000000000000000000000000000000000000000000000], 57289761, 25600000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem um_6_o_2_eq : um_6_o_2.toRealPoly = upperMinor schedN10P3 6 1 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 1200000000000000000000000000000000000000000000000000000 um_6_o_2 ud_6_o_1 ud_6_o_0 ue2_6_o_0 ScaledIPoly.one rfl
  rw [ud_6_o_1_eq, um_6_o_1_eq, ue2_6_o_0_eq, um_6_o_0_eq] at h; exact h
private def um_6_o_3 : ScaledIPoly := ⟨[755253821964116164809071837526673571585194698256752703058774680729741145043535205211893355799393503, -13185092131719160828757863934028239486487099151225629337405661894648517709586005262434039026021321420, 101317153019755601241778895658482334557025358873970283654761778130191550414432056198310307498098416027, -465324087531132335008262281279338610986574525301649066847119068803327271114052329584239768276373272780, 1461373055132496409482801226115766545510106714666811891013951202998859419234732140344693149499240086608, -3459748517054631186044249444488114025182028184289823608951564234091384489097973076592222952446486351120, 6906210208555135771249480596769425241650963499802836085356341336294217466404459989009496868224637386252, -13223259143102383972061310768622518826014807640976022853758444693758499272541652248314985363940289759280, 25770499033350083100956717730921558174051460442798531790614902758667574419558895749529490878785609039378, -48121691225553983973237266455348706966835597845815247787985636911490703524572273486746150337258566098920, 78892177678561810913363728482251276932785343862425152992235362975364573385657723555765562908458579168378, -108125566523653810783534451919927488441792675124797066783452608869681457129469708881142945091970166138920, 121004256817801840006325927961243671134047974324580017881782550997253571692459629655151263252604951941252, -106278879515277685745658539312238618639727553284891188532807850439170101646283522482034697417414269279280, 60782251557069902993478276595848792100751920935673949855508949738552327079815003196861893401169497924108, 12189318591358523324970277293791384243322077879897582029160718816208381672674991008771429415445686348880, -104408195982782132336376539402431350277243912808003338551108176066634233491653566152555583237453481376473, 201555357908884192375572835986270731937378546085417554568029133004466972794391527114989443671549281147220, -284619532369401157093899084019517524723766508745724664442972349955027592604787271716968357683337132735997, 336209604242745223350183536694468077798153494430942592362725470193967090875901657204824280973213865778580, -346439363174480707325714277788337743255521701541946271409665094497803764917403214353776734451502905475500, 314786215741068711602487413877678255605200309510195304416547380570380732943147433095159317896641506660000, -250381662108214619575337755571538588139732325385577390209664621334685963420620063807753040603190123550000, 171180863233647892243775451242624643588862927972481634943773404497148052236424370404959716657572721800000, -98227310755075779786775134669951831529361599490461340082891112627944680886457237300784476286465657000000, 46039257613871868660986141970698476179887551720704430574820007500095373552000000000000000000000000000000, -17068689372347525998264169423521593764272863268026102033936024039649697480000000000000000000000000000000, 4797548089653084664681120197864833787545014950000000000000000000000000000000000000000000000000000000000, -958395689236551974608220374427387586005504250000000000000000000000000000000000000000000000000000000000, 121058837356248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, -7260473200027500000000000000000000000000000000000000000000000000000000000000000000000000000000000000], 1998809079701206689, 32768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem um_6_o_3_eq : um_6_o_3.toRealPoly = upperMinor schedN10P3 6 1 3 := by
  have h := ScaledIPoly.recurrence_eq 7 1 1200000000000000000000000000000000000000000000000000000 um_6_o_3 ud_6_o_2 um_6_o_2 ue2_6_o_1 ud_6_o_0 rfl
  rw [ud_6_o_2_eq, um_6_o_2_eq, ue2_6_o_1_eq, um_6_o_1_eq] at h; exact h
theorem upper_6_o_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 6 1 1).eval r := by
  intro r hr
  rw [← um_6_o_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ud_6_o_0
    [(7, 10, 10, 10000, [29918612700303629667631591859536, 183846442783439238307284177458376, 473941445633111035532783406382053, 658626392406284407418355752905862, 521888452628125216999878843617589, 223682865654466940345192717911140, 40373947482650703870538806416200])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_6_o_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 6 1 2).eval r := by
  intro r hr
  rw [← um_6_o_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_6_o_2
    [(7, 10, 10, 300000000, [1214632566898536276083382240940152159387753434439387250177997011073792, 19415949938292091358110600037567021376358139478836084185151533478153984, 146132805638175362392199695068739556566956745112117828113187278186911264, 687815896294655433062349589231910079859649245614873223203418503981177520, 2267175835748154480201868038526038664578853372509744450182570593027857307, 5551740707877400006470670726762068145750300790274817176080551371915085500, 10451284917163889737707351056233330829218204489912711506328527127471251266, 15433880651284851465460574360657917194579760601532037473067856705440474172, 18073848783650276781438218905946454923058502434450312813030101355526305627, 16843572668547147227714950623533308055169399425000753365051014268896789680, 12452433400947244536801394308051153158386452500437856470402129333056281600, 7227233768666563369187125808706427641471076117720958775205189887497520000, 3228388390637936229694891089035286727058720876856418599129571866849520000, 1072986700894235443916954259471942140422661311023129966885205606384000000, 250215917940462002243736618321145677125802355616474542152545533824000000, 36571501631731290840314472561703362787979663986316371583398482560000000, 2523161052209601034344847539753953264304766301646838672975275200000000])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_6_o_3_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 6 1 3).eval r := by
  intro r hr
  rw [← um_6_o_3_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_6_o_3
    [(7, 10, 10, 3000000000000, [83383182542191388176878783350049786395022503678665456460932612401323592835090683581236539956859029863959319678976, 2490144314694942144514837527973610658904843528431652469173079612350799855853660711521214411580906591992894477662208, 35989775200958225165551734809070453316692640170858395145135338511319467032045575913512138813916459235265666989211392, 335396643719163781182539875911104619689074834414449576666729477195793780962091626012529634782951000089389148604332800, 2265325911682486887742188297676728592773203823630029509644163915377629087748474654307912888203602741834156496724688880, 11816140554155647001374456181165612650433383335219852644337288404431452681050395890960566059813704895822295511629274168, 49523278523322131254867062946314934910910785926956385967592197685408112150691700257176537047195176999862597272526467409, 171311092780183165561847052779860111840652029432295714166703963625493641168062483223341776808643305786547111841880655346, 498546230506848026263265949814071020587699833308404639840236659401081383206315074517103935881285577702245651943775952335, 1237874932368127325918373717450636619889987019971886201469117022383480667555503659239540224055218778512681963054085856360, 2650185132487155013120692660314657235032802948358315330180177963522622270723776888999455496424154248820222507395200104327, 4931215310194303558795908769073737998369321165981237520078309033411739934589545375167254488593483790504101659474212563706, 8022150650961277183987364255910674226749685956027907643569966020535185490881725976457904783171698665208002711959350386529, 11459499598480746013666735430651402188815617877613259053840042837782272381397128707954022119777821264512461465917156797460, 14416662376382952868118175158587756061003757639819916615600942267266943829555024303664163253307664858764638414936168812200, 16001115826072082607370297767091396657800078628234505659463324436262890586470100537915451968225771033623307597941187200000, 15678282616254171441557908291907353888497651919948618911777835603919221906876404427830158311514690316876532684494961440000, 13555389040433824303310913499207804163471159788315403902831674641378475536348704176903791678802442992694567960399286400000, 10325429935960988966491170771856925717850756927594216700968544319499284698229535892352533250533523559413515278819744000000, 6910062206318869254180801608484655574599662982504193709194934542767020146118258589254890102950426660265950198160640000000, 4046115060036442351896410083944820279457672651302792100375926434985736272761754486459417939777166485399095192662400000000, 2061024776767601154469681564053112966797882755459423870025603384028403622964886783377976509047383610469673198784000000000, 906270894612946214353111628642894628860434134798334922418697225401378342857594896144002938327747958799806453120000000000, 340472899574750467498583531718082037666539063215180270354627050025247854311160199961927635145246248768631193600000000000, 107783479834639390383801362638784616348833622836823888428237437537113948471143548259491050907969445346655488000000000000, 28214738583788263824298830104911892182154339766990926157805125522317198438138856981214423771320739728061440000000000000, 5947301208645972629690342646138329986821285644328309789380029595463740770193467360085883637184490288691200000000000000, 970505596787995553078361774444560764086282005761510041274695769899182872283395685518412971477859947520000000000000000, 115099116834945128341164818274428270906354631776492947462487240611303528224666286976586153756552522240000000000000000, 8829394665006302921532713481782037742568070493915121016397382270359568376532151509029802017867417600000000000000000, 328951628129190759509492689750448721229399098478182661914524198059173258955084748013912667576832000000000000000000])]
    rfl rfl rfl r (by simpa using hr)

private def lg_7_e_0 : ScaledIPoly := ⟨[37, -70, 37], 1, 2⟩
private theorem lg_7_e_0_eq : lg_7_e_0.toRealPoly = Polynomial.C ((2 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((72 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 1 36 lg_7_e_0 (ScaledIPoly.ofNat 2) cSq_s (ScaledIPoly.ofNat 72) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_7_e_0 : ScaledIPoly := ⟨[1], 122987386542487, 100000000000000⟩
private theorem lsh_7_e_0_eq : lsh_7_e_0.toRealPoly = schedN10P3.t1 ^ 0 * schedN10P3.t2 ^ 7 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_7_e_0 t1Pow0_s t2Pow7_s rfl
  simpa [t1Pow0_s_eq, t2Pow7_s_eq] using h
private def ld_7_e_0 : ScaledIPoly := ⟨[34417264882607773, -71229873865424870, 37000000000000000], 1, 2000000000000000⟩
private theorem ld_7_e_0_eq : ld_7_e_0.toRealPoly = lowerDiag schedN10P3 7 0 := by
  have h := ScaledIPoly.recurrence_eq 1 1000000000000000 122987386542487 ld_7_e_0 lg_7_e_0 ScaledIPoly.one mu_s lsh_7_e_0 rfl
  rw [lg_7_e_0_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_7_e_0_eq] at h; exact h
private def lg_7_e_1 : ScaledIPoly := ⟨[9, -10, 9], 3, 2⟩
private theorem lg_7_e_1_eq : lg_7_e_1.toRealPoly = Polynomial.C ((12 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((42 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 2 7 lg_7_e_1 (ScaledIPoly.ofNat 12) cSq_s (ScaledIPoly.ofNat 42) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_7_e_1 : ScaledIPoly := ⟨[1], 300495432799303, 100000000000000⟩
private theorem lsh_7_e_1_eq : lsh_7_e_1.toRealPoly = schedN10P3.t1 ^ 2 * schedN10P3.t2 ^ 5 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_7_e_1 t1Pow2_s t2Pow5_s rfl
  simpa [t1Pow2_s_eq, t2Pow5_s_eq] using h
private def ld_7_e_1 : ScaledIPoly := ⟨[20689595911214637, -33004954327993030, 27000000000000000], 1, 2000000000000000⟩
private theorem ld_7_e_1_eq : ld_7_e_1.toRealPoly = lowerDiag schedN10P3 7 2 := by
  have h := ScaledIPoly.recurrence_eq 1 3000000000000000 300495432799303 ld_7_e_1 lg_7_e_1 ScaledIPoly.one mu_s lsh_7_e_1 rfl
  rw [lg_7_e_1_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_7_e_1_eq] at h; exact h
private def lg_7_e_2 : ScaledIPoly := ⟨[5, 2, 5], 5, 2⟩
private theorem lg_7_e_2_eq : lg_7_e_2.toRealPoly = Polynomial.C ((30 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((20 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 3 2 lg_7_e_2 (ScaledIPoly.ofNat 30) cSq_s (ScaledIPoly.ofNat 20) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_7_e_2 : ScaledIPoly := ⟨[1], 734201349193207, 100000000000000⟩
private theorem lsh_7_e_2_eq : lsh_7_e_2.toRealPoly = schedN10P3.t1 ^ 4 * schedN10P3.t2 ^ 3 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_7_e_2 t1Pow4_s t2Pow3_s rfl
  simpa [t1Pow4_s_eq, t2Pow3_s_eq] using h
private def ld_7_e_2 : ScaledIPoly := ⟨[9581771666942653, 2657986508067930, 25000000000000000], 1, 2000000000000000⟩
private theorem ld_7_e_2_eq : ld_7_e_2.toRealPoly = lowerDiag schedN10P3 7 4 := by
  have h := ScaledIPoly.recurrence_eq 1 5000000000000000 734201349193207 ld_7_e_2 lg_7_e_2 ScaledIPoly.one mu_s lsh_7_e_2 rfl
  rw [lg_7_e_2_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_7_e_2_eq] at h; exact h
private def lg_7_e_3 : ScaledIPoly := ⟨[31, 50, 31], 1, 2⟩
private theorem lg_7_e_3_eq : lg_7_e_3.toRealPoly = Polynomial.C ((56 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((6 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 28 3 lg_7_e_3 (ScaledIPoly.ofNat 56) cSq_s (ScaledIPoly.ofNat 6) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_7_e_3 : ScaledIPoly := ⟨[1], 1793876253410983, 100000000000000⟩
private theorem lsh_7_e_3_eq : lsh_7_e_3.toRealPoly = schedN10P3.t1 ^ 6 * schedN10P3.t2 ^ 1 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_7_e_3 t1Pow6_s t2Pow1_s rfl
  simpa [t1Pow6_s_eq, t2Pow1_s_eq] using h
private def ld_7_e_3 : ScaledIPoly := ⟨[-6671401321630643, 32061237465890170, 31000000000000000], 1, 2000000000000000⟩
private theorem ld_7_e_3_eq : ld_7_e_3.toRealPoly = lowerDiag schedN10P3 7 6 := by
  have h := ScaledIPoly.recurrence_eq 1 1000000000000000 1793876253410983 ld_7_e_3 lg_7_e_3 ScaledIPoly.one mu_s lsh_7_e_3 rfl
  rw [lg_7_e_3_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_7_e_3_eq] at h; exact h
private def le2_7_e_0 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 21, 4⟩
private theorem le2_7_e_0_eq : le2_7_e_0.toRealPoly = lowerOffSq 7 0 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_7_e_0 (ScaledIPoly.ofNat 84) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private def le2_7_e_1 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 15, 1⟩
private theorem le2_7_e_1_eq : le2_7_e_1.toRealPoly = lowerOffSq 7 2 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_7_e_1 (ScaledIPoly.ofNat 240) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private def le2_7_e_2 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 45, 4⟩
private theorem le2_7_e_2_eq : le2_7_e_2.toRealPoly = lowerOffSq 7 4 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_7_e_2 (ScaledIPoly.ofNat 180) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private theorem lm_7_e_0_eq : ScaledIPoly.one.toRealPoly = lowerMinor schedN10P3 7 0 0 := ScaledIPoly.one_toRealPoly
private theorem lm_7_e_1_eq : ld_7_e_0.toRealPoly = lowerMinor schedN10P3 7 0 1 := ld_7_e_0_eq
private def lm_7_e_2 : ScaledIPoly := ⟨[691079302790392893760224487573401, -2609657562627336662133119535644380, 4087719934262403620444495348656100, -3144389904502213600000000000000000, 978000000000000000000000000000000], 1, 4000000000000000000000000000000⟩
private theorem lm_7_e_2_eq : lm_7_e_2.toRealPoly = lowerMinor schedN10P3 7 0 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 21000000000000000000000000000000 lm_7_e_2 ld_7_e_1 ld_7_e_0 le2_7_e_0 ScaledIPoly.one rfl
  rw [ld_7_e_1_eq, lm_7_e_1_eq, le2_7_e_0_eq, lm_7_e_0_eq] at h; exact h
private def lm_7_e_3 : ScaledIPoly := ⟨[4556728190131002964452739425311939690940595172853, -18894470999257888195981181209103723298656292610210, 51418218812044038264475892401627010095877955899900, -93052745592284431066810304470256835699066991127000, 105581189211601648153965439546554500000000000000000, -71736444375739412260000000000000000000000000000000, 22230000000000000000000000000000000000000000000000], 1, 8000000000000000000000000000000000000000000000⟩
private theorem lm_7_e_3_eq : lm_7_e_3.toRealPoly = lowerMinor schedN10P3 7 0 3 := by
  have h := ScaledIPoly.recurrence_eq 1 1 60000000000000000000000000000000 lm_7_e_3 ld_7_e_2 lm_7_e_2 le2_7_e_1 ld_7_e_0 rfl
  rw [ld_7_e_2_eq, lm_7_e_2_eq, le2_7_e_1_eq, lm_7_e_1_eq] at h; exact h
private def lm_7_e_4 : ScaledIPoly := ⟨[-8785475870788465899331972841058467034372916564458796757200933497, 55654504812213871319380239727527263155308846830987053795807745720, -132757625762108311630401796105575329723768816853722390145851610200, 227174813917273741496119237266940245093825495876279876144174092000, -257287092843070909843982783259986465519400035078090490935217370000, 116207224944835195166943463427759933673488884904000000000000000000, 104117862721255874835083151677454400000000000000000000000000000000, -195658703011226241280000000000000000000000000000000000000000000000, 92160000000000000000000000000000000000000000000000000000000000000], 7, 16000000000000000000000000000000000000000000000000000000000000⟩
private theorem lm_7_e_4_eq : lm_7_e_4.toRealPoly = lowerMinor schedN10P3 7 0 4 := by
  have h := ScaledIPoly.recurrence_eq 7 1 45000000000000000000000000000000 lm_7_e_4 ld_7_e_3 lm_7_e_3 le2_7_e_2 lm_7_e_2 rfl
  rw [ld_7_e_3_eq, lm_7_e_3_eq, le2_7_e_2_eq, lm_7_e_2_eq] at h; exact h
theorem lower_7_e_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 7 0 1).eval r := by
  intro r hr
  rw [← lm_7_e_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ld_7_e_0
    [(14, 17, 20, 600, [1790902117873576, 1638816849204665, 402914731331089]), (34, 37, 40, 1200, [805829462662178, 778671538781869, 250342076119691]), (37, 40, 40, 1200, [250342076119691, 222696765696895, 249854689577204])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_7_e_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 7 0 2).eval r := by
  intro r hr
  rw [← lm_7_e_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_7_e_2
    [(14, 17, 20, 120000, [31458452660767652646458044618432, 92376447787425493483666968968560, 99173261441903216385587499654771, 45224035594340601706006270877590, 7628919279095226157627695572947]), (17, 20, 20, 120000, [7628919279095226157627695572947, 15807318638421207555015293705986, 10923110574145033932614568139959, 5753587779147388630694037453748, 3669026564328336095467067446828])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_7_e_3_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 7 0 3).eval r := by
  intro r hr
  rw [← lm_7_e_3_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_7_e_3
    [(7, 10, 10, 3000000, [172356854624510941390689152522069711360470260032, 779987731965860503862585279109349903957258429488, 1327230544708720234803568466144440403214356482956, 988256212498188301614840460266518679202643917441, 264224031053771417947332773971064137487323248987, 24324011421273075365026551306002598600670090227, 34158415498319286700861898044296929698422445181])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_7_e_4_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 7 0 4).eval r := by
  intro r hr
  rw [← lm_7_e_4_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_7_e_4
    [(7, 10, 10, 900000000, [249731873367310403655703178702322673752669945337546708033691392, 1825489838426168409473084262586144642033444241834339396283970304, 5530697051297418977959757531380053333622306189165061013118182304, 8874739202102389572612696187628369251099827796433533911209131760, 7927432838488610003366447102003338387752228391142682225011791807, 3752924460617331918305241005273463443127569857161426830267253020, 857102614003058118720329555313128933560594960557430553069608666, 202862241653258065956720344473263730769341936884003928329799532, 91723212042750462645504432562397738342384346110583566856880447])]
    rfl rfl rfl r (by simpa using hr)

private def ug2_7_e_0 : ScaledIPoly := ⟨[37, 0, -70, 0, 37], 1, 2⟩
private theorem ug2_7_e_0_eq : ug2_7_e_0.toRealPoly = Polynomial.C ((2 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((72 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 1 36 ug2_7_e_0 (ScaledIPoly.ofNat 2) c2Sq_s (ScaledIPoly.ofNat 72) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_7_e_0 : ScaledIPoly := ⟨[1], 344859111671949841952241859127, 10000000000000000000000000000⟩
private theorem udw_7_e_0_eq : udw_7_e_0.toRealPoly = (detDPoly schedN10P3) ^ 0 * (schedN10P3.t1 * schedN10P3.t2) ^ 7 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_7_e_0 detDPow0_s w2Pow7_s rfl
  simpa [detDPow0_s_eq, w2Pow7_s_eq] using h
private def ud_7_e_0 : ScaledIPoly := ⟨[78082868247329880300938659875007, 144840826902218933619941580833340, 174485911167194984195224185912700, 0, -74000000000000000000000000000000], 1, 4000000000000000000000000000000⟩
private theorem ud_7_e_0_eq : ud_7_e_0.toRealPoly = upperDiag schedN10P3 7 0 := by
  have h := ScaledIPoly.recurrence_eq 1 344859111671949841952241859127 2000000000000000000000000000000 ud_7_e_0 mu2_s udw_7_e_0 quadPow0_s ug2_7_e_0 rfl
  rw [mu2_s_eq, udw_7_e_0_eq, quadPow0_s_eq, ug2_7_e_0_eq] at h; exact h
private def ug2_7_e_1 : ScaledIPoly := ⟨[9, 0, -10, 0, 9], 3, 2⟩
private theorem ug2_7_e_1_eq : ug2_7_e_1.toRealPoly = Polynomial.C ((12 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((42 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 2 7 ug2_7_e_1 (ScaledIPoly.ofNat 12) c2Sq_s (ScaledIPoly.ofNat 42) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_7_e_1 : ScaledIPoly := ⟨[1126669733809, -3736293440000, 5350939467618, -3736293440000, 1126669733809], 9491918681900689627169367, 4000000000000000000000000000000000000⟩
private theorem udw_7_e_1_eq : udw_7_e_1.toRealPoly = (detDPoly schedN10P3) ^ 2 * (schedN10P3.t1 * schedN10P3.t2) ^ 5 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_7_e_1 detDPow2_s w2Pow5_s rfl
  simpa [detDPow2_s_eq, w2Pow5_s_eq] using h
private def ud_7_e_1 : ScaledIPoly := ⟨[135739913482773462892277610499883967, 332870901362294629534033073920788540, -973259347958841462331902742452463366, 82850749049757543369194650776297080, 1293073041779341731183770680401821367, -75771616152323319409696279144491460, -1964613770185312139933723897845831300, 1805760000000000000000000000000000000, -487350000000000000000000000000000000], 7569, 1600000000000000000000000000000000000000⟩
private theorem ud_7_e_1_eq : ud_7_e_1.toRealPoly = upperDiag schedN10P3 7 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1254051880288108023143 6000000000000000000000000000000 ud_7_e_1 mu2_s udw_7_e_1 quadPow2_s ug2_7_e_1 rfl
  rw [mu2_s_eq, udw_7_e_1_eq, quadPow2_s_eq, ug2_7_e_1_eq] at h; exact h
private def ug2_7_e_2 : ScaledIPoly := ⟨[5, 0, 2, 0, 5], 5, 2⟩
private theorem ug2_7_e_2_eq : ug2_7_e_2.toRealPoly = Polynomial.C ((30 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((20 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 3 2 ug2_7_e_2 (ScaledIPoly.ofNat 30) c2Sq_s (ScaledIPoly.ofNat 20) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_7_e_2 : ScaledIPoly := ⟨[1269384689081242917648481, -8419137470954225825920000, 26017371761005522070593924, -48404497532350677477760000, 59091099903848558305890886, -48404497532350677477760000, 26017371761005522070593924, -8419137470954225825920000, 1269384689081242917648481], 261256023733890508407, 1600000000000000000000000000000000000000000000⟩
private theorem udw_7_e_2_eq : udw_7_e_2.toRealPoly = (detDPoly schedN10P3) ^ 4 * (schedN10P3.t1 * schedN10P3.t2) ^ 3 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_7_e_2 detDPow4_s w2Pow3_s rfl
  simpa [detDPow4_s_eq, w2Pow3_s_eq] using h
private def ud_7_e_2 : ScaledIPoly := ⟨[-1519705644077181213629373366146448638273, 15679360234713270580259616354959201799740, -65010185050142291239073224685438701248392, 154841327219926054931976291626499559838960, -246289839804191806287149463759854721810838, 295710125417013186124861601060527468718440, -309813247621618650468169763309599644324892, 312777242143051683124522644565393065118960, -285989270459308700495528410770657685019473, 204786303568652574488888118776405954439740, -101207785480516367622138179901620509895300, 30179600000000000000000000000000000000000, -4072531250000000000000000000000000000000], 57289761, 640000000000000000000000000000000000000000000000⟩
private theorem ud_7_e_2_eq : ud_7_e_2.toRealPoly = upperDiag schedN10P3 7 4 := by
  have h := ScaledIPoly.recurrence_eq 1 4560256827287 10000000000000000000000000000000 ud_7_e_2 mu2_s udw_7_e_2 quadPow4_s ug2_7_e_2 rfl
  rw [mu2_s_eq, udw_7_e_2_eq, quadPow4_s_eq, ug2_7_e_2_eq] at h; exact h
private def ug2_7_e_3 : ScaledIPoly := ⟨[31, 0, 50, 0, 31], 1, 2⟩
private theorem ug2_7_e_3_eq : ug2_7_e_3.toRealPoly = Polynomial.C ((56 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((6 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 28 3 ug2_7_e_3 (ScaledIPoly.ofNat 56) c2Sq_s (ScaledIPoly.ofNat 6) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_7_e_3 : ScaledIPoly := ⟨[1430177309748384186801880596503194129, -14228381059952062620769439358793920000, 67561754051961176046430304763019164774, -201537506449899362695696156793969600000, 419533487208355428802104293683547911935, -641021230349126818183241273587939200000, 736525682486461273884951739034063882580, -641021230349126818183241273587939200000, 419533487208355428802104293683547911935, -201537506449899362695696156793969600000, 67561754051961176046430304763019164774, -14228381059952062620769439358793920000, 1430177309748384186801880596503194129], 7190823291332247, 640000000000000000000000000000000000000000000000000000⟩
private theorem udw_7_e_3_eq : udw_7_e_3.toRealPoly = (detDPoly schedN10P3) ^ 6 * (schedN10P3.t1 * schedN10P3.t2) ^ 1 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_7_e_3 detDPow6_s w2Pow1_s rfl
  simpa [detDPow6_s_eq, w2Pow1_s_eq] using h
private def ud_7_e_3 : ScaledIPoly := ⟨[-35116663244297162358346606604070701505627713, 412517223922895522079152096808247343927546940, -2296007866008802544939241077765958431860845578, 8119289033503345432126734959804624238763041640, -20617382478111393145587995643769497141895691495, 40262732616710067897252034866493576794902004100, -63172155446610928201877338048961037032262743760, 81972470140124647284000759657538131670528538800, -89548812055092334968969359031471470794614001695, 82978653618618591010225371455575466470890804100, -65003414949300282835253539183339269862927955778, 42395099437833635594432330786337207979554081640, -22370433212977397666985443469628045442212103513, 9132556402945855625643266984802673279125306940, -2690995250142244254503026441406818753175879300, 506609855400000000000000000000000000000000000, -45575697218750000000000000000000000000000000], 433626201009, 256000000000000000000000000000000000000000000000000000000⟩
private theorem ud_7_e_3_eq : ud_7_e_3.toRealPoly = upperDiag schedN10P3 7 6 := by
  have h := ScaledIPoly.recurrence_eq 1 16583 2000000000000000000000000000000 ud_7_e_3 mu2_s udw_7_e_3 quadPow6_s ug2_7_e_3 rfl
  rw [mu2_s_eq, udw_7_e_3_eq, quadPow6_s_eq, ug2_7_e_3_eq] at h; exact h
private def uc2e_7_e_0 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 21, 4⟩
private theorem uc2e_7_e_0_eq : uc2e_7_e_0.toRealPoly = Polynomial.C ((84 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_7_e_0 (ScaledIPoly.ofNat 84) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_7_e_0 : ScaledIPoly := ⟨[9025, -33440, 49026, -33440, -9025, 66880, -98052, 66880, -9025, -33440, 49026, -33440, 9025], 158949, 1600000000⟩
private theorem ue2_7_e_0_eq : ue2_7_e_0.toRealPoly = upperOffSq schedN10P3 7 0 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_7_e_0 quadPow2_s uc2e_7_e_0 rfl
  rw [quadPow2_s_eq, uc2e_7_e_0_eq] at h; exact h
private def uc2e_7_e_1 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 15, 1⟩
private theorem uc2e_7_e_1_eq : uc2e_7_e_1.toRealPoly = Polynomial.C ((240 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_7_e_1 (ScaledIPoly.ofNat 240) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_7_e_1 : ScaledIPoly := ⟨[735091890625, -8171126700000, 42255769743750, -134339962460000, 290831083154125, -442080302104320, 446771500231176, -189742630584320, -291566175044750, 774334021848640, -978054539949852, 774334021848640, -291566175044750, -189742630584320, 446771500231176, -442080302104320, 290831083154125, -134339962460000, 42255769743750, -8171126700000, 735091890625], 1300878603027, 12800000000000000000000000⟩
private theorem ue2_7_e_1_eq : ue2_7_e_1.toRealPoly = upperOffSq schedN10P3 7 2 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_7_e_1 quadPow6_s uc2e_7_e_1 rfl
  rw [quadPow6_s_eq, uc2e_7_e_1_eq] at h; exact h
private def uc2e_7_e_2 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 45, 4⟩
private theorem uc2e_7_e_2_eq : uc2e_7_e_2.toRealPoly = Polynomial.C ((180 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_7_e_2 (ScaledIPoly.ofNat 180) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_7_e_2 : ScaledIPoly := ⟨[59873693923837890625, -1109238961115312500000, 9846287015062878906250, -55669292779023412500000, 224674251295084869296875, -686809670387873751400000, 1643520844410136206662500, -3125905561695852662760000, 4710128134585436829693625, -5423281626276769661727200, 4134838800435720970367126, -381409682207087539007200, -4934862259574445536881125, 9674185072307722339894400, -11576411863721840111871752, 9674185072307722339894400, -4934862259574445536881125, -381409682207087539007200, 4134838800435720970367126, -5423281626276769661727200, 4710128134585436829693625, -3125905561695852662760000, 1643520844410136206662500, -686809670387873751400000, 224674251295084869296875, -55669292779023412500000, 9846287015062878906250, -1109238961115312500000, 59873693923837890625], 223581072772292119641, 8192000000000000000000000000000000000000000⟩
private theorem ue2_7_e_2_eq : ue2_7_e_2.toRealPoly = upperOffSq schedN10P3 7 4 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_7_e_2 quadPow10_s uc2e_7_e_2 rfl
  rw [quadPow10_s_eq, uc2e_7_e_2_eq] at h; exact h
private theorem um_7_e_0_eq : ScaledIPoly.one.toRealPoly = upperMinor schedN10P3 7 0 0 := ScaledIPoly.one_toRealPoly
private theorem um_7_e_1_eq : ud_7_e_0.toRealPoly = upperMinor schedN10P3 7 0 1 := ud_7_e_0_eq
private def um_7_e_2 : ScaledIPoly := ⟨[9840861780379357130674741179404568142609842576576515815252223312769, 48461156046922557052905538477429267115459564684751344614996443079560, -8215066346352753142550075056684049991405188658074022265739692889062, -73608222101182748345073402434106636183035107362272023526519401884880, -66139674771048222308235762251573615701151926991019395214680853626431, 165579225233399988908141405741739723037638982676500096131463643951560, 141503085936069307837323158652454552270205044657336708775111935065400, -168527317765459261003349990430059637466363595352257902059436511084000, -214232643127459039510264135360840793838867290759684672753880727510000, 252907561553749542997007021191281271040000000000000000000000000000000, 56227526186380622807553061436037171200000000000000000000000000000000, -130817280000000000000000000000000000000000000000000000000000000000000, 35305800000000000000000000000000000000000000000000000000000000000000], 7569, 6400000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem um_7_e_2_eq : um_7_e_2.toRealPoly = upperMinor schedN10P3 7 0 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 84000000000000000000000000000000000000000000000000000000000000 um_7_e_2 ud_7_e_1 ud_7_e_0 ue2_7_e_0 ScaledIPoly.one rfl
  rw [ud_7_e_1_eq, um_7_e_1_eq, ue2_7_e_0_eq, um_7_e_0_eq] at h; exact h
private def um_7_e_3 : ScaledIPoly := ⟨[-28730753169110527584379910814506757595438750788969749209184527574489199893326444201472632858644725023007937, 208224610654240239770723186438701538486081893823341634629904306352485088962356281868921331825170293122880180, -406040351324104082036595059974033155830796297495387314590788978614425755245078144661650928097197555010733122, -252832270378633038768550289549574323651599642901484048485444828877147281981426505970737802825995746678818920, 2023814578873442933661098723640271851696452161474238079330511356388751179406862709766401168314396315198617945, -3145546804267781724980298345553634846088031399804315304545517523580112337842610363427043518884927812389837300, 4154701951399585685107970176187007122664116572822514063122683892658495376122390637445031253172238008905258760, -10614807547330222640084269083636499359896248185938647187326065257330846621637221606405269498072684848208296400, 22049263725744524822527936862264217836330825492181027237540802606461570563456353940397391087515647924484920945, -27105425779302615781860382847390587521145329037012416768153636314559972799698532424172919003954591987554197300, 26126428610681626946289117089319026083208818348201940095977418623547345947036581788454779871355065666649669878, -38715522340156380105784168673856879733193725066195085023670396393944314052424730318207584488411808167290618920, 64699614336771615588190859674381934790731193428007664103348310733448204705122833377043611782584566389234629063, -70281152450547259057172437497228919316169714745972973469971052542585322291578385872209145397411482760477919820, 43057238256350801532283933901535594920761424887432090718589982414831643478838404141391195548408858337719414500, -17875794195040887231110804424067260877682708537111965810872303000345752366421301112698761293968719030863540000, 18035519904413784180628048313773627594165465194247992763237485650650034997396203400616089408688916484071450000, -19441700522192127719248622798464718255060559460672995122137577391051347266211298863262166494853375525742200000, -490018763825168290226466708418284274121969066623300797464456565026904233529796088735334930594082070297000000, 25053076195161414359147263906335186355881728391544038373717482275894194516376000000000000000000000000000000000, -30406313629132487117735196351603980317953633962200240892813403122391010487860000000000000000000000000000000000, 19067570096988692456922186075694465213181778276000000000000000000000000000000000000000000000000000000000000000, -7030544065759799781510328972522455006342707740000000000000000000000000000000000000000000000000000000000000000, 1453153172328000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, -130728741828750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000], 433626201009, 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem um_7_e_3_eq : um_7_e_3.toRealPoly = upperMinor schedN10P3 7 0 3 := by
  have h := ScaledIPoly.recurrence_eq 1 1 240000000000000000000000000000000000000000000000000000000000000 um_7_e_3 ud_7_e_2 um_7_e_2 ue2_7_e_1 ud_7_e_0 rfl
  rw [ud_7_e_2_eq, um_7_e_2_eq, ue2_7_e_1_eq, um_7_e_1_eq] at h; exact h
private def um_7_e_4 : ScaledIPoly := ⟨[128981515640190975870735467619571863727898451609320221911579560892892474969139472486155600617002738858118614572617455946118810573950317864458938022583, -2531643810406215139216243764470450758952808427765685827124765720961752099024181746531959657874892134851028076629014391821759823890694115608792278070160, 22634888763932356916565487448026988851284699801153674807022782431213609243749888266359196976448575121795110839468317263602326394913461324466953385887396, -122586392852593947707821610172913538337072398366211675519445969742736957078957819869076859979141030412242230973111492837274334989852608658279336852193920, 446870696756628543351149570764525349887793021945989400909875789989783540347212001626493907570244977860215466752089897969339880206467341996204571831387278, -1132980281509623108233151304025524208545888517941146293068686406328230345510644970470667853103655584904560401840991400817526635539112488488870779935734560, 1892906244480355022357934589033960467443187929963831510889636481733461651908537301866594590400703501088857128630012172977099888906347123807576444755250660, -1238311524610447547594899758970607127393790347594163068989725591237998252483675498848430902418120236451274641202012014572072741800586325687106272751547200, -4362745534525187516157373615400028857816364571335366129081526650312309336803389916221930200698006165720407176289238830595511706556652107986774103016613415, 21231297600031554602192518166351287862993945425060835263773247397071812358667825671558527727475368881651897567976095747192289487405982227765865955152230800, -59385462221790043756696344979702442493130339682977087185559872447231714934209323681333194190407200106386912704663180182192026042359972060501608702143996264, 133264399483270634083882454923126647263387498688970647766124113158996334523601343146859070838338277782751046698459270087155774642337840481538377840657993280, -260428176838034068844527181272525850027372955511813904890141939626231079414556063750040479563594668539024256162539439723055728281611796189585426224769444508, 457225300216076323809106788401118344402896181372253922073989431452263392845082227122849776132455433728599277285484252371575876264049945686736271495565988160, -734265342195260865410698567361812501482867506828518535437213516597570180440764571105096754118836855082597699944213829120263691877120049226621782932384560664, 1095017847388995661525707480011703292999699376082864932491842971121170832433977933166527782916564672776117985460213958359442603891722838021578504723084625280, -1534255664887970023333758078698315741839791868757346426169648098074284774955093647774128447437153496141846852174693880016318643130852155078186307441185432615, 2029381400335448283820682236550353379051675568212477395116363559287373181815949102977567975245766583072879830129584703451769418146240221293433824206171526800, -2527517715195236403149093793862635685653964581968158190335943561675247957668830514640075049812953953762222245015766177842227900647001683486754162279507713740, 2943778025712321548033757562717207035611331508730518693382406148227314443661398893211805099916588765436924647603527178225574735827874004680630948434632524800, -3180861073877028660843881867979703936986343880106878268491848998556280501481966742639095070334326169278610910290085885255238849868031005390619371414221401522, 3160815750828039309555542324917532962019365102833529617867761282423650191818213992140857586703729310217658513849447273945695610504189400357429079486118729440, -2851487288430480531129835579615058119499434544220586801894203498633134215768507766395661445529906383640074984015271795793453661868938417328168301652235046604, 2279470536464311978763221292768803169878971147948654879931018245419311686913694956546516565484041561582726217017291234788147012970023271650522926702003526080, -1529327377115766785094008670471607899510303757635349219814426443093547727227462782069247187388677586798538434832854463354221161646355392284787471239489580617, 726979955809239775632597622911756477321161352034116079540019974117045738902798211422975222895440778385095549636693723513442089043729809423664935496114025840, -7459951856106119188793082712550054464697395408194320730007769027046913163065289379573227300873831893204065781873407083078156315544125147214846944238783600, -521872197206815292645954035798622994659989640424798793787157717690999519873348350388088307484402430123133133361210728380717859465080852230021021123641432000, 807336210535022678323787098774931197696168255748073123042868669713135218633755374923366586482646127094164107177150220406000501988659093920827290195888100000, -857236215692633555209328664911260093773199522107056365938886622892379862346603325940217973635194794299768812836617106424470532871494925251752504934735200000, 732983970442412618360279428613167427060836160050256357444154163270751092163934322365834607708464516883694805804002234041223848794625452200148580366644000000, -524540402562371235792888717969473348781305796757734369085611995314217958194700932956022274846093839156113316173011322655797518611329233115231358834960000000, 316452489929040187755996708194647732392327855446627036192217829059481871633327359595646228254649522482506306500538483632253220904693331374043912450300000000, -160131167898347209329063881899044016841514062477395641844628576387289619824805498054322668709203549777264673829556855273600000000000000000000000000000000000, 67148842876575271942451087553539090562992825443827577450497428917429112824156597555188369644705689939088788044909134864000000000000000000000000000000000000, -22912012433834309594072233601693182007426814370140272791719730994101817696195255974433043200000000000000000000000000000000000000000000000000000000000000000, 6196388003379676088841228662580892325473106110498958764420634822848283281765954926514576000000000000000000000000000000000000000000000000000000000000000000, -1277277612676986588910197072458694335114949128039465870400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 188442164430010386349716685167839963280099488424377624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, -17713974729098774016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 796793370863817960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000], 1316221775410483708326567, 1048576000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem um_7_e_4_eq : um_7_e_4.toRealPoly = upperMinor schedN10P3 7 0 4 := by
  have h := ScaledIPoly.recurrence_eq 7 1 180000000000000000000000000000000000000000000000000000000000000 um_7_e_4 ud_7_e_3 um_7_e_3 ue2_7_e_2 um_7_e_2 rfl
  rw [ud_7_e_3_eq, um_7_e_3_eq, ue2_7_e_2_eq, um_7_e_2_eq] at h; exact h
theorem upper_7_e_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 7 0 1).eval r := by
  intro r hr
  rw [← um_7_e_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ud_7_e_0
    [(7, 10, 10, 90000, [27466904838978741787839735283952, 119454056107124697534467455839512, 193129998399173591718316197673951, 137143847832888057984588968965174, 35934400701860422012900491846783])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_7_e_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 7 0 2).eval r := by
  intro r hr
  rw [← um_7_e_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_7_e_2
    [(7, 10, 10, 900000000, [29504564401997024686971616183585835614853121986519822585620665394422016, 361117184429919018393494914836041832195785988421988588658955259327354112, 2034081545277181078465760651412226441216916238693266736336061698539457632, 6976819575099122403627029275843244550850034500369779855493773132766306320, 16238424571449046087405813417027857137317709222285277027240470732676690561, 27030987843385615109651698330873954924699038067433121515451323056773823980, 33010813015738001405291734395834324092967009398734547771069487836198663718, 29806605424128020772696462100861315126794724470600239241678990417403524996, 19751696928012432147895981624420208503730325160482513634518810728904586401, 9367800431852998628310067742644082825481614010771622366304538778491802120, 3017915753768657667224992329110226579156750813925891952537573962690207200, 592755912932139138985981181313213574010245057924439431718852822324456000, 53650014028221502693479512383424244027878139413174055018407842683240000])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_7_e_3_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 7 0 3).eval r := by
  intro r hr
  rw [← um_7_e_3_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_7_e_3
    [(7, 10, 10, 9000000000000, [133327017717496468275255626932453629801550861132085026238251552647842197157653363736345885895413893413123587421728768, 3175989639645727155766059822089337672631426365244725629196433455994633013200714176762126956483826507836537161128904704, 36376007516849211716795182562569433239111457321128554844088241117060916798047785703201350683326668263628288587103815936, 266650156088378974415801254745175905658927451098322717316777710122665503086844985939957159103244417882891768514717016320, 1404764655065907824636161295986474932173517944900620623381480097543823278549392261621748522984457634919827474763105553040, 5661406814998845659466912169592215884927505951463394136962477810108456888502062117014271110257643771296043332116187812424, 18139253320293002462094083618851110285378770532701331090522160707324962882236510494301770530066872352352587286731825137767, 47400699633462145092955178806253396812793061638656703238364525140066673793859642998750817859294128942877898029496643298218, 102823503902730996481607433348445572556407057550225687274734360711288681476778726436484978235769980548244548732692487305865, 187469200475670651154965734603018541185365844106024116233248926270092369333522102495167671538123607517968416512725118329180, 289761331090223304663293761900892485323361891329644159345449993235547326454385148705023109897309348559658409343667626862761, 381853516529695533561337785657302564521881950967693364191578975622252984204941567253759240151352741669479425637645174334378, 430446675939406789708317502832703166764981180383503783975177170996259761837751498335737985819107431259704724994428803510807, 415518306609824770975526667201776997053790839458962203113854408745078815927921875288598981255606339722932005283084001665320, 343153716779080923444196922000528220379817706523914084628160126493575122347350173729854762767799884289564574626515270165600, 241688768733726937083665293374193738598221954249499479241587455620684357258795166463867540325611040104562169542539096920000, 144371967290082241801310608896149738911583177855586079965810484531047201989076041262526448657121830021423846713021835400000, 72525021185241640041425955038015957124266281840301083042501330641531037122481678828621045677412896926756085998752003200000, 30265492610428741761715647077919615178925724338329815534903950841625919069931571191966869468278090173031654186391552000000, 10309920390868330987484531503349259471721784002189620292550864241599990026841184512795904810272358466202209703976960000000, 2794989049354314606511232744659765446894837433401728361067300929816713636848371501507113784169748317388003735944000000000, 580327467620020593561017025780297369361199163226841703969512252197697919298450807537936076114816335192859478080000000000, 86711457839953201255686357806221583370063931522304177085480128812605472975340944387971267439255108920685167360000000000, 8304467216335985395089638800248783114796437877823598626690835470904721324679228808605830058746333469247577600000000000, 383025012489071825181882943188840263935861446340620028306157150120128710475392559037273547927687761185728000000000000])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_7_e_4_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 7 0 4).eval r := by
  intro r hr
  rw [← um_7_e_4_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_7_e_4
    [(7, 10, 10, 810000000000000000, [40002395531855199246223099320573294062552308900998026501036716586853492335094448404725179934291945339758967907171897311431584915288166888495280275972808519763981959168, 1570487556922602015505148995763618951262776130619407173879488201421923023916814056744966635755822996081933427622539367627304397439951015347687122363861687136565305147392, 30114941180756375290030104104077316634726708887766300221904932973125038776232419354920144953859726469598055928307712281761678912889565100970008205999791695527552514801664, 375889884768319103168019938025969768680549820952420610853079763381409210864675674890301857184827562146934478872736842166982833161986133399322416586121675247272649061638144, 3433944991179253351925144537052197110918460132202091839641054552286986486754573267655216627734058450364023552277262810720358424439463556078291315065600048541208613693721088, 24476877181449327318715119225304911798798372626727819798756915887366941150849487759830615295327188127143581683214042716968356824394758497768183547984087241971162560846397952, 141710066921525649673148932995481031175381056174970746131549780277707155339636273673630629700684894172195500312578827052869229815359519459101097010653408070680214192515152960, 684952322366136877572676569122891221589999360028810359173989098789864208810598053175267998080493420031258085714502191220396888256186477655928001297002499714268055760576423392, 2819436202062708275463175667236857070764714682209395111247737952901649961225251790457656086722680107873811511801550514544738031717620424526901948231531130736268447647795744087, 10032080433187444012019154057537014535460054075003393619488206394230271344151634053936941227469194227047612165038936517735702979198504085686188950060359629948674072887730169224, 31214580217484962091894477149437250894368566356439668587899877660524358807588609331465123078100060216912074770855061116060069245169306741827858823001101765374633477225160125060, 85705998782024320100252378664708221179824726112436996572677305023576831817122022425569762454277344919727462306308160143215953442392950823839781423980541080344238944746116422536, 209173768554744807787901624599364411111248298184056245045327569953738922577349876859067251843129367593788015398469918535639694898179815756036442004734105646907335058066738225098, 456442664056702635304789122634084298376272773031738883816090848429119312415634693200934509592232988987164381095367791320625257971885481495697425351137211595970786724019906959208, 894746244928403900396165275412852107220898505666761699367968790863854985464710246475762826104259978259772365129950680622417865718544764105025165783536001698656396326034898633796, 1581611359906967510825687350767726015745194953534225544041076451850866885839578338388333217455142514541436594080662726490212888319476384265299188121473001273192008530670874147416, 2528725953151166468957048940995528435592689530655967560564306870008099147895471273547673042678812055516590723864835177427228094243987106196090367221341825246070821263024306393303, 3665495540117104570558120782663538571352307678751351923398562624820553413229185994244057977544485391275271569475503609052374222348905288298889533502842151693963529980211569876560, 4825742455476647778820892336223095146276256963104031203418689399262214896428617304341504966647864422287702609798766846193515490661239878648904962786416635227487676896656253913600, 5777450507200889735618660782084948670706526142138844331213006724341228449430803930516413604180333608995136389587526066943654709247728206048062655615163309814176313559474792208000, 6294677942707787887051919481455700308156803274414901226120660522467848568973150825134536697577176552704376831542840071648770964944140875365545719622625592677519657780187330320000, 6243010041051079854897688226942448153878973550282923170476946543465011055914758608392164074465986850492135166222152232647523669813879422632238981616459586924603765432212201600000, 5635239490189882979265574369095417616644245544806257004582642446929548861016378560807479443469550865713971496752176652884936634654363456968267784492829560091340282516179712000000, 4626332536311309582612111604563789649100085346249538739482874252495980150330097681100092984631364308894975382736264086122990489105897044991318349787222364094735593140539520000000, 3450329290775837881507218462082902670251908065573555084683756745263663040851186979107344155493432281933763626472455043461251994388401353724626103055916989979667072133697600000000, 2333703852349995340623622802749861882248249767567284431163307435028783797249813815029426990579353348956267664438317927100182444362217887270893502011604473322266753051904000000000, 1428236938866412695148246091988939825047698418530337637056149753499456894029823521487338131144934535260658300306592692261310942836649918314363572765461694133879148994560000000000, 788576683130322854283770393488439840955793444742090371580377229097413574808263016146220019575574978540391052369179685537887454277040957583841842039164541029839539251200000000000, 391347090179943831955911701699955630623198824565182843402590685359345244026095760295044052822727698173064566941320025952706342781870215308363177676598714995179014912000000000000, 173756718025417767314135857805098028403020526621674266916423802899095549264287872184815659197874252381955040570450512310499912756706628606567341239426389444045711360000000000000, 68624923476285529271340225698218794405550431823899098615880315943551818192378126250011859072180982921421626459361903523490401222906930025811482154099377349885542400000000000000, 23937018375332029904236066733095424137004331282700798270787400683361517834969012890327996113786820955178099021338619298218585056273915922104318232970730831976448000000000000000, 7308043977015718904464358484267505601606271475870011720499419868507898936587817289054728799543389860858174580755760218143596800369720455964278849584948567554560000000000000000, 1930684357557812743246846014052040359361256466416567229279117510883320716312795149073985617412861176551632353070514342395162669447653729186295171910063381913600000000000000000, 434876453089428682922654594230615721855132468741601055750936284983399601267627565261448319634855813152141929221850241270581634266945200496474421600906805248000000000000000000, 81882462613149749720410642117006526912216854084383764617014326806882614687985813745868839390233622845206530772216814479151392647042125437080481094508421120000000000000000000, 12540367341911781879661462234910216953662028227954155009325924776507409682833090202874281568358456268520195649398832340498750356270570704472473517168435200000000000000000000, 1500834898501193339218068944697366106409085299930313491166826607595751423172670209160216613212405350875843373513180675497042459923434574064304007716864000000000000000000000, 131688698972239397259016628656164489774352595929891188941933668067377132886643702867026281926310214059040674289465587720967571402423086834883198320640000000000000000000000, 7535371408506901894863676336933763384570745904052455445566733632368980324805296261622819355675275282707576882779196027891559731231583866183799603200000000000000000000000, 211030686365403820937071632732053001699564206646929563316697109508800073713680845357198343361223037029306821991222628091849286189948478677741568000000000000000000000000])]
    rfl rfl rfl r (by simpa using hr)

private def lg_7_o_0 : ScaledIPoly := ⟨[31, -50, 31], 1, 2⟩
private theorem lg_7_o_0_eq : lg_7_o_0.toRealPoly = Polynomial.C ((6 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((56 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 3 28 lg_7_o_0 (ScaledIPoly.ofNat 6) cSq_s (ScaledIPoly.ofNat 56) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_7_o_0 : ScaledIPoly := ⟨[1], 192242419741169, 100000000000000⟩
private theorem lsh_7_o_0_eq : lsh_7_o_0.toRealPoly = schedN10P3.t1 ^ 1 * schedN10P3.t2 ^ 6 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_7_o_0 t1Pow1_s t2Pow6_s rfl
  simpa [t1Pow1_s_eq, t2Pow6_s_eq] using h
private def ld_7_o_0 : ScaledIPoly := ⟨[26962909185435451, -51922424197411690, 31000000000000000], 1, 2000000000000000⟩
private theorem ld_7_o_0_eq : ld_7_o_0.toRealPoly = lowerDiag schedN10P3 7 1 := by
  have h := ScaledIPoly.recurrence_eq 1 1000000000000000 192242419741169 ld_7_o_0 lg_7_o_0 ScaledIPoly.one mu_s lsh_7_o_0 rfl
  rw [lg_7_o_0_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_7_o_0_eq] at h; exact h
private def lg_7_o_1 : ScaledIPoly := ⟨[5, -2, 5], 5, 2⟩
private theorem lg_7_o_1_eq : lg_7_o_1.toRealPoly = Polynomial.C ((20 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((30 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 2 3 lg_7_o_1 (ScaledIPoly.ofNat 20) cSq_s (ScaledIPoly.ofNat 30) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_7_o_1 : ScaledIPoly := ⟨[1], 469706453210561, 100000000000000⟩
private theorem lsh_7_o_1_eq : lsh_7_o_1.toRealPoly = schedN10P3.t1 ^ 3 * schedN10P3.t2 ^ 4 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_7_o_1 t1Pow3_s t2Pow4_s rfl
  simpa [t1Pow3_s_eq, t2Pow4_s_eq] using h
private def ld_7_o_1 : ScaledIPoly := ⟨[15136164482578219, -14697064532105610, 25000000000000000], 1, 2000000000000000⟩
private theorem ld_7_o_1_eq : ld_7_o_1.toRealPoly = lowerDiag schedN10P3 7 3 := by
  have h := ScaledIPoly.recurrence_eq 1 5000000000000000 469706453210561 ld_7_o_1 lg_7_o_1 ScaledIPoly.one mu_s lsh_7_o_1 rfl
  rw [lg_7_o_1_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_7_o_1_eq] at h; exact h
private def lg_7_o_2 : ScaledIPoly := ⟨[9, 10, 9], 3, 2⟩
private theorem lg_7_o_2_eq : lg_7_o_2.toRealPoly = Polynomial.C ((42 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((12 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 7 2 lg_7_o_2 (ScaledIPoly.ofNat 42) cSq_s (ScaledIPoly.ofNat 12) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_7_o_2 : ScaledIPoly := ⟨[1], 1147635118641809, 100000000000000⟩
private theorem lsh_7_o_2_eq : lsh_7_o_2.toRealPoly = schedN10P3.t1 ^ 5 * schedN10P3.t2 ^ 2 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_7_o_2 t1Pow5_s t2Pow2_s rfl
  simpa [t1Pow5_s_eq, t2Pow2_s_eq] using h
private def ld_7_o_2 : ScaledIPoly := ⟨[2899662508522011, 18523648813581910, 27000000000000000], 1, 2000000000000000⟩
private theorem ld_7_o_2_eq : ld_7_o_2.toRealPoly = lowerDiag schedN10P3 7 5 := by
  have h := ScaledIPoly.recurrence_eq 1 3000000000000000 1147635118641809 ld_7_o_2 lg_7_o_2 ScaledIPoly.one mu_s lsh_7_o_2 rfl
  rw [lg_7_o_2_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_7_o_2_eq] at h; exact h
private def lg_7_o_3 : ScaledIPoly := ⟨[37, 70, 37], 1, 2⟩
private theorem lg_7_o_3_eq : lg_7_o_3.toRealPoly = Polynomial.C ((72 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((2 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 36 1 lg_7_o_3 (ScaledIPoly.ofNat 72) cSq_s (ScaledIPoly.ofNat 2) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_7_o_3 : ScaledIPoly := ⟨[1], 2804020163098721, 100000000000000⟩
private theorem lsh_7_o_3_eq : lsh_7_o_3.toRealPoly = schedN10P3.t1 ^ 7 * schedN10P3.t2 ^ 0 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_7_o_3 t1Pow7_s t2Pow0_s rfl
  simpa [t1Pow7_s_eq, t2Pow0_s_eq] using h
private def ld_7_o_3 : ScaledIPoly := ⟨[-21884423425073141, 41959798369012790, 37000000000000000], 1, 2000000000000000⟩
private theorem ld_7_o_3_eq : ld_7_o_3.toRealPoly = lowerDiag schedN10P3 7 7 := by
  have h := ScaledIPoly.recurrence_eq 1 1000000000000000 2804020163098721 ld_7_o_3 lg_7_o_3 ScaledIPoly.one mu_s lsh_7_o_3 rfl
  rw [lg_7_o_3_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_7_o_3_eq] at h; exact h
private def le2_7_o_0 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 45, 4⟩
private theorem le2_7_o_0_eq : le2_7_o_0.toRealPoly = lowerOffSq 7 1 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_7_o_0 (ScaledIPoly.ofNat 180) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private def le2_7_o_1 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 15, 1⟩
private theorem le2_7_o_1_eq : le2_7_o_1.toRealPoly = lowerOffSq 7 3 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_7_o_1 (ScaledIPoly.ofNat 240) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private def le2_7_o_2 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 21, 4⟩
private theorem le2_7_o_2_eq : le2_7_o_2.toRealPoly = lowerOffSq 7 5 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_7_o_2 (ScaledIPoly.ofNat 84) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private theorem lm_7_o_0_eq : ScaledIPoly.one.toRealPoly = lowerMinor schedN10P3 7 1 0 := ScaledIPoly.one_toRealPoly
private theorem lm_7_o_1_eq : ld_7_o_0.toRealPoly = lowerMinor schedN10P3 7 1 1 := ld_7_o_0_eq
private def lm_7_o_2 : ScaledIPoly := ⟨[363115028359570091516144683041769, -1182181969257870641413195539960220, 1996401047688532506520667728580900, -1753669605430566160000000000000000, 730000000000000000000000000000000], 1, 4000000000000000000000000000000⟩
private theorem lm_7_o_2_eq : lm_7_o_2.toRealPoly = lowerMinor schedN10P3 7 1 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 45000000000000000000000000000000 lm_7_o_2 ld_7_o_1 ld_7_o_0 le2_7_o_0 ScaledIPoly.one rfl
  rw [ld_7_o_1_eq, lm_7_o_1_eq, le2_7_o_0_eq, lm_7_o_0_eq] at h; exact h
private def lm_7_o_3 : ScaledIPoly := ⟨[-80694788158710697651928406119686404366290160363, 916233140229063636326003815032410850905299770910, -704254213480619119787692141026442404330809632900, -893431740343449077448329807044180540369969783000, 3662492494519536508908565691074100000000000000000, -4387352894409398660000000000000000000000000000000, 2550000000000000000000000000000000000000000000000], 7, 8000000000000000000000000000000000000000000000⟩
private theorem lm_7_o_3_eq : lm_7_o_3.toRealPoly = lowerMinor schedN10P3 7 1 3 := by
  have h := ScaledIPoly.recurrence_eq 7 1 60000000000000000000000000000000 lm_7_o_3 ld_7_o_2 lm_7_o_2 le2_7_o_1 ld_7_o_0 rfl
  rw [ld_7_o_2_eq, lm_7_o_2_eq, le2_7_o_1_eq, lm_7_o_1_eq] at h; exact h
private def lm_7_o_4 : ScaledIPoly := ⟨[676613827183092832444236717320231196919662649096798531894110183, -19890625129653334123317173724507074777845817463688002796392171080, 47060935094940180198198944521080728419832934905585140859719877800, 22070416898121402835340058737957403835918762048842266939593612000, -134998096920235643018522002941396760301232798991814015840524570000, 209659688937020522775911485613046359599642855768000000000000000000, -105994703402902285595603354364862400000000000000000000000000000000, -50073562435873437440000000000000000000000000000000000000000000000, 92160000000000000000000000000000000000000000000000000000000000000], 7, 16000000000000000000000000000000000000000000000000000000000000⟩
private theorem lm_7_o_4_eq : lm_7_o_4.toRealPoly = lowerMinor schedN10P3 7 1 4 := by
  have h := ScaledIPoly.recurrence_eq 1 1 3000000000000000000000000000000 lm_7_o_4 ld_7_o_3 lm_7_o_3 le2_7_o_2 lm_7_o_2 rfl
  rw [ld_7_o_3_eq, lm_7_o_3_eq, le2_7_o_2_eq, lm_7_o_2_eq] at h; exact h
theorem lower_7_o_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 7 1 1).eval r := by
  intro r hr
  rw [← lm_7_o_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ld_7_o_0
    [(7, 10, 10, 100, [5807212247247268, 9057697235271029, 6040484988023761])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_7_o_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 7 1 2).eval r := by
  intro r hr
  rw [← lm_7_o_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_7_o_2
    [(7, 10, 10, 10000, [87588488583757377842034992074256, 361287507591972295122861752312936, 599722130138963539663235400065553, 473774612490414419006025511489322, 153664501359665796623616871662449])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_7_o_3_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 7 1 3).eval r := by
  intro r hr
  rw [← lm_7_o_3_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_7_o_3
    [(7, 10, 10, 1000000, [351123755429080528518274613910781897798423323584, 2390640373312577488209670322282924773940033152656, 6895367982534199910770812258387372324204118753572, 10842169293258675723616420750390888598794620775267, 9850946370909496454258132097113651333583131477169, 4925761490657946272067747048654193684689249821049, 1062991998356422590346619151916201501838230194647])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_7_o_4_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 7 1 4).eval r := by
  intro r hr
  rw [← lm_7_o_4_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_7_o_4
    [(7, 10, 10, 100000000, [8926544836137846962959517515697868305851843641998027952652990208, 88665518321247768072639899360799322488854965060577572743789488896, 385184220091279574884299929557825314149610294579179689069797876896, 959570082498649181144453946063948212231240101944482673757600816240, 1504739266791248162138929535172679322164550702504260228559650475543, 1526011238829086536782914543534237704355214281126998717374486617980, 980233904041054340985699714130653065159087873408750427239892550634, 365501716361736937436332501976508818677026964918151596640407829068, 60670666868600498464452194558638487973235598916022187694290858903])]
    rfl rfl rfl r (by simpa using hr)

private def ug2_7_o_0 : ScaledIPoly := ⟨[31, 0, -50, 0, 31], 1, 2⟩
private theorem ug2_7_o_0_eq : ug2_7_o_0.toRealPoly = Polynomial.C ((6 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((56 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 3 28 ug2_7_o_0 (ScaledIPoly.ofNat 6) c2Sq_s (ScaledIPoly.ofNat 56) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_7_o_0 : ScaledIPoly := ⟨[1061447, -1760000, 1061447], 1809246982781139495256892103, 200000000000000000000000000000000⟩
private theorem udw_7_o_0_eq : udw_7_o_0.toRealPoly = (detDPoly schedN10P3) ^ 1 * (schedN10P3.t1 * schedN10P3.t2) ^ 6 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_7_o_0 detDPow1_s w2Pow6_s rfl
  simpa [detDPow1_s_eq, w2Pow6_s_eq] using h
private def ud_7_o_0 : ScaledIPoly := ⟨[3844541654255777570752604336268863, 4042013452184706693869269117216060, 179560143237282197054898504863163, -11989093798551745266206864623743940, 5817379059921945027381542933394300, 10912000000000000000000000000000000, -5890000000000000000000000000000000], 87, 80000000000000000000000000000000000⟩
private theorem ud_7_o_0_eq : ud_7_o_0.toRealPoly = upperDiag schedN10P3 7 1 := by
  have h := ScaledIPoly.recurrence_eq 1 20795942330817695347780369 2000000000000000000000000000000 ud_7_o_0 mu2_s udw_7_o_0 quadPow1_s ug2_7_o_0 rfl
  rw [mu2_s_eq, udw_7_o_0_eq, quadPow1_s_eq, ug2_7_o_0_eq] at h; exact h
private def ug2_7_o_1 : ScaledIPoly := ⟨[5, 0, -2, 0, 5], 5, 2⟩
private theorem ug2_7_o_1_eq : ug2_7_o_1.toRealPoly = Polynomial.C ((20 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((30 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 2 3 ug2_7_o_1 (ScaledIPoly.ofNat 20) c2Sq_s (ScaledIPoly.ofNat 30) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_7_o_1 : ScaledIPoly := ⟨[1195900208942361623, -5948816194511520000, 13451515308427084869, -17349408389023040000, 13451515308427084869, -5948816194511520000, 1195900208942361623], 49797800477920762079463, 80000000000000000000000000000000000000000⟩
private theorem udw_7_o_1_eq : udw_7_o_1.toRealPoly = (detDPoly schedN10P3) ^ 3 * (schedN10P3.t1 * schedN10P3.t2) ^ 4 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_7_o_1 detDPow3_s w2Pow4_s rfl
  simpa [detDPow3_s_eq, w2Pow4_s_eq] using h
private def ud_7_o_1 : ScaledIPoly := ⟨[-2985923044892393181775348680439586497, 77852838279480326415280842412965292860, -284163620230112615195145027289167061191, 457462889756526715098339334584386598580, -385594335264721988027363801376937264591, 274525676345953169983459040617877318580, -432214055137685764354781772990531691597, 646801867295188701433147812446456012860, -543823025066869023397227970222321901700, 238260000000000000000000000000000000000, -42868750000000000000000000000000000000], 658503, 32000000000000000000000000000000000000000000⟩
private theorem ud_7_o_1_eq : ud_7_o_1.toRealPoly = upperDiag schedN10P3 7 3 := by
  have h := ScaledIPoly.recurrence_eq 1 75622738966900321 10000000000000000000000000000000 ud_7_o_1 mu2_s udw_7_o_1 quadPow3_s ug2_7_o_1 rfl
  rw [mu2_s_eq, udw_7_o_1_eq, quadPow3_s_eq, ug2_7_o_1_eq] at h; exact h
private def ug2_7_o_2 : ScaledIPoly := ⟨[9, 0, 10, 0, 9], 3, 2⟩
private theorem ug2_7_o_2_eq : ug2_7_o_2.toRealPoly = Polynomial.C ((42 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((12 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 7 2 ug2_7_o_2 (ScaledIPoly.ofNat 42) c2Sq_s (ScaledIPoly.ofNat 12) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_7_o_2 : ScaledIPoly := ⟨[1347384570071218051209227212007, -11170585263914937675306632800000, 43781127722554683890094136060035, -106105851202722698541226531200000, 175530047580181561414236272120070, -206757953215215521731839796800000, 175530047580181561414236272120070, -106105851202722698541226531200000, 43781127722554683890094136060035, -11170585263914937675306632800000, 1347384570071218051209227212007], 1370637041840950023, 32000000000000000000000000000000000000000000000000⟩
private theorem udw_7_o_2_eq : udw_7_o_2.toRealPoly = (detDPoly schedN10P3) ^ 5 * (schedN10P3.t1 * schedN10P3.t2) ^ 2 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_7_o_2 detDPow5_s w2Pow2_s rfl
  simpa [detDPow5_s_eq, w2Pow2_s_eq] using h
private def ud_7_o_2 : ScaledIPoly := ⟨[-254440085256816726024438127683534310302657, 2671461815264520041825515656126161097273660, -12838476911095551625023261133618108771590985, 38233621552153107443029315761054548173568300, -80251957018219792648929311176797358339415070, 128356497334027549759840828975234341721536600, -165803881452126551255582207410101879847803570, 180801339121255205939463905372477347095936600, -170156348859013701754659855889649562568290285, 136859228028771313634632576582839056235168300, -90410784391334416581965623754193580954691157, 46200392224892020517908100080667663784473660, -16857770491982838259869487103783114356077700, 3870533700000000000000000000000000000000000, -417841706250000000000000000000000000000000], 4984209207, 12800000000000000000000000000000000000000000000000000⟩
private theorem ud_7_o_2_eq : ud_7_o_2.toRealPoly = upperDiag schedN10P3 7 5 := by
  have h := ScaledIPoly.recurrence_eq 1 274995889 6000000000000000000000000000000 ud_7_o_2 mu2_s udw_7_o_2 quadPow5_s ug2_7_o_2 rfl
  rw [mu2_s_eq, udw_7_o_2_eq, quadPow5_s_eq, ug2_7_o_2_eq] at h; exact h
private def ug2_7_o_3 : ScaledIPoly := ⟨[37, 0, 70, 0, 37], 1, 2⟩
private theorem ug2_7_o_3_eq : ug2_7_o_3.toRealPoly = Polynomial.C ((72 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((2 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 36 1 ug2_7_o_3 (ScaledIPoly.ofNat 72) c2Sq_s (ScaledIPoly.ofNat 2) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_7_o_3 : ScaledIPoly := ⟨[1518057414900493149928295753516525898644663, -17619784456100093181399168948919351669280000, 98273229233608157793437816724786228490512641, -347932741131120935689603794022476110015680000, 871731793901862157611087739874699779871537923, -1632710380985821497307109055549630275039200000, 2355292902909517304619572206274783878452563205, -2657105324956951069597808860952147033385600000, 2355292902909517304619572206274783878452563205, -1632710380985821497307109055549630275039200000, 871731793901862157611087739874699779871537923, -347932741131120935689603794022476110015680000, 98273229233608157793437816724786228490512641, -17619784456100093181399168948919351669280000, 1518057414900493149928295753516525898644663], 37725479487783, 12800000000000000000000000000000000000000000000000000000000⟩
private theorem udw_7_o_3_eq : udw_7_o_3.toRealPoly = (detDPoly schedN10P3) ^ 7 * (schedN10P3.t1 * schedN10P3.t2) ^ 0 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_7_o_3 detDPow7_s w2Pow0_s rfl
  simpa [detDPow7_s_eq, w2Pow0_s_eq] using h
private def ud_7_o_3 : ScaledIPoly := ⟨[-4498232671122632520881621572699212078697703617, 59884116653618066029972850710003506791278278460, -382333243213819542234288744207563748346917059019, 1565055190226081084315988692965606316282172429220, -4631733063790558765703800118532218740434186111857, 10588957512964916332315261377847739345252190727660, -19488565823384222641770645686376195047131729834295, 29657256780654671120516875713400549359723106946100, -37952846499732724647431891158005243675779115306095, 41236445687505630720668004347042807574319229346100, -38176851072337226146900538889418623724747859455457, 30052506224338647047826830672028498915525211047660, -19944304890736324339641618742326339261455115733019, 10976359868873856791611286470115689170878294829220, -4876765879777800105877725490858766716930744039517, 1677856356901048197804829967321585005710502758460, -418271427834278700685007170424648347410135533700, 67016857484500000000000000000000000000000000000, -5167695991093750000000000000000000000000000000], 37725479487783, 5120000000000000000000000000000000000000000000000000000000000⟩
private theorem ud_7_o_3_eq : ud_7_o_3.toRealPoly = upperDiag schedN10P3 7 7 := by
  have h := ScaledIPoly.recurrence_eq 1 1 2000000000000000000000000000000 ud_7_o_3 mu2_s udw_7_o_3 quadPow7_s ug2_7_o_3 rfl
  rw [mu2_s_eq, udw_7_o_3_eq, quadPow7_s_eq, ug2_7_o_3_eq] at h; exact h
private def uc2e_7_o_0 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 45, 4⟩
private theorem uc2e_7_o_0_eq : uc2e_7_o_0.toRealPoly = Polynomial.C ((180 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_7_o_0 (ScaledIPoly.ofNat 180) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_7_o_0 : ScaledIPoly := ⟨[81450625, -603592000, 2003152900, -3882450880, 4640015876, -2675266880, -2003152900, 7161309760, -9442933002, 7161309760, -2003152900, -2675266880, 4640015876, -3882450880, 2003152900, -603592000, 81450625], 515607849, 128000000000000000⟩
private theorem ue2_7_o_0_eq : ue2_7_o_0.toRealPoly = upperOffSq schedN10P3 7 1 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_7_o_0 quadPow4_s uc2e_7_o_0 rfl
  rw [quadPow4_s_eq, uc2e_7_o_0_eq] at h; exact h
private def uc2e_7_o_1 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 15, 1⟩
private theorem uc2e_7_o_1_eq : uc2e_7_o_1.toRealPoly = Polynomial.C ((240 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_7_o_1 (ScaledIPoly.ofNat 240) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_7_o_1 : ScaledIPoly := ⟨[6634204312890625, -98325891290000000, 690639413815125000, -3050630231849200000, 9468586918746356250, -21788094505427888000, 37947249441268700200, -49263704681595845760, 43024944235128865551, -11493798460568469760, -38637888855083825200, 85694553770731403520, -105000330716376224852, 85694553770731403520, -38637888855083825200, -11493798460568469760, 43024944235128865551, -49263704681595845760, 37947249441268700200, -21788094505427888000, 9468586918746356250, -3050630231849200000, 690639413815125000, -98325891290000000, 6634204312890625], 9846350146311363, 5120000000000000000000000000000000⟩
private theorem ue2_7_o_1_eq : ue2_7_o_1.toRealPoly = upperOffSq schedN10P3 7 3 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_7_o_1 quadPow8_s uc2e_7_o_1 rfl
  rw [quadPow8_s_eq, uc2e_7_o_1_eq] at h; exact h
private def uc2e_7_o_2 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 21, 4⟩
private theorem uc2e_7_o_2_eq : uc2e_7_o_2.toRealPoly = Polynomial.C ((84 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_7_o_2 (ScaledIPoly.ofNat 84) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_7_o_2 : ScaledIPoly := ⟨[540360087662636962890625, -12013057948878834375000000, 128891058888948608554687500, -888058930746841418125000000, 4409623646616515247625000000, -16780077705750368822835000000, 50765014733406293710222562500, -124857687962454247895439400000, 252609041811502857290735387500, -420860241877711241783693560000, 568953257286723977566104001900, -593311019393176461590818200640, 394795258907836037503409867776, 46418196994143623737320119360, -619847163079019219884881251900, 1110290901933644416607966041280, -1303628929452086145357466291802, 1110290901933644416607966041280, -619847163079019219884881251900, 46418196994143623737320119360, 394795258907836037503409867776, -593311019393176461590818200640, 568953257286723977566104001900, -420860241877711241783693560000, 252609041811502857290735387500, -124857687962454247895439400000, 50765014733406293710222562500, -16780077705750368822835000000, 4409623646616515247625000000, -888058930746841418125000000, 128891058888948608554687500, -12013057948878834375000000, 540360087662636962890625], 3948665326231451124979701, 16384000000000000000000000000000000000000000000000000⟩
private theorem ue2_7_o_2_eq : ue2_7_o_2.toRealPoly = upperOffSq schedN10P3 7 5 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_7_o_2 quadPow12_s uc2e_7_o_2 rfl
  rw [quadPow12_s_eq, uc2e_7_o_2_eq] at h; exact h
private theorem um_7_o_0_eq : ScaledIPoly.one.toRealPoly = upperMinor schedN10P3 7 1 0 := ScaledIPoly.one_toRealPoly
private theorem um_7_o_1_eq : ud_7_o_0.toRealPoly = upperMinor schedN10P3 7 1 1 := ud_7_o_0_eq
private def um_7_o_2 : ScaledIPoly := ⟨[-26140618022491049677957717543194134279277857106849849045958279536342911, 395885898552857445121405367415040273009596011437975644574634838286676360, -1138900329752004119320135148070871551232583269654160795718085537241174244, 1358760896006928761775451649009188132904717383273964054815820667476581440, -1470344874142529308110383114949716050620161684085805657358002190706377866, 3887719424030482950128727867970133922174898950278531196363881787611082160, -6531234044368505494159679960324314849260004023138802598336562578375827244, 3224714856566766112116482094038311679827829679845256539534904364840521440, 3276847379565265380384393349343268147704140315127691894433633452144186689, -2578222447238019306746504694672294309615844605711153323971056154679259640, -3940988423046192646338839938069552486427819798356894410359096114421842600, 4300414866669573691194997460601111310445113966291291937016735438901396000, 2740596217345315328633925723363168687442299298280713804996582788059690000, -7145012489904668482647160279225953561220800000000000000000000000000000000, 5193059447068829666917110225983529102888000000000000000000000000000000000, -1762488640000000000000000000000000000000000000000000000000000000000000000, 237835825000000000000000000000000000000000000000000000000000000000000000], 57289761, 2560000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem um_7_o_2_eq : um_7_o_2.toRealPoly = upperMinor schedN10P3 7 1 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 180000000000000000000000000000000000000000000000000000000000000 um_7_o_2 ud_7_o_1 ud_7_o_0 ue2_7_o_0 ScaledIPoly.one rfl
  rw [ud_7_o_1_eq, um_7_o_1_eq, ue2_7_o_0_eq, um_7_o_0_eq] at h; exact h
private def um_7_o_3 : ScaledIPoly := ⟨[75701017229740214200175751486768286910886699460795587369085198089596197484626132565877261275937657629620916361, -12324902664472085483342186346582384761839536714432196168823013607008079273735475290288736615916730853584453587540, 162976285888868404815750754471566480624514637785688695693190104749198412966796759420242245761587649456967211728749, -1043162816540288175440675799045259266791630768690819539342057844781513663413401047337711693477906053490647398347860, 4251510554225728112790870555396326253088530359038860181356182623120191650372303378763205192502968170172485177672496, -12553551243201662869195037590582729214840291478584864910932744794680570784801796084557499286982153722209440679011440, 29380319869559657902366699094809372317186027953289612658007382695231900146761465157826291078002247611435589872258324, -58693323523142291025392926121206651197853260452849815280699730609832744354129933536678597447580186794565669765473360, 105292175669929736672284965097520281031603391254407606243977959474590222739204774720136841897931266973387906127907486, -171868798649751478666028316128274883266484936819161305443368029044699509493488865097088758182147873663623895797230040, 251278077291460672932140213849586312210378463728102342213238848876344828188917798348878702125300928254043369237930486, -323364823375095618065111018933491874907299922908520498096909117014649870052114880765784152567431118256729598088710040, 366048704349987428344120797607354287176036473491042860319222390575297722407579949996489125676394370177598957134543324, -369728822181918923557669203929575881060315650167367486504449870586474871483427055921371294300986648326850884927713360, 334603796722530678595640636833064626024549742907223682362523946290136558949080234068694852276328816098711480789534996, -257442521307900869579413262678976007248946435408839177528705960872801388243779970743643021706147789337586364214111440, 135192494165106999851709663721440182903319352839979291809814815649334019620266290552058308558652547068872495413781249, 16145033553086619281195658410028895920699935243389943389193772456951577370211065848761130418116525352287040760192140, -160860577348774415972666468321129787783259567767372591222948539196566902474691314764991411851185982357053264996750139, 268140369827222916518343165358678099166036993636585657207818147854406796262687588704390925061249304187143494844112460, -327765747492016985566573682751339390650491795309437718481712197473777325640592503546776257035766147892565890109968500, 340006441829690848785579820371143640688226445794571210526711739127242743113746456546104008589133435354167080231420000, -305360231774607061351675483351392246669537219172303702761846918229118876836990153607177173253531081550976541308850000, 232535304248896351145861912045767964566556168466814394599433450445686481936937912525609856853905064518145099756600000, -145776751301633486097757710636507299704595094938022027962579087749589210832076088064152287546299764729505982559000000, 73103791800174497007506888955449657758983253117994166257446400444176694512426237320000000000000000000000000000000000, -28449652874837321917028375873835090589915621329891009904321077615088651009695494300000000000000000000000000000000000, 8260061349863437777010029474207721881903948532737500000000000000000000000000000000000000000000000000000000000000000, -1682357306796948654163875181313786619431691925982500000000000000000000000000000000000000000000000000000000000000000, 214375024485022500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, -12857087958382031250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000], 1998809079701206689, 32768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem um_7_o_3_eq : um_7_o_3.toRealPoly = upperMinor schedN10P3 7 1 3 := by
  have h := ScaledIPoly.recurrence_eq 7 1 240000000000000000000000000000000000000000000000000000000000000 um_7_o_3 ud_7_o_2 um_7_o_2 ue2_7_o_1 ud_7_o_0 rfl
  rw [ud_7_o_2_eq, um_7_o_2_eq, ue2_7_o_1_eq, um_7_o_1_eq] at h; exact h
private def um_7_o_4 : ScaledIPoly := ⟨[-171016629185769495391435302665048426523509892394211294759279347332400923092593044650420916821270493207145546542133619676114202726200873567733167841924177737, 53638172004676650606385047151505225057706967844983227732249172790987600914449388892104236608655505067801443248315940059856933679287868510373853657655012016240, -1395228076626332845803499025045790148558615802226608076696493967304969937359047434844380517781333737866191177817192986950713790479697998555500836424203006283392, 18218898763287498642958550889349949341125020820433935863236462096531358499853515827956965606299218409967164459015536072533345831774066622086582036259637231147840, -155975178166331479407326721452403457856172738100911776784296622102242890096467815797576009468721821628761421951649200720544958089027916366947507787652600689062040, 982168832108773711175603704737446951540398555328345857780787631466982025430523018523418255280070664953970280212678165566047623177449647142335486491087837968316800, -4855602225737649244716276974841636491341793687288863225536950269807244187524019132207420226162649685954933327395551526627783213765903493933981120699582963482684720, 19672553561260134805006855202439017727754924906556666975797748619999030705018892714395838883641206617575897445300489656059319394445067869943790459898934703590854400, -67381369099773026634719318261837725745871329940160293388178501015050775667588190965266497442825433351233790250420113548857611821576081400828688254342646126257657340, 199856394994007310118095234319918055438393472543417200136609102744878332459314174976020034556760200818966249974231093629390341862351225876113376394854585861515636800, -523318959848874798798299376497230752023988296280397590993077241359205140308334276722422086009923383319060451648862854842739114016420363911472216619389677117316427216, 1228704907563025997585989908665952436824321652223983700754552887172733021362412491356289215389197379540231759459812182504881170350692036017309041530223708182699896320, -2618808474400917920587991845542627053523316411449988641751663875152972384327081197625873857473957119522732113393463287250118790523500450679483640958438033828457490696, 5113924156614726423769366820324043083817478892098086927607291172440999624957762111535570910022321563221817413755579808531643356106244925463821797031295214755391233920, -9209207839240371606611406004868081832008388626621148412365674138845570164331674574477359039841564985264702422494471609329909758095341229834902892755795066595339228080, 15358122738933838301602229857365347404813934988672221353987394782376404864490102000052664924202557596017730273198411276693209134051811908198222599095085310183045369600, -23778906090969116824930072935826450802542814724931023028863695906346208817043996112497002175872118172867550147945846783588040753221782573497692813370188118670859699190, 34226221392816367229684575386753493521444775499112380551042537184820732376344749822761040743120334504897407836616096220463303265795188575476867565664534565524746928800, -45816519031031834110385022275054901216397885571960057092318615726130479160977261541414450166451883784231363701028774094738837442310024950483207930163929783759892963280, 57007440357263816202389677129361851196439213031449078792934044157923408431453446948805723381613290205705429708011848874657974981095311104020737572497615435173707945600, -65789170229635495590561068810189223128039088791308161825791933517734826961416381356775965931964232431266690643069736601680068263461005578238510211134443372923405341896, 70067410489489741327816771972333574670211611126009772480275741395332872213977419569490304369187853867303953511732384628084065284567307383636684311625328858468642369920, -68146635750714042771490886229163374983454793691143615244919302992534767317771519077089064129640455786156397663908179387539391367753079727447586386428173858660880672016, 59189349994406820763383641865474702070988117875523276300523704340912067680594894499790311241226818518578207242289168297872982293145036356391186867284205031723690840320, -43531804328159526875427113873590068158181963260505410191626283120751830401163556646434761409610921252706690719309341394792264879883206511108799661816680656784705254140, 22763594730428257810434655680905500537696791977791839261089110419585737725949319617716333871079935263580880984884024896284749918626677544615824947571692066260488820800, 478268548971237056674308315400797409507589639619267699012080503403174961200106678873534657768149598402579266932562828324163085723420796682247514334955048629725195280, -22986765183794439481780221000664968290139900851955270827637815263231340316091196124569356242751950612916068694514607337030863499957328648274452946664026385196817945600, 41641125541791793814564076748499654073476142007156576646494076794985967179122124543922735475866094852435656297696105784209337349686509575609922839207835187887802495560, -54080444187538015829358621879191688613489054898406398545160298680456697754004561746501421827217503037270778841416998175342997434215265859363165863543322384161295971200, 59206435897771778030541254877949536685657007452783711959621963447842251911182637265910799005865080098348769704537899848165815241602033255465683691824732044610632404208, -57362773555173341931672137381980203626830737724030994374582433688620238114866778038030010073171808243600226224419572932329427653882660728397985331662766346346680380160, 50132797218341976824478371698493610177227175446881502893868512617645332014619402824668195329917751588711612809618467221060260187234603514341809349756830725221344788663, -39822300271428577192142874967949122150219886498925810144567679292509916367353084369791176237559009341725586508170688094357676791217608972617258700336297660197159375760, 28803585291120409988240083999875518385291996309660261083791770686763027481802253827383776558212450128918546787610610227920981347883997882467591428411631916358425360400, -18942429592177594391461634228625426459244439427745993839685966150227442179734437752300990436834357889671351565955789034155023936349398759621847195561671171333364952000, 11284174038807930411249008946935839155920125681207485951238354668273181687488824202902243072250357960082646826997002536702618525255240457879620023030477269885800100000, -6055787808334271711349728118536789914508324866891449163420893704341743109089421699017570195232699982720018428273892144125721248207122359667363407026984246074767200000, 2907296989627310425637174610482046000657385842770256795379125620421510345894046119798088357793556336108917528219979562573944107292410925634859255670213274658084000000, -1237911093746239367844613817731287604974352757654015200042062484036593552723879130624257371265472409482933152041545762939234086107856517913201610319155030796560000000, 462630803967909698352764403216336510684683485430147016432455208143672556982526475830452228497675893119256070539462465380449481928361083117810552267178356738300000000, -149817538268410552849866757912834679227679435761583910132523349050018799332154168334105951749070413020096046544909089181632545712000000000000000000000000000000000000, 41371025356284184313953789096420868246570064511937426667526723794478954098663454263734006406329268923779087550941478936049714160000000000000000000000000000000000000, -9540753864720727697623805095737888992426300087083036978835434763047043765011152791823776633503200000000000000000000000000000000000000000000000000000000000000000000, 1786208647182322433129987008793924254164405105963356591545978445936797265073012050048523308954000000000000000000000000000000000000000000000000000000000000000000000, -260615560226936393633062492355014104121839978183196264751095000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 27782797173607071316297466814125597863626512030915670185185000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, -1923752417225734440449280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 64899318052714762728225000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000], 75406030936262288544422733380487, 167772160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem um_7_o_4_eq : um_7_o_4.toRealPoly = upperMinor schedN10P3 7 1 4 := by
  have h := ScaledIPoly.recurrence_eq 1 1 12000000000000000000000000000000000000000000000000000000000000 um_7_o_4 ud_7_o_3 um_7_o_3 ue2_7_o_2 um_7_o_2 rfl
  rw [ud_7_o_3_eq, um_7_o_3_eq, ue2_7_o_2_eq, um_7_o_2_eq] at h; exact h
theorem upper_7_o_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 7 1 1).eval r := by
  intro r hr
  rw [← um_7_o_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ud_7_o_0
    [(7, 10, 10, 10000, [518745631035535090778334687806685488, 3166807867384972888849693514792249208, 8127742814813880302240147228033584899, 11264685218553414328218593450437909546, 8915074457132200473508990863710478387, 3822139249148025271744330841120434620, 691640051104796622285145026799844600])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_7_o_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 7 1 2).eval r := by
  intro r hr
  rw [← um_7_o_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_7_o_2
    [(7, 10, 10, 100000000, [1145121904778646058059507224054925117939694348624755559633891088898740826923264, 18115321732977812738561266527709593012210297666548602020123759645614650726915328, 135112296097717003001711668593623925283501520363970018897405384565499913623381088, 630951972511488368536918892761942447238416572178821184598558498024061854137645840, 2065615481638177497845095509929804402377744823032896211884316637604858465710832769, 5028638382491519487698380617584427668852405515300076855512622280389875708750528500, 9419444527103155172579458293130728469109791982648138440362027330438719191508136422, 13851921005737986600334047493177016985499817162951636506902826436111642994532036724, 16165300555510105581972041681360817931927471906071753347841910518069184436347702209, 15023300442486901573244185431580071185882535292732908575875835597680873181892876560, 11083337431082171600895254372002889422005727272014825927997907230310367736879027200, 6423258661911621739569215096689185914465899234079087136959707051578571493085840000, 2866951439511447422009721741542585880918777426225203074071313725141020144869840000, 952743501315789946489544305847971963194389992329733374418413030026056466128000000, 222311561149377364442648790561286542600926545704739679295321698060731348608000000, 32539420139425129094523498664251172570217539819515063316493010058514587520000000, 2250294433160892927183288486785431374010436648175843694743248235930958400000000])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_7_o_3_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 7 1 3).eval r := by
  intro r hr
  rw [← um_7_o_3_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_7_o_3
    [(7, 10, 10, 1000000000000, [1511380795801660244348525555047585576154275439855676277650374901496334259357014909084211635458902319404807731161846231351054336, 44299031536669210525672699722321862743095679329747076734389621763399224356574975830021986511615680948317862307454931240949209088, 629590310607441326874185285897891065493030448879399248758543518311193892209428963434496901931225195535274842540343096420230560512, 5779392830848292586296867750577340938601494231876930143835322276057438251944930063775799456694249032485181036624842575888407340800, 38507887925573415566181171219456513903325147603723470311721852215378209323042395352750755692301667869786016758644705557092908405680, 198412409268088919234536991404042960467975464968313301913947717995885473512556432352711455487736268327473038972459562688543039866648, 822419429220303860014148204287251082009465750090369372533758132035875198524892702457688382829331287017670523618852903871901042168149, 2816587991176944693499682948062444302667041946209526534128687793944030396937126801179253490721157719213071052884423472478350885678906, 8122951407644396615708164441803472281647224677089039395693732146370048105317355142358113031152513530410736334124643826705922118095435, 20004709254363577829384931778963001888057402636361147454670627308125128810163760173482277343899313193500874202990889560319062031485960, 42512850874652128116011058591198585543550568427633320355325698151131334375222176404135509209666603694524602155258269367232209261112547, 78577380480020270000368718474681439444050381035775135415126651522941979074139552491351767204628280691169258675981952751075673779936866, 127062815338091632927215707162403602097506374624824411347069583098523138289793449852347807145095287097144302577485516774958883933250469, 180525626338896320110181684591535839618544583314608593215469049522481864801558679691950894431970596738588527788314655628293935780873060, 226008601164822409885266251890048652238605911856278949755454288171405527038200980150554436022431054596793718797093721460438634015504200, 249759365599006798589786415762086752228952129161540078560882461378347585940195946796238749448786263461886593919446478061682405379200000, 243775884368746046001986831491477137617037126393665693554069529519447853009246484071597510590269820610971152834501049502935414439840000, 210049626457730378500613957433385365532207685120265543206072457872136906482384628741461732868859029453390047418388957368488543990400000, 159522606192319158945320465201693257092947446602674483545135825074940793830074949324373461093081548851651833283574674890240663584000000, 106482492207742131009501157254375722208757453866871804206402256298528264135453736878006464053430076950762144434901167328684151040000000, 62213981224219761360482799207996635022374953346723055837050952248765468540323687528892422943289942457418599359813390679496726400000000, 31633920777161823882161470434202130404156577703959484582728155069480295991093362412969216198724586502686504932255380919257024000000000, 13890292318169620940798755883946882389512258975183996432405922266147100933222353183574076805783504307856587304884039706856320000000000, 5212928065122144572950393206649821023072931496815095972007379195740878478936563756829405579298042721489929252368467579289600000000000, 1649150070193999675185155019682961036803200017613273304549780780276929511101093039547368539027238430380228904750520103168000000000000, 431577153230692600086992867231689564032120213906837881060627838847284661271094392349071912890935089321854072612213539840000000000000, 90980282747547084918689416198778140184537088153482040333745319860176931655728731021934979805428434504173583223030323200000000000000, 14854158855653017965086382009888361469778802642164081277824506012088701119625718946236251047393154883526262571934720000000000000000, 1763324978933915050665870744172015429488633372023491206841815342410881651990617122474848263552811684971479719088640000000000000000, 135457272195258359194638318565214575516113500787493147160690673815718522881735574114108702844589460811163712153600000000000000000, 5056286487956731892821652950582955194865924327426041441656798581958881165598417602242387767937067831879844352000000000000000000])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_7_o_4_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 7 1 4).eval r := by
  intro r hr
  rw [← um_7_o_4_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_7_o_4
    [(7, 10, 10, 10000000000000000, [58570961548655359678734846593070970708508890484117101393003737566919994931131390401884097286352872992444080839533352834205532783265424788667972196802550759381938750574810438473023488, 2737043309830116961799695605104686579326811391849585669453367044935720165505419343324217907005452228567120108301010182822426177084081342892413656547116130306608678005015705223169441792, 62705739339466912528428303334931260828365785912274178105079321120653568931737718503254067596441523743345689206689203966607196367769146483298921868347338431139331175312302621249104789504, 938839610288645383971771523657567056870091075244009159913089640785406791675241541501271611819637055967336609509629393334759704580279257804274981241343754578401943518715822247134578417664, 10331460526505084525278587871408632744060730723216055960622555879675776787483679380533249930237885480415708063668146678633675661542772595817938160795970985272115769027257915788416859539968, 89105508040539848185762383534260574939134787647032034208216954486964323354455351529805411257966553844733803354883177263267363647736677753200975210043163795445522777794592705156854385418752, 627175443128090105012106525731477892033485212209850691389082890434295143188818943829634009918036570388264175268132898851708081856448946274751094313570625412536516358225842297381764673330240, 3704017585198900988752065793419031736943098305050149372773244015735066721473547946170876315642923564564087991848634222281009901174330677871956663749018808886618239029494889390660214017493472, 18729136545191446523872119467019758970012359808090915984987098123928734293348478959821887904397078816296935129602857513984791984384030857420106280160960326151394704207750052495779993849129047, 82328807179436146773175056112455525002900919305001824385824419999179719532662651918570623198731240033424311682387607681641697569197776593148847354589031764260613805667074049735949735275593464, 318377200295523125780461970926964638057683373820513235247549903129734213822506759632670179027801176625558566540262901079342796733559447594903422601348147905176611239249260976234120029424162820, 1093469366423250094104787491645817031294287753361986214691625708935871799382825495020877812790299388862061930706486600117752205521906163574233521666292035531075205088357510479738325747020328776, 3361126522521221525318447691035440977672358159063191172284211373189822579344932044197308563857987055874031570030660874945482555079063264040895440747129248174104934045505443713700728884185677258, 9305045003836003683194175406182575203101217566705049026091184860974535603593311203672209144454671924103788986033854970665130415456836361858208016761896540645017397784492224085685565826432253448, 23322741656595695349616147600183357483718057069550391620353053073639950831765656345681865983854487604162532169898393515949713327215151118934618717304406304385750699343231245083550455429229417156, 53157250530887133813761092859830060451160649056751368999563106310485406280373830008654247037344197472185108249333176232840930404985270221628640346271450948368563950741461508469085349585099212696, 110573525696198588949619336485417425060091278789388344365450784571794533958777412234578241070852469641132253967844538123663036246654340355510441927149896332321175808621792094942180035958600728663, 210557011012671780143575247940063574022197524949136262234733086737918806692582289963826445271173364544307652708643584764300529657834431643937137374138733294024817009377098127218900398253813804480, 367977122695283922038224157263672657958669006976031566869804114998826224269802675338205756451190383853918005341783372828202956281177362888039300921030978082662921883496016116327666642199188006400, 591445748905668602634886091889463983225192355754710658220203338569255155664457446067732553162575155828484861980889145506790899622166263945942131282019904710306269299317930779861456458321397440000, 875775093402431914785795906094187266820628007881590914639564225766337171803766782393937478145955494244988830838750805520385569087087552092546671117665521031131830078215497271795468281763384000000, 1196304461942816271450175266129058326263194919431219579562939689675245064118808935090402615171166596327339202659444948434067923839453170612735428951642190052522906118142244877303641885838246400000, 1509073280694201624776677098307334918850225111246495499843949913890824043502719157138648038472298779726700302478314977304509097861286742354040512550035176066401104734455393120673966624157184000000, 1759202900829505968567717789422848433594126666827871044205951831503318958865165897116242231669089626958293495123581640245456206158818858699980212557006883347636748002337168164589518833246720000000, 1896059404931445356455152987852059392059322630753503154150963886320674945483723410094506282734595931513130631469823344800328461177582914729750694543375755367435382514183990353121108457376000000000, 1889693573604628188502139697309686191738490593064684439000481432230296412288231734570739345886453194390845967173030950442183199014165358945774734626841028691359508155566662865040101629440000000000, 1741358579854198738540298878952567900064865574033272583796661339170428813896838819357930807699244297613290941859599679435051774095093204529158546613419010680789990436122098972783833231360000000000, 1483119484037225295510254445868120051461952861752476254048418126441897712338266842458610303187147776493483420932766414117234203075881520541061495300365650017552430667575415720894316441600000000000, 1166715919764525984303255071227704817702738534021415102202889296235840731755137789065223185457633717962653773764883374859038278576974721404299485937707677123463743419507004087825986048000000000000, 846905808855139502025615474291781194804151377051471545459832475735269887902237201516430893962500274465092009950720842649521049468207815828290241191226927198463066390314811610341478400000000000000, 566535162547969185164733628146731903958763055363898278457079218876457800652638350315804254536904165964895524423740746612453122587059571001132123476273552881463170722126663846887424000000000000000, 348681818526907488860547390982081277395844297878873253798218314264123915091949723677490763799865215171802235744556868131892674638689493003454756647082485405029497511036056308805632000000000000000, 197043692797300472569498391589860384321462777880562967451806918042890516643810225696205390633934505500661837982546686836244975536745569193070616135691254525242186873584479293957120000000000000000, 101989559515053640597371240477741348608883734128901040556891084890156847082433035342121502828253988199819485722399944897424056705985166723186620836599151029181406477301230692761600000000000000000, 48207870037445288441286248136955610056280319157772521213182116617563088720115141261105458073011425369335773623406714452046028766557192004386337720558260107202272534194337382400000000000000000000, 20734818347787748164182887618941122428334257015309171085289911071202057872347645750114393535676121043816748164153965624570619896465031821828389147846879450944356473844201062400000000000000000000, 8080630301994284797062122864513028353921600292221200279869399885533145652310292604954437237083839705204939243154322301251863265000795802129249751879276580986144794026319052800000000000000000000, 2838703140253470829779398747678110685873361322917887389335054820564644408337406196583645325585062037874929129435145305448962707917727793267893568632961609927941060234149888000000000000000000000, 893355569189575042100418672767778170206645771157512127089591481517965003122440519347469893964799014399245484194811846856963094064327163038239741801218574772073443120906240000000000000000000000, 249956168707789906638015451576156507855044798785184097240880510454888074285072453611380195956095774045686525905213212182015885195953656490102508502169620225448217247744000000000000000000000000, 61598176964142426225889504608278506585308016562607008854049953666170543808582615174237868273986385513205574015998494971706164336567833015610327464689614858540996116480000000000000000000000000, 13213598338538190209100000803752976695738308486120588174573503046529488587002369511425062439275730381110248298950210674061564097197644772954365116603103192945227202560000000000000000000000000, 2430247802729925191647938231319651028794143401037720293949184056566242489611048205667776363348735066427333632389237604440796661157380987542917774678182887641946521600000000000000000000000000, 375625685049467020359115200211115347176441526879032946472724521276646686442959895541089106742720102905761652769792251125319750892976130575436447186556482642771968000000000000000000000000000, 47461665650489904378885299498562098949541845498562861471946564638829247587271375508373637900957814956098456064103334576908289235608659206350520028163635327795200000000000000000000000000000, 4708862419694118749199965764464704107891425866884967491979980290024224463665396060055073092443060681384880459706651816207782071589783787150660449894549684224000000000000000000000000000000, 344085468338913243291667655061669457882634788304726245915463940846886379446936939471838302434717855460731727440863710674507917660689880120721903776034717696000000000000000000000000000000, 16468431263130711537264827828092213946743633040774688904148594123580530367055264666717720412500353900424501265851735035258678542104103166859576959943311360000000000000000000000000000000, 387379197124095689897827577372611142515037495898273799899697375390073509172050440546111676109378123540243418267129064759547562960178830727377498295500800000000000000000000000000000000])]
    rfl rfl rfl r (by simpa using hr)

private def lg_8_e_0 : ScaledIPoly := ⟨[23, -44, 23], 1, 1⟩
private theorem lg_8_e_0_eq : lg_8_e_0.toRealPoly = Polynomial.C ((2 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((90 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 1 45 lg_8_e_0 (ScaledIPoly.ofNat 2) cSq_s (ScaledIPoly.ofNat 90) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_8_e_0 : ScaledIPoly := ⟨[1], 12667700813876161, 10000000000000000⟩
private theorem lsh_8_e_0_eq : lsh_8_e_0.toRealPoly = schedN10P3.t1 ^ 0 * schedN10P3.t2 ^ 8 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_8_e_0 t1Pow0_s t2Pow8_s rfl
  simpa [t1Pow0_s_eq, t2Pow8_s_eq] using h
private def ld_8_e_0 : ScaledIPoly := ⟨[4333978282908600619, -8926677008138761610, 4600000000000000000], 1, 200000000000000000⟩
private theorem ld_8_e_0_eq : ld_8_e_0.toRealPoly = lowerDiag schedN10P3 8 0 := by
  have h := ScaledIPoly.recurrence_eq 1 200000000000000000 12667700813876161 ld_8_e_0 lg_8_e_0 ScaledIPoly.one mu_s lsh_8_e_0 rfl
  rw [lg_8_e_0_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_8_e_0_eq] at h; exact h
private def lg_8_e_1 : ScaledIPoly := ⟨[17, -22, 17], 1, 1⟩
private theorem lg_8_e_1_eq : lg_8_e_1.toRealPoly = Polynomial.C ((12 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((56 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 3 14 lg_8_e_1 (ScaledIPoly.ofNat 12) cSq_s (ScaledIPoly.ofNat 56) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_8_e_1 : ScaledIPoly := ⟨[1], 30951029578328209, 10000000000000000⟩
private theorem lsh_8_e_1_eq : lsh_8_e_1.toRealPoly = schedN10P3.t1 ^ 2 * schedN10P3.t2 ^ 6 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_8_e_1 t1Pow2_s t2Pow6_s rfl
  simpa [t1Pow2_s_eq, t2Pow6_s_eq] using h
private def ld_8_e_1 : ScaledIPoly := ⟨[2750028378855107611, -4709510295783282090, 3400000000000000000], 1, 200000000000000000⟩
private theorem ld_8_e_1_eq : ld_8_e_1.toRealPoly = lowerDiag schedN10P3 8 2 := by
  have h := ScaledIPoly.recurrence_eq 1 200000000000000000 30951029578328209 ld_8_e_1 lg_8_e_1 ScaledIPoly.one mu_s lsh_8_e_1 rfl
  rw [lg_8_e_1_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_8_e_1_eq] at h; exact h
private def lg_8_e_2 : ScaledIPoly := ⟨[1, 0, 1], 15, 1⟩
private theorem lg_8_e_2_eq : lg_8_e_2.toRealPoly = Polynomial.C ((30 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((30 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 1 1 lg_8_e_2 (ScaledIPoly.ofNat 30) cSq_s (ScaledIPoly.ofNat 30) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_8_e_2 : ScaledIPoly := ⟨[1], 75622738966900321, 10000000000000000⟩
private theorem lsh_8_e_2_eq : lsh_8_e_2.toRealPoly = schedN10P3.t1 ^ 4 * schedN10P3.t2 ^ 4 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_8_e_2 t1Pow4_s t2Pow4_s rfl
  simpa [t1Pow4_s_eq, t2Pow4_s_eq] using h
private def ld_8_e_2 : ScaledIPoly := ⟨[1411922481695093259, -756227389669003210, 3000000000000000000], 1, 200000000000000000⟩
private theorem ld_8_e_2_eq : ld_8_e_2.toRealPoly = lowerDiag schedN10P3 8 4 := by
  have h := ScaledIPoly.recurrence_eq 1 3000000000000000000 75622738966900321 ld_8_e_2 lg_8_e_2 ScaledIPoly.one mu_s lsh_8_e_2 rfl
  rw [lg_8_e_2_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_8_e_2_eq] at h; exact h
private def lg_8_e_3 : ScaledIPoly := ⟨[17, 22, 17], 1, 1⟩
private theorem lg_8_e_3_eq : lg_8_e_3.toRealPoly = Polynomial.C ((56 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((12 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 14 3 lg_8_e_3 (ScaledIPoly.ofNat 56) cSq_s (ScaledIPoly.ofNat 12) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_8_e_3 : ScaledIPoly := ⟨[1], 184769254101331249, 10000000000000000⟩
private theorem lsh_8_e_3_eq : lsh_8_e_3.toRealPoly = schedN10P3.t1 ^ 6 * schedN10P3.t2 ^ 2 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_8_e_3 t1Pow6_s t2Pow2_s rfl
  simpa [t1Pow6_s_eq, t2Pow2_s_eq] using h
private def ld_8_e_3 : ScaledIPoly := ⟨[-480154336127956229, 2552307458986687510, 3400000000000000000], 1, 200000000000000000⟩
private theorem ld_8_e_3_eq : ld_8_e_3.toRealPoly = lowerDiag schedN10P3 8 6 := by
  have h := ScaledIPoly.recurrence_eq 1 200000000000000000 184769254101331249 ld_8_e_3 lg_8_e_3 ScaledIPoly.one mu_s lsh_8_e_3 rfl
  rw [lg_8_e_3_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_8_e_3_eq] at h; exact h
private def lg_8_e_4 : ScaledIPoly := ⟨[23, 44, 23], 1, 1⟩
private theorem lg_8_e_4_eq : lg_8_e_4.toRealPoly = Polynomial.C ((90 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((2 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 45 1 lg_8_e_4 (ScaledIPoly.ofNat 90) cSq_s (ScaledIPoly.ofNat 2) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_8_e_4 : ScaledIPoly := ⟨[1], 451447246258894081, 10000000000000000⟩
private theorem lsh_8_e_4_eq : lsh_8_e_4.toRealPoly = schedN10P3.t1 ^ 8 * schedN10P3.t2 ^ 0 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_8_e_4 t1Pow8_s t2Pow0_s rfl
  simpa [t1Pow8_s_eq, t2Pow0_s_eq] using h
private def ld_8_e_4 : ScaledIPoly := ⟨[-4880392171436775701, 4285527537411059190, 4600000000000000000], 1, 200000000000000000⟩
private theorem ld_8_e_4_eq : ld_8_e_4.toRealPoly = lowerDiag schedN10P3 8 8 := by
  have h := ScaledIPoly.recurrence_eq 1 200000000000000000 451447246258894081 ld_8_e_4 lg_8_e_4 ScaledIPoly.one mu_s lsh_8_e_4 rfl
  rw [lg_8_e_4_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_8_e_4_eq] at h; exact h
private def le2_8_e_0 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 7, 1⟩
private theorem le2_8_e_0_eq : le2_8_e_0.toRealPoly = lowerOffSq 8 0 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_8_e_0 (ScaledIPoly.ofNat 112) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private def le2_8_e_1 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 45, 2⟩
private theorem le2_8_e_1_eq : le2_8_e_1.toRealPoly = lowerOffSq 8 2 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_8_e_1 (ScaledIPoly.ofNat 360) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private def le2_8_e_2 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 45, 2⟩
private theorem le2_8_e_2_eq : le2_8_e_2.toRealPoly = lowerOffSq 8 4 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_8_e_2 (ScaledIPoly.ofNat 360) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private def le2_8_e_3 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 7, 1⟩
private theorem le2_8_e_3_eq : le2_8_e_3.toRealPoly = lowerOffSq 8 6 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_8_e_3 (ScaledIPoly.ofNat 112) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private theorem lm_8_e_0_eq : ScaledIPoly.one.toRealPoly = lowerMinor schedN10P3 8 0 0 := ScaledIPoly.one_toRealPoly
private theorem lm_8_e_1_eq : ld_8_e_0.toRealPoly = lowerMinor schedN10P3 8 0 1 := ld_8_e_0_eq
private def lm_8_e_2 : ScaledIPoly := ⟨[11638563271340381898142221588666211209, -44959530446314205566550265153651227420, 69985933981584139929735651153892564900, -52014449188274887088000000000000000000, 15360000000000000000000000000000000000], 1, 40000000000000000000000000000000000⟩
private theorem lm_8_e_2_eq : lm_8_e_2.toRealPoly = lowerMinor schedN10P3 8 0 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 280000000000000000000000000000000000 lm_8_e_2 ld_8_e_1 ld_8_e_0 le2_8_e_0 ScaledIPoly.one rfl
  rw [ld_8_e_1_eq, lm_8_e_1_eq, le2_8_e_0_eq, lm_8_e_0_eq] at h; exact h
private def lm_8_e_3 : ScaledIPoly := ⟨[12532168682818534522366142148205641260647443741446140131, -64246762818464443242515699347339972594960794655076942670, 171391192664444131441766865770850468979723431116630027300, -277312260303945357997705022073213958666234376013233329000, 275359101943691432440512800517937247180000000000000000000, -159624990962815665120600000000000000000000000000000000000, 41940000000000000000000000000000000000000000000000000000], 1, 8000000000000000000000000000000000000000000000000000⟩
private theorem lm_8_e_3_eq : lm_8_e_3.toRealPoly = lowerMinor schedN10P3 8 0 3 := by
  have h := ScaledIPoly.recurrence_eq 1 1 900000000000000000000000000000000000 lm_8_e_3 ld_8_e_2 lm_8_e_2 le2_8_e_1 ld_8_e_0 rfl
  rw [ld_8_e_2_eq, lm_8_e_2_eq, le2_8_e_1_eq, lm_8_e_1_eq] at h; exact h
private def lm_8_e_4 : ScaledIPoly := ⟨[-2356011725478377258036164047234453009374675607430097156286908159109760857, 14756840965369994032134134996736641651302435584457891505472555887409979320, -35100038494674315944190859295610470045371878434715251992205317223278586200, 45434651367395970171092891565994118653855882072157090121077677071975052000, -22227855421575122003499322311303005886339121848490434463681228920002970000, -30939770687812162135039969995517464507160456749814942400000000000000000000, 67618839727548807497615785011549238328000000000000000000000000000000000000, -55552598596317741265920000000000000000000000000000000000000000000000000000, 18396000000000000000000000000000000000000000000000000000000000000000000000], 7, 1600000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem lm_8_e_4_eq : lm_8_e_4.toRealPoly = lowerMinor schedN10P3 8 0 4 := by
  have h := ScaledIPoly.recurrence_eq 7 1 900000000000000000000000000000000000 lm_8_e_4 ld_8_e_3 lm_8_e_3 le2_8_e_2 lm_8_e_2 rfl
  rw [ld_8_e_3_eq, lm_8_e_3_eq, le2_8_e_2_eq, lm_8_e_2_eq] at h; exact h
private def lm_8_e_5 : ScaledIPoly := ⟨[10996974433525180891969533952287676453075484015029853496154871503450620084502835881258535757, -79546053737791583329132702438263604550049773623260943868640516982699798908231343139860629150, 217852073259673890677020470076367475256901866206694522525656204518056862441122530342989877000, -298326880551130859990370022329208174457546094417298817047157441485343782288703556979528630000, 143927568687523460681344658543158369157062140488054778173638283764298519554118200719159850000, 251509413761052646209954916721828379778951572971197714280362354378057473165154114354205700000, -551352349822097779324023805215084165099855923172446049413811484704854318000000000000000000000, 416900412963830671915644775484329052427712682679605232440000000000000000000000000000000000000, -24464386776036701782322808314029643383200000000000000000000000000000000000000000000000000000, -170320389326335138359168000000000000000000000000000000000000000000000000000000000000000000000, 82944000000000000000000000000000000000000000000000000000000000000000000000000000000000000000], 7, 320000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem lm_8_e_5_eq : lm_8_e_5.toRealPoly = lowerMinor schedN10P3 8 0 5 := by
  have h := ScaledIPoly.recurrence_eq 1 1 40000000000000000000000000000000000 lm_8_e_5 ld_8_e_4 lm_8_e_4 le2_8_e_3 lm_8_e_3 rfl
  rw [ld_8_e_4_eq, lm_8_e_4_eq, le2_8_e_3_eq, lm_8_e_3_eq] at h; exact h
theorem lower_8_e_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 8 0 1).eval r := by
  intro r hr
  rw [← lm_8_e_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ld_8_e_0
    [(14, 17, 20, 600, [226202918140978328, 203738135468080495, 46535217327102167]), (34, 37, 40, 1200, [93070434654204334, 75473168494532507, 16902733840328173]), (74, 77, 80, 2400, [33805467680656346, 25943234547436531, 9387766866780185]), (77, 80, 80, 2400, [9387766866780185, 11607832919684209, 19470066052904024])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_8_e_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 8 0 2).eval r := by
  intro r hr
  rw [← lm_8_e_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_8_e_2
    [(14, 17, 20, 120000, [409306051091173727924673395356945088, 1163915568592596174842622873787453040, 1213330119816952468327897783837465539, 531608716873574331930620527740352310, 83256114558044310520672222333394723]), (34, 37, 40, 480000, [333024458232177242082688889333578892, 934929315645914788634892280520768732, 924681854089176249068613040177609791, 377145083495698604615304796127228954, 56960086820259902098895147136809003]), (37, 40, 40, 480000, [56960086820259902098895147136809003, 78535611066380612175856380967243070, 28853436801222271750267794697652139, 60779877010723819420547035040811080, 56093964455622257747240474173593008])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_8_e_3_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 8 0 3).eval r := by
  intro r hr
  rw [← lm_8_e_3_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_8_e_3
    [(14, 17, 20, 24000000, [1714029431407133221349268442743294585703940686671898112, 8887338700779640868269527694394194661522634587532229440, 18853715837080443600590769007211754271443937126913077704, 20815217493453375190356285314164055185568106981648878695, 12519959349891553746080349482713383041400933758711992581, 3859958561619381138015969736270411818483766262499901365, 476084064973266628621395812160229767025696259384041103]), (34, 37, 40, 192000000, [3808672519786133028971166497281838136205570075072328824, 18838218431597672708676619530454895951915065625651353956, 37783859393983663079458476160576448625226869676118042022, 39113419245064946796724370780583551841580114565286105047, 21923945297715007843203578113962958891292730769578670209, 6306760765480769701465119484897605816410688869948396529, 742080471596085255232889024114807957180698540116814477]), (37, 40, 40, 192000000, [742080471596085255232889024114807957180698540116814477, 2598204893672253361329548804480089669757693611453377195, 3381165938672426142525724711875378158027754477103573539, 2740587972797968727561718593585159781245943212097711785, 2836483013353055674681933207931595377284260786453248916, 2441027038424661918484469229897623437237433028461657520, 820249722210816934935189684041091395748356048339109568])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_8_e_4_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 8 0 4).eval r := by
  intro r hr
  rw [← lm_8_e_4_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_8_e_4
    [(14, 17, 20, 14400000000, [466976812750051788735573677335702914844030751406017153768987901627461632, 3555565570913994760882745086822524840557128389287003032551543477654149120, 11689489447446597183121780467646633084291841246856041222602542762132529792, 21631335839669801578215668921179367491419674001779888198272787449771699040, 24578634216654035969218128698771852066182551684257169568223351314815450607, 17501568371285746037130847814389542408560029448381250196751686777438040060, 7596410766713283460830053113151517386546876690217580202655437294318665882, 1829910453060262563358694357132726295648896530796010434491637708962346780, 186877373043336537682420222618455584320427997507343714817336140932127087]), (34, 37, 40, 230400000000, [2990037968693384602918723561895289349126847960117499437077378254914033392, 21241171999838514728155127885681661824331003275041909768995437387269626464, 65045557037474308505069470852860289706671619661407908849199011684021637704, 111878675685377153517672502646714688328258877772385836271877805231581119880, 117899889167431158909669076514600376830229987402320746395130368502007619967, 77732046658756896609665070095753986267722116922865313898604529093400978860, 31244308123322461638572403036060653007719270550001314216561847318713070786, 7004122892281646715751720118239833154625229802854571167287589639902793572, 676225463187741665014746780973560681189502199300162208796755592498156927]), (37, 40, 40, 230400000000, [676225463187741665014746780973560681189502199300162208796755592498156927, 3815484518722219924484228377337137744406805385948024173460499840067717260, 8923839508406474099699960849741785136190299631655485259772218719867536602, 11802335377562584856665834280983050009286811523839148188926614418495513820, 11456018910619475533397319303934374253343169590648207414637081115935636607, 10615081390101018430124756699947530941238884079108678077615373453664824080, 8466506259564736436533724364671884880927142481499958534067837103796410272, 4144646822760604340489038241202655960886431151769011563988664396579779840, 854958491222843567118106300148769704168818237561048586717259576710094592])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_8_e_5_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 8 0 5).eval r := by
  intro r hr
  rw [← lm_8_e_5_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_8_e_5
    [(14, 17, 20, 2880000000000, [325033279750966651795145854873641420468405266599376297038523975191091631270568887553589248, 4657224906423438787892604921627076678302844175683482994503962263127355006254305541844889600, 26692841173824144410531542648409253265375914239225657368996461085993221553387644579511311360, 84460104605947775149824712447384567261583412682443499198175106291474464788319414420541897600, 166785269548164056332392594295444115736946954789378809650297694745791904770921935527919533080, 216977940096982732073086964672280152931709798790633573730228041375543206073815459790694821475, 189286227359066582062497744940165997831368805907451298525836898871705159280636682074058079495, 109567633632304487395618630167053858942243408147219853242771297181473986428466033672801768350, 40282803907896453753956207269932024502448743082233892386292875184883706653736627733779687590, 8486895029061681818931390051529172658657100357261588982860939940590729566358391650658572975, 777624702629112014181067251049795715887740868352963920076893188644657973260146273719749227]), (17, 20, 20, 2880000000000, [777624702629112014181067251049795715887740868352963920076893188644657973260146273719749227, 7065599023520558464689954969466741659097717009797689418676923832302429898844533823736411565, 27491139858026343565783291531370145506414292955058796308636730210289009646111907291480234900, 59364059233104124355385079739461557502545263341698974679756815430471916805452035143797982610, 76638935495572764293423985733508295679458194642740275367650232807125016061866807293954696195, 58656937248659328607745866089475220059334530732035787298645617668615516767989104864328280313, 24097716079667769671302505875019657042223922395629855508422824472086202144832678851274426510, 4178350358199787374607238723578778211576477382692573734560782778312259416498102583383925640, 1197123524406153605360473017401607509765553223417944926821828707395342517443143071900736800, 1365620157411722448661464709070726094269333921468288539798666532604598069709683889659967440, 428028061204578101038280822703522073073618302493477639830296856766492614978777522576723936])]
    rfl rfl rfl r (by simpa using hr)

private def ug2_8_e_0 : ScaledIPoly := ⟨[23, 0, -44, 0, 23], 1, 1⟩
private theorem ug2_8_e_0_eq : ug2_8_e_0.toRealPoly = Polynomial.C ((2 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((90 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 1 45 ug2_8_e_0 (ScaledIPoly.ofNat 2) c2Sq_s (ScaledIPoly.ofNat 90) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_8_e_0 : ScaledIPoly := ⟨[1], 5718798648855944229094026749903041, 100000000000000000000000000000000⟩
private theorem udw_8_e_0_eq : udw_8_e_0.toRealPoly = (detDPoly schedN10P3) ^ 0 * (schedN10P3.t1 * schedN10P3.t2) ^ 8 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_8_e_0 detDPow0_s w2Pow8_s rfl
  simpa [detDPow0_s_eq, w2Pow8_s_eq] using h
private def ud_8_e_0 : ScaledIPoly := ⟨[1601990204145471405030465796707241081, 2401895432519496576219491234959277220, 2331879864885594422909402674990304100, 0, -920000000000000000000000000000000000], 1, 40000000000000000000000000000000000⟩
private theorem ud_8_e_0_eq : ud_8_e_0.toRealPoly = upperDiag schedN10P3 8 0 := by
  have h := ScaledIPoly.recurrence_eq 1 5718798648855944229094026749903041 40000000000000000000000000000000000 ud_8_e_0 mu2_s udw_8_e_0 quadPow0_s ug2_8_e_0 rfl
  rw [mu2_s_eq, udw_8_e_0_eq, quadPow0_s_eq, ug2_8_e_0_eq] at h; exact h
private def ug2_8_e_1 : ScaledIPoly := ⟨[17, 0, -22, 0, 17], 1, 1⟩
private theorem ug2_8_e_1_eq : ug2_8_e_1.toRealPoly = Polynomial.C ((12 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((56 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 3 14 ug2_8_e_1 (ScaledIPoly.ofNat 12) c2Sq_s (ScaledIPoly.ofNat 56) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_8_e_1 : ScaledIPoly := ⟨[1126669733809, -3736293440000, 5350939467618, -3736293440000, 1126669733809], 157404487501959136087349612961, 40000000000000000000000000000000000000000⟩
private theorem udw_8_e_1_eq : udw_8_e_1.toRealPoly = (detDPoly schedN10P3) ^ 2 * (schedN10P3.t1 * schedN10P3.t2) ^ 6 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_8_e_1 detDPow2_s w2Pow6_s rfl
  simpa [detDPow2_s_eq, w2Pow6_s_eq] using h
private def ud_8_e_1 : ScaledIPoly := ⟨[4195700035284832335142639614919575824761, -1685719922709068158437129535171563641180, -6613033735201467969849943178089199998378, -1986872908507870658308645106176665522360, 19695470871826823928220469193103403728961, -4617307590653977605770993397053101881180, -23052664118983031216520943397977420447900, 22739200000000000000000000000000000000000, -6137000000000000000000000000000000000000], 7569, 16000000000000000000000000000000000000000000⟩
private theorem ud_8_e_1_eq : ud_8_e_1.toRealPoly = upperDiag schedN10P3 8 2 := by
  have h := ScaledIPoly.recurrence_eq 1 20795942330817695347780369 40000000000000000000000000000000000 ud_8_e_1 mu2_s udw_8_e_1 quadPow2_s ug2_8_e_1 rfl
  rw [mu2_s_eq, udw_8_e_1_eq, quadPow2_s_eq, ug2_8_e_1_eq] at h; exact h
private def ug2_8_e_2 : ScaledIPoly := ⟨[1, 0, 0, 0, 1], 15, 1⟩
private theorem ug2_8_e_2_eq : ug2_8_e_2.toRealPoly = Polynomial.C ((30 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((30 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 1 1 ug2_8_e_2 (ScaledIPoly.ofNat 30) c2Sq_s (ScaledIPoly.ofNat 30) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_8_e_2 : ScaledIPoly := ⟨[1269384689081242917648481, -8419137470954225825920000, 26017371761005522070593924, -48404497532350677477760000, 59091099903848558305890886, -48404497532350677477760000, 26017371761005522070593924, -8419137470954225825920000, 1269384689081242917648481], 4332408641579106300913281, 16000000000000000000000000000000000000000000000000⟩
private theorem udw_8_e_2_eq : udw_8_e_2.toRealPoly = (detDPoly schedN10P3) ^ 4 * (schedN10P3.t1 * schedN10P3.t2) ^ 4 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_8_e_2 detDPow4_s w2Pow4_s rfl
  simpa [detDPow4_s_eq, w2Pow4_s_eq] using h
private def ud_8_e_2 : ScaledIPoly := ⟨[-6536867976981896065615898530806557768481159, 121697723972250166032445218014288443445088420, -592027497364009615617551284958629982802084536, 1477882787416033768936962844042242200809473680, -2300605852517262723659799557529670851789126554, 2588130624977529665508579930386727013757890520, -2626652617230142080713659184963090901839684036, 2871154621645426061253959014827913198867713680, -2958941511071066180317347635809816390677920759, 2306120330206965642749231673669139942474208420, -1192292305300902924277917437308572915593759900, 362155200000000000000000000000000000000000000, -48870375000000000000000000000000000000000000], 57289761, 6400000000000000000000000000000000000000000000000000⟩
private theorem ud_8_e_2_eq : ud_8_e_2.toRealPoly = upperDiag schedN10P3 8 4 := by
  have h := ScaledIPoly.recurrence_eq 1 75622738966900321 600000000000000000000000000000000000 ud_8_e_2 mu2_s udw_8_e_2 quadPow4_s ug2_8_e_2 rfl
  rw [mu2_s_eq, udw_8_e_2_eq, quadPow4_s_eq, ug2_8_e_2_eq] at h; exact h
private def ug2_8_e_3 : ScaledIPoly := ⟨[17, 0, 22, 0, 17], 1, 1⟩
private theorem ug2_8_e_3_eq : ug2_8_e_3.toRealPoly = Polynomial.C ((56 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((12 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 14 3 ug2_8_e_3 (ScaledIPoly.ofNat 56) c2Sq_s (ScaledIPoly.ofNat 12) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_8_e_3 : ScaledIPoly := ⟨[1430177309748384186801880596503194129, -14228381059952062620769439358793920000, 67561754051961176046430304763019164774, -201537506449899362695696156793969600000, 419533487208355428802104293683547911935, -641021230349126818183241273587939200000, 736525682486461273884951739034063882580, -641021230349126818183241273587939200000, 419533487208355428802104293683547911935, -201537506449899362695696156793969600000, 67561754051961176046430304763019164774, -14228381059952062620769439358793920000, 1430177309748384186801880596503194129], 119245422640162652001, 6400000000000000000000000000000000000000000000000000000000⟩
private theorem udw_8_e_3_eq : udw_8_e_3.toRealPoly = (detDPoly schedN10P3) ^ 6 * (schedN10P3.t1 * schedN10P3.t2) ^ 2 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_8_e_3 detDPow6_s w2Pow2_s rfl
  simpa [detDPow6_s_eq, w2Pow2_s_eq] using h
private def ud_8_e_3 : ScaledIPoly := ⟨[-326420325226648593388461777315304443067824364679, 3996028048215176442638579221371165704350510906020, -22791399210342947602727434792592888675548402219974, 81512661561376817300957645838440083751407519516120, -206990951863124011533285731760629571104056252061585, 400677378115579865220130494191062983989859933990300, -620410535356240897675731896865920877106013079772080, 796191297805468619190584597400954837492374758920400, -867963326739584530490418880818891400187083990108185, 812876838429333688002567334847807960486782204390300, -650778311689338465561009440277315112136934290666574, 436038417110271988342471341429829919924945335836120, -236061792199406964511619609056841877568203312556079, 98315674348841963840042296408982730987734964986020, -29341475001427811472423687477849275383915606431900, 5556366156000000000000000000000000000000000000000, -499862485625000000000000000000000000000000000000], 433626201009, 2560000000000000000000000000000000000000000000000000000000000⟩
private theorem ud_8_e_3_eq : ud_8_e_3.toRealPoly = upperDiag schedN10P3 8 6 := by
  have h := ScaledIPoly.recurrence_eq 1 274995889 40000000000000000000000000000000000 ud_8_e_3 mu2_s udw_8_e_3 quadPow6_s ug2_8_e_3 rfl
  rw [mu2_s_eq, udw_8_e_3_eq, quadPow6_s_eq, ug2_8_e_3_eq] at h; exact h
private def ug2_8_e_4 : ScaledIPoly := ⟨[23, 0, 44, 0, 23], 1, 1⟩
private theorem ug2_8_e_4_eq : ug2_8_e_4.toRealPoly = Polynomial.C ((90 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((2 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 2 45 1 ug2_8_e_4 (ScaledIPoly.ofNat 90) c2Sq_s (ScaledIPoly.ofNat 2) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_8_e_4 : ScaledIPoly := ⟨[1611337488873883752511939742682855865538681607361, -21374248401798943550990404209512684652916855040000, 136933982481935726017145667341855082676040652858888, -560975515078129357148490039472722560762417985280000, 1641970546182848406688890115955412578745470285006108, -3636595657308939592072576286219235218671253955840000, 6298885953891394131306859245627880264746134170012216, -8698727520746588568953971490760681644772089926400000, 9676542543753430711365205714543279825622331712515270, -8698727520746588568953971490760681644772089926400000, 6298885953891394131306859245627880264746134170012216, -3636595657308939592072576286219235218671253955840000, 1641970546182848406688890115955412578745470285006108, -560975515078129357148490039472722560762417985280000, 136933982481935726017145667341855082676040652858888, -21374248401798943550990404209512684652916855040000, 1611337488873883752511939742682855865538681607361], 3282116715437121, 2560000000000000000000000000000000000000000000000000000000000000000⟩
private theorem udw_8_e_4_eq : udw_8_e_4.toRealPoly = (detDPoly schedN10P3) ^ 8 * (schedN10P3.t1 * schedN10P3.t2) ^ 0 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_8_e_4 detDPow8_s w2Pow0_s rfl
  simpa [detDPow8_s_eq, w2Pow0_s_eq] using h
private def ud_8_e_4 : ScaledIPoly := ⟨[-5392868135265992265142234573476860563297441411153799, 81710538186933697070068246435531705531589913202451620, -595492624605937012742603536495968950507537283045294292, 2787618027624442064069618032455157216962419057188252960, -9442743044682830485050850708708021020025859092844017572, 24715327006024389994990478702531318295562832726649125360, -52091064060057276160095268101294642337214334463976801944, 90881234912120098996232921827116325583981759298278730720, -133721197386689113626037926381443111861230216066867544330, 167962209454008372079769287823606648756939678669074013400, -181360851020032227553677822527343263111488999428861085744, 168775993838042319914949477591864958815282144364239690720, -135138348254973927852109995574512953818140560848763884772, 92514079075382300304299592112671879111909745792610085360, -53516724419711907018159915565685244126185534597406219592, 25677524290598055695106365408079911784715758942600092960, -9939508923712814475954843637607286679849918455242064999, 2978172718876811136820955974270975530998234560771091620, -646903326551715111624748806025731714413446131839263900, 90459819986800000000000000000000000000000000000000000, -6103467967859375000000000000000000000000000000000000], 3282116715437121, 1024000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem ud_8_e_4_eq : ud_8_e_4.toRealPoly = upperDiag schedN10P3 8 8 := by
  have h := ScaledIPoly.recurrence_eq 1 1 40000000000000000000000000000000000 ud_8_e_4 mu2_s udw_8_e_4 quadPow8_s ug2_8_e_4 rfl
  rw [mu2_s_eq, udw_8_e_4_eq, quadPow8_s_eq, ug2_8_e_4_eq] at h; exact h
private def uc2e_8_e_0 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 7, 1⟩
private theorem uc2e_8_e_0_eq : uc2e_8_e_0.toRealPoly = Polynomial.C ((112 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_8_e_0 (ScaledIPoly.ofNat 112) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_8_e_0 : ScaledIPoly := ⟨[9025, -33440, 49026, -33440, -9025, 66880, -98052, 66880, -9025, -33440, 49026, -33440, 9025], 52983, 400000000⟩
private theorem ue2_8_e_0_eq : ue2_8_e_0.toRealPoly = upperOffSq schedN10P3 8 0 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_8_e_0 quadPow2_s uc2e_8_e_0 rfl
  rw [quadPow2_s_eq, uc2e_8_e_0_eq] at h; exact h
private def uc2e_8_e_1 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 45, 2⟩
private theorem uc2e_8_e_1_eq : uc2e_8_e_1.toRealPoly = Polynomial.C ((360 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_8_e_1 (ScaledIPoly.ofNat 360) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_8_e_1 : ScaledIPoly := ⟨[735091890625, -8171126700000, 42255769743750, -134339962460000, 290831083154125, -442080302104320, 446771500231176, -189742630584320, -291566175044750, 774334021848640, -978054539949852, 774334021848640, -291566175044750, -189742630584320, 446771500231176, -442080302104320, 290831083154125, -134339962460000, 42255769743750, -8171126700000, 735091890625], 3902635809081, 25600000000000000000000000⟩
private theorem ue2_8_e_1_eq : ue2_8_e_1.toRealPoly = upperOffSq schedN10P3 8 2 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_8_e_1 quadPow6_s uc2e_8_e_1 rfl
  rw [quadPow6_s_eq, uc2e_8_e_1_eq] at h; exact h
private def uc2e_8_e_2 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 45, 2⟩
private theorem uc2e_8_e_2_eq : uc2e_8_e_2.toRealPoly = Polynomial.C ((360 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_8_e_2 (ScaledIPoly.ofNat 360) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_8_e_2 : ScaledIPoly := ⟨[59873693923837890625, -1109238961115312500000, 9846287015062878906250, -55669292779023412500000, 224674251295084869296875, -686809670387873751400000, 1643520844410136206662500, -3125905561695852662760000, 4710128134585436829693625, -5423281626276769661727200, 4134838800435720970367126, -381409682207087539007200, -4934862259574445536881125, 9674185072307722339894400, -11576411863721840111871752, 9674185072307722339894400, -4934862259574445536881125, -381409682207087539007200, 4134838800435720970367126, -5423281626276769661727200, 4710128134585436829693625, -3125905561695852662760000, 1643520844410136206662500, -686809670387873751400000, 224674251295084869296875, -55669292779023412500000, 9846287015062878906250, -1109238961115312500000, 59873693923837890625], 223581072772292119641, 4096000000000000000000000000000000000000000⟩
private theorem ue2_8_e_2_eq : ue2_8_e_2.toRealPoly = upperOffSq schedN10P3 8 4 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_8_e_2 quadPow10_s uc2e_8_e_2 rfl
  rw [quadPow10_s_eq, uc2e_8_e_2_eq] at h; exact h
private def uc2e_8_e_3 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 7, 1⟩
private theorem uc2e_8_e_3_eq : uc2e_8_e_3.toRealPoly = Polynomial.C ((112 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_8_e_3 (ScaledIPoly.ofNat 112) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_8_e_3 : ScaledIPoly := ⟨[4876749791155298590087890625, -126487489320070060273437500000, 1591450157941017853448730468750, -12931870679569857582754687500000, 76219150515579685135007822265625, -346854528033283068821965250000000, 1266326197798952548914730331250000, -3802555362741220144513649910000000, 9544765952024266675655169782312500, -20215805345149785002517766126400000, 36226175862687548754674646533685000, -54587610084025943850413544499872000, 67650213182629448050516649001816900, -64694755873390153862744517208318080, 37184010844463763110536183334339376, 14467177641246974210212018518625920, -77271203161919085566605416694285650, 129193461910262301646442452600964160, -149356208710216410863958017859486252, 129193461910262301646442452600964160, -77271203161919085566605416694285650, 14467177641246974210212018518625920, 37184010844463763110536183334339376, -64694755873390153862744517208318080, 67650213182629448050516649001816900, -54587610084025943850413544499872000, 36226175862687548754674646533685000, -20215805345149785002517766126400000, 9544765952024266675655169782312500, -3802555362741220144513649910000000, 1266326197798952548914730331250000, -346854528033283068821965250000000, 76219150515579685135007822265625, -12931870679569857582754687500000, 1591450157941017853448730468750, -126487489320070060273437500000, 4876749791155298590087890625], 9962482618081951188323785623, 1638400000000000000000000000000000000000000000000000000000000⟩
private theorem ue2_8_e_3_eq : ue2_8_e_3.toRealPoly = upperOffSq schedN10P3 8 6 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_8_e_3 quadPow14_s uc2e_8_e_3 rfl
  rw [quadPow14_s_eq, uc2e_8_e_3_eq] at h; exact h
private theorem um_8_e_0_eq : ScaledIPoly.one.toRealPoly = upperMinor schedN10P3 8 0 0 := ScaledIPoly.one_toRealPoly
private theorem um_8_e_1_eq : ud_8_e_0.toRealPoly = upperMinor schedN10P3 8 0 1 := ud_8_e_0_eq
private def um_8_e_2 : ScaledIPoly := ⟨[6620390356059110129900213085105675311616594551495709543137844909121436206641, 7751653947859741030410530307658473960502877594036200756346309596501499928840, -5408161014957839987747890737505147956563112718239782780772881088614583066118, -22623134805591158676466661369685236375517843827298440169504117997080851258320, 7599926193369734509440357520562641266460270217041526396696492805720733257841, 36078237398063596537786470945453380219805091702179743344257305639638715136840, 5089213281243045227411791128757412581052199163829008601946007657819946140600, -28630252529488909689656658045267999425976809461130429934109674204602933676000, -26989029756801240909128228379547750714144923263480971943627508861579206390000, 42907101337636017610471785523483292422265600000000000000000000000000000000000, 6348613058661495745804263709723730550368000000000000000000000000000000000000, -20545536000000000000000000000000000000000000000000000000000000000000000000000, 5544960000000000000000000000000000000000000000000000000000000000000000000000], 7569, 640000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem um_8_e_2_eq : um_8_e_2.toRealPoly = upperMinor schedN10P3 8 0 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 11200000000000000000000000000000000000000000000000000000000000000000000 um_8_e_2 ud_8_e_1 ud_8_e_0 ue2_8_e_0 ScaledIPoly.one rfl
  rw [ud_8_e_1_eq, um_8_e_1_eq, ue2_8_e_0_eq, um_8_e_0_eq] at h; exact h
private def um_8_e_3 : ScaledIPoly := ⟨[-85670577999051444170263709405350038236416497805565271211471282664039307712568132082453884933121778884140712861039176919, 1162695138403478262206799736542224464365327446595187215238893029446749220103240683992789475478045621885029364874255471660, -4732868255030085635026511423204654051167063399563495891220519673950336072748235029393427373464025086169299476163604300014, 9464464402250076179128402232948881660726871903958677769649827735148853281911781754113835025222171253723892664476412129960, -12055452086600802239358235844280126026186602214412330666512637342252199638664524013252400739270540985925626912887036134785, 16745627925572578028288083655514030363532364612424767971246690283325949974408928444247025622275343026227094985099869594900, -29016687644439860294702795144782563594632479783496746529856378553920763718629486877612165341546212243360474634952636215880, 32349641569359353614540411002516109723590934640910967469062010082404095702019959438431595281600863232791797072424696133200, -6816505383191552162043952919962546734990321305108169658613158899638133507056985341330027543273760840922267847681286173785, -24359003386169981637312308553487325169147178050397600627555945680756192487142265948776463882039595863378495170258021725100, 30305652969583430666501118527015130174341229034678727981410262917994748975260862892815130398415641770451367124774212360986, -42038100384206220361855429011952895477929166175292832060781438209558683812347181399847037807784827330475591966997774470040, 91908409954349290667012954824800047130184210276823659832233331474954230002902048894507860047480425162943727043068701642081, -124323675319851187775740663298148701343907132686115057607879295073329729742625248645859018415705367115719335194170774128340, 85361537599618705209920586176372942313811232068659190850196957453671325506291203233657046069902778344254173926993263461500, -32566624959046137134782933433890823127890602179310308686635596830778378621373614281239750724608749376309304352245415980000, 35337951679255316198652592960950214778762912951930621637629018034540205738312998953457302249992842176013385649217656150000, -55011785217915369139488036592347671972784769545939860213210959989998776994674366384283592942722007889283500567887411400000, 27732834034182933984788584017347956548667258397358415146156573644587836389679384720005856809159724948049310278205761000000, 25274577857819653757690252397728514005837609538760199259233602590404088331747079769120000000000000000000000000000000000000, -47749898422461843905336988241875286799864097102452577264636649168895600453451752393200000000000000000000000000000000000000, 33658972000981851514471248193139185072581659347119600000000000000000000000000000000000000000000000000000000000000000000000, -13024343102611387335694323547787764314045072249354000000000000000000000000000000000000000000000000000000000000000000000000, 2741576430384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, -246638031142500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000], 433626201009, 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem um_8_e_3_eq : um_8_e_3.toRealPoly = upperMinor schedN10P3 8 0 3 := by
  have h := ScaledIPoly.recurrence_eq 1 1 36000000000000000000000000000000000000000000000000000000000000000000000 um_8_e_3 ud_8_e_2 um_8_e_2 ue2_8_e_1 ud_8_e_0 rfl
  rw [ud_8_e_2_eq, um_8_e_2_eq, ue2_8_e_1_eq, um_8_e_1_eq] at h; exact h
private def um_8_e_4 : ScaledIPoly := ⟨[1956382543249275840668798945807572045079253517660655582124867234997746376866393182556951869226415372813519630364310499765233972678994536971454363037413957608607949143, -67744038039047966647214743998897629933979096641819957904988532405548001249510273536830449242540896266154488105656341695971082058019529927641018235875219386438964521360, 874016341038411423874398478490404220676394261571478598497498484222037564271330104086468113905047752636219383497775378996520056791346282369895927407357827916808062254116, -6447394965015087746798768164588013320225264996806689268002666952536216722084990279092306870889719265003294378998571172591087903331036669291608875964875647406390802248320, 32159465851427286296391467610542332283128657557838940461549315611873649861381502316116020586142542506899870022436360276160858982478399287662194582154161586163080973516238, -118818816665534598614902908348905540787467246043840610102882296356952244902197758804523985040587032758583348879027633908417062389304447934019764081933673515807385434793760, 345484687868349531795444664576664511395239878153284197396739425148338314428031507861529655485278332724458594581542519579513913491044969000821288843670201451397709589461860, -828209730438162362187088762415783541984820134781300934869219369804233307893156636272670841808020092672883682393875997745430508963390081584955743937520393684818140926651200, 1700011239637968000458405299501348338457301576153234488983457330850434238740397204045635325582608474496684227828618236106310236399700148499347746644651090108919150703593785, -3073417402459376772742289831906292563579593992364373200324002649021166147361932185902551230570903876848872092315094630136369297730240176671715920183292195216406035613913200, 4968392640526602214830095513383477529862734475534265154698384548939722965852169705106315730137177935637477047268534203747302094539374520099070113689207657135125792115599256, -7186495062345730520316211165233101905792781351705973121380467908096418216526604867718828798973267538451685778241751748774428137265748136473111263564662718629298806352157120, 9190291777569619314903743661631549538060762630772562801466581986256694271137523663914753756254960890751774734057183992443563523020152396258182850889205713914583050223112932, -10123194853100434897706022394664850869448277305118130440308979364938478594468112428291886149711174531349598007022082605842277852084805350904339621056078764259313891413800640, 9012760864311631514873947799872566388493954033734591435894574010329393135389232138373364610514271294831221291893338767221916390939176671929434131455006990746268966534426856, -5031036497483706949587452929617058192058355863017310975937647978772718182208731009503976417562085440669780204924877414779446989967318803003869064799147687171843066603285120, -2269938639085287396676625003702878213759742940437416292227207485097584603397279878427390562721978060813618885821059625027421459178142595773022391452337142747683285967369415, 12660416317521117365586692538046033642169328643075550572457940588556772381797221431614506430203226756128561957155716146050466281770524291837302120013567171461197843980102800, -24927308715094555862979817539459732736975933980810767402037302418632099641582534574558883684457825221379984238311817633986205021771423242692651935355693361281120257182110540, 36943406375799611254850456175323141999715119869638851639811940518508206175335516202932054176966267318638749753780313883346087095755909270931383761421292073209538146160460800, -46313700541022531705062199789215049864258585643753843118455630338909352948172907106790845366646829351547337090055951992434319480307442117539319132324955130519904332691688562, 51164512138859642876824439126423616209574955238091453004710700664764883679399016104061867921836659227392704378033398050923600088723034968020748681955623003196721259648150240, -50535204252311351508373643716345819145785475456922018949943680466442436833878222847658729715058454982840545434731172860603046007697501513926891139589831253322978680857559884, 44451559560809984699342604558919555929481782029948754196137271312747341092624773419867143162622018391754957200976593655948987639621609236908347585339634373850687749883871680, -34019231380453143775042958398748487533309356957933397399543382369769184453095073926568253977800851089560760769182902988289436638466483348798629603468385166970012720732678057, 21365388793047797498374807922061643329409158540180240222301621671857129461449303491059015167415268776461166124531851732120707094473100572489960185819982121860495757298294640, -9041443616428175701689739514507003679311825658468756209767366359044029770050175503272797697116245586693126956211197134016468337110477028402463694680477907971845763489535600, -875949975795773218774985322704244721085346838618497345762242371301981252706960208946881506004622639623244593074580844298617534493467951245719727086492779277497289699672000, 7310699382373215205867970061732986378222149276515433331078919872831055924419814120401345342226452156881710879320097467344312725215744506028707181350669939582156770080100000, -10141429175720216030863769738283259216414007118651635300806480620299141954264351731701904771189470787127912838454191298223854955054674993236998697313689962927148929999200000, 9958929509394256795890431596054061926924245836620683985582221977071484656228854260388200539584645203141216715959787512623164680275125137946172461232481755474381292724000000, -7856762581109995625050445141897683827467574014081498733864826778324971219463755561902435008959891434020688985850187360912620107504541654791774594361196167269010022160000000, 5115498103468825749960151135213267383692169138884626894652481761302032221238403544745952520093403302485309013433278704168593480707570793278395303846404937690966546300000000, -2751172572806350853602970812028322280451736748262422301777955304014516991728440999192821817786572010520371986744531898911177957345856000000000000000000000000000000000000000, 1210614661274575831402154561388181462877157445076728460966827520349196584209257935552359206311129993925793597086602612240640778885440000000000000000000000000000000000000000, -428714266636471276914123252198607864603469702035379268895728142090591503186466560045821120743133760000000000000000000000000000000000000000000000000000000000000000000000000, 119185999102882286798598575293336839153361251835662370011283782028210133095713774194220697961016800000000000000000000000000000000000000000000000000000000000000000000000000, -25046685716613715992215436319186144841464343229167510745729600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3740097733916191463171626549272419967327017688615568483176000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, -353587542444120059460000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 15904742676226991310937500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000], 1316221775410483708326567, 10485760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem um_8_e_4_eq : um_8_e_4.toRealPoly = upperMinor schedN10P3 8 0 4 := by
  have h := ScaledIPoly.recurrence_eq 7 1 36000000000000000000000000000000000000000000000000000000000000000000000 um_8_e_4 ud_8_e_3 um_8_e_3 ue2_8_e_2 um_8_e_2 rfl
  rw [ud_8_e_3_eq, um_8_e_3_eq, ue2_8_e_2_eq, um_8_e_2_eq] at h; exact h
private def um_8_e_5 : ScaledIPoly := ⟨[-9882042720495617109482344997402789992468917395038243009925025859363041936723443840881894985904004341799568517260712584246675810196477660747534569871911689956743058789827274868217174810686604136596110914156454743244257, 498781447254512366383257906949611231257318491322954383018774423901695927252417805319979991434180962174527243069170511193841552205629540373403244287044912763355896795220356569976254581652392171911330744216984151258608300, -10923487484926363267369721056979626743700213074238583608045505921066841226204365522253349834788307024887911731187716914687363612612221642957201919353817885074929197184479444818746639485432950237759943706989015547157581640, 146216128100438883732502417563976826276675759277541814282232201754046950948657587137735264170417459395119365698247402176339597042932096573331792911842043871457530494439516346704453309028087146220186406528825686633964526000, -1379474493689752899216889919669093044905416742287313906189240889697138917774850665073811436779998949593260039179933893088555813624156417532547099504625978585440670961194014472234163350928742515869309236116823757422354038830, 9918449980859048807709029714464710166385303551480875639694048955198844695222626919176978863234181923991779249552951858692762451927373253179842667574151198246557170271316902486173577114111726709165327211624397859774677577000, -57098685138389179441278043678975453172721310129305362060217309536081151961110765796877096839992760599823939462155553055336466786635135515051148491979515490406076240005605959635493004302630854698630855881039944855015434787980, 272333574862980362342840083648143302677401585157143476181697381273966646699683389765691573669230511657945011814890907275749786355577107429678457141497977935795447836392194286609716641188561509700874440410040140058333126662000, -1103644973697236660106149655978502316882622160879777783649246178777024184801090152437837842697772768125388642461399357049218413798401906619449469696366413554766062281475083287066203175134711526638081061466178592019128815435165, 3875318428686993971878044751806940480765653987723037377602363498416557067989028468155419287965603519374525218839737192745827849924797514160819333695965971757582597274253534420493557487724571529982807590545376228427874366813500, -11977372021323180579561892960997720226469526680383910473439429313764403716287063910855365647079010326715332549280632931499065066306616955044998617491757465026977009734759723401424569313299698660415765100089131989235641971503028, 33007011624815380054833955062889055042640484980725993524104046913473729270034876559120741269099703478848877256600297425294005599969569506927489039717372503940159334093479729854942162905817882987054817520917495459977720484083200, -81979516811383786104668421310145823150151013289153938174030220768339915869110598890830923410316670289951436445185514431500923886351781481763598004714147385017002285888488273948892365919111406401599506116732538819782072760437320, 185145092091462122829216399376524640371373690591425168575486395921016851595865995748476788581464965314256666622035197704314660844394538981760486555327725720334360115591980133178373229357402358404331781338392839662482520180348000, -382942254212400699386622285114424716748606213926311848619254481012856784447864424760773768069697875834999214028915216227067593038510906116420455701766914814561694428774862240885645462471973045804984633641083037795724385625942640, 729367889968015159164185534821199948676271157558239288761600374116048403250242131825881963007905289127201625310680196202904421257050451592966158899829483252100879760472591278645578706134844462042374027913741344774262927237016000, -1284069481047712253331313630338992089866087026346418858433173900030954155137451647571357940555739013809745748579060105740492395523047623697233062299188021446650135529761106917568440019321388512622273902612948111819306976143734290, 2093644571788115052734605417978622683201380773538564393529303488010026185783433063331951186740741480398133101250395725893045281421729734103876568866751486548849375979995257420535311550710692175821772998722136348631069315089151000, -3160953804995801244184992396259771165956982314855176103646078721917173616366531566151231711753152084572688981997866833260386202503500556209234888219226238592820713683038860253214419576577241908256124728979702684262553970867510720, 4406177985194427908464951645409114584743301682247531073806895661271996485498523628049916133675186619454856953257651227327384423032401567088823751787918503929031777613400062163146029144316979409857091869184131290456692371416868000, -5630025994865596060425868971775073125078831032965342091087406061861846923124489525419432905405755903122655770699590905219878654000013256117329084746397965967323125265329198456601543349050352408328270014478008599682218926869086292, 6495445753123253550280166823032257268592740307451393204613427528542622432870901296421345041571450053162460613841242709345068894486965273787365497359344628339998052651879138051213486721009505625449584297737032014935545798471074800, -6545930576536883722169472214648982241519345358014069427117136221017643525468094895797096894346749402538249360509951847002019384766197912438534871210031333134383328145904219052026550819199168521880200822906837791920793424851959720, 5273052137870659813693519921782468991953945766628599470322771728693256368241365846192748950398992579909976587872980439929444216678043355151705599684972610840399817134880593442019657894030699901766734340535071172183131636163828000, -2232335139368448417304457656232197516358901433771715785972151152344536423702395418593702659710352845582440236822005383525694226519340610727364905621538932752340223825154463690545357956840965540901491157079488650686479473100394290, -2812447314223805528735286964424241026943549936386706426834755171583369995627456849414146930222155900869838256321034458692203147518132181251962654532696990547755760862662374273718493590279155490131340606024171017741399600651649000, 9754830450856347179419029024729962693934075510715489024010025299993274620518534998338632961362382866493503046970434333310642703375708655312063159224920564357776912189996781050247362401997463479132671570031296939857261727715092360, -18068559503307317869672412102620161482582845015638589739319516503941593231803545552407384454428649360024114248337852322737720369860120422560704832707567206040591316004102712361070531561045229453225087358742079523085142075680984000, 26828263269552483287101170405063823492772033466873694829181819487646190298900608989340574797945078290842936350649208318497985303317086592085247779919608353399340609572124918021664305541032548908159203031716003797118630954170918680, -34843546676383091183195092602112929119380237512678929961438386960587549788269800428297269352392908224087368004980341233919411477517096754703377711562991973037608069575083153623794524021733137127435554791603858398989788814197492000, 40886380073646685982766055148277200233325808404581323787981868002280949203832436936614168271312107302279173514443129203937172373013075299976998316827190936265175494588372476211197410294840989378772382545937038515614119801860699472, -43957832099960854004448165463999207617170688364134290288650712108075217786109391128087880742078996681263246341865367269809611449527306872856951078711788283490468255607786032193873524954808511908768984343698934840270923989472916800, 43521740884338277542415536617727782558673553510593968187121571935519422137902880378523240646978240565416482867628114557936656059038877368167669815696549218846102866906304363376808485234093917509515872404786448497277504454443038835, -39637737142843329863173001623425405842597742249952582232284032046510763445877996135480939317610215133718161697780390076499447740448129606027481744260514368552638247987759717054152328499805869355858216532657507282339778247763746500, 32953310275031674893485596583622768290127174625106793429090469580620317962632754261966914644667930567492650670702974684401461664333005440807067274546384417497733136898907176581604227311244122422785041266521863013931280215062204520, -24555498772741536079238977392414825414467623132368930947113408257504021797731692645569203508419121357437224984741223925789702792817298614965466249525150043349255892408961211338570948552320625418419503595042724059485616068416738000, 15723814354076298293341893701814637040902263129480600086918071594620083964985923879228598268960278655439956819920237013190433342863678094356959658684751998592390372389202594517974015785615400671868893895436710389935781037023081170, -7653693503585758358373772016222054276009668435732489911968382604602692090681400259477777125493396653442919081224576669376031164113690734420345230560581204225381192232671892440753273183856974241791682786302211726910373727999223000, 1225181061752383343960447723643742673554024930082035647124131576753994021280792947110190571080319145588918532426696272920822589013448984817587507961970739918312057213876673053296842685096179594690410565153365082947689255134779860, 3126525709981420233282798726565466688942598758222842847504470970135806530359713446592953534880603700918131347894633061149627071173399993287578478909846040993586005389952692971219117992877874586672441731502053328193933624259766000, -5416629668846607817275572091018644545844005618068959872822727058081742511319857593834187791884559134838618817239121745231473164432081007519249869836573635418744872446288176056976144078103447136139298785159032128702833919680174257, 6008907729269000782077851202292282068900088283107154418862263827712953382267550703706193760135762177476779622063593254003956344743553370753486198154825036688077981754578963692410810018336370047119403301490951670701316595082608300, -5452288865103959506218109814051261137677766299065080933803062716146599381985254263987443942657175278660882479108247337873863859905193547128225532181590274422993886353168145700193326697018335211443791805546047956316521124586696500, 4312473321388736674041734830953499984329825703329756561371306579981439177001966012399882089997814663874058845323774056163000040246369117101725682628470838430744302379156590724751992719679217905873801359618035960405408925795560000, -3045974641659288699977234904271656666052693661607135929307094276536250895643435131912158102210469924926176068022137554431211675946788477695544330635191290200527287338685639279873459600154442612353683985865699986500086270963700000, 1940524894340542490885662500884293049639251027040950125470868834081532160549586383638679667116183378071386408195744467975291957794630940660466249088193866687530784626889010036166209445706575984350195506012832782042457757963600000, -1118913017444033040499030901405674717344382790942644729332383046954923276721456465241455164435281560500408174027401889267641623593015268814926455802540484967533853960322900242511043430496228124407181229387341451508426635570000000, 583800466339590904597122497737741076311656561310935178306591621625684832951586030372585470388860763937235763123926503375507576643928954057614077794506966931674458462094804307930848842762032074939056746135800782086693387600000000, -274915235766584422178787428794303525843302771101392015870785699227600923508960878771618218131907356619596392499963161451717769368439075181330236312089090354017084892063549186184723653847676266625757692057262453885319116500000000, 116329102512017691418747329180398177512351659245041627972743057596944342135058070321196476356895625497195151823074442573731409926685411840509322392765622737971213617564957178447053074552293792484249376010144544849360030000000000, -43966233052523914690525445189560445944487376290928608717301217638224574455301837721852319223991476521281558332144588021264118710757614294473680600391066139284526814926460600584370591169785857548404359403944943717268570000000000, 14728224376624125294185737670857658662766598640439423850900046084672139079970945428256742483319704188151910919673657362655216629363976282444222986423400948237637047554845408219842229411200000000000000000000000000000000000000000, -4331055615341660139147178186907696320293503978245645037371188650231412027536704541004284147192936674190888957732638784119245636239438072437940672296912070724524747438378425566898590116000000000000000000000000000000000000000000, 1104544859618439648650330718473385366330266186098194036322235602878792670950258103357221006060002657443235424032426095004416301568804086353922405923480000000000000000000000000000000000000000000000000000000000000000000000000000, -240538242240863292206953440796887218370548455314451605536688603714391949143589179310875342054079162885493657491770384819806683499769437845410103158520000000000000000000000000000000000000000000000000000000000000000000000000000, 43826243131206386754495461762525972921948675744323628584708708251666314824645541761439178107089502579558348949060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, -6496626140423736741244050772396111864374114085447949503383558714557498541537917769555638941374774868232847465150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 752321621952437172695564224622879387407752432336715316244338599639191343500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, -63817377154963379770506467297748284429922479830785546552373406483454952500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3525543826386678815818930578000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, -95149620314413206676931365031250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000], 4319993490297072744023016278334822293607, 10737418240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem um_8_e_5_eq : um_8_e_5.toRealPoly = upperMinor schedN10P3 8 0 5 := by
  have h := ScaledIPoly.recurrence_eq 1 1 1600000000000000000000000000000000000000000000000000000000000000000000 um_8_e_5 ud_8_e_4 um_8_e_4 ue2_8_e_3 um_8_e_3 rfl
  rw [ud_8_e_4_eq, um_8_e_4_eq, ue2_8_e_3_eq, um_8_e_3_eq] at h; exact h
theorem upper_8_e_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 8 0 1).eval r := by
  intro r hr
  rw [← um_8_e_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ud_8_e_0
    [(7, 10, 10, 10000, [4205046140703060275609716971923984144, 18141470735820039732926664381679647464, 29160572551081461043183537554244164897, 20647365457515043990025949851145323978, 5415765501550562404159359706656822401])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_8_e_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 8 0 2).eval r := by
  intro r hr
  rw [← um_8_e_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_8_e_2
    [(7, 10, 10, 100000000, [77915641289602491711974078289893236933613652425777730452495301472195561379830016, 947560621918482721210130464354040552656173789011980976575122474149561574425210112, 5307702424020206408658862052481772494922437376446545286655775005938373377807073632, 18117834541865853976421004507901494951044972058152162082462215089484468921432466320, 41996346943860159498105820266927273977954658615963725488655434193198170833600933561, 69668574162885081082559793379085918587217551524259391560679074382013436775786563980, 84842277019276285050655100186839067529431456142596366033864000594611241187691097718, 76438960367952200657337085416059472023909967229834825984903798402107270852078672996, 50572783182192674630348068520935595668244061179860912552912092992560692601682749401, 23962520988342073915411228375030276157063072130482820817347802575136944828813362120, 7717493183608052421259237433435881228247754991769618138454143619959217245023807200, 1516507496475633189482080133365666582240924666906089447169626569417455417452456000, 137439814660535915282259736887384718398679439584325638143697784569247562803240000])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_8_e_3_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 8 0 3).eval r := by
  intro r hr
  rw [← um_8_e_3_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_8_e_3
    [(7, 10, 10, 1000000000000, [6236343898745375558232038268939548167480339228997139536719675396144032633334767727748770965563444418937678625098127708039017631744, 147317045825466284958091144222291717438998477414413143981267474127177506234082631178066176004982482057370362171437355818231688722432, 1674448823056157663941433101102903727804962703533384948399850284855662337038563015272650429648381643219471433501949116439547712210688, 12189231905053254974982421535532695260943130239056743486619719441647427923567317260781632280489343039897570996233586750890667802914560, 63809692054683636954733394230802064779588188383681843476578549106627943848083389620787725323173681295686203826053515121063537080222320, 255685077474624255876452141798901118269835210266262265874341737971050479606765607189794884050227047467997516051593744386242785887323192, 814944934009750592213287596211207421357825494502347322349772992648747864316517326328901345001379944617165504055016641885677899898633161, 2119502215157861370043755981993217512435343114027426127914495090073283573949343025877358255937575187593725013907250845378731712547871094, 4578029873911120791169537717107394142367909153893199011410691511395857522498854196448403694879163528619856953970271689330180025224244295, 8314502837281113891759504167113448872828385405501679477785907705892873436564509147997236932482909473898086623371720698967602335451011940, 12806718356982776462008931296174448546214541385518702704582265003090579029457736679170627045605337124291742509306385632912843461060634663, 16824639296000274464250202624068876646426211977735018111533009023019426697948760605956895928628168891978245686433257466579609582993152374, 18913479042841671029817129131030883596986063479640384437290006696624598695328504477240407343111771769955613634383830698241002309732915481, 18213335915828763688715778662320414155460359446299678289810425376749661865802724071790025402142699362398828865445188345525000068558281560, 15009754773266543412018122170580219982008163344945098496959330312795487577661255357915352504353826234843299167801200420192130327798544800, 10552632025129775993715311729505343342031759757160530053792293875481593980504383827678589850318137460087657164110742536722980542904360000, 6294157716615284742966804903786707916248184629881180503302621395291129590639101676232929179058114729094730566048271808206017883038200000, 3158076743928374301880243030869046238581162502354074460546170393126181162990172081867989458694953039957538354018282394789309041865600000, 1316717404612884528475081070718805166842901037177573594752784367711204155052004861016892418822558457651365217532297612291578914816000000, 448272562030405226399854545105743691994182934769500682317600466670725470401441566404660826505940743948942382003619535681725767680000000, 121491237721397118500406827886367032589817225113960757790523660449980119168367352273891368520540368525674121506474395257135352000000000, 25226562999698878244211960423141140491238669851471419926737974382427456202277933538226401139216134340333790762896947701320640000000000, 3770788890952595837426933107219155932902691080331042231737726083533106228067257840881784983571483048047244170081827887770880000000000, 361410083343779531258756262006550235128635527081520756609271415733929934196464016809272827909226863420935522083576969740800000000000, 16688791094689017688592003749527585620709029971470653943116540735248766211260337472102324179627025911741273029828239424000000000000])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_8_e_4_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 8 0 4).eval r := by
  intro r hr
  rw [← um_8_e_4_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_8_e_4
    [(7, 10, 10, 10000000000000000, [306959862814467327413998737977992885446398268636968351073461987604788051916428576268074419516895309258364154495094913414309505702058915352167314624732222788488282539863606365881595527168, 11904711514143411192184377380602461816252293154648352338432995554706712206942256697368038882391748727444431261821856183629086089391485925632832433846934632690377183022825119685554446139392, 225718214016023591356926650287229487373069072730986006514961950758628256624920481869941610034429691933629610490039487493540738951985571246685785953347133750229556747691784112911572007665664, 2788175114197258796996287567825396983516509207157929210913684018244132589330187434166174501408492199879916045275020769178931428063317589358572230799439224223094572392190763305659919774982144, 25227220154625872276656206646995786636807437681187819184525980238316775305469355096005196438976032470602500530892271086345723652985627274791905223015611640400116451293907463697151633405209088, 178221993633840044874542900688857085644925353552299187282052897786805336634785384665502917356782474081596519291505828117999039520473473764742795710504588537301940214105655034865139786085949952, 1023343875302508808195350938885022739915269418315105243884409085307585657840104156765830815015382026528224466701577236561341435852713836998066913473299087713203794560480725917668595625436112960, 4908623492445842496499461069387092762160119494193121638220132486974786583252281761694646311333471407131351241022405232680745248577717010458309639759256875099044148230851892197899947719293415392, 20062355132963810739856086240589162860194936991310843005766041308012679310922635005481519196410445750210467105003735716953181247657791731199092757462200001169787823090679078639963658598486306087, 70917544246526416510011969409251196244701214895753301994661514880012085477846534282171370700476234265790382614612334540279852871408172682120602175362544814819588424673867624717118944581663593224, 219315275715864426210413677349393568676684197362894941302953291896923722635907719423032594426087777135166876174287730722077418367520774585388754215791282408187750439403590688076863406630045685060, 598772054621427444314769836739154512902430329613179181850429827233654390308519698554150181485608039621070088525719704987075866712824398866717544363776810658659920534837940658087334937735832758536, 1453693082678215671163073343805924858150143582954092993534736502076904292842328039410885907558614556319566207792351771740347609891655449977339338457714772716519015948427463153046766515132342973098, 3156680504888187299952484756447210311775577098799529666646057182117909687895983588503549092412296046513108235315820374015757974729447540701773168245841575390657144650178449387873927380940277567208, 6159926051619712297344604082745843581675617493552165661133276403512248295961628323779018062956227939525909731216581188203505697993853035687979944128798600751853760627540482161504636973092921729796, 10842980163721941159101829792488503777448935696299699080259634415143126520391044216437134349224162869220041814905028309332619962229450538232681459452827275821641193212807468048535028383105669363416, 17268583498799241300697179006976389345133756478847384059714646258188238865113771364551428083033610439666441026118613191413544047542026977932549792191872793746645974716594079515108705494182858971303, 24941245450889331155016594427648220420229330261041820485705191058259712433386242999360059736832234955457664022426037725214390463854702081123393133149296322462215935292289966313781862410023344436560, 32726305418872987956424601163359621050686830294086938045788041702857086396300548727378018953808213805204723371334650112366067284812154993684977168241591639960994983579960774235959916973905047513600, 39059494270031119193850445438166801491428334900570653716155961193776437465655001307711241454831381743131436232824243288178209487782641250983050352490065805715564362601946542360231229187203400208000, 42435129357780115448026385906769792952152675753886303186141510280625586455911035315136536676081630289817076499421242541532608411384190561967770266235070275551471151422451747717749556209823650320000, 41976514026520512916664986848680740560930902163861089351673972538272754544688165140296851859279832177594940818305343153267637550656944445582825449879410323220238592829654317773387643639693801600000, 37798879637313386348573951505379457830882058768500324030770123588075225591791384834696334582994397828569764017738034836214838922334655066992654285291579494584718894437992556135920885345491712000000, 30963302767847220350808810698082117249107854670113137146163938599044714540214886236722926227758869188366387354937421571585718455214886892168191030985214008971762980954547274102824420096059520000000, 23046280653034830044076616302393903698484770722831263656794064963272426563615470378333636694129873825455864050299445753176293517559695928305686857308903634021222757594894797713724312911297600000000, 15559610623721187582631381800912142564161026552436793481319571135546186669127854963634434370450163085290820466609363222287786513835624952513713536578967123154494616211730221899922288155904000000000, 9507056050949213873914799749144246725598982122065428347503419598277638730492650348769655423372550182086958985025886368993662470082179781525223478412212289774494215925741375909478191554560000000000, 5241558821403884362892781838609477650647650657100872308530128915018733261716013699125465095403449655197391584505561398531216438725972052433357911521963832593232891144702524152267750451200000000000, 2597918783962600740557645060331214721150826663586037820693434546784439787639686266315028155760712312386639601035329615486618958121015192937223928332775306659334475609964134177003526912000000000000, 1152197446788562434046452129920069313056123489679397692238416015622888980627043937486889253106625183502417047907081891362088004519561968782416489027980127810206812261096796145245071360000000000000, 454635264976283776750763180566440428033227707116647346012509315404382122641863112807127045003875205907274089275311656574330368087892064731192325027745050785817038401011668245347942400000000000000, 158460491622410070214649655323277525818980510484383445059456890063768617856886871003157389254038282892819585003925404953222045886906955487618274709381831579970979319697139486824448000000000000000, 48349912210487934823966242865941434822329766912488550186799934173660744932333369397599070747136888884215359623947471131438891182229409806463490885891756235652953544104214170114560000000000000000, 12768031267377647546096944148325410755232391808735803738828018747531177494649432455418609284092781737386478212220197107395711064383226095358261902270739810369362861691840175513600000000000000000, 2875228518968803825521657997376404266008940811759174655970362467872147892357816727697511244230052296260856696219145994447548337201287443807280073788068874301304885659430453248000000000000000000, 541338108970354790600017481579119452452669669144523329832131377706210322283636472316308254809922474716298464847175283328100915092792619280510942881107029423550072528625541120000000000000000000, 82916113576017681844198818493816521139329360409265988031937642662651295600047885027539893624875719169904228310113181321612835864587009728898594070680226369512665081763635200000000000000000000, 9926480533825695611898239414360144547397667416439558991051338592012429575738845255669500907865195306246317002801695245427229917255217053297603559268892536688996575780864000000000000000000000, 871426976761635391050813024277359155579413282870771029788077837172789550242762467297562913437138877813952302801736393802311707805140713557172860658722210450331630960640000000000000000000000, 49899729097244217290822901831908371701122724859729175819806277172389062104378492918815326073529676792648720236408282634902221408542693049830872925895589877633962803200000000000000000000000, 1398770479260164647853827618666622472648288778373112434103426290907019916817817499374255974886430077751014088426998761774543408613740931315426530878996093993709568000000000000000000000000])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_8_e_5_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 8 0 5).eval r := by
  intro r hr
  rw [← um_8_e_5_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_8_e_5
    [(7, 10, 10, 100000000000000000000, [457372889507535715734237800778659801457333666972223412322081886360510895932564358557565997408002179867130742505858826191229609502137732926282676817704634605895544346128983096926997217940253229318206778130629873641388051437812900254880090073708101632, 26392193165143437254197509871884656773875701972848361523510503362243203439050775207316413720609350351732400228826419941215645256560938905773102503106091692200822986795984622336385876700469597376897764759866470131656057051886811696505035899279032975360, 750111559055807036929675311310248220871418531074906685920672301615184952624458626837114277477472563303376512145507305302541003175523928886415831908891360632726077394321328301005609043248529549741941254185849207812109305989258021601565023702743021977600, 13998239795117011052049745319620450479788496425249295558830481428098382256726995282410595629825612973442834577287419718995544064098181930300029163336818597009422663271280914503903742167926781332101888391050393285172355982700111281085483504607566388264960, 192919566216082098460337287664656857169619061026753838354000467672313619742609657581171278179450096384554523395709542384505132519891360294494954674978258482592476132673810638648082467493377802509308897631102127094271456463534927609529532369197205411389440, 2093925333536231743904128969522670448830648677152392611919569350557989345722986704409404112802548663356258829168055603970211424793660466732454599829608988717558720777566546752896368291958538062669713255671947476029890033637669810708319640638430853919526912, 18640070445512969636753322155476260749376675660645740079109022409420203581690876941300832191393982185031187518895470073205971899996355491316694380920352818376804076772149568448630819145947290487517713951726266922899514811094990881520248664468211446553935360, 139943570354693384055146915724411033352854432817701743834237875934097543096078393251027062187647371969769788114708698441601817469045754811314408611327460158115863895072082058365770553112064635712262155406284606131724468843162541462280926780112532988312419840, 904290259835915259802040882350397785612903241674659466527105156045383706923978530429708584043502422716101446735038715610323045353329263480527968285754652966424729810366375765781368936575996668419828158474956491236059153906110901544892200896584604113114197680, 5107632880732270320669328039578246512928108006901672920992379400673612670371081480770548991473033304723571258676197987302736204610979161986561247617227521630044738234447028976439580434069243752665992293684043133189046938988768182230675585087445972748617581880, 25523701750972388411314088874238004783726745911390916984423253973956615403578324516155003623167925185617826865352272796352987383356856798570047927453752811936135318907890709172908783148683852260150049649315989335168318152292046855324128319401134985561762149671, 113945419263848704104377502110374157341942067889459715883054237751161254444063058904284010816868057915460491377813929180303078063263505895868107645537340206142870421018383005525967849470672177705850059223578668770517977790644111174745810359123628656282464073710, 458065387633041632915484012854385307246282680452623872358350325577156280199771089878807977507711687530200962855327523568448547494298890813239192756901681330965493883974323130395131530395855262564205013988563158142676312609801841989063558170852104824086385481595, 1669158200531181811083333558089394876186128593159586908509428069198310594403553185068336880300490521989257098324009027435131253755711349157443522765927685374960761913867713693843926519449312241344294499417593729597977508420976251124452812893033465049205575447720, 5543845488062010532092789968900063451689328495262640832000549329292811739234269484980719839466500570633016003414246560822354939011689814362253761284070139988388417922278325370221861575875747347078185378961101128953027898071260154406847391680590535931604549698110, 16861932550638106183489801468095449993362697666258349453223379428096359748830308898601792084109263480287434191499812250487631031928294234740667784244723123007241376856909776468063704566971991119803439875387795141422077298220347521308487727012460819307827535661684, 47155094895820896617772513826681776486550871899518825094730474891369749869404113493310724171769906764954252324764045890215734020308126346161611413769985666957552916681794038805472474731952550516631179980891184011991232708325907925159166914836931688651413468849710, 121666928240114587008137509902397038098258722048791707143559901189116620113994573600154615031130298505019215624134711391495758849371401365476861395687027282966258516867608188259425012503847303203290402541575118138547561458811642235640034829215685128779291957242880, 290490281846628298970320733999578203083580253319860869547638882705309527641095922029353108171046273297466378346852040467721636675423002064945049312625953904727446434964929298425301413251913826665324799666332253095164038443977040789166653674582368551551953517176475, 643463858666758879128381549355676668722031900265696711501423691184855549464750979771998913358985242243644261230162839060541168615568668201226207584923137542850467398954284712570981877922709091664784064513027268916512191594410351076274714952158775641687086738192270, 1325313947618025604064758081936627255741856271026827759013066748657629809147733507591142752865953951603911424379113890670250993361433692338140277943918046633392800247307171721819243178100848294016450542114550427292565704635026834598731065296429380420518805312037543, 2543042653893251794284089720648568633799295067882667761628681342948846218363554111524317921146073395532222035318869780363196791253910867681442413030141741957306551808765286481501575263722742238534071755122031737580781424474425882267085779754777233649452011618247600, 4553571797857034822618972243053316390054829919069040242880800860758987226883544796429973048055397958319126437805233936220383304081404958000098686172398962007296586654757594093520279098245577159832154905482940948813435055132206032280340990702911696011818078541680000, 7619658897633820327144844572814006868418994453120756361825790826952758130859928054025888688667578726218063662637135866957683848778514334095206533478589807924681029118417156133877920557504660639339966847617592502049432506957915358852502866370885396169825818377040000, 11929785834784394596083163576476998750203041109447829269099294609827308252037564415646514656049126351288718901668402705858274820777884664959090734596955463252002594320038664904825101467816547962754921850522086704670417565718035608230374338089412502292059788313200000, 17493976165640038519627473059100490756064644816873640018447177744272130574159161955113064964600764936315608257270607510349408641109666352870270834926941876978880841580584633238268211881132015444003089848030758057303353078164364484905175538932096194185845158563200000, 24047544113046233196515779271650778908376198335385322124046915001116152457568405489463972556123343395417003015487633507449712831548493678162170384973852576003690522082278419142567654758775839779238247308143893110918236478495302194498188446379630581102623023040000000, 31008056385642119993748705458392567723129132987073771206636474668338392109304953028502097849343453969448090106662706254386674125434589337009912450132494250258266533194925091758617915513811129573401356754957960170329355278332344846465092194891714300500746809600000000, 37525548415407228894390901601041848288479164443575399948524931679743042125357015100197079909305377391322196276656715242695483707620263964409431874556673561962635955274468397615633761702596488692960447794686016785054711560631749989382777893051336849617192312000000000, 42637338427280579102298915556592570400351499896222925546390092797667275072406581213473497204326315328685639436003297645137347562021603493245018279650702589968561344234040581300857564035573598094436568006358396141687900032140087098212586636372234658157125120000000000, 45494863700140953254469659338425544812340593611210315475921029930139881695992328949264347351305772241581986408027822279646395667005967948886343106220027843198386616406183013391195822972204552125332684996035949017019767527408979484736847106917240826757795840000000000, 45591165156677107412607957679445659989895334029664089919333039740888937705876095451970566759929939597357019616966417452721546276462763856393404470256046721476070134155312413035003216720470874147012547594828699240620440463481304031223675414715912823339520000000000000, 42906231296114594710015095409908441883183682842925079353314292992702255498667644997872423023326489646500963451085426507643879470956402008205569931765898194165207295402752937659868895536616371843665867567665614920850278129076989176446687714413704467284480000000000000, 37913585352783017704679414562080868146433322542033983433298306901985157186473469295086671669372620674663284707001503826868923616495003862020190437756886415179371821434079414686413339747134289098734616725020608253512946728434780871385680199249677507276800000000000000, 31445214365513079924564632826922398556934014738458230330027522849041115224523710198067782440693997541370222473266972848927622613961987027034547983775663368314854332576730601233419383962527866966709994556313879957235765823682441427510851072034999319552000000000000000, 24467230363742101138805099788021760849736900186757605439432601580058174473842822093706502837847689878968997384627081046922176174319390827024896466936169480157598844330521629641830472976764321012495670986184162378959124790289086926176785607351224289280000000000000000, 17848548732532273439574480428835816961412918330788225822350096547760624699222767408675562508321392842881317767585761343187220541543188233403610287486701498093097575323886923605904437426093949147323804996836158530462782618542085113236598235687769369600000000000000000, 12197031644820437935048920522718273240688152453590273343671291561409940320448460322491742599019519658293441403470738514763900119388619339923914472258016893023399522778609950152356372741312837939390850374682789422681001524632941748331048191822456832000000000000000000, 7800217096836735894168542411798420874347645865529646989115347244667789430790086213651455947764053343551019673728340309661556827811155447956647702733855866334654259985260998907903235674381539169438064835790747450839528394320355421211536532292648960000000000000000000, 4662781354202489845805450397623698026632118599071931871482986762109042948105881564548129054127233507792320377372365214070309263978951684848193943496238289337902714083162033047640823110095049079780862850914711437544401623360541464076515661862912000000000000000000000, 2601728758903060152538693270636312041921720885365384083782522389356839937434186881448939805464492900178556899245817318875922256875167243348604252071618269426740261092769553565621029403114078401550314539183413525731034381284661026300022882448588800000000000000000000, 1352846661052062174749860205261422026866706272737039312715963089091548749939270000629427653523739087292854317667557691947462644888852538925126389055936261812121352824742897274282347133563640983291977001743805651839782262900104494530573486080000000000000000000000000, 654306801061250632574610201782819823003554050632443795498527539441999049497171453246971185431398822045537461953503103393978183766667361469009408016008359196141744012885990721936438477497777713065589836704739556685668710413524952057950619238400000000000000000000000, 293702437756384518342960175163043151200284247771189332448148280810948718255112729505329276132089526301590033002396441575212056271263581556038033418676503992708102056397219098462399226187017776903636404698121444190812754131663446366722719744000000000000000000000000, 122046345630676948293359654359180612112707388058992414740484827579850173123867058442777206065267811041007490083043175004114244596363410088728532875457319222374939178641608011835125537268350966918663954553227938744705590147118688199716495360000000000000000000000000, 46812040203346449109969761307494830937934850696035820939946765435639021783356232458561770626025272428431169292382689698240527497214935748543952090736738603241724895497211434787475032086617514676464909026470586485474686001055383764592230400000000000000000000000000, 16516807135365411052560124697568349797126124439827672283102923035239218187979223964907303888897276880620156469812419180843492097901026378331677507588422458623245751639891891240852639460668459985390540548200331266790875194166344741552128000000000000000000000000000, 5339574232706879614301679221459331652374841077408846116485683868699291596126804071036789856269653998214021722273607804064635251427378871781511363930693311836363399156907015208290620601724251625898790715937899645678448622584447360040960000000000000000000000000000, 1574272286947631620668965980644984370157341967044507087621192057236486766148484592524525748123696103344764163997696744197434595113310362198603783432730187903106097794976271969642954079923808522694493494353034167386127129230599343308800000000000000000000000000000, 420980914630125626977944145237049029846893254056265132274792811353637156408389850225036702251266902803804635569073321519776248889845222274828627360668240927767357137659493201727604680838003382031760084363708272760740091388487270400000000000000000000000000000000, 101441186944238452606162994302579172457254586640107756188378048650004855845161611520045980162832473543014568599311875063034946510828651858291132289213104913063029462959719528343956719205157871487591244605464746648789607016468054016000000000000000000000000000000, 21852986969188811357767370583041085013085711991623088973091248901087231336226338208167488506265079711219028347626934610180200022407193462892945207339539385996826243628152649958161389277390725330677784033691512719961490514339430400000000000000000000000000000000, 4168306671798504928449893779301571365874887718528350006618792165449448319431829523399630862237696872797020170133965812675539290150322681807184238457951411524101572512027952962331022119380098607145563558234242111675422835965952000000000000000000000000000000000, 695556026956801562214797848855114931311448149307399423344712819246260327295286601588182946332062259060314847669827604151571198626126484581922428197664523536413902712771673354145076476432982825179111299613511477848868512071680000000000000000000000000000000000, 99988257724837682269845057014339628708168231560776740095864983673418527976355973169231750709109032376774990711586153115645436638503805056859940586894221750291419661990372322243694115283980061385254311788978459968355277209600000000000000000000000000000000000, 12134169016798607206035696275500655089440846266573966917419305674793395808494809365918094125082758809284654136682634669553406292618522307249915085998616800979305217674754447199921366949696940331993477189125792429029353062400000000000000000000000000000000000, 1209010176832265762763986607054043634476327738294199500761959335243449909579417255676292840492343846828018698207367321057154045799809417554556131477657983557043250976026164911491291849091733598848241688961550259488030720000000000000000000000000000000000000, 94978222090658984037861395749083742107807749757330858494419552320424352253961280189198766495015843537464848449818705020037485020218682574994525921390594196347212698453096601089529745139773229845758089967244042515251200000000000000000000000000000000000000, 5516996681473315064451412630983919785347784972849599938387623425879067089274147939564141538269278232845330762053375391891539167782764273982185195694122641887645861372605425142999799809144624232916165561364324024320000000000000000000000000000000000000000, 210691978634812384341275895373398250769479443742387234163642534265116575942782048556217329280060666466554788538106793690575400849788180489367991045976343664518107163276965349777335623499301330682682232995651256320000000000000000000000000000000000000000, 3968726574206025837732528798834957544186940743226911876950471489047999919294619056858022539275559639321038075780387926455480345461805288049271387004725741183318845604411548488271608472310426551802402203689287680000000000000000000000000000000000000000])]
    rfl rfl rfl r (by simpa using hr)

private def lg_8_o_0 : ScaledIPoly := ⟨[13, -22, 13], 3, 2⟩
private theorem lg_8_o_0_eq : lg_8_o_0.toRealPoly = Polynomial.C ((6 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((72 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 1 12 lg_8_o_0 (ScaledIPoly.ofNat 6) cSq_s (ScaledIPoly.ofNat 72) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_8_o_0 : ScaledIPoly := ⟨[1], 19800969233340407, 10000000000000000⟩
private theorem lsh_8_o_0_eq : lsh_8_o_0.toRealPoly = schedN10P3.t1 ^ 1 * schedN10P3.t2 ^ 7 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_8_o_0 t1Pow1_s t2Pow7_s rfl
  simpa [t1Pow1_s_eq, t2Pow7_s_eq] using h
private def ld_8_o_0 : ScaledIPoly := ⟨[3484179646099851453, -6798009692333404070, 3900000000000000000], 1, 200000000000000000⟩
private theorem ld_8_o_0_eq : ld_8_o_0.toRealPoly = lowerDiag schedN10P3 8 1 := by
  have h := ScaledIPoly.recurrence_eq 1 300000000000000000 19800969233340407 ld_8_o_0 lg_8_o_0 ScaledIPoly.one mu_s lsh_8_o_0 rfl
  rw [lg_8_o_0_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_8_o_0_eq] at h; exact h
private def lg_8_o_1 : ScaledIPoly := ⟨[31, -22, 31], 1, 2⟩
private theorem lg_8_o_1_eq : lg_8_o_1.toRealPoly = Polynomial.C ((20 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((42 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 10 21 lg_8_o_1 (ScaledIPoly.ofNat 20) cSq_s (ScaledIPoly.ofNat 42) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_8_o_1 : ScaledIPoly := ⟨[1], 48379764680687783, 10000000000000000⟩
private theorem lsh_8_o_1_eq : lsh_8_o_1.toRealPoly = schedN10P3.t1 ^ 3 * schedN10P3.t2 ^ 5 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_8_o_1 t1Pow3_s t2Pow5_s rfl
  simpa [t1Pow3_s_eq, t2Pow5_s_eq] using h
private def ld_8_o_1 : ScaledIPoly := ⟨[2084024941705556557, -2683797646806877830, 3100000000000000000], 1, 200000000000000000⟩
private theorem ld_8_o_1_eq : ld_8_o_1.toRealPoly = lowerDiag schedN10P3 8 3 := by
  have h := ScaledIPoly.recurrence_eq 1 100000000000000000 48379764680687783 ld_8_o_1 lg_8_o_1 ScaledIPoly.one mu_s lsh_8_o_1 rfl
  rw [lg_8_o_1_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_8_o_1_eq] at h; exact h
private def lg_8_o_2 : ScaledIPoly := ⟨[31, 22, 31], 1, 2⟩
private theorem lg_8_o_2_eq : lg_8_o_2.toRealPoly = Polynomial.C ((42 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((20 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 21 10 lg_8_o_2 (ScaledIPoly.ofNat 42) cSq_s (ScaledIPoly.ofNat 20) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_8_o_2 : ScaledIPoly := ⟨[1], 118206417220106327, 10000000000000000⟩
private theorem lsh_8_o_2_eq : lsh_8_o_2.toRealPoly = schedN10P3.t1 ^ 5 * schedN10P3.t2 ^ 3 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_8_o_2 t1Pow5_s t2Pow3_s rfl
  simpa [t1Pow5_s_eq, t2Pow3_s_eq] using h
private def ld_8_o_2 : ScaledIPoly := ⟨[617665238377767133, 1017935827798936730, 3100000000000000000], 1, 200000000000000000⟩
private theorem ld_8_o_2_eq : ld_8_o_2.toRealPoly = lowerDiag schedN10P3 8 5 := by
  have h := ScaledIPoly.recurrence_eq 1 100000000000000000 118206417220106327 ld_8_o_2 lg_8_o_2 ScaledIPoly.one mu_s lsh_8_o_2 rfl
  rw [lg_8_o_2_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_8_o_2_eq] at h; exact h
private def lg_8_o_3 : ScaledIPoly := ⟨[13, 22, 13], 3, 2⟩
private theorem lg_8_o_3_eq : lg_8_o_3.toRealPoly = Polynomial.C ((72 : ℕ) : ℝ) * cPoly ^ 2 + Polynomial.C ((6 : ℕ) : ℝ) * sPoly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 12 1 lg_8_o_3 (ScaledIPoly.ofNat 72) cSq_s (ScaledIPoly.ofNat 6) sSq_s rfl
  simpa [cSq_s_eq, sSq_s_eq] using h
private def lsh_8_o_3 : ScaledIPoly := ⟨[1], 288814076799168263, 10000000000000000⟩
private theorem lsh_8_o_3_eq : lsh_8_o_3.toRealPoly = schedN10P3.t1 ^ 7 * schedN10P3.t2 ^ 1 := by
  have h := ScaledIPoly.mul_eq 1 1 lsh_8_o_3 t1Pow7_s t2Pow1_s rfl
  simpa [t1Pow7_s_eq, t2Pow1_s_eq] using h
private def ld_8_o_3 : ScaledIPoly := ⟨[-2165095612782533523, 3711859232008317370, 3900000000000000000], 1, 200000000000000000⟩
private theorem ld_8_o_3_eq : ld_8_o_3.toRealPoly = lowerDiag schedN10P3 8 7 := by
  have h := ScaledIPoly.recurrence_eq 1 300000000000000000 288814076799168263 ld_8_o_3 lg_8_o_3 ScaledIPoly.one mu_s lsh_8_o_3 rfl
  rw [lg_8_o_3_eq, ScaledIPoly.one_toRealPoly, mul_one, mu_s_eq, lsh_8_o_3_eq] at h; exact h
private def le2_8_o_0 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 63, 4⟩
private theorem le2_8_o_0_eq : le2_8_o_0.toRealPoly = lowerOffSq 8 1 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_8_o_0 (ScaledIPoly.ofNat 252) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private def le2_8_o_1 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 25, 1⟩
private theorem le2_8_o_1_eq : le2_8_o_1.toRealPoly = lowerOffSq 8 3 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_8_o_1 (ScaledIPoly.ofNat 400) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private def le2_8_o_2 : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 63, 4⟩
private theorem le2_8_o_2_eq : le2_8_o_2.toRealPoly = lowerOffSq 8 5 := by
  have h := ScaledIPoly.mul_eq 1 1 le2_8_o_2 (ScaledIPoly.ofNat 252) csSq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, csSq_s_eq] at h; exact h
private theorem lm_8_o_0_eq : ScaledIPoly.one.toRealPoly = lowerMinor schedN10P3 8 1 0 := ScaledIPoly.one_toRealPoly
private theorem lm_8_o_1_eq : ld_8_o_0.toRealPoly = lowerMinor schedN10P3 8 1 1 := ld_8_o_0_eq
private def lm_8_o_2 : ScaledIPoly := ⟨[6631117283854929599518778942390127321, -23518054888034132604972591483437973980, 38433136590815947475701763932514768100, -31540640868780376154000000000000000000, 11460000000000000000000000000000000000], 1, 40000000000000000000000000000000000⟩
private theorem lm_8_o_2_eq : lm_8_o_2.toRealPoly = lowerMinor schedN10P3 8 1 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 630000000000000000000000000000000000 lm_8_o_2 ld_8_o_1 ld_8_o_0 le2_8_o_0 ScaledIPoly.one rfl
  rw [ld_8_o_1_eq, lm_8_o_1_eq, le2_8_o_0_eq, lm_8_o_0_eq] at h; exact h
private def lm_8_o_3 : ScaledIPoly := ⟨[87375855963333622924090746235404797329036851937020099, -139746203527557899634397098434997750272804497232828430, 3346252096492820893245147615792944652855807382270081700, -9551582898270508275187125939274821633276855971068241000, 14061519863595409986622092288592720670000000000000000000, -11330347487758563868800000000000000000000000000000000000, 4518000000000000000000000000000000000000000000000000000], 7, 8000000000000000000000000000000000000000000000000000⟩
private theorem lm_8_o_3_eq : lm_8_o_3.toRealPoly = lowerMinor schedN10P3 8 1 3 := by
  have h := ScaledIPoly.recurrence_eq 7 1 1000000000000000000000000000000000000 lm_8_o_3 ld_8_o_2 lm_8_o_2 le2_8_o_1 ld_8_o_0 rfl
  rw [ld_8_o_2_eq, lm_8_o_2_eq, le2_8_o_1_eq, lm_8_o_1_eq] at h; exact h
private def lm_8_o_4 : ScaledIPoly := ⟨[-785977637956275860233829607350334197854137311700128114643811300192278777, 2743515709695731452064104530178905214837727745240520638735597523443278520, -9688289312905387439930777553850367433179181716082028240617430340397658200, 31161304569754831918732585257279484386924898303552847984248434812572172000, -47558518919841090041280881357778586191040208138548644961398995855646170000, 35913804239090247172804356445339516569495359589952898000000000000000000000, 1605188271998306242347825963619840428000000000000000000000000000000000000, -24579517513854587356800000000000000000000000000000000000000000000000000000, 16588800000000000000000000000000000000000000000000000000000000000000000000], 7, 1600000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem lm_8_o_4_eq : lm_8_o_4.toRealPoly = lowerMinor schedN10P3 8 1 4 := by
  have h := ScaledIPoly.recurrence_eq 1 1 90000000000000000000000000000000000 lm_8_o_4 ld_8_o_3 lm_8_o_3 le2_8_o_2 lm_8_o_2 rfl
  rw [ld_8_o_3_eq, lm_8_o_3_eq, le2_8_o_2_eq, lm_8_o_2_eq] at h; exact h
theorem lower_8_o_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 8 1 1).eval r := by
  intro r hr
  rw [← lm_8_o_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ld_8_o_0
    [(7, 10, 10, 100, [636572861466468604, 871742815232915987, 586169953766447383])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_8_o_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 8 1 2).eval r := by
  intro r hr
  rw [← lm_8_o_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_8_o_2
    [(7, 10, 10, 10000, [933821973739182018309829230915781904, 3629302173557040347628280330287938024, 5815091847209973112733024359295451777, 4492343765248483099662524651390217098, 1465558117856368316247951391466921441])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_8_o_3_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 8 1 3).eval r := by
  intro r hr
  rw [← lm_8_o_3_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_8_o_3
    [(7, 10, 10, 1000000, [356441705650417100839699270389297664690457723109973568, 2363813591373549834098649138202890904757250606802332912, 6655797709458997290441098737635047172779084073234470844, 10256866187912884109288226752954422435906509575895183109, 9188984725581077948820249106780029385687664509652449863, 4568721965898992855883978836558311619128629889205410623, 991471226494934459169807612911250736635183765906032369])]
    rfl rfl rfl r (by simpa using hr)

theorem lower_8_o_4_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (lowerMinor schedN10P3 8 1 4).eval r := by
  intro r hr
  rw [← lm_8_o_4_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 lm_8_o_4
    [(7, 10, 10, 100000000, [813712892852149669739793016194567166869816299424523264793880335194773248, 8056787806886149866820172898850723853701204636575610358554134253784517376, 34764431308284223009820450028412487619680013929025214978831501536574345376, 85895225413275852727954646455504055983687227566509192913702432314131107440, 133634045330335624787670917962460074768369697976050394533975382074433603383, 134716241286271892447927304848116797212046387031044474396709835776359440380, 86318108204729113994258993605987987686635492950745926556237184919193808554, 32261264244580992506491414088021998969304660393532246971195341360900808908, 5400309405981776087703383677438458777184458472415465306323794839779343543])]
    rfl rfl rfl r (by simpa using hr)

private def ug2_8_o_0 : ScaledIPoly := ⟨[13, 0, -22, 0, 13], 3, 2⟩
private theorem ug2_8_o_0_eq : ug2_8_o_0.toRealPoly = Polynomial.C ((6 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((72 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 1 12 ug2_8_o_0 (ScaledIPoly.ofNat 6) c2Sq_s (ScaledIPoly.ofNat 72) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_8_o_0 : ScaledIPoly := ⟨[1061447, -1760000, 1061447], 30002742715459636249845041744049, 2000000000000000000000000000000000000⟩
private theorem udw_8_o_0_eq : udw_8_o_0.toRealPoly = (detDPoly schedN10P3) ^ 1 * (schedN10P3.t1 * schedN10P3.t2) ^ 7 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_8_o_0 detDPow1_s w2Pow7_s rfl
  simpa [detDPow1_s_eq, w2Pow7_s_eq] using h
private def ud_8_o_0 : ScaledIPoly := ⟨[87327904252523559455790437708346555129, 23355013077578991104434089770793922980, -5586984144696149326238618093854167971, -139274342461383591749508436055545757020, 87904966950685614389068126464477676900, 137280000000000000000000000000000000000, -74100000000000000000000000000000000000], 87, 800000000000000000000000000000000000000⟩
private theorem ud_8_o_0_eq : ud_8_o_0.toRealPoly = upperDiag schedN10P3 8 1 := by
  have h := ScaledIPoly.recurrence_eq 1 344859111671949841952241859127 60000000000000000000000000000000000 ud_8_o_0 mu2_s udw_8_o_0 quadPow1_s ug2_8_o_0 rfl
  rw [mu2_s_eq, udw_8_o_0_eq, quadPow1_s_eq, ug2_8_o_0_eq] at h; exact h
private def ug2_8_o_1 : ScaledIPoly := ⟨[31, 0, -22, 0, 31], 1, 2⟩
private theorem ug2_8_o_1_eq : ug2_8_o_1.toRealPoly = Polynomial.C ((20 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((42 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 10 21 ug2_8_o_1 (ScaledIPoly.ofNat 20) c2Sq_s (ScaledIPoly.ofNat 42) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_8_o_1 : ScaledIPoly := ⟨[1195900208942361623, -5948816194511520000, 13451515308427084869, -17349408389023040000, 13451515308427084869, -5948816194511520000, 1195900208942361623], 825796925325359997563734929, 800000000000000000000000000000000000000000000⟩
private theorem udw_8_o_1_eq : udw_8_o_1.toRealPoly = (detDPoly schedN10P3) ^ 3 * (schedN10P3.t1 * schedN10P3.t2) ^ 5 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_8_o_1 detDPow3_s w2Pow5_s rfl
  simpa [detDPow3_s_eq, w2Pow5_s_eq] using h
private def ud_8_o_1 : ScaledIPoly := ⟨[129804419396549443866619392832270337120249, 294392037188622252944602209734203451497380, -2235027699025957497781089987536257375730353, 3936323222432482516475761185412882964252140, -2595514395794884727457773918233750658712553, 936007183004941417835701270566259574012140, -3368609210448243030295346141501987041753051, 7076131486956114235865890173799580061257380, -6540959609433889014996231430196764095891100, 2954424000000000000000000000000000000000000, -531572500000000000000000000000000000000000], 658503, 320000000000000000000000000000000000000000000000⟩
private theorem ud_8_o_1_eq : ud_8_o_1.toRealPoly = upperDiag schedN10P3 8 3 := by
  have h := ScaledIPoly.recurrence_eq 1 1254051880288108023143 20000000000000000000000000000000000 ud_8_o_1 mu2_s udw_8_o_1 quadPow3_s ug2_8_o_1 rfl
  rw [mu2_s_eq, udw_8_o_1_eq, quadPow3_s_eq, ug2_8_o_1_eq] at h; exact h
private def ug2_8_o_2 : ScaledIPoly := ⟨[31, 0, 22, 0, 31], 1, 2⟩
private theorem ug2_8_o_2_eq : ug2_8_o_2.toRealPoly = Polynomial.C ((42 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((20 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 21 10 ug2_8_o_2 (ScaledIPoly.ofNat 42) c2Sq_s (ScaledIPoly.ofNat 20) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_8_o_2 : ScaledIPoly := ⟨[1347384570071218051209227212007, -11170585263914937675306632800000, 43781127722554683890094136060035, -106105851202722698541226531200000, 175530047580181561414236272120070, -206757953215215521731839796800000, 175530047580181561414236272120070, -106105851202722698541226531200000, 43781127722554683890094136060035, -11170585263914937675306632800000, 1347384570071218051209227212007], 22729274064848474231409, 320000000000000000000000000000000000000000000000000000⟩
private theorem udw_8_o_2_eq : udw_8_o_2.toRealPoly = (detDPoly schedN10P3) ^ 5 * (schedN10P3.t1 * schedN10P3.t2) ^ 3 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_8_o_2 detDPow5_s w2Pow3_s rfl
  simpa [detDPow5_s_eq, w2Pow3_s_eq] using h
private def ud_8_o_2 : ScaledIPoly := ⟨[-2087752731570041767663257471376049467748961031, 24555251935431535853592526125540129476089103780, -124785355367181282597760739378789097759293304255, 379723276510066980727755143265567572362283118900, -793462865965014871497194767244830593342520105810, 1240528941107135625667440466896311088768241437800, -1561283533958140149471319745481719473516126601310, 1690655240125146600094129942791791846891916637800, -1633460500966549766197524390218058696069957796155, 1381529724218071462003112017473220069547795918900, -961926700293374680178735938715792152971643456531, 511836234576096376248470023637711868537926703780, -191437300819035156863415704642035385366836499100, 44439461000000000000000000000000000000000000000, -4797441812500000000000000000000000000000000000], 4984209207, 128000000000000000000000000000000000000000000000000000000⟩
private theorem ud_8_o_2_eq : ud_8_o_2.toRealPoly = upperDiag schedN10P3 8 5 := by
  have h := ScaledIPoly.recurrence_eq 1 4560256827287 20000000000000000000000000000000000 ud_8_o_2 mu2_s udw_8_o_2 quadPow5_s ug2_8_o_2 rfl
  rw [mu2_s_eq, udw_8_o_2_eq, quadPow5_s_eq, ug2_8_o_2_eq] at h; exact h
private def ug2_8_o_3 : ScaledIPoly := ⟨[13, 0, 22, 0, 13], 3, 2⟩
private theorem ug2_8_o_3_eq : ug2_8_o_3.toRealPoly = Polynomial.C ((72 : ℕ) : ℝ) * c2Poly ^ 2 + Polynomial.C ((6 : ℕ) : ℝ) * s2Poly ^ 2 := by
  have h := ScaledIPoly.addProd_eq 1 12 1 ug2_8_o_3 (ScaledIPoly.ofNat 72) c2Sq_s (ScaledIPoly.ofNat 6) s2Sq_s rfl
  simpa [c2Sq_s_eq, s2Sq_s_eq] using h
private def udw_8_o_3 : ScaledIPoly := ⟨[1518057414900493149928295753516525898644663, -17619784456100093181399168948919351669280000, 98273229233608157793437816724786228490512641, -347932741131120935689603794022476110015680000, 871731793901862157611087739874699779871537923, -1632710380985821497307109055549630275039200000, 2355292902909517304619572206274783878452563205, -2657105324956951069597808860952147033385600000, 2355292902909517304619572206274783878452563205, -1632710380985821497307109055549630275039200000, 871731793901862157611087739874699779871537923, -347932741131120935689603794022476110015680000, 98273229233608157793437816724786228490512641, -17619784456100093181399168948919351669280000, 1518057414900493149928295753516525898644663], 625601626345905489, 128000000000000000000000000000000000000000000000000000000000000⟩
private theorem udw_8_o_3_eq : udw_8_o_3.toRealPoly = (detDPoly schedN10P3) ^ 7 * (schedN10P3.t1 * schedN10P3.t2) ^ 1 := by
  have h := ScaledIPoly.mul_eq 1 1 udw_8_o_3 detDPow7_s w2Pow1_s rfl
  simpa [detDPow7_s_eq, w2Pow1_s_eq] using h
private def ud_8_o_3 : ScaledIPoly := ⟨[-43368598860231458843779930540071033901044019080711, 588111662016484888975039783323988153119767691702180, -3801055333395358787621210245194029638836925589712077, 15667152035220213421212040495448649542907265393755260, -46461978915599216701666117365619783372620108292924631, 105999299268930423669983979428849061562317078836785780, -194132019937590042168802617417176442466585475842113985, 293738629062361052447339349955321310032288282487176300, -374346996934850326951383051073200955875445069120973385, 406559522102078762906117516087010878004935780246376300, -378061664762350775317071636403229037227493753349843431, 300293050586972425249920333034248597516154574803345780, -201689540891489944624596963603997683972710184200654077, 112423592536968383306489963533928473520674763152955260, -50525358103115639845770321814910928466862528407310411, 17537733782191193064197495348093844149697267243542180, -4397018248956433012209473907151943545102277555347100, 706393903215000000000000000000000000000000000000000, -54470309095312500000000000000000000000000000000000], 37725479487783, 51200000000000000000000000000000000000000000000000000000000000000⟩
private theorem ud_8_o_3_eq : ud_8_o_3.toRealPoly = upperDiag schedN10P3 8 7 := by
  have h := ScaledIPoly.recurrence_eq 1 16583 60000000000000000000000000000000000 ud_8_o_3 mu2_s udw_8_o_3 quadPow7_s ug2_8_o_3 rfl
  rw [mu2_s_eq, udw_8_o_3_eq, quadPow7_s_eq, ug2_8_o_3_eq] at h; exact h
private def uc2e_8_o_0 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 63, 4⟩
private theorem uc2e_8_o_0_eq : uc2e_8_o_0.toRealPoly = Polynomial.C ((252 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_8_o_0 (ScaledIPoly.ofNat 252) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_8_o_0 : ScaledIPoly := ⟨[81450625, -603592000, 2003152900, -3882450880, 4640015876, -2675266880, -2003152900, 7161309760, -9442933002, 7161309760, -2003152900, -2675266880, 4640015876, -3882450880, 2003152900, -603592000, 81450625], 3609254943, 640000000000000000⟩
private theorem ue2_8_o_0_eq : ue2_8_o_0.toRealPoly = upperOffSq schedN10P3 8 1 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_8_o_0 quadPow4_s uc2e_8_o_0 rfl
  rw [quadPow4_s_eq, uc2e_8_o_0_eq] at h; exact h
private def uc2e_8_o_1 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 25, 1⟩
private theorem uc2e_8_o_1_eq : uc2e_8_o_1.toRealPoly = Polynomial.C ((400 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_8_o_1 (ScaledIPoly.ofNat 400) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_8_o_1 : ScaledIPoly := ⟨[6634204312890625, -98325891290000000, 690639413815125000, -3050630231849200000, 9468586918746356250, -21788094505427888000, 37947249441268700200, -49263704681595845760, 43024944235128865551, -11493798460568469760, -38637888855083825200, 85694553770731403520, -105000330716376224852, 85694553770731403520, -38637888855083825200, -11493798460568469760, 43024944235128865551, -49263704681595845760, 37947249441268700200, -21788094505427888000, 9468586918746356250, -3050630231849200000, 690639413815125000, -98325891290000000, 6634204312890625], 3282116715437121, 1024000000000000000000000000000000⟩
private theorem ue2_8_o_1_eq : ue2_8_o_1.toRealPoly = upperOffSq schedN10P3 8 3 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_8_o_1 quadPow8_s uc2e_8_o_1 rfl
  rw [quadPow8_s_eq, uc2e_8_o_1_eq] at h; exact h
private def uc2e_8_o_2 : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 63, 4⟩
private theorem uc2e_8_o_2_eq : uc2e_8_o_2.toRealPoly = Polynomial.C ((252 : ℕ) : ℝ) * (c2Poly ^ 2 * s2Poly ^ 2) := by
  have h := ScaledIPoly.mul_eq 1 1 uc2e_8_o_2 (ScaledIPoly.ofNat 252) c2s2Sq_s rfl
  rw [ScaledIPoly.ofNat_toRealPoly, c2s2Sq_s_eq] at h; exact h
private def ue2_8_o_2 : ScaledIPoly := ⟨[540360087662636962890625, -12013057948878834375000000, 128891058888948608554687500, -888058930746841418125000000, 4409623646616515247625000000, -16780077705750368822835000000, 50765014733406293710222562500, -124857687962454247895439400000, 252609041811502857290735387500, -420860241877711241783693560000, 568953257286723977566104001900, -593311019393176461590818200640, 394795258907836037503409867776, 46418196994143623737320119360, -619847163079019219884881251900, 1110290901933644416607966041280, -1303628929452086145357466291802, 1110290901933644416607966041280, -619847163079019219884881251900, 46418196994143623737320119360, 394795258907836037503409867776, -593311019393176461590818200640, 568953257286723977566104001900, -420860241877711241783693560000, 252609041811502857290735387500, -124857687962454247895439400000, 50765014733406293710222562500, -16780077705750368822835000000, 4409623646616515247625000000, -888058930746841418125000000, 128891058888948608554687500, -12013057948878834375000000, 540360087662636962890625], 11845995978694353374939103, 16384000000000000000000000000000000000000000000000000⟩
private theorem ue2_8_o_2_eq : ue2_8_o_2.toRealPoly = upperOffSq schedN10P3 8 5 := by
  have h := ScaledIPoly.mul_eq 1 1 ue2_8_o_2 quadPow12_s uc2e_8_o_2 rfl
  rw [quadPow12_s_eq, uc2e_8_o_2_eq] at h; exact h
private theorem um_8_o_0_eq : ScaledIPoly.one.toRealPoly = upperMinor schedN10P3 8 1 0 := ScaledIPoly.one_toRealPoly
private theorem um_8_o_1_eq : ud_8_o_0.toRealPoly = upperMinor schedN10P3 8 1 1 := ud_8_o_0_eq
private def um_8_o_2 : ScaledIPoly := ⟨[9282992158616281784346438159695303110647907031766857772090901061992873380707121, 43950741948847319418051067508417818048083712191536280740149734205015802473484040, -239509423336881477561044808511179669952839678617032670567442325691679318632682916, 369666329707932590504713103310737735347379355009865475808121335717295899773700160, -268760092270524920233334233784146281649947335476593279026393203697247919230592874, 421525909103354757127160669736853991815339397996435483958319239675018724841240240, -921235804886300794560758418052196219619111358987511590925072947444592789074199916, 732447228685699847521720626414884880918553864616255704522464672339299536616360160, 198310739161945123753164484675809389516421963961919781027871182672529574723521521, -211313035155071203569797926308040646815352590861105085540725597524944514563619960, -851215169036570294511046855000387175569245732305874917655830445221880326805071400, 1039709671141064301937853017173924660508274265535485859178449169898494576361044000, 120608461832420409911573733124838917563831669055181064359607925764573036614410000, -990703561704166123925271329029136064601982516000000000000000000000000000000000000, 793061117654657847256387832322541659601605260000000000000000000000000000000000000, -276686572800000000000000000000000000000000000000000000000000000000000000000000000, 37336966500000000000000000000000000000000000000000000000000000000000000000000000], 57289761, 256000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem um_8_o_2_eq : um_8_o_2.toRealPoly = upperMinor schedN10P3 8 1 2 := by
  have h := ScaledIPoly.recurrence_eq 1 1 25200000000000000000000000000000000000000000000000000000000000000000000 um_8_o_2 ud_8_o_1 ud_8_o_0 ue2_8_o_0 ScaledIPoly.one rfl
  rw [ud_8_o_1_eq, um_8_o_1_eq, ue2_8_o_0_eq, um_8_o_0_eq] at h; exact h
private def um_8_o_3 : ScaledIPoly := ⟨[-6079234085343724960794356625915501263193923727179309904550104371517904186316090934956493678765935791981938471003052550457393, 67636287610918994434340394359350227271574918461675517767870592799402486203532411592757372335779983852651856351377334684796020, -271181211218408595494577436889684849157627235771493995679950270500444439790275793758034465400228582671406774604668310814426037, 201938340729334070065210126435331320280742295814251489674824506700323448701731647548614275100780289876488983682567110833944180, 2601043566092396779923269154371805588534442659513087948263204115644304091105989033071076723525059706041125163876811100122198352, -13882193011046194804783117516324793627219299140580227612808368726210605988515311282115620191680689034232941498587544345977163280, 41043622319789156076790636738463733693776360070699557382863715880985664114288074827182021105350894730780237050220094221916086988, -90144124157848682374215871457499223470818584317732916917518187014766763044901754966730699934195574927308855657867726049319574320, 166549194564844801663378169588402700411009399732626825936155921478630056592505845051902633164317751016858099860387577314616370482, -275556727162436850438644564649526061269599001447827799547300468031449792316942617889909299562663719996350812111114955693288101480, 412372686157543783989710813419525406012391293840716505767763853462399280214503277828634864684799215009899831330264733104213971482, -550857268370350345659246061508597501665820139818783202023377653711373153439774659711925861490881610669348219316687506184902861480, 657154226300356528434661732827128994740659681853534019983209315684306531064542583294336707919696138415886030981852451495886881988, -717221053384459672162337116506270869698550251809593751950370896992685007762069308705704250624819013332753043472402455413362454320, 730532644401249115603258567249614975757876157849037108185969099077705008827328575313959382946612176714282906394086510651014235852, -676119203901801861805102394378442222841082178499636444820102042979502092696269914715731301125180887427350440649397470528250863280, 522289670332132312679424923886083127336161766742166131806420630277745058165265892148703103307202432248097917411988536820592141463, -285446383052663757162961472772802270298445398680463292886865228952503007066062773154021468879713794350714999533600143035085075820, 41947101855988641467024505721457357551001246579642504782047810570956034944381619729716294012003830708255919759455758757983757107, 141631180579470594653330731432606350291092754828835492136668696911896602700607151314415730873205984060999358293213329491024696020, -259762712750917863386841244074383103287427113006861435652706986133272580135384067759067589694832314871830147366482043341510459500, 332168610908660306063487375934272866011348077841342035382210287259085490936145981261050776543845069052884886470635746930757540000, -353664779624139944404038505160712415615832363432462676207325689522388191953741483028692827394193875223297941425660995374589950000, 309080643401690242988895845661257807091406487743770078050994141730877228226255486944376676555254940995817410058338831938344200000, -214847421573109017858159706539183654116924007212593876287419930963264580897261819176518400477058287222011497779390897287433000000, 115950479904522322214830726578066827526279610480194628878590883476910874790679720749802481200000000000000000000000000000000000000, -47445466295292574566051172970443500811379091999287063246797184687723854694477991184651913000000000000000000000000000000000000000, 14231825643323222511927033498191102453586891390097030800000000000000000000000000000000000000000000000000000000000000000000000000, -2954928519719929694308814544245239505152007667609925200000000000000000000000000000000000000000000000000000000000000000000000000, 379822102205228100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, -22779734665086281250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000], 1998809079701206689, 32768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem um_8_o_3_eq : um_8_o_3.toRealPoly = upperMinor schedN10P3 8 1 3 := by
  have h := ScaledIPoly.recurrence_eq 7 1 40000000000000000000000000000000000000000000000000000000000000000000000 um_8_o_3 ud_8_o_2 um_8_o_2 ue2_8_o_1 ud_8_o_0 rfl
  rw [ud_8_o_2_eq, um_8_o_2_eq, ue2_8_o_1_eq, um_8_o_1_eq] at h; exact h
private def um_8_o_4 : ScaledIPoly := ⟨[245589693980952829536856710081943039868428349691734978821915234020133319607357751791080322595603645760716377383883768687436393704844393067544929631258527262426051382433646423, -6192595062026690765594724227729771747776388022052354409129751820960418782045080972138658266282093170007124228282803628382860443056097527826834620710542400315375509118686786960, 72705217864470388723722000800627880826452858160966881123433486765137336256472972041846367064548440865571975657747182865286895894154915367965105321940344142688314088127258231168, -522368997683670732138728292268990252825688298428443878441984519386158321170876707444931604500770903185412324725457153670625172267291934479906799065529093041584578273682305543360, 2499645588607101266668832753425145821684246325101916699499357908113639977433840052245281915111169270310462942046990237546199177532700133174777704298688673041142440595572335085160, -7757989588366324642260547768400588108650940894178197285318967041906846962269953768106694612992793716007564800331823990366349775474702811018193864857010516411532161840098250307200, 10369160687601383833740430666294687352981245289526046703939723550350356870027724594503843756049022925057803642578012306455863484990073699721116170841162430918853925297506290204880, 43229691959934866264229963366030237558447938365837978744682368503812546290335480036146594310003470371349676367785044511292314199759930376719401169705893201776433947384172024262400, -374909039471514333962220634544447520472157793118012207958169964368568468066699157355924399547588854190852319579239247595447499383464376109084177755299629365531924984532330754006140, 1642310971001340575744146390799037694404804655756248492710266649236045678565088673728777872869507477219883354025580295178912913203362933299963815283562763282623102451089168439412800, -5395102032736170765596659558720637789405480485712115495913351275443841432200583896773468153555304582178635403903960493555126317351532155832446603663773104416829067271245541723536336, 14674131529543373213557732089512534050838258213394560220131038395931202569222095757928657217186949739283441567983275280831765272697278789841338595829172377064405035697380558474718720, -34569242256640433544948773161468350705967327349301887578608933882218691649215102470941042260870744983296891004902816092345333077495330435390423995377188878407060330385452336816913416, 72408142387401169539330155313408395246622822078431531356217874922416569692100873170248284521405363015305117756789283860265913252680212090876099412226273262456875562980593517834088320, -137162940361366635866026799064914745377993881215101948781057006705408877854450502877326684625933413305889587664549833175057957817151074734539260963537572312238714967465959774444213680, 237725892418711611757433973586349880752324874639546274867804966952454342734544704469423849219862973355451989285988792999495671319239940233795851258893324194113467965745101423803641600, -380034127890966003113483860848549796912119075931394938131464794029703336058116667471355025916386844611347510280952722337715625496221323405081554044163187115987315039844518712774439990, 563608261950444319630007125372589150561800334305286338870805892397471596531372637222428339388981158067683393845969256829331275804670933865198845646511062656148819234420393300484144800, -778632328405527605421361368609388034290015088732280932589890024706663791064242952590196801428002528644178405684936914532951130897971293675525294790414091872920331009068153761073212880, 1004826823450515373766470057894199890182161448307114252391612987603212122857493789423053361000550453980246291751168379004959880843741901012725403704436519183602436462639956160890537600, -1212919694362570727463078815423922910426998583608039585949347730550080930387398018320784838057926368964284394706013577094577678060781732240689050151182671674094047673964964740357148616, 1368813068328181012082626417966399857387694415758786110677313294466257235804872262036192785708165702171766903693362705435925883503556991530034184968866694714007728140053116869848744320, -1439924539293149469342639504422659437931102113859705816121685538462978758805291943147247349658054112120283875878706951403367182119693090742999036040913935244592157292144051722966117136, 1402625472564032284714279115711788096514473538627382410419903509531887248088278117172329036566009307351624153133446528802393431782714109311466702118960280200404604213971052970167742720, -1249064643571932100664593867881747930573179236161642895284907064162032181117955872781173243336119084585613828994068978258996760014508741698943324491663904272937658040674973438352578940, 991234460606290213417531232190306240339038049097381414264430771049237070647983566199749557351092406685840471335411733238356160231691734356623247330015440830372815227707260848431476800, -660487277727493239564919207482058346587489693576525338981172465562878422827421505014828458557522504764977457434137013232123753887208249200453060464144393503776894504689821901980315120, 302000931111842249218187363510160141768651098591751466450785866060074384918246695353850798902367368740752561632794462913586555906069993195786940804993068418330967066920027420799462400, 34616959860358962432748823501383984147950088461331938491056673948654788955796963641844394702951456665408107101579352902716252592648414231074130902974411976107290401291588221565074760, -306063370342454847118489954730546278212956374108695395506219865367545135176108169656158714283534032432732029118089358539994282680919077830917409700551917343245645622555535929286755200, 484382795281971369095175445926901690899019196726624101185132428792398075144083779655726092366436234675570703071475707676500952300369584422777110054945739439592655990738473145716950768, -561761970633771162824149646883823733250850882021419440756896258835836839609668323748243639516133438591664172570211267910636028755124098971258994366571852703012511589182514941106031360, 549875912441864889477806791569954237091283291665316206929590890215636173265248020345007065328389272522999566732139644868745249021716445844797623680153217644444649119908491503931860823, -474365748599029994179304253349582825045258302210832099540229281237466981112767802495229295530984998619292700106675047160248323968290765762700732050954077342311827413524354590503618960, 366523415329732276864619180041963879538759251980647287925497132150420698990086334218665722431256027981448042717098592787653522271628878853979681742989260791266535182891407225300688400, -254929007674431535595611455413061109885299409838677015276373651135455197495220392457918096730152409746534182651518756681699716846577183886421937400182865833425799282155146098949592000, 159510244418853980764418963082561426863354131031396494777690355407097037862070995627022927024969116366706766746292853160753885265469746702088375324044048221725015918457550031832100000, -89423492050450346392158800115423120977056073188941118507670025163344336481824759730648013140851790801447543305941115831424373670706034545028950964529720049084371568228995680271200000, 44629663224835342622762216455237707450087908860023557240269681049698111528487865078922836571272147541447923562006409378126996434773809283611045458796095970940611319354584844964000000, -19664055042971291813193269976304290882103588484239202059607273150404948253599183372109109027723041499742024869996637886832688615752278112878201774560444430618099907238749695760000000, 7570325793193667073945826537839431385068735141237657760808010042868605350714975725289285186617858651823814720783837859655298078872386104724366583054838675213026359914782994300000000, -2514394092364060711190562044992187802267634817366855548636003794920280864085550010744731854194612975262294369604939511140678057214284666977360000000000000000000000000000000000000000, 709112449099799239120887323400041578905090353616585012296911895744087987190141378923666015844202294581934351621088490045514579152410851814800000000000000000000000000000000000000000, -166336944032715545711016413198414777841730916351054162926376844884021153051468575918620157250968316398116000000000000000000000000000000000000000000000000000000000000000000000000000, 31554344303262056363193473863775381384425396816947083157692450392416576490253382403160061688987737830670000000000000000000000000000000000000000000000000000000000000000000000000000, -4648168869685574779189177688578237798383637543500711368380263198900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 498589546556145221904155207656204387207715623132438772141089308300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, -34627543510063219928087040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 1168187724948865729108050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000], 75406030936262288544422733380487, 1677721600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private theorem um_8_o_4_eq : um_8_o_4.toRealPoly = upperMinor schedN10P3 8 1 4 := by
  have h := ScaledIPoly.recurrence_eq 1 1 3600000000000000000000000000000000000000000000000000000000000000000000 um_8_o_4 ud_8_o_3 um_8_o_3 ue2_8_o_2 um_8_o_2 rfl
  rw [ud_8_o_3_eq, um_8_o_3_eq, ue2_8_o_2_eq, um_8_o_2_eq] at h; exact h
theorem upper_8_o_1_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 8 1 1).eval r := by
  intro r hr
  rw [← um_8_o_1_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 ud_8_o_0
    [(7, 10, 10, 10000, [8862853297653278410377124127898265447504, 53821708321313005415794467555799868616264, 137645132887458577052048361482480938380117, 190352769315271269804848935188611854001318, 150481031842623280452199595492910863091621, 64510598048621703081336238338300167303460, 11690655767470842387354559979421823001800])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_8_o_2_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 8 1 2).eval r := by
  intro r hr
  rw [← um_8_o_2_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_8_o_2
    [(7, 10, 10, 300000000, [113906412859498830590283780495486990058006588278730171475732798173629088226786039487232, 1790091589844584154638680710526579803486298432506170561599795057922708609357525617028864, 13274550321497459157280670582398353755742938579928256879354352507325509158761631160115744, 61679669899463118034898972070272872436869441253754603102002482094210544323190082045983920, 201051573628427061126901275044675050150688319572200224888722819638546294832442158080495547, 487621540104389088708808194380635772629788436034040302282391680905673712375785554692445500, 910478078680771239832183092629578218742563961222684188906169009192097448030047075367056386, 1335310826203132366322276777993301262985723675085258600798252997470407656177319859299009212, 1554833981316765424799704156816023751461391836005720476438514804791628645859466760690406267, 1442382750922009569768425273804419453929747405632814042867886454600699352983630097461487280, 1062622938680861239951331294170331428244977439148607144762278162979575773906655390106393600, 615222074064501815762382059671734783488219991327821686970899799276139373697065974703920000, 274435195201560165019421069615862860363691215119802900146591255747685495035130146695920000, 91184249005260889643443406234843611336117191050197707477053783053733030355689249264000000, 21282598099711921609997404070325700257356794965427947873797294633066797733541957504000000, 3117503838662586827953640235377123297240011824601054795203427887775720338176901760000000, 215883290167455495123913391420609940721939438344298788386988058462505215943339200000000])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_8_o_3_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 8 1 3).eval r := by
  intro r hr
  rw [← um_8_o_3_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_8_o_3
    [(7, 10, 10, 3000000000000, [2701715054750347222611283447782727525264839003774322987923386875651147035938881990238840667950602566456374804816789912428772279263234822144, 78394223062363455283855293811942842912720172551802895199125918691128120659139955374089768887785090121695805856701516556197925989984955594752, 1104007675259297901202187448585429011995863200170798463879369915109481675445666899630411132260537102910369457818479169393918047720496928763648, 10050354975266548971967839591833503334541102023135026057074062240452103444615398415799943738476386780976479626352836784002234995106696182803200, 66459994577022302515217454604773027702744632456398038351991698588761306792218732580807637383562127893285401866798563197956268108391190096596720, 340084217002020241280280857846942709506245474753363859115745539147791206022877620178827197580631684184978177089557297305652922242275521349207992, 1400833415707051340026067845004927028184534898620006288536687805010194766944805087093131566570797398387982730507241665023074081475650652768493921, 4770196304891180127484567751346726212657320730213175799762372567024592642639353067966078237472636012529418751615628198168758590906671440193702674, 13685777450679143377637578566019640345332202798549731956123040419686855803834614164521141014295301620481866817221673734857619679546535781392711615, 33545512488170606895631839499281764486740353352967646464852634666704781815326082636545271445557711963856956469274432665502138743710636282561796840, 70983269350156801913207797856391084162018795410358094125935905342987622910468156206112530214433231903350486475354971789561591895225587376682556663, 130688979173455443683939584340867923248035695363817616655570234596838309534499933224907758004827174387220689826923917000630364462713569060108687514, 210583528341795023906209910479733622318016324790281190047918266788485280578413493671119679143228211305895267345212018402122538805106421082348249201, 298233549515705361276921738646045062294005484214187407315055045653533924411430687478923279210705373077921039350127528876109233724248769151497062740, 372298512595893670154891558534430484906537761520410146462690312204191918105715502044788588398394849918267678499202089447855863080967779953207701800, 410359866365080615001879140853222935270382083282679785453338592207281900215947992788026644577678845416983996559231314032258018479993724714076800000, 399605039410819569810796158588574066832831390193387186227833303513342195389263518735671895419685916850156245151887510999309327148899068243971360000, 343615715587810343945599588815179520380449056950301727288430354331476861510594756249523097318107538193706420923294970596713156056089211528681600000, 260490853705996644294577167807218910947607251801989594475742913540785876857413868689251724534993609030433239058303771428303797825148452805536000000, 173608638988119769465648065280328014877732971572968479221271092611714155305925330793615143427761379897918362005762280277905962576730500476160000000, 101298783772516174543048166816192112510223195506696021421171316701984433796091914969601369810245563230511161737548660769486519538255564425600000000, 51450555089929529183839898224375936894475315605884052383591265424491903348354358673023490907609047478373162761452600086694891262509871296000000000, 22571757373459852547085305819351757058542857907685239026940824644686583391220061519339896437903336050122845910124604357677443794654801280000000000, 8465415302680336487786177545990346981571481925626947798581638030153704911741338731582664226200179294993149248642639964471104135118438400000000000, 2676919997955959936324877447361328242434962297003153564690062855005865689916699360463918325052470234135673499410139242645338532515072000000000000, 700390313942233497990881669503026188447411891951741045873674652710985573442338463935929474969250451657846068520990879158967257871360000000000000, 147650914416516434608538332266528828760560971099932531628119975267663545093194400354167836824968245770579301196191504461942063052800000000000000, 24112880450949122110635991529119883519295467709019231638963531199523689059047450629155699499240033053756954726343974278826234880000000000000000, 2863890547588497992729775233680913082752826418069406879423787455791486746532110636250656712363308737692073547617609152507906560000000000000000, 220174959073057109386849812523420832972716920921598002855215886874118566745612265173667204501434202130918483805307086005094400000000000000000, 8227484457790916156112763759818002076877839882796807705645543422754379056032176965782983763786623525363362305884968811008000000000000000000])]
    rfl rfl rfl r (by simpa using hr)

theorem upper_8_o_4_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)), 0 < (upperMinor schedN10P3 8 1 4).eval r := by
  intro r hr
  rw [← um_8_o_4_eq]
  exact ScaledIPoly.pos_of_checkPosOnIcc 7 10 1 1 um_8_o_4
    [(7, 10, 10, 30000000000000000, [1934090643365692878569384625178319147211978962443024405131131385420222873316903376615849135340445685421311354226894406808549623042815531624241349790391014160431504021246923573811240924862434795913216, 89068025952503873912475573832775713989958420934275438884455305484892600387594351294100159571505639964863917847515230013596272993570730559677313311631062861914957801638814006137433072188858800691871744, 2013240184238809882206644972343301331907852109920769805005420311881235851105645408649493003131085707875926064037354809567580569259962995311652301990038726604734502219582960183402321322035661295351676928, 29770250596187188040827951711982660113525656096338448884161700900100681207046775006690707424164666019401311870508262085255672006764959320296787685401759070017783633074794306703942504317608148756997890048, 323868008604422558689098641959668561774664916435146474369831306572644015560926352747177292266603280263453236639223522644980015235292206130179699349304379019671669169197662809263682709795010054463657176576, 2763765616253909859341106754079484105488455353883204380313090633766642236280522997166632121315192257356452976452401342850742682895864745505073721238379170391322933085071976468375802257698054464875009406464, 19262733171034213116505377991085570661821526658341582885874875961413282627496285320978585002917299530148992902687778129868555809164398275528784349875673388895574371051050424160037727900904683062196398335680, 112731786140411066151005697633585251945751221162635103887462849509119603848286370643845823085341639951742677418584339715414286099599297680202365525664228819903459082870520859457116677119230528403157897401504, 565225076927287281051145493259805179652756624670577140945825382279365010550585499925185352225125379679791480176717406036236859249697390724613466520903642982779362472825096532741736342143608215857195704908029, 2465176093910858956256106058343752576568697998234545092884864889204587759479258945075017711462172696459190170803596431752165029443524554829316235498796563387708766507981941530488684610791775533473591935700648, 9463927676436084148294922264329912699436416889934290254331974971610039778950788232035788393512307505395991964608991562779794599037772550953994085680534077948518169203208001047394022193079927802984545271421740, 32284282426672673729876609065506570690697004575505130989371584788307541668750866852111516791727314964270408777700669854392095167213678908915597049581834909421092420737679950321336728715141254832609791679979032, 98611809869211969164608929886514372751167533317149530061500213682841706726878155847154645470426810288056154386008289807954061396865041966967459742114406573687072466817025656514167022947490890229131856120866606, 271400732921893967595656253144604604683073729654261233308424342942699551726885519543349200697203662473562724265735189880905179764087713924697146701094725361596652189177796117288247469775781626630558922541518936, 676543069866910530590467237412642001321574582210511500816138565895157880778959440286692088215201056181803044191584421687396853720999410896508095832913193517373645036230916203102864349739966976566336452926435692, 1534135656392500867159136215430644130750413012332138810351384922007253333074859649396018222823149198895527051309297319395548222816688809668834971817075259474881337441683664262534197013071736518648509073536558472, 3176057556318943473133882857534284840936967102840703827776255109873048202082217036904529219966203974891431055647771322058105546295045316626943950617757481812580216030368544447905410067661398319484575516362866941, 6021198351596232422237368561909118775798963772128464824814654009021653863661150695129261376440950238774586139599396208133033677026617172470583586607807594873438833229261645591175894240565817058538224421981079360, 10479501473591019207828102432558668234751506709781388308930930132757508676647754625662157338648878630035816080499959641992861410782338834605608552667523067076509170263503395107330413910921051981372184175836684800, 16778889387995378326601892540576751838753084749945926829906552689469594504588360531522639917340077732255455976610725869334746088800637378780572098299066745711773392152416040676818316716623181159157675301526080000, 24756169331179263286564736398885020833207518803722976209436423272616572229359001288219040828116320912816636725659587671240513274971318004199639881451519692422215190045074534655867635577588364735908811882088000000, 33704048262760499006379901492954590283329688351045240186022472655639518608603444972245383360928634925455706484197821316143605547058802095098674084394809574176204836975900273095458650768022857257562999412364800000, 42383870973093923351389576920064396057439494744675293465067250324434921580245202737541787695286449868615863693439475441459403817026475356804120838153318945234721218687401508479756376666744420563553188018688000000, 49266389483641904105185657858595457598032182238825298069238323046961090993576086524777223813183719635839967221509701211688059029610623592730272135075445102142006086458257884716203569615089663007053013399040000000, 52956648659420577153970691616750411522921691323459114946086441640052176286567383152898449613120274649744971032280927294060766755122207197193866088688619419958279736697026340663630797545144178266889739232000000000, 52647541229860549589671166191775909228457104197517596414666224162951811437565527351165183975883782281354162890436526181469857459126356995359934075318718288289253193418101351132260408707522716699386350080000000000, 48403092512320862488399611886212501965806608748908045177542816686165566885439691327334932225820483148069819162954001971950617358768613466659862620980279980159001347760534957634096147689763092897483755520000000000, 41137257724948658419088858498048852669158578974857323122757306535086941030910269538349890155532241503200621524360520115591848814257114227845302911524441125345572887819314668370395256731123358419539251200000000000, 32297669913423059501519007579573235943536709940026760721898308138545192965572593147128349040298237702338228983429235520893748637259144750876387856343121022639162489057836134493851148922272508650907136000000000000, 23402242176938555577290456824570443028779652485727376254702309461769621387294272771707060427588259399875634341536998475783167735014081424961709863770772935135781901951837445122638116223187194858188800000000000000, 15629034071210813868386014611340559098482100785093663500654300597575987257696431900733532664743319065471639759628745309408820011905790655779751850701718860968398607341956741269770952287152372154368000000000000000, 9604652132201789010724243475550851030849995113650208264502757946712896572607362545285204185277708869622848906771525836896098787448134746322273160308030546697783920796522650894506429739552235802624000000000000000, 5420307998463340505912702223771239608009931625741704366759544048258248218407332825905624960820460837063253012537366148849616955329791372131965261918764024933500183012497096441387906313184229411840000000000000000, 2802118025694139427775502244587498219492187248768180617238578633578551546209053567943683087981979782804991109030495871585369532440207499403215208757031954015525438582478735296769381262347805491200000000000000000, 1323051029646589551218832564949140672050512650452465619605700175726599831099046872057257674458998030559028610378832781192642239985930708590877129612495508119073516571115380731609767541619916800000000000000000000, 568518053797231356985809613322694090076005571121908963805012501826590077782245680709668387652318039479266310872547932037082776950805850811557423673339320940196374055508632486527654141033676800000000000000000000, 221376301152622521246981740120967860841932758487252479842949385783296094492179284398006956595529967526195347751794052911198476608758653578441462768270503420769962930667396243609780333578649600000000000000000000, 77714770803271282832690806388026528625403497254707549296533601331439762803828152236794711357125278051637884103930579752937732688129627634624298416339748308238999165844111214144401956438016000000000000000000000, 24443372709174123396623359331330104509953813158065520148953090458980657422168806646882588755332565184782139434098723735914375297110899834711498938648157254159092614723502966421535088967680000000000000000000000, 6836113417355826820982120479126826451560130191678448237417419858844129531812872153320845308159623307481447911717926090431233137606796389465033511455713120907202152642399742931136708608000000000000000000000000, 1684137577678485831031897446831602425094990471393979500234739496646177252174663355337031229200650027082056694970574438874263795932101301280220060359474541430619194555081086308088463360000000000000000000000000, 361203028375431067711445977706356747311342432089696931466485032489972643447346318503406086754166822775197546299279516137042045628362082272259658016389170780601090648177642284398673920000000000000000000000000, 66429136129578783206644449149929571169306406869087112255364138969135958344569880842858984164666110579253752743229236754757976605909377473825906353171018813723688456891055199957811200000000000000000000000000, 10268324048912837351368374179915277196388782976528796901149944737951558612428583664698438609467627968605990720113935063316765103921288314898094901333071169625634027245176063000576000000000000000000000000000, 1297727924888804258846470599928163012680585537220384903132893458244980595218748493621345579397582527814094030157147939699789075083125500319535466231164756423249522076573034086400000000000000000000000000000, 128799838556046880989400695905232526442542247651211795451110678080074110783724842668162829978612669087073575810511292008393343694020533165784999815302307587699597046211411968000000000000000000000000000000, 9416491284389901217660756796801635656043314251126729714966693022210625565456951150173554472556821999734629983791091402783546317107112322149679690097937216002550765135593472000000000000000000000000000000, 450989430646185560653476931903155538373546990420695704313056591875528601068609725472636480638217933492624899274658988444128378525975753556647146228757018107698525262315520000000000000000000000000000000, 10617281271851236674710815256967208723719043408119987107903568960366908056879857516586119203342918117200281176552864498756196531327433422335813209467356722429025458585600000000000000000000000000000000])]
    rfl rfl rfl r (by simpa using hr)

theorem params_pos : ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)),
    0 < (schedN10P3.t1 - 1).eval r ∧
    0 < (schedN10P3.t2 - 1).eval r ∧
    0 < c2Poly.eval r ∧
    0 < (d00Poly schedN10P3).eval r ∧
    0 < (detDPoly schedN10P3).eval r ∧
    0 < (quadPoly schedN10P3).eval r ∧
    0 < (trLamPoly schedN10P3).eval r :=
  fun r hr => ⟨param_t1_pos r hr, param_t2_pos r hr, param_c2_pos r hr,
    param_d00_pos r hr, param_detD_pos r hr, param_quad_pos r hr, param_trLam_pos r hr⟩

theorem minors_pos : ∀ (k parity j : ℕ), 0 ≤ k → k ≤ 8 → parity ≤ 1 →
    1 ≤ j → j ≤ blockLen k parity →
    ∀ r ∈ Set.Icc ((7 : ℝ) / (10 : ℝ)) ((1 : ℝ)),
      0 < (lowerMinor schedN10P3 k parity j).eval r ∧
      0 < (upperMinor schedN10P3 k parity j).eval r := by
  intro k parity j hk_lo hk_hi hpar hj_lo hj_hi r hr
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  · obtain rfl | rfl : parity = 0 ∨ parity = 1 := by omega
    · have hj1 : j = 1 := by simp [blockLen] at hj_hi; omega
      subst hj1; exact ⟨lower_0_e_1_pos r hr, upper_0_e_1_pos r hr⟩
    · simp [blockLen] at hj_hi; omega
  · obtain rfl | rfl : parity = 0 ∨ parity = 1 := by omega
    · have hj1 : j = 1 := by simp [blockLen] at hj_hi; omega
      subst hj1; exact ⟨lower_1_e_1_pos r hr, upper_1_e_1_pos r hr⟩
    · have hj1 : j = 1 := by simp [blockLen] at hj_hi; omega
      subst hj1; exact ⟨lower_1_o_1_pos r hr, upper_1_o_1_pos r hr⟩
  · obtain rfl | rfl : parity = 0 ∨ parity = 1 := by omega
    · obtain rfl | rfl : j = 1 ∨ j = 2 := by simp [blockLen] at hj_hi; omega
      · exact ⟨lower_2_e_1_pos r hr, upper_2_e_1_pos r hr⟩
      · exact ⟨lower_2_e_2_pos r hr, upper_2_e_2_pos r hr⟩
    · have hj1 : j = 1 := by simp [blockLen] at hj_hi; omega
      subst hj1; exact ⟨lower_2_o_1_pos r hr, upper_2_o_1_pos r hr⟩
  · obtain rfl | rfl : parity = 0 ∨ parity = 1 := by omega
    · obtain rfl | rfl : j = 1 ∨ j = 2 := by simp [blockLen] at hj_hi; omega
      · exact ⟨lower_3_e_1_pos r hr, upper_3_e_1_pos r hr⟩
      · exact ⟨lower_3_e_2_pos r hr, upper_3_e_2_pos r hr⟩
    · obtain rfl | rfl : j = 1 ∨ j = 2 := by simp [blockLen] at hj_hi; omega
      · exact ⟨lower_3_o_1_pos r hr, upper_3_o_1_pos r hr⟩
      · exact ⟨lower_3_o_2_pos r hr, upper_3_o_2_pos r hr⟩
  · obtain rfl | rfl : parity = 0 ∨ parity = 1 := by omega
    · obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by simp [blockLen] at hj_hi; omega
      · exact ⟨lower_4_e_1_pos r hr, upper_4_e_1_pos r hr⟩
      · exact ⟨lower_4_e_2_pos r hr, upper_4_e_2_pos r hr⟩
      · exact ⟨lower_4_e_3_pos r hr, upper_4_e_3_pos r hr⟩
    · obtain rfl | rfl : j = 1 ∨ j = 2 := by simp [blockLen] at hj_hi; omega
      · exact ⟨lower_4_o_1_pos r hr, upper_4_o_1_pos r hr⟩
      · exact ⟨lower_4_o_2_pos r hr, upper_4_o_2_pos r hr⟩
  · obtain rfl | rfl : parity = 0 ∨ parity = 1 := by omega
    · obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by simp [blockLen] at hj_hi; omega
      · exact ⟨lower_5_e_1_pos r hr, upper_5_e_1_pos r hr⟩
      · exact ⟨lower_5_e_2_pos r hr, upper_5_e_2_pos r hr⟩
      · exact ⟨lower_5_e_3_pos r hr, upper_5_e_3_pos r hr⟩
    · obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by simp [blockLen] at hj_hi; omega
      · exact ⟨lower_5_o_1_pos r hr, upper_5_o_1_pos r hr⟩
      · exact ⟨lower_5_o_2_pos r hr, upper_5_o_2_pos r hr⟩
      · exact ⟨lower_5_o_3_pos r hr, upper_5_o_3_pos r hr⟩
  · obtain rfl | rfl : parity = 0 ∨ parity = 1 := by omega
    · obtain rfl | rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by simp [blockLen] at hj_hi; omega
      · exact ⟨lower_6_e_1_pos r hr, upper_6_e_1_pos r hr⟩
      · exact ⟨lower_6_e_2_pos r hr, upper_6_e_2_pos r hr⟩
      · exact ⟨lower_6_e_3_pos r hr, upper_6_e_3_pos r hr⟩
      · exact ⟨lower_6_e_4_pos r hr, upper_6_e_4_pos r hr⟩
    · obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by simp [blockLen] at hj_hi; omega
      · exact ⟨lower_6_o_1_pos r hr, upper_6_o_1_pos r hr⟩
      · exact ⟨lower_6_o_2_pos r hr, upper_6_o_2_pos r hr⟩
      · exact ⟨lower_6_o_3_pos r hr, upper_6_o_3_pos r hr⟩
  · obtain rfl | rfl : parity = 0 ∨ parity = 1 := by omega
    · obtain rfl | rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by simp [blockLen] at hj_hi; omega
      · exact ⟨lower_7_e_1_pos r hr, upper_7_e_1_pos r hr⟩
      · exact ⟨lower_7_e_2_pos r hr, upper_7_e_2_pos r hr⟩
      · exact ⟨lower_7_e_3_pos r hr, upper_7_e_3_pos r hr⟩
      · exact ⟨lower_7_e_4_pos r hr, upper_7_e_4_pos r hr⟩
    · obtain rfl | rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by simp [blockLen] at hj_hi; omega
      · exact ⟨lower_7_o_1_pos r hr, upper_7_o_1_pos r hr⟩
      · exact ⟨lower_7_o_2_pos r hr, upper_7_o_2_pos r hr⟩
      · exact ⟨lower_7_o_3_pos r hr, upper_7_o_3_pos r hr⟩
      · exact ⟨lower_7_o_4_pos r hr, upper_7_o_4_pos r hr⟩
  · obtain rfl | rfl : parity = 0 ∨ parity = 1 := by omega
    · obtain rfl | rfl | rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by simp [blockLen] at hj_hi; omega
      · exact ⟨lower_8_e_1_pos r hr, upper_8_e_1_pos r hr⟩
      · exact ⟨lower_8_e_2_pos r hr, upper_8_e_2_pos r hr⟩
      · exact ⟨lower_8_e_3_pos r hr, upper_8_e_3_pos r hr⟩
      · exact ⟨lower_8_e_4_pos r hr, upper_8_e_4_pos r hr⟩
      · exact ⟨lower_8_e_5_pos r hr, upper_8_e_5_pos r hr⟩
    · obtain rfl | rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by simp [blockLen] at hj_hi; omega
      · exact ⟨lower_8_o_1_pos r hr, upper_8_o_1_pos r hr⟩
      · exact ⟨lower_8_o_2_pos r hr, upper_8_o_2_pos r hr⟩
      · exact ⟨lower_8_o_3_pos r hr, upper_8_o_3_pos r hr⟩
      · exact ⟨lower_8_o_4_pos r hr, upper_8_o_4_pos r hr⟩

end CholletOrder10.CertsN10P3
