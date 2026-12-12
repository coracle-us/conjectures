import Conjectures.MincProblem14.SingleSphereFull

/-!
# Strictness and uniqueness on the full doubly stochastic polytope

The positive two-row form has no nonzero null vector orthogonal to a positive
row. Thus the repeated-row identities force all rows of a positive local
minimizer to coincide. A sufficiently small partial average grows the support
of a boundary minimizer and remains a local minimum. Induction on the number of
zero entries completes the proof.
-/

namespace MincProblem14

open Matrix Finset Filter Topology
open GyiresConjecture20 (IsDoublyStochastic J_mat J_mat_apply d_n)

namespace RowAF

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {r k : Fin n} {x y : Fin n → ℝ}

private lemma order_ge_two (hrk : r ≠ k) : 2 ≤ n := by
  have hr := r.isLt
  have hk := k.isLt
  have hne : r.val ≠ k.val := fun h => hrk (Fin.ext h)
  omega

private lemma affine_bounded_above {a b c : ℝ} (h : ∀ t : ℝ, a + t * b ≤ c) : b = 0 := by
  by_contra hne
  have h' := h ((c + 1 - a) / b)
  rw [div_mul_cancel₀ _ hne] at h'
  linarith

/-- A null vector orthogonal to a positive row lies in the kernel. Indeed, the
inequality with variable row `u + t x` gives an affine expression bounded above
for every real `t`. -/
lemma act_zero_of_null (hA : ∀ a b, 0 < A a b) (hrk : r ≠ k) (hy : ∀ i, 0 < y i)
    (hxx : two A r k x x = 0) (hxy : two A r k x y = 0) (i : Fin n) :
    act (kernel A r k) x i = 0 := by
  let K := kernel A r k
  have hs : ∀ a b, K a b = K b a := kernel_symm A hrk
  have hp : 0 < form K y y := form_pos (order_ge_two hrk) (kernel_nonneg hA r k)
    (kernel_pos hA hrk) hy hy
  have hxx' : form K x x = 0 := (form_kernel A hrk x x).trans hxx
  have hxy' : form K x y = 0 := (form_kernel A hrk x y).trans hxy
  let u := basis i
  have hzero : 2 * form K u x * form K y y = 0 := by
    apply affine_bounded_above (a := form K u u * form K y y) (c := form K u y ^ 2)
    intro t
    have h := two_af_positive n A hA r k hrk ((1 : ℝ) • u + t • x) y hy
    rw [← form_kernel A hrk, ← form_kernel A hrk, ← form_kernel A hrk,
      form_quad hs, form_linear, hxx', hxy'] at h
    linarith
  rw [act_kernel A hrk, ← form_kernel A hrk]
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hp.ne')).resolve_left (by norm_num)

/-- Strictness on the hyperplane orthogonal to a positive vector. For the
induction, expand along a third row. Each cofactor is nonpositive and their
positive weighted sum is zero, so every deleted problem has equality. -/
theorem zero_of_null (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ a b, 0 < A a b) (r k : Fin n) (hrk : r ≠ k)
    (x y : Fin n → ℝ) (hy : ∀ i, 0 < y i)
    (hxx : two A r k x x = 0) (hxy : two A r k x y = 0) : x = 0 := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ m ih =>
    have hnull := act_zero_of_null hA hrk hy hxx hxy
    have hn := order_ge_two hrk
    rcases eq_or_lt_of_le hn with he | hlarge
    · obtain rfl : m = 1 := by omega
      have h0 := hnull 0
      have h1 := hnull 1
      rw [act_kernel A hrk, two_order_two A hrk] at h0 h1
      simp [basis] at h0 h1
      funext i
      fin_cases i <;> simp [h0, h1]
    obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card
      (show ({r, k} : Finset (Fin (m+1))).card < (univ : Finset (Fin (m+1))).card by
        rw [card_pair hrk, card_univ, Fintype.card_fin]; exact hlarge)
    have hrw : r ≠ w := fun h => hw (by simp [h])
    have hkw : k ≠ w := fun h => hw (by simp [h])
    obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hrw
    obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq hkw
    have hne : r' ≠ k' := fun he => hrk (by rw [← hr', ← hk', he])
    let N (i : Fin (m+1)) := A.submatrix w.succAbove i.succAbove
    let u (i : Fin (m+1)) := x ∘ i.succAbove
    let v (i : Fin (m+1)) := A w ∘ i.succAbove
    have hN (i : Fin (m+1)) (a b : Fin m) : 0 < N i a b := hA _ _
    have hv (i : Fin (m+1)) (a : Fin m) : 0 < v i a := hA _ _
    have hcross (i : Fin (m+1)) : two (N i) r' k' (u i) (v i) = 0 := by
      have h := hnull i
      rw [act_kernel_eq_minor A hrk hrw hkw, ← hr', ← hk', minor_two] at h
      exact (two_symm _ hne _ _).trans h
    have hnonpos (i : Fin (m+1)) : A w i * two (N i) r' k' (u i) (u i) ≤ 0 := by
      have h := two_af_positive m (N i) (hN i) r' k' hne (u i) (v i) (hv i)
      rw [hcross, sq, zero_mul] at h
      have hp : 0 < two (N i) r' k' (v i) (v i) := by
        rw [← form_kernel _ hne]
        exact form_pos (order_ge_two hne) (kernel_nonneg (hN i) r' k')
          (kernel_pos (hN i) hne) (hv i) (hv i)
      exact mul_nonpos_of_nonneg_of_nonpos (hA w i).le (nonpos_of_mul_nonpos_left h hp)
    have hsum : ∑ i, A w i * two (N i) r' k' (u i) (u i) = 0 := by
      rw [two_expand_third A hrw hkw, ← hr', ← hk'] at hxx
      simp_rw [minor_two] at hxx
      exact hxx
    have hrestricted (i : Fin (m+1)) : u i = 0 := by
      have he := (sum_eq_zero_iff_of_nonpos (fun j _ => hnonpos j)).mp hsum i (mem_univ _)
      exact ih (N i) (hN i) r' k' hne (u i) (v i) (hv i)
        ((mul_eq_zero.mp he).resolve_left (hA w i).ne') (hcross i)
    funext j
    obtain ⟨i, _, hij⟩ := exists_mem_notMem_of_card_lt_card
      (show ({j} : Finset (Fin (m+1))).card < (univ : Finset (Fin (m+1))).card by
        rw [card_singleton, card_univ, Fintype.card_fin]; omega)
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (show j ≠ i from
      fun he => hij (mem_singleton.mpr he.symm))
    rw [← ha]
    exact congrFun (hrestricted i) a

end RowAF

namespace RowAF

/-- Equality in the signed two-row inequality for positive fixed rows and a
positive reference row occurs precisely on the span of the reference row. -/
theorem two_af_eq_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {r k : Fin n}
    {x y : Fin n → ℝ} (hA : ∀ a b, 0 < A a b) (hrk : r ≠ k) (hy : ∀ i, 0 < y i) :
    two A r k x x * two A r k y y = two A r k x y ^ 2 ↔ ∃ c : ℝ, x = c • y := by
  let K := kernel A r k
  have hs : ∀ a b, K a b = K b a := kernel_symm A hrk
  have hp : 0 < form K y y := form_pos (order_ge_two hrk) (kernel_nonneg hA r k)
    (kernel_pos hA hrk) hy hy
  rw [← form_kernel A hrk, ← form_kernel A hrk, ← form_kernel A hrk]
  constructor
  · intro he
    let v := form K y y • x + (-form K x y) • y
    have hxx : two A r k v v = 0 := by
      rw [← form_kernel A hrk, form_quad hs]
      change form K x x * form K y y = form K x y ^ 2 at he
      linear_combination form K y y * he
    have hxy : two A r k v y = 0 := by
      rw [← form_kernel A hrk, form_linear]
      ring
    have hv := zero_of_null n A hA r k hrk _ _ hy hxx hxy
    refine ⟨form K x y / form K y y, ?_⟩
    funext i
    have hvi := congrFun hv i
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hvi
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hp.ne']
    linarith
  · rintro ⟨c, rfl⟩
    rw [form_smul_sq hs, form_smul]
    ring

end RowAF

variable {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}

theorem IsBirkhoffLocalMin.eq_uniform_of_pos (h : IsBirkhoffLocalMin X)
    (hpos : ∀ i j, 0 < X i j) : X = J_mat n := by
  by_contra hne
  obtain ⟨r, k, hrk⟩ := exists_unequal_rows h.1 hne
  have hne' : r ≠ k := fun he => hrk (congrArg X he)
  have he : RowAF.two X r k (X r) (X r) * RowAF.two X r k (X k) (X k) =
      RowAF.two X r k (X r) (X k) ^ 2 := by
    unfold RowAF.two
    rw [X.updateRow_comm hne'.symm, updateRow_eq_self, updateRow_eq_self, updateRow_eq_self,
      h.copy_row_eq, h.copy_row_eq, sq]
  obtain ⟨c, hc⟩ := (RowAF.two_af_eq_iff hpos hne' (hpos k)).mp he
  have hsum := h.1.row_sum r
  rw [hc] at hsum
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, h.1.row_sum, mul_one] at hsum
  exact hrk (by simpa [hsum] using hc)

private noncomputable def zeroEntries (A : Matrix (Fin n) (Fin n) ℝ) : Finset (Fin n × Fin n) :=
  univ.filter fun p => A p.1 p.2 = 0

/-- At a boundary point, mix a row having a zero with one that is positive
in that column. An arbitrarily small nonzero step reduces the number of zeros.
We take the step inside the original minimizing neighborhood. -/
private lemma smaller_zero_set (h : IsBirkhoffLocalMin X) (hzero : ∃ i j, X i j = 0) :
    ∃ Y : Matrix (Fin n) (Fin n) ℝ, IsBirkhoffLocalMin Y ∧ Y ≠ J_mat n ∧
      (zeroEntries Y).card < (zeroEntries X).card := by
  obtain ⟨i, j, hij⟩ := hzero
  have hex : ∃ k, 0 < X k j := by
    by_contra! hle
    have hp := sum_nonpos (s := univ) (fun k _ => hle k)
    rw [h.1.col_sum] at hp
    norm_num at hp
  obtain ⟨k, hkj⟩ := hex
  have hloc : ∀ᶠ Y in 𝓝 X, IsDoublyStochastic Y → X.permanent ≤ Y.permanent :=
    eventually_nhdsWithin_iff.mp h.2
  have htend : Tendsto (mixRows X i k) (𝓝 0) (𝓝 X) := by
    simpa using (mixRows_continuous X i k).continuousAt (x := 0) |>.tendsto
  obtain ⟨ε, hε, hmin⟩ := Metric.eventually_nhds_iff.mp (htend.eventually hloc.eventually_nhds)
  let t := min ε (1 / 2) / 2
  have ht0 : 0 < t := half_pos (lt_min hε (by norm_num))
  have ht' : t < min ε (1 / 2) := half_lt_self (lt_min hε (by norm_num))
  obtain ⟨hte, ht2⟩ := lt_min_iff.mp ht'
  have h1t : 0 < 1 - t := by linarith
  let Y := mixRows X i k t
  refine ⟨Y, ⟨mixRows_doublyStochastic h.1 i k ⟨ht0.le, by linarith⟩, ?_⟩, ?_, ?_⟩
  · apply eventually_nhdsWithin_iff.mpr
    have he : Y.permanent = X.permanent := h.permanent_mixRows_eq i k t
    rw [he]
    exact hmin (y := t) (by simpa [Real.dist_eq, abs_of_pos ht0] using hte)
  · intro he
    have heq : Y i j = Y k j := by rw [he, J_mat_apply, J_mat_apply]
    simp [Y, mixRows, hij] at heq
    linarith [heq.resolve_right hkj.ne']
  · have hsub : zeroEntries Y ⊆ zeroEntries X := by
      rintro ⟨a,b⟩ hp
      have hp' : Y a b = 0 := (mem_filter.mp hp).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra hne
      have ha := lt_of_le_of_ne (h.1.nonneg a b) (Ne.symm hne)
      have hpos : 0 < Y a b := add_pos_of_pos_of_nonneg (mul_pos h1t ha)
        (mul_nonneg ht0.le (h.1.nonneg (Equiv.swap i k a) b))
      exact hpos.ne' hp'
    refine card_lt_card ((ssubset_iff_of_subset hsub).mpr
      ⟨(i,j), mem_filter.mpr ⟨mem_univ _, hij⟩, ?_⟩)
    intro he
    have hz : Y i j = 0 := (mem_filter.mp he).2
    simp [Y, mixRows, hij, ht0.ne', hkj.ne'] at hz

/-- The uniform matrix is the only local minimum, including at the boundary. -/
theorem IsBirkhoffLocalMin.eq_uniform (h : IsBirkhoffLocalMin X) : X = J_mat n := by
  induction hw : (zeroEntries X).card using Nat.strong_induction_on generalizing X with
  | h m ih =>
    by_cases hz : ∃ i j, X i j = 0
    · obtain ⟨Y, hy, hne, hlt⟩ := smaller_zero_set h hz
      exact (hne (ih _ (hlt.trans_eq hw) hy rfl)).elim
    push Not at hz
    exact h.eq_uniform_of_pos (fun i j => lt_of_le_of_ne (h.1.nonneg i j) (hz i j).symm)

/-- The van der Waerden lower bound with equality characterized in every order. -/
theorem vanDerWaerden_eq_iff (hX : IsDoublyStochastic X) :
    X.permanent = d_n n ↔ X = J_mat n := by
  constructor
  · intro he
    apply IsBirkhoffLocalMin.eq_uniform
    refine ⟨hX, eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun Y hY => ?_)⟩
    exact he.le.trans (vanDerWaerden_all n Y hY)
  · rintro rfl
    exact GyiresConjecture20.J_mat_permanent n

theorem vanDerWaerden_strict (hX : IsDoublyStochastic X) (hne : X ≠ J_mat n) :
    d_n n < X.permanent :=
  lt_of_le_of_ne (vanDerWaerden_all n X hX)
    (Ne.symm (fun he => hne ((vanDerWaerden_eq_iff hX).mp he)))

end MincProblem14

/-!
# Connected permanent sublevels and a strict one-sphere theorem

Any nonempty permanent sublevel on the full doubly stochastic polytope is
connected. For any continuous real-valued statistic `g`, every intermediate value
between `g(J/n)` and `g(X)` below `g(X)` is attained at strictly smaller permanent.
In particular the minimum permanent on a sphere strictly increases with its radius.
-/

namespace MincProblem14

open Matrix Filter Topology
open GyiresConjecture20 (IsDoublyStochastic J_mat d_n)

variable {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}

/-- If the sublevel is separated into two relatively open pieces, minimizing
over the complement of the other open set produces an ordinary local minimum
in each piece. Both would have to contain the same uniform matrix. -/
theorem permanent_sublevel_preconnected (n : ℕ) {I : Set ℝ} (hI : IsLowerSet I) :
    IsPreconnected {A : Matrix (Fin n) (Fin n) ℝ | IsDoublyStochastic A ∧ A.permanent ∈ I} := by
  let S := {A : Matrix (Fin n) (Fin n) ℝ | IsDoublyStochastic A ∧ A.permanent ∈ I}
  intro U V hU hV hcover hU' hV'
  by_contra hdis
  have side (D E : Set (Matrix (Fin n) (Fin n) ℝ)) (hD : IsOpen D) (hE : IsOpen E)
      (hc : S ⊆ D ∪ E) (hne : (S ∩ D).Nonempty) (hd : ¬(S ∩ (D ∩ E)).Nonempty) :
      J_mat n ∈ S ∩ D := by
    obtain ⟨A, ha, haD⟩ := hne
    have haE : A ∉ E := fun h => hd ⟨A, ha, haD, h⟩
    obtain ⟨B, ⟨hb, hbE⟩, hmin⟩ := ((isCompact_doublyStochastic n).diff hE).exists_isMinOn
      ⟨A, ha.1, haE⟩ (continuous_permanent_real n).continuousOn
    have hbS : B ∈ S := ⟨hb, hI (isMinOn_iff.mp hmin A ⟨ha.1, haE⟩) ha.2⟩
    have hbD : B ∈ D := (hc hbS).resolve_right hbE
    have hlocal : IsBirkhoffLocalMin B := by
      refine ⟨hb, eventually_nhdsWithin_iff.mpr ?_⟩
      filter_upwards [hD.mem_nhds hbD] with C hcD hC
      by_contra! hlt
      have hcS : C ∈ S := ⟨hC, hI hlt.le hbS.2⟩
      have hcE : C ∉ E := fun h => hd ⟨C, hcS, hcD, h⟩
      exact hlt.not_ge (isMinOn_iff.mp hmin C ⟨hC, hcE⟩)
    rw [← hlocal.eq_uniform]
    exact ⟨hbS, hbD⟩
  have h₁ := side U V hU hV hcover hU' hdis
  have h₂ := side V U hV hU (fun _ h => (hcover h).symm) hV'
    (fun ⟨A, ha, hv, hu⟩ => hdis ⟨A, ha, hu, hv⟩)
  exact hdis ⟨J_mat n, h₁.1, h₁.2, h₂.2⟩

theorem permanent_sublevel_connected {p : ℝ} (hX : IsDoublyStochastic X)
    (hx : X.permanent ≤ p) :
    IsConnected {A : Matrix (Fin n) (Fin n) ℝ | IsDoublyStochastic A ∧ A.permanent ≤ p} :=
  ⟨⟨X, hX, hx⟩, permanent_sublevel_preconnected n (isLowerSet_Iic p)⟩

theorem permanent_strict_sublevel_connected {p : ℝ} (hX : IsDoublyStochastic X)
    (hx : X.permanent < p) :
    IsConnected {A : Matrix (Fin n) (Fin n) ℝ | IsDoublyStochastic A ∧ A.permanent < p} :=
  ⟨⟨X, hX, hx⟩, permanent_sublevel_preconnected n (isLowerSet_Iio p)⟩

/-- Strict descent to an arbitrary continuous intermediate level. No
monotonicity is required along the segment joining the two matrices. -/
theorem permanent_strict_descent_to_level {g : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hg : Continuous g) {s : ℝ} (hs : g (J_mat n) ≤ s)
    (hX : IsDoublyStochastic X) (hx : s < g X) :
    ∃ Y, IsDoublyStochastic Y ∧ g Y = s ∧ Y.permanent < X.permanent := by
  have hne : X ≠ J_mat n := by
    intro he
    rw [he] at hx
    exact hx.not_ge hs
  have hex : ∃ Z, IsDoublyStochastic Z ∧ s < g Z ∧ Z.permanent < X.permanent := by
    by_contra! h
    have hev : ∀ᶠ Z in 𝓝 X, s < g Z :=
      continuousAt_const.eventually_lt hg.continuousAt hx
    exact hne (IsBirkhoffLocalMin.eq_uniform ⟨hX, eventually_nhdsWithin_iff.mpr
      (hev.mono fun Z hz hZ => h Z hZ hz)⟩)
  obtain ⟨Z, hZ, hz, hp⟩ := hex
  obtain ⟨i, _, _⟩ := exists_unequal_rows hX hne
  have hJ := GyiresConjecture20.J_mat_isDoublyStochastic (Nat.zero_lt_of_lt i.isLt)
  have hj : (J_mat n).permanent < X.permanent := by
    rw [GyiresConjecture20.J_mat_permanent]
    exact vanDerWaerden_strict hX hne
  have hc := permanent_strict_sublevel_connected hZ hp
  obtain ⟨Y, ⟨hY, hy⟩, he⟩ := hc.2.intermediate_value
    (a := J_mat n) (b := Z) ⟨hJ, hj⟩ ⟨hZ, hp⟩ hg.continuousOn ⟨hs, hz.le⟩
  exact ⟨Y, hY, he, hy⟩

theorem permanent_strict_descent_to_sphere {s : ℝ} (hs : 0 ≤ s)
    (hX : IsDoublyStochastic X) (hx : s < frobNormSq (X - J_mat n)) :
    ∃ Y, IsDoublyStochastic Y ∧ frobNormSq (Y - J_mat n) = s ∧ Y.permanent < X.permanent := by
  apply permanent_strict_descent_to_level (continuous_frobNormSq_sub (J_mat n)) _ hX hx
  exact ((frobNormSq_eq_zero_iff _).mpr (sub_self _)).le.trans hs

/-- A weak lower bound on the sphere becomes strict throughout the open exterior. -/
theorem permanent_strict_exterior_of_weak_sphere {s p : ℝ} (hs : 0 ≤ s)
    (hbarrier : ∀ A, IsDoublyStochastic A → frobNormSq (A - J_mat n) = s → p ≤ A.permanent)
    (hX : IsDoublyStochastic X) (hx : s < frobNormSq (X - J_mat n)) : p < X.permanent := by
  obtain ⟨Y, hY, hy, hp⟩ := permanent_strict_descent_to_sphere hs hX hx
  exact (hbarrier Y hY hy).trans_lt hp

/-- Even a weak sphere comparison suffices for the truncated quantitative gain. -/
theorem XStar_gain_of_weak_sphere {s : ℝ} (hs : 0 ≤ s)
    (hbarrier : ∀ A, IsDoublyStochastic A → frobNormSq (A - J_mat n) = s →
      (XStar n).permanent + d_n n / (1200 * ((n : ℝ) - 1)) ≤ A.permanent)
    (hinner : ∀ A, IsInBrualdiFace A → frobNormSq (A - J_mat n) < s →
      (XStar n).permanent + d_n n / 50 * frobNormSq (A - XStar n) ≤ A.permanent)
    (hX : IsInBrualdiFace X) :
    (XStar n).permanent + d_n n / 50 *
      min (frobNormSq (X - XStar n)) (1 / (24 * ((n : ℝ) - 1))) ≤ X.permanent := by
  have hcoef : 0 ≤ d_n n / 50 := div_nonneg (GyiresConjecture20.d_n_nonneg n) (by norm_num)
  rcases lt_or_ge (frobNormSq (X - J_mat n)) s with hi | ho
  · exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_left _ _) hcoef))
      (hinner X hX hi)
  obtain ⟨Y, hY, hy, hp⟩ := permanent_sublevel_meets_sphere hs hX.1 ho le_rfl
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_right _ _) hcoef)) ?_
  rw [div_mul_div_comm, mul_one, ← mul_assoc, show (50 : ℝ) * 24 = 1200 by norm_num]
  exact (hbarrier Y hY hy).trans hp

end MincProblem14
