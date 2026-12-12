import Conjectures.MincProblem14.Main
import Mathlib.Topology.Instances.Matrix
import Mathlib.Combinatorics.Hall.Basic

/-!
# Permanent sublevels and the single-sphere reduction for Brualdi's face

The two-row Alexandrov–Fenchel inequality and the full stochastic exterior theorem
are unconditional. The face-specific global results require comparisons on a single
sphere and on the part of Brualdi's face inside that sphere. All radii are squared.
-/

/-!
# Alexandrov–Fenchel for repeated rows of a nonnegative permanent

The two variable rows give a symmetric form `B`. For a strictly positive third
row `z`, expanding in that row and applying the lower-order inequality gives
`B(x,x) ≤ ∑ i, (Kx)_i² / d_i`, where `K` represents `B` and `d_i = (Kz)_i / z_i`.
A real variational argument gives nonpositivity on `B(x,z) = 0`. We then move the
reference vector from `z` to any positive vector, and take a limit at the boundary.
-/

namespace MincProblem14

open Matrix Finset Filter Topology

namespace RowAF

variable {n : ℕ}

noncomputable def act (K : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, K i j * y j

noncomputable def form (K : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) : ℝ :=
  ∑ i, x i * act K y i

noncomputable def weight (K : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  act K z i / z i

noncomputable def normSq (d x : Fin n → ℝ) : ℝ :=
  ∑ i, d i * x i ^ 2

variable {K : Matrix (Fin n) (Fin n) ℝ} {d x y z : Fin n → ℝ}

lemma form_symm (hs : ∀ i j, K i j = K j i) (x y : Fin n → ℝ) :
    form K x y = form K y x := by
  simp only [form, act, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hs j i]
  ring

lemma form_linear (K : Matrix (Fin n) (Fin n) ℝ) (x y z : Fin n → ℝ) (s t : ℝ) :
    form K (s • x + t • y) z = s * form K x z + t * form K y z := by
  simp only [form, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    sum_add_distrib, ← mul_sum]

lemma form_quad (hs : ∀ i j, K i j = K j i) (x y : Fin n → ℝ) (s t : ℝ) :
    form K (s • x + t • y) (s • x + t • y) =
      s^2 * form K x x + 2 * s * t * form K x y + t^2 * form K y y := by
  rw [form_linear, form_symm hs x, form_symm hs y, form_linear, form_linear, form_symm hs y x]
  ring

lemma normSq_quad (d x y : Fin n → ℝ) (s t : ℝ) :
    normSq d (s • x + t • y) =
      s^2 * normSq d x + 2 * s * t * (∑ i, d i * x i * y i) + t^2 * normSq d y := by
  simp only [normSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

lemma act_pos (hn : 2 ≤ n) (hnn : ∀ i j, 0 ≤ K i j) (hpos : ∀ i j, i ≠ j → 0 < K i j)
    (hz : ∀ i, 0 < z i) (i : Fin n) : 0 < act K z i := by
  obtain ⟨j, hj, hji⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i} : Finset (Fin n)).card < (univ : Finset (Fin n)).card by
      rw [card_singleton, card_univ, Fintype.card_fin]; omega)
  have hij : i ≠ j := fun he => hji (mem_singleton.mpr he.symm)
  exact sum_pos' (fun l _ => mul_nonneg (hnn i l) (hz l).le)
    ⟨j, hj, mul_pos (hpos i j hij) (hz j)⟩

lemma form_pos (hn : 2 ≤ n) (hnn : ∀ i j, 0 ≤ K i j) (hpos : ∀ i j, i ≠ j → 0 < K i j)
    (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i) : 0 < form K x z :=
  sum_pos (fun i _ => mul_pos (hx i) (act_pos hn hnn hpos hz i))
    ⟨⟨0, by omega⟩, mem_univ _⟩

/-- Difference of the diagonal form and the given form, as a sum of squares. -/
lemma energy_identity (hs : ∀ i j, K i j = K j i) (hz : ∀ i, 0 < z i) (x : Fin n → ℝ) :
    2 * (normSq (weight K z) x - form K x x) =
      ∑ i, ∑ j, K i j * z i * z j * (x i / z i - x j / z j)^2 := by
  have h₁ : ∑ i, ∑ j, K i j * z i * z j * (x i / z i)^2 = normSq (weight K z) x := by
    refine sum_congr rfl fun i _ => ?_
    simp only [weight, act, sum_div, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    field_simp [(hz i).ne']
  have h₂ : ∑ i, ∑ j, K i j * z i * z j * (x j / z j)^2 = normSq (weight K z) x := by
    rw [sum_comm, ← h₁]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hs j i]
    ring
  have h₃ : ∑ i, ∑ j, K i j * z i * z j * (x i / z i) * (x j / z j) = form K x x := by
    simp only [form, act, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    field_simp [(hz i).ne', (hz j).ne']
  calc
    2 * (normSq (weight K z) x - form K x x) =
        (∑ i, ∑ j, K i j * z i * z j * (x i / z i)^2) +
        (∑ i, ∑ j, K i j * z i * z j * (x j / z j)^2) -
        2 * (∑ i, ∑ j, K i j * z i * z j * (x i / z i) * (x j / z j)) := by
      rw [h₁, h₂, h₃]; ring
    _ = _ := by
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring

lemma form_strict (hn : 2 ≤ n) (hs : ∀ i j, K i j = K j i)
    (hnn : ∀ i j, 0 ≤ K i j) (hpos : ∀ i j, i ≠ j → 0 < K i j)
    (hz : ∀ i, 0 < z i) (hxz : form K x z = 0) (hx : 0 < form K x x) :
    form K x x < normSq (weight K z) x := by
  have hneq : ∃ i j, x i / z i ≠ x j / z j := by
    by_contra! hall
    let k : Fin n := ⟨0, by omega⟩
    have he : form K x z = (x k / z k) * form K z z := by
      unfold form
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← hall i k]
      field_simp [(hz i).ne']
    have hz0 := (mul_eq_zero.mp (he.symm.trans hxz)).resolve_right (form_pos hn hnn hpos hz hz).ne'
    have hzero (i : Fin n) : x i = 0 := by
      have h := (div_eq_iff (hz i).ne').mp ((hall i k).trans hz0)
      simpa using h
    simp [form, hzero] at hx
  obtain ⟨i, j, hij⟩ := hneq
  have hne : i ≠ j := fun he => hij (by rw [he])
  have hnn' (a b : Fin n) : 0 ≤ K a b * z a * z b * (x a / z a - x b / z b)^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (hnn a b) (hz a).le) (hz b).le) (sq_nonneg _)
  have hp : 0 < 2 * (normSq (weight K z) x - form K x x) := by
    rw [energy_identity hs hz]
    refine sum_pos' (fun a _ => sum_nonneg fun b _ => hnn' a b) ⟨i, mem_univ _,
      sum_pos' (fun b _ => hnn' i b) ⟨j, mem_univ _, ?_⟩⟩
    exact mul_pos (mul_pos (mul_pos (hpos i j hne) (hz i)) (hz j))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hij))
  linarith

lemma normSq_pos (hd : ∀ i, 0 < d i) (hx : x ≠ 0) : 0 < normSq d x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact sum_pos' (fun j _ => mul_nonneg (hd j).le (sq_nonneg _))
    ⟨i, mem_univ _, mul_pos (hd i) (sq_pos_of_ne_zero hi)⟩

lemma normSq_smul (d x : Fin n → ℝ) (s : ℝ) : normSq d (s • x) = s^2 * normSq d x := by
  simpa using normSq_quad d x x s 0

lemma form_smul (K : Matrix (Fin n) (Fin n) ℝ) (x z : Fin n → ℝ) (s : ℝ) :
    form K (s • x) z = s * form K x z := by
  simpa using form_linear K x x z s 0

lemma form_smul_sq (hs : ∀ i j, K i j = K j i) (x : Fin n → ℝ) (s : ℝ) :
    form K (s • x) (s • x) = s^2 * form K x x := by
  simpa using form_quad hs x x s 0

lemma compact_section (hd : ∀ i, 0 < d i) (K : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    IsCompact {x | normSq d x = 1 ∧ form K x z = 0} := by
  let b (i : Fin n) := Real.sqrt (1 / d i)
  have hc : IsCompact (Set.Icc (-b) b) := isCompact_Icc
  refine hc.of_isClosed_subset ?_ ?_
  · rw [Set.ofPred_and]
    exact IsClosed.inter (isClosed_eq (by unfold normSq; fun_prop) continuous_const)
      (isClosed_eq (by unfold form; fun_prop) continuous_const)
  · intro x hx
    have bound (i : Fin n) : |x i| ≤ b i := by
      apply Real.abs_le_sqrt
      rw [le_div_iff₀ (hd i), mul_comm, ← hx.1]
      exact single_le_sum (f := fun j => d j * x j ^ 2)
        (fun j _ => mul_nonneg (hd j).le (sq_nonneg _)) (mem_univ i)
    exact ⟨fun i => (abs_le.mp (bound i)).1, fun i => (abs_le.mp (bound i)).2⟩

lemma normalize_section (hd : ∀ i, 0 < d i) (hx : x ≠ 0) (hxz : form K x z = 0) :
    ∃ s : ℝ, 0 < s ∧ normSq d (s • x) = 1 ∧ form K (s • x) z = 0 := by
  have hp := normSq_pos hd hx
  refine ⟨Real.sqrt (1 / normSq d x), by positivity, ?_, ?_⟩
  · rw [normSq_smul, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hp.ne']
  · rw [form_smul, hxz, mul_zero]

/-- If the form is positive somewhere on the hyperplane, the weighted Rayleigh
quotient has a positive maximum attained at a weighted unit vector. -/
lemma exists_rayleigh_max (hs : ∀ i j, K i j = K j i) (hd : ∀ i, 0 < d i)
    (hxz : form K x z = 0) (hx : 0 < form K x x) :
    ∃ u, normSq d u = 1 ∧ form K u z = 0 ∧ 0 < form K u u ∧
      ∀ v, form K v z = 0 → form K v v ≤ form K u u * normSq d v := by
  have hne : x ≠ 0 := by
    rintro rfl
    simp [form] at hx
  obtain ⟨s, hs0, hsn, hsz⟩ := normalize_section hd hne hxz
  have hc : Continuous (fun v => form K v v) := by unfold form act; fun_prop
  obtain ⟨u, hu, hmax⟩ := (compact_section hd K z).exists_isMaxOn ⟨s • x, hsn, hsz⟩ hc.continuousOn
  have hmax' := isMaxOn_iff.mp hmax
  have hp : 0 < form K u u := by
    have h := hmax' (s • x) ⟨hsn, hsz⟩
    rw [form_smul_sq hs] at h
    exact lt_of_lt_of_le (mul_pos (sq_pos_of_pos hs0) hx) h
  refine ⟨u, hu.1, hu.2, hp, fun v hv => ?_⟩
  rcases eq_or_ne v 0 with rfl | hne'
  · simp [form, normSq]
  obtain ⟨t, ht, htn, htz⟩ := normalize_section hd hne' hv
  have h := hmax' (t • v) ⟨htn, htz⟩
  rw [form_smul_sq hs] at h
  rw [normSq_smul] at htn
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp
  rwa [mul_left_comm, htn, mul_one]

/-- A quadratic nonnegative on the whole real line with zero constant term
has vanishing linear term. -/
private lemma quadratic_linear_zero {a b : ℝ}
    (h : ∀ t : ℝ, 0 ≤ 2 * a * t + b * t^2) : a = 0 := by
  have hd : HasDerivAt (fun t : ℝ => 2 * a * t + b * t^2) (2 * a) 0 := by
    simpa using! (((hasDerivAt_id (0 : ℝ)).const_mul (2 * a)).fun_add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul b))
  have h0 := deriv_eq_zero_of_min_Ioo one_pos (fun t _ => by simpa using h t) hd
  linarith

/-- The maximizing direction only has to be tested against a single tangent:
we state the variational identity for an arbitrary tangent `v`. -/
lemma rayleigh_identity (hs : ∀ i j, K i j = K j i) (hu : normSq d x = 1)
    (hxz : form K x z = 0) (hyz : form K y z = 0)
    (hmax : ∀ v, form K v z = 0 → form K v v ≤ form K x x * normSq d v) :
    form K x y = form K x x * (∑ i, d i * x i * y i) := by
  have he : form K x x * (∑ i, d i * x i * y i) - form K x y = 0 := by
    apply quadratic_linear_zero (b := form K x x * normSq d y - form K y y)
    intro t
    have h := hmax ((1 : ℝ) • x + t • y) (by rw [form_linear, hxz, hyz]; ring)
    rw [form_quad hs, normSq_quad, hu] at h
    linarith
  exact (sub_eq_zero.mp he).symm

/-- A local-to-global argument for symmetric forms. The last hypothesis is
precisely what expansion along the third row and induction give. -/
theorem nonpos_on_orthogonal (hn : 2 ≤ n) (hs : ∀ i j, K i j = K j i)
    (hnn : ∀ i j, 0 ≤ K i j) (hpos : ∀ i j, i ≠ j → 0 < K i j)
    (hz : ∀ i, 0 < z i)
    (hloc : ∀ v, form K v v ≤ ∑ i, z i * (act K v i)^2 / act K z i)
    (hxz : form K x z = 0) : form K x x ≤ 0 := by
  by_contra! hx
  let d := weight K z
  have ha (i : Fin n) : 0 < act K z i := act_pos hn hnn hpos hz i
  have hd (i : Fin n) : 0 < d i := div_pos (ha i) (hz i)
  obtain ⟨u, hu, huz, hposu, hmax⟩ := exists_rayleigh_max hs hd hxz hx
  have hlt : form K u u < 1 := (form_strict hn hs hnn hpos hz huz hposu).trans_eq hu
  let v (i : Fin n) := z i * act K u i / act K z i
  have hvz : form K v z = 0 := by
    rw [← huz, form_symm hs u z]
    refine sum_congr rfl fun i _ => ?_
    exact div_mul_cancel₀ _ (ha i).ne'
  have hdv : (∑ i, d i * u i * v i) = form K u u := by
    refine sum_congr rfl fun i _ => ?_
    simp only [d, v, weight]
    field_simp [(ha i).ne', (hz i).ne']
  have huv : form K u v = ∑ i, z i * (act K u i)^2 / act K z i := by
    rw [form_symm hs u v]
    refine sum_congr rfl fun i _ => ?_
    simp only [v]
    ring
  have he := rayleigh_identity hs hu huz hvz hmax
  rw [hdv, huv] at he
  have hi := hloc u
  rw [he] at hi
  exact (mul_lt_of_lt_one_right hposu hlt).not_ge hi

/-- Moving the reference vector from `z` to a positive `y`. -/
lemma reverse_cauchy (hs : ∀ i j, K i j = K j i)
    (horth : ∀ v, form K v z = 0 → form K v v ≤ 0)
    (hyz : 0 < form K y z) (hy : 0 < form K y y) (x : Fin n → ℝ) :
    form K x x * form K y y ≤ form K x y ^ 2 := by
  have h := horth (form K y z • x + (-form K x z) • y) (by rw [form_linear]; ring)
  rw [form_quad hs] at h
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hyz)).mp
  have hmul := mul_nonpos_of_nonpos_of_nonneg h hy.le
  linarith [sq_nonneg (form K x z * form K y y - form K x y * form K y z)]

/-! ## A permanent with two variable rows -/

noncomputable def basis (i : Fin n) (j : Fin n) : ℝ := if j = i then 1 else 0

noncomputable def two (A : Matrix (Fin n) (Fin n) ℝ) (r k : Fin n) (x y : Fin n → ℝ) :=
  ((A.updateRow k y).updateRow r x).permanent

noncomputable def kernel (A : Matrix (Fin n) (Fin n) ℝ) (r k : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => two A r k (basis i) (basis j)

variable {A : Matrix (Fin n) (Fin n) ℝ} {r k w : Fin n}

lemma two_symm (A : Matrix (Fin n) (Fin n) ℝ) (hrk : r ≠ k) (x y : Fin n → ℝ) :
    two A r k x y = two A r k y x := by
  unfold two
  rw [← Matrix.permanent_permute_cols (Equiv.swap r k) ((A.updateRow k y).updateRow r x)]
  congr 1
  ext i j
  rcases eq_or_ne i r with rfl | hr
  · simp [updateRow_apply, hrk.symm]
  rcases eq_or_ne i k with rfl | hk
  · simp [updateRow_apply, hrk.symm]
  simp [updateRow_apply, hr, hk, Equiv.swap_apply_of_ne_of_ne hr hk]

lemma two_basis (A : Matrix (Fin n) (Fin n) ℝ) (r k i : Fin n) (y : Fin n → ℝ) :
    two A r k (basis i) y = cofactor (A.updateRow k y) r i := by
  simp [two, rowReplace_permanent, basis]

lemma two_expand (A : Matrix (Fin n) (Fin n) ℝ) (r k : Fin n) (x y : Fin n → ℝ) :
    two A r k x y = ∑ i, x i * two A r k (basis i) y := by
  simp_rw [two_basis]
  exact rowReplace_permanent _ _ _

lemma kernel_symm (A : Matrix (Fin n) (Fin n) ℝ) (hrk : r ≠ k) :
    ∀ i j, kernel A r k i j = kernel A r k j i :=
  fun _ _ => two_symm A hrk _ _

lemma act_kernel (A : Matrix (Fin n) (Fin n) ℝ) (hrk : r ≠ k) (y : Fin n → ℝ) (i : Fin n) :
    act (kernel A r k) y i = two A r k (basis i) y := by
  rw [two_symm A hrk, two_expand]
  refine sum_congr rfl fun j _ => ?_
  rw [kernel_symm A hrk, mul_comm]
  rfl

lemma form_kernel (A : Matrix (Fin n) (Fin n) ℝ) (hrk : r ≠ k) (x y : Fin n → ℝ) :
    form (kernel A r k) x y = two A r k x y := by
  unfold form
  simp_rw [act_kernel A hrk]
  exact (two_expand A r k x y).symm

lemma kernel_nonneg (hA : ∀ i j, 0 < A i j) (r k i j : Fin n) : 0 ≤ kernel A r k i j := by
  apply GyiresConjecture20.permanent_nonneg_of_nonneg
    (A := (A.updateRow k (basis j)).updateRow r (basis i))
  intro a b
  simp only [updateRow_apply, basis]
  split_ifs <;> first | exact (hA _ _).le | norm_num

lemma perm_with_two_values {i j : Fin n} (hrk : r ≠ k) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin n), σ r = i ∧ σ k = j := by
  let τ := Equiv.swap r i
  have hτ : τ r = i := Equiv.swap_apply_left _ _
  have hi : i ≠ τ k := fun h => hrk (τ.injective (hτ.trans h))
  exact ⟨τ.trans (Equiv.swap (τ k) j),
    by rw [Equiv.trans_apply, hτ, Equiv.swap_apply_of_ne_of_ne hi hij],
    by rw [Equiv.trans_apply, Equiv.swap_apply_left]⟩

lemma kernel_pos (hA : ∀ i j, 0 < A i j) (hrk : r ≠ k) (i j : Fin n) (hij : i ≠ j) :
    0 < kernel A r k i j := by
  obtain ⟨σ, hσr, hσk⟩ := perm_with_two_values hrk hij
  let Y := (A.updateRow k (basis j)).updateRow r (basis i)
  change 0 < Y.permanent
  rw [GyiresConjecture20.permanent_eq_sum_row]
  refine sum_pos' (fun τ _ => prod_nonneg fun a _ => ?_)
    ⟨σ, mem_univ _, prod_pos fun a _ => ?_⟩
  · simp only [Y, updateRow_apply, basis]
    split_ifs <;> first | exact (hA _ _).le | norm_num
  · simp only [Y, updateRow_apply]
    split_ifs with h₁ h₂
    · simp [basis, h₁, hσr]
    · simp [basis, h₂, hσk]
    · exact hA _ _

/-- Swap the basis row and the third row, and expand in the basis row. -/
lemma act_kernel_eq_minor (A : Matrix (Fin n) (Fin n) ℝ) (hrk : r ≠ k)
    (hrw : r ≠ w) (hkw : k ≠ w) (x : Fin n → ℝ) (i : Fin n) :
    act (kernel A r k) x i =
      cofactor ((A.updateRow k x).updateRow r (A w)) w i := by
  rw [act_kernel A hrk]
  let B := (A.updateRow k x).updateRow r (A w)
  have hswap : ((A.updateRow k x).updateRow r (basis i)).submatrix (Equiv.swap r w) id =
      B.updateRow w (basis i) := by
    ext a b
    rcases eq_or_ne a r with rfl | h₁
    · simp [B, updateRow_apply, hrw, hrw.symm, hkw.symm]
    rcases eq_or_ne a w with rfl | h₂
    · simp [B, updateRow_apply]
    simp [B, updateRow_apply, h₁, h₂, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  unfold two
  rw [← Matrix.permanent_permute_cols (Equiv.swap r w), hswap, rowReplace_permanent]
  simp [basis, B]

lemma two_expand_third (A : Matrix (Fin n) (Fin n) ℝ) (hrw : r ≠ w) (hkw : k ≠ w)
    (x y : Fin n → ℝ) :
    two A r k x y = ∑ i, A w i * cofactor ((A.updateRow k y).updateRow r x) w i := by
  unfold two
  rw [permanent_eq_sum_row_cofactor _ w, updateRow_ne hrw.symm, updateRow_ne hkw.symm]

/-- Deleting the third row and column `i` commutes with the other two row updates. -/
lemma minor_two {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (r k : Fin m) (w i : Fin (m+1)) (x y : Fin (m+1) → ℝ) :
    cofactor ((A.updateRow (w.succAbove k) y).updateRow (w.succAbove r) x) w i =
      two (A.submatrix w.succAbove i.succAbove) r k
        (x ∘ i.succAbove) (y ∘ i.succAbove) := by
  rw [cofactor_eq_submatrix_permanent]
  unfold two
  congr 1
  ext a b
  simp only [submatrix_apply, updateRow_apply, Fin.succAbove_right_injective.eq_iff,
    Function.comp_apply]

lemma two_order_two (A : Matrix (Fin 2) (Fin 2) ℝ) {r k : Fin 2} (hrk : r ≠ k)
    (x y : Fin 2 → ℝ) :
    two A r k x y = x 0 * y 1 + x 1 * y 0 := by
  unfold two
  rw [permanent_fin2]
  fin_cases r <;> fin_cases k <;> simp [updateRow_apply] at *
  ring

/-- The first variable is allowed to be signed, which is needed in the induction. -/
theorem two_af_positive (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ a b, 0 < A a b) (r k : Fin n) (hrk : r ≠ k)
    (x y : Fin n → ℝ) (hy : ∀ i, 0 < y i) :
    two A r k x x * two A r k y y ≤ two A r k x y ^ 2 := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ m ih =>
    have hn : 2 ≤ m + 1 := by
      have hr := r.isLt
      have hk := k.isLt
      have hne : r.val ≠ k.val := fun h => hrk (Fin.ext h)
      omega
    rcases eq_or_lt_of_le hn with he | hlarge
    · obtain rfl : m = 1 := by omega
      rw [two_order_two A hrk, two_order_two A hrk, two_order_two A hrk]
      linarith [sq_nonneg (x 0 * y 1 - x 1 * y 0)]
    obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card
      (show ({r, k} : Finset (Fin (m+1))).card < (univ : Finset (Fin (m+1))).card by
        rw [card_pair hrk, card_univ, Fintype.card_fin]; exact hlarge)
    have hrw : r ≠ w := fun h => hw (by simp [h])
    have hkw : k ≠ w := fun h => hw (by simp [h])
    let K := kernel A r k
    let z := A w
    have hz : ∀ i, 0 < z i := hA w
    have hs : ∀ i j, K i j = K j i := kernel_symm A hrk
    have hnn : ∀ i j, 0 ≤ K i j := kernel_nonneg hA r k
    have hpos : ∀ i j, i ≠ j → 0 < K i j := kernel_pos hA hrk
    have hminor (v : Fin (m+1) → ℝ) (i : Fin (m+1)) :
        cofactor ((A.updateRow k v).updateRow r v) w i * act K z i ≤ act K v i ^ 2 := by
      unfold K z
      rw [act_kernel_eq_minor A hrk hrw hkw, act_kernel_eq_minor A hrk hrw hkw]
      obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hrw
      obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq hkw
      have hne : r' ≠ k' := fun he => hrk (by rw [← hr', ← hk', he])
      rw [← hr', ← hk', minor_two, minor_two, minor_two,
        two_symm _ hne (A w ∘ i.succAbove) (v ∘ i.succAbove)]
      exact ih _ (fun a b => hA (w.succAbove a) (i.succAbove b)) r' k' hne _ _
        (fun j => hA w (i.succAbove j))
    have hloc (v : Fin (m+1) → ℝ) :
        form K v v ≤ ∑ i, z i * (act K v i)^2 / act K z i := by
      rw [form_kernel A hrk, two_expand_third A hrw hkw]
      refine sum_le_sum fun i _ => ?_
      rw [le_div_iff₀ (act_pos hn hnn hpos hz i), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hminor v i) (hz i).le
    have horth := fun v => nonpos_on_orthogonal hn hs hnn hpos hz hloc (x := v)
    rw [← form_kernel A hrk, ← form_kernel A hrk, ← form_kernel A hrk]
    exact reverse_cauchy hs horth (form_pos hn hnn hpos hy hz) (form_pos hn hnn hpos hy hy) x

lemma two_continuous {M : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM : Continuous M)
    (r k : Fin n) {u v : ℝ → Fin n → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t => two (M t) r k (u t) (v t)) := by
  have h := (hM.matrix_updateRow k hv).matrix_updateRow r hu
  unfold two Matrix.permanent
  exact continuous_finsetSum _ fun σ _ =>
    continuous_finsetProd _ fun j _ => h.matrix_elem (σ j) j

/-- The same inequality allows zero entries in the reference row and the
fixed rows. The other variable row is still completely unrestricted. -/
theorem two_af_nonnegative (hA : ∀ i j, 0 ≤ A i j) (hrk : r ≠ k)
    (x y : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i) :
    two A r k x x * two A r k y y ≤ two A r k x y ^ 2 := by
  let M (t : ℝ) := Matrix.of fun i j => A i j + t
  let v (t : ℝ) (j : Fin n) := y j + t
  have hM : Continuous M := continuous_matrix fun _ _ => continuous_const.add continuous_id
  have hv : Continuous v := continuous_pi fun _ => continuous_const.add continuous_id
  have hu : Continuous (fun _ : ℝ => x) := continuous_const
  have hl := (two_continuous hM r k hu hu).mul (two_continuous hM r k hv hv)
  have hr := (two_continuous hM r k hu hv).pow 2
  have he : (fun t => two (M t) r k x x * two (M t) r k (v t) (v t))
      ≤ᶠ[𝓝[>] (0 : ℝ)] (fun t => two (M t) r k x (v t) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact two_af_positive n (M t) (fun i j => add_pos_of_nonneg_of_pos (hA i j) ht)
      r k hrk x (v t) (fun i => add_pos_of_nonneg_of_pos (hy i) ht)
  have h := le_of_tendsto_of_tendsto
    (tendsto_nhdsWithin_of_tendsto_nhds hl.continuousAt)
    (tendsto_nhdsWithin_of_tendsto_nhds hr.continuousAt) he
  have hM0 : M 0 = A := by ext i j; simp [M]
  have hv0 : v 0 = y := by ext j; simp [v]
  simpa only [Pi.mul_apply, Pi.pow_apply, hM0, hv0] using h

end RowAF

/-- Alexandrov–Fenchel for every entrywise nonnegative square matrix, in the
row-repetition form used by `AF_RowInequality`. -/
theorem af_rowInequality_of_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : AF_RowInequality A := by
  intro r k
  rcases eq_or_ne r k with rfl | hrk
  · rw [updateRow_eq_self, sq]
  have h := RowAF.two_af_nonnegative hA hrk (A r) (A k) (hA k)
  unfold RowAF.two at h
  rw [A.updateRow_comm hrk.symm, updateRow_eq_self, updateRow_eq_self, updateRow_eq_self] at h
  exact h

end MincProblem14

/-!
# A single-sphere reduction for permanent minimization

The sphere and exterior are taken in the **full** doubly stochastic polytope, with
center `J_mat n` (all entries `1/n`). We use squared Frobenius distances throughout.
The inner comparison alone is restricted to Brualdi's face.
-/

namespace MincProblem14

open Matrix Finset Filter Topology
open GyiresConjecture20 (IsDoublyStochastic J_mat J_mat_apply)

variable {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}

/-! ## Compactness and positivity -/

lemma continuous_permanent_real (n : ℕ) :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A.permanent) := by
  unfold Matrix.permanent
  exact continuous_finsetSum _ fun σ _ =>
    continuous_finsetProd _ fun j _ => continuous_id.matrix_elem (σ j) j

lemma continuous_frobNormSq_sub (B : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun A => frobNormSq (A - B)) := by
  simp_rw [frobNormSq_eq_sum_sq]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (((continuous_id.sub continuous_const).matrix_elem i j).pow 2)

lemma isCompact_doublyStochastic (n : ℕ) :
    IsCompact {A : Matrix (Fin n) (Fin n) ℝ | IsDoublyStochastic A} := by
  have box : IsCompact ((Set.Icc (0 : ℝ) 1).matrix : Set (Matrix (Fin n) (Fin n) ℝ)) :=
    isCompact_Icc.matrix
  refine box.of_isClosed_subset ?_ (fun A hA i j => ⟨hA.nonneg i j, hA.le_one i j⟩)
  simp only [IsDoublyStochastic, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
    (IsClosed.inter (isClosed_iInter fun i => ?_) (isClosed_iInter fun j => ?_))
  · exact isClosed_le continuous_const (continuous_id.matrix_elem i j)
  · exact isClosed_eq (continuous_finsetSum _ fun j _ => continuous_id.matrix_elem i j)
      continuous_const
  · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_id.matrix_elem i j)
      continuous_const

/-- Hall's criterion follows by counting the mass sent by any set of rows. -/
theorem permanent_pos_of_doublyStochastic (hX : IsDoublyStochastic X) : 0 < X.permanent := by
  let S (i : Fin n) := univ.filter (fun j => X i j ≠ 0)
  have hall (I : Finset (Fin n)) : I.card ≤ (I.biUnion S).card := by
    have row (i : Fin n) : ∑ j ∈ S i, X i j = 1 := by
      rw [← hX.row_sum i]
      exact sum_subset (filter_subset _ _) fun j hj h => by simpa [S] using h
    have mass : (I.card : ℝ) ≤ ((I.biUnion S).card : ℝ) := by
      calc
        (I.card : ℝ) = ∑ i ∈ I, ∑ j ∈ S i, X i j := by simp [row]
        _ ≤ ∑ i ∈ I, ∑ j ∈ I.biUnion S, X i j :=
          sum_le_sum fun i hi => sum_le_sum_of_subset_of_nonneg
            (subset_biUnion_of_mem S hi) fun j _ _ => hX.nonneg i j
        _ ≤ ∑ i, ∑ j ∈ I.biUnion S, X i j :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
            sum_nonneg fun j _ => hX.nonneg i j
        _ = ((I.biUnion S).card : ℝ) := by
          rw [sum_comm (f := fun i j => X i j)]
          simp [hX.col_sum]
    exact_mod_cast mass
  obtain ⟨f, hf, hpos⟩ := (all_card_le_biUnion_card_iff_exists_injective S).mp hall
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  rw [GyiresConjecture20.permanent_eq_sum_row]
  refine sum_pos' (fun τ _ => prod_nonneg fun i _ => hX.nonneg i (τ i))
    ⟨σ, mem_univ _, prod_pos fun i _ => ?_⟩
  exact lt_of_le_of_ne (hX.nonneg i (f i)) (Ne.symm (mem_filter.mp (hpos i)).2)

/-! ## Partial row averaging -/

/-- Interpolate between a matrix and the transposition of two of its rows. -/
noncomputable def mixRows (A : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) (t : ℝ) :=
  (1 - t) • A + t • A.submatrix (Equiv.swap i k) id

@[simp] lemma mixRows_zero (A : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) :
    mixRows A i k 0 = A := by simp [mixRows]

lemma mixRows_continuous (A : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) :
    Continuous (mixRows A i k) := by unfold mixRows; fun_prop

lemma mixRows_doublyStochastic (hX : IsDoublyStochastic X) (i k : Fin n)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : IsDoublyStochastic (mixRows X i k t) :=
  hX.convex (hX.submatrix_perm (Equiv.swap i k) (Equiv.refl _)) ht.1 ht.2

private lemma permanent_row_affine (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (v w : Fin n → ℝ) (s t : ℝ) :
    (A.updateRow i (s • v + t • w)).permanent =
      s * (A.updateRow i v).permanent + t * (A.updateRow i w).permanent := by
  simp_rw [rowReplace_permanent, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    sum_add_distrib, ← mul_sum]

theorem permanent_mixRows (A : Matrix (Fin n) (Fin n) ℝ) {i k : Fin n} (hik : i ≠ k) (t : ℝ) :
    (mixRows A i k t).permanent = A.permanent + t * (1 - t) *
      ((A.updateRow k (A i)).permanent + (A.updateRow i (A k)).permanent - 2 * A.permanent) := by
  let v := (1 - t) • A i + t • A k
  have rows : mixRows A i k t = (A.updateRow i v).updateRow k ((1 - t) • A k + t • A i) := by
    ext r c
    rcases eq_or_ne r i with rfl | hi
    · simp [mixRows, v, updateRow_apply, hik]
    rcases eq_or_ne r k with rfl | hk
    · simp [mixRows, updateRow_apply]
    simp [mixRows, updateRow_apply, hi, hk, Equiv.swap_apply_of_ne_of_ne hi hk]
    ring
  have swap : ((A.updateRow k (A i)).updateRow i (A k)).permanent = A.permanent := by
    rw [← Matrix.permanent_permute_cols (Equiv.swap i k) A]
    congr 1
    ext r c
    rcases eq_or_ne r i with rfl | hi
    · simp [updateRow_apply]
    rcases eq_or_ne r k with rfl | hk
    · simp [updateRow_apply, hik.symm]
    simp [updateRow_apply, hi, hk, Equiv.swap_apply_of_ne_of_ne hi hk]
  rw [rows, permanent_row_affine, A.updateRow_comm hik, A.updateRow_comm hik,
    Matrix.updateRow_eq_self]
  unfold v
  rw [permanent_row_affine, permanent_row_affine, Matrix.updateRow_eq_self, swap,
    A.updateRow_comm hik.symm, Matrix.updateRow_eq_self]
  ring

theorem frobNormSq_mixRows (A : Matrix (Fin n) (Fin n) ℝ)
    {i k : Fin n} (hik : i ≠ k) (t : ℝ) :
    frobNormSq (mixRows A i k t - J_mat n) =
      frobNormSq (A - J_mat n) - 2 * t * (1 - t) * ∑ c, (A i c - A k c)^2 := by
  rw [frobNormSq_eq_sum_sq, frobNormSq_eq_sum_sq, sum_comm, sum_comm
    (f := fun r c => (A - J_mat n) r c ^ 2), mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  let F (B : Matrix (Fin n) (Fin n) ℝ) (r : Fin n) := (B r c - (1 : ℝ) / n)^2
  change ∑ r, F (mixRows A i k t) r = (∑ r, F A r) - _
  have hkm : k ∈ univ.erase i := mem_erase.mpr ⟨hik.symm, mem_univ _⟩
  have tail : ∑ r ∈ (univ.erase i).erase k, F (mixRows A i k t) r =
      ∑ r ∈ (univ.erase i).erase k, F A r := by
    refine sum_congr rfl fun r hr => ?_
    obtain ⟨hrk, hri⟩ := mem_erase.mp hr
    simp [F, mixRows, Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hri).1 hrk]
    ring
  rw [← add_sum_erase _ (F (mixRows A i k t)) (mem_univ i),
    ← add_sum_erase _ (F (mixRows A i k t)) hkm, tail,
    ← add_sum_erase _ (F A) (mem_univ i), ← add_sum_erase _ (F A) hkm]
  simp only [F, mixRows, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, submatrix_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right, id_eq]
  ring

lemma mixRows_strictly_closer (A : Matrix (Fin n) (Fin n) ℝ) {i k : Fin n}
    (hne : A i ≠ A k) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    frobNormSq (mixRows A i k t - J_mat n) < frobNormSq (A - J_mat n) := by
  have hik : i ≠ k := fun h => hne (congrArg A h)
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hne
  have hsum : 0 < ∑ j, (A i j - A k j)^2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨c, mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hc)⟩
  rw [frobNormSq_mixRows A hik]
  exact sub_lt_self _ (mul_pos (mul_pos (mul_pos (by norm_num) ht.1) (sub_pos.mpr ht.2)) hsum)

/-! ## The permanent at a local minimum in the full polytope -/

/-- The form of local minimality used below has no prescribed zero entries. -/
def IsBirkhoffLocalMin (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsDoublyStochastic A ∧ IsLocalMinOn Matrix.permanent {B | IsDoublyStochastic B} A

lemma IsBirkhoffLocalMin.on_curve (h : IsBirkhoffLocalMin X)
    (f : ℝ → Matrix (Fin n) (Fin n) ℝ) (hf : Continuous f) (hf0 : f 0 = X) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (-ε) ε,
      IsDoublyStochastic (f t) → X.permanent ≤ (f t).permanent := by
  have hev : ∀ᶠ Y in 𝓝 X, IsDoublyStochastic Y → X.permanent ≤ Y.permanent :=
    eventually_nhdsWithin_iff.mp h.2
  have ht : Tendsto f (𝓝 0) (𝓝 X) := by rw [← hf0]; exact hf.continuousAt
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp (ht.eventually hev)
  exact ⟨ε, hε, fun t hte => he (by simpa [Real.dist_eq] using abs_lt.mpr hte)⟩

private lemma ds_perturb (hX : IsDoublyStochastic X) {V : Matrix (Fin n) (Fin n) ℝ}
    (hr : ∀ i, ∑ j, V i j = 0) (hc : ∀ j, ∑ i, V i j = 0)
    {t : ℝ} (hpos : ∀ i j, 0 ≤ X i j + t * V i j) : IsDoublyStochastic (X + t • V) := by
  refine ⟨hpos, fun i => ?_, fun j => ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hX.row_sum, hr, mul_zero, add_zero]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hX.col_sum, hc, mul_zero, add_zero]

/-- The cofactor deviation weighted by the matrix entries. It has zero margins and
vanishes outside the support, so both signs of a small step are feasible. -/
noncomputable def cofactorDeviation (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => A i j * (cofactor A i j - A.permanent)

lemma cofactorDeviation_row_sum (hX : IsDoublyStochastic X) (i : Fin n) :
    ∑ j, cofactorDeviation X i j = 0 := by
  simp only [cofactorDeviation, of_apply, mul_sub, sum_sub_distrib, ← sum_mul, hX.row_sum, one_mul]
  exact sub_eq_zero.mpr (permanent_eq_sum_row_cofactor X i).symm

lemma cofactorDeviation_col_sum (hX : IsDoublyStochastic X) (j : Fin n) :
    ∑ i, cofactorDeviation X i j = 0 := by
  simp only [cofactorDeviation, of_apply, mul_sub, sum_sub_distrib, ← sum_mul, hX.col_sum, one_mul]
  exact sub_eq_zero.mpr (permanent_eq_sum_col_cofactor X j).symm

theorem cofactorDeviation_feasible (hX : IsDoublyStochastic X) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (-ε) ε, IsDoublyStochastic (X + t • cofactorDeviation X) := by
  have hs : ∀ i j, cofactorDeviation X i j ≠ 0 → 0 < X i j := by
    intro i j h
    exact lt_of_le_of_ne (hX.nonneg i j) fun hz => h (by simp [cofactorDeviation, ← hz])
  obtain ⟨ε, hε, hstep⟩ := exists_pos_perturbation X (cofactorDeviation X) hX.nonneg hs
  exact ⟨ε, hε, fun t ht => ds_perturb hX (cofactorDeviation_row_sum hX)
    (cofactorDeviation_col_sum hX) (hstep t ht)⟩

theorem hasDerivAt_permanent_cofactorDeviation (hX : IsDoublyStochastic X) :
    HasDerivAt (fun t : ℝ => (X + t • cofactorDeviation X).permanent)
      (∑ i, ∑ j, X i j * (cofactor X i j - X.permanent)^2) 0 := by
  apply (hasDerivAt_permanent_line X (cofactorDeviation X)).congr_deriv
  refine sum_congr rfl fun i _ => ?_
  calc
    ∑ j, cofactor X i j * cofactorDeviation X i j =
      ∑ j, (X i j * (cofactor X i j - X.permanent)^2 +
        X.permanent * cofactorDeviation X i j) := by
          refine sum_congr rfl fun j _ => ?_
          simp only [cofactorDeviation, of_apply]
          ring
    _ = _ := by rw [sum_add_distrib, ← mul_sum, cofactorDeviation_row_sum hX, mul_zero, add_zero]

theorem IsBirkhoffLocalMin.cofactor_on_support (h : IsBirkhoffLocalMin X)
    (i j : Fin n) (hij : 0 < X i j) : cofactor X i j = X.permanent := by
  obtain ⟨ε, hε, hfeas⟩ := cofactorDeviation_feasible h.1
  obtain ⟨δ, hδ, hmin⟩ := h.on_curve (fun t => X + t • cofactorDeviation X)
    (by fun_prop) (by simp)
  have hv : ∑ r, ∑ c, X r c * (cofactor X r c - X.permanent)^2 = 0 := by
    apply deriv_eq_zero_of_min_Ioo (lt_min hε hδ) _ (hasDerivAt_permanent_cofactorDeviation h.1)
    intro t ht
    have habs := lt_min_iff.mp (abs_lt.mpr ht)
    simpa using hmin t (abs_lt.mp habs.2) (hfeas t (abs_lt.mp habs.1))
  have hnn (r c : Fin n) : 0 ≤ X r c * (cofactor X r c - X.permanent)^2 :=
    mul_nonneg (h.1.nonneg r c) (sq_nonneg _)
  have hi := (sum_eq_zero_iff_of_nonneg (fun r _ => sum_nonneg fun c _ => hnn r c)).mp hv i
    (mem_univ _)
  have hij0 := (sum_eq_zero_iff_of_nonneg (fun c _ => hnn i c)).mp hi j (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hij0).resolve_left hij.ne'))

/-- If too many rows are supported in too few columns, every permutation term vanishes. -/
private lemma permanent_zero_of_card {A : Matrix (Fin n) (Fin n) ℝ}
    {I J : Finset (Fin n)} (h : J.card < I.card)
    (hz : ∀ i ∈ I, ∀ j ∉ J, A i j = 0) : A.permanent = 0 := by
  rw [GyiresConjecture20.permanent_eq_sum_row]
  refine sum_eq_zero fun σ _ => ?_
  by_contra hne
  refine h.not_ge (card_le_card_of_injOn σ (fun i hi => ?_) σ.injective.injOn)
  exact by_contra fun hj => hne (prod_eq_zero (mem_univ i) (hz i hi _ hj))

/-- A tight zero block in a doubly stochastic matrix forces the opposite zero block. -/
private lemma complementary_zero_block (hX : IsDoublyStochastic X)
    {I J : Finset (Fin n)} (hcard : I.card = J.card)
    (hz : ∀ i ∈ I, ∀ j ∉ J, X i j = 0) :
    ∀ i ∈ Iᶜ, ∀ j ∈ J, X i j = 0 := by
  have hr (i : Fin n) (hi : i ∈ I) : ∑ j ∈ J, X i j = 1 := by
    rw [← hX.row_sum i]
    exact sum_subset (subset_univ _) fun j _ hj => hz i hi j hj
  have total : ∑ i ∈ Iᶜ, ∑ j ∈ J, X i j = 0 := by
    have heq := sum_add_sum_compl I (fun i => ∑ j ∈ J, X i j)
    rw [sum_congr rfl hr, sum_comm (s := univ) (t := J) (f := fun i j => X i j)] at heq
    simpa [hX.col_sum, hcard] using heq
  intro i hi j hj
  have hi0 := (sum_eq_zero_iff_of_nonneg
    (fun r _ => sum_nonneg fun c _ => hX.nonneg r c)).mp total i hi
  exact (sum_eq_zero_iff_of_nonneg (fun c _ => hX.nonneg i c)).mp hi0 j hj

private lemma copy_row_over_block {I J : Finset (Fin n)} (hcard : I.card = J.card)
    (hz : ∀ i ∈ I, ∀ j ∉ J, X i j = 0) {i k : Fin n} (hi : i ∈ I) (hk : k ∉ I) :
    (X.updateRow k (X i)).permanent = 0 := by
  apply permanent_zero_of_card (I := insert k I) (J := J)
    (by rw [card_insert_of_notMem hk, hcard]; omega)
  intro r hr c hc
  rw [updateRow_apply]
  split_ifs with h
  · exact hz _ hi _ hc
  · exact hz _ ((mem_insert.mp hr).resolve_left h) _ hc

theorem IsBirkhoffLocalMin.not_partlyDecomposable (h : IsBirkhoffLocalMin X) :
    ¬ PartlyDecomposable X := by
  rintro ⟨I, J, hI, hIn, hJ, hz⟩
  obtain ⟨i, hi⟩ := card_pos.mp hI
  obtain ⟨k, hk⟩ := card_pos.mp (show 0 < Iᶜ.card by rw [card_compl, Fintype.card_fin]; omega)
  have hik : i ≠ k := fun he => mem_compl.mp hk (he ▸ hi)
  have hcard : I.card = Jᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  have hz' : ∀ r ∈ I, ∀ c ∉ Jᶜ, X r c = 0 :=
    fun r hr c hc => hz r hr c (by simpa using hc)
  have hz'' := complementary_zero_block h.1 hcard hz'
  have hcard' : Iᶜ.card = J.card := by rw [card_compl, Fintype.card_fin, hJ]
  have hp₁ := copy_row_over_block hcard hz' hi (mem_compl.mp hk)
  have hp₂ := copy_row_over_block (X := X) hcard'
    (fun r hr c hc => hz'' r hr c (mem_compl.mpr hc)) hk (show i ∉ Iᶜ by simp [hi])
  obtain ⟨ε, hε, hmin⟩ := h.on_curve _ (mixRows_continuous X i k) (mixRows_zero X i k)
  let t := min ε 1 / 2
  have ht : 0 < t := half_pos (lt_min hε one_pos)
  have hte : t < min ε 1 := half_lt_self (lt_min hε one_pos)
  have ht1 := (lt_min_iff.mp hte).2
  have he := hmin t ⟨by linarith, (lt_min_iff.mp hte).1⟩
    (mixRows_doublyStochastic h.1 i k ⟨ht.le, ht1.le⟩)
  rw [permanent_mixRows X hik, hp₁, hp₂] at he
  have hp := permanent_pos_of_doublyStochastic h.1
  have hprod := mul_pos (mul_pos ht (sub_pos.mpr ht1)) hp
  linarith

/-- An alternating walk in the support closes any chosen edge. The resulting
one-sided perturbation gives the lower bound on every cofactor. -/
theorem IsBirkhoffLocalMin.le_cofactor (h : IsBirkhoffLocalMin X) (i j : Fin n) :
    X.permanent ≤ cofactor X i j := by
  have hn : 1 ≤ n := Nat.zero_lt_of_lt i.isLt
  have conn := bwalk_connected_of_not_partlyDecomposable hn h.1 h.not_partlyDecomposable
  obtain ⟨wi⟩ := conn (Sum.inl i)
  obtain ⟨wj⟩ := conn (Sum.inr j)
  let w : BWalk X (Sum.inl i) (Sum.inr j) := wi.reverse.append wj
  let V := Matrix.of (fun r c => if r = i ∧ c = j then (1 : ℝ) else 0) - w.mat
  have hr (r : Fin n) : ∑ c, V r c = 0 := by
    simp only [V, Matrix.sub_apply, Matrix.of_apply, sum_sub_distrib, w.row_sum_mat, BWalk.rowBal]
    by_cases he : r = i <;> simp [he]
  have hc (c : Fin n) : ∑ r, V r c = 0 := by
    simp only [V, Matrix.sub_apply, Matrix.of_apply, sum_sub_distrib, w.col_sum_mat, BWalk.colBal]
    by_cases he : c = j <;> simp [he]
  obtain ⟨ε, hε, hp⟩ := exists_pos_perturbation X w.mat h.1.nonneg w.mat_support
  obtain ⟨δ, hδ, hmin⟩ := h.on_curve (fun t => X + t • V) (by fun_prop) (by simp)
  have hd : 0 ≤ ∑ r, ∑ c, cofactor X r c * V r c := by
    apply deriv_nonneg_of_min_Icc (half_pos (lt_min hε hδ)) _ (hasDerivAt_permanent_line X V)
    intro t ht
    have ht0 := ht.1
    have ht' := lt_min_iff.mp (lt_of_le_of_lt ht.2 (half_lt_self (lt_min hε hδ)))
    have hpos (r c : Fin n) : 0 ≤ X r c + t * V r c := by
      have hp' := hp (-t) ⟨by linarith [ht'.1], by linarith⟩ r c
      simp only [V, Matrix.sub_apply, Matrix.of_apply]
      split_ifs <;> linarith
    simpa using hmin t ⟨by linarith, ht'.2⟩ (ds_perturb h.1 hr hc hpos)
  have he : (∑ r, ∑ c, cofactor X r c * V r c) = cofactor X i j - BWalk.cost (cofactor X) w := by
    simp only [V, Matrix.sub_apply, Matrix.of_apply, mul_sub, sum_sub_distrib, BWalk.cost]
    congr 1
    simp [ite_and]
  rw [he, BWalk.cost_const_of_support (cofactor X) X.permanent h.cofactor_on_support w] at hd
  simpa [BWalk.sideBal] using hd

lemma IsBirkhoffLocalMin.le_copy_row (h : IsBirkhoffLocalMin X) (i k : Fin n) :
    X.permanent ≤ (X.updateRow k (X i)).permanent := by
  rw [rowReplace_permanent]
  calc
    X.permanent = (∑ j, X i j) * X.permanent := by rw [h.1.row_sum, one_mul]
    _ = ∑ j, X i j * X.permanent := sum_mul _ _ _
    _ ≤ _ := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h.le_cofactor k j) (h.1.nonneg i j)

theorem IsBirkhoffLocalMin.copy_row_eq (h : IsBirkhoffLocalMin X)
    (i k : Fin n) : (X.updateRow k (X i)).permanent = X.permanent := by
  have hp := permanent_pos_of_doublyStochastic h.1
  refine le_antisymm ?_ (h.le_copy_row i k)
  apply le_of_mul_le_mul_right _ hp
  rw [← sq]
  exact le_trans (mul_le_mul_of_nonneg_left (h.le_copy_row k i)
    (hp.le.trans (h.le_copy_row i k))) (af_rowInequality_of_nonneg h.1.nonneg i k)

theorem IsBirkhoffLocalMin.permanent_mixRows_eq (h : IsBirkhoffLocalMin X)
    (i k : Fin n) (t : ℝ) :
    (mixRows X i k t).permanent = X.permanent := by
  rcases eq_or_ne i k with rfl | hik
  · have he : mixRows X i i t = X := by
      ext r c
      simp [mixRows]
      ring
    rw [he]
  rw [permanent_mixRows X hik, h.copy_row_eq i k, h.copy_row_eq k i]
  ring

lemma exists_unequal_rows (hX : IsDoublyStochastic X) (hne : X ≠ J_mat n) :
    ∃ i k, X i ≠ X k := by
  by_contra! he
  apply hne
  ext i j
  have hs : ∑ k : Fin n, X k j = ∑ _ : Fin n, X i j :=
    sum_congr rfl fun k _ => congrFun (he k i) j
  rw [hX.col_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  rw [J_mat_apply, eq_div_iff (by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne')]
  exact (mul_comm _ _).trans hs.symm

/-! ## The exterior and the nearest minimizer -/

/-- Use compactness twice, first minimizing the permanent, then the distance
on the closed subset of points with that minimum permanent. -/
theorem exists_nearest_exterior_minimizer {s : ℝ} (hX : IsDoublyStochastic X)
    (hx : s ≤ frobNormSq (X - J_mat n)) :
    ∃ Y : Matrix (Fin n) (Fin n) ℝ, IsDoublyStochastic Y ∧
      s ≤ frobNormSq (Y - J_mat n) ∧ Y.permanent ≤ X.permanent ∧
      (∀ Z, IsDoublyStochastic Z → s ≤ frobNormSq (Z - J_mat n) → Y.permanent ≤ Z.permanent) ∧
      (∀ Z, IsDoublyStochastic Z → s ≤ frobNormSq (Z - J_mat n) → Z.permanent = Y.permanent →
        frobNormSq (Y - J_mat n) ≤ frobNormSq (Z - J_mat n)) := by
  let E := {Z : Matrix (Fin n) (Fin n) ℝ | IsDoublyStochastic Z} ∩
    {Z | s ≤ frobNormSq (Z - J_mat n)}
  have hc : IsCompact E := (isCompact_doublyStochastic n).inter_right
    (isClosed_le continuous_const (continuous_frobNormSq_sub (J_mat n)))
  obtain ⟨W, hw, hmin⟩ := hc.exists_isMinOn ⟨X, hX, hx⟩
    (continuous_permanent_real n).continuousOn
  have hc' := hc.inter_right (isClosed_eq (continuous_permanent_real n)
    (continuous_const (y := W.permanent)))
  obtain ⟨Y, ⟨hy, he⟩, hnear⟩ := hc'.exists_isMinOn ⟨W, hw, rfl⟩
    (continuous_frobNormSq_sub (J_mat n)).continuousOn
  change Y.permanent = W.permanent at he
  refine ⟨Y, hy.1, hy.2, he.le.trans (isMinOn_iff.mp hmin X ⟨hX, hx⟩), ?_, ?_⟩
  · exact fun Z hZ hz => he.le.trans (isMinOn_iff.mp hmin Z ⟨hZ, hz⟩)
  · exact fun Z hZ hz eq => isMinOn_iff.mp hnear Z ⟨⟨hZ, hz⟩, eq.trans he⟩

/-- If a point strictly outside the sphere is an ordinary local minimum,
a small partial row average with the same permanent is still outside and closer. -/
theorem IsBirkhoffLocalMin.exists_closer (h : IsBirkhoffLocalMin X)
    {s : ℝ} (hs : 0 ≤ s) (hx : s < frobNormSq (X - J_mat n)) :
    ∃ Z, IsDoublyStochastic Z ∧ s < frobNormSq (Z - J_mat n) ∧ Z.permanent = X.permanent ∧
      frobNormSq (Z - J_mat n) < frobNormSq (X - J_mat n) := by
  have hne : X ≠ J_mat n := by
    intro he
    have hz := (frobNormSq_eq_zero_iff _).mpr (sub_eq_zero.mpr he)
    exact (hs.trans_lt hx).ne' hz
  obtain ⟨i, k, hik⟩ := exists_unequal_rows h.1 hne
  have hcont := (continuous_frobNormSq_sub (J_mat n)).comp (mixRows_continuous X i k)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), s < frobNormSq (mixRows X i k t - J_mat n) :=
    continuousAt_const.eventually_lt hcont.continuousAt (by simpa using hx)
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp hev
  let t := min δ 1 / 2
  have ht : 0 < t := half_pos (lt_min hδ one_pos)
  have ht' : t < min δ 1 := half_lt_self (lt_min hδ one_pos)
  obtain ⟨htδ, ht1⟩ := lt_min_iff.mp ht'
  have hdist : dist t 0 < δ := by simpa [Real.dist_eq, abs_of_pos ht] using htδ
  exact ⟨mixRows X i k t, mixRows_doublyStochastic h.1 i k ⟨ht.le, ht1.le⟩, he hdist,
    h.permanent_mixRows_eq i k t, mixRows_strictly_closer X hik ⟨ht, ht1⟩⟩

/-- A sphere lower bound propagates to the closed exterior. -/
theorem permanent_gt_of_single_sphere {s p : ℝ} (hs : 0 ≤ s)
    (hbarrier : ∀ A, IsDoublyStochastic A → frobNormSq (A - J_mat n) = s → p < A.permanent)
    (hX : IsDoublyStochastic X) (hx : s ≤ frobNormSq (X - J_mat n)) : p < X.permanent := by
  obtain ⟨Y, hY, hy, hyx, hmin, hnear⟩ := exists_nearest_exterior_minimizer hX hx
  rcases hy.eq_or_lt with he | hstrict
  · exact (hbarrier Y hY he.symm).trans_le hyx
  have hlocal : IsBirkhoffLocalMin Y := by
    refine ⟨hY, eventually_nhdsWithin_iff.mpr ?_⟩
    have hev : ∀ᶠ Z in 𝓝 Y, s < frobNormSq (Z - J_mat n) :=
      continuousAt_const.eventually_lt (continuous_frobNormSq_sub (J_mat n)).continuousAt hstrict
    exact hev.mono fun Z hz hZ => hmin Z hZ hz.le
  obtain ⟨Z, hZ, hz, he, hlt⟩ := hlocal.exists_closer hs hstrict
  exact (hlt.not_ge (hnear Z hZ hz.le he)).elim

/-- Strict comparisons on one full stochastic sphere and on the face inside it
suffice for global uniqueness of the prescribed stationary point. -/
theorem XStar_unique_of_single_sphere (hn : 4 ≤ n) {s : ℝ} (hs : 0 ≤ s)
    (hbarrier : ∀ A, IsDoublyStochastic A → frobNormSq (A - J_mat n) = s →
      (XStar n).permanent < A.permanent)
    (hinner : ∀ A, IsInBrualdiFace A → frobNormSq (A - J_mat n) < s → A ≠ XStar n →
      (XStar n).permanent < A.permanent) :
    ∀ A : Matrix (Fin n) (Fin n) ℝ, IsBrualdiMinimizer A ↔ A = XStar n := by
  have hstrict (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsInBrualdiFace A) (hne : A ≠ XStar n) :
      (XStar n).permanent < A.permanent := by
    rcases lt_or_ge (frobNormSq (A - J_mat n)) s with hi | ho
    · exact hinner A hA hi hne
    · exact permanent_gt_of_single_sphere hs hbarrier hA.1 ho
  intro A
  constructor
  · exact fun h => by_contra fun hne =>
      (hstrict A h.1 hne).not_ge (h.2 _ (XStar_isInBrualdiFace hn))
  · rintro rfl
    refine ⟨XStar_isInBrualdiFace hn, fun B hB => ?_⟩
    rcases eq_or_ne B (XStar n) with rfl | hne
    · exact le_rfl
    · exact (hstrict B hB hne).le

/-- Every closed sublevel meeting the exterior meets its inner sphere. -/
theorem permanent_sublevel_meets_sphere {s p : ℝ} (hs : 0 ≤ s)
    (hX : IsDoublyStochastic X) (hx : s ≤ frobNormSq (X - J_mat n)) (hp : X.permanent ≤ p) :
    ∃ Y, IsDoublyStochastic Y ∧ frobNormSq (Y - J_mat n) = s ∧ Y.permanent ≤ p := by
  by_contra! h
  exact hp.not_gt (permanent_gt_of_single_sphere hs h hX hx)

/-- The radius-zero sublevel statement gives the van der Waerden bound. -/
theorem vanDerWaerden_all (n : ℕ) : VdW_Statement n := by
  intro A hA
  have hsq : 0 ≤ frobNormSq (A - J_mat n) := by
    rw [frobNormSq_eq_sum_sq]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨Y, _, hy, hp⟩ := permanent_sublevel_meets_sphere le_rfl hA hsq le_rfl
  have he := sub_eq_zero.mp ((frobNormSq_eq_zero_iff _).mp hy)
  rw [he, GyiresConjecture20.J_mat_permanent] at hp
  exact hp

/-- The lower-dimensional hypotheses of the previous block argument now follow
from the radius-zero corollary. -/
theorem IsBrualdiMinimizer.not_partlyDecomposable (h : IsBrualdiMinimizer X) (hn : 4 ≤ n) :
    ¬ PartlyDecomposable X :=
  min_not_partlyDecomposable_of_vdw hn h (fun k _ _ => vanDerWaerden_all k)

theorem IsBrualdiMinimizer.london_kkt (h : IsBrualdiMinimizer X) (hn : 4 ≤ n) :
    (∀ i j : Fin n, 0 < X i j → cofactor X i j = X.permanent) ∧
    (∀ i j : Fin n, i.val = 0 ∨ j.val = 0 ∨ i ≠ j → X.permanent ≤ cofactor X i j) :=
  london_kkt_of_minimizer hn h (h.not_partlyDecomposable hn)

theorem IsBrualdiMinimizer.diagonal_cofactor_le (h : IsBrualdiMinimizer X) (hn : 4 ≤ n)
    (i : Fin n) (hi : i.val ≠ 0) (h0i : 0 < X ⟨0, by omega⟩ i) :
    cofactor X i i ≤ X.permanent :=
  af_diagonal_cofactor_le hn h.1 (h.london_kkt hn).2 (af_rowInequality_of_nonneg h.1.1.nonneg)
    (permanent_pos_of_doublyStochastic h.1.1) i hi h0i

/-! ## Quantitative version -/

/-- A quadratic estimate on the inside and a positive barrier on one sphere give
a uniform lower bound, with the quadratic gain truncated at `1 / (24 (n - 1))`.
Here `d_n n` is `n! / n^n`. -/
theorem XStar_gain_of_single_sphere {s : ℝ} (hs : 0 ≤ s)
    (hbarrier : ∀ A, IsDoublyStochastic A → frobNormSq (A - J_mat n) = s →
      (XStar n).permanent + GyiresConjecture20.d_n n / (1200 * ((n : ℝ) - 1)) < A.permanent)
    (hinner : ∀ A, IsInBrualdiFace A → frobNormSq (A - J_mat n) < s →
      (XStar n).permanent + GyiresConjecture20.d_n n / 50 * frobNormSq (A - XStar n) ≤ A.permanent)
    (hX : IsInBrualdiFace X) :
    (XStar n).permanent + GyiresConjecture20.d_n n / 50 *
      min (frobNormSq (X - XStar n)) (1 / (24 * ((n : ℝ) - 1))) ≤ X.permanent := by
  have hcoef : 0 ≤ GyiresConjecture20.d_n n / 50 :=
    div_nonneg (GyiresConjecture20.d_n_nonneg n) (by norm_num)
  rcases lt_or_ge (frobNormSq (X - J_mat n)) s with hi | ho
  · exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_left _ _) hcoef))
      (hinner X hX hi)
  · have he : GyiresConjecture20.d_n n / 50 * (1 / (24 * ((n : ℝ) - 1))) =
        GyiresConjecture20.d_n n / (1200 * ((n : ℝ) - 1)) := by
      rw [div_mul_div_comm, mul_one, ← mul_assoc, show (50 : ℝ) * 24 = 1200 by norm_num]
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_right _ _) hcoef)) ?_
    rw [he]
    exact (permanent_gt_of_single_sphere hs hbarrier hX.1 ho).le

/-- The quantitative hypotheses imply global uniqueness on Brualdi's face. -/
theorem XStar_unique_of_single_sphere_gain (hn : 4 ≤ n) {s : ℝ} (hs : 0 ≤ s)
    (hbarrier : ∀ A, IsDoublyStochastic A → frobNormSq (A - J_mat n) = s →
      (XStar n).permanent + GyiresConjecture20.d_n n / (1200 * ((n : ℝ) - 1)) < A.permanent)
    (hinner : ∀ A, IsInBrualdiFace A → frobNormSq (A - J_mat n) < s →
      (XStar n).permanent + GyiresConjecture20.d_n n / 50 * frobNormSq (A - XStar n) ≤ A.permanent) :
    ∀ A : Matrix (Fin n) (Fin n) ℝ, IsBrualdiMinimizer A ↔ A = XStar n := by
  have hd := GyiresConjecture20.d_n_pos n
  have hm : 0 < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  apply XStar_unique_of_single_sphere hn hs
  · exact fun A hA h => lt_trans (lt_add_of_pos_right _ (by positivity)) (hbarrier A hA h)
  · intro A hA h hne
    have hp : 0 < frobNormSq (A - XStar n) := by
      refine lt_of_le_of_ne ?_ (Ne.symm (fun he => hne (sub_eq_zero.mp
        ((frobNormSq_eq_zero_iff _).mp he))))
      rw [frobNormSq_eq_sum_sq]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) (hinner A hA h)

end MincProblem14
