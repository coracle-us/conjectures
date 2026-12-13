import Pencils.SharpModel

/-!
Sharpness at every pair (a, b) with both degrees at least two. Perturb the
last residual entry by a sufficiently large multiple of the barycentric
weight. This leaves the matrix Hankel while making the quadratic form in
the spanning criterion strictly positive.
-/

noncomputable section
namespace Pencils.Sharp

variable {r a b : ℕ} {x : Fin r → ℝ} {C : ℝ}

/-- A common scalar strictly above all required ratios. -/
def scale (x : Fin r → ℝ) (b : ℕ) (hr : 0 < r) : ℝ :=
  1 + Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    (fun l => |x l| ^ (2 * b) / |weight x l|)

theorem scale_large (x : Fin r → ℝ) (b : ℕ) (hr : 0 < r) (l : Fin r) :
    |x l| ^ (2 * b) / |weight x l| < scale x b hr := by
  unfold scale
  exact (Finset.le_sup' (fun i => |x i| ^ (2 * b) / |weight x i|)
    (Finset.mem_univ l)).trans_lt (lt_add_of_pos_left _ zero_lt_one)

/-- The perturbed last column has the same sign as the weight at each node. -/
private theorem large_pos (hx : Function.Injective x)
    (hC : ∀ l, |x l| ^ (2 * b) / |weight x l| < C) (l : Fin r) :
    0 < weight x l * (x l ^ (2 * b) + C * weight x l) := by
  have hw := abs_pos.mpr (weight_ne hx l)
  have h := mul_lt_mul_of_pos_left ((div_lt_iff₀ hw).mp (hC l)) hw
  rw [← abs_pow, ← abs_mul, mul_left_comm |weight x l|, abs_mul_abs_self] at h
  rw [mul_add]
  linarith [neg_abs_le (weight x l * x l ^ (2 * b))]

/-- Use even powers up to the last entry, where a multiple of the weight is added. -/
def pairY (b : ℕ) (x : Fin r → ℝ) (C : ℝ) (l : Fin r) (j : Fin (b + 1)) : ℝ :=
  if j.val = b then x l ^ (2 * b) + C * weight x l else x l ^ (2 * j.val)

theorem pair_span (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : Function.Injective x)
    (hr : 2 * (a + b) - 2 = r) (hC : ∀ l, |x l| ^ (2 * b) / |weight x l| < C) :
    shortSpace a x (pairY b x C) = ⊤ := by
  let z := fun l => x l ^ (2 * b) + C * weight x l
  apply span_blocks (d := a + 2 * b - 2) (k := a) hx (by omega) z
    (regular_of_pos hx (by omega) z (large_pos hx hC))
  · intro p hp
    let j := min (p / 2) (b - 1)
    have hj : j < b := by unfold j; omega
    have he : p - 2 * j + 2 * j = p := by unfold j; omega
    have hk : p - 2 * j < a := by unfold j; omega
    simpa [pairY, hj.ne, ← pow_add, he] using
      col_mem x (pairY b x C) (p - 2 * j) hk ⟨j, by omega⟩
  · intro p hp
    simpa [pairY, z, mul_comm] using col_mem x (pairY b x C) p hp (Fin.last b)

/-- For a residual sum at most 2b − 2, a last entry can only pair with
one at index at most b − 2. The extra moment therefore vanishes. -/
private theorem pair_mixed (hx : Function.Injective x) (hr : 2 * (a + b) - 2 = r)
    {p j : ℕ} (hp : p ≤ 2 * a) (hj : j + 2 ≤ b) :
    (∑ l, x l ^ p * ((x l ^ (2 * b) + C * weight x l) * x l ^ (2 * j))) =
      ∑ l, x l ^ (p + 2 * (b + j)) := by
  rw [← cancel_weight hx (p := p + 2 * j) (by omega) C
    (fun l => x l ^ (p + 2 * (b + j)))]
  apply Finset.sum_congr rfl
  intro l _
  rw [Nat.mul_add]
  simp only [pow_add]
  ring

private theorem pair_low (hx : Function.Injective x) (hr : 2 * (a + b) - 2 = r)
    {p : ℕ} (hp : p ≤ 2 * a) (i j : Fin (b + 1)) (hij : i.val + j.val + 2 ≤ 2 * b) :
    (∑ l, x l ^ p * (pairY b x C l i * pairY b x C l j)) =
      ∑ l, x l ^ (p + 2 * (i.val + j.val)) := by
  by_cases hi : i.val = b
  · have hj : j.val + 2 ≤ b := by omega
    simpa [pairY, hi, show j.val ≠ b by omega] using pair_mixed (C := C) hx hr hp hj
  by_cases hj : j.val = b
  · have h : i.val + 2 ≤ b := by omega
    simpa [pairY, hi, hj, mul_comm, add_comm] using pair_mixed (C := C) hx hr hp h
  simp only [pairY, if_neg hi, if_neg hj, ← pow_add, Nat.mul_add]

theorem pair_hankel (hx : Function.Injective x) (hr : 2 * (a + b) - 2 = r) (C : ℝ) :
    PairHankel (moment a x (pairY b x C)) := by
  intro s t u v h0 h1
  rw [moment_apply, moment_apply, h0]
  by_cases h : s.2.val + t.2.val + 2 ≤ 2 * b
  · have hp : u.1.val + v.1.val ≤ 2 * a := by omega
    rw [pair_low hx hr hp s.2 t.2 h, pair_low hx hr hp u.2 v.2 (by omega), h1]
  have he : (s.2 = u.2 ∧ t.2 = v.2) ∨ (s.2 = v.2 ∧ t.2 = u.2) := by
    simp only [Fin.ext_iff]
    omega
  rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rw [hs, ht]
  · rw [hs, ht]
    simp only [mul_comm]

theorem binary_hankel (u v : ℝ) (i j k l : Fin (b + 1))
    (he : i.val + j.val = k.val + l.val) :
    binary b u v i * binary b u v j = binary b u v k * binary b u v l := by
  unfold binary
  rw [mul_mul_mul_comm, mul_mul_mul_comm (u ^ (b - k.val))]
  simp only [← pow_add, he, show b - i.val + (b - j.val) = b - k.val + (b - l.val) by omega]

theorem pair_not_sum (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : Function.Injective x)
    (hr : 2 * (a + b) - 2 = r) (hC : ∀ l, |x l| ^ (2 * b) / |weight x l| < C) :
    ¬ PairSum (moment a x (pairY b x C)) := by
  rintro ⟨n, d, u, v, w, z, hd, hn, he⟩
  let l : Fin r := ⟨0, by omega⟩
  let i : Fin (b + 1) := ⟨1, by omega⟩
  let j : Fin (b + 1) := ⟨b - 1, by omega⟩
  have hpos : 0 < C := lt_of_le_of_lt (by positivity) (hC l)
  have hbad : pairY b x C l 0 * pairY b x C l (Fin.last b) ≠
      pairY b x C l i * pairY b x C l j := by
    simp [pairY, i, j, show 0 ≠ b by omega, show 1 ≠ b by omega,
      show b - 1 ≠ b by omega, ← pow_add, show 2 + 2 * (b - 1) = 2 * b by omega,
      hpos.ne', weight_ne hx]
  refine spectral_obstruction hx (pair_span ha hb hx hr hC) l 0 (Fin.last b) i j hbad
    d u v (fun t => binary b (w t) (z t)) hd hn ?_ he
  intro t
  apply binary_hankel
  simp only [i, j, Fin.val_zero, Fin.val_last]
  omega

/-- Every list of distinct nodes and every scalar above the specified bound
give a matrix at the pair threshold. -/
theorem pair_witness (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : Function.Injective x)
    (hr : 2 * (a + b) - 2 = r) (hC : ∀ l, |x l| ^ (2 * b) / |weight x l| < C) :
    let M := moment a x (pairY b x C)
    M.PosSemidef ∧ PairHankel M ∧ M.rank = 2 * (a + b) - 2 ∧ ¬ PairSum M := by
  refine ⟨moment_psd .., pair_hankel hx hr C, ?_, pair_not_sum ha hb hx hr hC⟩
  rw [moment_rank (pair_span ha hb hx hr hC), Fintype.card_fin, hr]

/-- A positive semidefinite multihankel matrix at the pair threshold with no
finite positive real evaluation decomposition. -/
theorem pair_sharp (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∃ M : PairMatrix a b, M.PosSemidef ∧ PairHankel M ∧
      M.rank = 2 * (a + b) - 2 ∧ ¬ PairSum M :=
  ⟨_, pair_witness ha hb (nodes_injective (2 * (a + b) - 2)) rfl
    (scale_large _ b (by omega))⟩

end Pencils.Sharp
