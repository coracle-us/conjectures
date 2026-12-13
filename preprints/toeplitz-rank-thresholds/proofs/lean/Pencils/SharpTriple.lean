import Pencils.SharpModel

/-!
Sharpness at every triple (a, 1, 1). The residual two-by-two array has
determinant equal to the barycentric weight at each individual node. Their
weighted moments cancel the determinant defect throughout the required box.
-/

noncomputable section
namespace Pencils.Sharp

variable {r a : ℕ} {x : Fin r → ℝ}

/-- The residual array at a node of the triple example. -/
def tripleY (a : ℕ) (x : Fin r → ℝ) (l : Fin r) (j : Fin 2 × Fin 2) : ℝ :=
  if j.1 = 0 then (if j.2 = 0 then 1 else x l ^ a)
  else (if j.2 = 0 then x l ^ (a + 1) else x l ^ (2 * a + 1) + weight x l)

private theorem triple_regular (hx : Function.Injective x) (hr : 2 * a + 2 = r) :
    Regular x (fun l => x l ^ (2 * a + 1) + weight x l) 1 := by
  apply regular_one
  simp only [mul_add, Finset.sum_add_distrib]
  rw [weight_one hx (by omega)]
  have hnn : 0 ≤ ∑ l, weight x l * weight x l :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact (add_pos_of_pos_of_nonneg zero_lt_one hnn).ne'

theorem triple_span (ha : 1 ≤ a) (hx : Function.Injective x) (hr : 2 * a + 2 = r) :
    shortSpace a x (tripleY a x) = ⊤ := by
  apply span_blocks (d := 2 * a + 1) hx (by omega) _ (triple_regular hx hr)
  · intro p hp
    by_cases h : p < a
    · simpa [tripleY] using col_mem x (tripleY a x) p h (0, 0)
    by_cases he : p = a
    · subst p
      simpa [tripleY] using col_mem x (tripleY a x) 0 ha (0, 1)
    have hh := col_mem x (tripleY a x) (p - (a + 1)) (a := a) (by omega) (1, 0)
    simpa [tripleY, ← pow_add, show p - (a + 1) + (a + 1) = p by omega] using hh
  · intro p hp
    have he : p = 0 := by omega
    subst p
    simpa [tripleY] using col_mem x (tripleY a x) 0 ha (1, 1)

private theorem central (hx : Function.Injective x) (hr : 2 * a + 2 = r)
    {p : ℕ} (hp : p ≤ 2 * a) (i j : Fin 2 × Fin 2) (h1 : i.1.val + j.1.val = 1)
    (h2 : i.2.val + j.2.val = 1) :
    (∑ l, x l ^ p * (tripleY a x l i * tripleY a x l j)) =
      ∑ l, x l ^ (p + (2 * a + 1)) := by
  have hdiag : (∑ l, x l ^ p * (x l ^ (2 * a + 1) + weight x l)) =
      ∑ l, x l ^ (p + (2 * a + 1)) := by
    rw [← cancel_weight hx (p := p) (by omega) 1 (fun l => x l ^ (p + (2 * a + 1)))]
    apply Finset.sum_congr rfl
    intro l _
    rw [pow_add]
    ring
  have hoff : (∑ l, x l ^ p * (x l ^ a * x l ^ (a + 1))) =
      ∑ l, x l ^ (p + (2 * a + 1)) := by
    simp only [← pow_add, show a + (a + 1) = 2 * a + 1 by omega]
  have hc : (i = (0,0) ∧ j = (1,1)) ∨ (i = (1,1) ∧ j = (0,0)) ∨
      (i = (0,1) ∧ j = (1,0)) ∨ (i = (1,0) ∧ j = (0,1)) := by
    simp only [Prod.ext_iff, Fin.ext_iff, Fin.val_zero, Fin.val_one]
    omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [tripleY] using hdiag
  · simpa [tripleY] using hdiag
  · simpa [tripleY] using hoff
  · simpa [tripleY, mul_comm] using hoff

/-- The only ambiguous residual sum, apart from interchanging the two
indices, is the center of the degree-two square. -/
theorem triple_hankel (hx : Function.Injective x) (hr : 2 * a + 2 = r) :
    TripleHankel (moment a x (tripleY a x)) := by
  intro s t u v h0 h1 h2
  rw [moment_apply, moment_apply, h0]
  have h : (s.2 = u.2 ∧ t.2 = v.2) ∨ (s.2 = v.2 ∧ t.2 = u.2) ∨
      (s.2.1.val + t.2.1.val = 1 ∧ s.2.2.val + t.2.2.val = 1) := by
    simp only [Prod.ext_iff, Fin.ext_iff]
    omega
  rcases h with ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rw [hs, ht]
  · rw [hs, ht]
    simp only [mul_comm]
  · have hp : u.1.val + v.1.val ≤ 2 * a := by omega
    rw [central hx hr hp s.2 t.2 hs ht,
      central hx hr hp u.2 v.2 (h1.symm.trans hs) (h2.symm.trans ht)]

theorem triple_not_sum (ha : 1 ≤ a) (hx : Function.Injective x) (hr : 2 * a + 2 = r) :
    ¬ TripleSum (moment a x (tripleY a x)) := by
  rintro ⟨n, d, u, v, w, z, hd, hn, he⟩
  let l : Fin r := ⟨0, by omega⟩
  have hbad : tripleY a x l (0,0) * tripleY a x l (1,1) ≠
      tripleY a x l (0,1) * tripleY a x l (1,0) := by
    simp [tripleY, ← pow_add, show a + (a + 1) = 2 * a + 1 by omega, weight_ne hx]
  refine spectral_obstruction hx (triple_span ha hx hr) l (0,0) (1,1) (0,1) (1,0)
    hbad d u v (fun t j => w t j.1 * z t j.2) hd hn ?_ he
  intro t
  ring

/-- Every list of distinct nodes of the stated length yields a witness. -/
theorem triple_witness (ha : 1 ≤ a) (hx : Function.Injective x) (hr : 2 * a + 2 = r) :
    let M := moment a x (tripleY a x)
    M.PosSemidef ∧ TripleHankel M ∧ M.rank = 2 * a + 2 ∧ ¬ TripleSum M := by
  refine ⟨moment_psd .., triple_hankel hx hr, ?_, triple_not_sum ha hx hr⟩
  rw [moment_rank (triple_span ha hx hr), Fintype.card_fin, hr]

/-- A positive real multihankel matrix at the triple threshold with no
finite positive real evaluation decomposition. -/
theorem triple_sharp (a : ℕ) (ha : 1 ≤ a) :
    ∃ M : TripleMatrix a, M.PosSemidef ∧ TripleHankel M ∧
      M.rank = 2 * a + 2 ∧ ¬ TripleSum M :=
  ⟨_, triple_witness ha (nodes_injective (2 * a + 2)) rfl⟩

end Pencils.Sharp
