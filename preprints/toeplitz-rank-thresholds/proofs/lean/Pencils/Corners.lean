import Pencils.RealNonSOS

noncomputable section
namespace Pencils.RealNonSOS
open MvPolynomial Finset


variable {J : Type} [Fintype J] [DecidableEq J]

/-- At the maximum of a linear weight on a finite support, choose a point
of maximal squared length to break ties. This avoids an order on variables. -/
def energy (d : J →₀ ℕ) : ℤ := ∑ j, (d j : ℤ)^2

omit [DecidableEq J] in
lemma midpoint {x y z : J →₀ ℕ} (he : x+y=z+z)
    (hx : energy x ≤ energy z) (hy : energy y ≤ energy z) : x=z ∧ y=z := by
  have hz : ∑ j, ((x j : ℤ) - (z j : ℤ))^2 = 0 := by
    have eq : energy x + energy y =
        2*energy z + 2*∑ j, ((x j : ℤ) - (z j : ℤ))^2 := by
      unfold energy
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h := DFunLike.congr_fun he j
      simp only [Finsupp.add_apply] at h
      have h' : (y j : ℤ) = (z j : ℤ)+(z j : ℤ)-(x j : ℤ) := by omega
      rw [h']
      ring
    have ho : 0 ≤ ∑ j, ((x j : ℤ) - (z j : ℤ))^2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    omega
  have hs := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ (Finset.univ : Finset J)) ↦ sq_nonneg ((x j : ℤ)-(z j : ℤ)))).mp hz
  have h : x=z := by
    ext j
    have ha := sq_eq_zero_iff.mp (hs j (mem_univ j))
    omega
  rw [h] at he
  exact ⟨h,add_left_cancel he⟩

omit [DecidableEq J] in
theorem corner (s : Finset (J →₀ ℕ)) (hs : s.Nonempty) (w : (J →₀ ℕ) → ℤ)
    (ha : ∀ x y, w (x+y)=w x+w y) :
    ∃ z ∈ s, (∀ x ∈ s, w x ≤ w z) ∧
      ∀ x ∈ s, ∀ y ∈ s, x+y=z+z → x=z ∧ y=z := by
  obtain ⟨b,hb,h⟩ := Finset.exists_max_image s w hs
  let t := s.filter fun x ↦ w x=w b
  obtain ⟨z,hz,hm⟩ := Finset.exists_max_image t energy
    ⟨b,Finset.mem_filter.mpr ⟨hb,rfl⟩⟩
  obtain ⟨hz',he⟩ := Finset.mem_filter.mp hz
  refine ⟨z,hz',fun x hx ↦ (h x hx).trans he.ge,?_⟩
  intro x hx y hy hxy
  have he' := congrArg w hxy
  rw [ha,ha,he] at he'
  have h1 := h x hx
  have h2 := h y hy
  exact midpoint hxy (hm _ (Finset.mem_filter.mpr ⟨hx,by omega⟩))
    (hm _ (Finset.mem_filter.mpr ⟨hy,by omega⟩))

omit [Fintype J] in
/-- Such a corner of the union of the factor supports must persist
after squaring and summing. -/
theorem survives {n : ℕ} (q : Fin n → MvPolynomial J ℝ) {z : J →₀ ℕ}
    (hz : z ∈ univ.biUnion fun t ↦ (q t).support)
    (hb : ∀ t x y, x ∈ (q t).support → y ∈ (q t).support → x+y=z+z → x=z ∧ y=z) :
    z+z ∈ (∑ t, (q t)^2).support := by
  have h (t : Fin n) : coeff (z+z) ((q t)^2) = coeff z (q t)^2 := by
    rw [sq,coeff_mul,Finset.sum_eq_single_of_mem (z,z)
      (Finset.mem_antidiagonal.mpr rfl)]
    · exact (sq _).symm
    · rintro ⟨x,y⟩ hxy hne
      change coeff x (q t) * coeff y (q t) = 0
      by_contra hn
      obtain ⟨h1,h2⟩ := hb t x y (mem_support_iff.mpr (left_ne_zero_of_mul hn))
        (mem_support_iff.mpr (right_ne_zero_of_mul hn)) (Finset.mem_antidiagonal.mp hxy)
      exact hne (Prod.ext h1 h2)
  obtain ⟨t,ht,hz'⟩ := Finset.mem_biUnion.mp hz
  rw [mem_support_iff,coeff_sum]
  simp_rw [h]
  exact (Finset.sum_pos' (fun i _ ↦ sq_nonneg (coeff z (q i))) ⟨t,ht,sq_pos_of_ne_zero (mem_support_iff.mp hz')⟩).ne'

theorem half_weight_le (w : (J →₀ ℕ) → ℤ) (ha : ∀ x y, w (x+y)=w x+w y)
    {n : ℕ} (q : Fin n → MvPolynomial J ℝ) (k : ℤ)
    (hp : ∀ y ∈ (∑ t, (q t)^2).support, w y ≤ 2*k) :
    ∀ t x, x ∈ (q t).support → w x ≤ k := by
  intro t x hx
  let s := univ.biUnion fun i ↦ (q i).support
  have mem (j : Fin n) (z : J →₀ ℕ) (hz : z ∈ (q j).support) : z ∈ s :=
    Finset.mem_biUnion.mpr ⟨j,mem_univ j,hz⟩
  obtain ⟨z,hz,hm,hb⟩ := corner s ⟨x,mem t x hx⟩ w ha
  have hn := hp _ (survives q hz (fun i a b hu hv ↦ hb a (mem i _ hu) b (mem i _ hv)))
  have ht := hm x (mem t x hx)
  rw [ha] at hn
  omega

theorem half_weight (w : (J →₀ ℕ) → ℤ) (ha : ∀ x y, w (x+y)=w x+w y)
    {n : ℕ} (q : Fin n → MvPolynomial J ℝ) (k : ℤ)
    (hp : ∀ y ∈ (∑ t, (q t)^2).support, w y = 2*k) :
    ∀ t x, x ∈ (q t).support → w x = k := by
  intro t x hx
  have upper := half_weight_le w ha q k (fun y hy ↦ (hp y hy).le) t x hx
  have lower := half_weight_le (fun y ↦ -w y) (by intro a b; rw [ha]; omega) q (-k)
    (by intro y hy; rw [hp y hy]; omega) t x hx
  omega

end Pencils.RealNonSOS

