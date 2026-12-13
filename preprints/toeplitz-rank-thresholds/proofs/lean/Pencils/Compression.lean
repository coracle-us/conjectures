import Pencils.Borders

/-!
# Two monomials suffice

Test a list y(p,h) at q and xq for q = x^r or q = x^r + x^s.
If all these two-coordinate lists have rank at most one, the determinant
between exponents i and j+1 equals the one between i+1 and j with the
spectator labels reversed. The gap decreases by two, ending at a pair
of equal or adjacent exponents. This works in arbitrary characteristic.
-/
noncomputable section
namespace Pencils

variable {K H J : Type*} [Field K] [AddCommGroup H] [Module K H]
variable {a : ℕ} {F G : H →ₗ[K] K} {y : ℕ → J → H}

def picked (y : ℕ → J → H) (r s : ℕ) (t : K) (p : ℕ) (h : J) : H :=
  y (p+r) h + t • y (p+s) h

def Good (a : ℕ) (F G : H →ₗ[K] K) (y : ℕ → J → H) : Prop :=
  ∃ (r s : ℕ) (t : K), r + 2 ≤ a ∧ s + 2 ≤ a ∧ (t = 0 ∨ t = 1) ∧
    ∃ (p q : ℕ) (h k : J), p ≤ 1 ∧ q ≤ 1 ∧
      minor F G (picked y r s t p h) (picked y r s t q k) ≠ 0

theorem same_pair (hn : ¬ Good a F G y) (r : ℕ) (hr : r+2 ≤ a)
    (p q : ℕ) (hp : p ≤ 1) (hq : q ≤ 1) (h k : J) :
    minor F G (y (p+r) h) (y (q+r) k) = 0 := by
  by_contra hh
  exact hn ⟨r,r,0,hr,hr,Or.inl rfl,p,q,h,k,hp,hq,by simpa [picked]⟩

theorem adjacent (hn : ¬ Good a F G y) (r : ℕ) (hr : r+2 ≤ a) (h k : J) :
    minor F G (y r h) (y (r+1) k) = 0 := by
  simpa only [zero_add,add_comm 1 r] using same_pair hn r hr 0 1 (by decide) le_rfl h k

theorem middle (hn : ¬ Good a F G y) (r s : ℕ) (hr : r+2 ≤ a) (hs : s+2 ≤ a)
    (h k : J) :
    minor F G (y r h) (y (s+1) k) = minor F G (y (r+1) k) (y s h) := by
  have hm : minor F G (y r h + y s h) (y (r+1) k + y (s+1) k) = 0 := by
    by_contra hh
    exact hn ⟨r,s,1,hr,hs,Or.inr rfl,0,1,h,k,by decide,le_rfl,by
      simpa only [picked,zero_add,one_smul,add_comm 1 r,add_comm 1 s] using hh⟩
  have hx := adjacent hn r hr h k
  have hy := adjacent hn s hs h k
  have he :
      minor F G (y r h + y s h) (y (r+1) k + y (s+1) k) =
      minor F G (y r h) (y (r+1) k) + minor F G (y s h) (y (s+1) k) +
      (minor F G (y r h) (y (s+1) k) - minor F G (y (r+1) k) (y s h)) := by
    simp only [minor,map_add]
    ring
  rw [hm,hx,hy,zero_add,zero_add] at he
  exact sub_eq_zero.mp he.symm

theorem all_zero (ha : 2 ≤ a) (hn : ¬ Good a F G y) (p q : ℕ)
    (hpq : p ≤ q) (hq : q < a) (h k : J) : minor F G (y p h) (y q k) = 0 := by
  induction q using Nat.strong_induction_on generalizing p h k with
  | h q ih =>
    by_cases he : q = p
    · subst q
      by_cases hr : p + 2 ≤ a
      · simpa only [zero_add] using same_pair hn p hr 0 0 (by decide) (by decide) h k
      · have hp : 1 + (a - 2) = p := by omega
        simpa only [hp] using same_pair hn (a-2) (by omega) 1 1 le_rfl le_rfl h k
    by_cases he' : q = p+1
    · subst q
      exact adjacent hn p (by omega) h k
    obtain ⟨s,rfl⟩ : ∃ s, q = s+1 := ⟨q-1,by omega⟩
    rw [middle hn p s (by omega) (by omega)]
    exact ih s (by omega) (p+1) (by omega) (by omega) k h

theorem two_monomials (ha : 2 ≤ a) {p q : ℕ} (hp : p < a) (hq : q < a)
    {h k : J} (hd : minor F G (y p h) (y q k) ≠ 0) : Good a F G y := by
  by_contra hn
  apply hd
  rcases le_total p q with hpq | hqp
  · exact all_zero ha hn p q hpq hq h k
  · have he := all_zero ha hn q p hqp hp k h
    unfold minor at he ⊢
    exact sub_eq_zero.mpr (sub_eq_zero.mp he).symm

end Pencils
