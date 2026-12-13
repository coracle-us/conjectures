import Quantum.Profile

/-! # Specialization at a primitive 2p root: lower bound versus hook capacity -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Quantum
open Finset
variable {m r p e n i j k a b : ℕ}
variable {R S : Type} [CommRing R] [CommRing S]
variable {x y : R} {c : ℕ → R} {z : ℕ → ℕ}


def req (r m p : ℕ) := initial r m 2 + (r-p)*(m-p)

lemma eval_corners (π : R →+* S) (hy : π y = 0)
    (hm : r ≤ m) (lo : p < r) (x : R) :
    Ideal.map π (corners x y r m p) = Ideal.span {π x ^ req r m p} := by
  have he : π (corner x y r m p (r-p)) = π x ^ req r m p := by
    rw [corner, req, Nat.sub_self, pow_zero, mul_one, map_pow,
      show m-r+(r-p) = m-p by omega]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, corners, Ideal.span_le]
    rintro _ ⟨k,hk,rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    rcases hk.eq_or_lt with h|h
    · rw [h, he]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [corner, map_mul, map_pow, map_pow, hy, zero_pow (by omega : r-p-k ≠ 0), mul_zero]
    exact Ideal.zero_mem _
  · rw [Ideal.span_singleton_le_iff_mem, ← he]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨r-p, le_rfl,rfl⟩)

def remove (x : R) (c : ℕ → R) (p n r m : ℕ) :=
  x ^ initial m r 2 * higher c p n (initial m r)

lemma transpose_bound (x y : R) (c : ℕ → R) (p n r m : ℕ) :
    profile x y c p n m r ≤ Ideal.span {remove x c p n r m} := by
  rw [profile_le]
  intro z _
  rw [Ideal.mem_span_singleton, value, remove]
  apply mul_dvd_mul
  · exact dvd_mul_of_dvd_left (pow_dvd_pow x (init_dvd r m _ z)) _
  · exact prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (init_dvd ..)

def available (x : R) (c : ℕ → R) (p n r m : ℕ) :=
  x ^ initial r m 2 * higher c p n (fun e => hooks r m e - initial m r e)

def hookprod (x y : R) (c : ℕ → R) (p n r m : ℕ) :=
  x ^ hooks r m 2 * y ^ hooks r m (2*p) * higher c p n (hooks r m)

theorem factor_hook (hm : r ≤ m) (x y : R) (c : ℕ → R) (p n : ℕ) :
    hookprod x y c p n r m =
        remove x c p n r m * (y ^ hooks r m (2*p) * available x c p n r m) := by
  have hz : higher c p n (hooks r m) =
      higher c p n (initial m r) * higher c p n (fun e => hooks r m e - initial m r e) := by
    unfold higher
    rw [← Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [← pow_add, Nat.add_sub_of_le (sub_hooks m r _)]
  rw [hookprod, remove, available, ← total_two hm, pow_add, hz]
  ring

/-- Exact ring hypotheses at the root. No assumption on diagonalization. -/
structure Point (π : R →+* S) (x y : R) (c : ℕ → R) (p : ℕ) : Prop where
  root : π y = 0
  prime : Prime y
  live : π x ≠ 0
  nonunit : ¬IsUnit (π x)
  tail : ∀ i, Associated (π (c i)) ((π x) ^ ram p)

variable {π : R →+* S} [IsDomain R] [IsDomain S]

lemma Point.removal (t : Point π x y c p) (n m r : ℕ) :
    remove x c p n r m ≠ 0 := by
  have hx : x ≠ 0 := fun h => t.live (by rw [h,map_zero])
  refine mul_ne_zero (pow_ne_zero _ hx) (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ?_)
  intro h
  have := (t.tail i).dvd
  rw [h,map_zero, zero_dvd_iff] at this
  exact pow_ne_zero (ram p) t.live this

omit [IsDomain R] [IsDomain S] in
lemma Point.hook_dvd (t : Point π x y c p) (n m r : ℕ) :
    π (available x c p n r m) ∣ π x ^ (initial r m 2 + cap r m p n) := by
  rw [available, cap, map_mul, map_pow, pow_add, pow_mul]
  apply mul_dvd_mul (dvd_refl _)
  rw [higher, map_prod, ← Finset.prod_pow_eq_pow_sum]
  refine prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  rw [map_pow]
  exact pow_dvd_pow_of_dvd (t.tail i).dvd _

lemma lose_prime (hy : Prime y) {t w : R} (ht : ¬ y ∣ t) (k : ℕ) (h : t ∣ y^k*w) :
    t ∣ w := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    obtain ⟨u,hu⟩ := h
    rw [pow_succ',mul_assoc] at hu
    obtain ⟨v,hv⟩ := (hy.dvd_or_dvd (dvd_of_mul_right_eq _ hu)).resolve_left ht
    rw [hv,mul_left_comm t y] at hu
    exact ⟨v,mul_left_cancel₀ hy.ne_zero hu⟩

lemma Point.no_factor (t : Point π x y c p) (hp : Nat.Prime p)
    (lo : p < r) (hi : r < 2*p) (hm : r ≤ m) {d : R}
    (hlive : π d ≠ 0) (hlow : π x ^ req r m p ∣ π d)
    (hdvd : remove x c p n r m * d ∣ hookprod x y c p n r m) : False := by
  rw [factor_hook hm, mul_dvd_mul_iff_left (t.removal n m r)] at hdvd
  have hd : ¬ y ∣ d := by
    rintro ⟨u,rfl⟩
    exact hlive (by rw [map_mul,t.root, zero_mul])
  have hb := map_dvd π (lose_prime t.prime hd _ hdvd)
  have hg := (pow_dvd_pow_iff t.live t.nonunit).mp
    (dvd_trans hlow (dvd_trans hb (t.hook_dvd n m r)))
  have h := gap lo hi hp hm n
  unfold req at hg
  omega
end Quantum
