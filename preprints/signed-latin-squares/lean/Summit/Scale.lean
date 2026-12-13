import Summit.Bound
/-! A two-level filtration keeping ordinary and scaled p-content simultaneously. -/
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Space encode fixed zoom)
open scoped Nat

/-- A p-factor extracted before scaling has value u+1. After scaling
every further p-factor has value one. The bound is additive under products. -/
inductive Depth (p : ℕ) (c : ℤ) (u z : ℕ) : ℤ[X] → Prop where
| piece {f : ℤ[X]} (a b : ℕ) (h : z ≤ u*a+b)
    (ha : (p:ℤ[X])^a ∣ f) (hb : (p:ℤ[X])^b ∣ zoom p c f) : Depth p c u z f
| add {f g : ℤ[X]} : Depth p c u z f → Depth p c u z g → Depth p c u z (f+g)

variable {p u v z d i : ℕ} {c : ℤ} {f g : ℤ[X]}

lemma Depth.weaken (hf : Depth p c u z f) (hu : u ≤ v) (hz : d ≤ z) :
    Depth p c v d f := by
  induction hf with
  | piece a b h ha hb =>
    exact .piece a b (hz.trans (h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right a hu) _))) ha hb
  | add _ _ hx hy => exact .add hx hy

lemma Depth.mul (hf : Depth p c u z f) (hg : Depth p c u d g) :
    Depth p c u (z+d) (f*g) := by
  induction hf with
  | add _ _ hx hy => rw [add_mul]; exact .add hx hy
  | piece a b h ha hb =>
    induction hg with
    | add _ _ hx hy => rw [mul_add]; exact .add hx hy
    | piece a' b' h' ha' hb' =>
      refine .piece (a+a') (b+b') ?_ ?_ ?_
      · rw [mul_add]
        omega
      · rw [pow_add]
        exact mul_dvd_mul ha ha'
      · rw [pow_add,map_mul]
        exact mul_dvd_mul hb hb'

lemma depth_zero (f : ℤ[X]) : Depth p c u 0 f :=
  .piece 0 0 (by simp) (by simp) (by simp)

lemma scaled_coefficient {V : ℕ} (h : (p:ℤ[X])^V ∣ f) (c : ℤ) (i : ℕ) :
    (p:ℤ)^(V+i) ∣ (zoom p c f).coeff i := by
  obtain ⟨r,rfl⟩ := h
  rw [map_mul,map_pow,map_natCast,← C_eq_natCast,← map_pow,coeff_C_mul,Rotation.zoom_coeff,pow_add,← mul_assoc]
  exact dvd_mul_right _ _

lemma scaled_only {V : ℕ} (h : (p:ℤ[X])^V ∣ f) (i : ℕ) : (p:ℤ)^V ∣ f.coeff i := by
  apply (C_dvd_iff_dvd_coeff _ _).mp _ i
  rwa [map_pow,map_natCast]

/-- A multiplicity carrying V-K powers suffices if depth exceeds H+K+u(K-1). -/
lemma Depth.extract {V K L δ m : ℕ} (hf : Depth p c u z f) (hm : p^(V-K) ∣ m)
    (hz : L+K+u*(K-1) ≤ z+δ) (hi : L ≤ i) :
    (p:ℤ)^(V+L-δ) ∣ m * (zoom p c f).coeff i := by
  have hm' : (p:ℤ)^(V-K) ∣ (m:ℤ) := by exact_mod_cast hm
  induction hf with
  | add _ _ hx hy => rw [map_add,coeff_add,mul_add]; exact dvd_add hx hy
  | piece a b h ha hb =>
    by_cases he : K ≤ a
    · apply dvd_trans (pow_dvd_pow (p:ℤ) (show V+L-δ ≤ V-K+(a+i) by omega))
      rw [pow_add]
      exact mul_dvd_mul hm' (scaled_coefficient ha c i)
    · have hut := Nat.mul_le_mul_left u (show a ≤ K-1 by omega)
      apply dvd_trans (pow_dvd_pow (p:ℤ) (show V+L-δ ≤ V-K+b by omega))
      rw [pow_add]
      exact mul_dvd_mul hm' (scaled_only hb i)

end Summit
