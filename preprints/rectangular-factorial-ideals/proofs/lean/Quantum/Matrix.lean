import Quantum.Root

/-!
# Two-sided diagonalization versus the two first ideals
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Quantum
open Finset
variable {m r p e n i j k a b : ℕ}
variable {R S : Type} [CommRing R] [CommRing S]
variable {x y : R} {c : ℕ → R} {z : ℕ → ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
open Matrix

def entries (G : Matrix ι ι R) := Ideal.span {d | ∃ i j, d = G i j}

def Diag (G : Matrix ι ι R) : Prop :=
  ∃ (U V : (Matrix ι ι R)ˣ) (d : ι → R),
    (Units.val (U)) * G * (Units.val (V)) = diagonal d

omit [Fintype ι] [DecidableEq ι] in
lemma mem_entries (G : Matrix ι ι R) (i j : ι) : G i j ∈ entries G :=
  Ideal.subset_span ⟨i,j,rfl⟩

omit [DecidableEq ι] in
lemma left_shrink (U G : Matrix ι ι R) : entries (U*G) ≤ entries G := by
  rw [entries, Ideal.span_le]
  rintro _ ⟨i,j,rfl⟩
  rw [SetLike.mem_coe, Matrix.mul_apply]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (mem_entries G k j)

omit [DecidableEq ι] in
lemma right_shrink (G V : Matrix ι ι R) : entries (G*V) ≤ entries G := by
  rw [entries, Ideal.span_le]
  rintro _ ⟨i,j,rfl⟩
  rw [SetLike.mem_coe, Matrix.mul_apply]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (mem_entries G i k)

lemma entries_units (U V : (Matrix ι ι R)ˣ) (G : Matrix ι ι R) :
    entries ((Units.val (U)) * G * (Units.val (V))) = entries G := by
  have h : ∀ (A B H : Matrix ι ι R), entries (A * H * B) ≤ entries H :=
    fun A B H => le_trans (right_shrink _ B) (left_shrink A H)
  refine le_antisymm (h _ _ _) ?_
  have ht := h (Units.val (U⁻¹)) (Units.val (V⁻¹)) ((Units.val (U)) * G * (Units.val (V)))
  rwa [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc, Units.mul_inv,
    mul_one] at ht

lemma product_after {G H : Matrix ι ι R} {u : R} (h : G*H = u • (1 : Matrix ι ι R))
    (U V : (Matrix ι ι R)ˣ) :
    (Units.val (U)) * G * (Units.val (V)) * ((Units.val (V⁻¹)) * H * (Units.val (U⁻¹))) = u • (1 : Matrix ι ι R) := by
  rw [← mul_assoc, ← mul_assoc, mul_assoc ((Units.val (U)) * G), Units.mul_inv, mul_one,
    mul_assoc ((Units.val (U)) : Matrix ι ι R) G H, h, Matrix.mul_smul, mul_one,
    Matrix.smul_mul, Units.mul_inv]

omit [Fintype ι] in
lemma diag_live {π : R →+* S} {a : S} {d : ι → R} (ha : a ≠ 0)
    (h : Ideal.map π (entries (diagonal d)) = Ideal.span {a}) :
    ∃ i, π (d i) ≠ 0 ∧ a ∣ π (d i) := by
  have hx : ∃ i, π (d i) ≠ 0 := by
    by_contra! hn
    have ht : Ideal.span {a} ≤ (⊥ : Ideal S) := by
      rw [← h,Ideal.map_le_iff_le_comap,entries,Ideal.span_le]
      rintro _ ⟨i,j,rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_bot, diagonal_apply]
      split
      · exact hn _
      · exact map_zero _
    exact ha (Ideal.mem_bot.mp ((Ideal.span_singleton_le_iff_mem _).mp ht))
  obtain ⟨i,hi⟩ := hx
  refine ⟨i,hi,?_⟩
  have hy := Ideal.mem_map_of_mem π (mem_entries (diagonal d) i i)
  rwa [diagonal_apply_eq, h, Ideal.mem_span_singleton] at hy

variable [IsDomain R] [IsDomain S] {π : R →+* S}

theorem matrix_obstruction (t : Point π x y c p) (hp : Nat.Prime p)
    (lo : p < r) (hi : r < 2*p) (hm : r ≤ m) {G H : Matrix ι ι R}
    (ha : entries G = profile x y c p n r m)
    (hb : entries H ≤ profile x y c p n m r)
    {u : R} (hu : Associated u (hookprod x y c p n r m))
    (hh : G * H = u • (1 : Matrix ι ι R)) :
    ¬Diag G := by
  rintro ⟨U,V,d,h⟩
  have he : Ideal.map π (entries (diagonal d)) =
      Ideal.span {π x ^ req r m p} := by
    rw [← h,entries_units,ha,profile_exact hi lo hp.two_le hm,eval_corners π t.root hm lo]
  obtain ⟨i,hn,hlo⟩ := diag_live (pow_ne_zero _ t.live) he
  have hv := congrArg (fun A : Matrix ι ι R => A i i) (product_after hh U V)
  simp only [h, diagonal_mul, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at hv
  have ht := mem_entries (((Units.val (V⁻¹)) : Matrix ι ι R)*H*(Units.val (U⁻¹))) i i
  rw [entries_units] at ht
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp
    (transpose_bound x y c p n r m (hb ht))
  refine t.no_factor hp lo hi hm hn hlo (n:=n) ?_
  refine dvd_trans ?_ hu.dvd
  rw [← hv, hw]
  exact ⟨w,by ring⟩

lemma diag_other {G H : Matrix ι ι R} {u : R} (hu : u ≠ 0)
    (hh : G*H = u • (1 : Matrix ι ι R)) (h : Diag H) : Diag G := by
  obtain ⟨U,V,d,hd⟩ := h
  let T : Matrix ι ι R := (Units.val (V⁻¹)) * G * (Units.val (U⁻¹))
  have ht : T * diagonal d = u • (1 : Matrix ι ι R) := by
    rw [← hd]
    simpa [T] using product_after hh V⁻¹ U⁻¹
  have hne : ∀ j, d j ≠ 0 := by
    intro j h0
    have hp := congrArg (fun A : Matrix ι ι R => A j j) ht
    simp [h0, Ne.symm hu] at hp
  refine ⟨V⁻¹,U⁻¹,fun i => T i i,?_⟩
  change T = _
  ext i j
  by_cases he : i=j
  · subst j; rw [diagonal_apply_eq]
  have hp := congrArg (fun A : Matrix ι ι R => A i j) ht
  simp [he, hne j] at hp
  simpa [he] using hp

omit [IsDomain R] in
lemma diag_units (U V : (Matrix ι ι R)ˣ) {H : Matrix ι ι R} (h : Diag H) :
    Diag (U.val * H * V.val) := by
  obtain ⟨P,T,d,hd⟩ := h
  refine ⟨P*U⁻¹, V⁻¹*T,d,?_⟩
  simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv_cancel_left]
  rwa [mul_assoc] at hd

lemma Point.hook_ne (t : Point π x y c p) (r m n : ℕ) :
    hookprod x y c p n r m ≠ 0 := by
  have hx : x ≠ 0 := fun h => t.live (by rw [h,map_zero])
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ t.prime.ne_zero))
    (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ?_)
  intro h
  have := (t.tail i).dvd
  rw [h,map_zero, zero_dvd_iff] at this
  exact pow_ne_zero (ram p) t.live this

/-- Matrix argument. The two ideal inputs are asymmetric. The second
one is just containment and the two bases are permitted to differ. -/
theorem both_obstructed (t : Point π x y c p) (hp : Nat.Prime p)
    (lo : p < r) (hi : r < 2*p) (hm : r ≤ m) {G H : Matrix ι ι R}
    (ha : entries G = profile x y c p n r m)
    (hb : entries H ≤ profile x y c p n m r)
    {u : R} (hu : Associated u (hookprod x y c p n r m))
    (U V : (Matrix ι ι R)ˣ)
    (hh : G * (U.val * H * V.val) = u • (1 : Matrix ι ι R)) :
    ¬Diag G ∧ ¬Diag H := by
  have hn : u ≠ 0 := fun he => t.hook_ne r m n (by
    have hd := hu.dvd
    rwa [he, zero_dvd_iff] at hd)
  have hf := matrix_obstruction t hp lo hi hm ha
    (by rwa [entries_units]) hu hh
  exact ⟨hf,fun h => hf (diag_other hn hh (diag_units U V h))⟩

end Quantum
