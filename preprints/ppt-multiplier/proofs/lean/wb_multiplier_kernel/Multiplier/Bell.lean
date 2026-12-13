import Multiplier.Tensor

/-! A maximally entangled factor raises Schmidt number by exactly its dimension. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Multiplier
open Matrix Finset
open scoped Kronecker ComplexOrder

def bell (d : ℕ) : Op (Fin d) (Fin d) := pureOp 1

def P (d : ℕ) : Op (Fin d) (Fin d) := (d:ℝ)⁻¹ • bell d

variable {A B : Type} {d n r : ℕ} {X : Op A B}

theorem P_schmidt (d : ℕ) : P d = Schmidt.P d := by
  ext i j
  rw [P,Schmidt.P,Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul,
    Complex.ofReal_inv,Complex.ofReal_natCast]
  rfl

theorem bell_bound (d : ℕ) : Bound d (bell d) :=
  .ket _ (by rw [rank_one,Fintype.card_fin])

theorem P_bound (d : ℕ) : Bound d (P d) := .scale (by positivity) (bell_bound d)

theorem bell_trace (d : ℕ) : (bell d).trace = d := by
  simp [bell,Matrix.trace,Fintype.sum_prod_type,pure_apply,Matrix.one_apply]

theorem P_state (hd : 0 < d) : State (P d) := by
  refine ⟨(P_bound d).positive,?_⟩
  rw [P,trace_smul,bell_trace,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,
    inv_mul_cancel₀ (by exact_mod_cast hd.ne')]

theorem bell_slice (hd : 0 < d)
    (M : Fin n → Ket (A × Fin d) (B × Fin d))
    (he : ∑ i, pureOp (M i) = par X (bell d)) :
    ∃ V : Fin n → Ket A B, (∀ i, M i = V i ⊗ₖ (1 : Ket (Fin d) (Fin d))) ∧
      ∑ i, pureOp (V i) = X := by
  let z : Fin d := ⟨0,hd⟩
  let V (i : Fin n) : Ket A B := Matrix.of fun a b => M i (a,z) (b,z)
  refine ⟨V,?_,?_⟩
  · intro i
    ext ⟨a,j⟩ ⟨b,l⟩
    let T (t : Fin n) : Ket (Fin d) (Fin d) := Matrix.of fun x y => M t (a,x) (b,y)
    have ht : ∑ t, Schmidt.pureOp (T t) = X (a,b) (a,b) • Schmidt.pureOp 1 := by
      ext ⟨x,y⟩ ⟨u,v⟩
      have h := congrArg (fun Y => Y ((a,x),(b,y)) ((a,u),(b,v))) he
      rw [Matrix.sum_apply,par_apply] at h
      rw [Matrix.sum_apply]
      exact h
    have hi := Schmidt.scalar_summands hd T ht i
    change T i j l = T i z z * (1 : Ket (Fin d) (Fin d)) j l
    rw [hi,Matrix.smul_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,
      smul_eq_mul,mul_one]
  · ext ⟨a,b⟩ ⟨c,e⟩
    have h := congrArg (fun Y => Y ((a,z),(b,z)) ((c,z),(e,z))) he
    rw [Matrix.sum_apply,par_apply,bell,pure_apply,Matrix.one_apply_eq,
      star_one,one_mul,mul_one] at h
    rw [Matrix.sum_apply]
    exact h

variable [Fintype A] [Fintype B]

theorem bell_lower (hd : 0 < d) (h : Bound r (par X (bell d))) :
    Bound (r / d) X := by
  obtain ⟨n,M,hm,he⟩ := h.ensemble
  obtain ⟨V,hv,hx⟩ := bell_slice hd M he
  refine bound_iff_ensemble.mpr ⟨n,V,?_,hx⟩
  intro i
  have hi := hm i
  rw [hv,rank_kronecker,rank_one,Fintype.card_fin] at hi
  exact (Nat.le_div_iff_mul_le hd).mpr hi

theorem bell_exact (hd : 0 < d) (hx : Exact r X) :
    Exact (r*d) (par X (bell d)) :=
  ⟨hx.1.par (bell_bound d),fun _ h =>
    (Nat.le_div_iff_mul_le hd).mp (hx.2 _ (bell_lower hd h))⟩

omit [Fintype A] in
theorem Bound.cancel_scale {q : ℝ} (hq : 0 < q) (h : Bound r (q • X)) : Bound r X := by
  have hh := Bound.scale (inv_nonneg.mpr hq.le) h
  rwa [inv_smul_smul₀ hq.ne'] at hh

omit [Fintype A] in
theorem Exact.scale {q : ℝ} (hq : 0 < q) (h : Exact r X) : Exact r (q • X) :=
  ⟨.scale hq.le h.1,fun _ t => h.2 _ (t.cancel_scale hq)⟩

theorem P_exact (hd : 0 < d) (hx : Exact r X) : Exact (r*d) (par X (P d)) := by
  rw [P,par_scale_right]
  exact (bell_exact hd hx).scale (by positivity)

theorem P_multiplicative (hd : 0 < d) (hx : X.PosSemidef) :
    number (par X (P d)) = number X * d := (P_exact hd (exact_number hx)).eq

end Multiplier
