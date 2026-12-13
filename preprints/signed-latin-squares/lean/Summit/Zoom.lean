import Summit.Scale
/-! A highest-displacement factor has depth at least the lower period. -/
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Space encode fixed zoom)
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] [st : Stage p]

lemma compare (p : ℕ) [Fact p.Prime] [Stage p] :
    jet p ≤ Ideal.span {(p:ℤ[X])} ⊔ Rotation.jet p ^ (H p) := by
  rw [jet,Ideal.span_le]
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl
  · exact (le_sup_left : Ideal.span {(p:ℤ[X])} ≤ _)
      (Ideal.subset_span (by simp : (p:ℤ[X]) ∈ {(p:ℤ[X])}))
  let u : ℤ[X] := (X^(H p))^p-X^(H p)
  let v : ℤ[X] := (X^p-X)^(H p)
  have he : (u-v).map (Int.castRingHom (ZMod p)) = 0 := by
    simp only [u,v,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,H,
      sub_pow_char_pow]
    rw [← pow_mul,← pow_mul,mul_comm,sub_self]
  have hd : u-v ∈ Ideal.span {(p:ℤ[X])} := by
    rw [Ideal.mem_span_singleton,← C_eq_natCast,C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [coeff_map] using congrArg (fun f : (ZMod p)[X] => f.coeff i) he
  exact Submodule.mem_sup.mpr ⟨u-v,hd,v,Ideal.pow_mem_pow (Rotation.fermat_mem p) _,
    sub_add_cancel ..⟩

lemma jet_depth {u : ℕ} (hu : H p ≤ u+1) (c : ℤ) {f : ℤ[X]} (hf : f ∈ jet p) :
    Depth p c u (H p) f := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (compare p hf)
  have hd := Ideal.mem_span_singleton.mp ha
  refine .add (.piece 1 1 (by simpa using hu) (by rwa [pow_one]) ?_)
    (.piece 0 (H p) (by simp) (by simp) (Rotation.zoom_mem c hb))
  simpa using map_dvd (zoom p c) hd

lemma jet_pow_depth {u : ℕ} (hu : H p ≤ u+1) (c : ℤ) {f : ℤ[X]} {d : ℕ} (hf : f ∈ jet p^d) :
    Depth p c u (H p*d) f := by
  induction d generalizing f with
  | zero => rw [mul_zero];exact depth_zero _
  | succ d ih =>
    rw [pow_succ] at hf
    rw [Nat.mul_succ]
    exact Submodule.mul_induction_on hf (fun _ ha _ hb => (ih ha).mul (jet_depth hu c hb))
      (fun _ _ => Depth.add)

end Summit
