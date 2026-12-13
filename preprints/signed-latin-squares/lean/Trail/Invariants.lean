import Trail.High
import Trail.Fibre
/-! # Keeping only permutation terms commuting with the rotation -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {p : ℕ} [Fact p.Prime] {a : Table (Nodes p)} {g : Trans p}
variable {q : Perm (Nodes p)}

lemma spin_add (g h : Trans p) (q : Perm (Nodes p)) :
    spinPerm (g+h) q = spinPerm g (spinPerm h q) := by
  apply Equiv.ext
  intro v
  obtain ⟨x,rfl⟩ := (rot (g+h)).surjective v
  rw [spinPerm_at,rot_add,rot_add,spinPerm_at,spinPerm_at]
@[simp] lemma spin_id (q : Perm (Nodes p)) : spinPerm 0 q = q := by
  apply Equiv.ext
  intro v; simpa only [rot_zero] using spinPerm_at 0 q v

lemma spin_fix : spinPerm g q = q ↔ link g q := by
  constructor
  · intro h v
    conv_lhs => rw [← h]
    exact spinPerm_at _ _ _
  · intro h
    apply Equiv.ext
    intro v
    obtain ⟨u,rfl⟩ := (rot g).surjective v
    exact (spinPerm_at _ _ _).trans (h u).symm

lemma spin_stable {r : Trans p} (h : ¬link g q) : ¬link g (spinPerm r q) := by
  intro he
  apply h
  rw [← spin_fix]
  have e := spin_fix.mpr he
  rw [← spin_add,add_comm,spin_add] at e
  exact (rot r).permCongr.injective e

open Classical in
theorem keep_only (g : Trans p) (w : Perm (Nodes p) → ℤ)
    (hw : ∀ (t : ZMod p) q, w (spinPerm (t • g) q) = w q) :
    (p:ℤ) ∣ (∑ q, w q) - ∑ q ∈ univ.filter (link g), w q := by
  classical
  rw [← sum_filter_add_sum_filter_not univ (link g) w, add_sub_cancel_left]
  let f (t : ZMod p) := spinPerm (t • g)
  apply sum_mem_of_fixed (univ.filter (fun q => ¬link g q)) f (by intro x y q; simp [f,add_smul,spin_add])
    (by simp [f]) (fun q hq t => mem_filter.mpr ⟨mem_univ _,spin_stable (g:=g) (r:=t • g) (q:=q) (mem_filter.mp hq).2⟩)
  · intro q _
    simp [f,hw,ZMod.card]
  · intro t ht
    rw [fixedSum_filter]
    apply dvd_sum
    intro q hq
    obtain ⟨hs,he⟩ := mem_filter.mp hq
    have h : link g q := by
      have h' := link_scale (spin_fix.mp he) t⁻¹
      rwa [inv_smul_smul₀ ht] at h'
    exact absurd h (mem_filter.mp hs).2

end Trail
