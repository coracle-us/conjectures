import Connected.Mass
/-! Select the cost by comparing the size of a point stabilizer to a prime power. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Connected
open Finset

open Equiv Polynomial AlonTarsiOrders

variable {B E : Type} [AddGroup B] [Fintype B] [Fintype E] [DecidableEq E]
variable {p n k : ℕ} [Fact p.Prime]

open Classical in
def fixes (r : B → Perm E) (π : Perm E) := univ.filter (fun z => Commute (r z) π)

omit [AddGroup B] [Fintype E] [DecidableEq E] in
lemma mem_fixes {r : B → Perm E} {π : Perm E} {z : B} : z ∈ fixes r π ↔ Commute (r z) π := by
  classical
  simp [fixes]

omit [Fintype E] [DecidableEq E] in
lemma conj_iff (e π : Perm E) : e.permCongr π = π ↔ Commute e π := by
  rw [show e.permCongr π = e*π*e⁻¹ by rfl,mul_inv_eq_iff_eq_mul]
  rfl

theorem orbit_cost (r : B → Perm E) (zero : r 0 = 1)
    (add : ∀ z u, r (z+u) = r z * r u)
    (hn : Fintype.card B = p^n) (S : Finset (Perm E))
    (stable : ∀ π ∈ S, ∀ z, (r z).permCongr π ∈ S)
    (bound : ∀ π ∈ S, ∀ d ≤ n, #(fixes r π) = p^d → k+d ≤ n) :
    (p:ℤ[X])^k ∣ ∑ π ∈ S, (X:ℤ[X])^numCycles π := by
  classical
  let : AddAction B (Perm E) := {
    vadd z π := (r z).permCongr π
    zero_vadd π := by change (r 0).permCongr π = π; rw [zero];rfl
    add_vadd z u π := by
      change (r (z+u)).permCongr π = (r z).permCongr ((r u).permCongr π)
      rw [add]; rfl }
  rw [← sum_fiberwise S (AddAction.orbit B)]
  apply dvd_sum
  intro O _
  by_cases hem : (S.filter (fun π => AddAction.orbit B π = O)).Nonempty
  · obtain ⟨π,hmπ⟩ := hem
    obtain ⟨hπ,hO⟩ := mem_filter.mp hmπ
    subst O
    have eq (y : Perm E) :
        y ∈ S.filter (fun τ => AddAction.orbit B τ = AddAction.orbit B π) ↔ y ∈ AddAction.orbit B π := by
      rw [mem_filter,AddAction.orbit_eq_iff,and_iff_right_iff_imp]
      rintro ⟨z,rfl⟩
      exact stable π hπ z
    have ho : #(S.filter (fun τ => AddAction.orbit B τ = AddAction.orbit B π)) =
        Fintype.card (AddAction.orbit B π) := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) eq)
    have hh : #(fixes r π) = Fintype.card (AddAction.stabilizer B π) := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun z =>
        mem_fixes.trans ((conj_iff (r z) π).symm.trans (AddAction.mem_stabilizer_iff (g:=z) (a:=π)).symm)))
    have he := AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup B π
    rw [hn,← hh] at he
    obtain ⟨d,hd,hc⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
      (show #(fixes r π) ∣ p^n from ⟨_,(mul_comm _ _).trans he |>.symm⟩)
    have hk := bound π hπ d hd hc
    have hg : p^k ∣ Fintype.card (AddAction.orbit B π) := by
      rw [hc,← Nat.sub_add_cancel hd,pow_add] at he
      rw [Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos d) he]
      exact pow_dvd_pow p (by omega)
    have hw : ∀ y ∈ S.filter (fun τ => AddAction.orbit B τ = AddAction.orbit B π),
        (X:ℤ[X])^numCycles y = X^numCycles π := by
      intro y hy
      obtain ⟨z,rfl⟩ := (eq y).mp hy
      change (X:ℤ[X])^numCycles ((r z).permCongr π) = _
      rw [numCycles_permCongr]
    rw [sum_congr rfl hw,sum_const,ho,nsmul_eq_mul]
    apply dvd_mul_of_dvd_left
    rw [← Nat.cast_pow]
    exact _root_.map_dvd (Nat.castRingHom ℤ[X]) hg
  · rw [not_nonempty_iff_eq_empty.mp hem,sum_empty]
    exact dvd_zero _

end Connected
