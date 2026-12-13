import Connected.Nudge
/-! A point stabilizer for the extra shifts embeds into two scalars per face. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Connected
open Finset
open Equiv Polynomial AlonTarsiOrders
open Rotation (Arc Space move)
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
variable {A : Type} [DecidableEq A] {G H : Pile A}

variable {h : pairs G} {π : Route p m G} {d : Perm (Dart G)}

def axes (d : Perm (Dart G)) (u : Labels p G) (e : Dart G) := (u e,u (d e))

lemma nudge_iff (h : pairs G) (d : Perm (Dart G)) (u v : Labels p G) (x : Wire p m G) :
    nudge h d m u x = nudge h d m v x ↔ axes d u (slot h x) = axes d v (slot h x) := by
  obtain ⟨e,a,b,rfl⟩ := as_packet h x
  rw [nudge_packet,nudge_packet,slot_packet,axes,axes,Prod.mk.injEq]
  constructor
  · intro he
    obtain ⟨_,hx,hy⟩ := packet_inj h he
    exact ⟨add_left_cancel hx,add_left_cancel hy⟩
  · rintro ⟨hx,hy⟩
    rw [hx,hy]

variable [Fintype A]

lemma advance (hd : covers h π d) {u v : Labels p G}
    (hu : u ∈ fixes (nudge h d m) π) (hv : v ∈ fixes (nudge h d m) π)
    (e : Dart G) (he : axes d u e = axes d v e) :
    axes d u (d e) = axes d v (d e) := by
  obtain ⟨x,rfl⟩ := slot_surj (p:=p) (m:=m) h e
  have hx := (nudge_iff h d u v x).mpr he
  rw [← hd x,← nudge_iff]
  have hh : nudge h d m u (π x) = π (nudge h d m u x) := DFunLike.congr_fun (mem_fixes.mp hu).eq x
  have hh' : nudge h d m v (π x) = π (nudge h d m v x) := DFunLike.congr_fun (mem_fixes.mp hv).eq x
  rw [hh,hh',hx]

lemma fix_bound (hd : covers h π d) :
    #(fixes (nudge h d m) π) ≤ p^(#(cycleSets d)*2) := by
  let pick := Function.surjInv (face_surj d)
  let F (u : fixes (nudge h d m) π) (C : cycleSets d) := axes d u.val (pick C)
  have hi : Function.Injective F := by
    intro u v he
    apply Subtype.ext
    funext e
    let t := pick (face d e)
    have ht : face d t = face d e := Function.surjInv_eq (face_surj d) _
    have hs : d.SameCycle t e := cycleSet_eq_iff.mp (congrArg Subtype.val ht)
    have eq (k : ℕ) : axes d u.val ((d^k) t) = axes d v.val ((d^k) t) := by
      induction k with
      | zero =>
        rw [pow_zero,Perm.one_apply]
        exact congrFun he (face d e)
      | succ k ih =>
        rw [pow_succ',Perm.mul_apply]
        exact advance hd u.property v.property _ ih
    obtain ⟨k,hk⟩ := hs.exists_nat_pow_eq
    exact congrArg Prod.fst (show axes d u.val e = axes d v.val e by
      simpa only [hk] using eq k)
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,Fintype.card_prod,
      ZMod.card,← pow_two,← pow_mul,mul_comm 2] at hc
  exact hc

open Classical in
theorem single (p m : ℕ) [Fact p.Prime] (h : pairs G) (hg : 2 ≤ #G) (d : Perm (Dart G)) :
    (p:ℤ[X])^(#(area G)-1) ∣
      ∑ π ∈ high p m G with covers h π d, (X:ℤ[X])^numCycles π := by
  classical
  have hn : Fintype.card (Labels p G) = p^Fintype.card (Dart G) := by
    simp [Labels,ZMod.card]
  refine orbit_cost (B:=Labels p G) (E:=Wire p m G) (nudge h d m)
    (nudge_zero (m:=m) (p:=p) h d) (nudge_add (m:=m) h d) hn _ ?_ ?_
  · intro π hπ z
    obtain ⟨hv,hd⟩ := mem_filter.mp hπ
    exact mem_filter.mpr ⟨nudge_high hv hd z,hd.nudge z⟩
  · intro π hπ r _ hr
    obtain ⟨hv,hd⟩ := mem_filter.mp hπ
    obtain ⟨⟨hj,hv⟩,_⟩ := mem_high.mp hv
    have hs := fix_bound hd
    rw [hr] at hs
    have hq := (pow_le_pow_iff_right₀ (Fact.out : p.Prime).one_lt).mp hs
    exact (Nat.add_le_add_left hq _).trans (hd.bound hj hv hg)

theorem high_cost (p m : ℕ) [Fact p.Prime] (h : pairs G) (hg : 2 ≤ #G) :
    (p:ℤ[X])^(#(area G)-1) ∣ ∑ π ∈ high p m G, (X:ℤ[X])^numCycles π := by
  classical
  have he : (∑ d : Perm (Dart G), ∑ π ∈ high p m G with covers h π d, (X:ℤ[X])^numCycles π)
       = ∑ π ∈ high p m G, (X:ℤ[X])^numCycles π := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro π hπ
    obtain ⟨⟨hj,_⟩,hl⟩ := mem_high.mp hπ
    obtain ⟨d,hd⟩ := large.quot π h hj hl
    rw [sum_eq_single_of_mem d (mem_univ _)]
    · rw [ite_eq_left hd]
    · intro i _ hi
      exact ite_eq_right (fun he => hi (covers.unique he hd))
  rw [← he]
  exact dvd_sum fun d _ => single p m h hg d

theorem part_cost (p m : ℕ) [Fact p.Prime] (hG : G ⊆ types A) (hg : 2 ≤ #G) :
    (p:ℤ[X])^(#(area G)-1) ∣ part p m G :=
  reduce_cost p m hG hg (fun h => high_cost p m h hg)

end Connected
