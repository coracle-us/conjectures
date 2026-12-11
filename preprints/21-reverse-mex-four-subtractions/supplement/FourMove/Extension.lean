import FourMove.Transfer
import FourMove.Residues

namespace FourMove
namespace Extra

/-- One period consists of d entries copied from the base game, then v more. -/
def game (m u d n : Nat) : Nat :=
  let x := n % (d + v m u)
  if x < d then before m x else tail m u (x-d)

theorem vbounds (m u : Nat) : b m ≤ v m u ∧ v m u ≤ c m := by
  unfold v c b; split <;> omega

theorem game_per (m u d x : Nat) : game m u d (x + (d + v m u)) = game m u d x := by
  simp only [game, Nat.add_mod_right]

theorem early_read {m u d x : Nat} (h : x < d) : game m u d x = before m x := by
  simp only [game, Nat.mod_eq_of_lt (show x < d + v m u by omega), if_pos h]

theorem tail_read {m u d i : Nat} (h : i < v m u) :
    game m u d (d+i) = tail m u i := by
  simp only [game, Nat.mod_eq_of_lt (show d+i < d+v m u by omega),
    if_neg (show ¬d+i < d by omega), Nat.add_sub_cancel_left]

theorem short_before {m x : Nat} (hx : x < L m) : before m x = beforeBlock m x := by
  exact congrArg (beforeBlock m) (Nat.mod_eq_of_lt hx)

theorem once_eq {m y : Nat} (hy : y < 2*L m) : before m y = once m y := by
  change beforeBlock m (y % L m) = _
  unfold once
  split
  next h => rw [Nat.mod_eq_of_lt h]
  next h => rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem lift_read (m y k : Nat) :
    before m (y + L m * k) = before m y := by
  unfold before L
  rw [Nat.add_mul_mod_self_left]

-- In a normalized copy d = c+1+u+kL. The last c entries of the prefix
-- only depend on u, because any complete base periods cancel.
theorem near_read {m u d k j : Nat} (hu : u < L m)
    (hd : d = anchor m u + L m * k) (hj : j < c m + v m u + c m) :
    game m u d (d-c m+j) = near m u j := by
  have hv := vbounds m u
  have hd' : d = c m+1+u+L m*k := hd
  unfold near
  split
  next h =>
    rw [early_read (by omega), show d-c m+j = 1+u+j+L m*k by omega, lift_read]
    apply once_eq
    unfold c L at *; omega
  next h =>
    split
    next hh =>
      rw [show d-c m+j = d+(j-c m) by omega, tail_read (by omega)]
    next hh =>
      rw [show d-c m+j = j-(c m+v m u)+(d+v m u) by omega, game_per,
        early_read (by omega), short_before]
      unfold c L at *; omega

theorem fourth_read {m u d k i : Nat} (hu : u < L m)
    (hd : d = anchor m u + L m * k) (hi : i < c m + v m u) :
    game m u d (d-c m+i+d) = fourth m u i (decide (0 < k)) := by
  have hv := vbounds m u
  have hd' : d = c m+1+u+L m*k := hd
  have hL : c m < L m := by unfold c L; omega
  unfold fourth
  split
  next h =>
    cases k with
    | zero =>
      rw [Nat.mul_zero] at hd'
      simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false]
      rw [show d-c m+i+d = d+(1+u+i) by omega, tail_read h]
    | succ k =>
      rw [Nat.mul_succ] at hd'
      simp only [Nat.succ_pos, decide_true, if_true]
      rw [show d-c m+i+d = (1+u+i+L m-v m u+L m*k)+(d+v m u) by omega,
        game_per, early_read (by omega), lift_read, short_before (by omega)]
  next h =>
    rw [show d-c m+i+d = (1+u+i-v m u+L m*k)+(d+v m u) by omega,
      game_per, early_read (by omega), lift_read]
    apply once_eq; omega

theorem first_tail {m u d k i : Nat} (hm : 1 ≤ m) (hu : u < L m) (he : u%4 ≠ 2)
    (hd : d = anchor m u + L m * k) (hi : i < v m u) :
    Early (enlarged m d) (game m u d) (d+i) := by
  have hv := vbounds m u
  have hd' : d = c m+1+u+L m*k := hd
  have hc : c m = b m+1 := rfl
  have hb : 2 ≤ b m := by unfold b; omega
  have hL : c m < L m := by unfold c L; omega
  unfold Early
  rw [tail_read hi]
  simp only [options, enlarged, show 2 ≤ d+i by omega,
    show 4*m+1 ≤ d+i from (show b m ≤ d+i by omega),
    show 4*m+2 ≤ d+i from (show c m ≤ d+i by omega),
    show d ≤ d+i by omega, true_and, Nat.add_sub_cancel_left]
  rw [show d+i-2 = d-c m+(c m+i-2) by omega,
    show d+i-(4*m+1) = d-c m+(i+1) from (show d+i-b m = d-c m+(i+1) by omega),
    show d+i-(4*m+2) = d-c m+i from (show d+i-c m = d-c m+i by omega),
    near_read hu hd (by omega), near_read hu hd (by omega), near_read hu hd (by omega),
    early_read (by omega), short_before (by omega)]
  exact tail_mex m u i hm hu hi he

theorem first {m u d k x : Nat} (hm : 1 ≤ m) (hu : u < L m) (he : u%4 ≠ 2)
    (hd : d = anchor m u + L m * k) (hx : x < d + v m u) :
    Early (enlarged m d) (game m u d) x := by
  by_cases h : x < d
  · exact classify_control hm x (fun j hj => early_read (by omega)) (by omega)
  · have htail := first_tail (i:=x-d) hm hu he hd (by omega)
    rwa [Nat.add_sub_of_le (by omega : d ≤ x)] at htail

theorem wrap_read {m u d k x s : Nat} (hm : 1 ≤ m) (hu : u < L m) (he : u%4 ≠ 2)
    (hd : d = anchor m u + L m * k) (hs : s = 2 ∨ s = b m ∨ s = c m)
    (hx : x < s) : game m u d x ≠ game m u d (x + (d+v m u) - s) := by
  have hv := vbounds m u
  have hd' : d = c m+1+u+L m*k := hd
  have hc : c m = b m+1 := rfl
  have hb : 2 ≤ b m := by unfold b; omega
  have hL : c m < L m := by unfold c L; omega
  rw [early_read (by omega), short_before (by omega)]
  have hw := wrap_short m u x s hm hu he hs hx
  split at hw
  next h =>
    rw [early_read (by omega),
      show x+(d+v m u)-s = (anchor m u-1)+L m*k by unfold anchor; omega,
      lift_read, once_eq]
    · exact hw
    · unfold anchor; omega
  next h =>
    rw [show x+(d+v m u)-s = d+(x+v m u-s) by omega, tail_read (by omega)]
    exact hw

theorem game_wall {m u d k : Nat} (hm : 1 ≤ m) (hu : u < L m) (he : u%4 ≠ 2)
    (hd : d = anchor m u + L m * k) : Wall (enlarged m d) (game m u d) := by
  have hd' : d = c m+1+u+L m*k := hd
  refine wall_of_seam (p:=d+v m u) (by omega) (game_per m u d)
    (fun _ hx => first hm hu he hd hx) ?_
  intro x s hs hx
  by_cases h : s = d
  · subst s
    rw [show x+(d+v m u)-d = x+v m u by omega]
    have hv : (enlarged m d).Has (v m u) := by
      unfold Steps.Has enlarged v b c; split <;> simp
    exact edge (x:=x) (u:=v m u) (first hm hu he hd (by omega)) hv
  · apply wrap_read hm hu he hd _ hx
    unfold Steps.Has enlarged at hs
    unfold b c
    simp only at hs
    omega

theorem game_reverse {m u d k i : Nat} (hm : 1 ≤ m) (hu : u < L m) (he : u%4 ≠ 2)
    (hd : d = anchor m u + L m * k) (hi : i < c m + v m u) :
    Reverse (enlarged m d) (game m u d) (d-c m+i) (pred m u i) := by
  have hcb : c m = b m+1 := rfl
  have hsmall : 2 ≤ b m := by unfold b; omega
  unfold Reverse
  simp only [options, enlarged, Nat.add_assoc (d-c m) i 2,
    Nat.add_assoc (d-c m) i (4*m+1), Nat.add_assoc (d-c m) i (4*m+2)]
  rw [near_read (j:=i+2) hu hd (by omega),
      near_read (j:=i+(4*m+1)) hu hd (by unfold c; unfold c at hi; omega),
      near_read (j:=i+(4*m+2)) hu hd (by unfold c; unfold c at hi; omega),
      fourth_read hu hd hi]
  exact rev_mex m u i _ hm hu hi he

theorem interior_reverse {m u d x : Nat} (hm : 1 ≤ m) (hx : x < d-c m)
    (hw : Wall (enlarged m d) (game m u d)) :
    Reverse (enlarged m d) (game m u d) x (game m u d x) := by
  unfold c at hx
  exact reverse_control hm x (fun j hj => early_read (by omega)) hw

theorem succeeds {m u d k : Nat} (hm : 1 ≤ m) (hu : u < L m) (he : u%4 ≠ 2)
    (hd : d = anchor m u + L m * k) (h : u%4 ≠ 0) :
    ∀ x, Reverse (enlarged m d) (game m u d) x (game m u d x) := by
  have hd' : d = c m+1+u+L m*k := hd
  have hp : 0 < d + v m u := by omega
  intro x
  rw [rev_mod hp (game_per m u d) x, per_mod hp (game_per m u d) x]
  have hx := Nat.mod_lt x hp
  generalize x % (d+v m u) = y at hx ⊢
  by_cases hy : y < d-c m
  · exact interior_reverse hm hy (game_wall hm hu he hd)
  let i := y - (d-c m)
  have hi : i < c m + v m u := by unfold i; omega
  have hh := game_reverse hm hu he hd hi
  rw [good_pred _ _ _ h, ← near_read hu hd (by omega),
    show d-c m+i = y by unfold i; omega] at hh
  exact hh

theorem boundary_zero {m u d k : Nat} (hm : 1 ≤ m) (hu : u < L m) (he : u%4 ≠ 2)
    (hd : d = anchor m u + L m * k) (h : u = 8*m) :
    ∀ x, game m u d x = 0 ↔ Reverse (enlarged m d) (game m u d) x 0 := by
  have hd' : d = c m+1+u+L m*k := hd
  have hp : 0 < d + v m u := by omega
  intro x
  rw [rev_mod hp (game_per m u d) x, per_mod hp (game_per m u d) x]
  have hx := Nat.mod_lt x hp
  generalize x % (d+v m u) = y at hx ⊢
  by_cases hy : y < d-c m
  · have hrev := interior_reverse hm hy (game_wall hm hu he hd)
    exact ⟨fun e => e ▸ hrev, fun hh => mex_unique hrev hh⟩
  let i := y - (d-c m)
  have hi : i < c m + v m u := by unfold i; omega
  have hrev := game_reverse hm hu he hd hi
  have hz := last_pred m u i hm h hi
  have hy' : d-c m+i = y := by unfold i; omega
  rw [← near_read hu hd (by omega), hy'] at hz
  rw [hy'] at hrev
  exact ⟨fun e => (hz.mpr e) ▸ hrev, fun hh => hz.mp (mex_unique hrev hh)⟩

theorem fails_zero {m u d k : Nat} (hm : 1 ≤ m) (hu : u < 8*m) (he : u%4 = 0)
    (hd : d = anchor m u + L m * k) :
    ¬ (∀ x, game m u d x = 0 ↔ Reverse (enlarged m d) (game m u d) x 0) := by
  intro hal
  obtain ⟨i, hi, h0, hn⟩ := some_bad m u hm hu he
  have hu' : u < L m := by unfold L; omega
  have hrev := game_reverse hm hu' (by omega) hd hi
  rw [h0] at hrev
  have hfalse := (hal _).mpr hrev
  rw [near_read hu' hd (by omega)] at hfalse
  exact hn hfalse

theorem fails_last {m u d k : Nat} (hm : 1 ≤ m) (hu : u = 8*m)
    (hd : d = anchor m u + L m * k) :
    ¬ (∀ x, Reverse (enlarged m d) (game m u d) x (game m u d x)) := by
  intro hal
  obtain ⟨i, hi, hn⟩ := last_bad m u hm hu
  have hu' : u < L m := by unfold L; omega
  have hrev := game_reverse hm hu' (by omega) hd hi
  have hfalse := mex_unique hrev (hal (d-c m+i))
  rw [near_read hu' hd (by omega)] at hfalse
  exact hn hfalse

theorem no_change {m u d k : Nat} (hm : 1 ≤ m) (hu : u < L m) (he : u%4 = 2)
    (hd : d = anchor m u + L m * k) (x : Nat) : before m x ≠ before m (x+d) := by
  have hL : 0 < L m := by unfold L; omega
  let r := x % L m
  have hr : r < L m := Nat.mod_lt x hL
  have hn := redundant m u r hm hu hr he
  have hw : anchor m u < 2*L m := by unfold anchor c L at *; omega
  rw [show x+d = x+anchor m u+L m*k by omega, lift_read]
  change beforeBlock m r ≠ before m (x+anchor m u)
  have hk : before m (x+anchor m u) = before m (r+anchor m u) := by
    unfold before r L
    rw [Nat.mod_add_mod]
  rw [hk]
  split at hn
  next h =>
    rw [once_eq (by omega)]
    exact hn
  next h =>
    rw [show r+anchor m u = (r+(anchor m u-L m))+L m*1 by omega, lift_read,
      once_eq (by omega)]
    exact hn

theorem same_wall {m u d k : Nat} (hm : 1 ≤ m) (hu : u < L m) (he : u%4 = 2)
    (hd : d = anchor m u + L m * k) :
    Wall (enlarged m d) (before m) := by
  intro x
  apply classify_control hm x (fun _ _ => rfl)
  intro hd'
  have hn := no_change hm hu he hd (x-d)
  rwa [Nat.sub_add_cancel hd'] at hn

end Extra
end FourMove
