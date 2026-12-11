import FourMove.Extension
namespace FourMove
namespace Extra

def double (g : Nat → Nat) (x : Nat) := g x = 0 ∧ g (x+1) = 0

def ZPeriod (g : Nat → Nat) (D : Nat) := ∀ x, g x = 0 ↔ g (x+D) = 0

theorem start_before {m : Nat} (hm : 1 ≤ m) (x : Nat) :
    double (before m) x ↔ x % L m < 4*m ∧ x % L m % 4 = 0 := by
  have hr : x % L m < L m := Nat.mod_lt _ (by unfold L; omega)
  change beforeBlock m (x%L m) = 0 ∧ beforeBlock m ((x+1)%L m) = 0 ↔ _
  rw [← Nat.mod_add_mod]
  by_cases h : x%L m+1 < L m
  · rw [Nat.mod_eq_of_lt h]
    unfold beforeBlock
    grind
  · rw [show x%L m + 1 = L m by omega, Nat.mod_self]
    unfold L beforeBlock at *
    grind

theorem prefix_pairs {m d : Nat} {g : Nat → Nat} (hm : 1 ≤ m) (hd : 4*m < d)
    (he : ∀ x, x < d → g x = before m x)
    (x : Nat) (hx : x < 4*m) (hr : x%4 = 0) : double g x := by
  have he' := (start_before hm x).mpr (by rw [Nat.mod_eq_of_lt (show x < L m by unfold L; omega)]
                                          exact ⟨hx,hr⟩)
  unfold double
  rw [he _ (by omega), he _ (by omega)]
  exact he'

/-- An entire initial row of pairs, with no premature or extra starts,
    forces any shorter zero period to preserve the phase of the base. -/
theorem phase {g : Nat → Nat} {p m D : Nat} (hm : 1 ≤ m)
    (small : ∀ x, x < 4*m → x%4 = 0 → double g x)
    (only : ∀ x, x < p → double g x → x+4*m < p ∧ x%L m < 4*m ∧ x%L m%4 = 0)
    (hd : D < p) (hz : ZPeriod g D) : D % L m = 0 := by
  have push (x : Nat) (hx : x < 4*m) (hr : x%4 = 0) : double g (D+x) := by
    obtain ⟨h1,h2⟩ := small x hx hr
    unfold double
    rw [Nat.add_comm D x, show x+D+1 = x+1+D by omega]
    exact ⟨(hz x).mp h1, (hz (x+1)).mp h2⟩
  obtain ⟨hp,hl,hr⟩ := only D hd (by simpa using push 0 (by omega) rfl)
  apply Classical.byContradiction; intro hn
  let j := 4*m - D%L m
  have hj : j < 4*m := by unfold j; omega
  have hj4 : j%4 = 0 := by unfold j; omega
  have hh := (only (D+j) (by omega) (push j hj hj4)).2.1
  rw [← Nat.mod_add_mod, show D%L m + j = 4*m by unfold j; omega,
    Nat.mod_eq_of_lt (show 4*m < L m by unfold L; omega)] at hh
  omega

theorem base_least {m D : Nat} (hm : 1 ≤ m) (hd : 0 < D)
    (hz : ZPeriod (before m) D) : L m ≤ D := by
  apply Classical.byContradiction; intro h
  have hl : D < L m := by omega
  have hsm := prefix_pairs (d:=L m) (g:=before m) hm (by unfold L; omega) (fun _ _ => rfl)
  have hc := phase hm hsm (by
    intro x hx hxx
    have he := (start_before hm x).mp hxx
    rw [Nat.mod_eq_of_lt hx] at he ⊢
    unfold L at *
    exact ⟨by omega,he⟩) hl hz
  rw [Nat.mod_eq_of_lt hl] at hc
  omega

theorem no_tail_pair {m u i : Nat} (_hm : 1 ≤ m) (hi : i < v m u)
    (h0 : tail m u i = 0) : i+1 < v m u ∧ tail m u (i+1) ≠ 0 := by
  unfold tail v c b at *
  grind (splits := 45)

theorem game_pairs {m d u : Nat} (hm : 1 ≤ m) (x : Nat) (hx : x < d+v m u)
    (hh : double (game m u d) x) :
    x+4*m < d+v m u ∧ x%L m < 4*m ∧ x%L m%4 = 0 := by
  obtain ⟨h0,h1⟩ := hh
  have hv := (vbounds m u).1
  unfold b at hv
  have hx' : x < d := by
    apply Classical.byContradiction; intro h
    let i := x-d
    have he : x = d+i := by unfold i; omega
    rw [he, tail_read (by omega)] at h0
    obtain ⟨hi,hn⟩ := no_tail_pair hm (by omega) h0
    rw [he, Nat.add_assoc, tail_read hi] at h1
    exact hn h1
  have hx2 : x+1 < d := by
    apply Classical.byContradiction; intro h
    rw [show x+1 = d+0 by omega, tail_read (by omega)] at h1
    unfold tail at h1
    grind
  rw [early_read hx'] at h0
  rw [early_read hx2] at h1
  exact ⟨by omega,(start_before hm x).mp ⟨h0,h1⟩⟩

theorem game_least {m u d k D : Nat} (hm : 1 ≤ m) (hu : u < L m)
    (hd : d = anchor m u + L m*k) (hne : u ≠ 8*m+1) (he : u%4 ≠ 2)
    (hD : 0 < D) (hz : ZPeriod (game m u d) D) : d+v m u ≤ D := by
  apply Classical.byContradiction; intro hn
  have hd' : d = 4*m+3+u+L m*k := hd
  let p := d + v m u
  have hl : D < p := by unfold p; omega
  have hzp : ZPeriod (game m u d) (p-D) := by
    intro x
    have he := hz (x+(p-D))
    rw [show x+(p-D)+D = x+(d+v m u) by unfold p at *; omega, game_per] at he
    exact he.symm
  have hs := prefix_pairs (g:=game m u d) (d:=d) hm (by omega)
    (fun _ h => early_read h)
  have hp := game_pairs (u:=u) (d:=d) hm
  have h1 := phase hm hs hp hl hz
  have h2 := phase hm hs hp (D:=p-D) (by unfold p at *; omega) hzp
  have h3 : p % L m = 0 := by
    rw [← Nat.add_sub_of_le (Nat.le_of_lt hl), Nat.add_mod, h1, h2, Nat.zero_add, Nat.zero_mod]
  have hi : p = (4*m+3+u+v m u) + L m*k := by unfold p; omega
  rw [hi, Nat.add_mul_mod_self_left] at h3
  have hl' : L m < 4*m+3+u+v m u ∧ 4*m+3+u+v m u < 2*L m := by
    unfold v b c L at *
    split <;> omega
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h3
  omega

theorem repeat_b {m u d k : Nat} (hm : 1 ≤ m) (hu : u = 8*m+1)
    (hd : d = anchor m u + L m*k) :
    Wall (enlarged m d) (before m) := by
  intro x
  apply classify_control hm x (fun _ _ => rfl)
  intro hx
  have h : d = 4*m+1+L m*(k+1) := by
    rw [Nat.mul_succ]
    unfold anchor c L at *
    omega
  have ne := edge (x:=x-d) (u:=4*m+1) ((triple m hm).2.1 (x-d+(4*m+1)))
    (Or.inr (Or.inl rfl))
  have eq : before m x = before m (x-d+(4*m+1)) := by
    conv => lhs; rw [show x = x-d+(4*m+1)+L m*(k+1) by omega, lift_read]
  rw [eq]
  exact ne

end Extra
open Extra


theorem extension_rule : ExtensionClaim := by
  intro m d hm hd
  dsimp only
  let u := residue m d
  let k := (d-(4*m+3)) / L m
  have hL : 0 < L m := by unfold L; omega
  have hu : u < L m := Nat.mod_lt _ hL
  have hD : d = anchor m u + L m*k := by
    have ht : u + L m * k = d-(4*m+3) := Nat.mod_add_div _ _
    unfold anchor c; omega
  have hs : 0 < (enlarged m d).a ∧ (enlarged m d).a < (enlarged m d).b ∧
      (enlarged m d).b < (enlarged m d).c ∧ (enlarged m d).c ≤ (enlarged m d).d := by
    simp only [enlarged]; omega
  by_cases hrule : u%4 = 2 ∨ u = 8*m+1
  · have hw : Wall (enlarged m d) (before m) := by
      rcases hrule with he | he
      · exact same_wall hm hu he hD
      · exact repeat_b hm he hD
    have hr : ∀ x, Reverse (enlarged m d) (before m) x (before m x) :=
      fun x => reverse_control hm x (fun _ _ => rfl) hw
    rw [if_pos hrule]
    refine ⟨before m, hw, fun _ hf => wall_unique hs hf hw, hL, (triple m hm).2.2.2.1,
      fun _ hz hper => base_least hm hz hper, ⟨fun _ => hrule, fun _ => rfl⟩,
      ⟨fun _ => ?_, fun _ => hr⟩, ⟨fun _ => Or.inl ?_, fun _ => full_zero hr⟩⟩ <;>
      change u%4 ≠ 0 <;> omega
  · rw [if_neg hrule]
    have he : u%4 ≠ 2 := by omega
    have least := fun (D : Nat) (h : 0 < D) (hz : ZPeriod (game m u d) D) =>
      game_least hm hu hD (by omega) he h hz
    have hw := game_wall hm hu he hD
    refine ⟨game m u d, hw, fun _ hf => wall_unique hs hf hw, by omega, game_per m u d,
      least, ⟨?_, fun h => False.elim (hrule h)⟩, ⟨?_, succeeds hm hu he hD⟩, ⟨?_, ?_⟩⟩
    · intro heq
      have hle := least (L m) hL (by
        rw [heq]
        intro x
        rw [(show before m (x+L m) = before m x from (triple m hm).2.2.2.1 x)])
      have hv := (vbounds m u).1
      unfold b L at *
      omega
    · intro hr h0
      change u%4 = 0 at h0
      by_cases hh : u = 8*m
      · exact fails_last hm hh hD hr
      · unfold L at hu
        exact fails_zero hm (by omega) h0 hD (full_zero hr)
    · intro hz
      by_cases h0 : u%4 = 0
      · right
        change u = 8*m
        unfold L at hu
        have hn : ¬u < 8*m := fun h => fails_zero hm h h0 hD hz
        omega
      · exact Or.inl h0
    · rintro (h | h)
      · exact full_zero (succeeds hm hu he hD h)
      · exact boundary_zero hm hu he hD h
end FourMove
