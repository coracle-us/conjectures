import FourMove.Least
namespace FourMove
namespace Extra

theorem spurious_iff {s : Steps} {g : Nat → Nat} {x : Nat} :
    spurious s g x = true ↔ g x ≠ 0 ∧ Reverse s g x 0 := by
  simp [spurious, Reverse, IsMex, options]

theorem agree_no_hit {s : Steps} {g : Nat → Nat} {x : Nat}
    (hr : Reverse s g x (g x)) : spurious s g x ≠ true := by
  intro h
  obtain ⟨hne,h0⟩ := spurious_iff.mp h
  exact hne (mex_unique hr h0)

def start (m u : Nat) := max (4*m-2-u) 2
def number (m u : Nat) := min (u/4+1) (2*m-u/4)

/-- The exceptional reverse zeros are one progression of step four. -/
theorem local_hits (m u i : Nat) (hm : 1 ≤ m) (hu : u < L m) (h0 : u%4 = 0)
    (hi : i < c m + v m u) :
    (near m u i ≠ 0 ∧ pred m u i = 0) ↔
    start m u ≤ i ∧ i < start m u + 4 * number m u ∧ (i-start m u)%4 = 0 := by
  unfold start number pred near once tail anchor c v b L beforeBlock at *
  simp only [h0, if_true, Nat.zero_ne_one, if_false, true_and] at hi ⊢
  grind (splits := 65)

theorem hits_iff {m u d k : Nat} (hm : 1 ≤ m) (hu : u < L m) (h0 : u%4 = 0)
    (hd : d = anchor m u + L m*k) (x : Nat) :
    (x < d+v m u ∧ spurious (enlarged m d) (game m u d) x = true) ↔
    ∃ j, j < number m u ∧ d-c m+start m u+4*j = x := by
  have hd' : d = c m+1+u+L m*k := hd
  have he : u%4 ≠ 2 := by omega
  have upper : start m u+4*number m u ≤ c m + v m u := by
    unfold start number c v b L at *
    split <;> omega
  have at_i (i : Nat) (hi : i < c m + v m u) :
      spurious (enlarged m d) (game m u d) (d-c m+i) = true ↔
      start m u ≤ i ∧ i < start m u + 4 * number m u ∧ (i-start m u)%4 = 0 := by
    have hr := game_reverse hm hu he hd hi
    rw [spurious_iff, ← local_hits m u i hm hu h0 hi, near_read hu hd (by omega)]
    exact and_congr_right (fun _ => ⟨fun hz => mex_unique hr hz, fun h => h ▸ hr⟩)
  constructor
  · rintro ⟨hx,hsp⟩
    by_cases h : x < d-c m
    · exact False.elim (agree_no_hit (interior_reverse hm h (game_wall hm hu he hd)) hsp)
    have hi := at_i (x-(d-c m)) (by omega)
    rw [Nat.add_sub_of_le (by omega : d-c m ≤ x)] at hi
    have hc := hi.mp hsp
    exact ⟨(x-(d-c m)-start m u)/4,by omega,by omega⟩
  · rintro ⟨j,hj,rfl⟩
    rw [Nat.add_assoc (d-c m) (start m u), at_i _ (by omega)]
    omega

theorem hit_count {m u d k : Nat} (hm : 1 ≤ m) (hu : u < L m) (h0 : u%4 = 0)
    (hd : d = anchor m u + L m*k) :
    ((List.range (d+v m u)).filter (spurious (enlarged m d) (game m u d))).length =
      number m u := by
  let f := fun j => d-c m+start m u+4*j
  have perm : ((List.range (d+v m u)).filter (spurious (enlarged m d) (game m u d))).Perm
      ((List.range (number m u)).map f) := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ List.nodup_range)
      (List.Pairwise.map f (by intro a b hab; unfold f; omega) List.nodup_range)).mpr
    intro x
    simp only [List.mem_filter, List.mem_range, List.mem_map]
    exact hits_iff hm hu h0 hd x
  simpa using perm.length_eq

end Extra
open Extra

theorem damage : DamageClaim := by
  intro m d g hm hd hw
  dsimp only
  let u := residue m d
  let k := (d-(4*m+3)) / L m
  have hL : 0 < L m := by unfold L; omega
  have hu : u < L m := Nat.mod_lt _ hL
  have hD : d = anchor m u + L m*k := by
    have ht : u + L m * k = d-(4*m+3) := Nat.mod_add_div _ _
    unfold anchor c; omega
  obtain ⟨f,_,unique,hp,_,_,_,hr,_⟩ := extension_rule m d hm hd
  have hgf := unique g hw
  have eq : d+1 = 8*m → u = 4*m-4 := by
    intro h
    unfold u residue
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  by_cases h0 : u%4 = 0
  · have he : u%4 ≠ 2 := by omega
    have hg := unique _ (game_wall hm hu he hD)
    rw [if_neg (show ¬(u%4 = 2 ∨ u = 8*m+1) from by omega),
      if_pos h0, hgf, ← hg]
    have h := hit_count hm hu h0 hD
    change ((List.range (d+v m u)).filter (spurious (enlarged m d) (game m u d))).length = _
      ∧ _ ∧ _
    rw [h]
    have hv : v m u = (if residue m d%4 = 1 then 4*m+2 else 4*m+1) := rfl
    rw [← hv,h]
    unfold number v anchor c b L at *
    split <;> omega
  · have hr' : ∀ x, Reverse (enlarged m d) g x (g x) := by rw [hgf]; exact hr.mpr h0
    have empty (p : Nat) : (List.range p).filter (spurious (enlarged m d) g) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      exact fun x h => agree_no_hit (hr' x) (List.mem_filter.mp h).2
    rw [empty, List.length_nil, if_neg h0]
    change 0 = 0 ∧ 12*0 ≤ _ ∧ (12*0 = _ ↔ _)
    unfold u at *
    omega

end FourMove
