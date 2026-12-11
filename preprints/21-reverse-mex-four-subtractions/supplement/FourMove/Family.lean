import FourMove.Statements

namespace FourMove

theorem mex_unique {a b : Nat} {O : Nat → Prop} (ha : IsMex a O) (hb : IsMex b O) :
    a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact False.elim (ha.1 (hb.2 a h))
  · exact h
  · exact False.elim (hb.1 (ha.2 b h))

theorem wall_unique {s : Steps} (hs : 0 < s.a ∧ s.a < s.b ∧ s.b < s.c ∧ s.c ≤ s.d)
    {f g : Nat → Nat} (hf : Wall s f) (hg : Wall s g) : f = g := by
  funext x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have heq : (fun k => ∃ u, s.Has u ∧ u ≤ x ∧ f (x-u) = k) =
        (fun k => ∃ u, s.Has u ∧ u ≤ x ∧ g (x-u) = k) := by
      funext k
      apply propext
      apply exists_congr
      intro u
      apply and_congr_right
      intro hu
      apply and_congr_right
      intro hx
      unfold Steps.Has at hu
      rw [ih (x-u) (by omega)]
    have ha := hf x
    rw [heq] at ha
    exact mex_unique ha (hg x)

private def left (p : Nat) (b : Nat → Nat) (x u : Nat) (wrap : Bool) (k : Nat) : Prop :=
  if u ≤ x then b (x-u) = k
  else wrap = true ∧ b (x + p - u) = k

private def right (p : Nat) (b : Nat → Nat) (x u : Nat) : Nat :=
  if x+u < p then b (x+u)
  else b (x+u-p)

private theorem left_correct {p u x : Nat} (b : Nat → Nat) (k : Nat) (hu : u < p)
    (hp : 0 < p) :
    (u ≤ x ∧ b ((x-u)%p) = k) ↔
      left p b (x % p) u (decide (p ≤ x)) k := by
  have hx := Nat.mod_lt x hp
  have he := Nat.mod_le x (p)
  unfold left
  split
  next hl =>
    have hux : u ≤ x := by omega
    rw [show (x-u) % p = x%p - u from by
      conv => rhs; rw [← Nat.mod_eq_of_lt (show x%p-u < p by omega)]
      apply Nat.mod_eq_mod_iff.mpr
      refine ⟨0, x / p, ?_⟩
      have e := Nat.mod_add_div x (p)
      rw [Nat.mul_comm (x / p)]
      omega]
    simp [hux]
  next hl =>
    rw [decide_eq_true_eq]
    by_cases hux : u ≤ x
    · have hpx : p ≤ x := by
        apply Nat.le_of_not_gt
        intro h
        rw [Nat.mod_eq_of_lt h] at hl
        omega
      rw [show (x-u) % p = x%p + p - u from by
        conv => rhs; rw [← Nat.mod_eq_of_lt (show x%p + p - u < p by omega)]
        apply Nat.mod_eq_mod_iff.mpr
        refine ⟨1, x / p, ?_⟩
        have e := Nat.mod_add_div x (p)
        rw [Nat.mul_comm (x / p)]
        omega]
      simp [hux, hpx]
    · simp [hux, show ¬p ≤ x by omega]

private theorem right_correct {p u x : Nat} (b : Nat → Nat) (hu : u < p)
    (hp : 0 < p) :
    b ((x+u)%p) = right p b (x % p) u := by
  have hx := Nat.mod_lt x hp
  unfold right
  rw [← Nat.mod_add_mod]
  split
  next h => rw [Nat.mod_eq_of_lt h]
  next h => rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem wall_local (m t x : Nat) (wrap : Bool)
    (ht : 1 ≤ t) (hm : t ≤ m) (hx : x < period m t) :
    IsMex (block m t x) (fun k =>
      left (period m t) (block m t) x 2 wrap k ∨ left (period m t) (block m t) x (4*m+1) wrap k ∨
      left (period m t) (block m t) x (4*m+2) wrap k ∨ left (period m t) (block m t) x (4*(m+t)-1) wrap k) := by
  unfold IsMex left block period at *
  grind (splits := 60)

private def prediction (m t x : Nat) : Nat :=
  if x % 4 = 3 ∧ 4*m ≤ x+1 ∧ x+1 < 4*(m+t) then 0
  else if x % 4 = 1 ∧ 4*m ≤ x ∧ x < 4*(m+t) then 1 else block m t x

private theorem reverse_local (m t x : Nat)
    (ht : 1 ≤ t) (hm : t ≤ m) (hx : x < period m t) :
    IsMex (prediction m t x) (fun k =>
      right (period m t) (block m t) x 2 = k ∨ right (period m t) (block m t) x (4*m+1) = k ∨
      right (period m t) (block m t) x (4*m+2) = k ∨ right (period m t) (block m t) x (4*(m+t)-1) = k) := by
  unfold IsMex right prediction block period at *
  grind (splits := 60)

theorem options {s : Steps} (f : Nat → Prop) :
    (∃ u, s.Has u ∧ f u) ↔ f s.a ∨ f s.b ∨ f s.c ∨ f s.d := by
  simp only [Steps.Has, or_and_right, exists_or, exists_eq_left]

/- The underlying three distinct moves before adjoining the largest one. -/
private theorem base_local (m x : Nat) (wrap : Bool) (hm : 1 ≤ m) (hx : x < 8*m+3) :
    IsMex (beforeBlock m x) (fun k =>
      left (8*m+3) (beforeBlock m) x 2 wrap k ∨
      left (8*m+3) (beforeBlock m) x (4*m+1) wrap k ∨
      left (8*m+3) (beforeBlock m) x (4*m+2) wrap k) := by
  unfold IsMex left beforeBlock
  grind (splits := 60)

private theorem base_rev (m x : Nat) (hm : 1 ≤ m) (hx : x < 8*m+3) :
    IsMex (beforeBlock m x) (fun k =>
      right (8*m+3) (beforeBlock m) x 2 = k ∨
      right (8*m+3) (beforeBlock m) x (4*m+1) = k ∨
      right (8*m+3) (beforeBlock m) x (4*m+2) = k) := by
  unfold IsMex right beforeBlock
  grind (splits := 60)

theorem triple : TripleClaim := by
  intro m hm
  dsimp only
  have hp : 0 < 8*m+3 := by omega
  have hs : 0 < (base m).a ∧ (base m).a < (base m).b ∧
      (base m).b < (base m).c ∧ (base m).c ≤ (base m).d := by
    simp only [base]; omega
  have hw : Wall (base m) (before m) := by
    intro x
    have hc := base_local m (x%(8*m+3)) (decide (8*m+3 ≤ x)) hm (Nat.mod_lt x hp)
    unfold before
    simp only [options, base, or_self,
      left_correct (beforeBlock m) _ (u:=2) (by omega) hp,
      left_correct (beforeBlock m) _ (u:=4*m+1) (by omega) hp,
      left_correct (beforeBlock m) _ (u:=4*m+2) (by omega) hp]
    exact hc
  refine ⟨?_, hw, fun _ hf => wall_unique hs hf hw, ?_, ?_⟩
  · intro u; simp [base, Steps.Has]
  · intro x; simp [before]
  · intro x
    unfold Reverse before
    simp only [options, base, or_self,
      right_correct (beforeBlock m) (u:=2) (by omega) hp,
      right_correct (beforeBlock m) (u:=4*m+1) (by omega) hp,
      right_correct (beforeBlock m) (u:=4*m+2) (by omega) hp]
    exact base_rev m _ hm (Nat.mod_lt x hp)

private theorem anchored (m t : Nat) (ht : 1 ≤ t) (hm : t ≤ m) :
    Wall (moves m t) (word m t) := by
  have hp : 0 < period m t := by unfold period; omega
  intro x
  have hopt : (fun k => ∃ u, (moves m t).Has u ∧ u ≤ x ∧ word m t (x-u) = k) =
      (fun k => left (period m t) (block m t) (x%period m t) 2 (decide (period m t ≤ x)) k ∨
        left (period m t) (block m t) (x%period m t) (4*m+1) (decide (period m t ≤ x)) k ∨
        left (period m t) (block m t) (x%period m t) (4*m+2) (decide (period m t ≤ x)) k ∨
        left (period m t) (block m t) (x%period m t) (4*(m+t)-1) (decide (period m t ≤ x)) k) := by
    funext k
    apply propext
    rw [options (s := moves m t) (fun u => u ≤ x ∧ word m t (x-u) = k)]
    unfold moves word
    simp only
    rw [left_correct (block m t) k (u:=2) (by unfold period; omega) hp,
        left_correct (block m t) k (u:=4*m+1) (by unfold period; omega) hp,
        left_correct (block m t) k (u:=4*m+2) (by unfold period; omega) hp,
        left_correct (block m t) k (u:=4*(m+t)-1) (by unfold period; omega) hp]
  rw [hopt]
  exact wall_local _ _ _ _ ht hm (Nat.mod_lt x hp)

private theorem reverse_mex (m t x : Nat) (ht : 1 ≤ t) (hm : t ≤ m) :
    Reverse (moves m t) (word m t) x (prediction m t (x%period m t)) := by
  have hp : 0 < period m t := by unfold period; omega
  have hopt : (fun k => ∃ u, (moves m t).Has u ∧ word m t (x+u) = k) =
      (fun k => right (period m t) (block m t) (x%period m t) 2 = k ∨
        right (period m t) (block m t) (x%period m t) (4*m+1) = k ∨
        right (period m t) (block m t) (x%period m t) (4*m+2) = k ∨
        right (period m t) (block m t) (x%period m t) (4*(m+t)-1) = k) := by
    funext k
    apply propext
    rw [options (s := moves m t) (fun u => word m t (x+u) = k)]
    unfold moves word
    simp only
    rw [right_correct (block m t) (u:=2) (by unfold period; omega) hp,
        right_correct (block m t) (u:=4*m+1) (by unfold period; omega) hp,
        right_correct (block m t) (u:=4*m+2) (by unfold period; omega) hp,
        right_correct (block m t) (u:=4*(m+t)-1) (by unfold period; omega) hp]
  unfold Reverse
  rw [hopt]
  exact reverse_local _ _ _ ht hm (Nat.mod_lt x hp)

private theorem low_residue {m t x : Nat} (h : word m t x = 0) : x%4 < 2 := by
  unfold word block at h
  have hd : 4 ∣ period m t := ⟨2*m+t, by unfold period; omega⟩
  rw [Nat.mod_mod_of_dvd x hd] at h
  split at h <;> omega

private theorem pred_iff (m t u r : Nat) :
    r = prediction m t u ↔
      (hole m t u ∧ r = 0 ∧ block m t u ≠ 0) ∨
      (shifted m t u ∧ r = 1 ∧ block m t u = 2) ∨
      (¬hole m t u ∧ ¬shifted m t u ∧ r = block m t u) := by
  unfold prediction hole shifted block
  grind (splits := 30)

/- A period d < p of the outcome sequence would repeat 00 at d and d+1.
   Translating the last such pair in the initial block yields a contradiction. -/
private theorem least (m t : Nat) (ht : 1 ≤ t) (hm : t ≤ m)
    (d : Nat) (hd : 0 < d) (h : ∀ x, word m t x = 0 ↔ word m t (x+d) = 0) :
    period m t ≤ d := by
  apply Nat.le_of_not_gt
  intro hlt
  have hz : ∀ r, r < period m t → (word m t r = 0 ↔
      (r%4 = 0 ∧ r < 4*(m+t)) ∨ (r%4 = 1 ∧ r < 4*m)) := by
    intro r hr
    unfold word block
    rw [Nat.mod_eq_of_lt hr]
    grind
  have h0 := h 0
  have h1 := h 1
  have hlast := h (4*m-3)
  have hp : period m t = 8*m+4*t := rfl
  rw [hz _ (by omega), hz _ (by omega)] at h0
  rw [hz _ (by omega), hz _ (by omega)] at h1
  rw [hz _ (by omega), hz _ (by omega)] at hlast
  omega

theorem family : FamilyClaim := by
  intro m t ht hm
  dsimp only
  have hs : 0 < (moves m t).a ∧ (moves m t).a < (moves m t).b ∧
      (moves m t).b < (moves m t).c ∧ (moves m t).c < (moves m t).d := by
    simp only [moves]
    omega
  have hw := anchored m t ht hm
  refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, by unfold period; omega,
    hw, fun _ hf => wall_unique ⟨hs.1, hs.2.1, hs.2.2.1, Nat.le_of_lt hs.2.2.2⟩ hf hw, ?_, least m t ht hm, ?_, ?_, ?_⟩
  · intro x
    simp [word, Nat.add_mod_right]
  · intro x r
    have hr := reverse_mex m t x ht hm
    refine Iff.trans ?_ (pred_iff m t (x % period m t) r)
    constructor
    · intro hh
      exact mex_unique hh hr
    · intro hh
      rw [hh]
      exact hr
  · intro x h
    have hb := low_residue (h (4*m+1) (Or.inr (Or.inl rfl)))
    have hd := low_residue (h (4*(m+t)-1) (Or.inr (Or.inr (Or.inr rfl))))
    omega
  · intro x hx h
    have hb := low_residue (h (4*m+1) (Or.inr (Or.inl rfl)))
    have hd := low_residue (h (4*(m+t)-1) (Or.inr (Or.inr (Or.inr rfl))))
    simp only [moves] at hx
    omega

end FourMove
