import PlusFour.Alphabet

/-!
# Moving one row through a word of rows

A weighted row is balanced when its two lists of odd blocks have
the same parity. In a nonzero term two balanced rows commute since
the two signs from swapping their segments have product 1.
-/
set_option autoImplicit false
namespace PlusFour
open AlonTarsiOrders

def balanced (m : Word) : Prop := m.l.length % 2 = m.r.length % 2
instance (m : Word) : Decidable (balanced m) := by unfold balanced; infer_instance

def balancedList (L : List Atom) : Prop := ∀ a ∈ L, balanced a.w
instance (L : List Atom) : Decidable (balancedList L) := by unfold balancedList; infer_instance

private lemma swap_perm (a b c d : List ℕ) :
    (a ++ b ++ c ++ d).Perm (a ++ c ++ b ++ d) := by
  rw [List.append_assoc a b c, List.append_assoc a c b]
  exact (List.perm_append_comm.append_left a).append_right d

private lemma swap_inv (a b c d : List ℕ) (h : (a ++ b ++ c ++ d).Nodup) :
    (invCount (a ++ b ++ c ++ d) + b.length*c.length) % 2 =
      invCount (a ++ c ++ b ++ d) % 2 := by
  have hd := (List.nodup_append.mp (List.nodup_append.mp h).1).2.2
  have hbc : ∀ x ∈ b, x ∉ c :=
    fun x hx hxc => hd x (List.mem_append.mpr (Or.inr hx)) x hxc rfl
  have := crossCount_add_crossCount hbc
  simp only [invCount_append, crossCount_append_left]
  omega

lemma ferm_comm (a b c d : Word) (hb : balanced b) (hc : balanced c) :
    ferm (a.l ++ b.l ++ c.l ++ d.l) (a.r ++ b.r ++ c.r ++ d.r) =
      ferm (a.l ++ c.l ++ b.l ++ d.l) (a.r ++ c.r ++ b.r ++ d.r) := by
  have hl := swap_perm a.l b.l c.l d.l
  have hr := swap_perm a.r b.r c.r d.r
  unfold ferm
  have hiff : (a.l ++ b.l ++ c.l ++ d.l).Nodup ∧
    (a.l ++ b.l ++ c.l ++ d.l).Perm (a.r ++ b.r ++ c.r ++ d.r) ↔
    (a.l ++ c.l ++ b.l ++ d.l).Nodup ∧
    (a.l ++ c.l ++ b.l ++ d.l).Perm (a.r ++ c.r ++ b.r ++ d.r) :=
    and_congr hl.nodup_iff
      ⟨fun h => hl.symm.trans (h.trans hr), fun h => hl.trans (h.trans hr.symm)⟩
  split_ifs with h h' h'
  · have ilu := swap_inv _ _ _ _ h.1
    have iru := swap_inv _ _ _ _ (h.2.nodup_iff.mp h.1)
    have hh : b.l.length*c.l.length % 2 = b.r.length*c.r.length % 2 := by
      rw [Nat.mul_mod, show b.l.length % 2 = b.r.length % 2 from hb,
        show c.l.length % 2 = c.r.length % 2 from hc, ← Nat.mul_mod]
    rw [← pow_add, ← pow_add, neg_one_pow_eq_pow_mod_two,
      neg_one_pow_eq_pow_mod_two (invCount (a.l ++ c.l ++ b.l ++ d.l) + _)]
    congr 1
    omega
  · exact absurd (hiff.mp h) h'
  · exact absurd (hiff.mpr h') h
  · rfl

lemma run_repeat (L : List Atom) (n : ℕ) (m : Word)
    (h : ¬ m.l.Nodup ∨ ¬ m.r.Nodup) : run L n m = 0 := by
  induction n generalizing m with
  | zero =>
    have hx : ¬ (m.l.Nodup ∧ m.l.Perm m.r) :=
      fun z => h.elim (fun h₁ => h₁ z.1) (fun h₂ => h₂ (z.2.nodup_iff.mp z.1))
    simp [run, value, ferm, hx]
  | succ n ih =>
    rw [run]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    rw [ih (join m a.w), mul_zero]
    exact h.imp (fun h₁ h₂ => h₁ (List.nodup_append.mp h₂).1)
      (fun h₁ h₂ => h₁ (List.nodup_append.mp h₂).1)

lemma run_comm (L : List Atom) (n : ℕ) (a b c d : Word)
    (hb : balanced b) (hc : balanced c) :
    run L n (join (join (join a b) c) d) =
      run L n (join (join (join a c) b) d) := by
  induction n generalizing d with
  | zero =>
    simp only [run, value, join, ferm_comm a b c d hb hc, add_right_comm a.e b.e c.e]
  | succ n ih =>
    rw [run, run]
    apply congrArg List.sum
    refine List.map_congr_left fun x _ => ?_
    rw [join_assoc _ d, join_assoc _ d, ih]

lemma run_swap (L : List Atom) (n : ℕ) (a b c : Word) (hb : balanced b) (hc : balanced c) :
    run L n (join (join a b) c) = run L n (join (join a c) b) := by
  simpa only [join_vac] using run_comm L n a b c vacuum hb hc

lemma twice (b : List ℕ) (h : b ≠ []) (a c : List ℕ) :
    ¬ (a ++ b ++ c ++ b).Nodup := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil b h
  intro he
  exact (List.nodup_append.mp he).2.2 x (by simp [hx]) x hx rfl

lemma repeated_high (L : List Atom) (n : ℕ) (a : Atom) (ha : high a)
    (m u : Word) : run L n (join (join (join m a.w) u) a.w) = 0 := by
  apply run_repeat
  by_cases h : a.w.l = []
  · right
    exact twice _ (by intro hr; simp [high,h,hr] at ha) _ _
  · left
    exact twice _ h _ _

lemma drop_repeated (L : List Atom) (n : ℕ) (a : Atom) (ha : high a) (m u : Word) :
    run (a::L) n (join (join m a.w) u) = run L n (join (join m a.w) u) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [run, run, List.map_cons, List.sum_cons, repeated_high _ _ a ha, mul_zero, zero_add]
    apply congrArg List.sum
    refine List.map_congr_left fun x _ => ?_
    rw [join_assoc _ u, ih]

/-- An atom carrying an odd block can be used at most once. If used
once, it can be placed at any of the n positions. -/
theorem remove_high (L : List Atom) (hL : balancedList L) (a : Atom)
    (ha : high a) (hb : balanced a.w) (n : ℕ) (m : Word) :
    run (a::L) n m = run L n m + (n:ℤ)*a.c*run L (n-1) (join m a.w) := by
  induction n generalizing m with
  | zero => simp [run]
  | succ n ih =>
    have hd : run (a::L) n (join m a.w) = run L n (join m a.w) := by
      simpa only [join_vac] using drop_repeated L n a ha m vacuum
    have hsum :
      (L.map fun x => x.c * run (a::L) n (join m x.w)).sum =
      (L.map fun x => x.c * run L n (join m x.w)).sum +
        (n:ℤ)*a.c*run L n (join m a.w) := by
      cases n with
      | zero => simp [run]
      | succ k =>
        conv_rhs => rhs; rhs; rw [run]
        rw [ ← List.sum_map_mul_left, ← List.sum_map_add]
        apply congrArg List.sum
        refine List.map_congr_left fun x hx => ?_
        rw [ih, Nat.add_sub_cancel, run_swap L k m x.w a.w (hL x hx) hb]
        ring
    conv_rhs => lhs; rw [run]
    rw [run, List.map_cons, List.sum_cons, hd, hsum, Nat.add_sub_cancel]
    push_cast
    ring

end PlusFour
