import PlusFour.Shuffle

/-!
# An exact cover by occupied slots and unused pairs

If i is absent on one side of a prefix, either select a row using it
on that side (at any of the n remaining positions), or mark i on both
sides without selecting any row. The second operation forces i to remain
unused. Marking an otherwise unused pair has positive sign.
-/

set_option autoImplicit false
namespace PlusFour
open AlonTarsiOrders

abbrev Slot := ℕ × Bool

def side (s : Slot) (m : Word) : List ℕ := if s.2 then m.r else m.l
def hits (s : Slot) (a : Atom) : Bool := decide (s.1 ∈ side s a.w)
def tick (x : ℕ) : Word := ⟨[x],[x],0⟩

@[simp] lemma side_join (s : Slot) (a b : Word) :
    side s (join a b) = side s a ++ side s b := by
  simp only [side,join]
  split <;> rfl

@[simp] lemma side_tick (s : Slot) (x : ℕ) : side s (tick x) = [x] := by
  simp [side,tick]

lemma hits_high {s : Slot} {a : Atom} (h : hits s a = true) : high a = true := by
  by_contra h₀
  simp [high] at h₀
  simp [hits, side, h₀] at h

lemma reuse (s : Slot) (L : List Atom) (n : ℕ) (m u : Word)
    (h : s.1 ∈ side s m) (h' : s.1 ∈ side s u) : run L n (join m u) = 0 := by
  have hn : ¬(side s (join m u)).Nodup := by
    rw [side_join]
    exact fun hd => (List.nodup_append.mp hd).2.2 _ h _ h' rfl
  apply run_repeat
  unfold side at hn
  split at hn
  · exact Or.inr hn
  · exact Or.inl hn

lemma block_skip (s : Slot) (A L : List Atom)
    (hA : ∀ a ∈ A, hits s a = true)
    (n : ℕ) (m : Word) (hm : s.1 ∈ side s m) :
    run (A ++ L) n m = run L n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [run, run, List.map_append, List.sum_append]
    have hz : (A.map fun a => a.c * run (A ++ L) n (join m a.w)).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      rw [reuse s _ _ _ _ hm (of_decide_eq_true (hA a ha)), mul_zero]
    rw [hz, zero_add]
    apply congrArg List.sum
    exact List.map_congr_left fun a _ => by rw [ih _ (by simp [hm])]

lemma block_split (s : Slot) (A L : List Atom)
    (hA : ∀ a ∈ A, hits s a = true)
    (hb : balancedList (A ++ L))
    (n : ℕ) (m : Word) :
    run (A ++ L) n m = run L n m +
      (A.map fun a => (n:ℤ)*a.c * run L (n-1) (join m a.w)).sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have ha := hA a (by simp)
    have hA' : ∀ u ∈ A, hits s u = true := fun u hu => hA u (by simp [hu])
    have hb' : balancedList (A ++ L) := fun u hu => hb u (List.mem_cons_of_mem _ hu)
    rw [List.cons_append, remove_high _ hb' a (hits_high ha) (hb a (by simp)), ih hA' hb',
      block_skip s A L hA' (n-1) _ (by rw [side_join]; exact List.mem_append.mpr (Or.inr (of_decide_eq_true ha))), List.map_cons, List.sum_cons]
    ring

lemma ferm_symm (l r : List ℕ) : ferm l r = ferm r l := by
  have hiff : l.Nodup ∧ l.Perm r ↔ r.Nodup ∧ r.Perm l :=
    ⟨fun h => ⟨h.2.nodup_iff.mp h.1, h.2.symm⟩,fun h => ⟨h.2.nodup_iff.mp h.1,h.2.symm⟩⟩
  simp only [ferm, hiff, mul_comm]

lemma ferm_tick (l r : List ℕ) (x : ℕ) (h : x ∉ l) :
    ferm (l ++ [x]) (r ++ [x]) = ferm l r := by
  have hl : (l ++ [x]).Nodup ↔ l.Nodup := by simp [List.nodup_append]; grind
  simp only [ferm, hl, List.perm_append_right_iff]
  split_ifs with hc
  · have he : crossCount l [x] = crossCount r [x] :=
      (hc.2.map (fun a => [x].countP (fun b => decide (b < a)))).sum_eq
    rw [invCount_append, invCount_append, he, ← pow_add, ← pow_add,
      neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (invCount l + invCount r)]
    congr 1
    omega
  · rfl


lemma no_touch (s : Slot) (L : List Atom) (hb : balancedList L)
    (hL : ∀ a ∈ L, hits s a = false)
    (n : ℕ) (m : Word) (hm : s.1 ∉ side s m) :
    run L n m = run L n (join m (tick s.1)) := by
  induction n generalizing m with
  | zero =>
    simp only [run, value, join, tick, add_zero]
    unfold side at hm
    split at hm
    · rw [ferm_symm,ferm_symm (m.l ++ _),ferm_tick _ _ _ hm]
    · rw [ferm_tick _ _ _ hm]
  | succ n ih =>
    rw [run,run]
    apply congrArg List.sum
    refine List.map_congr_left fun a ha => ?_
    have h : s.1 ∉ side s a.w := by simpa [hits] using hL a ha
    rw [run_swap L n m (tick s.1) a.w rfl (hb a ha), ih _ (by simp [hm,h])]

/-- Choose the unique tile covering an unused slot. A dummy tile
does not use up any of the n positions. -/
theorem pivot (s : Slot) (L : List Atom) (hb : balancedList L)
    (n : ℕ) (m : Word) (hm : s.1 ∉ side s m) :
    run L n m = run L n (join m (tick s.1)) +
      ((L.filter (hits s)).map fun a => (n:ℤ)*a.c*run L (n-1) (join m a.w)).sum := by
  let A := L.filter (hits s)
  let F := L.filter fun a => !(hits s a)
  have hp : (A ++ F).Perm L := List.filter_append_perm (hits s) L
  have hA : ∀ a ∈ A, hits s a = true := fun a ha => (List.mem_filter.mp ha).2
  have hF : ∀ a ∈ F, hits s a = false := fun a ha => by
    simpa using (List.mem_filter.mp ha).2
  have hf : balancedList F := fun a ha => hb a (List.mem_filter.mp ha).1
  simp_rw [← run_perm hp]
  rw [block_split s A F hA (fun a ha => hb a (hp.mem_iff.mp ha)),
    no_touch s F hf hF n m hm, block_skip s A F hA _ _ (by simp)]
  congr 1
  apply congrArg List.sum
  refine List.map_congr_left fun a ha => ?_
  rw [block_skip s A F hA _ _ (by rw [side_join]; exact List.mem_append.mpr (Or.inr (of_decide_eq_true (hA a ha))))]

end PlusFour
