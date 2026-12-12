import PlusFour.Pivot

/-!
# Canonical states for exact cover

A state stores the lists of occupied left and right slots. Sorting
changes the value only by the two inversion signs. Exponents on the
ordinary variables are independent of the state.
-/

set_option autoImplicit false
namespace PlusFour
open AlonTarsiOrders

abbrev State := List ℕ × List ℕ

def prefixW (s : State) (e : Expo) : Word := ⟨s.1,s.2,e⟩
def weight (s : State) : ℤ := (-1:ℤ)^(invCount s.1 + invCount s.2)
def canonical (s : State) : State :=
  (List.insertionSort (· ≤ ·) s.1, List.insertionSort (· ≤ ·) s.2)

lemma cross_perm {l r : List ℕ} (h : l.Perm r) (v : List ℕ) :
    crossCount l v = crossCount r v := (h.map (fun a => v.countP (fun b => decide (b < a)))).sum_eq

lemma ferm_perm {s t : State} (hl : s.1.Perm t.1) (hr : s.2.Perm t.2) (v : Word) :
    weight s * ferm (s.1 ++ v.l) (s.2 ++ v.r) =
      weight t * ferm (t.1 ++ v.l) (t.2 ++ v.r) := by
  have hp := hl.append_right v.l
  have hq := hr.append_right v.r
  have hi : (s.1 ++ v.l).Nodup ∧ (s.1 ++ v.l).Perm (s.2 ++ v.r) ↔
      (t.1 ++ v.l).Nodup ∧ (t.1 ++ v.l).Perm (t.2 ++ v.r) :=
    and_congr hp.nodup_iff
      ⟨fun h => hp.symm.trans (h.trans hq), fun h => hp.trans (h.trans hq.symm)⟩
  simp only [ferm, hi]
  split
  · simp only [weight, invCount_append, cross_perm hl, cross_perm hr, ← pow_add]
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (invCount t.1 + invCount t.2 + _)]
    congr 1
    omega
  · simp

theorem state_perm {s t : State} (hl : s.1.Perm t.1) (hr : s.2.Perm t.2)
    (L : List Atom) (n : ℕ) (v : Word) :
    weight s * run L n (join (prefixW s 0) v) =
      weight t * run L n (join (prefixW t 0) v) := by
  induction n generalizing v with
  | zero =>
    simp only [run, value, join, prefixW, ← mul_assoc, ferm_perm hl hr]
  | succ n ih =>
    rw [run, run, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
    apply congrArg List.sum
    refine List.map_congr_left fun a _ => ?_
    rw [join_assoc, join_assoc, mul_left_comm, ih, mul_left_comm]

theorem normalize (s : State) (e : Expo) (L : List Atom) (n : ℕ) :
    run L n (prefixW s e) =
      weight s * weight (canonical s) * run L n (prefixW (canonical s) e) := by
  have hl : s.1.Perm (canonical s).1 := (List.perm_insertionSort _ _).symm
  have hr : s.2.Perm (canonical s).2 := (List.perm_insertionSort _ _).symm
  have h := state_perm hl hr L n (prefixW ([],[]) e)
  have he (t : State) : join (prefixW t 0) (prefixW ([],[]) e) = prefixW t e := by
    simp [prefixW,join]
  rw [he,he] at h
  rw [mul_assoc, ← h, ← mul_assoc, weight, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]

def rows : List Atom := Rrows ++ Hrows

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
theorem rows_balanced : balancedList rows := by decide +kernel

def freeRun (n : ℕ) (e : Expo) : ℤ := run Hrows n (prefixW ([],[]) e)

def live (s : State) (a : Atom) : Bool :=
  decide ((s.1 ++ a.w.l).Nodup ∧ (s.2 ++ a.w.r).Nodup)

def fill (s : State) (a : Atom) : State := (s.1 ++ a.w.l, s.2 ++ a.w.r)

lemma kill (s : State) (a : Atom) (h : live s a = false) (n : ℕ) (e : Expo) :
    run rows n (join (prefixW s e) a.w) = 0 := by
  apply run_repeat
  simp only [live, decide_eq_false_iff_not] at h
  exact not_and_or.mp h

theorem done_state (s : State) (hc : ∀ a ∈ Rrows, live s a = false)
    (n : ℕ) (e : Expo) :
    run rows n (prefixW s e) = ferm s.1 s.2 * freeRun n e := by
  have he : ∀ a ∈ Hrows, a.w.l = [] ∧ a.w.r = [] := by
    intro a ha
    simpa [high] using (List.mem_filter.mp ha).2
  unfold freeRun
  induction n generalizing e with
  | zero => simp only [run, value, prefixW, show ferm [] [] = 1 by decide, one_mul]
  | succ n ih =>
    rw [run, run, rows, List.map_append, List.sum_append, ← rows]
    have hz (f : Atom → ℤ)
        (hf : ∀ a ∈ Rrows, f a = a.c * run rows n (join (prefixW s e) a.w)) :
        (Rrows.map f).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      rw [hf a ha,kill s a (hc a ha),mul_zero]
    rw [hz _ (fun _ _ => rfl),zero_add, ← List.sum_map_mul_left]
    apply congrArg List.sum
    refine List.map_congr_left fun a ha => ?_
    have hj (t : State) : join (prefixW t e) a.w = prefixW t (e+a.w.e) := by
      simp [prefixW, join, (he a ha).1, (he a ha).2]
    rw [hj, hj, mul_left_comm]
    exact congrArg (a.c * ·) (ih _)

end PlusFour
