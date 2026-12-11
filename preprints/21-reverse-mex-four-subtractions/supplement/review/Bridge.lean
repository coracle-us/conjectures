import FourMove.Statements
/- Supplement to the blind review. No game theorems are imported.
   All checks below concern the meaning of the statements. -/
open FourMove
namespace Bridge
def copies (n : Nat) (l : List Nat) := (List.replicate n l).flatten

def literal3 (m : Nat) := copies m [0,0,1,1] ++ copies m [0,2,1,3] ++ [0,2,1]
def literal4 (m t : Nat) := copies m [0,0,1,1] ++ copies t [0,2,1,3] ++ copies m [2,2,3,3]

theorem copies_length (n : Nat) (l : List Nat) (hl : l.length = 4) :
    (copies n l).length = 4*n := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    change (l ++ copies n l).length = _
    rw [List.length_append, hl, ih]
    omega

theorem read_copies (l : List Nat) (hl : l.length = 4) (m i : Nat) (hi : i < 4*m) :
    (copies m l)[i]? = l[i%4]? := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    change (l ++ copies m l)[i]? = _
    by_cases h : i < 4
    · rw [List.getElem?_append_left (by omega), Nat.mod_eq_of_lt h]
    · rw [List.getElem?_append_right (by omega), hl, ih _ (by omega)]
      rw [← Nat.mod_eq_sub_mod (by omega : 4 ≤ i)]

theorem literal3_length (m : Nat) : (literal3 m).length = 8*m+3 := by
  unfold literal3
  rw [List.length_append, List.length_append, copies_length _ _ rfl,
      copies_length _ _ rfl, show [0,2,1].length = 3 from rfl]
  omega

theorem literal4_length (m t : Nat) : (literal4 m t).length = period m t := by
  unfold literal4 period
  rw [List.length_append, List.length_append, copies_length _ _ rfl,
      copies_length _ _ rfl, copies_length _ _ rfl]
  omega

theorem literal3_read (m x : Nat) :
    (literal3 m)[x%(literal3 m).length]? = some (before m x) := by
  rw [literal3_length]
  have hr := Nat.mod_lt x (show 0 < 8*m+3 by omega)
  unfold before literal3
  generalize x%(8*m+3) = i at *
  have hu : (copies m [0,0,1,1] ++ copies m [0,2,1,3]).length = 8*m := by
    rw [List.length_append, copies_length _ _ rfl, copies_length _ _ rfl]; omega
  by_cases h : i < 8*m
  · rw [List.getElem?_append_left (by omega)]
    have hw := copies_length m [0,0,1,1] rfl
    by_cases hx : i < 4*m
    · rw [List.getElem?_append_left (by omega), read_copies _ rfl _ _ hx]
      unfold beforeBlock
      have : i%4 = 0 ∨ i%4 = 1 ∨ i%4 = 2 ∨ i%4 = 3 := by omega
      rcases this with he|he|he|he <;> rw [he] <;> (repeat' split) <;> first | rfl | omega
    · rw [List.getElem?_append_right (by omega), hw, read_copies _ rfl _ _ (by omega),
        show (i-4*m)%4 = i%4 by omega]
      unfold beforeBlock
      have : i%4 = 0 ∨ i%4 = 1 ∨ i%4 = 2 ∨ i%4 = 3 := by omega
      rcases this with he|he|he|he <;> rw [he] <;> (repeat' split) <;> first | rfl | omega
  · rw [List.getElem?_append_right (by omega), hu]
    unfold beforeBlock
    have : i-8*m = 0 ∨ i-8*m = 1 ∨ i-8*m = 2 := by omega
    rcases this with he|he|he <;> rw [he] <;> (repeat' split) <;> first | rfl | omega

theorem literal4_read (m t x : Nat) (hm : 1 ≤ m) :
    (literal4 m t)[x%(literal4 m t).length]? = some (word m t x) := by
  rw [literal4_length]
  have hr := Nat.mod_lt x (show 0 < period m t from by unfold period; omega)
  unfold word literal4
  generalize x%(period m t) = i at *
  unfold period at hr
  have hu : (copies m [0,0,1,1] ++ copies t [0,2,1,3]).length = 4*(m+t) := by
    rw [List.length_append, copies_length _ _ rfl, copies_length _ _ rfl]; omega
  have hw := copies_length m [0,0,1,1] rfl
  have cases4 : i%4 = 0 ∨ i%4 = 1 ∨ i%4 = 2 ∨ i%4 = 3 := by omega
  by_cases h : i < 4*(m+t)
  · rw [List.getElem?_append_left (by omega)]
    by_cases hx : i < 4*m
    · rw [List.getElem?_append_left (by omega), read_copies _ rfl _ _ hx]
      unfold block
      rcases cases4 with he|he|he|he <;> rw [he] <;> (repeat' split) <;> first | rfl | omega
    · rw [List.getElem?_append_right (by omega), hw, read_copies _ rfl _ _ (by omega),
        show (i-4*m)%4 = i%4 by omega]
      unfold block
      rcases cases4 with he|he|he|he <;> rw [he] <;> (repeat' split) <;> first | rfl | omega
  · rw [List.getElem?_append_right (by omega), hu, read_copies _ rfl _ _ (by omega),
      show (i-4*(m+t))%4 = i%4 by omega]
    unfold block
    rcases cases4 with he|he|he|he <;> rw [he] <;> (repeat' split) <;> first | rfl | omega

/- The two numerical index tests have exactly the endpoints from II. -/
theorem h_index (m t r : Nat) (hm : 1 ≤ m) :
    hole m t r ↔ ∃ j, m ≤ j ∧ j < m+t ∧ r = 4*j-1 := by
  unfold hole
  constructor
  · intro h; exact ⟨(r+1)/4, by omega⟩
  · rintro ⟨j,h⟩; omega

theorem k_index (m t r : Nat) :
    shifted m t r ↔ ∃ j, m ≤ j ∧ j < m+t ∧ r = 4*j+1 := by
  unfold shifted
  constructor
  · intro h; exact ⟨r/4, by omega⟩
  · rintro ⟨j,h⟩; omega

/- Correct the placement of the witness in the prose proof of II. -/
theorem translated_zero (m t D : Nat) (ht : 1 ≤ t) (hD : 0 < D)
    (hu : D < 4*m) (hr : D%4 = 0) :
    word m t (4*m-3) = 0 ∧ word m t (4*m-3+D) = 2 := by
  unfold word period
  rw [Nat.mod_eq_of_lt (show 4*m-3 < 8*m+4*t by omega),
      Nat.mod_eq_of_lt (show 4*m-3+D < 8*m+4*t by omega)]
  unfold block
  grind

/- Use literal finite lists of moves. The incoming list is restricted before
   subtracting. Define mex as a least excluded value via a second predicate. -/
def missingMinimum (l : List Nat) (r : Nat) :=
  r ∉ l ∧ ∀ k, k ∉ l → r ≤ k

theorem least_missing {l : List Nat} {f : Nat → Prop} {r : Nat}
    (h : ∀ k, f k ↔ k ∈ l) : IsMex r f ↔ missingMinimum l r := by
  unfold IsMex missingMinimum
  constructor
  · rintro ⟨e,hk⟩
    refine ⟨fun a => e ((h r).mpr a), fun k hnk => ?_⟩
    exact Nat.le_of_not_gt (fun hlt => hnk ((h k).mp (hk k hlt)))
  · rintro ⟨e,hk⟩
    refine ⟨fun a => e ((h r).mp a), fun k hlt => (h k).mpr ?_⟩
    apply Classical.byContradiction
    intro hn
    exact Nat.not_le_of_gt hlt (hk k hn)

def asList (s : Steps) := [s.a,s.b,s.c,s.d]

theorem legal_list {s : Steps} {l : List Nat} (hl : ∀ u, s.Has u ↔ u ∈ l)
    (g : Nat → Nat) : Wall s g ↔
    ∀ x, missingMinimum (((l.filter (fun u => decide (u ≤ x))).map
      (fun u => g (x-u)))) (g x) := by
  apply forall_congr'
  intro x
  apply least_missing
  intro k
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, hl, and_assoc]

theorem reverse_list {s : Steps} {l : List Nat} (hl : ∀ u, s.Has u ↔ u ∈ l)
    (g : Nat → Nat) (x r : Nat) :
    Reverse s g x r ↔ missingMinimum (l.map (fun u => g (x+u))) r := by
  apply least_missing
  intro k
  simp only [List.mem_map, hl]

theorem three_steps (m : Nat) : ∀ u, (base m).Has u ↔ u ∈ [2, 4*m+1, 4*m+2] := by
  intro u; simp [base,Steps.Has]
theorem four_steps (s : Steps) : ∀ u, s.Has u ↔ u ∈ asList s := by
  intro u; simp [Steps.Has, asList]

/- The arithmetic in III and V uses ordinary subtractions on its domain. -/
theorem residue_guard (m d : Nat) (hd : 4*m+2 < d) :
    ((d-(4*m+3):Nat):Int) = (d:Int) - (4*(m:Int)+2) - 1 ∧
    residue m d < 8*m+3 ∧ residue m d / 4 ≤ 2*m ∧
    (residue m d % 4 = 0 → residue m d = 4*(residue m d / 4)) ∧
    (d+1 = 8*m ↔ d = 8*m-1) := by
  have hu : residue m d < 8*m+3 := Nat.mod_lt _ (by omega)
  omega

theorem branches (m d u : Nat) :
    let p := if u%4 = 2 ∨ u = 8*m+1 then 8*m+3
             else d + (if u%4 = 1 then 4*m+2 else 4*m+1)
    ((u%4 = 2 ∨ u = 8*m+1) → p = 8*m+3) ∧
    (u%4 = 1 ∧ u ≠ 8*m+1 → p = d + (4*m+2)) ∧
    ((u%4 = 0 ∨ u%4 = 3) → p = d + (4*m+1)) ∧
    ((u%4 = 2 ∨ u = 8*m+1) ∨ (u%4 = 1 ∧ u ≠ 8*m+1) ∨ (u%4 = 0 ∨ u%4 = 3)) := by
  dsimp only
  split <;> (repeat' split) <;> omega

/- IV counts move indices, retaining equal entries of the list. -/
theorem indexed (g : Int → Nat) (s : Steps) (x : Int) :
    plus s g x = ((asList s).filter (fun u : Nat => decide (g (x+u) = 0))).length ∧
    minus s g x = ((asList s).filter (fun u : Nat => decide (g (x-u) = 0))).length := by
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  simp only [asList, plus, minus, zbit, List.countP_cons, List.countP_nil, decide_eq_true_eq]
  omega

theorem count_total (l : List Nat) (f : Nat → Prop) [DecidablePred f] :
    (l.map (fun i => if f i then (1:Int) else 0)).sum =
      ((l.filter (fun i => decide (f i))).length : Int) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : f x <;> simp [hx, ih] <;> omega

theorem indexed_count (p j : Nat) (f : Int → Nat) :
    count p f j = (((List.range p).filter (fun i : Nat => decide (f i = j))).length : Int) :=
  count_total (List.range p) (fun i : Nat => f i = j)

/- V counts the failure of the zero direction, even off a game cycle. -/
theorem false_zero (s : Steps) (g : Nat → Nat) (x : Nat) :
    spurious s g x = true ↔ g x ≠ 0 ∧ Reverse s g x 0 := by
  rw [reverse_list (four_steps s)]
  simp [spurious, missingMinimum, asList]
  grind

/- Rule out a vacuous graph of reverse mex in claim II. -/
theorem reverse_total (s : Steps) (g : Nat → Nat) (x : Nat) :
    ∃ r, ∀ k, Reverse s g x k ↔ k = r := by
  let l := (asList s).map (fun u => g (x+u))
  have exists_below (n : Nat) : n ∉ l → ∃ r, missingMinimum l r := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases h : ∃ j, j < n ∧ j ∉ l
      · obtain ⟨j,hj,hk⟩ := h
        exact ih j hj hk
      · exact ⟨n,hn,fun k hk => Nat.le_of_not_gt (fun hlt => h ⟨k,hlt,hk⟩)⟩
  have out : g (x+s.a)+g (x+s.b)+g (x+s.c)+g (x+s.d)+1 ∉ l := by
    simp [l,asList]
    omega
  obtain ⟨r,hr⟩ := exists_below _ out
  refine ⟨r,fun k => ?_⟩
  rw [reverse_list (four_steps s)]
  change missingMinimum l k ↔ k = r
  exact ⟨fun hk => Nat.le_antisymm (hk.2 r hr.1) (hr.2 k hk.1), fun h => h.symm ▸ hr⟩

theorem graph_check (m t x : Nat) (s : Steps) (g : Nat → Nat) (v : Nat)
    (hv : ∀ k, Reverse s g x k ↔ k = v) :
    let r := x % period m t
    let H := hole m t r
    let K := shifted m t r
    (∀ k, Reverse s g x k ↔ (H ∧ k = 0 ∧ g x ≠ 0) ∨ (K ∧ k = 1 ∧ g x = 2) ∨
       (¬H ∧ ¬K ∧ k = g x)) ↔
    ((H → g x ≠ 0 ∧ v = 0) ∧ (K → g x = 2 ∧ v = 1) ∧ (¬H ∧ ¬K → v = g x)) := by
  have hd : ¬ (hole m t (x % period m t) ∧ shifted m t (x % period m t)) := by
    unfold hole shifted
    omega
  dsimp only
  simp only [hv]
  constructor
  · intro h
    have hs := (h v).mp rfl
    grind
  · intro h k; grind

end Bridge
