import FourMove.Statements
namespace FourMove
namespace Extra

def b (m : Nat) := 4*m+1
def c (m : Nat) := 4*m+2
def L (m : Nat) := 8*m+3
def anchor (m u : Nat) := c m + 1 + u
def v (m u : Nat) := if u%4 = 1 then c m else b m

def tail (m u i : Nat) : Nat :=
  if u%4 = 0 then
    if i%4 = 0 ∨ i%4 = 3 then 3 else 2
  else if u%4 = 1 then
    if i%4 = 0 then 2 else if i%4 = 2 then 3
    else if anchor m u + i < L m then (if i%4 = 1 then 2 else 3)
    else (if i%4 = 1 then 1 else 0)
  else
    if i%4 = 1 then 3 else if i%4 = 3 then 2
    else if anchor m u + i < 12*m+3 then (if i%4 = 0 then 1 else 0)
    else (if i%4 = 0 then 3 else 2)

def once (m y : Nat) := beforeBlock m (if y < L m then y else y-L m)

-- At signed distance j-c from the new largest move. Only 0 ≤ j < 2c+v is used.
def near (m u j : Nat) : Nat :=
  if j < c m then once m (1+u+j)
  else if j < c m + v m u then tail m u (j-c m)
  else beforeBlock m (j-(c m+v m u))

def fourth (m u i : Nat) (lifted : Bool) : Nat :=
  if 1+u+i < v m u then
    if lifted then beforeBlock m (1+u+i+L m-v m u)
    else tail m u (1+u+i)
  else once m (1+u+i-v m u)

def pred (m u i : Nat) : Nat :=
  if u%4 = 0 ∧ (1+u+i)%4 = 3 ∧ 4*m ≤ 1+u+i+1 ∧ 1+u+i ≤ 8*m-1 ∧
    u+3 ≤ 1+u+i ∧ i+4 ≤ c m then 0
  else if u%4 = 0 ∧ (1+u+i)%4 = 1 ∧ 4*m+1 ≤ 1+u+i ∧ 1+u+i ≤ 8*m+1 ∧
    u+5 ≤ 1+u+i ∧ i+2 ≤ c m then 1
  else if u%4 = 0 ∧ 4*m < u ∧ i+2 = c m + v m u then 2
  else near m u i

set_option maxHeartbeats 2000000 in
theorem tail_mex0 (m u i : Nat) (hm : 1 ≤ m) (hu : u < L m)
    (hi : i < v m u) (he : u%4 = 0) :
    IsMex (tail m u i) (fun k =>
      near m u (c m + i - 2) = k ∨ near m u (i+1) = k ∨
      near m u i = k ∨ beforeBlock m i = k) := by
  unfold IsMex near once tail anchor v b c L beforeBlock at *
  simp only [he, if_true, Nat.zero_ne_one, if_false] at hi ⊢
  grind (splits := 90)

set_option maxHeartbeats 3000000 in
theorem rev_mex0 (m u i : Nat) (lifted : Bool) (hm : 1 ≤ m) (hu : u < L m)
    (hi : i < c m + v m u) (he : u%4 = 0) :
    IsMex (pred m u i) (fun k =>
      near m u (i+2) = k ∨ near m u (i+b m) = k ∨
      near m u (i+c m) = k ∨ fourth m u i lifted = k) := by
  unfold IsMex pred fourth near once tail anchor v b c L beforeBlock at *
  simp only [he, if_true, Nat.zero_ne_one, if_false, true_and] at hi ⊢
  grind (splits := 110)

set_option maxHeartbeats 2000000 in
theorem tail_mex1 (m u i : Nat) (hm : 1 ≤ m) (hu : u < L m)
    (hi : i < v m u) (he : u%4 = 1) :
    IsMex (tail m u i) (fun k =>
      near m u (c m + i - 2) = k ∨ near m u (i+1) = k ∨
      near m u i = k ∨ beforeBlock m i = k) := by
  unfold IsMex near once tail anchor v b c L beforeBlock at *
  simp [he] at hi ⊢
  grind (splits := 90)

set_option maxHeartbeats 3000000 in
theorem rev_mex1 (m u i : Nat) (lifted : Bool) (hm : 1 ≤ m) (hu : u < L m)
    (hi : i < c m + v m u) (he : u%4 = 1) :
    IsMex (pred m u i) (fun k =>
      near m u (i+2) = k ∨ near m u (i+b m) = k ∨
      near m u (i+c m) = k ∨ fourth m u i lifted = k) := by
  unfold IsMex pred fourth near once tail anchor v b c L beforeBlock at *
  simp [he] at hi ⊢
  grind (splits := 110)

set_option maxHeartbeats 2000000 in
theorem tail_mex3 (m u i : Nat) (hm : 1 ≤ m) (hu : u < L m)
    (hi : i < v m u) (he : u%4 = 3) :
    IsMex (tail m u i) (fun k =>
      near m u (c m + i - 2) = k ∨ near m u (i+1) = k ∨
      near m u i = k ∨ beforeBlock m i = k) := by
  unfold IsMex near once tail anchor v b c L beforeBlock at *
  simp [he] at hi ⊢
  grind (splits := 90)

set_option maxHeartbeats 3000000 in
theorem rev_mex3 (m u i : Nat) (lifted : Bool) (hm : 1 ≤ m) (hu : u < L m)
    (hi : i < c m + v m u) (he : u%4 = 3) :
    IsMex (pred m u i) (fun k =>
      near m u (i+2) = k ∨ near m u (i+b m) = k ∨
      near m u (i+c m) = k ∨ fourth m u i lifted = k) := by
  unfold IsMex pred fourth near once tail anchor v b c L beforeBlock at *
  simp [he] at hi ⊢
  grind (splits := 110)

theorem tail_mex (m u i : Nat) (hm : 1 ≤ m) (hu : u < L m)
    (hi : i < v m u) (he : u%4 ≠ 2) :
    IsMex (tail m u i) (fun k =>
      near m u (c m + i - 2) = k ∨ near m u (i+1) = k ∨
      near m u i = k ∨ beforeBlock m i = k) := by
  rcases (show u%4 = 0 ∨ u%4 = 1 ∨ u%4 = 3 by omega) with h | h | h
  · exact tail_mex0 m u i hm hu hi h
  · exact tail_mex1 m u i hm hu hi h
  · exact tail_mex3 m u i hm hu hi h

theorem rev_mex (m u i : Nat) (lifted : Bool) (hm : 1 ≤ m) (hu : u < L m)
    (hi : i < c m + v m u) (he : u%4 ≠ 2) :
    IsMex (pred m u i) (fun k =>
      near m u (i+2) = k ∨ near m u (i+b m) = k ∨
      near m u (i+c m) = k ∨ fourth m u i lifted = k) := by
  rcases (show u%4 = 0 ∨ u%4 = 1 ∨ u%4 = 3 by omega) with h | h | h
  · exact rev_mex0 m u i lifted hm hu hi h
  · exact rev_mex1 m u i lifted hm hu hi h
  · exact rev_mex3 m u i lifted hm hu hi h

/- A short move crossing the left end of the candidate period lands in its
   tail, except possibly for the single letter immediately before it. -/
theorem wrap_short (m u x s : Nat) (hm : 1 ≤ m) (hu : u < L m) (he : u%4 ≠ 2)
    (hs : s = 2 ∨ s = b m ∨ s = c m) (hx : x < s) :
    beforeBlock m x ≠
      (if x + v m u < s then once m (anchor m u - 1) else tail m u (x + v m u - s)) := by
  unfold once tail anchor v b c L beforeBlock at *
  grind (splits := 60)

theorem redundant (m u r : Nat) (_hm : 1 ≤ m) (hu : u < L m)
    (hr : r < L m) (he : u%4 = 2) :
    beforeBlock m r ≠ once m (if anchor m u < L m then r+anchor m u else r+(anchor m u-L m)) := by
  unfold once anchor c L beforeBlock at *
  grind (splits := 60)

theorem good_pred (m u i : Nat) (he : u%4 ≠ 0) :
    pred m u i = near m u i := by simp [pred, he]

theorem last_pred (m u i : Nat) (hm : 1 ≤ m) (hu : u = 8*m)
    (hi : i < c m + v m u) :
    pred m u i = 0 ↔ near m u i = 0 := by
  unfold pred near once tail anchor v b c L beforeBlock at *
  grind (splits := 80)

theorem some_bad (m u : Nat) (hm : 1 ≤ m) (hu : u < 8*m) (he : u%4 = 0) :
    ∃ i, i < c m + v m u ∧ pred m u i = 0 ∧ near m u i ≠ 0 := by
  refine ⟨if u < 4*m then 4*m - 2 - u else 2, ?_⟩
  unfold pred near once tail anchor v b c L beforeBlock at *
  grind (splits := 80)

theorem last_bad (m u : Nat) (hm : 1 ≤ m) (hu : u = 8*m) :
    ∃ i, i < c m + v m u ∧ pred m u i ≠ near m u i := by
  refine ⟨c m + v m u - 2, ?_⟩
  unfold pred near once tail anchor v b c L beforeBlock at *
  grind (splits := 80)

end Extra
end FourMove
