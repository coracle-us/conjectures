import FourMove.Damage

/- After the blind reports were saved, compare the mathematics referee's
   restart conventions for III and the locations in V against the exact
   definitions in the frozen proof sources. -/
namespace Phase
open FourMove.Extra

def digits (a b c d i : Nat) : Nat :=
  if i%4 = 0 then a else if i%4 = 1 then b else if i%4 = 2 then c else d

def referee (m u i : Nat) : Nat :=
  let t := u/4
  if u%4 = 0 then digits 3 2 2 3 i
  else if u%4 = 1 then
    if t < m then
      let cut := 4*(m-t)-1
      if i < cut then digits 2 2 3 3 i else digits 0 2 1 3 (i-cut)
    else digits 2 1 3 0 i
  else
    if t < m then digits 1 3 0 2 i
    else
      let cut := 4*(2*m-t)-2
      if i < cut then digits 1 3 0 2 i else digits 2 2 3 3 (i-cut)

theorem same_tail (m u i : Nat) (_hm : 1 ≤ m) (hu : u < L m)
    (h2 : u%4 ≠ 2) (_hstable : u ≠ 8*m+1) (hi : i < v m u) :
    referee m u i = tail m u i := by
  unfold referee digits tail anchor v b c L at *
  grind (splits := 100)

theorem same_locations (m t d k : Nat) (hm : 1 ≤ m) (ht : t ≤ 2*m)
    (hd : d = 4*m+3+4*t+k*L m) :
    let n := number m (4*t)
    let f := d-c m + start m (4*t)
    (t < m → n = t+1 ∧ f = k*L m + (4*m-1) ∧ f+4*(n-1) = k*L m + (4*m-1+4*t)) ∧
    (m ≤ t ∧ t < 2*m → n = 2*m-t ∧ f = k*L m + (4*t+3) ∧
      f+4*(n-1) = k*L m + (8*m-1)) ∧
    (t = 2*m → n = 0) := by
  dsimp only [number, start, c]
  omega

#print axioms same_tail
#print axioms same_locations
end Phase
