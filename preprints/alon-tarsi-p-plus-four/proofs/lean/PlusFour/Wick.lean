import PlusFour.Seed
import PlusFour.CodeJet

/-!
# A checked sparse evaluator for the ordinary contraction

`wick m d e` attempts to express den^d J(e) as a polynomial times
J(0). An unsuccessful recursion or insufficient denominator budget
returns none. Every successful evaluation has an unconditional proof.
-/
set_option autoImplicit false
namespace PlusFour

abbrev Opt := Option Sparse

def addO : Opt → Opt → Opt
  | some P, some Q => some (Sparse.plus P Q)
  | _, _ => none

def timesO (k : ℕ) (a : ℤ) (P : Opt) : Opt :=
  if a = 0 then some [] else P.map (Sparse.shift (k,a))

def OK (P : Opt) (f : Jet) : Prop := ∀ p, P = some p → poly p * J 0 = f

lemma ok_add {A B : Opt} {f g : Jet} (ha : OK A f) (hb : OK B g) :
    OK (addO A B) (f + g) := by
  intro p hp
  cases A <;> cases B <;> simp [addO] at hp
  subst p
  rw [poly_plus, add_mul,ha _ rfl,hb _ rfl]

lemma ok_times {P : Opt} {f : Jet} (k : ℕ) (a : ℤ) (hp : OK P f) :
    OK (timesO k a P) ((a:Jet)*mono k*f) := by
  intro p h
  by_cases ha : a = 0
  · simp [timesO,ha] at h
    simp [h,ha]
  cases P with
  | none => simp [timesO,ha] at h
  | some q =>
    simp [timesO,ha] at h
    rw [← h,poly_shift,mul_assoc _ (poly q),hp _ rfl]

def dip (f : Expo → Opt) (p : Var) (e : Expo) : Opt :=
  timesO 1 ↑(power p e) (f (e - unitE p))

lemma ok_dip {f : Expo → Opt} {d : ℕ} (hf : ∀ e, OK (f e) (den^d * J e))
    (p : Var) (e : Expo) : OK (dip f p e) (den^d * down p e) := by
  unfold dip down
  have h := ok_times 1 (power p e) (hf (e-unitE p))
  simpa [mul_left_comm] using h

def linearStep (f : Expo → Opt) (p : Var) (w : Expo) : Opt :=
  if p.1 then
    addO (dip f (left 0) w) (timesO 3 6 (f w))
  else
    addO (dip f (right 0) w) (timesO 5 1 (f w))

def pairedStep (f : Expo → Opt) (p : Var) (w : Expo) : Opt :=
  if p.1 then
    addO (timesO 7 1 (dip f (left p.2) w))
      (timesO 3 (-phase p.2) (dip f (right (mate p.2)) w))
  else
    addO (timesO 7 1 (dip f (right p.2) w))
      (timesO 5 (phase p.2) (dip f (left (mate p.2)) w))

lemma ok_linear {f : Expo → Opt} {d : ℕ} (hf : ∀ e, OK (f e) (den^d * J e))
    (p : Var) (h : p.2 = 0) (w : Expo) :
    OK (linearStep f p w) (den^d * J (w+unitE p)) := by
  rcases p with ⟨b,i⟩
  change i = 0 at h
  subst i
  cases b
  · have g := ok_add (ok_dip hf (right 0) w) (ok_times 5 1 (hf w))
    change OK _ (den^d * J (w+Y 0))
    rw [J_x,mul_add]
    simpa [linearStep,mul_left_comm] using g
  · have g := ok_add (ok_dip hf (left 0) w) (ok_times 3 6 (hf w))
    change OK _ (den^d * J (w+Z 0))
    rw [J_z,mul_add,mul_left_comm (den^d) (6*S)]
    simpa [linearStep] using g

lemma ok_paired {f : Expo → Opt} {d : ℕ} (hf : ∀ e, OK (f e) (den^d * J e))
    (p : Var) (h : p.2 ≠ 0) (w : Expo) :
    OK (pairedStep f p w) (den^(d+1) * J (w+unitE p)) := by
  rcases p with ⟨b,i⟩
  change i ≠ 0 at h
  rw [pow_succ,mul_assoc]
  cases b
  · have g := ok_add (ok_times 7 1 (ok_dip hf (right i) w))
      (ok_times 5 (phase i) (ok_dip hf (left (mate i)) w))
    change OK _ (den^d * (den * J (w+Y i)))
    rw [J_Y w i h]
    simp only [mono5,mono7,Int.cast_one,one_mul] at g
    convert g using 1
    · rfl
    · ring
  · have g := ok_add (ok_times 7 1 (ok_dip hf (left i) w))
      (ok_times 3 (-phase i) (ok_dip hf (right (mate i)) w))
    change OK _ (den^d * (den * J (w+Z i)))
    rw [J_Z w i h]
    simp only [mono3,mono7,Int.cast_one,Int.cast_neg,one_mul] at g
    convert g using 1
    · rfl
    · ring

def firstVar (e : Expo) : Var :=
  ([left 1,left 2,left 3,left 4,left 5,left 6,left 0,
    right 1,right 2,right 3,right 4,right 5,right 6,right 0].find?
    (fun p => decide (0 < power p e))).getD (left 0)

def wick : ℕ → ℕ → Expo → Opt
  | 0,d,e => if e = 0 then some [(11^d,1)] else none
  | n+1,d,e =>
    if e = 0 then some [(11^d,1)] else
    let p := firstVar e
    if 0 < power p e then
      let w := e - unitE p
      if p.2 = 0 then linearStep (wick n d) p w
      else if d = 0 then none else pairedStep (wick n (d-1)) p w
    else none

lemma ok_unit (d : ℕ) : OK (some [(11^d,1)]) (den^d * J 0) := by
  intro p hp
  cases hp
  simp

lemma ok_none (g : Jet) : OK none g := by intro p h; cases h

theorem wick_ok (n d : ℕ) (e : Expo) :
    OK (wick n d e) (den^d * J e) := by
  induction n generalizing d e with
  | zero =>
    rw [wick]
    split
    · subst e; exact ok_unit d
    · exact ok_none _
  | succ n ih =>
    rw [wick]
    split
    · subst e; exact ok_unit d
    · dsimp only
      split
      next hp =>
        split
        next h =>
          have hh := ok_linear (ih d) (firstVar e) h (e-unitE (firstVar e))
          rw [restore _ _ hp] at hh
          exact hh
        next h =>
          split
          · exact ok_none _
          next hd =>
            have hh := ok_paired (ih (d-1)) (firstVar e) h (e-unitE (firstVar e))
            rw [restore _ _ hp,Nat.sub_add_cancel (by omega : 1 ≤ d)] at hh
            exact hh
      · exact ok_none _

end PlusFour
