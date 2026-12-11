import Std

/- Standalone statement sheet. The only import is Lean's standard library. -/
namespace FourMove

structure Steps where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def Steps.Has (s : Steps) (u : Nat) : Prop :=
  u = s.a ∨ u = s.b ∨ u = s.c ∨ u = s.d

def IsMex (v : Nat) (options : Nat → Prop) : Prop :=
  ¬options v ∧ ∀ k, k < v → options k

def Wall (s : Steps) (g : Nat → Nat) : Prop :=
  ∀ x, IsMex (g x) (fun k => ∃ u, s.Has u ∧ u ≤ x ∧ g (x-u) = k)

def Reverse (s : Steps) (g : Nat → Nat) (x r : Nat) : Prop :=
  IsMex r (fun k => ∃ u, s.Has u ∧ g (x+u) = k)

/-- The repeated entry fills a slot. Has denotes a set, and TripleClaim
    explicitly checks that its only members are 2, 4m+1, 4m+2. -/
def base (m : Nat) : Steps := ⟨2, 4*m+1, 4*m+2, 4*m+2⟩

def beforeBlock (m r : Nat) : Nat :=
  (if r % 4 < 2 then 0 else 1) + (if r % 2 = 0 ∨ r < 4*m then 0 else 2)

def before (m x : Nat) := beforeBlock m (x % (8*m+3))

def TripleClaim : Prop :=
  ∀ m : Nat, 1 ≤ m →
    let s := base m
    let g := before m
    (∀ u, s.Has u ↔ u = 2 ∨ u = 4*m+1 ∨ u = 4*m+2) ∧
    Wall s g ∧ (∀ f, Wall s f → f = g) ∧
    (∀ x, g (x+(8*m+3)) = g x) ∧ (∀ x, Reverse s g x (g x))

def moves (m t : Nat) : Steps := ⟨2, 4*m+1, 4*m+2, 4*(m+t)-1⟩
def period (m t : Nat) := 8*m + 4*t

/-- On 0 ≤ r < period this spells (0011)^m (0213)^t (2233)^m. -/
def block (m t r : Nat) : Nat :=
  (if r % 4 < 2 then 0 else 1) +
  (if r % 2 = 0 then (if r < 4*(m+t) then 0 else 2)
   else (if r < 4*m then 0 else 2))

def word (m t x : Nat) := block m t (x % period m t)

def hole (m t r : Nat) : Prop :=
  r % 4 = 3 ∧ 4*m ≤ r+1 ∧ r+1 < 4*(m+t)

def shifted (m t r : Nat) : Prop :=
  r % 4 = 1 ∧ 4*m ≤ r ∧ r < 4*(m+t)

def FamilyClaim : Prop :=
  ∀ m t : Nat, 1 ≤ t → t ≤ m →
    let s := moves m t
    let g := word m t
    let p := period m t
    0 < s.a ∧ s.a < s.b ∧ s.b < s.c ∧ s.c < s.d ∧ 0 < p ∧
    Wall s g ∧ (∀ f, Wall s f → f = g) ∧
    (∀ x, g (x+p) = g x) ∧
    (∀ d, 0 < d → (∀ x, g x = 0 ↔ g (x+d) = 0) → p ≤ d) ∧
    (∀ x r, Reverse s g x r ↔
      (hole m t (x%p) ∧ r = 0 ∧ g x ≠ 0) ∨
      (shifted m t (x%p) ∧ r = 1 ∧ g x = 2) ∨
      (¬hole m t (x%p) ∧ ¬shifted m t (x%p) ∧ r = g x)) ∧
    (∀ x, ¬(∀ u, s.Has u → g (x+u) = 0)) ∧
    (∀ x, s.d ≤ x → ¬(∀ u, s.Has u → g (x-u) = 0))

/-- Classify every new largest move, including moves that leave all values unchanged. -/
def enlarged (m d : Nat) : Steps := ⟨2, 4*m+1, 4*m+2, d⟩

def residue (m d : Nat) := (d - (4*m+3)) % (8*m+3)

def ExtensionClaim : Prop :=
  ∀ m d : Nat, 1 ≤ m → 4*m+2 < d →
    let s := enlarged m d
    let u := residue m d
    let p := if u%4 = 2 ∨ u = 8*m+1 then 8*m+3
             else d + (if u%4 = 1 then 4*m+2 else 4*m+1)
    ∃ g : Nat → Nat,
      Wall s g ∧ (∀ f, Wall s f → f = g) ∧ 0 < p ∧ (∀ x, g (x+p) = g x) ∧
      (∀ D, 0 < D → (∀ x, g x = 0 ↔ g (x+D) = 0) → p ≤ D) ∧
      (g = before m ↔ u%4 = 2 ∨ u = 8*m+1) ∧
      ((∀ x, Reverse s g x (g x)) ↔ u%4 ≠ 0) ∧
      ((∀ x, g x = 0 ↔ Reverse s g x 0) ↔ u%4 ≠ 0 ∨ u = 8*m)

/-- A nonzero position whose four successors are all nonzero. -/
def spurious (s : Steps) (g : Nat → Nat) (x : Nat) : Bool :=
  decide (g x ≠ 0 ∧ g (x+s.a) ≠ 0 ∧ g (x+s.b) ≠ 0 ∧ g (x+s.c) ≠ 0 ∧ g (x+s.d) ≠ 0)

def DamageClaim : Prop :=
  ∀ (m d : Nat) (g : Nat → Nat), 1 ≤ m → 4*m+2 < d → Wall (enlarged m d) g →
    let u := residue m d
    let p := if u%4 = 2 ∨ u = 8*m+1 then 8*m+3
             else d + (if u%4 = 1 then 4*m+2 else 4*m+1)
    let h := ((List.range p).filter (spurious (enlarged m d) g)).length
    h = (if u%4 = 0 then min (u/4+1) (2*m-u/4) else 0) ∧
    12*h ≤ p ∧ (12*h = p ↔ d+1 = 8*m)

/- We work on the periodic extension to the integers. Each shift is counted
   once as a move, even if two shifts coincide modulo p. -/
def zbit (x : Nat) : Nat := if x = 0 then 1 else 0

def plus (s : Steps) (g : Int → Nat) (x : Int) : Nat :=
  zbit (g (x+s.a)) + zbit (g (x+s.b)) + zbit (g (x+s.c)) + zbit (g (x+s.d))

def minus (s : Steps) (g : Int → Nat) (x : Int) : Nat :=
  zbit (g (x-s.a)) + zbit (g (x-s.b)) + zbit (g (x-s.c)) + zbit (g (x-s.d))

def Periodic {α : Type} (p : Nat) (f : Int → α) : Prop := ∀ x, f (x+p) = f x

def ZeroRule (s : Steps) (g : Int → Nat) : Prop :=
  ∀ x, g x = 0 ↔ minus s g x = 0

def total (p : Nat) (f : Int → Int) : Int :=
  ((List.range p).map (fun i : Nat => f i)).sum

def count (p : Nat) (f : Int → Nat) (j : Nat) : Int :=
  total p (fun x => if f x = j then 1 else 0)

def BalanceClaim : Prop :=
  ∀ (s : Steps) (g : Int → Nat) (p : Nat), 0 < p → Periodic p g → ZeroRule s g →
    let A := plus s g
    let B := minus s g
    let h := total p (fun x => if A x = 0 ∧ g x ≠ 0 then 1 else 0)
    let e := total p (fun x => if A x = 4 ∧ B x ≠ 4 then 1 else 0)
    (∀ x, B x = 4 → A x = 4) ∧
    (∀ x, g x = 0 → A x = 0) ∧
    count p B 3 - count p A 3 = h + 3*e ∧
    (count p B 3 = count p A 3 ↔ ∀ x, g x = 0 ↔ A x = 0)

end FourMove
