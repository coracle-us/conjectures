import PlusFour.Canonical
import PlusFour.Sparse

/-!
# Compiling an exact-cover tree into a sparse sum

The odd degree d means that there are n descending d ways to place
the indicated real rows. The table for any state is valid at every
order and for every initial ordinary exponent.
-/
set_option autoImplicit false
namespace PlusFour

def encodeMon (d : ℕ) (e : Expo) : ℕ :=
  2^d *
  (3^e.1.1 * 5^e.1.2.1.1 * 7^e.1.2.1.2 * 11^e.1.2.2.1.1 *
   13^e.1.2.2.1.2 * 17^e.1.2.2.2.1 * 19^e.1.2.2.2.2) *
  (23^e.2.1 * 29^e.2.2.1.1 * 31^e.2.2.1.2 * 37^e.2.2.2.1.1 *
   41^e.2.2.2.1.2 * 43^e.2.2.2.2.1 * 47^e.2.2.2.2.2)

lemma encode_add (d j : ℕ) (e v : Expo) :
    encodeMon (d+j) (e+v) = encodeMon d e * encodeMon j v := by
  simp only [encodeMon, Prod.fst_add, Prod.snd_add, pow_add]
  ac_rfl

abbrev Tile := ℕ × Atom
abbrev Ticket := Term × State

def choices (s : State) (i : Slot) : List Tile :=
  (((0, ⟨1,tick i.1⟩) : Tile) ::
    (rows.filter (hits i)).map (fun a => (1,a))).filter fun t => live s t.2

def ticket (s : State) (t : Tile) : Ticket :=
  let r := fill s t.2
  ((encodeMon t.1 t.2.w.e, t.2.c * weight r * weight (canonical r)),canonical r)

def links (s : State) (i : Slot) : List Ticket := (choices s i).map (ticket s)

def price (s : State) (n : ℕ) (e : Expo) (t : Tile) : ℤ :=
  (n.descFactorial t.1 : ℤ) * t.2.c *
    run rows (n-t.1) (join (prefixW s e) t.2.w)

theorem run_choices (s : State) (i : Slot) (hi : i.1 ∉ side i (prefixW s 0))
    (n : ℕ) (e : Expo) :
    run rows n (prefixW s e) = ((choices s i).map (price s n e)).sum := by
  have hi' : i.1 ∉ side i (prefixW s e) := hi
  have prune (L : List Tile) :
      ((L.filter fun t => live s t.2).map (price s n e)).sum = (L.map (price s n e)).sum := by
    induction L with
    | nil => rfl
    | cons t L ih =>
      cases h : live s t.2 with
      | false =>
        simp only [List.filter_cons, h, Bool.false_eq_true, ite_false, ih,
          List.map_cons, List.sum_cons]
        rw [price,kill _ _ h,mul_zero,zero_add]
      | true => simp [h,ih]
  rw [pivot i rows rows_balanced n (prefixW s e) hi', choices, prune]
  simp [List.map_map,price,Function.comp_def]

def Compiles (s : State) (P : Sparse) : Prop :=
  ∀ (n : ℕ) (e : Expo) (f : ℕ → ℤ) (u : ℤ),
    (∀ (d : ℕ) (v : Expo), f (encodeMon d v) =
      u * (n.descFactorial d : ℤ) * freeRun (n-d) (e+v)) →
    Sparse.val f P = u * run rows n (prefixW s e)

lemma df_add (n a b : ℕ) :
    n.descFactorial (a+b) = n.descFactorial a * (n-a).descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.descFactorial_succ, ih, Nat.descFactorial_succ, Nat.sub_sub,
      mul_left_comm]

theorem compile_end (s : State) (hc : ∀ a ∈ Rrows, live s a = false)
    (hs : ferm s.1 s.2 = 1) : Compiles s [(1,1)] := by
  intro n e f u hf
  have h := hf 0 0
  rw [show encodeMon 0 0 = 1 by decide] at h
  simp [h,done_state s hc,hs]

theorem compile_tile (s : State) (t : Tile) (P : Sparse)
    (hp : Compiles (ticket s t).2 P)
    (n : ℕ) (e : Expo) (f : ℕ → ℤ) (u : ℤ)
    (hf : ∀ (d : ℕ) (v : Expo), f (encodeMon d v) =
      u * (n.descFactorial d : ℤ) * freeRun (n-d) (e+v)) :
    Sparse.val f (Sparse.shift (ticket s t).1 P) = u * price s n e t := by
  have h := hp (n-t.1) (e+t.2.w.e) (fun k => f ((ticket s t).1.1 * k))
    (u * n.descFactorial t.1) (by
      intro d v
      simp only [ticket, ← encode_add, hf, df_add, Nat.cast_mul, Nat.sub_sub, add_assoc, mul_assoc])
  rw [Sparse.val_shift,h,price]
  change _ = u * (_ * run rows _ (prefixW (fill s t.2) (e + t.2.w.e)))
  rw [normalize (fill s t.2)]
  simp only [ticket,Int.cast_id]
  ring

def compileSum : List Ticket → List Sparse → Sparse
  | t::ts, P::ps => Sparse.plus (Sparse.shift t.1 P) (compileSum ts ps)
  | _, _ => []

inductive Certified : List Ticket → List Sparse → Prop
  | nil : Certified [] []
  | cons {t : Ticket} {P : Sparse} {ts : List Ticket} {ps : List Sparse}
      (h : Compiles t.2 P) (hs : Certified ts ps) : Certified (t::ts) (P::ps)

theorem compile_node {s : State} {i : Slot} {P : Sparse}
    {L : List Ticket} {ps : List Sparse}
    (hi : i.1 ∉ side i (prefixW s 0)) (hl : links s i = L)
    (hc : Certified L ps) (he : compileSum L ps = P) : Compiles s P := by
  subst L P
  intro n e f u hf
  rw [run_choices s i hi]
  suffices h : ∀ (ts : List Tile) (qs : List Sparse), Certified (ts.map (ticket s)) qs →
      Sparse.val f (compileSum (ts.map (ticket s)) qs) = u * (ts.map (price s n e)).sum from
    h _ _ hc
  intro ts
  induction ts with
  | nil => intro qs h; cases h; simp [compileSum]
  | cons t ts ih =>
    intro qs hs
    simp only [List.map_cons] at hs
    cases hs with
    | cons hp hps =>
      simp only [List.map_cons,compileSum,Sparse.val_plus,compile_tile s t _ hp n e f u hf,
        ih _ hps,List.sum_cons,mul_add]

end PlusFour
