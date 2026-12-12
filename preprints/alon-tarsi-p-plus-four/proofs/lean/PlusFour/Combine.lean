import PlusFour.Wick
import PlusFour.Decode

/-!
# Summing contractions

Each Shift combines the number of genuine rows, the fourteen
ordinary exponents, and the signed multiplicity.
-/
set_option autoImplicit false
namespace PlusFour

def reduceOne (s : Shift) : Opt :=
  timesO (2^s.1.1) s.2 (wick 12 6 s.1.2)

def reduceAll : List Shift → Opt
  | [] => some []
  | s::ss => addO (reduceOne s) (reduceAll ss)

noncomputable def combined (L : List Shift) : Jet :=
  (L.map fun s => (s.2:Jet)* (T^s.1.1 * J s.1.2)).sum

lemma reduce_ok (L : List Shift) :
    OK (reduceAll L) (den^6 * combined L) := by
  induction L with
  | nil =>
    intro p hp
    simp [reduceAll] at hp
    simp [hp,combined]
  | cons s L ih =>
    have h := ok_add (ok_times (2^s.1.1) s.2 (wick_ok 12 6 s.1.2)) ih
    simp only [mono_pow,mono2] at h
    have he : combined (s::L) = (s.2:Jet)*(T^s.1.1 * J s.1.2) + combined L := by
      simp [combined]
    rw [he]
    convert h using 1
    · rfl
    · ring

lemma combined_eq {P : Sparse} {L : List Shift} (h : reduceAll L = some P) :
    combined L = poly P * core := by
  have hh := reduce_ok L P h
  rw [← clear_core] at hh
  apply (den_unit.pow 6).mul_left_cancel
  rw [← hh]
  ring

def withCoeff (L : Sparse) := reduceAll (L.map shortRead)

lemma from_chunks (L : List Sparse) (P : List Sparse)
    (h : L.map withCoeff = P.map some) :
    combined (L.flatten.map shortRead) = poly (Sparse.total P) * core := by
  have hs : ∀ (L : List Sparse), combined (L.flatten.map shortRead) =
      (L.map fun l => combined (l.map shortRead)).sum := by
    intro V
    induction V with
    | nil => simp [combined]
    | cons l V ih =>
      simp only [combined, List.flatten_cons,List.map_append,List.sum_append] at ih ⊢
      rw [ih,List.map_cons,List.sum_cons]
  rw [hs]
  induction L generalizing P with
  | nil =>
    cases P <;> simp_all [Sparse.total]
  | cons l L ih =>
    cases P with
    | nil => simp at h
    | cons p P =>
      simp only [List.map_cons,List.cons.injEq] at h
      rw [List.map_cons,List.sum_cons,Sparse.total,poly_plus,add_mul,
        combined_eq (show reduceAll _ = some p from h.1),ih _ h.2]

end PlusFour
