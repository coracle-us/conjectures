import PlusFour.Moments

/-!
# Independent rows

We now have a finite sum of weighted shifts. The order of the lists of
free odd blocks retains the two Koszul signs.
-/

set_option autoImplicit false
namespace PlusFour
open Finset Equiv AlonTarsiOrders
variable {N : ℕ}

abbrev Expo := Seven × Seven

structure Word where
  l : List ℕ
  r : List ℕ
  e : Expo
  deriving DecidableEq, Repr

def vacuum : Word := ⟨[], [], 0⟩
def join (a b : Word) : Word := ⟨a.l ++ b.l, a.r ++ b.r, a.e + b.e⟩
@[simp] theorem join_vac (a : Word) : join a vacuum = a := by simp [join, vacuum]
@[simp] theorem vac_join (a : Word) : join vacuum a = a := by simp [join, vacuum]
theorem join_assoc (a b c : Word) : join (join a b) c = join a (join b c) := by
  simp [join, add_assoc]

def ferm (l r : List ℕ) : ℤ :=
  if l.Nodup ∧ l.Perm r then
    (-1:ℤ)^invCount l * (-1:ℤ)^invCount r else 0

def value (m : Word) : ℤ := ferm m.l m.r * (ordinary m.e.1 m.e.2 : ℤ)

structure Atom where
  c : ℤ
  w : Word
  deriving DecidableEq, Repr

/-- Precomputed information from a single partition. -/
structure Data where
  mark : ℕ
  g : ℤ
  sign : ℤ
  word : List ℕ
  powers : Seven
  deriving DecidableEq, Repr

def data (τ : Part) : Data :=
  ⟨ord.idx (marked τ), rowWeight τ, shuffleSign ord τ, rowOdd τ, rowEven τ⟩

def fromData (x y : Data) : Atom :=
  ⟨if x.mark = y.mark then x.g * (x.sign * y.sign) else 0,
    ⟨x.word, y.word, x.powers, y.powers⟩⟩

def atom (z : Pair) : Atom := fromData (data z.1) (data z.2)

def wordOf {ι : Type} (T : ι → Atom) (w : Fin N → ι) : Word :=
  ⟨pack (fun v => (T (w v)).w.l), pack (fun v => (T (w v)).w.r), ∑ v, (T (w v)).w.e⟩

lemma wordOf_cons {ι : Type} (T : ι → Atom) (a : ι) (w : Fin N → ι) :
    wordOf T (Fin.cons a w : Fin (N+1) → ι) = join (T a).w (wordOf T w) := by
  simp only [wordOf, pack_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, join]

lemma wordOf_pair (w : Fin N → Pair) :
    wordOf atom w = ⟨oddWord (fun v => (w v).1), oddWord (fun v => (w v).2),
      evenWord (fun v => (w v).1), evenWord (fun v => (w v).2)⟩ := by
  rw [evenWord_sum, evenWord_sum]
  unfold wordOf
  congr 1
  exact Prod.ext (by rw [Prod.fst_sum]; rfl) (by rw [Prod.snd_sum]; rfl)

lemma coeff_product (w : Fin N → Pair) :
    (∏ v, (atom (w v)).c) = if ∀ v, agree star (w v).1 (w v).2 then
        (∏ v, rowWeight (w v).1) * ∏ v, shuffleSign ord (w v).1 * shuffleSign ord (w v).2
      else 0 := by
  simp only [atom, fromData, data, ord.idx_injective.eq_iff, agree_iff,
    prod_ite_zero, mem_univ, forall_true_left, prod_mul_distrib]

theorem pair_word (w : Fin N → Pair) :
    pairTerm ord w = (∏ v, (atom (w v)).c) * value (wordOf atom w) := by
  rw [wordOf_pair, coeff_product]
  let τ := fun v => (w v).1
  let σ := fun v => (w v).2
  by_cases ha : ∀ v, agree star (τ v) (σ v)
  · by_cases hg : Good star τ
    · have nd := (good_iff τ).mp hg
      simp only [pairTerm, show (fun v => (w v).1) = τ from rfl,
        show (fun v => (w v).2) = σ from rfl, hg,
        reorder_pair τ σ ha, match_formula τ σ hg, value, ferm, nd, true_and]
      split_ifs <;> push_cast <;> ring
    · have nd := mt (good_iff τ).mpr hg
      simp [pairTerm, hg, value, ferm, nd, τ] at *
  · simp [pairTerm, ha, τ, σ] at *

def run (L : List Atom) : ℕ → Word → ℤ
  | 0, m => value m
  | n+1, m => (L.map fun a => a.c * run L n (join m a.w)).sum

def allRows (T : List Data) : List Atom :=
  T.flatMap fun x => T.map (fromData x)

def alphabet : List Atom := allRows (partsList.map data)

lemma parts_sum (f : Part → ℤ) : (∑ τ, f τ) = (partsList.map f).sum := by
  have he : partsList.toFinset = univ := eq_univ_of_forall
    fun τ => List.mem_toFinset.mpr (partsList_complete τ)
  rw [← he, List.sum_toFinset _ partsList_nodup]

lemma sum_flat {α β : Type} (l : List α) (f : α → List β) (g : β → ℤ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l <;> simp_all

lemma alphabet_sum (f : Atom → ℤ) : (∑ z : Pair, f (atom z)) =
    (alphabet.map f).sum := by
  rw [Fintype.sum_prod_type, parts_sum, alphabet, allRows, sum_flat, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro τ _
  rw [parts_sum]
  simp only [Function.comp_apply, List.map_map, Function.comp_def, atom]

theorem sum_words {ι : Type} [Fintype ι] (T : ι → Atom) (L : List Atom)
    (hl : ∀ f : Atom → ℤ, (∑ z : ι, f (T z)) = (L.map f).sum) (N : ℕ) (m : Word) :
    run L N m = ∑ w : Fin N → ι, (∏ v, (T (w v)).c) *
      value (join m (wordOf T w)) := by
  induction N generalizing m with
  | zero =>
    simp [run, wordOf, pack, join]
  | succ n ih =>
    rw [run, ← hl (fun a => a.c * run L n (join m a.w))]
    conv_rhs => rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [ih, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    change _ = (∏ v, (T ((Fin.cons a w : Fin (n+1) → ι) v)).c) *
      value (join m (wordOf T (Fin.cons a w : Fin (n+1) → ι)))
    rw [wordOf_cons, Fin.prod_univ_succ, join_assoc]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]

theorem B_alphabet (N : ℕ) : B 3 N = run alphabet N vacuum := by
  rw [B_pairs N ord, sum_words atom _ alphabet_sum]
  exact sum_congr rfl fun w _ => by rw [pair_word, vac_join]

end PlusFour
