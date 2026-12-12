import Schaper.Gram
/-! # Integral row records and a two-row straightening relation -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect SchaperQuestion
open scoped Nat
noncomputable section
namespace Schaper

variable {l : List ℕ}

abbrev Row (l : List ℕ) := Fin l.length
variable {u v : Record l} {i j : Row l} {x y : Label l} {A : Finset (Label l)}
def rowSet (u : Record l) (i : Row l) := univ.filter (fun x => u x = i)
def Legal (u : Record l) : Prop := ∀ i, (rowSet u i).card = l.get i
@[simp] lemma row_mem : x ∈ rowSet u i ↔ u x = i := by simp [rowSet]

lemma legal_record (s : Tableau l) (g : ColGroup l) : Legal (record s g) := by
  intro i
  let e := (s.trans g.val).symm
  rw [←Fintype.card_fin (l.get i),←card_univ]
  symm
  apply card_bij (fun k _ => e ⟨i,k⟩)
  · intro k _
    rw [row_mem]
    change ((s.trans g.val) (e ⟨i,k⟩)).1 = i
    simp [e]
  · intro k _ a _ h; simpa using e.injective h
  intro z hz
  rw [row_mem] at hz
  let w := (s.trans g.val) z
  have he : e w = z := Equiv.symm_apply_apply _ _
  change w.1 = i at hz
  subst i
  exact ⟨w.2, mem_univ _, he⟩

lemma on_specht {z : Record l → ℤ} (h : ∀ s : Tableau l, ∑ g : ColGroup l,
      (Perm.sign g.1 : ℤ) * z (record s g) = 0)
    {v : Ambient l} (hv : v ∈ specht l) : ∑ u, v u * z u = 0 := by
  rw [←zero_dvd_iff]
  refine from_span ?_ hv
  intro s
  rw [zero_dvd_iff]
  simp only [columnSum,sum_mul]
  rw [sum_comm]
  simp only [ite_mul,zero_mul,Fintype.sum_ite_eq]
  exact h s

lemma legal_support {v : Ambient l} (hv : v ∈ specht l) (hu : v u ≠ 0) : Legal u := by
  by_contra hn
  have ha (s : Tableau l) (g : ColGroup l) : u ≠ record s g :=
    fun e => hn (e.symm ▸ legal_record s g)
  have he := on_specht (z:=fun t => if u = t then 1 else 0) (fun s => by simp [ha]) hv
  exact hu (by simpa [mul_ite] using he)

def belt (u : Record l) (A : Finset (Label l)) (i j : Row l) (v : Record l) : Prop :=
  (∀ x ∈ A, v x = i ∨ v x = j) ∧ (∀ x ∉ A, v x = u x)
open scoped Classical in
def totalOn (u : Record l) (A : Finset (Label l)) (i j : Row l) (v : Record l) : ℤ :=
  if belt u A i j v then 1 else 0

lemma belt_flip (hx : x ∈ A) (hy : y ∈ A) (h : belt u A i j v) :
    belt u A i j (v ∘ swap x y) := by
  constructor
  · intro z hz
    apply h.1
    by_cases he : z=x
    · simpa [he]
    by_cases hf : z=y
    · simpa [hf]
    rwa [swap_apply_of_ne_of_ne he hf]
  · intro z hz
    have he : z ≠ x := by rintro rfl; contradiction
    have hf : z ≠ y := by rintro rfl; contradiction
    simp only [Function.comp_apply,swap_apply_of_ne_of_ne he hf,h.2 z hz]

lemma belt_value (hx : x ∈ A) (hy : y ∈ A) :
    totalOn u A i j (v ∘ swap x y) = totalOn u A i j v := by
  have he : belt u A i j (v ∘ swap x y) ↔ belt u A i j v :=
    ⟨fun h => by simpa [Function.comp_def] using belt_flip hx hy h, belt_flip hx hy⟩
  classical
  unfold totalOn
  exact if_congr he rfl rfl

def colFlip (s : Tableau l) (h : column (s x) = column (s y)) : Perm (ColGroup l) :=
  let k := swap (s x) (s y)
  let f : ColGroup l → ColGroup l := fun g => ⟨g.val * k, by
    intro z
    rw [Perm.mul_apply,g.2]
    by_cases ha : z=s x
    · simpa [ha,k] using h.symm
    by_cases hb : z=s y
    · simpa [hb,k] using h
    rw [show k z = z from swap_apply_of_ne_of_ne ha hb]⟩
  have hi : Function.Involutive f := by
    intro g
    apply Subtype.ext
    change g.val * k * k = g.val
    simp [k,mul_assoc]
  ⟨f,f,hi,hi⟩

lemma belt_sum (u : Record l) (hij : l.get j ≤ l.get i) (ha : l.get i < A.card)
    {v : Ambient l} (hv : v ∈ specht l) : ∑ t, v t * totalOn u A i j t = 0 := by
  apply on_specht _ hv
  intro s
  by_cases h : ∀ g : ColGroup l, totalOn u A i j (record s g) = 0
  · simp [h]
  push Not at h
  obtain ⟨g,hg⟩ := h
  have hb : belt u A i j (record s g) := by
    by_contra hn; simp [totalOn,hn] at hg
  have hm : Set.MapsTo (fun z => column (s z)) (A : Set (Label l)) ↑(range (l.get i)) := by
    intro z hz
    change column (s z) ∈ range _
    rw [mem_range,← g.2 (s z)]
    have ht : column (g.val (s z)) < l.get (record s g z) := (g.val (s z)).2.isLt
    rcases hb.1 z hz with he|he
    · rwa [he] at ht
    · rw [he] at ht; exact lt_of_lt_of_le ht hij
  obtain ⟨x,hx,y,hy,hxy,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by rwa [card_range]) hm
  let F := fun a : ColGroup l => (Perm.sign a.val : ℤ) * totalOn u A i j (record s a)
  have hc (a : ColGroup l) : F ((colFlip s he) a) = - F a := by
    have hr : record s ((colFlip s he) a) = record s a ∘ swap x y := by
      funext z
      change (a.val (swap (s x) (s y) (s z))).1 = (a.val (s (swap x y z))).1
      by_cases hz : z=x
      · simp [hz]
      by_cases hz' : z=y
      · simp [hz']
      rw [swap_apply_of_ne_of_ne (s.injective.ne hz) (s.injective.ne hz'),
        swap_apply_of_ne_of_ne hz hz']
    dsimp only [F]
    rw [hr,belt_value hx hy]
    change (Perm.sign (a.val * swap (s x) (s y)) : ℤ) * _ = _
    simp [Perm.sign_mul,Perm.sign_swap (s.injective.ne hxy)]
  have hs := Equiv.sum_comp (colFlip s he) F
  simp only [hc,sum_neg_distrib] at hs
  change ∑ a, F a = 0
  omega

end Schaper
end
