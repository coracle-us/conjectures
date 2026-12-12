import Schaper.Ballot
/-! # Ballot words yield integral unit pivots -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect SchaperQuestion
open scoped Nat
noncomputable section
namespace Schaper

variable {l : List ℕ}

variable {u v : Record l} {x y : Label l}
def indexAt (u : Record l) (x : Label l) := (before u (u x) x).card

lemma index_lt (hu : Legal u) (x : Label l) : indexAt u x < l.get (u x) := by
  rw [←hu]
  apply card_lt_card
  exact ⟨filter_subset _ _,fun he => by simpa using he (show x ∈ rowSet u (u x) by simp)⟩

lemma within (h : x < y) (g : u x = u y) : indexAt u x < indexAt u y := by
  apply card_lt_card
  constructor
  · intro z hz
    rw [mem_before] at hz ⊢
    exact ⟨hz.1.trans g,hz.2.trans h⟩
  · intro he
    have := he (show x ∈ before u (u y) y from mem_before.mpr ⟨g,h⟩)
    simp at this

lemma place_inj (hu : Legal u) :
    Function.Injective (fun z => (⟨u z,indexAt u z,index_lt hu z⟩ : Box l)) := by
  intro x y he
  have h : u x = u y := congrArg Sigma.fst he
  have g : indexAt u x = indexAt u y := congrArg column he
  rcases lt_trichotomy x y with a|a|a
  · exact ((within a h).ne g).elim
  · exact a
  · exact ((within a h.symm).ne g.symm).elim

def placed (hu : Legal u) : Tableau l :=
  Equiv.ofBijective (fun z => (⟨u z,indexAt u z,index_lt hu z⟩ : Box l))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨place_inj hu,Fintype.card_fin _⟩)

lemma column_strict (hu : Legal u) (hb : Ballot u) (h : x < y)
    (hc : column (placed hu x) = column (placed hu y)) : u x < u y := by
  change indexAt u x = indexAt u y at hc
  rcases lt_trichotomy (u x) (u y) with g|g|g
  · exact g
  · exact ((within h g).ne hc).elim
  · have hg := hb y _ _ g
    have hl : indexAt u x < (before u (u x) y).card := by
      apply card_lt_card
      constructor
      · intro z hz
        rw [mem_before] at hz ⊢
        exact ⟨hz.1,hz.2.trans h⟩
      · intro he
        have := he (show x ∈ before u (u x) y by simp [h])
        simp at this
    exact ((lt_of_lt_of_le hl hg).ne hc).elim

def ident (l : List ℕ) : ColGroup l := ⟨1,fun _ => rfl⟩

lemma later (hu : Legal u) (hb : Ballot u) (g : ColGroup l) (hg : g ≠ ident l) :
    toLex u < toLex (record (placed hu) g) := by
  let s := placed hu
  let E := univ.filter (fun x => g.val (s x) ≠ s x)
  have he : E.Nonempty := by
    by_contra! hn
    apply hg; apply Subtype.ext; apply Equiv.ext
    intro z
    obtain ⟨x,rfl⟩ := s.surjective z
    change g.val (s x) = s x
    by_contra h
    have hx : x ∈ E := mem_filter.mpr ⟨mem_univ _,h⟩
    simp_all [E]
  obtain ⟨x,hx,hm⟩ := exists_min_image E id he
  have hv : g.val (s x) ≠ s x := (mem_filter.mp hx).2
  have hh : ∀ z, z < x → g.val (s z) = s z := by
    intro z hz
    by_contra ha
    exact not_le_of_gt hz (hm z (mem_filter.mpr ⟨mem_univ _,ha⟩))
  refine ⟨x,?_,?_⟩
  · intro z hz
    change u z = (g.val (s z)).1
    rw [hh _ hz]
    rfl
  · obtain ⟨y,hy⟩ := s.surjective (g.val (s x))
    have hxy : x < y := by
      rcases lt_trichotomy x y with h|h|h
      · exact h
      · subst y; exact (hv hy.symm).elim
      exact (h.ne (s.injective (g.val.injective ((hh y h).trans hy)))).elim
    have hc : column (s x) = column (s y) := by rw [hy,g.2]
    change u x < (g.val (s x)).1
    rw [←hy]
    exact column_strict hu hb hxy hc

lemma pivot (hu : Legal u) (hb : Ballot u) (hv : toLex v ≤ toLex u) :
    columnSum (placed hu) v = if u = v then 1 else 0 := by
  rw [columnSum,sum_eq_single (ident l)]
  · change (if u=v then (Perm.sign (1 : Perm (Box l)) : ℤ) else 0) = _
    simp
  · intro g _ hg
    apply ite_eq_right
    intro he
    exact (not_lt_of_ge hv) ((show record (placed hu) g = v from he) ▸ later hu hb g hg)
  · simp

end Schaper
end
