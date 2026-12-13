import Connected.Result
/-! Regard each edge, together with its two directions, as one type. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Leading
open Finset
open Equiv Polynomial AlonTarsiOrders Connected
variable {A : Type} [DecidableEq A] [Fintype A] {H G : Pile A} {t : Finset A}

def duo (A : Type) [DecidableEq A] (u : A × A) : Finset A := {u.1,u.2}

abbrev system (G : Pile A) (d : Perm (Dart G)) := Valid (duo A) id G d
abbrev transitive (G : Pile A) (d : Perm (Dart G)) := Whole (duo A) G d
abbrev full (G : Pile A) := total (duo A) id G
abbrev piece (G : Pile A) := atom (duo A) id G

lemma darts (h : pairs G) : Fintype.card (Dart G) ≤ #G*2 := by
  let i := Fintype.equivFin A
  let f (e : Dart G) : G × Bool := (⟨kind e,e.property⟩,decide (i e.val.1 < i e.val.2))
  have hi : Function.Injective f := by
    intro e j he
    have h₁ : kind e = kind j := congrArg (fun z : G × Bool => z.1.val) he
    rcases same_kind e j h₁ with hx|rfl
    · exact hx
    · have h₂ : decide (i j.val.2 < i j.val.1) = decide (i j.val.1 < i j.val.2) :=
        congrArg Prod.snd he
      have hne : i j.val.1 ≠ i j.val.2 := i.injective.ne (h.ne j)
      rcases lt_or_gt_of_ne hne with ht|ht <;> simp [ht,not_lt.mpr ht.le] at h₂
  simpa using Fintype.card_le_of_injective _ hi

omit [Fintype A] in
lemma link {d : Perm (Dart G)} (hd : transitive G d) (g : Dart G → ℚ)
    (hr : ∀ e, g (rev G e) = g e) (hp : ∀ e, g (d e) = g e) (e j : Dart G) :
    g e = g j := by
  let f (t : Finset A) := ∃ i, kind i = t ∧ g i = g j
  have test (i : Dart G) : f (kind i) ↔ g i = g j := by
    constructor
    · rintro ⟨k,hk,he⟩
      rcases same_kind k i hk with h₁|h₁
      · rwa [h₁] at he
      · rwa [h₁,hr] at he
    · exact fun hi => ⟨i,rfl,hi⟩
  have he (z : Dart G) : f (kind z) ↔ f (kind (d z)) := by rw [test,test,hp]
  exact (test e).mp (whole_equal hd f he (u:=kind j) (v:=kind e)
    j.property e.property ((test j).mpr rfl))

omit [Fintype A] in
lemma vertices (h : pairs G) (ht : t ∈ G) : 2 ≤ #(area G) := by
  have hs := card_le_card (subset_area ht)
  rwa [h _ ht] at hs

theorem euler {d : Perm (Dart G)} (h : pairs G) (ht : t ∈ G)
    (hd : transitive G d) (hv : system G d) :
    #(area G) + numCycles d ≤ #G + 2 := by
  have H : Euler.MapData (rev G) d src (face d) := {
    rev := rev_rev
    ne := h.rev_ne
    step := fun e => Subtype.ext (hv e).symm
    face := fun _ => Subtype.ext (cycleSet_eq_iff.mpr
      (Perm.sameCycle_apply_left.mpr Perm.SameCycle.rfl))
    source := h.source
    faces := face_surj d
    linked := link hd }
  have hn := vertices h ht
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(area G) by omega)
  obtain ⟨o,_⟩ := h.source ⟨i,hi⟩
  have he := H.ineq o
  simp only [Fintype.card_coe] at he
  rw [numCycles_eq_card_cycleSets]
  have := darts h
  omega

open Classical in
lemma piece_eq (G : Pile A) : piece G =
    ∑ d : Perm (Dart G) with transitive G d ∧ system G d, (X:ℤ[X])^numCycles d :=
  atom_eq _ _ _

lemma piece_degree (h : pairs G) (ht : t ∈ G) :
    (piece G).natDegree ≤ #G - (#(area G)-2) := by
  classical
  rw [piece_eq]
  apply natDegree_sum_le_of_forall_le
  intro d hd
  obtain ⟨_,hh,hv⟩ := mem_filter.mp hd
  have h₀ := euler h ht hh hv
  have := vertices h ht
  rw [natDegree_X_pow]
  omega

lemma single (ht : #t = 2) : piece {t} = X := by
  classical
  have h : pairs {t} := fun u hu => (mem_singleton.mp hu).symm ▸ ht
  have all (e : Dart {t}) : kind e = t := mem_singleton.mp e.property
  have unique (e j : Dart {t}) := same_kind e j ((all e).trans (all j).symm)
  have hr : system {t} (rev {t}) := fun _ => rfl
  have hw : transitive {t} (rev {t}) := by
    intro J hj _
    by_cases hx : t ∈ J
    · exact Or.inr (Subset.antisymm hj (singleton_subset_iff.mpr hx))
    · exact Or.inl (eq_empty_iff_forall_notMem.mpr fun u hu => hx ((mem_singleton.mp (hj hu)) ▸ hu))
  have hc : numCycles (rev ({t} : Pile A)) = 1 := by
    rw [numCycles_eq_one_iff]
    constructor
    · obtain ⟨a,b,_,he⟩ := card_eq_two.mp ht
      exact ⟨⟨(a,b),mem_singleton.mpr he.symm⟩⟩
    · intro e j
      rcases unique j e with rfl|rfl
      · exact Perm.SameCycle.rfl
      · exact Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl
  rw [piece_eq,sum_eq_single (rev {t})]
  · rw [hc,pow_one]
  · intro d hd hn
    exfalso
    apply hn
    have hv : system {t} d := (mem_filter.mp hd).2.2
    ext e : 1
    rcases unique (d e) e with he|he
    · have hx : e.val.2 = (d e).val.1 := hv e
      rw [he] at hx
      exact False.elim (h.ne e hx.symm)
    · exact he
  · exact fun he => False.elim (he (mem_filter.mpr ⟨mem_univ _,hw,hr⟩))

end Leading
