import Connected.Part
/-! No ordering of the members of a type is needed to split off a component. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Connected
open Finset
open Equiv Polynomial AlonTarsiOrders
variable {I E V : Type} [DecidableEq I] {c : E → I} {G H J : Finset I} {t : I}

def inc (c : E → I) (h : H ⊆ G) (x : Edges c H) : Edges c G :=
  ⟨x.val,h x.property⟩

def splitE (c : E → I) (h : H ⊆ G) : Edges c H ⊕ Edges c (G \ H) ≃ Edges c G :=
  Equiv.ofBijective (Sum.elim (inc c h) (inc c sdiff_subset)) (by
    constructor
    · rintro (x|x) (y|y) he
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : Edges c G => z.val) he))
      · exact False.elim ((mem_sdiff.mp y.property).2
          ((show x.val = y.val from congrArg Subtype.val he) ▸ x.property))
      · exact False.elim ((mem_sdiff.mp x.property).2
          ((show y.val = x.val from congrArg Subtype.val he.symm) ▸ y.property))
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun z : Edges c G => z.val) he))
    · intro x
      by_cases hh : c x.val ∈ H
      · exact ⟨.inl ⟨x.val,hh⟩,rfl⟩
      · exact ⟨.inr ⟨x.val,mem_sdiff.mpr ⟨x.property,hh⟩⟩,rfl⟩)

def glue (c : E → I) (h : H ⊆ G) (q : Perm (Edges c H) × Perm (Edges c (G \ H))) :=
  (splitE c h).permCongr (Perm.sumCongr q.1 q.2)

variable {q : Perm (Edges c H) × Perm (Edges c (G \ H))}

lemma glue_inj (h : H ⊆ G) : Function.Injective (glue c h) := by
  intro x y he
  exact Perm.sumCongrHom_injective ((splitE c h).permCongr.injective he)

lemma glue_left (h : H ⊆ G) (x : Edges c H) :
    glue c h q (inc c h x) = inc c h (q.1 x) := by
  change glue c h q (splitE c h (.inl x)) = _
  rw [glue,permCongr_apply,symm_apply_apply]
  rfl

lemma glue_right (h : H ⊆ G) (x : Edges c (G \ H)) :
    glue c h q (inc c sdiff_subset x) = inc c sdiff_subset (q.2 x) := by
  change glue c h q (splitE c h (.inr x)) = _
  rw [glue,permCongr_apply,symm_apply_apply]
  rfl

lemma cut_join (h : H ⊆ G) (hJ : J ⊆ H) :
    Cuts c G (glue c h q) J ↔ Cuts c H q.1 J := by
  constructor
  · intro hc x
    have hx := hc (inc c h x)
    rw [glue_left] at hx
    exact hx
  · intro hc x
    obtain ⟨y|y,rfl⟩ := (splitE c h).surjective x
    · change c y.val ∈ J ↔ c (glue c h q (inc c h y)).val ∈ J
      rw [glue_left]
      exact hc y
    · change c y.val ∈ J ↔ c (glue c h q (inc c sdiff_subset y)).val ∈ J
      rw [glue_right]
      exact iff_of_false (fun e => (mem_sdiff.mp y.property).2 (hJ e))
        (fun e => (mem_sdiff.mp (q.2 y).property).2 (hJ e))

lemma first_join (h : H ⊆ G) :
    First c G (glue c h q) H ↔ Whole c H q.1 :=
  ⟨fun hh _ hJ hc => hh.2 _ hJ ((cut_join h hJ).mpr hc),
   fun hh => ⟨(cut_join h Subset.rfl).mpr (Cuts.all _),
     fun _ hJ hc => hh _ hJ ((cut_join h hJ).mp hc)⟩⟩

variable [Fintype E] {π : Perm (Edges c G)}

omit [DecidableEq I] in
def pull (h : H ⊆ G) (he : Cuts c G π H) : Perm (Edges c H) :=
  Equiv.ofBijective (fun x => ⟨(π (inc c h x)).val,(he _).mp x.property⟩)
    (Finite.injective_iff_bijective.mp (by
      intro x y hxy
      have hh : π (inc c h x) = π (inc c h y) := Subtype.ext (congrArg (fun z : Edges c H => z.val) hxy)
      exact Subtype.ext (congrArg (fun z : Edges c G => z.val) (π.injective hh))))

lemma split_glue (h : H ⊆ G) (he : Cuts c G π H) :
    ∃ q, glue c h q = π := by
  refine ⟨(pull h he,pull sdiff_subset ((Cuts.all π).diff he)),?_⟩
  ext x : 1
  obtain ⟨y|y,rfl⟩ := (splitE c h).surjective x
  · change glue c h _ (inc c h y) = _
    rw [glue_left]
    rfl
  · change glue c h _ (inc c sdiff_subset y) = _
    rw [glue_right]
    rfl

end Connected
