import Representation
import Mathlib.Combinatorics.Matroid.Map
/-!
# Parallel copies and positive integral weights

The two marks each have one copy. A basis projects injectively to a basis, and
the fiber over an old basis has size the product of the multiplicities on it.
-/
open Finset
noncomputable section
namespace Corr
variable {α β κ V : Type*}

lemma proj_base (M : Matroid α) {π : β → α} (hs : Function.Surjective π) (C : Set β) :
    (M.comap π).IsBase C ↔ M.IsBase (π '' C) ∧ Set.InjOn π C := by
  rw [Matroid.comap_isBase_iff,Set.image_preimage_eq _ hs,Matroid.isBasis_ground_iff]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h =>
    ⟨h.1,h.2,fun x hx => h.1.subset_ground (Set.mem_image_of_mem π hx)⟩⟩

lemma Code.comap {v : α → V → κ} {M : Matroid α} (h : Code M v)
    {π : β → α} (hs : Function.Surjective π) : Code (M.comap π) (v ∘ π) := by
  intro C hc
  obtain ⟨hb,hinj⟩ := (proj_base M hs C).mp hc
  have hi : Function.Injective (Set.imageFactorization π C) :=
    fun a b he => Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val he))
  let e : C ≃ (π '' C) := Equiv.ofBijective _
    ⟨hi,Set.imageFactorization_surjective⟩
  exact (Equiv.arrowCongr e.symm (Equiv.refl κ)).bijective.comp (h _ hb)

variable [DecidableEq α] [Fintype α]
abbrev Copies (m : α → ℕ) := Σ a, Fin (m a)

open scoped Classical in
def fibers (m : α → ℕ) (B : Finset α) : Finset (Finset (Copies m)) :=
  univ.filter fun C => C.image Sigma.fst = B ∧ Set.InjOn Sigma.fst (C : Set (Copies m))

lemma mem_fibers {m : α → ℕ} {B : Finset α} {C : Finset (Copies m)} :
    C ∈ fibers m B ↔ C.image Sigma.fst = B ∧ Set.InjOn Sigma.fst (C : Set (Copies m)) := by
  simp [fibers]

omit [DecidableEq α] [Fintype α] in
lemma fst_surj {m : α → ℕ} (hm : ∀ x, 0 < m x) :
    Function.Surjective (Sigma.fst : Copies m → α) :=
  fun x => ⟨⟨x,⟨0,hm x⟩⟩,rfl⟩

lemma fiber_size (m : α → ℕ) (B : Finset α) : (fibers m B).card = ∏ x ∈ B, m x := by
  classical
  let Choose := ∀ x : B, Fin (m x)
  let make (s : Choose) (i : B) : Copies m := ⟨i,s i⟩
  let pick (s : Choose) := univ.image (make s)
  have he (s : Choose) : pick s ∈ fibers m B := by
    rw [mem_fibers]
    constructor
    · ext i
      simp only [pick,mem_image,mem_univ,true_and]
      constructor
      · rintro ⟨y,⟨x,rfl⟩,rfl⟩
        exact x.2
      intro hi
      exact ⟨make s ⟨i,hi⟩,⟨⟨i,hi⟩,rfl⟩,rfl⟩
    intro x hx y hy he
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact congrArg (make s) (Subtype.ext he)
  have size : (univ : Finset Choose).card = ∏ x ∈ B, m x := by
    rw [card_univ,Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact (prod_subtype B (p := fun x => x ∈ B) (fun _ => Iff.rfl) m).symm
  rw [← size]
  symm
  apply card_bij (fun s _ => pick s) (fun s _ => he s)
  · intro a _ b _ h
    funext i
    have h1 := mem_image_of_mem (make a) (mem_univ i)
    have h2 := mem_image_of_mem (make b) (mem_univ i)
    have h3 := (mem_fibers.mp (he b)).2 (x₁ := make a i) (x₂ := make b i)
    have h4 : make a i = make b i := h3 (h ▸ h1) h2 rfl
    exact eq_of_heq (Sigma.mk.inj h4).2
  intro C hc
  obtain ⟨hC,hi⟩ := mem_fibers.mp hc
  have hex (i : B) : ∃ j : Fin (m i), (⟨i,j⟩ : Copies m) ∈ C := by
    have he' : i.val ∈ C.image Sigma.fst := hC.symm ▸ i.2
    obtain ⟨⟨x,j⟩,hx,hx'⟩ := mem_image.mp he'
    change x = i.val at hx'
    subst x
    exact ⟨j,hx⟩
  choose s hs using hex
  refine ⟨s,mem_univ _,?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact hs i
  intro hy
  have hB : y.fst ∈ B := by rw [← hC]; exact mem_image_of_mem _ hy
  let i : B := ⟨y.fst,hB⟩
  exact mem_image.mpr ⟨i,mem_univ _,hi (hs i) hy rfl⟩

open scoped Classical in
def slice (M : Matroid α) (e f : α) (u v : Bool) : Finset (Finset α) :=
  univ.filter fun B => M.IsBase (B : Set α) ∧ (e ∈ B ↔ u=true) ∧ (f ∈ B ↔ v=true)

lemma mem_slice {M : Matroid α} {e f : α} {u v : Bool} {B : Finset α} :
    B ∈ slice M e f u v ↔ M.IsBase (B : Set α) ∧ (e ∈ B ↔ u=true) ∧ (f ∈ B ↔ v=true) := by
  simp [slice]

def mass (M : Matroid α) (w : α → ℝ) (e f : α) (u v : Bool) : ℝ :=
  ∑ B ∈ slice M e f u v, ∏ i ∈ B, w i

omit [Fintype α] in
lemma marked {m : α → ℕ} (x : Copies m) (hx : m x.fst = 1) (C : Finset (Copies m)) :
    x.fst ∈ C.image Sigma.fst ↔ x ∈ C := by
  refine ⟨fun h => ?_,mem_image_of_mem _⟩
  obtain ⟨⟨a,i⟩,ha,he⟩ := mem_image.mp h
  rcases x with ⟨b,j⟩
  change a = b at he
  subst a
  change m b = 1 at hx
  have eq : i = j := Fin.ext (by omega)
  exact eq ▸ ha

lemma mass_count (M : Matroid α) {m : α → ℕ} (hm : ∀ x, 0 < m x)
    (e f : Copies m) (he : m e.fst=1) (hf : m f.fst=1) (u v : Bool) :
    (cell (M.comap Sigma.fst) e f u v : ℝ) = mass M (fun i => m i) e.fst f.fst u v := by
  classical
  let H := slice (M.comap Sigma.fst) e f u v
  let G := slice M e.fst f.fst u v
  let p (C : Finset (Copies m)) := C.image Sigma.fst
  have h (C) : C ∈ H ↔ p C ∈ G ∧ Set.InjOn Sigma.fst (C : Set (Copies m)) := by
    unfold H G p
    rw [mem_slice,mem_slice,proj_base M (fst_surj hm),coe_image,marked e he,marked f hf]
    tauto
  have hp : Set.MapsTo p ↑H ↑G := fun C hc => ((h C).mp hc).1
  have h' (B) (hb : B ∈ G) : H.filter (fun C => p C = B) = fibers m B := by
    ext C
    rw [mem_filter,mem_fibers,h]
    change (p C ∈ G ∧ _) ∧ p C = B ↔ p C = B ∧ _
    grind
  change (H.card:ℝ) = ∑ B ∈ G, ∏ i ∈ B, (m i : ℝ)
  rw [card_eq_sum_card_fiberwise hp,Nat.cast_sum]
  exact sum_congr rfl fun B hb => by rw [h' B hb,fiber_size,Nat.cast_prod]

end Corr
