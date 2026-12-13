import AlonTarsiOrders.Lucas
import AlonTarsiOrders.LadderSum

/-! # Cutting the cycles of a permutation at an arbitrary set -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

omit [DecidableEq A] in
theorem restrict {n : ℕ} (card : Fintype.card E = n) (T : Perm E)
    (f : A → E) (hin : Function.Injective f) (ext : Perm A → Perm E)
    (onF : ∀ σ x, ext σ (f x) = f (σ x))
    (offF : ∀ σ x, (∀ y, f y ≠ x) → ext σ x = x) :
    ∃ Q : Perm A, ∀ σ x y, (T * ext σ).SameCycle (f x) (f y) ↔ (Q * σ).SameCycle x y := by
  classical
  induction n using Nat.strong_induction_on generalizing E with
  | h n ih =>
    by_cases hs : Function.Surjective f
    · let e := Equiv.ofBijective f ⟨hin,hs⟩
      refine ⟨e.symm.permCongr T,fun σ x y => ?_⟩
      have h : T * ext σ = e.permCongr (e.symm.permCongr T * σ) := by
        ext z
        obtain ⟨w,rfl⟩ := hs z
        change T (ext σ (f w)) = _
        rw [onF]
        change T (e (σ w)) = e.permCongr _ (e w)
        simp [Equiv.permCongr_apply]
      rw [h]
      exact sameCycle_permCongr e _ x y
    · obtain ⟨a,ha⟩ : ∃ a, ∀ y, f y ≠ a := by
        simpa [Function.Surjective] using hs
      let j : A → {z // z ≠ a} := fun x => ⟨f x,ha x⟩
      let et := fun σ => (ext σ).subtypePerm (p:=fun z => z ≠ a)
        (fun z => not_congr (by simpa only [offF σ a ha] using (ext σ).apply_eq_iff_eq (x:=z) (y:=a)))
      have jm : Function.Injective j := fun _ _ h => hin (congrArg Subtype.val h)
      have ep (σ : Perm A) (x : A) : et σ (j x) = j (σ x) := Subtype.ext (onF σ x)
      have en (σ : Perm A) (x : {z // z ≠ a}) (hx : ∀ y, j y ≠ x) :
          et σ x = x := Subtype.ext (offF σ x.val fun y hy => hx y (Subtype.ext hy))
      have hl : Fintype.card {z // z ≠ a} < n := by
        rw [Fintype.card_subtype_compl (· = a),Fintype.card_subtype_eq,card]
        have hc : 0 < n := card ▸ Fintype.card_pos_iff.mpr ⟨a⟩
        omega
      obtain ⟨Q,hQ⟩ := ih _ hl rfl (skip T a) j jm et ep en
      refine ⟨Q,fun σ x y => ?_⟩
      have sk : skip (T * ext σ) a = skip T a * et σ := by
        ext z
        rw [Perm.mul_apply,skip_apply,skip_apply,Perm.mul_apply,Perm.mul_apply,offF σ a ha]
        rfl
      rw [← hQ,← sk,sameCycle_skip_iff]

lemma image_card {α β γ : Type} [Fintype α] [DecidableEq β] [DecidableEq γ]
    (f : α → β) (g : α → γ) (h : ∀ i j, f i = f j ↔ g i = g j) :
    #(univ.image f) = #(univ.image g) := by
  classical
  have hs (b) (hb : b ∈ univ.image f) : ∃ i, f i = b := by simpa using hb
  choose j hj using hs
  refine card_bij (fun b hb => g (j b hb)) (fun _ _ => mem_image_of_mem _ (mem_univ _)) ?_ ?_
  · intro b hb c hc he
    rw [← hj b hb,← hj c hc]
    exact (h _ _).mpr he
  · intro c hc
    obtain ⟨i,rfl⟩ : ∃ i, g i = c := by simpa using hc
    have hi := mem_image_of_mem f (mem_univ i)
    exact ⟨f i,hi,(h _ _).mp (hj _ hi)⟩

def hits (T : Perm E) (B : E → Prop) [DecidablePred B] :=
  #((cycleSets T).filter fun C => ∃ x ∈ C, B x)

lemma hits_eq (T : Perm E) (B : E → Prop) [DecidablePred B] :
    hits T B = #(univ.image (fun x : Subtype B => cycleSet T x.val)) := by
  unfold hits
  congr 1
  ext C
  simp only [mem_filter,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨hc,x,hx,hb⟩
    exact ⟨⟨x,hb⟩,(eq_cycleSet_of_mem hc hx).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨cycleSet_mem_cycleSets _ _,_,self_mem_cycleSet _ _,x.property⟩

theorem cut_return (T : Perm E) (B : E → Prop) [DecidablePred B] :
    ∃ Q : Perm (Subtype B), ∀ σ : Perm (Subtype B),
      hits (T * Perm.ofSubtype σ) B = numCycles (Q * σ) := by
  obtain ⟨Q,hQ⟩ := restrict rfl T (@Subtype.val _ B) Subtype.val_injective
    Perm.ofSubtype (fun σ x => Perm.ofSubtype_apply_of_mem σ x.property)
    (fun σ x h => Perm.ofSubtype_apply_of_not_mem σ (fun hx => h ⟨x,hx⟩ rfl))
  refine ⟨Q,fun σ => ?_⟩
  rw [hits_eq,numCycles_eq_card_cycleSets]
  apply image_card
  intro i j
  rw [cycleSet_eq_iff,cycleSet_eq_iff]
  exact hQ _ _ _

end Trail
