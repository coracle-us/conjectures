import Rotation.Lift
/-!
# Summing a second layer of translations
-/
set_option autoImplicit false
noncomputable section
namespace Rotation
open Finset Polynomial Equiv AlonTarsiOrders
variable {p : ℕ} [Fact p.Prime]
variable {Q : Type} [Fintype Q] [DecidableEq Q]
variable (π : Perm Q)

lemma lift_fiber (q : Q) (b : Q → ZMod p) :
    {C ∈ cycleSets (skew π b) | C.image Prod.snd = cycleSet π q} =
       univ.image (fun u => cycleSet (skew π b) (u,q)) := by
  ext C
  simp only [mem_filter,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨hc,he⟩
    have hm : q ∈ C.image Prod.snd := by rw [he]; exact self_mem_cycleSet _ _
    obtain ⟨⟨u,i⟩,hu,(eq : i = q)⟩ := mem_image.mp hm
    subst i
    exact ⟨u,(eq_cycleSet_of_mem hc hu).symm⟩
  · rintro ⟨u,rfl⟩
    exact ⟨cycleSet_mem_cycleSets ..,image_snd_cycleSet_skew ..⟩

lemma fiber_eq_packet (q : Q) (d b : Q → ZMod p) :
    (∏ C ∈ cycleSets (skew π b) with C.image Prod.snd = cycleSet π q,
      wt (∑ i ∈ C, d i.2 * i.1)) =
      packet (∑ i ∈ cycleSet π q, d i) (sumForm (cycleSet π q) b) (pathForm π q d b) := by
  rw [lift_fiber,packet,sumForm_apply]
  split_ifs with h
  · rw [prod_image]
    · unfold lifted
      exact prod_congr rfl (fun u _ => by rw [skew_zero_sum π q d b h])
    · intro x _ y _ e
      exact eq_of_sameCycle_skew π b q h (cycleSet_eq_iff.mp e)
  · have e : univ.image (fun u => cycleSet (skew π b) (u,q)) =
        {cycleSet (skew π b) (0,q)} := by
      ext C
      simp only [mem_image,mem_univ,true_and,mem_singleton]
      constructor
      · rintro ⟨u,rfl⟩
        exact cycleSet_eq_iff.mpr (sameCycle_skew_of_ne π b q h u 0)
      · rintro rfl
        exact ⟨0,rfl⟩
    rw [e,prod_singleton,skew_ne_sum π q d b h]

lemma tour_skew_acts (d : Q → ZMod p) :
    Acts p (fun b : Q → ZMod p => tour (skew π b) (fun y => d y.2 * y.1)) := by
  let f (S : Finset Q) (b : Q → ZMod p) :=
    ∏ C ∈ cycleSets (skew π b) with C.image Prod.snd = S, wt (∑ i ∈ C, d i.2 * i.1)
  have good : ∀ C ∈ cycleSets π, Acts p (f C) := by
    intro C hC
    obtain ⟨q,rfl⟩ := mem_cycleSets.mp hC
    have ee : f (cycleSet π q) = fun b => packet (∑ i ∈ cycleSet π q, d i)
        (sumForm (cycleSet π q) b) (pathForm π q d b) :=
      funext (fiber_eq_packet π q d)
    rw [ee]
    exact acts_packet _ _ _
  have e (b : Q → ZMod p) :
      tour (skew π b) (fun y => d y.2 * y.1) = ∏ S ∈ cycleSets π, f S b := by
    have maps : ∀ C ∈ cycleSets (skew π b), C.image Prod.snd ∈ cycleSets π := by
      intro C hc
      obtain ⟨⟨u,q⟩,rfl⟩ := mem_cycleSets.mp hc
      rw [image_snd_cycleSet_skew]
      exact cycleSet_mem_cycleSets ..
    exact (Finset.prod_fiberwise_of_maps_to (g:=fun C => C.image Prod.snd)
      maps (fun C => wt (∑ i ∈ C, d i.2 * i.1))).symm
  simp_rw [e]
  exact acts_prod (cycleSets π) good

theorem sum_tour_skew (d : Q → ZMod p) :
    ∑ b : Q → ZMod p, tour (skew π b) (fun y => d y.2 * y.1) ∈ jet p ^ Fintype.card Q := by
  simpa only [Module.finrank_pi] using (tour_skew_acts π d).total

end Rotation
