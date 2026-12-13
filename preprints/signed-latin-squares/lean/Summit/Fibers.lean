import Summit.Lift
/-! Displacements of one and p lifted circuits. -/
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] [st : Stage p]

open Rotation (reach reach_spec pathForm sumForm sumForm_apply skew_zero_sum skew_ne_sum)
variable {Q : Type} [Fintype Q] [DecidableEq Q]
variable (π : Perm Q)
section
variable (q : Q) (d : Q → Big p)
lemma base_zero (b : Q → ZMod p) (h0 : ∑ i ∈ cycleSet π q, b i = 0) (u : ZMod p) :
    ∑ y ∈ cycleSet (skew π b) (u,q), d y.2 =
      ∑ i ∈ cycleSet π q, d i := by
  let F (i : Q) := (skew π b ^ reach π q i) (u,q)
  have hi (i : Q) : F i ∈ cycleSet (skew π b) (u,q) :=
    mem_cycleSet.mpr (Perm.sameCycle_pow_right.2 (.refl _ _))
  have hs (i : Q) (h : i ∈ cycleSet π q) : (F i).2 = i := by
    simp only [F, skew_pow_apply,reach_spec π q h]
  have eq : cycleSet (skew π b) (u,q) = (cycleSet π q).image F := by
    ext y
    constructor
    · intro hy
      have hj : y.2 ∈ cycleSet π q := by
        rw [← image_snd_cycleSet_skew π b u]
        exact mem_image_of_mem _ hy
      refine mem_image.mpr ⟨y.2,hj,Prod.ext ?_ (hs _ hj)⟩
      have he : cycleSet π y.2 = cycleSet π q :=
        (cycleSet_eq_iff.mpr (mem_cycleSet.mp hj)).symm
      apply eq_of_sameCycle_skew π b y.2 (by rw [he,h0])
      rw [show ((F y.2).1, y.2) = F y.2 from Prod.ext rfl (hs _ hj).symm,Prod.eta]
      exact (mem_cycleSet.mp (hi _)).symm.trans (mem_cycleSet.mp hy)
    · intro hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact hi _
  rw [eq,sum_image]
  · exact sum_congr rfl fun i h => congrArg d (hs i h)
  · intro i hi' j hj' e
    rw [← hs i hi', e,hs j hj']

lemma base_ne (b : Q → ZMod p) (hn : ∑ i ∈ cycleSet π q, b i ≠ 0) :
    ∑ y ∈ cycleSet (skew π b) (0,q), d y.2 =
      (p:Big p) * ∑ i ∈ cycleSet π q, d i := by
  have eq : cycleSet (skew π b) (0,q) = univ ×ˢ cycleSet π q := by
    ext y
    simp only [mem_product,mem_univ,true_and]
    constructor
    · intro h
      rw [← image_snd_cycleSet_skew π b 0]
      exact mem_image_of_mem _ h
    · intro h
      have he : cycleSet π y.2 = cycleSet π q :=
        (cycleSet_eq_iff.mpr (mem_cycleSet.mp h)).symm
      rw [← image_snd_cycleSet_skew π b 0] at h
      obtain ⟨⟨u,r⟩,hr,ey⟩ := mem_image.mp h
      change r = y.2 at ey
      subst r
      exact mem_cycleSet.mpr ((mem_cycleSet.mp hr).trans
        (sameCycle_skew_of_ne π b _ (by rw [he]; exact hn) u y.1))
  rw [eq,sum_product]
  change ∑ _x : ZMod p, (∑ i ∈ cycleSet π q, d i) = _
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]

end
lemma fiber_eq_packet (q : Q) (c : Q → Big p) (d b : Q → ZMod p) :
    (∏ C ∈ cycleSets (skew π b) with C.image Prod.snd = cycleSet π q,
      W (∑ i ∈ C, (c i.2 + up p (d i.2 * i.1)))) =
      loaded (∑ i ∈ cycleSet π q, c i) (∑ i ∈ cycleSet π q, d i) (sumForm (cycleSet π q) b) (pathForm π q d b) := by
  rw [Rotation.lift_fiber,loaded,sumForm_apply]
  split_ifs with h
  · rw [prod_image]
    · exact prod_congr rfl (fun u _ => by rw [sum_add_distrib,← map_sum,base_zero π q c b h,skew_zero_sum π q d b h])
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
    rw [e,prod_singleton,sum_add_distrib,← map_sum,base_ne π q c b h,skew_ne_sum π q d b h]

lemma tour_skew_acts (hp2 : p ≠ 2) (c : Q → Big p) (d : Q → ZMod p) :
    Acts p (fun b : Q → ZMod p => tour (skew π b) (fun y => c y.2 + up p (d y.2 * y.1))) := by
  let f (S : Finset Q) (b : Q → ZMod p) :=
    ∏ C ∈ cycleSets (skew π b) with C.image Prod.snd = S, W (∑ i ∈ C, (c i.2 + up p (d i.2 * i.1)))
  have good : ∀ C ∈ cycleSets π, Acts p (f C) := by
    intro C hC
    obtain ⟨q,rfl⟩ := mem_cycleSets.mp hC
    have ee : f (cycleSet π q) = fun b => loaded (∑ i ∈ cycleSet π q, c i) (∑ i ∈ cycleSet π q, d i)
        (sumForm (cycleSet π q) b) (pathForm π q d b) :=
      funext (fiber_eq_packet π q c d)
    rw [ee]
    exact acts_loaded hp2 _ _ _ _
  have e (b : Q → ZMod p) :
      tour (skew π b) (fun y => c y.2 + up p (d y.2 * y.1)) = ∏ S ∈ cycleSets π, f S b := by
    have maps : ∀ C ∈ cycleSets (skew π b), C.image Prod.snd ∈ cycleSets π := by
      intro C hc
      obtain ⟨⟨u,q⟩,rfl⟩ := mem_cycleSets.mp hc
      rw [image_snd_cycleSet_skew]
      exact cycleSet_mem_cycleSets ..
    exact (Finset.prod_fiberwise_of_maps_to (g:=fun C => C.image Prod.snd)
      maps (fun C => W (∑ i ∈ C, (c i.2 + up p (d i.2 * i.1))))).symm
  simp_rw [e]
  exact acts_prod (cycleSets π) good

theorem sum_tour_skew (hp2 : p ≠ 2) (c : Q → Big p) (d : Q → ZMod p) :
    ∑ b : Q → ZMod p, tour (skew π b) (fun y => c y.2 + up p (d y.2 * y.1)) ∈ jet p ^ Fintype.card Q := by
  simpa only [Module.finrank_pi] using (tour_skew_acts π hp2 c d).total


end Summit

