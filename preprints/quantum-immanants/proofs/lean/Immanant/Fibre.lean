import Immanant.Cycle
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Immanant
open Finset Equiv
variable {K : Type} [Field K] {v : K} {n r : ℕ}


def first : W 5 := Equiv.swap 0 1

lemma first_ne : first ≠ 1 := by
  intro h
  exact (by decide : first 0 ≠ (1 : W 5) 0) (congrArg (fun w : W 5 => w 0) h)

lemma stabilizes (p : W 5) (h : b0 ∘ p = b0) : p = 1 ∨ p = first := by
  have hn (i : Ix) : b0 (p i) = b0 i := congrFun h i
  have h0 : p 0 = 0 ∨ p 0 = 1 :=
    (by decide : ∀ i : Ix, b0 i = b0 0 → i = 0 ∨ i = 1) _ (hn 0)
  have h1 : p 1 = 0 ∨ p 1 = 1 :=
    (by decide : ∀ i : Ix, b0 i = b0 1 → i = 0 ∨ i = 1) _ (hn 1)
  have h2 : p 2 = 2 := (by decide : ∀ i : Ix, b0 i = b0 2 → i=2) _ (hn 2)
  have h3 : p 3 = 3 := (by decide : ∀ i : Ix, b0 i = b0 3 → i=3) _ (hn 3)
  have h4 : p 4 = 4 := (by decide : ∀ i : Ix, b0 i = b0 4 → i=4) _ (hn 4)
  have hne : p 0 ≠ p 1 := p.injective.ne (by decide)
  rcases h0 with h0|h0 <;> rcases h1 with h1|h1
  · exact (hne (h0.trans h1.symm)).elim
  · exact Or.inl (Equiv.ext (by intro i;fin_cases i <;> assumption))
  · exact Or.inr (Equiv.ext (by intro i;fin_cases i <;> assumption))
  exact (hne (h0.trans h1.symm)).elim

lemma fibre_eq {w p : W 5} (h : b0 ∘ w = b0 ∘ p) : w = p ∨ w = first * p := by
  have he : b0 ∘ ⇑(w * p⁻¹) = b0 := by
    rw [Perm.coe_mul,← Function.comp_assoc,h]
    funext i
    simp
  rcases stabilizes _ he with hx|hx
  · exact Or.inl (mul_inv_eq_one.mp hx)
  exact Or.inr ((mul_inv_eq_iff_eq_mul).mp hx)

lemma fibre (p : W 5) {u : U} (hu : b0 ∘ p = u) (f : W 5 → K) (x : K) :
    (∑ w : W 5, f w * (if b0 ∘ w = u then x else 0)) = (f p + f (first*p))*x := by
  subst u
  have hn : p ≠ first*p := fun h => first_ne (mul_right_cancel (h.symm.trans (one_mul p).symm))
  have he : b0 ∘ ⇑(first*p) = b0 ∘ p := by
    rw [Perm.coe_mul,← Function.comp_assoc,show b0 ∘ first = b0 by decide]
  rw [← sum_subset (subset_univ ({p,first*p} : Finset (W 5))),sum_pair hn,
    ite_eq_left rfl,ite_eq_left he,add_mul]
  intro w _ hw
  have h : b0 ∘ ⇑w ≠ b0 ∘ p := by
    intro e
    apply hw
    simpa only [mem_insert,mem_singleton] using fibre_eq e
  rw [ite_eq_right h,mul_zero]

lemma sel_sum (v : K) (b : U) :
    sel v b = (if b = cA then -(1+v) else 0) + (if b = cB then -v*(1+v) else 0) +
      (if b = cC then 1 else 0) + (if b = cD then 1 else 0) +
      (if b = cE then v else 0) + (if b = cF then v else 0) := by
  by_cases h : six b
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := {decide := true}) [sel]
  simp only [six,not_or] at h
  obtain ⟨a,b,c,d,e,f⟩ := h
  simp [sel,a,b,c,d,e,f]

theorem trace_zero (hv : v ≠ 0) {f : W 5 → K} (hf : Cyclic v f) :
    (∑ w : W 5, f w * sel v (b0 ∘ w)) = 0 := by
  simp only [sel_sum,mul_add,sum_add_distrib]
  rw [fibre p12354 (show b0 ∘ p12354 = cA by decide),
    fibre p12453 (show b0 ∘ p12453 = cB by decide),
    fibre p13245 (show b0 ∘ p13245 = cC by decide),
    fibre p13254 (show b0 ∘ p13254 = cD by decide),
    fibre p31245 (show b0 ∘ p31245 = cE by decide),
    fibre p31254 (show b0 ∘ p31254 = cF by decide),
    show first*p12354=p21354 by rw [Perm.ext_iff];decide,
    show first*p12453=p21453 by rw [Perm.ext_iff];decide,
    show first*p13245=p23145 by rw [Perm.ext_iff];decide,
    show first*p13254=p23154 by rw [Perm.ext_iff];decide,
    show first*p31245=p32145 by rw [Perm.ext_iff];decide,
    show first*p31254=p32154 by rw [Perm.ext_iff];decide]
  simpa only [mul_add] using four_coefficients hf hv

lemma mono_unique {a : U} (ha : Monotone a) (h : (List.ofFn a).Perm (List.ofFn b0)) :
    a = b0 := by
  rw [← List.ofFn_inj]
  exact List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (List.pairwise_ofFn.mpr (by
    intro i j hij; exact ha hij.le)) (List.pairwise_ofFn.mpr (by
    intro i j hij; exact b0_mono hij.le)) h

theorem annihilate_im (hv : v ≠ 0) {p : FreeX K} (hp : p ∈ admissibleX v) :
    ev (witness v) p = 0 := by
  obtain ⟨r,a,b,f,ha,hb,hf,rfl⟩ := hp
  by_cases hr : r=5
  · subst r
    simp only [imX,map_sum,map_smul,smul_eq_mul,ev_mono]
    by_cases h : a=b0 ∧ b=b0
    · obtain ⟨rfl,rfl⟩ := h
      simpa only [witness_sorted] using trace_zero hv hf
    refine sum_eq_zero fun w _ => mul_eq_zero_of_right _ ?_
    by_contra hn
    obtain ⟨x,y⟩ := witness_support hv hn
    exact h ⟨mono_unique ha x,mono_unique hb ((w.ofFn_comp_perm b).symm.trans y)⟩
  simp [imX,map_sum,ev_size _ hr]

end Immanant
