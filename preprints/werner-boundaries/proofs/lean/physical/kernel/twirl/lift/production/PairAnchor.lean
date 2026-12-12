import Discrete

/-! # An internal two-site change on a single block -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise
namespace WBBoundary.Production
variable {ι β : Type} [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] {q i j : ι}

variable {S : Finset ι} {P : Mat S} {k : ι} {e : Others q ≃ Levels S}

open scoped Classical
variable {π : Setoid ι} {f : ι → ι} {y : ι → Local S}

omit [Fintype β] [DecidableEq β] in
theorem internal_change {x : Ket ι β} (hx : BlockProduct π x)
    (hij : Quotient.mk π j = Quotient.mk π i) (a b : ℂ) :
    BlockProduct π (a • x - b • act (swap i j) x) := by
  obtain ⟨c,hc,hval⟩ := hx
  let B := Quotient.mk π i
  let σ := swap i j
  have hf : ∀ l, Quotient.mk π (σ l) = Quotient.mk π l := by
    intro l
    by_cases hi : l = i
    · rw [hi,show σ i = j from swap_apply_left _ _,hij]
    by_cases hj : l = j
    · rw [hj,show σ j = i from swap_apply_right _ _,hij]
    rw [show σ l = l from swap_apply_of_ne_of_ne hi hj]
  let d := fun (k : Quotient π) (u : Word ι β) =>
    if k = B then a * c k u - b * c k (move σ u) else c k u
  refine ⟨d,?_,?_⟩
  · intro k u v h
    have he : c k (move σ u) = c k (move σ v) := by
      apply hc
      exact fun l hl => h (σ l) ((hf l).trans hl)
    unfold d
    rw [hc k u v h,he]
  intro u
  have hfix (k : Quotient π) (hk : k ≠ B) : c k (move σ u) = c k u := by
    apply hc
    intro l hl
    have hi : l ≠ i := fun e => hk (by rw [← hl,e])
    have hj : l ≠ j := fun e => hk (by rw [← hl,e,hij])
    exact congrArg u (swap_apply_of_ne_of_ne hi hj)
  have hrest : ∏ k ∈ univ.erase B, c k (move σ u) = ∏ k ∈ univ.erase B, c k u :=
    prod_congr rfl fun _ hk => hfix _ (mem_erase.mp hk).1
  have hrest' : ∏ k ∈ univ.erase B, d k u = ∏ k ∈ univ.erase B, c k u :=
    prod_congr rfl fun _ hk => if_neg (mem_erase.mp hk).1
  change a * x u - b * act (swap i j) x u = _
  rw [act_apply,show (swap i j)⁻¹ = σ from swap_inv _ _,hval,hval,
    ← mul_prod_erase _ (fun k => c k u) (mem_univ B),
    ← mul_prod_erase _ (fun k => c k (move σ u)) (mem_univ B),
    ← mul_prod_erase _ (fun k => d k u) (mem_univ B),hrest,hrest']
  rw [show d B u = a * c B u - b * c B (move σ u) from if_pos rfl]
  ring

omit [Fintype β] [DecidableEq β] in
theorem split_pair (e : Others q ≃ β) (hij : Quotient.mk π j = Quotient.mk π i)
    (hne : i ≠ j) {x : Ket ι β} (hx : BlockProduct π x) (u : Local β)
    {v : ι → ℂ} (hadd : v i + v j ≠ 0)
    (hi : amplitude e i x = (v i + v j) • u)
    (hj : amplitude e j x = 0)
    (ho : ∀ k, k ≠ i → k ≠ j → amplitude e k x = v k • u) :
    ∃ w : Ket ι β, BlockProduct π w ∧
      ∀ k, amplitude e k w = v k • u := by
  let a := v i / (v i + v j)
  let b := v j / (v i + v j)
  have hab : a+b = 1 := by unfold a b; rw [← add_div,div_self hadd]
  refine ⟨_,internal_change hx hij a b,?_⟩
  intro k
  rw [map_sub,map_smul,map_smul,amplitude_act,sgn_swap hne,neg_one_smul,smul_neg,sub_neg_eq_add]
  by_cases hki : k = i
  · rw [hki,swap_apply_left,hi,hj,smul_zero,add_zero,smul_smul,div_mul_cancel₀ _ hadd]
  by_cases hkj : k = j
  · rw [hkj,swap_apply_right,hi,hj,smul_zero,zero_add,smul_smul,div_mul_cancel₀ _ hadd]
  rw [swap_apply_of_ne_of_ne hki hkj,← add_smul,hab,one_smul,ho k hki hkj]

end WBBoundary.Production
