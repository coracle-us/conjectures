import Schaper.Pairs
/-! # The integral Specht form as a divided coefficient -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect SchaperQuestion
open scoped Nat
noncomputable section
namespace Schaper

variable {l : List ℕ}

lemma first_count_generic {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (r q : α → β) (sg : α → ℤ) :
    (∑ u, (∑ c, if r c = u then sg c else 0) * (∑ d, if q d = u then sg d else 0)) =
    ∑ w : {x : α × α // r x.1 = q x.2}, sg w.val.1 * sg w.val.2 := by
  let W := fun x : α × α => r x.1 = q x.2
  let F := fun x : α × α => sg x.1 * sg x.2
  have he : (∑ w : {x : α × α // W x}, F w.val) =
      ∑ c : α × α, if W c then F c else 0 := by
    rw [←sum_filter,Finset.sum_subtype _ (p:=W) (by simp)]
  change _ = ∑ w : {x : α × α // W x}, F w.val
  rw [he,Fintype.sum_prod_type]
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  simp only [ite_mul,zero_mul,Fintype.sum_ite_eq]
  simp [W,F,mul_ite,eq_comm]

lemma first_count (s t : Tableau l) :
    (∑ u, columnSum s u * columnSum t u) =
    ∑ w : Good s t, prodSign w.val :=
  first_count_generic (record s) (record t) (fun c => (Perm.sign c.1 : ℤ))

lemma second_count (s t : Tableau l) :
    (∑ w : Good s t, prodSign w.val) =
    unitSign s t * (∑ w : Routing s t, rowSign w.1) := by
  rw [mul_sum]
  symm
  apply Fintype.sum_equiv (Equiv.ofBijective _ (route_bij s t))
  exact fun x => (route_sign s t x).symm

lemma third_count (s t : Tableau l) :
    (∑ w : Routing s t, rowSign w.1) =
    pair (hist (tagged s t)) (flag l.sum l) := by
  rw [Fintype.sum_sigma,pair,expansion,coeff_sum,mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  dsimp only
  rw [sum_const,card_univ]
  let C := {e : Tableau l // ∀ i, paired τ (e i) = tagged s t i}
  have eq : ∀ inst : Fintype C, @Fintype.card C inst =
      if hist (paired τ) = hist (tagged s t) then mfact (hist (tagged s t)) else 0 := by
    intro inst
    exact (congrArg (@Fintype.card C) (Subsingleton.elim inst _)).trans
      (card_matches (tagged s t) (paired τ))
  rw [eq,coeff_monomial,nsmul_eq_mul]
  split_ifs <;> simp_all

theorem gram (s t : Tableau l) :
    (∑ u, columnSum s u * columnSum t u) =
    unitSign s t * pair (hist (tagged s t)) (flag l.sum l) := by
  rw [first_count,second_count,third_count]

lemma from_span {b : ℤ} {y : Ambient l}
    (h : ∀ s : Tableau l, b ∣ ∑ u, columnSum s u * y u)
    {x : Ambient l} (hx : x ∈ specht l) :
    b ∣ ∑ u, x u * y u := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨s,rfl⟩ := hx; exact h _
  | zero => simp
  | add x z _ _ a c =>
    simp only [Pi.add_apply,add_mul,sum_add_distrib]; exact dvd_add a c
  | smul a x _ ih =>
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sum]
    exact dvd_mul_of_dvd_right ih _

lemma layer {p i : ℕ} (h : Bound p i l) :
    divisibleLayer l p i = (specht l : Set (Ambient l)) := by
  ext x
  refine ⟨fun g => g.1, fun hx => ⟨hx,?_⟩⟩
  intro y hy
  apply from_span _ hx
  intro s
  simp_rw [mul_comm (columnSum s _)]
  apply from_span _ hy
  intro t
  rw [gram]
  exact dvd_mul_of_dvd_right (h l.sum _) _

theorem to_specht {p : ℕ} (h : Bound p 3 l) : AtLeastThree l p := by
  refine ⟨layer h,?_⟩
  intro i hi
  have h0 : Bound p i l := fun n => (h n).mono (by omega)
  have h1 : Bound p (i+1) l := fun n => (h n).mono hi
  rw [reduced,reduced,layer h0,layer h1]

end Schaper
end
