import Schaper.Extract
import Rect.Relabel
/-! # Lifting a derivative estimate through alternating tests -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
noncomputable section
namespace Schaper

variable {m n k a p z : ℕ} {P : ZPoly n}
lemma op_zero (P : ZPoly n) : op 0 P = 0 := by
  apply check_all; intro A
  rw [atM,ev_op,fis_zero_left,map_zero]

lemma op_perm (v u : Fin k → Fin n) (ρ κ : Perm (Fin k))
    (h : Depth p a (op (cut v u) P)) : Depth p a (op (cut (v ∘ ρ) (u ∘ κ)) P) := by
  have he : cut (v ∘ ρ) (u ∘ κ) =
      C (sgn ρ) * (C (sgn κ) * cut v u) := by
    change ((((gen n).submatrix v u).submatrix id κ).submatrix ρ id).det = _
    rw [Matrix.det_permute,Matrix.det_permute']
    simp [sgn,cut]
  rw [he,op_C_mul,op_C_mul]
  exact (h.right _).right _

lemma op_full (v u : Fin n → Fin n)
    (h : Depth p a (op (headD n n) P)) : Depth p a (op (cut v u) P) := by
  by_cases hv : Function.Injective v
  · by_cases hu : Function.Injective u
    · let ρ := Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv)
      let κ := Equiv.ofBijective u (Finite.injective_iff_bijective.mp hu)
      rw [head_full] at h
      exact op_perm id id ρ κ h
    · rw [cut_zero_col v u hu,op_zero]; exact depth_zero _ _ _
  · rw [cut_zero_row v u hv,op_zero]; exact depth_zero _ _ _

lemma skip (v : Fin m → Fin (m+1)) (hv : Function.Injective v) :
    ∃ (i : Fin (m+1)) (ρ : Perm (Fin m)), v = i.succAbove ∘ ρ := by
  have h : ¬ Function.Surjective v := by
    intro H
    have hm := Fintype.card_le_of_surjective _ H
    simp at hm
  unfold Function.Surjective at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  choose f hf using fun l => Fin.exists_succAbove_eq (hi l)
  have hf' : Function.Injective f := fun x y e =>
    hv ((hf x).symm.trans ((congrArg i.succAbove e).trans (hf y)))
  exact ⟨i,Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf'),
    funext fun l => (hf l).symm⟩

lemma op_co {P : ZPoly (m+1)} (v u : Fin m → Fin (m+1))
    (h : ∀ i j, Depth p a (op (co i j) P)) : Depth p a (op (cut v u) P) := by
  by_cases hv : Function.Injective v
  · by_cases hu : Function.Injective u
    · obtain ⟨i,ρ,rfl⟩ := skip v hv
      obtain ⟨j,κ,rfl⟩ := skip u hu
      apply op_perm
      have t := h i j
      rw [co_eq,op_C_mul] at t
      generalize i.val+j.val = m' at *
      have tt := t.right (C ((-1:ℤ)^m'))
      rw [←mul_assoc,←map_mul,←pow_add,←two_mul,pow_mul,show (-1:ℤ)^2=1 by decide,
        one_pow,map_one,one_mul] at tt
      exact tt
    · rw [cut_zero_col v u hu,op_zero]; exact depth_zero _ _ _
  · rw [cut_zero_row v u hv,op_zero]; exact depth_zero _ _ _

def Test (p a k : ℕ) (P : ZPoly n) :=
  ∀ v u : Fin k → Fin n, Depth p a (op (cut v u) P)

lemma test_small (hk : n < k) (P : ZPoly n) : Test p a k P := by
  intro v u
  have hv : ¬Function.Injective v := fun g => hk.not_ge (by
    simpa using Fintype.card_le_of_injective _ g)
  rw [cut_zero_row v u hv,op_zero]; exact depth_zero _ _ _

lemma Test.more (h : Test p a k P) (hm : k ≤ m) : Test p a m P := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ l _ ih =>
    intro v u
    rw [cut,Matrix.det_succ_column_zero,op_sum,depth_iff]
    apply Divided.sum
    intro i _
    let z := (-1:ℤ)^i.val
    change Divided _ _ (op ((-1:ZPoly n)^i.val * X (v i,u 0) *
      cut (v ∘ i.succAbove) (u ∘ Fin.succ)) P)
    rw [op_mul]
    exact depth_iff.mp ((ih _ _).op _)

lemma Test.lift (h : Test p a k P) (B : Table n) (v u : Fin k → Fin n) :
    (p:ℤ)^a ∣ ∑ π : Perm (Fin k), sgn π * pair (B+links v u π) P := by
  have H := h v u B
  rw [as_fis,adj_op,cut_links,mul_sum,fis_sum_left] at H
  simpa only [monomial_mul_monomial,one_mul,fis_monomial,pair,mul_comm,
    mul_left_comm,mul_assoc] using H

lemma alt_pair (P : ZPoly n) (B : Table n) (v u : Fin m → Fin n) (τ : Perm (Fin m))
    (e : Fin k ↪ Fin m) :
    ∃ A : Table n, alt (fun σ => pair (B+links v u σ) P) τ e =
      ∑ π : Perm (Fin k), sgn π * pair (A + links (v ∘ e) (u ∘ τ ∘ e) π) P := by
  classical
  let S := univ.map e
  let f := fun i => Finsupp.single (v i,u (τ i)) (1 : ℕ)
  refine ⟨B + ∑ i ∈ Sᶜ, f i,?_⟩
  rw [alt]
  refine sum_congr rfl fun π _ => ?_
  have hh : links v u (τ * π.viaEmbedding e) =
      ∑ i ∈ Sᶜ, f i + links (v ∘ e) (u ∘ τ ∘ e) π := by
    rw [links,arm,←sum_compl_add_sum S]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have hne : i ∉ Set.range e := by simpa [S] using hi
      rw [Perm.mul_apply,Perm.viaEmbedding_apply_of_notMem _ _ _ hne]
    · rw [show S = _ from rfl, sum_map]
      simp only [Perm.mul_apply,Perm.viaEmbedding_apply,links,arm,Function.comp_apply]
  rw [hh,add_assoc]


variable [hp : Fact p.Prime]
lemma cost_one (hm : 0 < m) (hk : 0 < k) (h : (p-1)*k < m) :
    1 ≤ factorialMin p m k := by
  rw [factorialMin_eq hk,factorialMinFormula]
  have hh := (fmTerm_one_bounds (r:=m) hp.out.one_lt hk).2
  have g : 1 ≤ fmTerm p m k 1 := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero (by omega : fmTerm p m k 1 ≤ 0),mul_zero,zero_add] at hh
    rw [Nat.sub_mul,one_mul] at h
    omega
  exact g.trans (single_le_sum (f := fmTerm p m k) (fun _ _ => Nat.zero_le _)
    (by simp [hm] : 1 ∈ Ico 1 (m+1)))

lemma divisor_routes (hP : Depth p a P) (H : Test p (a+1) k P)
    (B : Table n) (v u : Fin m → Fin n) (hm : (p-1)*(k-1) < m) :
    (p:ℤ)^(a+1) ∣ ∑ τ, pair (B + links v u τ) P := by
  apply straighten (p:=p) (by omega)
  intro l hl e τ
  obtain ⟨C,hc⟩ := alt_pair P B v u τ e
  rw [hc]
  by_cases hk : k ≤ l
  · exact dvd_mul_of_dvd_right ((H.more hk).lift C _ _) _
  · have ht : Test p a l P := fun v u => hP.op _
    have hc' := cost_one (by omega) hl
      ((Nat.mul_le_mul_left (p-1) (by omega : l ≤ k-1)).trans_lt hm)
    rw [add_comm,pow_add]
    exact mul_dvd_mul (pow_dvd_pow _ hc') (ht.lift C _ _)

omit hp in
lemma signed_out {c t : ℤ} {s : ℕ} (h : c ∣ t * (-1)^s) : c ∣ t := by
  have q : ((-1:ℤ)^s)*(-1)^s = 1 := by rw [←pow_add,←two_mul,pow_mul];simp
  simpa only [mul_assoc,q,mul_one] using h.mul_right ((-1)^s)

omit hp in
theorem shorten {xs : List ℕ} (h : Depth p a (flag n xs)) :
    Depth p a (flag (n+1) (xs.map Nat.succ)) := by
  intro M
  by_cases he : (flag (n+1) (xs.map Nat.succ)).coeff M = 0
  · simp [pair,he]
  obtain ⟨s,_,v,u,B,eq⟩ := contract_at M he
  apply signed_out (s:=s)
  rw [eq]; exact dvd_mul_of_dvd_right (dvd_sum fun _ _ => h _) _

omit hp in
theorem corner {xs : List ℕ} (h : Depth p a (flag n xs)) (M : Table (n+1)) :
    ((M (0,0))! : ℤ) * (p:ℤ)^a ∣ pair M (flag (n+1) (xs.map Nat.succ)) := by
  by_cases he : (flag (n+1) (xs.map Nat.succ)).coeff M = 0
  · simp [pair,he]
  obtain ⟨s,_,v,u,B,eq⟩ := contract_at M he
  apply signed_out (s:=s)
  rw [eq]; exact mul_dvd_mul_left _ (dvd_sum fun _ _ => h _)

theorem deepen {xs : List ℕ} (hk : 1 ≤ k) (hs : k*(p-1) < xs.length)
    (h : Depth p a (flag n xs)) (H : Test p (a+1) k (flag n xs)) :
    Depth p (a+1) (flag (n+1) (xs.map Nat.succ)) := by
  intro M
  by_cases he : (flag (n+1) (xs.map Nat.succ)).coeff M = 0
  · simp [pair,he]
  obtain ⟨s,hL,v,u,B,eq⟩ := contract_at M he
  by_cases hd : p ≤ M (0,0)
  · rw [pow_succ']
    refine (mul_dvd_mul_right ?_ _).trans (corner h M)
    exact_mod_cast Nat.dvd_factorial hp.out.pos hd
  apply signed_out (s:=s)
  rw [eq]
  apply dvd_mul_of_dvd_right
  apply divisor_routes h H
  rw [Nat.mul_sub, mul_one, mul_comm]
  have hg : p-1 ≤ k*(p-1) := Nat.le_mul_of_pos_left _ hk
  omega

omit hp in
lemma Bound.up {xs : List ℕ} (h : Bound p a xs) : Bound p a (xs.map Nat.succ) := by
  intro n
  cases n with
  | zero =>
    cases xs with
    | nil => exact h _
    | cons k ks =>
      simp only [List.map_cons,flag_cons,headD,dite_eq_right (by omega : ¬k.succ ≤ 0),
        zero_mul]
      exact depth_zero _ _ _
  | succ n => exact shorten (h n)
end Schaper
end
