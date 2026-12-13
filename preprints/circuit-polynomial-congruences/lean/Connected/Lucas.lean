import Connected.Initial
/-! Identify the isolated two-block correction by Lucas, avoiding any choice of coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Connected
open Finset
open Polynomial AlonTarsiOrders Cumulants
variable {A : Type} [Fintype A] [DecidableEq A]
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
variable {G H : Pile A} {W w : Pile A → ℤ[X]}

open Terraces (modJ)

lemma weight_for_two (r : Finset A → (ZMod p)[X]) {a b : A} (hab : a ≠ b) :
    (∏ t ∈ present (types A) {a,b}, r t) * (∏ t ∈ present (types A) ∅, r t) =
     r {a,b} * (∏ t ∈ present (types A) {a}, r t) * ∏ t ∈ present (types A) {b}, r t := by
  let S := present (types A) {a}
  let T := present (types A) {b}
  have he : present (types A) {a,b} = insert {a,b} (S ∪ T) := by
    ext u
    simp only [S,T,present,mem_filter,mem_types,mem_insert,mem_union,Finset.subset_iff,mem_singleton]
    have hpair : #{a,b} = 2 := card_pair hab
    by_cases h : u = {a,b}
    · subst u; simp [hpair]
    have hn : ¬ (a ∈ u ∧ b ∈ u ∧ ∀ i ∈ u, i = a ∨ i = b) := by
      rintro ⟨h₁,h₂,h₃⟩
      apply h
      ext i
      simp only [mem_insert,mem_singleton]
      grind
    grind
  have h₀ : present (types A) ∅ = S ∩ T := by
    ext u
    simp only [S,T,present,mem_filter,mem_inter,Finset.subset_iff,notMem_empty,mem_singleton]
    grind
  have hn : ({a,b} : Finset A) ∉ S ∪ T := by
    simp only [S,T,present,mem_union,mem_filter,Finset.subset_iff,mem_insert,mem_singleton]
    rintro (⟨_,h⟩|⟨_,h⟩)
    · exact hab (h (Or.inr rfl)).symm
    · exact hab (h (Or.inl rfl))
  rw [he,h₀,prod_insert hn,mul_assoc,prod_union_inter,← mul_assoc]

lemma Input.two (h : Input p m W w) {a b : A} (hab : a ≠ b) :
    modJ p (p*2+m) * modJ p m = red p (w {{a,b}}) * modJ p (p+m) * modJ p (p+m) := by
  have e (S : Finset A) :
      ∏ t ∈ present (types A) S, red p (w {t}) = modJ p (p*#S+m) := by
    rw [← h.prod (show present (types A) S ⊆ types A from filter_subset ..)]
    exact congrArg (red p) (h.full S)
  simpa only [e,card_pair hab,card_empty,card_singleton,mul_zero,zero_add,mul_one] using
    weight_for_two (fun t => red p (w {t})) hab

lemma lucas_two (p m : ℕ) [Fact p.Prime] :
    modJ p (p*2+m) * modJ p m =
      (X^p-X)^p * modJ p (p+m) * modJ p (p+m) := by
  rw [show p*2+m=p+(p+m) by ring,Terraces.lucas,Terraces.lucas]
  simp only [Nat.cast_add,ZMod.natCast_self,zero_add,pow_add]
  ring

lemma Input.pairEq (h : Input p m W w) (t : Finset A) (ht : #t = 2) :
    red p (w {t}) = (X^p-X)^p := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp ht
  have he := (h.two hab).symm.trans (lucas_two p m)
  exact mul_right_cancel₀ (star_nonzero p (p+m)) (mul_right_cancel₀ (star_nonzero p (p+m)) he)

def pair (p : ℕ) [Fact p.Prime] : Loc p := loc p (X^p-X)^p

lemma pair_unit (p : ℕ) [Fact p.Prime] : IsUnit (pair p) :=
  (defect_unit p).pow _

lemma Input.seed (h : Input p m W w) (t : Finset A) (ht : #t = 2) :
    (p:Loc p) ∣ loc p (w {t}) * Ring.inverse (pair p) - 1 := by
  have e : (p:ℤ[X]) ∣ w {t} - (X^p-X)^p := by
    rw [← red_prime,_root_.map_sub,h.pairEq t ht]
    change _ - ((X^p-X)^p : ℤ[X]).map (Int.castRingHom (ZMod p)) = 0
    simp
  have hh := dvd_mul_of_dvd_left (_root_.map_dvd (loc p) e) (Ring.inverse (pair p))
  rwa [_root_.map_natCast,_root_.map_sub,_root_.map_pow,sub_mul,
    show (loc p (X^p-X))^p = pair p from rfl,Ring.mul_inverse_cancel _ (pair_unit p)] at hh

def progression (p m : ℕ) [Fact p.Prime] (b : ℕ) := loc p (circuitPolyStar (p*b+m))

def Inputs (p m : ℕ) := ∀ n, ∃ W w : Pile (Fin n) → ℤ[X], Input p m W w

theorem Inputs.smooth (h : Inputs p m) : Smooth (p:Loc p) 0 (Cumulants.next (progression p m) (pair p)) := by
  apply interpolation
  intro n
  obtain ⟨W,w,hw⟩ := h n
  exact ⟨_,_,hw.model,fun S => congrArg (loc p) (hw.full S),hw.seed⟩

theorem Inputs.rect (h : Inputs p m) {u v s t : ℕ} (hu : p^s ∣ u) (hv : p^t ∣ v) :
    (p:ℤ[X])^(1+s+t) ∣ circuitPolyStar (p*(u+v)+m)*circuitPolyStar m -
      (X^p-X)^(p*(u*v))*circuitPolyStar (p*u+m)*circuitPolyStar (p*v+m) := by
  apply descend
  have he := four (A:=progression p m) (fun b => star_unit p (p*b+m)) (pair_unit p) h.smooth hu hv
  simp only [progression,pair,mul_zero,zero_add,← pow_mul] at he
  simpa only [_root_.map_sub,_root_.map_mul,_root_.map_pow] using he

end Connected
