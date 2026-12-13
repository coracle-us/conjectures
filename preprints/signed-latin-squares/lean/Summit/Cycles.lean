import Summit.Central
/-! Coordinates on the maximal cycles of an arbitrary p-element. -/
set_option autoImplicit false
noncomputable section
namespace Summit
open Equiv Function AlonTarsiOrders
open Rotation (Space)
variable {V : Type} [Fintype V] {N : ℕ} [NeZero N] {g : Perm V}

abbrev Labels (g : Perm V) := Quotient (Perm.SameCycle.setoid g)

def run (g : Perm V) (z : ZMod N × Labels g) : V := (g^z.1.val) z.2.out

omit [Fintype V] [NeZero N] in
lemma label_run (z : ZMod N × Labels g) :
    Quotient.mk (Perm.SameCycle.setoid g) (run g z) = z.2 := by
  refine Eq.trans ?_ (Quotient.out_eq z.2)
  apply Quotient.sound
  exact (Perm.SameCycle.refl g z.2.out).pow_left

lemma run_bij (h : ∀ v, minimalPeriod g v=N) :
    Bijective (run (N:=N) g) := by
  constructor
  · rintro ⟨x,i⟩ ⟨y,j⟩ e
    have eq : i = j := (label_run (x,i)).symm.trans ((congrArg
      (Quotient.mk (Perm.SameCycle.setoid g)) e).trans (label_run (y,j)))
    subst j
    refine Prod.ext (ZMod.val_injective N ?_) rfl
    apply iterate_injOn_Iio_minimalPeriod (f:=g) (x:=i.out)
    · rw [Set.mem_Iio,h]
      exact x.val_lt
    · rw [Set.mem_Iio,h]
      exact y.val_lt
    · simpa only [run,Perm.coe_pow] using e
  · intro v
    let i : Labels g := Quotient.mk _ v
    have sc : g.SameCycle i.out v := Quotient.exact i.out_eq
    obtain ⟨j,he⟩ := sc.exists_nat_pow_eq
    refine ⟨(j,i),Eq.trans ?_ he⟩
    change (g^(j:ZMod N).val) i.out = _
    rw [Perm.coe_pow,Perm.coe_pow,ZMod.val_natCast]
    exact (show IsPeriodicPt g N i.out by rw [← h i.out]; exact isPeriodicPt_minimalPeriod _ _).iterate_mod_apply j

omit [Fintype V] in
lemma run_succ (h : ∀ v, minimalPeriod g v=N) (x : ZMod N) (i : Labels g) :
    g (run g (x,i)) = run g (x+1,i) := by
  change g ((g^x.val) i.out) = (g^(x+1).val) i.out
  have hx : (x+1).val = x.val.succ % N := by
    rw [← ZMod.val_natCast,Nat.cast_succ,ZMod.natCast_zmod_val]
  rw [hx,Perm.coe_pow,Perm.coe_pow,
    (show IsPeriodicPt g N i.out by rw [← h i.out];exact isPeriodicPt_minimalPeriod _ _).iterate_mod_apply,
    iterate_succ_apply']

variable {p k : ℕ} [Fact p.Prime]

omit [Fintype V] in
lemma period_long (hg : g^(p^k*p)=1) (hn : ∀ v, (g^(p^k)) v ≠ v) (v : V) :
    minimalPeriod g v=p^k*p := by
  rw [← pow_succ] at hg ⊢
  have h : IsPeriodicPt g (p^(k+1)) v := by
    change g^[p^(k+1)] v = v
    rw [← Perm.coe_pow,hg, Perm.one_apply]
  obtain ⟨j,hj,e⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp h.minimalPeriod_dvd
  rcases hj.eq_or_lt with hj|hj
  · exact e.trans (congrArg _ hj)
  have hh : IsPeriodicPt g (p^k) v :=
    isPeriodicPt_iff_minimalPeriod_dvd.mpr (e.symm ▸ Nat.pow_dvd_pow p (Nat.le_of_lt_succ hj))
  exact (hn v (by rw [Perm.coe_pow];exact hh)).elim

/-- No order on the long or short orbits is needed. -/
theorem split_top [DecidableEq V] (hg : g^(p^k*p)=1) (hn : g^(p^k) ≠ 1) :
    ∃ (A M : Type) (_ : Fintype A) (_ : Fintype M) (σ : Perm M)
      (e : Space (p^k*p) A M ≃ V), 0 < Fintype.card A ∧ σ^(p^k)=1 ∧
      ∀ v, g (e v) = e (turn (p^k*p) A σ v) := by
  classical
  let P : V → Prop := fun x => (g^(p^k)) x ≠ x
  have hP (x) : P (g x) ↔ P x := by
    unfold P
    rw [show (g^(p^k)) (g x) = g ((g^(p^k)) x) from
        DFunLike.congr_fun ((Commute.refl g).pow_left (p^k)).eq x, g.injective.ne_iff]
  let D := {x // P x}
  let M := {x // ¬P x}
  let f : Perm D := g.subtypePerm hP
  let σ : Perm M := g.subtypePerm (fun x => not_congr (hP x))
  have h1 : f^(p^k*p)=1 := by
    ext x
    unfold f
    rw [Perm.subtypePerm_pow]
    exact DFunLike.congr_fun hg x.val
  have h2 (x : D) : (f^(p^k)) x ≠ x := by
    unfold f
    rw [Perm.subtypePerm_pow]
    exact fun e => x.2 (congrArg Subtype.val e)
  have h3 : σ^(p^k)=1 := by
    ext x
    unfold σ
    rw [Perm.subtypePerm_pow]
    exact not_not.mp x.2
  have h4 := period_long h1 h2
  have ho : Nonempty D := by
    by_contra h
    apply hn
    exact Equiv.ext fun x => Classical.byContradiction fun z => h ⟨⟨x,z⟩⟩
  let A := Labels f
  let _ : Fintype A := Fintype.ofFinite _
  let E : ZMod (p^k*p) × A ≃ D := Equiv.ofBijective _ (run_bij h4)
  let e : Space (p^k*p) A M ≃ V := (Equiv.sumCongr E (Equiv.refl M)).trans (sumCompl P)
  refine ⟨A,M,inferInstance,inferInstance,σ,e, Fintype.card_pos_iff.mpr
    ⟨Quotient.mk _ ho.some⟩,h3,?_⟩
  rintro (⟨x,i⟩ | v)
  · exact congrArg Subtype.val (run_succ h4 x i)
  · rfl

end Summit
