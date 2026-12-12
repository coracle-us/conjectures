import Schaper.Rows
/-! # The column-matching bijection -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect SchaperQuestion
open scoped Nat
noncomputable section
namespace Schaper

variable {l : List ℕ}

abbrev record (s : Tableau l) (g : ColGroup l) : Record l := fun i => (g.val (s i)).1
abbrev Good (s t : Tableau l) :=
  {c : ColGroup l × ColGroup l // record s c.1 = record t c.2}
abbrev Routing (s t : Tableau l) :=
  Σ τ : Rows l, {e : Tableau l // ∀ i, paired τ (e i) = tagged s t i}

def source (s t : Tableau l) (e : Routing s t) : ColGroup l :=
  ⟨s.symm.trans e.2.1, fun x => by
    have h := congrArg Prod.fst (e.2.2 (s.symm x))
    change inCol (e.2.1 (s.symm x)) = inCol (s (s.symm x)) at h
    rw [Equiv.apply_symm_apply] at h
    exact (inCol_eq _ _).mp h⟩

def target (s t : Tableau l) (e : Routing s t) : ColGroup l :=
  ⟨(t.symm.trans e.2.1).trans (act e.1), fun x => by
    have h := congrArg Prod.snd (e.2.2 (t.symm x))
    change inCol (act e.1 (e.2.1 (t.symm x))) = inCol (t (t.symm x)) at h
    rw [Equiv.apply_symm_apply] at h
    exact (inCol_eq _ _).mp h⟩

def route (s t : Tableau l) (e : Routing s t) : Good s t :=
  ⟨(source s t e, target s t e), by
    funext i
    change (e.2.1 (s.symm (s i))).1 = (act e.1 (e.2.1 (t.symm (t i)))).1
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl⟩

lemma route_bij (s t : Tableau l) : Function.Bijective (route s t) := by
  constructor
  · rintro ⟨τ,⟨e,he⟩⟩ ⟨π,⟨f,hf⟩⟩ h
    have a : s.symm.trans e = s.symm.trans f := congrArg (fun g => g.val.1.val) h
    have b : (t.symm.trans e).trans (act τ) = (t.symm.trans f).trans (act π) :=
      congrArg (fun g => g.val.2.val) h
    have a' : e = f := by
      apply Equiv.ext
      intro i
      simpa using DFunLike.congr_fun a (s i)
    subst f
    have b' : τ = π := by
      apply act_injective
      apply Equiv.ext
      intro x
      simpa using DFunLike.congr_fun b (t (e.symm x))
    subst π
    rfl
  · rintro ⟨⟨c,d⟩,h⟩
    let e := s.trans c.1
    let f := t.trans d.1
    have hr : ∀ x, ((e.symm.trans f) x).1 = x.1 := by
      intro x
      have a : (f (e.symm x)).1 = (e (e.symm x)).1 := (congrFun h (e.symm x)).symm
      rw [Equiv.apply_symm_apply] at a
      exact a
    obtain ⟨τ,hτ⟩ := act_surj _ hr
    have ha : ∀ i, act τ (e i) = f i := by intro i; rw [hτ];simp
    have he : ∀ i, paired τ (e i) = tagged s t i := by
      intro i
      rw [paired,tagged,ha]
      exact Prod.ext ((inCol_eq _ _).mpr (c.2 _)) ((inCol_eq _ _).mpr (d.2 _))
    refine ⟨⟨τ,e,he⟩,?_⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Equiv.ext
      intro x
      change e (s.symm x) = c.val x
      simp [e]
    · apply Subtype.ext
      apply Equiv.ext
      intro x
      change act τ (e (t.symm x)) = d.val x
      rw [ha]; simp [f]

def prodSign (c : ColGroup l × ColGroup l) : ℤ :=
  (Perm.sign c.1.1 : ℤ) * (Perm.sign c.2.1 : ℤ)

abbrev unitSign (s t : Tableau l) := (Perm.sign (t.symm.trans s) : ℤ)

lemma route_sign (s t : Tableau l) (e : Routing s t) :
    prodSign (route s t e).val = unitSign s t * rowSign e.1 := by
  have he : t.symm.trans e.2.1 = (t.symm.trans s).trans (s.symm.trans e.2.1) := by
    apply Equiv.ext; intro x; simp
  change (Perm.sign (s.symm.trans e.2.1) : ℤ) *
    (Perm.sign ((t.symm.trans e.2.1).trans (act e.1)) : ℤ) = _
  rw [←Units.val_mul,Perm.sign_trans,he,Perm.sign_trans,unitSign,rowSign,←Units.val_mul]
  congr 1
  rw [← mul_assoc,mul_right_comm,←mul_assoc,Int.units_mul_self,one_mul]

end Schaper
end
