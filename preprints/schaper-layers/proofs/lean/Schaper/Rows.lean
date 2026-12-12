import Schaper.Matching
/-! # The row expansion of the flag polynomial -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect SchaperQuestion
open scoped Nat
noncomputable section
namespace Schaper

variable {l : List ℕ}

abbrev Rows (l : List ℕ) := (i : Fin l.length) → Perm (Fin (l.get i))
abbrev act (τ : Rows l) : Perm (Box l) :=
  Perm.sigmaCongrRight (β:=fun i => Fin (l.get i)) τ

lemma act_injective : Function.Injective (act (l:=l)) := by
  intro τ π h
  funext i
  apply Equiv.ext
  intro j
  have g : (⟨i,τ i j⟩ : Box l) = ⟨i,π i j⟩ := DFunLike.congr_fun h ⟨i,j⟩
  simpa using g

lemma act_surj (g : Perm (Box l)) (h : ∀ x, (g x).1 = x.1) : ∃ τ : Rows l, act τ = g := by
  have hg : ∀ i (j : Fin (l.get i)), ∃ k, g ⟨i,j⟩ = ⟨i,k⟩ := by
    intro i j
    have h' := h ⟨i,j⟩
    change (g ⟨i,j⟩).1 = i at h'
    generalize g ⟨i,j⟩ = x at *
    rcases x with ⟨a,b⟩
    change a = i at h'
    subst i
    exact ⟨b,rfl⟩
  choose f hf using hg
  have hb : ∀ i, Function.Bijective (f i) := by
    intro i
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
    intro x y he
    have : g ⟨i,x⟩ = g ⟨i,y⟩ := by rw [hf,hf,he]
    simpa using g.injective this
  refine ⟨fun i => Equiv.ofBijective (f i) (hb i), ?_⟩
  apply Equiv.ext
  rintro ⟨i,j⟩
  exact (hf i j).symm

def inCol (x : Box l) : Fin l.sum := Fin.castLE (List.le_sum_of_mem (List.get_mem _ x.1)) x.2

lemma inCol_eq (x y : Box l) : inCol x = inCol y ↔ column x = column y := Fin.ext_iff

def tagged (s t : Tableau l) (i : Label l) : Cell l.sum := (inCol (s i), inCol (t i))
def paired (τ : Rows l) (x : Box l) : Cell l.sum := (inCol x, inCol (act τ x))

abbrev rowSign (τ : Rows l) := (Perm.sign (act τ) : ℤ)

theorem expansion (l : List ℕ) :
    flag l.sum l = ∑ τ : Rows l, monomial (hist (paired τ)) (rowSign τ) := by
  have he : flag l.sum l = ∏ i, headD l.sum (l.get i) := by
    rw [← List.prod_ofFn,← Function.comp_def,←List.map_ofFn,List.ofFn_get]
    rfl
  let f := fun i : Fin l.length => Fin.castLE (List.le_sum_of_mem (List.get_mem l i))
  have hx (i : Fin l.length) : headD l.sum (l.get i) =
      ∑ π : Perm (Fin (l.get i)), monomial (links (f i) (f i) π) (sgn π) := by
    rw [headD,dite_eq_left (List.le_sum_of_mem (List.get_mem l i)),cut_links]
  rw [he]
  simp_rw [hx]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun τ _ => ?_
  rw [←monomial_sum_prod,hist,Fintype.sum_sigma,rowSign,act,signRows,Units.coe_prod]
  rfl

end Schaper
end

