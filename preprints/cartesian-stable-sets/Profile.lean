import Clip

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Cart


variable {V W : Type*} [Fintype V] [Fintype W]

abbrev Pick (V : Type*) := V × Bool → Bool

def ladder (G : V → V → Prop) := square G (fun (x y : Bool) => x ≠ y)

def Gap (p : Law V) (D : Pick V) (c : Bool) := p.avg (fun i => spin (D (i,c)))

theorem Gap.range (p : Law V) (D : Pick V) (c : Bool) :
    -1 ≤ Gap p D c ∧ Gap p D c ≤ 1 := by
  constructor
  · apply p.ge; intro i; cases D (i,c) <;> norm_num
  apply p.le; intro i; cases D (i,c) <;> norm_num

theorem Gap.sum (p : Law V) {G : V → V → Prop} {D : Pick V}
    (h : Stable (ladder G) D) : Gap p D true + Gap p D false ≤ 0 := by
  rw [Gap, Gap, ← Law.add]
  exact p.le fun i => h.sign (i := (i,true)) (j := (i,false)) (.inr ⟨rfl,by change true ≠ false; decide⟩)

def mass (p : Law V) (D : Pick V) (c : Bool) := p.avg (fun i => bit (D (i,c)))

theorem gap_eq (p : Law V) (D : Pick V) (c : Bool) :
    Gap p D c = 2 * mass p D c - 1 := by
  simp only [Gap, mass, spin, Law.sub, Law.mul, Law.const]

def delta (p : Law V) (D : Pick V) := mass p D true - mass p D false
def loss (p : Law V) (D : Pick V) (d : ℝ) := 1 - mass p D true - mass p D false + 2*d

theorem quantities (p : Law V) {G : V → V → Prop} {D : Pick V} {d : ℝ} (hd : 0 ≤ d)
    (h : Stable (ladder G) D) : delta p D ≤ 1 ∧ 0 ≤ loss p D d := by
  have hr := Gap.sum p h
  have hx := Gap.range p D true
  have hy := Gap.range p D false
  simp only [gap_eq] at hr hx hy
  unfold delta loss
  constructor <;> linarith

def mix (t r s : ℝ) := ((1+t)/2)*r + ((1-t)/2)*s

def score (p : Law V) (D : Pick V) (t d : ℝ) := t*delta p D - loss p D d

theorem score_eq (p : Law V) (D : Pick V) (t : ℝ) :
    score p D t 0 = mix t (Gap p D true) (Gap p D false) := by
  rw [gap_eq,gap_eq]; unfold score delta loss mix; ring

def Law.ladder (p : Law V) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Law (V × Bool) where
  wt x := (if x.2 then (1+t)/2 else (1-t)/2) * p.wt x.1
  nonneg x := by
    apply mul_nonneg _ (p.nonneg x.1)
    split <;> linarith
  total := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false,
      sum_add_distrib, ← mul_sum, p.total]
    ring

theorem Law.fold (p : Law V) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (x : V × Bool → ℝ) :
    (p.ladder h0 h1).avg x = p.avg (fun i => mix t (x (i,true)) (x (i,false))) := by
  simp only [Law.avg, Law.ladder, Fintype.sum_prod_type, Fintype.sum_bool, if_true,
    Bool.false_eq_true, if_false, mix]
  exact sum_congr rfl fun i _ => by ring

theorem Law.mix_avg (p : Law V) (t : ℝ) (f g : V → ℝ) :
    p.avg (fun i => mix t (f i) (g i)) = mix t (p.avg f) (p.avg g) := by
  simp only [mix, Law.add, Law.mul]

theorem score_avg (p : Law V) (D : Pick V) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (p.ladder h0 h1).avg (fun x => spin (D x)) = score p D t 0 := by
  rw [Law.fold, score_eq, Law.mix_avg]
  rfl

end Cart
