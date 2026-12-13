import Tangent

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Cart


variable {V W : Type*} [Fintype V] [Fintype W]
  {G : V → V → Prop} {H : W → W → Prop}

def payoff (p : Law V) (D : Pick V) (d : ℝ) :=
  1 - 4 * (1 + d - mass p D true) * (1 + d - mass p D false)

def eta (G : V → V → Prop) (p : Law V) (d : ℝ) := best G (fun D => payoff p D d)

theorem payoff_eq (p : Law V) (D : Pick V) (d : ℝ) :
    payoff p D d = J (delta p D) (loss p D d) := by
  unfold payoff J delta loss; ring

theorem eta_nn (G : V → V → Prop) (p : Law V) (d : ℝ) : 0 ≤ eta G p d :=
  best_nonneg _ _

theorem eta_one (G : V → V → Prop) (p : Law V) {d : ℝ} (hd : 0 ≤ d) : eta G p d ≤ 1 := by
  apply best_le zero_le_one
  intro D _
  have hf := (Gap.range p D false).2
  have ht := (Gap.range p D true).2
  rw [gap_eq] at hf ht
  exact sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))

def rev (D : Pick V) : Pick V := fun x => D (x.1, !x.2)

theorem rev_good {D : Pick V} (h : Good G D) : Good G (rev D) := by
  intro i j e
  apply h (i.1,!i.2) (j.1,!j.2)
  rcases e with ⟨e,h⟩|⟨h,e⟩
  · exact .inl ⟨e,congrArg Bool.not h⟩
  exact .inr ⟨h,fun w => e (by simpa using congrArg Bool.not w)⟩

theorem orient (p : Law V) {D : Pick V} (h : Good G D) (d : ℝ) :
    ∃ X, Good G X ∧ 0 ≤ delta p X ∧ payoff p D d = payoff p X d := by
  by_cases h' : 0 ≤ delta p D
  · exact ⟨D,h,h',rfl⟩
  have hv : mass p (rev D) true = mass p D false := rfl
  have hw : mass p (rev D) false = mass p D true := rfl
  refine ⟨rev D, rev_good h, ?_, ?_⟩
  · unfold delta at *; rw [hv,hw]; linarith
  unfold payoff; rw [hv,hw]; ring

theorem select_witness (G : V → V → Prop) (p : Law V) {t d : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hd : 0 ≤ d) (h : 0 < profile G p t d) :
    ∃ z, Witness t (profile G p t d) (eta G p d) z := by
  obtain ⟨D,hD,he⟩ := attains h
  have hq := quantities p hd hD
  let z := loss p D d / t
  have nz : 0 ≤ z := div_nonneg hq.2 ht.le
  have ez : t * z = loss p D d := mul_div_cancel₀ _ ht.ne'
  have hp : profile G p t d * t = t * delta p D - loss p D d :=
    (eq_div_iff ht.ne').mp he
  have h' : profile G p t d + z = delta p D := by
    apply mul_left_cancel₀ ht.ne'
    linarith only [ez,hp]
  apply reset ht.le ht1 (profile_one G p ht hd) nz (by linarith [hq.1])
  rw [h',ez,← payoff_eq]
  exact holds (fun D => payoff p D d) hD


theorem product_eta (G : V → V → Prop) (H : W → W → Prop)
    (p : Law V) (q : Law W) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    eta (square G H) (p.tensor q) (d+e) ≤ eta G p d * eta H q e := by
  have hn := mul_nonneg (eta_nn G p d) (eta_nn H q e)
  apply best_le hn
  intro X hX
  obtain ⟨Y,hY,ho,eq⟩ := orient _ hX (d+e)
  rw [eq, payoff_eq]
  have hq := quantities (p.tensor q) (add_nonneg hd he) hY
  by_cases h : 0 < J (delta (p.tensor q) Y) (loss (p.tensor q) Y (d+e))
  · obtain ⟨t,ht,ht1,hD,hpos⟩ := slope hq.1 ho hq.2 h
    have hk := (score_le (p.tensor q) hY ht (d+e)).trans
      (mul_le_mul_of_nonneg_left (product_profile G H p q ht ht1 hd he) ht.le)
    have hprod : 0 < profile G p t d * profile H q t e :=
      pos_of_mul_pos_right (lt_of_lt_of_le hpos hk) ht.le
    obtain ⟨z,hz⟩ := select_witness G p ht ht1 hd (pos_of_mul_pos_left hprod
      (profile_nn H q t e))
    obtain ⟨y,hy⟩ := select_witness H q ht ht1 he (pos_of_mul_pos_right hprod
      (profile_nn G p t d))
    exact product_J hD ht.le ht1 (profile_nn G p t d) (profile_one G p ht hd)
      (profile_nn H q t e) hz hy h hk
  exact (not_lt.mp h).trans hn

end Cart
