import Multiplier.Powers

/-! One-copy activation defined by negative probes of Schmidt rank at most two. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Multiplier
open Matrix
open scoped Kronecker ComplexOrder

variable {A B K L : Type} [Fintype A] [Fintype B] [Fintype K] [Fintype L]
variable {X : Op A B} {Y : Op K L} {s r : ℕ} {p : ℝ}

def Distillable (X : Op A B) := Negative 2 (pt X)

def Assisted (s : ℕ) (X : Op A B) : Prop :=
  ∃ (K L : Type) (_ : Fintype K) (_ : Fintype L) (Y : Op K L),
    PPT Y ∧ Bound s (pt Y) ∧ Distillable (par X Y)

theorem Bound.pt_one (hx : Bound 1 X) : Bound 1 (pt X) := by
  induction hx with
  | ket M hr =>
    obtain ⟨U,V,rfl⟩ := factor_fin hr
    have h : pt (pureOp (U * V)) = pureOp (U * Vᴴᵀ) := by
      ext ⟨i,j⟩ ⟨k,l⟩
      simp [pt_apply,pure_apply,Matrix.mul_apply]
      ring
    rw [h]
    exact .ket _ (by simpa using rank_through U Vᴴᵀ)
  | add _ _ u v => rw [map_add]; exact .add u v
  | scale hc _ u => rw [map_smul]; exact .scale hc u

theorem probe_necessary (hy : Bound s (pt Y)) (h : Distillable (par X Y)) :
    Negative (2*s) (pt X) := by
  rw [Distillable,par_pt,negative_iff] at h
  exact negative_iff.mpr (fun hp => h (hp.par hy))

theorem Assisted.necessary (h : Assisted s X) : Negative (2*s) (pt X) := by
  obtain ⟨K,L,_,_,Y,_,hy,h⟩ := h
  exact probe_necessary hy h

theorem separable_insufficient (hx : ¬ Distillable X) (hy : Bound 1 Y) :
    ¬ Distillable (par X Y) := by
  intro h
  exact hx (probe_necessary hy.pt_one h)

theorem fixed_activation (h : Admissible 2 s p) (X : Op A B) :
    Negative (2*s) (pt X) ↔ Distillable (par X (pt (tau 2 s p))) := by
  rw [Distillable,par_pt,pt_pt,negative_iff,negative_iff]
  exact not_congr ((tau_converts h.a_ge h.s_pos h.pos).bp_iff h.a_pos h.s_pos
    (tau_costs h).2.1.1 (dvd_refl 2)).symm

theorem activation (h : Admissible 2 s p) (X : Op A B) :
    (Negative (2*s) (pt X) ↔ Assisted s X) ∧
    (Assisted s X ↔ Distillable (par X (pt (tau 2 s p)))) := by
  obtain ⟨hp,hs,_⟩ := tau_costs h
  have hh : Negative (2*s) (pt X) ↔ Assisted s X := by
    refine ⟨fun hn => ?_,Assisted.necessary⟩
    exact ⟨_,_,inferInstance,inferInstance,pt (tau 2 s p),hp.pt,hs.1,(fixed_activation h X).mp hn⟩
  exact ⟨hh,hh.symm.trans (fixed_activation h X)⟩

theorem product_pt : pt (P 1) = P 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [pt_apply,Subsingleton.elim j l]

theorem product_activation (X : Op A B) : Distillable X ↔ Distillable (par X (P 1)) := by
  rw [Distillable,Distillable,par_pt,product_pt]
  have he : P 1 = bell 1 := by simp [P]
  rw [he,negative_iff,negative_iff,bp_bell,Nat.mul_one]

/-- The auxiliary is chosen before the partner dimensions and the input. -/
theorem universal_auxiliary (hs : 0 < s) :
    ∃ (K : Type) (_ : Fintype K) (Y : Op K K), PPT Y ∧
      Exact (if s = 1 then 1 else 2) Y ∧ Exact s (pt Y) ∧
      ∀ (A B : Type) [Fintype A] [Fintype B] (X : Op A B),
        (Negative (2*s) (pt X) ↔ Assisted s X) ∧
        (Assisted s X ↔ Distillable (par X Y)) := by
  by_cases h : s = 1
  · subst s
    have hp : PPT (P 1) := ⟨P_state (by decide),by rw [product_pt]; exact (P_state (by decide)).1⟩
    have he : Exact 1 (P 1) := ⟨P_bound 1,fun _ hb => hb.at_least_one hp.1.2⟩
    refine ⟨Fin 1,inferInstance,P 1,hp,he,by rw [product_pt]; exact he,?_⟩
    intro A B _ _ X
    have hh : Negative (2*1) (pt X) ↔ Assisted 1 X := by
      refine ⟨fun hn => ?_,Assisted.necessary⟩
      exact ⟨_,_,inferInstance,inferInstance,P 1,hp,by rw [product_pt]; exact he.1,
        (product_activation X).mp hn⟩
    exact ⟨hh,hh.symm.trans (product_activation X)⟩
  · have hs' : 2 ≤ s := by omega
    have ha : Admissible 2 s (endpoint 2 s) :=
      ⟨le_rfl,hs',endpoint_pos le_rfl hs',le_rfl⟩
    obtain ⟨hp,h1,h2⟩ := tau_costs ha
    refine ⟨_,inferInstance,pt (tau 2 s (endpoint 2 s)),hp.pt,?_,h1,fun _ _ _ _ X => activation ha X⟩
    rw [if_neg h]
    exact h2

/-- The first negative rank is h exactly. -/
def FirstNegative (h : ℕ) (X : Op A B) : Prop :=
  Negative h (pt X) ∧ ∀ t, Negative t (pt X) → h ≤ t

theorem Negative.mono (h : Negative r X) (hr : r ≤ s) : Negative s X := by
  obtain ⟨M,hm,hn⟩ := h
  exact ⟨M,hm.trans hr,hn⟩

theorem optimal_costs (hr : 2 < r) (hx : FirstNegative r X) :
    (∀ (K L : Type) [Fintype K] [Fintype L] (Y : Op K L),
      PPT Y → Distillable (par X Y) → 2 ≤ number Y ∧ (r+1)/2 ≤ number (pt Y)) ∧
    ∃ (K : Type) (_ : Fintype K) (Y : Op K K), PPT Y ∧ Distillable (par X Y) ∧
      number Y = 2 ∧ number (pt Y) = (r+1)/2 := by
  constructor
  · intro K L _ _ Y hp hd
    have hn : ¬Distillable X := fun h => (Nat.not_le_of_lt hr) (hx.2 2 h)
    have hy : ¬number Y ≤ 1 := fun h =>
      separable_insufficient hn ((exact_number hp.1.1).1.mono h) hd
    have ht := hx.2 _ (probe_necessary (exact_number hp.2).1 hd)
    omega
  · have hs : 2 ≤ (r+1)/2 := by omega
    obtain ⟨K,_,Y,hp,h1,h2,he⟩ := universal_auxiliary (s:=(r+1)/2) (by omega)
    rw [if_neg (show (r+1)/2 ≠ 1 by omega)] at h1
    have ha := he A B X
    exact ⟨K,inferInstance,Y,hp,ha.2.mp (ha.1.mp (hx.1.mono (by omega))),h1.eq,h2.eq⟩

end Multiplier
