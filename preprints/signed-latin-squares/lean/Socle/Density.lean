import Socle.Wedge
set_option autoImplicit false
noncomputable section
namespace Socle
open Finset Equiv Matrix Flags
variable {r m n t i j k p d h : ℕ}

variable {X : Grid m}

lemma cut_size (ht : t ≤ m) : #{b : Fin m | b.val < t} = t := by
  rcases ht.eq_or_lt with h|h
  · subst t
    simp
  · have he : univ.filter (fun b : Fin m => b.val < t) = Iio (⟨t,h⟩ : Fin m) := by
      ext b
      simp [Fin.lt_def]
    rw [he,Fin.card_Iio]

lemma early (u : Fin m → ℕ) (hu : Monotone u) (ht : t ≤ m) :
    m * (∑ b, if b.val < t then u b else 0) ≤ t * ∑ b, u b := by
  let f (a : Fin m) := if a.val < t then u a else 0
  let g (a b : Fin m) := if a.val < t then u b else 0
  have he (a b : Fin m) : f a + f b ≤ g a b + g b a := by
    unfold f g
    split_ifs with ha hb
    · omega
    · have := hu (show a ≤ b by omega)
      omega
    · have := hu (show b ≤ a by omega)
      omega
    · simp
  have hh := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => he a b))
  have hg (a : Fin m) : ∑ b, g b a = t * u a := by
    simp only [g,←sum_filter,sum_const,cut_size ht,smul_eq_mul]
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    hg,←mul_sum] at hh
  rw [sum_comm (f:=g)] at hh
  simp only [hg,←mul_sum] at hh
  change m * (∑ b, f b) ≤ _
  omega

lemma cap_area (X : Grid m) (j t : ℕ) :
    trunc X j t ≤ ∑ b, if b.val < t then ∑ c, X b c else 0 := by
  refine (sum_le_sum (s:=univ) (fun b _ => min_le_right j (pref (tr X) b t))).trans ?_
  simp only [pref,tr_apply]
  rw [sum_comm]
  simp [sum_ite_irrel]

lemma edge_bound (hr : Later X) (ht : t ≤ m) :
    (m:ℤ) * profile X t t ≤ t * ((area X:ℤ) - (m:ℤ)*t) := by
  have hu : Monotone (fun b => ∑ c, X b c) := by
    intro a b hab
    simpa only [tail_full] using hr a b hab 0
  have hh : m * trunc X t t ≤ t * area X :=
    (Nat.mul_le_mul_left _ (cap_area X t t)).trans (early _ hu ht)
  unfold profile
  have h' : (m:ℤ) * trunc X t t ≤ (t:ℤ) * area X := by exact_mod_cast hh
  linarith

lemma roof_bound (X : Grid m) (ht : t ≤ m) :
    (m:ℤ) * profile X t m ≤ t * ((area X:ℤ) - (m:ℤ)*t) := by
  have h1 : trunc X t m ≤ area X := by
    refine (cap_area _ _ _).trans ?_
    simp [area]
  have h2 : trunc X t m ≤ m*t := by
    simpa [trunc] using sum_le_sum (s:=univ) (fun b _ => min_le_left t (pref (tr X) b m))
  have h3 : (m:ℤ) * trunc X t m - m * ((t:ℤ)*m) ≤ (t:ℤ) * area X - t * ((m:ℤ)*t) := by
    have he : ((m:ℤ)-t)*((m:ℤ)*t-trunc X t m) + (t:ℤ)*((area X:ℤ)-trunc X t m) ≥ 0 := by
      apply add_nonneg
      · apply mul_nonneg
        · omega
        · apply sub_nonneg.mpr
          exact_mod_cast h2
      · exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast h1))
    linarith
  unfold profile
  linarith

theorem wedge (h : Binary X) (hr : Later X) (hc : Ordered (tr X)) (hj : j ≤ t)
    (ht : t ≤ m) : (m:ℤ) * profile X j t ≤ j * ((area X:ℤ) - (m:ℤ)*j) := by
  let G (a : ℕ) := (a:ℤ) * ((area X:ℤ) - (m:ℤ) * a)
  refine sub_nonpos.mp (Socle.peak (m:=m) (fun a b => (m:ℤ)*profile X a b - G a)
    ?_ ?_ ?_ ?_ hj ht)
  · intro a _
    simp [G,profile_left]
  · exact fun _ ha => sub_nonpos.mpr (edge_bound hr ha)
  · exact fun _ ha => sub_nonpos.mpr (roof_bound X ha)
  intro a s _ hs
  have he : 2*G (a+1) = 2*m + G a + G (a+2) := by
    unfold G
    push_cast
    ring
  rcases le_max_iff.mp (local_step h hr hc a hs) with hl | hl
  · apply le_max_of_le_left
    linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (m:ℤ) by positivity)]
  · apply le_max_of_le_right
    linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (m:ℤ) by positivity)]

end Socle
