import PlusFour.Weyl

/-!
# Wick's rule for the three-parameter factorial moments

Here S and R mark the two linear-plus-quadratic factors. Differentiation
in the ordinary variables gives the four identities at the end.
-/
noncomputable section
set_option autoImplicit false
namespace PlusFour
open MvPowerSeries

def J (e : Expo) : Jet := series fun i j k => moment i j k e

@[simp] theorem J_raw (e : Expo) (i j k : ℕ) : raw i j k (J e) = (moment i j k e : ℚ) :=
  raw_series _ _ _ _

def liftJ (e : Expo) : Form → Jet
  | [] => 0
  | t::L => (t.1 : Jet) * J (e+t.2) + liftJ e L

@[simp] theorem liftJ_raw (L : Form) (e : Expo) (i j k : ℕ) :
    raw i j k (liftJ e L) = (act L (moment i j k) e : ℚ) := by
  induction L with
  | nil => simp [liftJ]
  | cons t L ih => simp [liftJ,ih]

theorem J_t (e : Expo) : pderiv 0 (J e) = liftJ e H₀ := by
  apply raw_ext
  intro i j k
  rw [diffT,J_raw,liftJ_raw,moment_i]

theorem J_s (e : Expo) : pderiv 1 (J e) = liftJ e A := by
  apply raw_ext
  intro i j k
  rw [diffS,J_raw,liftJ_raw,moment_j]

theorem J_r (e : Expo) : pderiv 2 (J e) = liftJ e E := by
  apply raw_ext
  intro i j k
  rw [diffR,J_raw,liftJ_raw,moment_k]

def down (p : Var) (e : Expo) : Jet := (power p e : Jet) * J (e-unitE p)

theorem J_parts (p : Var) (e : Expo) :
    J (e+unitE p) = down (dualV p) e + T * liftJ e (dH p) +
      R * liftJ e (dE p) + S * liftJ e (dA p) := by
  apply raw_ext
  intro i j k
  simp only [map_add,J_raw,raw_T,raw_R,raw_S,liftJ_raw,down,raw_nat]
  rw [raw_parts]
  push_cast
  rfl

theorem J_x (e : Expo) : J (e+Y 0) = down (right 0) e + R * J e := by
  simpa [Y,dualV,dH,dA,dE,left,right,liftJ] using J_parts (left 0) e

theorem J_z (e : Expo) : J (e+Z 0) = down (left 0) e + 6*S*J e := by
  have h := J_parts (right 0) e
  rw [Z,h]
  simp [dualV,dH,dA,dE,left,right,liftJ]
  ring

theorem J_y_lin (e : Expo) (a : Fin 7) (ha : a ≠ 0) :
    lin * J (e+Y a) = down (right a) e + R * (phase a : Jet) * J (e+Z (mate a)) := by
  have h := J_parts (left a) e
  have hd : dualV (left a) = right a := rfl
  simp only [hd, show dH (left a) = oneForm 2 (left a) by simp [dH,left,ha],
    show dA (left a) = [] by simp [dA,left],
    show dE (left a) = oneForm (phase a) (right (mate a)) by simp [dE,left,ha],
    oneForm, liftJ, add_zero, mul_zero, Int.cast_ofNat] at h
  unfold lin Y Z
  linear_combination h

theorem J_z_lin (e : Expo) (a : Fin 7) (ha : a ≠ 0) :
    lin * J (e+Z a) = down (left a) e - S * (phase a : Jet) * J (e+Y (mate a)) := by
  have h := J_parts (right a) e
  have hd : dualV (right a) = left a := rfl
  simp only [hd, show dH (right a) = oneForm 2 (right a) by simp [dH,right,ha],
    show dE (right a) = [] by simp [dE,right],
    show dA (right a) = oneForm (-phase a) (left (mate a)) by simp [dA,right,ha],
    oneForm, liftJ, add_zero, mul_zero, Int.cast_ofNat, Int.cast_neg] at h
  unfold lin Y Z
  linear_combination h

theorem phase_unit (a : Fin 7) (ha : a ≠ 0) : (phase a : Jet) * phase a = 1 := by
  rw [← Int.cast_mul, phase_sq a ha, Int.cast_one]

theorem J_Y (e : Expo) (a : Fin 7) (ha : a ≠ 0) :
    den * J (e+Y a) =
      lin * down (right a) e + R * (phase a : Jet) * down (left (mate a)) e := by
  have h := J_y_lin e a ha
  have g := J_z_lin e (mate a) (by simpa using ha)
  rw [mate_mate, phase_mate] at g
  unfold den
  linear_combination lin * h + R * (phase a : Jet) * g -
    S * R * J (e+Y a) * phase_unit a ha

theorem J_Z (e : Expo) (a : Fin 7) (ha : a ≠ 0) :
    den * J (e+Z a) =
      lin * down (left a) e - S * (phase a : Jet) * down (right (mate a)) e := by
  have h := J_z_lin e a ha
  have g := J_y_lin e (mate a) (by simpa using ha)
  rw [mate_mate,phase_mate] at g
  unfold den
  linear_combination lin * h - S * (phase a : Jet) * g -
    S * R * J (e+Z a) * phase_unit a ha

end PlusFour
