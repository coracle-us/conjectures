import Immanant.Base

/-! Only a small set of cyclicity equations is required. The permutation
names in this file use one-based image lists. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Immanant
open Finset Equiv
variable {K : Type} [Field K] {v : K}

def makeW (a c : U) (h : ∀ i, c (a i) = i) (j : ∀ i, a (c i) = i) : W 5 :=
  ⟨a,c,h,j⟩

def p12354 := makeW ![0,1,2,4,3] ![0,1,2,4,3] (by decide) (by decide)
def p12435 := makeW ![0,1,3,2,4] ![0,1,3,2,4] (by decide) (by decide)
def p12453 := makeW ![0,1,3,4,2] ![0,1,4,2,3] (by decide) (by decide)
def p12543 := makeW ![0,1,4,3,2] ![0,1,4,3,2] (by decide) (by decide)
def p13245 := makeW ![0,2,1,3,4] ![0,2,1,3,4] (by decide) (by decide)
def p13254 := makeW ![0,2,1,4,3] ![0,2,1,4,3] (by decide) (by decide)
def p13425 := makeW ![0,2,3,1,4] ![0,3,1,2,4] (by decide) (by decide)
def p13452 := makeW ![0,2,3,4,1] ![0,4,1,2,3] (by decide) (by decide)
def p13542 := makeW ![0,2,4,3,1] ![0,4,1,3,2] (by decide) (by decide)
def p14325 := makeW ![0,3,2,1,4] ![0,3,2,1,4] (by decide) (by decide)
def p14352 := makeW ![0,3,2,4,1] ![0,4,2,1,3] (by decide) (by decide)
def p14532 := makeW ![0,3,4,2,1] ![0,4,3,1,2] (by decide) (by decide)
def p21354 := makeW ![1,0,2,4,3] ![1,0,2,4,3] (by decide) (by decide)
def p21453 := makeW ![1,0,3,4,2] ![1,0,4,2,3] (by decide) (by decide)
def p23145 := makeW ![1,2,0,3,4] ![2,0,1,3,4] (by decide) (by decide)
def p23154 := makeW ![1,2,0,4,3] ![2,0,1,4,3] (by decide) (by decide)
def p23415 := makeW ![1,2,3,0,4] ![3,0,1,2,4] (by decide) (by decide)
def p24153 := makeW ![1,3,0,4,2] ![2,0,4,1,3] (by decide) (by decide)
def p24315 := makeW ![1,3,2,0,4] ![3,0,2,1,4] (by decide) (by decide)
def p24513 := makeW ![1,3,4,0,2] ![3,0,4,1,2] (by decide) (by decide)
def p31245 := makeW ![2,0,1,3,4] ![1,2,0,3,4] (by decide) (by decide)
def p31254 := makeW ![2,0,1,4,3] ![1,2,0,4,3] (by decide) (by decide)
def p32145 := makeW ![2,1,0,3,4] ![2,1,0,3,4] (by decide) (by decide)
def p32154 := makeW ![2,1,0,4,3] ![2,1,0,4,3] (by decide) (by decide)
def p32415 := makeW ![2,1,3,0,4] ![3,1,0,2,4] (by decide) (by decide)
def p34152 := makeW ![2,3,0,4,1] ![2,4,0,1,3] (by decide) (by decide)
def p34215 := makeW ![2,3,1,0,4] ![3,2,0,1,4] (by decide) (by decide)
def p34512 := makeW ![2,3,4,0,1] ![3,4,0,1,2] (by decide) (by decide)
def p34521 := makeW ![2,3,4,1,0] ![4,3,0,1,2] (by decide) (by decide)
def p35412 := makeW ![2,4,3,0,1] ![3,4,0,2,1] (by decide) (by decide)
def p35421 := makeW ![2,4,3,1,0] ![4,3,0,2,1] (by decide) (by decide)
def p43512 := makeW ![3,2,4,0,1] ![3,4,1,0,2] (by decide) (by decide)
def p43521 := makeW ![3,2,4,1,0] ![4,3,1,0,2] (by decide) (by decide)

theorem four_coefficients {f : W 5 → K} (hf : Cyclic v f) (hv : v ≠ 0) :
    (f p12354 + f p21354)*(-(1+v)) + (f p12453 + f p21453)*(-v*(1+v)) +
    (f p13245 + f p23145)*1 + (f p13254 + f p23154)*1 +
    (f p31245 + f p32145)*v + (f p31254 + f p32154)*v = 0 := by
  have h0 := hf 2 3 rfl p12453
  rw [ite_eq_left (by decide),ite_eq_right (by decide),
    show Equiv.swap 2 3 * p12453 = p12354 by rw [Perm.ext_iff];decide,
    show p12453 * Equiv.swap 2 3 = p12543 by rw [Perm.ext_iff];decide] at h0
  have h1 := hf 3 4 rfl p12453
  rw [ite_eq_right (by decide),ite_eq_left (by decide),
    show Equiv.swap 3 4 * p12453 = p12543 by rw [Perm.ext_iff];decide,
    show p12453 * Equiv.swap 3 4 = p12435 by rw [Perm.ext_iff];decide] at h1
  have h2 := hf 1 2 rfl p13425
  rw [ite_eq_left (by decide),ite_eq_right (by decide),
    show Equiv.swap 1 2 * p13425 = p12435 by rw [Perm.ext_iff];decide,
    show p13425 * Equiv.swap 1 2 = p14325 by rw [Perm.ext_iff];decide] at h2
  have h3 := hf 2 3 rfl p13425
  rw [ite_eq_right (by decide),ite_eq_left (by decide),
    show Equiv.swap 2 3 * p13425 = p14325 by rw [Perm.ext_iff];decide,
    show p13425 * Equiv.swap 2 3 = p13245 by rw [Perm.ext_iff];decide] at h3
  have h4 := hf 0 1 rfl p23154
  rw [ite_eq_left (by decide),ite_eq_right (by decide),
    show Equiv.swap 0 1 * p23154 = p13254 by rw [Perm.ext_iff];decide,
    show p23154 * Equiv.swap 0 1 = p32154 by rw [Perm.ext_iff];decide] at h4
  have h5 := hf 1 2 rfl p23154
  rw [ite_eq_right (by decide),ite_eq_left (by decide),
    show Equiv.swap 1 2 * p23154 = p32154 by rw [Perm.ext_iff];decide,
    show p23154 * Equiv.swap 1 2 = p21354 by rw [Perm.ext_iff];decide] at h5
  have h6 := hf 0 1 rfl p23415
  rw [ite_eq_left (by decide),ite_eq_right (by decide),
    show Equiv.swap 0 1 * p23415 = p13425 by rw [Perm.ext_iff];decide,
    show p23415 * Equiv.swap 0 1 = p32415 by rw [Perm.ext_iff];decide] at h6
  have h7 := hf 2 3 rfl p23415
  rw [ite_eq_right (by decide),ite_eq_left (by decide),
    show Equiv.swap 2 3 * p23415 = p24315 by rw [Perm.ext_iff];decide,
    show p23415 * Equiv.swap 2 3 = p23145 by rw [Perm.ext_iff];decide] at h7
  have h8 := hf 1 2 rfl p34215
  rw [ite_eq_left (by decide),ite_eq_left (by decide),
    show Equiv.swap 1 2 * p34215 = p24315 by rw [Perm.ext_iff];decide,
    show p34215 * Equiv.swap 1 2 = p32415 by rw [Perm.ext_iff];decide] at h8
  have h9 := hf 1 2 rfl p13452
  rw [ite_eq_left (by decide),ite_eq_right (by decide),
    show Equiv.swap 1 2 * p13452 = p12453 by rw [Perm.ext_iff];decide,
    show p13452 * Equiv.swap 1 2 = p14352 by rw [Perm.ext_iff];decide] at h9
  have h10 := hf 3 4 rfl p13452
  rw [ite_eq_right (by decide),ite_eq_left (by decide),
    show Equiv.swap 3 4 * p13452 = p13542 by rw [Perm.ext_iff];decide,
    show p13452 * Equiv.swap 3 4 = p13425 by rw [Perm.ext_iff];decide] at h10
  have h11 := hf 2 3 rfl p14532
  rw [ite_eq_left (by decide),ite_eq_left (by decide),
    show Equiv.swap 2 3 * p14532 = p13542 by rw [Perm.ext_iff];decide,
    show p14532 * Equiv.swap 2 3 = p14352 by rw [Perm.ext_iff];decide] at h11
  have h12 := hf 1 2 rfl p24153
  rw [ite_eq_right (by decide),ite_eq_left (by decide),
    show Equiv.swap 1 2 * p24153 = p34152 by rw [Perm.ext_iff];decide,
    show p24153 * Equiv.swap 1 2 = p21453 by rw [Perm.ext_iff];decide] at h12
  have h13 := hf 2 3 rfl p24153
  rw [ite_eq_left (by decide),ite_eq_right (by decide),
    show Equiv.swap 2 3 * p24153 = p23154 by rw [Perm.ext_iff];decide,
    show p24153 * Equiv.swap 2 3 = p24513 by rw [Perm.ext_iff];decide] at h13
  have h14 := hf 1 2 rfl p34512
  rw [ite_eq_left (by decide),ite_eq_right (by decide),
    show Equiv.swap 1 2 * p34512 = p24513 by rw [Perm.ext_iff];decide,
    show p34512 * Equiv.swap 1 2 = p35412 by rw [Perm.ext_iff];decide] at h14
  have h15 := hf 2 3 rfl p34512
  rw [ite_eq_right (by decide),ite_eq_left (by decide),
    show Equiv.swap 2 3 * p34512 = p43512 by rw [Perm.ext_iff];decide,
    show p34512 * Equiv.swap 2 3 = p34152 by rw [Perm.ext_iff];decide] at h15
  have h16 := hf 3 4 rfl p35421
  rw [ite_eq_left (by decide),ite_eq_left (by decide),
    show Equiv.swap 3 4 * p35421 = p34521 by rw [Perm.ext_iff];decide,
    show p35421 * Equiv.swap 3 4 = p35412 by rw [Perm.ext_iff];decide] at h16
  have h17 := hf 0 1 rfl p43521
  rw [ite_eq_left (by decide),ite_eq_left (by decide),
    show Equiv.swap 0 1 * p43521 = p43512 by rw [Perm.ext_iff];decide,
    show p43521 * Equiv.swap 0 1 = p34521 by rw [Perm.ext_iff];decide] at h17
  have h18 := hf 0 1 rfl p23145
  rw [ite_eq_left (by decide),ite_eq_right (by decide),
    show Equiv.swap 0 1 * p23145 = p13245 by rw [Perm.ext_iff];decide,
    show p23145 * Equiv.swap 0 1 = p32145 by rw [Perm.ext_iff];decide] at h18
  have h19 := hf 0 1 rfl p13245
  rw [ite_eq_right (by decide),ite_eq_right (by decide),
    show Equiv.swap 0 1 * p13245 = p23145 by rw [Perm.ext_iff];decide,
    show p13245 * Equiv.swap 0 1 = p31245 by rw [Perm.ext_iff];decide] at h19
  have h20 := hf 0 1 rfl p13254
  rw [ite_eq_right (by decide),ite_eq_right (by decide),
    show Equiv.swap 0 1 * p13254 = p23154 by rw [Perm.ext_iff];decide,
    show p13254 * Equiv.swap 0 1 = p31254 by rw [Perm.ext_iff];decide] at h20
  have ha : f p12354 = f p13245 := by linear_combination h0 + h1 + h2 + h3
  have hb : f p21354 = f p13254 := by linear_combination -h4 - h5
  have hc : f p12453 = f p23145 := by linear_combination h6 + h7 - h8 + h9 + h10 - h11
  have hd : f p21453 = f p23154 := by linear_combination -h12 - h13 - h14 - h15 + h16 + h17
  simp only [add_zero] at h19 h20 h18 h4
  rw [ha,hb,hc,hd,← h19,← h20,← h18,← h4]
  field_simp
  ring

end Immanant
