import BellBalance

/-! # Signed primal and dual matrices on arbitrary pairs of axis words -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

variable {g h : ℕ}

def arcBlock (ε : ℝ) (v : Word g) (w : Word h) : Op :=
  ε • B (wordCoord v) (wordCoord w)

def arcTest (ε : ℝ) (v : Word g) (w : Word h) : Op :=
  ε • C (wordCoord v) (wordCoord w)

def arcCandidate (ε z : ℝ) (v : Word g) (w : Word h) : Op :=
  candidate (index v) (index w) z (arcBlock ε v w) (ε • delta (wordCoord v) (wordCoord w))

def arcWitness (ε x y : ℝ) (v : Word g) (w : Word h) : Op :=
  R x y * arcTest ε v w * R x y

variable {ε z : ℝ}

theorem signed_word (hε : ε = 1 ∨ ε = -1) (hz : 0 < z) (v : Word g) (w : Word h) :
    arcCandidate ε z v w = A (index v) (index w) z ∧
    Certified (arcBlock ε v w) (arcTest ε v w) (A (index v) (index w) z)
      (pValue (index v) (index w) z) (qValue (index v) (index w) z)
      (payout (index v) (index w)) := by
  obtain ⟨ha,hh⟩ := word_certified v w hz
  rcases hε with rfl|rfl
  · simp only [arcCandidate,arcBlock,arcTest,one_smul]
    exact ⟨ha,hh⟩
  · simp only [arcCandidate,arcBlock,arcTest,neg_one_smul,candidate_neg]
    exact ⟨ha,certified_neg hh⟩

theorem arc_positive (hε : ε = 1 ∨ ε = -1) (hz : 0 < z) (v : Word g) (w : Word h) :
    (arcCandidate ε z v w + arcBlock ε v w).PosSemidef ∧
    (arcCandidate ε z v w - arcBlock ε v w).PosSemidef := by
  obtain ⟨ha,hp,hm,_⟩ := signed_word hε hz v w
  rw [ha]
  exact ⟨hp,hm⟩

theorem arc_reading (hε : ε = 1 ∨ ε = -1) (x y : ℝ) (v : Word g) (w : Word h) :
    (arcBlock ε v w * arcWitness ε x y v w).trace = (payout (index v) (index w) x y:ℂ) := by
  obtain ⟨_,_,_,_,_,he⟩ := signed_word hε (show (0:ℝ) < 1 by norm_num) v w
  rw [arcWitness,← Matrix.mul_assoc,← Matrix.mul_assoc,he]

theorem arc_total (g h : ℕ) (hε : ε = 1 ∨ ε = -1) (hz : 0 < z) :
    (∑ v : Word g, ∑ w : Word h, arcCandidate ε z v w) =
      R (arcA g h + 2*arcC g h*z) (arcD g h + 2*arcC g h/(3*z)) := by
  simp only [fun (v : Word g) (w : Word h) => (signed_word hε hz v w).1,word_total]

theorem arc_total_dual (g h : ℕ) (hε : ε = 1 ∨ ε = -1) (x y : ℝ) :
    (∑ v : Word g, ∑ w : Word h, (arcBlock ε v w * arcWitness ε x y v w).trace) =
      ((arcA g h*x^2 + 4*arcC g h*x*y + 3*arcD g h*y^2:ℝ):ℂ) := by
  simp only [arc_reading hε,← Complex.ofReal_sum,word_total_dual]

end Bell

#print axioms Bell.signed_word
#print axioms Bell.arc_positive
#print axioms Bell.arc_reading
#print axioms Bell.arc_total
#print axioms Bell.arc_total_dual
