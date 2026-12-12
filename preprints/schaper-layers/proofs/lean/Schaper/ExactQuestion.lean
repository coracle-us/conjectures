import Schaper.Question
/-! # A separate strengthening of the family in the final remark
The exact index is defined directly through the image of the integral filtration.
We also ask for the sharp integral bound on the form.
-/
noncomputable section
namespace SchaperQuestion

def Exactly (l : List ℕ) (p d : ℕ) : Prop :=
  divisibleLayer l p d = (specht l : Set (Ambient l)) ∧
  divisibleLayer l p (d+1) ≠ (specht l : Set (Ambient l)) ∧
  (∀ i : ℕ, i < d → reduced l p i = reduced l p (i+1)) ∧
  reduced l p d ≠ reduced l p (d+1)

def Threshold : Prop :=
  ∀ (p : ℕ), p.Prime → Odd p → ∀ a b c : ℕ, a < p → b < p → a+b+c = 3*p-2 →
    Exactly (List.replicate a 5 ++ List.replicate b 4 ++ List.replicate c 3) p
      (if c < 2*p then 3 else 4)

end SchaperQuestion
end

