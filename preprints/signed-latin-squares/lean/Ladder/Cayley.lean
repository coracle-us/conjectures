import Ladder.First
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset Equiv Matrix Flags Socle
variable {r m n t i j k p d h q b a z e : ℕ}
open MvPolynomial AlonTarsiConstants
open scoped Nat
variable {K R J : Type} [Field K] [CommRing R] [CommRing J]
variable {A B : Grid m} {S T : Rates m}
variable {c : ℤ} {D : Ex m}
open Rect

def part (m j : ℕ) : MatPoly m :=
  if h : j+1 ≤ m then subdet (left (cutting h)) else 1

lemma part_eq (k : Fin m) : part m k.val = head (vars m ℂ) k := by
  rw [part,dite_eq_left (show k.val+1 ≤ m from k.isLt)]
  have he : left (cutting k.isLt) = Fin.castLE k.isLt := by
    funext i
    ext
    simp [left,cutting]
  rw [he]
  rfl

lemma cut_fis (P Q : MatPoly m) (hk : k+1 ≤ m) (r : ℕ) (hQ : Clear (k+1) Q) :
    fis (P * part m k) (detC m ^ (r+1) * Q) =
      (rising (r+1) (k+1) : ℂ) * fis P (detC m ^ r * (tailDet m (k+1) * Q)) := by
  have he : ∀ i : Rect.Cell (k+1), pderiv (embed (left (cutting hk)) i) Q = 0 :=
    fun i => hQ _ (cutting_left hk i.1)
  rw [part,dite_eq_left hk,fis_subdet,minorOp_mul_right _ _ _ he,cayley_minor _ (by omega),
    cutting_right,←fis_C_mul_right,tailDet]
  simp only [mul_assoc]

lemma batch_fis (P : MatPoly m) {Q : MatPoly m} (hk : k+1 ≤ m) (b s : ℕ)
    (hQ : Clear (k+1) Q) :
    fis (P * part m k ^ s) (detC m ^ (b+s) * Q) =
      (blockCost (k+1) b s : ℂ) *
        fis P (detC m ^ b * (tailDet m (k+1) ^ s * Q)) := by
  induction s generalizing Q with
  | zero => simp [blockCost]
  | succ s ih =>
    rw [pow_succ,←mul_assoc,←add_assoc,cut_fis _ _ hk _ hQ,
      ih ((clear_tail m (k+1)).mul hQ),pow_succ (tailDet _ _),mul_assoc (_ ^ s),
      show blockCost (k+1) b (s+1) = blockCost (k+1) b s * rising (b+s+1) (k+1)
        from prod_range_succ _ _,Nat.cast_mul]
    ring

def stackP (m l : ℕ) (n : ℕ → ℕ) := ∏ j ∈ range l, part m j ^ n (j+1)

theorem stack_fis (n : ℕ → ℕ) (l : ℕ) (hl : l ≤ m) (P : MatPoly m)
    {Q : MatPoly m} (hQ : Clear l Q) :
    fis (P * stackP m l n) (detC m ^ totalTo n (l+1) * Q) =
      (content n l : ℂ) * fis P (residue m (l+1) n * Q) := by
  induction l generalizing Q with
  | zero => simp [content,residue,stackP,totalTo,tailDet_zero]
  | succ l ih =>
    have hh : Clear l (tailDet m (l+1) ^ n (l+1) * Q) :=
      (((clear_tail m (l+1)).pow _).mul hQ).mono (by omega)
    rw [show stackP m (l+1) n = stackP m l n * part m l ^ n (l+1)
        from prod_range_succ _ _,←mul_assoc,total_succ n (l+1),
      batch_fis _ hl _ _ hQ,ih (by omega) hh,
      show content n (l+1) = content n l * blockCost (l+1) (totalTo n (l+1)) (n (l+1))
        from prod_range_succ _ _,Nat.cast_mul,
      show residue m (l+1+1) n = residue m (l+1) n * tailDet m (l+1) ^ n (l+1)
        from prod_range_succ _ _,mul_assoc (residue m (l+1) n)]
    ring

end Ladder
