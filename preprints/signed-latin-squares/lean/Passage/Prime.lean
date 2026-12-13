import Passage.Span
/-! Descent of representability to the prime field by a linear retraction. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Passage
open MvPolynomial Finset Equiv Matrix
open scoped Nat
variable {R S : Type} [CommRing R] [CommRing S] {m n k p : ℕ}
open Ladder (Mat RingX Cell vars)
open scoped Polynomial
open Insertion (weigh model)
open Flags (Grid)
open Socle (value area)
open Ladder (Ex)

variable {K : Type} [Field K] [Fact p.Prime]

lemma retract [Algebra (ZMod p) K] : ∃ a : K →+ ZMod p, a 1=1 := by
  obtain ⟨g,hg,_⟩ := Submodule.exists_le_ker_of_notMem
    (show (1:K) ∉ (⊥ : Submodule (ZMod p) K) from by simp)
  exact ⟨((g 1)⁻¹ • g).toAddMonoidHom,by
    change (g 1)⁻¹ * g 1=1; exact inv_mul_cancel₀ hg⟩

lemma distribute (a : K →+ ZMod p) (b : K) (P : RingX m ℤ) :
    rebase a (b • MvPolynomial.map (Int.castRingHom K) P) =
      a b • MvPolynomial.map (Int.castRingHom (ZMod p)) P := by
  ext D
  rw [rebase_coeff,coeff_smul,coeff_map,coeff_smul,coeff_map,smul_eq_mul,
    smul_eq_mul,mul_comm b,mul_comm (a b)]
  simpa only [zsmul_eq_mul,Int.coe_castRingHom] using map_zsmul a (P.coeff D) b

lemma represent (a : K →+ ZMod p) {Q : RingX m K} (h : Q ∈ base K p m) (b : K) :
    ∃ G ∈ good p m, MvPolynomial.map (Int.castRingHom (ZMod p)) G = rebase a (b • Q) := by
  unfold base at h
  induction h using Submodule.span_induction generalizing b with
  | mem x hx =>
    obtain ⟨P,hP,rfl⟩ := hx
    refine ⟨C (((a b).val:ℕ):ℤ)*P,?_,?_⟩
    · rw [← smul_eq_C_mul]
      exact (good p m).smul_mem _ hP
    · rw [distribute]
      simp only [map_mul,map_C,Int.coe_castRingHom,Int.cast_natCast,
        ZMod.natCast_zmod_val,smul_eq_C_mul]
  | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P,hP,eP⟩ := hx b
    obtain ⟨G,hG,eG⟩ := hy b
    exact ⟨P+G,Submodule.add_mem _ hP hG,by rw [map_add,eP,eG,smul_add,map_add]⟩
  | smul c x _ hx =>
    rw [smul_smul]
    exact hx (b*c)

theorem reduce_good (hp : 5 ≤ p) (hm : 0 < m) {P : RingX m ℤ}
    (hP : IsHomogeneous P (m*(m-1))) :
    ∃ G ∈ good p m, MvPolynomial.map (Int.castRingHom (ZMod p)) G =
      MvPolynomial.map (Int.castRingHom (ZMod p)) P := by
  let E := AlgebraicClosure (ZMod p)
  obtain ⟨a,ha⟩ := retract (K:=E) (p:=p)
  have h := all_span hp hm (hP.map (Int.castRingHom E))
  obtain ⟨G,hG,hq⟩ := represent a h 1
  rw [distribute,ha,one_smul] at hq
  exact ⟨G,hG,hq⟩

end Passage
