import Ladder.Fill
import Ladder.Interlace
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset Equiv Matrix Flags Socle
variable {r m n t i j k p d h q b a z e : ℕ}
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {A B : Grid m} {w : R} {Y : Matrix (Fin m) (Fin m) R}
variable {F : R →ₗ[K] K} {l u v c : Fin m} {x y : Fin m → ℕ} {W : Grid m}

def mulF (F : R →ₗ[K] K) (w : R) : R →ₗ[K] K := F.comp (LinearMap.mul K R w)

@[simp] lemma mulF_apply (F : R →ₗ[K] K) (w x : R) : mulF F w x = F (w*x) := rfl

lemma mulF_mul (F : R →ₗ[K] K) (w z : R) : mulF F (w*z) = mulF (mulF F w) z := by
  ext x
  simp [mul_assoc]

structure Peak (F : R →ₗ[K] K) (Y : Mat m R) (A : Grid m) : Prop where
  good : F (value Y A) ≠ 0
  high : ∀ B : Grid m, area B = area A → first B = first A → second A < second B →
      F (value Y B) = 0

def Lead (K : Type) [Field K] [Algebra K R] (Y : Mat m R) (D : Grid m) (w : R) : Prop :=
  ∀ (F : R →ₗ[K] K) (A : Grid m), Peak F Y (A+D) → Peak (mulF F w) Y A

lemma Lead.mul {s t : R} (hs : Lead K Y A s) (ht : Lead K Y B t) :
    Lead K Y (A+B) (s*t) := by
  intro F C h
  rw [mulF_mul]
  apply ht
  apply hs
  rwa [add_assoc,add_comm B A]

lemma Lead.one (K : Type) [Field K] [Algebra K R] (Y : Mat m R) :
    Lead K Y 0 1 := by
  intro F A h
  have he : mulF F 1 = F := by ext; simp
  rwa [he,←add_zero A]

lemma Lead.pow (hw : Lead K Y A w) (d : ℕ) : Lead K Y (d • A) (w^d) := by
  induction d with
  | zero => simpa using Lead.one K Y
  | succ d ih => rw [pow_succ,succ_nsmul]; exact ih.mul hw

lemma Lead.prod {ι : Type} (S : Finset ι) (D : ι → Grid m) (Z : ι → R)
    (hw : ∀ j, Lead K Y (D j) (Z j)) :
    Lead K Y (∑ j ∈ S, D j) (∏ j ∈ S, Z j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Lead.one K Y
  | insert i S hi ih => rw [sum_insert hi,prod_insert hi]; exact (hw i).mul ih

def head (Y : Mat m R) (k : Fin m) : R :=
  (Y.submatrix (Fin.castLE k.isLt) (Fin.castLE k.isLt)).det

def back (k : Fin m) : Grid m := route k.isLt Fin.revPerm

lemma front_apply (F : R →ₗ[K] K) (Y : Mat m R) (k : Fin m) (A : Grid m) :
    mulF F (head Y k) (value Y A) =
      ∑ σ : Perm (Fin (k.val+1)), ((Perm.sign σ : ℤ) : K) *
          F (value Y (A+route k.isLt σ)) := by
  rw [mulF_apply,head,det_apply',sum_mul,map_sum]
  apply sum_congr rfl
  intro σ _
  rw [value_add,value_route]
  simp only [submatrix_apply]
  rw [mul_assoc,mul_comm (∏ _, _),←show algebraMap K R ((Perm.sign σ : ℤ) : K) =
    ((Perm.sign σ : ℤ) : R) by simp,←Algebra.smul_def,map_smul,smul_eq_mul]

lemma route_relative (k : Fin m) (σ : Perm (Fin (k.val+1))) :
    area (route k.isLt σ) = area (back k) ∧
    first (route k.isLt σ) = first (back k) ∧
    second (back k) ≤ second (route k.isLt σ) ∧
    (σ ≠ Fin.revPerm → second (back k) < second (route k.isLt σ)) := by
  unfold back
  obtain ⟨h1,h2,h3⟩ := route_scores k.isLt σ
  obtain ⟨h4,h5,h6⟩ := route_scores k.isLt Fin.revPerm
  rw [h1,h2,h3,h4,h5,h6]
  have he := reverse_strict σ
  exact ⟨rfl,rfl,if hh : σ = Fin.revPerm then by rw [hh] else (he hh).le,he⟩

lemma head_lead (K : Type) [Field K] [Algebra K R] (Y : Mat m R) (k : Fin m) :
    Lead K Y (back k) (head Y k) := by
  intro F A h
  constructor
  · rw [front_apply,sum_eq_single_of_mem Fin.revPerm (mem_univ _)]
    · exact mul_ne_zero (((Perm.sign (Fin.revPerm (n:=k.val+1))).isUnit.map
        (Int.castRingHom K)).ne_zero) h.good
    intro σ _ hn
    obtain ⟨h1,h2,_,h3⟩ := route_relative k σ
    apply mul_eq_zero_of_right
    apply h.high
    · rw [area_add,area_add,h1]
    · rw [first_add,first_add,h2]
    · rw [second_add,second_add]
      exact Nat.add_lt_add_left (h3 hn) _
  · intro B hB he hl
    rw [front_apply]
    apply sum_eq_zero
    intro σ _
    obtain ⟨h1,h2,h3,_⟩ := route_relative k σ
    apply mul_eq_zero_of_right
    apply h.high
    · rw [area_add,area_add,h1,hB]
    · rw [first_add,first_add,h2,he]
    · rw [second_add,second_add]
      exact Nat.add_lt_add_of_lt_of_le hl h3

def flag (Y : Mat m R) (N : Rates m) := ∏ k, head Y k ^ N k
def stain (N : Rates m) : Grid m := ∑ k, N k • back k

lemma flag_lead (K : Type) [Field K] [Algebra K R] (Y : Mat m R) (N : Rates m) :
    Lead K Y (stain N) (flag Y N) :=
  Lead.prod univ _ _ fun i => (head_lead K Y i).pow _

end Ladder
