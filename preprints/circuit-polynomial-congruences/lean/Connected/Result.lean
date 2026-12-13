import Connected.Main
import Connected.Statement
import Rotation.Review
import Cumulants.Products
/-! Bridge to proof-free, separately transmissible statements. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Connected
open Finset
open Polynomial AlonTarsiOrders Cumulants
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

open Ring (inverse)
open ProgressionSheet (A B)

lemma small_log (p m : ℕ) [Fact p.Prime] (n : ℕ) :
    (p:Loc p)^n ∣ logD (normed (progression p m) (pair p)) n :=
  to_log (fun b => star_unit p (p*b+m)) (pair_unit p) (successive p m) n

lemma cube (p m : ℕ) [Fact p.Prime] (l : List (ℕ × ℕ)) (hl : 3 ≤ l.length)
    (ha : admissible p l) :
    let Y := parity (fun i => circuitPolyStar (p*i+m)) l 0
    (p:ℤ[X])^(cost l - 1) ∣ Y.1 - Y.2 := by
  match l with
  | [] | [_] | [_,_] => simp at hl
  | (u,s)::(v,t)::x::l =>
    have hu := ha (u,s) List.mem_cons_self
    have hv := ha (v,t) (List.mem_cons_of_mem _ List.mem_cons_self)
    have he : admissible p (x::l) := fun y hy =>
      ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
    have hh := many_prod (p:=p) (φ:=loc p) (F:=fun i => circuitPolyStar (p*i+m))
        (fun b => star_unit p (p*b+m)) (pair_unit p) (successive p m) hu hv he 0
    have hx : cost ((u,s)::(v,t)::x::l) - 1 = 1+s+t+cost (x::l) := by
      simp only [cost]
      omega
    dsimp only
    rw [hx]
    exact descend hh

lemma recover_any (p m k a : ℕ) [Fact p.Prime] (F : ℕ → Loc p)
    (hu : ∀ b, IsUnit (F b)) (hi : ∀ i ≤ k, (p:Loc p)^k ∣ progression p m i - F i) :
    (p:Loc p)^k ∣ progression p m a - recover F (pair p) k a := by
  have hz (b) : IsUnit (progression p m b) := star_unit _ _
  have h₁ := recover_dvd hz (pair_unit p) (successive p m) k a
  have h₂ := recover_mod (pair p) hz hu hi a
  simpa only [sub_add_sub_cancel] using dvd_add h₁ h₂

theorem rectangle_test : ProgressionSheet.Rectangle := by
  intro p m u v s t _ hu hv
  simp only [Rotation.same_j]
  exact rectangle p m hu hv

lemma corner_eq (f : ℕ → ℤ[X] × ℤ[X]) (l : List (ℕ × ℕ)) :
    ProgressionSheet.corner f l = products f l := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [ProgressionSheet.corner,products,ih]
    rfl

lemma weight_eq (l : List (ℕ × ℕ)) : ProgressionSheet.weight l = cost l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [ProgressionSheet.weight,cost,ih]

theorem cube_test : ProgressionSheet.Cube := by
  intro p m _ l hl ha
  simp only [corner_eq,weight_eq,A,Rotation.same_j]
  exact cube p m l hl ha

theorem ring_test : ProgressionSheet.RingTests := by
  intro p _
  refine ⟨coeff_isPrime p,?_⟩
  intro _
  simp only [ProgressionSheet.cast,B,Rotation.same_j,_root_.map_pow]
  exact ⟨pair_unit p,star_unit p⟩

lemma shift_eq {S : Type} [CommRing S] (f : ℕ → S) (k b : ℕ) :
    ProgressionSheet.shift f k b = fd f k b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => simp only [ProgressionSheet.shift,fd_succ,ih]

lemma a_eq (p m : ℕ) : A p m = fun b => circuitPolyStar (p*b+m) := by
  funext b
  exact Rotation.same_j _

lemma ratio_eq (p : ℕ) [Fact p.Prime] (F : ℕ → Loc p) :
    @ProgressionSheet.ratio p (coeff_isPrime p) F = next F (pair p) := by
  funext b
  change F (b+1) * inverse (F b) * inverse (loc p ((X^p-X)^p)) ^ b = _
  rw [_root_.map_pow]
  rfl

theorem smooth_test : ProgressionSheet.Smooth := by
  intro p m k b _ _
  rw [shift_eq,a_eq]
  change _ ∣ fd (@ProgressionSheet.ratio p (coeff_isPrime p) (progression p m)) k b
  rw [ratio_eq]
  have he := successive p m k b
  rw [zero_add] at he
  exact he

theorem recovery_test : ProgressionSheet.Recovery := by
  intro p m k a _ _ F hu hi
  simp only [ProgressionSheet.prediction,B,
    ProgressionSheet.cast,A,Rotation.same_j,_root_.map_pow,shift_eq] at hi ⊢
  have he := recover_any p m k a F hu hi
  have hs : ProgressionSheet.ratio p F = next F (pair p) := ratio_eq p F
  simp only [hs]
  simp only [recover,blockProd,zero_add,newtonAt,pair] at he
  exact he

theorem cumulants_test : ProgressionSheet.Cumulants := by
  intro p m _ _
  simp only [ProgressionSheet.norm,ProgressionSheet.cast,A,B,Rotation.same_j,_root_.map_pow]
  have h := logD_law (norm_zero
    (show IsUnit (progression p m 0) from star_unit p _) (pair p))
  exact ⟨_,h.1,h.2,small_log p m⟩

end Connected
