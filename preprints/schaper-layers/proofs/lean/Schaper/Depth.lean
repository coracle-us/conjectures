import Schaper.Three
/-! # Integral divided coefficients of flag products -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
noncomputable section
namespace Schaper

variable {n m k p a b : ℕ} {P Q : ZPoly n} {v : Fin n}
def Depth (p a : ℕ) (P : ZPoly n) := ∀ M : Table n, (p:ℤ)^a ∣ pair M P

lemma depth_iff : Depth p a P ↔ Divided univ ((p : ℤ)^a) P := by
  simp only [Depth,Divided,pair,mfact,Nat.cast_prod]

lemma Depth.mono (h : Depth p a P) (g : b ≤ a) : Depth p b P :=
  fun M => (pow_dvd_pow _ g).trans (h M)
lemma depth_zero (p a n : ℕ) : Depth p a (0 : ZPoly n) := depth_iff.mpr (Divided.zero _)
lemma depth_base (p : ℕ) (P : ZPoly n) : Depth p 0 P := fun _ => by simp
lemma Depth.mul (h : Depth p a P) (g : Depth p b Q) : Depth p (a+b) (P*Q) := by
  rw [depth_iff,pow_add]
  exact (depth_iff.mp h).mul (depth_iff.mp g)
lemma Depth.left (h : Depth p a P) (Q : ZPoly n) : Depth p a (P*Q) :=
  h.mul (depth_base p Q)
lemma Depth.right (h : Depth p a P) (Q : ZPoly n) : Depth p a (Q*P) := by
  rw [mul_comm]; exact h.left Q
lemma Depth.factor (h : Depth p a P) {c : ℤ} (hc : (p:ℤ) ∣ c) :
    Depth p (a+1) (C c * P) := by
  rw [depth_iff,pow_succ,mul_comm]
  exact ((depth_iff.mp h).C_mul c).of_dvd (mul_dvd_mul_right hc _)
lemma Depth.sub (h : Depth p a P) (g : Depth p a Q) : Depth p a (P-Q) := by
  intro M
  rw [pair,coeff_sub,mul_sub]
  exact dvd_sub (h M) (g M)
lemma Depth.diff (h : Depth p a P) (s : Cell n) : Depth p a (pderiv s P) :=
  fun M => by rw [←pair_diff]; exact h _
lemma Depth.up (h : Depth p a P) (i j : Fin n) : Depth p a (raise i j P) := by
  rw [depth_iff,raise]
  exact Divided.sum _ fun s _ => Divided.sum _ fun t _ =>
    depth_iff.mp ((h.diff (s,t)).right _)
lemma Depth.up_power (h : Depth p a (P^b * Q)) (i j : Fin n) :
    Depth p a (raise i j (P^(b+1)) * Q) := by
  rw [depth_iff,raise,sum_mul]
  apply Divided.sum
  intro s _
  rw [sum_mul]
  apply Divided.sum
  intro t _
  rw [pderiv_pow,Nat.add_sub_cancel]
  convert depth_iff.mp (h.right (X (i,t)*X (s,j)*((b+1:ℕ):ZPoly n)*pderiv (s,t) P)) using 1
  ring
lemma Depth.high (h : Depth p a P) {b c : ℕ} (q : Depth p b Q) (g : c ≤ a+b) :
    Depth p c (P*Q) := (h.mul q).mono g
lemma Depth.eval (h : Depth p a P) (F : ZPoly n) : (p : ℤ)^a ∣ fis F P := by
  rw [fis]
  refine dvd_sum fun M _ => ?_
  rw [mul_right_comm]
  exact dvd_mul_of_dvd_left (h M) _
lemma Depth.op (h : Depth p a P) (F : ZPoly n) : Depth p a (op F P) := by
  intro M
  rw [as_fis,adj_op]
  exact h.eval _
lemma Depth.add (h : Depth p a P) (g : Depth p a Q) : Depth p a (P+Q) :=
  depth_iff.mpr ((depth_iff.mp h).add (depth_iff.mp g))

def flag (n : ℕ) (xs : List ℕ) : ZPoly n := (xs.map (headD n)).prod
@[simp] lemma flag_nil (n : ℕ) : flag n [] = 1 := rfl
@[simp] lemma flag_cons (n k : ℕ) (xs : List ℕ) :
    flag n (k::xs) = headD n k * flag n xs := rfl
@[simp] lemma flag_append (n : ℕ) (xs ys : List ℕ) :
    flag n (xs++ys) = flag n xs * flag n ys := by simp [flag]
@[simp] lemma flag_const (n b k : ℕ) :
    flag n (List.replicate b k) = headD n k ^ b := by simp [flag]
lemma flag_perm (n : ℕ) {xs ys : List ℕ} (h : xs.Perm ys) :
    flag n xs = flag n ys := (h.map _).prod_eq
lemma head_zero (n : ℕ) : headD n 0 = 1 := by
  rw [headD,dite_eq_left (Nat.zero_le n),cut,Matrix.det_fin_zero]
lemma head_one (n : ℕ) : headD (n+1) 1 = X (0,0) := by
  rw [headD,dite_eq_left (by omega : 1 ≤ n+1),cut,Matrix.det_fin_one]
  rfl

def widen (h : n ≤ m) : ZPoly n →ₐ[ℤ] ZPoly m :=
  aeval (fun w : Cell n => X (Fin.castLE h w.1,Fin.castLE h w.2))

lemma widen_head (h : n ≤ m) (g : k ≤ n) :
    widen h (headD n k) = headD m k := by
  rw [headD,headD,dite_eq_left g,dite_eq_left (g.trans h),cut,cut,
    AlgHom.map_det]
  congr 1
  apply Matrix.ext; intro i j
  change widen h (X (Fin.castLE g i,Fin.castLE g j)) = _
  unfold widen
  rw [aeval_X]
  rfl

lemma widen_flag (h : n ≤ m) (xs : List ℕ) (g : ∀ k ∈ xs, k ≤ n) :
    widen h (flag n xs) = flag m xs := by
  induction xs with
  | nil => simp
  | cons _ _ ih => rw [flag_cons,flag_cons,map_mul,widen_head h (g _ (by simp)),ih (by aesop)]

lemma Depth.wide (h : Depth p a P) (l : n ≤ m) : Depth p a (widen l P) :=
  depth_iff.mpr ((depth_iff.mp h).aeval _ fun _ _ => Divided.X_pow (mem_univ _) _)

def Bound (p a : ℕ) (xs : List ℕ) := ∀ n, Depth p a (flag n xs)
lemma Bound.of_at {xs : List ℕ} (g : ∀ k ∈ xs, k ≤ n) (h : Depth p a (flag n xs)) :
    Bound p a xs := by
  intro m
  by_cases hm : n ≤ m
  · rw [←widen_flag hm xs g]; exact h.wide hm
  by_cases hv : ∀ k ∈ xs, k ≤ m
  · let f : Cell n → ZPoly m := fun w =>
      if hw : w.1.val < m ∧ w.2.val < m then X (⟨w.1,hw.1⟩,⟨w.2,hw.2⟩) else 0
    have hh (w : Cell n) (l : ℕ) : Divided univ (l ! : ℤ) (f w ^ l) := by
      dsimp [f]
      split
      · exact Divided.X_pow (mem_univ _) _
      · cases l with
        | zero => simpa using Divided.one_left (S := univ) (1 : ZPoly m)
        | succ l => rw [zero_pow (by omega)]; exact Divided.zero _
    have H := depth_iff.mpr ((depth_iff.mp h).aeval f hh)
    have hf : (aeval f).comp (widen (le_of_not_ge hm)) = AlgHom.id ℤ (ZPoly m) := by
      ext w
      simp only [AlgHom.comp_apply,widen,aeval_X,AlgHom.id_apply]
      rw [show f _ = X w from by simp [f]]
    rw [←widen_flag (le_of_not_ge hm) xs hv] at H
    exact (show ∀ t, aeval f (widen (le_of_not_ge hm) t) = t from
      fun t => DFunLike.congr_fun hf t) (flag m xs) ▸ H
  push Not at hv
  obtain ⟨k,hk,hk'⟩ := hv
  have hzero : flag m xs = 0 := List.prod_eq_zero (List.mem_map.mpr
    ⟨k,hk,by rw [headD,dite_eq_right (not_le_of_gt hk')]⟩)
  rw [hzero]; exact depth_zero _ _ _
