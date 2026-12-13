import Tilt.Descent
set_option autoImplicit false
noncomputable section
namespace Tilt
open Finset Equiv

variable {I : Type} [Fintype I] [DecidableEq I] {a t p : ℕ}


lemma forced {x : Word I a} (s : I) (m : ℕ) (hm : m ≤ (x s).val)
    (F G : Word I a → ℤ) (h : ∀ y, (x s).val = (y s).val + m → F y = G y) :
    run t F m x = run t G m x := by
  induction m generalizing x with
  | zero => exact h _ rfl
  | succ m ih =>
    rw [run,run,trans,trans]
    congr 1
    apply sum_congr rfl
    intro y _
    split
    next he =>
      have hu := he.2 s
      exact ih (by omega) (fun z hz => h z (by omega))
    exact rfl

lemma run_zero (x : Word I a) (m : ℕ) : run t (fun _ => 0) m x = 0 := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp [run, trans, ih]

theorem early {m : ℕ} {D : ℤ} (ht : 0<t) (hm : m+1<a)
    (h : divides D a t m) : dies D a t m := by
  intro I _ _ F x hx
  let i : Fin a := ⟨m+1,hm⟩
  have hi := hx i
  have hs : 0 < #(fiber x i) := by
    rw [hi]; exact Nat.mul_pos (Nat.sub_pos_of_lt hm) ht
  obtain ⟨s,hmem⟩ := card_pos.mp hs
  have hv : (x s).val=m+1 := congrArg Fin.val (mem_fiber.mp hmem)
  let G := fun y : Word I a => if (y s).val=0 then 0 else F y
  have h₀ := h _ G x hx
  rw [forced s (m+1) hv.ge G (fun _ => 0) (by
      intro y hy
      simp [G,show (y s).val=0 by omega]),
      run_zero,zero_sub] at h₀
  rw [forced s m (by omega : m ≤ (x s).val) G F (by
      intro y hy
      simp [G,show (y s).val≠0 by omega])] at h₀
  simpa using h₀

theorem rate_of_power (ha : 1 ≤ a) (hp : p.Prime) {s : ℕ} (pow : t+1=p^s) :
    rate p a t := by
  intro m I f dec F x hx
  let ord := LinearOrder.lift' _ (Fintype.equivFin I).injective
  have hd : dec = ord.toDecidableEq := Subsingleton.elim _ _
  cases a with
  | zero => omega
  | succ a =>
    subst dec
    exact transfer hp pow m F hx

theorem first_exact : firstQuestion := by
  rintro p a t m hp ha ht ⟨s,pow⟩
  constructor
  · intro h
    by_contra! hm
    have nd : ¬ (p:ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
    exact never_dies nd ha (early ht hm h)
  · intro hm I f dec F x hx
    have h := rate_of_power ha hp pow m _ F _ hx
    exact dvd_trans (dvd_pow_self _ (by omega)) h
end Tilt
