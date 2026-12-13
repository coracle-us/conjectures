import Schmidt.Werner

/-!
# Four real moments determine each twirled operator

Take the trace and the three swap expectations. If their differences
all vanish, the difference of the two invariant matrices pairs to zero
against its own adjoint and hence is zero.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Schmidt
open Matrix

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {X Y : Op (I × J)} {t u v w t' u' v' w' : ℝ}

structure Moments (X : Op (I × J)) (t u v w : ℝ) : Prop where
  tr : X.trace = t
  first : (swapA I J * X).trace = u
  second : (swapB I J * X).trace = v
  both : (swapAB I J * X).trace = w

theorem Moments.add (h : Moments X t u v w) (g : Moments Y t' u' v' w') :
    Moments (X+Y) (t+t') (u+u') (v+v') (w+w') := by
  constructor <;> simp [mul_add,h.tr,g.tr,h.first,g.first,h.second,g.second,h.both,g.both]

theorem Moments.scale (h : Moments X t u v w) (c : ℝ) :
    Moments (c • X) (c*t) (c*u) (c*v) (c*w) := by
  constructor <;> simp [trace_smul,h.tr,h.first,h.second,h.both,Complex.real_smul]

theorem Moments.congr (h : Moments X t u v w) (ht : t = t') (hu : u = u')
    (hv : v = v') (hw : w = w') : Moments X t' u' v' w' := by
  subst_vars
  exact h

theorem moments_convex (t u v w : ℝ) :
    Convex ℝ {X : Op (I × J) | Moments X t u v w} := by
  intro A hA B hB a b _ _ hab
  change Moments A _ _ _ _ at hA
  change Moments B _ _ _ _ at hB
  refine ((hA.scale a).add (hB.scale b)).congr ?_ ?_ ?_ ?_ <;> rw [←add_mul,hab,one_mul]

theorem Werner.pairing (h : Werner Y) {U : Sq I} {V : Sq J}
    (hu : Unitary U) (hv : Unitary V) (X : Op (I × J)) :
    (Y * conjugate (localW U V) X).trace = (Y * X).trace := by
  rw [conjugate_apply,←mul_assoc,←mul_assoc,←h U V hu hv,mul_assoc (localW U V) Y]
  exact (unitary_localW hu hv).preserves_trace _

theorem Moments.orbit (h : Moments X t u v w) (hy : Y ∈ convexHull ℝ (Schmidt.orbit X)) :
    Moments Y t u v w := by
  refine convexHull_min ?_ (moments_convex _ _ _ _) hy
  rintro _ ⟨⟨U,V⟩,⟨hu,hv⟩,rfl⟩
  change Unitary U at hu
  change Unitary V at hv
  exact ⟨((unitary_localW hu hv).preserves_trace _).trans h.tr,
    (swapA_werner.pairing hu hv X).trans h.first,
    (swapB_werner.pairing hu hv X).trans h.second,
    (swapAB_werner.pairing hu hv X).trans h.both⟩

variable [Nontrivial I] [Nontrivial J]

theorem Moments.zero (h : Moments X 0 0 0 0) (hw : Werner X) : X = 0 := by
  obtain ⟨c,u,v,w,he⟩ := hw.form
  apply energy_eq_zero
  unfold energy
  have had := congrArg Matrix.conjTranspose he
  simp only [conjTranspose_add,conjTranspose_smul,conjTranspose_one,swapA_adjoint,
    swapB_adjoint,swapAB_adjoint] at had
  rw [had]
  simp [add_mul,h.tr,h.first,h.second,h.both]

theorem Moments.unique (h : Moments X t u v w) (g : Moments Y t u v w)
    (hx : Werner X) (hy : Werner Y) : X = Y := by
  apply sub_eq_zero.mp
  refine Moments.zero ?_ (hx.sub hy)
  constructor <;> simp [mul_sub,h.tr,g.tr,h.first,g.first,h.second,g.second,h.both,g.both]

theorem Moments.hull (h : Moments X t u v w) (g : Moments Y t u v w)
    (hy : Werner Y) : Y ∈ convexHull ℝ (Schmidt.orbit X) := by
  obtain ⟨Z,hz,hW⟩ := twirl X
  rw [g.unique (h.orbit hz) hy hW]
  exact hz

theorem Moments.transfer {r : ℕ} (h : Moments X t u v w) (g : Moments Y t u v w)
    (hy : Werner Y) (hr : Bound r X) : Bound r Y :=
  hr.orbit (h.hull g hy)

theorem Moments.transfer_pt {r : ℕ} (h : Moments X t u v w) (g : Moments Y t u v w)
    (hy : Werner Y) (hr : Bound r (pt X)) : Bound r (pt Y) :=
  hr.orbit_pt (h.hull g hy)

end Schmidt
