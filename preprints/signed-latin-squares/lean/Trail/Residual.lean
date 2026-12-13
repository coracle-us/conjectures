import Trail.Four
/-! # Complementation exchanges the p-regular graph with a residual (p−2)-regular table -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {p : ℕ} {a : Table V}

variable {q : Perm V}

def marked (p : ℕ) (a : Table V) (q : Perm V) := good a ∧ plain p a ∧ ∀ v, (v,q v) ∈ a.2

lemma marked_flip (hc : Fintype.card V = 2*p+1) (hp : 2 ≤ p)
    (h : marked p a q) : filling (p-2) 1 (flip a) q := by
  obtain ⟨ha,hn,he⟩ := h
  have ht : trio a.1 :=
    ⟨fun v => (occ_all _ v).mp (hn v).1,
      fun v => ha.1 0 1 (by decide) v ((occ_all _ v).mp (hn v).1 0)⟩
  refine ⟨?_,?_,?_⟩
  · intro v
    obtain ⟨h1,h2⟩ := ha.2.1 _ _ (he v)
    exact ⟨ht.1 v,ht.2 v,h1.symm,fun k => (h2 k).symm⟩
  · intro v w hw
    obtain ⟨h1,h2,h3⟩ := (mem_flip _ _).mp hw
    exact ⟨h1,h2,fun h => h3 (h ▸ he v)⟩
  · intro v
    have er := flip_rows ht ha.2.1 v
    have ec := flip_cols ht ha.2.1 v
    have hr := (hn v).2
    have hm : row a.2 v = col a.2 v := ha.2.2 v
    omega

lemma filling_fit {d : ℕ} (h : filling d 1 a q) : fits a.1 a.2 :=
  fun v w hw => ⟨(h.2.1 v w hw).1,(h.2.1 v w hw).2.1⟩

lemma filling_flip (hc : Fintype.card V = 2*p+1) (hp : 2 ≤ p)
    (h : filling (p-2) 1 a q) : marked p (flip a) q := by
  have ht : trio a.1 := ⟨fun v => (h.1 v).1,fun v => (h.1 v).2.1⟩
  have hf := filling_fit h
  have eb (v : V) : row (flip a).2 v = p ∧ col (flip a).2 v = p := by
    have er := flip_rows ht hf v
    have ec := flip_cols ht hf v
    have hm := h.2.2 v
    omega
  refine ⟨⟨trio_sep ht,flip_fit a,fun v => (eb v).1.trans (eb v).2.symm⟩,
    fun v => ⟨(occ_all _ v).mpr (ht.1 v),(eb v).1⟩,?_⟩
  intro v
  exact (mem_flip _ _).mpr ⟨(h.1 v).2.2.1.symm,fun k => ((h.1 v).2.2.2 k).symm,
    fun he => (h.2.1 v _ he).2.2 rfl⟩

open Classical
lemma normalizer (hc : Fintype.card V = 2*p+1) (hp : 2 ≤ p) :
    groupSum (p-2) (1:Perm V) =
    ∑ w : Table V × Perm V, if marked p w.1 w.2 then signed4 1 w.1 w.2 else 0 := by
  let S := univ.filter (fun w : Table V × Perm V => filling (p-2) 1 w.1 w.2)
  let T := univ.filter (fun w : Table V × Perm V => marked p w.1 w.2)
  let f (w : Table V × Perm V) := signed4 1 w.1 w.2
  suffices he : ∑ w ∈ S, f w = ∑ w ∈ T, f w by simpa [S,T,f,sum_filter,groupSum] using he
  refine sum_bij' (fun w _ => (flip w.1,w.2)) (fun w _ => (flip w.1,w.2))
    (fun w hw => mem_filter.mpr ⟨mem_univ _,filling_flip hc hp (mem_filter.mp hw).2⟩)
    (fun w hw => mem_filter.mpr ⟨mem_univ _,marked_flip hc hp (mem_filter.mp hw).2⟩)
    (fun w hw => Prod.ext (flip_flip (filling_fit (mem_filter.mp hw).2)) rfl)
    (fun w hw => Prod.ext (flip_flip (mem_filter.mp hw).2.1.2.1) rfl) (fun _ _ => rfl)

lemma det_expansion (D : Edges V) :
    (mat ℤ D).det = ∑ q : Perm V, if ∀ v, (v,q v) ∈ D then (Perm.sign q : ℤ) else 0 := by
  rw [← Matrix.det_transpose,Matrix.det_apply']
  refine sum_congr rfl fun q _ => ?_
  by_cases h : ∀ v, (v,q v) ∈ D
  · simp [mat,h]
  rw [ite_eq_right h]
  push Not at h
  obtain ⟨v,hv⟩ := h
  have e : ∏ i, (mat ℤ D)ᵀ (q i) i = 0 := prod_eq_zero (mem_univ v) (by simp [mat,hv])
  rw [e,mul_zero]

lemma group_one (hc : Fintype.card V = 2*p+1) (hp : 2 ≤ p) :
    groupSum (p-2) (1:Perm V) = ∑ a ∈ univ.filter (@good V _ _), target p a := by
  rw [normalizer hc hp,Fintype.sum_prod_type,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : good a
  · rw [ite_eq_left ha,target]
    by_cases hn : plain p a
    · rw [ite_eq_left hn,det_expansion,mul_sum]
      refine sum_congr rfl fun q _ => ?_
      simp [marked,ha,hn,signed4]
    · simp [marked,hn]
  · simp [marked,ha]

end Trail
