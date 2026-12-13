import Immanant.Descent

/-! Any compatible initial data give a functional on the quantum quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Immanant
open Finset Equiv
variable {K : Type} [Field K] {v : K} {n r : ℕ}


def onWords (F : U → V K) (w : WordX) : K :=
  match w with
  | [a,b,c,d,e] => F ![a.1,b.1,c.1,d.1,e.1] ![a.2,b.2,c.2,d.2,e.2]
  | _ => 0

def ev (F : U → V K) : FreeX K →ₗ[K] K :=
  Finsupp.linearCombination K (onWords F)

lemma eta_word (a : U) : ![a 0,a 1,a 2,a 3,a 4] = a := by
  funext i
  fin_cases i <;> rfl

lemma ev_mono (F : U → V K) (a b : U) : ev F (mono K a b) = F a b := by
  rw [ev,mono,Finsupp.linearCombination_single,one_smul]
  change F ![a 0,a 1,a 2,a 3,a 4] ![b 0,b 1,b 2,b 3,b 4] = _
  rw [eta_word,eta_word]

lemma ev_zero (F : U → V K) (w : WordX) (h : w.length ≠ 5) : onWords F w = 0 := by
  unfold onWords
  split
  · exact (h rfl).elim
  rfl

lemma ev_size (F : U → V K) (h : n ≠ 5) (a b : Row n) : ev F (mono K a b) = 0 := by
  rw [ev,mono,Finsupp.linearCombination_single,one_smul,ev_zero]
  simpa only [List.length_ofFn]

lemma rise_flip {a : U} {i : I} (h : rise a i) : drop (flipAt a i) i := by
  rw [drop,flip_left,flip_right]
  exact h

lemma op_rise {b : U} {i : I} (h : rise b i) (v : K) (f : V K) :
    op v i f b = f (flipAt b i) := by rw [op,rate_lt v h,zero_mul,add_zero]

lemma op_flat {b : U} {i : I} (h : flat b i) (v : K) (f : V K) :
    op v i f b = v * f b := by
  unfold flat at h
  rw [op,flip_same h,h,rate_eq]
  ring

lemma op_drop {b : U} {i : I} (h : drop b i) (v : K) (f : V K) :
    op v i f b = f (flipAt b i) + (v-v⁻¹)*f b := by rw [op,rate_gt v h]

lemma extend_rise (hv : v≠0) (g : U → V K) {a : U} {i : I} (h : rise a i) :
    extendF v g (flipAt a i) = op v i (extendF v g a) := by
  rw [move_drop hv g _ i (rise_flip h),flip_twice]

lemma annihilate_rel (hv : v≠0) {g : U → V K} (hg : compatible v g) {p : FreeX K}
    (hp : p ∈ relX v) : ev (extendF v g) p = 0 := by
  obtain ⟨n,a,b,i,h⟩ := hp
  dsimp only at h
  by_cases hn : n+1=5
  · have he : n=4 := by omega
    subst n
    rcases h with ⟨ha,hb,rfl⟩ | ⟨ha,hb,rfl⟩ | ⟨ha,hb,rfl|rfl⟩
    · rw [map_sub,map_smul,ev_mono,ev_mono,flip_same ha,smul_eq_mul,sub_eq_zero,
        ← op_rise hb v (extendF v g a),move_flat hv g hg a i ha,Pi.smul_apply,smul_eq_mul]
    · rw [map_sub,map_smul,ev_mono,ev_mono,flip_same hb,smul_eq_mul,sub_eq_zero,
        extend_rise hv g ha,op_flat hb]
    · rw [map_sub,ev_mono,ev_mono,extend_rise hv g ha,op_rise hb,sub_self]
    · rw [map_sub,map_sub,map_smul,ev_mono,ev_mono,ev_mono,smul_eq_mul,
        extend_rise hv g ha,op_drop (rise_flip hb),flip_twice]
      ring
  rcases h with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl|rfl⟩ <;>
    simp only [map_sub,map_smul,ev_size _ hn,smul_zero,sub_self]

lemma supported (hv : v≠0) (g : U → V K) {c : U} (hg : ∀ a b, g a b ≠ 0 →
    (List.ofFn a).Perm (List.ofFn c) ∧ (List.ofFn b).Perm (List.ofFn c))
    (a b : U) (h : extendF v g a b ≠ 0) :
    (List.ofFn a).Perm (List.ofFn c) ∧ (List.ofFn b).Perm (List.ofFn c) := by
  by_cases ha : Monotone a
  · rw [sorted_value _ _ ha] at h
    exact hg a b h
  rw [Fin.monotone_iff_le_succ] at ha
  push Not at ha
  obtain ⟨i,hi⟩ := ha
  have hi' : drop a i := hi
  have hs := lower hi'
  have pa : (List.ofFn (flipAt a i)).Perm (List.ofFn a) := (Equiv.swap _ _).ofFn_comp_perm _
  have pb : (List.ofFn (flipAt b i)).Perm (List.ofFn b) := (Equiv.swap _ _).ofFn_comp_perm _
  by_cases hb : extendF v g (flipAt a i) b = 0
  · rw [move_drop hv g _ i hi',op,hb,mul_zero,add_zero] at h
    obtain ⟨x,y⟩ := supported hv g hg (flipAt a i) (flipAt b i) h
    exact ⟨pa.symm.trans x,pb.symm.trans y⟩
  obtain ⟨x,y⟩ := supported hv g hg (flipAt a i) b hb
  exact ⟨pa.symm.trans x,y⟩
termination_by weight a

end Immanant
