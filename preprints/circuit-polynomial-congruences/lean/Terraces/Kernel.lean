import Terraces.Free
import Terraces.Rank
/-! A free return through a fixed vertex absorbs a potential difference. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Terraces
open Finset Equiv Polynomial AlonTarsiOrders Voltage
open Rotation (routes jet)


open Module
open Rotation (Arc Shifts Params Forms States Other Space choice offset ends remaining cross
  translate step weight Live Stay)
variable {p : ℕ} [Fact p.Prime] {A B M : Type}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype M] [DecidableEq M]

abbrev Site (p : ℕ) (A B M : Type) := Space p B (Other p A M)
abbrev Edge (p : ℕ) (M : Type) (j : B → Arc A) :=
  ends p (cross M ∘ j) (remaining (p:=p))
abbrev Change (p : ℕ) (A B M : Type) [Fact p.Prime] :
    Site p A B M → Shifts p B (A × M) →ₗ[ZMod p] ZMod p := offset choice

def atTail (j : B → Arc A) : Site p A B M → A
  | .inl (_,i) => (j i).val.1
  | .inr (.inl (_,i)) => i
  | .inr (.inr (.inl (i,_))) => i
  | .inr (.inr (.inr (i,_))) => i

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype M] [DecidableEq M]
  [Fact p.Prime] in
lemma tail_inl (j : B → Arc A) (u : Site p A B M) {a : A}
    (h : Sum.inl a = (Edge p M j u).1) : atTail j u = a := by
  rcases u with ⟨_,i⟩|⟨_,i⟩|⟨i,w⟩|⟨i,w⟩
  · exact (Sum.inl.inj h).symm
  · exact (Sum.inl.inj h).symm
  · exact (Sum.inl.inj h).symm
  · cases h

def potentials (j : B → Arc A) (π : Perm (Site p A B M)) (x : A → ZMod p) :
    Shifts p B (A × M) :=
  (grad p (fun i => (j i).val) x,
    fun iw => x iw.1 - x (atTail j (π (.inr (.inr (.inl iw))))))

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype M] [DecidableEq M] in
lemma translate_gradient (j : B → Arc A) (π : Perm (Site p A B M)) (h : routes (Edge p M j) π)
    (x : A → ZMod p) (u : Site p A B M) :
    Change p A B M u (potentials j π x) = x (atTail j u) - x (atTail j (π u)) := by
  have hh := h u
  rcases u with ⟨d,i⟩|⟨d,i⟩|⟨i,w⟩|⟨i,w⟩
  · rw [tail_inl j _ (a:=(j i).val.2) hh]
    rfl
  · rw [tail_inl j _ (a:=i) hh]
    exact (sub_self _).symm
  · rfl
  · rw [tail_inl j _ (a:=i) hh]
    exact (sub_self _).symm

lemma dim_ker (j : B → Arc A) (π : Perm (Site p A B M)) (h : routes (Edge p M j) π) :
    finrank (ZMod p) (grad p (fun i => (j i).val)).range ≤
    finrank (ZMod p) (displacement π (Change p A B M)).ker := by
  let L := displacement π (Change p A B M)
  let F := (LinearMap.fst (ZMod p) (Params p B) (Params p (A × M))).comp L.ker.subtype
  have hh : (grad p (fun i => (j i).val)).range ≤ F.range := by
    rintro _ ⟨x,rfl⟩
    have hz : potentials j π x ∈ L.ker := by
      apply LinearMap.mem_ker.mpr
      funext C
      rw [show L = displacement π (Change p A B M) from rfl,displacement_apply]
      simp only [translate_gradient _ _ h, sum_sub_distrib]
      rw [sum_next π C (fun i => x (atTail j i)),sub_self]
      rfl
    exact ⟨⟨_,hz⟩,rfl⟩
  exact (Submodule.finrank_mono hh).trans F.finrank_range_le

end Terraces
