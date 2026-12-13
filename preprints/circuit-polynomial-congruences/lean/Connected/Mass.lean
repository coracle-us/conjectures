import Connected.Glue
/-! Multiplicative weights for arbitrary labelled directed graphs. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Connected
open Finset
open Equiv Polynomial AlonTarsiOrders
variable {I E V : Type} [DecidableEq I] {c : E → I} {G H J : Finset I} {t : I}

variable [Fintype E] [DecidableEq E] (c : E → I) (v : E → V × V)

def Valid (G : Finset I) (π : Perm (Edges c G)) :=
  Rotation.routes (fun x => v x.val) π

open Classical in
def weight (G : Finset I) (π : Perm (Edges c G)) : ℤ[X] :=
  if Valid c v G π then X^numCycles π else 0

def total (G : Finset I) := ∑ π, weight c v G π

open Classical in
def atom (G : Finset I) := ∑ π with Whole c G π, weight c v G π

open Classical in
lemma atom_eq (G : Finset I) : atom c v G =
    ∑ π with Whole c G π ∧ Valid c v G π, (X:ℤ[X])^numCycles π := by
  rw [atom,← filter_filter]
  exact (sum_filter ..).symm

omit [DecidableEq E] in
lemma weight_split (h : H ⊆ G) (q : Perm (Edges c H) × Perm (Edges c (G \ H))) :
    weight c v G (glue c h q) = weight c v H q.1 * weight c v (G \ H) q.2 := by
  classical
  have he : Valid c v G (glue c h q) ↔ Valid c v H q.1 ∧ Valid c v (G \ H) q.2 := by
    rw [Valid,glue,Rotation.routes_congr]
    simp only [Valid,Rotation.routes,Sum.forall]
    rfl
  simp only [weight,glue,numCycles_permCongr,numCycles_sumCongr,pow_add]
  split_ifs <;> (try simp only [zero_mul,mul_zero]) <;> tauto

open Classical in
lemma factor_at (h : H ⊆ G) :
    atom c v H * total c v (G \ H) = ∑ π with First c G π H, weight c v G π := by
  classical
  rw [atom,total,sum_mul]
  simp only [mul_sum]
  rw [← sum_product']
  refine sum_bij (fun q _ => glue c h q) ?_ ?_ ?_ (fun q _ => (weight_split c v h q).symm)
  · exact fun q hq => mem_filter.mpr ⟨mem_univ _,
      (first_join h).mpr (mem_filter.mp (mem_product.mp hq).1).2⟩
  · exact fun _ _ _ _ e => glue_inj h e
  · intro π hπ
    have he := (mem_filter.mp hπ).2
    obtain ⟨q,rfl⟩ := split_glue h he.1
    exact ⟨q,mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(first_join h).mp he⟩,mem_univ _⟩,rfl⟩

theorem component (ht : t ∉ G) :
    total c v (insert t G) = ∑ H ∈ G.powerset,
      atom c v (insert t H) * total c v (G \ H) := by
  classical
  have eq (H : Finset I) (hh : H ∈ G.powerset) :
      atom c v (insert t H) * total c v (G \ H) =
        ∑ π, if First c (insert t G) π (insert t H) then weight c v (insert t G) π else 0 := by
    have e : (insert t G \ insert t H) = G \ H := by
      ext x
      by_cases h : x = t <;> simp [h,ht]
    rw [← e,factor_at c v (insert_subset_insert t (mem_powerset.mp hh)),sum_filter]
  rw [sum_congr rfl eq,sum_comm,total]
  apply sum_congr rfl
  intro π _
  obtain ⟨J,hj,hh,hp⟩ := first_exists (mem_insert_self ..) π
  have hm : J.erase t ∈ G.powerset := by
    apply mem_powerset.mpr
    intro x hx
    exact (mem_insert.mp (hj (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
  rw [sum_eq_single_of_mem _ hm]
  · rw [insert_erase hh,ite_eq_left hp]
  · intro H hH hn
    rw [ite_eq_right]
    intro hc
    have hne : t ∉ H := fun e => ht ((mem_powerset.mp hH) e)
    exact hn ((erase_insert hne).symm.trans
      (congrArg (fun u : Finset I => u.erase t) (First.unique hc hp (mem_insert_self ..) hh)))

lemma total_empty : total c v ∅ = 1 := by
  have : IsEmpty (Edges c ∅) := ⟨fun i => notMem_empty _ i.property⟩
  let : Unique (Perm (Edges c ∅)) := uniqueOfSubsingleton 1
  rw [total,Fintype.sum_unique]
  have he (π : Perm (Edges c ∅)) : Valid c v ∅ π := fun x => isEmptyElim x
  have hc (π : Perm (Edges c ∅)) : numCycles π = 0 := by
    rw [numCycles,Nat.card_eq_zero]
    left
    exact ⟨fun q => Quotient.inductionOn q fun x => isEmptyElim x⟩
  simp [weight,he,hc]

end Connected
