import Residual

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Twin

open Module
open scoped Classical
variable {K : Type} [Field K] [Fintype K] {r : ℕ}

def fiber (r : ℕ) (z : K) := (mid K r).filter fun A => slope A = z

lemma fiber_same (r : ℕ) (z : K) : (fiber r z).card = (fiber r (0:K)).card := by
  obtain ⟨L,hl,ht⟩ := tilt (a (r := r)) (ab z) ((1,0),0) (by simp) (by simp)
  have he := ht t rfl
  have hm (x : W K r) : flat (L x) ↔ flat x := and_congr Iff.rfl (by rw [he])
  have hf (A : Deck K r) : A.map (act L).toEmbedding ∈ fiber r (0:K) ↔ A ∈ fiber r z := by
    rw [fiber,fiber,mem_filter,mem_filter,mid,in_act L hm]
    apply and_congr_right
    intro ha
    have hb := (in_act L hm _ A).mpr ha
    obtain ⟨v,hv,h1,_⟩ := line hb
    have h₁ := slope_spec hb _ hv
    have h₂ := slope_spec ha _ ((z_act L _ v).mp hv)
    have hl' : (L v).1.1 = v.1.1 + z*v.2 := hl v
    have ht' : (L v).2 = v.2 := he v
    rw [hl',ht',h1,mul_one,mul_one] at h₂
    rw [h1,mul_one] at h₁
    rw [← h₁,← h₂,add_eq_right]
  apply card_bij fun A _ => A.map (act L).toEmbedding
  · exact fun A h => (hf A).mpr h
  · exact fun _ _ _ _ hs => map_injective _ hs
  intro B hb
  let A := B.map (act L).symm.toEmbedding
  have ha : A.map (act L).toEmbedding = B := by ext x; simp [A]
  exact ⟨A,(hf _).mp (by rw [ha]; exact hb),ha⟩

lemma fiber_total (r : ℕ) : Fintype.card K * (fiber r (0:K)).card = (mid K r).card := by
  calc
    _ = ∑ _z : K, (fiber r (0:K)).card := by simp
    _ = ∑ z : K, (fiber r z).card := sum_congr rfl (fun z _ => (fiber_same r z).symm)
    _ = _ := by simpa [fiber] using (sum_fiberwise (mid K r) slope (fun _ => (1:ℕ)))

lemma alt_zero {A : Deck K r} (h : A ∈ mid K r) : A ∈ alt r 0 ↔ slope A ≠ 0 := by
  rw [alt_iff]
  constructor
  · rintro ⟨_,hz⟩ hs
    obtain ⟨v,hv,h1,_⟩ := line h
    have he := hz v hv (by rw [slope_spec h _ hv,hs]; simp)
    simp [he] at h1
  refine fun hs => ⟨(mid_iff _ |>.mp h).1, fun x hx h0 =>
    (mem_tests.mp h).2 x ⟨trivial,?_⟩ hx⟩
  rw [slope_spec h _ hx,zero_mul,add_zero] at h0
  exact (mul_eq_zero.mp h0).resolve_left hs

def extra (K : Type) [Field K] [Fintype K] (r : ℕ) := alt r (0:K) \ mid K r

lemma extra_count (r : ℕ) : Fintype.card K * (extra K r).card = (mid K r).card := by
  have h0 : mid K r \ alt r (0:K) = fiber r (0:K) := by
    ext A
    rw [mem_sdiff,fiber,mem_filter]
    exact and_congr_right fun ha => by rw [alt_zero ha,not_not]
  have he : (extra K r).card = (fiber r (0:K)).card := by
    unfold extra
    rw [←h0,card_sdiff,card_sdiff,inter_comm,alt_eq]
  rw [he,fiber_total]

end Twin

