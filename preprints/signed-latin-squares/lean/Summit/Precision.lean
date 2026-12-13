import Summit.Top
/-! An integral ideal for the two precisions supplied by determinant flags. -/
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Space encode fixed zoom)
open scoped Nat

def tailCost (p n : ℕ) := ∑ i ∈ range (n-1), Bridge.h p (n-1) (i+1)*padicValNat p (i+1)
def layers (p n : ℕ) : ℤ[X] :=
  ∏ i ∈ range (n-1), (X - C ((i+1:ℕ):ℤ)) ^ Bridge.h p (n-1) (i+1)

def room (p n : ℕ) :=
  let L := (n-1-1)/(p-1)
  max (fac p n+1) (n-L-fac p L)

lemma room_le (p n : ℕ) : fac p n+1 ≤ room p n := le_max_left _ _

def errorIdeal (p n : ℕ) : Ideal ℤ[X] :=
  Ideal.span {(p:ℤ[X])^(room p n+power p n)} ⊓
    Ideal.comap (evalRingHom 0) (Ideal.span {(p:ℤ)^(room p n+power p n+tailCost p n)})
def precision (p n : ℕ) : Ideal ℤ[X] :=
  Ideal.span {layers p n * (p:ℤ[X])^(power p n)} ⊔ errorIdeal p n

def FlagClaim (p : ℕ) := ∀ n, liftAt p n ∈ precision p n

variable {p n : ℕ} {f g : ℤ[X]}

lemma energy (p n : ℕ) : Bridge.profile p (n-1) = power p n + tailCost p n := by
  simp only [Bridge.profile,mul_add,mul_one,sum_add_distrib,power,tailCost]

lemma monic_layers (p n : ℕ) : (layers p n).Monic :=
  monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _

lemma degree_layers (p n : ℕ) : (layers p n).natDegree = power p n := by
  rw [layers,natDegree_prod_of_monic _ _ (fun _ _ => (monic_X_sub_C _).pow _)]
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one,power]

lemma layers_at_zero (p n : ℕ) : (p:ℤ)^tailCost p n ∣ (layers p n).eval 0 := by
  rw [tailCost,← prod_pow_eq_pow_sum,layers,eval_prod]
  refine prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  rw [mul_comm,pow_mul,eval_pow,eval_sub,eval_X,eval_C,zero_sub]
  apply pow_dvd_pow_of_dvd
  rw [dvd_neg]
  exact_mod_cast (pow_padicValNat_dvd (p:=p) (n:=i+1))

lemma error_mem : f ∈ errorIdeal p n ↔
    (p:ℤ[X])^(room p n+power p n) ∣ f ∧
    (p:ℤ)^(room p n+power p n+tailCost p n) ∣ f.eval 0 := by
  rw [errorIdeal,Ideal.mem_inf,Ideal.mem_comap,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  rfl

lemma error_lower (h : f ∈ errorIdeal p n) :
    (p:ℤ[X])^(fac p n+power p n) ∣ f ∧
    (p:ℤ)^(fac p n+power p n+tailCost p n) ∣ f.eval 0 :=
  have := room_le p n
  ⟨dvd_trans (pow_dvd_pow _ (by omega)) (error_mem.mp h).1,
    dvd_trans (pow_dvd_pow _ (by omega)) (error_mem.mp h).2⟩

lemma precision_mem : f ∈ precision p n ↔
    ∃ R E, f=layers p n*R+E ∧ (p:ℤ[X])^power p n ∣ R ∧ E ∈ errorIdeal p n := by
  rw [precision,Submodule.mem_sup]
  constructor
  · rintro ⟨x,hx,E,hE,rfl⟩
    obtain ⟨R,rfl⟩ := Ideal.mem_span_singleton.mp hx
    exact ⟨_,E,by rw [mul_assoc],dvd_mul_right _ R,hE⟩
  · rintro ⟨R,E,rfl,⟨s,rfl⟩,hE⟩
    exact ⟨_,Ideal.mem_span_singleton.mpr ⟨s,by rw [mul_assoc]⟩,E,hE,rfl⟩

lemma scaled_of_flag (hf : FlagClaim p) : Scaled p := by
  intro n
  obtain ⟨R,E,he,hr,hE⟩ := precision_mem.mp (hf n)
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right hr _) (dvd_trans
    (pow_dvd_pow _ (Nat.le_add_left _ _)) (error_mem.mp hE).1)

lemma high_error (p n : ℕ) :
    (p:ℤ[X])^(room p n+power p n+tailCost p n) ∈ precision p n := by
  apply (le_sup_right : errorIdeal p n ≤ precision p n)
  rw [error_mem,eval_pow,eval_natCast]
  exact ⟨pow_dvd_pow _ (Nat.le_add_right _ _),dvd_refl _⟩

end Summit
