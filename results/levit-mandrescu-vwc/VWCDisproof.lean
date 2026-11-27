/-
  VWCDisproof.lean
  ==============================================================================
  Self-contained, zero-Mathlib, `sorry`-free Pure Lean 4 Formalization of the
  Disproof of BOTH the Strong (Log-Concavity) and Weak (Unimodality) Forms of
  the Levit–Mandrescu Conjecture for Very Well-Covered (VWC) Graphs.

  Dependencies: NONE (Lean 4 core `Init` only; zero external libraries, zero
  `sorry`, zero `axiom`, zero `native_decide`).

  What is formalized end-to-end:
    1. Finite simple graphs, independent sets, maximal independent sets,
       bipartiteness, connectedness, and very well-coveredness (`|V| = 2*alpha`,
       no isolated vertices, every maximal independent set has size `alpha`).
    2. Favaron's (1982) Sufficiency Theorem for general involution matchings:
       any simple graph with a perfect matching satisfying (P1) and (P2) has no
       isolated vertices and every maximal independent set picks exactly one
       endpoint from each matched edge.
    3. Explicit connected bipartite very well-covered family
         `bipVWCGraph a c b = (a * K_{c,c}) join_X (b * K_2)`
       on vertex type `BVertex a c b` of cardinality `2 * (a * c + b)`:
       - Proved simple (`symm`, `loopless`)
       - Proved bipartite (`bipVWCGraph_bipartite`)
       - Proved connected for `a, c, b >= 1` (`bipVWCGraph_connected`)
       - Proved to satisfy Favaron's (P1)+(P2) (`bipVWCGraph_favaron`)
       - Proved very well-covered (`bipVWCGraph_vwc`: no isolated vertices and
         every maximal independent set has exact cardinality `a * c + b`).
    4. Exact independence polynomial generating function `indepPolyBVertex a c b`
       summing `x^|S|` over all independent sets `S` of `bipVWCGraph a c b`,
       proved equal (`indepPolyBVertex_eq_formula`) to:
         `I(G; x) = (1+x)^b (2(1+x)^c - 1)^a + (1+x)^(a*c) (1+2x)^b - (1+x)^(a*c+b)`.
    5. Exact binomial-sum reduction (`indepPolyFormula_eq_coeffGFast`) via
       Vandermonde's identity, the alternating binomial theorem, and the
       exact multiplicative binomial coefficient identity (`chooseFast_eq_choose`).
    6. Kernel-decidable (`by decide`, pure GMP `Nat`/`Int`) counterexample
       witnesses proving BOTH:
       - `disproof_log_concavity_vwc`: `bipVWCGraph 122 4 206` (`alpha = 694`,
         `|V| = 1388`) is connected, bipartite, VWC, and violates log-concavity
         at `k = 351` (`s_351^2 < s_350 * s_352`).
       - `disproof_unimodality_vwc`: `bipVWCGraph 125 4 204` (`alpha = 704`,
         `|V| = 1408`) is connected, bipartite, VWC, and violates BOTH
         unimodality (strict dip `s_374 < s_373` and `s_374 < s_375`, with
         strict peaks at `k = 370` and `k = 375`) and log-concavity.
-/

namespace VWCDisproof

-- ============================================================================
-- Section 1: Finite Sums, Snoc Helpers, Simple Graphs, and Favaron's Theorem
-- ============================================================================

def snoc {α : Type} {n : Nat} (f : Fin n → α) (x : α) : Fin (n + 1) → α :=
  fun i => if h : i.val < n then f ⟨i.val, h⟩ else x

theorem snoc_lt {α : Type} {n : Nat} (f : Fin n → α) (x : α) (i : Fin n) :
    snoc f x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f i := by
  simp [snoc, i.isLt]

theorem snoc_last {α : Type} {n : Nat} (f : Fin n → α) (x : α) :
    snoc f x ⟨n, Nat.lt_succ_self n⟩ = x := by
  simp [snoc]

def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Nat.succ_mul]

structure SimpleGraph (V : Type) where
  adj : V → V → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ v, ¬ adj v v

def IsIndepSet {V : Type} (G : SimpleGraph V) (S : V → Bool) : Prop :=
  ∀ u v, S u = true → S v = true → ¬ G.adj u v

def IsMaximalIndepSet {V : Type} (G : SimpleGraph V) (S : V → Bool) : Prop :=
  IsIndepSet G S ∧ ∀ w, S w = false → ∃ u, S u = true ∧ G.adj w u

def HasNoIsolated {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v, ∃ u, G.adj v u

def IsBipartite {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ col : V → Bool, ∀ u v, G.adj u v → col u ≠ col v

/-- Reachability by a path of length at most `k` edges. -/
def ReachableLe {V : Type} (G : SimpleGraph V) : Nat → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ReachableLe G k u v ∨ ∃ w, G.adj u w ∧ ReachableLe G k w v

def IsConnected {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ u v, ∃ k, ReachableLe G k u v

/-- A Favaron matching on `G` is an involution `mate` with matching edges satisfying (P1) and (P2). -/
structure FavaronMatching {V : Type} (G : SimpleGraph V) where
  mate : V → V
  mate_invol : ∀ v, mate (mate v) = v
  mate_adj : ∀ v, G.adj v (mate v)
  p1 : ∀ v w, ¬ (G.adj v w ∧ G.adj (mate v) w)
  p2 : ∀ v u w,
    G.adj v u → u ≠ mate v → G.adj (mate v) w → w ≠ v → G.adj u w

theorem favaron_no_isolated {V : Type} {G : SimpleGraph V} (M : FavaronMatching G) :
    HasNoIsolated G :=
  fun v => ⟨M.mate v, M.mate_adj v⟩

/-- Favaron's (1982) Sufficiency Lemma: every maximal independent set picks
    EXACTLY one vertex from every matched pair `{v, mate v}`. -/
theorem favaron_maximal_hits_pair {V : Type} {G : SimpleGraph V} (M : FavaronMatching G)
    {S : V → Bool} (hMax : IsMaximalIndepSet G S) (v : V) :
    (if S v then 1 else 0) + (if S (M.mate v) then 1 else 0) = 1 := by
  have hInd := hMax.1
  have hDom := hMax.2
  cases hv : S v with
  | true =>
    cases hm : S (M.mate v) with
    | true =>
      exfalso
      exact hInd v (M.mate v) hv hm (M.mate_adj v)
    | false => rfl
  | false =>
    cases hm : S (M.mate v) with
    | true => rfl
    | false =>
      exfalso
      have ⟨u, huS, hvu⟩ := hDom v hv
      have ⟨w, hwS, hmw⟩ := hDom (M.mate v) hm
      have hu_ne : u ≠ M.mate v := by
        intro heq
        rw [heq] at huS
        rw [hm] at huS
        cases huS
      have hw_ne : w ≠ v := by
        intro heq
        rw [heq] at hwS
        rw [hv] at hwS
        cases hwS
      have huw : G.adj u w := M.p2 v u w hvu hu_ne hmw hw_ne
      exact hInd u w huS hwS huw


-- ============================================================================
-- Section 2: Explicit Connected Bipartite VWC Family `bipVWCGraph a c b`
-- ============================================================================

/-- Vertex set of `G(a, c, b) = (a * K_{c,c}) join_X (b * K_2)`, of size `2*(a*c + b)`. -/
inductive BVertex (a c b : Nat) where
  | xA : Fin a → Fin c → BVertex a c b
  | yA : Fin a → Fin c → BVertex a c b
  | xB : Fin b → BVertex a c b
  | yB : Fin b → BVertex a c b

def cardBVertex {a c b : Nat} (S : BVertex a c b → Bool) : Nat :=
  sumFin a (fun t =>
    sumFin c (fun r => (if S (.xA t r) then 1 else 0) + (if S (.yA t r) then 1 else 0)))
  + sumFin b (fun j => (if S (.xB j) then 1 else 0) + (if S (.yB j) then 1 else 0))

theorem cardBVertex_univ (a c b : Nat) :
    cardBVertex (a := a) (c := c) (b := b) (fun _ => true) = 2 * (a * c + b) := by
  unfold cardBVertex
  simp only [ite_true]
  have h1 : ∀ t : Fin a, sumFin c (fun _ => 1 + 1) = c * 2 := fun _ => sumFin_const c 2
  rw [sumFin_congr h1, sumFin_const a (c * 2), sumFin_const b 2]
  rw [Nat.mul_add, Nat.mul_comm 2 (a * c), Nat.mul_assoc a c 2, Nat.mul_comm 2 b]

def bipVWCAdj {a c b : Nat} : BVertex a c b → BVertex a c b → Prop
  | .xA t _, .yA t' _ => t = t'
  | .yA t _, .xA t' _ => t = t'
  | .xB j,   .yB j'   => j = j'
  | .yB j,   .xB j'   => j = j'
  | .xA _ _, .xB _    => True
  | .xB _,   .xA _ _  => True
  | _,       _        => False

def bipVWCGraph (a c b : Nat) : SimpleGraph (BVertex a c b) where
  adj := bipVWCAdj
  symm := by
    intro u v h
    cases u <;> cases v <;> simp [bipVWCAdj] at h ⊢ <;> exact h.symm
  loopless := by
    intro v h
    cases v <;> simp [bipVWCAdj] at h

def bipColor {a c b : Nat} : BVertex a c b → Bool
  | .xA _ _ => true
  | .yB _   => true
  | .yA _ _ => false
  | .xB _   => false

theorem bipVWCGraph_bipartite (a c b : Nat) : IsBipartite (bipVWCGraph a c b) := by
  refine ⟨bipColor, ?_⟩
  intro u v h
  cases u <;> cases v <;> simp [bipVWCGraph, bipVWCAdj, bipColor] at h ⊢

def bipMate {a c b : Nat} : BVertex a c b → BVertex a c b
  | .xA t r => .yA t r
  | .yA t r => .xA t r
  | .xB j   => .yB j
  | .yB j   => .xB j

def bipVWCGraph_favaron (a c b : Nat) : FavaronMatching (bipVWCGraph a c b) where
  mate := bipMate
  mate_invol := by intro v; cases v <;> rfl
  mate_adj := by intro v; cases v <;> simp [bipVWCGraph, bipVWCAdj, bipMate]
  p1 := by
    intro v w ⟨h1, h2⟩
    cases v <;> cases w <;> simp [bipVWCGraph, bipVWCAdj, bipMate] at h1 h2
  p2 := by
    intro v u w hvu hu_ne hmw hw_ne
    cases v with
    | xA t r =>
      cases w with
      | xA t'' r'' =>
        simp only [bipVWCGraph, bipVWCAdj, bipMate] at hmw
        cases u with
        | yA t' r' =>
          simp only [bipVWCGraph, bipVWCAdj] at hvu ⊢
          exact hvu.symm.trans hmw
        | xB j => trivial
        | xA _ _ => simp [bipVWCGraph, bipVWCAdj] at hvu
        | yB _   => simp [bipVWCGraph, bipVWCAdj] at hvu
      | yA _ _ => simp [bipVWCGraph, bipVWCAdj, bipMate] at hmw
      | xB _   => simp [bipVWCGraph, bipVWCAdj, bipMate] at hmw
      | yB _   => simp [bipVWCGraph, bipVWCAdj, bipMate] at hmw
    | yA t r =>
      cases u with
      | xA t' r' =>
        simp only [bipVWCGraph, bipVWCAdj] at hvu
        cases w with
        | yA t'' r'' =>
          simp only [bipVWCGraph, bipVWCAdj, bipMate] at hmw ⊢
          exact hvu.symm.trans hmw
        | xB j => trivial
        | xA _ _ => simp [bipVWCGraph, bipVWCAdj, bipMate] at hmw
        | yB _   => simp [bipVWCGraph, bipVWCAdj, bipMate] at hmw
      | yA _ _ => simp [bipVWCGraph, bipVWCAdj] at hvu
      | xB _   => simp [bipVWCGraph, bipVWCAdj] at hvu
      | yB _   => simp [bipVWCGraph, bipVWCAdj] at hvu
    | xB j =>
      cases w with
      | xB j' =>
        simp only [bipVWCGraph, bipVWCAdj, bipMate] at hmw
        subst hmw
        exact False.elim (hw_ne rfl)
      | xA _ _ => simp [bipVWCGraph, bipVWCAdj, bipMate] at hmw
      | yA _ _ => simp [bipVWCGraph, bipVWCAdj, bipMate] at hmw
      | yB _   => simp [bipVWCGraph, bipVWCAdj, bipMate] at hmw
    | yB j =>
      cases u with
      | xB j' =>
        simp only [bipVWCGraph, bipVWCAdj] at hvu
        subst hvu
        exact False.elim (hu_ne rfl)
      | xA _ _ => simp [bipVWCGraph, bipVWCAdj] at hvu
      | yA _ _ => simp [bipVWCGraph, bipVWCAdj] at hvu
      | yB _   => simp [bipVWCGraph, bipVWCAdj] at hvu

/-- Very well-coveredness predicate for graphs on `BVertex a c b` (`|V| = 2*(a*c + b)`). -/
def IsVeryWellCoveredB {a c b : Nat} (G : SimpleGraph (BVertex a c b)) : Prop :=
  HasNoIsolated G ∧ ∀ S, IsMaximalIndepSet G S → cardBVertex S = a * c + b

/-- Theorem: `bipVWCGraph a c b` is Very Well-Covered with `alpha = a * c + b` for ALL `a, c, b`. -/
theorem bipVWCGraph_vwc (a c b : Nat) : IsVeryWellCoveredB (bipVWCGraph a c b) := by
  let M := bipVWCGraph_favaron a c b
  refine ⟨favaron_no_isolated M, ?_⟩
  intro S hMax
  unfold cardBVertex
  have hA : ∀ t : Fin a,
      sumFin c (fun r => (if S (.xA t r) then 1 else 0) + (if S (.yA t r) then 1 else 0)) = c := by
    intro t
    have hr : ∀ r : Fin c,
        (if S (.xA t r) then 1 else 0) + (if S (.yA t r) then 1 else 0) = 1 :=
      fun r => favaron_maximal_hits_pair M hMax (.xA t r)
    rw [sumFin_congr hr, sumFin_const c 1, Nat.mul_one]
  have hB : ∀ j : Fin b,
      (if S (.xB j) then 1 else 0) + (if S (.yB j) then 1 else 0) = 1 :=
    fun j => favaron_maximal_hits_pair M hMax (.xB j)
  rw [sumFin_congr hA, sumFin_const a c, sumFin_congr hB, sumFin_const b 1, Nat.mul_one]

theorem reachable_to_x0 {a c b : Nat} (ha : 0 < a) (hc : 0 < c) (hb : 0 < b)
    (u : BVertex a c b) :
    ReachableLe (bipVWCGraph a c b) 3 u (.xA ⟨0, ha⟩ ⟨0, hc⟩) := by
  let x0 : BVertex a c b := .xA ⟨0, ha⟩ ⟨0, hc⟩
  let xb0 : BVertex a c b := .xB ⟨0, hb⟩
  have hxb0_x0 : (bipVWCGraph a c b).adj xb0 x0 := trivial
  cases u with
  | xA t r =>
    left; right
    refine ⟨xb0, trivial, ?_⟩
    right
    exact ⟨x0, hxb0_x0, rfl⟩
  | yA t r =>
    right
    refine ⟨.xA t r, rfl, ?_⟩
    right
    refine ⟨xb0, trivial, ?_⟩
    right
    exact ⟨x0, hxb0_x0, rfl⟩
  | xB j =>
    left; left; right
    exact ⟨x0, trivial, rfl⟩
  | yB j =>
    left; right
    refine ⟨.xB j, rfl, ?_⟩
    right
    exact ⟨x0, trivial, rfl⟩

theorem reachable_symm {V : Type} {G : SimpleGraph V} {k : Nat} {u v : V}
    (h : ReachableLe G k u v) : ReachableLe G k v u := by
  induction k generalizing u v with
  | zero => exact h.symm
  | succ k ih =>
    cases h with
    | inl h0 => exact Or.inl (ih h0)
    | inr h1 =>
      let ⟨w, huw, hwv⟩ := h1
      have hvw : ReachableLe G k v w := ih hwv
      have hwu : G.adj w u := G.symm u w huw
      have append_edge : ∀ {m : Nat} {x y z : V},
          ReachableLe G m x y → G.adj y z → ReachableLe G (m + 1) x z := by
        intro m
        induction m with
        | zero =>
          intro x y z hxy hyz
          subst hxy
          exact Or.inr ⟨z, hyz, rfl⟩
        | succ m ihm =>
          intro x y z hxy hyz
          cases hxy with
          | inl h0 => exact Or.inl (ihm h0 hyz)
          | inr h1 =>
            let ⟨t, hxt, hty⟩ := h1
            exact Or.inr ⟨t, hxt, ihm hty hyz⟩
      exact append_edge hvw hwu

theorem reachable_trans {V : Type} {G : SimpleGraph V} {k1 k2 : Nat} {u v w : V}
    (h1 : ReachableLe G k1 u v) (h2 : ReachableLe G k2 v w) :
    ReachableLe G (k1 + k2) u w := by
  induction k1 generalizing u with
  | zero =>
    subst h1
    simpa [Nat.zero_add] using h2
  | succ k1 ih =>
    rw [Nat.succ_add]
    cases h1 with
    | inl h0 => exact Or.inl (ih h0)
    | inr hstep =>
      let ⟨t, hut, htv⟩ := hstep
      exact Or.inr ⟨t, hut, ih htv⟩

theorem bipVWCGraph_connected {a c b : Nat} (ha : 0 < a) (hc : 0 < c) (hb : 0 < b) :
    IsConnected (bipVWCGraph a c b) := by
  intro u v
  exact ⟨6, reachable_trans (reachable_to_x0 ha hc hb u)
                            (reachable_symm (reachable_to_x0 ha hc hb v))⟩


-- ============================================================================
-- Section 3: Formal Polynomials, Binomial Coefficients, and Fast Evaluation
-- ============================================================================

abbrev Poly := Nat → Int

def polyZero : Poly := fun _ => 0
def polyOne : Poly := fun k => if k = 0 then 1 else 0
def polyAdd (p q : Poly) : Poly := fun k => p k + q k
def polySub (p q : Poly) : Poly := fun k => p k - q k
def polyScale (s : Int) (p : Poly) : Poly := fun k => s * p k
def polyShift (p : Poly) : Poly
  | 0 => 0
  | k + 1 => p k

def sumNat : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

theorem sumNat_succ (n : Nat) (f : Nat → Int) : sumNat (n + 1) f = sumNat n f + f n := rfl

theorem sumNat_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumNat_succ, sumNat_succ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumNat_zero (n : Nat) : sumNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumNat, ih]

theorem sumNat_add (n : Nat) (f g : Nat → Int) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumNat_succ, sumNat_succ, sumNat_succ, ih]; omega

theorem sumNat_sub (n : Nat) (f g : Nat → Int) :
    sumNat n (fun i => f i - g i) = sumNat n f - sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumNat_succ, sumNat_succ, sumNat_succ, ih]; omega

theorem sumNat_mul_left (n : Nat) (s : Int) (f : Nat → Int) :
    sumNat n (fun i => s * f i) = s * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat_succ, sumNat_succ, ih, Int.mul_add]

theorem sumNat_mul_right (n : Nat) (f : Nat → Int) (s : Int) :
    sumNat n (fun i => f i * s) = sumNat n f * s := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat_succ, sumNat_succ, ih, Int.add_mul]

theorem sumNat_succ_shift (n : Nat) (f : Nat → Int) :
    sumNat (n + 1) f = f 0 + sumNat n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    calc sumNat (n + 2) f
        = sumNat (n + 1) f + f (n + 1) := rfl
      _ = (f 0 + sumNat n (fun i => f (i + 1))) + f (n + 1) := by rw [ih]
      _ = f 0 + (sumNat n (fun i => f (i + 1)) + f (n + 1)) := Int.add_assoc _ _ _
      _ = f 0 + sumNat (n + 1) (fun i => f (i + 1)) := rfl

theorem sumNat_rev (n : Nat) (f : Nat → Int) :
    sumNat (n + 1) (fun i => f (n - i)) = sumNat (n + 1) f := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    rw [sumNat_succ_shift (n + 1) (fun i => f (n + 1 - i))]
    have hcongr : sumNat (n + 1) (fun i => f (n + 1 - (i + 1))) = sumNat (n + 1) (fun i => f (n - i)) := by
      apply sumNat_congr
      intro i _
      have : n + 1 - (i + 1) = n - i := by omega
      rw [this]
    rw [hcongr, ih, Nat.sub_zero, sumNat_succ (n + 1) f, Int.add_comm]

def polyMul (p q : Poly) : Poly :=
  fun k => sumNat (k + 1) (fun i => p i * q (k - i))

def polyPow (p : Poly) : Nat → Poly
  | 0 => polyOne
  | n + 1 => polyMul (polyPow p n) p

theorem polyAdd_comm (p q : Poly) : polyAdd p q = polyAdd q p := by
  funext k; simp only [polyAdd]; omega

theorem polyAdd_assoc (p q r : Poly) : polyAdd (polyAdd p q) r = polyAdd p (polyAdd q r) := by
  funext k; simp only [polyAdd]; omega

theorem polyAdd_zero (p : Poly) : polyAdd p polyZero = p := by
  funext k; simp [polyAdd, polyZero]

theorem polyZero_add (p : Poly) : polyAdd polyZero p = p := by
  funext k; simp [polyAdd, polyZero]

theorem polyShift_zero : polyShift polyZero = polyZero := by
  funext k; cases k <;> rfl

theorem polyShift_add (p q : Poly) :
    polyShift (polyAdd p q) = polyAdd (polyShift p) (polyShift q) := by
  funext k; cases k <;> simp [polyShift, polyAdd]

theorem polyShift_sub (p q : Poly) :
    polyShift (polySub p q) = polySub (polyShift p) (polyShift q) := by
  funext k; cases k <;> simp [polyShift, polySub]

theorem polyMul_zero (p : Poly) : polyMul p polyZero = polyZero := by
  funext k
  simp only [polyMul, polyZero, Int.mul_zero]
  exact sumNat_zero (k + 1)

theorem polyZero_mul (p : Poly) : polyMul polyZero p = polyZero := by
  funext k
  simp only [polyMul, polyZero, Int.zero_mul]
  exact sumNat_zero (k + 1)

theorem polyMul_one (p : Poly) : polyMul p polyOne = p := by
  funext k
  simp only [polyMul, sumNat_succ]
  have hprev : sumNat k (fun i => p i * polyOne (k - i)) = 0 := by
    have : sumNat k (fun i => p i * polyOne (k - i)) = sumNat k (fun _ => 0) := by
      apply sumNat_congr
      intro i hi
      have hne : k - i ≠ 0 := by omega
      simp [polyOne, hne]
    rw [this, sumNat_zero]
  rw [hprev]
  simp [polyOne]

theorem polyOne_mul (p : Poly) : polyMul polyOne p = p := by
  funext k
  simp only [polyMul]
  rw [sumNat_succ_shift]
  have hrest : sumNat k (fun i => polyOne (i + 1) * p (k - (i + 1))) = 0 := by
    have : sumNat k (fun i => polyOne (i + 1) * p (k - (i + 1))) = sumNat k (fun _ => 0) := by
      apply sumNat_congr
      intro i _
      simp [polyOne]
    rw [this, sumNat_zero]
  rw [hrest]
  simp [polyOne]

theorem polyMul_comm (p q : Poly) : polyMul p q = polyMul q p := by
  funext k
  simp only [polyMul]
  rw [← sumNat_rev k (fun i => q i * p (k - i))]
  apply sumNat_congr
  intro i hi
  have hsub : k - (k - i) = i := by omega
  rw [hsub, Int.mul_comm]

theorem polyMul_add (p q r : Poly) :
    polyMul p (polyAdd q r) = polyAdd (polyMul p q) (polyMul p r) := by
  funext k
  simp only [polyMul, polyAdd, Int.mul_add]
  exact sumNat_add (k + 1) _ _

theorem polyAdd_mul (p q r : Poly) :
    polyMul (polyAdd p q) r = polyAdd (polyMul p r) (polyMul q r) := by
  rw [polyMul_comm, polyMul_add, polyMul_comm r p, polyMul_comm r q]

theorem polyMul_sub (p q r : Poly) :
    polyMul p (polySub q r) = polySub (polyMul p q) (polyMul p r) := by
  funext k
  simp only [polyMul, polySub]
  have h : sumNat (k + 1) (fun i => p i * (q (k - i) - r (k - i)))
      = sumNat (k + 1) (fun i => p i * q (k - i) - p i * r (k - i)) := by
    apply sumNat_congr
    intro i _
    rw [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, ← Int.sub_eq_add_neg]
  rw [h]
  exact sumNat_sub (k + 1) _ _

theorem polyMul_scale_right (p q : Poly) (s : Int) :
    polyMul p (polyScale s q) = polyScale s (polyMul p q) := by
  funext k
  simp only [polyMul, polyScale]
  rw [← sumNat_mul_left]
  apply sumNat_congr
  intro i _
  rw [Int.mul_comm s (p i * q (k - i)), Int.mul_assoc (p i), Int.mul_comm (q (k - i)) s]

theorem polyMul_shift_right (p q : Poly) :
    polyMul p (polyShift q) = polyShift (polyMul p q) := by
  funext k
  cases k with
  | zero => simp [polyMul, sumNat, polyShift]
  | succ k =>
    change sumNat (k + 2) (fun i => p i * polyShift q (k + 1 - i)) =
           sumNat (k + 1) (fun i => p i * q (k - i))
    rw [sumNat_succ]
    have h0 : p (k + 1) * polyShift q (k + 1 - (k + 1)) = 0 := by
      rw [Nat.sub_self]; simp [polyShift]
    rw [h0, Int.add_zero]
    apply sumNat_congr
    intro i hi
    have hsub : k + 1 - i = (k - i) + 1 := by omega
    rw [hsub]
    rfl

theorem polyMul_shift_left (p q : Poly) :
    polyMul (polyShift p) q = polyShift (polyMul p q) := by
  rw [polyMul_comm, polyMul_shift_right, polyMul_comm]

theorem sumNat_swap (k : Nat) (f : Nat → Nat → Int) :
    sumNat (k + 1) (fun i => sumNat (k - i + 1) (fun j => f i j))
    = sumNat (k + 1) (fun s => sumNat (s + 1) (fun i => f i (s - i))) := by
  induction k with
  | zero => simp [sumNat]
  | succ k ih =>
    rw [sumNat_succ (k + 1) (fun i => sumNat (k + 1 - i + 1) (fun j => f i j))]
    rw [sumNat_succ (k + 1) (fun s => sumNat (s + 1) (fun i => f i (s - i)))]
    have hL : sumNat (k + 1) (fun i => sumNat (k + 1 - i + 1) (fun j => f i j))
        = sumNat (k + 1) (fun i => sumNat (k - i + 1) (fun j => f i j))
          + sumNat (k + 1) (fun i => f i (k + 1 - i)) := by
      rw [← sumNat_add]
      apply sumNat_congr
      intro i hi
      have h1 : k + 1 - i + 1 = (k - i + 1) + 1 := by omega
      have h2 : k - i + 1 = k + 1 - i := by omega
      rw [h1, sumNat_succ, h2]
    have htopL : sumNat (k + 1 - (k + 1) + 1) (fun j => f (k + 1) j) = f (k + 1) 0 := by
      rw [Nat.sub_self]; simp [sumNat]
    have htopR : sumNat (k + 1 + 1) (fun i => f i (k + 1 - i))
        = sumNat (k + 1) (fun i => f i (k + 1 - i)) + f (k + 1) 0 := by
      rw [sumNat_succ, Nat.sub_self]
    rw [hL, ih, htopL, htopR]
    omega

theorem polyMul_assoc (p q r : Poly) :
    polyMul (polyMul p q) r = polyMul p (polyMul q r) := by
  funext k
  simp only [polyMul]
  have hR : sumNat (k + 1) (fun i => p i * sumNat (k - i + 1) (fun j => q j * r (k - i - j)))
      = sumNat (k + 1) (fun i => sumNat (k - i + 1) (fun j => p i * (q j * r (k - i - j)))) := by
    apply sumNat_congr; intro i _; rw [← sumNat_mul_left]
  rw [hR, sumNat_swap]
  have hL : sumNat (k + 1) (fun s => sumNat (s + 1) (fun i => p i * q (s - i)) * r (k - s))
      = sumNat (k + 1) (fun s => sumNat (s + 1) (fun i => (p i * q (s - i)) * r (k - s))) := by
    apply sumNat_congr; intro s _; rw [← sumNat_mul_right]
  rw [hL]
  apply sumNat_congr
  intro s hs
  apply sumNat_congr
  intro i hi
  have hsub : k - i - (s - i) = k - s := by omega
  rw [hsub, Int.mul_assoc]

-- Binomial coefficients (Pascal definition + fast GMP-friendly formula)
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [choose]
      rw [ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [choose, ih, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

def fallFact : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => fallFact n k * (n - k)

def fact : Nat → Nat
  | 0 => 1
  | k + 1 => fact k * (k + 1)

theorem fact_pos (k : Nat) : 0 < fact k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos ih (Nat.succ_pos k)

theorem fallFact_succ_succ (n k : Nat) :
    fallFact (n + 1) (k + 1) = (n + 1) * fallFact n k := by
  induction k with
  | zero => simp [fallFact]
  | succ k ih =>
    have hsub : n + 1 - (k + 1) = n - k := by omega
    calc fallFact (n + 1) (k + 1 + 1)
        = fallFact (n + 1) (k + 1) * (n + 1 - (k + 1)) := rfl
      _ = ((n + 1) * fallFact n k) * (n - k) := by rw [ih, hsub]
      _ = (n + 1) * (fallFact n k * (n - k)) := Nat.mul_assoc _ _ _
      _ = (n + 1) * fallFact n (k + 1) := rfl

theorem choose_mul_fact (n k : Nat) : choose n k * fact k = fallFact n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [choose, fallFact]
  | succ n ih =>
    cases k with
    | zero => simp [choose, fact, fallFact]
    | succ k =>
      by_cases hk : k ≤ n
      · simp only [choose, Nat.right_distrib]
        have h1 : choose n k * fact (k + 1) = fallFact n k * (k + 1) := by
          simp only [fact]
          rw [← Nat.mul_assoc, ih k]
        have hsum : k + 1 + (n - k) = n + 1 := by omega
        calc choose n k * fact (k + 1) + choose n (k + 1) * fact (k + 1)
            = fallFact n k * (k + 1) + fallFact n (k + 1) := by rw [h1, ih (k + 1)]
          _ = fallFact n k * (k + 1) + fallFact n k * (n - k) := rfl
          _ = fallFact n k * (k + 1 + (n - k)) := (Nat.left_distrib _ _ _).symm
          _ = fallFact n k * (n + 1) := by rw [hsum]
          _ = (n + 1) * fallFact n k := Nat.mul_comm _ _
          _ = fallFact (n + 1) (k + 1) := (fallFact_succ_succ n k).symm
      · have hgt : n + 1 < k + 1 := by omega
        rw [choose_eq_zero_of_lt hgt, Nat.zero_mul]
        have hff : fallFact (n + 1) (k + 1) = 0 := by
          rw [fallFact_succ_succ]
          have : fallFact n k = 0 := by
            rw [← ih k, choose_eq_zero_of_lt (by omega), Nat.zero_mul]
          rw [this, Nat.mul_zero]
        exact hff.symm

def chooseFast (n k : Nat) : Nat :=
  if k ≤ n then fallFact n k / fact k else 0

theorem chooseFast_eq_choose (n k : Nat) : chooseFast n k = choose n k := by
  unfold chooseFast
  split
  · rw [← choose_mul_fact n k, Nat.mul_div_cancel (choose n k) (fact_pos k)]
  · rename_i h
    exact (choose_eq_zero_of_lt (by omega)).symm

-- Binary-splitting range product and symmetric fast binomial coefficients (depth <= 10)
def prodRangeSpec (lo : Nat) : Nat → Nat
  | 0 => 1
  | len + 1 => prodRangeSpec lo len * (lo + len)

theorem prodRangeSpec_add (lo m n : Nat) :
    prodRangeSpec lo (m + n) = prodRangeSpec lo m * prodRangeSpec (lo + m) n := by
  induction n with
  | zero => simp [prodRangeSpec]
  | succ n ih =>
    have h1 : m + (n + 1) = (m + n) + 1 := by omega
    have h2 : lo + (m + n) = lo + m + n := by omega
    rw [h1]
    simp only [prodRangeSpec]
    rw [ih, Nat.mul_assoc, h2]

theorem fact_eq_prodRangeSpec (k : Nat) : fact k = prodRangeSpec 1 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [fact, prodRangeSpec]
    rw [ih, Nat.add_comm 1 k]

theorem fallFact_eq_prodRangeSpec (n k : Nat) (hk : k ≤ n) :
    fallFact n k = prodRangeSpec (n + 1 - k) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k ≤ n := by omega
    have h1 : n + 1 - (k + 1) + 1 = n + 1 - k := by omega
    have hbase : prodRangeSpec (n + 1 - (k + 1)) 1 = n - k := by
      change 1 * (n + 1 - (k + 1) + 0) = n - k
      omega
    calc fallFact n (k + 1)
        = fallFact n k * (n - k) := rfl
      _ = prodRangeSpec (n + 1 - k) k * (n - k) := by rw [ih hk']
      _ = (n - k) * prodRangeSpec (n + 1 - k) k := Nat.mul_comm _ _
      _ = prodRangeSpec (n + 1 - (k + 1)) 1 * prodRangeSpec (n + 1 - (k + 1) + 1) k := by
          rw [h1, hbase]
      _ = prodRangeSpec (n + 1 - (k + 1)) (1 + k) := (prodRangeSpec_add _ 1 k).symm
      _ = prodRangeSpec (n + 1 - (k + 1)) (k + 1) := by rw [Nat.add_comm 1 k]

def prodRangeFast : Nat → Nat → Nat → Nat
  | 0, lo, len => prodRangeSpec lo len
  | fuel + 1, lo, len =>
    if len ≤ 4 then prodRangeSpec lo len
    else
      let half := len / 2
      prodRangeFast fuel lo half * prodRangeFast fuel (lo + half) (len - half)

theorem prodRangeFast_eq_spec (fuel lo len : Nat) :
    prodRangeFast fuel lo len = prodRangeSpec lo len := by
  induction fuel generalizing lo len with
  | zero => rfl
  | succ fuel ih =>
    simp only [prodRangeFast]
    split
    · rfl
    · rw [ih, ih, ← prodRangeSpec_add]
      have h : len / 2 + (len - len / 2) = len := by omega
      rw [h]

theorem choose_mul_fact_mul_fact (n k : Nat) (hk : k ≤ n) :
    choose n k * (fact k * fact (n - k)) = fact n := by
  have h1 : 1 + (n - k) = n + 1 - k := by omega
  have h2 : n - k + k = n := by omega
  calc choose n k * (fact k * fact (n - k))
      = (choose n k * fact k) * fact (n - k) := (Nat.mul_assoc _ _ _).symm
    _ = fallFact n k * fact (n - k) := by rw [choose_mul_fact]
    _ = prodRangeSpec (n + 1 - k) k * prodRangeSpec 1 (n - k) := by
        rw [fallFact_eq_prodRangeSpec n k hk, fact_eq_prodRangeSpec]
    _ = prodRangeSpec 1 (n - k) * prodRangeSpec (1 + (n - k)) k := by
        rw [Nat.mul_comm, h1]
    _ = prodRangeSpec 1 (n - k + k) := (prodRangeSpec_add 1 (n - k) k).symm
    _ = prodRangeSpec 1 n := by rw [h2]
    _ = fact n := (fact_eq_prodRangeSpec n).symm

theorem choose_symm (n k : Nat) (hk : k ≤ n) : choose n (n - k) = choose n k := by
  have hL := choose_mul_fact_mul_fact n (n - k) (by omega)
  have hR := choose_mul_fact_mul_fact n k hk
  have hsub : n - (n - k) = k := by omega
  rw [hsub, Nat.mul_comm (fact (n - k)) (fact k)] at hL
  have hpos : 0 < fact k * fact (n - k) := Nat.mul_pos (fact_pos k) (fact_pos (n - k))
  calc choose n (n - k)
      = (choose n (n - k) * (fact k * fact (n - k))) / (fact k * fact (n - k)) :=
        (Nat.mul_div_cancel _ hpos).symm
    _ = (choose n k * (fact k * fact (n - k))) / (fact k * fact (n - k)) := by
        rw [hL, hR]
    _ = choose n k := Nat.mul_div_cancel _ hpos

def chooseSym (n k : Nat) : Nat :=
  if k ≤ n then
    let r := if k ≤ n - k then k else n - k
    prodRangeFast 10 (n + 1 - r) r / prodRangeFast 10 1 r
  else 0

theorem chooseSym_eq_choose (n k : Nat) : chooseSym n k = choose n k := by
  unfold chooseSym
  split
  · rename_i hkn
    dsimp only
    by_cases hle : k ≤ n - k
    · simp only [hle, ite_true]
      rw [prodRangeFast_eq_spec, prodRangeFast_eq_spec,
          ← fallFact_eq_prodRangeSpec n k hkn, ← fact_eq_prodRangeSpec k,
          ← choose_mul_fact n k, Nat.mul_div_cancel (choose n k) (fact_pos k)]
    · simp only [hle, ite_false]
      have hr : n - k ≤ n := by omega
      rw [prodRangeFast_eq_spec, prodRangeFast_eq_spec,
          ← fallFact_eq_prodRangeSpec n (n - k) hr, ← fact_eq_prodRangeSpec (n - k),
          ← choose_mul_fact n (n - k), Nat.mul_div_cancel (choose n (n - k)) (fact_pos (n - k)),
          choose_symm n k hkn]
  · rename_i h
    exact (choose_eq_zero_of_lt (by omega)).symm

theorem choose_mul_step_k (n k : Nat) :
    choose n k * (n - k) = choose n (k + 1) * (k + 1) := by
  have hpos := fact_pos k
  have h : choose n k * (n - k) * fact k = choose n (k + 1) * (k + 1) * fact k := by
    calc choose n k * (n - k) * fact k
        = (choose n k * fact k) * (n - k) := by
            rw [Nat.mul_assoc, Nat.mul_comm (n - k), ← Nat.mul_assoc]
      _ = fallFact n k * (n - k) := by rw [choose_mul_fact]
      _ = fallFact n (k + 1) := rfl
      _ = choose n (k + 1) * fact (k + 1) := (choose_mul_fact n (k + 1)).symm
      _ = choose n (k + 1) * (fact k * (k + 1)) := rfl
      _ = choose n (k + 1) * (k + 1) * fact k := by
            rw [Nat.mul_comm (fact k), ← Nat.mul_assoc]
  calc choose n k * (n - k)
      = (choose n k * (n - k) * fact k) / fact k := (Nat.mul_div_cancel _ hpos).symm
    _ = (choose n (k + 1) * (k + 1) * fact k) / fact k := by rw [h]
    _ = choose n (k + 1) * (k + 1) := Nat.mul_div_cancel _ hpos

theorem choose_step_k (n k : Nat) :
    (choose n k * (n - k)) / (k + 1) = choose n (k + 1) := by
  rw [choose_mul_step_k, Nat.mul_div_cancel _ (Nat.succ_pos k)]

theorem choose_step_k_down (n k : Nat) (h : k < n) :
    (choose n (k + 1) * (k + 1)) / (n - k) = choose n k := by
  rw [← choose_mul_step_k, Nat.mul_div_cancel _ (by omega)]

theorem choose_step_n (n k : Nat) (h : k ≤ n) :
    (choose n k * (n + 1)) / (n + 1 - k) = choose (n + 1) k := by
  have hpos := fact_pos k
  have hmul : choose n k * (n + 1) * fact k = choose (n + 1) k * (n + 1 - k) * fact k := by
    calc choose n k * (n + 1) * fact k
        = (n + 1) * (choose n k * fact k) := by
            rw [Nat.mul_assoc, Nat.mul_comm (n + 1), ← Nat.mul_assoc, Nat.mul_comm _ (n + 1)]
      _ = (n + 1) * fallFact n k := by rw [choose_mul_fact]
      _ = fallFact (n + 1) (k + 1) := (fallFact_succ_succ n k).symm
      _ = fallFact (n + 1) k * (n + 1 - k) := rfl
      _ = (choose (n + 1) k * fact k) * (n + 1 - k) := by rw [choose_mul_fact]
      _ = choose (n + 1) k * (n + 1 - k) * fact k := by
            rw [Nat.mul_assoc, Nat.mul_comm (fact k), ← Nat.mul_assoc]
  have heq : choose n k * (n + 1) = choose (n + 1) k * (n + 1 - k) := by
    calc choose n k * (n + 1)
        = (choose n k * (n + 1) * fact k) / fact k := (Nat.mul_div_cancel _ hpos).symm
      _ = (choose (n + 1) k * (n + 1 - k) * fact k) / fact k := by rw [hmul]
      _ = choose (n + 1) k * (n + 1 - k) := Nat.mul_div_cancel _ hpos
  rw [heq, Nat.mul_div_cancel _ (by omega)]

def stepChooseN (k : Nat) : Nat → Nat → Nat → Nat
  | 0, _, v => v
  | s + 1, n, v => stepChooseN k s (n + 1) ((v * (n + 1)) / (n + 1 - k))

theorem stepChooseN_eq (k s n : Nat) (h : k ≤ n) :
    stepChooseN k s n (choose n k) = choose (n + s) k := by
  induction s generalizing n with
  | zero => rfl
  | succ s ih =>
    simp only [stepChooseN]
    rw [choose_step_n n k h, ih (n + 1) (by omega)]
    have hadd : n + 1 + s = n + (s + 1) := by omega
    rw [hadd]

theorem natCast_add_int (a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := by
  omega

theorem natCast_mul_int (a b : Nat) : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, natCast_add_int, ih, natCast_add_int, Int.add_mul]
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [h1, Int.one_mul]

-- Standard binomial / block polynomials
def pBinom (n : Nat) : Poly := fun k => (choose n k : Int)

theorem pBinom_zero : pBinom 0 = polyOne := by
  funext k; cases k <;> rfl

theorem pBinom_succ (n : Nat) : pBinom (n + 1) = polyAdd (pBinom n) (polyShift (pBinom n)) := by
  funext k
  cases k with
  | zero => simp [pBinom, polyAdd, polyShift, choose]
  | succ k =>
    simp only [pBinom, polyAdd, polyShift, choose]
    rw [natCast_add_int, Int.add_comm]

theorem polyMul_pBinom (m n : Nat) : polyMul (pBinom m) (pBinom n) = pBinom (m + n) := by
  induction n with
  | zero => rw [pBinom_zero, polyMul_one, Nat.add_zero]
  | succ n ih =>
    rw [pBinom_succ n, polyMul_add, polyMul_shift_right, ih, ← pBinom_succ (m + n)]
    rfl

def pK2 : Poly := fun k => if k = 0 then 1 else if k = 1 then 2 else 0

def pKcc (c : Nat) : Poly := polySub (polyScale 2 (pBinom c)) polyOne

theorem polyMul_pKcc_right (p : Poly) (c : Nat) :
    polyMul p (pKcc c) = polySub (polyScale 2 (polyMul p (pBinom c))) p := by
  unfold pKcc
  rw [polyMul_sub, polyMul_scale_right, polyMul_one]

theorem polyPow_pK2 (b : Nat) : polyPow pK2 b = fun k => ((choose b k * 2 ^ k : Nat) : Int) := by
  induction b with
  | zero =>
    funext k
    cases k <;> simp [polyPow, polyOne, choose]
  | succ b ih =>
    have hK2 : pK2 = polyAdd polyOne (polyShift (polyScale 2 polyOne)) := by
      funext j
      cases j with
      | zero => rfl
      | succ j => cases j <;> rfl
    simp only [polyPow, ih]
    rw [hK2, polyMul_add, polyMul_one, polyMul_shift_right, polyMul_scale_right, polyMul_one]
    funext k
    cases k with
    | zero => simp [polyAdd, polyShift, choose]
    | succ k =>
      simp only [polyAdd, polyShift, polyScale]
      have hnat : choose b (k + 1) * 2 ^ (k + 1) + 2 * (choose b k * 2 ^ k)
          = choose (b + 1) (k + 1) * 2 ^ (k + 1) := by
        simp only [choose, Nat.pow_succ, Nat.right_distrib]
        rw [Nat.mul_comm 2 (choose b k * 2 ^ k), Nat.mul_assoc (choose b k) (2 ^ k) 2, Nat.add_comm]
      exact congrArg Int.ofNat hnat

-- ============================================================================
-- Section 4: Exact Independence Polynomial of `bipVWCGraph a c b`
-- ============================================================================

def allFalseVec : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, s => allFalseVec n (fun i => s ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) && !s ⟨n, Nat.lt_succ_self n⟩

theorem allFalseVec_iff (n : Nat) (s : Fin n → Bool) :
    allFalseVec n s = true ↔ ∀ i : Fin n, s i = false := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ n ih =>
    simp only [allFalseVec, Bool.and_eq_true, Bool.not_eq_true']
    rw [ih]
    constructor
    · intro ⟨h1, h2⟩ i
      by_cases hi : i.val < n
      · exact h1 ⟨i.val, hi⟩
      · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show i.val = n by have := i.isLt; omega)
        rw [heq]; exact h2
    · intro h
      exact ⟨fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, h ⟨n, Nat.lt_succ_self n⟩⟩

theorem allFalseVec_snoc (n : Nat) (s : Fin n → Bool) (x : Bool) :
    allFalseVec (n + 1) (snoc s x) = (allFalseVec n s && !x) := by
  simp only [allFalseVec, snoc_last]
  have h : (fun i : Fin n => snoc s x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = s := by
    funext i; exact snoc_lt s x i
  rw [h]

theorem allFalseVec_false_exists (m : Nat) (v : Fin m → Bool) (hv : allFalseVec m v = false) :
    ∃ i : Fin m, v i = true := by
  induction m with
  | zero => simp [allFalseVec] at hv
  | succ m ihm =>
    simp only [allFalseVec, Bool.and_eq_false_iff, Bool.not_eq_false'] at hv
    cases hv with
    | inl h0 =>
      let ⟨i, hi⟩ := ihm _ h0
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
    | inr h1 => exact ⟨⟨m, Nat.lt_succ_self m⟩, h1⟩

def allFalseMat : (a c : Nat) → (Fin a → Fin c → Bool) → Bool
  | 0, _, _ => true
  | a + 1, c, s => allFalseMat a c (fun t => s ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) && allFalseVec c (s ⟨a, Nat.lt_succ_self a⟩)

theorem allFalseMat_iff (a c : Nat) (s : Fin a → Fin c → Bool) :
    allFalseMat a c s = true ↔ ∀ t r, s t r = false := by
  induction a with
  | zero =>
    constructor
    · intro _ t; exact Fin.elim0 t
    · intro _; rfl
  | succ a ih =>
    simp only [allFalseMat, Bool.and_eq_true]
    rw [ih, allFalseVec_iff]
    constructor
    · intro ⟨h1, h2⟩ t r
      by_cases ht : t.val < a
      · exact h1 ⟨t.val, ht⟩ r
      · have heq : t = ⟨a, Nat.lt_succ_self a⟩ := Fin.ext (show t.val = a by have := t.isLt; omega)
        rw [heq]; exact h2 r
    · intro h
      exact ⟨fun t r => h ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ r, fun r => h ⟨a, Nat.lt_succ_self a⟩ r⟩

def indepABool : (a c : Nat) → (Fin a → Fin c → Bool) → (Fin a → Fin c → Bool) → Bool
  | 0, _, _, _ => true
  | a + 1, c, sx, sy =>
      indepABool a c (fun t => sx ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)
                     (fun t => sy ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)
      && (allFalseVec c (sx ⟨a, Nat.lt_succ_self a⟩) || allFalseVec c (sy ⟨a, Nat.lt_succ_self a⟩))

theorem indepABool_iff (a c : Nat) (sx sy : Fin a → Fin c → Bool) :
    indepABool a c sx sy = true ↔ ∀ t r r', ¬ (sx t r = true ∧ sy t r' = true) := by
  induction a with
  | zero =>
    constructor
    · intro _ t; exact Fin.elim0 t
    · intro _; rfl
  | succ a ih =>
    simp only [indepABool, Bool.and_eq_true, Bool.or_eq_true]
    rw [ih, allFalseVec_iff, allFalseVec_iff]
    constructor
    · intro ⟨h1, h2⟩ t r r' ⟨hx, hy⟩
      by_cases ht : t.val < a
      · exact h1 ⟨t.val, ht⟩ r r' ⟨hx, hy⟩
      · have heq : t = ⟨a, Nat.lt_succ_self a⟩ := Fin.ext (show t.val = a by have := t.isLt; omega)
        rw [heq] at hx hy
        cases h2 with
        | inl hfx => rw [hfx r] at hx; cases hx
        | inr hfy => rw [hfy r'] at hy; cases hy
    · intro h
      refine ⟨fun t r r' => h ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ r r', ?_⟩
      cases hval : allFalseVec c (sx ⟨a, Nat.lt_succ_self a⟩) with
      | true => exact Or.inl ((allFalseVec_iff c _).mp hval)
      | false =>
        right
        intro r'
        cases hy : sy ⟨a, Nat.lt_succ_self a⟩ r' with
        | false => rfl
        | true =>
          exfalso
          let ⟨r, hr⟩ := allFalseVec_false_exists c _ hval
          exact h ⟨a, Nat.lt_succ_self a⟩ r r' ⟨hr, hy⟩

def indepBBool : (b : Nat) → (Fin b → Bool) → (Fin b → Bool) → Bool
  | 0, _, _ => true
  | b + 1, sx, sy =>
      indepBBool b (fun j => sx ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
                   (fun j => sy ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      && !(sx ⟨b, Nat.lt_succ_self b⟩ && sy ⟨b, Nat.lt_succ_self b⟩)

theorem indepBBool_iff (b : Nat) (sx sy : Fin b → Bool) :
    indepBBool b sx sy = true ↔ ∀ j, ¬ (sx j = true ∧ sy j = true) := by
  induction b with
  | zero =>
    constructor
    · intro _ j; exact Fin.elim0 j
    · intro _; rfl
  | succ b ih =>
    simp only [indepBBool, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
    rw [ih]
    constructor
    · intro ⟨h1, h2⟩ j ⟨hx, hy⟩
      by_cases hj : j.val < b
      · exact h1 ⟨j.val, hj⟩ ⟨hx, hy⟩
      · have heq : j = ⟨b, Nat.lt_succ_self b⟩ := Fin.ext (show j.val = b by have := j.isLt; omega)
        rw [heq] at hx hy
        cases h2 with
        | inl hfx => rw [hfx] at hx; cases hx
        | inr hfy => rw [hfy] at hy; cases hy
    · intro h
      refine ⟨fun j => h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_⟩
      cases hx : sx ⟨b, Nat.lt_succ_self b⟩ with
      | false => exact Or.inl rfl
      | true =>
        cases hy : sy ⟨b, Nat.lt_succ_self b⟩ with
        | false => exact Or.inr rfl
        | true => exact False.elim (h ⟨b, Nat.lt_succ_self b⟩ ⟨hx, hy⟩)

def mkSubset {a c b : Nat}
    (sXA sYA : Fin a → Fin c → Bool) (sXB sYB : Fin b → Bool) : BVertex a c b → Bool
  | .xA t r => sXA t r
  | .yA t r => sYA t r
  | .xB j   => sXB j
  | .yB j   => sYB j

/-- Exact decidable independence checker for `bipVWCGraph a c b`, proved equivalent to `IsIndepSet`. -/
def isIndepBVertex (a c b : Nat)
    (sXA sYA : Fin a → Fin c → Bool) (sXB sYB : Fin b → Bool) : Bool :=
  (allFalseVec b sXB && indepABool a c sXA sYA)
  || (allFalseMat a c sXA && indepBBool b sXB sYB)

theorem isIndepBVertex_iff (a c b : Nat)
    (sXA sYA : Fin a → Fin c → Bool) (sXB sYB : Fin b → Bool) :
    isIndepBVertex a c b sXA sYA sXB sYB = true ↔
    IsIndepSet (bipVWCGraph a c b) (mkSubset sXA sYA sXB sYB) := by
  unfold isIndepBVertex IsIndepSet
  simp only [Bool.or_eq_true, Bool.and_eq_true]
  rw [allFalseVec_iff, indepABool_iff, allFalseMat_iff, indepBBool_iff]
  constructor
  · intro h u v hu hv hadj
    cases h with
    | inl hcase1 =>
      let ⟨hNoXB, hIndA⟩ := hcase1
      cases u with
      | xA t r =>
        cases v with
        | xA _ _ => simp [bipVWCGraph, bipVWCAdj] at hadj
        | yA t' r' =>
          simp only [mkSubset, bipVWCGraph, bipVWCAdj] at hu hv hadj
          subst hadj; exact hIndA t r r' ⟨hu, hv⟩
        | xB j =>
          simp only [mkSubset] at hv
          rw [hNoXB j] at hv; cases hv
        | yB _ => simp [bipVWCGraph, bipVWCAdj] at hadj
      | yA t r =>
        cases v with
        | xA t' r' =>
          simp only [mkSubset, bipVWCGraph, bipVWCAdj] at hu hv hadj
          subst hadj; exact hIndA t r' r ⟨hv, hu⟩
        | yA _ _ => simp [bipVWCGraph, bipVWCAdj] at hadj
        | xB _   => simp [bipVWCGraph, bipVWCAdj] at hadj
        | yB _   => simp [bipVWCGraph, bipVWCAdj] at hadj
      | xB j =>
        simp only [mkSubset] at hu
        rw [hNoXB j] at hu; cases hu
      | yB j =>
        cases v with
        | xB j' =>
          simp only [mkSubset] at hv
          rw [hNoXB j'] at hv; cases hv
        | xA _ _ => simp [bipVWCGraph, bipVWCAdj] at hadj
        | yA _ _ => simp [bipVWCGraph, bipVWCAdj] at hadj
        | yB _   => simp [bipVWCGraph, bipVWCAdj] at hadj
    | inr hcase2 =>
      let ⟨hNoXA, hIndB⟩ := hcase2
      cases u with
      | xA t r =>
        simp only [mkSubset] at hu
        rw [hNoXA t r] at hu; cases hu
      | yA t r =>
        cases v with
        | xA t' r' =>
          simp only [mkSubset] at hv
          rw [hNoXA t' r'] at hv; cases hv
        | yA _ _ => simp [bipVWCGraph, bipVWCAdj] at hadj
        | xB _   => simp [bipVWCGraph, bipVWCAdj] at hadj
        | yB _   => simp [bipVWCGraph, bipVWCAdj] at hadj
      | xB j =>
        cases v with
        | xA t' r' =>
          simp only [mkSubset] at hv
          rw [hNoXA t' r'] at hv; cases hv
        | yA _ _ => simp [bipVWCGraph, bipVWCAdj] at hadj
        | xB _   => simp [bipVWCGraph, bipVWCAdj] at hadj
        | yB j' =>
          simp only [mkSubset, bipVWCGraph, bipVWCAdj] at hu hv hadj
          subst hadj; exact hIndB j ⟨hu, hv⟩
      | yB j =>
        cases v with
        | xB j' =>
          simp only [mkSubset, bipVWCGraph, bipVWCAdj] at hu hv hadj
          subst hadj; exact hIndB j ⟨hv, hu⟩
        | xA _ _ => simp [bipVWCGraph, bipVWCAdj] at hadj
        | yA _ _ => simp [bipVWCGraph, bipVWCAdj] at hadj
        | yB _   => simp [bipVWCGraph, bipVWCAdj] at hadj
  · intro hInd
    cases hXB : allFalseVec b sXB with
    | true =>
      left
      refine ⟨(allFalseVec_iff b sXB).mp hXB, ?_⟩
      intro t r r' ⟨hx, hy⟩
      exact hInd (.xA t r) (.yA t r') hx hy rfl
    | false =>
      right
      let ⟨j0, hj0⟩ := allFalseVec_false_exists b sXB hXB
      refine ⟨?_, ?_⟩
      · intro t r
        cases hx : sXA t r with
        | false => rfl
        | true => exact False.elim (hInd (.xA t r) (.xB j0) hx hj0 trivial)
      · intro j ⟨hx, hy⟩
        exact hInd (.xB j) (.yB j) hx hy rfl

-- Compositional generating-polynomial summation operators: sum_{S} x^|S| * F(S)
def sumVecPoly : (n : Nat) → ((Fin n → Bool) → Poly) → Poly
  | 0, F => F (fun i => nomatch i)
  | n + 1, F =>
      polyAdd
        (sumVecPoly n (fun s => F (snoc s false)))
        (polyShift (sumVecPoly n (fun s => F (snoc s true))))

theorem sumVecPoly_congr {n : Nat} {F G : (Fin n → Bool) → Poly} (h : ∀ s, F s = G s) :
    sumVecPoly n F = sumVecPoly n G := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    simp only [sumVecPoly]
    rw [ih (fun s => h (snoc s false)), ih (fun s => h (snoc s true))]

theorem sumVecPoly_zero (n : Nat) : sumVecPoly n (fun _ => polyZero) = polyZero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumVecPoly, ih, polyShift_zero, polyAdd_zero]

theorem sumVecPoly_add (n : Nat) (F G : (Fin n → Bool) → Poly) :
    sumVecPoly n (fun s => polyAdd (F s) (G s)) = polyAdd (sumVecPoly n F) (sumVecPoly n G) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumVecPoly, ih, polyShift_add]
    funext k; simp only [polyAdd]; omega

theorem sumVecPoly_sub (n : Nat) (F G : (Fin n → Bool) → Poly) :
    sumVecPoly n (fun s => polySub (F s) (G s)) = polySub (sumVecPoly n F) (sumVecPoly n G) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumVecPoly, ih, polyShift_sub]
    funext k; simp only [polyAdd, polySub]; omega

theorem sumVecPoly_const (n : Nat) (q : Poly) :
    sumVecPoly n (fun _ => q) = polyMul (pBinom n) q := by
  induction n with
  | zero => simp [sumVecPoly, pBinom_zero, polyOne_mul]
  | succ n ih =>
    simp only [sumVecPoly, ih, pBinom_succ, polyAdd_mul, polyMul_shift_left]

theorem sumVecPoly_allFalse (n : Nat) (q : Poly) :
    sumVecPoly n (fun s => if allFalseVec n s then q else polyZero) = q := by
  induction n with
  | zero => simp [sumVecPoly, allFalseVec]
  | succ n ih =>
    simp only [sumVecPoly]
    have h0 : (fun s => if allFalseVec (n + 1) (snoc s false) then q else polyZero)
        = (fun s => if allFalseVec n s then q else polyZero) := by
      funext s; simp [allFalseVec_snoc]
    have h1 : (fun s => if allFalseVec (n + 1) (snoc s true) then q else polyZero)
        = (fun _ => polyZero) := by
      funext s; simp [allFalseVec_snoc]
    rw [h0, h1, ih, sumVecPoly_zero, polyShift_zero, polyAdd_zero]

def sumBlocksPoly : (a c : Nat) → ((Fin a → Fin c → Bool) → (Fin a → Fin c → Bool) → Poly) → Poly
  | 0, _, F => F (fun i => nomatch i) (fun i => nomatch i)
  | a + 1, c, F =>
      sumBlocksPoly a c (fun sx sy =>
        sumVecPoly c (fun bx =>
          sumVecPoly c (fun by_ => F (snoc sx bx) (snoc sy by_))))

def sumPairsPoly : (b : Nat) → ((Fin b → Bool) → (Fin b → Bool) → Poly) → Poly
  | 0, F => F (fun i => nomatch i) (fun i => nomatch i)
  | b + 1, F =>
      sumPairsPoly b (fun sx sy =>
        polyAdd
          (polyAdd (F (snoc sx false) (snoc sy false))
                   (polyShift (F (snoc sx false) (snoc sy true))))
          (polyShift (polyAdd (F (snoc sx true) (snoc sy false))
                              (polyShift (F (snoc sx true) (snoc sy true))))))

theorem sumPairsPoly_congr {b : Nat} {F G : (Fin b → Bool) → (Fin b → Bool) → Poly}
    (h : ∀ sx sy, F sx sy = G sx sy) : sumPairsPoly b F = sumPairsPoly b G := by
  induction b with
  | zero => exact h _ _
  | succ b ih =>
    simp only [sumPairsPoly]
    apply ih; intro sx sy
    rw [h, h, h, h]

theorem sumPairsPoly_add (b : Nat) (F G : (Fin b → Bool) → (Fin b → Bool) → Poly) :
    sumPairsPoly b (fun sx sy => polyAdd (F sx sy) (G sx sy))
    = polyAdd (sumPairsPoly b F) (sumPairsPoly b G) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [sumPairsPoly]
    rw [← ih]
    apply sumPairsPoly_congr; intro sx sy
    simp only [polyShift_add]
    funext k; simp only [polyAdd]; omega

theorem sumPairsPoly_sub (b : Nat) (F G : (Fin b → Bool) → (Fin b → Bool) → Poly) :
    sumPairsPoly b (fun sx sy => polySub (F sx sy) (G sx sy))
    = polySub (sumPairsPoly b F) (sumPairsPoly b G) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [sumPairsPoly]
    rw [← ih]
    apply sumPairsPoly_congr; intro sx sy
    simp only [polyShift_add, polyShift_sub]
    funext k; simp only [polyAdd, polySub]; omega

theorem sumBlocksPoly_congr {a c : Nat} {F G : (Fin a → Fin c → Bool) → (Fin a → Fin c → Bool) → Poly}
    (h : ∀ sx sy, F sx sy = G sx sy) : sumBlocksPoly a c F = sumBlocksPoly a c G := by
  induction a with
  | zero => exact h _ _
  | succ a ih =>
    simp only [sumBlocksPoly]
    apply ih; intro sx sy
    apply sumVecPoly_congr; intro bx
    apply sumVecPoly_congr; intro by_
    exact h _ _

theorem sumBlocksPoly_add (a c : Nat) (F G : (Fin a → Fin c → Bool) → (Fin a → Fin c → Bool) → Poly) :
    sumBlocksPoly a c (fun sx sy => polyAdd (F sx sy) (G sx sy))
    = polyAdd (sumBlocksPoly a c F) (sumBlocksPoly a c G) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [sumBlocksPoly]
    rw [← ih]
    apply sumBlocksPoly_congr; intro sx sy
    simp only [sumVecPoly_add]

theorem sumBlocksPoly_sub (a c : Nat) (F G : (Fin a → Fin c → Bool) → (Fin a → Fin c → Bool) → Poly) :
    sumBlocksPoly a c (fun sx sy => polySub (F sx sy) (G sx sy))
    = polySub (sumBlocksPoly a c F) (sumBlocksPoly a c G) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [sumBlocksPoly]
    rw [← ih]
    apply sumBlocksPoly_congr; intro sx sy
    simp only [sumVecPoly_sub]

theorem sumPairsPoly_zero (b : Nat) : sumPairsPoly b (fun _ _ => polyZero) = polyZero := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [sumPairsPoly]
    have h : (fun sx sy : Fin b → Bool =>
        polyAdd (polyAdd polyZero (polyShift polyZero))
                (polyShift (polyAdd polyZero (polyShift polyZero))))
        = (fun _ _ => polyZero) := by
      funext sx sy; simp [polyShift_zero, polyAdd_zero]
    rw [h, ih]

theorem sumBlocksPoly_zero (a c : Nat) : sumBlocksPoly a c (fun _ _ => polyZero) = polyZero := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [sumBlocksPoly]
    have h : (fun sx sy : Fin a → Fin c → Bool =>
        sumVecPoly c (fun _ => sumVecPoly c (fun _ => polyZero)))
        = (fun _ _ => polyZero) := by
      funext sx sy; simp [sumVecPoly_zero]
    rw [h, ih]

-- Exact evaluation of the 4 factor sums:
theorem sumPairsPoly_missXB (b : Nat) (q : Poly) :
    sumPairsPoly b (fun sx _ => if allFalseVec b sx then q else polyZero)
    = polyMul (pBinom b) q := by
  induction b generalizing q with
  | zero => simp [sumPairsPoly, allFalseVec, pBinom_zero, polyOne_mul]
  | succ b ih =>
    simp only [sumPairsPoly]
    have h : (fun sx sy : Fin b → Bool =>
        polyAdd
          (polyAdd (if allFalseVec (b + 1) (snoc sx false) then q else polyZero)
                   (polyShift (if allFalseVec (b + 1) (snoc sx false) then q else polyZero)))
          (polyShift (polyAdd (if allFalseVec (b + 1) (snoc sx true) then q else polyZero)
                              (polyShift (if allFalseVec (b + 1) (snoc sx true) then q else polyZero)))))
        = (fun sx _ => if allFalseVec b sx then polyAdd q (polyShift q) else polyZero) := by
      funext sx sy
      simp only [allFalseVec_snoc, Bool.not_false, Bool.and_true, Bool.not_true, Bool.and_false,
                 Bool.false_eq_true, ite_false, polyShift_zero, polyAdd_zero]
      cases allFalseVec b sx <;> simp [polyShift_zero, polyAdd_zero]
    rw [h, ih (polyAdd q (polyShift q)), pBinom_succ b, polyAdd_mul, polyMul_shift_left,
        polyMul_add, polyMul_shift_right]

theorem sumPairsPoly_indepB (b : Nat) (q : Poly) :
    sumPairsPoly b (fun sx sy => if indepBBool b sx sy then q else polyZero)
    = polyMul (polyPow pK2 b) q := by
  induction b generalizing q with
  | zero => simp [sumPairsPoly, indepBBool, polyPow, polyOne_mul]
  | succ b ih =>
    simp only [sumPairsPoly]
    have hstep : ∀ (sx sy : Fin b → Bool) (x y : Bool),
        indepBBool (b + 1) (snoc sx x) (snoc sy y) = (indepBBool b sx sy && !(x && y)) := by
      intro sx sy x y
      simp only [indepBBool, snoc_last]
      have hx : (fun j : Fin b => snoc sx x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = sx := by
        funext j; exact snoc_lt sx x j
      have hy : (fun j : Fin b => snoc sy y ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = sy := by
        funext j; exact snoc_lt sy y j
      rw [hx, hy]
    have h : (fun sx sy : Fin b → Bool =>
        polyAdd
          (polyAdd (if indepBBool (b + 1) (snoc sx false) (snoc sy false) then q else polyZero)
                   (polyShift (if indepBBool (b + 1) (snoc sx false) (snoc sy true) then q else polyZero)))
          (polyShift (polyAdd (if indepBBool (b + 1) (snoc sx true) (snoc sy false) then q else polyZero)
                              (polyShift (if indepBBool (b + 1) (snoc sx true) (snoc sy true) then q else polyZero)))))
        = (fun sx sy => if indepBBool b sx sy then polyMul pK2 q else polyZero) := by
      funext sx sy
      simp only [hstep, Bool.and_false, Bool.not_false, Bool.not_true,
                 Bool.and_true, Bool.false_eq_true, ite_false, polyShift_zero, polyAdd_zero]
      cases indepBBool b sx sy with
      | false => simp [polyShift_zero, polyAdd_zero]
      | true =>
        simp only [ite_true]
        have hK2q : polyMul pK2 q = polyAdd (polyAdd q (polyShift q)) (polyShift q) := by
          funext k
          cases k with
          | zero => simp [polyMul, sumNat, pK2, polyAdd, polyShift]
          | succ k =>
            simp only [polyMul, polyAdd, polyShift]
            rw [sumNat_succ_shift, sumNat_succ_shift]
            have hrest : sumNat k (fun i => pK2 (i + 1 + 1) * q (k + 1 - (i + 1 + 1))) = 0 := by
              have : sumNat k (fun i => pK2 (i + 1 + 1) * q (k + 1 - (i + 1 + 1))) = sumNat k (fun _ => 0) := by
                apply sumNat_congr; intro i _; simp [pK2]
              rw [this, sumNat_zero]
            rw [hrest]
            simp [pK2]
            omega
        rw [hK2q]
    rw [h, ih (polyMul pK2 q), polyPow, polyMul_assoc]

theorem sumBlocksPoly_missXA (a c : Nat) (q : Poly) :
    sumBlocksPoly a c (fun sx _ => if allFalseMat a c sx then q else polyZero)
    = polyMul (pBinom (a * c)) q := by
  induction a generalizing q with
  | zero => simp [sumBlocksPoly, allFalseMat, pBinom_zero, polyOne_mul]
  | succ a ih =>
    simp only [sumBlocksPoly]
    have hstep : ∀ (sx : Fin a → Fin c → Bool) (bx : Fin c → Bool),
        allFalseMat (a + 1) c (snoc sx bx) = (allFalseMat a c sx && allFalseVec c bx) := by
      intro sx bx
      simp only [allFalseMat, snoc_last]
      have hx : (fun t : Fin a => snoc sx bx ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) = sx := by
        funext t; exact snoc_lt sx bx t
      rw [hx]
    have h : (fun sx _ : Fin a → Fin c → Bool =>
        sumVecPoly c (fun bx =>
          sumVecPoly c (fun _ => if allFalseMat (a + 1) c (snoc sx bx) then q else polyZero)))
        = (fun sx _ => if allFalseMat a c sx then polyMul (pBinom c) q else polyZero) := by
      funext sx sy
      simp only [hstep]
      cases allFalseMat a c sx with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ite_false, sumVecPoly_zero]
      | true =>
        simp only [Bool.true_and, ite_true]
        have h1 : (fun bx => sumVecPoly c (fun _ => if allFalseVec c bx then q else polyZero))
            = (fun bx => if allFalseVec c bx then polyMul (pBinom c) q else polyZero) := by
          funext bx
          cases allFalseVec c bx with
          | false => simp [sumVecPoly_zero]
          | true => simp [sumVecPoly_const]
        rw [h1, sumVecPoly_allFalse]
    rw [h, ih (polyMul (pBinom c) q), ← polyMul_assoc, polyMul_pBinom, Nat.succ_mul]

theorem sumBlocksPoly_indepA (a c : Nat) (q : Poly) :
    sumBlocksPoly a c (fun sx sy => if indepABool a c sx sy then q else polyZero)
    = polyMul (polyPow (pKcc c) a) q := by
  induction a generalizing q with
  | zero => simp [sumBlocksPoly, indepABool, polyPow, polyOne_mul]
  | succ a ih =>
    simp only [sumBlocksPoly]
    have hstep : ∀ (sx sy : Fin a → Fin c → Bool) (bx by_ : Fin c → Bool),
        indepABool (a + 1) c (snoc sx bx) (snoc sy by_)
        = (indepABool a c sx sy && (allFalseVec c bx || allFalseVec c by_)) := by
      intro sx sy bx by_
      simp only [indepABool, snoc_last]
      have hx : (fun t : Fin a => snoc sx bx ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) = sx := by
        funext t; exact snoc_lt sx bx t
      have hy : (fun t : Fin a => snoc sy by_ ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) = sy := by
        funext t; exact snoc_lt sy by_ t
      rw [hx, hy]
    have hblock : sumVecPoly c (fun bx => sumVecPoly c (fun by_ =>
        if allFalseVec c bx || allFalseVec c by_ then q else polyZero))
        = polyMul (pKcc c) q := by
      have hsplit : (fun bx => sumVecPoly c (fun by_ =>
          if allFalseVec c bx || allFalseVec c by_ then q else polyZero))
          = (fun bx => polySub
              (polyAdd (sumVecPoly c (fun _ => if allFalseVec c bx then q else polyZero))
                       (sumVecPoly c (fun by_ => if allFalseVec c by_ then q else polyZero)))
              (sumVecPoly c (fun by_ => if allFalseVec c bx && allFalseVec c by_ then q else polyZero))) := by
        funext bx
        rw [← sumVecPoly_add, ← sumVecPoly_sub]
        apply sumVecPoly_congr; intro by_
        cases allFalseVec c bx <;> cases allFalseVec c by_ <;> funext k <;> simp [polyAdd, polySub, polyZero]
      rw [hsplit, sumVecPoly_sub, sumVecPoly_add]
      have t1 : sumVecPoly c (fun bx => sumVecPoly c (fun _ => if allFalseVec c bx then q else polyZero))
          = polyMul (pBinom c) q := by
        have : (fun bx => sumVecPoly c (fun _ => if allFalseVec c bx then q else polyZero))
            = (fun bx => if allFalseVec c bx then polyMul (pBinom c) q else polyZero) := by
          funext bx; cases allFalseVec c bx <;> simp [sumVecPoly_zero, sumVecPoly_const]
        rw [this, sumVecPoly_allFalse]
      have t2 : sumVecPoly c (fun _ => sumVecPoly c (fun by_ => if allFalseVec c by_ then q else polyZero))
          = polyMul (pBinom c) q := by
        have : (fun _ : Fin c → Bool => sumVecPoly c (fun by_ => if allFalseVec c by_ then q else polyZero))
            = (fun _ => q) := by
          funext _; exact sumVecPoly_allFalse c q
        rw [this, sumVecPoly_const]
      have t3 : sumVecPoly c (fun bx => sumVecPoly c (fun by_ => if allFalseVec c bx && allFalseVec c by_ then q else polyZero))
          = q := by
        have : (fun bx => sumVecPoly c (fun by_ => if allFalseVec c bx && allFalseVec c by_ then q else polyZero))
            = (fun bx => if allFalseVec c bx then q else polyZero) := by
          funext bx
          cases allFalseVec c bx with
          | false => simp [sumVecPoly_zero]
          | true => simp [sumVecPoly_allFalse]
        rw [this, sumVecPoly_allFalse]
      rw [t1, t2, t3]
      unfold pKcc
      rw [polyMul_comm (polySub (polyScale 2 (pBinom c)) polyOne) q,
          polyMul_sub, polyMul_one, polyMul_scale_right, polyMul_comm q (pBinom c)]
      funext k; simp only [polyAdd, polySub, polyScale]; omega
    have h : (fun sx sy : Fin a → Fin c → Bool =>
        sumVecPoly c (fun bx => sumVecPoly c (fun by_ =>
          if indepABool (a + 1) c (snoc sx bx) (snoc sy by_) then q else polyZero)))
        = (fun sx sy => if indepABool a c sx sy then polyMul (pKcc c) q else polyZero) := by
      funext sx sy
      simp only [hstep]
      cases indepABool a c sx sy with
      | false => simp [sumVecPoly_zero]
      | true =>
        simp only [Bool.true_and, ite_true]
        exact hblock
    rw [h, ih (polyMul (pKcc c) q), polyPow, polyMul_assoc]

/-- The exact independence polynomial of `bipVWCGraph a c b`, defined directly by summing `x^|S|`
    over all independent sets `S` of `bipVWCGraph a c b`. -/
def indepPolyBVertex (a c b : Nat) : Poly :=
  sumBlocksPoly a c (fun sXA sYA =>
    sumPairsPoly b (fun sXB sYB =>
      if isIndepBVertex a c b sXA sYA sXB sYB then polyOne else polyZero))

/-- The closed-form algebraic formula for `I(G(a, c, b); x)`. -/
def indepPolyFormula (a c b : Nat) : Poly :=
  polySub
    (polyAdd
      (polyMul (pBinom b) (polyPow (pKcc c) a))
      (polyMul (pBinom (a * c)) (polyPow pK2 b)))
    (pBinom (a * c + b))

theorem allFalseMat_implies_indepA (a c : Nat) (sx sy : Fin a → Fin c → Bool)
    (h : allFalseMat a c sx = true) : indepABool a c sx sy = true := by
  rw [indepABool_iff]
  have hf := (allFalseMat_iff a c sx).mp h
  intro t r _ ⟨hx, _⟩
  rw [hf t r] at hx; cases hx

theorem allFalseVec_implies_indepB (b : Nat) (sx sy : Fin b → Bool)
    (h : allFalseVec b sx = true) : indepBBool b sx sy = true := by
  rw [indepBBool_iff]
  have hf := (allFalseVec_iff b sx).mp h
  intro j ⟨hx, _⟩
  rw [hf j] at hx; cases hx

/-- Main Combinatorial Identity: the exact independence polynomial of `bipVWCGraph a c b`
    equals `indepPolyFormula a c b` for ALL `a, c, b : Nat`. -/
theorem indepPolyBVertex_eq_formula (a c b : Nat) :
    indepPolyBVertex a c b = indepPolyFormula a c b := by
  unfold indepPolyBVertex indepPolyFormula
  have hIE : (fun sXA sYA =>
      sumPairsPoly b (fun sXB sYB =>
        if isIndepBVertex a c b sXA sYA sXB sYB then polyOne else polyZero))
      = (fun sXA sYA =>
          polySub
            (polyAdd
              (sumPairsPoly b (fun sXB _ =>
                if allFalseVec b sXB && indepABool a c sXA sYA then polyOne else polyZero))
              (sumPairsPoly b (fun sXB sYB =>
                if allFalseMat a c sXA && indepBBool b sXB sYB then polyOne else polyZero)))
            (sumPairsPoly b (fun sXB _ =>
              if allFalseMat a c sXA && allFalseVec b sXB then polyOne else polyZero))) := by
    funext sXA sYA
    rw [← sumPairsPoly_add, ← sumPairsPoly_sub]
    apply sumPairsPoly_congr; intro sXB sYB
    unfold isIndepBVertex
    cases hA : allFalseMat a c sXA with
    | true =>
      cases hB : allFalseVec b sXB with
      | true =>
        have hiA := allFalseMat_implies_indepA a c sXA sYA hA
        have hiB := allFalseVec_implies_indepB b sXB sYB hB
        simp only [hiA, hiB, Bool.and_true, Bool.or_true, ite_true]
        funext k; simp only [polyAdd, polySub]; omega
      | false =>
        simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.false_or]
        cases indepBBool b sXB sYB <;> funext k <;> simp [polyAdd, polySub, polyZero]
    | false =>
      simp only [Bool.false_and, Bool.or_false]
      cases allFalseVec b sXB <;> cases indepABool a c sXA sYA <;> funext k <;> simp [polyAdd, polySub, polyZero]
  rw [hIE, sumBlocksPoly_sub, sumBlocksPoly_add]
  -- Term 1
  have hT1 : sumBlocksPoly a c (fun sXA sYA =>
      sumPairsPoly b (fun sXB _ =>
        if allFalseVec b sXB && indepABool a c sXA sYA then polyOne else polyZero))
      = polyMul (pBinom b) (polyPow (pKcc c) a) := by
    have h1 : (fun sXA sYA =>
        sumPairsPoly b (fun sXB _ =>
          if allFalseVec b sXB && indepABool a c sXA sYA then polyOne else polyZero))
        = (fun sXA sYA => if indepABool a c sXA sYA then pBinom b else polyZero) := by
      funext sXA sYA
      cases indepABool a c sXA sYA with
      | false => simp [sumPairsPoly_zero]
      | true =>
        simp only [Bool.and_true, ite_true]
        rw [sumPairsPoly_missXB b polyOne, polyMul_one]
    rw [h1, sumBlocksPoly_indepA, polyMul_comm]
  -- Term 2
  have hT2 : sumBlocksPoly a c (fun sXA _ =>
      sumPairsPoly b (fun sXB sYB =>
        if allFalseMat a c sXA && indepBBool b sXB sYB then polyOne else polyZero))
      = polyMul (pBinom (a * c)) (polyPow pK2 b) := by
    have h2 : (fun sXA (_ : Fin a → Fin c → Bool) =>
        sumPairsPoly b (fun sXB sYB =>
          if allFalseMat a c sXA && indepBBool b sXB sYB then polyOne else polyZero))
        = (fun sXA _ => if allFalseMat a c sXA then polyPow pK2 b else polyZero) := by
      funext sXA _
      cases allFalseMat a c sXA with
      | false => simp [sumPairsPoly_zero]
      | true =>
        simp only [Bool.true_and, ite_true]
        rw [sumPairsPoly_indepB b polyOne, polyMul_one]
    rw [h2, sumBlocksPoly_missXA]
  -- Term 3
  have hT3 : sumBlocksPoly a c (fun sXA _ =>
      sumPairsPoly b (fun sXB _ =>
        if allFalseMat a c sXA && allFalseVec b sXB then polyOne else polyZero))
      = pBinom (a * c + b) := by
    have h3 : (fun sXA (_ : Fin a → Fin c → Bool) =>
        sumPairsPoly b (fun sXB _ =>
          if allFalseMat a c sXA && allFalseVec b sXB then polyOne else polyZero))
        = (fun sXA _ => if allFalseMat a c sXA then pBinom b else polyZero) := by
      funext sXA _
      cases allFalseMat a c sXA with
      | false => simp [sumPairsPoly_zero]
      | true =>
        simp only [Bool.true_and, ite_true]
        rw [sumPairsPoly_missXB b polyOne, polyMul_one]
    rw [h3, sumBlocksPoly_missXA, polyMul_pBinom]
  rw [hT1, hT2, hT3]


-- ============================================================================
-- Section 5: Binomial-Sum Reduction and Kernel-Decidable Fast Evaluator
-- ============================================================================

def negOnePow (n : Nat) : Int := if n % 2 = 0 then 1 else -1

theorem negOnePow_succ (n : Nat) : negOnePow (n + 1) = - negOnePow n := by
  unfold negOnePow
  split <;> split <;> omega

theorem polyMul_pBinom_polyPow_pKcc (a c b k : Nat) :
    polyMul (pBinom b) (polyPow (pKcc c) a) k =
    sumNat (a + 1) (fun j =>
      negOnePow (a - j) * ((choose a j * 2 ^ j : Nat) : Int) * (choose (c * j + b) k : Int)) := by
  induction a generalizing b with
  | zero =>
    simp [polyPow, polyMul_one, pBinom, sumNat, negOnePow, choose]
  | succ a ih =>
    simp only [polyPow]
    rw [← polyMul_assoc, polyMul_pKcc_right]
    have hmulc : polyMul (polyMul (pBinom b) (polyPow (pKcc c) a)) (pBinom c)
        = polyMul (pBinom (b + c)) (polyPow (pKcc c) a) := by
      rw [polyMul_assoc, polyMul_comm (polyPow (pKcc c) a) (pBinom c),
          ← polyMul_assoc, polyMul_pBinom]
    rw [hmulc]
    simp only [polySub, polyScale]
    rw [ih (b + c), ih b, ← sumNat_mul_left]
    have hTerm1 : sumNat (a + 1) (fun j =>
        2 * (negOnePow (a - j) * ((choose a j * 2 ^ j : Nat) : Int) * (choose (c * j + (b + c)) k : Int)))
        = sumNat (a + 1) (fun j =>
            negOnePow (a - j) * ((choose a j * 2 ^ (j + 1) : Nat) : Int) * (choose (c * (j + 1) + b) k : Int)) := by
      apply sumNat_congr
      intro j _
      have hc : c * j + (b + c) = c * (j + 1) + b := by rw [Nat.mul_succ]; omega
      rw [hc]
      have hnat : (2 : Int) * ((choose a j * 2 ^ j : Nat) : Int)
          = ((choose a j * 2 ^ (j + 1) : Nat) : Int) := by
        have hn : 2 * (choose a j * 2 ^ j) = choose a j * 2 ^ (j + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm 2, Nat.mul_assoc]
        exact congrArg Int.ofNat hn
      rw [← Int.mul_assoc (2 : Int), Int.mul_comm (2 : Int) (negOnePow (a - j) * _),
          Int.mul_assoc (negOnePow (a - j)), Int.mul_comm ((choose a j * 2 ^ j : Nat) : Int) 2, hnat]
    have hTerm2 : - sumNat (a + 1) (fun j =>
        negOnePow (a - j) * ((choose a j * 2 ^ j : Nat) : Int) * (choose (c * j + b) k : Int))
        = sumNat (a + 1) (fun j =>
            negOnePow (a + 1 - j) * ((choose a j * 2 ^ j : Nat) : Int) * (choose (c * j + b) k : Int)) := by
      have hneg : ∀ (n : Nat) (f : Nat → Int), - sumNat n f = sumNat n (fun i => - f i) := by
        intro n f
        induction n with
        | zero => rfl
        | succ n ihn => rw [sumNat_succ, sumNat_succ]; omega
      rw [hneg]
      apply sumNat_congr
      intro j hj
      have hsub : a + 1 - j = (a - j) + 1 := by omega
      rw [hsub, negOnePow_succ, Int.neg_mul, Int.neg_mul]
    rw [Int.sub_eq_add_neg, hTerm1, hTerm2]
    rw [sumNat_succ_shift (a + 1) (fun j =>
      negOnePow (a + 1 - j) * ((choose (a + 1) j * 2 ^ j : Nat) : Int) * (choose (c * j + b) k : Int))]
    rw [sumNat_succ_shift a (fun j =>
      negOnePow (a + 1 - j) * ((choose a j * 2 ^ j : Nat) : Int) * (choose (c * j + b) k : Int))]
    rw [sumNat_succ a (fun j =>
      negOnePow (a - j) * ((choose a j * 2 ^ (j + 1) : Nat) : Int) * (choose (c * (j + 1) + b) k : Int))]
    rw [sumNat_succ a (fun j =>
      negOnePow (a + 1 - (j + 1)) * ((choose (a + 1) (j + 1) * 2 ^ (j + 1) : Nat) : Int) * (choose (c * (j + 1) + b) k : Int))]
    have hTop : negOnePow (a - a) * ((choose a a * 2 ^ (a + 1) : Nat) : Int) * (choose (c * (a + 1) + b) k : Int)
        = negOnePow (a + 1 - (a + 1)) * ((choose (a + 1) (a + 1) * 2 ^ (a + 1) : Nat) : Int) * (choose (c * (a + 1) + b) k : Int) := by
      simp [Nat.sub_self, choose_self]
    have hZero : negOnePow (a + 1 - 0) * ((choose a 0 * 2 ^ 0 : Nat) : Int) * (choose (c * 0 + b) k : Int)
        = negOnePow (a + 1 - 0) * ((choose (a + 1) 0 * 2 ^ 0 : Nat) : Int) * (choose (c * 0 + b) k : Int) := by
      simp [choose]
    have hMid : sumNat a (fun j =>
        negOnePow (a - j) * ((choose a j * 2 ^ (j + 1) : Nat) : Int) * (choose (c * (j + 1) + b) k : Int))
      + sumNat a (fun j =>
        negOnePow (a + 1 - (j + 1)) * ((choose a (j + 1) * 2 ^ (j + 1) : Nat) : Int) * (choose (c * (j + 1) + b) k : Int))
      = sumNat a (fun j =>
        negOnePow (a + 1 - (j + 1)) * ((choose (a + 1) (j + 1) * 2 ^ (j + 1) : Nat) : Int) * (choose (c * (j + 1) + b) k : Int)) := by
      rw [← sumNat_add]
      apply sumNat_congr
      intro j _
      have hs : a + 1 - (j + 1) = a - j := by omega
      rw [hs, choose, Nat.right_distrib, natCast_add_int, Int.mul_add, Int.add_mul]
    rw [hTop, hZero, ← hMid]
    omega

-- Chunked linear-time exact GMP evaluator for `indepPolyFormula a c b k` (max depth <= 64)
theorem mul_le_mul_left_nat (c : Nat) {x y : Nat} (h : x ≤ y) : c * x ≤ c * y := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    omega

def sumRangeI (f : Nat → Int) (lo : Nat) : Nat → Int
  | 0 => 0
  | len + 1 => sumRangeI f lo len + f (lo + len)

theorem sumRangeI_zero_lo (f : Nat → Int) (n : Nat) : sumRangeI f 0 n = sumNat n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRangeI, sumNat_succ, ih, Nat.zero_add]

theorem sumRangeI_add (f : Nat → Int) (lo m n : Nat) :
    sumRangeI f lo (m + n) = sumRangeI f lo m + sumRangeI f (lo + m) n := by
  induction n with
  | zero => simp [sumRangeI]
  | succ n ih =>
    have h1 : m + (n + 1) = (m + n) + 1 := by omega
    have h2 : lo + (m + n) = lo + m + n := by omega
    rw [h1]
    simp only [sumRangeI]
    rw [ih, h2]
    omega

theorem sumRangeI_zero (f : Nat → Int) (lo len : Nat) (h : ∀ i, i < len → f (lo + i) = 0) :
    sumRangeI f lo len = 0 := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [sumRangeI]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h len (Nat.lt_succ_self len), Int.add_zero]

theorem sumRangeI_succ_shift (f : Nat → Int) (lo len : Nat) :
    sumRangeI f lo (len + 1) = f lo + sumRangeI f (lo + 1) len := by
  have h := sumRangeI_add f lo 1 len
  rw [Nat.add_comm 1 len] at h
  rw [h]
  change (0 + f (lo + 0)) + sumRangeI f (lo + 1) len = f lo + sumRangeI f (lo + 1) len
  rw [Nat.add_zero]
  omega

def sumRangeN (f : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => sumRangeN f lo len + f (lo + len)

theorem sumRangeN_as_int (f : Nat → Nat) (lo len : Nat) :
    (sumRangeN f lo len : Int) = sumRangeI (fun i => (f i : Int)) lo len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [sumRangeN, sumRangeI, natCast_add_int, ih]

theorem sumRangeN_add (f : Nat → Nat) (lo m n : Nat) :
    sumRangeN f lo (m + n) = sumRangeN f lo m + sumRangeN f (lo + m) n := by
  induction n with
  | zero => simp [sumRangeN]
  | succ n ih =>
    have h1 : m + (n + 1) = (m + n) + 1 := by omega
    have h2 : lo + (m + n) = lo + m + n := by omega
    rw [h1]
    simp only [sumRangeN]
    rw [ih, h2]
    omega

theorem sumRangeN_zero (f : Nat → Nat) (lo len : Nat) (h : ∀ i, i < len → f (lo + i) = 0) :
    sumRangeN f lo len = 0 := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [sumRangeN]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h len (Nat.lt_succ_self len), Nat.add_zero]

theorem sumRangeN_succ_shift (f : Nat → Nat) (lo len : Nat) :
    sumRangeN f lo (len + 1) = f lo + sumRangeN f (lo + 1) len := by
  have h := sumRangeN_add f lo 1 len
  rw [Nat.add_comm 1 len] at h
  rw [h]
  change (0 + f (lo + 0)) + sumRangeN f (lo + 1) len = f lo + sumRangeN f (lo + 1) len
  rw [Nat.zero_add, Nat.add_zero]

def t1TermInt (a c b k j : Nat) : Int :=
  negOnePow (a - j) * ((choose a j * 2 ^ j : Nat) : Int) * (choose (c * j + b) k : Int)

def t1ChunkLoop (a c b k : Nat) : Nat → Nat → Nat → Nat → Nat → Int
  | 0, _, _, _, _ => 0
  | len + 1, j, cA, pow2, cN =>
    let v : Int := ((cA * pow2 * cN : Nat) : Int)
    let term : Int := if (a - j) % 2 = 0 then v else -v
    term + t1ChunkLoop a c b k len (j + 1)
             ((cA * (a - j)) / (j + 1))
             (pow2 * 2)
             (stepChooseN k c (c * j + b) cN)

theorem t1ChunkLoop_eq (a c b k len j : Nat) (hk : k ≤ c * j + b) :
    t1ChunkLoop a c b k len j (choose a j) (2 ^ j) (choose (c * j + b) k) =
    sumRangeI (t1TermInt a c b k) j len := by
  induction len generalizing j with
  | zero => rfl
  | succ len ih =>
    simp only [t1ChunkLoop]
    have hcA : (choose a j * (a - j)) / (j + 1) = choose a (j + 1) := choose_step_k a j
    have hpow : 2 ^ j * 2 = 2 ^ (j + 1) := (Nat.pow_succ 2 j).symm
    have hcN : stepChooseN k c (c * j + b) (choose (c * j + b) k) = choose (c * (j + 1) + b) k := by
      rw [stepChooseN_eq k c (c * j + b) hk]
      have h : c * j + b + c = c * (j + 1) + b := by rw [Nat.mul_succ]; omega
      rw [h]
    have hk' : k ≤ c * (j + 1) + b := by rw [Nat.mul_succ]; omega
    have hterm : (if (a - j) % 2 = 0 then ((choose a j * 2 ^ j * choose (c * j + b) k : Nat) : Int)
                  else -((choose a j * 2 ^ j * choose (c * j + b) k : Nat) : Int))
                 = t1TermInt a c b k j := by
      unfold t1TermInt negOnePow
      by_cases hpar : (a - j) % 2 = 0
      · simp only [hpar, ite_true, Int.one_mul, natCast_mul_int]
      · simp only [hpar, ite_false, Int.neg_mul, Int.one_mul, natCast_mul_int]
    rw [hcA, hpow, hcN, ih (j + 1) hk', hterm, sumRangeI_succ_shift]

def t1FastRange (a c b k : Nat) : Nat → Nat → Nat → Int
  | 0, j, len =>
      t1ChunkLoop a c b k len j (chooseSym a j) (2 ^ j) (chooseSym (c * j + b) k)
  | fuel + 1, j, len =>
      if len ≤ 64 then
        t1ChunkLoop a c b k len j (chooseSym a j) (2 ^ j) (chooseSym (c * j + b) k)
      else
        let half := len / 2
        t1FastRange a c b k fuel j half + t1FastRange a c b k fuel (j + half) (len - half)

theorem t1FastRange_eq (a c b k fuel j len : Nat) (hk : k ≤ c * j + b) :
    t1FastRange a c b k fuel j len = sumRangeI (t1TermInt a c b k) j len := by
  induction fuel generalizing j len with
  | zero =>
    simp only [t1FastRange, chooseSym_eq_choose]
    exact t1ChunkLoop_eq a c b k len j hk
  | succ fuel ih =>
    simp only [t1FastRange]
    split
    · rw [chooseSym_eq_choose, chooseSym_eq_choose]
      exact t1ChunkLoop_eq a c b k len j hk
    · have hk2 : k ≤ c * (j + len / 2) + b := by
        rw [Nat.mul_add]
        omega
      rw [ih j (len / 2) hk, ih (j + len / 2) (len - len / 2) hk2, ← sumRangeI_add]
      have hlen : len / 2 + (len - len / 2) = len := by omega
      rw [hlen]

def t1Start (c b k : Nat) : Nat :=
  if k ≤ b then 0 else (k - b + c - 1) / c

def t1Fast (a c b k : Nat) : Int :=
  if c = 0 then
    sumNat (a + 1) (fun j => negOnePow (a - j) * ((chooseSym a j * 2 ^ j : Nat) : Int) * (chooseSym b k : Int))
  else
    let j0 := t1Start c b k
    if a + 1 ≤ j0 then 0
    else t1FastRange a c b k 6 j0 (a + 1 - j0)

theorem t1Fast_eq (a c b k : Nat) :
    t1Fast a c b k = sumNat (a + 1) (t1TermInt a c b k) := by
  unfold t1Fast
  by_cases hc : c = 0
  · simp only [hc, ite_true, chooseSym_eq_choose]
    apply sumNat_congr
    intro j _
    simp only [t1TermInt, Nat.zero_mul, Nat.zero_add]
  · simp only [hc, ite_false]
    have hcpos : 0 < c := by omega
    have hlow : ∀ j, j < t1Start c b k → t1TermInt a c b k j = 0 := by
      intro j hj
      unfold t1Start at hj
      by_cases hkb : k ≤ b
      · simp only [hkb, ite_true] at hj
        omega
      · simp only [hkb, ite_false] at hj
        have hdm := Nat.div_add_mod (k - b + c - 1) c
        have hle : c * (j + 1) ≤ c * ((k - b + c - 1) / c) := mul_le_mul_left_nat c (by omega)
        rw [Nat.mul_succ] at hle
        have hlt : c * j + b < k := by omega
        unfold t1TermInt
        rw [choose_eq_zero_of_lt hlt]
        simp
    have hge : k ≤ c * t1Start c b k + b := by
      unfold t1Start
      by_cases hkb : k ≤ b
      · simp only [hkb, ite_true, Nat.mul_zero]; omega
      · simp only [hkb, ite_false]
        have hdm := Nat.div_add_mod (k - b + c - 1) c
        have hmod := Nat.mod_lt (k - b + c - 1) hcpos
        omega
    by_cases hbig : a + 1 ≤ t1Start c b k
    · simp only [hbig, ite_true]
      rw [← sumRangeI_zero_lo]
      have hz : sumRangeI (t1TermInt a c b k) 0 (a + 1) = 0 := by
        apply sumRangeI_zero
        intro i hi
        rw [Nat.zero_add]
        exact hlow i (by omega)
      exact hz.symm
    · simp only [hbig, ite_false]
      have hpre : sumRangeI (t1TermInt a c b k) 0 (t1Start c b k) = 0 := by
        apply sumRangeI_zero
        intro i hi
        rw [Nat.zero_add]
        exact hlow i hi
      have hsplit : t1Start c b k + (a + 1 - t1Start c b k) = a + 1 := by omega
      calc t1FastRange a c b k 6 (t1Start c b k) (a + 1 - t1Start c b k)
          = sumRangeI (t1TermInt a c b k) (t1Start c b k) (a + 1 - t1Start c b k) :=
              t1FastRange_eq a c b k 6 (t1Start c b k) (a + 1 - t1Start c b k) hge
        _ = 0 + sumRangeI (t1TermInt a c b k) (0 + t1Start c b k) (a + 1 - t1Start c b k) := by
              rw [Nat.zero_add]; omega
        _ = sumRangeI (t1TermInt a c b k) 0 (t1Start c b k)
            + sumRangeI (t1TermInt a c b k) (0 + t1Start c b k) (a + 1 - t1Start c b k) := by
              rw [hpre]
        _ = sumRangeI (t1TermInt a c b k) 0 (t1Start c b k + (a + 1 - t1Start c b k)) :=
              (sumRangeI_add _ 0 _ _).symm
        _ = sumRangeI (t1TermInt a c b k) 0 (a + 1) := by rw [hsplit]
        _ = sumNat (a + 1) (t1TermInt a c b k) := sumRangeI_zero_lo _ _

def t2TermNat (ac b k r : Nat) : Nat :=
  choose ac (k - r) * (choose b r * 2 ^ r)

def t2ChunkLoop (ac b k : Nat) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 0
  | 1, _, cAC, cB, pow2 => cAC * (cB * pow2)
  | len + 2, r, cAC, cB, pow2 =>
    let term := cAC * (cB * pow2)
    let cAC' := (cAC * (k - r)) / (ac + 1 - (k - r))
    let cB'  := (cB * (b - r)) / (r + 1)
    term + t2ChunkLoop ac b k (len + 1) (r + 1) cAC' cB' (pow2 * 2)

theorem t2ChunkLoop_eq (ac b k len r : Nat) (h1 : k - r ≤ ac) (h2 : r + len ≤ k + 1) :
    t2ChunkLoop ac b k len r (choose ac (k - r)) (choose b r) (2 ^ r) =
    sumRangeN (t2TermNat ac b k) r len := by
  induction len generalizing r with
  | zero => rfl
  | succ len ih =>
    cases len with
    | zero =>
      change choose ac (k - r) * (choose b r * 2 ^ r) =
             0 + choose ac (k - (r + 0)) * (choose b (r + 0) * 2 ^ (r + 0))
      rw [Nat.zero_add, Nat.add_zero]
    | succ len =>
      simp only [t2ChunkLoop]
      have hm : k - (r + 1) + 1 = k - r := by omega
      have hden : ac + 1 - (k - r) = ac - (k - (r + 1)) := by omega
      have hcAC : (choose ac (k - r) * (k - r)) / (ac + 1 - (k - r)) = choose ac (k - (r + 1)) := by
        rw [hden, ← hm]
        exact choose_step_k_down ac (k - (r + 1)) (by omega)
      have hcB : (choose b r * (b - r)) / (r + 1) = choose b (r + 1) := choose_step_k b r
      have hpow : 2 ^ r * 2 = 2 ^ (r + 1) := (Nat.pow_succ 2 r).symm
      rw [hcAC, hcB, hpow, ih (r + 1) (by omega) (by omega)]
      exact (sumRangeN_succ_shift (t2TermNat ac b k) r (len + 1)).symm

def t2FastRange (ac b k : Nat) : Nat → Nat → Nat → Nat
  | 0, r, len =>
      t2ChunkLoop ac b k len r (chooseSym ac (k - r)) (chooseSym b r) (2 ^ r)
  | fuel + 1, r, len =>
      if len ≤ 64 then
        t2ChunkLoop ac b k len r (chooseSym ac (k - r)) (chooseSym b r) (2 ^ r)
      else
        let half := len / 2
        t2FastRange ac b k fuel r half + t2FastRange ac b k fuel (r + half) (len - half)

theorem t2FastRange_eq (ac b k fuel r len : Nat) (h1 : k - r ≤ ac) (h2 : r + len ≤ k + 1) :
    t2FastRange ac b k fuel r len = sumRangeN (t2TermNat ac b k) r len := by
  induction fuel generalizing r len with
  | zero =>
    simp only [t2FastRange, chooseSym_eq_choose]
    exact t2ChunkLoop_eq ac b k len r h1 h2
  | succ fuel ih =>
    simp only [t2FastRange]
    split
    · rw [chooseSym_eq_choose, chooseSym_eq_choose]
      exact t2ChunkLoop_eq ac b k len r h1 h2
    · rw [ih r (len / 2) h1 (by omega),
          ih (r + len / 2) (len - len / 2) (by omega) (by omega),
          ← sumRangeN_add]
      have hlen : len / 2 + (len - len / 2) = len := by omega
      rw [hlen]

def t2Fast (ac b k : Nat) : Nat :=
  let rmax := if b ≤ k then b else k
  let r0 := if k ≤ ac then 0 else k - ac
  if rmax + 1 ≤ r0 then 0
  else t2FastRange ac b k 6 r0 (rmax + 1 - r0)

theorem t2Fast_eq (ac b k : Nat) :
    (t2Fast ac b k : Int) =
    sumNat (k + 1) (fun i => (choose ac i : Int) * ((choose b (k - i) * 2 ^ (k - i) : Nat) : Int)) := by
  have hrev : sumNat (k + 1) (fun i => (choose ac i : Int) * ((choose b (k - i) * 2 ^ (k - i) : Nat) : Int))
      = sumRangeI (fun r => (t2TermNat ac b k r : Int)) 0 (k + 1) := by
    rw [sumRangeI_zero_lo, ← sumNat_rev k]
    apply sumNat_congr
    intro r hr
    have hsub : k - (k - r) = r := by omega
    rw [hsub]
    unfold t2TermNat
    exact (natCast_mul_int _ _).symm
  rw [hrev, ← sumRangeN_as_int]
  apply congrArg Int.ofNat
  unfold t2Fast
  dsimp only
  let rmax := if b ≤ k then b else k
  let r0 := if k ≤ ac then 0 else k - ac
  change (if rmax + 1 ≤ r0 then 0 else t2FastRange ac b k 6 r0 (rmax + 1 - r0)) =
         sumRangeN (t2TermNat ac b k) 0 (k + 1)
  have hlow : ∀ r, r < r0 → t2TermNat ac b k r = 0 := by
    intro r hr
    have hlt : ac < k - r := by dsimp [r0] at hr; split at hr <;> omega
    unfold t2TermNat
    rw [choose_eq_zero_of_lt hlt, Nat.zero_mul]
  have hhigh : ∀ r, r ≤ k → rmax < r → t2TermNat ac b k r = 0 := by
    intro r hrk hr
    have hlt : b < r := by dsimp [rmax] at hr; split at hr <;> omega
    unfold t2TermNat
    rw [choose_eq_zero_of_lt hlt, Nat.zero_mul, Nat.mul_zero]
  by_cases hbig : rmax + 1 ≤ r0
  · simp only [hbig, ite_true]
    have hz : sumRangeN (t2TermNat ac b k) 0 (k + 1) = 0 := by
      apply sumRangeN_zero
      intro r hr
      rw [Nat.zero_add]
      by_cases h1 : r < r0
      · exact hlow r h1
      · exact hhigh r (by omega) (by omega)
    exact hz.symm
  · simp only [hbig, ite_false]
    have hrmax_le : rmax ≤ k := by dsimp [rmax]; split <;> omega
    have h1 : k - r0 ≤ ac := by dsimp [r0]; split <;> omega
    have h2 : r0 + (rmax + 1 - r0) ≤ k + 1 := by omega
    have hpre : sumRangeN (t2TermNat ac b k) 0 r0 = 0 := by
      apply sumRangeN_zero
      intro r hr
      rw [Nat.zero_add]
      exact hlow r hr
    have hsuf : sumRangeN (t2TermNat ac b k) (rmax + 1) (k - rmax) = 0 := by
      apply sumRangeN_zero
      intro i hi
      exact hhigh (rmax + 1 + i) (by omega) (by omega)
    have hsplit1 : r0 + (rmax + 1 - r0) = rmax + 1 := by omega
    have hsplit2 : (rmax + 1) + (k - rmax) = k + 1 := by omega
    calc t2FastRange ac b k 6 r0 (rmax + 1 - r0)
        = sumRangeN (t2TermNat ac b k) r0 (rmax + 1 - r0) :=
            t2FastRange_eq ac b k 6 r0 (rmax + 1 - r0) h1 h2
      _ = 0 + sumRangeN (t2TermNat ac b k) (0 + r0) (rmax + 1 - r0) := by
            rw [Nat.zero_add, Nat.zero_add]
      _ = sumRangeN (t2TermNat ac b k) 0 r0 + sumRangeN (t2TermNat ac b k) (0 + r0) (rmax + 1 - r0) := by
            rw [hpre]
      _ = sumRangeN (t2TermNat ac b k) 0 (r0 + (rmax + 1 - r0)) := (sumRangeN_add _ 0 _ _).symm
      _ = sumRangeN (t2TermNat ac b k) 0 (rmax + 1) := by rw [hsplit1]
      _ = sumRangeN (t2TermNat ac b k) 0 (rmax + 1) + 0 := (Nat.add_zero _).symm
      _ = sumRangeN (t2TermNat ac b k) 0 (rmax + 1) + sumRangeN (t2TermNat ac b k) (0 + (rmax + 1)) (k - rmax) := by
            rw [Nat.zero_add, hsuf]
      _ = sumRangeN (t2TermNat ac b k) 0 ((rmax + 1) + (k - rmax)) := (sumRangeN_add _ 0 _ _).symm
      _ = sumRangeN (t2TermNat ac b k) 0 (k + 1) := by rw [hsplit2]

def coeffGFast (a c b k : Nat) : Int :=
  t1Fast a c b k + (t2Fast (a * c) b k : Int) - (chooseSym (a * c + b) k : Int)

theorem indepPolyFormula_eq_coeffGFast (a c b k : Nat) :
    indepPolyFormula a c b k = coeffGFast a c b k := by
  unfold indepPolyFormula coeffGFast
  simp only [polySub, polyAdd]
  rw [polyMul_pBinom_polyPow_pKcc, polyPow_pK2]
  simp only [polyMul, pBinom]
  rw [t1Fast_eq, t2Fast_eq, chooseSym_eq_choose]
  rfl

theorem indepPolyBVertex_eq_coeffGFast (a c b k : Nat) :
    indepPolyBVertex a c b k = coeffGFast a c b k := by
  rw [indepPolyBVertex_eq_formula, indepPolyFormula_eq_coeffGFast]


-- ============================================================================
-- Section 6: Log-Concavity, Unimodality, and Kernel-Checked Disproofs
-- ============================================================================

def IsLogConcave (p : Poly) (m : Nat) : Prop :=
  ∀ k, 1 ≤ k → k < m → p k * p k ≥ p (k - 1) * p (k + 1)

def IsUnimodal (p : Poly) (m : Nat) : Prop :=
  ∃ peak, peak ≤ m ∧
    (∀ i j, i ≤ j → j ≤ peak → p i ≤ p j) ∧
    (∀ i j, peak ≤ i → i ≤ j → j ≤ m → p j ≤ p i)

/-- Any strict dip `p k < p (k - 1)` and `p k < p (k + 1)` refutes unimodality. -/
theorem not_unimodal_of_dip {p : Poly} {m k : Nat} (hk1 : 1 ≤ k) (hkm : k < m)
    (hL : p k < p (k - 1)) (hR : p k < p (k + 1)) : ¬ IsUnimodal p m := by
  intro ⟨peak, _, hInc, hDec⟩
  by_cases hle : k ≤ peak
  · have := hInc (k - 1) k (by omega) hle
    omega
  · have := hDec k (k + 1) (by omega) (by omega) (by omega)
    omega

-- Exact kernel-verified witnesses (pure `decide`, GMP `Nat`/`Int`, zero `native_decide`):
section WitnessEval
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem val_694_350 :
    coeffGFast 122 4 206 350 =
    522934076479942021203771348813173559639573522151399732476731241741144591081489486841849907031279047941689146586936870395651325644162185086310681530483491370411428534331491264447293218968801037866619276748436293440026521078772607455086638195680 := by
  decide

theorem val_694_351 :
    coeffGFast 122 4 206 351 =
    581811668328741608991279129718737337396530812968264181813057177655785150443144916085371884238539135128750533313943394612534341237146865552696369497912099049974899897887631096056594126554092080047347831592035553845371713663247113990420267917856 := by
  decide

theorem val_694_352 :
    coeffGFast 122 4 206 352 =
    647324949649765104839718004379777377501979326169275213859941858581592917415182667982661824323308823846931236571273433210947340982984650982298290118504129839766862142844107061310985344302065663096032353808832153343465714612795066702197365351037 := by
  decide

theorem val_704_371 :
    coeffGFast 125 4 204 371 =
    2572416491972319988596043354238441288967097678422204211869116399379107649185778844772131515123821069682835465908588154909955663614803034504618355407624514107943575560520668808501062366834319192226598512797689896665063837597200215114356612830034900 := by
  decide

theorem val_704_372 :
    coeffGFast 125 4 204 372 =
    2572097166394042673222509331570578831345145669208498146152972016897172954092190305705546958776790006258507052334989928555900617755219654806108865900464509155136653961700119213280437588143766895545110259818221875758741708212849765440477469580035525 := by
  decide

theorem val_704_373 :
    coeffGFast 125 4 204 373 =
    2571822177542111669181522111145042904151669149200849717333569557649230196174778752992199041988758714081271167033952353251790294011758314653293677890258871605464570385207132437050990634833835701304257140175407933505397801785491727271814614078895000 := by
  decide

theorem val_704_374 :
    coeffGFast 125 4 204 374 =
    2571719432737949852910667715981259283513205552200115072425361594706374401596525926381243012764714427927236251721432849808556445625996950365978416124549707888412904761546012686462355351540911205434763621268162763067030700183384548789351736711288200 := by
  decide

theorem val_704_375 :
    coeffGFast 125 4 204 375 =
    2571729684710624674167789669652926144467982946230810300368095709866734953702743618994213401333837085293069763945166515472739791751717829372459011860102859930770358426023842424284135812078839758256397772676764905806280312729549082670319431817508256 := by
  decide

theorem lc_witness_694 :
    coeffGFast 122 4 206 351 * coeffGFast 122 4 206 351
    < coeffGFast 122 4 206 350 * coeffGFast 122 4 206 352 := by
  rw [val_694_350, val_694_351, val_694_352]
  decide

theorem uni_dip_witness_704 :
    coeffGFast 125 4 204 374 < coeffGFast 125 4 204 373 ∧
    coeffGFast 125 4 204 374 < coeffGFast 125 4 204 375 := by
  rw [val_704_373, val_704_374, val_704_375]
  decide

theorem uni_lc_witness_704 :
    coeffGFast 125 4 204 372 * coeffGFast 125 4 204 372
    < coeffGFast 125 4 204 371 * coeffGFast 125 4 204 373 := by
  rw [val_704_371, val_704_372, val_704_373]
  decide

end WitnessEval

/-- MAIN THEOREM 1 (Disproof of Strong Levit–Mandrescu Log-Concavity Conjecture):
    `G = bipVWCGraph 122 4 206` (`alpha = 694`, `|V| = 1388`) is a connected,
    bipartite, very well-covered graph whose independence polynomial is NOT log-concave. -/
theorem disproof_log_concavity_vwc :
    IsConnected (bipVWCGraph 122 4 206)
    ∧ IsBipartite (bipVWCGraph 122 4 206)
    ∧ IsVeryWellCoveredB (bipVWCGraph 122 4 206)
    ∧ ¬ IsLogConcave (indepPolyBVertex 122 4 206) 694 := by
  refine ⟨bipVWCGraph_connected (by decide) (by decide) (by decide),
          bipVWCGraph_bipartite 122 4 206,
          bipVWCGraph_vwc 122 4 206, ?_⟩
  intro hLC
  have h : indepPolyBVertex 122 4 206 351 * indepPolyBVertex 122 4 206 351
      ≥ indepPolyBVertex 122 4 206 350 * indepPolyBVertex 122 4 206 352 :=
    hLC 351 (by decide) (by decide)
  rw [indepPolyBVertex_eq_coeffGFast 122 4 206 351,
      indepPolyBVertex_eq_coeffGFast 122 4 206 350,
      indepPolyBVertex_eq_coeffGFast 122 4 206 352] at h
  have hw := lc_witness_694
  omega

/-- MAIN THEOREM 2 (Disproof of Weak & Strong Levit–Mandrescu Unimodality Conjecture):
    `G = bipVWCGraph 125 4 204` (`alpha = 704`, `|V| = 1408`) is a connected,
    bipartite, very well-covered graph whose independence polynomial is NEITHER
    unimodal NOR log-concave. -/
theorem disproof_unimodality_vwc :
    IsConnected (bipVWCGraph 125 4 204)
    ∧ IsBipartite (bipVWCGraph 125 4 204)
    ∧ IsVeryWellCoveredB (bipVWCGraph 125 4 204)
    ∧ ¬ IsUnimodal (indepPolyBVertex 125 4 204) 704
    ∧ ¬ IsLogConcave (indepPolyBVertex 125 4 204) 704 := by
  refine ⟨bipVWCGraph_connected (by decide) (by decide) (by decide),
          bipVWCGraph_bipartite 125 4 204,
          bipVWCGraph_vwc 125 4 204, ?_, ?_⟩
  · have ⟨hL, hR⟩ := uni_dip_witness_704
    rw [← indepPolyBVertex_eq_coeffGFast 125 4 204 374,
        ← indepPolyBVertex_eq_coeffGFast 125 4 204 373] at hL
    rw [← indepPolyBVertex_eq_coeffGFast 125 4 204 374,
        ← indepPolyBVertex_eq_coeffGFast 125 4 204 375] at hR
    exact not_unimodal_of_dip (k := 374) (by decide) (by decide) hL hR
  · intro hLC
    have h : indepPolyBVertex 125 4 204 372 * indepPolyBVertex 125 4 204 372
        ≥ indepPolyBVertex 125 4 204 371 * indepPolyBVertex 125 4 204 373 :=
      hLC 372 (by decide) (by decide)
    rw [indepPolyBVertex_eq_coeffGFast 125 4 204 372,
        indepPolyBVertex_eq_coeffGFast 125 4 204 371,
        indepPolyBVertex_eq_coeffGFast 125 4 204 373] at h
    have hw := uni_lc_witness_704
    omega

end VWCDisproof
