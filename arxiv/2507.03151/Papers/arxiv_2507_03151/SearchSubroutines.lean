module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil S. Mande, Swagato Sanyal, Viktor
   Zamaraev, "Complexity of learning matchings and half graphs via edge queries",
   arXiv:2507.03151 (v2), https://arxiv.org/abs/2507.03151. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.QuantumQuery.ExpectedGroverSearch
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2507_03151.Defs

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Range-Counting Lower Bounds, Search Subroutines, and Monotone Bitstring Comparisons

This module formalizes the preliminary query lower bounds and expected-time quantum and classical
search subroutines from Section 2 (`\label{sec:prelims}`), Section 4.3
(`\label{subsec:row-column-permuted-half-graph-learning}`), and Appendix A of Mande, Sanyal, and
Zamaraev (`arXiv:2507.03151v2`) under standard Lean axioms, together with finitely-seeded
randomized decision-tree combinators compiling directly to `QueryComplexity.RandDTree`.

## Main declarations

- `Papers.arxiv_2507_03151.logb_card_le_detComplexity`,
  `Papers.arxiv_2507_03151.half_logb_card_le_randComplexity`,
  `Papers.arxiv_2507_03151.lem_large_range_query_lower_bound`: surjective range-counting lower
  bounds on $\mathsf{D}(f)$ and $\mathsf{R}(f)$.
- `Papers.arxiv_2507_03151.bbht_fin_spec`, `Papers.arxiv_2507_03151.lem_bbht`: expected-time
  zero-error BBHT quantum search on $\{0, 1\}^n$.
- `Papers.arxiv_2507_03151.FinitelySeededRandTree`,
  `Papers.arxiv_2507_03151.uniformSeedRandDTree`,
  `Papers.arxiv_2507_03151.classicalSampleAlg`, `Papers.arxiv_2507_03151.lem_sample`:
  finitely-seeded randomized decision trees and $O(n / |x|)$ expected-time classical sampling.
- `Papers.arxiv_2507_03151.ValidMonotoneComparison`,
  `Papers.arxiv_2507_03151.lem_bbht_useful`, `Papers.arxiv_2507_03151.lem_sample_useful`:
  expected-time quantum $O(\sqrt{n / |x \oplus y|})$ and classical $O(n / |x \oplus y|)$ comparison
  subroutines for entrywise comparable distinct bitstrings.

## Source correspondence

Anchored to `main-journal.tex` (`arXiv:2507.03151v2`):

- `\label{lem:large-range-query-lower-bound}` (lines 341–348 and Appendix A lines 751–755):
  `logb_card_le_detComplexity`, `half_logb_card_le_randComplexity`,
  `lem_large_range_query_lower_bound`.
- `\label{lem:bbht}` (lines 354–356): `bbht_fin_spec`, `lem_bbht`.
- `\label{lem:sample}` (lines 358–360): `classicalSampleAlg`, `classicalSampleAlg_spec`,
  `lem_sample`.
- `\label{lem: bbht useful}` (lines 587–596): `quantumMonotoneCompareAlg`,
  `quantumMonotoneCompareAlg_spec`, `lem_bbht_useful`.
- `\label{lem: sample useful}` (lines 598–604): `classicalMonotoneCompareAlg`,
  `classicalMonotoneCompareAlg_spec`, `lem_sample_useful`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2507_03151

/-! ### Surjective Range-Counting Lower Bounds -/

/-- Surjective range-counting lower bound for deterministic partial-function query complexity:
$\log_2 |R| \le \mathsf{D}(f)$. -/
theorem logb_card_le_detComplexity {I R : Type*} [Finite I] [Fintype R]
    {D : Set (I → Bool)} {f : D → R} (hf : Function.Surjective f) :
    Real.logb 2 (Fintype.card R : ℝ) ≤ (detComplexity D f : ℝ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card R) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.logb_zero]; positivity
  · have : Nonempty R := Fintype.card_pos_iff.mp hpos
    have hpow : (Fintype.card R : ℝ) ≤ (2 : ℝ) ^ (detComplexity D f : ℝ) := by
      rw [Real.rpow_natCast, detComplexity_def]
      exact_mod_cast QueryComplexity.card_le_two_pow_detPartialQueryComplexity hf
    exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr hpow

/-- Surjective range-counting lower bound for bounded-error randomized partial-function query
complexity: $\frac{1}{2} \log_2 |R| \le \mathsf{R}(f)$. -/
theorem half_logb_card_le_randComplexity {I R : Type*} [Finite I] [Fintype R]
    {D : Set (I → Bool)} {f : D → R} (hf : Function.Surjective f) :
    (1 / 2 : ℝ) * Real.logb 2 (Fintype.card R : ℝ) ≤ (randComplexity D f : ℝ) := by
  let M := Fintype.card R
  let k := randComplexity D f
  change (1 / 2 : ℝ) * Real.logb 2 (M : ℝ) ≤ (k : ℝ)
  rcases lt_or_ge M 2 with hlt2 | hge2
  · interval_cases M <;> simp
  · have : Nonempty R := Fintype.card_pos_iff.mp (by omega)
    have hpow : (2 / 3 : ℝ) * (M : ℝ) ≤ (2 : ℝ) ^ k := by
      dsimp only [M, k]
      rw [randComplexity_def]
      exact QueryComplexity.two_thirds_mul_card_le_two_pow_randPartialQueryComplexity hf
    rcases eq_or_lt_of_le hge2 with hM2 | hge3
    · rw [← hM2]; simp only [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, ← hM2] at hpow
        norm_num at hpow
      have hk_cast : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    · have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hM_ge3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hge3
      have hsq : (M : ℝ) ≤ (2 : ℝ) ^ ((2 * k : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, pow_mul']
        have h1 : (M : ℝ) ≤ ((2 / 3 : ℝ) * (M : ℝ)) ^ 2 := by nlinarith
        have h2 : ((2 / 3 : ℝ) * (M : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hpow 2
        exact h1.trans h2
      have hlog : Real.logb 2 (M : ℝ) ≤ 2 * (k : ℝ) := by
        have h := (Real.logb_le_iff_le_rpow (by norm_num) hM_pos).mpr hsq
        push_cast at h
        exact h
      linarith

/-- Surjective range-counting lower bounds on $\mathsf{D}(f)$ and $\mathsf{R}(f)$ for partial
functions $f : D \to R$ on $D \subseteq \{0, 1\}^n$. -/
theorem lem_large_range_query_lower_bound {n : ℕ}
    (D : Set (Fin n → Bool)) {R : Type*} [Fintype R] (f : D → R) (hf : Function.Surjective f) :
    Real.logb 2 (Fintype.card R : ℝ) ≤ (detComplexity D f : ℝ) ∧
      (1 / 2 : ℝ) * Real.logb 2 (Fintype.card R : ℝ) ≤ (randComplexity D f : ℝ) :=
  ⟨logb_card_le_detComplexity hf, half_logb_card_le_randComplexity hf⟩

/-! ### Expected-Time Quantum Search (BBHT) and Adaptive Probability Sum -/

/-- Singleton output probabilities of an `AdaptiveQuantumAlg` over a finite output type sum to $1$.
-/
theorem adaptiveQuantumAlg_sum_prob_singleton {D G : Type*} [Fintype D] [Nonempty D] [Fintype G]
    (M : QuantumQuery.AdaptiveQuantumAlg D G) (x : D → Bool) :
    ∑ g : G, M.prob x {g} = 1 := by
  classical
  have hfin : ∀ s : Finset G, ∑ g ∈ s, M.prob x {g} = M.prob x (↑s : Set G) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [QuantumQuery.AdaptiveQuantumAlg.prob_empty]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, Finset.coe_insert, Set.insert_eq,
        QuantumQuery.AdaptiveQuantumAlg.prob_disjoint_add M x
          (Set.disjoint_singleton_left.mpr (by simpa using ha))]
  rw [hfin Finset.univ, Finset.coe_univ, QuantumQuery.AdaptiveQuantumAlg.prob_univ]

/-- Concrete BBHT expected-time quantum search specialization on `Fin n` for $x \neq 0^n$. -/
theorem bbht_fin_spec {n : ℕ} [NeZero n] {x : Fin n → Bool} (hx : x ≠ fun _ ↦ false) :
    (QuantumQuery.bbhtSearchAlg (D := Fin n)).prob x {i : Fin n | x i = true} = 1 ∧
      (QuantumQuery.bbhtSearchAlg (D := Fin n)).expectedQueries x ≤
        400 * Real.sqrt ((n : ℝ) / (hammingWeight x : ℝ)) := by
  have hk : 1 ≤ (Finset.univ.filter (fun i : Fin n ↦ x i = true)).card := by
    rw [← hammingWeight_def]
    exact hammingWeight_pos_iff.mpr hx
  simpa [Fintype.card_fin, ← hammingWeight_def] using QuantumQuery.bbhtSearchAlg_spec hk

/-- Uniform expected-time zero-error quantum search algorithm finding a $1$-index in any nonzero
$x \in \{0, 1\}^n$ using at most $400 \sqrt{n / |x|}$ queries in expectation. -/
theorem lem_bbht {n : ℕ} [NeZero n] :
    ∃ A : QuantumQuery.AdaptiveQuantumAlg (Fin n) (Fin n),
      ∀ x : Fin n → Bool, x ≠ (fun _ ↦ false) →
        A.prob x {i : Fin n | x i = true} = 1 ∧
          A.expectedQueries x ≤ 400 * Real.sqrt ((n : ℝ) / (hammingWeight x : ℝ)) :=
  ⟨QuantumQuery.bbhtSearchAlg (D := Fin n), fun _ hx ↦ bbht_fin_spec hx⟩

/-! ### Uniform-Seed Randomized Decision Trees and Combinators -/

private noncomputable def uniformPMF (Ω : Type*) [Fintype Ω] [Nonempty Ω] : PMF Ω :=
  PMF.ofFintype (fun _ ↦ (Fintype.card Ω : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)])

private lemma uniformPMF_apply {Ω : Type*} [Fintype Ω] [Nonempty Ω] (ω : Ω) :
    uniformPMF Ω ω = (Fintype.card Ω : ℝ≥0∞)⁻¹ :=
  PMF.ofFintype_apply _ ω

private lemma mem_support_uniformPMF {Ω : Type*} [Fintype Ω] [Nonempty Ω] (ω : Ω) :
    ω ∈ (uniformPMF Ω).support := by
  rw [PMF.mem_support_iff, uniformPMF_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Construct a randomized decision tree by drawing a uniform seed $\omega \in \Omega$ and
executing $\varphi(\omega)$. -/
noncomputable def uniformSeedRandDTree {I O Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (φ : Ω → QueryComplexity.DTree I Bool O) (B : ℕ)
    (hB : ∀ ω : Ω, (φ ω).depth ≤ B) : QueryComplexity.RandDTree I Bool O where
  dist := (uniformPMF Ω).map φ
  bddDepth := ⟨B, by
    rintro _ ⟨T, hT, rfl⟩
    rw [PMF.support_map] at hT
    rcases hT with ⟨ω, _, rfl⟩
    exact hB ω⟩

/-- Support characterization for `uniformSeedRandDTree`. -/
theorem mem_support_uniformSeedRandDTree {I O Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (φ : Ω → QueryComplexity.DTree I Bool O) (B : ℕ) (hB : ∀ ω : Ω, (φ ω).depth ≤ B)
    {T : QueryComplexity.DTree I Bool O} :
    T ∈ (uniformSeedRandDTree φ B hB).dist.support ↔ ∃ ω : Ω, φ ω = T := by
  rw [show (uniformSeedRandDTree φ B hB).dist = (uniformPMF Ω).map φ from rfl, PMF.support_map]
  exact ⟨fun ⟨ω, _, h⟩ ↦ ⟨ω, h⟩, fun ⟨ω, h⟩ ↦ ⟨ω, mem_support_uniformPMF ω, h⟩⟩

/-- Expected query cost of `uniformSeedRandDTree` equals the uniform average of tree path costs. -/
theorem expectedCost_uniformSeedRandDTree {I O Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (φ : Ω → QueryComplexity.DTree I Bool O) (B : ℕ) (hB : ∀ ω : Ω, (φ ω).depth ≤ B)
    (x : I → Bool) :
    (uniformSeedRandDTree φ B hB).expectedCost x =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, ((φ ω).cost x : ℝ) := by
  classical
  let μ := (uniformSeedRandDTree φ B hB).dist
  rw [QueryComplexity.RandDTree.expectedCost_def]
  change (∑' T, (μ T).toReal * (T.cost x : ℝ)) = _
  rw [tsum_eq_sum (s := Finset.univ.image φ) fun T hT ↦ by
    have hnot : T ∉ μ.support := fun hs ↦
      hT (Finset.mem_image.mpr (let ⟨ω, hω⟩ :=
        (mem_support_uniformSeedRandDTree φ B hB).mp hs; ⟨ω, Finset.mem_univ ω, hω⟩))
    simp [(μ.apply_eq_zero_iff T).mpr hnot]]
  have hμ_apply : ∀ T : QueryComplexity.DTree I Bool O,
      (μ T).toReal = ∑ ω : Ω, if T = φ ω then (Fintype.card Ω : ℝ)⁻¹ else 0 := fun T ↦ by
    have hmap : μ T = ∑ ω : Ω, if T = φ ω then (Fintype.card Ω : ℝ≥0∞)⁻¹ else 0 := by
      dsimp only [μ, uniformSeedRandDTree]
      rw [PMF.map_apply, tsum_fintype]
      exact Finset.sum_congr rfl fun ω _ ↦ by simp [uniformPMF_apply]
    rw [hmap, ENNReal.toReal_sum fun ω _ ↦ by split_ifs <;> simp]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    split_ifs
    · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    · simp
  simp_rw [hμ_apply, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Finset.sum_eq_single (φ ω)]
  · simp
  · intro T _ hne; simp [hne]
  · intro habs; exact absurd (Finset.mem_image_of_mem φ (Finset.mem_univ ω)) habs

/-- Sequential composition of deterministic decision trees: at each leaf `.leaf a` of `T`,
continue with `k a`. -/
def dtreeBind {I A O₁ O₂ : Type*} :
    QueryComplexity.DTree I A O₁ → (O₁ → QueryComplexity.DTree I A O₂) →
      QueryComplexity.DTree I A O₂
  | .leaf a, k => k a
  | .node i br, k => .node i fun b ↦ dtreeBind (br b) k

@[simp, grind =]
theorem eval_dtreeBind {I A O₁ O₂ : Type*} (T : QueryComplexity.DTree I A O₁)
    (k : O₁ → QueryComplexity.DTree I A O₂) (x : I → A) :
    (dtreeBind T k).eval x = (k (T.eval x)).eval x := by
  induction T with
  | leaf a => rfl
  | node i br ih => simp [dtreeBind, ih]

@[simp, grind =]
theorem cost_dtreeBind {I A O₁ O₂ : Type*} (T : QueryComplexity.DTree I A O₁)
    (k : O₁ → QueryComplexity.DTree I A O₂) (x : I → A) :
    (dtreeBind T k).cost x = T.cost x + (k (T.eval x)).cost x := by
  induction T with
  | leaf a => simp [dtreeBind]
  | node i br ih =>
    simp only [dtreeBind, QueryComplexity.DTree.cost_node, QueryComplexity.DTree.eval_node, ih]
    omega

/-- Pull back a deterministic decision tree along a query-domain map `u : I₁ → I₂`. -/
def dtreeComap {I₁ I₂ A O : Type*} (u : I₁ → I₂) :
    QueryComplexity.DTree I₁ A O → QueryComplexity.DTree I₂ A O
  | .leaf o => .leaf o
  | .node i br => .node (u i) fun b ↦ dtreeComap u (br b)

@[simp, grind =]
theorem eval_dtreeComap {I₁ I₂ A O : Type*} (u : I₁ → I₂) (T : QueryComplexity.DTree I₁ A O)
    (x : I₂ → A) : (dtreeComap u T).eval x = T.eval (x ∘ u) := by
  induction T with
  | leaf o => rfl
  | node i br ih => simp [dtreeComap, ih]

@[simp, grind =]
theorem cost_dtreeComap {I₁ I₂ A O : Type*} (u : I₁ → I₂) (T : QueryComplexity.DTree I₁ A O)
    (x : I₂ → A) : (dtreeComap u T).cost x = T.cost (x ∘ u) := by
  induction T with
  | leaf o => simp [dtreeComap]
  | node i br ih => simp [dtreeComap, ih]

@[simp, grind =]
theorem depth_dtreeComap {I₁ I₂ A O : Type*} [Fintype A] (u : I₁ → I₂)
    (T : QueryComplexity.DTree I₁ A O) : (dtreeComap u T).depth = T.depth := by
  induction T with
  | leaf o => simp [dtreeComap]
  | node i br ih => simp [dtreeComap, ih]

/-- Finitely-seeded family of deterministic Boolean decision trees, compiling canonically to a
`QueryComplexity.RandDTree` via `toRandDTree`. -/
structure FinitelySeededRandTree (I O : Type) where
  /-- Finite nonempty seed space indexing the deterministic decision-tree ensemble. -/
  Seed : Type
  /-- Finiteness of `Seed`. -/
  fintypeSeed : Fintype Seed
  /-- Nonemptiness of `Seed`. -/
  nonemptySeed : Nonempty Seed
  /-- Deterministic decision tree executed on seed `ω`. -/
  tree : Seed → QueryComplexity.DTree I Bool O

attribute [local instance] FinitelySeededRandTree.fintypeSeed
attribute [local instance] FinitelySeededRandTree.nonemptySeed

/-- Expected query cost of a `FinitelySeededRandTree` on input `x : I → Bool`. -/
noncomputable def FinitelySeededRandTree.expectedCost {I O : Type}
    (A : FinitelySeededRandTree I O) (x : I → Bool) : ℝ :=
  (Fintype.card A.Seed : ℝ)⁻¹ * ∑ ω : A.Seed, ((A.tree ω).cost x : ℝ)

theorem FinitelySeededRandTree.expectedCost_def {I O : Type}
    (A : FinitelySeededRandTree I O) (x : I → Bool) :
    A.expectedCost x = (Fintype.card A.Seed : ℝ)⁻¹ * ∑ ω : A.Seed, ((A.tree ω).cost x : ℝ) := by
  rfl

/-- Compile a `FinitelySeededRandTree` into a canonical `QueryComplexity.RandDTree`. -/
noncomputable def FinitelySeededRandTree.toRandDTree {I O : Type}
    (A : FinitelySeededRandTree I O) : QueryComplexity.RandDTree I Bool O :=
  uniformSeedRandDTree A.tree (Finset.univ.sup fun ω ↦ (A.tree ω).depth)
    fun ω ↦ Finset.le_sup (f := fun s ↦ (A.tree s).depth) (Finset.mem_univ ω)

/-- Support characterization for `FinitelySeededRandTree.toRandDTree`. -/
theorem FinitelySeededRandTree.mem_support_toRandDTree {I O : Type}
    (A : FinitelySeededRandTree I O) {T : QueryComplexity.DTree I Bool O} :
    T ∈ A.toRandDTree.dist.support ↔ ∃ ω : A.Seed, A.tree ω = T :=
  mem_support_uniformSeedRandDTree _ _ _

@[simp, grind =]
theorem FinitelySeededRandTree.expectedCost_toRandDTree {I O : Type}
    (A : FinitelySeededRandTree I O) (x : I → Bool) :
    A.toRandDTree.expectedCost x = A.expectedCost x :=
  expectedCost_uniformSeedRandDTree _ _ _ x

/-- Zero-query `FinitelySeededRandTree` returning a constant value `o : O`. -/
@[expose] def FinitelySeededRandTree.ret {I O : Type} (o : O) : FinitelySeededRandTree I O where
  Seed := PUnit
  fintypeSeed := inferInstance
  nonemptySeed := inferInstance
  tree _ := .leaf o

@[simp, grind =]
theorem FinitelySeededRandTree.eval_ret {I O : Type} (o : O) (ω : (ret (I := I) o).Seed)
    (x : I → Bool) : ((ret o).tree ω).eval x = o := by rfl

@[simp, grind =]
theorem FinitelySeededRandTree.expectedCost_ret {I O : Type} (o : O) (x : I → Bool) :
    (ret (I := I) o).expectedCost x = 0 := by
  simp [expectedCost, ret]

/-- Uniformly sample an index in `Fin m` (`m ≥ 1`) using $0$ queries. -/
@[expose] def FinitelySeededRandTree.coinFlip (I : Type) (m : ℕ) [NeZero m] :
    FinitelySeededRandTree I (Fin m) where
  Seed := Fin m
  fintypeSeed := inferInstance
  nonemptySeed := inferInstance
  tree j := .leaf j

@[simp, grind =]
theorem FinitelySeededRandTree.expectedCost_coinFlip (I : Type) (m : ℕ) [NeZero m]
    (x : I → Bool) : (coinFlip I m).expectedCost x = 0 := by
  simp [expectedCost, coinFlip]

/-- Deterministic $1$-query `FinitelySeededRandTree` reading coordinate `i : I`. -/
@[expose] def FinitelySeededRandTree.queryBit {I : Type} (i : I) :
    FinitelySeededRandTree I Bool where
  Seed := PUnit
  fintypeSeed := inferInstance
  nonemptySeed := inferInstance
  tree _ := .node i QueryComplexity.DTree.leaf

@[simp, grind =]
theorem FinitelySeededRandTree.eval_queryBit {I : Type} (i : I) (ω : (queryBit i).Seed)
    (x : I → Bool) : ((queryBit i).tree ω).eval x = x i := by rfl

@[simp, grind =]
theorem FinitelySeededRandTree.expectedCost_queryBit {I : Type} (i : I) (x : I → Bool) :
    (queryBit i).expectedCost x = 1 := by
  rw [expectedCost_def]
  change (Fintype.card PUnit : ℝ)⁻¹ * ∑ _ : PUnit,
    (((QueryComplexity.DTree.node i QueryComplexity.DTree.leaf).cost x : ℕ) : ℝ) = 1
  simp

/-- Post-compose outputs of a `FinitelySeededRandTree` by `g : O₁ → O₂`. -/
@[expose] def FinitelySeededRandTree.map {I O₁ O₂ : Type} (g : O₁ → O₂)
    (A : FinitelySeededRandTree I O₁) : FinitelySeededRandTree I O₂ where
  Seed := A.Seed
  fintypeSeed := A.fintypeSeed
  nonemptySeed := A.nonemptySeed
  tree ω := dtreeBind (A.tree ω) (fun a ↦ .leaf (g a))

@[simp, grind =]
theorem FinitelySeededRandTree.eval_map {I O₁ O₂ : Type} (g : O₁ → O₂)
    (A : FinitelySeededRandTree I O₁) (ω : (A.map g).Seed) (x : I → Bool) :
    ((A.map g).tree ω).eval x = g ((A.tree ω).eval x) := by
  simp [map]

@[simp, grind =]
theorem FinitelySeededRandTree.expectedCost_map {I O₁ O₂ : Type} (g : O₁ → O₂)
    (A : FinitelySeededRandTree I O₁) (x : I → Bool) :
    (A.map g).expectedCost x = A.expectedCost x := by
  change (Fintype.card A.Seed : ℝ)⁻¹ *
      ∑ ω : A.Seed, ((dtreeBind (A.tree ω) fun a ↦ .leaf (g a)).cost x : ℝ) =
    (Fintype.card A.Seed : ℝ)⁻¹ * ∑ ω : A.Seed, ((A.tree ω).cost x : ℝ)
  simp

/-- Pull back query coordinates of a `FinitelySeededRandTree` along `u : I₁ → I₂`. -/
@[expose] def FinitelySeededRandTree.comap {I₁ I₂ O : Type} (u : I₁ → I₂)
    (A : FinitelySeededRandTree I₁ O) : FinitelySeededRandTree I₂ O where
  Seed := A.Seed
  fintypeSeed := A.fintypeSeed
  nonemptySeed := A.nonemptySeed
  tree ω := dtreeComap u (A.tree ω)

@[simp, grind =]
theorem FinitelySeededRandTree.eval_comap {I₁ I₂ O : Type} (u : I₁ → I₂)
    (A : FinitelySeededRandTree I₁ O) (ω : (A.comap u).Seed) (x : I₂ → Bool) :
    ((A.comap u).tree ω).eval x = (A.tree ω).eval (x ∘ u) := by
  simp [comap]

@[simp, grind =]
theorem FinitelySeededRandTree.expectedCost_comap {I₁ I₂ O : Type} (u : I₁ → I₂)
    (A : FinitelySeededRandTree I₁ O) (x : I₂ → Bool) :
    (A.comap u).expectedCost x = A.expectedCost (x ∘ u) := by
  change (Fintype.card A.Seed : ℝ)⁻¹ * ∑ ω : A.Seed, ((dtreeComap u (A.tree ω)).cost x : ℝ) =
    (Fintype.card A.Seed : ℝ)⁻¹ * ∑ ω : A.Seed, ((A.tree ω).cost (x ∘ u) : ℝ)
  simp

/-- Sequentially compose `A : FinitelySeededRandTree I G₁` (over a finite intermediate type `G₁`)
with `K : G₁ → FinitelySeededRandTree I G₂`. -/
@[expose] def FinitelySeededRandTree.bind {I G₁ G₂ : Type} [Fintype G₁] [DecidableEq G₁]
    (A : FinitelySeededRandTree I G₁) (K : G₁ → FinitelySeededRandTree I G₂) :
    FinitelySeededRandTree I G₂ where
  Seed := A.Seed × ((g : G₁) → (K g).Seed)
  fintypeSeed := inferInstance
  nonemptySeed := inferInstance
  tree p := dtreeBind (A.tree p.1) (fun g ↦ (K g).tree (p.2 g))

@[simp, grind =]
theorem FinitelySeededRandTree.eval_bind {I G₁ G₂ : Type} [Fintype G₁] [DecidableEq G₁]
    (A : FinitelySeededRandTree I G₁) (K : G₁ → FinitelySeededRandTree I G₂)
    (p : (A.bind K).Seed) (x : I → Bool) :
    ((A.bind K).tree p).eval x =
      ((K ((A.tree p.1).eval x)).tree (p.2 ((A.tree p.1).eval x))).eval x := by
  simp [bind]

/-- Propagate zero-error output specifications across `FinitelySeededRandTree.bind`. -/
theorem FinitelySeededRandTree.allEval_bind {I G₁ G₂ : Type} [Fintype G₁] [DecidableEq G₁]
    {A : FinitelySeededRandTree I G₁} {K : G₁ → FinitelySeededRandTree I G₂}
    {P : G₁ → Prop} {Q : G₂ → Prop} {x : I → Bool}
    (hA : ∀ ω : A.Seed, P ((A.tree ω).eval x))
    (hK : ∀ g : G₁, P g → ∀ s : (K g).Seed, Q (((K g).tree s).eval x)) :
    ∀ p : (A.bind K).Seed, Q (((A.bind K).tree p).eval x) := fun p ↦ by
  rw [eval_bind]
  exact hK _ (hA p.1) _

/-- Expected query cost of `A.bind K` decomposes into `A.expectedCost x` plus the seed-averaged
expected query cost of the continuation. -/
theorem FinitelySeededRandTree.expectedCost_bind {I G₁ G₂ : Type} [Fintype G₁] [DecidableEq G₁]
    (A : FinitelySeededRandTree I G₁) (K : G₁ → FinitelySeededRandTree I G₂) (x : I → Bool) :
    (A.bind K).expectedCost x =
      A.expectedCost x +
        (Fintype.card A.Seed : ℝ)⁻¹ * ∑ ω : A.Seed, (K ((A.tree ω).eval x)).expectedCost x := by
  let Φ := (g : G₁) → (K g).Seed
  have hcardΦ_pos : (0 : ℝ) < (Fintype.card Φ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinner : ∀ g₀ : G₁,
      (Fintype.card Φ : ℝ)⁻¹ * (∑ f : Φ, (((K g₀).tree (f g₀)).cost x : ℝ)) =
        (K g₀).expectedCost x := fun g₀ ↦ by
    let e : ((K g₀).Seed × ((g : {g : G₁ // g ≠ g₀}) → (K g.1).Seed)) ≃ Φ :=
      (Equiv.piSplitAt g₀ (fun g ↦ (K g).Seed)).symm
    have hcard_split : (Fintype.card Φ : ℝ) =
        (Fintype.card (K g₀).Seed : ℝ) *
          (Fintype.card ((g : {g : G₁ // g ≠ g₀}) → (K g.1).Seed) : ℝ) := by
      exact_mod_cast (Fintype.card_congr e).symm.trans (Fintype.card_prod _ _)
    have hR_pos : (0 : ℝ) < (Fintype.card ((g : {g : G₁ // g ≠ g₀}) → (K g.1).Seed) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have heval : ∀ (s : (K g₀).Seed) (r : (g : {g : G₁ // g ≠ g₀}) → (K g.1).Seed),
        e (s, r) g₀ = s := fun s r ↦ by
      simp [e, Equiv.piSplitAt]
    simp_rw [heval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, hcard_split, mul_inv, expectedCost_def]
    field_simp [hR_pos.ne']
  rw [expectedCost_def]
  change (Fintype.card (A.Seed × Φ) : ℝ)⁻¹ *
      (∑ p : A.Seed × Φ, ((dtreeBind (A.tree p.1) fun g ↦ (K g).tree (p.2 g)).cost x : ℝ)) = _
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type]
  simp only [cost_dtreeBind, Nat.cast_add, Finset.sum_add_distrib]
  have h1 : ∀ ω : A.Seed,
      (∑ _f : Φ, ((A.tree ω).cost x : ℝ)) = (Fintype.card Φ : ℝ) * ((A.tree ω).cost x : ℝ) :=
    fun ω ↦ by simp [Φ]
  simp_rw [h1, ← Finset.mul_sum]
  rw [mul_add]
  have hleft : ((Fintype.card A.Seed : ℝ)⁻¹ * (Fintype.card Φ : ℝ)⁻¹) *
      ((Fintype.card Φ : ℝ) * ∑ ω : A.Seed, ((A.tree ω).cost x : ℝ)) = A.expectedCost x := by
    rw [expectedCost_def]
    field_simp [hcardΦ_pos.ne']
  rw [hleft]
  congr 1
  rw [mul_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun ω _ ↦ hinner ((A.tree ω).eval x)

/-- Expected query cost of sampling `j : Fin m` uniformly and executing `K j`. -/
theorem FinitelySeededRandTree.expectedCost_coinFlip_bind {I G : Type} (m : ℕ) [NeZero m]
    (K : Fin m → FinitelySeededRandTree I G) (x : I → Bool) :
    ((coinFlip I m).bind K).expectedCost x =
      (m : ℝ)⁻¹ * ∑ j : Fin m, (K j).expectedCost x := by
  rw [expectedCost_bind, expectedCost_coinFlip, zero_add]
  change (Fintype.card (Fin m) : ℝ)⁻¹ * ∑ j : Fin m, (K j).expectedCost x = _
  simp

/-- Deterministically read a vector of `m` coordinates `u : Fin m → I` using `m` queries. -/
@[expose] def FinitelySeededRandTree.queryVec {I : Type} :
    {m : ℕ} → (Fin m → I) → FinitelySeededRandTree I (Fin m → Bool)
  | 0, _ => ret Fin.elim0
  | _ + 1, u =>
      (queryBit (u 0)).bind fun b₀ ↦
        (queryVec (fun j ↦ u j.succ)).map (Fin.cons (α := fun _ ↦ Bool) b₀)

/-- Every seed of `queryVec u` evaluates to `fun j ↦ x (u j)`. -/
theorem FinitelySeededRandTree.eval_queryVec {I : Type} {m : ℕ} (u : Fin m → I)
    (x : I → Bool) :
    ∀ ω : (queryVec u).Seed, ((queryVec u).tree ω).eval x = fun j ↦ x (u j) := by
  induction m with
  | zero =>
    intro _; ext j; exact j.elim0
  | succ k ih =>
    dsimp only [queryVec]
    refine allEval_bind
      (K := fun b₀ ↦ (queryVec (fun j ↦ u j.succ)).map (Fin.cons (α := fun _ ↦ Bool) b₀))
      (P := fun b₀ ↦ b₀ = x (u 0))
      (Q := fun v ↦ v = fun j ↦ x (u j))
      (fun ω ↦ eval_queryBit (u 0) ω x) (fun b₀ hb₀ s ↦ ?_)
    rw [eval_map, ih (fun j ↦ u j.succ) s, hb₀]
    ext j; exact Fin.cases rfl (fun _ ↦ rfl) j

@[simp, grind =]
theorem FinitelySeededRandTree.expectedCost_queryVec {I : Type} {m : ℕ} (u : Fin m → I)
    (x : I → Bool) : (queryVec u).expectedCost x = m := by
  induction m with
  | zero => dsimp only [queryVec]; simp
  | succ k ih =>
    dsimp only [queryVec]
    rw [expectedCost_bind, expectedCost_queryBit]
    have hconst : ∀ ω : (queryBit (u 0)).Seed,
        ((queryVec fun j ↦ u j.succ).map
          (Fin.cons (α := fun _ ↦ Bool) (((queryBit (u 0)).tree ω).eval x))).expectedCost x =
        (k : ℝ) := fun _ ↦ by
      rw [expectedCost_map, ih]
    simp_rw [hconst]
    have hcard1 : Fintype.card (queryBit (u 0)).Seed = 1 := Fintype.card_punit
    simp only [Finset.sum_const, Finset.card_univ, hcard1, Nat.cast_one, inv_one, one_smul,
      one_mul, Nat.cast_add]
    ring

/-! ### Classical Expected-Time Random Sampling Subroutine -/

private def scanList {n : ℕ} (dflt : Fin n) :
    List (Fin n) → QueryComplexity.DTree (Fin n) Bool (Fin n)
  | [] => .leaf dflt
  | i :: rest => .node i fun b ↦ if b then .leaf i else scanList dflt rest

private lemma depth_scanList_le {n : ℕ} (dflt : Fin n) :
    ∀ l : List (Fin n), (scanList dflt l).depth ≤ l.length
  | [] => by simp [scanList]
  | i :: rest => by
    rw [scanList, QueryComplexity.DTree.depth_node, List.length_cons]
    have hsup : (Finset.univ.sup fun b : Bool ↦
        (if b then QueryComplexity.DTree.leaf i else scanList dflt rest).depth) ≤ rest.length := by
      refine Finset.sup_le fun b _ ↦ ?_
      cases b <;> simp [depth_scanList_le dflt rest]
    omega

private lemma eval_scanList_true {n : ℕ} (dflt : Fin n) {x : Fin n → Bool} :
    ∀ {l : List (Fin n)}, (∃ i ∈ l, x i = true) → x ((scanList dflt l).eval x) = true
  | [], ⟨_, hmem, _⟩ => nomatch hmem
  | i :: rest, hex => by
    rw [scanList, QueryComplexity.DTree.eval_node]
    cases hxi : x i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hex with ⟨j, hj, hxj⟩
      rcases List.mem_cons.mp hj with rfl | hj_rest
      · simp [hxi] at hxj
      · exact eval_scanList_true dflt ⟨j, hj_rest, hxj⟩
    · simp [hxi]

private def probeThenFallback {n : ℕ} (dflt : Fin n) :
    (m : ℕ) → (Fin m → Fin n) → QueryComplexity.DTree (Fin n) Bool (Fin n)
  | 0, _ => scanList dflt (List.finRange n)
  | m + 1, s => .node (s 0) fun b ↦
      if b then .leaf (s 0) else probeThenFallback dflt m (fun t ↦ s t.succ)

private lemma depth_probeThenFallback_le {n : ℕ} (dflt : Fin n) :
    ∀ (m : ℕ) (s : Fin m → Fin n), (probeThenFallback dflt m s).depth ≤ m + n
  | 0, _ => by
    simpa [probeThenFallback] using depth_scanList_le dflt (List.finRange n)
  | m + 1, s => by
    rw [probeThenFallback, QueryComplexity.DTree.depth_node]
    have hsup : (Finset.univ.sup fun b : Bool ↦
        (if b then QueryComplexity.DTree.leaf (s 0)
          else probeThenFallback dflt m (fun t ↦ s t.succ)).depth) ≤ m + n := by
      refine Finset.sup_le fun b _ ↦ ?_
      cases b <;> simp [depth_probeThenFallback_le dflt m]
    omega

private lemma eval_probeThenFallback_true {n : ℕ} (dflt : Fin n) {x : Fin n → Bool}
    (hx : x ≠ fun _ ↦ false) :
    ∀ (m : ℕ) (s : Fin m → Fin n), x ((probeThenFallback dflt m s).eval x) = true
  | 0, _ => by
    have hpos := hammingWeight_pos_iff.mpr hx
    rw [hammingWeight_def] at hpos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact eval_scanList_true dflt ⟨i, List.mem_finRange i, (Finset.mem_filter.mp hi).2⟩
  | m + 1, s => by
    rw [probeThenFallback, QueryComplexity.DTree.eval_node]
    cases hxs : x (s 0)
    · simp [eval_probeThenFallback_true dflt hx m]
    · simp [hxs]

private lemma avg_cost_probeThenFallback_le {n : ℕ} [NeZero n] (dflt : Fin n)
    {x : Fin n → Bool} (hx : x ≠ fun _ ↦ false) (m : ℕ) :
    ((n : ℝ) ^ m)⁻¹ * (∑ s : Fin m → Fin n, ((probeThenFallback dflt m s).cost x : ℝ)) ≤
      (n : ℝ) / (hammingWeight x : ℝ) +
        (1 - (hammingWeight x : ℝ) / (n : ℝ)) ^ m * (n : ℝ) := by
  let k := hammingWeight x
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (hammingWeight_pos_iff.mpr hx)
  have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hammingWeight_le x
  have hq_nonneg : 0 ≤ 1 - (k : ℝ) / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn_pos]; exact hk_le
  induction m with
  | zero =>
    simp only [pow_zero, inv_one, one_mul, Finset.univ_unique, Finset.sum_singleton]
    have hcost : (probeThenFallback dflt 0 default).cost x ≤ n :=
      ((scanList dflt (List.finRange n)).cost_le_depth x).trans
        ((depth_scanList_le dflt (List.finRange n)).trans_eq List.length_finRange)
    have hcast : ((probeThenFallback dflt 0 default).cost x : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hcost
    have hdiv : 0 ≤ (n : ℝ) / (hammingWeight x : ℝ) := div_nonneg hn_pos.le hk_pos.le
    exact hcast.trans (by linarith)
  | succ m ih =>
    have hsplit : (∑ s : Fin (m + 1) → Fin n, ((probeThenFallback dflt (m + 1) s).cost x : ℝ)) =
        (n : ℝ) ^ (m + 1) + ((n : ℝ) - (k : ℝ)) *
          ∑ s' : Fin m → Fin n, ((probeThenFallback dflt m s').cost x : ℝ) := by
      let e : (Fin n × (Fin m → Fin n)) ≃ (Fin (m + 1) → Fin n) :=
        Fin.consEquiv fun _ ↦ Fin n
      rw [← Equiv.sum_comp e]
      simp only [Fintype.sum_prod_type]
      have hterm : ∀ (i : Fin n) (s' : Fin m → Fin n),
          ((probeThenFallback dflt (m + 1) (e (i, s'))).cost x : ℝ) =
            1 + (if x i = true then 0 else ((probeThenFallback dflt m s').cost x : ℝ)) := by
        intro i s'
        have he0 : e (i, s') 0 = i := by simp [e]
        have hes : (fun t : Fin m ↦ e (i, s') t.succ) = s' := by ext t; simp [e]
        rw [probeThenFallback, QueryComplexity.DTree.cost_node, he0, hes]
        cases hxi : x i <;> simp [Nat.cast_add]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hconst : (∑ _i : Fin n, ∑ _s' : Fin m → Fin n, (1 : ℝ)) = (n : ℝ) ^ (m + 1) := by
        simp [pow_succ']
      let S_m := ∑ s' : Fin m → Fin n, ((probeThenFallback dflt m s').cost x : ℝ)
      have hrest : (∑ i : Fin n, ∑ s' : Fin m → Fin n,
            if x i = true then (0 : ℝ) else ((probeThenFallback dflt m s').cost x : ℝ)) =
          ((n : ℝ) - (k : ℝ)) * S_m := by
        have hinner : ∀ i : Fin n,
            (∑ s' : Fin m → Fin n,
              if x i = true then (0 : ℝ) else ((probeThenFallback dflt m s').cost x : ℝ)) =
              (if x i = true then (0 : ℝ) else 1) * S_m := fun i ↦ by
          cases x i <;> simp [S_m]
        simp_rw [hinner, ← Finset.sum_mul]
        congr 1
        have hcard : (∑ i : Fin n, if x i = true then (1 : ℝ) else 0) +
            (∑ i : Fin n, if x i = true then (0 : ℝ) else 1) = (n : ℝ) := by
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ i : Fin n,
              (if x i = true then (1 : ℝ) else 0) + (if x i = true then 0 else 1) = 1 :=
            fun i ↦ by cases x i <;> norm_num
          simp [h1]
        have htrue : (∑ i : Fin n, if x i = true then (1 : ℝ) else 0) = (k : ℝ) := by
          simp [k, hammingWeight_def]
        linarith
      rw [hconst, hrest]
    have hrec : ((n : ℝ) ^ (m + 1))⁻¹ *
          (∑ s : Fin (m + 1) → Fin n, ((probeThenFallback dflt (m + 1) s).cost x : ℝ)) =
        1 + (1 - (k : ℝ) / (n : ℝ)) *
          (((n : ℝ) ^ m)⁻¹ * ∑ s' : Fin m → Fin n, ((probeThenFallback dflt m s').cost x : ℝ)) := by
      rw [hsplit, pow_succ']
      field_simp
    rw [hrec]
    have hstep := mul_le_mul_of_nonneg_left ih hq_nonneg
    have hfp : 1 + (1 - (k : ℝ) / (n : ℝ)) * ((n : ℝ) / (k : ℝ)) = (n : ℝ) / (k : ℝ) := by
      field_simp
      ring
    calc 1 + (1 - (k : ℝ) / (n : ℝ)) *
          (((n : ℝ) ^ m)⁻¹ * ∑ s' : Fin m → Fin n, ((probeThenFallback dflt m s').cost x : ℝ))
        ≤ 1 + (1 - (k : ℝ) / (n : ℝ)) *
            ((n : ℝ) / (k : ℝ) + (1 - (k : ℝ) / (n : ℝ)) ^ m * (n : ℝ)) := by
          dsimp only [k] at hstep ⊢; linarith
      _ = (1 + (1 - (k : ℝ) / (n : ℝ)) * ((n : ℝ) / (k : ℝ))) +
            (1 - (k : ℝ) / (n : ℝ)) ^ (m + 1) * (n : ℝ) := by rw [pow_succ']; ring
      _ = (n : ℝ) / (k : ℝ) + (1 - (k : ℝ) / (n : ℝ)) ^ (m + 1) * (n : ℝ) := by rw [hfp]

/-- Finitely-seeded classical random-sampling tree finding a $1$-index in any nonzero
$x \in \{0, 1\}^n$ in $O(n / |x|)$ expected queries. -/
def classicalSampleSeeded (n : ℕ) [NeZero n] : FinitelySeededRandTree (Fin n) (Fin n) where
  Seed := Fin n → Fin n
  fintypeSeed := inferInstance
  nonemptySeed := inferInstance
  tree := probeThenFallback ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ n

/-- Canonical classical random-sampling `RandDTree` finding a $1$-index in $x \in \{0, 1\}^n$
($n \ge 1$) with zero error and at most $2 n / |x|$ expected queries. -/
noncomputable def classicalSampleAlg (n : ℕ) [NeZero n] :
    QueryComplexity.RandDTree (Fin n) Bool (Fin n) :=
  (classicalSampleSeeded n).toRandDTree

/-- Correctness and $2 n / |x|$ expected-cost bound for `classicalSampleSeeded`. -/
theorem classicalSampleSeeded_spec {n : ℕ} [NeZero n] {x : Fin n → Bool}
    (hx : x ≠ fun _ ↦ false) :
    (∀ ω : (classicalSampleSeeded n).Seed, x (((classicalSampleSeeded n).tree ω).eval x) = true) ∧
      (classicalSampleSeeded n).expectedCost x ≤ 2 * ((n : ℝ) / (hammingWeight x : ℝ)) := by
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  refine ⟨fun s ↦ eval_probeThenFallback_true i₀ hx n s, ?_⟩
  change (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
      (∑ s : Fin n → Fin n, ((probeThenFallback i₀ n s).cost x : ℝ)) ≤ _
  have hcard : (Fintype.card (Fin n → Fin n) : ℝ) = (n : ℝ) ^ n := by simp
  rw [hcard]
  have havg := avg_cost_probeThenFallback_le i₀ hx n
  let k := hammingWeight x
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (hammingWeight_pos_iff.mpr hx)
  have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hammingWeight_le x
  let t : ℝ := (k : ℝ) / (n : ℝ)
  have ht0 : 0 ≤ t := div_nonneg hk_pos.le hn_pos.le
  have ht1 : t ≤ 1 := (div_le_one hn_pos).mpr hk_le
  have h1pt_pos : 0 < 1 + t := by linarith
  have hle_inv : 1 - t ≤ (1 + t)⁻¹ := by
    have hmul : (1 - t) * (1 + t) ≤ 1 := by nlinarith [sq_nonneg t]
    calc 1 - t = ((1 - t) * (1 + t)) * (1 + t)⁻¹ := by field_simp [h1pt_pos.ne']
      _ ≤ 1 * (1 + t)⁻¹ := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr h1pt_pos.le)
      _ = (1 + t)⁻¹ := one_mul _
  have hpow_le : (1 - t) ^ n ≤ ((1 + t) ^ n)⁻¹ :=
    (pow_le_pow_left₀ (by linarith) hle_inv n).trans_eq (inv_pow (1 + t) n)
  have hbern : 1 + (k : ℝ) ≤ (1 + t) ^ n := by
    have hb := one_add_mul_le_pow (by linarith : -2 ≤ t) n
    have hnt : (n : ℝ) * t = (k : ℝ) := by dsimp [t]; field_simp
    linarith
  have hqn_le : (1 - t) ^ n ≤ (k : ℝ)⁻¹ :=
    hpow_le.trans (inv_anti₀ hk_pos (by linarith))
  have htail : (1 - t) ^ n * (n : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    calc (1 - t) ^ n * (n : ℝ) ≤ (k : ℝ)⁻¹ * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hqn_le hn_pos.le
      _ = (n : ℝ) / (k : ℝ) := by rw [div_eq_mul_inv, mul_comm]
  dsimp only [k] at htail
  linarith

/-- Correctness and $2 n / |x|$ expected-cost bound for `classicalSampleAlg`. -/
theorem classicalSampleAlg_spec {n : ℕ} [NeZero n] {x : Fin n → Bool}
    (hx : x ≠ fun _ ↦ false) :
    (∀ T ∈ (classicalSampleAlg n).dist.support, x (T.eval x) = true) ∧
      (classicalSampleAlg n).expectedCost x ≤ 2 * ((n : ℝ) / (hammingWeight x : ℝ)) := by
  obtain ⟨hcorr, hexp⟩ := classicalSampleSeeded_spec hx
  refine ⟨fun T hT ↦ ?_, ?_⟩
  · obtain ⟨ω, rfl⟩ := (FinitelySeededRandTree.mem_support_toRandDTree _).mp hT
    exact hcorr ω
  · simpa [classicalSampleAlg] using hexp

/-- Uniform expected-time zero-error randomized query algorithm finding a $1$-index in any nonzero
$x \in \{0, 1\}^n$ using at most $2 n / |x|$ queries in expectation. -/
theorem lem_sample {n : ℕ} [NeZero n] :
    ∃ A : QueryComplexity.RandDTree (Fin n) Bool (Fin n),
      ∀ x : Fin n → Bool, x ≠ (fun _ ↦ false) →
        (∀ T ∈ A.dist.support, x (T.eval x) = true) ∧
          A.expectedCost x ≤ 2 * ((n : ℝ) / (hammingWeight x : ℝ)) :=
  ⟨classicalSampleAlg n, fun _ hx ↦ classicalSampleAlg_spec hx⟩

/-! ### Monotone Bitstring Comparison Subroutines -/

/-- Valid output `(b, i)` for comparing two distinct entrywise-comparable bitstrings
$x, y \in \{0, 1\}^n$: either `b = true` with $x \le y$, $x_i = 0$, $y_i = 1$, or `b = false` with
$y \le x$, $x_i = 1$, $y_i = 0$. -/
def ValidMonotoneComparison {n : ℕ} (x y : Fin n → Bool) (out : Bool × Fin n) : Prop :=
  (out.1 = true ∧ (∀ j : Fin n, x j ≤ y j) ∧ x out.2 = false ∧ y out.2 = true) ∨
    (out.1 = false ∧ (∀ j : Fin n, y j ≤ x j) ∧ x out.2 = true ∧ y out.2 = false)

theorem validMonotoneComparison_def {n : ℕ} (x y : Fin n → Bool) (out : Bool × Fin n) :
    ValidMonotoneComparison x y out =
      ((out.1 = true ∧ (∀ j : Fin n, x j ≤ y j) ∧ x out.2 = false ∧ y out.2 = true) ∨
        (out.1 = false ∧ (∀ j : Fin n, y j ≤ x j) ∧ x out.2 = true ∧ y out.2 = false)) := by rfl

private lemma validMonotoneComparison_of_xor_true {n : ℕ} {x y : Fin n → Bool}
    (hcmp : (∀ j : Fin n, x j ≤ y j) ∨ (∀ j : Fin n, y j ≤ x j)) {i : Fin n}
    (hxor : xor (x i) (y i) = true) :
    ValidMonotoneComparison x y (!x i, i) := by
  cases hxi : x i <;> cases hyi : y i
  · simp [hxi, hyi] at hxor
  · refine Or.inl ⟨by simp, ?_, hxi, hyi⟩
    rcases hcmp with hle | hge
    · exact hle
    · have hbad := hge i; rw [hxi, hyi] at hbad; exact absurd hbad (by decide)
  · refine Or.inr ⟨by simp, ?_, hxi, hyi⟩
    rcases hcmp with hle | hge
    · have hbad := hle i; rw [hxi, hyi] at hbad; exact absurd hbad (by decide)
    · exact hge
  · simp [hxi, hyi] at hxor

private lemma one_le_sqrt_div_hammingWeight {n : ℕ} {z : Fin n → Bool}
    (hz : 0 < hammingWeight z) :
    1 ≤ Real.sqrt ((n : ℝ) / (hammingWeight z : ℝ)) := by
  have hk_pos : (0 : ℝ) < (hammingWeight z : ℝ) := Nat.cast_pos.mpr hz
  have hk_le : (hammingWeight z : ℝ) ≤ (n : ℝ) := by exact_mod_cast hammingWeight_le z
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt ((one_le_div hk_pos).mpr hk_le)

/-- Expected-time adaptive quantum algorithm comparing two entrywise-comparable distinct bitstrings
$x, y \in \{0, 1\}^n$ via simulated XOR search (`bbhtSearchAlg`) followed by one bit query. -/
noncomputable def quantumMonotoneCompareAlg (n : ℕ) [NeZero n] :
    QuantumQuery.AdaptiveQuantumAlg (Fin n ⊕ Fin n) (Bool × Fin n) :=
  ((QuantumQuery.bbhtSearchAlg (D := Fin n)).simulateXor Sum.inl Sum.inr).bind fun i ↦
    (QuantumQuery.AdaptiveQuantumAlg.queryBit (Sum.inl i)).map fun b ↦ (!b, i)

/-- Specification of `quantumMonotoneCompareAlg`: outputs a valid comparison witness with
probability $1$ using at most $801 \sqrt{n / |x \oplus y|}$ expected queries. -/
theorem quantumMonotoneCompareAlg_spec {n : ℕ} [NeZero n] {x y : Fin n → Bool}
    (hne : x ≠ y) (hcmp : (∀ j : Fin n, x j ≤ y j) ∨ (∀ j : Fin n, y j ≤ x j)) :
    (quantumMonotoneCompareAlg n).prob (Sum.elim x y)
        {out | ValidMonotoneComparison x y out} = 1 ∧
      (quantumMonotoneCompareAlg n).expectedQueries (Sum.elim x y) ≤
        801 * Real.sqrt ((n : ℝ) / (hammingWeight (bitXor x y) : ℝ)) := by
  let M₀ := (QuantumQuery.bbhtSearchAlg (D := Fin n)).simulateXor
    (Sum.inl : Fin n → Fin n ⊕ Fin n) Sum.inr
  let K (i : Fin n) : QuantumQuery.AdaptiveQuantumAlg (Fin n ⊕ Fin n) (Bool × Fin n) :=
    (QuantumQuery.AdaptiveQuantumAlg.queryBit (Sum.inl i)).map fun b ↦ (!b, i)
  have hxynz : bitXor x y ≠ fun _ ↦ false :=
    hammingWeight_pos_iff.mp (hammingWeight_bitXor_pos_iff.mpr hne)
  have hbbht := bbht_fin_spec hxynz
  have hfun : (fun i : Fin n ↦ xor (Sum.elim x y (Sum.inl i)) (Sum.elim x y (Sum.inr i))) =
      bitXor x y := by
    ext i; simp [bitXor_apply]
  have hM₀_prob : M₀.prob (Sum.elim x y) {i : Fin n | bitXor x y i = true} = 1 := by
    rw [QuantumQuery.AdaptiveQuantumAlg.prob_simulateXor, hfun]
    exact hbbht.1
  have hM₀_exp : M₀.expectedQueries (Sum.elim x y) ≤
      800 * Real.sqrt ((n : ℝ) / (hammingWeight (bitXor x y) : ℝ)) := by
    rw [QuantumQuery.AdaptiveQuantumAlg.expectedQueries_simulateXor, hfun]
    linarith [hbbht.2]
  have hK_prob : ∀ i : Fin n, bitXor x y i = true →
      (K i).prob (Sum.elim x y) {out | ValidMonotoneComparison x y out} = 1 := fun i hi ↦ by
    dsimp only [K]
    rw [QuantumQuery.AdaptiveQuantumAlg.prob_map]
    have hmem : x i ∈ (fun b : Bool ↦ (!b, i)) ⁻¹' {out | ValidMonotoneComparison x y out} :=
      validMonotoneComparison_of_xor_true hcmp (by rwa [← bitXor_apply])
    have hself := QuantumQuery.AdaptiveQuantumAlg.prob_queryBit_self (Sum.inl i) (Sum.elim x y)
    simp only [Sum.elim_inl] at hself
    exact le_antisymm (QuantumQuery.AdaptiveQuantumAlg.prob_le_one _ _ _)
      (hself.symm.trans_le
        (QuantumQuery.AdaptiveQuantumAlg.prob_mono _ _ (Set.singleton_subset_iff.mpr hmem)))
  have hK_exp : ∀ i : Fin n, (K i).expectedQueries (Sum.elim x y) ≤ 1 := fun i ↦ by
    simp [K, QuantumQuery.AdaptiveQuantumAlg.expectedQueries_queryBit]
  refine ⟨?_, ?_⟩
  · change (M₀.bind K).prob (Sum.elim x y) _ = 1
    rw [QuantumQuery.AdaptiveQuantumAlg.prob_bind]
    have hcompl0 : ∀ i : Fin n, ¬ bitXor x y i = true → M₀.prob (Sum.elim x y) {i} = 0 :=
      fun i hi ↦ by
        have hsub : ({i} : Set (Fin n)) ⊆ {j : Fin n | bitXor x y j = true}ᶜ :=
          Set.singleton_subset_iff.mpr hi
        have hc0 : M₀.prob (Sum.elim x y) {j : Fin n | bitXor x y j = true}ᶜ = 0 :=
          (QuantumQuery.AdaptiveQuantumAlg.prob_eq_one_iff _ _ _).mp hM₀_prob
        exact le_antisymm
          ((QuantumQuery.AdaptiveQuantumAlg.prob_mono _ _ hsub).trans_eq hc0)
          (QuantumQuery.AdaptiveQuantumAlg.prob_nonneg _ _ _)
    have hsum_eq : (∑ i : Fin n, M₀.prob (Sum.elim x y) {i} *
          (K i).prob (Sum.elim x y) {out | ValidMonotoneComparison x y out}) =
        ∑ i : Fin n, M₀.prob (Sum.elim x y) {i} := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : bitXor x y i = true
      · rw [hK_prob i hi, mul_one]
      · rw [hcompl0 i hi, zero_mul]
    rw [hsum_eq]
    exact adaptiveQuantumAlg_sum_prob_singleton M₀ (Sum.elim x y)
  · change (M₀.bind K).expectedQueries (Sum.elim x y) ≤ _
    rw [QuantumQuery.AdaptiveQuantumAlg.expectedQueries_bind]
    have hsum_le : (∑ i : Fin n, M₀.prob (Sum.elim x y) {i} *
          (K i).expectedQueries (Sum.elim x y)) ≤ 1 := by
      calc _ ≤ ∑ i : Fin n, M₀.prob (Sum.elim x y) {i} * 1 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hK_exp i)
              (QuantumQuery.AdaptiveQuantumAlg.prob_nonneg _ _ _)
        _ = 1 := by simp [adaptiveQuantumAlg_sum_prob_singleton M₀ (Sum.elim x y)]
    have hsqrt1 := one_le_sqrt_div_hammingWeight (hammingWeight_bitXor_pos_iff.mpr hne)
    linarith

/-- Uniform expected-time quantum subroutine comparing any two distinct entrywise-comparable
bitstrings $x, y \in \{0, 1\}^n$ in at most $801 \sqrt{n / |x \oplus y|}$ expected queries. -/
theorem lem_bbht_useful {n : ℕ} [NeZero n] :
    ∃ A : QuantumQuery.AdaptiveQuantumAlg (Fin n ⊕ Fin n) (Bool × Fin n),
      ∀ x y : Fin n → Bool, x ≠ y →
        ((∀ j : Fin n, x j ≤ y j) ∨ (∀ j : Fin n, y j ≤ x j)) →
          A.prob (Sum.elim x y) {out | ValidMonotoneComparison x y out} = 1 ∧
            A.expectedQueries (Sum.elim x y) ≤
              801 * Real.sqrt ((n : ℝ) / (hammingWeight (bitXor x y) : ℝ)) :=
  ⟨quantumMonotoneCompareAlg n, fun _ _ hne hcmp ↦ quantumMonotoneCompareAlg_spec hne hcmp⟩

private def simCompareTree {n : ℕ} :
    QueryComplexity.DTree (Fin n) Bool (Fin n) →
      QueryComplexity.DTree (Fin n ⊕ Fin n) Bool (Bool × Fin n)
  | .leaf i => .node (.inl i) fun bx ↦ .leaf (!bx, i)
  | .node i br => .node (.inl i) fun bx ↦ .node (.inr i) fun by_ ↦
      simCompareTree (br (xor bx by_))

private lemma eval_simCompareTree {n : ℕ} (T : QueryComplexity.DTree (Fin n) Bool (Fin n))
    (x y : Fin n → Bool) :
    (simCompareTree T).eval (Sum.elim x y) = (!x (T.eval (bitXor x y)), T.eval (bitXor x y)) := by
  induction T with
  | leaf i => rfl
  | node i br ih =>
    simp only [simCompareTree, QueryComplexity.DTree.eval_node, Sum.elim_inl, Sum.elim_inr]
    rw [ih (xor (x i) (y i)), ← bitXor_apply]

private lemma cost_simCompareTree {n : ℕ} (T : QueryComplexity.DTree (Fin n) Bool (Fin n))
    (x y : Fin n → Bool) :
    (simCompareTree T).cost (Sum.elim x y) = 2 * T.cost (bitXor x y) + 1 := by
  induction T with
  | leaf i => simp [simCompareTree]
  | node i br ih =>
    simp only [simCompareTree, QueryComplexity.DTree.cost_node, Sum.elim_inl, Sum.elim_inr]
    rw [ih (xor (x i) (y i)), ← bitXor_apply]
    omega

/-- Finitely-seeded classical randomized comparison subroutine for entrywise-comparable distinct
bitstrings $x, y \in \{0, 1\}^n$. -/
def classicalMonotoneCompareSeeded (n : ℕ) [NeZero n] :
    FinitelySeededRandTree (Fin n ⊕ Fin n) (Bool × Fin n) where
  Seed := Fin n → Fin n
  fintypeSeed := inferInstance
  nonemptySeed := inferInstance
  tree s := simCompareTree (probeThenFallback ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ n s)

/-- Canonical `RandDTree` comparing two distinct entrywise-comparable bitstrings in
$O(n / |x \oplus y|)$ expected queries. -/
noncomputable def classicalMonotoneCompareAlg (n : ℕ) [NeZero n] :
    QueryComplexity.RandDTree (Fin n ⊕ Fin n) Bool (Bool × Fin n) :=
  (classicalMonotoneCompareSeeded n).toRandDTree

/-- Correctness and $5 n / |x \oplus y|$ expected-cost bound for `classicalMonotoneCompareSeeded`.
-/
theorem classicalMonotoneCompareSeeded_spec {n : ℕ} [NeZero n] {x y : Fin n → Bool}
    (hne : x ≠ y) (hcmp : (∀ j : Fin n, x j ≤ y j) ∨ (∀ j : Fin n, y j ≤ x j)) :
    (∀ ω : (classicalMonotoneCompareSeeded n).Seed,
      ValidMonotoneComparison x y
        (((classicalMonotoneCompareSeeded n).tree ω).eval (Sum.elim x y))) ∧
      (classicalMonotoneCompareSeeded n).expectedCost (Sum.elim x y) ≤
        5 * ((n : ℝ) / (hammingWeight (bitXor x y) : ℝ)) := by
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hxynz : bitXor x y ≠ fun _ ↦ false :=
    hammingWeight_pos_iff.mp (hammingWeight_bitXor_pos_iff.mpr hne)
  obtain ⟨hcorr, hexp⟩ := classicalSampleSeeded_spec hxynz
  refine ⟨fun s ↦ ?_, ?_⟩
  · change ValidMonotoneComparison x y
      ((simCompareTree (probeThenFallback i₀ n s)).eval (Sum.elim x y))
    rw [eval_simCompareTree]
    have hbit : bitXor x y ((probeThenFallback i₀ n s).eval (bitXor x y)) = true := hcorr s
    rw [bitXor_apply] at hbit
    exact validMonotoneComparison_of_xor_true hcmp hbit
  · change (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
        (∑ s : Fin n → Fin n, ((simCompareTree (probeThenFallback i₀ n s)).cost (Sum.elim x y) : ℝ))
      ≤ _
    have hsample_eq : (classicalSampleSeeded n).expectedCost (bitXor x y) =
        (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
          ∑ s : Fin n → Fin n, ((probeThenFallback i₀ n s).cost (bitXor x y) : ℝ) := rfl
    have hcost_eq : (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
          (∑ s : Fin n → Fin n,
            ((simCompareTree (probeThenFallback i₀ n s)).cost (Sum.elim x y) : ℝ)) =
        2 * (classicalSampleSeeded n).expectedCost (bitXor x y) + 1 := by
      rw [hsample_eq]
      simp_rw [cost_simCompareTree, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      have hcard_ne : (Fintype.card (Fin n → Fin n) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hcard_ne]
    rw [hcost_eq]
    have hk_pos : (0 : ℝ) < (hammingWeight (bitXor x y) : ℝ) :=
      Nat.cast_pos.mpr (hammingWeight_bitXor_pos_iff.mpr hne)
    have hk_le : (hammingWeight (bitXor x y) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hammingWeight_le _
    have hdiv1 : 1 ≤ (n : ℝ) / (hammingWeight (bitXor x y) : ℝ) := (one_le_div hk_pos).mpr hk_le
    linarith

/-- Specification of `classicalMonotoneCompareAlg` on `QueryComplexity.RandDTree`. -/
theorem classicalMonotoneCompareAlg_spec {n : ℕ} [NeZero n] {x y : Fin n → Bool}
    (hne : x ≠ y) (hcmp : (∀ j : Fin n, x j ≤ y j) ∨ (∀ j : Fin n, y j ≤ x j)) :
    (∀ T ∈ (classicalMonotoneCompareAlg n).dist.support,
      ValidMonotoneComparison x y (T.eval (Sum.elim x y))) ∧
      (classicalMonotoneCompareAlg n).expectedCost (Sum.elim x y) ≤
        5 * ((n : ℝ) / (hammingWeight (bitXor x y) : ℝ)) := by
  obtain ⟨hcorr, hexp⟩ := classicalMonotoneCompareSeeded_spec hne hcmp
  refine ⟨fun T hT ↦ ?_, ?_⟩
  · obtain ⟨ω, rfl⟩ := (FinitelySeededRandTree.mem_support_toRandDTree _).mp hT
    exact hcorr ω
  · simpa [classicalMonotoneCompareAlg] using hexp

/-- Uniform expected-time classical randomized subroutine comparing any two distinct
entrywise-comparable bitstrings $x, y \in \{0, 1\}^n$ in at most $5 n / |x \oplus y|$ expected
queries. -/
theorem lem_sample_useful {n : ℕ} [NeZero n] :
    ∃ A : QueryComplexity.RandDTree (Fin n ⊕ Fin n) Bool (Bool × Fin n),
      ∀ x y : Fin n → Bool, x ≠ y →
        ((∀ j : Fin n, x j ≤ y j) ∨ (∀ j : Fin n, y j ≤ x j)) →
          (∀ T ∈ A.dist.support, ValidMonotoneComparison x y (T.eval (Sum.elim x y))) ∧
            A.expectedCost (Sum.elim x y) ≤
              5 * ((n : ℝ) / (hammingWeight (bitXor x y) : ℝ)) :=
  ⟨classicalMonotoneCompareAlg n, fun _ _ hne hcmp ↦ classicalMonotoneCompareAlg_spec hne hcmp⟩

end Papers.arxiv_2507_03151

end
