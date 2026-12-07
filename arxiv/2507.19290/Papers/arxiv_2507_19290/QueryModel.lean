module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Amsel, Pratyush Avi, Tyler Chen, Feyza
   Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson, "Query Efficient
   Structured Matrix Learning", arXiv:2507.19290 (v2), https://arxiv.org/abs/2507.19290.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianHutchinson
public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixCompletion.QueryTree
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Query Model, Frobenius Error, and Matrix Family Carriers

Shared mathematical definitions and query models for structured matrix learning in Frobenius norm:

1. **Optimal Frobenius approximation error**: `optFrobSet` (`Metric.infDist` under
   `Matrix.Norms.Frobenius`) and its specialization `optFrob` to finite families `Finset`, together
   with minimizer existence and nonnegativity APIs.
2. **Adaptive matvec and vector-matrix-vector algorithms**: `AdaptiveMatvecAlg` modeling adaptive
   algorithms issuing at most `m` queries `x ↦ A x` or `x ↦ Aᵀ x`, `IsOneSided` restricting to
   right matvecs `x ↦ A x`, `toQueryTree` linking to `ProbabilityTheory.AdaptiveQueryTree`, joint
   and per-input measurability (`IsMeasurable`), and `AdaptiveVmvAlg` modeling vector-matrix-vector
   queries `(x, y) ↦ xᵀ A y` with simulation in the one-sided matvec model.
3. **Matrix family structures**: `IsLinearMatrixFamily` (`q`-dimensional linear subspaces of
   `Matrix (Fin n) (Fin n) ℝ` with explicit basis characterization) and `IsComplementaryRankOne`
   (complementary rank-1 matrices on `2 ^ k × 2 ^ k` grids for all `i + j = k`).

## Source correspondence

- `main.tex` (`arXiv:2507.19290v2`):
  - `\label{prob:intro}` (L195-202): `optFrobSet`, `optFrob`, `AdaptiveMatvecAlg`, `IsOneSided`.
  - `\label{def:cover}` (L781-783): `Metric.IsCover` under `Matrix.Norms.Frobenius`.
  - `\label{def:linear}` (L808-811): `IsLinearMatrixFamily` and `isLinearMatrixFamily_iff_basis`.
  - `\label{cor:butterfly}` (L954-962): `IsComplementaryRankOne`.
  - `\label{clm:vmv}` (L988-994): `AdaptiveVmvAlg`.

## Formalization Notes

None in this module; the `i + j = k` complementary rank-1 correction for `\label{cor:butterfly}` is
documented in `README.md#formalization-notes` and proved in `LowerBoundsTwoSided.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2507_19290

/-! ### 1. Optimal Frobenius Approximation Error -/

section FrobeniusOpt

variable {n : ℕ}

/-- Optimal Frobenius approximation error `inf_{B ∈ S} ‖A - B‖_F` of `A` with respect to a matrix
family `S ⊆ ℝ^{n × n}` (`0` when `S = ∅` by Mathlib `Metric.infDist` totalization). -/
def optFrobSet (A : Matrix (Fin n) (Fin n) ℝ) (S : Set (Matrix (Fin n) (Fin n) ℝ)) : ℝ :=
  open scoped Matrix.Norms.Frobenius in Metric.infDist A S

/-- Definitional unfolding of `optFrobSet`. -/
lemma optFrobSet_def (A : Matrix (Fin n) (Fin n) ℝ) (S : Set (Matrix (Fin n) (Fin n) ℝ)) :
    optFrobSet A S = open scoped Matrix.Norms.Frobenius in Metric.infDist A S := by rfl

/-- Optimal Frobenius approximation error is always nonnegative. -/
theorem optFrobSet_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (S : Set (Matrix (Fin n) (Fin n) ℝ)) :
    0 ≤ optFrobSet A S := by
  open scoped Matrix.Norms.Frobenius in
  rw [optFrobSet_def]
  exact Metric.infDist_nonneg

/-- Optimal Frobenius error over `S` is bounded by the Frobenius distance to any `B ∈ S`. -/
theorem optFrobSet_le_norm_sub (A : Matrix (Fin n) (Fin n) ℝ) {S : Set (Matrix (Fin n) (Fin n) ℝ)}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ S) :
    optFrobSet A S ≤ (open scoped Matrix.Norms.Frobenius in ‖A - B‖) := by
  open scoped Matrix.Norms.Frobenius in
  rw [optFrobSet_def, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hB

/-- Optimal Frobenius error over a nonempty set equals the infimum of distances to members. -/
theorem optFrobSet_eq_ciInf (A : Matrix (Fin n) (Fin n) ℝ) {S : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hS : S.Nonempty) :
    optFrobSet A S = ⨅ B : S, (open scoped Matrix.Norms.Frobenius in ‖A - B.1‖) := by
  open scoped Matrix.Norms.Frobenius in
  let _ : Nonempty S := hS.to_subtype
  rw [optFrobSet_def, Metric.infDist_eq_iInf]
  simp_rw [dist_eq_norm]

/-- Optimal Frobenius error `min_{B ∈ F} ‖A - B‖_F` over a finite matrix family `F`. -/
def optFrob (A : Matrix (Fin n) (Fin n) ℝ) (F : Finset (Matrix (Fin n) (Fin n) ℝ)) : ℝ :=
  optFrobSet A (F : Set (Matrix (Fin n) (Fin n) ℝ))

/-- Definitional unfolding of `optFrob`. -/
lemma optFrob_def (A : Matrix (Fin n) (Fin n) ℝ) (F : Finset (Matrix (Fin n) (Fin n) ℝ)) :
    optFrob A F = optFrobSet A (F : Set (Matrix (Fin n) (Fin n) ℝ)) := by rfl

/-- Optimal Frobenius error over a finite family is nonnegative. -/
@[simp] theorem optFrob_nonneg (A : Matrix (Fin n) (Fin n) ℝ)
    (F : Finset (Matrix (Fin n) (Fin n) ℝ)) : 0 ≤ optFrob A F :=
  optFrobSet_nonneg A _

/-- Optimal Frobenius error over `F` is at most `‖A - B‖_F` for every `B ∈ F`. -/
theorem optFrob_le_norm_sub (A : Matrix (Fin n) (Fin n) ℝ)
    {F : Finset (Matrix (Fin n) (Fin n) ℝ)} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ F) :
    optFrob A F ≤ (open scoped Matrix.Norms.Frobenius in ‖A - B‖) :=
  optFrobSet_le_norm_sub A hB

/-- Optimal Frobenius error over the empty finite family defaults to `0`. -/
@[simp] theorem optFrob_empty (A : Matrix (Fin n) (Fin n) ℝ) : optFrob A ∅ = 0 := by
  open scoped Matrix.Norms.Frobenius in
  simp [optFrob_def, optFrobSet_def]

/-- Every nonempty finite family attains `optFrob A F` at some `B* ∈ F`. -/
theorem exists_mem_frobenius_norm_eq_optFrob (A : Matrix (Fin n) (Fin n) ℝ)
    {F : Finset (Matrix (Fin n) (Fin n) ℝ)} (hF : F.Nonempty) :
    ∃ B ∈ F, (open scoped Matrix.Norms.Frobenius in ‖A - B‖) = optFrob A F := by
  open scoped Matrix.Norms.Frobenius in
  let _ : Nonempty (F : Set (Matrix (Fin n) (Fin n) ℝ)) := (Finset.coe_nonempty.mpr hF).to_subtype
  obtain ⟨B, hBF, hmin⟩ := Finset.exists_min_image F (fun B ↦ ‖A - B‖) hF
  refine ⟨B, hBF, le_antisymm ?_ (optFrob_le_norm_sub A hBF)⟩
  rw [optFrob_def, optFrobSet_eq_ciInf A (Finset.coe_nonempty.mpr hF)]
  exact le_ciInf fun ⟨C, hC⟩ ↦ hmin C hC

/-- Characterization of `Metric.IsCover` in the Frobenius norm for `0 ≤ α`. -/
theorem isCover_frobenius_iff {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {S N : Set (Matrix (Fin n) (Fin n) ℝ)} :
    (open scoped Matrix.Norms.Frobenius in Metric.IsCover α.toNNReal S N) ↔
      ∀ X ∈ S, ∃ Y ∈ N, (open scoped Matrix.Norms.Frobenius in ‖X - Y‖) ≤ α := by
  open scoped Matrix.Norms.Frobenius ENNReal NNReal in
  constructor
  · intro hcov X hX
    obtain ⟨Y, hY, hdist⟩ := hcov hX
    refine ⟨Y, hY, ?_⟩
    have hdist' : edist X Y ≤ (α.toNNReal : ℝ≥0∞) := hdist
    rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top] at hdist'
    simpa [dist_eq_norm, ENNReal.coe_toReal, Real.coe_toNNReal _ hα] using hdist'
  · intro h X hX
    obtain ⟨Y, hY, hnorm⟩ := h X hX
    refine ⟨Y, hY, ?_⟩
    change edist X Y ≤ (α.toNNReal : ℝ≥0∞)
    rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, dist_eq_norm,
      ENNReal.coe_toReal, Real.coe_toNNReal _ hα]
    exact hnorm

/-- Canonical bijection indexing the elements of a finite set `F` by `Fin F.card`. -/
def finsetIdx {α : Type*} (F : Finset α) : Fin F.card ≃ ↥F :=
  (finCongr (Fintype.card_coe F).symm).trans (Fintype.equivFin F).symm

/-- Definitional unfolding of `finsetIdx`. -/
lemma finsetIdx_def {α : Type*} (F : Finset α) :
    finsetIdx F = (finCongr (Fintype.card_coe F).symm).trans (Fintype.equivFin F).symm := by rfl

/-- Deterministic argmin `(score idx, vals idx)` over `Fin k` (`0 < k`). -/
def finArgminPair {β : Type*} :
    ∀ (k : ℕ), 0 < k → (Fin k → ℝ) → (Fin k → β) → ℝ × β
  | 0, hk, _, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, score, vals => (score 0, vals 0)
  | k + 2, _, score, vals =>
    let best := finArgminPair (k + 1) (Nat.succ_pos k) (fun i ↦ score i.castSucc)
      (fun i ↦ vals i.castSucc)
    if score (Fin.last (k + 1)) < best.1 then
      (score (Fin.last (k + 1)), vals (Fin.last (k + 1)))
    else best

/-- Minimality and attainment characterization of `finArgminPair`. -/
theorem finArgminPair_mem_and_min {β : Type*} :
    ∀ (k : ℕ) (hk : 0 < k) (score : Fin k → ℝ) (vals : Fin k → β),
      ∃ idx : Fin k, finArgminPair k hk score vals = (score idx, vals idx) ∧
        ∀ j : Fin k, score idx ≤ score j
  | 0, hk, _, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, score, vals => ⟨0, by rfl, fun j ↦ by rw [Fin.eq_zero j]⟩
  | k + 2, _, score, vals => by
    obtain ⟨idx, hbest, hmin⟩ := finArgminPair_mem_and_min (k + 1) (Nat.succ_pos k)
      (fun i ↦ score i.castSucc) (fun i ↦ vals i.castSucc)
    dsimp only [finArgminPair]; rw [hbest]
    split_ifs with hlt
    · exact ⟨Fin.last (k + 1), rfl, fun j ↦ Fin.lastCases le_rfl (fun i ↦ hlt.le.trans (hmin i)) j⟩
    · exact ⟨idx.castSucc, rfl, fun j ↦ Fin.lastCases (not_lt.mp hlt) (fun i ↦ hmin i) j⟩

/-- Joint measurability of `finArgminPair` in measurable scores and values. -/
theorem measurable_finArgminPair {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ (k : ℕ) (hk : 0 < k) (score : Fin k → α → ℝ) (vals : Fin k → α → β),
      (∀ i, Measurable (score i)) → (∀ i, Measurable (vals i)) →
      Measurable fun a ↦ finArgminPair k hk (fun i ↦ score i a) (fun i ↦ vals i a)
  | 0, hk, _, _, _, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, score, vals, hs, hv => (hs 0).prodMk (hv 0)
  | k + 2, _, score, vals, hs, hv => by
    have ih := measurable_finArgminPair (k + 1) (Nat.succ_pos k)
      (fun i ↦ score i.castSucc) (fun i ↦ vals i.castSucc)
      (fun i ↦ hs i.castSucc) (fun i ↦ hv i.castSucc)
    dsimp only [finArgminPair]
    exact Measurable.ite (measurableSet_lt (hs (Fin.last (k + 1))) (measurable_fst.comp ih))
      ((hs (Fin.last (k + 1))).prodMk (hv (Fin.last (k + 1)))) ih

end FrobeniusOpt

/-! ### 2. Adaptive Matvec and Vector-Matrix-Vector Query Algorithms -/

section QueryAlgorithms

/-- Select either `A` (`false`, right query `A x`) or `Aᵀ` (`true`, left query `Aᵀ x`). -/
def matvecSide {n : ℕ} (side : Bool) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  if side then Aᵀ else A

/-- Unfolding of `matvecSide`. -/
lemma matvecSide_def {n : ℕ} (side : Bool) (A : Matrix (Fin n) (Fin n) ℝ) :
    matvecSide side A = if side then Aᵀ else A := by rfl

/-- Right-query matrix selection returns `A`. -/
@[simp] theorem matvecSide_false {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matvecSide false A = A := by rfl

/-- Left-query matrix selection returns `Aᵀ`. -/
@[simp] theorem matvecSide_true {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matvecSide true A = Aᵀ := by rfl

/-- For symmetric matrices, left and right matvec sides coincide. -/
theorem matvecSide_eq_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (side : Bool) : matvecSide side A = A := by
  cases side
  · rfl
  · exact hA.eq

/-- Measurability of `matvecSide side` in `A`. -/
@[fun_prop] theorem measurable_matvecSide {n : ℕ} (side : Bool) :
    Measurable (matvecSide (n := n) side) := by
  cases side
  · rw [show matvecSide (n := n) false = id from funext matvecSide_false]
    exact measurable_id
  · rw [show matvecSide (n := n) true = Matrix.transpose from funext matvecSide_true]
    exact measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply

/-- An adaptive randomized two-sided matrix-vector query algorithm making at most `m` queries on
`n × n` real matrices with randomness `Ω` and output type `Out`. -/
@[ext] structure AdaptiveMatvecAlg (n m : ℕ) (Ω Out : Type*) where
  /-- Next query side (`false` for `A x`, `true` for `Aᵀ x`) and query vector in `ℝ^n`. -/
  step : (k : Fin m) → Ω → (Fin k → Fin n → ℝ) → Bool × (Fin n → ℝ)
  /-- Final algorithm output from randomness and all `m` query answers. -/
  output : Ω → (Fin m → Fin n → ℝ) → Out

/-- Oracle view of `A : Matrix (Fin n) (Fin n) ℝ` answering two-sided matvec queries. -/
def matvecOracle {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Bool × (Fin n → ℝ)) : Fin n → ℝ :=
  matvecSide q.1 A *ᵥ q.2

/-- Unfolding of `matvecOracle`. -/
lemma matvecOracle_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Bool × (Fin n → ℝ)) :
    matvecOracle A q = matvecSide q.1 A *ᵥ q.2 := by rfl

/-- First `k` query answers obtained by running `alg` on `(ω, A)`. -/
def AdaptiveMatvecAlg.evalPrefix {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ) :
    (k : ℕ) → k ≤ m → Fin k → Fin n → ℝ
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := alg.evalPrefix ω A k (Nat.le_of_succ_le hk)
    let q := alg.step ⟨k, hk⟩ ω prev
    @Fin.snoc k (fun _ ↦ Fin n → ℝ) prev (matvecSide q.1 A *ᵥ q.2)

/-- Complete `m`-vector transcript of query answers produced by `alg` on `(ω, A)`. -/
def AdaptiveMatvecAlg.evalAnswers {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ) :
    Fin m → Fin n → ℝ :=
  alg.evalPrefix ω A m le_rfl

/-- Definitional unfolding of `AdaptiveMatvecAlg.evalAnswers`. -/
lemma AdaptiveMatvecAlg.evalAnswers_def {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ) :
    alg.evalAnswers ω A = alg.evalPrefix ω A m le_rfl := by rfl

/-- Output returned by running `alg` on `(ω, A)`. -/
def AdaptiveMatvecAlg.run {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ) : Out :=
  alg.output ω (alg.evalAnswers ω A)

/-- Definitional unfolding of `AdaptiveMatvecAlg.run`. -/
lemma AdaptiveMatvecAlg.run_def {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ) :
    alg.run ω A = alg.output ω (alg.evalAnswers ω A) := by rfl

/-- The sequence of `m` queries `(side_k, x_k)` issued by `alg` on `(ω, A)`. -/
def AdaptiveMatvecAlg.querySeq {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin m) : Bool × (Fin n → ℝ) :=
  alg.step k ω (alg.evalPrefix ω A k.1 k.isLt.le)

/-- Prefix invariance of `evalPrefix`: restricting `evalPrefix` at `k + 1` to `j.castSucc` agrees
with `evalPrefix` at `k`. -/
theorem AdaptiveMatvecAlg.evalPrefix_castSucc {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ)
    {k : ℕ} (hk : k + 1 ≤ m) (j : Fin k) :
    alg.evalPrefix ω A (k + 1) hk j.castSucc =
      alg.evalPrefix ω A k (Nat.le_of_succ_le hk) j := by
  change @Fin.snoc k (fun _ ↦ Fin n → ℝ)
    (alg.evalPrefix ω A k (Nat.le_of_succ_le hk)) _ j.castSucc = _
  rw [Fin.snoc_castSucc]

/-- Value at the newest index `⟨k, ...⟩` of `evalPrefix ω A (k + 1)`. -/
theorem AdaptiveMatvecAlg.evalPrefix_last {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ)
    {k : ℕ} (hk : k + 1 ≤ m) :
    alg.evalPrefix ω A (k + 1) hk (Fin.last k) =
      let q := alg.step ⟨k, hk⟩ ω (alg.evalPrefix ω A k (Nat.le_of_succ_le hk))
      matvecSide q.1 A *ᵥ q.2 := by
  change @Fin.snoc k (fun _ ↦ Fin n → ℝ)
    (alg.evalPrefix ω A k (Nat.le_of_succ_le hk)) _ (Fin.last k) = _
  rw [Fin.snoc_last]

/-- Predicate that `alg` only issues right matvec queries `x ↦ A x` (never `Aᵀ x`). -/
def AdaptiveMatvecAlg.IsOneSided {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveMatvecAlg n m Ω Out) : Prop :=
  ∀ k ω h, (alg.step k ω h).1 = false

/-- Measurability predicate for a randomized adaptive matvec algorithm. -/
structure AdaptiveMatvecAlg.IsMeasurable {n m : ℕ} {Ω Out : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Out] (alg : AdaptiveMatvecAlg n m Ω Out) : Prop where
  /-- Each query selection step is jointly measurable in randomness and transcript prefix. -/
  step_measurable : ∀ k : Fin m,
    Measurable (fun p : Ω × (Fin k.1 → Fin n → ℝ) ↦ alg.step k p.1 p.2)
  /-- Final output map is jointly measurable in randomness and full query transcript. -/
  output_measurable :
    Measurable (fun p : Ω × (Fin m → Fin n → ℝ) ↦ alg.output p.1 p.2)

private lemma measurable_matvecSide_mulVec {n : ℕ} :
    Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × (Bool × (Fin n → ℝ)) ↦
      matvecSide p.2.1 p.1 *ᵥ p.2.2) := by
  rw [measurable_pi_iff]
  intro i
  have hfun : (fun p : Matrix (Fin n) (Fin n) ℝ × (Bool × (Fin n → ℝ)) ↦
      (matvecSide p.2.1 p.1 *ᵥ p.2.2) i) =
      fun p ↦ ∑ j : Fin n, (if p.2.1 then p.1 j i else p.1 i j) * p.2.2 j := by
    funext p
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases p.2.1 <;> simp [matvecSide_def]
  rw [hfun]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.mul ?_ ?_
  · refine Measurable.ite ?_ ?_ ?_
    · exact measurable_fst.comp measurable_snd (measurableSet_singleton true)
    · exact (Matrix.measurable_apply).comp measurable_fst
    · exact (Matrix.measurable_apply).comp measurable_fst
  · exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)

/-- Prefix transcripts are jointly measurable in `(ω, A)` for every measurable algorithm. -/
theorem AdaptiveMatvecAlg.IsMeasurable.measurable_evalPrefix {n m : ℕ} {Ω Out : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Out] {alg : AdaptiveMatvecAlg n m Ω Out}
    (halg : alg.IsMeasurable) :
    ∀ (k : ℕ) (hk : k ≤ m),
      Measurable (fun p : Ω × Matrix (Fin n) (Fin n) ℝ ↦ alg.evalPrefix p.1 p.2 k hk) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact measurable_pi_iff.mpr fun j ↦ Fin.elim0 j
  | succ k ih =>
    intro hk
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    have hprev := ih hk'
    have hq : Measurable (fun p : Ω × Matrix (Fin n) (Fin n) ℝ ↦
        alg.step ⟨k, hk⟩ p.1 (alg.evalPrefix p.1 p.2 k hk')) :=
      (halg.step_measurable ⟨k, hk⟩).comp (measurable_fst.prodMk hprev)
    have hans : Measurable (fun p : Ω × Matrix (Fin n) (Fin n) ℝ ↦
        let q := alg.step ⟨k, hk⟩ p.1 (alg.evalPrefix p.1 p.2 k hk')
        matvecSide q.1 p.2 *ᵥ q.2) :=
      measurable_matvecSide_mulVec.comp (measurable_snd.prodMk hq)
    rw [measurable_pi_iff]
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [evalPrefix, Fin.snoc_last]
      exact hans
    · simp only [evalPrefix, Fin.snoc_castSucc]
      exact (measurable_pi_apply i).comp hprev

/-- Full answer transcripts are jointly measurable in `(ω, A)`. -/
theorem AdaptiveMatvecAlg.IsMeasurable.measurable_evalAnswers {n m : ℕ} {Ω Out : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Out] {alg : AdaptiveMatvecAlg n m Ω Out}
    (halg : alg.IsMeasurable) :
    Measurable (fun p : Ω × Matrix (Fin n) (Fin n) ℝ ↦ alg.evalAnswers p.1 p.2) :=
  halg.measurable_evalPrefix m le_rfl

/-- Algorithm execution `(ω, A) ↦ alg.run ω A` is jointly measurable. -/
theorem AdaptiveMatvecAlg.IsMeasurable.measurable_run {n m : ℕ} {Ω Out : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Out] {alg : AdaptiveMatvecAlg n m Ω Out}
    (halg : alg.IsMeasurable) :
    Measurable (fun p : Ω × Matrix (Fin n) (Fin n) ℝ ↦ alg.run p.1 p.2) :=
  halg.output_measurable.comp (measurable_fst.prodMk halg.measurable_evalAnswers)

/-- Convert an `m`-step `AdaptiveMatvecAlg` into a canonical
`PaperLib.ProbabilityTheory.AdaptiveQueryTree` of depth `m`. -/
def AdaptiveMatvecAlg.toQueryTreeAux {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω : Ω) :
    (k : ℕ) → k ≤ m → (Fin k → Fin n → ℝ) →
      PaperLib.ProbabilityTheory.AdaptiveQueryTree (Bool × (Fin n → ℝ)) (Fin n → ℝ) Out
  | k, hk, prev =>
    if hlt : k < m then
      .query (alg.step ⟨k, hlt⟩ ω prev) fun v ↦
        alg.toQueryTreeAux ω (k + 1) hlt (@Fin.snoc k (fun _ ↦ Fin n → ℝ) prev v)
    else
      .done (alg.output ω (fun j ↦ prev ⟨j.1, by omega⟩))
termination_by k _ _ => m - k

/-- Canonical `PaperLib.ProbabilityTheory.AdaptiveQueryTree` representation of `alg` at `ω`. -/
def AdaptiveMatvecAlg.toQueryTree {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω : Ω) :
    PaperLib.ProbabilityTheory.AdaptiveQueryTree (Bool × (Fin n → ℝ)) (Fin n → ℝ) Out :=
  alg.toQueryTreeAux ω 0 (Nat.zero_le m) Fin.elim0

private theorem AdaptiveMatvecAlg.eval_toQueryTreeAux {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (alg.toQueryTreeAux ω k hk (alg.evalPrefix ω A k hk)).eval (matvecOracle A) =
        alg.run ω A ∧
      (alg.toQueryTreeAux ω k hk (alg.evalPrefix ω A k hk)).queryCount (matvecOracle A) =
        m - k
  | k, hk => by
    unfold toQueryTreeAux
    split_ifs with hlt
    · have ih := alg.eval_toQueryTreeAux ω A (k + 1) hlt
      have hnext : @Fin.snoc k (fun _ ↦ Fin n → ℝ) (alg.evalPrefix ω A k hk)
          (matvecOracle A (alg.step ⟨k, hlt⟩ ω (alg.evalPrefix ω A k hk))) =
          alg.evalPrefix ω A (k + 1) hlt := rfl
      rw [PaperLib.ProbabilityTheory.AdaptiveQueryTree.eval_query,
        PaperLib.ProbabilityTheory.AdaptiveQueryTree.queryCount_query, hnext]
      refine ⟨ih.1, ?_⟩
      omega
    · have hkm : k = m := Nat.le_antisymm hk (Nat.le_of_not_lt hlt)
      subst hkm
      simp only [PaperLib.ProbabilityTheory.AdaptiveQueryTree.eval_done,
        PaperLib.ProbabilityTheory.AdaptiveQueryTree.queryCount_done, Nat.sub_self, and_true]
      rfl
termination_by k _ => m - k

/-- Evaluating the adaptive query tree `alg.toQueryTree ω` on `matvecOracle A` matches `alg.run`. -/
@[simp] theorem AdaptiveMatvecAlg.eval_toQueryTree {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ) :
    (alg.toQueryTree ω).eval (matvecOracle A) = alg.run ω A :=
  (alg.eval_toQueryTreeAux ω A 0 (Nat.zero_le m)).1

/-- The query tree `alg.toQueryTree ω` issues exactly `m` queries on every matrix `A`. -/
@[simp] theorem AdaptiveMatvecAlg.queryCount_toQueryTree {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ) :
    (alg.toQueryTree ω).queryCount (matvecOracle A) = m :=
  (alg.eval_toQueryTreeAux ω A 0 (Nat.zero_le m)).2

/-- Adaptive randomized vector-matrix-vector query algorithm issuing `m` bilinear queries
`(x, y) ↦ xᵀ A y`. -/
@[ext] structure AdaptiveVmvAlg (n m : ℕ) (Ω Out : Type*) where
  /-- Next pair of vectors `(x_k, y_k) ∈ ℝ^n × ℝ^n` given randomness and previous scalars. -/
  step : (k : Fin m) → Ω → (Fin k → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)
  /-- Final algorithm output from randomness and all `m` scalar query answers. -/
  output : Ω → (Fin m → ℝ) → Out

/-- First `k` scalar answers obtained by running a VMV algorithm on `(ω, A)`. -/
def AdaptiveVmvAlg.evalPrefix {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveVmvAlg n m Ω Out) (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ) :
    (k : ℕ) → k ≤ m → Fin k → ℝ
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := alg.evalPrefix ω A k (Nat.le_of_succ_le hk)
    let xy := alg.step ⟨k, hk⟩ ω prev
    @Fin.snoc k (fun _ ↦ ℝ) prev (xy.1 ⬝ᵥ (A *ᵥ xy.2))

/-- Full transcript of `m` scalar VMV answers for `alg` on `(ω, A)`. -/
def AdaptiveVmvAlg.evalAnswers {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveVmvAlg n m Ω Out) (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ) : Fin m → ℝ :=
  alg.evalPrefix ω A m le_rfl

/-- Output of running the VMV algorithm `alg` on `(ω, A)`. -/
def AdaptiveVmvAlg.run {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveVmvAlg n m Ω Out) (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ) : Out :=
  alg.output ω (alg.evalAnswers ω A)

/-- Definitional unfolding of `AdaptiveVmvAlg.run`. -/
lemma AdaptiveVmvAlg.run_def {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveVmvAlg n m Ω Out) (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ) :
    alg.run ω A = alg.output ω (alg.evalAnswers ω A) := by rfl

/-- Measurability predicate for a randomized adaptive vector-matrix-vector query algorithm. -/
structure AdaptiveVmvAlg.IsMeasurable {n m : ℕ} {Ω Out : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Out] (alg : AdaptiveVmvAlg n m Ω Out) : Prop where
  /-- Each query selection step is jointly measurable in randomness and scalar prefix. -/
  step_measurable : ∀ k : Fin m,
    Measurable (fun p : Ω × (Fin k.1 → ℝ) ↦ alg.step k p.1 p.2)
  /-- Final output map is jointly measurable in randomness and full scalar query transcript. -/
  output_measurable :
    Measurable (fun p : Ω × (Fin m → ℝ) ↦ alg.output p.1 p.2)

private def vmvRecover {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveVmvAlg n m Ω Out) (ω : Ω) :
    (k : ℕ) → k ≤ m → (Fin k → Fin n → ℝ) → Fin k → ℝ
  | 0, _, _ => Fin.elim0
  | k + 1, hk, hvec =>
    let prev := vmvRecover alg ω k (Nat.le_of_succ_le hk) (fun i ↦ hvec i.castSucc)
    let x := (alg.step ⟨k, hk⟩ ω prev).1
    @Fin.snoc k (fun _ ↦ ℝ) prev (x ⬝ᵥ hvec (Fin.last k))

private lemma measurable_vmvRecover {n m : ℕ} {Ω Out : Type*} [MeasurableSpace Ω]
    (alg : AdaptiveVmvAlg n m Ω Out)
    (hstep : ∀ k : Fin m, Measurable (fun p : Ω × (Fin k.1 → ℝ) ↦ alg.step k p.1 p.2)) :
    ∀ (k : ℕ) (hk : k ≤ m),
      Measurable (fun p : Ω × (Fin k → Fin n → ℝ) ↦ vmvRecover alg p.1 k hk p.2)
  | 0, _ => measurable_pi_iff.mpr fun j ↦ Fin.elim0 j
  | k + 1, hk => by
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    have hback : Measurable (fun p : Ω × (Fin (k + 1) → Fin n → ℝ) ↦
        (p.1, fun i : Fin k ↦ p.2 i.castSucc)) :=
      measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply i.castSucc).comp measurable_snd)
    have hprev : Measurable (fun p : Ω × (Fin (k + 1) → Fin n → ℝ) ↦
        vmvRecover alg p.1 k hk' (fun i ↦ p.2 i.castSucc)) :=
      (measurable_vmvRecover alg hstep k hk').comp hback
    have hx : Measurable (fun p : Ω × (Fin (k + 1) → Fin n → ℝ) ↦
        (alg.step ⟨k, hk⟩ p.1 (vmvRecover alg p.1 k hk' (fun i ↦ p.2 i.castSucc))).1) :=
      measurable_fst.comp ((hstep ⟨k, hk⟩).comp (measurable_fst.prodMk hprev))
    have hlast : Measurable (fun p : Ω × (Fin (k + 1) → Fin n → ℝ) ↦
        (alg.step ⟨k, hk⟩ p.1 (vmvRecover alg p.1 k hk' (fun i ↦ p.2 i.castSucc))).1 ⬝ᵥ
          p.2 (Fin.last k)) := by
      simp only [dotProduct]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp hx).mul
          ((measurable_pi_apply i).comp ((measurable_pi_apply (Fin.last k)).comp measurable_snd))
    refine measurable_pi_iff.mpr fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [vmvRecover, Fin.snoc_last]; exact hlast
    · simp only [vmvRecover, Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp hprev

/-- Embed any `m`-query `AdaptiveVmvAlg` into an `m`-query one-sided `AdaptiveMatvecAlg`. -/
def AdaptiveVmvAlg.toOneSidedMatvecAlg {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveVmvAlg n m Ω Out) : AdaptiveMatvecAlg n m Ω Out where
  step k ω hvec :=
    let prev := vmvRecover alg ω k.1 k.isLt.le hvec
    (false, (alg.step k ω prev).2)
  output ω hvec := alg.output ω (vmvRecover alg ω m le_rfl hvec)

private lemma toOneSidedMatvecAlg_step_fst {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveVmvAlg n m Ω Out) (k : Fin m) (ω : Ω) (hvec : Fin k.1 → Fin n → ℝ) :
    (alg.toOneSidedMatvecAlg.step k ω hvec).1 = false := by rfl

private lemma toOneSidedMatvecAlg_step_snd {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveVmvAlg n m Ω Out) (k : Fin m) (ω : Ω) (hvec : Fin k.1 → Fin n → ℝ) :
    (alg.toOneSidedMatvecAlg.step k ω hvec).2 =
      (alg.step k ω (vmvRecover alg ω k.1 k.isLt.le hvec)).2 := by rfl

private lemma toOneSidedMatvecAlg_output {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveVmvAlg n m Ω Out) (ω : Ω) (hvec : Fin m → Fin n → ℝ) :
    alg.toOneSidedMatvecAlg.output ω hvec = alg.output ω (vmvRecover alg ω m le_rfl hvec) := by
  rfl

/-- The matvec embedding of a VMV algorithm is always one-sided. -/
theorem AdaptiveVmvAlg.isOneSided_toOneSidedMatvecAlg {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveVmvAlg n m Ω Out) : alg.toOneSidedMatvecAlg.IsOneSided := by
  intro k ω h
  exact toOneSidedMatvecAlg_step_fst alg k ω h

/-- Joint measurability of a VMV algorithm transfers to its one-sided matvec simulation. -/
theorem AdaptiveVmvAlg.IsMeasurable.toOneSidedMatvecAlg {n m : ℕ} {Ω Out : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Out] {alg : AdaptiveVmvAlg n m Ω Out}
    (halg : alg.IsMeasurable) : alg.toOneSidedMatvecAlg.IsMeasurable := by
  refine ⟨fun k ↦ measurable_const.prodMk ?_, ?_⟩
  · exact measurable_snd.comp ((halg.step_measurable k).comp
      (measurable_fst.prodMk (measurable_vmvRecover alg halg.step_measurable k.1 k.isLt.le)))
  · exact halg.output_measurable.comp
      (measurable_fst.prodMk (measurable_vmvRecover alg halg.step_measurable m le_rfl))

private theorem AdaptiveVmvAlg.vmvRecover_evalPrefix {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveVmvAlg n m Ω Out) (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      vmvRecover alg ω k hk (alg.toOneSidedMatvecAlg.evalPrefix ω A k hk) =
        alg.evalPrefix ω A k hk
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := alg.vmvRecover_evalPrefix ω A k (Nat.le_of_succ_le hk)
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [vmvRecover, evalPrefix, Fin.snoc_last]
      rw [show (fun i : Fin k ↦
          alg.toOneSidedMatvecAlg.evalPrefix ω A (k + 1) hk i.castSucc) =
          alg.toOneSidedMatvecAlg.evalPrefix ω A k (Nat.le_of_succ_le hk) from
        funext fun i ↦ alg.toOneSidedMatvecAlg.evalPrefix_castSucc ω A hk i]
      rw [ih, alg.toOneSidedMatvecAlg.evalPrefix_last ω A hk]
      dsimp only
      rw [toOneSidedMatvecAlg_step_fst, toOneSidedMatvecAlg_step_snd, ih, matvecSide_false]
    · simp only [vmvRecover, evalPrefix, Fin.snoc_castSucc]
      rw [show (fun i : Fin k ↦
          alg.toOneSidedMatvecAlg.evalPrefix ω A (k + 1) hk i.castSucc) =
          alg.toOneSidedMatvecAlg.evalPrefix ω A k (Nat.le_of_succ_le hk) from
        funext fun i ↦ alg.toOneSidedMatvecAlg.evalPrefix_castSucc ω A hk i]
      exact congrFun ih i

/-- The one-sided matvec simulation of a VMV algorithm computes the identical output. -/
@[simp] theorem AdaptiveVmvAlg.run_toOneSidedMatvecAlg {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveVmvAlg n m Ω Out) (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ) :
    alg.toOneSidedMatvecAlg.run ω A = alg.run ω A := by
  rw [AdaptiveMatvecAlg.run_def, AdaptiveVmvAlg.run_def, AdaptiveMatvecAlg.evalAnswers,
    AdaptiveVmvAlg.evalAnswers, toOneSidedMatvecAlg_output,
    alg.vmvRecover_evalPrefix ω A m le_rfl]

end QueryAlgorithms

/-! ### 3. Linear and Complementary Rank-1 Matrix Families -/

section StructuredFamilies

/-- A subset `L ⊆ ℝ^{n × n}` is a linear matrix family of dimension `q` if it is a `q`-dimensional
linear subspace of `Matrix (Fin n) (Fin n) ℝ`. -/
def IsLinearMatrixFamily {n : ℕ} (L : Set (Matrix (Fin n) (Fin n) ℝ)) (q : ℕ) : Prop :=
  ∃ S : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
    L = (S : Set (Matrix (Fin n) (Fin n) ℝ)) ∧ Module.finrank ℝ S = q

/-- Unfolding of `IsLinearMatrixFamily`. -/
lemma isLinearMatrixFamily_def {n : ℕ} (L : Set (Matrix (Fin n) (Fin n) ℝ)) (q : ℕ) :
    IsLinearMatrixFamily L q ↔
      ∃ S : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
        L = (S : Set (Matrix (Fin n) (Fin n) ℝ)) ∧ Module.finrank ℝ S = q := by rfl

/-- Characterization of `IsLinearMatrixFamily L q` via `q` linearly independent basis matrices
`P_1, ..., P_q`, matching the explicit spanning representation. -/
theorem isLinearMatrixFamily_iff_basis {n : ℕ} (L : Set (Matrix (Fin n) (Fin n) ℝ)) (q : ℕ) :
    IsLinearMatrixFamily L q ↔
      ∃ P : Fin q → Matrix (Fin n) (Fin n) ℝ,
        LinearIndependent ℝ P ∧ L = Set.range fun c : Fin q → ℝ ↦ ∑ i, c i • P i := by
  constructor
  · rintro ⟨S, rfl, hdim⟩
    have hb := Module.finBasisOfFinrankEq ℝ S hdim
    let P : Fin q → Matrix (Fin n) (Fin n) ℝ := fun i ↦ (hb i : Matrix (Fin n) (Fin n) ℝ)
    refine ⟨P, ?_, ?_⟩
    · exact (LinearMap.linearIndependent_iff S.subtype S.ker_subtype).mpr hb.linearIndependent
    · ext A
      simp only [SetLike.mem_coe, Set.mem_range]
      constructor
      · intro hA
        refine ⟨fun i ↦ hb.repr ⟨A, hA⟩ i, ?_⟩
        have h := congrArg S.subtype (hb.sum_repr ⟨A, hA⟩)
        simpa only [map_sum, LinearMap.map_smul, Submodule.coe_subtype, P] using h
      · rintro ⟨c, rfl⟩
        exact S.sum_mem fun i _ ↦ S.smul_mem (c i) (hb i).2
  · rintro ⟨P, hli, rfl⟩
    refine ⟨Submodule.span ℝ (Set.range P), ?_, ?_⟩
    · ext A
      simp only [Set.mem_range, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    · exact (finrank_span_eq_card hli).trans (Fintype.card_fin q)

/-- Index bound helper proving `r * 2 ^ i + a < 2 ^ k` when `i + j = k`. -/
lemma mul_pow_two_add_lt {k i j : ℕ} (hij : i + j = k)
    (r : Fin (2 ^ j)) (a : Fin (2 ^ i)) :
    r.1 * 2 ^ i + a.1 < 2 ^ k := by
  have h1 : r.1 * 2 ^ i + a.1 < (r.1 + 1) * 2 ^ i := by
    nlinarith [a.isLt]
  have h2 : (r.1 + 1) * 2 ^ i ≤ 2 ^ j * 2 ^ i :=
    Nat.mul_le_mul_right (2 ^ i) r.isLt
  have hpow : 2 ^ j * 2 ^ i = 2 ^ k := by rw [← pow_add, add_comm, hij]
  omega

/-- Extract the `(r, c)` block of size `2 ^ i × 2 ^ j` from `B : Matrix (Fin (2 ^ k))`
`(Fin (2 ^ k)) ℝ` for `i + j = k`. -/
def complementaryBlock (k i j : ℕ) (hij : i + j = k)
    (B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) (r : Fin (2 ^ j)) (c : Fin (2 ^ i)) :
    Matrix (Fin (2 ^ i)) (Fin (2 ^ j)) ℝ :=
  Matrix.of fun a b ↦
    B ⟨r.1 * 2 ^ i + a.1, mul_pow_two_add_lt hij r a⟩
      ⟨c.1 * 2 ^ j + b.1, mul_pow_two_add_lt (add_comm i j ▸ hij) c b⟩

/-- Entrywise evaluation of `complementaryBlock`. -/
@[simp] theorem complementaryBlock_apply (k i j : ℕ) (hij : i + j = k)
    (B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) (r : Fin (2 ^ j)) (c : Fin (2 ^ i))
    (a : Fin (2 ^ i)) (b : Fin (2 ^ j)) :
    complementaryBlock k i j hij B r c a b =
      B ⟨r.1 * 2 ^ i + a.1, mul_pow_two_add_lt hij r a⟩
        ⟨c.1 * 2 ^ j + b.1, mul_pow_two_add_lt (add_comm i j ▸ hij) c b⟩ := by rfl

/-- A `2 ^ k × 2 ^ k` real matrix `B` has complementary rank-1 structure if every `2 ^ i × 2 ^ j`
grid block with `i + j = k` has matrix rank at most `1`. -/
def IsComplementaryRankOne (k : ℕ) (B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) : Prop :=
  ∀ i j : ℕ, (hij : i + j = k) → ∀ (r : Fin (2 ^ j)) (c : Fin (2 ^ i)),
    (complementaryBlock k i j hij B r c).rank ≤ 1

/-- Unfolding of `IsComplementaryRankOne`. -/
lemma isComplementaryRankOne_def (k : ℕ) (B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) :
    IsComplementaryRankOne k B ↔
      ∀ i j : ℕ, (hij : i + j = k) → ∀ (r : Fin (2 ^ j)) (c : Fin (2 ^ i)),
        (complementaryBlock k i j hij B r c).rank ≤ 1 := by rfl

private lemma matrix_rank_le_one_of_single_row {m' n' : ℕ}
    (M : Matrix (Fin m') (Fin n') ℝ) (a₀ : Fin m') (hzero : ∀ a b, a ≠ a₀ → M a b = 0) :
    M.rank ≤ 1 := by
  classical
  let w : Fin m' → ℝ := fun a ↦ if a = a₀ then 1 else 0
  let v : Fin n' → ℝ := fun b ↦ M a₀ b
  have hmul : M = Matrix.replicateCol (Fin 1) w * Matrix.replicateRow (Fin 1) v := by
    ext a b
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, w, v]
    by_cases ha : a = a₀
    · subst ha; simp
    · simp [ha, hzero a b ha]
  rw [hmul]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  simpa using (Matrix.replicateCol (Fin 1) w).rank_le_width

private lemma matrix_rank_le_one_of_single_col {m' n' : ℕ}
    (M : Matrix (Fin m') (Fin n') ℝ) (b₀ : Fin n') (hzero : ∀ a b, b ≠ b₀ → M a b = 0) :
    M.rank ≤ 1 := by
  classical
  let w : Fin m' → ℝ := fun a ↦ M a b₀
  let v : Fin n' → ℝ := fun b ↦ if b = b₀ then 1 else 0
  have hmul : M = Matrix.replicateCol (Fin 1) w * Matrix.replicateRow (Fin 1) v := by
    ext a b
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, w, v]
    by_cases hb : b = b₀
    · subst hb; simp
    · simp [hb, hzero a b hb]
  rw [hmul]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  simpa using (Matrix.replicateCol (Fin 1) w).rank_le_width

/-- Any `2 ^ k × 2 ^ k` matrix supported only on entries `(r₀ * 2 ^ ⌊k/2⌋, c₀ * 2 ^ ⌈k/2⌉)` has
complementary rank-1 structure (`rank ≤ 1` on every `2 ^ i × 2 ^ j` grid block with `i + j = k`).
-/
theorem isComplementaryRankOne_of_gridSparse (k : ℕ)
    (B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ)
    (hsupp : ∀ x y : Fin (2 ^ k),
      B x y ≠ 0 → x.1 % 2 ^ (k / 2) = 0 ∧ y.1 % 2 ^ ((k + 1) / 2) = 0) :
    IsComplementaryRankOne k B := by
  intro i j hij r c
  by_cases hi : i ≤ k / 2
  · have hpow : 2 ^ i ∣ 2 ^ (k / 2) := Nat.pow_dvd_pow 2 hi
    let M := complementaryBlock k i j hij B r c
    by_cases hM : ∃ a₀ b₀, M a₀ b₀ ≠ 0
    · obtain ⟨a₀, b₀, ha₀b₀⟩ := hM
      refine matrix_rank_le_one_of_single_row M a₀ fun a b hab ↦ ?_
      by_contra hne
      have hx0 := (hsupp ⟨r.1 * 2 ^ i + a₀.1, mul_pow_two_add_lt hij r a₀⟩
        ⟨c.1 * 2 ^ j + b₀.1, mul_pow_two_add_lt (add_comm i j ▸ hij) c b₀⟩ ha₀b₀).1
      have hx := (hsupp ⟨r.1 * 2 ^ i + a.1, mul_pow_two_add_lt hij r a⟩
        ⟨c.1 * 2 ^ j + b.1, mul_pow_two_add_lt (add_comm i j ▸ hij) c b⟩ hne).1
      have hdvd0 : 2 ^ i ∣ r.1 * 2 ^ i + a₀.1 := Nat.dvd_trans hpow (Nat.dvd_of_mod_eq_zero hx0)
      have hdvd : 2 ^ i ∣ r.1 * 2 ^ i + a.1 := Nat.dvd_trans hpow (Nat.dvd_of_mod_eq_zero hx)
      have hmod0 : a₀.1 % 2 ^ i = 0 := by
        simpa [Nat.mul_add_mod_self_right, Nat.add_mul_mod_self_right] using
          Nat.mod_eq_zero_of_dvd hdvd0
      have hmod : a.1 % 2 ^ i = 0 := by
        simpa [Nat.mul_add_mod_self_right, Nat.add_mul_mod_self_right] using
          Nat.mod_eq_zero_of_dvd hdvd
      rw [Nat.mod_eq_of_lt a₀.isLt] at hmod0
      rw [Nat.mod_eq_of_lt a.isLt] at hmod
      exact hab (Fin.ext (hmod.trans hmod0.symm))
    · push Not at hM
      have hzero : complementaryBlock k i j hij B r c = 0 := by ext a b; exact hM a b
      rw [hzero, Matrix.rank_zero]
      exact Nat.zero_le 1
  · have hj : j ≤ (k + 1) / 2 := by omega
    have hpow : 2 ^ j ∣ 2 ^ ((k + 1) / 2) := Nat.pow_dvd_pow 2 hj
    let M := complementaryBlock k i j hij B r c
    by_cases hM : ∃ a₀ b₀, M a₀ b₀ ≠ 0
    · obtain ⟨a₀, b₀, ha₀b₀⟩ := hM
      refine matrix_rank_le_one_of_single_col M b₀ fun a b hbb ↦ ?_
      by_contra hne
      have hy0 := (hsupp ⟨r.1 * 2 ^ i + a₀.1, mul_pow_two_add_lt hij r a₀⟩
        ⟨c.1 * 2 ^ j + b₀.1, mul_pow_two_add_lt (add_comm i j ▸ hij) c b₀⟩ ha₀b₀).2
      have hy := (hsupp ⟨r.1 * 2 ^ i + a.1, mul_pow_two_add_lt hij r a⟩
        ⟨c.1 * 2 ^ j + b.1, mul_pow_two_add_lt (add_comm i j ▸ hij) c b⟩ hne).2
      have hdvd0 : 2 ^ j ∣ c.1 * 2 ^ j + b₀.1 := Nat.dvd_trans hpow (Nat.dvd_of_mod_eq_zero hy0)
      have hdvd : 2 ^ j ∣ c.1 * 2 ^ j + b.1 := Nat.dvd_trans hpow (Nat.dvd_of_mod_eq_zero hy)
      have hmod0 : b₀.1 % 2 ^ j = 0 := by
        simpa [Nat.mul_add_mod_self_right, Nat.add_mul_mod_self_right] using
          Nat.mod_eq_zero_of_dvd hdvd0
      have hmod : b.1 % 2 ^ j = 0 := by
        simpa [Nat.mul_add_mod_self_right, Nat.add_mul_mod_self_right] using
          Nat.mod_eq_zero_of_dvd hdvd
      rw [Nat.mod_eq_of_lt b₀.isLt] at hmod0
      rw [Nat.mod_eq_of_lt b.isLt] at hmod
      exact hbb (Fin.ext (hmod.trans hmod0.symm))
    · push Not at hM
      have hzero : complementaryBlock k i j hij B r c = 0 := by ext a b; exact hM a b
      rw [hzero, Matrix.rank_zero]
      exact Nat.zero_le 1

end StructuredFamilies

end Papers.arxiv_2507_19290
