module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravabati Chingangbam, "On the statistical
   nature of Betti numbers and Euler characteristic of smooth random fields", arXiv:2507.06255,
   https://arxiv.org/abs/2507.06255v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2507_06255.HomologyAndBasis

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Ensemble Expectations, Variances, and Covariance of Topological Statistics

This module formalizes Sections 4B, 4B1, and the moment
identities of Section 5 of Pravabati Chingangbam, *On the statistical nature of
Betti numbers and Euler characteristic of smooth random fields* (`arXiv:2507.06255v1`):

1. **Random topological statistics in 2D and 3D**: for random basis multiplicities `m_j` (2D) or
   `m_{J⃗}` (3D) on a probability space `(Ω, P)`, the real-valued random variables
   `randBettiZero2D`, `randBettiOne2D`, `randEulerChar2D`, `randBettiSum2D` and their 3D
   counterparts (`randBettiZero3D`, `randBettiOne3D`, `randBettiTwo3D`, `randEulerChar3D`,
   `randBettiSum3D`).
2. **Ensemble expectations (Section 4B, lines 453–457)**: linearity of expectation yields
   `P[b₀] = ∑_j P[m_j]`, `P[b₁] = ∑_j j P[m_j]`, `P[χ] = ∑_j (1 - j) P[m_j]`, and
   `P[b_sum] = ∑_j (1 + j) P[m_j]`, with the analogous 3D identities.
3. **General variance–covariance identities and standard deviation ordering (Section 4B1,
   lines 472–473 and 509–510)**: for arbitrary `L²` random variables
   `b₀, b₁`, `Var[b₀ - b₁; P] = Var[b₀; P] + Var[b₁; P] - 2 cov[b₀, b₁; P]` and
   `Var[b₀ + b₁; P] = Var[b₀; P] + Var[b₁; P] + 2 cov[b₀, b₁; P]`. Whenever
   `cov[b₀, b₁; P] < 0`, `√Var[b_sum] < √(Var[b₀] + Var[b₁]) < √Var[χ]`.
4. **Exact variances and covariance under pairwise independence (Section 4B, repairing
   lines 462–479)**: when `m_j` are
   pairwise independent, off-diagonal cross-expectations cancel in `Var[X] = P[X²] - P[X]²`, giving
   `Var[b₀] = ∑_j Var[m_j]`, `Var[b₁] = ∑_j j² Var[m_j]`, `Var[χ] = ∑_j (1 - j)² Var[m_j]`,
   `Var[b_sum] = ∑_j (1 + j)² Var[m_j]`, and `cov[b₀, b₁] = ∑_j j Var[m_j] ≥ 0`.
5. **General covariance expansion and negative-covariance criterion (Section 4B1, lines
   517–528)**: exact bilinearity
   `cov[b₀, b₁] = ∑_{j,k} k cov[m_j, m_k]` and the algebraic rewrite
   `P[m_j²] - μ_j ∑_k μ_k = μ_j (μ_j + Var[m_j] / μ_j - ∑_k μ_k)`.

## Main declarations

* `Papers.arxiv_2507_06255.randBettiZero2D`,
  `Papers.arxiv_2507_06255.randBettiOne2D`,
  `Papers.arxiv_2507_06255.randEulerChar2D`,
  `Papers.arxiv_2507_06255.randBettiSum2D`.
* `Papers.arxiv_2507_06255.integral_randBetti0_2D`,
  `Papers.arxiv_2507_06255.integral_randBetti1_2D`,
  `Papers.arxiv_2507_06255.integral_randEulerChar_2D`,
  `Papers.arxiv_2507_06255.integral_randBettiSum_2D`.
* `Papers.arxiv_2507_06255.variance_sub_eq_add_sub_two_cov`,
  `Papers.arxiv_2507_06255.variance_add_eq_add_add_two_cov`,
  `Papers.arxiv_2507_06255.std_sub_gt_sqrt_add_std_sq`,
  `Papers.arxiv_2507_06255.std_add_lt_sqrt_add_std_sq`.
* `Papers.arxiv_2507_06255.variance_randBetti0_2D_of_pairwise_indep`,
  `Papers.arxiv_2507_06255.variance_randBetti1_2D_of_pairwise_indep`,
  `Papers.arxiv_2507_06255.variance_randEulerChar_2D_of_pairwise_indep`,
  `Papers.arxiv_2507_06255.variance_randBettiSum_2D_of_pairwise_indep`,
  `Papers.arxiv_2507_06255.covariance_randBetti0_randBetti1_2D_of_pairwise_indep`,
  `Papers.arxiv_2507_06255.covariance_randBetti0_randBetti1_2D_nonneg_of_pairwise_indep`.
* `Papers.arxiv_2507_06255.diag_secondMoment_sub_mean_mul_sum_eq`,
  `Papers.arxiv_2507_06255.sum_weighted_diag_neg_of_strict`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2507.06255v1`, Sections 4B, 4B1,
and 5):

* Ensemble expectations (Section 4B, lines 453–457): `integral_randBetti0_2D`,
  `integral_randBetti1_2D`, `integral_randEulerChar_2D`, `integral_randBettiSum_2D`.
* Variance–covariance relations (Section 4B, lines 472–473) and
  standard deviation inequalities (lines 509–510): `variance_sub_eq_add_sub_two_cov`,
  `variance_add_eq_add_add_two_cov`, `std_sub_gt_sqrt_add_std_sq`, `std_add_lt_sqrt_add_std_sq`.
* Repaired independent-multiplicity variances and covariance (Section 4B,
  lines 462–479): `variance_randBetti0_2D_of_pairwise_indep`,
  `variance_randBetti1_2D_of_pairwise_indep`, `variance_randEulerChar_2D_of_pairwise_indep`,
  `variance_randBettiSum_2D_of_pairwise_indep`,
  `covariance_randBetti0_randBetti1_2D_of_pairwise_indep`.
* Negative-covariance rewrite and strict criterion (Section 4B1, lines 517–528):
  `diag_secondMoment_sub_mean_mul_sum_eq`, `sum_weighted_diag_neg_of_strict`.

## Formalization Notes

In Section 4B (lines 462–479), the
paper omits the off-diagonal cross-expectation terms `+ ∑_{j ≠ k} w_j w_k P[m_j] P[m_k]` when
expanding `P[X²] - P[X]²` for independent `m_j`'s; with those terms included, independent
multiplicities yield `Var[∑_j w_j m_j] = ∑_j w_j² Var[m_j]` and
`cov[b₀, b₁] = ∑_j j Var[m_j] ≥ 0`. See `Papers.arxiv_2507_06255.ErrataCounterexamples` and
`README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2507_06255

/-! ### Random 2D topological statistics and ensemble expectations -/

/-- Random 2D zeroth Betti number `b₀(ω) = ∑_{j=0}^{j_max} m_j(ω)` for real-valued multiplicity
random variables `m : Fin (j_max + 1) → Ω → ℝ`. -/
def randBettiZero2D {Ω : Type*} {j_max : ℕ} (m : Fin (j_max + 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ j : Fin (j_max + 1), m j ω

/-- Definitional unfolding of `randBettiZero2D`. -/
theorem randBettiZero2D_def {Ω : Type*} {j_max : ℕ} (m : Fin (j_max + 1) → Ω → ℝ) (ω : Ω) :
    randBettiZero2D m ω = ∑ j : Fin (j_max + 1), m j ω := by
  rfl

/-- Random 2D first Betti number `b₁(ω) = ∑_{j=0}^{j_max} j * m_j(ω)`. -/
def randBettiOne2D {Ω : Type*} {j_max : ℕ} (m : Fin (j_max + 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ j : Fin (j_max + 1), (j : ℝ) * m j ω

/-- Definitional unfolding of `randBettiOne2D`. -/
theorem randBettiOne2D_def {Ω : Type*} {j_max : ℕ} (m : Fin (j_max + 1) → Ω → ℝ) (ω : Ω) :
    randBettiOne2D m ω = ∑ j : Fin (j_max + 1), (j : ℝ) * m j ω := by
  rfl

/-- Random 2D Euler characteristic `χ(ω) = b₀(ω) - b₁(ω)`. -/
def randEulerChar2D {Ω : Type*} {j_max : ℕ} (m : Fin (j_max + 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  randBettiZero2D m ω - randBettiOne2D m ω

/-- Definitional unfolding of `randEulerChar2D`. -/
theorem randEulerChar2D_def {Ω : Type*} {j_max : ℕ} (m : Fin (j_max + 1) → Ω → ℝ) (ω : Ω) :
    randEulerChar2D m ω = randBettiZero2D m ω - randBettiOne2D m ω := by
  rfl

/-- Random 2D Betti-number sum `b_sum(ω) = b₀(ω) + b₁(ω)`. -/
def randBettiSum2D {Ω : Type*} {j_max : ℕ} (m : Fin (j_max + 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  randBettiZero2D m ω + randBettiOne2D m ω

/-- Definitional unfolding of `randBettiSum2D`. -/
theorem randBettiSum2D_def {Ω : Type*} {j_max : ℕ} (m : Fin (j_max + 1) → Ω → ℝ) (ω : Ω) :
    randBettiSum2D m ω = randBettiZero2D m ω + randBettiOne2D m ω := by
  rfl

/-- Compatibility with integer-valued multiplicity realizations `M : Ω → Fin (j_max + 1) → ℕ`. -/
theorem natCast_betti_2D_eq_rand {Ω : Type*} {j_max : ℕ}
    (M : Ω → Fin (j_max + 1) → ℕ) (ω : Ω) :
    (bettiZero2D (M ω) : ℝ) = randBettiZero2D (fun j ω' ↦ (M ω' j : ℝ)) ω ∧
    (bettiOne2D (M ω) : ℝ) = randBettiOne2D (fun j ω' ↦ (M ω' j : ℝ)) ω ∧
    (eulerChar2D (M ω) : ℝ) = randEulerChar2D (fun j ω' ↦ (M ω' j : ℝ)) ω ∧
    (bettiSum2D (M ω) : ℝ) = randBettiSum2D (fun j ω' ↦ (M ω' j : ℝ)) ω := by
  simp [betti0_2D_def, betti1_2D_def, eulerChar_2D_def, bettiSum_2D_def, randBettiZero2D,
    randBettiOne2D, randEulerChar2D, randBettiSum2D]

/-- Pointwise weighted-sum expansion `χ(ω) = ∑_{j=0}^{j_max} (1 - j) m_j(ω)`. -/
theorem randEulerChar_2D_eq_sum {Ω : Type*} {j_max : ℕ}
    (m : Fin (j_max + 1) → Ω → ℝ) (ω : Ω) :
    randEulerChar2D m ω = ∑ j : Fin (j_max + 1), (1 - (j : ℝ)) * m j ω := by
  simp only [randEulerChar2D, randBettiZero2D, randBettiOne2D, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Pointwise weighted-sum expansion `b_sum(ω) = ∑_{j=0}^{j_max} (1 + j) m_j(ω)`. -/
theorem randBettiSum_2D_eq_sum {Ω : Type*} {j_max : ℕ}
    (m : Fin (j_max + 1) → Ω → ℝ) (ω : Ω) :
    randBettiSum2D m ω = ∑ j : Fin (j_max + 1), (1 + (j : ℝ)) * m j ω := by
  simp only [randBettiSum2D, randBettiZero2D, randBettiOne2D, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Ensemble expectation of `b₀` (Section 4B, line 453)**:
`P[b₀] = ∑_{j=0}^{j_max} P[m_j]`. -/
theorem integral_randBetti0_2D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {j_max : ℕ} {m : Fin (j_max + 1) → Ω → ℝ} (hm : ∀ j, Integrable (m j) P) :
    P[randBettiZero2D m] = ∑ j : Fin (j_max + 1), P[m j] := by
  unfold randBettiZero2D
  exact integral_finsetSum Finset.univ fun j _ ↦ hm j

/-- **Ensemble expectation of `b₁` (Section 4B, line 454)**:
`P[b₁] = ∑_{j=0}^{j_max} j * P[m_j]`. -/
theorem integral_randBetti1_2D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {j_max : ℕ} {m : Fin (j_max + 1) → Ω → ℝ} (hm : ∀ j, Integrable (m j) P) :
    P[randBettiOne2D m] = ∑ j : Fin (j_max + 1), (j : ℝ) * P[m j] := by
  unfold randBettiOne2D
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hm j).const_mul (j : ℝ)]
  refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul (j : ℝ) (m j)

/-- **Ensemble expectation of `χ` (Section 4B, line 455)**:
`P[χ] = ∑_{j=0}^{j_max} (1 - j) * P[m_j]`. -/
theorem integral_randEulerChar_2D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {j_max : ℕ} {m : Fin (j_max + 1) → Ω → ℝ} (hm : ∀ j, Integrable (m j) P) :
    P[randEulerChar2D m] = ∑ j : Fin (j_max + 1), (1 - (j : ℝ)) * P[m j] := by
  simp_rw [randEulerChar_2D_eq_sum]
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hm j).const_mul (1 - (j : ℝ))]
  refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul (1 - (j : ℝ)) (m j)

/-- **Ensemble expectation of `b_sum` (Section 4B, line 456)**:
`P[b_sum] = ∑_{j=0}^{j_max} (1 + j) * P[m_j]`. -/
theorem integral_randBettiSum_2D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {j_max : ℕ} {m : Fin (j_max + 1) → Ω → ℝ} (hm : ∀ j, Integrable (m j) P) :
    P[randBettiSum2D m] = ∑ j : Fin (j_max + 1), (1 + (j : ℝ)) * P[m j] := by
  simp_rw [randBettiSum_2D_eq_sum]
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hm j).const_mul (1 + (j : ℝ))]
  refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul (1 + (j : ℝ)) (m j)

/-! ### General variance–covariance formulas and standard deviation comparison -/

/-- **Variance of `X - Y` (Section 4B, line 472)**: for any square-integrable random variables
`X, Y`, `Var[X - Y; P] = Var[X; P] + Var[Y; P] - 2 cov[X, Y; P]`. -/
theorem variance_sub_eq_add_sub_two_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Var[fun ω ↦ X ω - Y ω; P] = Var[X; P] + Var[Y; P] - 2 * cov[X, Y; P] := by
  rw [variance_fun_sub hX hY]
  ring

/-- **Variance of `X + Y` (Section 4B, line 473)**: for any square-integrable random variables
`X, Y`, `Var[X + Y; P] = Var[X; P] + Var[Y; P] + 2 cov[X, Y; P]`. -/
theorem variance_add_eq_add_add_two_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Var[fun ω ↦ X ω + Y ω; P] = Var[X; P] + Var[Y; P] + 2 * cov[X, Y; P] := by
  rw [variance_fun_add hX hY]
  ring

/-- **Standard deviation inequality for `χ = b₀ - b₁` (line 509)**: whenever `b₀` and `b₁` are
negatively correlated (`cov[b₀, b₁; P] < 0`), `σ_χ > √(σ_{b₀}² + σ_{b₁}²)`. -/
theorem std_sub_gt_sqrt_add_std_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {b₀ b₁ : Ω → ℝ} (hb₀ : MemLp b₀ 2 P) (hb₁ : MemLp b₁ 2 P)
    (hcov : cov[b₀, b₁; P] < 0) :
    Real.sqrt (Var[b₀; P] + Var[b₁; P]) < Real.sqrt (Var[fun ω ↦ b₀ ω - b₁ ω; P]) := by
  have hsum_nn : 0 ≤ Var[b₀; P] + Var[b₁; P] :=
    add_nonneg (variance_nonneg b₀ P) (variance_nonneg b₁ P)
  have hlt : Var[b₀; P] + Var[b₁; P] < Var[fun ω ↦ b₀ ω - b₁ ω; P] := by
    rw [variance_sub_eq_add_sub_two_cov hb₀ hb₁]
    linarith
  exact Real.sqrt_lt_sqrt hsum_nn hlt

/-- **Standard deviation inequality for `b_sum = b₀ + b₁` (line 510)**: whenever `b₀` and `b₁` are
negatively correlated (`cov[b₀, b₁; P] < 0`), `σ_{b_sum} < √(σ_{b₀}² + σ_{b₁}²)`. -/
theorem std_add_lt_sqrt_add_std_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {b₀ b₁ : Ω → ℝ} (hb₀ : MemLp b₀ 2 P) (hb₁ : MemLp b₁ 2 P)
    (hcov : cov[b₀, b₁; P] < 0) :
    Real.sqrt (Var[fun ω ↦ b₀ ω + b₁ ω; P]) < Real.sqrt (Var[b₀; P] + Var[b₁; P]) := by
  have hadd_nn : 0 ≤ Var[fun ω ↦ b₀ ω + b₁ ω; P] := variance_nonneg _ P
  have hlt : Var[fun ω ↦ b₀ ω + b₁ ω; P] < Var[b₀; P] + Var[b₁; P] := by
    rw [variance_add_eq_add_add_two_cov hb₀ hb₁]
    linarith
  exact Real.sqrt_lt_sqrt hadd_nn hlt

/-! ### Exact variances and covariance under pairwise independence -/

/-- General weighted-sum variance for pairwise independent `L²` random variables:
`Var[∑_i w_i X_i; P] = ∑_i w_i² Var[X_i; P]`. -/
theorem variance_sum_const_mul_of_pairwise_indep {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] {w : ι → ℝ} {X : ι → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 P) (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j)) :
    Var[fun ω ↦ ∑ i : ι, w i * X i ω; P] = ∑ i : ι, w i ^ 2 * Var[X i; P] := by
  have hwX : ∀ i, MemLp (fun ω ↦ w i * X i ω) 2 P := fun i ↦ (hX i).const_mul (w i)
  rw [variance_fun_sum hwX]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [covariance_self (hwX i).aemeasurable, variance_const_mul]
  · intro j _ hji
    have hij : i ≠ j := hji.symm
    have hind_w : (fun ω ↦ w i * X i ω) ⟂ᵢ[P] (fun ω ↦ w j * X j ω) :=
      (hindep hij).comp (measurable_const_mul (w i)) (measurable_const_mul (w j))
    exact hind_w.covariance_eq_zero (hwX i) (hwX j)
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- **Repaired `Var[b₀]` under pairwise independence (Section 4B, line 462)**: for pairwise
independent `L²` multiplicities `m_j`, `Var[b₀; P] = ∑_{j=0}^{j_max} Var[m_j; P]`. -/
theorem variance_randBetti0_2D_of_pairwise_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {j_max : ℕ} {m : Fin (j_max + 1) → Ω → ℝ}
    (hm : ∀ j, MemLp (m j) 2 P) (hindep : Pairwise (fun j k ↦ m j ⟂ᵢ[P] m k)) :
    Var[randBettiZero2D m; P] = ∑ j : Fin (j_max + 1), Var[m j; P] := by
  have h :=
    variance_sum_const_mul_of_pairwise_indep (w := fun _ : Fin (j_max + 1) ↦ (1 : ℝ)) hm hindep
  have hfun : randBettiZero2D m = fun ω ↦ ∑ j : Fin (j_max + 1), (1 : ℝ) * m j ω := by
    ext ω
    simp [randBettiZero2D]
  rw [hfun]
  simpa using h

/-- **Repaired `Var[b₁]` under pairwise independence (Section 4B, line 463)**: for pairwise
independent `L²` multiplicities `m_j`, `Var[b₁; P] = ∑_{j=0}^{j_max} j² Var[m_j; P]`. -/
theorem variance_randBetti1_2D_of_pairwise_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {j_max : ℕ} {m : Fin (j_max + 1) → Ω → ℝ}
    (hm : ∀ j, MemLp (m j) 2 P) (hindep : Pairwise (fun j k ↦ m j ⟂ᵢ[P] m k)) :
    Var[randBettiOne2D m; P] = ∑ j : Fin (j_max + 1), (j : ℝ) ^ 2 * Var[m j; P] :=
  variance_sum_const_mul_of_pairwise_indep (w := fun j : Fin (j_max + 1) ↦ (j : ℝ)) hm hindep

/-- **Repaired `Var[χ]` under pairwise independence (Section 4B, line 464)**: for pairwise
independent `L²` multiplicities `m_j`, `Var[χ; P] = ∑_{j=0}^{j_max} (1 - j)² Var[m_j; P]`. -/
theorem variance_randEulerChar_2D_of_pairwise_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {j_max : ℕ} {m : Fin (j_max + 1) → Ω → ℝ}
    (hm : ∀ j, MemLp (m j) 2 P) (hindep : Pairwise (fun j k ↦ m j ⟂ᵢ[P] m k)) :
    Var[randEulerChar2D m; P] =
      ∑ j : Fin (j_max + 1), (1 - (j : ℝ)) ^ 2 * Var[m j; P] := by
  have hfun : randEulerChar2D m = fun ω ↦ ∑ j : Fin (j_max + 1), (1 - (j : ℝ)) * m j ω :=
    funext (randEulerChar_2D_eq_sum m)
  rw [hfun]
  exact variance_sum_const_mul_of_pairwise_indep
    (w := fun j : Fin (j_max + 1) ↦ 1 - (j : ℝ)) hm hindep

/-- **Repaired `Var[b_sum]` under pairwise independence (Section 4B, line 466)**: for pairwise
independent `L²` multiplicities `m_j`, `Var[b_sum; P] = ∑_{j=0}^{j_max} (1 + j)² Var[m_j; P]`. -/
theorem variance_randBettiSum_2D_of_pairwise_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {j_max : ℕ} {m : Fin (j_max + 1) → Ω → ℝ}
    (hm : ∀ j, MemLp (m j) 2 P) (hindep : Pairwise (fun j k ↦ m j ⟂ᵢ[P] m k)) :
    Var[randBettiSum2D m; P] =
      ∑ j : Fin (j_max + 1), (1 + (j : ℝ)) ^ 2 * Var[m j; P] := by
  have hfun : randBettiSum2D m = fun ω ↦ ∑ j : Fin (j_max + 1), (1 + (j : ℝ)) * m j ω :=
    funext (randBettiSum_2D_eq_sum m)
  rw [hfun]
  exact variance_sum_const_mul_of_pairwise_indep
    (w := fun j : Fin (j_max + 1) ↦ 1 + (j : ℝ)) hm hindep

/-- **General covariance expansion for `cov[b₀, b₁; P]`**: for any `L²` multiplicities `m_j`,
`cov[b₀, b₁; P] = ∑_{j=0}^{j_max} ∑_{k=0}^{j_max} k * cov[m_j, m_k; P]`. -/
theorem covariance_randBetti0_randBetti1_2D {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {j_max : ℕ} {m : Fin (j_max + 1) → Ω → ℝ}
    (hm : ∀ j, MemLp (m j) 2 P) :
    cov[randBettiZero2D m, randBettiOne2D m; P] =
      ∑ j : Fin (j_max + 1), ∑ k : Fin (j_max + 1), (k : ℝ) * cov[m j, m k; P] := by
  have hkm : ∀ k : Fin (j_max + 1), MemLp (fun ω ↦ (k : ℝ) * m k ω) 2 P :=
    fun k ↦ (hm k).const_mul (k : ℝ)
  unfold randBettiZero2D randBettiOne2D
  rw [covariance_fun_sum_fun_sum hm hkm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  exact covariance_const_mul_right (k : ℝ)

/-- **Repaired `cov[b₀, b₁; P]` under pairwise independence (Section 4B, line 478)**: when `m_j`
are pairwise independent, `cov[b₀, b₁; P] = ∑_{j=0}^{j_max} j * Var[m_j; P]`. -/
theorem covariance_randBetti0_randBetti1_2D_of_pairwise_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {j_max : ℕ} {m : Fin (j_max + 1) → Ω → ℝ}
    (hm : ∀ j, MemLp (m j) 2 P) (hindep : Pairwise (fun j k ↦ m j ⟂ᵢ[P] m k)) :
    cov[randBettiZero2D m, randBettiOne2D m; P] =
      ∑ j : Fin (j_max + 1), (j : ℝ) * Var[m j; P] := by
  rw [covariance_randBetti0_randBetti1_2D hm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · rw [covariance_self (hm j).aemeasurable]
  · intro k _ hkj
    rw [(hindep hkj.symm).covariance_eq_zero (hm j) (hm k), mul_zero]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Under pairwise independence of `m_j`, `cov[b₀, b₁; P] ≥ 0`, showing that negative covariance
between `b₀` and `b₁` requires cross-correlations among the `m_j`. -/
theorem covariance_randBetti0_randBetti1_2D_nonneg_of_pairwise_indep {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {j_max : ℕ}
    {m : Fin (j_max + 1) → Ω → ℝ} (hm : ∀ j, MemLp (m j) 2 P)
    (hindep : Pairwise (fun j k ↦ m j ⟂ᵢ[P] m k)) :
    0 ≤ cov[randBettiZero2D m, randBettiOne2D m; P] := by
  rw [covariance_randBetti0_randBetti1_2D_of_pairwise_indep hm hindep]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (Nat.cast_nonneg _) (variance_nonneg (m j) P)

/-! ### Algebraic rewrite and strict negative-covariance criterion (Section 4B1, lines 517–528) -/

/-- **Algebraic identity for the negative-covariance sum (Section 4B1, lines 517–521)**: for any
`L²` variable `X` with nonzero mean `μ = P[X] ≠ 0` and any `S : ℝ`,
`P[X²] - μ * S = μ * (μ + Var[X; P] / μ - S)`. -/
theorem diag_secondMoment_sub_mean_mul_sum_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (hmean : P[X] ≠ 0) (S : ℝ) :
    P[X ^ 2] - P[X] * S = P[X] * (P[X] + Var[X; P] / P[X] - S) := by
  rw [variance_eq_sub hX]
  field_simp [hmean]
  ring

/-- **Strict negative-sum criterion (Section 4B1, lines 521–526)**:
if `0 ≤ᵐ[P] m j` for all `j`, every positive-mean `j ≥ 1` satisfies
`P[m_j] + Var[m_j; P] / P[m_j] < ∑_k P[m_k]`, and at least one `j₀ ≥ 1` has `0 < P[m_{j₀}]`, then
`∑_{j=0}^{j_max} j * (P[m_j²] - P[m_j] * ∑_k P[m_k]) < 0`. -/
theorem sum_weighted_diag_neg_of_strict {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {j_max : ℕ} {m : Fin (j_max + 1) → Ω → ℝ}
    (hm : ∀ j, MemLp (m j) 2 P) (hnonneg : ∀ j, 0 ≤ᵐ[P] m j)
    (hstrict : ∀ j : Fin (j_max + 1), 1 ≤ (j : ℕ) → 0 < P[m j] →
      P[m j] + Var[m j; P] / P[m j] < ∑ k : Fin (j_max + 1), P[m k])
    (hex : ∃ j₀ : Fin (j_max + 1), 1 ≤ (j₀ : ℕ) ∧ 0 < P[m j₀]) :
    ∑ j : Fin (j_max + 1),
      (j : ℝ) * (P[m j ^ 2] - P[m j] * ∑ k : Fin (j_max + 1), P[m k]) < 0 := by
  let S : ℝ := ∑ k : Fin (j_max + 1), P[m k]
  have hterm_le : ∀ j : Fin (j_max + 1),
      (j : ℝ) * (P[m j ^ 2] - P[m j] * S) ≤ 0 := by
    intro j
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
    · simp [hj0]
    · have hmean_nn : 0 ≤ P[m j] := integral_nonneg_of_ae (hnonneg j)
      rcases hmean_nn.eq_or_lt with hmean0 | hmean_pos
      · have hae0 : m j =ᵐ[P] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (hnonneg j) ((hm j).integrable (by norm_num))).mp
            hmean0.symm
        have hae_sq0 : (fun ω ↦ m j ω ^ 2) =ᵐ[P] 0 := by
          filter_upwards [hae0] with ω hω
          simp [hω]
        have hsq0 : P[fun ω ↦ m j ω ^ 2] = 0 := integral_eq_zero_of_ae hae_sq0
        change (j : ℝ) * ((∫ ω, m j ω ^ 2 ∂P) - P[m j] * S) ≤ 0
        rw [hsq0, ← hmean0]
        simp
      · rw [diag_secondMoment_sub_mean_mul_sum_eq (hm j) hmean_pos.ne' S]
        have hlt : P[m j] + Var[m j; P] / P[m j] - S < 0 :=
          sub_lt_zero.mpr (hstrict j hjpos hmean_pos)
        have hprod_neg : P[m j] * (P[m j] + Var[m j; P] / P[m j] - S) < 0 :=
          mul_neg_of_pos_of_neg hmean_pos hlt
        exact le_of_lt (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hjpos) hprod_neg)
  obtain ⟨j₀, hj₀_ge, hj₀_pos⟩ := hex
  have hterm_lt : (j₀ : ℝ) * (P[m j₀ ^ 2] - P[m j₀] * S) < 0 := by
    rw [diag_secondMoment_sub_mean_mul_sum_eq (hm j₀) hj₀_pos.ne' S]
    have hlt : P[m j₀] + Var[m j₀; P] / P[m j₀] - S < 0 :=
      sub_lt_zero.mpr (hstrict j₀ hj₀_ge hj₀_pos)
    exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (by omega))
      (mul_neg_of_pos_of_neg hj₀_pos hlt)
  simpa using Finset.sum_lt_sum (fun j _ ↦ hterm_le j) ⟨j₀, Finset.mem_univ j₀, hterm_lt⟩

/-! ### 3D ensemble expectations and variances under pairwise independence (Section 5, line 841) -/

/-- Random 3D zeroth Betti number `b₀(ω) = ∑_{J⃗} m_{J⃗}(ω)`. -/
def randBettiZero3D {Ω : Type*} {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ J : BasisIndex3D j_max ℓ, m J ω

/-- Definitional unfolding of `randBettiZero3D`. -/
theorem randBettiZero3D_def {Ω : Type*} {j_max ℓ : ℕ}
    (m : BasisIndex3D j_max ℓ → Ω → ℝ) (ω : Ω) :
    randBettiZero3D m ω = ∑ J : BasisIndex3D j_max ℓ, m J ω := by rfl

/-- Random 3D first Betti number `b₁(ω) = ∑_{J⃗} (i + ∑_r (r + 1) j_r) m_{J⃗}(ω)`. -/
def randBettiOne3D {Ω : Type*} {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ J : BasisIndex3D j_max ℓ,
    ((J.handles : ℝ) + ∑ r : Fin ℓ, ((r : ℝ) + 1) * (J.multiplyConnectedCavities r : ℝ)) * m J ω

/-- Definitional unfolding of `randBettiOne3D`. -/
theorem randBettiOne3D_def {Ω : Type*} {j_max ℓ : ℕ}
    (m : BasisIndex3D j_max ℓ → Ω → ℝ) (ω : Ω) :
    randBettiOne3D m ω =
      ∑ J : BasisIndex3D j_max ℓ,
        ((J.handles : ℝ) + ∑ r : Fin ℓ, ((r : ℝ) + 1) * (J.multiplyConnectedCavities r : ℝ)) *
          m J ω := by rfl

/-- Random 3D second Betti number `b₂(ω) = ∑_{J⃗} (j₀ + ∑_r j_r) m_{J⃗}(ω)`. -/
def randBettiTwo3D {Ω : Type*} {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ J : BasisIndex3D j_max ℓ,
    ((J.sphericalCavities : ℝ) + ∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℝ)) * m J ω

/-- Definitional unfolding of `randBettiTwo3D`. -/
theorem randBettiTwo3D_def {Ω : Type*} {j_max ℓ : ℕ}
    (m : BasisIndex3D j_max ℓ → Ω → ℝ) (ω : Ω) :
    randBettiTwo3D m ω =
      ∑ J : BasisIndex3D j_max ℓ,
        ((J.sphericalCavities : ℝ) + ∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℝ)) *
          m J ω := by rfl

/-- Random 3D Euler characteristic `χ(ω) = b₀(ω) - b₁(ω) + b₂(ω)`. -/
def randEulerChar3D {Ω : Type*} {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → Ω → ℝ) (ω : Ω) : ℝ :=
  randBettiZero3D m ω - randBettiOne3D m ω + randBettiTwo3D m ω

/-- Definitional unfolding of `randEulerChar3D`. -/
theorem randEulerChar3D_def {Ω : Type*} {j_max ℓ : ℕ}
    (m : BasisIndex3D j_max ℓ → Ω → ℝ) (ω : Ω) :
    randEulerChar3D m ω = randBettiZero3D m ω - randBettiOne3D m ω + randBettiTwo3D m ω := by rfl

/-- Random 3D Betti-number sum `b_sum(ω) = b₀(ω) + b₁(ω) + b₂(ω)`. -/
def randBettiSum3D {Ω : Type*} {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → Ω → ℝ) (ω : Ω) : ℝ :=
  randBettiZero3D m ω + randBettiOne3D m ω + randBettiTwo3D m ω

/-- Definitional unfolding of `randBettiSum3D`. -/
theorem randBettiSum3D_def {Ω : Type*} {j_max ℓ : ℕ}
    (m : BasisIndex3D j_max ℓ → Ω → ℝ) (ω : Ω) :
    randBettiSum3D m ω = randBettiZero3D m ω + randBettiOne3D m ω + randBettiTwo3D m ω := by rfl

/-- Ensemble expectations of 3D Betti numbers `b₀, b₁, b₂` (Section 5, line 841). -/
theorem integral_randBetti_3D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {j_max ℓ : ℕ} {m : BasisIndex3D j_max ℓ → Ω → ℝ} (hm : ∀ J, Integrable (m J) P) :
    P[randBettiZero3D m] = ∑ J : BasisIndex3D j_max ℓ, P[m J] ∧
    P[randBettiOne3D m] = ∑ J : BasisIndex3D j_max ℓ,
      ((J.handles : ℝ) + ∑ r : Fin ℓ, ((r : ℝ) + 1) * (J.multiplyConnectedCavities r : ℝ)) *
        P[m J] ∧
    P[randBettiTwo3D m] = ∑ J : BasisIndex3D j_max ℓ,
      ((J.sphericalCavities : ℝ) + ∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℝ)) *
        P[m J] := by
  refine ⟨?_, ?_, ?_⟩
  · exact integral_finsetSum Finset.univ fun J _ ↦ hm J
  · unfold randBettiOne3D
    rw [integral_finsetSum Finset.univ fun J _ ↦ (hm J).const_mul _]
    refine Finset.sum_congr rfl fun J _ ↦ integral_const_mul _ (m J)
  · unfold randBettiTwo3D
    rw [integral_finsetSum Finset.univ fun J _ ↦ (hm J).const_mul _]
    refine Finset.sum_congr rfl fun J _ ↦ integral_const_mul _ (m J)

/-- Variances of 3D Betti numbers `b₀, b₁, b₂` under pairwise independent `L²` multiplicities
(Section 5, line 841). -/
theorem variance_randBetti_3D_of_pairwise_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {j_max ℓ : ℕ} {m : BasisIndex3D j_max ℓ → Ω → ℝ}
    (hm : ∀ J, MemLp (m J) 2 P) (hindep : Pairwise (fun J K ↦ m J ⟂ᵢ[P] m K)) :
    Var[randBettiZero3D m; P] = ∑ J : BasisIndex3D j_max ℓ, Var[m J; P] ∧
    Var[randBettiOne3D m; P] = ∑ J : BasisIndex3D j_max ℓ,
      ((J.handles : ℝ) + ∑ r : Fin ℓ, ((r : ℝ) + 1) * (J.multiplyConnectedCavities r : ℝ)) ^ 2 *
        Var[m J; P] ∧
    Var[randBettiTwo3D m; P] = ∑ J : BasisIndex3D j_max ℓ,
      ((J.sphericalCavities : ℝ) + ∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℝ)) ^ 2 *
        Var[m J; P] := by
  refine ⟨?_, ?_, ?_⟩
  · have h := variance_sum_const_mul_of_pairwise_indep
      (w := fun _ : BasisIndex3D j_max ℓ ↦ (1 : ℝ)) hm hindep
    have hfun : randBettiZero3D m = fun ω ↦ ∑ J : BasisIndex3D j_max ℓ, (1 : ℝ) * m J ω := by
      ext ω
      simp [randBettiZero3D]
    rw [hfun]
    simpa using h
  · exact variance_sum_const_mul_of_pairwise_indep hm hindep
  · exact variance_sum_const_mul_of_pairwise_indep hm hindep

end Papers.arxiv_2507_06255
