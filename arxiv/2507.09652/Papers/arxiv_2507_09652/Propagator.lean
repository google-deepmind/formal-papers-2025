module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, Niklas Boers,
   "Machine-Precision Prediction of Low-Dimensional Chaotic Systems from Noise-Free Data",
   arXiv:2507.09652 (v1), https://arxiv.org/abs/2507.09652. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2507_09652.Setup
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Polynomial Propagator Forecast

Formalization of the multivariate monomial feature map, feature-dimension combinatorics, ordinary
least squares (OLS) polynomial propagator estimator, multi-step autoregressive forecast, Euclidean
least-squares optimality, and exact recovery of bounded-degree polynomial propagators for
`arXiv:2507.09652v2` (*"Machine-Precision Prediction of Low-Dimensional Chaotic Systems from
Noise-Free Data"* by Christof Schötz and Niklas Boers), proved under standard Lean axioms.

## Main declarations

- **Multivariate monomial features and parameter counts**:
  - `Papers.arxiv_2507_09652.MonomialIdx`,
    `Papers.arxiv_2507_09652.instFintypeMonomialIdx`,
    `Papers.arxiv_2507_09652.polyFeature`,
    `Papers.arxiv_2507_09652.polyFeature_eq_eval_monomial`,
    `Papers.arxiv_2507_09652.polyFeature_zero_idx`,
    `Papers.arxiv_2507_09652.polyFeature_single`.
  - `Papers.arxiv_2507_09652.card_monomialIdx`,
    `Papers.arxiv_2507_09652.factorial_mul_card_monomialIdx`,
    `Papers.arxiv_2507_09652.card_monomialIdx_eq_div_factorial`.
  - `Papers.arxiv_2507_09652.card_monomialIdx_three_two`,
    `Papers.arxiv_2507_09652.monomialIdxThreeTwo`,
    `Papers.arxiv_2507_09652.bijective_monomialIdxThreeTwo`,
    `Papers.arxiv_2507_09652.polyFeature_monomialIdxThreeTwo`,
    `Papers.arxiv_2507_09652.card_monomialIdx_three_eight`,
    `Papers.arxiv_2507_09652.card_monomialIdx_three_sixteen`,
    `Papers.arxiv_2507_09652.two_mul_three_mul_card_monomialIdx_three`,
    `Papers.arxiv_2507_09652.three_mul_card_monomialIdx_three_eq_div_two`,
    `Papers.arxiv_2507_09652.three_mul_card_monomialIdx_three_le_of_le_sixteen`.
- **Stacked design/target matrices, OLS estimator, and autoregressive forecast**:
  - `Papers.arxiv_2507_09652.designMatrix`,
    `Papers.arxiv_2507_09652.targetMatrix`,
    `Papers.arxiv_2507_09652.olsCoefficients`,
    `Papers.arxiv_2507_09652.estimatedPropagator`,
    `Papers.arxiv_2507_09652.propagatorForecast`,
    `Papers.arxiv_2507_09652.propagatorForecast_eq_iterate`,
    `Papers.arxiv_2507_09652.propagatorForecast_flowOfLipschitz`,
    `Papers.arxiv_2507_09652.propagatorForecast_flowOfLipschitz_eq_sequentialTestState`.
- **Gram invertibility and Euclidean least-squares optimality**:
  - `Papers.arxiv_2507_09652.isUnit_transpose_mul_self_iff`,
    `Papers.arxiv_2507_09652.isUnit_designMatrix_gram_iff`,
    `Papers.arxiv_2507_09652.isLeastSquaresSol_olsCoefficients`,
    `Papers.arxiv_2507_09652.eq_olsCoefficients_of_isLeastSquaresSol`,
    `Papers.arxiv_2507_09652.isLeastSquaresSol_iff_eq_olsCoefficients`,
    `Papers.arxiv_2507_09652.sum_norm_sub_estimatedPropagator_olsCoefficients_le`,
    `Papers.arxiv_2507_09652.sum_norm_sub_estimatedPropagator_eq_iff`.
- **Polynomial propagator representation, exact OLS recovery, and non-degeneracy**:
  - `Papers.arxiv_2507_09652.evalPolyMap`,
    `Papers.arxiv_2507_09652.evalPolyMap_eq_estimatedPropagator`,
    `Papers.arxiv_2507_09652.targetMatrix_eq_designMatrix_mul_coeff`,
    `Papers.arxiv_2507_09652.olsCoefficients_eq_coeff`,
    `Papers.arxiv_2507_09652.estimatedPropagator_olsCoefficients_eq_evalPolyMap`,
    `Papers.arxiv_2507_09652.propagatorForecast_olsCoefficients_eq`,
    `Papers.arxiv_2507_09652.seqValidPredictionTime_olsCoefficients_eq`,
    `Papers.arxiv_2507_09652.exists_nondegenerate_poly_propagator_ols_recovery`.

## Source correspondence

- `arXiv:2507.09652v2` (`sec_setup.tex`):
  - Multivariate monomial feature map $\xi_p : \mathbb{R}^d \to \mathbb{R}^D$, quadratic example
    $\xi_2(s_1, s_2, s_3)$, and combinatorial feature counts $D = \binom{d+p}{d} =
    \frac{(d+p)!}{d!\,p!}$ ($D = 165$ for $d = 3, p = 8$; $D = 969$ for $d = 3, p = 16$):
    `MonomialIdx`, `polyFeature`, `polyFeature_eq_eval_monomial`, `card_monomialIdx`,
    `card_monomialIdx_eq_div_factorial`, `card_monomialIdx_three_two`,
    `polyFeature_monomialIdxThreeTwo`, `card_monomialIdx_three_eight`,
    `card_monomialIdx_three_sixteen`.
  - Stacked feature/target matrices $X, Y$, OLS coefficient estimator
    $\hat\beta = (X^\top X)^{-1} X^\top Y$, estimated propagator
    $\hat\Phi_{\Delta t}(s) = \hat\beta^\top \xi_p(s)$, autoregressive forecast
    $\hat z_j = \hat\Phi_{\Delta t}(\hat z_{j-1})$, least-squares optimality, and exact recovery
    of degree-$\le p$ polynomial propagators: `designMatrix`, `targetMatrix`, `olsCoefficients`,
    `estimatedPropagator`, `propagatorForecast`, `isLeastSquaresSol_olsCoefficients`,
    `evalPolyMap_eq_estimatedPropagator`, `olsCoefficients_eq_coeff`,
    `propagatorForecast_olsCoefficients_eq`.
- `arXiv:2507.09652v2` (`sec_intro.tex`):
  - Parameter count $\frac{1}{2}(p+1)(p+2)(p+3)$ for degree-$p$ polynomials $\mathbb{R}^3 \to
    \mathbb{R}^3$, bounded strictly below $3 \cdot 10^3$ for $p \le 16$:
    `two_mul_three_mul_card_monomialIdx_three`, `three_mul_card_monomialIdx_three_eq_div_two`,
    `three_mul_card_monomialIdx_three_le_of_le_sixteen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_09652

open scoped Matrix

/-! ### Multivariate Monomial Feature Map and Feature Counts -/

/-- Canonical index type of exponent multi-indices $\alpha \in \mathbb{N}_0^d$ of total degree at
most $p$, matching the basis index type of `MvPolynomial.basisRestrictTotalDegree (Fin d) ℝ p`. -/
abbrev MonomialIdx (d p : ℕ) : Type :=
  {α : Fin d →₀ ℕ // α.degree ≤ p}

/-- Computable `Fintype` enumeration of `MonomialIdx d p` as the disjoint union of exponent
antidiagonals of total degree `0, ..., p`. -/
scoped instance instFintypeMonomialIdx (d p : ℕ) : Fintype (MonomialIdx d p) :=
  Fintype.ofFinset (p := {α : Fin d →₀ ℕ | α.degree ≤ p})
    ((Finset.range (p + 1)).biUnion ((Finset.univ : Finset (Fin d)).finsuppAntidiag ·))
    fun α ↦ by
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag,
        Finset.subset_univ, and_true, Set.mem_ofPred_eq, ← Finsupp.degree_eq_sum]
      exact ⟨fun ⟨k, hk, hα⟩ ↦ by omega, fun hle ↦ ⟨α.degree, Nat.lt_succ_of_le hle, rfl⟩⟩

/-- Multivariate monomial feature map $\xi_p(s)_\alpha = \prod_{k=1}^d s_k^{\alpha_k}$ for state
`s : EuclideanSpace ℝ (Fin d)` and multi-index `α : MonomialIdx d p`. -/
def polyFeature {d : ℕ} (p : ℕ) (s : EuclideanSpace ℝ (Fin d)) (α : MonomialIdx d p) : ℝ :=
  ∏ k : Fin d, (s k) ^ (α.1 k)

/-- Definitional formula for `polyFeature`. -/
theorem polyFeature_def {d : ℕ} (p : ℕ) (s : EuclideanSpace ℝ (Fin d)) :
    polyFeature p s = fun α : MonomialIdx d p ↦ ∏ k : Fin d, (s k) ^ (α.1 k) := by rfl

/-- Evaluation lemma for `polyFeature`. -/
@[simp, grind =]
theorem polyFeature_apply {d : ℕ} (p : ℕ) (s : EuclideanSpace ℝ (Fin d)) (α : MonomialIdx d p) :
    polyFeature p s α = ∏ k : Fin d, (s k) ^ (α.1 k) := by rfl

/-- Each entry of `polyFeature p s` coincides with evaluating the corresponding unit-coefficient
multivariate monomial `MvPolynomial.monomial α.1 1` at `s.ofLp`. -/
theorem polyFeature_eq_eval_monomial {d : ℕ} (p : ℕ) (s : EuclideanSpace ℝ (Fin d))
    (α : MonomialIdx d p) :
    polyFeature p s α = MvPolynomial.eval s.ofLp (MvPolynomial.monomial α.1 1) := by
  rw [polyFeature_apply, MvPolynomial.eval_monomial, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]

/-- At the zero exponent multi-index `0`, `polyFeature` evaluates to the constant feature `1`. -/
theorem polyFeature_zero_idx {d : ℕ} (p : ℕ) (s : EuclideanSpace ℝ (Fin d)) :
    polyFeature p s ⟨0, by simp⟩ = 1 := by
  simp [polyFeature_apply]

/-- At a single-variable multi-index `Finsupp.single k e` (`e ≤ p`), `polyFeature` evaluates to
`(s k) ^ e`. -/
theorem polyFeature_single {d : ℕ} (p : ℕ) (s : EuclideanSpace ℝ (Fin d))
    (k : Fin d) {e : ℕ} (he : e ≤ p) :
    polyFeature p s ⟨Finsupp.single k e, by simpa using he⟩ = (s k) ^ e := by
  rw [polyFeature_apply]
  rw [Finset.prod_eq_single k]
  · simp
  · intro j _ hjk
    simp [Finsupp.single_eq_of_ne hjk]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- The number of multivariate monomial features of degree at most `p` in `d` variables is
$\binom{d + p}{d}$. -/
theorem card_monomialIdx (d p : ℕ) :
    Fintype.card (MonomialIdx d p) = (d + p).choose d := by
  have hcard :
      Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p) =
        Fintype.card (MonomialIdx d p) :=
    Module.finrank_eq_card_basis (MvPolynomial.basisRestrictTotalDegree (Fin d) ℝ p)
  have hfinrank := TauCeti.finrank_restrictTotalDegree (Fin d) ℝ p
  rw [Fintype.card_fin, Nat.add_comm p d] at hfinrank
  exact hcard.symm.trans hfinrank

/-- Clearing-denominators factorial identity $(d!\,p!)\,D = (d + p)!$ for the feature dimension
$D = |\mathrm{MonomialIdx}(d, p)|$. -/
theorem factorial_mul_card_monomialIdx (d p : ℕ) :
    (d.factorial * p.factorial) * Fintype.card (MonomialIdx d p) = (d + p).factorial := by
  rw [card_monomialIdx]
  have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right d p)
  rw [Nat.add_sub_cancel_left] at hchoose
  linarith

/-- Factorial-ratio formula $D = \frac{(d + p)!}{d!\,p!}$ for the number of monomial features. -/
theorem card_monomialIdx_eq_div_factorial (d p : ℕ) :
    Fintype.card (MonomialIdx d p) = (d + p).factorial / (d.factorial * p.factorial) := by
  have hpos : 0 < d.factorial * p.factorial :=
    Nat.mul_pos (Nat.factorial_pos d) (Nat.factorial_pos p)
  rw [← factorial_mul_card_monomialIdx d p, Nat.mul_div_cancel_left _ hpos]

/-- In $d = 3$ dimensions with maximal degree $p = 2$, there are $D = 10$ monomial features. -/
theorem card_monomialIdx_three_two : Fintype.card (MonomialIdx 3 2) = 10 := by
  rw [card_monomialIdx]
  decide

/-- Explicit ordering of the $10$ degree-$\le 2$ exponent multi-indices on $\mathbb{R}^3$ matching
$(1, s_0, s_1, s_2, s_0 s_1, s_1 s_2, s_0 s_2, s_0^2, s_1^2, s_2^2)$. -/
noncomputable def monomialIdxThreeTwo : Fin 10 → MonomialIdx 3 2 :=
  ![⟨0, by simp⟩,
    ⟨Finsupp.single 0 1, by simp⟩,
    ⟨Finsupp.single 1 1, by simp⟩,
    ⟨Finsupp.single 2 1, by simp⟩,
    ⟨Finsupp.single 0 1 + Finsupp.single 1 1, by simp⟩,
    ⟨Finsupp.single 1 1 + Finsupp.single 2 1, by simp⟩,
    ⟨Finsupp.single 0 1 + Finsupp.single 2 1, by simp⟩,
    ⟨Finsupp.single 0 2, by simp⟩,
    ⟨Finsupp.single 1 2, by simp⟩,
    ⟨Finsupp.single 2 2, by simp⟩]

/-- The $10$-element listing `monomialIdxThreeTwo` is a bijection `Fin 10 ≃ MonomialIdx 3 2`. -/
theorem bijective_monomialIdxThreeTwo : Function.Bijective monomialIdxThreeTwo := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · refine Function.Injective.of_comp
      (f := fun α : MonomialIdx 3 2 ↦ (α.1 0, α.1 1, α.1 2)) ?_
    have hcomp :
        (fun α : MonomialIdx 3 2 ↦ (α.1 0, α.1 1, α.1 2)) ∘ monomialIdxThreeTwo =
          ![(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0),
            (0, 1, 1), (1, 0, 1), (2, 0, 0), (0, 2, 0), (0, 0, 2)] := by
      funext j; fin_cases j <;> simp [monomialIdxThreeTwo]
    rw [hcomp]
    decide
  · rw [Fintype.card_fin, card_monomialIdx_three_two]

/-- Evaluating `polyFeature 2 s` along `monomialIdxThreeTwo` produces the exact quadratic feature
tuple $(1, s_0, s_1, s_2, s_0 s_1, s_1 s_2, s_0 s_2, s_0^2, s_1^2, s_2^2)$ on $\mathbb{R}^3$. -/
theorem polyFeature_monomialIdxThreeTwo (s : EuclideanSpace ℝ (Fin 3)) :
    (fun i : Fin 10 ↦ polyFeature 2 s (monomialIdxThreeTwo i)) =
      ![1, s 0, s 1, s 2, s 0 * s 1, s 1 * s 2, s 0 * s 2,
        (s 0) ^ 2, (s 1) ^ 2, (s 2) ^ 2] := by
  funext i
  fin_cases i <;>
    simp [monomialIdxThreeTwo, polyFeature_apply, Fin.prod_univ_three]

/-- In $d = 3$ dimensions with maximal degree $p = 8$, there are $D = 165$ monomial features. -/
theorem card_monomialIdx_three_eight : Fintype.card (MonomialIdx 3 8) = 165 := by
  rw [card_monomialIdx]
  decide

/-- In $d = 3$ dimensions with maximal degree $p = 16$, there are $D = 969$ monomial features. -/
theorem card_monomialIdx_three_sixteen : Fintype.card (MonomialIdx 3 16) = 969 := by
  rw [card_monomialIdx]
  decide

/-- Twice the total number of scalar coefficients $3 D$ of a degree-$p$ polynomial map
$\mathbb{R}^3 \to \mathbb{R}^3$ equals $(p + 1)(p + 2)(p + 3)$. -/
theorem two_mul_three_mul_card_monomialIdx_three (p : ℕ) :
    2 * (3 * Fintype.card (MonomialIdx 3 p)) = (p + 1) * (p + 2) * (p + 3) := by
  have hfact := factorial_mul_card_monomialIdx 3 p
  have h3 : (3 : ℕ).factorial = 6 := by decide
  have hadd : (3 + p).factorial = (p + 3) * ((p + 2) * ((p + 1) * p.factorial)) := by
    rw [Nat.add_comm 3 p, Nat.factorial_succ (p + 2), Nat.factorial_succ (p + 1),
      Nat.factorial_succ p]
  rw [h3, hadd] at hfact
  have hmul : p.factorial * (2 * (3 * Fintype.card (MonomialIdx 3 p))) =
      p.factorial * ((p + 1) * (p + 2) * (p + 3)) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos p) hmul

/-- A polynomial map $\mathbb{R}^3 \to \mathbb{R}^3$ of degree at most $p$ has
$\frac{1}{2}(p + 1)(p + 2)(p + 3)$ scalar coefficients. -/
theorem three_mul_card_monomialIdx_three_eq_div_two (p : ℕ) :
    3 * Fintype.card (MonomialIdx 3 p) = (p + 1) * (p + 2) * (p + 3) / 2 := by
  rw [← two_mul_three_mul_card_monomialIdx_three p, Nat.mul_div_cancel_left _ (by decide)]

/-- Every polynomial map $\mathbb{R}^3 \to \mathbb{R}^3$ of degree $p \le 16$ has strictly fewer
than $3000$ scalar parameters ($2907$ at $p = 16$). -/
theorem three_mul_card_monomialIdx_three_le_of_le_sixteen {p : ℕ} (hp : p ≤ 16) :
    3 * Fintype.card (MonomialIdx 3 p) < 3000 := by
  have htwo := two_mul_three_mul_card_monomialIdx_three p
  have hprod : (p + 1) * (p + 2) * (p + 3) ≤ 17 * 18 * 19 := by
    have h1 : p + 1 ≤ 17 := by omega
    have h2 : p + 2 ≤ 18 := by omega
    have h3 : p + 3 ≤ 19 := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  omega

/-! ### Stacked Design and Target Matrices, OLS Estimator, and Multi-Step Forecast -/

/-- Stacked $(m \times D)$ monomial design matrix $X$ whose $i$-th row is $\xi_p(y_i)$ for the
first $m$ observations $y_0, \dots, y_{m-1}$ of a length-$(m + 1)$ sample `y`. -/
def designMatrix {d m : ℕ} (p : ℕ) (y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin m) (MonomialIdx d p) ℝ :=
  Matrix.of fun i α ↦ polyFeature p (y i.castSucc) α

/-- Definitional formula for `designMatrix`. -/
theorem designMatrix_def {d m : ℕ} (p : ℕ) (y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    designMatrix p y = Matrix.of fun i α ↦ polyFeature p (y i.castSucc) α := by rfl

/-- Entrywise evaluation of `designMatrix`. -/
@[simp, grind =]
theorem designMatrix_apply {d m : ℕ} (p : ℕ) (y : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (i : Fin m) (α : MonomialIdx d p) :
    designMatrix p y i α = polyFeature p (y i.castSucc) α := by rfl

/-- Stacked $(m \times d)$ target matrix $Y$ whose $i$-th row is the successor state $y_{i+1}$
of a length-$(m + 1)$ sample `y`. -/
def targetMatrix {d m : ℕ} (y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun i k ↦ y i.succ k

/-- Definitional formula for `targetMatrix`. -/
theorem targetMatrix_def {d m : ℕ} (y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    targetMatrix y = Matrix.of fun i k ↦ y i.succ k := by rfl

/-- Entrywise evaluation of `targetMatrix`. -/
@[simp, grind =]
theorem targetMatrix_apply {d m : ℕ} (y : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (i : Fin m) (k : Fin d) :
    targetMatrix y i k = y i.succ k := by rfl

/-- Ordinary least squares (OLS) regression coefficient matrix
$\hat\beta = (X^\top X)^{-1} X^\top Y \in \mathbb{R}^{D \times d}$. -/
noncomputable def olsCoefficients {d m : ℕ} (p : ℕ)
    (y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    Matrix (MonomialIdx d p) (Fin d) ℝ :=
  let X := designMatrix p y
  (Xᵀ * X)⁻¹ * Xᵀ * targetMatrix y

/-- Definitional formula for `olsCoefficients`. -/
theorem olsCoefficients_def {d m : ℕ} (p : ℕ)
    (y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    olsCoefficients p y =
      ((designMatrix p y)ᵀ * designMatrix p y)⁻¹ * (designMatrix p y)ᵀ * targetMatrix y := by
  rfl

/-- Estimated polynomial propagator $\hat\Phi(s) = \beta^\top \xi_p(s)$ parameterized by a
coefficient matrix `β : Matrix (MonomialIdx d p) (Fin d) ℝ`. -/
def estimatedPropagator {d p : ℕ} (β : Matrix (MonomialIdx d p) (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (βᵀ *ᵥ polyFeature p s)

/-- Definitional formula for `estimatedPropagator`. -/
theorem estimatedPropagator_def {d p : ℕ} (β : Matrix (MonomialIdx d p) (Fin d) ℝ) :
    estimatedPropagator β = fun s ↦ WithLp.toLp 2 (βᵀ *ᵥ polyFeature p s) := by rfl

/-- Evaluation lemma for `estimatedPropagator`. -/
@[simp, grind =]
theorem estimatedPropagator_apply {d p : ℕ} (β : Matrix (MonomialIdx d p) (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    estimatedPropagator β s = WithLp.toLp 2 (βᵀ *ᵥ polyFeature p s) := by rfl

/-- Coordinatewise expansion of `estimatedPropagator β s` at output coordinate `k : Fin d`. -/
theorem estimatedPropagator_coord {d p : ℕ} (β : Matrix (MonomialIdx d p) (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    estimatedPropagator β s k = ∑ α : MonomialIdx d p, β α k * polyFeature p s α := by
  rw [estimatedPropagator_apply]
  simp [Matrix.mulVec, dotProduct]

/-- Multi-step autoregressive forecast $\hat z_0 = z_0$, $\hat z_{j+1} = \Phi(\hat z_j)$ obtained
by iterating a state-space propagator `Φ` from initial state `z₀`. -/
def propagatorForecast {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => z₀
  | j + 1 => Φ (propagatorForecast Φ z₀ j)

/-- Base-step evaluation `propagatorForecast Φ z₀ 0 = z₀`. -/
@[simp, grind =]
theorem propagatorForecast_zero {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    propagatorForecast Φ z₀ 0 = z₀ := by rfl

/-- One-step recursion `propagatorForecast Φ z₀ (j + 1) = Φ (propagatorForecast Φ z₀ j)`. -/
@[simp, grind =]
theorem propagatorForecast_succ {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z₀ : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    propagatorForecast Φ z₀ (j + 1) = Φ (propagatorForecast Φ z₀ j) := by rfl

/-- Single-step evaluation `propagatorForecast Φ z₀ 1 = Φ z₀`. -/
theorem propagatorForecast_one {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    propagatorForecast Φ z₀ 1 = Φ z₀ := by rfl

/-- Equivalence between `propagatorForecast Φ z₀ j` and function iteration `Φ^[j] z₀`. -/
theorem propagatorForecast_eq_iterate {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z₀ : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    propagatorForecast Φ z₀ j = Φ^[j] z₀ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [propagatorForecast_succ, ih, Function.iterate_succ_apply']

/-- Iterating the exact Lipschitz ODE flow propagator `TauCeti.flowOfLipschitz f hf dt` from any
initial point `u t₀` along a solution `u` reproduces `u (t₀ + j * dt)` (random test mode). -/
theorem propagatorForecast_flowOfLipschitz {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K : NNReal} (hf : LipschitzWith K f)
    {u : ℝ → EuclideanSpace ℝ (Fin d)} (hu : IsOdeSolution f u)
    (t₀ dt : ℝ) (j : ℕ) :
    propagatorForecast (TauCeti.flowOfLipschitz f hf dt) (u t₀) j =
      u (t₀ + (j : ℝ) * dt) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [propagatorForecast_succ, ih, ← flowOfLipschitz_propagator_step hf hu]
    push_cast
    ring_nf

/-- Iterating the exact Lipschitz ODE flow propagator from `u 0` reproduces the sequential test
trajectory `sequentialTestState u dt` (sequential test mode). -/
theorem propagatorForecast_flowOfLipschitz_eq_sequentialTestState {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K : NNReal} (hf : LipschitzWith K f)
    {u : ℝ → EuclideanSpace ℝ (Fin d)} (hu : IsOdeSolution f u) (dt : ℝ) :
    propagatorForecast (TauCeti.flowOfLipschitz f hf dt) (u 0) =
      sequentialTestState u dt := by
  funext j
  rw [propagatorForecast_flowOfLipschitz hf hu 0 dt j, zero_add, sequentialTestState_apply]

/-! ### Gram Invertibility and Euclidean Least-Squares Optimality -/

/-- A real Gram matrix `Aᵀ * A` is invertible (`IsUnit`) if and only if `A.mulVec` has trivial
kernel (`∀ v, A *ᵥ v = 0 → v = 0`). -/
theorem isUnit_transpose_mul_self_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    IsUnit (Aᵀ * A) ↔ ∀ v : n → ℝ, A *ᵥ v = 0 → v = 0 := by
  constructor
  · intro hA v hv
    have hdet : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hA
    calc
      v = (1 : Matrix n n ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = ((Aᵀ * A)⁻¹ * (Aᵀ * A)) *ᵥ v := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ (A *ᵥ v)) := by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = 0 := by simp [hv]
  · intro hinj
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨v, hvne, hgram⟩
    apply hvne
    apply hinj
    have hdot : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = 0 := by
      calc
        (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = ((A *ᵥ v) ᵥ* A) ⬝ᵥ v := Matrix.dotProduct_mulVec _ A v
        _ = (Aᵀ *ᵥ (A *ᵥ v)) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
        _ = ((Aᵀ * A) *ᵥ v) ⬝ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by simp [hgram]
    ext i
    have hsum : ∑ j : m, (A *ᵥ v) j * (A *ᵥ v) j = 0 := hdot
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg ((A *ᵥ v) j))).mp
      hsum i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi

/-- Invertibility characterization for the polynomial design Gram matrix
`(designMatrix p y)ᵀ * designMatrix p y`. -/
theorem isUnit_designMatrix_gram_iff {d m : ℕ} (p : ℕ)
    (y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    IsUnit ((designMatrix p y)ᵀ * designMatrix p y) ↔
      ∀ v : MonomialIdx d p → ℝ, designMatrix p y *ᵥ v = 0 → v = 0 :=
  isUnit_transpose_mul_self_iff (designMatrix p y)

/-- Column-vector extraction for `olsCoefficients`: the `k`-th column equals
`((Xᵀ * X)⁻¹ * Xᵀ) *ᵥ (fun i ↦ targetMatrix y i k)`. -/
private theorem olsCoefficients_col_eq_mulVec {d m : ℕ} (p : ℕ)
    (y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (fun α : MonomialIdx d p ↦ olsCoefficients p y α k) =
      (((designMatrix p y)ᵀ * designMatrix p y)⁻¹ * (designMatrix p y)ᵀ) *ᵥ
        (fun i : Fin m ↦ targetMatrix y i k) := by
  ext α
  simp [olsCoefficients_def, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- When `(designMatrix p y)ᵀ * designMatrix p y` is invertible, each column `k : Fin d` of
`olsCoefficients p y` solves the Euclidean least-squares problem `Matrix.IsLeastSquaresSol` for
`designMatrix p y` and the `k`-th target column. -/
theorem isLeastSquaresSol_olsCoefficients {d m : ℕ} (p : ℕ)
    (y : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y)) (k : Fin d) :
    (designMatrix p y).IsLeastSquaresSol
      (WithLp.toLp 2 fun i : Fin m ↦ targetMatrix y i k)
      (WithLp.toLp 2 fun α : MonomialIdx d p ↦ olsCoefficients p y α k) := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [olsCoefficients_col_eq_mulVec]
  set X := designMatrix p y
  have hdet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hX
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Uniqueness of the coordinatewise Euclidean least-squares minimizer when
`(designMatrix p y)ᵀ * designMatrix p y` is invertible: any solution `b` equals the `k`-th column
of `olsCoefficients p y`. -/
theorem eq_olsCoefficients_of_isLeastSquaresSol {d m : ℕ} (p : ℕ)
    (y : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y)) (k : Fin d)
    {b : EuclideanSpace ℝ (MonomialIdx d p)}
    (hb : (designMatrix p y).IsLeastSquaresSol
      (WithLp.toLp 2 fun i : Fin m ↦ targetMatrix y i k) b) :
    b = WithLp.toLp 2 fun α : MonomialIdx d p ↦ olsCoefficients p y α k := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec] at hb
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hb
  apply (WithLp.ofLp_injective 2)
  rw [WithLp.ofLp_toLp, olsCoefficients_col_eq_mulVec]
  set X := designMatrix p y
  have hdet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hX
  calc
    b.ofLp = (1 : Matrix (MonomialIdx d p) (MonomialIdx d p) ℝ) *ᵥ b.ofLp :=
      (Matrix.one_mulVec b.ofLp).symm
    _ = ((Xᵀ * X)⁻¹ * (Xᵀ * X)) *ᵥ b.ofLp := by rw [Matrix.nonsing_inv_mul _ hdet]
    _ = (Xᵀ * X)⁻¹ *ᵥ ((Xᵀ * X) *ᵥ b.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ fun i : Fin m ↦ targetMatrix y i k) := by rw [hb]
    _ = ((Xᵀ * X)⁻¹ * Xᵀ) *ᵥ fun i : Fin m ↦ targetMatrix y i k := Matrix.mulVec_mulVec _ _ _

/-- Exact iff characterization of coordinatewise least-squares solutions under invertible Gram
matrix `(designMatrix p y)ᵀ * designMatrix p y`. -/
theorem isLeastSquaresSol_iff_eq_olsCoefficients {d m : ℕ} (p : ℕ)
    (y : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y)) (k : Fin d)
    (b : EuclideanSpace ℝ (MonomialIdx d p)) :
    (designMatrix p y).IsLeastSquaresSol
      (WithLp.toLp 2 fun i : Fin m ↦ targetMatrix y i k) b ↔
      b = WithLp.toLp 2 fun α : MonomialIdx d p ↦ olsCoefficients p y α k :=
  ⟨eq_olsCoefficients_of_isLeastSquaresSol p y hX k,
    fun h ↦ h ▸ isLeastSquaresSol_olsCoefficients p y hX k⟩

/-- Decomposition of the multi-output empirical sum of squared prediction errors into the sum over
coordinates `k : Fin d` of squared Euclidean column residual norms. -/
private theorem sum_norm_sub_estimatedPropagator_sq_eq {d m p : ℕ}
    (y : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (β : Matrix (MonomialIdx d p) (Fin d) ℝ) :
    ∑ i : Fin m, ‖y i.succ - estimatedPropagator β (y i.castSucc)‖ ^ 2 =
      ∑ k : Fin d,
        ‖(designMatrix p y).toEuclideanLin (WithLp.toLp 2 fun α ↦ β α k) -
          WithLp.toLp 2 (fun i ↦ targetMatrix y i k)‖ ^ 2 := by
  have hrow : ∀ i : Fin m,
      ‖y i.succ - estimatedPropagator β (y i.castSucc)‖ ^ 2 =
        ∑ k : Fin d,
          ((designMatrix p y *ᵥ (fun α ↦ β α k)) i - targetMatrix y i k) ^ 2 := fun i ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, estimatedPropagator_coord, targetMatrix_apply]
    have hmv : (designMatrix p y *ᵥ fun α ↦ β α k) i =
        ∑ α : MonomialIdx d p, β α k * polyFeature p (y i.castSucc) α := by
      simp [Matrix.mulVec, dotProduct, designMatrix_apply, mul_comm]
    rw [hmv]
    ring
  simp_rw [hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

/-- Multi-output empirical risk optimality: when `(designMatrix p y)ᵀ * designMatrix p y` is
invertible, `olsCoefficients p y` minimizes the sum of squared one-step Euclidean prediction
errors $\sum_{i=0}^{m-1} \|y_{i+1} - \hat\Phi(y_i)\|_2^2$ over all coefficient matrices `β`. -/
theorem sum_norm_sub_estimatedPropagator_olsCoefficients_le {d m : ℕ} (p : ℕ)
    (y : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y))
    (β : Matrix (MonomialIdx d p) (Fin d) ℝ) :
    ∑ i : Fin m, ‖y i.succ - estimatedPropagator (olsCoefficients p y) (y i.castSucc)‖ ^ 2 ≤
      ∑ i : Fin m, ‖y i.succ - estimatedPropagator β (y i.castSucc)‖ ^ 2 := by
  rw [sum_norm_sub_estimatedPropagator_sq_eq, sum_norm_sub_estimatedPropagator_sq_eq]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hls := (Matrix.isLeastSquaresSol_iff.mp (isLeastSquaresSol_olsCoefficients p y hX k))
    (WithLp.toLp 2 fun α ↦ β α k)
  exact pow_le_pow_left₀ (norm_nonneg _) hls 2

/-- Strict uniqueness of the multi-output OLS risk minimizer: under invertible Gram matrix, a
coefficient matrix `β` achieves the minimum sum of squared one-step prediction errors if and only
if `β = olsCoefficients p y`. -/
theorem sum_norm_sub_estimatedPropagator_eq_iff {d m : ℕ} (p : ℕ)
    (y : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y))
    (β : Matrix (MonomialIdx d p) (Fin d) ℝ) :
    ∑ i : Fin m, ‖y i.succ - estimatedPropagator β (y i.castSucc)‖ ^ 2 =
      ∑ i : Fin m, ‖y i.succ - estimatedPropagator (olsCoefficients p y) (y i.castSucc)‖ ^ 2 ↔
      β = olsCoefficients p y := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rw [sum_norm_sub_estimatedPropagator_sq_eq, sum_norm_sub_estimatedPropagator_sq_eq] at heq
  have hle : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      ‖(designMatrix p y).toEuclideanLin (WithLp.toLp 2 fun α ↦ olsCoefficients p y α k) -
          WithLp.toLp 2 (fun i ↦ targetMatrix y i k)‖ ^ 2 ≤
        ‖(designMatrix p y).toEuclideanLin (WithLp.toLp 2 fun α ↦ β α k) -
          WithLp.toLp 2 (fun i ↦ targetMatrix y i k)‖ ^ 2 := fun k _ ↦
    pow_le_pow_left₀ (norm_nonneg _)
      ((Matrix.isLeastSquaresSol_iff.mp (isLeastSquaresSol_olsCoefficients p y hX k))
        (WithLp.toLp 2 fun α ↦ β α k)) 2
  have hcoord := (Finset.sum_eq_sum_iff_of_le hle).mp heq.symm
  ext α k
  have hk := hcoord k (Finset.mem_univ k)
  have hnorm_eq :
      ‖(designMatrix p y).toEuclideanLin (WithLp.toLp 2 fun γ ↦ β γ k) -
          WithLp.toLp 2 (fun i ↦ targetMatrix y i k)‖ =
        ‖(designMatrix p y).toEuclideanLin (WithLp.toLp 2 fun γ ↦ olsCoefficients p y γ k) -
          WithLp.toLp 2 (fun i ↦ targetMatrix y i k)‖ := by
    nlinarith [norm_nonneg ((designMatrix p y).toEuclideanLin (WithLp.toLp 2 fun γ ↦ β γ k) -
        WithLp.toLp 2 (fun i ↦ targetMatrix y i k)),
      norm_nonneg ((designMatrix p y).toEuclideanLin
        (WithLp.toLp 2 fun γ ↦ olsCoefficients p y γ k) -
        WithLp.toLp 2 (fun i ↦ targetMatrix y i k))]
  have hsol : (designMatrix p y).IsLeastSquaresSol
      (WithLp.toLp 2 fun i : Fin m ↦ targetMatrix y i k)
      (WithLp.toLp 2 fun γ : MonomialIdx d p ↦ β γ k) := by
    rw [Matrix.isLeastSquaresSol_iff]
    intro w
    rw [hnorm_eq]
    exact (Matrix.isLeastSquaresSol_iff.mp (isLeastSquaresSol_olsCoefficients p y hX k)) w
  have hcol := eq_olsCoefficients_of_isLeastSquaresSol p y hX k hsol
  exact congr_fun (congr_arg WithLp.ofLp hcol) α

/-! ### Exact Recovery of Polynomial Propagators and Non-Degenerate Witness -/

/-- State-space map $\mathbb{R}^d \to \mathbb{R}^d$ induced by evaluating a $d$-tuple of
multivariate polynomials `P : Fin d → MvPolynomial (Fin d) ℝ`. -/
noncomputable def evalPolyMap {d : ℕ}
    (P : Fin d → MvPolynomial (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ MvPolynomial.eval s.ofLp (P k)

/-- Definitional formula for `evalPolyMap`. -/
theorem evalPolyMap_def {d : ℕ} (P : Fin d → MvPolynomial (Fin d) ℝ) :
    evalPolyMap P = fun s ↦ WithLp.toLp 2 fun k ↦ MvPolynomial.eval s.ofLp (P k) := by rfl

/-- Evaluation lemma for `evalPolyMap`. -/
@[simp, grind =]
theorem evalPolyMap_apply {d : ℕ} (P : Fin d → MvPolynomial (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    evalPolyMap P s = WithLp.toLp 2 fun k ↦ MvPolynomial.eval s.ofLp (P k) := by rfl

/-- Coordinatewise evaluation of `evalPolyMap`. -/
theorem evalPolyMap_coord {d : ℕ} (P : Fin d → MvPolynomial (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    evalPolyMap P s k = MvPolynomial.eval s.ofLp (P k) := by rfl

/-- Polynomial representation bridge: every polynomial map `P : Fin d → MvPolynomial (Fin d) ℝ` of
componentwise total degree at most `p` coincides identically with `estimatedPropagator` applied to
its monomial coefficient matrix `Matrix.of fun α k ↦ (P k).coeff α.1`. -/
theorem evalPolyMap_eq_estimatedPropagator {d p : ℕ}
    {P : Fin d → MvPolynomial (Fin d) ℝ}
    (hP : ∀ k : Fin d, (P k).totalDegree ≤ p) :
    evalPolyMap P =
      estimatedPropagator
        (Matrix.of fun (α : MonomialIdx d p) (k : Fin d) ↦ (P k).coeff α.1) := by
  funext s
  apply (WithLp.ofLp_injective 2)
  ext k
  change MvPolynomial.eval s.ofLp (P k) = estimatedPropagator _ s k
  rw [estimatedPropagator_coord]
  let q : MvPolynomial.restrictTotalDegree (Fin d) ℝ p :=
    ⟨P k, (MvPolynomial.mem_restrictTotalDegree (Fin d) p (P k)).mpr (hP k)⟩
  have hrepr := (MvPolynomial.basisRestrictTotalDegree (Fin d) ℝ p).sum_repr q
  have hpk : P k = ∑ α : MonomialIdx d p,
      ((P k).coeff α.1) • MvPolynomial.monomial α.1 (1 : ℝ) := by
    have hcoe := congr_arg Subtype.val hrepr
    simpa [q, Submodule.coe_sum, Submodule.coe_smul] using hcoe.symm
  conv_lhs => rw [hpk]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Matrix.of_apply, polyFeature_eq_eval_monomial, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.eval_C]

/-- Noiseless linear model identity: when consecutive observations satisfy
`y i.succ = evalPolyMap P (y i.castSucc)` for a polynomial tuple `P` of total degree `≤ p`,
`targetMatrix y` factors exactly as `designMatrix p y` times the coefficient matrix of `P`. -/
theorem targetMatrix_eq_designMatrix_mul_coeff {d m p : ℕ}
    {P : Fin d → MvPolynomial (Fin d) ℝ}
    (hP : ∀ k : Fin d, (P k).totalDegree ≤ p)
    {y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hy : ∀ i : Fin m, y i.succ = evalPolyMap P (y i.castSucc)) :
    targetMatrix y =
      designMatrix p y *
        Matrix.of fun (α : MonomialIdx d p) (k : Fin d) ↦ (P k).coeff α.1 := by
  ext i k
  rw [targetMatrix_apply, hy i, evalPolyMap_eq_estimatedPropagator hP, estimatedPropagator_coord,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [designMatrix_apply, Matrix.of_apply, mul_comm]

/-- Exact OLS coefficient recovery: if `y` is generated by a polynomial propagator `P` of degree
at most `p` and `(designMatrix p y)ᵀ * designMatrix p y` is invertible, then `olsCoefficients p y`
recovers the exact monomial coefficients of `P`. -/
theorem olsCoefficients_eq_coeff {d m p : ℕ}
    {P : Fin d → MvPolynomial (Fin d) ℝ}
    (hP : ∀ k : Fin d, (P k).totalDegree ≤ p)
    {y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hy : ∀ i : Fin m, y i.succ = evalPolyMap P (y i.castSucc))
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y)) :
    olsCoefficients p y =
      Matrix.of fun (α : MonomialIdx d p) (k : Fin d) ↦ (P k).coeff α.1 := by
  rw [olsCoefficients_def, targetMatrix_eq_designMatrix_mul_coeff hP hy]
  set X := designMatrix p y
  set B : Matrix (MonomialIdx d p) (Fin d) ℝ := Matrix.of fun α k ↦ (P k).coeff α.1
  have hdet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hX
  calc
    (Xᵀ * X)⁻¹ * Xᵀ * (X * B) = ((Xᵀ * X)⁻¹ * (Xᵀ * X)) * B := by
      simp only [Matrix.mul_assoc]
    _ = B := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Exact propagator recovery: under the hypotheses of `olsCoefficients_eq_coeff`, the OLS
estimated propagator `estimatedPropagator (olsCoefficients p y)` agrees identically on all of
$\mathbb{R}^d$ with `evalPolyMap P`. -/
theorem estimatedPropagator_olsCoefficients_eq_evalPolyMap {d m p : ℕ}
    {P : Fin d → MvPolynomial (Fin d) ℝ}
    (hP : ∀ k : Fin d, (P k).totalDegree ≤ p)
    {y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hy : ∀ i : Fin m, y i.succ = evalPolyMap P (y i.castSucc))
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y)) :
    estimatedPropagator (olsCoefficients p y) = evalPolyMap P := by
  rw [olsCoefficients_eq_coeff hP hy hX, ← evalPolyMap_eq_estimatedPropagator hP]

/-- Exact multi-step forecast recovery: for any test trajectory `z` starting at `z₀` and evolving
under `evalPolyMap P`, the autoregressive OLS forecast reproduces `z` identically at all steps. -/
theorem propagatorForecast_olsCoefficients_eq {d m p : ℕ}
    {P : Fin d → MvPolynomial (Fin d) ℝ}
    (hP : ∀ k : Fin d, (P k).totalDegree ≤ p)
    {y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hy : ∀ i : Fin m, y i.succ = evalPolyMap P (y i.castSucc))
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y))
    {z : ℕ → EuclideanSpace ℝ (Fin d)} {z₀ : EuclideanSpace ℝ (Fin d)}
    (hz₀ : z 0 = z₀) (hz : ∀ j : ℕ, z (j + 1) = evalPolyMap P (z j)) :
    propagatorForecast (estimatedPropagator (olsCoefficients p y)) z₀ = z := by
  rw [estimatedPropagator_olsCoefficients_eq_evalPolyMap hP hy hX]
  funext j
  induction j with
  | zero => exact hz₀.symm
  | succ j ih => rw [propagatorForecast_succ, ih, hz j]

/-- Under exact OLS polynomial propagator recovery, `seqValidPredictionTime` attains the full
forecast horizon `dt * H` for every nonnegative threshold `0 ≤ ε` and scale `0 ≤ σ`. -/
theorem seqValidPredictionTime_olsCoefficients_eq {d m p : ℕ}
    {P : Fin d → MvPolynomial (Fin d) ℝ}
    (hP : ∀ k : Fin d, (P k).totalDegree ≤ p)
    {y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hy : ∀ i : Fin m, y i.succ = evalPolyMap P (y i.castSucc))
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y))
    {z : ℕ → EuclideanSpace ℝ (Fin d)} {z₀ : EuclideanSpace ℝ (Fin d)}
    (hz₀ : z 0 = z₀) (hz : ∀ j : ℕ, z (j + 1) = evalPolyMap P (z j))
    (dt σ ε : ℝ) (hε : 0 ≤ ε) (hσ : 0 ≤ σ) (H : ℕ) :
    seqValidPredictionTime dt σ ε H z
      (propagatorForecast (estimatedPropagator (olsCoefficients p y)) z₀) = dt * H := by
  rw [propagatorForecast_olsCoefficients_eq hP hy hX hz₀ hz, seqValidPredictionTime_def,
    validPredictionTime_self dt σ ε hε hσ]

/-- Classification of exponent multi-indices in `MonomialIdx 3 1`: every multi-index of total
degree at most `1` on `Fin 3` is either `0` or `Finsupp.single k 1` for some `k : Fin 3`. -/
private theorem mem_monomialIdx_three_one_cases (α : MonomialIdx 3 1) :
    α = ⟨0, by simp⟩ ∨
      α = ⟨Finsupp.single 0 1, by simp⟩ ∨
      α = ⟨Finsupp.single 1 1, by simp⟩ ∨
      α = ⟨Finsupp.single 2 1, by simp⟩ := by
  have hdeg : α.1 0 + α.1 1 + α.1 2 ≤ 1 := by
    have h := α.2
    rwa [Finsupp.degree_eq_sum, Fin.sum_univ_three] at h
  have hcases :
      (α.1 0 = 0 ∧ α.1 1 = 0 ∧ α.1 2 = 0) ∨
        (α.1 0 = 1 ∧ α.1 1 = 0 ∧ α.1 2 = 0) ∨
        (α.1 0 = 0 ∧ α.1 1 = 1 ∧ α.1 2 = 0) ∨
        (α.1 0 = 0 ∧ α.1 1 = 0 ∧ α.1 2 = 1) := by omega
  rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · left
    apply Subtype.ext; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; left
    apply Subtype.ext; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; left
    apply Subtype.ext; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; right
    apply Subtype.ext; ext i; fin_cases i <;> simp [h0, h1, h2]

/-- Genuine non-degenerate inhabitation and joint satisfiability check in dimension `d = 3` and
degree `p = 1`: there exist a coupled non-constant polynomial map `P : Fin 3 → MvPolynomial
(Fin 3) ℝ` of total degree `1` and a 5-point orbit `y : Fin 5 → EuclideanSpace ℝ (Fin 3)` of
`evalPolyMap P` whose design Gram matrix `(designMatrix 1 y)ᵀ * designMatrix 1 y` is invertible,
so OLS recovers `P` and its propagator identically. -/
theorem exists_nondegenerate_poly_propagator_ols_recovery :
    ∃ (P : Fin 3 → MvPolynomial (Fin 3) ℝ) (y : Fin 5 → EuclideanSpace ℝ (Fin 3)),
      (∀ k : Fin 3, (P k).totalDegree ≤ 1) ∧
      (∃ s₁ s₂ : EuclideanSpace ℝ (Fin 3), evalPolyMap P s₁ ≠ evalPolyMap P s₂) ∧
      (∀ i : Fin 4, y i.succ = evalPolyMap P (y i.castSucc)) ∧
      IsUnit ((designMatrix 1 y)ᵀ * designMatrix 1 y) ∧
      estimatedPropagator (olsCoefficients 1 y) = evalPolyMap P := by
  let P : Fin 3 → MvPolynomial (Fin 3) ℝ :=
    ![MvPolynomial.X 1 + 1, MvPolynomial.X 2, MvPolynomial.C 2 * MvPolynomial.X 0]
  let z₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
  let y : Fin 5 → EuclideanSpace ℝ (Fin 3) := fun i ↦ propagatorForecast (evalPolyMap P) z₀ i.1
  have hP : ∀ k : Fin 3, (P k).totalDegree ≤ 1 := by
    intro k
    fin_cases k
    · exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (MvPolynomial.totalDegree_X (R := ℝ) (1 : Fin 3)).le
          (by simp [MvPolynomial.totalDegree_one]))
    · exact (MvPolynomial.totalDegree_X (R := ℝ) (2 : Fin 3)).le
    · exact (MvPolynomial.totalDegree_mul _ _).trans
        (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  have hy : ∀ i : Fin 4, y i.succ = evalPolyMap P (y i.castSucc) := fun i ↦ by
    simp [y]
  have hy0 : y 0 = WithLp.toLp 2 ![0, 0, 0] := rfl
  have hy1 : y 1 = WithLp.toLp 2 ![1, 0, 0] := by
    apply (WithLp.ofLp_injective 2); ext k; fin_cases k <;>
      simp [y, evalPolyMap, P, z₀]
  have hy2 : y 2 = WithLp.toLp 2 ![1, 0, 2] := by
    have hstep : y 2 = evalPolyMap P (y 1) := hy 1
    rw [hstep, hy1]
    apply (WithLp.ofLp_injective 2); ext k; fin_cases k <;> simp [evalPolyMap, P]
  have hy3 : y 3 = WithLp.toLp 2 ![1, 2, 2] := by
    have hstep : y 3 = evalPolyMap P (y 2) := hy 2
    rw [hstep, hy2]
    apply (WithLp.ofLp_injective 2); ext k; fin_cases k <;> simp [evalPolyMap, P]
  have hnonconst : ∃ s₁ s₂ : EuclideanSpace ℝ (Fin 3), evalPolyMap P s₁ ≠ evalPolyMap P s₂ := by
    refine ⟨y 0, y 1, fun heq ↦ ?_⟩
    have h12 : y 1 = y 2 := by
      calc
        y 1 = evalPolyMap P (y 0) := hy 0
        _ = evalPolyMap P (y 1) := heq
        _ = y 2 := (hy 1).symm
    have hcoord := congr_fun (congr_arg WithLp.ofLp h12) 2
    rw [hy1, hy2] at hcoord
    norm_num at hcoord
  have hX : IsUnit ((designMatrix 1 y)ᵀ * designMatrix 1 y) := by
    rw [isUnit_designMatrix_gram_iff]
    intro v hv
    let idx0 : MonomialIdx 3 1 := ⟨0, by simp⟩
    let idxX0 : MonomialIdx 3 1 := ⟨Finsupp.single 0 1, by simp⟩
    let idxX1 : MonomialIdx 3 1 := ⟨Finsupp.single 1 1, by simp⟩
    let idxX2 : MonomialIdx 3 1 := ⟨Finsupp.single 2 1, by simp⟩
    have hbij : Function.Bijective ![idx0, idxX0, idxX1, idxX2] := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, ?_⟩
      · refine Function.Injective.of_comp
          (f := fun α : MonomialIdx 3 1 ↦ (α.1 0, α.1 1, α.1 2)) ?_
        have hcomp :
            (fun α : MonomialIdx 3 1 ↦ (α.1 0, α.1 1, α.1 2)) ∘
              ![idx0, idxX0, idxX1, idxX2] =
            ![(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)] := by
          funext j; fin_cases j <;> simp [idx0, idxX0, idxX1, idxX2]
        rw [hcomp]
        decide
      · rw [Fintype.card_fin, card_monomialIdx]
        decide
    have hsum_row : ∀ i : Fin 4,
        v idx0 + (y i.castSucc 0) * v idxX0 + (y i.castSucc 1) * v idxX1 +
          (y i.castSucc 2) * v idxX2 = 0 := by
      intro i
      have hri : (designMatrix 1 y *ᵥ v) i = 0 := congr_fun hv i
      rw [Matrix.mulVec, dotProduct, ← (Equiv.ofBijective _ hbij).sum_comp] at hri
      simp only [Equiv.ofBijective_apply, Fin.sum_univ_four, designMatrix_apply] at hri
      simp [Fin.prod_univ_three, idx0, idxX0, idxX1, idxX2] at hri
      linarith
    have hr0 : v idx0 = 0 := by
      simpa [hy0] using hsum_row 0
    have hr1 : v idx0 + v idxX0 = 0 := by
      have h : v idx0 + (y 1 0) * v idxX0 + (y 1 1) * v idxX1 + (y 1 2) * v idxX2 = 0 :=
        hsum_row 1
      simpa [hy1] using h
    have hr2 : v idx0 + v idxX0 + 2 * v idxX2 = 0 := by
      have h : v idx0 + (y 2 0) * v idxX0 + (y 2 1) * v idxX1 + (y 2 2) * v idxX2 = 0 :=
        hsum_row 2
      simpa [hy2] using h
    have hr3 : v idx0 + v idxX0 + 2 * v idxX1 + 2 * v idxX2 = 0 := by
      have h : v idx0 + (y 3 0) * v idxX0 + (y 3 1) * v idxX1 + (y 3 2) * v idxX2 = 0 :=
        hsum_row 3
      simpa [hy3] using h
    ext α
    rw [Pi.zero_apply]
    rcases mem_monomialIdx_three_one_cases α with rfl | rfl | rfl | rfl <;> linarith
  exact ⟨P, y, hP, hnonconst, hy, hX, estimatedPropagator_olsCoefficients_eq_evalPolyMap hP hy hX⟩

end Papers.arxiv_2507_09652

end
