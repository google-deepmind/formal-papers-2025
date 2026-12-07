module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Zhang, James C. Spall,
   "Autocovariance and Optimal Design for Random Walk Metropolis-Hastings Algorithm",
   arXiv:2511.10967 (v2), https://arxiv.org/abs/2511.10967v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10967.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
public import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# High-Dimensional Unit-Lag Covariance Matrix, Optimal Scaling, and Numerical Target Families

This module formalizes Section 4 Part 2 (Theorem 4.3 `\label{0.23}`, Equation (14)
`\label{formula high dim}`, Weyl perturbation positive-definiteness analysis, and Roberts et al.
efficiency maximization, `root.tex:486-593`) and Section 5 (`\section{Numerical Study}`,
`root.tex:595-677`) of `arXiv:2511.10967v2`:

1. **High-dimensional product target density and unit-lag covariance matrix identity**:
   product target density `productTargetDensity`, average component variance `avgTargetVar`,
   score Fisher information `fisherInfo`, average Fisher information `avgFisherInfo`,
   multidimensional symmetric Metropolis acceptance probability `mhProductAccept` and detailed
   balance, and Equation (14) expressing the unit-lag covariance
   matrix in terms of the stationary covariance matrix `targetCovMatrix` and the expected accepted
   increment outer-product matrix `acceptedIncrementMatrix`.
2. **Weyl perturbation lower bound and positive definiteness in high dimensions**:
   leading diagonal covariance approximation `leadingCovMatrix`, symmetry (`Matrix.IsSymm` and
   `Matrix.IsHermitian`) of the leading, accepted-increment, and remainder matrices, quadratic-form
   Weyl perturbation lower bound, and strict positivity of diagonal entries together with
   `Matrix.PosDef` for all sufficiently large dimensions $d$.
3. **Optimal scaling efficiency criterion**:
   Roberts–Gelman–Gilks efficiency criterion `robertsEfficiency`, bridge to
   `ProbabilityTheory.powerGaussianTail 2`, existence and uniqueness of the positive maximizer
   $\ell^* > 0$, and equivalence between maximizing `robertsEfficiency` and minimizing the leading
   diagonal entries of the unit-lag covariance matrix.
4. **Section 5 target density families, bimodal Gaussian proposals, and Effective Sample Size**:
   Gaussian target family `gaussianTarget`, logistic target family `logisticTarget` with the
   hyperbolic-secant identity
   $\pi_{\mathrm{ell}}(x \mid \mu) = \frac{1}{4}\mathrm{sech}^2((x-\mu)/2)$,
   generalized hyperbolic secant target family `ghsTarget`, bimodal Gaussian proposal density
   `bimodalGaussianProposal`, and Effective Sample Size `effectiveSampleSize`.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal Matrix

namespace Papers.arxiv_2511_10967

/-! ### High-dimensional product target density, Fisher information, and Equation (14) -/

/-- Product target density $\pi_d(\boldsymbol{x}) = \prod_{i=1}^d p_i(x_i)$ on $\mathbb{R}^d$
(Theorem 4.3, `root.tex:491-493`). -/
def productTargetDensity {d : ℕ} (p : Fin d → ℝ → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, p i (x i)

/-- Definitional formula for `productTargetDensity`. -/
theorem productTargetDensity_def {d : ℕ} (p : Fin d → ℝ → ℝ) :
    productTargetDensity p = fun x : Fin d → ℝ ↦ ∏ i : Fin d, p i (x i) := by rfl

/-- Pointwise evaluation of `productTargetDensity`. -/
@[simp, grind =]
theorem productTargetDensity_apply {d : ℕ} (p : Fin d → ℝ → ℝ) (x : Fin d → ℝ) :
    productTargetDensity p x = ∏ i : Fin d, p i (x i) := by rfl

/-- Nonnegativity of `productTargetDensity` when every component density $p_i$ is nonnegative. -/
theorem productTargetDensity_nonneg {d : ℕ} {p : Fin d → ℝ → ℝ}
    (hp : ∀ i x, 0 ≤ p i x) (x : Fin d → ℝ) :
    0 ≤ productTargetDensity p x :=
  Finset.prod_nonneg fun i _ ↦ hp i (x i)

/-- Strict positivity of `productTargetDensity` when every component density $p_i$ is strictly
positive. -/
theorem productTargetDensity_pos {d : ℕ} {p : Fin d → ℝ → ℝ}
    (hp : ∀ i x, 0 < p i x) (x : Fin d → ℝ) :
    0 < productTargetDensity p x :=
  Finset.prod_pos fun i _ ↦ hp i (x i)

/-- Average component variance $\bar\sigma_d^2 = \frac{1}{d}\sum_{i=1}^d \sigma_i^2$
(Theorem 4.3, `root.tex:503`). -/
def avgTargetVar {d : ℕ} (p : Fin d → ℝ → ℝ) : ℝ :=
  (d : ℝ)⁻¹ * ∑ i : Fin d, targetVar (p i)

/-- Definitional formula for `avgTargetVar`. -/
theorem avgTargetVar_def {d : ℕ} (p : Fin d → ℝ → ℝ) :
    avgTargetVar p = (d : ℝ)⁻¹ * ∑ i : Fin d, targetVar (p i) := by rfl

/-- Nonnegativity of `avgTargetVar` when each component $p_i$ is a probability density. -/
theorem avgTargetVar_nonneg {d : ℕ} {p : Fin d → ℝ → ℝ}
    (hp : ∀ i : Fin d, IsProbDensity (p i)) :
    0 ≤ avgTargetVar p :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d))
    (Finset.sum_nonneg fun i _ ↦ targetVar_nonneg (hp i))

/-- Score Fisher information $m_i = \mathbb{E}_{p_i}[((\log p_i)'(X_i))^2]$ of a univariate
density $p$ (Theorem 4.3, `root.tex:496`). -/
def fisherInfo (p : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, (deriv (fun t : ℝ ↦ Real.log (p t)) x) ^ 2 * p x

/-- Definitional formula for `fisherInfo`. -/
theorem fisherInfo_def (p : ℝ → ℝ) :
    fisherInfo p = ∫ x : ℝ, (deriv (fun t : ℝ ↦ Real.log (p t)) x) ^ 2 * p x := by rfl

/-- Nonnegativity of `fisherInfo` for a nonnegative density $p$. -/
theorem fisherInfo_nonneg {p : ℝ → ℝ} (hp : ∀ x : ℝ, 0 ≤ p x) :
    0 ≤ fisherInfo p :=
  integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hp x)

/-- Average Fisher information $\bar m_d = \frac{1}{d}\sum_{i=1}^d m_i$
(Theorem 4.3, `root.tex:504`). -/
def avgFisherInfo {d : ℕ} (p : Fin d → ℝ → ℝ) : ℝ :=
  (d : ℝ)⁻¹ * ∑ i : Fin d, fisherInfo (p i)

/-- Definitional formula for `avgFisherInfo`. -/
theorem avgFisherInfo_def {d : ℕ} (p : Fin d → ℝ → ℝ) :
    avgFisherInfo p = (d : ℝ)⁻¹ * ∑ i : Fin d, fisherInfo (p i) := by rfl

/-- Nonnegativity of `avgFisherInfo` when each component density $p_i$ is nonnegative. -/
theorem avgFisherInfo_nonneg {d : ℕ} {p : Fin d → ℝ → ℝ}
    (hp : ∀ i x, 0 ≤ p i x) :
    0 ≤ avgFisherInfo p :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d))
    (Finset.sum_nonneg fun i _ ↦ fisherInfo_nonneg (hp i))

/-- Multidimensional symmetric random-walk Metropolis acceptance probability
$\alpha_d(\boldsymbol{x}, \boldsymbol{y}) = \min(1, \pi_d(\boldsymbol{y}) / \pi_d(\boldsymbol{x}))$
for the product target density $\pi_d$ (Theorem 4.3, `root.tex:499-526`). -/
def mhProductAccept {d : ℕ} (p : Fin d → ℝ → ℝ) (x y : Fin d → ℝ) : ℝ :=
  if productTargetDensity p x = 0 then 1
  else min 1 (productTargetDensity p y / productTargetDensity p x)

/-- Definitional formula for `mhProductAccept`. -/
theorem mhProductAccept_def {d : ℕ} (p : Fin d → ℝ → ℝ) (x y : Fin d → ℝ) :
    mhProductAccept p x y =
      if productTargetDensity p x = 0 then 1
      else min 1 (productTargetDensity p y / productTargetDensity p x) := by rfl

/-- Pointwise evaluation of `mhProductAccept`. -/
@[simp, grind =]
theorem mhProductAccept_apply {d : ℕ} (p : Fin d → ℝ → ℝ) (x y : Fin d → ℝ) :
    mhProductAccept p x y =
      if productTargetDensity p x = 0 then 1
      else min 1 (productTargetDensity p y / productTargetDensity p x) := by rfl

/-- Nonnegativity of `mhProductAccept` when all component densities are nonnegative. -/
theorem mhProductAccept_nonneg {d : ℕ} {p : Fin d → ℝ → ℝ}
    (hp : ∀ i u, 0 ≤ p i u) (x y : Fin d → ℝ) :
    0 ≤ mhProductAccept p x y := by
  rw [mhProductAccept_apply]
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one
      (div_nonneg (productTargetDensity_nonneg hp y) (productTargetDensity_nonneg hp x))

/-- Upper bound `mhProductAccept p x y ≤ 1`. -/
theorem mhProductAccept_le_one {d : ℕ} (p : Fin d → ℝ → ℝ) (x y : Fin d → ℝ) :
    mhProductAccept p x y ≤ 1 := by
  rw [mhProductAccept_apply]
  split_ifs
  · exact le_rfl
  · exact min_le_left 1 _

/-- Detailed-balance minimum identity for `mhProductAccept`:
$\pi_d(\boldsymbol{x})\,\alpha_d(\boldsymbol{x}, \boldsymbol{y}) =
\min(\pi_d(\boldsymbol{x}), \pi_d(\boldsymbol{y}))$. -/
theorem mul_mhProductAccept_eq_min {d : ℕ} {p : Fin d → ℝ → ℝ}
    (hp : ∀ i u, 0 ≤ p i u) (x y : Fin d → ℝ) :
    productTargetDensity p x * mhProductAccept p x y =
      min (productTargetDensity p x) (productTargetDensity p y) := by
  have hx : 0 ≤ productTargetDensity p x := productTargetDensity_nonneg hp x
  have hy : 0 ≤ productTargetDensity p y := productTargetDensity_nonneg hp y
  rw [mhProductAccept_apply]
  split_ifs with h0
  · rw [h0, zero_mul, min_eq_left hy]
  · rw [mul_min_of_nonneg _ _ hx, mul_one, mul_div_cancel₀ _ h0]

/-- Pointwise reversibility (detailed balance) of `mhProductAccept`:
$\pi_d(\boldsymbol{x})\,\alpha_d(\boldsymbol{x}, \boldsymbol{y}) =
\pi_d(\boldsymbol{y})\,\alpha_d(\boldsymbol{y}, \boldsymbol{x})$. -/
theorem flux_balance_mhProductAccept {d : ℕ} {p : Fin d → ℝ → ℝ}
    (hp : ∀ i u, 0 ≤ p i u) (x y : Fin d → ℝ) :
    productTargetDensity p x * mhProductAccept p x y =
      productTargetDensity p y * mhProductAccept p y x := by
  rw [mul_mhProductAccept_eq_min hp x y, mul_mhProductAccept_eq_min hp y x, min_comm]

/-- Stationary target covariance matrix
$\boldsymbol{\Sigma}_\pi = \mathrm{diag}(\sigma_1^2, \dots, \sigma_d^2)$ of the product target
density $\pi_d$ (`root.tex:533, 552`). -/
def targetCovMatrix {d : ℕ} (p : Fin d → ℝ → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i : Fin d ↦ targetVar (p i)

/-- Definitional formula for `targetCovMatrix`. -/
theorem targetCovMatrix_def {d : ℕ} (p : Fin d → ℝ → ℝ) :
    targetCovMatrix p = Matrix.diagonal fun i : Fin d ↦ targetVar (p i) := by rfl

/-- Expected accepted increment outer-product matrix
$\mathbb{E}[\alpha_d(\boldsymbol{X}, \boldsymbol{X} + \boldsymbol{Z})\,
\boldsymbol{Z}\boldsymbol{Z}^\top]$
with $(i, j)$ entry
$\iint \alpha_d(\boldsymbol{x}, \boldsymbol{x} + \boldsymbol{z})\,z_i\,z_j\,
\Phi_d(\boldsymbol{z})\,\pi_d(\boldsymbol{x})\,\mathrm{d}\boldsymbol{z}\,\mathrm{d}\boldsymbol{x}$
(Equation (14), `root.tex:530-532`). -/
def acceptedIncrementMatrix {d : ℕ} (p : Fin d → ℝ → ℝ) (Φd : (Fin d → ℝ) → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦
    ∫ x : Fin d → ℝ, ∫ z : Fin d → ℝ,
      mhProductAccept p x (x + z) * z i * z j * Φd z * productTargetDensity p x

/-- Definitional formula for `acceptedIncrementMatrix`. -/
theorem acceptedIncrementMatrix_def {d : ℕ} (p : Fin d → ℝ → ℝ) (Φd : (Fin d → ℝ) → ℝ) :
    acceptedIncrementMatrix p Φd =
      fun i j ↦
        ∫ x : Fin d → ℝ, ∫ z : Fin d → ℝ,
          mhProductAccept p x (x + z) * z i * z j * Φd z * productTargetDensity p x := by rfl

/-- Pointwise evaluation of `acceptedIncrementMatrix`. -/
@[simp, grind =]
theorem acceptedIncrementMatrix_apply {d : ℕ} (p : Fin d → ℝ → ℝ) (Φd : (Fin d → ℝ) → ℝ)
    (i j : Fin d) :
    acceptedIncrementMatrix p Φd i j =
      ∫ x : Fin d → ℝ, ∫ z : Fin d → ℝ,
        mhProductAccept p x (x + z) * z i * z j * Φd z * productTargetDensity p x := by rfl

/-- The expected accepted increment outer-product matrix `acceptedIncrementMatrix` is symmetric
(`root.tex:570-574`). -/
theorem isSymm_acceptedIncrementMatrix {d : ℕ} (p : Fin d → ℝ → ℝ) (Φd : (Fin d → ℝ) → ℝ) :
    (acceptedIncrementMatrix p Φd).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, acceptedIncrementMatrix_apply]
  refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun z ↦ ?_))
  ring

/-- The expected accepted increment outer-product matrix `acceptedIncrementMatrix` is Hermitian
(`root.tex:570-574`). -/
theorem isHermitian_acceptedIncrementMatrix {d : ℕ} (p : Fin d → ℝ → ℝ) (Φd : (Fin d → ℝ) → ℝ) :
    (acceptedIncrementMatrix p Φd).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_acceptedIncrementMatrix p Φd)

/-- Unit-lag covariance matrix $\mathrm{Cov}(\boldsymbol{X}_t, \boldsymbol{X}_{t+1})$ of the
$d$-dimensional stationary random-walk Metropolis chain with target covariance matrix
$\boldsymbol{\Sigma}_\pi$ and increment proposal density $\Phi_d$, defined via the one-step
conditional increment expectation
$(\boldsymbol{\Sigma}_\pi)_{ij} + \iint x_i\,(y_j - x_j)\,\alpha_d(\boldsymbol{x}, \boldsymbol{y})\,
\Phi_d(\boldsymbol{y} - \boldsymbol{x})\,\pi_d(\boldsymbol{x})\,
\mathrm{d}\boldsymbol{y}\,\mathrm{d}\boldsymbol{x}$
(Theorem 4.3, `root.tex:528-533`). -/
def mhProductUnitLagCovMatrix {d : ℕ} (p : Fin d → ℝ → ℝ) (Φd : (Fin d → ℝ) → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦
    targetCovMatrix p i j +
      ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ,
        x i * (y j - x j) * mhProductAccept p x y * Φd (y - x) * productTargetDensity p x

/-- Definitional formula for `mhProductUnitLagCovMatrix`. -/
theorem mhProductUnitLagCovMatrix_def {d : ℕ} (p : Fin d → ℝ → ℝ) (Φd : (Fin d → ℝ) → ℝ) :
    mhProductUnitLagCovMatrix p Φd =
      fun i j ↦
        targetCovMatrix p i j +
          ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ,
            x i * (y j - x j) * mhProductAccept p x y * Φd (y - x) * productTargetDensity p x := by
  rfl

/-- Pointwise evaluation of `mhProductUnitLagCovMatrix`. -/
@[simp, grind =]
theorem mhProductUnitLagCovMatrix_apply {d : ℕ} (p : Fin d → ℝ → ℝ) (Φd : (Fin d → ℝ) → ℝ)
    (i j : Fin d) :
    mhProductUnitLagCovMatrix p Φd i j =
      targetCovMatrix p i j +
        ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ,
          x i * (y j - x j) * mhProductAccept p x y * Φd (y - x) * productTargetDensity p x := by
  rfl

/-- **Equation (14) (`\label{formula high dim}`, `root.tex:528-533`)**:
For a stationary $d$-dimensional random-walk Metropolis chain with product target density $\pi_d$
and symmetric proposal increment density $\Phi_d(-\boldsymbol{z}) = \Phi_d(\boldsymbol{z})$, the
unit-lag covariance matrix satisfies
$$\mathrm{Cov}(\boldsymbol{X}_t, \boldsymbol{X}_{t+1}) =
\boldsymbol{\Sigma}_\pi -
\frac{1}{2}\,\mathbb{E}[\alpha_d(\boldsymbol{X}, \boldsymbol{X} + \boldsymbol{Z})\,
\boldsymbol{Z}\boldsymbol{Z}^\top].$$ -/
theorem mhProductUnitLagCovMatrix_eq_sub_half_acceptedIncrementMatrix {d : ℕ}
    {p : Fin d → ℝ → ℝ} {Φd : (Fin d → ℝ) → ℝ}
    (hp : ∀ i u, 0 ≤ p i u) (hΦ_symm : ∀ z : Fin d → ℝ, Φd (-z) = Φd z)
    (hint1 : ∀ i j : Fin d,
      Integrable (fun xy : (Fin d → ℝ) × (Fin d → ℝ) ↦
        xy.1 i * (xy.2 j - xy.1 j) * mhProductAccept p xy.1 xy.2 *
          Φd (xy.2 - xy.1) * productTargetDensity p xy.1) (volume.prod volume))
    (hint2 : ∀ i j : Fin d,
      Integrable (fun xy : (Fin d → ℝ) × (Fin d → ℝ) ↦
        xy.2 i * (xy.2 j - xy.1 j) * mhProductAccept p xy.1 xy.2 *
          Φd (xy.2 - xy.1) * productTargetDensity p xy.1) (volume.prod volume))
    (i j : Fin d) :
    mhProductUnitLagCovMatrix p Φd i j =
      targetCovMatrix p i j - (1 / 2 : ℝ) * acceptedIncrementMatrix p Φd i j := by
  rw [mhProductUnitLagCovMatrix_apply, acceptedIncrementMatrix_apply]
  have hswap :
      (∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ,
        x i * (y j - x j) * mhProductAccept p x y * Φd (y - x) * productTargetDensity p x) =
      ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ,
        -(y i * (y j - x j) * mhProductAccept p x y * Φd (y - x) * productTargetDensity p x) := by
    rw [integral_integral_swap (hint1 i j)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
    have hbal := flux_balance_mhProductAccept hp x y
    have hsym : Φd (x - y) = Φd (y - x) := by
      have h := hΦ_symm (y - x)
      rwa [neg_sub] at h
    calc
      y i * (x j - y j) * mhProductAccept p y x * Φd (x - y) * productTargetDensity p y
        = y i * (x j - y j) * Φd (x - y) * (productTargetDensity p y * mhProductAccept p y x) := by
            ring
      _ = y i * (x j - y j) * Φd (y - x) * (productTargetDensity p x * mhProductAccept p x y) := by
            rw [hsym, hbal]
      _ = -(y i * (y j - x j) * mhProductAccept p x y * Φd (y - x) *
            productTargetDensity p x) := by ring
  have htrans :
      (∫ x : Fin d → ℝ, ∫ z : Fin d → ℝ,
        mhProductAccept p x (x + z) * z i * z j * Φd z * productTargetDensity p x) =
      ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ,
        (y i - x i) * (y j - x j) * mhProductAccept p x y *
          Φd (y - x) * productTargetDensity p x := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hsub := integral_add_left_eq_self (μ := volume)
      (fun y : Fin d → ℝ ↦
        (y i - x i) * (y j - x j) * mhProductAccept p x y *
          Φd (y - x) * productTargetDensity p x) x
    simpa only [Pi.add_apply, add_sub_cancel_left, mul_assoc, mul_left_comm, mul_comm] using hsub
  have hsub_eq :
      (fun xy : (Fin d → ℝ) × (Fin d → ℝ) ↦
        (xy.2 i - xy.1 i) * (xy.2 j - xy.1 j) * mhProductAccept p xy.1 xy.2 *
          Φd (xy.2 - xy.1) * productTargetDensity p xy.1) =
      fun xy : (Fin d → ℝ) × (Fin d → ℝ) ↦
        xy.2 i * (xy.2 j - xy.1 j) * mhProductAccept p xy.1 xy.2 *
          Φd (xy.2 - xy.1) * productTargetDensity p xy.1 -
        xy.1 i * (xy.2 j - xy.1 j) * mhProductAccept p xy.1 xy.2 *
          Φd (xy.2 - xy.1) * productTargetDensity p xy.1 := by
    ext xy
    ring
  have hcomb :
      (∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ,
        (y i - x i) * (y j - x j) * mhProductAccept p x y *
          Φd (y - x) * productTargetDensity p x) =
      (∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ,
        y i * (y j - x j) * mhProductAccept p x y * Φd (y - x) * productTargetDensity p x) -
      (∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ,
        x i * (y j - x j) * mhProductAccept p x y * Φd (y - x) * productTargetDensity p x) := by
    have hint_diff :
        Integrable (fun xy : (Fin d → ℝ) × (Fin d → ℝ) ↦
          (xy.2 i - xy.1 i) * (xy.2 j - xy.1 j) * mhProductAccept p xy.1 xy.2 *
            Φd (xy.2 - xy.1) * productTargetDensity p xy.1) (volume.prod volume) := by
      rw [hsub_eq]
      exact (hint2 i j).sub (hint1 i j)
    rw [← integral_prod _ hint_diff, hsub_eq, integral_sub (hint2 i j) (hint1 i j),
      integral_prod _ (hint2 i j), integral_prod _ (hint1 i j)]
  have hneg :
      (∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ,
        -(y i * (y j - x j) * mhProductAccept p x y * Φd (y - x) * productTargetDensity p x)) =
      -(∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ,
        y i * (y j - x j) * mhProductAccept p x y * Φd (y - x) * productTargetDensity p x) := by
    simp only [integral_neg]
  rw [hneg] at hswap
  rw [htrans, hcomb]
  linarith

/-! ### Weyl perturbation lower bound and positive definiteness in high dimensions -/

/-- Leading diagonal unit-lag covariance matrix approximation
$\boldsymbol{A}_d = \mathrm{diag}(\sigma_1^2, \dots, \sigma_d^2) -
\frac{\ell^2}{2d}\cdot 2\,\Phi\bigl(-\frac{\ell\sqrt{\bar m}}{2}\bigr)\,\boldsymbol{I}_d$
from Theorem 4.3 (Equation (13), `root.tex:508-512`). -/
def leadingCovMatrix {d : ℕ} (σSq : Fin d → ℝ) (ℓ mBar : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i : Fin d ↦
    σSq i - (ℓ ^ 2 / (2 * (d : ℝ))) * (2 * cdf (gaussianReal 0 1) (-(ℓ * Real.sqrt mBar / 2)))

/-- Definitional formula for `leadingCovMatrix`. -/
theorem leadingCovMatrix_def {d : ℕ} (σSq : Fin d → ℝ) (ℓ mBar : ℝ) :
    leadingCovMatrix σSq ℓ mBar =
      Matrix.diagonal fun i : Fin d ↦
        σSq i -
          (ℓ ^ 2 / (2 * (d : ℝ))) *
            (2 * cdf (gaussianReal 0 1) (-(ℓ * Real.sqrt mBar / 2))) := by rfl

/-- Diagonal entry evaluation of `leadingCovMatrix`. -/
@[simp, grind =]
theorem leadingCovMatrix_apply_self {d : ℕ} (σSq : Fin d → ℝ) (ℓ mBar : ℝ) (i : Fin d) :
    leadingCovMatrix σSq ℓ mBar i i =
      σSq i - (ℓ ^ 2 / (2 * (d : ℝ))) *
        (2 * cdf (gaussianReal 0 1) (-(ℓ * Real.sqrt mBar / 2))) := by
  simp [leadingCovMatrix]

/-- The leading diagonal matrix `leadingCovMatrix` is symmetric (`root.tex:567-569`). -/
theorem isSymm_leadingCovMatrix {d : ℕ} (σSq : Fin d → ℝ) (ℓ mBar : ℝ) :
    (leadingCovMatrix σSq ℓ mBar).IsSymm :=
  Matrix.isSymm_diagonal _

/-- The leading diagonal matrix `leadingCovMatrix` is Hermitian (`root.tex:567-569`). -/
theorem isHermitian_leadingCovMatrix {d : ℕ} (σSq : Fin d → ℝ) (ℓ mBar : ℝ) :
    (leadingCovMatrix σSq ℓ mBar).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_leadingCovMatrix σSq ℓ mBar)

/-- Remainder matrix
$\boldsymbol{R}_d = -\frac{1}{2}\bigl(\mathbb{E}[\alpha(\boldsymbol{X},
\boldsymbol{X}+\boldsymbol{Z})\,\boldsymbol{Z}\boldsymbol{Z}^\top] -
\frac{\ell^2}{d}\,\mathbb{E}[\alpha(\boldsymbol{X},
\boldsymbol{X}+\boldsymbol{Z})]\,\boldsymbol{I}_d\bigr)$
from the proof of Theorem 4.3 (`root.tex:553-555, 570-574`). -/
def covRemainderMatrix {d : ℕ} (p : Fin d → ℝ → ℝ) (Φd : (Fin d → ℝ) → ℝ)
    (ℓ avgAccept : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  -(1 / 2 : ℝ) •
    (acceptedIncrementMatrix p Φd -
      ((ℓ ^ 2 / (d : ℝ)) * avgAccept) • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional formula for `covRemainderMatrix`. -/
theorem covRemainderMatrix_def {d : ℕ} (p : Fin d → ℝ → ℝ) (Φd : (Fin d → ℝ) → ℝ)
    (ℓ avgAccept : ℝ) :
    covRemainderMatrix p Φd ℓ avgAccept =
      -(1 / 2 : ℝ) •
        (acceptedIncrementMatrix p Φd -
          ((ℓ ^ 2 / (d : ℝ)) * avgAccept) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by rfl

/-- The remainder matrix `covRemainderMatrix` is symmetric (`root.tex:570-574`). -/
theorem isSymm_covRemainderMatrix {d : ℕ} (p : Fin d → ℝ → ℝ) (Φd : (Fin d → ℝ) → ℝ)
    (ℓ avgAccept : ℝ) :
    (covRemainderMatrix p Φd ℓ avgAccept).IsSymm := by
  rw [covRemainderMatrix_def]
  exact ((isSymm_acceptedIncrementMatrix p Φd).sub (Matrix.isSymm_one.smul _)).smul _

/-- The remainder matrix `covRemainderMatrix` is Hermitian (`root.tex:570-574`). -/
theorem isHermitian_covRemainderMatrix {d : ℕ} (p : Fin d → ℝ → ℝ) (Φd : (Fin d → ℝ) → ℝ)
    (ℓ avgAccept : ℝ) :
    (covRemainderMatrix p Φd ℓ avgAccept).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_covRemainderMatrix p Φd ℓ avgAccept)

private lemma dotProduct_diagonal_mulVec {d : ℕ} (a v : Fin d → ℝ) :
    v ⬝ᵥ (Matrix.diagonal a *ᵥ v) = ∑ i : Fin d, a i * (v i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma dotProduct_self_pos_of_ne_zero {d : ℕ} {v : Fin d → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ : ∃ i : Fin d, v i ≠ 0 := Function.ne_iff.mp hv
  simp only [dotProduct]
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- **Weyl quadratic-form perturbation lower bound** (Theorem 4.3, `root.tex:575-583`):
If every diagonal entry of `leadingCovMatrix σSq ℓ mBar` is at least $c$ and the remainder matrix
$R$ satisfies the operator-norm / quadratic perturbation bound
$|v^\top R v| \le \varepsilon\,(v^\top v)$, then for every $v \in \mathbb{R}^d$,
$(c - \varepsilon)\,(v^\top v) \le
v^\top (\mathrm{leadingCovMatrix}(\sigma^2, \ell, \bar m) + R)\,v$. -/
theorem weyl_quadratic_lower_bound_leadingCovMatrix {d : ℕ}
    {σSq : Fin d → ℝ} {ℓ mBar c ε : ℝ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hc : ∀ i : Fin d,
      c ≤ σSq i - (ℓ ^ 2 / (2 * (d : ℝ))) *
        (2 * cdf (gaussianReal 0 1) (-(ℓ * Real.sqrt mBar / 2))))
    (hR : ∀ v : Fin d → ℝ, |v ⬝ᵥ (R *ᵥ v)| ≤ ε * (v ⬝ᵥ v))
    (v : Fin d → ℝ) :
    (c - ε) * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((leadingCovMatrix σSq ℓ mBar + R) *ᵥ v) := by
  rw [Matrix.add_mulVec, dotProduct_add, leadingCovMatrix_def, dotProduct_diagonal_mulVec]
  have hdiag : c * (v ⬝ᵥ v) ≤
      ∑ i : Fin d,
        (σSq i - (ℓ ^ 2 / (2 * (d : ℝ))) *
          (2 * cdf (gaussianReal 0 1) (-(ℓ * Real.sqrt mBar / 2)))) * (v i) ^ 2 := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sq]
    exact mul_le_mul_of_nonneg_right (hc i) (sq_nonneg (v i))
  have hrem : -(ε * (v ⬝ᵥ v)) ≤ v ⬝ᵥ (R *ᵥ v) := (abs_le.mp (hR v)).1
  linarith

/-- **Positive definiteness of the perturbed high-dimensional unit-lag covariance matrix**
(Theorem 4.3, `root.tex:518, 578-585`):
If $R$ is symmetric, every diagonal entry of `leadingCovMatrix σSq ℓ mBar` is at least $c$,
$|v^\top R v| \le \varepsilon\,(v^\top v)$ for all $v \in \mathbb{R}^d$, and $\varepsilon < c$,
then `leadingCovMatrix σSq ℓ mBar + R` is strictly positive definite (`Matrix.PosDef`). -/
theorem posDef_leadingCovMatrix_add {d : ℕ}
    {σSq : Fin d → ℝ} {ℓ mBar c ε : ℝ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR_symm : R.IsSymm)
    (hc : ∀ i : Fin d,
      c ≤ σSq i - (ℓ ^ 2 / (2 * (d : ℝ))) *
        (2 * cdf (gaussianReal 0 1) (-(ℓ * Real.sqrt mBar / 2))))
    (hR : ∀ v : Fin d → ℝ, |v ⬝ᵥ (R *ᵥ v)| ≤ ε * (v ⬝ᵥ v))
    (hεc : ε < c) :
    (leadingCovMatrix σSq ℓ mBar + R).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((isHermitian_leadingCovMatrix σSq ℓ mBar).add
      (Matrix.isHermitian_iff_isSymm.mpr hR_symm))
    fun v hv ↦ ?_
  have hlow := weyl_quadratic_lower_bound_leadingCovMatrix hc hR v
  have hv_pos := dotProduct_self_pos_of_ne_zero hv
  have hce : 0 < c - ε := sub_pos.mpr hεc
  simpa using (mul_pos hce hv_pos).trans_le hlow

/-- **Asymptotic positivity of diagonal entries and positive definiteness for large $d$**
(Theorem 4.3, `root.tex:515-518, 561-565, 578-585`):
If $\sigma_{d, i}^2 \ge \sigma_{\min}^2 > 0$ for all $d$ and $i \in \mathrm{Fin}\,d$, and the
symmetric remainder matrices $R_d$ satisfy $|v^\top R_d v| \le \varepsilon_d\,(v^\top v)$ with
$\varepsilon_d \to 0$ as $d \to \infty$ (in particular when $\|R_d\|_{\mathrm{op}} = O(d^{-1})$ or
$o(d^{-1})$), then for all sufficiently large $d$, every diagonal entry of
`leadingCovMatrix (σSq d) ℓ mBar + R d` is strictly positive and the matrix
`leadingCovMatrix (σSq d) ℓ mBar + R d` is positive definite (`Matrix.PosDef`). -/
theorem eventually_diag_pos_and_posDef_leadingCovMatrix_add
    {σSq : (d : ℕ) → Fin d → ℝ} {σMinSq ℓ mBar : ℝ}
    {R : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ} {ε : ℕ → ℝ}
    (hσMin : 0 < σMinSq)
    (hσSq : ∀ (d : ℕ) (i : Fin d), σMinSq ≤ σSq d i)
    (hR_symm : ∀ d : ℕ, (R d).IsSymm)
    (hR_bound : ∀ (d : ℕ) (v : Fin d → ℝ), |v ⬝ᵥ (R d *ᵥ v)| ≤ ε d * (v ⬝ᵥ v))
    (hε : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ d : ℕ in atTop,
      (∀ i : Fin d, 0 < (leadingCovMatrix (σSq d) ℓ mBar + R d) i i) ∧
        (leadingCovMatrix (σSq d) ℓ mBar + R d).PosDef := by
  let a : ℝ := (ℓ ^ 2 / 2) * (2 * cdf (gaussianReal 0 1) (-(ℓ * Real.sqrt mBar / 2)))
  have hshift_tendsto : Tendsto (fun d : ℕ ↦ a / (d : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun d : ℕ ↦ ((d : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
  have h1 : ∀ᶠ d : ℕ in atTop, a / (d : ℝ) < σMinSq / 2 :=
    (tendsto_order.mp hshift_tendsto).2 (σMinSq / 2) (half_pos hσMin)
  have h2 : ∀ᶠ d : ℕ in atTop, ε d < σMinSq / 2 :=
    (tendsto_order.mp hε).2 (σMinSq / 2) (half_pos hσMin)
  filter_upwards [h1, h2] with d hd1 hd2
  have hc : ∀ i : Fin d,
      σMinSq / 2 ≤
        σSq d i - (ℓ ^ 2 / (2 * (d : ℝ))) *
          (2 * cdf (gaussianReal 0 1) (-(ℓ * Real.sqrt mBar / 2))) := fun i ↦ by
    have hrew : (ℓ ^ 2 / (2 * (d : ℝ))) *
        (2 * cdf (gaussianReal 0 1) (-(ℓ * Real.sqrt mBar / 2))) = a / (d : ℝ) := by
      dsimp only [a]
      ring
    linarith [hσSq d i]
  have hpd : (leadingCovMatrix (σSq d) ℓ mBar + R d).PosDef :=
    posDef_leadingCovMatrix_add (hR_symm d) hc (hR_bound d) hd2
  exact ⟨fun i ↦ hpd.diag_pos, hpd⟩

/-! ### Optimal scaling efficiency criterion $h(\ell) = \ell^2 \cdot 2\Phi(-\ell\sqrt{\bar m}/2)$ -/

/-- Roberts–Gelman–Gilks diffusion efficiency criterion
$h(\ell) := \ell^2 \cdot 2\,\Phi\bigl(-\frac{1}{2}\ell\sqrt{\bar m}\bigr)$
(`root.tex:588-590`). -/
def robertsEfficiency (mBar ℓ : ℝ) : ℝ :=
  ℓ ^ 2 * (2 * cdf (gaussianReal 0 1) (-(ℓ * Real.sqrt mBar / 2)))

/-- Definitional formula for `robertsEfficiency`. -/
theorem robertsEfficiency_def (mBar : ℝ) :
    robertsEfficiency mBar =
      fun ℓ : ℝ ↦ ℓ ^ 2 * (2 * cdf (gaussianReal 0 1) (-(ℓ * Real.sqrt mBar / 2))) := by rfl

/-- Pointwise evaluation of `robertsEfficiency`. -/
@[simp, grind =]
theorem robertsEfficiency_apply (mBar ℓ : ℝ) :
    robertsEfficiency mBar ℓ =
      ℓ ^ 2 * (2 * cdf (gaussianReal 0 1) (-(ℓ * Real.sqrt mBar / 2))) := by rfl

/-- Diagonal entry of `leadingCovMatrix` expressed via `robertsEfficiency`:
$(\boldsymbol{A}_d)_{ii} = \sigma_i^2 - \frac{1}{2d}\,h(\ell)$ (`root.tex:562-564, 588-592`). -/
theorem leadingCovMatrix_diag_eq_sub_robertsEfficiency {d : ℕ}
    (σSq : Fin d → ℝ) (ℓ mBar : ℝ) (i : Fin d) :
    leadingCovMatrix σSq ℓ mBar i i =
      σSq i - (1 / (2 * (d : ℝ))) * robertsEfficiency mBar ℓ := by
  rw [leadingCovMatrix_apply_self, robertsEfficiency_apply]
  ring

/-- Bridge between `robertsEfficiency` and `ProbabilityTheory.powerGaussianTail 2` from
`PaperLib.Probability.MonteCarlo.GaussianAcceptance`: for $\bar m > 0$,
$h(\ell) = \frac{8}{\bar m}\,G_2\bigl(\frac{\ell\sqrt{\bar m}}{2}\bigr)$. -/
theorem robertsEfficiency_eq_mul_powerGaussianTail {mBar : ℝ} (hm : 0 < mBar) (ℓ : ℝ) :
    robertsEfficiency mBar ℓ =
      (8 / mBar) * ProbabilityTheory.powerGaussianTail 2 (ℓ * Real.sqrt mBar / 2) := by
  rw [robertsEfficiency_apply, ProbabilityTheory.powerGaussianTail_apply, Real.rpow_two]
  have hsq : (ℓ * Real.sqrt mBar / 2) ^ 2 = ℓ ^ 2 * mBar / 4 := by
    calc
      (ℓ * Real.sqrt mBar / 2) ^ 2 = ℓ ^ 2 * (Real.sqrt mBar) ^ 2 / 4 := by ring
      _ = ℓ ^ 2 * mBar / 4 := by rw [Real.sq_sqrt hm.le]
  rw [hsq]
  field_simp [hm.ne']
  ring

/-- **Existence and uniqueness of the positive optimal scaling parameter $\ell^* > 0$**
(`root.tex:588-592`):
For every $\bar m > 0$, there exists a unique scaling parameter $\ell^* > 0$ satisfying the
first-order critical point condition
$2\,\Phi\bigl(-\frac{\ell^*\sqrt{\bar m}}{2}\bigr) =
\frac{\ell^*\sqrt{\bar m}}{2}\,\phi\bigl(\frac{\ell^*\sqrt{\bar m}}{2}\bigr)$,
and $\ell^*$ strictly maximizes `robertsEfficiency mBar` on $(0, \infty)$. -/
theorem existsUnique_robertsEfficiency_maximizer {mBar : ℝ} (hm : 0 < mBar) :
    ∃! ℓStar : ℝ,
      0 < ℓStar ∧
        2 * cdf (gaussianReal 0 1) (-(ℓStar * Real.sqrt mBar / 2)) =
          (ℓStar * Real.sqrt mBar / 2) * gaussianPDFReal 0 1 (ℓStar * Real.sqrt mBar / 2) ∧
        ∀ ℓ > 0, ℓ ≠ ℓStar → robertsEfficiency mBar ℓ < robertsEfficiency mBar ℓStar := by
  have hsqrt : 0 < Real.sqrt mBar := Real.sqrt_pos.mpr hm
  obtain ⟨uStar, ⟨hu_pos, hu_root⟩, hu_uniq⟩ :=
    ProbabilityTheory.existsUnique_powerGaussianTail_root (by norm_num : (0 : ℝ) < 2)
  let ℓStar : ℝ := 2 * uStar / Real.sqrt mBar
  have hℓ_pos : 0 < ℓStar := div_pos (mul_pos two_pos hu_pos) hsqrt
  have hℓ_u : ℓStar * Real.sqrt mBar / 2 = uStar := by
    dsimp only [ℓStar]
    field_simp [hsqrt.ne']
  refine ⟨ℓStar, ⟨hℓ_pos, ?_, ?_⟩, ?_⟩
  · rwa [hℓ_u]
  · intro ℓ hℓ hne
    rw [robertsEfficiency_eq_mul_powerGaussianTail hm ℓ,
      robertsEfficiency_eq_mul_powerGaussianTail hm ℓStar, hℓ_u]
    have hu_lt : 0 < ℓ * Real.sqrt mBar / 2 :=
      div_pos (mul_pos hℓ hsqrt) two_pos
    have hu_ne : ℓ * Real.sqrt mBar / 2 ≠ uStar := by
      intro heq
      apply hne
      dsimp only [ℓStar]
      rw [← heq]
      field_simp [hsqrt.ne']
    exact mul_lt_mul_of_pos_left
      (ProbabilityTheory.isStrictMaxOn_powerGaussianTail hu_pos hu_root _ hu_lt hu_ne)
      (div_pos (by norm_num) hm)
  · intro ℓ ⟨hℓ_pos', hℓ_root, _⟩
    have hu' : ℓ * Real.sqrt mBar / 2 = uStar :=
      hu_uniq (ℓ * Real.sqrt mBar / 2) ⟨div_pos (mul_pos hℓ_pos' hsqrt) two_pos, hℓ_root⟩
    dsimp only [ℓStar]
    rw [← hu']
    field_simp [hsqrt.ne']

/-- **Equivalence between maximizing `robertsEfficiency` and minimizing leading diagonal
unit-lag covariance entries** (`root.tex:589-592`):
For any $d > 0$ and component $i \in \mathrm{Fin}\,d$, maximizing $h(\ell)$ strictly on
$(0, \infty)$ is equivalent to strictly minimizing the leading diagonal unit-lag covariance entry
$(\boldsymbol{A}_d)_{ii}(\ell) = \sigma_i^2 - \frac{1}{2d}\,h(\ell)$. -/
theorem robertsEfficiency_lt_iff_leadingCovMatrix_diag_lt {d : ℕ} (hd : 0 < d)
    (σSq : Fin d → ℝ) (mBar ℓ ℓStar : ℝ) (i : Fin d) :
    robertsEfficiency mBar ℓ < robertsEfficiency mBar ℓStar ↔
      leadingCovMatrix σSq ℓStar mBar i i < leadingCovMatrix σSq ℓ mBar i i := by
  rw [leadingCovMatrix_diag_eq_sub_robertsEfficiency,
    leadingCovMatrix_diag_eq_sub_robertsEfficiency, sub_lt_sub_iff_left]
  have hd_pos : 0 < 1 / (2 * (d : ℝ)) :=
    div_pos one_pos (mul_pos two_pos (Nat.cast_pos.mpr hd))
  exact (mul_lt_mul_iff_right₀ hd_pos).symm

/-! ### Section 5 target density families, bimodal proposals, and Effective Sample Size -/

/-- Unit-variance Gaussian target density
$\pi_{\mathrm{g}}(x \mid \mu) = \frac{1}{\sqrt{2\pi}}\exp\bigl(-\frac{(x - \mu)^2}{2}\bigr)$
from Section 5 (Equation (16), `root.tex:605-606`). -/
def gaussianTarget (μ x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - μ) ^ 2 / 2)

/-- Definitional formula for `gaussianTarget`. -/
theorem gaussianTarget_def (μ : ℝ) :
    gaussianTarget μ =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - μ) ^ 2 / 2) := by rfl

/-- Pointwise evaluation of `gaussianTarget`. -/
@[simp, grind =]
theorem gaussianTarget_apply (μ x : ℝ) :
    gaussianTarget μ x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - μ) ^ 2 / 2) := by rfl

/-- `gaussianTarget μ` coincides with `ProbabilityTheory.gaussianPDFReal μ 1`. -/
theorem gaussianTarget_eq_gaussianPDFReal (μ x : ℝ) :
    gaussianTarget μ x = gaussianPDFReal μ 1 x := by
  rw [gaussianTarget_apply, gaussianPDFReal]
  simp

/-- Strict positivity of `gaussianTarget μ x`. -/
theorem gaussianTarget_pos (μ x : ℝ) : 0 < gaussianTarget μ x := by
  rw [gaussianTarget_eq_gaussianPDFReal]
  exact gaussianPDFReal_pos μ 1 x one_ne_zero

/-- `gaussianTarget μ` is a valid probability density on $\mathbb{R}$. -/
theorem isProbDensity_gaussianTarget (μ : ℝ) : IsProbDensity (gaussianTarget μ) := by
  have heq : gaussianTarget μ = gaussianPDFReal μ 1 :=
    funext (gaussianTarget_eq_gaussianPDFReal μ)
  rw [heq]
  exact ⟨measurable_gaussianPDFReal μ 1, fun x ↦ gaussianPDFReal_nonneg μ 1 x,
    integrable_gaussianPDFReal μ 1, integral_gaussianPDFReal_eq_one μ one_ne_zero⟩

/-- `gaussianTarget μ` satisfies the standing target density hypotheses `IsTargetDensity`
(probability density with finite first and second moments). -/
theorem isTargetDensity_gaussianTarget (μ : ℝ) : IsTargetDensity (gaussianTarget μ) := by
  refine ⟨isProbDensity_gaussianTarget μ, ?_, ?_⟩
  · have h1 : Integrable (fun x : ℝ ↦ x) (gaussianReal μ 1) := by
      simpa using TauCeti.integrable_pow_gaussianReal μ 1 1
    exact ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := μ) one_ne_zero).mp h1).congr (ae_of_all _ fun x ↦ by
        simp only [gaussianTarget_eq_gaussianPDFReal, smul_eq_mul, mul_comm])
  · have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal μ 1) :=
      TauCeti.integrable_pow_gaussianReal μ 1 2
    exact ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := μ) one_ne_zero).mp h2).congr (ae_of_all _ fun x ↦ by
        simp only [gaussianTarget_eq_gaussianPDFReal, smul_eq_mul, mul_comm])

/-- `gaussianTarget μ` is symmetric and unimodal about $\mu$ (`root.tex:621`). -/
theorem isSymmetricUnimodalAbout_gaussianTarget (μ : ℝ) :
    IsSymmetricUnimodalAbout (gaussianTarget μ) μ := by
  rw [isSymmetricUnimodalAbout_iff, isSymmetricAbout_iff]
  refine ⟨fun x ↦ ?_, fun x y hx hxy ↦ ?_⟩
  · simp only [gaussianTarget_apply]
    congr 2
    ring
  · simp only [gaussianTarget_apply, add_sub_cancel_left]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
    linarith

/-- The mean of `gaussianTarget μ` is $\mu$. -/
@[simp, grind =]
theorem targetMean_gaussianTarget (μ : ℝ) : targetMean (gaussianTarget μ) = μ := by
  rw [targetMean_def]
  have h := integral_id_gaussianReal (μ := μ) (v := 1)
  rw [integral_gaussianReal_eq_integral_smul (μ := μ) one_ne_zero] at h
  simpa only [gaussianTarget_eq_gaussianPDFReal, smul_eq_mul, mul_comm] using h

/-- The variance of `gaussianTarget μ` is $1$ (`root.tex:622`). -/
@[simp, grind =]
theorem targetVar_gaussianTarget (μ : ℝ) : targetVar (gaussianTarget μ) = 1 := by
  rw [targetVar_def, targetMean_gaussianTarget]
  have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal μ 1 1
  have h1 : (2 * 1 - 1 : ℕ).doubleFactorial = 1 := by norm_num [Nat.doubleFactorial]
  rw [h1, Nat.mul_one, integral_gaussianReal_eq_integral_smul (μ := μ) one_ne_zero] at h
  simpa only [gaussianTarget_eq_gaussianPDFReal, smul_eq_mul, mul_comm,
    NNReal.coe_one, one_pow, Nat.cast_one, mul_one] using h

/-- The cumulative distribution function of `gaussianTarget μ` is $\Phi(x - \mu)$
(`root.tex:621`). -/
theorem targetCDF_gaussianTarget (μ x : ℝ) :
    targetCDF (gaussianTarget μ) x = cdf (gaussianReal 0 1) (x - μ) := by
  rw [targetCDF_apply]
  have heq : gaussianTarget μ = gaussianPDFReal μ 1 :=
    funext (gaussianTarget_eq_gaussianPDFReal μ)
  rw [heq, TauCeti.Probability.integral_Iic_gaussianPDFReal μ one_ne_zero x,
    ← TauCeti.Probability.cdf_gaussianReal_eq μ one_ne_zero x,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ one_ne_zero x]
  simp

/-- The score Fisher information of `gaussianTarget μ` equals $1$. -/
@[simp, grind =]
theorem fisherInfo_gaussianTarget (μ : ℝ) : fisherInfo (gaussianTarget μ) = 1 := by
  rw [fisherInfo_def, ← targetVar_gaussianTarget μ, targetVar_def, targetMean_gaussianTarget]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hlog : (fun t : ℝ ↦ Real.log (gaussianTarget μ t)) =
      fun t : ℝ ↦ -Real.log (Real.sqrt (2 * Real.pi)) - (t - μ) ^ 2 / 2 := by
    ext t
    rw [gaussianTarget_apply, Real.log_mul (by positivity) (Real.exp_ne_zero _),
      Real.log_inv, Real.log_exp]
    ring
  have hd : HasDerivAt (fun t : ℝ ↦ -Real.log (Real.sqrt (2 * Real.pi)) - (t - μ) ^ 2 / 2)
      (-(x - μ)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - μ) 1 x := (hasDerivAt_id x).sub_const μ
    have h2 : HasDerivAt (fun t : ℝ ↦ (t - μ) ^ 2 / 2) (x - μ) x :=
      ((h1.pow 2).div_const 2).congr_deriv (by ring)
    exact ((hasDerivAt_const x (-Real.log (Real.sqrt (2 * Real.pi)))).sub h2).congr_deriv (by ring)
  dsimp only
  rw [hlog, hd.deriv, neg_sq]

/-- Unit-scale logistic target density
$\pi_{\mathrm{ell}}(x \mid \mu) = \frac{e^{-(x - \mu)}}{(1 + e^{-(x - \mu)})^2}$
from Section 5 (Equations (17)–(18), `root.tex:607-609`). -/
def logisticTarget (μ x : ℝ) : ℝ :=
  Real.exp (-(x - μ)) / (1 + Real.exp (-(x - μ))) ^ 2

/-- Definitional formula for `logisticTarget`. -/
theorem logisticTarget_def (μ : ℝ) :
    logisticTarget μ =
      fun x : ℝ ↦ Real.exp (-(x - μ)) / (1 + Real.exp (-(x - μ))) ^ 2 := by rfl

/-- Pointwise evaluation of `logisticTarget`. -/
@[simp, grind =]
theorem logisticTarget_apply (μ x : ℝ) :
    logisticTarget μ x = Real.exp (-(x - μ)) / (1 + Real.exp (-(x - μ))) ^ 2 := by rfl

/-- Hyperbolic-secant representation of the logistic target density (`root.tex:609`):
$$\pi_{\mathrm{ell}}(x \mid \mu) =
\frac{e^{-(x-\mu)}}{(1 + e^{-(x-\mu)})^2} =
\frac{1}{4}\,\mathrm{sech}^2\Bigl(\frac{x - \mu}{2}\Bigr).$$ -/
theorem logisticTarget_eq_quarter_inv_cosh_sq (μ x : ℝ) :
    logisticTarget μ x = (1 / 4 : ℝ) * (Real.cosh ((x - μ) / 2))⁻¹ ^ 2 := by
  rw [logisticTarget_apply, Real.cosh_eq]
  set u : ℝ := (x - μ) / 2
  have h2u : -(x - μ) = -(2 * u) := by
    dsimp only [u]
    ring
  have hexp : Real.exp (-(2 * u)) = (Real.exp (-u)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hprod : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hden : Real.exp u + Real.exp (-u) = Real.exp u * (1 + (Real.exp (-u)) ^ 2) := by
    calc
      Real.exp u + Real.exp (-u)
        = Real.exp u * 1 + Real.exp (-u) * 1 := by ring
      _ = Real.exp u * 1 + Real.exp (-u) * (Real.exp u * Real.exp (-u)) := by rw [hprod]
      _ = Real.exp u * (1 + (Real.exp (-u)) ^ 2) := by ring
  rw [h2u, hexp, hden, inv_div, div_pow, mul_pow,
    show (1 / 4 : ℝ) * (2 ^ 2 / (Real.exp u ^ 2 * (1 + Real.exp (-u) ^ 2) ^ 2)) =
      (Real.exp u * Real.exp (-u)) ^ 2 /
        (Real.exp u ^ 2 * (1 + Real.exp (-u) ^ 2) ^ 2) by
      rw [hprod]; ring]
  rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 (Real.exp_ne_zero u))]

/-- Strict positivity of `logisticTarget μ x`. -/
theorem logisticTarget_pos (μ x : ℝ) : 0 < logisticTarget μ x := by
  rw [logisticTarget_apply]
  positivity

/-- The logistic cumulative distribution function $(1 + e^{-(x - \mu)})^{-1}$ has derivative
`logisticTarget μ x` (`root.tex:621`). -/
theorem hasDerivAt_logisticCDF (μ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + Real.exp (-(t - μ)))⁻¹) (logisticTarget μ x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t - μ)) (-1) x :=
    ((hasDerivAt_id x).sub_const μ).neg
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-(t - μ))) (-Real.exp (-(x - μ))) x := by
    simpa using ((Real.hasDerivAt_exp (-(x - μ))).comp x h1).const_add 1
  refine (h2.inv (by positivity)).congr_deriv ?_
  rw [logisticTarget_apply]
  ring

private lemma cosh_le_cosh_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have hdiff :
      Real.exp b + Real.exp (-b) - (Real.exp a + Real.exp (-a)) =
        Real.exp (-b) * (Real.exp (b - a) - 1) * (Real.exp (a + b) - 1) := by
    have h1 : Real.exp (-b) * Real.exp (b - a) = Real.exp (-a) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-a) * Real.exp (a + b) = Real.exp b := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-b) * Real.exp (a + b) = Real.exp a := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp b + Real.exp (-b) - (Real.exp a + Real.exp (-a))
        = Real.exp (-a) * Real.exp (a + b) + Real.exp (-b) -
            (Real.exp (-b) * Real.exp (a + b) + Real.exp (-a)) := by rw [h2, h3]
      _ = (Real.exp (-a) - Real.exp (-b)) * (Real.exp (a + b) - 1) := by ring
      _ = (Real.exp (-b) * Real.exp (b - a) - Real.exp (-b)) * (Real.exp (a + b) - 1) := by
            rw [h1]
      _ = Real.exp (-b) * (Real.exp (b - a) - 1) * (Real.exp (a + b) - 1) := by ring
  have hba : 0 ≤ Real.exp (b - a) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (sub_nonneg.mpr hab))
  have hab' : 0 ≤ Real.exp (a + b) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by linarith))
  have hprod : 0 ≤ Real.exp (-b) * (Real.exp (b - a) - 1) * (Real.exp (a + b) - 1) :=
    mul_nonneg (mul_nonneg (Real.exp_nonneg _) hba) hab'
  linarith

/-- `logisticTarget μ` is symmetric and unimodal about $\mu$ (`root.tex:621`). -/
theorem isSymmetricUnimodalAbout_logisticTarget (μ : ℝ) :
    IsSymmetricUnimodalAbout (logisticTarget μ) μ := by
  rw [isSymmetricUnimodalAbout_iff, isSymmetricAbout_iff]
  refine ⟨fun x ↦ ?_, fun x y hx hxy ↦ ?_⟩
  · rw [logisticTarget_eq_quarter_inv_cosh_sq, logisticTarget_eq_quarter_inv_cosh_sq,
      show (μ - x - μ) / 2 = -((μ + x - μ) / 2) by ring, Real.cosh_neg]
  · rw [logisticTarget_eq_quarter_inv_cosh_sq, logisticTarget_eq_quarter_inv_cosh_sq,
      add_sub_cancel_left, add_sub_cancel_left]
    have hcosh : Real.cosh (x / 2) ≤ Real.cosh (y / 2) :=
      cosh_le_cosh_of_nonneg (by positivity) (by linarith)
    have hinv : (Real.cosh (y / 2))⁻¹ ≤ (Real.cosh (x / 2))⁻¹ :=
      inv_anti₀ (Real.cosh_pos _) hcosh
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hinv 2) (by positivity)

/-- Generalized hyperbolic secant (GHS) target density
$\pi_{\mathrm{ghs}}(x \mid \alpha, \mu, \sigma) =
\frac{c_\alpha}{\sigma}\,\mathrm{sech}^\alpha\bigl(\frac{\pi\,(x - \mu)}{2\sigma}\bigr)$
from Section 5 (Equation (19), `root.tex:610-613`). -/
def ghsTarget (cAlpha α μ σ x : ℝ) : ℝ :=
  (cAlpha / σ) * ((Real.cosh (Real.pi * (x - μ) / (2 * σ)))⁻¹) ^ α

/-- Definitional formula for `ghsTarget`. -/
theorem ghsTarget_def (cAlpha α μ σ : ℝ) :
    ghsTarget cAlpha α μ σ =
      fun x : ℝ ↦ (cAlpha / σ) * ((Real.cosh (Real.pi * (x - μ) / (2 * σ)))⁻¹) ^ α := by rfl

/-- Pointwise evaluation of `ghsTarget`. -/
@[simp, grind =]
theorem ghsTarget_apply (cAlpha α μ σ x : ℝ) :
    ghsTarget cAlpha α μ σ x =
      (cAlpha / σ) * ((Real.cosh (Real.pi * (x - μ) / (2 * σ)))⁻¹) ^ α := by rfl

/-- Strict positivity of `ghsTarget` for $c_\alpha > 0$ and $\sigma > 0$. -/
theorem ghsTarget_pos {cAlpha α σ : ℝ} (hc : 0 < cAlpha) (hσ : 0 < σ) (μ x : ℝ) :
    0 < ghsTarget cAlpha α μ σ x := by
  rw [ghsTarget_apply]
  exact mul_pos (div_pos hc hσ) (Real.rpow_pos_of_pos (inv_pos.mpr (Real.cosh_pos _)) α)

/-- `ghsTarget cAlpha α μ σ` is symmetric and unimodal about $\mu$ for $c_\alpha \ge 0$,
$\alpha \ge 0$, and $\sigma > 0$ (`root.tex:621`). -/
theorem isSymmetricUnimodalAbout_ghsTarget {cAlpha α σ : ℝ}
    (hc : 0 ≤ cAlpha) (hα : 0 ≤ α) (hσ : 0 < σ) (μ : ℝ) :
    IsSymmetricUnimodalAbout (ghsTarget cAlpha α μ σ) μ := by
  rw [isSymmetricUnimodalAbout_iff, isSymmetricAbout_iff]
  refine ⟨fun x ↦ ?_, fun x y hx hxy ↦ ?_⟩
  · rw [ghsTarget_apply, ghsTarget_apply,
      show Real.pi * (μ - x - μ) / (2 * σ) = -(Real.pi * (μ + x - μ) / (2 * σ)) by ring,
      Real.cosh_neg]
  · rw [ghsTarget_apply, ghsTarget_apply, add_sub_cancel_left, add_sub_cancel_left]
    have harg_nonneg : 0 ≤ Real.pi * x / (2 * σ) :=
      div_nonneg (mul_nonneg Real.pi_pos.le hx) (mul_nonneg zero_le_two hσ.le)
    have harg_le : Real.pi * x / (2 * σ) ≤ Real.pi * y / (2 * σ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hxy Real.pi_pos.le) (mul_nonneg zero_le_two hσ.le)
    have hcosh : Real.cosh (Real.pi * x / (2 * σ)) ≤ Real.cosh (Real.pi * y / (2 * σ)) :=
      cosh_le_cosh_of_nonneg harg_nonneg harg_le
    have hinv : (Real.cosh (Real.pi * y / (2 * σ)))⁻¹ ≤ (Real.cosh (Real.pi * x / (2 * σ)))⁻¹ :=
      inv_anti₀ (Real.cosh_pos _) hcosh
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hinv hα) (div_nonneg hc hσ.le)

/-- Symmetric bimodal Gaussian proposal density
$\phi(x) = \frac{1}{2}\,\mathcal{N}(x^*, \sigma_q^2)(x) +
\frac{1}{2}\,\mathcal{N}(-x^*, \sigma_q^2)(x)$
from Section 4 (`root.tex:481`) and Section 5 (`root.tex:629`). -/
def bimodalGaussianProposal (xStar : ℝ) (σq : ℝ≥0) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * gaussianPDFReal xStar (σq ^ 2) x +
    (1 / 2 : ℝ) * gaussianPDFReal (-xStar) (σq ^ 2) x

/-- Definitional formula for `bimodalGaussianProposal`. -/
theorem bimodalGaussianProposal_def (xStar : ℝ) (σq : ℝ≥0) :
    bimodalGaussianProposal xStar σq =
      fun x : ℝ ↦
        (1 / 2 : ℝ) * gaussianPDFReal xStar (σq ^ 2) x +
          (1 / 2 : ℝ) * gaussianPDFReal (-xStar) (σq ^ 2) x := by rfl

/-- Pointwise evaluation of `bimodalGaussianProposal`. -/
@[simp, grind =]
theorem bimodalGaussianProposal_apply (xStar : ℝ) (σq : ℝ≥0) (x : ℝ) :
    bimodalGaussianProposal xStar σq x =
      (1 / 2 : ℝ) * gaussianPDFReal xStar (σq ^ 2) x +
        (1 / 2 : ℝ) * gaussianPDFReal (-xStar) (σq ^ 2) x := by rfl

/-- Symmetry about $0$ of `bimodalGaussianProposal xStar σq` (`root.tex:481, 629`). -/
theorem isSymmetric0_bimodalGaussianProposal (xStar : ℝ) (σq : ℝ≥0) :
    IsSymmetric0 (bimodalGaussianProposal xStar σq) := by
  rw [isSymmetric0_iff]
  intro x
  simp only [bimodalGaussianProposal_apply, gaussianPDFReal]
  have h1 : (-x - xStar) ^ 2 = (x - -xStar) ^ 2 := by ring
  have h2 : (-x - -xStar) ^ 2 = (x - xStar) ^ 2 := by ring
  rw [h1, h2, add_comm]

/-- For $\sigma_q \neq 0$, `bimodalGaussianProposal xStar σq` is a probability density on
$\mathbb{R}$ (`root.tex:481, 629`). -/
theorem isProbDensity_bimodalGaussianProposal (xStar : ℝ) {σq : ℝ≥0} (hσ : σq ≠ 0) :
    IsProbDensity (bimodalGaussianProposal xStar σq) := by
  have hv : σq ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hint1 : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * gaussianPDFReal xStar (σq ^ 2) x) volume :=
    (integrable_gaussianPDFReal xStar (σq ^ 2)).const_mul (1 / 2)
  have hint2 : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * gaussianPDFReal (-xStar) (σq ^ 2) x) volume :=
    (integrable_gaussianPDFReal (-xStar) (σq ^ 2)).const_mul (1 / 2)
  refine ⟨((measurable_gaussianPDFReal xStar (σq ^ 2)).const_mul (1 / 2)).add
      ((measurable_gaussianPDFReal (-xStar) (σq ^ 2)).const_mul (1 / 2)),
    fun x ↦ add_nonneg
      (mul_nonneg (by positivity) (gaussianPDFReal_nonneg xStar (σq ^ 2) x))
      (mul_nonneg (by positivity) (gaussianPDFReal_nonneg (-xStar) (σq ^ 2) x)),
    hint1.add hint2, ?_⟩
  rw [bimodalGaussianProposal_def, integral_add hint1 hint2,
    integral_const_mul, integral_const_mul,
    integral_gaussianPDFReal_eq_one xStar hv,
    integral_gaussianPDFReal_eq_one (-xStar) hv]
  ring

/-- Effective Sample Size $\mathrm{ESS} := \frac{N}{1 + 2\sum_{k=1}^\infty \rho_k}$
from Section 5 (Equation (20), `root.tex:631-634`). -/
def effectiveSampleSize (N : ℝ) (ρ : ℕ → ℝ) : ℝ :=
  N / (1 + 2 * ∑' k : ℕ, ρ (k + 1))

/-- Definitional formula for `effectiveSampleSize`. -/
theorem effectiveSampleSize_def (N : ℝ) (ρ : ℕ → ℝ) :
    effectiveSampleSize N ρ = N / (1 + 2 * ∑' k : ℕ, ρ (k + 1)) := by rfl

/-- Pointwise evaluation of `effectiveSampleSize`. -/
@[simp, grind =]
theorem effectiveSampleSize_apply (N : ℝ) (ρ : ℕ → ℝ) :
    effectiveSampleSize N ρ = N / (1 + 2 * ∑' k : ℕ, ρ (k + 1)) := by rfl

/-- For uncorrelated samples ($\rho_k = 0$ for all $k \ge 1$), the Effective Sample Size equals
the total sample size $N$ (`root.tex:633-634`). -/
@[grind =]
theorem effectiveSampleSize_zero_corr (N : ℝ) :
    effectiveSampleSize N (fun _ ↦ 0) = N := by
  simp [effectiveSampleSize]

end Papers.arxiv_2511_10967

end
