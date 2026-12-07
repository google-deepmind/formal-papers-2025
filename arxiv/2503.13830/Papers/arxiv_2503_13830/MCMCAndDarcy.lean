module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sohail Reddy, "Hierarchical Gaussian Random
   Fields for Multilevel Markov Chain Monte Carlo: Coupling Stochastic Partial Differential
   Equation and The Karhunen-Loève Decomposition", arXiv:2503.13830 (v1),
   https://arxiv.org/abs/2503.13830. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.DelayedAcceptance
public import PaperLib.Probability.MonteCarlo.PreconditionedCrankNicolson
public import Papers.arxiv_2503_13830.MultilevelDecomp
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Papers.arxiv_2503_13830.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Multilevel Delayed Acceptance MCMC and Mixed Finite Element Darcy Flow

This module formalizes Sections 4 and 5 of Sohail Reddy's paper (`bayes.tex`, lines 1–78;
`problem.tex`, lines 1–47; `results.tex`, line 9):

* Multilevel Monte Carlo (MLMC) telescoping decomposition (Eq. (26)), level-difference
  estimators (Eq. (27)), integrated autocorrelation time (Eqs. (30)–(31)), effective level cost
  (Eq. (29)), and Cauchy–Schwarz optimal sample allocation (Eq. (28)),
* Preconditioned Crank–Nicolson (pCN) proposals, prior invariance, Remark 1 pointwise detailed
  balance $\nu(\xi^C) q(\xi^P \mid \xi^C) = \nu(\xi^P) q(\xi^C \mid \xi^P)$, and
  measure-theoretic Markov-kernel reversibility/invariance (`pcnProposalKernelEuclidean`,
  `pcnMHKernelEuclidean`),
* Algorithm 1 (Multi-Level Delayed Acceptance, `bayes.tex`, lines 55–71), Remark 2 reducing level
  $\ell = 0$ to single-level Metropolis–Hastings (`bayes.tex`, lines 73–77), pointwise two-stage
  detailed balance (`mlda_two_stage_detailed_balance`), and measure-theoretic Markov-kernel
  reversibility and invariance for both recursive multilevel MLDA (`mldaRecursiveKernel`) and the
  coupled product-space multilevel transition (`mldaCoupledKernel`),
* Mixed finite element saddle-point system for Darcy's equations (Eq. (34)), non-singularity via
  the Schur complement $B_h M_h(k)^{-1} B_h^T$, and exact discrete mass conservation $B_h u_h = 0$,
  together with concrete 2-level non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2503_13830.mlmcTelescopingExpectation_eq`: telescoping decomposition (Eq. (26)).
* `Papers.arxiv_2503_13830.mlmcTotalCost_ge_optimal`: Cauchy–Schwarz optimality of the MLMC
  sample allocation (Eq. (28)).
* `Papers.arxiv_2503_13830.pcn_detailed_balance`,
  `Papers.arxiv_2503_13830.isReversible_pcnProposalKernelEuclidean`, and
  `Papers.arxiv_2503_13830.invariant_pcnMHKernelEuclidean`: Remark 1 density and Markov-kernel
  reversibility/invariance of pCN.
* `Papers.arxiv_2503_13830.mlda_two_stage_detailed_balance`,
  `Papers.arxiv_2503_13830.mldaAcceptanceRatio_level_zero`,
  `Papers.arxiv_2503_13830.isReversible_mldaRecursiveKernel`,
  `Papers.arxiv_2503_13830.invariant_mldaRecursiveKernel`,
  `Papers.arxiv_2503_13830.isReversible_mldaCoupledKernel`, and
  `Papers.arxiv_2503_13830.invariant_mldaCoupledKernel`: Algorithm 1 and Remark 2.
* `Papers.arxiv_2503_13830.darcySaddleMatrix_isUnit` and
  `Papers.arxiv_2503_13830.darcySaddle_solve`: invertibility and Schur-complement solution of
  the mixed finite element Darcy saddle-point system (Eq. (34)).

## Source correspondence

* `bayes.tex`, Section 4 (lines 17–77): Eqs. (26)–(31), Remark 1, Algorithm 1, Remark 2.
* `problem.tex`, Section 5 (lines 6–46): Eqs. (32)–(35), Problem 2.
* `results.tex`, Section 6.1 (line 9): Gaussian observation likelihood
  $\mathcal{L}(y_{\mathrm{obs}} \mid \xi) = \exp(-\|\mathcal{F}(\xi) - y_{\mathrm{obs}}\|^2 /
  (2\sigma_\eta^2))$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real
open scoped RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2503_13830

section MLMCAllocation

/-- Multilevel telescoping decomposition
$\mathbb{E}_{\pi_0}[Q_0] + \sum_{\ell=1}^L (\mathbb{E}_{\pi_\ell}[Q_\ell] -
\mathbb{E}_{\pi_{\ell-1}}[Q_{\ell-1}])$ (Eq. (26), `bayes.tex`, lines 17–19). -/
def mlmcTelescopingExpectation (E : ℕ → ℝ) (L : ℕ) : ℝ :=
  E 0 + ∑ ℓ ∈ Finset.Icc 1 L, (E ℓ - E (ℓ - 1))

/-- Exact telescoping identity (Eq. (26), `bayes.tex`, lines 17–19):
$\mathbb{E}_{\pi_0}[Q_0] + \sum_{\ell=1}^L (\mathbb{E}_{\pi_\ell}[Q_\ell] -
\mathbb{E}_{\pi_{\ell-1}}[Q_{\ell-1}]) = \mathbb{E}_{\pi_L}[Q_L]$. -/
theorem mlmcTelescopingExpectation_eq (E : ℕ → ℝ) (L : ℕ) :
    mlmcTelescopingExpectation E L = E L := by
  unfold mlmcTelescopingExpectation
  induction L with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnotmem, Nat.add_sub_cancel]
    linarith

/-- Monte Carlo level-difference estimator
$\widehat{Y}_\ell^{N_\ell} = \frac{1}{N_\ell}\sum_{i=1}^{N_\ell} Y_\ell^{(i)}$
(Eq. (27), `bayes.tex`, lines 21–23). -/
def mlmcLevelDiffEstimator (Y : ℕ → ℝ) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, Y i

/-- Normalized autocorrelation estimate $\rho_Q(\chi)$ at lag $\chi$
(Eq. (31), `bayes.tex`, line 40). -/
def normAutoCorrEstimate (N M : ℕ) (Q : ℕ → ℝ) (μQ σQ : ℝ) (χ : ℕ) : ℝ :=
  (1 / ((N : ℝ) - (χ : ℝ))) *
    ∑ i ∈ Finset.Icc 1 M, ((Q i - μQ) * (Q (i + χ) - μQ)) / (σQ ^ 2)

/-- Integrated autocorrelation time $\tau = 1 + 2 \sum_{\chi=1}^M \rho_Q(\chi)$
(Eq. (30), `bayes.tex`, line 36). -/
def iactEstimate (M : ℕ) (ρ : ℕ → ℝ) : ℝ :=
  1 + 2 * ∑ χ ∈ Finset.Icc 1 M, ρ χ

/-- Effective computational cost per independent sample of $Y_\ell$:
$C_\ell^{\mathrm{eff}} = \lceil\tau_\ell\rceil (C_\ell + \lceil\tau_{\ell-1}\rceil C_{\ell-1})$
for $\ell \ge 1$ and $\lceil\tau_0\rceil C_0$ at $\ell = 0$ (Eq. (29), `bayes.tex`, line 32). -/
def effectiveLevelCost (τ C : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  (Nat.ceil (τ ℓ) : ℝ) *
    (C ℓ + if ℓ = 0 then 0 else (Nat.ceil (τ (ℓ - 1)) : ℝ) * C (ℓ - 1))

/-- Optimal multilevel sample allocation $N_\ell$ for MSE tolerance $\varepsilon^2$
(Eq. (28), `bayes.tex`, line 28). -/
def optimalSampleSize (ε : ℝ) (V C_eff : ℕ → ℝ) (L ℓ : ℕ) : ℝ :=
  (2 / ε ^ 2) * (∑ k ∈ Finset.range (L + 1), Real.sqrt (V k * C_eff k)) *
    Real.sqrt (V ℓ / C_eff ℓ)

/-- Total estimator variance $\sum_{\ell=0}^L V_\ell / N_\ell$. -/
def mlmcTotalVariance (V N : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.range (L + 1), V ℓ / N ℓ

/-- Total computational cost $\sum_{\ell=0}^L N_\ell C_\ell^{\mathrm{eff}}$. -/
def mlmcTotalCost (N C_eff : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.range (L + 1), N ℓ * C_eff ℓ

/-- At the optimal sample allocation (Eq. (28), `bayes.tex`, line 28), the multilevel estimator
variance equals $\varepsilon^2 / 2$. -/
theorem mlmcTotalVariance_optimal {ε : ℝ} (hε : ε ≠ 0) {V C_eff : ℕ → ℝ} {L : ℕ}
    (hV : ∀ ℓ ∈ Finset.range (L + 1), 0 < V ℓ)
    (hC : ∀ ℓ ∈ Finset.range (L + 1), 0 < C_eff ℓ) :
    mlmcTotalVariance V (optimalSampleSize ε V C_eff L) L = ε ^ 2 / 2 := by
  unfold mlmcTotalVariance optimalSampleSize
  set S : ℝ := ∑ k ∈ Finset.range (L + 1), Real.sqrt (V k * C_eff k)
  have hSpos : 0 < S := Finset.sum_pos
    (fun k hk ↦ Real.sqrt_pos.mpr (mul_pos (hV k hk) (hC k hk)))
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ L)⟩
  have hterm : ∀ ℓ ∈ Finset.range (L + 1),
      V ℓ / ((2 / ε ^ 2) * S * Real.sqrt (V ℓ / C_eff ℓ)) =
        (ε ^ 2 / (2 * S)) * Real.sqrt (V ℓ * C_eff ℓ) := by
    intro ℓ hℓ
    have hVℓ : 0 < V ℓ := hV ℓ hℓ
    have hCℓ : 0 < C_eff ℓ := hC ℓ hℓ
    have hsq1 : Real.sqrt (V ℓ) * Real.sqrt (V ℓ) = V ℓ := Real.mul_self_sqrt hVℓ.le
    rw [Real.sqrt_div hVℓ.le, Real.sqrt_mul hVℓ.le]
    have hneV : Real.sqrt (V ℓ) ≠ 0 := (Real.sqrt_pos.mpr hVℓ).ne'
    have hneC : Real.sqrt (C_eff ℓ) ≠ 0 := (Real.sqrt_pos.mpr hCℓ).ne'
    have hneS : S ≠ 0 := hSpos.ne'
    calc
      V ℓ / ((2 / ε ^ 2) * S * (Real.sqrt (V ℓ) / Real.sqrt (C_eff ℓ)))
          = (Real.sqrt (V ℓ) * Real.sqrt (V ℓ)) /
              ((2 / ε ^ 2) * S * (Real.sqrt (V ℓ) / Real.sqrt (C_eff ℓ))) := by rw [hsq1]
      _ = (ε ^ 2 / (2 * S)) * (Real.sqrt (V ℓ) * Real.sqrt (C_eff ℓ)) := by
            field_simp [hε, hneS, hneV, hneC]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  change (ε ^ 2 / (2 * S)) * S = ε ^ 2 / 2
  have hneS : S ≠ 0 := hSpos.ne'
  field_simp [hneS]

/-- At the optimal sample allocation (Eq. (28), `bayes.tex`, line 28), the total computational
cost equals $\frac{2}{\varepsilon^2} \left(\sum_{k=0}^L \sqrt{V_k C_k^{\mathrm{eff}}}\right)^2$. -/
theorem mlmcTotalCost_optimal (ε : ℝ) (hε : ε ≠ 0) {V C_eff : ℕ → ℝ} {L : ℕ}
    (hV : ∀ ℓ ∈ Finset.range (L + 1), 0 ≤ V ℓ)
    (hC : ∀ ℓ ∈ Finset.range (L + 1), 0 < C_eff ℓ) :
    mlmcTotalCost (optimalSampleSize ε V C_eff L) C_eff L =
      (2 / ε ^ 2) * (∑ k ∈ Finset.range (L + 1), Real.sqrt (V k * C_eff k)) ^ 2 := by
  let _ := hε
  unfold mlmcTotalCost optimalSampleSize
  set S : ℝ := ∑ k ∈ Finset.range (L + 1), Real.sqrt (V k * C_eff k)
  have hterm : ∀ ℓ ∈ Finset.range (L + 1),
      ((2 / ε ^ 2) * S * Real.sqrt (V ℓ / C_eff ℓ)) * C_eff ℓ =
        ((2 / ε ^ 2) * S) * Real.sqrt (V ℓ * C_eff ℓ) := by
    intro ℓ hℓ
    have hVℓ : 0 ≤ V ℓ := hV ℓ hℓ
    have hCℓ : 0 < C_eff ℓ := hC ℓ hℓ
    have hsqC : Real.sqrt (C_eff ℓ) * Real.sqrt (C_eff ℓ) = C_eff ℓ := Real.mul_self_sqrt hCℓ.le
    rw [Real.sqrt_div hVℓ, Real.sqrt_mul hVℓ]
    have hneC : Real.sqrt (C_eff ℓ) ≠ 0 := (Real.sqrt_pos.mpr hCℓ).ne'
    calc
      (2 / ε ^ 2) * S * (Real.sqrt (V ℓ) / Real.sqrt (C_eff ℓ)) * C_eff ℓ
          = (2 / ε ^ 2) * S * (Real.sqrt (V ℓ) / Real.sqrt (C_eff ℓ)) *
              (Real.sqrt (C_eff ℓ) * Real.sqrt (C_eff ℓ)) := by rw [hsqC]
      _ = ((2 / ε ^ 2) * S) * (Real.sqrt (V ℓ) * Real.sqrt (C_eff ℓ)) := by
            field_simp [hneC]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  change ((2 / ε ^ 2) * S) * S = (2 / ε ^ 2) * S ^ 2
  ring

/-- Cauchy–Schwarz optimality of `optimalSampleSize`: any positive allocation $(n_\ell)$ achieving
total variance $\sum_{\ell=0}^L V_\ell / n_\ell \le \varepsilon^2 / 2$ incurs total cost at
least as large as `optimalSampleSize`. -/
theorem mlmcTotalCost_ge_optimal {ε : ℝ} (hε : ε ≠ 0) {V C_eff n : ℕ → ℝ} {L : ℕ}
    (hV : ∀ ℓ ∈ Finset.range (L + 1), 0 ≤ V ℓ)
    (hC : ∀ ℓ ∈ Finset.range (L + 1), 0 ≤ C_eff ℓ)
    (hn : ∀ ℓ ∈ Finset.range (L + 1), 0 < n ℓ)
    (hvar : mlmcTotalVariance V n L ≤ ε ^ 2 / 2) :
    (2 / ε ^ 2) * (∑ k ∈ Finset.range (L + 1), Real.sqrt (V k * C_eff k)) ^ 2 ≤
      mlmcTotalCost n C_eff L := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (L + 1))
    (fun ℓ ↦ Real.sqrt (V ℓ / n ℓ)) (fun ℓ ↦ Real.sqrt (n ℓ * C_eff ℓ))
  have hprod : ∀ ℓ ∈ Finset.range (L + 1),
      Real.sqrt (V ℓ / n ℓ) * Real.sqrt (n ℓ * C_eff ℓ) = Real.sqrt (V ℓ * C_eff ℓ) := by
    intro ℓ hℓ
    have hnℓ : 0 < n ℓ := hn ℓ hℓ
    rw [← Real.sqrt_mul (div_nonneg (hV ℓ hℓ) hnℓ.le)]
    congr 1
    field_simp [hnℓ.ne']
  have hsq1 : ∀ ℓ ∈ Finset.range (L + 1), Real.sqrt (V ℓ / n ℓ) ^ 2 = V ℓ / n ℓ := fun ℓ hℓ ↦
    Real.sq_sqrt (div_nonneg (hV ℓ hℓ) (hn ℓ hℓ).le)
  have hsq2 : ∀ ℓ ∈ Finset.range (L + 1), Real.sqrt (n ℓ * C_eff ℓ) ^ 2 = n ℓ * C_eff ℓ :=
    fun ℓ hℓ ↦ Real.sq_sqrt (mul_nonneg (hn ℓ hℓ).le (hC ℓ hℓ))
  rw [Finset.sum_congr rfl hprod, Finset.sum_congr rfl hsq1, Finset.sum_congr rfl hsq2] at hcs
  change (∑ k ∈ Finset.range (L + 1), Real.sqrt (V k * C_eff k)) ^ 2 ≤
    mlmcTotalVariance V n L * mlmcTotalCost n C_eff L at hcs
  have hcost_nonneg : 0 ≤ mlmcTotalCost n C_eff L := Finset.sum_nonneg fun ℓ hℓ ↦
    mul_nonneg (hn ℓ hℓ).le (hC ℓ hℓ)
  have h1 : (∑ k ∈ Finset.range (L + 1), Real.sqrt (V k * C_eff k)) ^ 2 ≤
      (ε ^ 2 / 2) * mlmcTotalCost n C_eff L :=
    hcs.trans (mul_le_mul_of_nonneg_right hvar hcost_nonneg)
  have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  calc
    (2 / ε ^ 2) * (∑ k ∈ Finset.range (L + 1), Real.sqrt (V k * C_eff k)) ^ 2
        ≤ (2 / ε ^ 2) * ((ε ^ 2 / 2) * mlmcTotalCost n C_eff L) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = mlmcTotalCost n C_eff L := by field_simp [hε]

end MLMCAllocation

section PCNAndMLDA

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- Preconditioned Crank–Nicolson (pCN) proposal
$\xi^P = \sqrt{1 - \beta^2}\,\xi^C + \beta \breve{\xi}$ (`bayes.tex`, line 46). -/
def pcnProposal (β : ℝ) (ξ_C ξ_breve : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Real.sqrt (1 - β ^ 2) • ξ_C + β • ξ_breve

/-- Conditional on $\xi^C$, when $\breve{\xi} \sim \mathcal{N}(0, \mathcal{C})$ with
$\mathcal{C} \succeq 0$, the pCN proposal has law
$\mathcal{N}(\sqrt{1 - \beta^2}\,\xi^C, \beta^2 \mathcal{C})$ (`bayes.tex`, line 48). -/
theorem hasLaw_pcnProposal_given_current {P : Measure Ω}
    {ξ_breve : Ω → EuclideanSpace ℝ ι} {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    (hbreve : HasLaw ξ_breve (multivariateGaussian 0 C) P)
    (β : ℝ) (ξ_C : EuclideanSpace ℝ ι) :
    HasLaw (fun ω ↦ pcnProposal β ξ_C (ξ_breve ω))
      (multivariateGaussian (Real.sqrt (1 - β ^ 2) • ξ_C) (β ^ 2 • C)) P where
  aemeasurable := by
    have hmeas :
        Measurable (fun z : EuclideanSpace ℝ ι ↦ Real.sqrt (1 - β ^ 2) • ξ_C + β • z) := by
      fun_prop
    exact hmeas.comp_aemeasurable hbreve.aemeasurable
  map_eq := by
    have hmeas :
        Measurable (fun z : EuclideanSpace ℝ ι ↦ Real.sqrt (1 - β ^ 2) • ξ_C + β • z) := by
      fun_prop
    have hcomp : (fun ω ↦ pcnProposal β ξ_C (ξ_breve ω)) =
        (fun z ↦ Real.sqrt (1 - β ^ 2) • ξ_C + β • z) ∘ ξ_breve := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hbreve.aemeasurable,
      hbreve.map_eq]
    simpa only [smul_zero, add_zero] using
      TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ ι) hC (Real.sqrt (1 - β ^ 2) • ξ_C) β

/-- Prior invariance of the pCN transition: if $\xi^C \sim \mathcal{N}(0, \mathcal{C})$ and
$\breve{\xi} \sim \mathcal{N}(0, \mathcal{C})$ are independent ($\mathcal{C} \succeq 0$ and
$\beta^2 \le 1$), then $\xi^P \sim \mathcal{N}(0, \mathcal{C})$. -/
theorem hasLaw_pcnProposal_stationary {P : Measure Ω}
    {ξ_C ξ_breve : Ω → EuclideanSpace ℝ ι} {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    (hξC : HasLaw ξ_C (multivariateGaussian 0 C) P)
    (hbreve : HasLaw ξ_breve (multivariateGaussian 0 C) P)
    (hindep : IndepFun ξ_C ξ_breve P) {β : ℝ} (hβ : β ^ 2 ≤ 1) :
    HasLaw (fun ω ↦ pcnProposal β (ξ_C ω) (ξ_breve ω)) (multivariateGaussian 0 C) P := by
  let A : Matrix ι ι ℝ := Real.sqrt (1 - β ^ 2) • (1 : Matrix ι ι ℝ)
  let B : Matrix ι ι ℝ := β • (1 : Matrix ι ι ℝ)
  have hfun : (fun ω ↦ pcnProposal β (ξ_C ω) (ξ_breve ω)) =
      fun ω ↦ A.toEuclideanLin (ξ_C ω) + B.toEuclideanLin (ξ_breve ω) := by
    ext ω r
    simp [pcnProposal, A, B, Matrix.toEuclideanLin]
  have hcov : A * C * Aᵀ + B * C * Bᵀ = C := by
    have hsq : Real.sqrt (1 - β ^ 2) ^ 2 = 1 - β ^ 2 := Real.sq_sqrt (by linarith)
    simp only [A, B, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, ← sq, hsq, ← add_smul]
    ring_nf
    simp
  rw [hfun, ← hcov]
  exact hasLaw_add_toEuclideanLin_of_indepFun hξC hC hbreve hC hindep A B

/-- Prior Gaussian density $\nu(\xi)$ of $\mathcal{N}(0, \mathcal{C})$ (`bayes.tex`, line 51). -/
def pcnPriorDensity (C : Matrix ι ι ℝ) (ξ : EuclideanSpace ℝ ι) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal 0 C ξ

/-- pCN transition density $q(\xi^P \mid \xi^C)$ of
$\mathcal{N}(\sqrt{1 - \beta^2}\,\xi^C, \beta^2 \mathcal{C})$ (`bayes.tex`, line 51). -/
def pcnTransitionDensity (β : ℝ) (C : Matrix ι ι ℝ)
    (ξ_C ξ_P : EuclideanSpace ℝ ι) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (Real.sqrt (1 - β ^ 2) • ξ_C) (β ^ 2 • C) ξ_P

/-- Remark 1 (`bayes.tex`, lines 50–52): for any positive-definite covariance $\mathcal{C}$ and
$\beta \neq 0$ with $\beta^2 \le 1$, the pCN proposal satisfies exact detailed balance with
respect to $\nu = \mathcal{N}(0, \mathcal{C})$:
$\nu(\xi^C)\,q(\xi^P \mid \xi^C) = \nu(\xi^P)\,q(\xi^C \mid \xi^P)$. -/
theorem pcn_detailed_balance {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {β : ℝ} (hβ0 : β ≠ 0) (hβ1 : β ^ 2 ≤ 1)
    (ξ_C ξ_P : EuclideanSpace ℝ ι) :
    pcnPriorDensity C ξ_C * pcnTransitionDensity β C ξ_C ξ_P =
      pcnPriorDensity C ξ_P * pcnTransitionDensity β C ξ_P ξ_C := by
  simp only [pcnPriorDensity, pcnTransitionDensity,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  set s : ℝ := Real.sqrt (1 - β ^ 2)
  have hs2 : s ^ 2 = 1 - β ^ 2 := Real.sq_sqrt (by linarith)
  have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ0
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
  have hinv : (β ^ 2 • C)⁻¹ = (β ^ 2)⁻¹ • C⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hβ2, one_smul,
      Matrix.mul_nonsing_inv C hCdet]
  have hlin_inv : ∀ u : EuclideanSpace ℝ ι,
      (β ^ 2 • C)⁻¹.toEuclideanLin u = (β ^ 2)⁻¹ • C⁻¹.toEuclideanLin u := by
    intro u
    ext r
    change (((β ^ 2 • C)⁻¹) *ᵥ u.ofLp) r = ((β ^ 2)⁻¹ • (C⁻¹ *ᵥ u.ofLp)) r
    rw [hinv, Matrix.smul_mulVec]
  have hsymm_inner : ∀ u v : EuclideanSpace ℝ ι,
      ⟪u, C⁻¹.toEuclideanLin v⟫ = ⟪v, C⁻¹.toEuclideanLin u⟫ := by
    intro u v
    have hCinv_symm : C⁻¹ᵀ = C⁻¹ := Matrix.IsSymm.inv hC.posSemidef.isHermitian
    calc
      ⟪u, C⁻¹.toEuclideanLin v⟫
          = (C⁻¹ *ᵥ v.ofLp) ⬝ᵥ u.ofLp := by
            simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin]
      _ = u.ofLp ⬝ᵥ (C⁻¹ *ᵥ v.ofLp) := dotProduct_comm _ _
      _ = (u.ofLp ᵥ* C⁻¹ᵀ) ⬝ᵥ v.ofLp := by
            rw [hCinv_symm, dotProduct_mulVec]
      _ = (C⁻¹ *ᵥ u.ofLp) ⬝ᵥ v.ofLp := by rw [vecMul_transpose]
      _ = ⟪v, C⁻¹.toEuclideanLin u⟫ := by
            simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin]
  have hexp_eq :
      -⟪ξ_C - 0, C⁻¹.toEuclideanLin (ξ_C - 0)⟫ / 2 +
        -⟪ξ_P - s • ξ_C, (β ^ 2 • C)⁻¹.toEuclideanLin (ξ_P - s • ξ_C)⟫ / 2 =
      -⟪ξ_P - 0, C⁻¹.toEuclideanLin (ξ_P - 0)⟫ / 2 +
        -⟪ξ_C - s • ξ_P, (β ^ 2 • C)⁻¹.toEuclideanLin (ξ_C - s • ξ_P)⟫ / 2 := by
    simp only [sub_zero, hlin_inv, inner_smul_right, inner_smul_left, starRingEnd_apply,
      star_trivial, inner_sub_left, inner_sub_right, map_sub, map_smul, hsymm_inner ξ_C ξ_P]
    field_simp [hβ2]
    linear_combination
      (⟪ξ_P, C⁻¹.toEuclideanLin ξ_P⟫ - ⟪ξ_C, C⁻¹.toEuclideanLin ξ_C⟫) * hs2
  calc
    (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪ξ_C - 0, C⁻¹.toEuclideanLin (ξ_C - 0)⟫ / 2) *
      ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (β ^ 2 • C).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪ξ_P - s • ξ_C, (β ^ 2 • C)⁻¹.toEuclideanLin (ξ_P - s • ξ_C)⟫ / 2))
        = ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2) *
            ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (β ^ 2 • C).det ^ (-(1 : ℝ) / 2))) *
          Real.exp (-⟪ξ_C - 0, C⁻¹.toEuclideanLin (ξ_C - 0)⟫ / 2 +
            -⟪ξ_P - s • ξ_C, (β ^ 2 • C)⁻¹.toEuclideanLin (ξ_P - s • ξ_C)⟫ / 2) := by
          rw [Real.exp_add]
          ring
    _ = ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2) *
            ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (β ^ 2 • C).det ^ (-(1 : ℝ) / 2))) *
          Real.exp (-⟪ξ_P - 0, C⁻¹.toEuclideanLin (ξ_P - 0)⟫ / 2 +
            -⟪ξ_C - s • ξ_P, (β ^ 2 • C)⁻¹.toEuclideanLin (ξ_C - s • ξ_P)⟫ / 2) := by
          rw [hexp_eq]
    _ = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪ξ_P - 0, C⁻¹.toEuclideanLin (ξ_P - 0)⟫ / 2) *
      ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (β ^ 2 • C).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪ξ_C - s • ξ_P, (β ^ 2 • C)⁻¹.toEuclideanLin (ξ_C - s • ξ_P)⟫ / 2)) := by
          rw [Real.exp_add]
          ring

/-- Multilevel Delayed Acceptance (MLDA) acceptance ratio (Algorithm 1, `bayes.tex`, line 63):
$\alpha = \min\left\{1, \frac{\mathcal{L}_L(y_{\mathrm{obs}} \mid \widetilde{\xi}_L^P)
\mathcal{L}_\ell(y_{\mathrm{obs}} \mid \xi_\ell^C)}{\mathcal{L}_L(y_{\mathrm{obs}} \mid \xi_L^C)
\mathcal{L}_\ell(y_{\mathrm{obs}} \mid \xi_\ell^\star)}\right\}$. -/
def mldaAcceptanceRatio (L_f_prop L_f_curr L_c_curr L_c_star : ℝ) : ℝ :=
  min 1 ((L_f_prop * L_c_curr) / (L_f_curr * L_c_star))

/-- For nonnegative likelihoods and strictly positive denominators, the MLDA acceptance
probability lies in $[0, 1]$. -/
theorem mldaAcceptanceRatio_mem_Icc {L_f_prop L_f_curr L_c_curr L_c_star : ℝ}
    (h1 : 0 ≤ L_f_prop) (h2 : 0 < L_f_curr) (h3 : 0 ≤ L_c_curr) (h4 : 0 < L_c_star) :
    0 ≤ mldaAcceptanceRatio L_f_prop L_f_curr L_c_curr L_c_star ∧
      mldaAcceptanceRatio L_f_prop L_f_curr L_c_curr L_c_star ≤ 1 := by
  unfold mldaAcceptanceRatio
  refine ⟨le_min zero_le_one (div_nonneg (mul_nonneg h1 h3) (mul_pos h2 h4).le), min_le_left _ _⟩

/-- Remark 2 (`bayes.tex`, lines 73–77): on the coarsest level $\ell = 0$ (where no coarser
level screening is present, i.e. $\mathcal{L}_{-1} \equiv 1$), Algorithm 1 reduces to the
standard single-level Metropolis–Hastings acceptance ratio
$\alpha = \min\left\{1, \frac{\mathcal{L}_0(y_{\mathrm{obs}} \mid \xi_0^P)}
{\mathcal{L}_0(y_{\mathrm{obs}} \mid \xi_0^C)}\right\}$. -/
theorem mldaAcceptanceRatio_level_zero (L_0_prop L_0_curr : ℝ) :
    mldaAcceptanceRatio L_0_prop L_0_curr 1 1 = min 1 (L_0_prop / L_0_curr) := by
  simp [mldaAcceptanceRatio]

/-- Two-stage delayed acceptance detailed balance (Algorithm 1, `bayes.tex`, lines 55–71): when
the proposal kernel $q(y \mid x)$ is reversible with respect to the prior $\nu_L(x)$
($\nu_L(x) q(y \mid x) = \nu_L(y) q(x \mid y)$) and the coarse and fine likelihoods are
strictly positive, the two-stage delayed acceptance flux satisfies detailed balance with respect
to the unnormalized posterior $\widetilde{\pi}_L(x) = \mathcal{L}_L(x) \nu_L(x)$. -/
theorem mlda_two_stage_detailed_balance {ν_x ν_y q_xy q_yx Lc_x Lc_y Lf_x Lf_y : ℝ}
    (hrev : ν_x * q_xy = ν_y * q_yx)
    (hLcx : 0 < Lc_x) (hLcy : 0 < Lc_y) (hLfx : 0 < Lf_x) (hLfy : 0 < Lf_y) :
    (Lf_x * ν_x) * (q_xy * min 1 (Lc_y / Lc_x) * mldaAcceptanceRatio Lf_y Lf_x Lc_x Lc_y) =
      (Lf_y * ν_y) * (q_yx * min 1 (Lc_x / Lc_y) * mldaAcceptanceRatio Lf_x Lf_y Lc_y Lc_x) := by
  unfold mldaAcceptanceRatio
  have h1 : Lf_x * min 1 (Lc_y / Lc_x) * min 1 ((Lf_y * Lc_x) / (Lf_x * Lc_y)) =
      min (Lf_x * min 1 (Lc_y / Lc_x)) (Lf_y * (min 1 (Lc_y / Lc_x) * (Lc_x / Lc_y))) := by
    rw [mul_min_of_nonneg _ _
      (mul_nonneg hLfx.le (le_min zero_le_one (div_nonneg hLcy.le hLcx.le)))]
    congr 1
    · ring
    · field_simp [hLfx.ne', hLcy.ne']
  have h2 : Lf_y * min 1 (Lc_x / Lc_y) * min 1 ((Lf_x * Lc_y) / (Lf_y * Lc_x)) =
      min (Lf_y * min 1 (Lc_x / Lc_y)) (Lf_x * (min 1 (Lc_x / Lc_y) * (Lc_y / Lc_x))) := by
    rw [mul_min_of_nonneg _ _
      (mul_nonneg hLfy.le (le_min zero_le_one (div_nonneg hLcx.le hLcy.le)))]
    congr 1
    · ring
    · field_simp [hLfy.ne', hLcx.ne']
  have hc1 : min 1 (Lc_y / Lc_x) * (Lc_x / Lc_y) = min (Lc_x / Lc_y) 1 := by
    rw [min_mul_of_nonneg _ _ (div_nonneg hLcx.le hLcy.le)]
    congr 1
    · ring
    · field_simp [hLcx.ne', hLcy.ne']
  have hc2 : min 1 (Lc_x / Lc_y) * (Lc_y / Lc_x) = min (Lc_y / Lc_x) 1 := by
    rw [min_mul_of_nonneg _ _ (div_nonneg hLcy.le hLcx.le)]
    congr 1
    · ring
    · field_simp [hLcx.ne', hLcy.ne']
  calc
    (Lf_x * ν_x) * (q_xy * min 1 (Lc_y / Lc_x) * min 1 ((Lf_y * Lc_x) / (Lf_x * Lc_y)))
        = (ν_x * q_xy) * (Lf_x * min 1 (Lc_y / Lc_x) * min 1 ((Lf_y * Lc_x) / (Lf_x * Lc_y))) := by
          ring
    _ = (ν_y * q_yx) * (Lf_y * min 1 (Lc_x / Lc_y) * min 1 ((Lf_x * Lc_y) / (Lf_y * Lc_x))) := by
          rw [hrev, h1, h2, hc1, hc2, min_comm (Lc_x / Lc_y) 1, min_comm (Lc_y / Lc_x) 1, min_comm]
    _ = (Lf_y * ν_y) * (q_yx * min 1 (Lc_x / Lc_y) * min 1 ((Lf_x * Lc_y) / (Lf_y * Lc_x))) := by
          ring

end PCNAndMLDA

section MLDAKernels

open scoped ENNReal ProbabilityTheory

section EuclideanPCNKernels

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Measure-theoretic preconditioned Crank–Nicolson (pCN) proposal Markov kernel on
`EuclideanSpace ℝ ι` centered at the Gaussian prior `multivariateGaussian 0 C` (`bayes.tex`,
lines 46–52). -/
def pcnProposalKernelEuclidean (C : Matrix ι ι ℝ) (β : ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  pcnProposalKernel (multivariateGaussian 0 C) β 0

/-- `pcnProposalKernelEuclidean` is a Markov kernel. -/
theorem isMarkovKernel_pcnProposalKernelEuclidean (C : Matrix ι ι ℝ) (β : ℝ) :
    IsMarkovKernel (pcnProposalKernelEuclidean C β) := by
  unfold pcnProposalKernelEuclidean
  infer_instance

/-- Measure-theoretic Remark 1 (`bayes.tex`, lines 50–52): for $|\beta| \le 1$, the centered pCN
proposal kernel `pcnProposalKernelEuclidean C β` is reversible with respect to the Gaussian prior
`multivariateGaussian 0 C`. -/
theorem isReversible_pcnProposalKernelEuclidean (C : Matrix ι ι ℝ) {β : ℝ} (hβ : |β| ≤ 1) :
    (pcnProposalKernelEuclidean C β).IsReversible (multivariateGaussian 0 C) :=
  isReversible_pcnProposalKernel_zero integral_id_multivariateGaussian hβ

/-- Measure-theoretic pCN Metropolis–Hastings Markov kernel targeting the Gibbs posterior
induced by prior `multivariateGaussian 0 C` and misfit potential `Φ`. -/
def pcnMHKernelEuclidean (C : Matrix ι ι ℝ) (β : ℝ) (Φ : EuclideanSpace ℝ ι → ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  pcnKernel (multivariateGaussian 0 C) β 0 Φ

/-- `pcnMHKernelEuclidean` is a Markov kernel for any measurable potential `Φ`. -/
theorem isMarkovKernel_pcnMHKernelEuclidean (C : Matrix ι ι ℝ) (β : ℝ)
    {Φ : EuclideanSpace ℝ ι → ℝ} (hΦ : Measurable Φ) :
    IsMarkovKernel (pcnMHKernelEuclidean C β Φ) :=
  isMarkovKernel_pcnKernel (multivariateGaussian 0 C) β 0 hΦ

/-- Measure-theoretic detailed balance of `pcnMHKernelEuclidean` with respect to
`gibbsPosterior (multivariateGaussian 0 C) Φ` when $|\beta| \le 1$. -/
theorem isReversible_pcnMHKernelEuclidean (C : Matrix ι ι ℝ) {β : ℝ} (hβ : |β| ≤ 1)
    {Φ : EuclideanSpace ℝ ι → ℝ} (hΦ : Measurable Φ) :
    (pcnMHKernelEuclidean C β Φ).IsReversible (gibbsPosterior (multivariateGaussian 0 C) Φ) :=
  isReversible_pcnKernel_zero_gibbsPosterior integral_id_multivariateGaussian hβ hΦ

/-- Measure-theoretic stationarity (`Kernel.Invariant`) of
`gibbsPosterior (multivariateGaussian 0 C) Φ` under `pcnMHKernelEuclidean` when $|\beta| \le 1$. -/
theorem invariant_pcnMHKernelEuclidean (C : Matrix ι ι ℝ) {β : ℝ} (hβ : |β| ≤ 1)
    {Φ : EuclideanSpace ℝ ι → ℝ} (hΦ : Measurable Φ) :
    (pcnMHKernelEuclidean C β Φ).Invariant (gibbsPosterior (multivariateGaussian 0 C) Φ) :=
  invariant_pcnKernel_zero_gibbsPosterior integral_id_multivariateGaussian hβ hΦ

end EuclideanPCNKernels

section RecursiveMLDA

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Recursive Multilevel Delayed Acceptance (MLDA) Markov transition kernel across levels
`0, 1, ..., ℓ` (Algorithm 1 & Remark 2, `bayes.tex`, lines 55–77): level `0` runs single-level
Metropolis–Hastings with base proposal `P₀` and coarsest likelihood `L 0`, and each level
`ℓ + 1` applies `delayedAcceptanceKernel` using the level-`ℓ` chain as Stage-1 proposal. -/
def mldaRecursiveKernel (P₀ : Kernel Θ Θ) (L : ℕ → Θ → ℝ≥0∞) : ℕ → Kernel Θ Θ
  | 0 => acceptRejectKernel P₀ (targetRatioAcceptProb (L 0))
  | ℓ + 1 => delayedAcceptanceKernel (mldaRecursiveKernel P₀ L ℓ) (L ℓ) (L (ℓ + 1))

/-- Remark 2 (`bayes.tex`, lines 73–77): level `0` of `mldaRecursiveKernel` reduces to the
single-level Metropolis–Hastings kernel `acceptRejectKernel P₀ (targetRatioAcceptProb (L 0))`. -/
theorem mldaRecursiveKernel_zero (P₀ : Kernel Θ Θ) (L : ℕ → Θ → ℝ≥0∞) :
    mldaRecursiveKernel P₀ L 0 = acceptRejectKernel P₀ (targetRatioAcceptProb (L 0)) := by
  rw [mldaRecursiveKernel]

/-- Recursive step of `mldaRecursiveKernel`: level `ℓ + 1` is two-stage delayed acceptance with
Stage-1 kernel `mldaRecursiveKernel P₀ L ℓ`, surrogate `L ℓ`, and target `L (ℓ + 1)`. -/
theorem mldaRecursiveKernel_succ (P₀ : Kernel Θ Θ) (L : ℕ → Θ → ℝ≥0∞) (ℓ : ℕ) :
    mldaRecursiveKernel P₀ L (ℓ + 1) =
      delayedAcceptanceKernel (mldaRecursiveKernel P₀ L ℓ) (L ℓ) (L (ℓ + 1)) := by
  rw [mldaRecursiveKernel]

/-- For any Markov base proposal `P₀` and measurable level likelihoods `L k` ($k \le \ell$),
`mldaRecursiveKernel P₀ L ℓ` is a Markov kernel. -/
theorem isMarkovKernel_mldaRecursiveKernel (P₀ : Kernel Θ Θ) [IsMarkovKernel P₀]
    (L : ℕ → Θ → ℝ≥0∞) (ℓ : ℕ) (hL : ∀ k, k ≤ ℓ → Measurable (L k)) :
    IsMarkovKernel (mldaRecursiveKernel P₀ L ℓ) := by
  induction ℓ with
  | zero =>
    exact isMarkovKernel_acceptRejectKernel P₀
      (measurable_uncurry_targetRatioAcceptProb (hL 0 le_rfl)) (targetRatioAcceptProb_le_one _)
  | succ k ih =>
    have hk : ∀ j, j ≤ k → Measurable (L j) := fun j hj ↦ hL j (Nat.le_succ_of_le hj)
    have : IsMarkovKernel (mldaRecursiveKernel P₀ L k) := ih hk
    exact isMarkovKernel_delayedAcceptanceKernel (mldaRecursiveKernel P₀ L k)
      (hL k (Nat.le_succ k)) (hL (k + 1) le_rfl)

/-- Measure-theoretic detailed balance of the recursive MLDA hierarchy (Algorithm 1 & Remark 2):
if `P₀` is a Markov kernel reversible with respect to a $\sigma$-finite prior `ν`, each level
likelihood `L k` ($k \le \ell$) is measurable and finite everywhere, and support domination
`L k θ = 0 → L (k + 1) θ = 0` holds $\nu$-a.e. for $k < \ell$, then
`mldaRecursiveKernel P₀ L ℓ` is reversible with respect to `ν.withDensity (L ℓ)`. -/
theorem isReversible_mldaRecursiveKernel {ν : Measure Θ} [SigmaFinite ν]
    (P₀ : Kernel Θ Θ) [IsMarkovKernel P₀] (hP₀ : P₀.IsReversible ν)
    (L : ℕ → Θ → ℝ≥0∞) (ℓ : ℕ)
    (hL_meas : ∀ k, k ≤ ℓ → Measurable (L k))
    (hL_top : ∀ k, k ≤ ℓ → ∀ θ, L k θ ≠ ⊤)
    (hdom : ∀ k, k < ℓ → ∀ᵐ θ ∂ν, L k θ = 0 → L (k + 1) θ = 0) :
    (mldaRecursiveKernel P₀ L ℓ).IsReversible (ν.withDensity (L ℓ)) := by
  induction ℓ with
  | zero =>
    exact isReversible_acceptRejectKernel_withDensity hP₀ (hL_meas 0 le_rfl) (hL_top 0 le_rfl)
  | succ k ih =>
    have hk_meas : ∀ j, j ≤ k → Measurable (L j) := fun j hj ↦
      hL_meas j (Nat.le_succ_of_le hj)
    have hk_top : ∀ j, j ≤ k → ∀ θ, L j θ ≠ ⊤ := fun j hj ↦
      hL_top j (Nat.le_succ_of_le hj)
    have hk_dom : ∀ j, j < k → ∀ᵐ θ ∂ν, L j θ = 0 → L (j + 1) θ = 0 := fun j hj ↦
      hdom j (Nat.lt_succ_of_lt hj)
    have : IsMarkovKernel (mldaRecursiveKernel P₀ L k) :=
      isMarkovKernel_mldaRecursiveKernel P₀ L k hk_meas
    exact isReversible_delayedAcceptanceKernel ν (mldaRecursiveKernel P₀ L k)
      (hL_meas k (Nat.le_succ k)) (hL_meas (k + 1) le_rfl)
      (hL_top k (Nat.le_succ k)) (hL_top (k + 1) le_rfl)
      (ih hk_meas hk_top hk_dom) (hdom k (Nat.lt_succ_self k))

/-- Stationarity (`Kernel.Invariant`) of the level-`ℓ` unnormalized Bayesian posterior
`ν.withDensity (L ℓ)` under `mldaRecursiveKernel P₀ L ℓ`. -/
theorem invariant_mldaRecursiveKernel {ν : Measure Θ} [SigmaFinite ν]
    (P₀ : Kernel Θ Θ) [IsMarkovKernel P₀] (hP₀ : P₀.IsReversible ν)
    (L : ℕ → Θ → ℝ≥0∞) (ℓ : ℕ)
    (hL_meas : ∀ k, k ≤ ℓ → Measurable (L k))
    (hL_top : ∀ k, k ≤ ℓ → ∀ θ, L k θ ≠ ⊤)
    (hdom : ∀ k, k < ℓ → ∀ᵐ θ ∂ν, L k θ = 0 → L (k + 1) θ = 0) :
    (mldaRecursiveKernel P₀ L ℓ).Invariant (ν.withDensity (L ℓ)) := by
  have : IsMarkovKernel (mldaRecursiveKernel P₀ L ℓ) :=
    isMarkovKernel_mldaRecursiveKernel P₀ L ℓ hL_meas
  exact (isReversible_mldaRecursiveKernel P₀ hP₀ L ℓ hL_meas hL_top hdom).invariant

end RecursiveMLDA

section CoupledMLDA

/-- Coupled two-level MLDA transition kernel on the product space `Θ_c × Θ_f` (Algorithm 1,
`bayes.tex`, lines 55–71): Stage 1 runs the joint product proposal `jointProductProposal K_c q_f`
(proposing a coarse-chain state from `K_c` and an independent fine-level white-noise state from
`q_f`), and Stage 2 accepts or rejects the hierarchical reconstruction `Φ x_c x_f` against the
surrogate `L_c x_c` via `delayedAcceptanceKernel`. -/
def mldaCoupledKernel {Θ_c Θ_f Θ_t : Type*} [MeasurableSpace Θ_c] [MeasurableSpace Θ_f]
    (K_c : Kernel Θ_c Θ_c) (q_f : Kernel Θ_f Θ_f)
    (L_c : Θ_c → ℝ≥0∞) (L_f : Θ_t → ℝ≥0∞) (Φ : Θ_c → Θ_f → Θ_t) :
    Kernel (Θ_c × Θ_f) (Θ_c × Θ_f) :=
  delayedAcceptanceKernel (jointProductProposal K_c q_f)
    (fun p ↦ L_c p.1) (fun p ↦ L_f (Φ p.1 p.2))

/-- For strictly positive finite denominators, the Stage-2 acceptance probability inside
`mldaCoupledKernel` coincides pointwise with `mldaAcceptanceRatio` (Algorithm 1, `bayes.tex`,
line 63). -/
theorem mldaCoupledKernel_acceptProb_eq {Θ_c Θ_f Θ_t : Type*}
    (L_c : Θ_c → ℝ) (L_f : Θ_t → ℝ) (Φ : Θ_c → Θ_f → Θ_t) (p p' : Θ_c × Θ_f)
    (hLfp' : 0 ≤ L_f (Φ p'.1 p'.2)) (hLfp : 0 < L_f (Φ p.1 p.2))
    (hLcp : 0 ≤ L_c p.1) (hLcp' : 0 < L_c p'.1) :
    (delayedAcceptanceProb (fun q ↦ ENNReal.ofReal (L_c q.1))
      (fun q ↦ ENNReal.ofReal (L_f (Φ q.1 q.2))) p p').toReal =
      mldaAcceptanceRatio (L_f (Φ p'.1 p'.2)) (L_f (Φ p.1 p.2)) (L_c p.1) (L_c p'.1) := by
  have hden_pos : 0 < L_f (Φ p.1 p.2) * L_c p'.1 := mul_pos hLfp hLcp'
  have hden_ne0 : ENNReal.ofReal (L_f (Φ p.1 p.2) * L_c p'.1) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr hden_pos
  simp only [delayedAcceptanceProb_def,
    ← ENNReal.ofReal_mul hLfp', ← ENNReal.ofReal_mul hLfp.le,
    ← ENNReal.ofReal_div_of_pos hden_pos, hden_ne0, ↓reduceIte]
  unfold mldaAcceptanceRatio
  set r : ℝ := (L_f (Φ p'.1 p'.2) * L_c p.1) / (L_f (Φ p.1 p.2) * L_c p'.1)
  rcases le_total 1 r with h | h
  · have hr : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal h
    rw [min_eq_left hr, min_eq_left h]
    simp
  · have hr : ENNReal.ofReal r ≤ 1 := ENNReal.ofReal_le_one.mpr h
    rw [min_eq_right hr, min_eq_right h,
      ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hLfp' hLcp) hden_pos.le)]

/-- For Markov kernels `K_c` and `q_f` and measurable likelihood maps, `mldaCoupledKernel` is
a Markov kernel. -/
theorem isMarkovKernel_mldaCoupledKernel {Θ_c Θ_f Θ_t : Type*}
    [MeasurableSpace Θ_c] [MeasurableSpace Θ_f]
    (K_c : Kernel Θ_c Θ_c) (q_f : Kernel Θ_f Θ_f)
    [IsMarkovKernel K_c] [IsMarkovKernel q_f]
    {L_c : Θ_c → ℝ≥0∞} {L_f : Θ_t → ℝ≥0∞} {Φ : Θ_c → Θ_f → Θ_t}
    (hLc : Measurable L_c) (hLfΦ : Measurable (fun p : Θ_c × Θ_f ↦ L_f (Φ p.1 p.2))) :
    IsMarkovKernel (mldaCoupledKernel K_c q_f L_c L_f Φ) :=
  isMarkovKernel_delayedAcceptanceKernel (jointProductProposal K_c q_f)
    (hLc.comp measurable_fst) hLfΦ

/-- Measure-theoretic detailed balance of `mldaCoupledKernel` on `Θ_c × Θ_f` (Algorithm 1):
when `K_c` is reversible with respect to the coarse posterior `ν_c.withDensity L_c`, `q_f` is
reversible with respect to `ν_f`, and the support domination `L_c p.1 = 0 → L_f (Φ p.1 p.2) = 0`
holds `(ν_c.prod ν_f)`-a.e., `mldaCoupledKernel` is reversible with respect to the joint
posterior `(ν_c.prod ν_f).withDensity (fun p ↦ L_f (Φ p.1 p.2))`. -/
theorem isReversible_mldaCoupledKernel {Θ_c Θ_f Θ_t : Type*}
    [MeasurableSpace Θ_c] [MeasurableSpace Θ_f]
    {ν_c : Measure Θ_c} {ν_f : Measure Θ_f} [SigmaFinite ν_c] [SigmaFinite ν_f]
    (K_c : Kernel Θ_c Θ_c) (q_f : Kernel Θ_f Θ_f)
    [IsFiniteKernel K_c] [IsFiniteKernel q_f]
    {L_c : Θ_c → ℝ≥0∞} {L_f : Θ_t → ℝ≥0∞} {Φ : Θ_c → Θ_f → Θ_t}
    (hLc : Measurable L_c) (hLfΦ : Measurable (fun p : Θ_c × Θ_f ↦ L_f (Φ p.1 p.2)))
    (hLc_top : ∀ x, L_c x ≠ ⊤) (hLf_top : ∀ t, L_f t ≠ ⊤)
    (hKc_rev : K_c.IsReversible (ν_c.withDensity L_c))
    (hqf_rev : q_f.IsReversible ν_f)
    (hdom : ∀ᵐ p ∂(ν_c.prod ν_f), L_c p.1 = 0 → L_f (Φ p.1 p.2) = 0) :
    (mldaCoupledKernel K_c q_f L_c L_f Φ).IsReversible
      ((ν_c.prod ν_f).withDensity (fun p ↦ L_f (Φ p.1 p.2))) := by
  have : SigmaFinite (ν_c.withDensity L_c) := SigmaFinite.withDensity_of_ne_top' hLc_top
  have hstage1 :
      (jointProductProposal K_c q_f).IsReversible
        ((ν_c.prod ν_f).withDensity (fun p ↦ L_c p.1)) := by
    rw [← prod_withDensity_left hLc]
    exact isReversible_jointProductProposal hKc_rev hqf_rev
  exact isReversible_delayedAcceptanceKernel (ν_c.prod ν_f) (jointProductProposal K_c q_f)
    (hLc.comp measurable_fst) hLfΦ (fun p ↦ hLc_top p.1) (fun p ↦ hLf_top (Φ p.1 p.2))
    hstage1 hdom

/-- Stationarity (`Kernel.Invariant`) of `(ν_c.prod ν_f).withDensity (fun p ↦ L_f (Φ p.1 p.2))`
under `mldaCoupledKernel`. -/
theorem invariant_mldaCoupledKernel {Θ_c Θ_f Θ_t : Type*}
    [MeasurableSpace Θ_c] [MeasurableSpace Θ_f]
    {ν_c : Measure Θ_c} {ν_f : Measure Θ_f} [SigmaFinite ν_c] [SigmaFinite ν_f]
    (K_c : Kernel Θ_c Θ_c) (q_f : Kernel Θ_f Θ_f)
    [IsMarkovKernel K_c] [IsMarkovKernel q_f]
    {L_c : Θ_c → ℝ≥0∞} {L_f : Θ_t → ℝ≥0∞} {Φ : Θ_c → Θ_f → Θ_t}
    (hLc : Measurable L_c) (hLfΦ : Measurable (fun p : Θ_c × Θ_f ↦ L_f (Φ p.1 p.2)))
    (hLc_top : ∀ x, L_c x ≠ ⊤) (hLf_top : ∀ t, L_f t ≠ ⊤)
    (hKc_rev : K_c.IsReversible (ν_c.withDensity L_c))
    (hqf_rev : q_f.IsReversible ν_f)
    (hdom : ∀ᵐ p ∂(ν_c.prod ν_f), L_c p.1 = 0 → L_f (Φ p.1 p.2) = 0) :
    (mldaCoupledKernel K_c q_f L_c L_f Φ).Invariant
      ((ν_c.prod ν_f).withDensity (fun p ↦ L_f (Φ p.1 p.2))) := by
  have : IsMarkovKernel (mldaCoupledKernel K_c q_f L_c L_f Φ) :=
    isMarkovKernel_mldaCoupledKernel K_c q_f hLc hLfΦ
  exact (isReversible_mldaCoupledKernel K_c q_f hLc hLfΦ hLc_top hLf_top
    hKc_rev hqf_rev hdom).invariant

private lemma map_withDensity_comp_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : Measurable f)
    (hmap : μ.map f = ν) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = ν.withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    ← hmap, setLIntegral_map hs hg hf]
  rfl

/-- Target posterior pushforward invariance for `mldaCoupledKernel`: when the multilevel
coupling `Function.uncurry Φ` maps `ν_c.prod ν_f` to `ν_t` (as in Theorem 1 /
`hasLaw_multigridWhiteNoise`), one Markov transition step of `mldaCoupledKernel` starting from
its stationary joint posterior pushes forward along `Function.uncurry Φ` to the exact
fine-level unnormalized posterior `ν_t.withDensity L_f`. -/
theorem map_invariant_mldaCoupledKernel {Θ_c Θ_f Θ_t : Type*}
    [MeasurableSpace Θ_c] [MeasurableSpace Θ_f] [MeasurableSpace Θ_t]
    {ν_c : Measure Θ_c} {ν_f : Measure Θ_f} {ν_t : Measure Θ_t}
    [SigmaFinite ν_c] [SigmaFinite ν_f]
    (K_c : Kernel Θ_c Θ_c) (q_f : Kernel Θ_f Θ_f)
    [IsMarkovKernel K_c] [IsMarkovKernel q_f]
    {L_c : Θ_c → ℝ≥0∞} {L_f : Θ_t → ℝ≥0∞} {Φ : Θ_c → Θ_f → Θ_t}
    (hΦ : Measurable (Function.uncurry Φ)) (hLc : Measurable L_c) (hLf : Measurable L_f)
    (hLc_top : ∀ x, L_c x ≠ ⊤) (hLf_top : ∀ t, L_f t ≠ ⊤)
    (hKc_rev : K_c.IsReversible (ν_c.withDensity L_c))
    (hqf_rev : q_f.IsReversible ν_f)
    (hdom : ∀ᵐ p ∂(ν_c.prod ν_f), L_c p.1 = 0 → L_f (Φ p.1 p.2) = 0)
    (hmap : (ν_c.prod ν_f).map (Function.uncurry Φ) = ν_t) :
    (((ν_c.prod ν_f).withDensity (fun p ↦ L_f (Φ p.1 p.2))).bind
        (mldaCoupledKernel K_c q_f L_c L_f Φ)).map (Function.uncurry Φ) =
      ν_t.withDensity L_f := by
  have hLfΦ : Measurable (fun p : Θ_c × Θ_f ↦ L_f (Φ p.1 p.2)) := hLf.comp hΦ
  rw [(invariant_mldaCoupledKernel K_c q_f hLc hLfΦ hLc_top hLf_top
    hKc_rev hqf_rev hdom).def]
  exact map_withDensity_comp_eq hΦ hmap hLf

end CoupledMLDA

end MLDAKernels

section DarcySaddlePoint

/-- Log-normal permeability field $k(x) = \exp(\theta(x))$ (`problem.tex`, line 22). -/
def logNormalPermeability (θ : ℝ) : ℝ :=
  Real.exp θ

/-- Log-normal permeability $k(x) = \exp(\theta(x))$ is strictly positive everywhere. -/
theorem logNormalPermeability_pos (θ : ℝ) : 0 < logNormalPermeability θ :=
  Real.exp_pos θ

/-- Gaussian observation likelihood
$\mathcal{L}(y_{\mathrm{obs}} \mid \xi) = \exp(-\|\mathcal{F}(\xi) - y_{\mathrm{obs}}\|^2 /
(2\sigma_\eta^2))$ (`results.tex`, line 9). -/
def gaussianLikelihood {ι : Type*} [Fintype ι] (σ_ηSq : ℝ)
    (F_ξ y_obs : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (-‖F_ξ - y_obs‖ ^ 2 / (2 * σ_ηSq))

/-- The Gaussian observation likelihood is strictly positive. -/
theorem gaussianLikelihood_pos {ι : Type*} [Fintype ι] (σ_ηSq : ℝ)
    (F_ξ y_obs : EuclideanSpace ℝ ι) : 0 < gaussianLikelihood σ_ηSq F_ξ y_obs :=
  Real.exp_pos _

section MixedFEM

variable {ι_u ι_p : Type*} [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_p] [DecidableEq ι_p]

/-- Mixed finite element Darcy saddle-point block matrix
$\begin{bmatrix} M_h(k) & B_h^T \\ B_h & 0 \end{bmatrix}$ (Eq. (34), `problem.tex`, line 41). -/
def darcySaddleMatrix (M_k : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) :
    Matrix (ι_u ⊕ ι_p) (ι_u ⊕ ι_p) ℝ :=
  Matrix.fromBlocks M_k Bᵀ B 0

/-- Mixed finite element Darcy right-hand side vector $\begin{bmatrix} f_h \\ 0 \end{bmatrix}$
(Eq. (34), `problem.tex`, line 41). -/
def darcySaddleRHS (f_h : ι_u → ℝ) : ι_u ⊕ ι_p → ℝ :=
  Sum.elim f_h 0

/-- Pressure Schur complement $S_p = B_h M_h(k)^{-1} B_h^T$ of the Darcy saddle-point system. -/
def darcySchurComplement (M_k : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) :
    Matrix ι_p ι_p ℝ :=
  B * M_k⁻¹ * Bᵀ

/-- Schur-complement discrete pressure solution
$p_h = (B_h M_h(k)^{-1} B_h^T)^{-1} B_h M_h(k)^{-1} f_h$. -/
def darcyPressureSol (M_k : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) (f_h : ι_u → ℝ) :
    ι_p → ℝ :=
  (darcySchurComplement M_k B)⁻¹ *ᵥ (B *ᵥ (M_k⁻¹ *ᵥ f_h))

/-- Schur-complement discrete velocity solution
$u_h = M_h(k)^{-1}(f_h - B_h^T p_h)$. -/
def darcyVelocitySol (M_k : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) (f_h : ι_u → ℝ) :
    ι_u → ℝ :=
  M_k⁻¹ *ᵥ (f_h - Bᵀ *ᵥ darcyPressureSol M_k B f_h)

/-- Invertibility of the mixed finite element Darcy saddle-point matrix (Eq. (34),
`problem.tex`, line 41) whenever the velocity mass matrix $M_h(k)$ and the Schur complement
$B_h M_h(k)^{-1} B_h^T$ are invertible (via `Matrix.isUnit_fromBlocks_iff_of_invertible₁₁`). -/
theorem darcySaddleMatrix_isUnit {M_k : Matrix ι_u ι_u ℝ} {B : Matrix ι_p ι_u ℝ}
    (hM : IsUnit M_k) (hS : IsUnit (darcySchurComplement M_k B)) :
    IsUnit (darcySaddleMatrix M_k B) := by
  cases hM.nonempty_invertible
  unfold darcySaddleMatrix
  rw [Matrix.isUnit_fromBlocks_iff_of_invertible₁₁, invOf_eq_nonsing_inv]
  have hneg : (0 : Matrix ι_p ι_p ℝ) - B * M_k⁻¹ * Bᵀ = -darcySchurComplement M_k B := by
    simp [darcySchurComplement]
  rw [hneg]
  exact hS.neg

/-- Exact solution and discrete mass conservation (Eqs. (33) and (34), `problem.tex`,
lines 36–46): when $M_h(k)$ and $B_h M_h(k)^{-1} B_h^T$ are invertible, $(u_h, p_h)$ solves the
saddle-point system and satisfies $B_h u_h = 0$. -/
theorem darcySaddle_solve {M_k : Matrix ι_u ι_u ℝ} {B : Matrix ι_p ι_u ℝ}
    (hM : IsUnit M_k) (hS : IsUnit (darcySchurComplement M_k B)) (f_h : ι_u → ℝ) :
    darcySaddleMatrix M_k B *ᵥ Sum.elim (darcyVelocitySol M_k B f_h) (darcyPressureSol M_k B f_h) =
      darcySaddleRHS f_h ∧
    B *ᵥ darcyVelocitySol M_k B f_h = 0 := by
  have hMdet := (Matrix.isUnit_iff_isUnit_det M_k).mp hM
  have hSdet := (Matrix.isUnit_iff_isUnit_det (darcySchurComplement M_k B)).mp hS
  have hBu : B *ᵥ darcyVelocitySol M_k B f_h = 0 := by
    unfold darcyVelocitySol darcyPressureSol
    calc
      B *ᵥ (M_k⁻¹ *ᵥ (f_h - Bᵀ *ᵥ ((darcySchurComplement M_k B)⁻¹ *ᵥ (B *ᵥ (M_k⁻¹ *ᵥ f_h)))))
          = B *ᵥ (M_k⁻¹ *ᵥ f_h) -
              B *ᵥ (M_k⁻¹ *ᵥ
                (Bᵀ *ᵥ ((darcySchurComplement M_k B)⁻¹ *ᵥ (B *ᵥ (M_k⁻¹ *ᵥ f_h))))) := by
            rw [mulVec_sub, mulVec_sub]
      _ = B *ᵥ (M_k⁻¹ *ᵥ f_h) -
            (darcySchurComplement M_k B * (darcySchurComplement M_k B)⁻¹) *ᵥ
              (B *ᵥ (M_k⁻¹ *ᵥ f_h)) := by
            unfold darcySchurComplement
            rw [← mulVec_mulVec _ (B * M_k⁻¹ * Bᵀ), ← mulVec_mulVec _ (B * M_k⁻¹) Bᵀ,
              ← mulVec_mulVec _ B M_k⁻¹]
      _ = 0 := by
            rw [Matrix.mul_nonsing_inv (darcySchurComplement M_k B) hSdet, one_mulVec, sub_self]
  have hMu : M_k *ᵥ darcyVelocitySol M_k B f_h + Bᵀ *ᵥ darcyPressureSol M_k B f_h = f_h := by
    unfold darcyVelocitySol
    calc
      M_k *ᵥ (M_k⁻¹ *ᵥ (f_h - Bᵀ *ᵥ darcyPressureSol M_k B f_h)) +
          Bᵀ *ᵥ darcyPressureSol M_k B f_h
          = (M_k * M_k⁻¹) *ᵥ (f_h - Bᵀ *ᵥ darcyPressureSol M_k B f_h) +
              Bᵀ *ᵥ darcyPressureSol M_k B f_h := by
            rw [mulVec_mulVec]
      _ = (f_h - Bᵀ *ᵥ darcyPressureSol M_k B f_h) + Bᵀ *ᵥ darcyPressureSol M_k B f_h := by
            rw [Matrix.mul_nonsing_inv M_k hMdet, one_mulVec]
      _ = f_h := sub_add_cancel _ _
  refine ⟨?_, hBu⟩
  unfold darcySaddleMatrix darcySaddleRHS
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hMu, hBu, zero_mulVec,
    add_zero]

end MixedFEM

section NonVacuityWitness

/-- Concrete 2-level hierarchy and mixed finite element Darcy non-vacuity check:
with coarse space $\mathbb{R}^1$ ($M_0 = [2]$), fine space $\mathbb{R}^2$ ($M_1 = I_2$),
prolongation $P = [1, 1]^T$, modal basis $\widehat{\Psi} = [1]$, and Darcy saddle-point operators
$M_h(k) = I_2$, $B_h = [1, 1]$, $f_h = (3, 1)^T$, all Galerkin, spectral, and saddle-point
hypotheses hold simultaneously with non-degenerate solution $p_h = (2)$ and $u_h = (1, -1)^T$. -/
theorem twoLevel_concrete_nonvacuity :
    let P : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let M_c : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let M_f : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    Pᵀ * M_f * P = M_c ∧
    galerkinRestriction P M_c M_f * P = 1 ∧
    darcyPressureSol M_f B ![3, 1] 0 = 2 ∧
    darcyVelocitySol M_f B ![3, 1] = ![1, -1] := by
  intro P M_c M_f B
  have hGal : Pᵀ * M_f * P = M_c := by
    ext i j
    fin_cases i
    fin_cases j
    simp [P, M_c, M_f, Matrix.mul_apply]
  have hMc_unit : IsUnit M_c := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : M_c.det = 2 := by simp [M_c]
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr two_ne_zero
  have hSchur : darcySchurComplement M_f B = M_c := by
    ext i j
    fin_cases i
    fin_cases j
    simp [darcySchurComplement, M_f, B, M_c, Matrix.mul_apply]
  have hMc_inv : M_c⁻¹ = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i
    fin_cases j
    simp [M_c, Matrix.mul_apply]
  have hp : darcyPressureSol M_f B ![3, 1] 0 = 2 := by
    simp only [darcyPressureSol, hSchur, hMc_inv, M_f, inv_one, Matrix.mulVec, dotProduct, B,
      Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_one]
    norm_num
  have hu : darcyVelocitySol M_f B ![3, 1] = ![1, -1] := by
    ext i
    fin_cases i <;>
    · simp [darcyVelocitySol, M_f, B, hp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
  exact ⟨hGal, galerkinRestriction_mul_prolongation hGal hMc_unit, hp, hu⟩

end NonVacuityWitness

end DarcySaddlePoint

section MLDAKernelWitness

open scoped ENNReal ProbabilityTheory

/-- Non-vacuity witness instantiating the measure-theoretic pCN, recursive MLDA, and coupled
product-space MLDA Markov kernels together with `multigridWhiteNoise` on
`EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)` using Gaussian priors and strictly positive
Gaussian observation likelihoods. -/
theorem mldaKernel_concrete_nonvacuity :
    let P : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let M_c : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let M_f : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ν_c : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 1
    let ν_f : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 1
    let Φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      multigridWhiteNoise P M_c M_f
    let L_c : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ :=
      fun x ↦ ENNReal.ofReal (gaussianLikelihood 1 x 0)
    let L_f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
      fun y ↦ ENNReal.ofReal (gaussianLikelihood 1 y 0)
    let K_c := acceptRejectKernel (pcnProposalKernelEuclidean 1 (1 / 2)) (targetRatioAcceptProb L_c)
    let q_f := pcnProposalKernelEuclidean (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 2)
    let K_mlda := mldaCoupledKernel K_c q_f L_c L_f Φ
    let K_rec := mldaRecursiveKernel q_f
      (fun ℓ y ↦ if ℓ = 0 then ENNReal.ofReal (gaussianLikelihood 2 y 0) else L_f y) 1
    IsMarkovKernel K_mlda ∧
    K_mlda.Invariant ((ν_c.prod ν_f).withDensity (fun p ↦ L_f (Φ p.1 p.2))) ∧
    (((ν_c.prod ν_f).withDensity (fun p ↦ L_f (Φ p.1 p.2))).bind K_mlda).map
        (Function.uncurry Φ) = ν_f.withDensity L_f ∧
    IsMarkovKernel K_rec ∧
    K_rec.Invariant (ν_f.withDensity L_f) := by
  intro P M_c M_f ν_c ν_f Φ L_c L_f K_c q_f K_mlda K_rec
  have hGal : Pᵀ * M_f * P = M_c := by
    ext i j
    fin_cases i
    fin_cases j
    simp [P, M_f, M_c, Matrix.mul_apply]
  have hMc : M_c.PosDef := by
    have hsymm : M_c.IsHermitian := by
      ext i j
      fin_cases i
      fin_cases j
      simp [M_c]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    have hquad : star x ⬝ᵥ M_c *ᵥ x = 2 * (x 0) ^ 2 := by
      simp [M_c, dotProduct, Matrix.mulVec]
      ring
    rw [hquad]
    exact mul_pos two_pos (sq_pos_of_ne_zero hx0)
  have hMf : M_f.PosDef := Matrix.PosDef.one
  have hΦ : Measurable (Function.uncurry Φ) :=
    (continuous_multigridWhiteNoise P M_c M_f).measurable
  have hLc : Measurable L_c := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold gaussianLikelihood
    fun_prop
  have hLf : Measurable L_f := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold gaussianLikelihood
    fun_prop
  have hLf_rec : ∀ k, k ≤ 1 →
      Measurable (fun y ↦ if k = 0 then ENNReal.ofReal (gaussianLikelihood 2 y 0) else L_f y) := by
    intro k _
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]
      refine ENNReal.measurable_ofReal.comp ?_
      unfold gaussianLikelihood
      fun_prop
    · simp only [hk, ↓reduceIte]
      exact hLf
  have hmap : (ν_c.prod ν_f).map (Function.uncurry Φ) = ν_f := by
    have hfst : HasLaw Prod.fst (multivariateGaussian 0 1) (ν_c.prod ν_f) :=
      { aemeasurable := measurable_fst.aemeasurable
        map_eq := by simp [ν_c, ν_f, Measure.map_fst_prod] }
    have hsnd : HasLaw Prod.snd (multivariateGaussian 0 1) (ν_c.prod ν_f) :=
      { aemeasurable := measurable_snd.aemeasurable
        map_eq := by simp [ν_c, ν_f, Measure.map_snd_prod] }
    have hindep : IndepFun Prod.fst Prod.snd (ν_c.prod ν_f) :=
      indepFun_prod measurable_id measurable_id
    have hlaw := hasLaw_multigridWhiteNoise hMc hMf hfst hsnd hindep hGal
    change (ν_c.prod ν_f).map (fun ω ↦ Φ ω.1 ω.2) = ν_f
    simpa [M_f, ν_f, Φ] using hlaw.map_eq
  have : IsMarkovKernel (pcnProposalKernelEuclidean (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2)) :=
    isMarkovKernel_pcnProposalKernelEuclidean 1 (1 / 2)
  have : IsMarkovKernel K_c := isMarkovKernel_acceptRejectKernel _
    (measurable_uncurry_targetRatioAcceptProb hLc) (targetRatioAcceptProb_le_one _)
  have : IsMarkovKernel q_f := isMarkovKernel_pcnProposalKernelEuclidean 1 (1 / 2)
  have hPc_rev : (pcnProposalKernelEuclidean (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2)).IsReversible
      ν_c := isReversible_pcnProposalKernelEuclidean 1 (by norm_num)
  have hqf_rev : q_f.IsReversible ν_f := isReversible_pcnProposalKernelEuclidean 1 (by norm_num)
  have hKc_rev : K_c.IsReversible (ν_c.withDensity L_c) :=
    isReversible_acceptRejectKernel_withDensity hPc_rev hLc (fun _ ↦ ENNReal.ofReal_ne_top)
  have hdom_c : ∀ᵐ p ∂(ν_c.prod ν_f), L_c p.1 = 0 → L_f (Φ p.1 p.2) = 0 := by
    refine ae_of_all _ fun p h0 ↦ False.elim ?_
    have hpos : 0 < gaussianLikelihood 1 p.1 0 := gaussianLikelihood_pos 1 p.1 0
    exact (ENNReal.ofReal_pos.mpr hpos).ne' h0
  have hdom_rec : ∀ k, k < 1 → ∀ᵐ y ∂ν_f,
      (if k = 0 then ENNReal.ofReal (gaussianLikelihood 2 y 0) else L_f y) = 0 →
        (if k + 1 = 0 then ENNReal.ofReal (gaussianLikelihood 2 y 0) else L_f y) = 0 := by
    intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    refine ae_of_all _ fun y h0 ↦ False.elim ?_
    have hpos : 0 < gaussianLikelihood 2 y 0 := gaussianLikelihood_pos 2 y 0
    exact (ENNReal.ofReal_pos.mpr hpos).ne' (by simpa using h0)
  have hinv_rec : K_rec.Invariant (ν_f.withDensity L_f) := by
    simpa [K_rec] using invariant_mldaRecursiveKernel q_f hqf_rev
      (fun ℓ y ↦ if ℓ = 0 then ENNReal.ofReal (gaussianLikelihood 2 y 0) else L_f y) 1
      hLf_rec (fun k _ y ↦ by split_ifs <;> exact ENNReal.ofReal_ne_top) hdom_rec
  exact ⟨isMarkovKernel_mldaCoupledKernel K_c q_f hLc (hLf.comp hΦ),
    invariant_mldaCoupledKernel K_c q_f hLc (hLf.comp hΦ)
      (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ ↦ ENNReal.ofReal_ne_top) hKc_rev hqf_rev hdom_c,
    map_invariant_mldaCoupledKernel K_c q_f hΦ hLc hLf
      (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ ↦ ENNReal.ofReal_ne_top)
      hKc_rev hqf_rev hdom_c hmap,
    isMarkovKernel_mldaRecursiveKernel q_f _ 1 hLf_rec,
    hinv_rec⟩

end MLDAKernelWitness

end Papers.arxiv_2503_13830
