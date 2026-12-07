module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Chen, Giacomo Dimarco, Lorenzo
   Pareschi, "Structure and asymptotic preserving deep neural surrogates for uncertainty
   quantification in multiscale kinetic equations", arXiv:2506.10636 (v2),
   https://arxiv.org/abs/2506.10636. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision
public import PaperLib.Probability.MonteCarlo.Multilevel.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.StrongLaw

/-!
# Kinetic Operators, Mixed Stochastic-Phase Norms, and Standard Monte Carlo

Formalizes the kinetic operators, weighted $L^p_s$ and mixed stochastic-phase norms, and standard
Monte Carlo estimator properties from Sections 1 and 2 of Wei Chen, Giacomo Dimarco, and Lorenzo
Pareschi, *Structure and asymptotic preserving deep neural surrogates for uncertainty quantification
in multiscale kinetic equations* (`arXiv:2506.10636v2`).

## Main declarations

* `Papers.arxiv_2506_10636.polynomialWeight`: polynomial velocity weight
  $(1 + \lVert v \rVert)^s$.
* `Papers.arxiv_2506_10636.bgkLocalMaxwellian`: local Maxwellian equilibrium
  $M[\rho, u, T](v)$ with gas constant $R > 0$, defined via `MeasureTheory.globalMaxwellian`.
* `Papers.arxiv_2506_10636.bgkCollisionOperator`: BGK relaxation operator
  $Q_{\mathrm{BGK}}(f) = \mu (M - f)$.
* `Papers.arxiv_2506_10636.boltzmannEntropyFunctional`: Boltzmann entropy functional
  $H(f) = \int f(v) \log f(v) \, dv$.
* `Papers.arxiv_2506_10636.detWeightedLpNorm`: deterministic weighted $L^p$ functional.
* `Papers.arxiv_2506_10636.mixedPhaseStochL2Norm`: mixed norm
  $\lVert Z \rVert_{L^p_s; L^2(\Omega)} = \lVert \mathbb{E}[Z^2]^{1/2} \rVert_{L^p_s}$.
* `Papers.arxiv_2506_10636.mixedStochL2PhaseLpNorm`: mixed norm
  $\lVert Z \rVert_{L^2(\Omega; L^p_s)} = \mathbb{E}[\lVert Z \rVert_{L^p_s}^2]^{1/2}$.
* `Papers.arxiv_2506_10636.mixedStochL2PhaseL1Norm_le_mixedPhaseStochL2Norm`: Minkowski integral
  inequality $\lVert Z \rVert_{L^2(\Omega; L^1_s)} \le \lVert Z \rVert_{L^1_s; L^2(\Omega)}$ for
  $p = 1$, together with `mixedNorm_paper_direction_counterexample_p1` showing the reversed
  direction fails for $p = 1$ and `mixedPhaseStochL2Norm_eq_mixedStochL2PhaseLpNorm_two` showing
  equality for $p = 2$.
* `Papers.arxiv_2506_10636.mcMeanEstimator`: standard Monte Carlo sample-mean estimator
  $E_L[f] = L^{-1} \sum_{k=0}^{L-1} f_k$, with unbiasedness, $O(L^{-1})$ variance decay,
  almost-sure strong-law convergence, and mixed-norm error bound `mcMeanEstimator_mixedNorm_error`.

## Source correspondence

* `ex_article.tex`, eq. `eq:BGK` (lines 91–103): `bgkLocalMaxwellian`, `bgkCollisionOperator`.
* `ex_article.tex`, eq. `eq:H` (lines 112–115): `boltzmannEntropyFunctional`.
* `ex_article.tex`, eqs. `eq1`, `eq2` (lines 184–200): `detWeightedLpNorm`,
  `mixedPhaseStochL2Norm`, `mixedStochL2PhaseLpNorm`,
  `mixedStochL2PhaseL1Norm_le_mixedPhaseStochL2Norm`,
  `mixedPhaseStochL2Norm_eq_mixedStochL2PhaseLpNorm_two`.
* `ex_article.tex`, eq. `MC` (lines 220–239): `mcMeanEstimator`, `mcMeanEstimator_unbiased`,
  `mcMeanEstimator_variance_rate`, `mcMeanEstimator_ae_tendsto`,
  `mcMeanEstimator_mixedNorm_error`.

## Formalization notes

* `ex_article.tex`, Section 2 (line 198): the source states
  $\lVert Z \rVert_{L^p_s; L^2(\Omega)} \le \lVert Z \rVert_{L^2(\Omega; L^p_s)}$ for general $p$
  and applies it at $p = 1$. By Minkowski's integral inequality for $L^{2/p}(\Omega)$ ($2/p = 2 \ge
  1$ at $p = 1$), the true inequality at $p = 1$ is
  $\lVert Z \rVert_{L^2(\Omega; L^1_s)} \le \lVert Z \rVert_{L^1_s; L^2(\Omega)}$
  (`mixedStochL2PhaseL1Norm_le_mixedPhaseStochL2Norm`), while equality holds at $p = 2$
  (`mixedPhaseStochL2Norm_eq_mixedStochL2PhaseLpNorm_two`). See
  `mixedNorm_paper_direction_counterexample_p1` and `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Papers.arxiv_2506_10636

section KineticOperators

/-- Polynomial velocity weight $w_s(v) = (1 + \lVert v \rVert)^s$ on $\mathbb{R}^{d_v}$. -/
@[expose] noncomputable def polynomialWeight {d : ℕ} (s : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ‖v‖) ^ s

lemma polynomialWeight_def {d : ℕ} (s : ℝ) :
    polynomialWeight (d := d) s = fun v ↦ (1 + ‖v‖) ^ s := rfl

@[simp]
lemma polynomialWeight_apply {d : ℕ} (s : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    polynomialWeight s v = (1 + ‖v‖) ^ s := rfl

/-- Positivity of `polynomialWeight` for every exponent $s \in \mathbb{R}$. -/
lemma polynomialWeight_pos {d : ℕ} (s : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    0 < polynomialWeight s v := by
  rw [polynomialWeight_apply]
  exact Real.rpow_pos_of_pos (by linarith [norm_nonneg v]) s

/-- Local Maxwellian distribution
$M[f](v) = \rho (2 \pi R T)^{-d_v / 2} \exp(-\lVert v - u \rVert^2 / (2 R T))$ with gas
constant $R$, density $\rho$, bulk velocity $u$, and temperature $T$. -/
@[expose] noncomputable def bgkLocalMaxwellian {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MeasureTheory.globalMaxwellian ρ u (R * T) v

lemma bgkLocalMaxwellian_def {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    bgkLocalMaxwellian R ρ u T = MeasureTheory.globalMaxwellian ρ u (R * T) := rfl

@[simp]
lemma bgkLocalMaxwellian_apply {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    bgkLocalMaxwellian R ρ u T v =
      ρ * (2 * Real.pi * (R * T)) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖v - u‖ ^ 2 / (2 * (R * T))) := rfl

/-- Strict positivity of `bgkLocalMaxwellian` when $R > 0$, $\rho > 0$, and $T > 0$. -/
lemma bgkLocalMaxwellian_pos {d : ℕ} {R ρ T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (u v : EuclideanSpace ℝ (Fin d)) :
    0 < bgkLocalMaxwellian R ρ u T v :=
  MeasureTheory.globalMaxwellian_pos hρ (mul_pos hR hT) u v

/-- BGK relaxation collision operator $Q_{\mathrm{BGK}}(f)(v) = \mu (M(v) - f(v))$ with
collision frequency $\mu$. -/
@[expose] def bgkCollisionOperator {V : Type*} (μ : ℝ) (M f : V → ℝ) (v : V) : ℝ :=
  μ * (M v - f v)

lemma bgkCollisionOperator_def {V : Type*} (μ : ℝ) (M f : V → ℝ) :
    bgkCollisionOperator μ M f = fun v ↦ μ * (M v - f v) := rfl

@[simp]
lemma bgkCollisionOperator_apply {V : Type*} (μ : ℝ) (M f : V → ℝ) (v : V) :
    bgkCollisionOperator μ M f v = μ * (M v - f v) := rfl

/-- Boltzmann entropy functional $H(f) = \int_{\mathbb{R}^{d_v}} f(v) \log f(v) \, dv$. -/
@[expose] noncomputable def boltzmannEntropyFunctional {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ v, f v * Real.log (f v)

lemma boltzmannEntropyFunctional_def {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    boltzmannEntropyFunctional f = ∫ v, f v * Real.log (f v) := rfl

@[simp]
lemma boltzmannEntropyFunctional_apply {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    boltzmannEntropyFunctional f = ∫ v, f v * Real.log (f v) := rfl

end KineticOperators

section MixedNorms

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- Weighted $L^p$ norm $\left(\int_Y \lvert g(y) \rvert^p w(y) \, d\nu(y)\right)^{1/p}$ on a
measure space $(Y, \nu)$ with nonnegative weight $w$. -/
@[expose] noncomputable def detWeightedLpNorm (ν : Measure Y) (w : Y → ℝ)
    (p : ℝ) (g : Y → ℝ) : ℝ :=
  (∫ y, |g y| ^ p * w y ∂ν) ^ (1 / p)

lemma detWeightedLpNorm_def (ν : Measure Y) (w : Y → ℝ) (p : ℝ) :
    detWeightedLpNorm ν w p = fun g ↦ (∫ y, |g y| ^ p * w y ∂ν) ^ (1 / p) := rfl

@[simp]
lemma detWeightedLpNorm_apply (ν : Measure Y) (w : Y → ℝ) (p : ℝ) (g : Y → ℝ) :
    detWeightedLpNorm ν w p g = (∫ y, |g y| ^ p * w y ∂ν) ^ (1 / p) := rfl

/-- Mixed stochastic-phase norm
$\lVert Z \rVert_{L^p_s(Y; L^2(\Omega))} = \lVert \mathbb{E}[Z^2]^{1/2} \rVert_{L^p_s(Y)}$. -/
@[expose] noncomputable def mixedPhaseStochL2Norm (μ : Measure Ω) (ν : Measure Y)
    (w : Y → ℝ) (p : ℝ) (Z : Ω → Y → ℝ) : ℝ :=
  detWeightedLpNorm ν w p (fun y ↦ Real.sqrt (∫ ω, Z ω y ^ 2 ∂μ))

lemma mixedPhaseStochL2Norm_def (μ : Measure Ω) (ν : Measure Y)
    (w : Y → ℝ) (p : ℝ) :
    mixedPhaseStochL2Norm μ ν w p =
      fun Z ↦ detWeightedLpNorm ν w p (fun y ↦ Real.sqrt (∫ ω, Z ω y ^ 2 ∂μ)) := rfl

@[simp]
lemma mixedPhaseStochL2Norm_apply (μ : Measure Ω) (ν : Measure Y)
    (w : Y → ℝ) (p : ℝ) (Z : Ω → Y → ℝ) :
    mixedPhaseStochL2Norm μ ν w p Z =
      (∫ y, |Real.sqrt (∫ ω, Z ω y ^ 2 ∂μ)| ^ p * w y ∂ν) ^ (1 / p) := rfl

/-- Bochner-type mixed stochastic-phase norm
$\lVert Z \rVert_{L^2(\Omega; L^p_s(Y))} = \mathbb{E}[\lVert Z \rVert_{L^p_s(Y)}^2]^{1/2}$. -/
@[expose] noncomputable def mixedStochL2PhaseLpNorm (μ : Measure Ω) (ν : Measure Y)
    (w : Y → ℝ) (p : ℝ) (Z : Ω → Y → ℝ) : ℝ :=
  Real.sqrt (∫ ω, (detWeightedLpNorm ν w p (Z ω)) ^ 2 ∂μ)

lemma mixedStochL2PhaseLpNorm_def (μ : Measure Ω) (ν : Measure Y)
    (w : Y → ℝ) (p : ℝ) :
    mixedStochL2PhaseLpNorm μ ν w p =
      fun Z ↦ Real.sqrt (∫ ω, (detWeightedLpNorm ν w p (Z ω)) ^ 2 ∂μ) := rfl

@[simp]
lemma mixedStochL2PhaseLpNorm_apply (μ : Measure Ω) (ν : Measure Y)
    (w : Y → ℝ) (p : ℝ) (Z : Ω → Y → ℝ) :
    mixedStochL2PhaseLpNorm μ ν w p Z =
      Real.sqrt (∫ ω, ((∫ y, |Z ω y| ^ p * w y ∂ν) ^ (1 / p)) ^ 2 ∂μ) := rfl

/-- At $p = 2$, the two mixed stochastic-phase norms `mixedPhaseStochL2Norm` and
`mixedStochL2PhaseLpNorm` coincide by Fubini's theorem. -/
theorem mixedPhaseStochL2Norm_eq_mixedStochL2PhaseLpNorm_two
    {μ : Measure Ω} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) {Z : Ω → Y → ℝ}
    (hZ_int : Integrable (fun p : Ω × Y ↦ Z p.1 p.2 ^ 2 * w p.2) (μ.prod ν)) :
    mixedPhaseStochL2Norm μ ν w 2 Z = mixedStochL2PhaseLpNorm μ ν w 2 Z := by
  simp only [mixedPhaseStochL2Norm_apply, mixedStochL2PhaseLpNorm_apply]
  have h_lhs :
      ∫ y, |Real.sqrt (∫ ω, Z ω y ^ 2 ∂μ)| ^ (2 : ℝ) * w y ∂ν =
        ∫ y, (∫ ω, Z ω y ^ 2 * w y ∂μ) ∂ν := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have h_nn : 0 ≤ ∫ ω, Z ω y ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg (Z ω y)
    dsimp only
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt h_nn, integral_mul_const]
  have h_rhs :
      ∫ ω, ((∫ y, |Z ω y| ^ (2 : ℝ) * w y ∂ν) ^ ((1 : ℝ) / 2)) ^ 2 ∂μ =
        ∫ ω, (∫ y, Z ω y ^ 2 * w y ∂ν) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h_nn : 0 ≤ ∫ y, |Z ω y| ^ (2 : ℝ) * w y ∂ν :=
      integral_nonneg fun y ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw y)
    dsimp only
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt h_nn]
    congr 1 with y
    rw [Real.rpow_two, sq_abs]
  rw [h_lhs, h_rhs, ← Real.sqrt_eq_rpow]
  congr 1
  exact (integral_integral_swap (f := fun ω y ↦ Z ω y ^ 2 * w y) hZ_int).symm

/-- Cauchy-Schwarz inequality in $L^2(\mu)$ for nonnegative products
$\lvert f \rvert \lvert g \rvert$:
$\int \lvert f \rvert \lvert g \rvert \, d\mu \le
\sqrt{\int f^2 \, d\mu} \sqrt{\int g^2 \, d\mu}$. -/
private lemma integral_abs_mul_le_sqrt_mul_sqrt {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, |f ω| * |g ω| ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  have hint12 : Integrable (fun ω ↦ |f ω| * |g ω|) μ := hf.norm.integrable_mul hg.norm
  have hint11 : Integrable (fun ω ↦ f ω ^ 2) μ := hf.integrable_sq
  have hint22 : Integrable (fun ω ↦ g ω ^ 2) μ := hg.integrable_sq
  set A := ∫ ω, f ω ^ 2 ∂μ
  set B := ∫ ω, |f ω| * |g ω| ∂μ
  set C := ∫ ω, g ω ^ 2 ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun ω ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun ω ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hC_nn : 0 ≤ C := integral_nonneg fun ω ↦ sq_nonneg _
  have h_expand : ∀ t : ℝ,
      0 ≤ A + 2 * t * B + t ^ 2 * C := by
    intro t
    have h_int :
        ∫ ω, (|f ω| + t * |g ω|) ^ 2 ∂μ = A + 2 * t * B + t ^ 2 * C := by
      have h_eq1 :
          ∫ ω, (|f ω| + t * |g ω|) ^ 2 ∂μ =
            ∫ ω, ((f ω ^ 2 + (2 * t) * (|f ω| * |g ω|)) + t ^ 2 * g ω ^ 2) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only
        rw [add_sq, sq_abs, mul_pow, sq_abs]
        ring
      have h12 : Integrable (fun ω ↦ (2 * t) * (|f ω| * |g ω|)) μ := hint12.const_mul (2 * t)
      have h_left :
          ∫ ω, (f ω ^ 2 + (2 * t) * (|f ω| * |g ω|)) ∂μ = A + 2 * t * B := by
        rw [integral_add hint11 h12, integral_const_mul]
      have h_all :
          ∫ ω, ((f ω ^ 2 + (2 * t) * (|f ω| * |g ω|)) + t ^ 2 * g ω ^ 2) ∂μ =
            (∫ ω, (f ω ^ 2 + (2 * t) * (|f ω| * |g ω|)) ∂μ) + ∫ ω, t ^ 2 * g ω ^ 2 ∂μ :=
        integral_add (hint11.add h12) (hint22.const_mul (t ^ 2))
      rw [h_eq1, h_all, h_left, integral_const_mul]
    rw [← h_int]
    exact integral_nonneg fun ω ↦ sq_nonneg _
  have h_sq_cs : B ^ 2 ≤ A * C := by
    by_cases hC0 : C = 0
    · rw [hC0, mul_zero]
      by_contra hB0
      have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (fun h0 ↦ hB0 (by simp [← h0]))
      have h_neg := h_expand (-(A + 1) / (2 * B))
      rw [hC0] at h_neg
      have hB_ne : B ≠ 0 := ne_of_gt hB_pos
      have h_alg : A + 2 * (-(A + 1) / (2 * B)) * B + (-(A + 1) / (2 * B)) ^ 2 * 0 = -1 := by
        field_simp [hB_ne]; ring
      linarith
    · have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
      have h_min := h_expand (-B / C)
      have h_alg : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = (A * C - B ^ 2) / C := by
        field_simp [hC0]; ring
      rw [h_alg, div_nonneg_iff] at h_min
      rcases h_min with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
  have h_rhs_nn : 0 ≤ Real.sqrt A * Real.sqrt C :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [Real.sq_sqrt hA_nn, Real.sq_sqrt hC_nn]

/-- Minkowski's integral inequality for $p = 1$: on a $\sigma$-finite measure space $(\Omega, \mu)$
and $\sigma$-finite phase space $(Y, \nu)$ with weight $w \ge 0$,
$\lVert Z \rVert_{L^2(\Omega; L^1_s(Y))} \le \lVert Z \rVert_{L^1_s(Y; L^2(\Omega))}$. -/
theorem mixedStochL2PhaseL1Norm_le_mixedPhaseStochL2Norm
    {μ : Measure Ω} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) {Z : Ω → Y → ℝ}
    (hZ_L2_y : ∀ y, MemLp (fun ω ↦ Z ω y) 2 μ)
    (h_rhs_int : Integrable (fun y ↦ Real.sqrt (∫ ω, Z ω y ^ 2 ∂μ) * w y) ν)
    (h_prod_int : Integrable (fun q : (Ω × Y) × Y ↦
      (|Z q.1.1 q.1.2| * w q.1.2) * (|Z q.1.1 q.2| * w q.2)) ((μ.prod ν).prod ν)) :
    mixedStochL2PhaseLpNorm μ ν w 1 Z ≤ mixedPhaseStochL2Norm μ ν w 1 Z := by
  simp only [mixedStochL2PhaseLpNorm_apply, mixedPhaseStochL2Norm_apply, one_div, inv_one,
    Real.rpow_one]
  have h_rhs_nonneg : 0 ≤ ∫ y, |Real.sqrt (∫ ω, Z ω y ^ 2 ∂μ)| * w y ∂ν :=
    integral_nonneg fun y ↦ mul_nonneg (abs_nonneg _) (hw y)
  rw [Real.sqrt_le_iff]
  refine ⟨h_rhs_nonneg, ?_⟩
  let σ : Y → ℝ := fun y ↦ Real.sqrt (∫ ω, Z ω y ^ 2 ∂μ)
  have habs_all : ∀ y, |σ y| = σ y := fun y ↦ abs_of_nonneg (Real.sqrt_nonneg _)
  have h_rhs_eq :
      (∫ y, |σ y| * w y ∂ν) ^ 2 =
        ∫ y₁, ∫ y₂, (σ y₁ * w y₁) * (σ y₂ * w y₂) ∂ν ∂ν := by
    simp_rw [habs_all]
    rw [sq, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y₁ ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
  have h_lhs_eq :
      ∫ ω, (∫ y, |Z ω y| * w y ∂ν) ^ 2 ∂μ =
        ∫ ω, ∫ y₁, ∫ y₂, (|Z ω y₁| * w y₁) * (|Z ω y₂| * w y₂) ∂ν ∂ν ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [sq, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y₁ ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
  have h_cs : ∀ y₁ y₂,
      ∫ ω, (|Z ω y₁| * w y₁) * (|Z ω y₂| * w y₂) ∂μ ≤ (σ y₁ * w y₁) * (σ y₂ * w y₂) := by
    intro y₁ y₂
    have h_eq :
        (fun ω ↦ (|Z ω y₁| * w y₁) * (|Z ω y₂| * w y₂)) =
          fun ω ↦ (w y₁ * w y₂) * (|Z ω y₁| * |Z ω y₂|) := by
      ext ω; ring
    rw [h_eq, integral_const_mul]
    calc (w y₁ * w y₂) * ∫ ω, |Z ω y₁| * |Z ω y₂| ∂μ
        ≤ (w y₁ * w y₂) * (σ y₁ * σ y₂) :=
          mul_le_mul_of_nonneg_left
            (integral_abs_mul_le_sqrt_mul_sqrt (hZ_L2_y y₁) (hZ_L2_y y₂))
            (mul_nonneg (hw y₁) (hw y₂))
      _ = (σ y₁ * w y₁) * (σ y₂ * w y₂) := by ring
  have h_prod_rhs :
      Integrable (fun p : Y × Y ↦ (σ p.1 * w p.1) * (σ p.2 * w p.2)) (ν.prod ν) :=
    h_rhs_int.mul_prod h_rhs_int
  let e_mp : (Y × Y) × Ω ≃ᵐ (Ω × Y) × Y :=
    MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc.symm
  have h_mp : MeasurePreserving e_mp ((ν.prod ν).prod μ) ((μ.prod ν).prod ν) := by
    have h1 :
        MeasurePreserving (MeasurableEquiv.prodComm : (Y × Y) × Ω ≃ᵐ Ω × (Y × Y))
          ((ν.prod ν).prod μ) (μ.prod (ν.prod ν)) :=
      Measure.measurePreserving_swap
    have h2 :
        MeasurePreserving (MeasurableEquiv.prodAssoc : (Ω × Y) × Y ≃ᵐ Ω × (Y × Y)).symm
          (μ.prod (ν.prod ν)) ((μ.prod ν).prod ν) :=
      (MeasureTheory.measurePreserving_prodAssoc μ ν ν).symm
    exact h2.comp h1
  have h_reassoc :
      Integrable (fun r : (Y × Y) × Ω ↦
        (|Z r.2 r.1.1| * w r.1.1) * (|Z r.2 r.1.2| * w r.1.2)) ((ν.prod ν).prod μ) := by
    have h_comp := (h_mp.integrable_comp_emb e_mp.measurableEmbedding).mpr h_prod_int
    exact h_comp
  have h_prod_lhs :
      Integrable (fun p : Y × Y ↦
        ∫ ω, (|Z ω p.1| * w p.1) * (|Z ω p.2| * w p.2) ∂μ) (ν.prod ν) := by
    refine h_prod_rhs.mono' h_reassoc.aestronglyMeasurable.integral_prod_right'
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun ω ↦
      mul_nonneg (mul_nonneg (abs_nonneg _) (hw p.1)) (mul_nonneg (abs_nonneg _) (hw p.2)))]
    exact h_cs p.1 p.2
  have h_swap :
      ∫ ω, ∫ y₁, ∫ y₂, (|Z ω y₁| * w y₁) * (|Z ω y₂| * w y₂) ∂ν ∂ν ∂μ =
        ∫ y₁, ∫ y₂, ∫ ω, (|Z ω y₁| * w y₁) * (|Z ω y₂| * w y₂) ∂μ ∂ν ∂ν := by
    have h_step1 :
        ∫ ω, ∫ y₁, ∫ y₂, (|Z ω y₁| * w y₁) * (|Z ω y₂| * w y₂) ∂ν ∂ν ∂μ =
          ∫ p : Ω × Y, ∫ y₂, (|Z p.1 p.2| * w p.2) * (|Z p.1 y₂| * w y₂) ∂ν ∂(μ.prod ν) :=
      (integral_prod _ h_prod_int.integral_prod_left).symm
    have h_step2 :
        ∫ p : Ω × Y, ∫ y₂, (|Z p.1 p.2| * w p.2) * (|Z p.1 y₂| * w y₂) ∂ν ∂(μ.prod ν) =
          ∫ r : (Y × Y) × Ω, (|Z r.2 r.1.1| * w r.1.1) * (|Z r.2 r.1.2| * w r.1.2)
            ∂((ν.prod ν).prod μ) := by
      rw [← integral_prod _ h_prod_int]
      exact (h_mp.integral_comp' _).symm
    have h_step3 :
        ∫ r : (Y × Y) × Ω, (|Z r.2 r.1.1| * w r.1.1) * (|Z r.2 r.1.2| * w r.1.2)
          ∂((ν.prod ν).prod μ) =
            ∫ p : Y × Y, ∫ ω, (|Z ω p.1| * w p.1) * (|Z ω p.2| * w p.2) ∂μ ∂(ν.prod ν) :=
      integral_prod _ h_reassoc
    rw [h_step1, h_step2, h_step3, integral_prod _ h_prod_lhs]
  rw [h_lhs_eq, h_rhs_eq, h_swap, ← integral_prod _ h_prod_lhs, ← integral_prod _ h_prod_rhs]
  exact integral_mono h_prod_lhs h_prod_rhs fun p ↦ h_cs p.1 p.2

/-- Counterexample to the reversed $p = 1$ mixed-norm inequality
$\lVert Z \rVert_{L^1_s; L^2(\Omega)} \le \lVert Z \rVert_{L^2(\Omega; L^1_s)}$ stated in
Section 2 (`ex_article.tex`, line 198): on the two-point uniform probability space
$\Omega = \{\mathrm{true}, \mathrm{false}\}$ and two-point counting space
$Y = \{\mathrm{true}, \mathrm{false}\}$ with weight $w \equiv 1$ and indicator
$Z(\omega, y) = \mathbf{1}_{\omega = y}$, we have
$\lVert Z \rVert_{L^2(\Omega; L^1)} = 1 < \sqrt{2} = \lVert Z \rVert_{L^1; L^2(\Omega)}$. -/
theorem mixedNorm_paper_direction_counterexample_p1 :
    let μ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let ν : Measure Bool := Measure.dirac true + Measure.dirac false
    let w : Bool → ℝ := fun _ ↦ 1
    let Z : Bool → Bool → ℝ := fun ω y ↦ if ω = y then 1 else 0
    mixedStochL2PhaseLpNorm μ ν w 1 Z < mixedPhaseStochL2Norm μ ν w 1 Z := by
  intro μ ν w Z
  have hfin : ∀ b : Bool, IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
    fun b ↦ ⟨by simp⟩
  have h_inner_y : ∀ y : Bool, ∫ ω : Bool, Z ω y ^ 2 ∂μ = (1 / 2 : ℝ) := by
    intro y
    have := hfin true
    have := hfin false
    cases y <;>
    · rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
        integral_smul_measure, integral_smul_measure]
      simp [Z]
  have h_inner_ω : ∀ ω : Bool, ∫ y : Bool, |Z ω y| * w y ∂ν = 1 := by
    intro ω
    cases ω <;>
    · rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite)]
      simp [w, Z]
  have h_lhs : mixedStochL2PhaseLpNorm μ ν w 1 Z = 1 := by
    have := hfin true
    have := hfin false
    simp only [mixedStochL2PhaseLpNorm_apply, one_div, inv_one, Real.rpow_one, h_inner_ω]
    rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
      integral_smul_measure, integral_smul_measure]
    simp
    norm_num
  have h_rhs : mixedPhaseStochL2Norm μ ν w 1 Z = Real.sqrt 2 := by
    simp only [mixedPhaseStochL2Norm_apply, one_div, inv_one, Real.rpow_one, h_inner_y, w, mul_one]
    rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite)]
    simp only [integral_dirac, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h2 : (Real.sqrt (2⁻¹ : ℝ) + Real.sqrt (2⁻¹ : ℝ)) ^ 2 = 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2⁻¹ by norm_num)]
    have hpos : 0 ≤ Real.sqrt (2⁻¹ : ℝ) + Real.sqrt (2⁻¹ : ℝ) := by positivity
    rw [← Real.sqrt_sq hpos, h2]
  rw [h_lhs, h_rhs]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

end MixedNorms

section StandardMonteCarlo

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Standard Monte Carlo sample-mean estimator
$E_L[f] = \frac{1}{L} \sum_{k=0}^{L-1} f_k$, defined via `ProbabilityTheory.mcSampleMean`. -/
@[expose] noncomputable def mcMeanEstimator (L : ℕ) (samples : ℕ → ℝ) : ℝ :=
  ProbabilityTheory.mcSampleMean L samples

lemma mcMeanEstimator_def (L : ℕ) (samples : ℕ → ℝ) :
    mcMeanEstimator L samples = ProbabilityTheory.mcSampleMean L samples := rfl

@[simp]
lemma mcMeanEstimator_apply (L : ℕ) (samples : ℕ → ℝ) :
    mcMeanEstimator L samples = (L : ℝ)⁻¹ * ∑ k ∈ range L, samples k :=
  ProbabilityTheory.mcSampleMean_apply L samples

/-- Unbiasedness of the standard Monte Carlo estimator $E_L[f]$ for $L \ge 1$ when all samples
have common mean $\mathbb{E}[f]$. -/
theorem mcMeanEstimator_unbiased {μ : Measure Ω} {L : ℕ} (hL : 1 ≤ L)
    {f : ℕ → Ω → ℝ} {m : ℝ}
    (hint : ∀ k < L, Integrable (f k) μ)
    (hmean : ∀ k < L, ∫ ω, f k ω ∂μ = m) :
    ∫ ω, mcMeanEstimator L (fun k ↦ f k ω) ∂μ = m :=
  ProbabilityTheory.integral_mcSampleMean_eq hL hint hmean

/-- Variance decay rate $\mathrm{Var}(E_L[f]) = \sigma_f^2 / L$ (and mean squared error
$\mathbb{E}[(E_L[f] - \mathbb{E}[f])^2] = \sigma_f^2 / L$) for pairwise uncorrelated
homoscedastic $L^2(\mu)$ samples. -/
theorem mcMeanEstimator_variance_rate {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ} (hL : 1 ≤ L) {f : ℕ → Ω → ℝ} {m V : ℝ}
    (hL2 : ∀ k < L, MemLp (f k) 2 μ)
    (hmean : ∀ k < L, ∫ ω, f k ω ∂μ = m)
    (hvar : ∀ k < L, variance (f k) μ = V)
    (hcov : ∀ i < L, ∀ j < L, i ≠ j → cov[f i, f j; μ] = 0) :
    variance (fun ω ↦ mcMeanEstimator L (fun k ↦ f k ω)) μ = V / (L : ℝ) ∧
      meanSquaredError (fun ω ↦ mcMeanEstimator L (fun k ↦ f k ω)) m μ = V / (L : ℝ) := by
  have h_var : variance (fun ω ↦ mcMeanEstimator L (fun k ↦ f k ω)) μ = V / (L : ℝ) :=
    ProbabilityTheory.variance_mcSampleMean_of_cov_eq_zero hL hL2 hvar hcov
  refine ⟨h_var, ?_⟩
  have h_mem : MemLp (fun ω ↦ mcMeanEstimator L (fun k ↦ f k ω)) 2 μ :=
    ProbabilityTheory.memLp_mcSampleMean hL2
  have h_unbiased : ∫ ω, mcMeanEstimator L (fun k ↦ f k ω) ∂μ = m :=
    mcMeanEstimator_unbiased hL (fun k hk ↦ (hL2 k hk).integrable one_le_two) hmean
  rw [ProbabilityTheory.meanSquaredError_eq_variance_add_estimatorBias_sq h_mem m,
    ProbabilityTheory.estimatorBias_apply, h_unbiased, sub_self, sq, zero_mul, add_zero, h_var]

/-- Strong Law of Large Numbers consistency of the standard Monte Carlo estimator: for pairwise
independent identically distributed integrable samples $(f_k)_{k \in \mathbb{N}}$,
$E_L[f](\omega) \to \mathbb{E}[f_0]$ as $L \to \infty$ for $\mu$-almost every $\omega$. -/
theorem mcMeanEstimator_ae_tendsto {μ : Measure Ω}
    {f : ℕ → Ω → ℝ}
    (hint : Integrable (f 0) μ)
    (hindep : Pairwise (Function.onFun (fun x1 x2 ↦ x1 ⟂ᵢ[μ] x2) f))
    (hident : ∀ k, IdentDistrib (f k) (f 0) μ μ) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun L ↦ mcMeanEstimator L (fun k ↦ f k ω))
      Filter.atTop (nhds (∫ ω', f 0 ω' ∂μ)) := by
  have h_slln := ProbabilityTheory.strong_law_ae_real f hint hindep hident
  refine h_slln.mono fun ω hω ↦ ?_
  convert hω using 2 with L
  simp [mcMeanEstimator_apply, div_eq_inv_mul]

/-- Mixed-norm error estimate for the standard Monte Carlo estimator
(Section 2, `ex_article.tex`, lines 235–239): if at each phase point $y \in Y$ the samples
$f_k(\cdot, y)$ ($k < L$) are $L^2(\mu)$-integrable, pairwise uncorrelated, homoscedastic with
variance $V(y)$, and unbiased around the deterministic scheme mean $m_{\mathrm{num}}(y)$, then
$\lVert m_{\mathrm{exact}} - E_L[f] \rVert_{L^1_w(Y; L^2(\Omega))} \le
\lVert m_{\mathrm{exact}} - m_{\mathrm{num}} \rVert_{L^1_w(Y)} +
\lVert V^{1/2} \rVert_{L^1_w(Y)} L^{-1/2}$. -/
theorem mcMeanEstimator_mixedNorm_error {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Y}
    {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) {L : ℕ} (hL : 1 ≤ L)
    {f : ℕ → Ω → Y → ℝ} {mExact mNum V : Y → ℝ}
    (hL2 : ∀ y, ∀ k < L, MemLp (fun ω ↦ f k ω y) 2 μ)
    (hmean : ∀ y, ∀ k < L, ∫ ω, f k ω y ∂μ = mNum y)
    (hvar : ∀ y, ∀ k < L, variance (fun ω ↦ f k ω y) μ = V y)
    (hcov : ∀ y, ∀ i < L, ∀ j < L, i ≠ j →
      cov[fun ω ↦ f i ω y, fun ω ↦ f j ω y; μ] = 0)
    (h_det_int : Integrable (fun y ↦ |mExact y - mNum y| * w y) ν)
    (h_var_int : Integrable (fun y ↦ Real.sqrt (V y) * w y) ν) :
    mixedPhaseStochL2Norm μ ν w 1 (fun ω y ↦ mExact y - mcMeanEstimator L (fun k ↦ f k ω y)) ≤
      detWeightedLpNorm ν w 1 (fun y ↦ mExact y - mNum y) +
        detWeightedLpNorm ν w 1 (fun y ↦ Real.sqrt (V y)) * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hV_nn : ∀ y, 0 ≤ V y := fun y ↦ by
    rw [← hvar y 0 (by omega)]
    exact variance_nonneg _ _
  have hrpow_L : (L : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (L : ℝ))⁻¹ := by
    rw [Real.rpow_neg hL_pos.le, ← Real.sqrt_eq_rpow]
  have h_pt_eq : ∀ y,
      Real.sqrt (∫ ω, (mExact y - mcMeanEstimator L (fun k ↦ f k ω y)) ^ 2 ∂μ) =
        Real.sqrt (V y / (L : ℝ) + (mNum y - mExact y) ^ 2) := by
    intro y
    congr 1
    have h_flip :
        (fun ω ↦ (mExact y - mcMeanEstimator L (fun k ↦ f k ω y)) ^ 2) =
          fun ω ↦ (mcMeanEstimator L (fun k ↦ f k ω y) - mExact y) ^ 2 := by
      ext ω; ring
    rw [h_flip]
    have h_mem : MemLp (fun ω ↦ mcMeanEstimator L (fun k ↦ f k ω y)) 2 μ :=
      ProbabilityTheory.memLp_mcSampleMean (hL2 y)
    have h_var_rate :=
      (mcMeanEstimator_variance_rate hL (hL2 y) (hmean y) (hvar y) (hcov y)).1
    have h_unb : ∫ ω, mcMeanEstimator L (fun k ↦ f k ω y) ∂μ = mNum y :=
      mcMeanEstimator_unbiased hL (fun k hk ↦ (hL2 y k hk).integrable one_le_two) (hmean y)
    have h_mse :=
      ProbabilityTheory.meanSquaredError_eq_variance_add_estimatorBias_sq h_mem (mExact y)
    rw [ProbabilityTheory.meanSquaredError_apply, ProbabilityTheory.estimatorBias_apply,
      h_unb, h_var_rate] at h_mse
    exact h_mse
  have h_pt_bound : ∀ y,
      Real.sqrt (∫ ω, (mExact y - mcMeanEstimator L (fun k ↦ f k ω y)) ^ 2 ∂μ) ≤
        |mExact y - mNum y| + Real.sqrt (V y) * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro y
    rw [h_pt_eq y, hrpow_L]
    have h1 : 0 ≤ V y / (L : ℝ) := div_nonneg (hV_nn y) hL_pos.le
    have h2 : 0 ≤ (mNum y - mExact y) ^ 2 := sq_nonneg _
    have h_sqrt_add :
        Real.sqrt (V y / (L : ℝ) + (mNum y - mExact y) ^ 2) ≤
          Real.sqrt (V y / (L : ℝ)) + Real.sqrt ((mNum y - mExact y) ^ 2) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2,
        Real.sqrt_nonneg (V y / (L : ℝ)), Real.sqrt_nonneg ((mNum y - mExact y) ^ 2)]
    rw [Real.sqrt_div (hV_nn y), div_eq_mul_inv (Real.sqrt (V y)),
      Real.sqrt_sq_eq_abs, abs_sub_comm] at h_sqrt_add
    linarith
  have h_int_left :
      Integrable (fun y ↦
        |Real.sqrt (∫ ω, (mExact y - mcMeanEstimator L (fun k ↦ f k ω y)) ^ 2 ∂μ)| * w y) ν := by
    have h_meas :
        AEStronglyMeasurable (fun y ↦
          Real.sqrt (((Real.sqrt (V y) * w y) * (L : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 +
            (|mExact y - mNum y| * w y) ^ 2)) ν :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        ((h_var_int.aestronglyMeasurable.mul_const _).pow 2 |>.add
          (h_det_int.aestronglyMeasurable.pow 2))
    have h_eq_fn :
        (fun y ↦ |Real.sqrt (∫ ω, (mExact y - mcMeanEstimator L (fun k ↦ f k ω y)) ^ 2 ∂μ)| *
            w y) =
          fun y ↦ Real.sqrt (((Real.sqrt (V y) * w y) * (L : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 +
            (|mExact y - mNum y| * w y) ^ 2) := by
      ext y
      rw [abs_of_nonneg (Real.sqrt_nonneg _), h_pt_eq y, hrpow_L]
      have h_eq_in :
          ((Real.sqrt (V y) * w y) * (Real.sqrt (L : ℝ))⁻¹) ^ 2 + (|mExact y - mNum y| * w y) ^ 2 =
            (V y / (L : ℝ) + (mNum y - mExact y) ^ 2) * w y ^ 2 := by
        simp only [mul_pow, inv_pow, Real.sq_sqrt (hV_nn y), Real.sq_sqrt hL_pos.le, sq_abs]
        ring
      rw [h_eq_in, Real.sqrt_mul (add_nonneg (div_nonneg (hV_nn y) hL_pos.le) (sq_nonneg _)),
        Real.sqrt_sq (hw y)]
    rw [h_eq_fn]
    refine (h_det_int.add (h_var_int.mul_const ((L : ℝ) ^ (-(1 / 2 : ℝ))))).mono' h_meas
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have ha : 0 ≤ Real.sqrt (V y) * w y * (L : ℝ) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hw y)) (by positivity)
    have hb : 0 ≤ |mExact y - mNum y| * w y := mul_nonneg (abs_nonneg _) (hw y)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
    refine ⟨add_nonneg hb ha, ?_⟩
    dsimp only [Pi.add_apply]
    nlinarith [ha, hb]
  have h_int_right :
      Integrable (fun y ↦
        |mExact y - mNum y| * w y + (Real.sqrt (V y) * w y) * (L : ℝ) ^ (-(1 / 2 : ℝ))) ν :=
    h_det_int.add (h_var_int.mul_const _)
  simp only [mixedPhaseStochL2Norm_apply, detWeightedLpNorm_apply, div_one, Real.rpow_one]
  calc ∫ y, |Real.sqrt (∫ ω, (mExact y - mcMeanEstimator L (fun k ↦ f k ω y)) ^ 2 ∂μ)| *
          w y ∂ν
      ≤ ∫ y, (|mExact y - mNum y| * w y +
          (Real.sqrt (V y) * w y) * (L : ℝ) ^ (-(1 / 2 : ℝ))) ∂ν := by
        refine integral_mono h_int_left h_int_right fun y ↦ ?_
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        calc Real.sqrt (∫ ω, (mExact y - mcMeanEstimator L (fun k ↦ f k ω y)) ^ 2 ∂μ) * w y
            ≤ (|mExact y - mNum y| + Real.sqrt (V y) * (L : ℝ) ^ (-(1 / 2 : ℝ))) * w y :=
              mul_le_mul_of_nonneg_right (h_pt_bound y) (hw y)
          _ = |mExact y - mNum y| * w y + (Real.sqrt (V y) * w y) * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
              ring
    _ = (∫ y, |mExact y - mNum y| * w y ∂ν) +
          (∫ y, Real.sqrt (V y) * w y ∂ν) * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [integral_add h_det_int (h_var_int.mul_const _), integral_mul_const]
    _ = (∫ y, |mExact y - mNum y| * w y ∂ν) +
          (∫ y, |Real.sqrt (V y)| * w y ∂ν) * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
        simp_rw [abs_of_nonneg (Real.sqrt_nonneg _)]

end StandardMonteCarlo

end Papers.arxiv_2506_10636
