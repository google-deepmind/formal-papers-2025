module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Gwee, Mihail Zervos, "A
   Risk-Sensitive Ergodic Singular Stochastic Control Problem", arXiv:2509.09835v1,
   https://arxiv.org/abs/2509.09835v1, DOI: https://doi.org/10.1137/24m166557x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RobinSturmLiouville.BoundaryDerivative
public import PaperLib.Analysis.ODE.RobinSturmLiouville.Eigenpair
public import PaperLib.Analysis.ODE.RobinSturmLiouville.PrincipalEigenpair
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2509_09835.Formulation

import PaperLib.Analysis.ODE.RobinSturmLiouville.ParameterContinuity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sturm–Liouville Eigenvalue Problem and Sensitivity Identities (Section 3)

Lean 4 formalization of the Sturm–Liouville reduction, Riccati transformation, principal
eigenpair, joint $C^1$ regularity, and boundary/parameter derivative identities (Lemma 1) from
Section 3 of Gwee and Zervos, *A Risk-Sensitive Ergodic Singular Stochastic Control Problem*
(`arXiv:2509.09835v1`), under standard Lean axioms.

## Main declarations

- `scaleDensity`, `slWeight`, `slWeightDeriv`, `slPotential`, `slPotentialDeriv`, `slKappaLeft`,
  `slKappaRight`: the Sturm–Liouville scale density $q$, weight, potential, Robin boundary
  coefficients, and their $\theta$-derivatives.
- `slEigenvalue`, `slEigenfun`, `slValueDeriv`: the principal Robin eigenvalue
  $\uplambda(\alpha, \beta, \theta)$, normalized positive principal eigenfunction
  $\phi_{\alpha, \beta, \theta}$, and logarithmic derivative
  $w'(x, \theta) = \phi' / (\theta \phi)$ on $[\alpha, \beta]$.
- `isRobinSturmLiouvilleEigenpair_sl`, `slEigenfun_pos`, `contDiff_two_slEigenfun`,
  `contDiff_three_slEigenfun`, `slEigenfun_norm_eq_one`, `slEigenvalue_eq_rayleigh`,
  `slEigenvalue_pos`, `slEigenfun_ode_on_Icc`, `slEigenfun_bc_left`, `slEigenfun_bc_right`:
  spectral, normalization, regularity, and ODE/boundary characterizations of the principal pair.
- `slValueDeriv_left`, `slValueDeriv_right`, `slValueDeriv_riccati`, `slValueDeriv_contDiffOn`,
  `slValueDeriv_deriv_left_eq`, `slValueDeriv_deriv_right_eq`, `slValueDeriv_deriv_left`,
  `slValueDeriv_deriv_right`: Riccati ODE, regularity, and smooth-pasting derivative identities.
- `slEigenvalue_contDiffOn`, `slEigenvalue_continuousOn`, `hasDerivAt_slEigenvalue_left`,
  `hasDerivAt_slEigenvalue_right`, `hasDerivAt_slEigenvalue_theta`,
  `slEigenvalue_theta_deriv_pos`, `deriv_slEigenvalue_theta_pos`: Lemma 1.
- `example3_sl_witness`: non-vacuity witness on Example 3 ($b = 0$, $\sigma = 1$, $h(x) = c x^2$,
  $k_+ = k_- = K$).

## Source correspondence

- `GweeZervos.tex` (`arXiv:2509.09835v1`), Section 3:
  - Eqs. (16)–(28): `scaleDensity`, `slWeight`, `slPotential`,
    `slKappaLeft`, `slKappaRight`, `slEigenvalue`, `slEigenfun`, `slValueDeriv`, and their
    ODE, boundary, normalization, Rayleigh, and Riccati identities.
  - Lemma 1 (eqs. (29)–(31)): `slEigenvalue_contDiffOn`,
    `slEigenvalue_continuousOn`, `hasDerivAt_slEigenvalue_left`, `hasDerivAt_slEigenvalue_right`,
    `hasDerivAt_slEigenvalue_theta`, `slEigenvalue_theta_deriv_pos`.

## Formalization Notes

None for Section 3.
-/

public section

namespace Papers.arxiv_2509_09835

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Topology

/-! ### 1. Scale Density and Sturm–Liouville Coefficients -/

section Coefficients

/-- Scale density $q(x) = \exp\bigl(\int_0^x 2 b(y) / \sigma(y)^2\,\mathrm{d}y\bigr)$ from
eq. (24). -/
@[nolint defsWithUnderscore]
noncomputable def scaleDensity (b σ : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (∫ y in (0 : ℝ)..x, 2 * b y / σ y ^ 2)

theorem scaleDensity_def (b σ : ℝ → ℝ) :
    scaleDensity b σ = fun x ↦ Real.exp (∫ y in (0 : ℝ)..x, 2 * b y / σ y ^ 2) := by rfl

@[simp, grind =]
theorem scaleDensity_apply (b σ : ℝ → ℝ) (x : ℝ) :
    scaleDensity b σ x = Real.exp (∫ y in (0 : ℝ)..x, 2 * b y / σ y ^ 2) := by rfl

theorem scaleDensity_pos (b σ : ℝ → ℝ) (x : ℝ) : 0 < scaleDensity b σ x := by
  rw [scaleDensity_apply]
  exact Real.exp_pos _

theorem scaleDensity_ne_zero (b σ : ℝ → ℝ) (x : ℝ) : scaleDensity b σ x ≠ 0 :=
  (scaleDensity_pos b σ x).ne'

theorem scaleDensity_zero (b σ : ℝ → ℝ) : scaleDensity b σ 0 = 1 := by
  simp [scaleDensity_apply]

/-- Derivative of `scaleDensity` under continuity of `b, σ` and nonvanishing `σ`. -/
theorem hasDerivAt_scaleDensity_of_continuous {b σ : ℝ → ℝ} (hb : Continuous b)
    (hσ : Continuous σ) (hσ_ne : ∀ y : ℝ, σ y ≠ 0) (x : ℝ) :
    HasDerivAt (scaleDensity b σ) ((2 * b x / σ x ^ 2) * scaleDensity b σ x) x := by
  let g : ℝ → ℝ := fun y ↦ 2 * b y / σ y ^ 2
  have hg : Continuous g :=
    (continuous_const.mul hb).div (hσ.pow 2) fun y ↦ pow_ne_zero 2 (hσ_ne y)
  have hint : HasDerivAt (fun z ↦ ∫ y in (0 : ℝ)..z, g y) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      (hg.stronglyMeasurableAtFilter volume (𝓝 x)) hg.continuousAt
  refine (hint.exp.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  · dsimp only [g]
    rw [scaleDensity_apply]
    ring
  · rw [scaleDensity_apply]

/-- Derivative of `scaleDensity` under `Assumption1`. -/
theorem hasDerivAt_scaleDensity {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) (x : ℝ) :
    HasDerivAt (scaleDensity b σ) ((2 * b x / σ x ^ 2) * scaleDensity b σ x) x :=
  hasDerivAt_scaleDensity_of_continuous h1.continuous_drift h1.continuous_diff
    h1.diff_ne_zero x

/-- Global $C^2$ regularity of `scaleDensity` when $b, \sigma \in C^1(\mathbb{R})$ and
$\sigma$ is nowhere zero. -/
theorem contDiff_two_scaleDensity_of_contDiff {b σ : ℝ → ℝ} (hb : ContDiff ℝ 1 b)
    (hσ : ContDiff ℝ 1 σ) (hσ_ne : ∀ y : ℝ, σ y ≠ 0) :
    ContDiff ℝ 2 (scaleDensity b σ) := by
  let g : ℝ → ℝ := fun y ↦ 2 * b y / σ y ^ 2
  have hg_cont : Continuous g :=
    (continuous_const.mul hb.continuous).div (hσ.continuous.pow 2) fun y ↦
      pow_ne_zero 2 (hσ_ne y)
  have hg_c1 : ContDiff ℝ 1 g :=
    (contDiff_const.mul hb).div (hσ.pow 2) fun y ↦ pow_ne_zero 2 (hσ_ne y)
  let F : ℝ → ℝ := fun z ↦ ∫ y in (0 : ℝ)..z, g y
  have hF_deriv : ∀ z : ℝ, HasDerivAt F (g z) z := fun z ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 z)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 z)) hg_cont.continuousAt
  have hF_diff : Differentiable ℝ F := fun z ↦ (hF_deriv z).differentiableAt
  have hdF_eq : deriv F = g := funext fun z ↦ (hF_deriv z).deriv
  have hF_c2 : ContDiff ℝ 2 F :=
    (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).2 ⟨hF_diff, by simp, hdF_eq ▸ hg_c1⟩
  have hsd_eq : scaleDensity b σ = fun z ↦ Real.exp (F z) := by
    ext z
    rw [scaleDensity_apply]
  rw [hsd_eq]
  exact Real.contDiff_exp.comp hF_c2

/-- Global $C^2$ regularity of `scaleDensity` under `Assumption1`. -/
theorem contDiff_two_scaleDensity {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) :
    ContDiff ℝ 2 (scaleDensity b σ) :=
  contDiff_two_scaleDensity_of_contDiff h1.contDiff_drift h1.contDiff_diff h1.diff_ne_zero

/-- Global $C^1$ regularity of `scaleDensity` under `Assumption1`. -/
theorem contDiff_one_scaleDensity {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) :
    ContDiff ℝ 1 (scaleDensity b σ) :=
  (contDiff_two_scaleDensity h1).of_le one_le_two

/-- Global continuity of `scaleDensity` under `Assumption1`. -/
theorem continuous_scaleDensity {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) :
    Continuous (scaleDensity b σ) :=
  (contDiff_one_scaleDensity h1).continuous

/-- Sturm–Liouville weight function $w_\theta(x) = 2\theta q(x) / \sigma(x)^2$ from eq. (23). -/
@[nolint defsWithUnderscore]
noncomputable def slWeight (b σ : ℝ → ℝ) (θ x : ℝ) : ℝ :=
  2 * θ * scaleDensity b σ x / σ x ^ 2

theorem slWeight_def (b σ : ℝ → ℝ) :
    slWeight b σ = fun θ x ↦ 2 * θ * scaleDensity b σ x / σ x ^ 2 := by rfl

@[simp, grind =]
theorem slWeight_apply (b σ : ℝ → ℝ) (θ x : ℝ) :
    slWeight b σ θ x = 2 * θ * scaleDensity b σ x / σ x ^ 2 := by rfl

/-- $\theta$-derivative $2 q(x) / \sigma(x)^2$ of `slWeight`. -/
@[nolint defsWithUnderscore]
noncomputable def slWeightDeriv (b σ : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * scaleDensity b σ x / σ x ^ 2

theorem slWeightDeriv_def (b σ : ℝ → ℝ) :
    slWeightDeriv b σ = fun x ↦ 2 * scaleDensity b σ x / σ x ^ 2 := by rfl

@[simp, grind =]
theorem slWeightDeriv_apply (b σ : ℝ → ℝ) (x : ℝ) :
    slWeightDeriv b σ x = 2 * scaleDensity b σ x / σ x ^ 2 := by rfl

theorem slWeight_pos_of_ne_zero {b σ : ℝ → ℝ} (hσ_ne : ∀ y : ℝ, σ y ≠ 0)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : 0 < slWeight b σ θ x := by
  rw [slWeight_apply]
  exact div_pos (mul_pos (mul_pos two_pos hθ) (scaleDensity_pos b σ x))
    (sq_pos_of_ne_zero (hσ_ne x))

theorem slWeight_pos {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    0 < slWeight b σ θ x :=
  slWeight_pos_of_ne_zero h1.diff_ne_zero hθ x

theorem contDiff_one_slWeight {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) (θ : ℝ) :
    ContDiff ℝ 1 (slWeight b σ θ) := by
  have heq : slWeight b σ θ = fun x ↦ 2 * θ * scaleDensity b σ x / σ x ^ 2 := rfl
  rw [heq]
  exact ((contDiff_const.mul (contDiff_one_scaleDensity h1))).div (h1.contDiff_diff.pow 2)
    h1.sq_diff_ne_zero

theorem continuous_slWeight_prod {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) :
    Continuous (fun q : ℝ × ℝ ↦ slWeight b σ q.1 q.2) := by
  have hsd := continuous_scaleDensity h1
  exact ((continuous_const.mul continuous_fst).mul (hsd.comp continuous_snd)).div
    ((h1.continuous_diff.comp continuous_snd).pow 2) fun q ↦ h1.sq_diff_ne_zero q.2

theorem continuous_slWeightDeriv_prod {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) :
    Continuous (fun q : ℝ × ℝ ↦ slWeightDeriv b σ q.2) := by
  have hsd := continuous_scaleDensity h1
  exact (continuous_const.mul (hsd.comp continuous_snd)).div
    ((h1.continuous_diff.comp continuous_snd).pow 2) fun q ↦ h1.sq_diff_ne_zero q.2

theorem continuous_slWeightDeriv {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) :
    Continuous (slWeightDeriv b σ) :=
  ((continuous_const.mul (continuous_scaleDensity h1)).div (h1.continuous_diff.pow 2)
    h1.sq_diff_ne_zero)

theorem hasDerivAt_slWeight_theta (b σ : ℝ → ℝ) (θ x : ℝ) :
    HasDerivAt (fun t ↦ slWeight b σ t x) (slWeightDeriv b σ x) θ := by
  have heq : (fun t ↦ slWeight b σ t x) = fun t ↦ t * slWeightDeriv b σ x := by
    ext t
    rw [slWeight_apply, slWeightDeriv_apply]
    ring
  rw [heq]
  simpa only [id_eq, one_mul] using (hasDerivAt_id θ).mul_const (slWeightDeriv b σ x)

/-- Sturm–Liouville potential $r_\theta(x) = 2\theta h(x) q(x) / \sigma(x)^2$ from eq. (23). -/
@[nolint defsWithUnderscore]
noncomputable def slPotential (b σ h : ℝ → ℝ) (θ x : ℝ) : ℝ :=
  2 * θ * h x * scaleDensity b σ x / σ x ^ 2

theorem slPotential_def (b σ h : ℝ → ℝ) :
    slPotential b σ h = fun θ x ↦ 2 * θ * h x * scaleDensity b σ x / σ x ^ 2 := by rfl

@[simp, grind =]
theorem slPotential_apply (b σ h : ℝ → ℝ) (θ x : ℝ) :
    slPotential b σ h θ x = 2 * θ * h x * scaleDensity b σ x / σ x ^ 2 := by rfl

/-- $\theta$-derivative $2 h(x) q(x) / \sigma(x)^2$ of `slPotential`. -/
@[nolint defsWithUnderscore]
noncomputable def slPotentialDeriv (b σ h : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * h x * scaleDensity b σ x / σ x ^ 2

theorem slPotentialDeriv_def (b σ h : ℝ → ℝ) :
    slPotentialDeriv b σ h = fun x ↦ 2 * h x * scaleDensity b σ x / σ x ^ 2 := by rfl

@[simp, grind =]
theorem slPotentialDeriv_apply (b σ h : ℝ → ℝ) (x : ℝ) :
    slPotentialDeriv b σ h x = 2 * h x * scaleDensity b σ x / σ x ^ 2 := by rfl

theorem slPotential_nonneg {b σ h : ℝ → ℝ} {θ x : ℝ} (hθ : 0 ≤ θ) (hh : 0 ≤ h x) :
    0 ≤ slPotential b σ h θ x := by
  rw [slPotential_apply]
  exact div_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hθ) hh) (scaleDensity_pos b σ x).le)
    (sq_nonneg _)

theorem contDiff_one_slPotential {b σ h : ℝ → ℝ} (h1 : Assumption1 b σ)
    (hh : ContDiff ℝ 1 h) (θ : ℝ) : ContDiff ℝ 1 (slPotential b σ h θ) := by
  have heq : slPotential b σ h θ = fun x ↦ 2 * θ * h x * scaleDensity b σ x / σ x ^ 2 := rfl
  rw [heq]
  exact (((contDiff_const.mul hh).mul (contDiff_one_scaleDensity h1))).div
    (h1.contDiff_diff.pow 2) h1.sq_diff_ne_zero

theorem continuous_slPotential_prod {b σ h : ℝ → ℝ} (h1 : Assumption1 b σ)
    (hh : Continuous h) :
    Continuous (fun q : ℝ × ℝ ↦ slPotential b σ h q.1 q.2) := by
  have hsd := continuous_scaleDensity h1
  exact ((((continuous_const.mul continuous_fst).mul (hh.comp continuous_snd)).mul
    (hsd.comp continuous_snd))).div ((h1.continuous_diff.comp continuous_snd).pow 2)
    fun q ↦ h1.sq_diff_ne_zero q.2

theorem continuous_slPotential {b σ h : ℝ → ℝ} (h1 : Assumption1 b σ) (hh : Continuous h)
    (θ : ℝ) : Continuous (slPotential b σ h θ) :=
  (continuous_slPotential_prod h1 hh).comp (continuous_const.prodMk continuous_id)

theorem continuous_slPotentialDeriv_prod {b σ h : ℝ → ℝ} (h1 : Assumption1 b σ)
    (hh : Continuous h) :
    Continuous (fun q : ℝ × ℝ ↦ slPotentialDeriv b σ h q.2) := by
  have hsd := continuous_scaleDensity h1
  exact ((continuous_const.mul (hh.comp continuous_snd)).mul (hsd.comp continuous_snd)).div
    ((h1.continuous_diff.comp continuous_snd).pow 2) fun q ↦ h1.sq_diff_ne_zero q.2

theorem continuous_slPotentialDeriv {b σ h : ℝ → ℝ} (h1 : Assumption1 b σ)
    (hh : Continuous h) : Continuous (slPotentialDeriv b σ h) :=
  ((continuous_const.mul hh).mul (continuous_scaleDensity h1)).div
    (h1.continuous_diff.pow 2) h1.sq_diff_ne_zero

theorem hasDerivAt_slPotential_theta (b σ h : ℝ → ℝ) (θ x : ℝ) :
    HasDerivAt (fun t ↦ slPotential b σ h t x) (slPotentialDeriv b σ h x) θ := by
  have heq : (fun t ↦ slPotential b σ h t x) = fun t ↦ t * slPotentialDeriv b σ h x := by
    ext t
    rw [slPotential_apply, slPotentialDeriv_apply]
    ring
  rw [heq]
  simpa only [id_eq, one_mul] using (hasDerivAt_id θ).mul_const (slPotentialDeriv b σ h x)

/-- Left Robin boundary parameter $\kappa_a(\theta, a) = \theta q(a) k_+(a)$ from eq. (25). -/
@[nolint defsWithUnderscore]
noncomputable def slKappaLeft (b σ kPos : ℝ → ℝ) (θ a : ℝ) : ℝ :=
  θ * scaleDensity b σ a * kPos a

theorem slKappaLeft_def (b σ kPos : ℝ → ℝ) :
    slKappaLeft b σ kPos = fun θ a ↦ θ * scaleDensity b σ a * kPos a := by rfl

@[simp, grind =]
theorem slKappaLeft_apply (b σ kPos : ℝ → ℝ) (θ a : ℝ) :
    slKappaLeft b σ kPos θ a = θ * scaleDensity b σ a * kPos a := by rfl

/-- Right Robin boundary parameter $\kappa_b(\theta, b) = \theta q(b) k_-(b)$ from eq. (25). -/
@[nolint defsWithUnderscore]
noncomputable def slKappaRight (b σ kNeg : ℝ → ℝ) (θ b_end : ℝ) : ℝ :=
  θ * scaleDensity b σ b_end * kNeg b_end

theorem slKappaRight_def (b σ kNeg : ℝ → ℝ) :
    slKappaRight b σ kNeg = fun θ b_end ↦ θ * scaleDensity b σ b_end * kNeg b_end := by rfl

@[simp, grind =]
theorem slKappaRight_apply (b σ kNeg : ℝ → ℝ) (θ b_end : ℝ) :
    slKappaRight b σ kNeg θ b_end = θ * scaleDensity b σ b_end * kNeg b_end := by rfl

theorem slKappaLeft_pos {b σ kPos : ℝ → ℝ} {θ a : ℝ} (hθ : 0 < θ) (hk : 0 < kPos a) :
    0 < slKappaLeft b σ kPos θ a := by
  rw [slKappaLeft_apply]
  exact mul_pos (mul_pos hθ (scaleDensity_pos b σ a)) hk

theorem slKappaRight_pos {b σ kNeg : ℝ → ℝ} {θ b_end : ℝ} (hθ : 0 < θ) (hk : 0 < kNeg b_end) :
    0 < slKappaRight b σ kNeg θ b_end := by
  rw [slKappaRight_apply]
  exact mul_pos (mul_pos hθ (scaleDensity_pos b σ b_end)) hk

theorem hasDerivAt_slKappaLeft_arg {b σ kPos : ℝ → ℝ} (h1 : Assumption1 b σ)
    {θ a₀ : ℝ} (hkPos : DifferentiableAt ℝ kPos a₀) :
    HasDerivAt (fun a ↦ slKappaLeft b σ kPos θ a)
      (θ * scaleDensity b σ a₀ * (deriv kPos a₀ + (2 * b a₀ / σ a₀ ^ 2) * kPos a₀)) a₀ := by
  have hsd := (hasDerivAt_scaleDensity h1 a₀).const_mul θ
  refine ((hsd.mul hkPos.hasDerivAt).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun a ↦ (slKappaLeft_apply b σ kPos θ a).symm)
  ring

theorem hasDerivAt_slKappaRight_arg {b σ kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    {θ b₀ : ℝ} (hkNeg : DifferentiableAt ℝ kNeg b₀) :
    HasDerivAt (fun b_end ↦ slKappaRight b σ kNeg θ b_end)
      (θ * scaleDensity b σ b₀ * (deriv kNeg b₀ + (2 * b b₀ / σ b₀ ^ 2) * kNeg b₀)) b₀ := by
  have hsd := (hasDerivAt_scaleDensity h1 b₀).const_mul θ
  refine ((hsd.mul hkNeg.hasDerivAt).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun b_end ↦ (slKappaRight_apply b σ kNeg θ b_end).symm)
  ring

theorem hasDerivAt_slKappaLeft_theta (b σ kPos : ℝ → ℝ) (θ a : ℝ) :
    HasDerivAt (fun t ↦ slKappaLeft b σ kPos t a) (scaleDensity b σ a * kPos a) θ := by
  have heq : (fun t ↦ slKappaLeft b σ kPos t a) = fun t ↦ t * (scaleDensity b σ a * kPos a) := by
    ext t
    rw [slKappaLeft_apply]
    ring
  rw [heq]
  simpa only [id_eq, one_mul] using (hasDerivAt_id θ).mul_const (scaleDensity b σ a * kPos a)

theorem hasDerivAt_slKappaRight_theta (b σ kNeg : ℝ → ℝ) (θ b_end : ℝ) :
    HasDerivAt (fun t ↦ slKappaRight b σ kNeg t b_end)
      (scaleDensity b σ b_end * kNeg b_end) θ := by
  have heq : (fun t ↦ slKappaRight b σ kNeg t b_end) =
      fun t ↦ t * (scaleDensity b σ b_end * kNeg b_end) := by
    ext t
    rw [slKappaRight_apply]
    ring
  rw [heq]
  simpa only [id_eq, one_mul] using
    (hasDerivAt_id θ).mul_const (scaleDensity b σ b_end * kNeg b_end)

theorem contDiff_one_slKappaLeft_prod {b σ kPos : ℝ → ℝ} (h1 : Assumption1 b σ)
    (hkPos : ContDiff ℝ 1 kPos) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ slKappaLeft b σ kPos q.2.2 q.1) := by
  have hsd := contDiff_one_scaleDensity h1
  have hpθ : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ q.2.2) := contDiff_snd.comp contDiff_snd
  have hpa : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ q.1) := contDiff_fst
  have heq : (fun q : ℝ × ℝ × ℝ ↦ slKappaLeft b σ kPos q.2.2 q.1) =
      fun q ↦ q.2.2 * scaleDensity b σ q.1 * kPos q.1 := by
    ext q
    rw [slKappaLeft_apply]
  rw [heq]
  exact (hpθ.mul (hsd.comp hpa)).mul (hkPos.comp hpa)

theorem contDiff_one_slKappaRight_prod {b σ kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (hkNeg : ContDiff ℝ 1 kNeg) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ slKappaRight b σ kNeg q.2.2 q.2.1) := by
  have hsd := contDiff_one_scaleDensity h1
  have hpθ : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ q.2.2) := contDiff_snd.comp contDiff_snd
  have hpb : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ q.2.1) := contDiff_fst.comp contDiff_snd
  have heq : (fun q : ℝ × ℝ × ℝ ↦ slKappaRight b σ kNeg q.2.2 q.2.1) =
      fun q ↦ q.2.2 * scaleDensity b σ q.2.1 * kNeg q.2.1 := by
    ext q
    rw [slKappaRight_apply]
  rw [heq]
  exact (hpθ.mul (hsd.comp hpb)).mul (hkNeg.comp hpb)

end Coefficients

/-! ### 2. Principal Sturm–Liouville Eigenpair, Regularity, and Riccati ODE -/

section PrincipalEigenpair

/-- Principal Robin Sturm–Liouville eigenvalue $\uplambda(\alpha, \beta, \theta)$ associated
with eqs. (23)–(25) and (28), normalized by eq. (27). -/
@[nolint defsWithUnderscore]
noncomputable def slEigenvalue (b σ h kPos kNeg : ℝ → ℝ) (α β θ : ℝ) : ℝ :=
  ODE.robinPrincipalEigenvalue (scaleDensity b σ) (slPotential b σ h θ) (slWeight b σ θ) α β
    (slKappaLeft b σ kPos θ α) (slKappaRight b σ kNeg θ β)

theorem slEigenvalue_def (b σ h kPos kNeg : ℝ → ℝ) :
    slEigenvalue b σ h kPos kNeg = fun α β θ ↦
      ODE.robinPrincipalEigenvalue (scaleDensity b σ) (slPotential b σ h θ) (slWeight b σ θ) α β
        (slKappaLeft b σ kPos θ α) (slKappaRight b σ kNeg θ β) := by rfl

@[simp, grind =]
theorem slEigenvalue_apply (b σ h kPos kNeg : ℝ → ℝ) (α β θ : ℝ) :
    slEigenvalue b σ h kPos kNeg α β θ =
      ODE.robinPrincipalEigenvalue (scaleDensity b σ) (slPotential b σ h θ) (slWeight b σ θ) α β
        (slKappaLeft b σ kPos θ α) (slKappaRight b σ kNeg θ β) := by rfl

/-- Normalized positive principal Robin eigenfunction $\phi_{\alpha, \beta, \theta}$ associated
with eqs. (23)–(27). -/
@[nolint defsWithUnderscore]
noncomputable def slEigenfun (b σ h kPos kNeg : ℝ → ℝ) (α β θ : ℝ) : ℝ → ℝ :=
  ODE.robinPrincipalEigenfun (scaleDensity b σ) (slPotential b σ h θ) (slWeight b σ θ) α β
    (slKappaLeft b σ kPos θ α) (slKappaRight b σ kNeg θ β)

theorem slEigenfun_def (b σ h kPos kNeg : ℝ → ℝ) (α β θ : ℝ) :
    slEigenfun b σ h kPos kNeg α β θ =
      ODE.robinPrincipalEigenfun (scaleDensity b σ) (slPotential b σ h θ) (slWeight b σ θ) α β
        (slKappaLeft b σ kPos θ α) (slKappaRight b σ kNeg θ β) := by rfl

@[simp, grind =]
theorem slEigenfun_apply (b σ h kPos kNeg : ℝ → ℝ) (α β θ x : ℝ) :
    slEigenfun b σ h kPos kNeg α β θ x =
      ODE.robinPrincipalEigenfun (scaleDensity b σ) (slPotential b σ h θ) (slWeight b σ θ) α β
        (slKappaLeft b σ kPos θ α) (slKappaRight b σ kNeg θ β) x := by rfl

/-- Riccati logarithmic derivative $w'(x, \theta) = \phi'(x) / (\theta \phi(x))$ from eq. (22). -/
@[nolint defsWithUnderscore]
noncomputable def slValueDeriv (b σ h kPos kNeg : ℝ → ℝ) (α β θ x : ℝ) : ℝ :=
  deriv (slEigenfun b σ h kPos kNeg α β θ) x / (θ * slEigenfun b σ h kPos kNeg α β θ x)

theorem slValueDeriv_def (b σ h kPos kNeg : ℝ → ℝ) (α β θ : ℝ) :
    slValueDeriv b σ h kPos kNeg α β θ = fun x ↦
      deriv (slEigenfun b σ h kPos kNeg α β θ) x /
        (θ * slEigenfun b σ h kPos kNeg α β θ x) := by rfl

@[simp, grind =]
theorem slValueDeriv_apply (b σ h kPos kNeg : ℝ → ℝ) (α β θ x : ℝ) :
    slValueDeriv b σ h kPos kNeg α β θ x =
      deriv (slEigenfun b σ h kPos kNeg α β θ) x /
        (θ * slEigenfun b σ h kPos kNeg α β θ x) := by rfl

/-- `(slEigenvalue, slEigenfun)` is a Robin Sturm–Liouville eigenpair on `[α, β]`. -/
theorem isRobinSturmLiouvilleEigenpair_sl_of_continuous {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (hh : Continuous h) (hab : α < β) (hθ : 0 < θ) :
    ODE.IsRobinSturmLiouvilleEigenpair (scaleDensity b σ) (slPotential b σ h θ) (slWeight b σ θ)
      α β (slKappaLeft b σ kPos θ α) (slKappaRight b σ kNeg θ β)
      (slEigenvalue b σ h kPos kNeg α β θ) (slEigenfun b σ h kPos kNeg α β θ) :=
  ODE.isRobinSturmLiouvilleEigenpair_robinPrincipal hab
    (contDiff_one_scaleDensity h1).contDiffOn
    (continuous_slPotential h1 hh θ).continuousOn
    (contDiff_one_slWeight h1 θ).continuous.continuousOn
    (fun x _ ↦ scaleDensity_pos b σ x)
    (fun x _ ↦ slWeight_pos h1 hθ x)

/-- `(slEigenvalue, slEigenfun)` is a Robin Sturm–Liouville eigenpair under `Assumption1` and
`Assumption2`. -/
theorem isRobinSturmLiouvilleEigenpair_sl {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    ODE.IsRobinSturmLiouvilleEigenpair (scaleDensity b σ) (slPotential b σ h θ) (slWeight b σ θ)
      α β (slKappaLeft b σ kPos θ α) (slKappaRight b σ kNeg θ β)
      (slEigenvalue b σ h kPos kNeg α β θ) (slEigenfun b σ h kPos kNeg α β θ) :=
  isRobinSturmLiouvilleEigenpair_sl_of_continuous h1 h2.continuous_h hab hθ

/-- Strict positivity of `slEigenfun` everywhere on `[α, β]`. -/
theorem slEigenfun_pos_of_continuous {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (hh : Continuous h) (hab : α < β) (hθ : 0 < θ) :
    ∀ y ∈ Icc α β, 0 < slEigenfun b σ h kPos kNeg α β θ y :=
  ODE.robinPrincipalEigenfun_pos hab (contDiff_one_scaleDensity h1).contDiffOn
    (continuous_slPotential h1 hh θ).continuousOn
    (contDiff_one_slWeight h1 θ).continuous.continuousOn
    (fun x _ ↦ scaleDensity_pos b σ x)
    (fun x _ ↦ slWeight_pos h1 hθ x)

/-- Strict positivity of `slEigenfun` on `[α, β]` under `Assumption1` and `Assumption2`. -/
theorem slEigenfun_pos {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    ∀ y ∈ Icc α β, 0 < slEigenfun b σ h kPos kNeg α β θ y :=
  slEigenfun_pos_of_continuous h1 h2.continuous_h hab hθ

/-- Global $C^2(\mathbb{R})$ regularity of `slEigenfun` (under continuity of `h`). -/
theorem contDiff_two_slEigenfun_of_continuous {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (hh : Continuous h) (hab : α < β) (hθ : 0 < θ) :
    ContDiff ℝ 2 (slEigenfun b σ h kPos kNeg α β θ) :=
  ODE.contDiff_two_robinPrincipalEigenfun hab (contDiff_one_scaleDensity h1)
    (continuous_slPotential h1 hh θ).continuousOn
    (contDiff_one_slWeight h1 θ).continuous.continuousOn
    (scaleDensity_pos b σ)
    (fun x _ ↦ slWeight_pos h1 hθ x)

/-- Global $C^2(\mathbb{R})$ regularity of `slEigenfun` under `Assumption1` and `Assumption2`. -/
theorem contDiff_two_slEigenfun {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    ContDiff ℝ 2 (slEigenfun b σ h kPos kNeg α β θ) :=
  contDiff_two_slEigenfun_of_continuous h1 h2.continuous_h hab hθ

/-- Global $C^3(\mathbb{R})$ regularity of `slEigenfun` when `h ∈ C¹(ℝ)`. -/
theorem contDiff_three_slEigenfun_of_contDiff {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (hh : ContDiff ℝ 1 h) (hab : α < β) (hθ : 0 < θ) :
    ContDiff ℝ 3 (slEigenfun b σ h kPos kNeg α β θ) :=
  ODE.contDiff_three_robinPrincipalEigenfun hab (contDiff_two_scaleDensity h1)
    (contDiff_one_slPotential h1 hh θ) (contDiff_one_slWeight h1 θ)
    (scaleDensity_pos b σ) (fun x _ ↦ slWeight_pos h1 hθ x)

/-- Global $C^3(\mathbb{R})$ regularity of `slEigenfun` under `Assumption1` and `Assumption2`. -/
theorem contDiff_three_slEigenfun {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    ContDiff ℝ 3 (slEigenfun b σ h kPos kNeg α β θ) :=
  contDiff_three_slEigenfun_of_contDiff h1 h2.contDiff_h hab hθ

/-- Normalization identity (27):
$\int_\alpha^\beta \frac{2\theta q(y)}{\sigma^2(y)}\,
\phi_{\alpha,\beta,\theta}^2(y)\,\mathrm{d}y = 1$. -/
theorem slEigenfun_norm_eq_one_of_continuous {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (hh : Continuous h) (hab : α < β) (hθ : 0 < θ) :
    ∫ y in α..β, (2 * θ * scaleDensity b σ y / σ y ^ 2) *
      slEigenfun b σ h kPos kNeg α β θ y ^ 2 = 1 :=
  ODE.integral_robinPrincipalEigenfun_sq hab (contDiff_one_scaleDensity h1).contDiffOn
    (continuous_slPotential h1 hh θ).continuousOn
    (contDiff_one_slWeight h1 θ).continuous.continuousOn
    (fun x _ ↦ scaleDensity_pos b σ x)
    (fun x _ ↦ slWeight_pos h1 hθ x)

/-- Normalization identity (27) under `Assumption1` and `Assumption2`. -/
theorem slEigenfun_norm_eq_one {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    ∫ y in α..β, (2 * θ * scaleDensity b σ y / σ y ^ 2) *
      slEigenfun b σ h kPos kNeg α β θ y ^ 2 = 1 :=
  slEigenfun_norm_eq_one_of_continuous h1 h2.continuous_h hab hθ

/-- Rayleigh representation (26) for `slEigenvalue`. -/
theorem slEigenvalue_eq_rayleigh_of_continuous {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (hh : Continuous h) (hab : α < β) (hθ : 0 < θ) :
    let φ := slEigenfun b σ h kPos kNeg α β θ
    slEigenvalue b σ h kPos kNeg α β θ =
      θ * (scaleDensity b σ α * kPos α * φ α ^ 2 + scaleDensity b σ β * kNeg β * φ β ^ 2) +
        ∫ y in α..β, scaleDensity b σ y *
          ((2 * θ * h y / σ y ^ 2) * φ y ^ 2 - deriv φ y ^ 2) := by
  intro φ
  have hray := ODE.robinPrincipalEigenvalue_eq_rayleighNumerator (p := scaleDensity b σ)
    (r := slPotential b σ h θ) (w := slWeight b σ θ) (κa := slKappaLeft b σ kPos θ α)
    (κb := slKappaRight b σ kNeg θ β) hab (contDiff_one_scaleDensity h1).contDiffOn
    (continuous_slPotential h1 hh θ).continuousOn
    (contDiff_one_slWeight h1 θ).continuous.continuousOn
    (fun x _ ↦ scaleDensity_pos b σ x) (fun x _ ↦ slWeight_pos h1 hθ x)
  rw [ODE.robinRayleighNumerator_eq_deriv (scaleDensity b σ) (slPotential b σ h θ) hab.le] at hray
  rw [← slEigenvalue_apply, ← slEigenfun_apply] at hray
  change slEigenvalue b σ h kPos kNeg α β θ =
    slKappaLeft b σ kPos θ α * φ α ^ 2 + slKappaRight b σ kNeg θ β * φ β ^ 2 +
      ∫ y in α..β, (slPotential b σ h θ y * φ y ^ 2 - scaleDensity b σ y * deriv φ y ^ 2)
    at hray
  rw [hray, slKappaLeft_apply, slKappaRight_apply]
  have hint :
      (∫ y in α..β, (slPotential b σ h θ y * φ y ^ 2 - scaleDensity b σ y * deriv φ y ^ 2)) =
        ∫ y in α..β, scaleDensity b σ y *
          ((2 * θ * h y / σ y ^ 2) * φ y ^ 2 - deriv φ y ^ 2) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [slPotential_apply]
    ring
  rw [hint]
  ring

/-- Rayleigh representation (26) under `Assumption1` and `Assumption2`. -/
theorem slEigenvalue_eq_rayleigh {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    let φ := slEigenfun b σ h kPos kNeg α β θ
    slEigenvalue b σ h kPos kNeg α β θ =
      θ * (scaleDensity b σ α * kPos α * φ α ^ 2 + scaleDensity b σ β * kNeg β * φ β ^ 2) +
        ∫ y in α..β, scaleDensity b σ y *
          ((2 * θ * h y / σ y ^ 2) * φ y ^ 2 - deriv φ y ^ 2) :=
  slEigenvalue_eq_rayleigh_of_continuous h1 h2.continuous_h hab hθ

/-- Strict positivity of `slEigenvalue` when `h ≥ 0` on `[α, β]` and `0 < kPos α + kNeg β`. -/
theorem slEigenvalue_pos_of_nonneg {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (hh : Continuous h) (hh_nn : ∀ x ∈ Icc α β, 0 ≤ h x)
    (hk_pos : 0 < slKappaLeft b σ kPos θ α + slKappaRight b σ kNeg θ β)
    (hab : α < β) (hθ : 0 < θ) :
    0 < slEigenvalue b σ h kPos kNeg α β θ :=
  ODE.robinPrincipalEigenvalue_pos hab (contDiff_one_scaleDensity h1).contDiffOn
    (continuous_slPotential h1 hh θ).continuousOn
    (contDiff_one_slWeight h1 θ).continuous.continuousOn
    (fun x _ ↦ scaleDensity_pos b σ x) (fun x _ ↦ slWeight_pos h1 hθ x)
    hk_pos fun x hx ↦ slPotential_nonneg hθ.le (hh_nn x hx)

/-- Strict positivity of `slEigenvalue` under `Assumption1` and `Assumption2`. -/
theorem slEigenvalue_pos {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    0 < slEigenvalue b σ h kPos kNeg α β θ :=
  slEigenvalue_pos_of_nonneg h1 h2.continuous_h (fun x _ ↦ h2.h_nonneg x)
    (add_pos (slKappaLeft_pos hθ (h2.kPos_pos α)) (slKappaRight_pos hθ (h2.kNeg_pos β)))
    hab hθ

/-- Explicit integral-weight lower bound on `slEigenvalue`. -/
theorem div_integral_slWeight_le_slEigenvalue {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    (slKappaLeft b σ kPos θ α + slKappaRight b σ kNeg θ β +
        ∫ x in α..β, slPotential b σ h θ x) /
      (∫ x in α..β, slWeight b σ θ x) ≤ slEigenvalue b σ h kPos kNeg α β θ :=
  ODE.div_integral_weight_le_robinPrincipalEigenvalue hab
    (contDiff_one_scaleDensity h1).contDiffOn
    (continuous_slPotential h1 h2.continuous_h θ).continuousOn
    (contDiff_one_slWeight h1 θ).continuous.continuousOn
    (fun x _ ↦ scaleDensity_pos b σ x) (fun x _ ↦ slWeight_pos h1 hθ x)

/-- Quantitative short-interval blow-up lower bound on `slEigenvalue`. -/
theorem short_interval_le_slEigenvalue {b σ h kPos kNeg : ℝ → ℝ} {α β θ wmax : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ)
    (hw_le : ∀ x ∈ Icc α β, slWeight b σ θ x ≤ wmax) :
    (slKappaLeft b σ kPos θ α + slKappaRight b σ kNeg θ β) / ((β - α) * wmax) ≤
      slEigenvalue b σ h kPos kNeg α β θ :=
  ODE.short_interval_le_robinPrincipalEigenvalue hab
    (contDiff_one_scaleDensity h1).contDiffOn
    (continuous_slPotential h1 h2.continuous_h θ).continuousOn
    (contDiff_one_slWeight h1 θ).continuous.continuousOn
    (fun x _ ↦ scaleDensity_pos b σ x) (fun x _ ↦ slWeight_pos h1 hθ x)
    (add_pos (slKappaLeft_pos hθ (h2.kPos_pos α)) (slKappaRight_pos hθ (h2.kNeg_pos β)))
    (fun x _ ↦ slPotential_nonneg hθ.le (h2.h_nonneg x)) hw_le

/-- Pointwise second-order linear ODE on `[α, β]` for `slEigenfun` (under continuity of `h`):
$\frac{1}{2}\sigma^2(y)\phi''(y) + b(y)\phi'(y) + \theta(h(y)-\uplambda)\phi(y) = 0$. -/
theorem slEigenfun_ode_on_Icc_of_continuous {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (hh : Continuous h) (hab : α < β) (hθ : 0 < θ) :
    let φ := slEigenfun b σ h kPos kNeg α β θ
    let lam := slEigenvalue b σ h kPos kNeg α β θ
    ∀ y ∈ Icc α β,
      (1 / 2) * σ y ^ 2 * deriv (deriv φ) y + b y * deriv φ y + θ * (h y - lam) * φ y = 0 := by
  intro φ lam y hy
  have hφ_c2 : ContDiff ℝ 2 φ := contDiff_two_slEigenfun_of_continuous h1 hh hab hθ
  have heig := isRobinSturmLiouvilleEigenpair_sl_of_continuous
    (kPos := kPos) (kNeg := kNeg) h1 hh hab hθ
  have hiff := (ODE.isRobinSturmLiouvilleEigenpair_iff_deriv hab
    (contDiff_one_scaleDensity h1) hφ_c2).1 heig
  have hode := hiff.1 y hy
  have hdφ_c1 : ContDiff ℝ 1 (deriv φ) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).1 hφ_c2).2.2
  have hprod_deriv : HasDerivAt (fun z ↦ scaleDensity b σ z * deriv φ z)
      ((2 * b y / σ y ^ 2 * scaleDensity b σ y) * deriv φ y +
        scaleDensity b σ y * deriv (deriv φ) y) y :=
    (hasDerivAt_scaleDensity h1 y).mul (hdφ_c1.differentiable one_ne_zero y).hasDerivAt
  rw [hprod_deriv.deriv, slPotential_apply, slWeight_apply] at hode
  have hq : scaleDensity b σ y ≠ 0 := scaleDensity_ne_zero b σ y
  have hσ : σ y ≠ 0 := h1.diff_ne_zero y
  have hscale : (2 * scaleDensity b σ y / σ y ^ 2) *
      ((1 / 2) * σ y ^ 2 * deriv (deriv φ) y + b y * deriv φ y + θ * (h y - lam) * φ y) = 0 := by
    calc (2 * scaleDensity b σ y / σ y ^ 2) *
          ((1 / 2) * σ y ^ 2 * deriv (deriv φ) y + b y * deriv φ y + θ * (h y - lam) * φ y)
        = (2 * b y / σ y ^ 2 * scaleDensity b σ y) * deriv φ y +
            scaleDensity b σ y * deriv (deriv φ) y +
            (2 * θ * h y * scaleDensity b σ y / σ y ^ 2 -
              lam * (2 * θ * scaleDensity b σ y / σ y ^ 2)) * φ y := by
          field_simp [hσ, hq]
          ring
      _ = 0 := hode
  rcases mul_eq_zero.mp hscale with hfac | hres
  · exfalso
    have hpos : 0 < 2 * scaleDensity b σ y / σ y ^ 2 :=
      div_pos (mul_pos two_pos (scaleDensity_pos b σ y)) (h1.sq_diff_pos y)
    exact hpos.ne' hfac
  · exact hres

/-- Pointwise second-order linear ODE on `[α, β]` for `slEigenfun` under `Assumption1` and
`Assumption2`. -/
theorem slEigenfun_ode_on_Icc {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    let φ := slEigenfun b σ h kPos kNeg α β θ
    let lam := slEigenvalue b σ h kPos kNeg α β θ
    ∀ y ∈ Icc α β,
      (1 / 2) * σ y ^ 2 * deriv (deriv φ) y + b y * deriv φ y + θ * (h y - lam) * φ y = 0 :=
  slEigenfun_ode_on_Icc_of_continuous h1 h2.continuous_h hab hθ

/-- Left Robin boundary condition (25): $\phi'(\alpha) = -\theta k_+(\alpha)\phi(\alpha)$
(under continuity of `h`). -/
theorem slEigenfun_bc_left_of_continuous {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (hh : Continuous h) (hab : α < β) (hθ : 0 < θ) :
    let φ := slEigenfun b σ h kPos kNeg α β θ
    deriv φ α = -θ * kPos α * φ α := by
  intro φ
  have hφ_c2 : ContDiff ℝ 2 φ := contDiff_two_slEigenfun_of_continuous h1 hh hab hθ
  have heig := isRobinSturmLiouvilleEigenpair_sl_of_continuous
    (kPos := kPos) (kNeg := kNeg) h1 hh hab hθ
  have hbc := ((ODE.isRobinSturmLiouvilleEigenpair_iff_deriv hab
    (contDiff_one_scaleDensity h1) hφ_c2).1 heig).2.1
  rw [slKappaLeft_apply] at hbc
  have hq : scaleDensity b σ α ≠ 0 := scaleDensity_ne_zero b σ α
  have hq_mul : scaleDensity b σ α * (deriv φ α + θ * kPos α * φ α) = 0 := by
    linear_combination hbc
  have hsum : deriv φ α + θ * kPos α * φ α = 0 := (mul_eq_zero.mp hq_mul).resolve_left hq
  linarith

/-- Left Robin boundary condition (25) under `Assumption1` and `Assumption2`. -/
theorem slEigenfun_bc_left {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    let φ := slEigenfun b σ h kPos kNeg α β θ
    deriv φ α = -θ * kPos α * φ α :=
  slEigenfun_bc_left_of_continuous h1 h2.continuous_h hab hθ

/-- Right Robin boundary condition (25): $\phi'(\beta) = \theta k_-(\beta)\phi(\beta)$
(under continuity of `h`). -/
theorem slEigenfun_bc_right_of_continuous {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (hh : Continuous h) (hab : α < β) (hθ : 0 < θ) :
    let φ := slEigenfun b σ h kPos kNeg α β θ
    deriv φ β = θ * kNeg β * φ β := by
  intro φ
  have hφ_c2 : ContDiff ℝ 2 φ := contDiff_two_slEigenfun_of_continuous h1 hh hab hθ
  have heig := isRobinSturmLiouvilleEigenpair_sl_of_continuous
    (kPos := kPos) (kNeg := kNeg) h1 hh hab hθ
  have hbc := ((ODE.isRobinSturmLiouvilleEigenpair_iff_deriv hab
    (contDiff_one_scaleDensity h1) hφ_c2).1 heig).2.2
  rw [slKappaRight_apply] at hbc
  have hq : scaleDensity b σ β ≠ 0 := scaleDensity_ne_zero b σ β
  have hq_mul : scaleDensity b σ β * (deriv φ β - θ * kNeg β * φ β) = 0 := by
    linear_combination hbc
  have hdiff : deriv φ β - θ * kNeg β * φ β = 0 := (mul_eq_zero.mp hq_mul).resolve_left hq
  linarith

/-- Right Robin boundary condition (25) under `Assumption1` and `Assumption2`. -/
theorem slEigenfun_bc_right {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    let φ := slEigenfun b σ h kPos kNeg α β θ
    deriv φ β = θ * kNeg β * φ β :=
  slEigenfun_bc_right_of_continuous h1 h2.continuous_h hab hθ

/-- Left boundary value of `slValueDeriv`: $w'(\alpha, \theta) = -k_+(\alpha)$. -/
theorem slValueDeriv_left_of_continuous {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (hh : Continuous h) (hab : α < β) (hθ : 0 < θ) :
    slValueDeriv b σ h kPos kNeg α β θ α = -kPos α := by
  have hbc := slEigenfun_bc_left_of_continuous (kPos := kPos) (kNeg := kNeg) h1 hh hab hθ
  have hφ_pos : 0 < slEigenfun b σ h kPos kNeg α β θ α :=
    slEigenfun_pos_of_continuous h1 hh hab hθ α (left_mem_Icc.2 hab.le)
  rw [slValueDeriv_apply, hbc]
  field_simp [hθ.ne', hφ_pos.ne']

/-- Left boundary value of `slValueDeriv` under `Assumption1` and `Assumption2`. -/
theorem slValueDeriv_left {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    slValueDeriv b σ h kPos kNeg α β θ α = -kPos α :=
  slValueDeriv_left_of_continuous h1 h2.continuous_h hab hθ

/-- Right boundary value of `slValueDeriv`: $w'(\beta, \theta) = k_-(\beta)$. -/
theorem slValueDeriv_right_of_continuous {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (hh : Continuous h) (hab : α < β) (hθ : 0 < θ) :
    slValueDeriv b σ h kPos kNeg α β θ β = kNeg β := by
  have hbc := slEigenfun_bc_right_of_continuous (kPos := kPos) (kNeg := kNeg) h1 hh hab hθ
  have hφ_pos : 0 < slEigenfun b σ h kPos kNeg α β θ β :=
    slEigenfun_pos_of_continuous h1 hh hab hθ β (right_mem_Icc.2 hab.le)
  rw [slValueDeriv_apply, hbc]
  field_simp [hθ.ne', hφ_pos.ne']

/-- Right boundary value of `slValueDeriv` under `Assumption1` and `Assumption2`. -/
theorem slValueDeriv_right {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    slValueDeriv b σ h kPos kNeg α β θ β = kNeg β :=
  slValueDeriv_right_of_continuous h1 h2.continuous_h hab hθ

/-- Pointwise differentiability and quotient derivative formula for `slValueDeriv` on `[α, β]`. -/
theorem hasDerivAt_slValueDeriv_of_continuous {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (hh : Continuous h) (hab : α < β) (hθ : 0 < θ)
    {x : ℝ} (hx : x ∈ Icc α β) :
    let φ := slEigenfun b σ h kPos kNeg α β θ
    HasDerivAt (slValueDeriv b σ h kPos kNeg α β θ)
      (deriv (deriv φ) x / (θ * φ x) - θ * slValueDeriv b σ h kPos kNeg α β θ x ^ 2) x := by
  intro φ
  have hφ_c2 : ContDiff ℝ 2 φ := contDiff_two_slEigenfun_of_continuous h1 hh hab hθ
  have hdφ_c1 : ContDiff ℝ 1 (deriv φ) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).1 hφ_c2).2.2
  have hnum : HasDerivAt (deriv φ) (deriv (deriv φ) x) x :=
    (hdφ_c1.differentiable one_ne_zero x).hasDerivAt
  have hden : HasDerivAt (fun y ↦ θ * φ y) (θ * deriv φ x) x :=
    (hφ_c2.differentiable two_ne_zero x).hasDerivAt.const_mul θ
  have hφ_pos : 0 < φ x := slEigenfun_pos_of_continuous h1 hh hab hθ x hx
  have hden_ne : θ * φ x ≠ 0 := mul_ne_zero hθ.ne' hφ_pos.ne'
  refine ((hnum.div hden hden_ne).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (slValueDeriv_apply b σ h kPos kNeg α β θ y).symm)
  rw [slValueDeriv_apply]
  dsimp only [φ]
  field_simp [hθ.ne', hφ_pos.ne']

/-- `C^2([α, β])` regularity of `slValueDeriv` when `h ∈ C¹(ℝ)`. -/
theorem slValueDeriv_contDiffOn_of_contDiff {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (hh : ContDiff ℝ 1 h) (hab : α < β) (hθ : 0 < θ) :
    ContDiffOn ℝ 2 (slValueDeriv b σ h kPos kNeg α β θ) (Icc α β) := by
  have hφ_c3 : ContDiff ℝ 3 (slEigenfun b σ h kPos kNeg α β θ) :=
    contDiff_three_slEigenfun_of_contDiff h1 hh hab hθ
  have hdφ_c2 : ContDiff ℝ 2 (deriv (slEigenfun b σ h kPos kNeg α β θ)) :=
    ((contDiff_succ_iff_deriv (n := (2 : ℕ∞ω))).1 hφ_c3).2.2
  have hden_c2 : ContDiff ℝ 2 (fun x ↦ θ * slEigenfun b σ h kPos kNeg α β θ x) :=
    contDiff_const.mul (hφ_c3.of_le (by norm_num))
  have hdiv := hdφ_c2.contDiffOn.div hden_c2.contDiffOn fun x hx ↦
    mul_ne_zero hθ.ne' (slEigenfun_pos_of_continuous h1 hh.continuous hab hθ x hx).ne'
  have heq : slValueDeriv b σ h kPos kNeg α β θ =
      fun x ↦ deriv (slEigenfun b σ h kPos kNeg α β θ) x /
        (θ * slEigenfun b σ h kPos kNeg α β θ x) := by
    ext x
    rw [slValueDeriv_apply]
  rwa [heq]

/-- `C^2([α, β])` regularity of `slValueDeriv` under `Assumption1` and `Assumption2`. -/
theorem slValueDeriv_contDiffOn {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    ContDiffOn ℝ 2 (slValueDeriv b σ h kPos kNeg α β θ) (Icc α β) :=
  slValueDeriv_contDiffOn_of_contDiff h1 h2.contDiff_h hab hθ

/-- `C^1([α, β])` regularity of `deriv (slValueDeriv ...)` under `Assumption1` and
`Assumption2`. -/
theorem contDiffOn_one_deriv_slValueDeriv {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    ContDiffOn ℝ 1 (deriv (slValueDeriv b σ h kPos kNeg α β θ)) (Icc α β) := by
  have hc2 := slValueDeriv_contDiffOn h1 h2 hab hθ
  have huniq := uniqueDiffOn_Icc hab
  have hd1 := ((contDiffOn_succ_iff_derivWithin (n := (1 : ℕ∞ω)) huniq).1 hc2).2.2
  refine hd1.congr fun x hx ↦ ?_
  have hda := hasDerivAt_slValueDeriv_of_continuous (kPos := kPos) (kNeg := kNeg)
    h1 h2.continuous_h hab hθ hx
  exact (hda.deriv ▸ hda.hasDerivWithinAt.derivWithin (huniq x hx)).symm

/-- Riccati ODE (17) on `[α, β]` for `slValueDeriv` (under continuity of `h`):
$\frac{1}{2}\sigma^2(x)w''(x) + \frac{1}{2}\theta(\sigma(x)w'(x))^2 + b(x)w'(x) + h(x) - \uplambda
= 0$. -/
theorem slValueDeriv_riccati_of_continuous {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (hh : Continuous h) (hab : α < β) (hθ : 0 < θ)
    {x : ℝ} (hx : x ∈ Icc α β) :
    (1 / 2) * σ x ^ 2 * deriv (slValueDeriv b σ h kPos kNeg α β θ) x +
      (1 / 2) * θ * (σ x * slValueDeriv b σ h kPos kNeg α β θ x) ^ 2 +
      b x * slValueDeriv b σ h kPos kNeg α β θ x +
      h x - slEigenvalue b σ h kPos kNeg α β θ = 0 := by
  let φ := slEigenfun b σ h kPos kNeg α β θ
  let lam := slEigenvalue b σ h kPos kNeg α β θ
  have hd := (hasDerivAt_slValueDeriv_of_continuous (kPos := kPos) (kNeg := kNeg)
    h1 hh hab hθ hx).deriv
  have hode := slEigenfun_ode_on_Icc_of_continuous (kPos := kPos) (kNeg := kNeg)
    h1 hh hab hθ x hx
  have hφ_pos : 0 < φ x := slEigenfun_pos_of_continuous h1 hh hab hθ x hx
  rw [hd, slValueDeriv_apply]
  change (1 / 2) * σ x ^ 2 *
      (deriv (deriv φ) x / (θ * φ x) - θ * (deriv φ x / (θ * φ x)) ^ 2) +
      (1 / 2) * θ * (σ x * (deriv φ x / (θ * φ x))) ^ 2 +
      b x * (deriv φ x / (θ * φ x)) + h x - lam = 0
  have heq : (1 / 2) * σ x ^ 2 *
      (deriv (deriv φ) x / (θ * φ x) - θ * (deriv φ x / (θ * φ x)) ^ 2) +
      (1 / 2) * θ * (σ x * (deriv φ x / (θ * φ x))) ^ 2 +
      b x * (deriv φ x / (θ * φ x)) + h x - lam =
      ((1 / 2) * σ x ^ 2 * deriv (deriv φ) x + b x * deriv φ x + θ * (h x - lam) * φ x) /
        (θ * φ x) := by
    field_simp [hθ.ne', hφ_pos.ne']
    ring
  rw [heq, hode, zero_div]

/-- Riccati ODE (17) on `[α, β]` for `slValueDeriv` under `Assumption1` and `Assumption2`. -/
theorem slValueDeriv_riccati {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ)
    {x : ℝ} (hx : x ∈ Icc α β) :
    (1 / 2) * σ x ^ 2 * deriv (slValueDeriv b σ h kPos kNeg α β θ) x +
      (1 / 2) * θ * (σ x * slValueDeriv b σ h kPos kNeg α β θ x) ^ 2 +
      b x * slValueDeriv b σ h kPos kNeg α β θ x +
      h x - slEigenvalue b σ h kPos kNeg α β θ = 0 :=
  slValueDeriv_riccati_of_continuous h1 h2.continuous_h hab hθ hx

/-- Whenever $w'(x) = -k_+(x)$ at $x \in [\alpha, \beta]$, the second-derivative gap equals
$w''(x) + k_+'(x) = \frac{2}{\sigma^2(x)} (\uplambda - H_-(x, \theta))$. -/
theorem slValueDeriv_deriv_add_deriv_kPos_of_eq {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (hh : Continuous h) (hab : α < β) (hθ : 0 < θ)
    {x : ℝ} (hx : x ∈ Icc α β) (hw : slValueDeriv b σ h kPos kNeg α β θ x = -kPos x) :
    deriv (slValueDeriv b σ h kPos kNeg α β θ) x + deriv kPos x =
      (2 / σ x ^ 2) * (slEigenvalue b σ h kPos kNeg α β θ - HMinus b σ h kPos x θ) := by
  have hric := slValueDeriv_riccati_of_continuous (kPos := kPos) (kNeg := kNeg) h1 hh hab hθ hx
  rw [hw] at hric
  rw [HMinus_apply]
  have hσ : σ x ≠ 0 := h1.diff_ne_zero x
  field_simp [hσ]
  linarith

/-- Whenever $w'(x) = k_-(x)$ at $x \in [\alpha, \beta]$, the second-derivative gap equals
$w''(x) - k_-'(x) = \frac{2}{\sigma^2(x)} (\uplambda - H_+(x, \theta))$. -/
theorem slValueDeriv_deriv_sub_deriv_kNeg_of_eq {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (hh : Continuous h) (hab : α < β) (hθ : 0 < θ)
    {x : ℝ} (hx : x ∈ Icc α β) (hw : slValueDeriv b σ h kPos kNeg α β θ x = kNeg x) :
    deriv (slValueDeriv b σ h kPos kNeg α β θ) x - deriv kNeg x =
      (2 / σ x ^ 2) * (slEigenvalue b σ h kPos kNeg α β θ - HPlus b σ h kNeg x θ) := by
  have hric := slValueDeriv_riccati_of_continuous (kPos := kPos) (kNeg := kNeg) h1 hh hab hθ hx
  rw [hw] at hric
  rw [HPlus_apply]
  have hσ : σ x ≠ 0 := h1.diff_ne_zero x
  field_simp [hσ]
  linarith

/-- Left boundary second-derivative identity:
$w''(\alpha) + k_+'(\alpha) = \frac{2}{\sigma^2(\alpha)} (\uplambda - H_-(\alpha, \theta))$. -/
theorem slValueDeriv_deriv_left_eq {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    deriv (slValueDeriv b σ h kPos kNeg α β θ) α + deriv kPos α =
      (2 / σ α ^ 2) * (slEigenvalue b σ h kPos kNeg α β θ - HMinus b σ h kPos α θ) :=
  slValueDeriv_deriv_add_deriv_kPos_of_eq h1 h2.continuous_h hab hθ (left_mem_Icc.2 hab.le)
    (slValueDeriv_left h1 h2 hab hθ)

/-- Right boundary second-derivative identity:
$w''(\beta) - k_-'(\beta) = \frac{2}{\sigma^2(\beta)} (\uplambda - H_+(\beta, \theta))$. -/
theorem slValueDeriv_deriv_right_eq {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    deriv (slValueDeriv b σ h kPos kNeg α β θ) β - deriv kNeg β =
      (2 / σ β ^ 2) * (slEigenvalue b σ h kPos kNeg α β θ - HPlus b σ h kNeg β θ) :=
  slValueDeriv_deriv_sub_deriv_kNeg_of_eq h1 h2.continuous_h hab hθ (right_mem_Icc.2 hab.le)
    (slValueDeriv_right h1 h2 hab hθ)

/-- Left smooth pasting of the second derivative when $\uplambda(\alpha, \beta, \theta) =
H_-(\alpha, \theta)$ (eq. (19)). -/
theorem slValueDeriv_deriv_left {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ)
    (hlam : slEigenvalue b σ h kPos kNeg α β θ = HMinus b σ h kPos α θ) :
    deriv (slValueDeriv b σ h kPos kNeg α β θ) α = -deriv kPos α := by
  have heq := slValueDeriv_deriv_left_eq h1 h2 hab hθ
  rw [hlam, sub_self, mul_zero] at heq
  linarith

/-- Right smooth pasting of the second derivative when $\uplambda(\alpha, \beta, \theta) =
H_+(\beta, \theta)$ (eq. (20)). -/
theorem slValueDeriv_deriv_right {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ)
    (hlam : slEigenvalue b σ h kPos kNeg α β θ = HPlus b σ h kNeg β θ) :
    deriv (slValueDeriv b σ h kPos kNeg α β θ) β = deriv kNeg β := by
  have heq := slValueDeriv_deriv_right_eq h1 h2 hab hθ
  rw [hlam, sub_self, mul_zero] at heq
  linarith

end PrincipalEigenpair

/-! ### 3. Joint $C^1$ Regularity and Derivative Identities (Lemma 1) -/

section Lemma1

private lemma tendstoUniformlyOn_slope_zero {θ₀ : ℝ} (s : Set ℝ) :
    TendstoUniformlyOn (fun t _ : ℝ ↦ (0 : ℝ) / (t - θ₀)) (fun _ ↦ 0) (𝓝[≠] θ₀) s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine Eventually.of_forall fun t x _ ↦ ?_
  simpa only [zero_div, dist_self] using hε

private lemma tendstoUniformlyOn_slope_linear (g : ℝ → ℝ) (θ₀ : ℝ) (s : Set ℝ) :
    TendstoUniformlyOn (fun t x : ℝ ↦ (t * g x - θ₀ * g x) / (t - θ₀)) g (𝓝[≠] θ₀) s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ θ₀) x _
  have hsub : t - θ₀ ≠ 0 := sub_ne_zero.2 ht
  have heq : (t * g x - θ₀ * g x) / (t - θ₀) = g x := by
    field_simp [hsub]
  simpa only [heq, dist_self] using hε

/-- Joint $C^1$ regularity of $(\alpha, \beta, \theta) \mapsto \uplambda(\alpha, \beta, \theta)$
on $\{(\alpha, \beta, \theta) : \alpha < \beta \land \theta > 0\}$ under minimal continuity/$C^1$
hypotheses. -/
theorem slEigenvalue_contDiffOn_of_continuous {b σ h kPos kNeg : ℝ → ℝ}
    (h1 : Assumption1 b σ) (hh : Continuous h) (hkPos : ContDiff ℝ 1 kPos)
    (hkNeg : ContDiff ℝ 1 kNeg) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ slEigenvalue b σ h kPos kNeg q.1 q.2.1 q.2.2)
      {q : ℝ × ℝ × ℝ | q.1 < q.2.1 ∧ 0 < q.2.2} := by
  have heq : (fun q : ℝ × ℝ × ℝ ↦ slEigenvalue b σ h kPos kNeg q.1 q.2.1 q.2.2) =
      fun q : ℝ × ℝ × ℝ ↦ ODE.robinPrincipalEigenvalue (scaleDensity b σ)
        (slPotential b σ h q.2.2) (slWeight b σ q.2.2) q.1 q.2.1
        (slKappaLeft b σ kPos q.2.2 q.1) (slKappaRight b σ kNeg q.2.2 q.2.1) := by
    ext q
    rw [slEigenvalue_apply]
  rw [heq]
  have hsd_c1 := contDiff_one_scaleDensity h1
  have hsd_cont := hsd_c1.continuous
  refine ODE.contDiffOn_robinPrincipalEigenvalue_prod (U := Ioi (0 : ℝ)) isOpen_Ioi
    (p := fun _ ↦ scaleDensity b σ) (r := slPotential b σ h) (w := slWeight b σ)
    (dp := fun _ _ ↦ 0) (dr := fun _ ↦ slPotentialDeriv b σ h)
    (dw := fun _ ↦ slWeightDeriv b σ)
    (κa := fun q ↦ slKappaLeft b σ kPos q.2.2 q.1)
    (κb := fun q ↦ slKappaRight b σ kNeg q.2.2 q.2.1)
    (hsd_cont.comp continuous_snd).continuousOn
    (continuous_slPotential_prod h1 hh).continuousOn
    (continuous_slWeight_prod h1).continuousOn
    (fun _ _ ↦ hsd_c1)
    (fun _ _ x ↦ scaleDensity_pos b σ x)
    (fun θ hθ x ↦ slWeight_pos h1 hθ x)
    continuousOn_const
    (continuous_slPotentialDeriv_prod h1 hh).continuousOn
    (continuous_slWeightDeriv_prod h1).continuousOn
    (fun θ _ x ↦ hasDerivAt_const θ (scaleDensity b σ x))
    (fun θ _ x ↦ hasDerivAt_slPotential_theta b σ h θ x)
    (fun θ _ x ↦ hasDerivAt_slWeight_theta b σ θ x)
    (contDiff_one_slKappaLeft_prod h1 hkPos).contDiffOn
    (contDiff_one_slKappaRight_prod h1 hkNeg).contDiffOn

/-- Lemma 1 (first claim): $(\alpha, \beta, \theta) \mapsto \uplambda(\alpha, \beta, \theta)$ is
$C^1$ on $\{(\alpha, \beta, \theta) : \alpha < \beta \land \theta > 0\}$. -/
theorem slEigenvalue_contDiffOn {b σ h kPos kNeg : ℝ → ℝ}
    (h1 : Assumption1 b σ) (hh : ContDiff ℝ 1 h) (hkPos : ContDiff ℝ 2 kPos)
    (hkNeg : ContDiff ℝ 2 kNeg) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ slEigenvalue b σ h kPos kNeg q.1 q.2.1 q.2.2)
      {q : ℝ × ℝ × ℝ | q.1 < q.2.1 ∧ 0 < q.2.2} :=
  slEigenvalue_contDiffOn_of_continuous h1 hh.continuous (hkPos.of_le one_le_two)
    (hkNeg.of_le one_le_two)

/-- Joint $C^1$ regularity of `slEigenvalue` under `Assumption1` and `Assumption2`. -/
theorem Assumption2.slEigenvalue_contDiffOn {b σ h kPos kNeg : ℝ → ℝ}
    (h2 : Assumption2 b σ h kPos kNeg) (h1 : Assumption1 b σ) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ slEigenvalue b σ h kPos kNeg q.1 q.2.1 q.2.2)
      {q : ℝ × ℝ × ℝ | q.1 < q.2.1 ∧ 0 < q.2.2} :=
  _root_.Papers.arxiv_2509_09835.slEigenvalue_contDiffOn h1 h2.contDiff_h
    h2.contDiff_kPos h2.contDiff_kNeg

/-- Joint continuity of $(\alpha, \beta, \theta) \mapsto \uplambda(\alpha, \beta, \theta)$ on
$\{(\alpha, \beta, \theta) : \alpha < \beta \land \theta > 0\}$. -/
theorem slEigenvalue_continuousOn {b σ h kPos kNeg : ℝ → ℝ}
    (h1 : Assumption1 b σ) (hh : ContDiff ℝ 1 h) (hkPos : ContDiff ℝ 2 kPos)
    (hkNeg : ContDiff ℝ 2 kNeg) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ slEigenvalue b σ h kPos kNeg q.1 q.2.1 q.2.2)
      {q : ℝ × ℝ × ℝ | q.1 < q.2.1 ∧ 0 < q.2.2} :=
  (slEigenvalue_contDiffOn h1 hh hkPos hkNeg).continuousOn

/-- Joint continuity of `slEigenvalue` under `Assumption1` and `Assumption2`. -/
theorem Assumption2.slEigenvalue_continuousOn {b σ h kPos kNeg : ℝ → ℝ}
    (h2 : Assumption2 b σ h kPos kNeg) (h1 : Assumption1 b σ) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ slEigenvalue b σ h kPos kNeg q.1 q.2.1 q.2.2)
      {q : ℝ × ℝ × ℝ | q.1 < q.2.1 ∧ 0 < q.2.2} :=
  (h2.slEigenvalue_contDiffOn h1).continuousOn

/-- Eq. (29) under minimal regularity hypotheses. -/
theorem hasDerivAt_slEigenvalue_left_of_reg {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (hh : Continuous h) (hkPos : DifferentiableAt ℝ kPos α)
    (hab : α < β) (hθ : 0 < θ) :
    HasDerivAt (fun a ↦ slEigenvalue b σ h kPos kNeg a β θ)
      ((2 * θ * scaleDensity b σ α / σ α ^ 2) *
        slEigenfun b σ h kPos kNeg α β θ α ^ 2 *
        (slEigenvalue b σ h kPos kNeg α β θ - HMinus b σ h kPos α θ)) α := by
  have hderiv := ODE.hasDerivAt_robinPrincipalEigenvalue_left (p := scaleDensity b σ)
    (r := slPotential b σ h θ) (w := slWeight b σ θ) (κa := slKappaLeft b σ kPos θ)
    (A := α - 1) (a₀ := α) (b := β)
    (κa' := θ * scaleDensity b σ α * (deriv kPos α + (2 * b α / σ α ^ 2) * kPos α))
    (κb := slKappaRight b σ kNeg θ β)
    (sub_one_lt α) hab (contDiff_one_scaleDensity h1) (scaleDensity_pos b σ)
    (continuous_slPotential h1 hh θ).continuousOn
    (contDiff_one_slWeight h1 θ).continuous.continuousOn
    (fun x _ ↦ slWeight_pos h1 hθ x)
    (hasDerivAt_slKappaLeft_arg h1 hkPos)
  refine hderiv.congr_deriv ?_
  rw [slEigenvalue_apply, slEigenfun_apply, slKappaLeft_apply, slPotential_apply,
    slWeight_apply, HMinus_apply]
  have hq : scaleDensity b σ α ≠ 0 := scaleDensity_ne_zero b σ α
  have hσ : σ α ≠ 0 := h1.diff_ne_zero α
  field_simp [hq, hσ]
  ring

/-- Lemma 1, eq. (29): left-endpoint partial derivative of $\uplambda$
under `Assumption1` and `Assumption2`. -/
theorem hasDerivAt_slEigenvalue_left {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    HasDerivAt (fun a ↦ slEigenvalue b σ h kPos kNeg a β θ)
      ((2 * θ * scaleDensity b σ α / σ α ^ 2) *
        slEigenfun b σ h kPos kNeg α β θ α ^ 2 *
        (slEigenvalue b σ h kPos kNeg α β θ - HMinus b σ h kPos α θ)) α :=
  hasDerivAt_slEigenvalue_left_of_reg h1 h2.continuous_h
    (h2.contDiff_kPos.differentiable two_ne_zero α) hab hθ

/-- Eq. (30) under minimal regularity hypotheses. -/
theorem hasDerivAt_slEigenvalue_right_of_reg {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (hh : Continuous h) (hkNeg : DifferentiableAt ℝ kNeg β)
    (hab : α < β) (hθ : 0 < θ) :
    HasDerivAt (fun b' ↦ slEigenvalue b σ h kPos kNeg α b' θ)
      (-(2 * θ * scaleDensity b σ β / σ β ^ 2 *
        slEigenfun b σ h kPos kNeg α β θ β ^ 2 *
        (slEigenvalue b σ h kPos kNeg α β θ - HPlus b σ h kNeg β θ))) β := by
  have hderiv := ODE.hasDerivAt_robinPrincipalEigenvalue_right (p := scaleDensity b σ)
    (r := slPotential b σ h θ) (w := slWeight b σ θ) (κb := slKappaRight b σ kNeg θ)
    (a := α) (b₀ := β) (B := β + 1) (κa := slKappaLeft b σ kPos θ α)
    (κb' := θ * scaleDensity b σ β * (deriv kNeg β + (2 * b β / σ β ^ 2) * kNeg β))
    hab (lt_add_one β) (contDiff_one_scaleDensity h1) (scaleDensity_pos b σ)
    (continuous_slPotential h1 hh θ).continuousOn
    (contDiff_one_slWeight h1 θ).continuous.continuousOn
    (fun x _ ↦ slWeight_pos h1 hθ x)
    (hasDerivAt_slKappaRight_arg h1 hkNeg)
  refine hderiv.congr_deriv ?_
  rw [slEigenvalue_apply, slEigenfun_apply, slKappaRight_apply, slPotential_apply,
    slWeight_apply, HPlus_apply]
  have hq : scaleDensity b σ β ≠ 0 := scaleDensity_ne_zero b σ β
  have hσ : σ β ≠ 0 := h1.diff_ne_zero β
  field_simp [hq, hσ]
  ring

/-- Lemma 1, eq. (30): right-endpoint partial derivative of $\uplambda$
under `Assumption1` and `Assumption2`. -/
theorem hasDerivAt_slEigenvalue_right {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    HasDerivAt (fun b' ↦ slEigenvalue b σ h kPos kNeg α b' θ)
      (-(2 * θ * scaleDensity b σ β / σ β ^ 2 *
        slEigenfun b σ h kPos kNeg α β θ β ^ 2 *
        (slEigenvalue b σ h kPos kNeg α β θ - HPlus b σ h kNeg β θ))) β :=
  hasDerivAt_slEigenvalue_right_of_reg h1 h2.continuous_h
    (h2.contDiff_kNeg.differentiable two_ne_zero β) hab hθ

/-- Eq. (31) under continuity of `h`. -/
theorem hasDerivAt_slEigenvalue_theta_of_continuous {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (hh : Continuous h) (hab : α < β) (hθ : 0 < θ) :
    HasDerivAt (fun t ↦ slEigenvalue b σ h kPos kNeg α β t)
      ((1 / θ) * ∫ y in α..β,
        scaleDensity b σ y * deriv (slEigenfun b σ h kPos kNeg α β θ) y ^ 2) θ := by
  have hp_slope :
      TendstoUniformlyOn
        (fun t x ↦ (scaleDensity b σ x - scaleDensity b σ x) / (t - θ))
        (fun _ ↦ 0) (𝓝[≠] θ) (Icc α β) := by
    simpa only [sub_self] using tendstoUniformlyOn_slope_zero (θ₀ := θ) (Icc α β)
  have hr_slope :
      TendstoUniformlyOn
        (fun t x ↦ (slPotential b σ h t x - slPotential b σ h θ x) / (t - θ))
        (slPotentialDeriv b σ h) (𝓝[≠] θ) (Icc α β) := by
    have heq : (fun t x ↦ (slPotential b σ h t x - slPotential b σ h θ x) / (t - θ)) =
        fun t x ↦ (t * slPotentialDeriv b σ h x - θ * slPotentialDeriv b σ h x) / (t - θ) := by
      ext t x
      simp only [slPotential_apply, slPotentialDeriv_apply]
      ring
    rw [heq]
    exact tendstoUniformlyOn_slope_linear (slPotentialDeriv b σ h) θ (Icc α β)
  have hw_slope :
      TendstoUniformlyOn
        (fun t x ↦ (slWeight b σ t x - slWeight b σ θ x) / (t - θ))
        (slWeightDeriv b σ) (𝓝[≠] θ) (Icc α β) := by
    have heq : (fun t x ↦ (slWeight b σ t x - slWeight b σ θ x) / (t - θ)) =
        fun t x ↦ (t * slWeightDeriv b σ x - θ * slWeightDeriv b σ x) / (t - θ) := by
      ext t x
      simp only [slWeight_apply, slWeightDeriv_apply]
      ring
    rw [heq]
    exact tendstoUniformlyOn_slope_linear (slWeightDeriv b σ) θ (Icc α β)
  have hderiv := ODE.hasDerivAt_robinPrincipalEigenvalue_param
    (p := fun _ ↦ scaleDensity b σ) (r := slPotential b σ h) (w := slWeight b σ)
    (κa := fun t ↦ slKappaLeft b σ kPos t α) (κb := fun t ↦ slKappaRight b σ kNeg t β)
    (dp := fun _ ↦ 0) (dr := slPotentialDeriv b σ h) (dw := slWeightDeriv b σ)
    (a := α) (b := β) (θ₀ := θ)
    (dκa := scaleDensity b σ α * kPos α) (dκb := scaleDensity b σ β * kNeg β)
    hab (contDiff_one_scaleDensity h1) (scaleDensity_pos b σ)
    (continuous_slPotential h1 hh θ).continuousOn
    (contDiff_one_slWeight h1 θ).continuous.continuousOn
    (fun x _ ↦ slWeight_pos h1 hθ x)
    (Eventually.of_forall fun _ ↦ (contDiff_one_scaleDensity h1).contDiffOn)
    (Eventually.of_forall fun t ↦ (continuous_slPotential h1 hh t).continuousOn)
    (Eventually.of_forall fun t ↦ (contDiff_one_slWeight h1 t).continuous.continuousOn)
    continuousOn_const
    (continuous_slPotentialDeriv h1 hh).continuousOn
    (continuous_slWeightDeriv h1).continuousOn
    hp_slope hr_slope hw_slope
    (hasDerivAt_slKappaLeft_theta b σ kPos θ α)
    (hasDerivAt_slKappaRight_theta b σ kNeg θ β)
  refine hderiv.congr_deriv ?_
  let φ := slEigenfun b σ h kPos kNeg α β θ
  let lam := slEigenvalue b σ h kPos kNeg α β θ
  have hφ_c2 : ContDiff ℝ 2 φ := contDiff_two_slEigenfun_of_continuous h1 hh hab hθ
  have hφ_cont : ContinuousOn φ (Icc α β) := hφ_c2.continuous.continuousOn
  have hdr_int : IntervalIntegrable (fun x ↦ slPotentialDeriv b σ h x * φ x ^ 2) volume α β :=
    ((continuous_slPotentialDeriv h1 hh).continuousOn.mul
      (hφ_cont.pow 2)).intervalIntegrable_of_Icc hab.le
  have hdw_int : IntervalIntegrable (fun x ↦ lam * slWeightDeriv b σ x * φ x ^ 2) volume α β :=
    ((continuousOn_const.mul (continuous_slWeightDeriv h1).continuousOn).mul
      (hφ_cont.pow 2)).intervalIntegrable_of_Icc hab.le
  have hzero_int :
      (∫ x in α..β,
        (slPotentialDeriv b σ h x * φ x ^ 2 - (0 : ℝ) * deriv φ x ^ 2 -
          lam * slWeightDeriv b σ x * φ x ^ 2)) =
        (∫ x in α..β, slPotentialDeriv b σ h x * φ x ^ 2) -
          ∫ x in α..β, lam * slWeightDeriv b σ x * φ x ^ 2 := by
    have heq : (fun x ↦
        slPotentialDeriv b σ h x * φ x ^ 2 - (0 : ℝ) * deriv φ x ^ 2 -
          lam * slWeightDeriv b σ x * φ x ^ 2) =
        fun x ↦ slPotentialDeriv b σ h x * φ x ^ 2 - lam * slWeightDeriv b σ x * φ x ^ 2 := by
      ext x
      ring
    rw [heq, intervalIntegral.integral_sub hdr_int hdw_int]
  change (scaleDensity b σ α * kPos α) * φ α ^ 2 + (scaleDensity b σ β * kNeg β) * φ β ^ 2 +
      ∫ x in α..β,
        (slPotentialDeriv b σ h x * φ x ^ 2 - (0 : ℝ) * deriv φ x ^ 2 -
          lam * slWeightDeriv b σ x * φ x ^ 2) =
      (1 / θ) * ∫ y in α..β, scaleDensity b σ y * deriv φ y ^ 2
  rw [hzero_int]
  have hdφ_c1 : ContDiff ℝ 1 (deriv φ) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).1 hφ_c2).2.2
  have hdφ_cont : ContinuousOn (deriv φ) (Icc α β) := hdφ_c1.continuous.continuousOn
  have hq_cont : ContinuousOn (scaleDensity b σ) (Icc α β) :=
    (continuous_scaleDensity h1).continuousOn
  have hgrad_int : IntervalIntegrable (fun y ↦ scaleDensity b σ y * deriv φ y ^ 2) volume α β :=
    (hq_cont.mul (hdφ_cont.pow 2)).intervalIntegrable_of_Icc hab.le
  have hnorm := slEigenfun_norm_eq_one_of_continuous (kPos := kPos) (kNeg := kNeg) h1 hh hab hθ
  have hray := slEigenvalue_eq_rayleigh_of_continuous (kPos := kPos) (kNeg := kNeg) h1 hh hab hθ
  have hmul_r :
      θ * (∫ x in α..β, slPotentialDeriv b σ h x * φ x ^ 2) =
        ∫ x in α..β, scaleDensity b σ x * ((2 * θ * h x / σ x ^ 2) * φ x ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [slPotentialDeriv_apply]
    ring
  have hmul_w :
      θ * (∫ x in α..β, lam * slWeightDeriv b σ x * φ x ^ 2) = lam := by
    rw [← intervalIntegral.integral_const_mul]
    have heq : (∫ x in α..β, θ * (lam * slWeightDeriv b σ x * φ x ^ 2)) =
        lam * ∫ x in α..β, (2 * θ * scaleDensity b σ x / σ x ^ 2) * φ x ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [slWeightDeriv_apply]
      ring
    rw [heq, hnorm, mul_one]
  have hpot_int :
      IntervalIntegrable
        (fun y ↦ scaleDensity b σ y * ((2 * θ * h y / σ y ^ 2) * φ y ^ 2)) volume α β := by
    have hcoeff : Continuous (fun y ↦ 2 * θ * h y / σ y ^ 2) :=
      (continuous_const.mul hh).div (h1.continuous_diff.pow 2) h1.sq_diff_ne_zero
    exact ((hq_cont.mul (hcoeff.continuousOn.mul (hφ_cont.pow 2)))).intervalIntegrable_of_Icc
      hab.le
  have hray_split :
      (∫ y in α..β, scaleDensity b σ y * ((2 * θ * h y / σ y ^ 2) * φ y ^ 2 - deriv φ y ^ 2)) =
        (∫ y in α..β, scaleDensity b σ y * ((2 * θ * h y / σ y ^ 2) * φ y ^ 2)) -
          ∫ y in α..β, scaleDensity b σ y * deriv φ y ^ 2 := by
    have heq : (fun y ↦
        scaleDensity b σ y * ((2 * θ * h y / σ y ^ 2) * φ y ^ 2 - deriv φ y ^ 2)) =
        fun y ↦ scaleDensity b σ y * ((2 * θ * h y / σ y ^ 2) * φ y ^ 2) -
          scaleDensity b σ y * deriv φ y ^ 2 := by
      ext y
      ring
    rw [heq, intervalIntegral.integral_sub hpot_int hgrad_int]
  have htheta_lhs :
      θ * ((scaleDensity b σ α * kPos α) * φ α ^ 2 + (scaleDensity b σ β * kNeg β) * φ β ^ 2 +
        ((∫ x in α..β, slPotentialDeriv b σ h x * φ x ^ 2) -
          ∫ x in α..β, lam * slWeightDeriv b σ x * φ x ^ 2)) =
        ∫ y in α..β, scaleDensity b σ y * deriv φ y ^ 2 := by
    rw [mul_add, mul_sub, hmul_r, hmul_w]
    dsimp only [lam] at hray ⊢
    rw [hray, hray_split]
    ring
  rw [← htheta_lhs]
  field_simp [hθ.ne']

/-- Lemma 1, eq. (31): $\theta$-derivative of $\uplambda$ under
`Assumption1` and `Assumption2`. -/
theorem hasDerivAt_slEigenvalue_theta {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    HasDerivAt (fun t ↦ slEigenvalue b σ h kPos kNeg α β t)
      ((1 / θ) * ∫ y in α..β,
        scaleDensity b σ y * deriv (slEigenfun b σ h kPos kNeg α β θ) y ^ 2) θ :=
  hasDerivAt_slEigenvalue_theta_of_continuous h1 h2.continuous_h hab hθ

private lemma integral_pos_of_nonneg_continuousOn {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_nn : ∀ x ∈ Icc a b, 0 ≤ g x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b) (hx₀_pos : 0 < g x₀) :
    0 < ∫ x in a..b, g x := by
  obtain ⟨ε, _, hε⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1
      ((hg_cont x₀ hx₀).eventually (Ioi_mem_nhds (half_lt_self hx₀_pos))))
  let c : ℝ := max a (x₀ - ε / 2)
  let d : ℝ := min b (x₀ + ε / 2)
  have hcd : c < d :=
    max_lt (lt_min hab (by linarith [hx₀.1])) (lt_min (by linarith [hx₀.2]) (by linarith))
  have hc_ge : a ≤ c := le_max_left _ _
  have hd_le : d ≤ b := min_le_left _ _
  have hsub_ge : ∀ s ∈ Icc c d, g x₀ / 2 ≤ g s := fun s hs ↦ by
    have hdist : dist s x₀ < ε := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1, le_max_right a (x₀ - ε / 2)],
        by linarith [hs.2, min_le_right b (x₀ + ε / 2)]⟩
    exact (hε hdist ⟨hc_ge.trans hs.1, hs.2.trans hd_le⟩).le
  have hi1 : IntervalIntegrable g volume a c :=
    (hg_cont.mono (Icc_subset_Icc_right (hcd.le.trans hd_le))).intervalIntegrable_of_Icc hc_ge
  have hi2 : IntervalIntegrable g volume c d :=
    (hg_cont.mono (Icc_subset_Icc hc_ge hd_le)).intervalIntegrable_of_Icc hcd.le
  have hi3 : IntervalIntegrable g volume d b :=
    (hg_cont.mono (Icc_subset_Icc_left (hc_ge.trans hcd.le))).intervalIntegrable_of_Icc hd_le
  have hpos_cd : 0 < ∫ s in c..d, g s := by
    have hle := intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const hi2 hsub_ge
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact (mul_pos (sub_pos.2 hcd) (half_pos hx₀_pos)).trans_le hle
  have hnn1 : 0 ≤ ∫ s in a..c, g s :=
    intervalIntegral.integral_nonneg hc_ge fun s hs ↦
      hg_nn s ⟨hs.1, hs.2.trans (hcd.le.trans hd_le)⟩
  have hnn3 : 0 ≤ ∫ s in d..b, g s :=
    intervalIntegral.integral_nonneg hd_le fun s hs ↦
      hg_nn s ⟨(hc_ge.trans hcd.le).trans hs.1, hs.2⟩
  have hsum : (∫ s in a..c, g s) + (∫ s in c..d, g s) + ∫ s in d..b, g s = ∫ s in a..b, g s := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  linarith

/-- Positivity of the $\theta$-derivative expression in eq. (31) whenever $k_+(\alpha) \neq 0$. -/
theorem slEigenvalue_theta_deriv_pos_of_ne_zero {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (hh : Continuous h) (hk : kPos α ≠ 0) (hab : α < β) (hθ : 0 < θ) :
    0 < (1 / θ) * ∫ y in α..β,
      scaleDensity b σ y * deriv (slEigenfun b σ h kPos kNeg α β θ) y ^ 2 := by
  let φ := slEigenfun b σ h kPos kNeg α β θ
  have hφ_c2 : ContDiff ℝ 2 φ := contDiff_two_slEigenfun_of_continuous h1 hh hab hθ
  have hdφ_c1 : ContDiff ℝ 1 (deriv φ) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).1 hφ_c2).2.2
  let g : ℝ → ℝ := fun y ↦ scaleDensity b σ y * deriv φ y ^ 2
  have hg_cont : ContinuousOn g (Icc α β) :=
    ((continuous_scaleDensity h1).mul (hdφ_c1.continuous.pow 2)).continuousOn
  have hg_nn : ∀ y ∈ Icc α β, 0 ≤ g y := fun y _ ↦
    mul_nonneg (scaleDensity_pos b σ y).le (sq_nonneg _)
  have hbc : deriv φ α = -θ * kPos α * φ α :=
    slEigenfun_bc_left_of_continuous (kPos := kPos) (kNeg := kNeg) h1 hh hab hθ
  have hφ_pos : 0 < φ α :=
    slEigenfun_pos_of_continuous h1 hh hab hθ α (left_mem_Icc.2 hab.le)
  have hdφ_ne : deriv φ α ≠ 0 := by
    rw [hbc]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hθ.ne') hk) hφ_pos.ne'
  have hg_pos : 0 < g α :=
    mul_pos (scaleDensity_pos b σ α) (sq_pos_of_ne_zero hdφ_ne)
  have hint_pos : 0 < ∫ y in α..β, g y :=
    integral_pos_of_nonneg_continuousOn hab hg_cont hg_nn (left_mem_Icc.2 hab.le) hg_pos
  exact mul_pos (one_div_pos.2 hθ) hint_pos

/-- Lemma 1, eq. (31): strict positivity of $\uplambda_\theta(\alpha, \beta, \theta)$ under
`Assumption1` and `Assumption2`. -/
theorem slEigenvalue_theta_deriv_pos {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    0 < (1 / θ) * ∫ y in α..β,
      scaleDensity b σ y * deriv (slEigenfun b σ h kPos kNeg α β θ) y ^ 2 :=
  slEigenvalue_theta_deriv_pos_of_ne_zero h1 h2.continuous_h (h2.kPos_pos α).ne' hab hθ

/-- Strict positivity of `deriv (fun t ↦ slEigenvalue b σ h kPos kNeg α β t) θ` under
`Assumption1` and `Assumption2`. -/
theorem deriv_slEigenvalue_theta_pos {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    0 < deriv (fun t ↦ slEigenvalue b σ h kPos kNeg α β t) θ := by
  rw [(hasDerivAt_slEigenvalue_theta h1 h2 hab hθ).deriv]
  exact slEigenvalue_theta_deriv_pos h1 h2 hab hθ

end Lemma1

/-! ### 4. Example 3 Non-Vacuity Witness -/

section Witness

private lemma example3_assumption2 {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    Assumption2 (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun x ↦ c * x ^ 2)
      (fun _ ↦ K) (fun _ ↦ K) := by
  have hh : ContDiff ℝ 1 (fun x : ℝ ↦ c * x ^ 2) := contDiff_const.mul (contDiff_id.pow 2)
  rw [assumption2_iff]
  refine ⟨hh, fun x ↦ mul_nonneg hc.le (sq_nonneg x), contDiff_const, contDiff_const,
    ⟨K + 1, by positivity, fun _ ↦ ⟨hK, lt_add_one K, hK, lt_add_one K⟩⟩, fun θ hθ ↦ ?_⟩
  have hH_eq : ∀ x : ℝ,
      HMinus (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun y ↦ c * y ^ 2)
        (fun _ ↦ K) x θ = (1 / 2 : ℝ) * θ * K ^ 2 + c * x ^ 2 := fun x ↦ by
    simp [HMinus_apply, deriv_const']
  have hHp_eq : ∀ x : ℝ,
      HPlus (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun y ↦ c * y ^ 2)
        (fun _ ↦ K) x θ = (1 / 2 : ℝ) * θ * K ^ 2 + c * x ^ 2 := fun x ↦ by
    simp [HPlus_apply, deriv_const']
  let q : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * θ * K ^ 2 + c * x ^ 2
  have hlim_aux : ∀ M : ℝ, ∃ N : ℝ, ∀ x : ℝ, N ≤ x ^ 2 → M ≤ q x :=
    fun M ↦ ⟨|M| / c + 1, fun x hx ↦ by
      have hcx : |M| + c ≤ c * x ^ 2 := by
        calc |M| + c = c * (|M| / c + 1) := by field_simp [hc.ne']
          _ ≤ c * x ^ 2 := mul_le_mul_of_nonneg_left hx hc.le
      dsimp only [q]
      nlinarith [le_abs_self M, sq_nonneg K]⟩
  have hlim_bot : Tendsto q atBot atTop := by
    refine Filter.tendsto_atTop.mpr fun M ↦ ?_
    obtain ⟨N, hN⟩ := hlim_aux M
    refine eventually_atBot.mpr ⟨-(|N| + 1), fun x hx ↦ hN x ?_⟩
    have h1 : |N| + 1 ≤ x ^ 2 := by nlinarith [abs_nonneg N]
    linarith [le_abs_self N]
  have hlim_top : Tendsto q atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun M ↦ ?_
    obtain ⟨N, hN⟩ := hlim_aux M
    refine eventually_atTop.mpr ⟨|N| + 1, fun x hx ↦ hN x ?_⟩
    have h1 : |N| + 1 ≤ x ^ 2 := by nlinarith [abs_nonneg N]
    linarith [le_abs_self N]
  have hanti : StrictAntiOn q (Iio 0) := fun x hx y hy hxy ↦ by
    have hsq : y ^ 2 < x ^ 2 := by nlinarith [mem_Iio.mp hx, mem_Iio.mp hy]
    dsimp only [q]; nlinarith
  have hmono : StrictMonoOn q (Ioi 0) := fun x hx y hy hxy ↦ by
    have hsq : x ^ 2 < y ^ 2 := by nlinarith [mem_Ioi.mp hx, mem_Ioi.mp hy]
    dsimp only [q]; nlinarith
  have hpos : ∀ x : ℝ, 0 < q x := fun x ↦ by
    dsimp only [q]
    have h1 : 0 < (1 / 2 : ℝ) * θ * K ^ 2 := by positivity
    have h2 : 0 ≤ c * x ^ 2 := mul_nonneg hc.le (sq_nonneg x)
    linarith
  have hsplit : IsHMinusSplit (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun x ↦ c * x ^ 2)
      (fun _ ↦ K) θ 0 0 := by
    rw [isHMinusSplit_iff]
    refine ⟨le_rfl, fun x hx y hy hxy ↦ ?_, fun x _ ↦ ?_, fun x hx ↦ ?_,
      fun x hx y hy hxy ↦ ?_, fun x _ ↦ ?_⟩
    · dsimp only; rw [hH_eq x, hH_eq y]; exact hanti hx hy hxy
    · rw [hH_eq x]; exact hpos x
    · exfalso; linarith [hx.1, hx.2]
    · dsimp only; rw [hH_eq x, hH_eq y]; exact hmono hx hy hxy
    · rw [hH_eq x]; exact hpos x
  have hsplitp : IsHPlusSplit (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun x ↦ c * x ^ 2)
      (fun _ ↦ K) θ 0 0 := by
    rw [isHPlusSplit_iff]
    refine ⟨le_rfl, fun x hx y hy hxy ↦ ?_, fun x _ ↦ ?_, fun x hx ↦ ?_,
      fun x hx y hy hxy ↦ ?_, fun x _ ↦ ?_⟩
    · dsimp only; rw [hHp_eq x, hHp_eq y]; exact hanti hx hy hxy
    · rw [hHp_eq x]; exact hpos x
    · exfalso; linarith [hx.1, hx.2]
    · dsimp only; rw [hHp_eq x, hHp_eq y]; exact hmono hx hy hxy
    · rw [hHp_eq x]; exact hpos x
  refine ⟨?_, ?_, ⟨0, 0, hsplit⟩, ⟨0, 0, hsplitp⟩⟩
  · simpa only [hH_eq] using hlim_bot
  · simpa only [hHp_eq] using hlim_top

/-- Non-vacuity witness on Example 3 ($b = 0$, $\sigma = 1$, $h(x) = c x^2$, $k_+ = k_- = K$):
joint satisfaction of `Assumption1` and `Assumption2`, `scaleDensity = 1`, `0 < slEigenvalue`,
eq. (31) `HasDerivAt`, and strict positivity of the $\theta$-derivative. -/
theorem example3_sl_witness {c K α β θ : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hab : α < β) (hθ : 0 < θ) :
    let b : ℝ → ℝ := fun _ ↦ 0
    let σ : ℝ → ℝ := fun _ ↦ 1
    let h : ℝ → ℝ := fun x ↦ c * x ^ 2
    let kPos : ℝ → ℝ := fun _ ↦ K
    let kNeg : ℝ → ℝ := fun _ ↦ K
    Assumption1 b σ ∧
      Assumption2 b σ h kPos kNeg ∧
      (∀ x : ℝ, scaleDensity b σ x = 1) ∧
      0 < slEigenvalue b σ h kPos kNeg α β θ ∧
      HasDerivAt (fun t ↦ slEigenvalue b σ h kPos kNeg α β t)
        ((1 / θ) * ∫ y in α..β,
          scaleDensity b σ y * deriv (slEigenfun b σ h kPos kNeg α β θ) y ^ 2) θ ∧
      0 < deriv (fun t ↦ slEigenvalue b σ h kPos kNeg α β t) θ := by
  intro b σ h kPos kNeg
  have h1 : Assumption1 b σ := assumption1_const one_ne_zero
  have h2 : Assumption2 b σ h kPos kNeg := example3_assumption2 hc hK
  refine ⟨h1, h2, fun x ↦ ?_, slEigenvalue_pos h1 h2 hab hθ,
    hasDerivAt_slEigenvalue_theta h1 h2 hab hθ,
    deriv_slEigenvalue_theta_pos h1 h2 hab hθ⟩
  simp [b, σ, scaleDensity_apply]

end Witness

end Papers.arxiv_2509_09835
