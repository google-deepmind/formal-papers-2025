module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongze Tan, Yuchen Li, "Improving DAPO from
   a Mixed-Policy Perspective", arXiv:2507.12931 (v3), https://arxiv.org/abs/2507.12931v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12931.Method1
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Method 1 Gradients: Log-Derivative Identities for Mixed-Policy Objectives

This module formalizes the first-order Fréchet-derivative, scalar-derivative, and Hilbert-space
gradient log-derivative identities of Section 3.1.1 ("Gradient Analysis and Convergence") in
Hongze Tan and Yuchen Li, *"Improving DAPO from a Mixed-Policy Perspective"*
(`arXiv:2507.12931v3`, `main.tex`, lines 119–133), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_12931.hasFDerivAt_shapingFun_ratio_eq_log_deriv`,
  `Papers.arxiv_2507_12931.hasDerivAt_shapingFun_ratio_eq_log_deriv`,
  `Papers.arxiv_2507_12931.fderiv_expected_offPolicy_eq`,
  `Papers.arxiv_2507_12931.hasGradientAt_shapingFun_ratio_eq_log_deriv`,
  `Papers.arxiv_2507_12931.gradient_expected_offPolicy_eq`: log-derivative chain rules and
  expected-gradient identities for the shaped off-policy objective.
* `Papers.arxiv_2507_12931.hasFDerivAt_ratio_eq_log_deriv`,
  `Papers.arxiv_2507_12931.fderiv_expected_onPolicy_eq`,
  `Papers.arxiv_2507_12931.hasGradientAt_ratio_eq_log_deriv`,
  `Papers.arxiv_2507_12931.gradient_expected_onPolicy_eq`,
  `Papers.arxiv_2507_12931.gradient_expected_onPolicy_clipped_eq_of_mem_Ioo`: log-derivative
  identities for the unclipped and trust-region clipped expected on-policy objectives.
* `Papers.arxiv_2507_12931.fderiv_mixedObjective1`,
  `Papers.arxiv_2507_12931.deriv_mixedObjective1`,
  `Papers.arxiv_2507_12931.gradient_mixedObjective1`,
  `Papers.arxiv_2507_12931.gradient_offPolicyObjective_eq`,
  `Papers.arxiv_2507_12931.gradient_onPolicyObjective_eq_of_mem_Ioo`: empirical batch gradient
  formulas and linearity of derivatives for `mixedObjective1`.

## Source correspondence

* Section 3.1.1 (`main.tex` lines 119–133): `hasFDerivAt_shapingFun_ratio_eq_log_deriv`,
  `hasDerivAt_shapingFun_ratio_eq_log_deriv`, `fderiv_expected_offPolicy_eq`,
  `hasFDerivAt_ratio_eq_log_deriv`, `fderiv_expected_onPolicy_eq`, `fderiv_mixedObjective1`,
  `deriv_mixedObjective1`, `hasGradientAt_shapingFun_ratio_eq_log_deriv`,
  `gradient_expected_offPolicy_eq`, `hasGradientAt_ratio_eq_log_deriv`,
  `gradient_expected_onPolicy_eq`, `gradient_expected_onPolicy_clipped_eq_of_mem_Ioo`,
  `gradient_mixedObjective1`, `gradient_offPolicyObjective_eq`,
  `gradient_onPolicyObjective_eq_of_mem_Ioo`.
-/

@[expose] public section

namespace Papers.arxiv_2507_12931

open scoped BigOperators
open Filter

/-- Helper identity expressing the Fréchet derivative of a non-vanishing differentiable policy
$\pi : E \to \mathbb{R}$ as $\pi(\theta) \nabla_\theta \log \pi(\theta)$. -/
private theorem fderiv_log_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {π : E → ℝ} {π' : E →L[ℝ] ℝ} {θ : E} (hπ : HasFDerivAt π π' θ) (hπ_ne : π θ ≠ 0) :
    π θ • fderiv ℝ (fun x ↦ Real.log (π x)) θ = π' := by
  have hlog : HasFDerivAt (fun x ↦ Real.log (π x)) ((π θ)⁻¹ • π') θ :=
    (Real.hasDerivAt_log hπ_ne).comp_hasFDerivAt θ hπ
  rw [hlog.fderiv, smul_smul, mul_inv_cancel₀ hπ_ne, one_smul]

/-- The off-policy log-derivative chain rule on a real normed parameter space: for a differentiable
policy $\theta \mapsto \pi(\theta) \ne 0$ and guiding probability $p_\phi \ne 0$ with
$\frac{\pi(\theta)}{p_\phi} + \gamma \ne 0$, the Fréchet derivative of
$\theta \mapsto f_\gamma\!\left(\frac{\pi(\theta)}{p_\phi}\right) \hat{B}$ equals
$\left(f'_\gamma\!\left(\frac{\pi(\theta)}{p_\phi}\right) \frac{\pi(\theta)}{p_\phi} \hat{B}\right)
\nabla_\theta \log \pi(\theta)$. -/
theorem hasFDerivAt_shapingFun_ratio_eq_log_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {π : E → ℝ} {π' : E →L[ℝ] ℝ} {θ : E} {p_phi γ B : ℝ}
    (hπ : HasFDerivAt π π' θ) (hπ_ne : π θ ≠ 0) (hp : p_phi ≠ 0)
    (hγ : π θ / p_phi + γ ≠ 0) :
    HasFDerivAt (fun x ↦ shapingFun γ (π x / p_phi) * B)
      ((shapingDeriv γ (π θ / p_phi) * (π θ / p_phi) * B) •
        fderiv ℝ (fun x ↦ Real.log (π x)) θ) θ := by
  have h_ratio : HasFDerivAt (fun x ↦ π x / p_phi) (p_phi⁻¹ • π') θ := by
    convert hπ.const_smul p_phi⁻¹ using 1; ext x; simp [div_eq_inv_mul, smul_eq_mul]
  have h_shape : HasFDerivAt (fun x ↦ shapingFun γ (π x / p_phi))
      (shapingDeriv γ (π θ / p_phi) • (p_phi⁻¹ • π')) θ :=
    (hasDerivAt_shapingFun hγ).comp_hasFDerivAt (h₂ := shapingFun γ) θ h_ratio
  have h_mul : HasFDerivAt (fun x ↦ shapingFun γ (π x / p_phi) * B)
      (B • (shapingDeriv γ (π θ / p_phi) • (p_phi⁻¹ • π'))) θ := by
    convert h_shape.const_smul B using 1; ext x; simp [mul_comm, smul_eq_mul]
  convert h_mul using 1
  rw [← fderiv_log_smul_eq hπ hπ_ne]
  ext v; simp only [smul_apply, smul_eq_mul]; field_simp [hp]

/-- The one-dimensional off-policy log-derivative chain rule: for $\pi : \mathbb{R} \to \mathbb{R}$
differentiable at $\theta$ with $\pi(\theta) \ne 0$, $p_\phi \ne 0$, and
$\frac{\pi(\theta)}{p_\phi} + \gamma \ne 0$, the derivative of
$\theta \mapsto f_\gamma\!\left(\frac{\pi(\theta)}{p_\phi}\right) \hat{B}$ at $\theta$ is
$f'_\gamma\!\left(\frac{\pi(\theta)}{p_\phi}\right) \frac{\pi(\theta)}{p_\phi}
\left(\frac{d}{d\theta} \log \pi(\theta)\right) \hat{B}$. -/
theorem hasDerivAt_shapingFun_ratio_eq_log_deriv
    {π : ℝ → ℝ} {π' θ p_phi γ B : ℝ}
    (hπ : HasDerivAt π π' θ) (hπ_ne : π θ ≠ 0) (hp : p_phi ≠ 0)
    (hγ : π θ / p_phi + γ ≠ 0) :
    HasDerivAt (fun x ↦ shapingFun γ (π x / p_phi) * B)
      (shapingDeriv γ (π θ / p_phi) * (π θ / p_phi) *
        deriv (fun x ↦ Real.log (π x)) θ * B) θ := by
  have h_shape : HasDerivAt (fun x ↦ shapingFun γ (π x / p_phi))
      (shapingDeriv γ (π θ / p_phi) * (π' / p_phi)) θ :=
    (hasDerivAt_shapingFun hγ).comp (h₂ := shapingFun γ) θ (hπ.div_const p_phi)
  convert h_shape.mul_const B using 1
  rw [(hπ.log hπ_ne).deriv]
  field_simp [hπ_ne, hp]

/-- The expected off-policy gradient identity over a finite sample space $\iota$ weighted by the
guiding policy $\pi_\phi$:
$\nabla_\theta \sum_{v \in \iota} \pi_\phi(v)
f_\gamma\!\left(\frac{\pi_\theta(v)}{\pi_\phi(v)}\right) \hat{B}_v
= \sum_{v \in \iota} \pi_\phi(v) \left(f'_\gamma\!\left(\frac{\pi_\theta(v)}{\pi_\phi(v)}\right)
\frac{\pi_\theta(v)}{\pi_\phi(v)} \hat{B}_v\right) \nabla_\theta \log \pi_\theta(v)$. -/
theorem fderiv_expected_offPolicy_eq
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {π : E → ι → ℝ} {π' : ι → E →L[ℝ] ℝ} {θ : E} {π_phi B : ι → ℝ} {γ : ℝ}
    (hπ : ∀ v, HasFDerivAt (fun x ↦ π x v) (π' v) θ)
    (hπ_ne : ∀ v, π θ v ≠ 0) (hp : ∀ v, π_phi v ≠ 0)
    (hγ : ∀ v, π θ v / π_phi v + γ ≠ 0) :
    fderiv ℝ (fun x ↦ ∑ v : ι, π_phi v * (shapingFun γ (π x v / π_phi v) * B v)) θ =
      ∑ v : ι, π_phi v • ((shapingDeriv γ (π θ v / π_phi v) * (π θ v / π_phi v) * B v) •
        fderiv ℝ (fun x ↦ Real.log (π x v)) θ) := by
  have hsum : HasFDerivAt
      (fun x ↦ ∑ v : ι, π_phi v * (shapingFun γ (π x v / π_phi v) * B v))
      (∑ v : ι, π_phi v • ((shapingDeriv γ (π θ v / π_phi v) * (π θ v / π_phi v) * B v) •
        fderiv ℝ (fun x ↦ Real.log (π x v)) θ)) θ := by
    have hs := HasFDerivAt.sum (u := Finset.univ) fun v _ ↦
      (hasFDerivAt_shapingFun_ratio_eq_log_deriv (B := B v)
        (hπ v) (hπ_ne v) (hp v) (hγ v)).const_smul (π_phi v)
    convert hs using 1; ext x; simp
  exact hsum.fderiv

/-- The on-policy importance-sampling log-derivative rule on a real normed parameter space: for a
differentiable policy $\theta \mapsto \pi(\theta) \ne 0$ and reference probability
$p_{\mathrm{old}}$, the Fréchet derivative of
$\theta \mapsto \frac{\pi(\theta)}{p_{\mathrm{old}}} \hat{A}$ equals
$\left(\frac{\pi(\theta)}{p_{\mathrm{old}}} \hat{A}\right) \nabla_\theta \log \pi(\theta)$. -/
theorem hasFDerivAt_ratio_eq_log_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {π : E → ℝ} {π' : E →L[ℝ] ℝ} {θ : E} {p_old A : ℝ}
    (hπ : HasFDerivAt π π' θ) (hπ_ne : π θ ≠ 0) :
    HasFDerivAt (fun x ↦ (π x / p_old) * A)
      (((π θ / p_old) * A) • fderiv ℝ (fun x ↦ Real.log (π x)) θ) θ := by
  have h_mul : HasFDerivAt (fun x ↦ (π x / p_old) * A) ((A / p_old) • π') θ := by
    convert hπ.const_smul (A / p_old) using 1; ext x; simp [smul_eq_mul]; ring
  convert h_mul using 1
  rw [← fderiv_log_smul_eq hπ hπ_ne]
  ext v; simp only [smul_apply, smul_eq_mul]; ring

/-- The expected on-policy importance-sampling gradient identity over a finite sample space $\iota$
weighted by $\pi_{\mathrm{old}}$:
$\nabla_\theta \sum_{u \in \iota} \pi_{\mathrm{old}}(u)
\frac{\pi_\theta(u)}{\pi_{\mathrm{old}}(u)} \hat{A}_u
= \sum_{u \in \iota} \pi_{\mathrm{old}}(u) \left(\frac{\pi_\theta(u)}{\pi_{\mathrm{old}}(u)}
\hat{A}_u\right) \nabla_\theta \log \pi_\theta(u)$. -/
theorem fderiv_expected_onPolicy_eq
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {π : E → ι → ℝ} {π' : ι → E →L[ℝ] ℝ} {θ : E} {π_old A : ι → ℝ}
    (hπ : ∀ u, HasFDerivAt (fun x ↦ π x u) (π' u) θ)
    (hπ_ne : ∀ u, π θ u ≠ 0) :
    fderiv ℝ (fun x ↦ ∑ u : ι, π_old u * ((π x u / π_old u) * A u)) θ =
      ∑ u : ι, π_old u • (((π θ u / π_old u) * A u) •
        fderiv ℝ (fun x ↦ Real.log (π x u)) θ) := by
  have hsum : HasFDerivAt
      (fun x ↦ ∑ u : ι, π_old u * ((π x u / π_old u) * A u))
      (∑ u : ι, π_old u • (((π θ u / π_old u) * A u) •
        fderiv ℝ (fun x ↦ Real.log (π x u)) θ)) θ := by
    have hs := HasFDerivAt.sum (u := Finset.univ) fun u _ ↦
      (hasFDerivAt_ratio_eq_log_deriv (p_old := π_old u) (A := A u)
        (hπ u) (hπ_ne u)).const_smul (π_old u)
    convert hs using 1; ext x; simp
  exact hsum.fderiv

/-- Linearity of the Fréchet derivative of `mixedObjective1` when both the on-policy and off-policy
objectives are Fréchet differentiable at $\theta$. -/
theorem fderiv_mixedObjective1
    {E ι_on ι_off : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι_on] [Fintype ι_off]
    (len_on : ι_on → ℕ) (R_on : ι_on → ℝ) (π_on π_old : E → ι_on → ℕ → ℝ) (θ_old : E) (ε : ℝ)
    (len_off : ι_off → ℕ) (R_off : ι_off → ℝ) (π_on_off π_guide : E → ι_off → ℕ → ℝ) (φ : E)
    (γ : ℝ) (θ : E)
    (h_on : DifferentiableAt ℝ (onPolicyObjective len_on R_on π_on π_old θ_old ε) θ)
    (h_off : DifferentiableAt ℝ (offPolicyObjective len_off R_off π_on_off π_guide φ γ) θ) :
    fderiv ℝ (mixedObjective1 len_on R_on π_on π_old θ_old ε
      len_off R_off π_on_off π_guide φ γ) θ =
      (1 / 2 : ℝ) • fderiv ℝ (onPolicyObjective len_on R_on π_on π_old θ_old ε) θ +
        (1 / 2 : ℝ) • fderiv ℝ (offPolicyObjective len_off R_off π_on_off π_guide φ γ) θ := by
  have hfun :
      mixedObjective1 len_on R_on π_on π_old θ_old ε len_off R_off π_on_off π_guide φ γ =
        fun x ↦ (1 / 2 : ℝ) * onPolicyObjective len_on R_on π_on π_old θ_old ε x +
          (1 / 2 : ℝ) * offPolicyObjective len_off R_off π_on_off π_guide φ γ x := by
    ext x
    exact mixedObjective1_def len_on R_on π_on π_old θ_old ε
      len_off R_off π_on_off π_guide φ γ x
  rw [hfun]
  exact ((h_on.hasFDerivAt.const_smul (1 / 2 : ℝ)).add
    (h_off.hasFDerivAt.const_smul (1 / 2 : ℝ))).fderiv

/-- Linearity of the scalar derivative of `mixedObjective1` when both the on-policy and off-policy
objectives are differentiable at $\theta \in \mathbb{R}$. -/
theorem deriv_mixedObjective1
    {ι_on ι_off : Type*} [Fintype ι_on] [Fintype ι_off]
    (len_on : ι_on → ℕ) (R_on : ι_on → ℝ) (π_on π_old : ℝ → ι_on → ℕ → ℝ) (θ_old : ℝ) (ε : ℝ)
    (len_off : ι_off → ℕ) (R_off : ι_off → ℝ) (π_on_off π_guide : ℝ → ι_off → ℕ → ℝ) (φ : ℝ)
    (γ : ℝ) (θ : ℝ)
    (h_on : DifferentiableAt ℝ (onPolicyObjective len_on R_on π_on π_old θ_old ε) θ)
    (h_off : DifferentiableAt ℝ (offPolicyObjective len_off R_off π_on_off π_guide φ γ) θ) :
    deriv (mixedObjective1 len_on R_on π_on π_old θ_old ε
      len_off R_off π_on_off π_guide φ γ) θ =
      (1 / 2 : ℝ) * deriv (onPolicyObjective len_on R_on π_on π_old θ_old ε) θ +
        (1 / 2 : ℝ) * deriv (offPolicyObjective len_off R_off π_on_off π_guide φ γ) θ := by
  have hfun :
      mixedObjective1 len_on R_on π_on π_old θ_old ε len_off R_off π_on_off π_guide φ γ =
        fun x ↦ (1 / 2 : ℝ) * onPolicyObjective len_on R_on π_on π_old θ_old ε x +
          (1 / 2 : ℝ) * offPolicyObjective len_off R_off π_on_off π_guide φ γ x := by
    ext x
    exact mixedObjective1_def len_on R_on π_on π_old θ_old ε
      len_off R_off π_on_off π_guide φ γ x
  rw [hfun]
  exact ((h_on.hasDerivAt.const_mul (1 / 2 : ℝ)).add
    (h_off.hasDerivAt.const_mul (1 / 2 : ℝ))).deriv

/-- The off-policy log-derivative chain rule for the Hilbert-space gradient $\nabla_\theta$:
for a policy $\theta \mapsto \pi(\theta) \ne 0$ with gradient $g$ at $\theta$ and guiding
probability $p_\phi \ne 0$ with $\frac{\pi(\theta)}{p_\phi} + \gamma \ne 0$, the gradient of
$\theta \mapsto f_\gamma\!\left(\frac{\pi(\theta)}{p_\phi}\right) \hat{B}$ equals
$\left(f'_\gamma\!\left(\frac{\pi(\theta)}{p_\phi}\right) \frac{\pi(\theta)}{p_\phi} \hat{B}\right)
\nabla_\theta \log \pi(\theta)$. -/
theorem hasGradientAt_shapingFun_ratio_eq_log_deriv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {π : E → ℝ} {g θ : E} {p_phi γ B : ℝ}
    (hπ : HasGradientAt π g θ) (hπ_ne : π θ ≠ 0) (hp : p_phi ≠ 0)
    (hγ : π θ / p_phi + γ ≠ 0) :
    HasGradientAt (fun x ↦ shapingFun γ (π x / p_phi) * B)
      ((shapingDeriv γ (π θ / p_phi) * (π θ / p_phi) * B) •
        gradient (fun x ↦ Real.log (π x)) θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul, toDual_gradient]
  exact hasFDerivAt_shapingFun_ratio_eq_log_deriv
    (hasGradientAt_iff_hasFDerivAt.mp hπ) hπ_ne hp hγ

/-- The expected off-policy Hilbert-space gradient identity over a finite sample space $\iota$
weighted by the guiding policy $\pi_\phi$:
$\nabla_\theta \sum_{v \in \iota} \pi_\phi(v)
f_\gamma\!\left(\frac{\pi_\theta(v)}{\pi_\phi(v)}\right) \hat{B}_v
= \sum_{v \in \iota} \pi_\phi(v) \left(f'_\gamma\!\left(\frac{\pi_\theta(v)}{\pi_\phi(v)}\right)
\frac{\pi_\theta(v)}{\pi_\phi(v)} \hat{B}_v\right) \nabla_\theta \log \pi_\theta(v)$. -/
theorem gradient_expected_offPolicy_eq
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
    {π : E → ι → ℝ} {g : ι → E} {θ : E} {π_phi B : ι → ℝ} {γ : ℝ}
    (hπ : ∀ v, HasGradientAt (fun x ↦ π x v) (g v) θ)
    (hπ_ne : ∀ v, π θ v ≠ 0) (hp : ∀ v, π_phi v ≠ 0)
    (hγ : ∀ v, π θ v / π_phi v + γ ≠ 0) :
    gradient (fun x ↦ ∑ v : ι, π_phi v * (shapingFun γ (π x v / π_phi v) * B v)) θ =
      ∑ v : ι, π_phi v • ((shapingDeriv γ (π θ v / π_phi v) * (π θ v / π_phi v) * B v) •
        gradient (fun x ↦ Real.log (π x v)) θ) := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, fderiv_expected_offPolicy_eq
    (fun v ↦ hasGradientAt_iff_hasFDerivAt.mp (hπ v)) hπ_ne hp hγ, map_sum]
  simp only [map_smul, toDual_gradient]

/-- The on-policy importance-sampling log-derivative rule for the Hilbert-space gradient
$\nabla_\theta$: for a policy $\theta \mapsto \pi(\theta) \ne 0$ with gradient $g$ at $\theta$ and
reference probability $p_{\mathrm{old}}$, the gradient of
$\theta \mapsto \frac{\pi(\theta)}{p_{\mathrm{old}}} \hat{A}$ equals
$\left(\frac{\pi(\theta)}{p_{\mathrm{old}}} \hat{A}\right) \nabla_\theta \log \pi(\theta)$. -/
theorem hasGradientAt_ratio_eq_log_deriv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {π : E → ℝ} {g θ : E} {p_old A : ℝ}
    (hπ : HasGradientAt π g θ) (hπ_ne : π θ ≠ 0) :
    HasGradientAt (fun x ↦ (π x / p_old) * A)
      (((π θ / p_old) * A) • gradient (fun x ↦ Real.log (π x)) θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul, toDual_gradient]
  exact hasFDerivAt_ratio_eq_log_deriv (hasGradientAt_iff_hasFDerivAt.mp hπ) hπ_ne

/-- The expected on-policy importance-sampling Hilbert-space gradient identity over a finite sample
space $\iota$ weighted by $\pi_{\mathrm{old}}$:
$\nabla_\theta \sum_{u \in \iota} \pi_{\mathrm{old}}(u)
\frac{\pi_\theta(u)}{\pi_{\mathrm{old}}(u)} \hat{A}_u
= \sum_{u \in \iota} \pi_{\mathrm{old}}(u) \left(\frac{\pi_\theta(u)}{\pi_{\mathrm{old}}(u)}
\hat{A}_u\right) \nabla_\theta \log \pi_\theta(u)$. -/
theorem gradient_expected_onPolicy_eq
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
    {π : E → ι → ℝ} {g : ι → E} {θ : E} {π_old A : ι → ℝ}
    (hπ : ∀ u, HasGradientAt (fun x ↦ π x u) (g u) θ)
    (hπ_ne : ∀ u, π θ u ≠ 0) :
    gradient (fun x ↦ ∑ u : ι, π_old u * ((π x u / π_old u) * A u)) θ =
      ∑ u : ι, π_old u • (((π θ u / π_old u) * A u) •
        gradient (fun x ↦ Real.log (π x u)) θ) := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, fderiv_expected_onPolicy_eq
    (fun u ↦ hasGradientAt_iff_hasFDerivAt.mp (hπ u)) hπ_ne, map_sum]
  simp only [map_smul, toDual_gradient]

/-- Expected on-policy log-derivative identity for the clipped PPO/DAPO surrogate inside the
unclipped trust region $\pi_\theta(u) / \pi_{\mathrm{old}}(u) \in (1 - \epsilon, 1 + \epsilon)$:
$\nabla_\theta \sum_{u \in \iota} \pi_{\mathrm{old}}(u)
\mathrm{CLIP}(\pi_\theta(u) / \pi_{\mathrm{old}}(u), \hat{A}_u, \epsilon)
= \sum_{u \in \iota} \pi_{\mathrm{old}}(u) \left(\frac{\pi_\theta(u)}{\pi_{\mathrm{old}}(u)}
\hat{A}_u\right) \nabla_\theta \log \pi_\theta(u)$. -/
theorem gradient_expected_onPolicy_clipped_eq_of_mem_Ioo
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
    {π : E → ι → ℝ} {π_old A : ι → ℝ} {ε : ℝ} {θ : E}
    (hπ : ∀ u, DifferentiableAt ℝ (fun x ↦ π x u) θ)
    (hπ_ne : ∀ u, π θ u ≠ 0)
    (hr : ∀ u, π θ u / π_old u ∈ Set.Ioo (1 - ε) (1 + ε)) :
    gradient (fun x ↦ ∑ u : ι, π_old u * ppoClipSurrogate (π x u / π_old u) (A u) ε) θ =
      ∑ u : ι, π_old u • (((π θ u / π_old u) * A u) •
        gradient (fun x ↦ Real.log (π x u)) θ) := by
  have h_mem_nhds : ∀ᶠ x in nhds θ, ∀ u : ι, π x u / π_old u ∈ Set.Ioo (1 - ε) (1 + ε) := by
    rw [Filter.eventually_all]
    intro u
    exact ((hπ u).continuousAt.div_const (π_old u)).eventually (isOpen_Ioo.mem_nhds (hr u))
  have h_ev :
      (fun x ↦ ∑ u : ι, π_old u * ppoClipSurrogate (π x u / π_old u) (A u) ε) =ᶠ[nhds θ]
        fun x ↦ ∑ u : ι, π_old u * ((π x u / π_old u) * A u) := by
    filter_upwards [h_mem_nhds] with x hx
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hmem := hx u
    rw [ppoClipSurrogate_eq_mul_of_mem_Icc ⟨hmem.1.le, hmem.2.le⟩ (A u)]
  rw [Filter.EventuallyEq.gradient_eq h_ev]
  exact gradient_expected_onPolicy_eq (fun u ↦ (hπ u).hasGradientAt) hπ_ne

/-- Linearity of the Hilbert-space gradient $\nabla_\theta$ of `mixedObjective1` when both the
on-policy and off-policy objectives are Fréchet differentiable at $\theta$. -/
theorem gradient_mixedObjective1
    {E ι_on ι_off : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype ι_on] [Fintype ι_off]
    (len_on : ι_on → ℕ) (R_on : ι_on → ℝ) (π_on π_old : E → ι_on → ℕ → ℝ) (θ_old : E) (ε : ℝ)
    (len_off : ι_off → ℕ) (R_off : ι_off → ℝ) (π_on_off π_guide : E → ι_off → ℕ → ℝ) (φ : E)
    (γ : ℝ) (θ : E)
    (h_on : DifferentiableAt ℝ (onPolicyObjective len_on R_on π_on π_old θ_old ε) θ)
    (h_off : DifferentiableAt ℝ (offPolicyObjective len_off R_off π_on_off π_guide φ γ) θ) :
    gradient (mixedObjective1 len_on R_on π_on π_old θ_old ε
      len_off R_off π_on_off π_guide φ γ) θ =
      (1 / 2 : ℝ) • gradient (onPolicyObjective len_on R_on π_on π_old θ_old ε) θ +
        (1 / 2 : ℝ) • gradient (offPolicyObjective len_off R_off π_on_off π_guide φ γ) θ := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, fderiv_mixedObjective1 len_on R_on π_on π_old θ_old ε
    len_off R_off π_on_off π_guide φ γ θ h_on h_off, map_add, map_smul, map_smul,
    toDual_gradient, toDual_gradient]

private theorem hasGradientAt_sum {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {s : Finset ι} {f : ι → E → ℝ} {f' : ι → E}
    {x : E} (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  have hs := HasFDerivAt.sum (u := s) (fun i hi ↦ hasGradientAt_iff_hasFDerivAt.mp (hf i hi))
  convert hs using 1; ext y; simp

private theorem hasGradientAt_const_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {f' x : E} (c : ℝ)
    (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact (hasGradientAt_iff_hasFDerivAt.mp hf).const_smul c

/-- Direct Hilbert-space gradient log-derivative identity for the empirical token-normalized
off-policy objective `offPolicyObjective`:
$\nabla_\theta J_{\mathrm{off}}(\theta) = \frac{1}{\sum_j |v_j|} \sum_{j} \sum_{t < |v_j|}
\left(f'_\gamma(\hat{r}_{j,t}(\theta, \phi)) \hat{r}_{j,t}(\theta, \phi) \hat{B}_j\right)
\nabla_\theta \log \pi_{\mathrm{on}}(\theta, j, t)$. -/
theorem gradient_offPolicyObjective_eq
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
    (len : ι → ℕ) (R : ι → ℝ) (π_on π_guide : E → ι → ℕ → ℝ) (φ : E) (γ : ℝ) {θ : E}
    (hπ : ∀ j t, t ∈ Finset.range (len j) → DifferentiableAt ℝ (fun x ↦ π_on x j t) θ)
    (hπ_ne : ∀ j t, t ∈ Finset.range (len j) → π_on θ j t ≠ 0)
    (hp : ∀ j t, t ∈ Finset.range (len j) → π_guide φ j t ≠ 0)
    (hγ : ∀ j t, t ∈ Finset.range (len j) →
      tokenImportanceRatio π_on π_guide θ φ j t + γ ≠ 0) :
    gradient (offPolicyObjective len R π_on π_guide φ γ) θ =
      (totalTokenCount len : ℝ)⁻¹ •
        ∑ j : ι, ∑ t ∈ Finset.range (len j),
          (shapingDeriv γ (tokenImportanceRatio π_on π_guide θ φ j t) *
            tokenImportanceRatio π_on π_guide θ φ j t * normalizedAdvantage R j) •
            gradient (fun x ↦ Real.log (π_on x j t)) θ := by
  have hseq : ∀ j : ι,
      HasGradientAt
        (fun x ↦ ∑ t ∈ Finset.range (len j),
          shapingFun γ (tokenImportanceRatio π_on π_guide x φ j t) *
            normalizedAdvantage R j)
        (∑ t ∈ Finset.range (len j),
          (shapingDeriv γ (tokenImportanceRatio π_on π_guide θ φ j t) *
            tokenImportanceRatio π_on π_guide θ φ j t * normalizedAdvantage R j) •
            gradient (fun x ↦ Real.log (π_on x j t)) θ) θ := by
    intro j
    refine hasGradientAt_sum fun t ht ↦ ?_
    have htoken := hasGradientAt_shapingFun_ratio_eq_log_deriv (B := normalizedAdvantage R j)
      (hπ j t ht).hasGradientAt (hπ_ne j t ht) (hp j t ht)
      (by simpa only [tokenImportanceRatio_def] using hγ j t ht)
    simpa only [tokenImportanceRatio_def] using htoken
  have hsum := hasGradientAt_sum (s := (Finset.univ : Finset ι)) fun j _ ↦ hseq j
  have hobj :
      offPolicyObjective len R π_on π_guide φ γ =
        fun x ↦ (totalTokenCount len : ℝ)⁻¹ *
          ∑ j : ι, ∑ t ∈ Finset.range (len j),
            shapingFun γ (tokenImportanceRatio π_on π_guide x φ j t) *
              normalizedAdvantage R j := by
    ext x
    exact offPolicyObjective_def len R π_on π_guide φ γ x
  rw [hobj]
  exact (hasGradientAt_const_smul (totalTokenCount len : ℝ)⁻¹ hsum).gradient

/-- Direct Hilbert-space gradient log-derivative identity for the empirical token-normalized
on-policy objective `onPolicyObjective` inside the unclipped trust region
$r^{(1)}_{i,t}(\theta) \in (1 - \epsilon, 1 + \epsilon)$:
$\nabla_\theta J_{\mathrm{on}}(\theta) = \frac{1}{\sum_i |u_i|} \sum_{i} \sum_{t < |u_i|}
\left(r^{(1)}_{i,t}(\theta) \hat{A}_i\right) \nabla_\theta \log \pi_{\mathrm{on}}(\theta, i, t)$.
-/
theorem gradient_onPolicyObjective_eq_of_mem_Ioo
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
    (len : ι → ℕ) (R : ι → ℝ) (π_on π_old : E → ι → ℕ → ℝ) (θ_old : E) (ε : ℝ) {θ : E}
    (hπ : ∀ i t, t ∈ Finset.range (len i) → DifferentiableAt ℝ (fun x ↦ π_on x i t) θ)
    (hπ_ne : ∀ i t, t ∈ Finset.range (len i) → π_on θ i t ≠ 0)
    (hr : ∀ i t, t ∈ Finset.range (len i) →
      tokenImportanceRatio π_on π_old θ θ_old i t ∈ Set.Ioo (1 - ε) (1 + ε)) :
    gradient (onPolicyObjective len R π_on π_old θ_old ε) θ =
      (totalTokenCount len : ℝ)⁻¹ •
        ∑ i : ι, ∑ t ∈ Finset.range (len i),
          (tokenImportanceRatio π_on π_old θ θ_old i t * normalizedAdvantage R i) •
            gradient (fun x ↦ Real.log (π_on x i t)) θ := by
  have hseq : ∀ i : ι,
      HasGradientAt
        (fun x ↦ ∑ t ∈ Finset.range (len i),
          tokenImportanceRatio π_on π_old x θ_old i t * normalizedAdvantage R i)
        (∑ t ∈ Finset.range (len i),
          (tokenImportanceRatio π_on π_old θ θ_old i t * normalizedAdvantage R i) •
            gradient (fun x ↦ Real.log (π_on x i t)) θ) θ := by
    intro i
    refine hasGradientAt_sum fun t ht ↦ ?_
    have htoken := hasGradientAt_ratio_eq_log_deriv (p_old := π_old θ_old i t)
      (A := normalizedAdvantage R i) (hπ i t ht).hasGradientAt (hπ_ne i t ht)
    simpa only [tokenImportanceRatio_def] using htoken
  have h_unclipped := hasGradientAt_const_smul (totalTokenCount len : ℝ)⁻¹
    (hasGradientAt_sum (s := (Finset.univ : Finset ι)) fun i _ ↦ hseq i)
  have h_mem_nhds : ∀ᶠ x in nhds θ, ∀ i : ι, ∀ t ∈ Finset.range (len i),
      tokenImportanceRatio π_on π_old x θ_old i t ∈ Set.Ioo (1 - ε) (1 + ε) := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all_finset]
    intro t ht
    have hcont : ContinuousAt (fun x ↦ tokenImportanceRatio π_on π_old x θ_old i t) θ := by
      simpa only [tokenImportanceRatio_def] using
        (hπ i t ht).continuousAt.div_const (π_old θ_old i t)
    exact hcont.eventually (isOpen_Ioo.mem_nhds (hr i t ht))
  have h_ev :
      onPolicyObjective len R π_on π_old θ_old ε =ᶠ[nhds θ]
        fun x ↦ (totalTokenCount len : ℝ)⁻¹ *
          ∑ i : ι, ∑ t ∈ Finset.range (len i),
            tokenImportanceRatio π_on π_old x θ_old i t * normalizedAdvantage R i := by
    filter_upwards [h_mem_nhds] with x hx
    rw [onPolicyObjective_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t ht ↦ ?_
    have hmem := hx i t ht
    exact ppoClipSurrogate_eq_mul_of_mem_Icc ⟨hmem.1.le, hmem.2.le⟩ (normalizedAdvantage R i)
  exact (h_unclipped.congr_of_eventuallyEq h_ev).gradient

end Papers.arxiv_2507_12931
