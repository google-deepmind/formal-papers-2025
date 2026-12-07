module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai A. Shirokov, Andrei V. Vasin, "On
   harmonic approximation of Lipschitz functions on compacts in $\mathbb{R}^d$",
   arXiv:2508.02798, https://arxiv.org/abs/2508.02798v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ContinuityModulus
public import PaperLib.Topology.MetricSpace.PorousCovering.Covering
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-!
# Definitions for Quantitative Harmonic Approximation on Porous Compacts

This module formalizes the definitions and basic observations of Section 1.2 of Shirokov and
Vasin (`arXiv:2508.02798`): volume-porous compact sets in $\mathbb{R}^d$ (`IsPorousCompact`),
the Ahlfors--David $\theta$-regularity criterion ($\theta < d$) for porosity
(`ahlforsDavidRegular_isPorousCompact`), abstract and strictly positive moduli of continuity
(`IsContinuityModulus`, `IsPositiveContinuityModulus`) with the doubling inequality, the
$\omega$-Lipschitz class $\mathrm{Lip}_\omega(K)$ and seminorm $\|f\|_{\omega, K}$
(`IsLipOmegaOn`, `lipOmegaSeminormOn`), and the quantitative harmonic and $C^1$-smooth
approximation properties on $\delta$-neighborhoods (`HasHarmonicApproxWith`,
`HasC1SmallScaleApproxWith`).

All results are proved under standard Lean axioms.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2508_02798

/-! ### Porous Compacts in $\mathbb{R}^d$ -/

/-- A compact subset $K \subseteq \mathbb{R}^d$ that is volume porous in the sense of
`Metric.IsVolumePorous`: there exists $c \in (0, 1)$ such that every open ball $B(x, r)$ contains
an open ball $B(y, r') \subseteq B(x, r) \setminus K$ with
$\mathcal{L}^d(B(y, r')) \ge c\,\mathcal{L}^d(B(x, r))$. -/
def IsPorousCompact {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact K ∧ Metric.IsVolumePorous K

/-- Definitional expansion of `IsPorousCompact`. -/
theorem isPorousCompact_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    IsPorousCompact K = (IsCompact K ∧ Metric.IsVolumePorous K) :=
  rfl

/-- Characterization of `IsPorousCompact`. -/
@[simp]
theorem isPorousCompact_iff {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} :
    IsPorousCompact K ↔ IsCompact K ∧ Metric.IsVolumePorous K :=
  Iff.rfl

/-- Every compact Ahlfors--David $\theta$-regular subset $K \subseteq \mathbb{R}^d$ ($d \ge 1$) with
$\theta < d$ is a porous compact set. -/
theorem ahlforsDavidRegular_isPorousCompact {d : ℕ} [NeZero d] {θ : ℝ} (hθ : θ < d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hAD : MeasureTheory.IsAhlforsDavidRegularSet θ K) : IsPorousCompact K :=
  ⟨hK, hAD.isVolumePorous hθ hK.isBounded⟩

/-! ### Moduli of Continuity and $\mathrm{Lip}_\omega(K)$ Spaces -/

/-- A modulus of continuity $\omega : \mathbb{R} \to \mathbb{R}$ on $[0, \infty)$: continuous,
monotone nondecreasing, and concave on $[0, \infty)$ with $\omega(0) = 0$. -/
def IsContinuityModulus (ω : ℝ → ℝ) : Prop :=
  Real.IsContinuityModulus ω

/-- Definitional expansion of `IsContinuityModulus`. -/
theorem isContinuityModulus_def (ω : ℝ → ℝ) :
    IsContinuityModulus ω = Real.IsContinuityModulus ω :=
  rfl

/-- Characterization of `IsContinuityModulus`. -/
@[simp]
theorem isContinuityModulus_iff {ω : ℝ → ℝ} :
    IsContinuityModulus ω ↔ Real.IsContinuityModulus ω :=
  Iff.rfl

/-- Doubling inequality $\omega(2\delta) \le 2\,\omega(\delta)$ for $\delta \ge 0$. -/
theorem IsContinuityModulus.doubling {ω : ℝ → ℝ} (hω : IsContinuityModulus ω)
    {δ : ℝ} (hδ : 0 ≤ δ) : ω (2 * δ) ≤ 2 * ω δ :=
  Real.IsContinuityModulus.doubling hω hδ

/-- A strictly positive modulus of continuity on $(0, \infty)$, i.e., a modulus of continuity
satisfying $\omega(t) > 0$ for all $t > 0$. -/
def IsPositiveContinuityModulus (ω : ℝ → ℝ) : Prop :=
  Real.IsContinuityModulus ω ∧ ∀ t : ℝ, 0 < t → 0 < ω t

/-- Definitional expansion of `IsPositiveContinuityModulus`. -/
theorem isPositiveContinuityModulus_def (ω : ℝ → ℝ) :
    IsPositiveContinuityModulus ω =
      (Real.IsContinuityModulus ω ∧ ∀ t : ℝ, 0 < t → 0 < ω t) :=
  rfl

/-- Characterization of `IsPositiveContinuityModulus`. -/
@[simp]
theorem isPositiveContinuityModulus_iff {ω : ℝ → ℝ} :
    IsPositiveContinuityModulus ω ↔
      Real.IsContinuityModulus ω ∧ ∀ t : ℝ, 0 < t → 0 < ω t :=
  Iff.rfl

/-- Every `IsPositiveContinuityModulus` is in particular an `IsContinuityModulus`. -/
theorem IsPositiveContinuityModulus.isContinuityModulus {ω : ℝ → ℝ}
    (hω : IsPositiveContinuityModulus ω) : IsContinuityModulus ω :=
  hω.1

/-- The Lipschitz space $\mathrm{Lip}_\omega(K)$ of functions $f : \mathbb{R}^d \to \mathbb{R}$
that are $\omega$-Lipschitz on $K$. -/
def IsLipOmegaOn {d : ℕ} (ω : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  Metric.IsModulusLipschitzOn ω f K

/-- Definitional expansion of `IsLipOmegaOn`. -/
theorem isLipOmegaOn_def {d : ℕ} (ω : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    IsLipOmegaOn ω f K = Metric.IsModulusLipschitzOn ω f K :=
  rfl

/-- Characterization of `IsLipOmegaOn`. -/
@[simp]
theorem isLipOmegaOn_iff {d : ℕ} {ω : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin d))} :
    IsLipOmegaOn ω f K ↔ Metric.IsModulusLipschitzOn ω f K :=
  Iff.rfl

/-- Every function in $\mathrm{Lip}_\omega(K)$ is continuous on $K$ when $\omega$ is a modulus of
continuity. -/
theorem IsLipOmegaOn.continuousOn {d : ℕ} {ω : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hf : IsLipOmegaOn ω f K)
    (hω : IsContinuityModulus ω) : ContinuousOn f K :=
  Metric.IsModulusLipschitzOn.continuousOn hf hω

/-- The $\omega$-Lipschitz seminorm $\|f\|_{\omega, K}$ on $K \subseteq \mathbb{R}^d$. -/
noncomputable def lipOmegaSeminormOn {d : ℕ} (ω : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Metric.modulusLipSeminormOn ω f K

/-- Definitional expansion of `lipOmegaSeminormOn`. -/
theorem lipOmegaSeminormOn_def {d : ℕ} (ω : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    lipOmegaSeminormOn ω f K = Metric.modulusLipSeminormOn ω f K :=
  rfl

/-- Nonnegativity of `lipOmegaSeminormOn`. -/
theorem lipOmegaSeminormOn_nonneg {d : ℕ} (ω : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ lipOmegaSeminormOn ω f K :=
  Metric.modulusLipSeminormOn_nonneg ω f K

/-- Pointwise oscillation bound $|f(x) - f(y)| \le \|f\|_{\omega, K}\,\omega(|x - y|)$ for
$f \in \mathrm{Lip}_\omega(K)$ and $x, y \in K$. -/
theorem abs_sub_le_lipOmegaSeminormOn_mul {d : ℕ} {ω : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hf : IsLipOmegaOn ω f K) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) (hy : y ∈ K) :
    |f x - f y| ≤ lipOmegaSeminormOn ω f K * ω (dist x y) := by
  simpa only [Real.dist_eq, lipOmegaSeminormOn_def] using
    Metric.dist_le_modulusLipSeminormOn_mul hf hx hy

/-- Supremum formula for `lipOmegaSeminormOn` when $\omega(0) = 0$, $\omega(t) > 0$ for $t > 0$,
and $K$ contains at least two distinct points. -/
theorem lipOmegaSeminormOn_eq_sSup_div {d : ℕ} {ω : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hf : IsLipOmegaOn ω f K) (hω : IsPositiveContinuityModulus ω)
    (hne : ∃ x ∈ K, ∃ y ∈ K, x ≠ y) :
    lipOmegaSeminormOn ω f K =
      sSup ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        |f p.1 - f p.2| / ω (dist p.1 p.2)) ''
        {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2}) := by
  have hne' : ∃ x ∈ K, ∃ y ∈ K, dist x y ≠ 0 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hne
    exact ⟨x, hx, y, hy, dist_ne_zero.mpr hxy⟩
  simpa only [lipOmegaSeminormOn_def, Real.dist_eq, dist_ne_zero] using
    Metric.modulusLipSeminormOn_eq_sSup_div hf hω.1.map_zero hω.2 hne'

/-! ### Quantitative Harmonic and $C^1$ Approximation Properties -/

/-- Quantitative harmonic approximation property on all $\delta$-neighborhoods
`Metric.thickening δ K` ($\delta > 0$) with uniform error rate $M_1\,\omega(\delta)$ on $K$ and
gradient rate $M_2\,\omega(\delta) / \delta$ on `Metric.thickening δ K`. -/
def HasHarmonicApproxWith {d : ℕ} (M₁ M₂ : ℝ) (ω : ℝ → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 ≤ M₁ ∧ 0 ≤ M₂ ∧
    ∀ δ : ℝ, 0 < δ →
      ∃ F_δ : EuclideanSpace ℝ (Fin d) → ℝ,
        InnerProductSpace.HarmonicOnNhd F_δ (Metric.thickening δ K) ∧
        (∀ x ∈ K, |f x - F_δ x| ≤ M₁ * ω δ) ∧
        (∀ z ∈ Metric.thickening δ K, ‖fderiv ℝ F_δ z‖ ≤ M₂ * (ω δ / δ))

/-- Definitional expansion of `HasHarmonicApproxWith`. -/
theorem hasHarmonicApproxWith_def {d : ℕ} (M₁ M₂ : ℝ) (ω : ℝ → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasHarmonicApproxWith M₁ M₂ ω K f =
      (0 ≤ M₁ ∧ 0 ≤ M₂ ∧
        ∀ δ : ℝ, 0 < δ →
          ∃ F_δ : EuclideanSpace ℝ (Fin d) → ℝ,
            InnerProductSpace.HarmonicOnNhd F_δ (Metric.thickening δ K) ∧
            (∀ x ∈ K, |f x - F_δ x| ≤ M₁ * ω δ) ∧
            (∀ z ∈ Metric.thickening δ K, ‖fderiv ℝ F_δ z‖ ≤ M₂ * (ω δ / δ))) :=
  rfl

/-- Characterization of `HasHarmonicApproxWith`. -/
@[simp]
theorem hasHarmonicApproxWith_iff {d : ℕ} {M₁ M₂ : ℝ} {ω : ℝ → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    HasHarmonicApproxWith M₁ M₂ ω K f ↔
      0 ≤ M₁ ∧ 0 ≤ M₂ ∧
        ∀ δ : ℝ, 0 < δ →
          ∃ F_δ : EuclideanSpace ℝ (Fin d) → ℝ,
            InnerProductSpace.HarmonicOnNhd F_δ (Metric.thickening δ K) ∧
            (∀ x ∈ K, |f x - F_δ x| ≤ M₁ * ω δ) ∧
            (∀ z ∈ Metric.thickening δ K, ‖fderiv ℝ F_δ z‖ ≤ M₂ * (ω δ / δ)) :=
  Iff.rfl

/-- Quantitative $C^1$-smooth approximation property on sufficiently small $\delta$-neighborhoods
`Metric.thickening δ K` ($0 < \delta < \delta_0$) with uniform error rate $M_1\,\omega(\delta)$ on
$K$ and gradient rate $M_2\,\omega(\delta) / \delta$ on `Metric.thickening δ K`. -/
def HasC1SmallScaleApproxWith {d : ℕ} (M₁ M₂ δ₀ : ℝ) (ω : ℝ → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ g_δ : EuclideanSpace ℝ (Fin d) → ℝ,
        DifferentiableOn ℝ g_δ (Metric.thickening δ K) ∧
        (∀ x ∈ K, |f x - g_δ x| ≤ M₁ * ω δ) ∧
        (∀ z ∈ Metric.thickening δ K, ‖fderiv ℝ g_δ z‖ ≤ M₂ * (ω δ / δ))

/-- Definitional expansion of `HasC1SmallScaleApproxWith`. -/
theorem hasC1SmallScaleApproxWith_def {d : ℕ} (M₁ M₂ δ₀ : ℝ) (ω : ℝ → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasC1SmallScaleApproxWith M₁ M₂ δ₀ ω K f =
      (0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 < δ₀ ∧
        ∀ δ : ℝ, 0 < δ → δ < δ₀ →
          ∃ g_δ : EuclideanSpace ℝ (Fin d) → ℝ,
            DifferentiableOn ℝ g_δ (Metric.thickening δ K) ∧
            (∀ x ∈ K, |f x - g_δ x| ≤ M₁ * ω δ) ∧
            (∀ z ∈ Metric.thickening δ K, ‖fderiv ℝ g_δ z‖ ≤ M₂ * (ω δ / δ))) :=
  rfl

/-- Characterization of `HasC1SmallScaleApproxWith`. -/
@[simp]
theorem hasC1SmallScaleApproxWith_iff {d : ℕ} {M₁ M₂ δ₀ : ℝ} {ω : ℝ → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    HasC1SmallScaleApproxWith M₁ M₂ δ₀ ω K f ↔
      0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 < δ₀ ∧
        ∀ δ : ℝ, 0 < δ → δ < δ₀ →
          ∃ g_δ : EuclideanSpace ℝ (Fin d) → ℝ,
            DifferentiableOn ℝ g_δ (Metric.thickening δ K) ∧
            (∀ x ∈ K, |f x - g_δ x| ≤ M₁ * ω δ) ∧
            (∀ z ∈ Metric.thickening δ K, ‖fderiv ℝ g_δ z‖ ≤ M₂ * (ω δ / δ)) :=
  Iff.rfl

/-- Quantitative harmonic approximation at all scales implies quantitative $C^1$-smooth
approximation at small scales. -/
theorem HasHarmonicApproxWith.hasC1SmallScaleApproxWith {d : ℕ} {M₁ M₂ : ℝ} {ω : ℝ → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasHarmonicApproxWith M₁ M₂ ω K f) :
    HasC1SmallScaleApproxWith M₁ M₂ 1 ω K f := by
  obtain ⟨hM₁, hM₂, happrox⟩ := hf
  refine ⟨hM₁, hM₂, zero_lt_one, fun δ hδ _ ↦ ?_⟩
  obtain ⟨F_δ, hF_harm, hF_err, hF_grad⟩ := happrox δ hδ
  refine ⟨F_δ, fun z hz ↦ ?_, hF_err, hF_grad⟩
  exact ((hF_harm z hz).1.differentiableAt two_ne_zero).differentiableWithinAt

end Papers.arxiv_2508_02798
