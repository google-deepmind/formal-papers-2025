module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Juan Felipe Gomez, Shahab
   Asoodeh, Flavio P. Calmon, Oliver Kosut, Lalitha Sankar, "Optimizing Noise Distributions for
   Differential Privacy", arXiv:2504.14730 (v1), https://arxiv.org/abs/2504.14730. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.InformationTheory.DifferentialPrivacy.RenyiDP
public import TauCeti.Probability.Density
public import TauCeti.Probability.Distributions.DiscreteGaussian.Basic
public import TauCeti.Probability.Distributions.DiscreteLaplace.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Preliminaries: Differential Privacy, Rényi DP, and Additive Noise Mechanisms

This module formalizes Section 2 of Gilani et al. (`arXiv:2504.14730v1`), connecting $(\varepsilon,
\delta)$-differential privacy, $(\alpha, \gamma)$-Rényi differential privacy (RDP), sequential
composition, the moments accountant translation, shift/reflection measure calculus, and additive
noise mechanisms (including Discrete Gaussian and Discrete Laplace mechanisms) on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2504_14730.IsEpsilonDeltaDP`, `Papers.arxiv_2504_14730.bestEpsilon`:
  $(\varepsilon, \delta)$-differential privacy and optimal $\varepsilon_{\mathcal{M}}(\delta)$.
- `Papers.arxiv_2504_14730.IsAlphaGammaRDP`, `Papers.arxiv_2504_14730.bestGamma`,
  `Papers.arxiv_2504_14730.bestGamma_eq_sInf`:
  $(\alpha, \gamma)$-RDP and $\gamma_{\mathcal{M}}(\alpha) = \inf\{\gamma : \mathcal{M} \text{ is }
  (\alpha, \gamma)\text{-RDP}\}$.
- `Papers.arxiv_2504_14730.composition_rdp`, `Papers.arxiv_2504_14730.pi_composition_rdp`:
  two-mechanism and $N_c$-fold sequential composition of RDP.
- `Papers.arxiv_2504_14730.moments_accountant_translation`,
  `Papers.arxiv_2504_14730.moments_accountant_pi_fixed_alpha`:
  moments accountant conversion from RDP to $(\varepsilon, \delta)$-DP.
- `Papers.arxiv_2504_14730.shiftMeasure`, `Papers.arxiv_2504_14730.reflectMeasure`,
  `Papers.arxiv_2504_14730.HasQuerySensitivity`,
  `Papers.arxiv_2504_14730.additiveMechanism`,
  `Papers.arxiv_2504_14730.hellingerIntegral_additiveMechanism_eq_shift`,
  `Papers.arxiv_2504_14730.renyiDiv_additiveMechanism_eq_shift`:
  translation invariance reducing additive noise mechanism RDP to shifted noise divergence.
- `Papers.arxiv_2504_14730.hellingerIntegral_withDensity_pos`:
  density evaluation of $H_\alpha(P \Vert Q)$ for $\alpha > 1$ under strictly positive densities.
- `Papers.arxiv_2504_14730.discreteGaussianMechanism`,
  `Papers.arxiv_2504_14730.discreteLaplaceNoise`,
  `Papers.arxiv_2504_14730.discreteLaplaceMechanism`,
  `Papers.arxiv_2504_14730.exists_additiveMechanism_rdp_witness`:
  canonical Discrete Gaussian and Discrete Laplace mechanisms and non-vacuity witness.

## Source correspondence

From `main.tex` (`arXiv:2504.14730v1`), Section 2:

- Definition 2.1 (`main.tex:240-249`): `IsEpsilonDeltaDP`, `bestEpsilon`.
- Definition 2.2 (`main.tex:251-260`): `IsAlphaGammaRDP`, `bestGamma`, `bestGamma_eq_sInf`.
- Proposition 2.3 (`thm:composition`, `main.tex:266-271`):
  `composition_rdp`, `pi_composition_rdp`.
- Proposition 2.4 (`thm:translation`, Eq. (7) `eq:ma`, `main.tex:276-281`):
  `moments_accountant_translation`, `moments_accountant_fixed_alpha`,
  `moments_accountant_pi_fixed_alpha`.
- Query sensitivity & additive noise (`main.tex:285-320`):
  `HasQuerySensitivity`, `shiftMeasure`, `reflectMeasure`, `additiveMechanism`,
  `hellingerIntegral_additiveMechanism_eq_shift`, `renyiDiv_additiveMechanism_eq_shift`,
  `discreteGaussianMechanism`, `discreteLaplaceNoise`, `discreteLaplaceMechanism`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2504_14730

section PrivacyDefinitions

variable {D X X₁ X₂ : Type*} [MeasurableSpace X] [MeasurableSpace X₁] [MeasurableSpace X₂]

/-- A mechanism $\mathcal{M} : \mathcal{D} \to \mathcal{P}(\mathcal{X})$ is
$(\varepsilon, \delta)$-DP with respect to neighboring relation $\sim$ if
$\mathcal{M}_d(A) \le e^\varepsilon \mathcal{M}_{d'}(A) + \delta$ for all $d \sim d'$ and
measurable $A \subseteq \mathcal{X}$. -/
@[expose, nolint defsWithUnderscore]
def IsEpsilonDeltaDP (Adj : D → D → Prop) (M : D → Measure X) (ε δ : ℝ) : Prop :=
  IsMechanismApproxDP Adj M ε δ

/-- Unfolding formula for `IsEpsilonDeltaDP`. -/
lemma isEpsilonDeltaDP_def (Adj : D → D → Prop) (M : D → Measure X) (ε δ : ℝ) :
    IsEpsilonDeltaDP Adj M ε δ = IsMechanismApproxDP Adj M ε δ :=
  rfl

/-- Characterization of `IsEpsilonDeltaDP`. -/
@[simp, grind =]
lemma isEpsilonDeltaDP_iff {Adj : D → D → Prop} {M : D → Measure X} {ε δ : ℝ} :
    IsEpsilonDeltaDP Adj M ε δ ↔
      ∀ ⦃d d' : D⦄, Adj d d' → ∀ A : Set X, MeasurableSet A →
        (M d).real A ≤ Real.exp ε * (M d').real A + δ :=
  isMechanismApproxDP_iff

/-- Optimal privacy parameter $\varepsilon_{\mathcal{M}}(\delta) = \inf\{\varepsilon : \mathcal{M}
\text{ is } (\varepsilon, \delta)\text{-DP}\}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bestEpsilon (Adj : D → D → Prop) (M : D → Measure X) (δ : ℝ) : ℝ :=
  bestApproxDP Adj M δ

/-- Unfolding formula for `bestEpsilon`. -/
lemma bestEpsilon_def (Adj : D → D → Prop) (M : D → Measure X) (δ : ℝ) :
    bestEpsilon Adj M δ = bestApproxDP Adj M δ :=
  rfl

/-- A mechanism $\mathcal{M} : \mathcal{D} \to \mathcal{P}(\mathcal{X})$ is $(\alpha, \gamma)$-RDP
with respect to $\sim$ if $D_\alpha(\mathcal{M}_d \Vert \mathcal{M}_{d'}) \le \gamma$ for all
$d \sim d'$. -/
@[expose, nolint defsWithUnderscore]
def IsAlphaGammaRDP (Adj : D → D → Prop) (M : D → Measure X)
    (α : ℝ) (γ : ℝ≥0∞) : Prop :=
  IsMechanismRenyiDP Adj M α γ

/-- Unfolding formula for `IsAlphaGammaRDP`. -/
lemma isAlphaGammaRDP_def (Adj : D → D → Prop) (M : D → Measure X) (α : ℝ) (γ : ℝ≥0∞) :
    IsAlphaGammaRDP Adj M α γ = IsMechanismRenyiDP Adj M α γ :=
  rfl

/-- Characterization of `IsAlphaGammaRDP`. -/
@[simp, grind =]
lemma isAlphaGammaRDP_iff {Adj : D → D → Prop} {M : D → Measure X} {α : ℝ} {γ : ℝ≥0∞} :
    IsAlphaGammaRDP Adj M α γ ↔
      ∀ ⦃d d' : D⦄, Adj d d' → renyiDiv (ENNReal.ofReal α) (M d) (M d') ≤ γ :=
  isMechanismRenyiDP_iff

/-- Optimal RDP parameter $\gamma_{\mathcal{M}}(\alpha)$ of mechanism $\mathcal{M}$ at order
$\alpha$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bestGamma (Adj : D → D → Prop) (M : D → Measure X)
    (α : ℝ) : ℝ≥0∞ :=
  bestRenyiDP Adj M α

/-- Unfolding formula for `bestGamma`. -/
lemma bestGamma_def (Adj : D → D → Prop) (M : D → Measure X) (α : ℝ) :
    bestGamma Adj M α = bestRenyiDP Adj M α :=
  rfl

/-- Characterization `bestGamma Adj M α ≤ γ ↔ IsAlphaGammaRDP Adj M α γ`. -/
@[simp, grind =]
lemma bestGamma_le_iff {Adj : D → D → Prop} {M : D → Measure X} {α : ℝ} {γ : ℝ≥0∞} :
    bestGamma Adj M α ≤ γ ↔ IsAlphaGammaRDP Adj M α γ :=
  bestRenyiDP_le_iff

/-- Infimum formulation $\gamma_{\mathcal{M}}(\alpha) = \inf\{\gamma : \mathcal{M} \text{ is }
(\alpha, \gamma)\text{-RDP}\}$. -/
theorem bestGamma_eq_sInf (Adj : D → D → Prop) (M : D → Measure X) (α : ℝ) :
    bestGamma Adj M α = sInf {γ : ℝ≥0∞ | IsAlphaGammaRDP Adj M α γ} := by
  refine le_antisymm ?_ ?_
  · exact le_sInf fun γ hγ ↦ bestGamma_le_iff.mpr hγ
  · exact sInf_le (bestGamma_le_iff.mp le_rfl)

/-- Sequential composition of Rényi differential privacy: for independent product composition
$\mathcal{M}_d = \mathcal{M}^{(1)}_d \otimes \mathcal{M}^{(2)}_d$,
$\gamma_{\mathcal{M}}(\alpha) \le \gamma_{\mathcal{M}^{(1)}}(\alpha) +
\gamma_{\mathcal{M}^{(2)}}(\alpha)$. -/
theorem composition_rdp (Adj : D → D → Prop) (M₁ : D → Measure X₁) (M₂ : D → Measure X₂)
    [∀ d, IsProbabilityMeasure (M₁ d)] [∀ d, IsProbabilityMeasure (M₂ d)] (α : ℝ) :
    bestGamma Adj (fun d ↦ (M₁ d).prod (M₂ d)) α ≤ bestGamma Adj M₁ α + bestGamma Adj M₂ α :=
  bestRenyiDP_prod_le Adj M₁ M₂ α

/-- $N_c$-fold independent composition of Rényi differential privacy:
$\gamma_{\mathcal{M}^{\otimes N_c}}(\alpha) \le N_c \, \gamma_{\mathcal{M}}(\alpha)$. -/
theorem pi_composition_rdp (Adj : D → D → Prop) (M : D → Measure X)
    [∀ d, IsProbabilityMeasure (M d)] (α : ℝ) (N_c : ℕ) :
    bestGamma Adj (fun d ↦ Measure.pi fun _ : Fin N_c ↦ M d) α ≤
      (N_c : ℝ≥0∞) * bestGamma Adj M α :=
  bestRenyiDP_pi_le Adj M α N_c

/-- Moments accountant translation from Rényi differential privacy to $(\varepsilon, \delta)$-DP:
$\varepsilon_{\mathcal{M}}(\delta) \le \inf_{\alpha > 1} \bigl(\gamma_{\mathcal{M}}(\alpha) +
\frac{\log(1/\delta)}{\alpha - 1}\bigr)$. -/
theorem moments_accountant_translation {Adj : D → D → Prop} {M : D → Measure X}
    [∀ d, IsProbabilityMeasure (M d)] {d₀ d₁ : D} (hadj : Adj d₀ d₁)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hfin : ∀ α : {a : ℝ // 1 < a}, bestGamma Adj M α.1 ≠ ∞) :
    bestEpsilon Adj M δ ≤
      ⨅ α : {a : ℝ // 1 < a},
        ((bestGamma Adj M α.1).toReal + Real.log (1 / δ) / (α.1 - 1)) :=
  bestApproxDP_le_iInf_renyiDP hadj hδ0 hδ1 hfin

/-- Extended-real moments accountant translation: for every probability mechanism $\mathcal{M}$ and
every $\delta > 0$, without assuming $\delta < 1$ or finiteness of $\gamma_{\mathcal{M}}(\alpha)$
across all orders,
$\inf\{\varepsilon \in \mathbb{R} : \mathcal{M} \text{ is } (\varepsilon, \delta)\text{-DP}\} \le
\inf_{\alpha > 1} \bigl(\gamma_{\mathcal{M}}(\alpha) + \frac{\log(1/\delta)}{\alpha - 1}\bigr)$
in $\overline{\mathbb{R}}$. -/
theorem moments_accountant_translation_ereal {Adj : D → D → Prop} (M : D → Measure X)
    [∀ d, IsProbabilityMeasure (M d)] {δ : ℝ} (hδ : 0 < δ) :
    (⨅ (ε : ℝ) (_ : IsEpsilonDeltaDP Adj M ε δ), (ε : EReal)) ≤
      ⨅ α : {a : ℝ // 1 < a},
        ((bestGamma Adj M α.1 : EReal) + ((Real.log (1 / δ) / (α.1 - 1) : ℝ) : EReal)) := by
  refine le_iInf fun α ↦ ?_
  by_cases htop : bestGamma Adj M α.1 = ∞
  · simp [htop]
  · set γ : ℝ := (bestGamma Adj M α.1).toReal
    have hγ : 0 ≤ γ := ENNReal.toReal_nonneg
    have hR : IsAlphaGammaRDP Adj M α.1 (ENNReal.ofReal γ) := by
      rw [ENNReal.ofReal_toReal htop]
      exact bestGamma_le_iff.mp le_rfl
    have hDP : IsEpsilonDeltaDP Adj M (γ + Real.log (1 / δ) / (α.1 - 1)) δ :=
      hR.isMechanismApproxDP α.2 hγ hδ
    have hcoe : (bestGamma Adj M α.1 : EReal) = (γ : EReal) := by
      rw [← ENNReal.ofReal_toReal htop, EReal.coe_ennreal_ofReal, max_eq_left hγ]
    rw [hcoe, ← EReal.coe_add]
    exact iInf₂_le (γ + Real.log (1 / δ) / (α.1 - 1)) hDP

/-- Fixed-order moments accountant translation from $(\alpha, \gamma)$-RDP to
$\bigl(\gamma + \frac{\log(1/\delta)}{\alpha - 1}, \delta\bigr)$-DP. -/
theorem moments_accountant_fixed_alpha {Adj : D → D → Prop} {M : D → Measure X}
    [∀ d, IsProbabilityMeasure (M d)] {α γ δ : ℝ} (hα : 1 < α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (h : IsAlphaGammaRDP Adj M α (ENNReal.ofReal γ)) :
    IsEpsilonDeltaDP Adj M (γ + Real.log (1 / δ) / (α - 1)) δ :=
  h.isMechanismApproxDP hα hγ hδ

/-- $N_c$-fold composed moments accountant translation: if $M$ is $(\alpha, \gamma)$-RDP with
$\alpha > 1$ and $\gamma \ge 0$, then its $N_c$-fold independent composition is
$\bigl(N_c \gamma + \frac{\log(1/\delta)}{\alpha - 1}, \delta\bigr)$-DP. -/
theorem moments_accountant_pi_fixed_alpha {Adj : D → D → Prop} {M : D → Measure X}
    [∀ d, IsProbabilityMeasure (M d)] {α γ δ : ℝ} (hα : 1 < α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (h : IsAlphaGammaRDP Adj M α (ENNReal.ofReal γ)) (N_c : ℕ) :
    IsEpsilonDeltaDP Adj (fun d ↦ Measure.pi fun _ : Fin N_c ↦ M d)
      ((N_c : ℝ) * γ + Real.log (1 / δ) / (α - 1)) δ := by
  have hpi : IsAlphaGammaRDP Adj (fun d ↦ Measure.pi fun _ : Fin N_c ↦ M d) α
      (ENNReal.ofReal ((N_c : ℝ) * γ)) := by
    rw [isAlphaGammaRDP_def, ENNReal.ofReal_mul (Nat.cast_nonneg N_c), ENNReal.ofReal_natCast]
    exact h.pi N_c
  exact hpi.isMechanismApproxDP hα (mul_nonneg (Nat.cast_nonneg N_c) hγ) hδ

end PrivacyDefinitions

section ShiftAndAdditiveMechanisms

private lemma isProbabilityMeasure_of_measurable_map {Z Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace Y] (P : Measure Z) [IsProbabilityMeasure P]
    {f : Z → Y} (hf : Measurable f) :
    IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma isFiniteMeasure_of_measurable_map {Z Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace Y] (P : Measure Z) [IsFiniteMeasure P]
    {f : Z → Y} (hf : Measurable f) :
    IsFiniteMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ]; exact measure_lt_top P univ⟩

/-- Shifted measure $T_t P_Z$, given as the pushforward of $P_Z$ under $z \mapsto z + t$ (whose
density at $z$ is $f_Z(z - t)$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def shiftMeasure {Z : Type*} [MeasurableSpace Z] [Add Z]
    (t : Z) (P : Measure Z) : Measure Z :=
  P.map (· + t)

/-- Unfolding formula for `shiftMeasure`. -/
lemma shiftMeasure_def {Z : Type*} [MeasurableSpace Z] [Add Z] (t : Z) (P : Measure Z) :
    shiftMeasure t P = P.map (· + t) :=
  rfl

/-- Evaluation of `shiftMeasure` on measurable sets. -/
@[simp, grind =]
lemma shiftMeasure_apply {Z : Type*} [MeasurableSpace Z] [Add Z]
    (t : Z) (P : Measure Z) (ht : Measurable (· + t)) {A : Set Z} (hA : MeasurableSet A) :
    shiftMeasure t P A = P ((· + t) ⁻¹' A) := by
  rw [shiftMeasure_def, Measure.map_apply ht hA]

/-- Shifting preserves probability measures. -/
lemma isProbabilityMeasure_shiftMeasure {Z : Type*} [MeasurableSpace Z] [Add Z]
    [MeasurableAdd Z] (t : Z) (P : Measure Z) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (shiftMeasure t P) :=
  isProbabilityMeasure_of_measurable_map P (measurable_add_const t)

scoped instance instIsProbabilityMeasureShiftMeasure {Z : Type*} [MeasurableSpace Z] [Add Z]
    [MeasurableAdd Z] (t : Z) (P : Measure Z) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (shiftMeasure t P) :=
  isProbabilityMeasure_shiftMeasure t P

/-- Shifting by $0$ leaves a measure unchanged. -/
@[simp, grind =]
lemma shiftMeasure_zero {Z : Type*} [MeasurableSpace Z] [AddZeroClass Z] (P : Measure Z) :
    shiftMeasure (0 : Z) P = P := by
  simp [shiftMeasure_def]

/-- Sequential composition of shifts: $T_{t_2}(T_{t_1} P) = T_{t_1 + t_2} P$. -/
lemma shiftMeasure_add {Z : Type*} [MeasurableSpace Z] [AddSemigroup Z]
    [MeasurableAdd Z] (t₁ t₂ : Z) (P : Measure Z) :
    shiftMeasure t₂ (shiftMeasure t₁ P) = shiftMeasure (t₁ + t₂) P := by
  rw [shiftMeasure_def, shiftMeasure_def, shiftMeasure_def,
    Measure.map_map (measurable_add_const t₂) (measurable_add_const t₁)]
  congr 1
  ext z
  simp [add_assoc]

/-- Linearity of `shiftMeasure` under convex/conic combinations. -/
lemma shiftMeasure_add_smul {Z : Type*} [MeasurableSpace Z] [Add Z]
    [MeasurableAdd Z] (t : Z) (a b : ℝ≥0∞) (P Q : Measure Z) :
    shiftMeasure t (a • P + b • Q) = a • shiftMeasure t P + b • shiftMeasure t Q := by
  have ht : Measurable (· + t) := measurable_add_const t
  rw [shiftMeasure_def, Measure.map_add _ _ ht,
    Measure.map_smul a ht.aemeasurable, Measure.map_smul b ht.aemeasurable]
  rfl

/-- Reflected measure $P_{-Z}$, given as the pushforward of $P_Z$ under $z \mapsto -z$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def reflectMeasure {Z : Type*} [MeasurableSpace Z] [Neg Z] (P : Measure Z) :
    Measure Z :=
  P.map Neg.neg

/-- Unfolding formula for `reflectMeasure`. -/
lemma reflectMeasure_def {Z : Type*} [MeasurableSpace Z] [Neg Z] (P : Measure Z) :
    reflectMeasure P = P.map Neg.neg :=
  rfl

/-- Evaluation of `reflectMeasure` on measurable sets. -/
@[simp, grind =]
lemma reflectMeasure_apply {Z : Type*} [MeasurableSpace Z] [Neg Z]
    [MeasurableNeg Z] (P : Measure Z) {A : Set Z} (hA : MeasurableSet A) :
    reflectMeasure P A = P (Neg.neg ⁻¹' A) := by
  rw [reflectMeasure_def, Measure.map_apply measurable_neg hA]

/-- Reflection preserves probability measures. -/
lemma isProbabilityMeasure_reflectMeasure {Z : Type*} [MeasurableSpace Z] [Neg Z]
    [MeasurableNeg Z] (P : Measure Z) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (reflectMeasure P) :=
  isProbabilityMeasure_of_measurable_map P measurable_neg

scoped instance instIsProbabilityMeasureReflectMeasure {Z : Type*} [MeasurableSpace Z] [Neg Z]
    [MeasurableNeg Z] (P : Measure Z) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (reflectMeasure P) :=
  isProbabilityMeasure_reflectMeasure P

/-- Reflection is an involution: $(P_{-Z})_{-Z} = P_Z$. -/
@[simp, grind =]
lemma reflectMeasure_reflectMeasure {Z : Type*} [MeasurableSpace Z] [InvolutiveNeg Z]
    [MeasurableNeg Z] (P : Measure Z) :
    reflectMeasure (reflectMeasure P) = P := by
  rw [reflectMeasure_def, reflectMeasure_def, Measure.map_map measurable_neg measurable_neg]
  simp

/-- Reflection commutes with shifts up to sign negation: $T_t(P_{-Z}) = (T_{-t} P_Z)_{-Z}$. -/
lemma shiftMeasure_reflectMeasure {Z : Type*} [MeasurableSpace Z] [AddCommGroup Z]
    [MeasurableAdd Z] [MeasurableNeg Z] (t : Z) (P : Measure Z) :
    shiftMeasure t (reflectMeasure P) = reflectMeasure (shiftMeasure (-t) P) := by
  rw [shiftMeasure_def, reflectMeasure_def, reflectMeasure_def, shiftMeasure_def,
    Measure.map_map (measurable_add_const t) measurable_neg,
    Measure.map_map measurable_neg (measurable_add_const (-t))]
  congr 1
  ext z
  simp [add_comm]

/-- Linearity of `reflectMeasure` under conic combinations. -/
lemma reflectMeasure_add_smul {Z : Type*} [MeasurableSpace Z] [Neg Z]
    [MeasurableNeg Z] (a b : ℝ≥0∞) (P Q : Measure Z) :
    reflectMeasure (a • P + b • Q) = a • reflectMeasure P + b • reflectMeasure Q := by
  rw [reflectMeasure_def, Measure.map_add _ _ measurable_neg,
    Measure.map_smul a measurable_neg.aemeasurable,
    Measure.map_smul b measurable_neg.aemeasurable]
  rfl

/-- Query sensitivity bound: $\Vert q(d) - q(d')\Vert \le s$ for all neighboring datasets
$d \sim d'$. -/
@[expose, nolint defsWithUnderscore]
def HasQuerySensitivity {D Z : Type*} [NormedAddCommGroup Z]
    (Adj : D → D → Prop) (q : D → Z) (s : ℝ) : Prop :=
  ∀ ⦃d d' : D⦄, Adj d d' → ‖q d - q d'‖ ≤ s

/-- Unfolding formula for `HasQuerySensitivity`. -/
lemma hasQuerySensitivity_def {D Z : Type*} [NormedAddCommGroup Z]
    (Adj : D → D → Prop) (q : D → Z) (s : ℝ) :
    HasQuerySensitivity Adj q s = (∀ ⦃d d' : D⦄, Adj d d' → ‖q d - q d'‖ ≤ s) :=
  rfl

/-- Characterization of `HasQuerySensitivity`. -/
@[simp, grind =]
lemma hasQuerySensitivity_iff {D Z : Type*} [NormedAddCommGroup Z]
    {Adj : D → D → Prop} {q : D → Z} {s : ℝ} :
    HasQuerySensitivity Adj q s ↔ ∀ ⦃d d' : D⦄, Adj d d' → ‖q d - q d'‖ ≤ s :=
  Iff.rfl

/-- Additive noise mechanism $\mathcal{M}(d) = q(d) + Z$ where $Z \sim P_Z$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def additiveMechanism {D Z : Type*} [MeasurableSpace Z] [Add Z]
    (q : D → Z) (P_Z : Measure Z) (d : D) : Measure Z :=
  P_Z.map (· + q d)

/-- Unfolding formula for `additiveMechanism`. -/
lemma additiveMechanism_def {D Z : Type*} [MeasurableSpace Z] [Add Z]
    (q : D → Z) (P_Z : Measure Z) (d : D) :
    additiveMechanism q P_Z d = P_Z.map (· + q d) :=
  rfl

/-- Evaluation of `additiveMechanism` on measurable sets. -/
@[simp, grind =]
lemma additiveMechanism_apply {D Z : Type*} [MeasurableSpace Z] [Add Z]
    [MeasurableAdd Z] (q : D → Z) (P_Z : Measure Z) (d : D) {A : Set Z} (hA : MeasurableSet A) :
    additiveMechanism q P_Z d A = P_Z ((· + q d) ⁻¹' A) := by
  rw [additiveMechanism_def, Measure.map_apply (measurable_add_const (q d)) hA]

/-- Additive noise mechanisms preserve probability measures. -/
lemma isProbabilityMeasure_additiveMechanism {D Z : Type*} [MeasurableSpace Z] [Add Z]
    [MeasurableAdd Z] (q : D → Z) (P_Z : Measure Z) [IsProbabilityMeasure P_Z] (d : D) :
    IsProbabilityMeasure (additiveMechanism q P_Z d) :=
  isProbabilityMeasure_of_measurable_map P_Z (measurable_add_const (q d))

scoped instance instIsProbabilityMeasureAdditiveMechanism {D Z : Type*} [MeasurableSpace Z] [Add Z]
    [MeasurableAdd Z] (q : D → Z) (P_Z : Measure Z) [IsProbabilityMeasure P_Z] (d : D) :
    IsProbabilityMeasure (additiveMechanism q P_Z d) :=
  isProbabilityMeasure_additiveMechanism q P_Z d

/-- Invariance of `hellingerIntegral` under measurable equivalences. -/
theorem hellingerIntegral_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (α : ℝ) (e : X ≃ᵐ Y) :
    hellingerIntegral α (μ.map e) (ν.map e) = hellingerIntegral α μ ν := by
  rcases lt_or_ge α 0 with hα | hα
  · rw [hellingerIntegral_of_neg hα, hellingerIntegral_of_neg hα]
  · rcases le_or_gt α 1 with hα1 | hα1
    · refine le_antisymm ?_ (hellingerIntegral_le_map hα hα1 e.measurable)
      have hback := hellingerIntegral_le_map (μ := μ.map e) (ν := ν.map e) hα hα1 e.symm.measurable
      simpa [Measure.map_map e.symm.measurable e.measurable] using hback
    · refine le_antisymm (hellingerIntegral_map_le hα1 e.measurable) ?_
      have hback := hellingerIntegral_map_le (μ := μ.map e) (ν := ν.map e) hα1 e.symm.measurable
      simpa [Measure.map_map e.symm.measurable e.measurable] using hback

/-- Translation invariance of the Hellinger integral for additive noise mechanisms:
$H_\alpha(\mathcal{M}(d) \Vert \mathcal{M}(d')) = H_\alpha(P_Z \Vert T_{q(d') - q(d)} P_Z)$. -/
theorem hellingerIntegral_additiveMechanism_eq_shift {D Z : Type*} [MeasurableSpace Z]
    [AddCommGroup Z] [MeasurableAdd Z] (q : D → Z) (P_Z : Measure Z) [IsFiniteMeasure P_Z]
    (α : ℝ) (d d' : D) :
    hellingerIntegral α (additiveMechanism q P_Z d) (additiveMechanism q P_Z d') =
      hellingerIntegral α P_Z (shiftMeasure (q d' - q d) P_Z) := by
  let e : Z ≃ᵐ Z := MeasurableEquiv.addRight (-q d)
  have h1 : (additiveMechanism q P_Z d).map e = P_Z := by
    rw [additiveMechanism_def, Measure.map_map e.measurable (measurable_add_const (q d))]
    simp [e]
  have h2 : (additiveMechanism q P_Z d').map e = shiftMeasure (q d' - q d) P_Z := by
    rw [additiveMechanism_def, shiftMeasure_def,
      Measure.map_map e.measurable (measurable_add_const (q d'))]
    congr 1
    ext z
    simp [e, sub_eq_add_neg, add_assoc]
  have hf1 : IsFiniteMeasure (additiveMechanism q P_Z d) :=
    isFiniteMeasure_of_measurable_map P_Z (measurable_add_const (q d))
  have hf2 : IsFiniteMeasure (additiveMechanism q P_Z d') :=
    isFiniteMeasure_of_measurable_map P_Z (measurable_add_const (q d'))
  rw [← hellingerIntegral_map_measurableEquiv α e, h1, h2]

/-- Translation invariance of Rényi divergence for additive noise mechanisms:
$D_\alpha(\mathcal{M}(d) \Vert \mathcal{M}(d')) = D_\alpha(P_Z \Vert T_{q(d') - q(d)} P_Z)$. -/
theorem renyiDiv_additiveMechanism_eq_shift {D Z : Type*} [MeasurableSpace Z]
    [AddCommGroup Z] [MeasurableAdd Z] (q : D → Z) (P_Z : Measure Z) [IsProbabilityMeasure P_Z]
    (α : ℝ≥0∞) (d d' : D) :
    renyiDiv α (additiveMechanism q P_Z d) (additiveMechanism q P_Z d') =
      renyiDiv α P_Z (shiftMeasure (q d' - q d) P_Z) := by
  let e : Z ≃ᵐ Z := MeasurableEquiv.addRight (-q d)
  have h1 : (additiveMechanism q P_Z d).map e = P_Z := by
    rw [additiveMechanism_def, Measure.map_map e.measurable (measurable_add_const (q d))]
    simp [e]
  have h2 : (additiveMechanism q P_Z d').map e = shiftMeasure (q d' - q d) P_Z := by
    rw [additiveMechanism_def, shiftMeasure_def,
      Measure.map_map e.measurable (measurable_add_const (q d'))]
    congr 1
    ext z
    simp [e, sub_eq_add_neg, add_assoc]
  rw [← renyiDiv_map_measurableEquiv α e, h1, h2]

/-- Reduction of additive noise mechanism RDP to worst-case shifted noise divergence over
$\Vert t\Vert \le s$. -/
theorem isAlphaGammaRDP_additiveMechanism_of_forall_shift {D Z : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup Z] [BorelSpace Z] {Adj : D → D → Prop} {q : D → Z} {s : ℝ}
    (hs : HasQuerySensitivity Adj q s) (P_Z : Measure Z) [IsProbabilityMeasure P_Z]
    (α : ℝ) (γ : ℝ≥0∞)
    (hshift : ∀ t : Z, ‖t‖ ≤ s → renyiDiv (ENNReal.ofReal α) P_Z (shiftMeasure t P_Z) ≤ γ) :
    IsAlphaGammaRDP Adj (additiveMechanism q P_Z) α γ := by
  rw [isAlphaGammaRDP_iff]
  intro d d' hdd'
  rw [renyiDiv_additiveMechanism_eq_shift]
  apply hshift
  rw [norm_sub_rev]
  exact hs hdd'

end ShiftAndAdditiveMechanisms

section DensityHellinger

/-- Evaluation of $H_\alpha(\rho_f \Vert \rho_g)$ for $\alpha > 1$ when $\rho_f = f \cdot \nu$ and
$\rho_g = g \cdot \nu$ have everywhere strictly positive finite real densities $f, g > 0$ with
respect to a $\sigma$-finite measure $\nu$:
$H_\alpha(\rho_f \Vert \rho_g) = \int f(x)^\alpha g(x)^{1 - \alpha} \, d\nu(x)$. -/
theorem hellingerIntegral_withDensity_pos {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [SigmaFinite ν] {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfpos : ∀ x, 0 < f x) (hgpos : ∀ x, 0 < g x)
    {α : ℝ} (hα : 1 < α) :
    hellingerIntegral α
        (ν.withDensity fun x ↦ ENNReal.ofReal (f x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (g x)) =
      ∫⁻ x, ENNReal.ofReal (f x ^ α * g x ^ (1 - α)) ∂ν := by
  let P := ν.withDensity fun x ↦ ENNReal.ofReal (f x)
  let Q := ν.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hf_meas : Measurable fun x ↦ ENNReal.ofReal (f x) := hf.ennreal_ofReal
  have hg_meas : Measurable fun x ↦ ENNReal.ofReal (g x) := hg.ennreal_ofReal
  have hQν : ν ≪ Q := Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ by
    have hlint : ∫⁻ x in s, ENNReal.ofReal (g x) ∂ν = 0 := by
      simpa [Q, withDensity_apply _ hs] using hQs
    have hae : ∀ᵐ x ∂(ν.restrict s), ENNReal.ofReal (g x) = 0 :=
      (lintegral_eq_zero_iff' hg_meas.aemeasurable).mp hlint
    rw [ae_restrict_iff' hs] at hae
    have hnot : ∀ᵐ x ∂ν, x ∉ s :=
      hae.mono fun x hx hxs ↦ (ENNReal.ofReal_pos.mpr (hgpos x)).ne' (hx hxs)
    simpa using ae_iff.mp hnot
  have hPQ : P ≪ Q := (withDensity_absolutelyContinuous ν _).trans hQν
  rw [hellingerIntegral_of_one_lt_of_ac hα hPQ]
  have hQ_rn : Q.rnDeriv ν =ᵐ[ν] fun x ↦ ENNReal.ofReal (g x) :=
    Measure.rnDeriv_withDensity₀ ν hg_meas.aemeasurable
  have hP_rn_nu : P.rnDeriv ν =ᵐ[ν] fun x ↦ ENNReal.ofReal (f x) :=
    Measure.rnDeriv_withDensity₀ ν hf_meas.aemeasurable
  have hchain : P.rnDeriv ν =ᵐ[ν] fun x ↦ P.rnDeriv Q x * Q.rnDeriv ν x :=
    (Measure.rnDeriv_mul_rnDeriv hPQ).symm
  have hdiv_ae : P.rnDeriv Q =ᵐ[ν] fun x ↦ ENNReal.ofReal (f x) / ENNReal.ofReal (g x) := by
    filter_upwards [hP_rn_nu, hQ_rn, hchain] with x hPx hQx hmul
    have hg0 : ENNReal.ofReal (g x) ≠ 0 := (ENNReal.ofReal_pos.mpr (hgpos x)).ne'
    have hgtop : ENNReal.ofReal (g x) ≠ ∞ := ENNReal.ofReal_ne_top
    rw [hPx, hQx, mul_comm] at hmul
    exact (ENNReal.eq_div_iff hg0 hgtop).mpr hmul.symm
  have hdiv_ae_Q : P.rnDeriv Q =ᵐ[Q] fun x ↦ ENNReal.ofReal (f x) / ENNReal.ofReal (g x) :=
    (withDensity_absolutelyContinuous ν _) hdiv_ae
  calc
    ∫⁻ x, P.rnDeriv Q x ^ α ∂Q
        = ∫⁻ x, (ENNReal.ofReal (f x) / ENNReal.ofReal (g x)) ^ α ∂Q :=
      lintegral_congr_ae (hdiv_ae_Q.mono fun x hx ↦ by dsimp; rw [hx])
    _ = ∫⁻ x, ENNReal.ofReal (g x) * (ENNReal.ofReal (f x) / ENNReal.ofReal (g x)) ^ α ∂ν :=
      lintegral_withDensity_eq_lintegral_mul ν hg_meas ((hf_meas.div hg_meas).pow_const α)
    _ = ∫⁻ x, ENNReal.ofReal (f x ^ α * g x ^ (1 - α)) ∂ν := by
      refine lintegral_congr_ae (ae_of_all ν fun x ↦ ?_)
      dsimp only
      have hfx : 0 < f x := hfpos x
      have hgx : 0 < g x := hgpos x
      have hrpow : ENNReal.ofReal (f x / g x) ^ α = ENNReal.ofReal ((f x / g x) ^ α) :=
        ENNReal.ofReal_rpow_of_pos (div_pos hfx hgx)
      rw [← ENNReal.ofReal_div_of_pos hgx, hrpow, ← ENNReal.ofReal_mul hgx.le]
      congr 1
      rw [Real.div_rpow hfx.le hgx.le]
      have hsub : (1 : ℝ) - α = (-α) + 1 := by ring
      rw [hsub, Real.rpow_add hgx, Real.rpow_neg hgx.le, Real.rpow_one]
      ring

end DensityHellinger

section StandardDiscreteMechanisms

/-- Discrete Gaussian mechanism $\mathcal{M}_{\mathcal{N}_{\mathbb{Z}}}(d) =
\mathcal{N}_{\mathbb{Z}}(q(d), \sigma^2)$ for integer-valued queries. -/
@[expose, nolint defsWithUnderscore]
noncomputable def discreteGaussianMechanism {D : Type*} (q : D → ℤ) (σ : ℝ) (d : D) :
    Measure ℤ :=
  discreteGaussianMeasure (q d) σ

/-- Unfolding formula for `discreteGaussianMechanism`. -/
lemma discreteGaussianMechanism_def {D : Type*} (q : D → ℤ) (σ : ℝ) (d : D) :
    discreteGaussianMechanism q σ d = discreteGaussianMeasure (q d) σ :=
  rfl

/-- `discreteGaussianMechanism` is an additive noise mechanism with centered discrete Gaussian
noise $\mathcal{N}_{\mathbb{Z}}(0, \sigma^2)$. -/
theorem discreteGaussianMechanism_eq_additive {D : Type*} (q : D → ℤ) (σ : ℝ) (d : D) :
    discreteGaussianMechanism q σ d = additiveMechanism q (discreteGaussianMeasure 0 σ) d := by
  rw [discreteGaussianMechanism_def, additiveMechanism_def, map_add_const_discreteGaussianMeasure,
    zero_add]

/-- Centered Discrete Laplace distribution $\mathrm{Lap}_{\mathbb{Z}}(0, t)$ with parameter
$q = e^{-1/t}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def discreteLaplaceNoise (t : ℝ) : Measure ℤ :=
  discreteLaplaceMeasure 0 (Real.exp (-1 / t))

/-- Unfolding formula for `discreteLaplaceNoise`. -/
lemma discreteLaplaceNoise_def (t : ℝ) :
    discreteLaplaceNoise t = discreteLaplaceMeasure 0 (Real.exp (-1 / t)) :=
  rfl

/-- For $t > 0$, `discreteLaplaceNoise t` is a probability measure on $\mathbb{Z}$. -/
lemma isProbabilityMeasure_discreteLaplaceNoise {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (discreteLaplaceNoise t) := by
  refine isProbabilityMeasure_discreteLaplaceMeasure 0 (Real.exp_pos _).le ?_
  rw [Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by norm_num) ht

/-- Exact singleton mass formula for the centered Discrete Laplace distribution:
$P(x) = \frac{e^{1/t} - 1}{e^{1/t} + 1} e^{-|x|/t}$ for $x \in \mathbb{Z}$ and $t > 0$. -/
theorem discreteLaplaceNoise_singleton {t : ℝ} (ht : 0 < t) (x : ℤ) :
    (discreteLaplaceNoise t).real {x} =
      ((Real.exp (1 / t) - 1) / (Real.exp (1 / t) + 1)) * Real.exp (-(|x| : ℝ) / t) := by
  have hq0 : 0 ≤ Real.exp (-1 / t) := (Real.exp_pos _).le
  have hq1 : Real.exp (-1 / t) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) ht.le)
  rw [discreteLaplaceNoise_def, discreteLaplaceMeasure_real_singleton 0 hq0 hq1 x,
    discreteLaplaceWeightReal_def, sub_zero]
  have hexp_inv : Real.exp (-1 / t) = (Real.exp (1 / t))⁻¹ := by
    rw [← Real.exp_neg, neg_div]
  have hpos : 0 < Real.exp (1 / t) := Real.exp_pos (1 / t)
  have hpow : Real.exp (-1 / t) ^ x.natAbs = Real.exp (-(|x| : ℝ) / t) := by
    rw [← Real.exp_nat_mul, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    ring_nf
  rw [hpow, hexp_inv]
  field_simp [hpos.ne']

/-- Discrete Laplace mechanism $\mathcal{M}_{\mathrm{Lap}_{\mathbb{Z}}}(d) =
\mathrm{Lap}_{\mathbb{Z}}(q(d), t)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def discreteLaplaceMechanism {D : Type*} (q : D → ℤ) (t : ℝ) (d : D) :
    Measure ℤ :=
  discreteLaplaceMeasure (q d) (Real.exp (-1 / t))

/-- Unfolding formula for `discreteLaplaceMechanism`. -/
lemma discreteLaplaceMechanism_def {D : Type*} (q : D → ℤ) (t : ℝ) (d : D) :
    discreteLaplaceMechanism q t d = discreteLaplaceMeasure (q d) (Real.exp (-1 / t)) :=
  rfl

/-- `discreteLaplaceMechanism` is an additive noise mechanism with centered Discrete Laplace noise
$\mathrm{Lap}_{\mathbb{Z}}(0, t)$. -/
theorem discreteLaplaceMechanism_eq_additive {D : Type*} (q : D → ℤ) (t : ℝ) (d : D) :
    discreteLaplaceMechanism q t d = additiveMechanism q (discreteLaplaceNoise t) d := by
  rw [discreteLaplaceMechanism_def, additiveMechanism_def, discreteLaplaceNoise_def,
    map_add_const_discreteLaplaceMeasure, zero_add]

/-- Non-vacuity witness: on `ℤ` with identity query `q(d) = d`, unit-sensitivity adjacency
`|d - d'| ≤ 1`, and Discrete Gaussian noise $\mathcal{N}_{\mathbb{Z}}(0, 1)$, the additive
mechanism is a well-defined probability mechanism with translation-invariant Rényi divergence. -/
lemma exists_additiveMechanism_rdp_witness :
    ∃ (P_Z : Measure ℤ) (_ : IsProbabilityMeasure P_Z),
      HasQuerySensitivity (fun d d' : ℤ ↦ ‖d - d'‖ ≤ (1 : ℝ)) (fun d : ℤ ↦ d) 1 ∧
      ∀ d d' : ℤ,
        renyiDiv (ENNReal.ofReal 2) (additiveMechanism id P_Z d) (additiveMechanism id P_Z d') =
          renyiDiv (ENNReal.ofReal 2) P_Z (shiftMeasure (d' - d) P_Z) := by
  have hp : IsProbabilityMeasure (discreteGaussianMeasure 0 1) :=
    isProbabilityMeasure_discreteGaussianMeasure 0 zero_lt_one
  refine ⟨discreteGaussianMeasure 0 1, hp, fun d d' h ↦ h,
    fun d d' ↦ renyiDiv_additiveMechanism_eq_shift id (discreteGaussianMeasure 0 1) _ d d'⟩

end StandardDiscreteMechanisms

end Papers.arxiv_2504_14730
