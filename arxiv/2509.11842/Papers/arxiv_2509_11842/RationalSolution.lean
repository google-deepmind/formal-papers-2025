module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erdal Catak, Mustafa Mullahasanoglu, "More
   solutions to the decoration transformation", arXiv:2509.11842 (v1),
   https://arxiv.org/abs/2509.11842v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexGammaPair
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.DeBrangesWilson
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2509_11842.DecorationDefs

/-!
# Rational Solution to the Decoration Transformation

Formalizes Section 2.3 ("Rational solution") of *More solutions to the decoration
transformation* (`arXiv:2509.11842v1`), deriving the integrable rational lattice spin model
solution to the decoration transformation from the complex
de Branges--Wilson integral (`Complex.deBrangesWilson_integral`).

## Main declarations

* `Papers.arxiv_2509_11842.ratBoltzmann`: four-factor complex gamma pair Boltzmann weight
  (`\label{integrableB4}`, Eq. (20)), with `_def`, `@[simp, grind =] _apply`, and outer-spin
  symmetry `ratBoltzmann_symm` proved under standard Lean axioms.
* `Papers.arxiv_2509_11842.ratParamsA`, `Papers.arxiv_2509_11842.ratParamsU`: continuous
  and discrete parameter specializations (Eqs. (21)--(22)), with `_def`, component `@[simp]`
  lemmas, `ratParamsA_sum`, and `ratParamsU_sum`.
* `Papers.arxiv_2509_11842.ratSelfInteraction`, `Papers.arxiv_2509_11842.ratFactor`,
  `Papers.arxiv_2509_11842.ratContour`: self-interaction $S(\sigma_0)$ and spin-independent
  factor $\mathcal{R}(p_1, p_2)$ (`\label{self4}`, Eq. (23)), with `_def`,
  `@[simp, grind =] ratSelfInteraction_apply`, `ratFactor_comm`, and the real contour functional
  `ratContour` from `\label{hyper44}`.
* `Papers.arxiv_2509_11842.rat_complexPairGamma_neg_right`,
  `Papers.arxiv_2509_11842.rat_complexPairGamma_reflection`: index-negation and second
  reflection identities (`\label{gamma}`, Eq. (19)), proved under standard Lean axioms via
  `Complex.complexPairGamma_neg_right` and `Complex.complexPairGamma_reflection`.
* `Papers.arxiv_2509_11842.rat_integrand_eq`, `Papers.arxiv_2509_11842.rat_rhs_eq`:
  exact integrand and right-hand side identifications with `Complex.deBrangesWilsonIntegrand` and
  `Complex.deBrangesWilsonRHS`, proved under standard Lean axioms.
* `Papers.arxiv_2509_11842.rat_decorationSolution`,
  `Papers.arxiv_2509_11842.rat_decorationSolution_swap`: reduction of
  `Complex.deBrangesWilson_integral` to `IsDecorationSolution` (depending on
  `Complex.deBrangesWilson_integral`), and outer-spin symmetry under parameter exchange.
* `Papers.arxiv_2509_11842.rat_decorationSolution_witness`,
  `Papers.arxiv_2509_11842.rat_decorationSolution_witness_solution`: concrete joint
  satisfiability witness ($\alpha_1 = \alpha_2 = i / 4$, $\beta_1 = \beta_2 = 0$,
  $x_1 = x_2 = 0$, $m_1 = m_2 = 0$) verifying all strip and gamma nonvanishing hypotheses jointly
  with `ratFactor ≠ 0` and `ratBoltzmann ≠ 0` under standard Lean axioms, and deriving
  `IsDecorationSolution` together with nonvanishing of the right-hand side.

## Source correspondence and notation remarks

* `main.tex` (`arXiv:2509.11842v1`), Section 2.3:
  - Eq. (`\label{hyper44}`, Eq. (15)): `ratContour`, `rat_integrand_eq`, `rat_rhs_eq`,
    `rat_decorationSolution`.
  - Footnote 1 (`\gamma_h` lens limit remark, Eqs. (16)--(17)): expository heuristic remark
    describing a formal $r \to \infty$ dimensional reduction from the lens hyperbolic gamma
    function; it is not invoked by any formal derivation in Section 2.3, and its parameter pair
    lies outside `PaperLib.EllipticGamma.hyperbolicGamma`'s
    $\mathrm{Im}(\omega_1 / \omega_2) > 0$ domain.
  - Eq. (`\label{Cgamma}`, Eq. (18)): `Complex.complexPairGamma`.
  - Eq. (`\label{gamma}`, Eq. (19)): `rat_complexPairGamma_neg_right`,
    `rat_complexPairGamma_reflection`.
  - Eq. (`\label{integrableB4}`, Eq. (20)): `ratBoltzmann`.
    Note: `main.tex` Eq. (20) writes $W_{\alpha, \beta}$ as shorthand for $W_{\alpha_i, \beta_i}$
    and writes $(v_i, v_0)$ for the discrete spin components $(m_i, m_0)$ used in Eqs.
    (21)--(22) and Section 2.
  - Eqs. (21)--(22) (lines 245--252): `ratParamsA`, `ratParamsU`.
  - Eq. (`\label{self4}`, Eq. (23)): `ratSelfInteraction`, `ratFactor`.
    Note: `main.tex` Eq. (23) writes $v_0^2$ for the central discrete spin square $m_0^2$ and
    $\mathcal{R}(\alpha, \beta)$ as shorthand for $\mathcal{R}((\alpha_1, \beta_1),
    (\alpha_2, \beta_2))$.

## Formalization Notes

None (the suppressed parameter subscripts and discrete spin notation $v_i \leftrightarrow m_i$
in Section 2.3 are benign notational shorthands noted above).
-/

public section

namespace Papers.arxiv_2509_11842

open scoped BigOperators

/-! ### Private Algebraic Helpers -/

private lemma prod_Ioi_fin_four (f : Fin 4 → Fin 4 → ℂ) :
    (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, f i j) =
      f 0 1 * f 0 2 * f 0 3 * f 1 2 * f 1 3 * f 2 3 := by
  rw [Fin.prod_univ_four]
  have h0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have h1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have h2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have h3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  rw [h0, h1, h2, h3]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  rw [Finset.prod_insert (by decide), Finset.prod_singleton]
  rw [Finset.prod_singleton, Finset.prod_empty, mul_one]
  ring

private lemma complexPairGamma_neg_I_mul_real_zero_ne_zero {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    Complex.complexPairGamma (-Complex.I * (c : ℂ)) 0 ≠ 0 := by
  have hnum : (((0 : ℤ) : ℂ) + Complex.I * (-Complex.I * (c : ℂ))) / 2 =
      ((c / 2 : ℝ) : ℂ) := by
    calc (((0 : ℤ) : ℂ) + Complex.I * (-Complex.I * (c : ℂ))) / 2
        = (-(Complex.I * Complex.I) * (c : ℂ)) / 2 := by push_cast; ring
      _ = ((c / 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring
  have hden : 1 + (((0 : ℤ) : ℂ) - Complex.I * (-Complex.I * (c : ℂ))) / 2 =
      ((1 - c / 2 : ℝ) : ℂ) := by
    calc 1 + (((0 : ℤ) : ℂ) - Complex.I * (-Complex.I * (c : ℂ))) / 2
        = 1 + ((Complex.I * Complex.I) * (c : ℂ)) / 2 := by push_cast; ring
      _ = ((1 - c / 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring
  refine Complex.complexPairGamma_ne_zero ?_ ?_
  · rw [hnum]
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    simp only [Complex.ofReal_re]
    linarith
  · rw [hden]
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    simp only [Complex.ofReal_re]
    linarith

/-! ### Boltzmann Weight, Parameters, Self-Interaction, and Contour -/

section Definitions

/-- The rational Boltzmann weight $W_{(\alpha, \beta)}(\sigma_1, \sigma_2)$ defined as the
fourfold product of `Complex.complexPairGamma` over sign choices `±σ₁ ± σ₂`. -/
noncomputable def ratBoltzmann (p : ℂ × ℤ) (σ₁ σ₂ : ℝ × ℤ) : ℂ :=
  Complex.complexPairGamma (-p.1 + (σ₁.1 : ℂ) + (σ₂.1 : ℂ)) (-p.2 + σ₁.2 + σ₂.2) *
    Complex.complexPairGamma (-p.1 + (σ₁.1 : ℂ) - (σ₂.1 : ℂ)) (-p.2 + σ₁.2 - σ₂.2) *
    Complex.complexPairGamma (-p.1 - (σ₁.1 : ℂ) + (σ₂.1 : ℂ)) (-p.2 - σ₁.2 + σ₂.2) *
    Complex.complexPairGamma (-p.1 - (σ₁.1 : ℂ) - (σ₂.1 : ℂ)) (-p.2 - σ₁.2 - σ₂.2)

/-- Unapplied defining equality for `Papers.arxiv_2509_11842.ratBoltzmann`. -/
theorem ratBoltzmann_def :
    ratBoltzmann = fun (p : ℂ × ℤ) (σ₁ σ₂ : ℝ × ℤ) ↦
      Complex.complexPairGamma (-p.1 + (σ₁.1 : ℂ) + (σ₂.1 : ℂ)) (-p.2 + σ₁.2 + σ₂.2) *
        Complex.complexPairGamma (-p.1 + (σ₁.1 : ℂ) - (σ₂.1 : ℂ)) (-p.2 + σ₁.2 - σ₂.2) *
        Complex.complexPairGamma (-p.1 - (σ₁.1 : ℂ) + (σ₂.1 : ℂ)) (-p.2 - σ₁.2 + σ₂.2) *
        Complex.complexPairGamma (-p.1 - (σ₁.1 : ℂ) - (σ₂.1 : ℂ)) (-p.2 - σ₁.2 - σ₂.2) := by
  ext p σ₁ σ₂
  rw [ratBoltzmann]

/-- Pointwise evaluation formula for `Papers.arxiv_2509_11842.ratBoltzmann`. -/
@[simp, grind =]
theorem ratBoltzmann_apply (p : ℂ × ℤ) (σ₁ σ₂ : ℝ × ℤ) :
    ratBoltzmann p σ₁ σ₂ =
      Complex.complexPairGamma (-p.1 + (σ₁.1 : ℂ) + (σ₂.1 : ℂ)) (-p.2 + σ₁.2 + σ₂.2) *
        Complex.complexPairGamma (-p.1 + (σ₁.1 : ℂ) - (σ₂.1 : ℂ)) (-p.2 + σ₁.2 - σ₂.2) *
        Complex.complexPairGamma (-p.1 - (σ₁.1 : ℂ) + (σ₂.1 : ℂ)) (-p.2 - σ₁.2 + σ₂.2) *
        Complex.complexPairGamma (-p.1 - (σ₁.1 : ℂ) - (σ₂.1 : ℂ)) (-p.2 - σ₁.2 - σ₂.2) := by
  rw [ratBoltzmann]

/-- Outer-spin symmetry of the rational Boltzmann weight under swapping `σ₁ ↔ σ₂`. -/
theorem ratBoltzmann_symm (p : ℂ × ℤ) (σ₁ σ₂ : ℝ × ℤ) :
    ratBoltzmann p σ₁ σ₂ = ratBoltzmann p σ₂ σ₁ := by
  simp only [ratBoltzmann_apply]
  have h1 : -p.1 + (σ₁.1 : ℂ) + (σ₂.1 : ℂ) = -p.1 + (σ₂.1 : ℂ) + (σ₁.1 : ℂ) := by ring
  have h2 : -p.1 + (σ₁.1 : ℂ) - (σ₂.1 : ℂ) = -p.1 - (σ₂.1 : ℂ) + (σ₁.1 : ℂ) := by ring
  have h3 : -p.1 - (σ₁.1 : ℂ) + (σ₂.1 : ℂ) = -p.1 + (σ₂.1 : ℂ) - (σ₁.1 : ℂ) := by ring
  have h4 : -p.1 - (σ₁.1 : ℂ) - (σ₂.1 : ℂ) = -p.1 - (σ₂.1 : ℂ) - (σ₁.1 : ℂ) := by ring
  have u1 : -p.2 + σ₁.2 + σ₂.2 = -p.2 + σ₂.2 + σ₁.2 := by ring
  have u2 : -p.2 + σ₁.2 - σ₂.2 = -p.2 - σ₂.2 + σ₁.2 := by ring
  have u3 : -p.2 - σ₁.2 + σ₂.2 = -p.2 + σ₂.2 - σ₁.2 := by ring
  have u4 : -p.2 - σ₁.2 - σ₂.2 = -p.2 - σ₂.2 - σ₁.2 := by ring
  rw [h1, h2, h3, h4, u1, u2, u3, u4]
  ring

/-- Continuous parameter specialization `a : Fin 4 → ℂ` given by
`![(x₁ : ℂ) - α₁, -(x₁ : ℂ) - α₁, (x₂ : ℂ) - α₂, -(x₂ : ℂ) - α₂]`. -/
noncomputable def ratParamsA (α₁ α₂ : ℂ) (x₁ x₂ : ℝ) : Fin 4 → ℂ :=
  ![(x₁ : ℂ) - α₁, -(x₁ : ℂ) - α₁, (x₂ : ℂ) - α₂, -(x₂ : ℂ) - α₂]

/-- Defining equality for `Papers.arxiv_2509_11842.ratParamsA`. -/
theorem ratParamsA_def (α₁ α₂ : ℂ) (x₁ x₂ : ℝ) :
    ratParamsA α₁ α₂ x₁ x₂ =
      ![(x₁ : ℂ) - α₁, -(x₁ : ℂ) - α₁, (x₂ : ℂ) - α₂, -(x₂ : ℂ) - α₂] := by
  rw [ratParamsA]

/-- Zeroth component of `Papers.arxiv_2509_11842.ratParamsA`. -/
@[simp]
theorem ratParamsA_zero (α₁ α₂ : ℂ) (x₁ x₂ : ℝ) :
    ratParamsA α₁ α₂ x₁ x₂ 0 = (x₁ : ℂ) - α₁ := by
  rw [ratParamsA_def]; rfl

/-- First component of `Papers.arxiv_2509_11842.ratParamsA`. -/
@[simp]
theorem ratParamsA_one (α₁ α₂ : ℂ) (x₁ x₂ : ℝ) :
    ratParamsA α₁ α₂ x₁ x₂ 1 = -(x₁ : ℂ) - α₁ := by
  rw [ratParamsA_def]; rfl

/-- Second component of `Papers.arxiv_2509_11842.ratParamsA`. -/
@[simp]
theorem ratParamsA_two (α₁ α₂ : ℂ) (x₁ x₂ : ℝ) :
    ratParamsA α₁ α₂ x₁ x₂ 2 = (x₂ : ℂ) - α₂ := by
  rw [ratParamsA_def]; rfl

/-- Third component of `Papers.arxiv_2509_11842.ratParamsA`. -/
@[simp]
theorem ratParamsA_three (α₁ α₂ : ℂ) (x₁ x₂ : ℝ) :
    ratParamsA α₁ α₂ x₁ x₂ 3 = -(x₂ : ℂ) - α₂ := by
  rw [ratParamsA_def]; rfl

/-- Sum of the four specialized continuous parameters (`∑ i, a i = -2 * (α₁ + α₂)`). -/
theorem ratParamsA_sum (α₁ α₂ : ℂ) (x₁ x₂ : ℝ) :
    (∑ i : Fin 4, ratParamsA α₁ α₂ x₁ x₂ i) = -2 * (α₁ + α₂) := by
  rw [Fin.sum_univ_four]
  simp only [ratParamsA_zero, ratParamsA_one, ratParamsA_two, ratParamsA_three]
  ring

/-- Discrete parameter specialization `u : Fin 4 → ℤ` given by
`![m₁ - β₁, -m₁ - β₁, m₂ - β₂, -m₂ - β₂]`. -/
def ratParamsU (β₁ β₂ m₁ m₂ : ℤ) : Fin 4 → ℤ :=
  ![m₁ - β₁, -m₁ - β₁, m₂ - β₂, -m₂ - β₂]

/-- Defining equality for `Papers.arxiv_2509_11842.ratParamsU`. -/
theorem ratParamsU_def (β₁ β₂ m₁ m₂ : ℤ) :
    ratParamsU β₁ β₂ m₁ m₂ = ![m₁ - β₁, -m₁ - β₁, m₂ - β₂, -m₂ - β₂] := by
  rw [ratParamsU]

/-- Zeroth component of `Papers.arxiv_2509_11842.ratParamsU`. -/
@[simp]
theorem ratParamsU_zero (β₁ β₂ m₁ m₂ : ℤ) : ratParamsU β₁ β₂ m₁ m₂ 0 = m₁ - β₁ := by
  rw [ratParamsU_def]; rfl

/-- First component of `Papers.arxiv_2509_11842.ratParamsU`. -/
@[simp]
theorem ratParamsU_one (β₁ β₂ m₁ m₂ : ℤ) : ratParamsU β₁ β₂ m₁ m₂ 1 = -m₁ - β₁ := by
  rw [ratParamsU_def]; rfl

/-- Second component of `Papers.arxiv_2509_11842.ratParamsU`. -/
@[simp]
theorem ratParamsU_two (β₁ β₂ m₁ m₂ : ℤ) : ratParamsU β₁ β₂ m₁ m₂ 2 = m₂ - β₂ := by
  rw [ratParamsU_def]; rfl

/-- Third component of `Papers.arxiv_2509_11842.ratParamsU`. -/
@[simp]
theorem ratParamsU_three (β₁ β₂ m₁ m₂ : ℤ) : ratParamsU β₁ β₂ m₁ m₂ 3 = -m₂ - β₂ := by
  rw [ratParamsU_def]; rfl

/-- Sum of the four specialized discrete parameters (`∑ i, u i = -2 * (β₁ + β₂)`). -/
theorem ratParamsU_sum (β₁ β₂ m₁ m₂ : ℤ) :
    (∑ i : Fin 4, ratParamsU β₁ β₂ m₁ m₂ i) = -2 * (β₁ + β₂) := by
  rw [Fin.sum_univ_four]
  simp only [ratParamsU_zero, ratParamsU_one, ratParamsU_two, ratParamsU_three]
  ring

/-- Central-spin self-interaction `S(σ₀) = (σ₀.1 : ℂ) ^ 2 + (σ₀.2 : ℂ) ^ 2` of the rational
lattice spin model. -/
noncomputable def ratSelfInteraction (σ₀ : ℝ × ℤ) : ℂ :=
  (σ₀.1 : ℂ) ^ 2 + (σ₀.2 : ℂ) ^ 2

/-- Unapplied defining equality for `Papers.arxiv_2509_11842.ratSelfInteraction`. -/
theorem ratSelfInteraction_def :
    ratSelfInteraction = fun σ₀ : ℝ × ℤ ↦ (σ₀.1 : ℂ) ^ 2 + (σ₀.2 : ℂ) ^ 2 := by
  ext σ₀
  rw [ratSelfInteraction]

/-- Pointwise evaluation formula for `Papers.arxiv_2509_11842.ratSelfInteraction`. -/
@[simp, grind =]
theorem ratSelfInteraction_apply (σ₀ : ℝ × ℤ) :
    ratSelfInteraction σ₀ = (σ₀.1 : ℂ) ^ 2 + (σ₀.2 : ℂ) ^ 2 := by
  rw [ratSelfInteraction]

/-- Spin-independent prefactor `R(p₁, p₂)` of the rational decoration transformation, built from
`Complex.complexPairGamma` at doubled negated spectral parameters. -/
noncomputable def ratFactor (p₁ p₂ : ℂ × ℤ) : ℂ :=
  (Complex.complexPairGamma (-2 * p₁.1) (-2 * p₁.2) *
      Complex.complexPairGamma (-2 * p₂.1) (-2 * p₂.2)) /
    Complex.complexPairGamma (-2 * (p₁.1 + p₂.1)) (-2 * (p₁.2 + p₂.2))

/-- Defining equality for `Papers.arxiv_2509_11842.ratFactor`. -/
theorem ratFactor_def (p₁ p₂ : ℂ × ℤ) :
    ratFactor p₁ p₂ =
      (Complex.complexPairGamma (-2 * p₁.1) (-2 * p₁.2) *
          Complex.complexPairGamma (-2 * p₂.1) (-2 * p₂.2)) /
        Complex.complexPairGamma (-2 * (p₁.1 + p₂.1)) (-2 * (p₁.2 + p₂.2)) := by
  rw [ratFactor]

/-- Symmetry of `Papers.arxiv_2509_11842.ratFactor` in its two spectral parameters. -/
theorem ratFactor_comm (p₁ p₂ : ℂ × ℤ) : ratFactor p₁ p₂ = ratFactor p₂ p₁ := by
  simp only [ratFactor_def, mul_comm, add_comm]

/-- Continuous spin contour functional `f ↦ (8 * Real.pi : ℂ)⁻¹ * ∫ z : ℝ, f z` on the real
axis. -/
noncomputable def ratContour (f : ℝ → ℂ) : ℂ :=
  (8 * Real.pi : ℂ)⁻¹ * ∫ z : ℝ, f z

/-- Defining equality for `Papers.arxiv_2509_11842.ratContour`. -/
theorem ratContour_def (f : ℝ → ℂ) :
    ratContour f = (8 * Real.pi : ℂ)⁻¹ * ∫ z : ℝ, f z := by
  rw [ratContour]

end Definitions

/-! ### Complex Gamma Reflection Properties -/

section Reflection

/-- First reflection (index-negation) property of `Complex.complexPairGamma` away from integer
poles of `(n + I * x) / 2`. -/
theorem rat_complexPairGamma_neg_right {x : ℂ} {n : ℤ}
    (hx : ∀ k : ℤ, ((n : ℂ) + Complex.I * x) / 2 ≠ (k : ℂ)) :
    Complex.complexPairGamma x (-n) = (-1 : ℂ) ^ n * Complex.complexPairGamma x n :=
  Complex.complexPairGamma_neg_right hx

/-- Second reflection property of `Complex.complexPairGamma` under `x ↦ -x - 2 * I` away from
Gamma poles. -/
theorem rat_complexPairGamma_reflection {x : ℂ} {n : ℤ}
    (h₁ : Complex.Gamma (((n : ℂ) + Complex.I * x) / 2) ≠ 0)
    (h₂ : Complex.Gamma (1 + ((n : ℂ) - Complex.I * x) / 2) ≠ 0) :
    Complex.complexPairGamma x n * Complex.complexPairGamma (-x - 2 * Complex.I) n = 1 :=
  Complex.complexPairGamma_reflection h₁ h₂

end Reflection

/-! ### Reduction of the Complex de Branges--Wilson Integral to Decoration Transformation -/

section Reduction

/-- Exact pointwise identification of the scaled rational decoration integrand with
`Complex.deBrangesWilsonIntegrand` under the parameter specializations `ratParamsA` and
`ratParamsU`. -/
theorem rat_integrand_eq (α₁ α₂ : ℂ) (x₁ x₂ z : ℝ) (β₁ β₂ m₁ m₂ y : ℤ) :
    (8 * Real.pi : ℂ)⁻¹ *
        (ratSelfInteraction (z, y) * ratBoltzmann (α₁, β₁) (x₁, m₁) (z, y) *
          ratBoltzmann (α₂, β₂) (x₂, m₂) (z, y)) =
      Complex.deBrangesWilsonIntegrand (ratParamsA α₁ α₂ x₁ x₂)
        (ratParamsU β₁ β₂ m₁ m₂) y z := by
  rw [ratSelfInteraction_apply, ratBoltzmann_apply, ratBoltzmann_apply,
    Complex.deBrangesWilsonIntegrand_apply, Fin.prod_univ_four]
  simp only [ratParamsA_zero, ratParamsA_one, ratParamsA_two, ratParamsA_three,
    ratParamsU_zero, ratParamsU_one, ratParamsU_two, ratParamsU_three]
  rw [show -α₁ + (x₁ : ℂ) + (z : ℂ) = (x₁ : ℂ) - α₁ + (z : ℂ) by ring,
    show -α₁ + (x₁ : ℂ) - (z : ℂ) = (x₁ : ℂ) - α₁ - (z : ℂ) by ring,
    show -α₁ - (x₁ : ℂ) + (z : ℂ) = -(x₁ : ℂ) - α₁ + (z : ℂ) by ring,
    show -α₁ - (x₁ : ℂ) - (z : ℂ) = -(x₁ : ℂ) - α₁ - (z : ℂ) by ring,
    show -α₂ + (x₂ : ℂ) + (z : ℂ) = (x₂ : ℂ) - α₂ + (z : ℂ) by ring,
    show -α₂ + (x₂ : ℂ) - (z : ℂ) = (x₂ : ℂ) - α₂ - (z : ℂ) by ring,
    show -α₂ - (x₂ : ℂ) + (z : ℂ) = -(x₂ : ℂ) - α₂ + (z : ℂ) by ring,
    show -α₂ - (x₂ : ℂ) - (z : ℂ) = -(x₂ : ℂ) - α₂ - (z : ℂ) by ring,
    show -β₁ + m₁ + y = m₁ - β₁ + y by ring,
    show -β₁ + m₁ - y = m₁ - β₁ - y by ring,
    show -β₁ - m₁ + y = -m₁ - β₁ + y by ring,
    show -β₁ - m₁ - y = -m₁ - β₁ - y by ring,
    show -β₂ + m₂ + y = m₂ - β₂ + y by ring,
    show -β₂ + m₂ - y = m₂ - β₂ - y by ring,
    show -β₂ - m₂ + y = -m₂ - β₂ + y by ring,
    show -β₂ - m₂ - y = -m₂ - β₂ - y by ring,
    inv_mul_eq_div]
  ring

/-- Exact unconditional identification of `Complex.deBrangesWilsonRHS` under `ratParamsA` and
`ratParamsU` with `ratFactor (α₁, β₁) (α₂, β₂) * ratBoltzmann ((α₁, β₁) + (α₂, β₂)) ...`. -/
theorem rat_rhs_eq (α₁ α₂ : ℂ) (x₁ x₂ : ℝ) (β₁ β₂ m₁ m₂ : ℤ) :
    Complex.deBrangesWilsonRHS (ratParamsA α₁ α₂ x₁ x₂) (ratParamsU β₁ β₂ m₁ m₂) =
      ratFactor (α₁, β₁) (α₂, β₂) *
        ratBoltzmann ((α₁, β₁) + (α₂, β₂)) (x₁, m₁) (x₂, m₂) := by
  rw [Complex.deBrangesWilsonRHS_apply, ratParamsA_sum, ratParamsU_sum, prod_Ioi_fin_four]
  simp only [ratParamsA_zero, ratParamsA_one, ratParamsA_two, ratParamsA_three,
    ratParamsU_zero, ratParamsU_one, ratParamsU_two, ratParamsU_three,
    ratFactor_def, ratBoltzmann_apply, Prod.fst_add, Prod.snd_add]
  rw [show ((x₁ : ℂ) - α₁) + (-(x₁ : ℂ) - α₁) = -2 * α₁ by ring,
    show ((x₂ : ℂ) - α₂) + (-(x₂ : ℂ) - α₂) = -2 * α₂ by ring,
    show ((x₁ : ℂ) - α₁) + ((x₂ : ℂ) - α₂) = -(α₁ + α₂) + (x₁ : ℂ) + (x₂ : ℂ) by ring,
    show ((x₁ : ℂ) - α₁) + (-(x₂ : ℂ) - α₂) = -(α₁ + α₂) + (x₁ : ℂ) - (x₂ : ℂ) by ring,
    show (-(x₁ : ℂ) - α₁) + ((x₂ : ℂ) - α₂) = -(α₁ + α₂) - (x₁ : ℂ) + (x₂ : ℂ) by ring,
    show (-(x₁ : ℂ) - α₁) + (-(x₂ : ℂ) - α₂) = -(α₁ + α₂) - (x₁ : ℂ) - (x₂ : ℂ) by ring,
    show (m₁ - β₁) + (-m₁ - β₁) = -2 * β₁ by ring,
    show (m₂ - β₂) + (-m₂ - β₂) = -2 * β₂ by ring,
    show (m₁ - β₁) + (m₂ - β₂) = -(β₁ + β₂) + m₁ + m₂ by ring,
    show (m₁ - β₁) + (-m₂ - β₂) = -(β₁ + β₂) + m₁ - m₂ by ring,
    show (-m₁ - β₁) + (m₂ - β₂) = -(β₁ + β₂) - m₁ + m₂ by ring,
    show (-m₁ - β₁) + (-m₂ - β₂) = -(β₁ + β₂) - m₁ - m₂ by ring]
  ring

/-- The rational lattice spin model satisfies the decoration transformation
(`IsDecorationSolution`) under the convergence strip conditions `0 < α₁.im`, `0 < α₂.im`,
`α₁.im + α₂.im < 1` and the gamma denominator nonvanishing conditions of
`Complex.deBrangesWilson_integral`. -/
theorem rat_decorationSolution {α₁ α₂ : ℂ} {x₁ x₂ : ℝ} {β₁ β₂ m₁ m₂ : ℤ}
    (hα₁ : 0 < α₁.im) (hα₂ : 0 < α₂.im) (hsum : α₁.im + α₂.im < 1)
    (hden_pair : ∀ i j : Fin 4, i < j →
      Complex.Gamma (1 + (((ratParamsU β₁ β₂ m₁ m₂ i + ratParamsU β₁ β₂ m₁ m₂ j : ℤ) : ℂ) -
        Complex.I * (ratParamsA α₁ α₂ x₁ x₂ i + ratParamsA α₁ α₂ x₁ x₂ j)) / 2) ≠ 0)
    (hden_sum₁ : Complex.Gamma (-((β₁ + β₂ : ℤ) : ℂ) - Complex.I * (α₁ + α₂)) ≠ 0)
    (hden_sum₂ : Complex.Gamma (1 - ((β₁ + β₂ : ℤ) : ℂ) + Complex.I * (α₁ + α₂)) ≠ 0) :
    IsDecorationSolution ratContour (· + ·) ratBoltzmann ratSelfInteraction ratFactor
      (α₁, β₁) (α₂, β₂) (x₁, m₁) (x₂, m₂) := by
  let a := ratParamsA α₁ α₂ x₁ x₂
  let u := ratParamsU β₁ β₂ m₁ m₂
  have ha : ∀ i : Fin 4, (a i).im < 0 := by
    intro i
    fin_cases i <;> simp [a, hα₁, hα₂]
  have hbal : -2 < ∑ i : Fin 4, (a i).im := by
    rw [Fin.sum_univ_four]
    simp only [a, ratParamsA_zero, ratParamsA_one, ratParamsA_two, ratParamsA_three,
      Complex.sub_im, Complex.neg_im, Complex.ofReal_im, zero_sub, neg_zero]
    linarith
  have hsum₁' :
      Complex.Gamma (((((∑ i : Fin 4, u i : ℤ) : ℂ) + Complex.I * ∑ i : Fin 4, a i) / 2)) ≠
        0 := by
    have harg : ((((∑ i : Fin 4, u i : ℤ) : ℂ) + Complex.I * ∑ i : Fin 4, a i) / 2) =
        -((β₁ + β₂ : ℤ) : ℂ) - Complex.I * (α₁ + α₂) := by
      simp only [u, a, ratParamsU_sum, ratParamsA_sum]
      push_cast
      ring
    rwa [harg]
  have hsum₂' :
      Complex.Gamma
          (1 + ((((∑ i : Fin 4, u i : ℤ) : ℂ) - Complex.I * ∑ i : Fin 4, a i) / 2)) ≠
        0 := by
    have harg : 1 + ((((∑ i : Fin 4, u i : ℤ) : ℂ) - Complex.I * ∑ i : Fin 4, a i) / 2) =
        1 - ((β₁ + β₂ : ℤ) : ℂ) + Complex.I * (α₁ + α₂) := by
      simp only [u, a, ratParamsU_sum, ratParamsA_sum]
      push_cast
      ring
    rwa [harg]
  have hint := Complex.deBrangesWilson_integral ha hbal hden_pair hsum₁' hsum₂'
  rw [isDecorationSolution_def, ← rat_rhs_eq α₁ α₂ x₁ x₂ β₁ β₂ m₁ m₂, ← hint]
  refine tsum_congr fun y ↦ ?_
  rw [ratContour_def, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  exact rat_integrand_eq α₁ α₂ x₁ x₂ z β₁ β₂ m₁ m₂ y

/-- Outer-spin and spectral-parameter swap symmetry for any rational decoration solution. -/
theorem rat_decorationSolution_swap {p₁ p₂ : ℂ × ℤ} {σ₁ σ₂ : ℝ × ℤ}
    (hsol : IsDecorationSolution ratContour (· + ·) ratBoltzmann ratSelfInteraction ratFactor
      p₁ p₂ σ₁ σ₂) :
    IsDecorationSolution ratContour (· + ·) ratBoltzmann ratSelfInteraction ratFactor
      p₂ p₁ σ₂ σ₁ :=
  isDecorationSolution_swap (add_comm p₁ p₂) (ratFactor_comm p₁ p₂)
    (ratBoltzmann_symm (p₁ + p₂) σ₁ σ₂) hsol

end Reduction

/-! ### Concrete Joint Non-Vacuity Witness (Standard Lean Axioms) -/

section Witness

/-- Concrete joint non-vacuity witness for the rational decoration transformation at
`α₁ = Complex.I / 4`, `α₂ = Complex.I / 4`, `β₁ = 0`, `β₂ = 0`, `x₁ = 0`, `x₂ = 0`, `m₁ = 0`,
`m₂ = 0`. Proved entirely under standard Lean axioms, verifying all hypotheses of
`rat_decorationSolution` jointly with nonvanishing of `ratFactor` and `ratBoltzmann` at both
`(α₁, β₁)` and `(α₁, β₁) + (α₂, β₂)`. -/
theorem rat_decorationSolution_witness :
    let α₁ : ℂ := Complex.I / 4
    let α₂ : ℂ := Complex.I / 4
    let β₁ : ℤ := 0
    let β₂ : ℤ := 0
    let x₁ : ℝ := 0
    let x₂ : ℝ := 0
    let m₁ : ℤ := 0
    let m₂ : ℤ := 0
    0 < α₁.im ∧ 0 < α₂.im ∧ α₁.im + α₂.im < 1 ∧
      (∀ i j : Fin 4, i < j →
        Complex.Gamma
          (1 + (((ratParamsU β₁ β₂ m₁ m₂ i + ratParamsU β₁ β₂ m₁ m₂ j : ℤ) : ℂ) -
            Complex.I * (ratParamsA α₁ α₂ x₁ x₂ i + ratParamsA α₁ α₂ x₁ x₂ j)) / 2) ≠ 0) ∧
      Complex.Gamma (-((β₁ + β₂ : ℤ) : ℂ) - Complex.I * (α₁ + α₂)) ≠ 0 ∧
      Complex.Gamma (1 - ((β₁ + β₂ : ℤ) : ℂ) + Complex.I * (α₁ + α₂)) ≠ 0 ∧
      ratFactor (α₁, β₁) (α₂, β₂) ≠ 0 ∧
      ratBoltzmann (α₁, β₁) (x₁, m₁) (x₂, m₂) ≠ 0 ∧
      ratBoltzmann ((α₁, β₁) + (α₂, β₂)) (x₁, m₁) (x₂, m₂) ≠ 0 := by
  intro α₁ α₂ β₁ β₂ x₁ x₂ m₁ m₂
  have hα₁ : 0 < α₁.im := by norm_num [α₁]
  have hα₂ : 0 < α₂.im := by norm_num [α₂]
  have hsum : α₁.im + α₂.im < 1 := by norm_num [α₁, α₂]
  have ha_eq : ∀ i : Fin 4, ratParamsA α₁ α₂ x₁ x₂ i = -(Complex.I / 4) := by
    intro i
    fin_cases i <;> simp [ratParamsA_zero, ratParamsA_one, ratParamsA_two, ratParamsA_three,
      α₁, α₂, x₁, x₂]
  have hu_eq : ∀ i : Fin 4, ratParamsU β₁ β₂ m₁ m₂ i = 0 := by
    intro i
    fin_cases i <;> simp [ratParamsU_zero, ratParamsU_one, ratParamsU_two, ratParamsU_three,
      β₁, β₂, m₁, m₂]
  have hden_pair : ∀ i j : Fin 4, i < j →
      Complex.Gamma
        (1 + (((ratParamsU β₁ β₂ m₁ m₂ i + ratParamsU β₁ β₂ m₁ m₂ j : ℤ) : ℂ) -
          Complex.I * (ratParamsA α₁ α₂ x₁ x₂ i + ratParamsA α₁ α₂ x₁ x₂ j)) / 2) ≠ 0 := by
    intro i j _
    rw [ha_eq i, ha_eq j, hu_eq i, hu_eq j]
    have harg : 1 + (((0 + 0 : ℤ) : ℂ) -
        Complex.I * (-(Complex.I / 4) + -(Complex.I / 4))) / 2 = 3 / 4 := by
      calc 1 + (((0 + 0 : ℤ) : ℂ) -
            Complex.I * (-(Complex.I / 4) + -(Complex.I / 4))) / 2
          = 1 + (Complex.I * Complex.I) / 4 := by push_cast; ring
        _ = 3 / 4 := by rw [Complex.I_mul_I]; norm_num
    rw [harg]
    exact Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hden_sum₁ : Complex.Gamma (-((β₁ + β₂ : ℤ) : ℂ) - Complex.I * (α₁ + α₂)) ≠ 0 := by
    have harg : -((β₁ + β₂ : ℤ) : ℂ) - Complex.I * (α₁ + α₂) = 1 / 2 := by
      simp only [β₁, β₂, α₁, α₂]
      ring_nf
      rw [Complex.I_sq]
      norm_num
    rw [harg]
    exact Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hden_sum₂ : Complex.Gamma (1 - ((β₁ + β₂ : ℤ) : ℂ) + Complex.I * (α₁ + α₂)) ≠ 0 := by
    have harg : 1 - ((β₁ + β₂ : ℤ) : ℂ) + Complex.I * (α₁ + α₂) = 1 / 2 := by
      simp only [β₁, β₂, α₁, α₂]
      ring_nf
      rw [Complex.I_sq]
      norm_num
    rw [harg]
    exact Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hg_quarter : Complex.complexPairGamma (-(Complex.I / 4)) 0 ≠ 0 := by
    rw [show -(Complex.I / 4) = -Complex.I * ((1 / 4 : ℝ) : ℂ) by push_cast; ring]
    exact complexPairGamma_neg_I_mul_real_zero_ne_zero (by norm_num) (by norm_num)
  have hg_half : Complex.complexPairGamma (-(Complex.I / 2)) 0 ≠ 0 := by
    rw [show -(Complex.I / 2) = -Complex.I * ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact complexPairGamma_neg_I_mul_real_zero_ne_zero (by norm_num) (by norm_num)
  have hg_one : Complex.complexPairGamma (-Complex.I) 0 ≠ 0 := by
    rw [show -Complex.I = -Complex.I * ((1 : ℝ) : ℂ) by push_cast; ring]
    exact complexPairGamma_neg_I_mul_real_zero_ne_zero (by norm_num) (by norm_num)
  have hfac : ratFactor (α₁, β₁) (α₂, β₂) ≠ 0 := by
    rw [ratFactor_def]
    simp only [α₁, α₂, β₁, β₂]
    rw [show -2 * (Complex.I / 4) = -(Complex.I / 2) by ring,
      show -2 * (Complex.I / 4 + Complex.I / 4) = -Complex.I by ring,
      show (-2 : ℤ) * 0 = 0 by norm_num,
      show (-2 : ℤ) * (0 + 0) = 0 by norm_num]
    exact div_ne_zero (mul_ne_zero hg_half hg_half) hg_one
  have hw1 : ratBoltzmann (α₁, β₁) (x₁, m₁) (x₂, m₂) ≠ 0 := by
    simp only [ratBoltzmann_apply, α₁, β₁, x₁, m₁, x₂, m₂, Complex.ofReal_zero, add_zero,
      sub_zero, neg_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hg_quarter hg_quarter) hg_quarter) hg_quarter
  have hw12 : ratBoltzmann ((α₁, β₁) + (α₂, β₂)) (x₁, m₁) (x₂, m₂) ≠ 0 := by
    simp only [ratBoltzmann_apply, Prod.fst_add, Prod.snd_add, α₁, α₂, β₁, β₂, x₁, m₁, x₂, m₂,
      Complex.ofReal_zero, add_zero, sub_zero, neg_zero]
    rw [show -(Complex.I / 4 + Complex.I / 4) = -(Complex.I / 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hg_half hg_half) hg_half) hg_half
  exact ⟨hα₁, hα₂, hsum, hden_pair, hden_sum₁, hden_sum₂, hfac, hw1, hw12⟩

/-- Non-degenerate concrete evaluation of `rat_decorationSolution` at the witness
`rat_decorationSolution_witness`, deriving `IsDecorationSolution` together with nonvanishing of
the spin-independent prefactor, the composed Boltzmann weight, and the right-hand side. -/
theorem rat_decorationSolution_witness_solution :
    IsDecorationSolution ratContour (· + ·) ratBoltzmann ratSelfInteraction ratFactor
      (Complex.I / 4, (0 : ℤ)) (Complex.I / 4, (0 : ℤ))
      ((0 : ℝ), (0 : ℤ)) ((0 : ℝ), (0 : ℤ)) ∧
      ratFactor (Complex.I / 4, (0 : ℤ)) (Complex.I / 4, (0 : ℤ)) ≠ 0 ∧
      ratBoltzmann ((Complex.I / 4, (0 : ℤ)) + (Complex.I / 4, (0 : ℤ)))
        ((0 : ℝ), (0 : ℤ)) ((0 : ℝ), (0 : ℤ)) ≠ 0 ∧
      ratFactor (Complex.I / 4, (0 : ℤ)) (Complex.I / 4, (0 : ℤ)) *
        ratBoltzmann ((Complex.I / 4, (0 : ℤ)) + (Complex.I / 4, (0 : ℤ)))
          ((0 : ℝ), (0 : ℤ)) ((0 : ℝ), (0 : ℤ)) ≠ 0 := by
  obtain ⟨hα₁, hα₂, hsum, hden_pair, hden_sum₁, hden_sum₂, hfac, _, hw12⟩ :=
    rat_decorationSolution_witness
  exact ⟨rat_decorationSolution hα₁ hα₂ hsum hden_pair hden_sum₁ hden_sum₂,
    hfac, hw12, mul_ne_zero hfac hw12⟩

end Witness

end Papers.arxiv_2509_11842
