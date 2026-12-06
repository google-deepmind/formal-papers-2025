module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Biswas, Mark Dras, Pedro Faustini,
   Natasha Fernandes, Annabelle McIver, Catuscia Palamidessi, Parastoo Sadeghi, "Comparing
   privacy notions for protection against reconstruction attacks in machine learning",
   arXiv:2502.04045 (v1), https://arxiv.org/abs/2502.04045. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04045.Defs
public import Papers.arxiv_2502_04045.BayesCapacity
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Continuous Bayes' Capacity for Gaussian and von Mises–Fisher Mechanisms

Formalization of Sections 5.1–5.4 and Appendices B.6–B.7 of `arXiv:2502.04045v1` under
standard Lean axioms, on canonical `Mathlib` and `TauCeti` measure-theoretic and geometric carriers:

- **Continuous Bayes' capacity (Definition 7, Eq. (14))**: `continuousBayesCapacity`,
  `continuousBayesCapacityOn`, secret-domain monotonicity `continuousBayesCapacityOn_mono`,
  surjective deterministic pre-processing invariance `continuousBayesCapacity_comp_surjective`,
  lower bound `one_le_continuousBayesCapacity`, continuous Miracle-type upper bound
  `continuous_posterior_le_prior_mul_capacity`, and continuous safety ordering
  `IsSaferContinuous` (Definition 6, Section 5.4).
- **Gaussian mechanism Bayes' capacity (Theorem 5, Appendix B.6)**:
  `gaussianCapacityZ`, `gaussianBayesCapacityFormula`, exact closed-form theorem
  `continuousBayesCapacityOn_gaussianMechPDF_closedBall` over closed Euclidean balls
  $\mathbb{B}_R^p$, clipped-gradient bridge `continuousBayesCapacity_gaussianMechPDF_clipVector`,
  and exact counterexample theorems (`gaussianBayesCapacityFormula_lt_printed`,
  `continuousBayesCapacityOn_gaussianMechPDF_ne_printed_dim_one`,
  `continuousBayesCapacityOn_gaussianMechPDF_ne_printed_dim_two`) documenting the uncancelled
  factor of $2$ in the printed statement of `arXiv:2502.04045v1`.
- **von Mises–Fisher mechanism (Algorithm 2, Theorem 6, Appendix B.7)**:
  unit-sphere scaling `scaleUnit` / `scaleUnitSphere`, `vmfScaledPDF`, `vmfBayesCapacityFormula`,
  and exact closed-form theorems `continuousBayesCapacity_vmfMechPDF` and
  `continuousBayesCapacity_vmfScaledPDF`.
- **Comparing DP-SGD mechanisms (Section 5.4) and concrete witnesses**:
  pre-processing reduction `isSaferContinuous_dpsgd_gaussian_vmf_iff` on nonzero clipped
  Euclidean vectors, plus concrete bidirectional separation witnesses on $\mathbb{R}^2$.

## Main declarations

- `Papers.arxiv_2502_04045.continuousBayesCapacity`
- `Papers.arxiv_2502_04045.continuousBayesCapacityOn`
- `Papers.arxiv_2502_04045.IsSaferContinuous`
- `Papers.arxiv_2502_04045.gaussianCapacityZ`
- `Papers.arxiv_2502_04045.gaussianBayesCapacityFormula`
- `Papers.arxiv_2502_04045.gaussianBayesCapacityPrinted`
- `Papers.arxiv_2502_04045.continuousBayesCapacityOn_gaussianMechPDF_closedBall`
- `Papers.arxiv_2502_04045.scaleUnit`
- `Papers.arxiv_2502_04045.scaleUnitSphere`
- `Papers.arxiv_2502_04045.vmfScaledPDF`
- `Papers.arxiv_2502_04045.vmfBayesCapacityFormula`
- `Papers.arxiv_2502_04045.continuousBayesCapacity_vmfMechPDF`
- `Papers.arxiv_2502_04045.continuousBayesCapacity_vmfScaledPDF`
- `Papers.arxiv_2502_04045.isSaferContinuous_dpsgd_gaussian_vmf_iff`

## Source correspondence

- Definition 7 / Eq. (14): `continuousBayesCapacity`, `continuousBayesCapacityOn`.
- Definition 6 / Section 5.4: `IsSaferContinuous`,
  `isSaferContinuous_preproc_iff`, `isSaferContinuous_dpsgd_gaussian_vmf_iff`.
- Theorem 5 / Appendix B.6:
  `continuousBayesCapacityOn_gaussianMechPDF_closedBall`,
  `continuousBayesCapacity_gaussianMechPDF_clipVector`.
- Algorithm 2 / Theorem 6 / Appendix B.7:
  `scaleUnit`, `scaleUnitSphere`, `vmfScaledPDF`, `continuousBayesCapacity_vmfMechPDF`,
  `continuousBayesCapacity_vmfScaledPDF`.

## Formalization notes

In `arXiv:2502.04045v1` (Theorem 5), the printed exterior-integral prefactor
carries an uncancelled factor of $2$ in front of $Z$: the sphere area
$A(\mathbb{S}^{p-1}) = 2 \pi^{p/2} / \Gamma(p/2)$ and the radial Gamma integral's factor $1/2$
cancel to yield $1 / (\Gamma(p/2) 2^{p/2} \sigma^p) \cdot Z$. Both the sharp repaired identity
and compiling counterexamples to the printed expression (at $p = 1, R = 0, \sigma = 1$ and
$p = 2, R = 1, \sigma = 1$) are proved below.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2502_04045

/-! ### Continuous Bayes' Capacity and Safety Ordering -/

section ContinuousBayesCapacity

variable {X X' Y Y₁ Y₂ Y₃ W : Type*}

/-- Continuous Bayes' capacity of a family of output probability densities
$f : X \to Y \to \mathbb{R}$ relative to a reference measure $\mu$ on $Y$:
$\mathcal{C}_{\mathrm{Bayes}}(f) = \int_Y \sup_{x \in X} f(x)(y)\, d\mu(y)$. -/
@[nolint defsWithUnderscore]
noncomputable def continuousBayesCapacity [MeasurableSpace Y]
    (f : X → Y → ℝ) (μ : Measure Y := by volume_tac) : ℝ :=
  ∫ y : Y, (⨆ x : X, f x y) ∂μ

lemma continuousBayesCapacity_def [MeasurableSpace Y]
    (f : X → Y → ℝ) (μ : Measure Y) :
    continuousBayesCapacity f μ = ∫ y : Y, (⨆ x : X, f x y) ∂μ := by rfl

@[simp, grind =]
lemma continuousBayesCapacity_apply [MeasurableSpace Y]
    (f : X → Y → ℝ) (μ : Measure Y) :
    continuousBayesCapacity f μ = ∫ y : Y, (⨆ x : X, f x y) ∂μ := by rfl

/-- Continuous Bayes' capacity of a density family $f : X \to Y \to \mathbb{R}$ restricted to a
secret domain $S \subseteq X$:
$\mathcal{C}_{\mathrm{Bayes}}(f_S) = \int_Y \sup_{x \in S} f(x)(y)\, d\mu(y)$. -/
@[nolint defsWithUnderscore]
noncomputable def continuousBayesCapacityOn [MeasurableSpace Y]
    (S : Set X) (f : X → Y → ℝ) (μ : Measure Y := by volume_tac) : ℝ :=
  ∫ y : Y, (⨆ x : S, f x.1 y) ∂μ

lemma continuousBayesCapacityOn_def [MeasurableSpace Y]
    (S : Set X) (f : X → Y → ℝ) (μ : Measure Y) :
    continuousBayesCapacityOn S f μ = ∫ y : Y, (⨆ x : S, f x.1 y) ∂μ := by rfl

@[simp, grind =]
lemma continuousBayesCapacityOn_apply [MeasurableSpace Y]
    (S : Set X) (f : X → Y → ℝ) (μ : Measure Y) :
    continuousBayesCapacityOn S f μ = ∫ y : Y, (⨆ x : S, f x.1 y) ∂μ := by rfl

/-- Restricting a continuous density family to a subset $S \subseteq X$ agrees with
`continuousBayesCapacity` on `restrictChannel S f`. -/
theorem continuousBayesCapacityOn_eq_restrictChannel [MeasurableSpace Y]
    (S : Set X) (f : X → Y → ℝ) (μ : Measure Y) :
    continuousBayesCapacityOn S f μ = continuousBayesCapacity (restrictChannel S f) μ := by
  rw [continuousBayesCapacityOn_apply, continuousBayesCapacity_apply, restrictChannel_def]

/-- If the pointwise supremum $\sup_{x \in X} f(x)(y)$ agrees $\mu$-almost everywhere with $g(y)$,
then $\mathcal{C}_{\mathrm{Bayes}}(f) = \int_Y g\, d\mu$. -/
theorem continuousBayesCapacity_eq_integral_of_ae [MeasurableSpace Y]
    {f : X → Y → ℝ} {g : Y → ℝ} {μ : Measure Y}
    (h : ∀ᵐ y ∂μ, (⨆ x : X, f x y) = g y) :
    continuousBayesCapacity f μ = ∫ y : Y, g y ∂μ := by
  rw [continuousBayesCapacity_apply]
  exact integral_congr_ae h

/-- If $g(y)$ is $\mu$-almost everywhere an attained upper bound of $x \mapsto f(x)(y)$, then
$\mathcal{C}_{\mathrm{Bayes}}(f) = \int_Y g\, d\mu$. -/
theorem continuousBayesCapacity_eq_of_bddAbove [MeasurableSpace Y]
    {f : X → Y → ℝ} {g : Y → ℝ} {μ : Measure Y}
    (h : ∀ᵐ y ∂μ, (∀ x : X, f x y ≤ g y) ∧ ∃ x : X, f x y = g y) :
    continuousBayesCapacity f μ = ∫ y : Y, g y ∂μ := by
  refine continuousBayesCapacity_eq_integral_of_ae ?_
  filter_upwards [h] with y ⟨hub, ⟨x₀, hx₀⟩⟩
  have hne : Nonempty X := ⟨x₀⟩
  have hbdd : BddAbove (Set.range fun x : X ↦ f x y) :=
    ⟨g y, Set.forall_mem_range.mpr hub⟩
  exact le_antisymm (ciSup_le hub) (hx₀ ▸ le_ciSup hbdd x₀)

/-- Subset form of `continuousBayesCapacity_eq_of_bddAbove`: if $g(y)$ is $\mu$-almost everywhere
an attained upper bound of $x \mapsto f(x)(y)$ over $x \in S$, then
$\mathcal{C}_{\mathrm{Bayes}}(f_S) = \int_Y g\, d\mu$. -/
theorem continuousBayesCapacityOn_eq_of_bddAbove [MeasurableSpace Y]
    {S : Set X} {f : X → Y → ℝ} {g : Y → ℝ} {μ : Measure Y}
    (h : ∀ᵐ y ∂μ, (∀ x : S, f x.1 y ≤ g y) ∧ ∃ x : S, f x.1 y = g y) :
    continuousBayesCapacityOn S f μ = ∫ y : Y, g y ∂μ := by
  rw [continuousBayesCapacityOn_eq_restrictChannel]
  refine continuousBayesCapacity_eq_of_bddAbove ?_
  filter_upwards [h] with y ⟨hub, ⟨x₀, hx₀⟩⟩
  exact ⟨fun x ↦ by rw [restrictChannel_apply]; exact hub x,
    ⟨x₀, by rw [restrictChannel_apply]; exact hx₀⟩⟩

/-- Secret-domain monotonicity of continuous Bayes' capacity: if $S \subseteq S'$ with $S$
nonempty, pointwise boundedness on $S'$, and integrable envelopes, then
$\mathcal{C}_{\mathrm{Bayes}}(f_S) \le \mathcal{C}_{\mathrm{Bayes}}(f_{S'})$. -/
theorem continuousBayesCapacityOn_mono [MeasurableSpace Y]
    {S S' : Set X} {f : X → Y → ℝ} {μ : Measure Y}
    (hS : S.Nonempty) (hSS' : S ⊆ S')
    (hbdd : ∀ y : Y, BddAbove (Set.range fun x : S' ↦ f x.1 y))
    (hintS : Integrable (fun y : Y ↦ ⨆ x : S, f x.1 y) μ)
    (hintS' : Integrable (fun y : Y ↦ ⨆ x : S', f x.1 y) μ) :
    continuousBayesCapacityOn S f μ ≤ continuousBayesCapacityOn S' f μ := by
  have : Nonempty S := hS.to_subtype
  rw [continuousBayesCapacityOn_apply, continuousBayesCapacityOn_apply]
  refine integral_mono hintS hintS' fun y ↦ ?_
  refine ciSup_le fun x ↦ ?_
  exact le_ciSup (hbdd y) ⟨x.1, hSS' x.2⟩

/-- Every density family containing a probability density integrating to $1$ has continuous Bayes'
capacity at least $1$, provided the pointwise supremum is bounded above and integrable. -/
theorem one_le_continuousBayesCapacity [MeasurableSpace Y]
    {f : X → Y → ℝ} {μ : Measure Y} {x₀ : X}
    (hprob : ∫ y : Y, f x₀ y ∂μ = 1)
    (hbdd : ∀ y : Y, BddAbove (Set.range fun x : X ↦ f x y))
    (hint₀ : Integrable (f x₀) μ)
    (hint : Integrable (fun y : Y ↦ ⨆ x : X, f x y) μ) :
    1 ≤ continuousBayesCapacity f μ := by
  rw [← hprob, continuousBayesCapacity_apply]
  exact integral_mono hint₀ hint fun y ↦ le_ciSup (hbdd y) x₀

/-- Subset form of `one_le_continuousBayesCapacity`: if $x_0 \in S$ yields a probability density
integrating to $1$, then $\mathcal{C}_{\mathrm{Bayes}}(f_S) \ge 1$. -/
theorem one_le_continuousBayesCapacityOn [MeasurableSpace Y]
    {S : Set X} {f : X → Y → ℝ} {μ : Measure Y} {x₀ : X} (hx₀ : x₀ ∈ S)
    (hprob : ∫ y : Y, f x₀ y ∂μ = 1)
    (hbdd : ∀ y : Y, BddAbove (Set.range fun x : S ↦ f x.1 y))
    (hint₀ : Integrable (f x₀) μ)
    (hint : Integrable (fun y : Y ↦ ⨆ x : S, f x.1 y) μ) :
    1 ≤ continuousBayesCapacityOn S f μ := by
  rw [← hprob, continuousBayesCapacityOn_apply]
  exact integral_mono hint₀ hint fun y ↦ le_ciSup (hbdd y) ⟨x₀, hx₀⟩

/-- Surjective deterministic pre-processing invariance of continuous Bayes' capacity: if
$\mathrm{preproc} : X \to X'$ is surjective, then
$\mathcal{C}_{\mathrm{Bayes}}(f \circ \mathrm{preproc}) = \mathcal{C}_{\mathrm{Bayes}}(f)$. -/
theorem continuousBayesCapacity_comp_surjective [MeasurableSpace Y]
    {preproc : X → X'} (hsurj : Function.Surjective preproc)
    (f : X' → Y → ℝ) (μ : Measure Y) :
    continuousBayesCapacity (fun x y ↦ f (preproc x) y) μ =
      continuousBayesCapacity f μ := by
  rw [continuousBayesCapacity_apply, continuousBayesCapacity_apply]
  congr 1
  ext y
  change sSup (Set.range fun x : X ↦ f (preproc x) y) = sSup (Set.range fun x' : X' ↦ f x' y)
  congr 1
  ext r
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨preproc x, rfl⟩
  · rintro ⟨x', rfl⟩
    obtain ⟨x, rfl⟩ := hsurj x'
    exact ⟨x, rfl⟩

/-- Subset form of deterministic pre-processing invariance: if $\mathrm{preproc}$ maps $S$ onto
$T$, then $\mathcal{C}_{\mathrm{Bayes}}((f \circ \mathrm{preproc})_S) =
\mathcal{C}_{\mathrm{Bayes}}(f_T)$. -/
theorem continuousBayesCapacityOn_comp_image [MeasurableSpace Y]
    {preproc : X → X'} {S : Set X} {T : Set X'}
    (himg : preproc '' S = T) (f : X' → Y → ℝ) (μ : Measure Y) :
    continuousBayesCapacityOn S (fun x y ↦ f (preproc x) y) μ =
      continuousBayesCapacityOn T f μ := by
  let g : S → T := fun x ↦ ⟨preproc x.1, himg ▸ Set.mem_image_of_mem preproc x.2⟩
  have hg_surj : Function.Surjective g := by
    rintro ⟨y, hy⟩
    rw [← himg] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩
  simpa [continuousBayesCapacityOn_eq_restrictChannel, restrictChannel_apply] using
    continuousBayesCapacity_comp_surjective hg_surj (restrictChannel T f) μ

/-- Continuous Miracle-type upper bound: for any prior measure `prior` on $X$, any nonempty action
space $W$ with nonnegative gain function $g : W \to X \to \mathbb{R}$, and any nonnegative density
family $f : X \to Y \to \mathbb{R}$, the expected posterior $g$-vulnerability is bounded above by
the prior $g$-vulnerability times `continuousBayesCapacity f μ`. -/
theorem continuous_posterior_le_prior_mul_capacity [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty X] [Nonempty W]
    {prior : Measure X} {μ : Measure Y}
    {g : W → X → ℝ} {f : X → Y → ℝ}
    (hg : ∀ w x, 0 ≤ g w x)
    (hf_bdd : ∀ y, BddAbove (Set.range fun x : X ↦ f x y))
    (hf_nn : ∀ x y, 0 ≤ f x y)
    (hg_int : ∀ w, Integrable (g w) prior)
    (hfg_int : ∀ w y, Integrable (fun x ↦ f x y * g w x) prior)
    (hprior_bdd : BddAbove (Set.range fun w : W ↦ ∫ x, g w x ∂prior))
    (hpost_int : Integrable (fun y ↦ ⨆ w : W, ∫ x, f x y * g w x ∂prior) μ)
    (hcap_int : Integrable (fun y ↦ ⨆ x : X, f x y) μ) :
    (∫ y : Y, (⨆ w : W, ∫ x : X, f x y * g w x ∂prior) ∂μ) ≤
      (⨆ w : W, ∫ x : X, g w x ∂prior) * continuousBayesCapacity f μ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rw [continuousBayesCapacity_apply, ← integral_const_mul]
  refine integral_mono hpost_int (hcap_int.const_mul _) fun y ↦ ?_
  have hsup_nn : 0 ≤ ⨆ x : X, f x y := le_trans (hf_nn x₀ y) (le_ciSup (hf_bdd y) x₀)
  refine ciSup_le fun w ↦ ?_
  calc
    ∫ x : X, f x y * g w x ∂prior
      ≤ ∫ x : X, (⨆ x' : X, f x' y) * g w x ∂prior := by
          refine integral_mono (hfg_int w y) ((hg_int w).const_mul _) fun x ↦ ?_
          exact mul_le_mul_of_nonneg_right (le_ciSup (hf_bdd y) x) (hg w x)
    _ = (⨆ x' : X, f x' y) * ∫ x : X, g w x ∂prior := integral_const_mul _ _
    _ = (∫ x : X, g w x ∂prior) * (⨆ x' : X, f x' y) := mul_comm _ _
    _ ≤ (⨆ w' : W, ∫ x : X, g w' x ∂prior) * (⨆ x' : X, f x' y) :=
          mul_le_mul_of_nonneg_right (le_ciSup hprior_bdd w) hsup_nn

/-- Strict safety ordering against reconstruction threats for continuous mechanisms sharing a
common secret domain $X$: $f_1$ is safer than $f_2$ iff
$\mathcal{C}_{\mathrm{Bayes}}(f_1) < \mathcal{C}_{\mathrm{Bayes}}(f_2)$. -/
@[nolint defsWithUnderscore]
def IsSaferContinuous [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (f₁ : X → Y₁ → ℝ) (μ₁ : Measure Y₁) (f₂ : X → Y₂ → ℝ) (μ₂ : Measure Y₂) : Prop :=
  continuousBayesCapacity f₁ μ₁ < continuousBayesCapacity f₂ μ₂

lemma isSaferContinuous_def [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (f₁ : X → Y₁ → ℝ) (μ₁ : Measure Y₁) (f₂ : X → Y₂ → ℝ) (μ₂ : Measure Y₂) :
    IsSaferContinuous f₁ μ₁ f₂ μ₂ =
      (continuousBayesCapacity f₁ μ₁ < continuousBayesCapacity f₂ μ₂) := by rfl

@[simp, grind =]
lemma isSaferContinuous_iff [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {f₁ : X → Y₁ → ℝ} {μ₁ : Measure Y₁} {f₂ : X → Y₂ → ℝ} {μ₂ : Measure Y₂} :
    IsSaferContinuous f₁ μ₁ f₂ μ₂ ↔
      continuousBayesCapacity f₁ μ₁ < continuousBayesCapacity f₂ μ₂ := Iff.rfl

lemma IsSaferContinuous.irrefl [MeasurableSpace Y] (f : X → Y → ℝ) (μ : Measure Y) :
    ¬ IsSaferContinuous f μ f μ :=
  lt_irrefl (continuousBayesCapacity f μ)

lemma IsSaferContinuous.asymm [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {f₁ : X → Y₁ → ℝ} {μ₁ : Measure Y₁} {f₂ : X → Y₂ → ℝ} {μ₂ : Measure Y₂}
    (h : IsSaferContinuous f₁ μ₁ f₂ μ₂) :
    ¬ IsSaferContinuous f₂ μ₂ f₁ μ₁ :=
  lt_asymm h

lemma IsSaferContinuous.trans [MeasurableSpace Y₁] [MeasurableSpace Y₂] [MeasurableSpace Y₃]
    {f₁ : X → Y₁ → ℝ} {μ₁ : Measure Y₁}
    {f₂ : X → Y₂ → ℝ} {μ₂ : Measure Y₂}
    {f₃ : X → Y₃ → ℝ} {μ₃ : Measure Y₃}
    (h₁₂ : IsSaferContinuous f₁ μ₁ f₂ μ₂) (h₂₃ : IsSaferContinuous f₂ μ₂ f₃ μ₃) :
    IsSaferContinuous f₁ μ₁ f₃ μ₃ :=
  lt_trans h₁₂ h₂₃

/-- Comparing two continuous mechanisms sharing a surjective deterministic pre-processing
$\mathrm{preproc} : X \to X'$ reduces strictly to comparing the post-processing noise mechanisms
on $X'$. -/
theorem isSaferContinuous_preproc_iff [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {preproc : X → X'} (hsurj : Function.Surjective preproc)
    (f₁ : X' → Y₁ → ℝ) (μ₁ : Measure Y₁) (f₂ : X' → Y₂ → ℝ) (μ₂ : Measure Y₂) :
    IsSaferContinuous (fun x y ↦ f₁ (preproc x) y) μ₁ (fun x y ↦ f₂ (preproc x) y) μ₂ ↔
      IsSaferContinuous f₁ μ₁ f₂ μ₂ := by
  simp only [isSaferContinuous_iff, continuousBayesCapacity_comp_surjective hsurj]

end ContinuousBayesCapacity

/-! ### Continuous Bayes' Capacity for the Gaussian Mechanism -/

section GaussianBayesCapacity

/-- Binomial-Gamma sum
$Z = \sum_{i=0}^{p-1} \Gamma\!\left(\frac{p-i}{2}\right)(\sqrt{2}\,\sigma)^{p-i}
\binom{p-1}{i} R^i$ arising from the exterior radial integral of the isotropic Gaussian mechanism
over a closed Euclidean ball of radius $R$ in $\mathbb{R}^p$. -/
@[nolint defsWithUnderscore]
noncomputable def gaussianCapacityZ (p : ℕ) (R σ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range p,
    Real.Gamma (((p : ℝ) - (i : ℝ)) / 2) * (Real.sqrt 2 * σ) ^ (p - i) *
      ((p - 1).choose i : ℝ) * R ^ i

lemma gaussianCapacityZ_def (p : ℕ) (R σ : ℝ) :
    gaussianCapacityZ p R σ =
      ∑ i ∈ Finset.range p,
        Real.Gamma (((p : ℝ) - (i : ℝ)) / 2) * (Real.sqrt 2 * σ) ^ (p - i) *
          ((p - 1).choose i : ℝ) * R ^ i := by rfl

@[simp, grind =]
lemma gaussianCapacityZ_apply (p : ℕ) (R σ : ℝ) :
    gaussianCapacityZ p R σ =
      ∑ i ∈ Finset.range p,
        Real.Gamma (((p : ℝ) - (i : ℝ)) / 2) * (Real.sqrt 2 * σ) ^ (p - i) *
          ((p - 1).choose i : ℝ) * R ^ i := by rfl

/-- Exact closed-form continuous Bayes' capacity of the isotropic $p$-dimensional Gaussian
mechanism with parameter $\sigma > 0$ over a closed Euclidean ball of radius $R \ge 0$:
$\frac{1}{\Gamma(p/2) 2^{p/2} \sigma^p} Z + \frac{R^p}{\Gamma(p/2 + 1) 2^{p/2} \sigma^p}$. -/
@[nolint defsWithUnderscore]
noncomputable def gaussianBayesCapacityFormula (p : ℕ) (R σ : ℝ) : ℝ :=
  1 / (Real.Gamma ((p : ℝ) / 2) * 2 ^ ((p : ℝ) / 2) * σ ^ p) * gaussianCapacityZ p R σ +
    R ^ p / (Real.Gamma ((p : ℝ) / 2 + 1) * 2 ^ ((p : ℝ) / 2) * σ ^ p)

lemma gaussianBayesCapacityFormula_def (p : ℕ) (R σ : ℝ) :
    gaussianBayesCapacityFormula p R σ =
      1 / (Real.Gamma ((p : ℝ) / 2) * 2 ^ ((p : ℝ) / 2) * σ ^ p) * gaussianCapacityZ p R σ +
        R ^ p / (Real.Gamma ((p : ℝ) / 2 + 1) * 2 ^ ((p : ℝ) / 2) * σ ^ p) := by rfl

@[simp, grind =]
lemma gaussianBayesCapacityFormula_apply (p : ℕ) (R σ : ℝ) :
    gaussianBayesCapacityFormula p R σ =
      1 / (Real.Gamma ((p : ℝ) / 2) * 2 ^ ((p : ℝ) / 2) * σ ^ p) * gaussianCapacityZ p R σ +
        R ^ p / (Real.Gamma ((p : ℝ) / 2 + 1) * 2 ^ ((p : ℝ) / 2) * σ ^ p) := by rfl

/-- The formula as printed in `arXiv:2502.04045v1`, carrying an uncancelled factor of $2$ in front
of the exterior-integral term $Z$. -/
@[nolint defsWithUnderscore]
noncomputable def gaussianBayesCapacityPrinted (p : ℕ) (R σ : ℝ) : ℝ :=
  2 / (Real.Gamma ((p : ℝ) / 2) * 2 ^ ((p : ℝ) / 2) * σ ^ p) * gaussianCapacityZ p R σ +
    R ^ p / (Real.Gamma ((p : ℝ) / 2 + 1) * 2 ^ ((p : ℝ) / 2) * σ ^ p)

lemma gaussianBayesCapacityPrinted_def (p : ℕ) (R σ : ℝ) :
    gaussianBayesCapacityPrinted p R σ =
      2 / (Real.Gamma ((p : ℝ) / 2) * 2 ^ ((p : ℝ) / 2) * σ ^ p) * gaussianCapacityZ p R σ +
        R ^ p / (Real.Gamma ((p : ℝ) / 2 + 1) * 2 ^ ((p : ℝ) / 2) * σ ^ p) := by rfl

@[simp, grind =]
lemma gaussianBayesCapacityPrinted_apply (p : ℕ) (R σ : ℝ) :
    gaussianBayesCapacityPrinted p R σ =
      2 / (Real.Gamma ((p : ℝ) / 2) * 2 ^ ((p : ℝ) / 2) * σ ^ p) * gaussianCapacityZ p R σ +
        R ^ p / (Real.Gamma ((p : ℝ) / 2 + 1) * 2 ^ ((p : ℝ) / 2) * σ ^ p) := by rfl

private lemma gaussianMechPDF_denom_eq (p : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (Real.sqrt (2 * Real.pi * σ ^ 2)) ^ p =
      2 ^ ((p : ℝ) / 2) * Real.pi ^ ((p : ℝ) / 2) * σ ^ p := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le,
    mul_pow, mul_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_natCast (Real.pi ^ _),
    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul Real.pi_pos.le]
  have hhalf : (1 : ℝ) / 2 * (p : ℝ) = (p : ℝ) / 2 := by ring
  rw [hhalf]

private lemma gaussianMechPDF_denom_pos (p : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    0 < (Real.sqrt (2 * Real.pi * σ ^ 2)) ^ p := by
  have h1 : 0 < Real.sqrt (2 * Real.pi * σ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  positivity

private lemma gaussianMechPDF_nonneg (p : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (x y : EuclideanSpace ℝ (Fin p)) :
    0 ≤ gaussianMechPDF p σ x y := by
  rw [gaussianMechPDF_apply]
  exact div_nonneg (Real.exp_pos _).le (gaussianMechPDF_denom_pos p hσ).le

private lemma integrable_gaussianMechPDF (p : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin p)) :
    Integrable (gaussianMechPDF p σ x) (volume : Measure (EuclideanSpace ℝ (Fin p))) := by
  have hcont : Continuous (gaussianMechPDF p σ x) := by
    rw [gaussianMechPDF_def]
    fun_prop
  have hmeas : AEStronglyMeasurable (gaussianMechPDF p σ x) volume :=
    hcont.aestronglyMeasurable
  have hfin : HasFiniteIntegral (gaussianMechPDF p σ x) volume := by
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y ↦
      gaussianMechPDF_nonneg p hσ x y)]
    have hprob := gaussianMechMeasure_eq_withDensity p hσ x
    have h1 : (gaussianMechMeasure p σ x) Set.univ = 1 := measure_univ
    rw [hprob, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    rw [h1]
    exact ENNReal.one_lt_top
  exact ⟨hmeas, hfin⟩

/-- Every isotropic Gaussian density integrates to $1$ over $\mathbb{R}^p$. -/
theorem integral_gaussianMechPDF_eq_one (p : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin p)) :
    ∫ y : EuclideanSpace ℝ (Fin p), gaussianMechPDF p σ x y = 1 := by
  have hint := integrable_gaussianMechPDF p hσ x
  have hprob := gaussianMechMeasure_eq_withDensity p hσ x
  have h1 : (gaussianMechMeasure p σ x) Set.univ = 1 := measure_univ
  rw [hprob, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hof : ENNReal.ofReal (∫ y, gaussianMechPDF p σ x y) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun y ↦ gaussianMechPDF_nonneg p hσ x y)]
    exact h1
  have hnn : 0 ≤ ∫ y, gaussianMechPDF p σ x y :=
    integral_nonneg fun y ↦ gaussianMechPDF_nonneg p hσ x y
  have hof_val := congrArg ENNReal.toReal hof
  rwa [ENNReal.toReal_ofReal hnn, ENNReal.toReal_one] at hof_val

/-- Pointwise radial envelope $y \mapsto \exp(-\max(0, \|y\| - R)^2 / (2 \sigma^2)) /
(\sqrt{2 \pi \sigma^2})^p$ equal to $\sup_{x \in \mathbb{B}_R^p} f^G_{p, \sigma^2}(x)(y)$. -/
private noncomputable def gaussianBallEnvelope (p : ℕ) (R σ : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) : ℝ :=
  Real.exp (-((max 0 (‖y‖ - R)) ^ 2) / (2 * σ ^ 2)) / (Real.sqrt (2 * Real.pi * σ ^ 2)) ^ p

private lemma norm_sub_radial_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) {y : E} (hy : R < ‖y‖) :
    ‖(R / ‖y‖) • y‖ = R ∧ ‖y - (R / ‖y‖) • y‖ = ‖y‖ - R := by
  have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hR hy
  have h1 : ‖(R / ‖y‖) • y‖ = R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR hy_pos.le),
      div_mul_cancel₀ R hy_pos.ne']
  have hsub : y - (R / ‖y‖) • y = (1 - R / ‖y‖) • y := by rw [sub_smul, one_smul]
  have hsub_nn : 0 ≤ 1 - R / ‖y‖ := sub_nonneg.mpr ((div_le_one hy_pos).mpr hy.le)
  have h2 : ‖y - (R / ‖y‖) • y‖ = ‖y‖ - R := by
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsub_nn, sub_mul, one_mul,
      div_mul_cancel₀ R hy_pos.ne']
  exact ⟨h1, h2⟩

private lemma gaussianBallEnvelope_eq_sup (p : ℕ) {R σ : ℝ} (hR : 0 ≤ R) (hσ : 0 < σ)
    (y : EuclideanSpace ℝ (Fin p)) :
    (∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R,
      gaussianMechPDF p σ x.1 y ≤ gaussianBallEnvelope p R σ y) ∧
    ∃ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R,
      gaussianMechPDF p σ x.1 y = gaussianBallEnvelope p R σ y := by
  have hden : 0 < (Real.sqrt (2 * Real.pi * σ ^ 2)) ^ p := gaussianMechPDF_denom_pos p hσ
  have h2σ : 0 < 2 * σ ^ 2 := by positivity
  constructor
  · intro x
    have hx : ‖x.1‖ ≤ R := by
      have hx' := x.2
      rwa [Metric.mem_closedBall, dist_zero_right] at hx'
    rw [gaussianMechPDF_apply, gaussianBallEnvelope]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hden.le
    refine div_le_div_of_nonneg_right (neg_le_neg ?_) h2σ.le
    have hmax : max 0 (‖y‖ - R) ≤ ‖y - x.1‖ :=
      max_le (norm_nonneg _) (by linarith [norm_sub_norm_le y x.1])
    exact pow_le_pow_left₀ (le_max_left 0 _) hmax 2
  · by_cases hy : ‖y‖ ≤ R
    · refine ⟨⟨y, by rw [Metric.mem_closedBall, dist_zero_right]; exact hy⟩, ?_⟩
      simp [gaussianMechPDF_apply, gaussianBallEnvelope, max_eq_left (sub_nonpos.mpr hy)]
    · push Not at hy
      obtain ⟨hx₀_norm, hsub_norm⟩ := norm_sub_radial_scale hR hy
      refine ⟨⟨(R / ‖y‖) • y, by rw [Metric.mem_closedBall, dist_zero_right, hx₀_norm]⟩, ?_⟩
      rw [gaussianMechPDF_apply, gaussianBallEnvelope, hsub_norm,
        max_eq_right (sub_nonneg.mpr hy.le)]

private lemma integrable_gaussianBallEnvelope (p : ℕ) {R σ : ℝ} (hR : 0 ≤ R) (hσ : 0 < σ) :
    Integrable (gaussianBallEnvelope p R σ) (volume : Measure (EuclideanSpace ℝ (Fin p))) := by
  have hden : 0 < (Real.sqrt (2 * Real.pi * σ ^ 2)) ^ p := gaussianMechPDF_denom_pos p hσ
  have hcont : Continuous (gaussianBallEnvelope p R σ) := by
    unfold gaussianBallEnvelope
    fun_prop
  set c : ℝ := 1 / (Real.sqrt (2 * Real.pi * σ ^ 2)) ^ p
  set C : ℝ := (Real.sqrt (2 * Real.pi * (2 * σ) ^ 2)) ^ p / (Real.sqrt (2 * Real.pi * σ ^ 2)) ^ p
  let dom : EuclideanSpace ℝ (Fin p) → ℝ := fun y ↦
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) (2 * R)).indicator (fun _ ↦ c) y +
      C * gaussianMechPDF p (2 * σ) 0 y
  have hdom_int : Integrable dom (volume : Measure (EuclideanSpace ℝ (Fin p))) := by
    refine Integrable.add ?_ ?_
    · rw [integrable_indicator_iff measurableSet_closedBall]
      exact integrableOn_const (measure_closedBall_lt_top.ne)
    · exact (integrable_gaussianMechPDF p (by linarith) 0).const_mul C
  refine hdom_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  have henv_nn : 0 ≤ gaussianBallEnvelope p R σ y :=
    div_nonneg (Real.exp_pos _).le hden.le
  rw [Real.norm_of_nonneg henv_nn]
  dsimp only [dom]
  by_cases hy : ‖y‖ ≤ 2 * R
  · have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) (2 * R) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hy
    have hC_nn : 0 ≤ C * gaussianMechPDF p (2 * σ) 0 y :=
      mul_nonneg (div_nonneg (gaussianMechPDF_denom_pos p (by linarith)).le hden.le)
        (gaussianMechPDF_nonneg p (by linarith) 0 y)
    have hle_c : gaussianBallEnvelope p R σ y ≤ c := by
      rw [gaussianBallEnvelope]
      refine div_le_div_of_nonneg_right ?_ hden.le
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    rw [Set.indicator_of_mem hy_mem]
    linarith
  · push Not at hy
    have hy_notMem : y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) (2 * R) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    rw [Set.indicator_of_notMem hy_notMem, zero_add]
    have hhalf : ‖y‖ / 2 ≤ ‖y‖ - R := by linarith
    have hmax : max 0 (‖y‖ - R) = ‖y‖ - R := max_eq_right (by linarith)
    have hsq : (‖y‖ / 2) ^ 2 ≤ (max 0 (‖y‖ - R)) ^ 2 := by
      rw [hmax]
      exact pow_le_pow_left₀ (by positivity) hhalf 2
    have hCeq : C * gaussianMechPDF p (2 * σ) 0 y =
        Real.exp (-(‖y‖ ^ 2) / (2 * (2 * σ) ^ 2)) / (Real.sqrt (2 * Real.pi * σ ^ 2)) ^ p := by
      rw [gaussianMechPDF_apply, sub_zero]
      dsimp only [C]
      have h2den : (Real.sqrt (2 * Real.pi * (2 * σ) ^ 2)) ^ p ≠ 0 :=
        (gaussianMechPDF_denom_pos p (by linarith)).ne'
      field_simp [h2den]
    rw [hCeq, gaussianBallEnvelope]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hden.le
    have h2σ : 0 < 2 * σ ^ 2 := by positivity
    have hrew : -(‖y‖ ^ 2) / (2 * (2 * σ) ^ 2) = -((‖y‖ / 2) ^ 2) / (2 * σ ^ 2) := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (neg_le_neg hsq) h2σ.le

private lemma integral_pow_mul_exp_neg_div_Ioi (k : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ s in Ioi (0 : ℝ), s ^ k * Real.exp (-(s ^ 2) / (2 * σ ^ 2)) =
      (1 / 2) * Real.Gamma (((k : ℝ) + 1) / 2) * (Real.sqrt 2 * σ) ^ (k + 1) := by
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have hq : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hcongr : EqOn
      (fun s : ℝ ↦ s ^ k * Real.exp (-(s ^ 2) / (2 * σ ^ 2)))
      (fun s : ℝ ↦ s ^ (k : ℝ) * Real.exp (-((2 * σ ^ 2)⁻¹) * s ^ (2 : ℝ)))
      (Ioi (0 : ℝ)) := fun s _ ↦ by
    dsimp only
    have h2 : s ^ (2 : ℝ) = s ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast s 2]
      norm_num
    rw [Real.rpow_natCast, h2]
    congr 2
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_rpow_mul_exp_neg_mul_rpow two_pos hq hb]
  have hpow : ((2 * σ ^ 2)⁻¹) ^ (-((k : ℝ) + 1) / 2) = (Real.sqrt 2 * σ) ^ (k + 1) := by
    have hbase : 2 * σ ^ 2 = (Real.sqrt 2 * σ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [show -((k : ℝ) + 1) / 2 = -(((k : ℝ) + 1) / 2) by ring,
      Real.rpow_neg (by positivity), inv_rpow (by positivity), inv_inv, hbase,
      ← Real.rpow_natCast (Real.sqrt 2 * σ) 2, ← Real.rpow_mul (by positivity)]
    have hexp : ((2 : ℕ) : ℝ) * (((k : ℝ) + 1) / 2) = ((k + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_natCast]
  rw [hpow]
  ring

private lemma integral_add_pow_mul_exp_Ioi {p : ℕ} (hp : 1 ≤ p) (R : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ s in Ioi (0 : ℝ), (s + R) ^ (p - 1) * Real.exp (-(s ^ 2) / (2 * σ ^ 2)) =
      (1 / 2) * gaussianCapacityZ p R σ := by
  have hp1 : p - 1 + 1 = p := by omega
  have hexpand : ∀ s : ℝ,
      (s + R) ^ (p - 1) * Real.exp (-(s ^ 2) / (2 * σ ^ 2)) =
        ∑ i ∈ Finset.range p,
          (((p - 1).choose i : ℝ) * R ^ i) *
            (s ^ (p - 1 - i) * Real.exp (-(s ^ 2) / (2 * σ ^ 2))) := fun s ↦ by
    rw [add_comm s R, add_pow, hp1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [hexpand]
  have hint_term : ∀ i ∈ Finset.range p,
      Integrable
        (fun s : ℝ ↦ (((p - 1).choose i : ℝ) * R ^ i) *
          (s ^ (p - 1 - i) * Real.exp (-(s ^ 2) / (2 * σ ^ 2))))
        (volume.restrict (Ioi (0 : ℝ))) := fun i _ ↦ by
    refine Integrable.const_mul ?_ _
    have hbase : IntegrableOn
        (fun s : ℝ ↦ s ^ ((p - 1 - i : ℕ) : ℝ) * Real.exp (-((2 * σ ^ 2)⁻¹) * s ^ 2))
        (Ioi (0 : ℝ)) :=
      integrableOn_rpow_mul_exp_neg_mul_sq
        (b := (2 * σ ^ 2)⁻¹) (by positivity)
        (s := ((p - 1 - i : ℕ) : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) (p - 1 - i)])
    refine hbase.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast]
    congr 2
    ring
  rw [MeasureTheory.integral_finsetSum (Finset.range p) hint_term, gaussianCapacityZ_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hip : i < p := Finset.mem_range.mp hi
  rw [integral_const_mul, integral_pow_mul_exp_neg_div_Ioi (p - 1 - i) hσ]
  have hsub1 : p - 1 - i + 1 = p - i := by omega
  have hsub2 : ((p - 1 - i : ℕ) : ℝ) + 1 = (p : ℝ) - (i : ℝ) := by
    have h1 : (p - 1 - i : ℕ) + 1 = p - i := by omega
    have h2 : ((p - i : ℕ) : ℝ) = (p : ℝ) - (i : ℝ) := Nat.cast_sub (Nat.le_of_lt hip)
    rw [← h2, ← h1]
    push_cast
    rfl
  rw [hsub1, hsub2]
  ring

private lemma setIntegral_closedBall_gaussianBallEnvelope {p : ℕ} (hp : 1 ≤ p)
    {R σ : ℝ} (hR : 0 ≤ R) (hσ : 0 < σ) :
    ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R, gaussianBallEnvelope p R σ y =
      R ^ p / (Real.Gamma ((p : ℝ) / 2 + 1) * 2 ^ ((p : ℝ) / 2) * σ ^ p) := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hconst : EqOn (gaussianBallEnvelope p R σ)
      (fun _ ↦ 1 / (Real.sqrt (2 * Real.pi * σ ^ 2)) ^ p)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R) := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hmax : max 0 (‖y‖ - R) = 0 := max_eq_left (sub_nonpos.mpr hy)
    simp [gaussianBallEnvelope, hmax]
  rw [setIntegral_congr_fun measurableSet_closedBall hconst, setIntegral_const, smul_eq_mul]
  rw [measureReal_def, EuclideanSpace.volume_closedBall, Fintype.card_fin]
  have hvol_nn : 0 ≤ Real.sqrt Real.pi ^ p / Real.Gamma ((p : ℝ) / 2 + 1) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) / 2 + 1 := by positivity
    exact div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.Gamma_pos_of_pos hp_pos).le
  rw [← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (pow_nonneg hR _),
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hR _) hvol_nn),
    gaussianMechPDF_denom_eq p hσ]
  have hsqrt_pi : Real.sqrt Real.pi ^ p = Real.pi ^ ((p : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ _), ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  have hpi_ne : Real.pi ^ ((p : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have h2_ne : (2 : ℝ) ^ ((p : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hG_ne : Real.Gamma ((p : ℝ) / 2 + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hσ_ne : σ ^ p ≠ 0 := (pow_pos hσ p).ne'
  rw [hsqrt_pi]
  field_simp [hpi_ne, h2_ne, hG_ne, hσ_ne]

private lemma setIntegral_compl_closedBall_gaussianBallEnvelope {p : ℕ} (hp : 1 ≤ p)
    {R σ : ℝ} (hR : 0 ≤ R) (hσ : 0 < σ) :
    ∫ y in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R)ᶜ,
        gaussianBallEnvelope p R σ y =
      1 / (Real.Gamma ((p : ℝ) / 2) * 2 ^ ((p : ℝ) / 2) * σ ^ p) * gaussianCapacityZ p R σ := by
  let E := EuclideanSpace ℝ (Fin p)
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have : Nontrivial E := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hp⟩ 1, 0, ?_⟩⟩
    intro h
    have h0 := congrArg (fun v : E ↦ v ⟨0, hp⟩) h
    simp at h0
  let B : Set E := Metric.closedBall 0 R
  have hint : Integrable (Bᶜ.indicator (gaussianBallEnvelope p R σ)) (volume : Measure E) :=
    (integrable_gaussianBallEnvelope p hR hσ).indicator measurableSet_closedBall.compl
  rw [← integral_indicator measurableSet_closedBall.compl,
    TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint, finrank_euclideanSpace_fin]
  have hsurf_val : (volume : Measure E).toSphere.real Set.univ =
      2 * Real.pi ^ ((p : ℝ) / 2) / Real.Gamma ((p : ℝ) / 2) := by
    rw [measureReal_def, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
    have hp_pos : (0 : ℝ) < (p : ℝ) / 2 := by positivity
    exact ENNReal.toReal_ofReal (div_nonneg (by positivity) (Real.Gamma_pos_of_pos hp_pos).le)
  have hslice : EqOn
      (fun r : ℝ ↦ r ^ (p - 1) • ∫ u : Metric.sphere (0 : E) 1,
        Bᶜ.indicator (gaussianBallEnvelope p R σ) (r • (u : E)) ∂(volume : Measure E).toSphere)
      ((Ioi R).indicator fun r : ℝ ↦
        ((volume : Measure E).toSphere.real Set.univ / (Real.sqrt (2 * Real.pi * σ ^ 2)) ^ p) *
          (r ^ (p - 1) * Real.exp (-((r - R) ^ 2) / (2 * σ ^ 2))))
      (Ioi (0 : ℝ)) := fun r hr ↦ by
    have hr_pos : 0 < r := hr
    by_cases hrR : R < r
    · rw [Set.indicator_of_mem hrR]
      have hpt : ∀ u : Metric.sphere (0 : E) 1,
          Bᶜ.indicator (gaussianBallEnvelope p R σ) (r • (u : E)) =
            Real.exp (-((r - R) ^ 2) / (2 * σ ^ 2)) / (Real.sqrt (2 * Real.pi * σ ^ 2)) ^ p := by
        intro u
        have hnorm : ‖r • (u : E)‖ = r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
          simp
        have hmem : r • (u : E) ∈ Bᶜ := by
          simp only [B, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, hnorm]
          linarith
        have hmax : max 0 (r - R) = r - R := max_eq_right (sub_nonneg.mpr hrR.le)
        rw [Set.indicator_of_mem hmem, gaussianBallEnvelope, hnorm, hmax]
      simp_rw [hpt]
      rw [integral_const, smul_eq_mul, smul_eq_mul]
      ring
    · rw [Set.indicator_of_notMem hrR]
      have hpt : ∀ u : Metric.sphere (0 : E) 1,
          Bᶜ.indicator (gaussianBallEnvelope p R σ) (r • (u : E)) = 0 := by
        intro u
        have hnorm : ‖r • (u : E)‖ = r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
          simp
        have hnotMem : r • (u : E) ∉ Bᶜ := by
          simp only [B, Set.mem_compl_iff, not_not, Metric.mem_closedBall, dist_zero_right, hnorm]
          linarith
        exact Set.indicator_of_notMem hnotMem _
      simp_rw [hpt]
      simp
  rw [setIntegral_congr_fun measurableSet_Ioi hslice,
    setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hR),
    integral_const_mul]
  have hshift : ∫ r in Ioi R, r ^ (p - 1) * Real.exp (-((r - R) ^ 2) / (2 * σ ^ 2)) =
      ∫ s in Ioi (0 : ℝ), (s + R) ^ (p - 1) * Real.exp (-(s ^ 2) / (2 * σ ^ 2)) := by
    have hmp : MeasurePreserving (fun s : ℝ ↦ s + R) volume volume :=
      measurePreserving_add_right volume R
    have hemb : MeasurableEmbedding (fun s : ℝ ↦ s + R) := measurableEmbedding_addRight R
    have hpre : (fun s : ℝ ↦ s + R) ⁻¹' Ioi R = Ioi (0 : ℝ) := by
      ext s
      simp
    have hres := hmp.setIntegral_preimage_emb hemb
      (fun r : ℝ ↦ r ^ (p - 1) * Real.exp (-((r - R) ^ 2) / (2 * σ ^ 2))) (Ioi R)
    rw [hpre] at hres
    simpa [add_sub_cancel_right] using hres.symm
  rw [hshift, integral_add_pow_mul_exp_Ioi hp R hσ, hsurf_val, gaussianMechPDF_denom_eq p hσ]
  have hp_pos : (0 : ℝ) < (p : ℝ) / 2 := by positivity
  have hpi_ne : Real.pi ^ ((p : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have h2_ne : (2 : ℝ) ^ ((p : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hG_ne : Real.Gamma ((p : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hp_pos).ne'
  have hσ_ne : σ ^ p ≠ 0 := (pow_pos hσ p).ne'
  field_simp [hpi_ne, h2_ne, hG_ne, hσ_ne]

/-- **Continuous Bayes' capacity for the isotropic Gaussian mechanism** (repaired closed form):
for $p \ge 1$, ball radius $R \ge 0$, and noise scale $\sigma > 0$,
$$\mathcal{C}_{\mathrm{Bayes}}(G_{p, \sigma}|_{\mathbb{B}_R^p}) =
  \frac{1}{\Gamma(p/2) 2^{p/2} \sigma^p} Z + \frac{R^p}{\Gamma(p/2 + 1) 2^{p/2} \sigma^p}.$$ -/
theorem continuousBayesCapacityOn_gaussianMechPDF_closedBall {p : ℕ} (hp : 1 ≤ p)
    {R σ : ℝ} (hR : 0 ≤ R) (hσ : 0 < σ) :
    continuousBayesCapacityOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R)
        (gaussianMechPDF p σ) volume =
      gaussianBayesCapacityFormula p R σ := by
  rw [continuousBayesCapacityOn_eq_of_bddAbove
      (g := gaussianBallEnvelope p R σ)
      (Filter.Eventually.of_forall fun y ↦ gaussianBallEnvelope_eq_sup p hR hσ y),
    ← MeasureTheory.integral_add_compl measurableSet_closedBall
      (integrable_gaussianBallEnvelope p hR hσ),
    setIntegral_closedBall_gaussianBallEnvelope hp hR hσ,
    setIntegral_compl_closedBall_gaussianBallEnvelope hp hR hσ,
    gaussianBayesCapacityFormula_apply, add_comm]

/-- For $p \ge 1$, $R > 0$, and $\sigma > 0$, composing the Gaussian mechanism with deterministic
clipping `clipVector R` onto the closed Euclidean ball $\mathbb{B}_R^p$ yields continuous Bayes'
capacity equal to `gaussianBayesCapacityFormula p R σ`. -/
theorem continuousBayesCapacity_gaussianMechPDF_clipVector {p : ℕ} (hp : 1 ≤ p)
    {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) :
    continuousBayesCapacity
        (fun x y : EuclideanSpace ℝ (Fin p) ↦ gaussianMechPDF p σ (clipVector R x) y) volume =
      gaussianBayesCapacityFormula p R σ := by
  have himg : clipVector R '' (Set.univ : Set (EuclideanSpace ℝ (Fin p))) =
      Metric.closedBall 0 R := by
    ext z
    constructor
    · rintro ⟨x, -, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_clipVector_le hR x
    · intro hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      exact ⟨z, Set.mem_univ z, clipVector_eq_self_of_norm_le hR hz⟩
  have hcap := continuousBayesCapacityOn_comp_image himg (gaussianMechPDF p σ)
    (volume : Measure (EuclideanSpace ℝ (Fin p)))
  have huniv : continuousBayesCapacityOn (Set.univ : Set (EuclideanSpace ℝ (Fin p)))
      (fun x y ↦ gaussianMechPDF p σ (clipVector R x) y) volume =
      continuousBayesCapacity
        (fun x y : EuclideanSpace ℝ (Fin p) ↦ gaussianMechPDF p σ (clipVector R x) y) volume := by
    simpa [continuousBayesCapacityOn_eq_restrictChannel, restrictChannel_apply] using
      continuousBayesCapacity_comp_surjective
        (preproc := fun x : (Set.univ : Set (EuclideanSpace ℝ (Fin p))) ↦ x.1)
        (fun x ↦ ⟨⟨x, Set.mem_univ x⟩, rfl⟩)
        (fun x y ↦ gaussianMechPDF p σ (clipVector R x) y) volume
  rw [← huniv, hcap, continuousBayesCapacityOn_gaussianMechPDF_closedBall hp hR.le hσ]

private lemma ciSup_closedBall_gaussianMechPDF_eq {p : ℕ} {R σ : ℝ} (hR : 0 ≤ R) (hσ : 0 < σ) :
    (fun y : EuclideanSpace ℝ (Fin p) ↦
      ⨆ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R,
        gaussianMechPDF p σ x.1 y) = gaussianBallEnvelope p R σ := by
  ext y
  obtain ⟨hub, ⟨x₁, hx₁⟩⟩ := gaussianBallEnvelope_eq_sup p hR hσ y
  have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R) :=
    ⟨⟨0, by rw [Metric.mem_closedBall, dist_self]; exact hR⟩⟩
  have hbdd : BddAbove (Set.range fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R ↦
      gaussianMechPDF p σ x.1 y) := ⟨gaussianBallEnvelope p R σ y, Set.forall_mem_range.mpr hub⟩
  exact le_antisymm (ciSup_le hub) (hx₁ ▸ le_ciSup hbdd x₁)

/-- Closed-ball monotonicity of `gaussianBayesCapacityFormula`: for $p \ge 1$,
$0 \le R_1 \le R_2$, and $\sigma > 0$,
`gaussianBayesCapacityFormula p R₁ σ ≤ gaussianBayesCapacityFormula p R₂ σ`. -/
theorem continuousBayesCapacityOn_gaussianMechPDF_closedBall_mono {p : ℕ} (hp : 1 ≤ p)
    {R₁ R₂ σ : ℝ} (hR₁ : 0 ≤ R₁) (hR₁₂ : R₁ ≤ R₂) (hσ : 0 < σ) :
    gaussianBayesCapacityFormula p R₁ σ ≤ gaussianBayesCapacityFormula p R₂ σ := by
  have hR₂ : 0 ≤ R₂ := hR₁.trans hR₁₂
  rw [← continuousBayesCapacityOn_gaussianMechPDF_closedBall hp hR₁ hσ,
    ← continuousBayesCapacityOn_gaussianMechPDF_closedBall hp hR₂ hσ]
  refine continuousBayesCapacityOn_mono
    ⟨0, by rw [Metric.mem_closedBall, dist_self]; exact hR₁⟩
    (Metric.closedBall_subset_closedBall hR₁₂)
    (fun y ↦ ⟨gaussianBallEnvelope p R₂ σ y,
      Set.forall_mem_range.mpr (gaussianBallEnvelope_eq_sup p hR₂ hσ y).1⟩) ?_ ?_
  · rw [ciSup_closedBall_gaussianMechPDF_eq hR₁ hσ]
    exact integrable_gaussianBallEnvelope p hR₁ hσ
  · rw [ciSup_closedBall_gaussianMechPDF_eq hR₂ hσ]
    exact integrable_gaussianBallEnvelope p hR₂ hσ

/-- Batch-averaging $R \ge 1$ layers each clipped to norm $1$ and flattened via any linear
isometry equivalence $e$ yields a vector of Euclidean norm at most $R$ (sharper bound
$\sqrt{R}$). -/
theorem norm_batchAvg_flattenLayers_clipVector_one_le {ι : Type*} {R p : ℕ}
    {dims : Fin R → ℕ} (hR : 1 ≤ R)
    (e : EuclideanSpace ℝ (Σ r : Fin R, Fin (dims r)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p))
    {L : Finset ι} (hL : L.Nonempty)
    (g : ι → ∀ r : Fin R, EuclideanSpace ℝ (Fin (dims r))) :
    ‖(L.card : ℝ)⁻¹ • ∑ i ∈ L, e (flattenLayers (fun r ↦ clipVector 1 (g i r)))‖ ≤
      (R : ℝ) := by
  have hcard : (0 : ℝ) < L.card := Nat.cast_pos.mpr hL.card_pos
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcard)]
  calc (L.card : ℝ)⁻¹ * ‖∑ i ∈ L, e (flattenLayers (fun r ↦ clipVector 1 (g i r)))‖
      ≤ (L.card : ℝ)⁻¹ * ∑ i ∈ L, ‖e (flattenLayers (fun r ↦ clipVector 1 (g i r)))‖ := by
          gcongr; exact norm_sum_le L _
    _ ≤ (L.card : ℝ)⁻¹ * ∑ _i ∈ L, (R : ℝ) := by
          gcongr with i _; rw [e.norm_map]; exact norm_flattenLayers_clipVector_one_le hR (g i)
    _ = (R : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard.ne']

/-- For $R \ge 1$ layers each clipped to $1$, the tighter $\sqrt{R}$-ball capacity is at most
the radius-$R$ ball capacity `gaussianBayesCapacityFormula p R σ`. -/
theorem continuousBayesCapacityOn_gaussianMechPDF_sqrt_le {p R : ℕ} (hp : 1 ≤ p) (hR : 1 ≤ R)
    {σ : ℝ} (hσ : 0 < σ) :
    continuousBayesCapacityOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) (Real.sqrt R))
        (gaussianMechPDF p σ) volume ≤
      gaussianBayesCapacityFormula p R σ := by
  have h1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR
  have hsqrt : Real.sqrt R ≤ (R : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (Nat.cast_nonneg R))
  rw [continuousBayesCapacityOn_gaussianMechPDF_closedBall hp (Real.sqrt_nonneg R) hσ]
  exact continuousBayesCapacityOn_gaussianMechPDF_closedBall_mono hp (Real.sqrt_nonneg R) hsqrt hσ

/-- Lower bound $\mathcal{C}_{\mathrm{Bayes}}(G_{p, \sigma}|_{\mathbb{B}_R^p}) \ge 1$ for every
$p \in \mathbb{N}$, $R \ge 0$, and $\sigma > 0$. -/
theorem one_le_continuousBayesCapacityOn_gaussianMechPDF {p : ℕ}
    {R σ : ℝ} (hR : 0 ≤ R) (hσ : 0 < σ) :
    1 ≤ continuousBayesCapacityOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R)
      (gaussianMechPDF p σ) volume := by
  have hx₀ : (0 : EuclideanSpace ℝ (Fin p)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R := by
    rw [Metric.mem_closedBall, dist_self]; exact hR
  refine one_le_continuousBayesCapacityOn hx₀ (integral_gaussianMechPDF_eq_one p hσ 0)
    (fun y ↦ ⟨gaussianBallEnvelope p R σ y,
      Set.forall_mem_range.mpr (gaussianBallEnvelope_eq_sup p hR hσ y).1⟩)
    (integrable_gaussianMechPDF p hσ 0) ?_
  rw [ciSup_closedBall_gaussianMechPDF_eq hR hσ]
  exact integrable_gaussianBallEnvelope p hR hσ

/-- Strictly positive exterior-sum witness: `0 < gaussianCapacityZ p R σ` for every $p \ge 1$,
$R \ge 0$, and $\sigma > 0$. -/
theorem gaussianCapacityZ_pos {p : ℕ} (hp : 1 ≤ p) {R σ : ℝ} (hR : 0 ≤ R) (hσ : 0 < σ) :
    0 < gaussianCapacityZ p R σ := by
  rw [gaussianCapacityZ_apply]
  refine Finset.sum_pos' (fun i hi ↦ ?_) ⟨0, Finset.mem_range.mpr hp, ?_⟩
  · have hip : i < p := Finset.mem_range.mp hi
    have hpos : (0 : ℝ) < ((p : ℝ) - (i : ℝ)) / 2 := by
      have : (i : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hip
      linarith
    have hG : 0 < Real.Gamma (((p : ℝ) - (i : ℝ)) / 2) := Real.Gamma_pos_of_pos hpos
    positivity
  · have hp_pos : (0 : ℝ) < (p : ℝ) / 2 := by positivity
    have hG : 0 < Real.Gamma (((p : ℝ) - (0 : ℕ)) / 2) := by
      simpa using Real.Gamma_pos_of_pos hp_pos
    have hch : (0 : ℝ) < ((p - 1).choose 0 : ℝ) := by simp
    have hpow : 0 < (Real.sqrt 2 * σ) ^ (p - 0) := by positivity
    simpa using mul_pos (mul_pos hG hpow) hch

/-- **Universal strict discrepancy of the printed Gaussian capacity formula**: for all $p \ge 1$,
$R \ge 0$, and $\sigma > 0$, the exact continuous Bayes' capacity is strictly smaller than the
expression printed in `arXiv:2502.04045v1` (omitting factor $2$ vs. $1/2$ cancellation). -/
theorem gaussianBayesCapacityFormula_lt_printed {p : ℕ} (hp : 1 ≤ p)
    {R σ : ℝ} (hR : 0 ≤ R) (hσ : 0 < σ) :
    gaussianBayesCapacityFormula p R σ < gaussianBayesCapacityPrinted p R σ := by
  rw [gaussianBayesCapacityFormula_apply, gaussianBayesCapacityPrinted_apply]
  have hp_pos : (0 : ℝ) < (p : ℝ) / 2 := by positivity
  have hden : 0 < Real.Gamma ((p : ℝ) / 2) * 2 ^ ((p : ℝ) / 2) * σ ^ p :=
    mul_pos (mul_pos (Real.Gamma_pos_of_pos hp_pos) (Real.rpow_pos_of_pos two_pos _))
      (pow_pos hσ p)
  have hZ : 0 < gaussianCapacityZ p R σ := gaussianCapacityZ_pos hp hR hσ
  have hstep : 0 < 1 / (Real.Gamma ((p : ℝ) / 2) * 2 ^ ((p : ℝ) / 2) * σ ^ p) *
      gaussianCapacityZ p R σ := mul_pos (one_div_pos.mpr hden) hZ
  have hdiff : 2 / (Real.Gamma ((p : ℝ) / 2) * 2 ^ ((p : ℝ) / 2) * σ ^ p) *
      gaussianCapacityZ p R σ =
      1 / (Real.Gamma ((p : ℝ) / 2) * 2 ^ ((p : ℝ) / 2) * σ ^ p) * gaussianCapacityZ p R σ +
      1 / (Real.Gamma ((p : ℝ) / 2) * 2 ^ ((p : ℝ) / 2) * σ ^ p) * gaussianCapacityZ p R σ := by
    ring
  linarith

/-- Concrete evaluation at $p = 1$, $R = 0$, $\sigma = 1$: the exact Gaussian continuous Bayes'
capacity on the singleton ball $\{0\} \subset \mathbb{R}^1$ is $1$, whereas the printed expression
evaluates to $2$. -/
theorem continuousBayesCapacityOn_gaussianMechPDF_ne_printed_dim_one :
    continuousBayesCapacityOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 0)
        (gaussianMechPDF 1 1) volume = 1 ∧
      gaussianBayesCapacityPrinted 1 0 1 = 2 ∧
      continuousBayesCapacityOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 0)
        (gaussianMechPDF 1 1) volume ≠ gaussianBayesCapacityPrinted 1 0 1 := by
  have hcap := continuousBayesCapacityOn_gaussianMechPDF_closedBall
    (p := 1) le_rfl (R := 0) le_rfl (σ := 1) one_pos
  have hZ : gaussianCapacityZ 1 0 1 = Real.sqrt Real.pi * Real.sqrt 2 := by
    rw [gaussianCapacityZ_apply, Finset.range_one, Finset.sum_singleton]
    norm_num; simp only [Real.Gamma_one_half_eq]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hform : gaussianBayesCapacityFormula 1 0 1 = 1 := by
    rw [gaussianBayesCapacityFormula_apply, hZ]; norm_num
    simp only [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
    field_simp [hpi, hsq2]
  have hprint : gaussianBayesCapacityPrinted 1 0 1 = 2 := by
    rw [gaussianBayesCapacityPrinted_apply, hZ]; norm_num
    simp only [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
    field_simp [hpi, hsq2]
  refine ⟨hcap.trans hform, hprint, ?_⟩
  rw [hcap, hform, hprint]; norm_num

private lemma gaussianBayesCapacityFormula_dim_two_one {σ : ℝ} (hσ : 0 < σ) :
    gaussianBayesCapacityFormula 2 1 σ = 1 + Real.sqrt (Real.pi / 2) / σ + 1 / (2 * σ ^ 2) := by
  have hZ : gaussianCapacityZ 2 1 σ = 2 * σ ^ 2 + Real.sqrt Real.pi * Real.sqrt 2 * σ := by
    rw [gaussianCapacityZ_apply, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
    simp only [Real.Gamma_one_half_eq, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  have hG2 : Real.Gamma 2 = 1 := by simp
  have hsqrt : Real.sqrt Real.pi * Real.sqrt 2 / 2 = Real.sqrt (Real.pi / 2) := by
    rw [Real.sqrt_div Real.pi_pos.le]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp [h2]; linarith [hsq]
  rw [gaussianBayesCapacityFormula_apply, hZ]
  have hσ2 : σ ^ 2 ≠ 0 := (pow_pos hσ 2).ne'
  calc 1 / (Real.Gamma (((2 : ℕ) : ℝ) / 2) * 2 ^ (((2 : ℕ) : ℝ) / 2) * σ ^ 2) *
        (2 * σ ^ 2 + Real.sqrt Real.pi * Real.sqrt 2 * σ) +
      (1 : ℝ) ^ 2 / (Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) * 2 ^ (((2 : ℕ) : ℝ) / 2) * σ ^ 2)
      = 1 / (1 * 2 * σ ^ 2) * (2 * σ ^ 2 + Real.sqrt Real.pi * Real.sqrt 2 * σ) +
          1 / (1 * 2 * σ ^ 2) := by
          rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.Gamma_one,
            show (1 : ℝ) + 1 = 2 by norm_num, hG2, Real.rpow_one]
          norm_num
    _ = 1 + (Real.sqrt Real.pi * Real.sqrt 2 / 2) / σ + 1 / (2 * σ ^ 2) := by
          field_simp [hσ.ne', hσ2]
    _ = 1 + Real.sqrt (Real.pi / 2) / σ + 1 / (2 * σ ^ 2) := by rw [hsqrt]

/-- Closed-form evaluation `gaussianBayesCapacityFormula 2 1 1 = 3 / 2 + √(π / 2)`. -/
theorem gaussianBayesCapacityFormula_dim_two_unit :
    gaussianBayesCapacityFormula 2 1 1 = 3 / 2 + Real.sqrt (Real.pi / 2) := by
  rw [gaussianBayesCapacityFormula_dim_two_one one_pos]
  norm_num; ring

/-- Concrete positive-radius counterexample at $p = 2$, $R = 1$, $\sigma = 1$: the exact Gaussian
continuous Bayes' capacity on $\mathbb{B}_1^2$ equals $3/2 + \sqrt{\pi / 2}$, strictly different
from the printed expression. -/
theorem continuousBayesCapacityOn_gaussianMechPDF_ne_printed_dim_two :
    continuousBayesCapacityOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (gaussianMechPDF 2 1) volume = 3 / 2 + Real.sqrt (Real.pi / 2) ∧
      continuousBayesCapacityOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (gaussianMechPDF 2 1) volume ≠ gaussianBayesCapacityPrinted 2 1 1 := by
  have hcap := continuousBayesCapacityOn_gaussianMechPDF_closedBall
    (p := 2) (by decide) (R := 1) zero_le_one (σ := 1) one_pos
  have hlt := gaussianBayesCapacityFormula_lt_printed
    (p := 2) (by decide) (R := 1) zero_le_one (σ := 1) one_pos
  refine ⟨hcap.trans gaussianBayesCapacityFormula_dim_two_unit, ?_⟩
  rw [hcap]
  exact hlt.ne

end GaussianBayesCapacity

/-! ### Unit-Sphere Scaling and Continuous Bayes' Capacity for the VMF Mechanism -/

section VMFBayesCapacity

/-- Radial unit-sphere scaling $v \mapsto \|v\|_2^{-1} v$ on $\mathbb{R}^p$. On nonzero vectors
this projects onto the unit sphere $\mathbb{S}^{p-1}$; at $0$ it returns $0$. -/
@[nolint defsWithUnderscore]
noncomputable def scaleUnit {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  ‖v‖⁻¹ • v

lemma scaleUnit_def (p : ℕ) :
    scaleUnit (p := p) = fun v ↦ ‖v‖⁻¹ • v := by rfl

@[simp, grind =]
lemma scaleUnit_apply {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    scaleUnit v = ‖v‖⁻¹ • v := by rfl

lemma scaleUnit_zero (p : ℕ) : scaleUnit (0 : EuclideanSpace ℝ (Fin p)) = 0 := by
  simp

/-- Every nonzero Euclidean vector is mapped by `scaleUnit` to a vector of norm $1$. -/
theorem norm_scaleUnit {p : ℕ} {v : EuclideanSpace ℝ (Fin p)} (hv : v ≠ 0) :
    ‖scaleUnit v‖ = 1 := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [scaleUnit_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

/-- Every nonzero Euclidean vector is mapped by `scaleUnit` into the unit sphere
$\mathbb{S}^{p-1}$. -/
theorem scaleUnit_mem_sphere {p : ℕ} {v : EuclideanSpace ℝ (Fin p)} (hv : v ≠ 0) :
    scaleUnit v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  exact norm_scaleUnit hv

/-- Unit vectors are fixed by `scaleUnit`. -/
theorem scaleUnit_eq_self_of_mem_sphere {p : ℕ} {v : EuclideanSpace ℝ (Fin p)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    scaleUnit v = v := by
  rw [Metric.mem_sphere, dist_zero_right] at hv
  rw [scaleUnit_apply, hv, inv_one, one_smul]

/-- Scaling map from nonzero $p$-dimensional vectors onto the unit sphere $\mathbb{S}^{p-1}$. -/
@[nolint defsWithUnderscore]
noncomputable def scaleUnitSphere {p : ℕ}
    (x : {v : EuclideanSpace ℝ (Fin p) // v ≠ 0}) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 :=
  ⟨scaleUnit x.1, scaleUnit_mem_sphere x.2⟩

lemma scaleUnitSphere_def (p : ℕ) :
    scaleUnitSphere (p := p) = fun x ↦ ⟨scaleUnit x.1, scaleUnit_mem_sphere x.2⟩ := by rfl

@[simp, grind =]
lemma scaleUnitSphere_val {p : ℕ} (x : {v : EuclideanSpace ℝ (Fin p) // v ≠ 0}) :
    (scaleUnitSphere x : EuclideanSpace ℝ (Fin p)) = scaleUnit x.1 := by rfl

/-- `scaleUnitSphere` is surjective onto the unit sphere $\mathbb{S}^{p-1}$. -/
theorem surjective_scaleUnitSphere (p : ℕ) :
    Function.Surjective (scaleUnitSphere (p := p)) := by
  intro u
  have hu_ne : (u : EuclideanSpace ℝ (Fin p)) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero u
  refine ⟨⟨u.1, hu_ne⟩, Subtype.ext ?_⟩
  exact scaleUnit_eq_self_of_mem_sphere u.2

/-- Unit-sphere-scaled von Mises–Fisher density on nonzero $p$-dimensional vectors: project onto
$\mathbb{S}^{p-1}$ via `scaleUnitSphere` and apply `vmfMechPDF p κ`. -/
@[nolint defsWithUnderscore]
noncomputable def vmfScaledPDF (p : ℕ) (κ : ℝ)
    (x : {v : EuclideanSpace ℝ (Fin p) // v ≠ 0})
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) : ℝ :=
  vmfMechPDF p κ (scaleUnitSphere x) y

lemma vmfScaledPDF_def (p : ℕ) (κ : ℝ) :
    vmfScaledPDF p κ = fun x y ↦ vmfMechPDF p κ (scaleUnitSphere x) y := by rfl

@[simp, grind =]
lemma vmfScaledPDF_apply (p : ℕ) (κ : ℝ)
    (x : {v : EuclideanSpace ℝ (Fin p) // v ≠ 0})
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    vmfScaledPDF p κ x y = vmfMechPDF p κ (scaleUnitSphere x) y := by rfl

/-- Closed-form continuous Bayes' capacity of the $p$-dimensional von Mises–Fisher mechanism with
concentration $\kappa > 0$:
$2 \Gamma(p/2)^{-1} \frac{\kappa^{p/2 - 1}}{2^{p/2} I_{p/2 - 1}(\kappa)} e^{\kappa}$. -/
@[nolint defsWithUnderscore]
noncomputable def vmfBayesCapacityFormula (p : ℕ) (κ : ℝ) : ℝ :=
  2 * (Real.Gamma ((p : ℝ) / 2))⁻¹ *
    (κ ^ ((p : ℝ) / 2 - 1) / (2 ^ ((p : ℝ) / 2) * Real.besselI ((p : ℝ) / 2 - 1) κ)) *
    Real.exp κ

lemma vmfBayesCapacityFormula_def (p : ℕ) (κ : ℝ) :
    vmfBayesCapacityFormula p κ =
      2 * (Real.Gamma ((p : ℝ) / 2))⁻¹ *
        (κ ^ ((p : ℝ) / 2 - 1) / (2 ^ ((p : ℝ) / 2) * Real.besselI ((p : ℝ) / 2 - 1) κ)) *
        Real.exp κ := by rfl

@[simp, grind =]
lemma vmfBayesCapacityFormula_apply (p : ℕ) (κ : ℝ) :
    vmfBayesCapacityFormula p κ =
      2 * (Real.Gamma ((p : ℝ) / 2))⁻¹ *
        (κ ^ ((p : ℝ) / 2 - 1) / (2 ^ ((p : ℝ) / 2) * Real.besselI ((p : ℝ) / 2 - 1) κ)) *
        Real.exp κ := by rfl

private lemma vmfMechPDF_le_self {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 < κ)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    vmfMechPDF p κ x y ≤ Real.exp κ / vmfNormConst p κ := by
  have hC : 0 < vmfNormConst p κ := vmfNormConst_pos hp hκ
  rw [vmfMechPDF_apply]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hC.le
  have hcs : ⟪(x : EuclideanSpace ℝ (Fin p)), (y : EuclideanSpace ℝ (Fin p))⟫ ≤ 1 := by
    have h := real_inner_le_norm (x : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin p))
    simpa using h
  nlinarith

private lemma vmfMechPDF_self {p : ℕ} (κ : ℝ)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    vmfMechPDF p κ y y = Real.exp κ / vmfNormConst p κ := by
  rw [vmfMechPDF_apply, real_inner_self_eq_norm_sq]
  simp

/-- **Continuous Bayes' capacity for the von Mises–Fisher mechanism**: for $p \ge 2$ and
$\kappa > 0$,
$$\mathcal{C}_{\mathrm{Bayes}}(V_{p, \kappa}) =
  2 \Gamma(p/2)^{-1} \frac{\kappa^{p/2 - 1}}{2^{p/2} I_{p/2 - 1}(\kappa)} e^\kappa.$$ -/
theorem continuousBayesCapacity_vmfMechPDF {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 < κ) :
    continuousBayesCapacity (vmfMechPDF p κ)
        (volume : Measure (EuclideanSpace ℝ (Fin p))).toSphere =
      vmfBayesCapacityFormula p κ := by
  have hsup : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
      (∀ x, vmfMechPDF p κ x y ≤ Real.exp κ / vmfNormConst p κ) ∧
        ∃ x, vmfMechPDF p κ x y = Real.exp κ / vmfNormConst p κ := fun y ↦
    ⟨fun x ↦ vmfMechPDF_le_self hp hκ x y, ⟨y, vmfMechPDF_self κ y⟩⟩
  rw [continuousBayesCapacity_eq_of_bddAbove (Filter.Eventually.of_forall hsup),
    integral_const, smul_eq_mul, measureReal_def, TauCeti.toSphere_volume_apply_univ,
    finrank_euclideanSpace_fin]
  have hp_pos : (0 : ℝ) < (p : ℝ) / 2 := by positivity
  have hν : -1 < (p : ℝ) / 2 - 1 := by
    have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hsurf_nn : 0 ≤ 2 * Real.pi ^ ((p : ℝ) / 2) / Real.Gamma ((p : ℝ) / 2) :=
    div_nonneg (by positivity) (Real.Gamma_pos_of_pos hp_pos).le
  rw [ENNReal.toReal_ofReal hsurf_nn, vmfNormConst_apply, vmfBayesCapacityFormula_apply,
    Real.mul_rpow zero_le_two Real.pi_pos.le]
  have hpi_ne : Real.pi ^ ((p : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have h2_ne : (2 : ℝ) ^ ((p : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hG_ne : Real.Gamma ((p : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hp_pos).ne'
  have hI_ne : Real.besselI ((p : ℝ) / 2 - 1) κ ≠ 0 := (Real.besselI_pos hν hκ).ne'
  have hκ_ne : κ ^ ((p : ℝ) / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos hκ _).ne'
  field_simp [hpi_ne, h2_ne, hG_ne, hI_ne, hκ_ne]

/-- Continuous Bayes' capacity of the unit-sphere-scaled VMF mechanism `vmfScaledPDF p κ` on all
nonzero $p$-dimensional vectors equals `vmfBayesCapacityFormula p κ`. -/
theorem continuousBayesCapacity_vmfScaledPDF {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 < κ) :
    continuousBayesCapacity (vmfScaledPDF p κ)
        (volume : Measure (EuclideanSpace ℝ (Fin p))).toSphere =
      vmfBayesCapacityFormula p κ := by
  have hcomp : vmfScaledPDF p κ = fun x y ↦ vmfMechPDF p κ (scaleUnitSphere x) y :=
    vmfScaledPDF_def p κ
  rw [hcomp, continuousBayesCapacity_comp_surjective (surjective_scaleUnitSphere p),
    continuousBayesCapacity_vmfMechPDF hp hκ]

/-- Lower bound $\mathcal{C}_{\mathrm{Bayes}}(V_{p, \kappa}) \ge 1$ for every $p \ge 2$ and
$\kappa > 0$. -/
theorem one_le_continuousBayesCapacity_vmfMechPDF {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 < κ) :
    1 ≤ continuousBayesCapacity (vmfMechPDF p κ)
      (volume : Measure (EuclideanSpace ℝ (Fin p))).toSphere := by
  let u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 :=
    ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by
      rw [Metric.mem_sphere, dist_zero_right]
      simp⟩
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) := ⟨u₀⟩
  have hprob : ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
      vmfMechPDF p κ u₀ y ∂(volume : Measure (EuclideanSpace ℝ (Fin p))).toSphere = 1 := by
    simp_rw [vmfMechPDF_apply]
    rw [integral_div, integral_exp_kappa_inner_toSphere hp u₀ hκ,
      div_self (vmfNormConst_pos hp hκ).ne']
  have hcont₀ : Continuous (vmfMechPDF p κ u₀) := by
    rw [vmfMechPDF_def]
    fun_prop
  have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin p))).toSphere := by
    refine ⟨?_⟩
    rw [TauCeti.toSphere_volume_apply_univ]
    exact ENNReal.ofReal_lt_top
  have hint₀ : Integrable (vmfMechPDF p κ u₀)
      (volume : Measure (EuclideanSpace ℝ (Fin p))).toSphere := by
    refine (integrable_const (Real.exp κ / vmfNormConst p κ)).mono'
      hcont₀.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
    have hnn : 0 ≤ vmfMechPDF p κ u₀ y := by
      rw [vmfMechPDF_apply]
      exact div_nonneg (Real.exp_pos _).le (vmfNormConst_pos hp hκ).le
    rw [Real.norm_of_nonneg hnn]
    exact vmfMechPDF_le_self hp hκ u₀ y
  have hsup_const : (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ↦
      ⨆ x, vmfMechPDF p κ x y) = fun _ ↦ Real.exp κ / vmfNormConst p κ := by
    ext y
    have hbdd : BddAbove (Set.range fun x ↦ vmfMechPDF p κ x y) :=
      ⟨Real.exp κ / vmfNormConst p κ, Set.forall_mem_range.mpr (vmfMechPDF_le_self hp hκ · y)⟩
    exact le_antisymm (ciSup_le (vmfMechPDF_le_self hp hκ · y))
      (vmfMechPDF_self κ y ▸ le_ciSup hbdd y)
  refine one_le_continuousBayesCapacity (x₀ := u₀) hprob
    (fun y ↦ ⟨Real.exp κ / vmfNormConst p κ,
      Set.forall_mem_range.mpr (vmfMechPDF_le_self hp hκ · y)⟩) hint₀ ?_
  rw [hsup_const]
  exact integrable_const _

end VMFBayesCapacity

/-! ### Comparing DP-SGD Mechanisms and Concrete Separation Witnesses -/

section MechanismComparison

/-- Punctured closed Euclidean ball $\mathbb{B}_R^p \setminus \{0\}$ of nonzero clipped
$p$-dimensional gradient vectors of norm at most $R$. -/
@[nolint defsWithUnderscore]
abbrev PuncturedBall (p : ℕ) (R : ℝ) : Type :=
  {x : EuclideanSpace ℝ (Fin p) // x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R ∧ x ≠ 0}

private lemma continuousBayesCapacity_gaussianMechPDF_puncturedBall {p : ℕ} (hp : 1 ≤ p)
    {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) :
    continuousBayesCapacity
        (fun (x : PuncturedBall p R) (y : EuclideanSpace ℝ (Fin p)) ↦ gaussianMechPDF p σ x.1 y)
        volume =
      gaussianBayesCapacityFormula p R σ := by
  have hvol0 : (volume : Measure (EuclideanSpace ℝ (Fin p))) ({0} : Set _) = 0 := by
    have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin p)) := by
      refine ⟨⟨EuclideanSpace.single ⟨0, hp⟩ 1, 0, ?_⟩⟩
      intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v ⟨0, hp⟩) h
      simp at h0
    exact measure_singleton 0
  have hae : ∀ᵐ y : EuclideanSpace ℝ (Fin p) ∂volume,
      (∀ x : PuncturedBall p R, gaussianMechPDF p σ x.1 y ≤ gaussianBallEnvelope p R σ y) ∧
      ∃ x : PuncturedBall p R, gaussianMechPDF p σ x.1 y = gaussianBallEnvelope p R σ y := by
    have hne0 : ∀ᵐ y : EuclideanSpace ℝ (Fin p) ∂volume, y ≠ 0 := by
      rw [ae_iff]
      simpa using hvol0
    filter_upwards [hne0] with y hy_ne
    refine ⟨fun x ↦ (gaussianBallEnvelope_eq_sup p hR.le hσ y).1 ⟨x.1, x.2.1⟩, ?_⟩
    by_cases hy : ‖y‖ ≤ R
    · refine ⟨⟨y, by rw [Metric.mem_closedBall, dist_zero_right]; exact hy, hy_ne⟩, ?_⟩
      have hmax : max 0 (‖y‖ - R) = 0 := max_eq_left (sub_nonpos.mpr hy)
      simp [gaussianMechPDF_apply, gaussianBallEnvelope, hmax]
    · push Not at hy
      obtain ⟨hx₀_norm, hsub_norm⟩ := norm_sub_radial_scale hR.le hy
      have hx₀_ne : (R / ‖y‖) • y ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hx₀_norm
        linarith
      refine ⟨⟨(R / ‖y‖) • y, by rw [Metric.mem_closedBall, dist_zero_right, hx₀_norm],
        hx₀_ne⟩, ?_⟩
      rw [gaussianMechPDF_apply, gaussianBallEnvelope, hsub_norm,
        max_eq_right (sub_nonneg.mpr hy.le)]
  rw [continuousBayesCapacity_eq_of_bddAbove hae,
    ← MeasureTheory.integral_add_compl measurableSet_closedBall
      (integrable_gaussianBallEnvelope p hR.le hσ),
    setIntegral_closedBall_gaussianBallEnvelope hp hR.le hσ,
    setIntegral_compl_closedBall_gaussianBallEnvelope hp hR.le hσ,
    gaussianBayesCapacityFormula_apply, add_comm]

private lemma continuousBayesCapacity_vmfScaledPDF_puncturedBall {p : ℕ} (hp : 2 ≤ p)
    {R κ : ℝ} (hR : 0 < R) (hκ : 0 < κ) :
    continuousBayesCapacity
        (fun (x : PuncturedBall p R) (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) ↦
          vmfMechPDF p κ (scaleUnitSphere ⟨x.1, x.2.2⟩) y)
        (volume : Measure (EuclideanSpace ℝ (Fin p))).toSphere =
      vmfBayesCapacityFormula p κ := by
  let proj : PuncturedBall p R → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 :=
    fun x ↦ scaleUnitSphere ⟨x.1, x.2.2⟩
  have hsurj : Function.Surjective proj := by
    intro u
    let v : EuclideanSpace ℝ (Fin p) := R • (u : EuclideanSpace ℝ (Fin p))
    have hv_norm : ‖v‖ = R := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]; simp
    have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; linarith
    refine ⟨⟨v, by rw [Metric.mem_closedBall, dist_zero_right, hv_norm], hv_ne⟩, Subtype.ext ?_⟩
    simp only [proj, scaleUnitSphere_val, scaleUnit_apply, hv_norm]
    dsimp only [v]
    rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  exact (continuousBayesCapacity_comp_surjective hsurj (vmfMechPDF p κ)
    (volume : Measure (EuclideanSpace ℝ (Fin p))).toSphere).trans
    (continuousBayesCapacity_vmfMechPDF hp hκ)

/-- **Comparing Gaussian and VMF DP-SGD mechanisms under common deterministic pre-processing**:
for any surjective deterministic pre-processing `preproc : X → PuncturedBall p R` ($p \ge 2$,
$R > 0$), Gaussian DP-SGD is strictly safer than VMF DP-SGD against reconstruction attacks iff
`gaussianBayesCapacityFormula p R σ < vmfBayesCapacityFormula p κ`. -/
theorem isSaferContinuous_dpsgd_gaussian_vmf_iff {X : Type*} {p : ℕ} (hp : 2 ≤ p)
    {R σ κ : ℝ} (hR : 0 < R) (hσ : 0 < σ) (hκ : 0 < κ)
    {preproc : X → PuncturedBall p R} (hsurj : Function.Surjective preproc) :
    IsSaferContinuous
        (fun x y ↦ gaussianMechPDF p σ (preproc x).1 y) volume
        (fun x y ↦ vmfMechPDF p κ (scaleUnitSphere ⟨(preproc x).1, (preproc x).2.2⟩) y)
        (volume : Measure (EuclideanSpace ℝ (Fin p))).toSphere ↔
      gaussianBayesCapacityFormula p R σ < vmfBayesCapacityFormula p κ := by
  have hred := isSaferContinuous_preproc_iff hsurj
    (fun (z : PuncturedBall p R) y ↦ gaussianMechPDF p σ z.1 y) volume
    (fun (z : PuncturedBall p R) y ↦ vmfMechPDF p κ (scaleUnitSphere ⟨z.1, z.2.2⟩) y)
    (volume : Measure (EuclideanSpace ℝ (Fin p))).toSphere
  rw [hred, isSaferContinuous_iff,
    continuousBayesCapacity_gaussianMechPDF_puncturedBall (by omega) hR hσ,
    continuousBayesCapacity_vmfScaledPDF_puncturedBall hp hR hκ]

/-- Symmetric comparison direction: VMF DP-SGD is strictly safer than Gaussian DP-SGD iff
`vmfBayesCapacityFormula p κ < gaussianBayesCapacityFormula p R σ`. -/
theorem isSaferContinuous_dpsgd_vmf_gaussian_iff {X : Type*} {p : ℕ} (hp : 2 ≤ p)
    {R σ κ : ℝ} (hR : 0 < R) (hσ : 0 < σ) (hκ : 0 < κ)
    {preproc : X → PuncturedBall p R} (hsurj : Function.Surjective preproc) :
    IsSaferContinuous
        (fun x y ↦ vmfMechPDF p κ (scaleUnitSphere ⟨(preproc x).1, (preproc x).2.2⟩) y)
        (volume : Measure (EuclideanSpace ℝ (Fin p))).toSphere
        (fun x y ↦ gaussianMechPDF p σ (preproc x).1 y) volume ↔
      vmfBayesCapacityFormula p κ < gaussianBayesCapacityFormula p R σ := by
  have hred := isSaferContinuous_preproc_iff hsurj
    (fun (z : PuncturedBall p R) y ↦ vmfMechPDF p κ (scaleUnitSphere ⟨z.1, z.2.2⟩) y)
    (volume : Measure (EuclideanSpace ℝ (Fin p))).toSphere
    (fun (z : PuncturedBall p R) y ↦ gaussianMechPDF p σ z.1 y) volume
  rw [hred, isSaferContinuous_iff,
    continuousBayesCapacity_gaussianMechPDF_puncturedBall (by omega) hR hσ,
    continuousBayesCapacity_vmfScaledPDF_puncturedBall hp hR hκ]

private lemma vmfBayesCapacityFormula_dim_two (κ : ℝ) :
    vmfBayesCapacityFormula 2 κ = Real.exp κ / Real.besselI 0 κ := by
  rw [vmfBayesCapacityFormula_apply]
  have h1 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  rw [h1, sub_self, Real.Gamma_one, inv_one, Real.rpow_zero, Real.rpow_one]
  ring

private lemma besselI_zero_one_ge : (5 : ℝ) / 4 ≤ Real.besselI 0 1 := by
  have hsum := Real.hasSum_besselI_natCast 0 1
  have hnn : ∀ j : ℕ,
      0 ≤ ((1 : ℝ) / 2) ^ (2 * j + 0) /
        ((Nat.factorial j : ℝ) * (Nat.factorial (j + 0) : ℝ)) :=
    fun j ↦ by positivity
  have hle := hsum.summable.sum_le_tsum (Finset.range 2) (fun j _ ↦ hnn j)
  rw [hsum.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hle
  have h0 : Real.besselI ((0 : ℕ) : ℝ) 1 = Real.besselI 0 1 := by simp
  rw [h0] at hle
  norm_num at hle
  exact hle

private lemma besselI_zero_le_half_one_add_exp {κ : ℝ} (hκ : 0 ≤ κ) :
    Real.besselI 0 κ ≤ (1 + Real.exp κ) / 2 := by
  have hint := Real.integral_exp_mul_cos_mul_cos κ 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hint
  have hcont : Continuous (fun θ : ℝ ↦ Real.exp (κ * Real.cos θ)) := by fun_prop
  have hsplit1 : ∫ θ in (-Real.pi)..Real.pi, Real.exp (κ * Real.cos θ) =
      (∫ θ in (-Real.pi)..(-(Real.pi / 2)), Real.exp (κ * Real.cos θ)) +
      (∫ θ in (-(Real.pi / 2))..Real.pi, Real.exp (κ * Real.cos θ)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hsplit2 : ∫ θ in (-(Real.pi / 2))..Real.pi, Real.exp (κ * Real.cos θ) =
      (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.exp (κ * Real.cos θ)) +
      (∫ θ in (Real.pi / 2)..Real.pi, Real.exp (κ * Real.cos θ)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hb_nonpos : ∀ a b : ℝ, a ≤ b → (∀ θ ∈ Set.Icc a b, Real.cos θ ≤ 0) →
      ∫ θ in a..b, Real.exp (κ * Real.cos θ) ≤ b - a := fun a b hab hcos ↦ by
    have hle : (∫ θ in a..b, Real.exp (κ * Real.cos θ)) ≤ ∫ _ in a..b, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable a b)
        intervalIntegrable_const fun θ hθ ↦
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hκ (hcos θ hθ))
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
    exact hle
  have hb1 := hb_nonpos (-Real.pi) (-(Real.pi / 2)) (by linarith [Real.pi_pos]) fun θ hθ ↦ by
    rw [← Real.cos_neg]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.2])
      (by linarith [hθ.1, Real.pi_pos])
  have hb3 := hb_nonpos (Real.pi / 2) Real.pi (by linarith [Real.pi_pos]) fun θ hθ ↦
    Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  have hb2 : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.exp (κ * Real.cos θ) ≤
      Real.pi * Real.exp κ := by
    have hle : (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.exp (κ * Real.cos θ)) ≤
        ∫ _ in (-(Real.pi / 2))..(Real.pi / 2), Real.exp κ :=
      intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (hcont.intervalIntegrable _ _) intervalIntegrable_const fun θ _ ↦
          Real.exp_le_exp.mpr (by nlinarith [Real.cos_le_one θ])
    refine le_trans hle ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring_nf; exact le_rfl
  have htot : 2 * Real.pi * Real.besselI 0 κ ≤ Real.pi * (1 + Real.exp κ) := by
    rw [← hint, hsplit1, hsplit2]; linarith
  nlinarith [Real.pi_pos]

/-- **Concrete comparison witness (VMF strictly safer than Gaussian)**: on the
punctured unit disk $\mathbb{B}_1^2 \setminus \{0\} \subset \mathbb{R}^2$ at $\sigma = 1$ and
$\kappa = 1$, the VMF mechanism is strictly safer than the Gaussian mechanism. -/
theorem isSaferContinuous_vmf_gaussian_dim_two_unit :
    IsSaferContinuous
      (fun (x : PuncturedBall 2 1) y ↦ vmfMechPDF 2 1 (scaleUnitSphere ⟨x.1, x.2.2⟩) y)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
      (fun (x : PuncturedBall 2 1) y ↦ gaussianMechPDF 2 1 x.1 y) volume := by
  have hiff := isSaferContinuous_dpsgd_vmf_gaussian_iff
    (X := PuncturedBall 2 1) (p := 2) (by decide) (R := 1) (σ := 1) (κ := 1)
    one_pos one_pos one_pos (preproc := id) Function.surjective_id
  simp only [id_eq] at hiff
  rw [hiff, vmfBayesCapacityFormula_dim_two 1, gaussianBayesCapacityFormula_dim_two_unit]
  have hexp : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hI_pos : 0 < Real.besselI 0 1 := Real.besselI_zero_left_pos 1
  have hvmf : Real.exp 1 / Real.besselI 0 1 < 5 / 2 := by
    rw [div_lt_iff₀ hI_pos]; linarith [besselI_zero_one_ge]
  have hsqrt : (1 : ℝ) < Real.sqrt (Real.pi / 2) := by
    rw [Real.lt_sqrt zero_le_one]; linarith [Real.pi_gt_three]
  linarith

/-- **Concrete comparison witness (Gaussian strictly safer than VMF)**: on the
punctured unit disk $\mathbb{B}_1^2 \setminus \{0\} \subset \mathbb{R}^2$ at $\sigma = 10$ and
$\kappa = 2$, the Gaussian mechanism is strictly safer than the VMF mechanism. -/
theorem isSaferContinuous_gaussian_vmf_dim_two_high_noise :
    IsSaferContinuous
      (fun (x : PuncturedBall 2 1) y ↦ gaussianMechPDF 2 10 x.1 y) volume
      (fun (x : PuncturedBall 2 1) y ↦ vmfMechPDF 2 2 (scaleUnitSphere ⟨x.1, x.2.2⟩) y)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
  have hiff := isSaferContinuous_dpsgd_gaussian_vmf_iff
    (X := PuncturedBall 2 1) (p := 2) (by decide) (R := 1) (σ := 10) (κ := 2)
    one_pos (by norm_num) two_pos (preproc := id) Function.surjective_id
  simp only [id_eq] at hiff
  rw [hiff, vmfBayesCapacityFormula_dim_two 2,
    gaussianBayesCapacityFormula_dim_two_one (by norm_num)]
  have hsqrt_lt : Real.sqrt (Real.pi / 2) < 2 := by
    rw [Real.sqrt_lt' two_pos]; linarith [Real.pi_lt_four]
  have hG_lt : 1 + Real.sqrt (Real.pi / 2) / 10 + 1 / (2 * (10 : ℝ) ^ 2) < 3 / 2 := by linarith
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hI_pos : 0 < Real.besselI 0 2 := Real.besselI_zero_left_pos 2
  have hI_le : Real.besselI 0 2 ≤ (1 + Real.exp 2) / 2 :=
    besselI_zero_le_half_one_add_exp (by norm_num)
  have hV_gt : 3 / 2 < Real.exp 2 / Real.besselI 0 2 := by rw [lt_div_iff₀ hI_pos]; nlinarith
  linarith

end MechanismComparison

end Papers.arxiv_2502_04045
