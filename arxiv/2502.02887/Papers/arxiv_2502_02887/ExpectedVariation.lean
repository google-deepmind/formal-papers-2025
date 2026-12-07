module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir M. Perlaza, Gaetan Bisson,
   "Variations on the Expectation due to Changes in the Probability Measure", arXiv:2502.02887
   (v2), https://arxiv.org/abs/2502.02887v2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02887.MeasureVariation

/-!
# Closed-Form Representations of Expected Variations Across Conditional Measures

This module formalizes Section 4 of Samir M. Perlaza and Gaetan Bisson,
*"Variations on the Expectation due to Changes in the Probability Measure"* (`arXiv:2502.02887v2`),
establishing closed-form divergence expressions for the expected variation
$\bar{\mathsf{G}}_h(P_{Y|X}^{(1)}, P_{Y|X}^{(2)}, P_X)$ (Theorem 6), the $x$-dependent
self-referenced specializations when $P_{Y|X=x}^{(1)} \ll P_{Y|X=x}^{(2)}$ or
$P_{Y|X=x}^{(2)} \ll P_{Y|X=x}^{(1)}$ (Corollary 7), and the specializations to Shannon's
differential conditional entropy and discrete conditional entropy.

## Main declarations

* `Papers.arxiv_2502_02887.theorem6_expected_variation`,
  `Papers.arxiv_2502_02887.theorem6_expected_variation_klDiv`: general expected variation
  characterization for conditional probability measures dominated by a $\sigma$-finite measure $Q$.
* `Papers.arxiv_2502_02887.corollary7_ac_left`,
  `Papers.arxiv_2502_02887.corollary7_ac_left_klDiv`,
  `Papers.arxiv_2502_02887.corollary7_ac_right`,
  `Papers.arxiv_2502_02887.corollary7_ac_right_klDiv`: $x$-dependent reference measure
  specializations of Theorem 6 when $P_{Y|X=x}^{(1)} \ll P_{Y|X=x}^{(2)}$ or
  $P_{Y|X=x}^{(2)} \ll P_{Y|X=x}^{(1)}$ for every $x \in \mathbb{R}^n$.
* `Papers.arxiv_2502_02887.condDiffEntropy`,
  `Papers.arxiv_2502_02887.condDiffEntropy_def`,
  `Papers.arxiv_2502_02887.integral_relEntropy_volume_eq_neg_condDiffEntropy`,
  `Papers.arxiv_2502_02887.theorem6_lebesgue_condDiffEntropy`: Shannon differential conditional
  entropy $\mathsf{h}(P_{Y|X} \mid P_X)$ and Lebesgue specialization of Theorem 6.
* `Papers.arxiv_2502_02887.condDiscreteEntropy`,
  `Papers.arxiv_2502_02887.condDiscreteEntropy_def`,
  `Papers.arxiv_2502_02887.condDiscreteEntropy_eq_integral_toReal_shannonEntropy`,
  `Papers.arxiv_2502_02887.integral_relEntropy_countingMeasureOn_eq_neg_condDiscreteEntropy`,
  `Papers.arxiv_2502_02887.theorem6_counting_condDiscreteEntropy`: Shannon discrete conditional
  entropy $\mathsf{H}(P_{Y|X} \mid P_X)$ bridged to `InformationTheory.shannonEntropy` and
  counting-measure specialization of Theorem 6.

## Source correspondence

* `V2-PerlazaBisson-Arxiv.tex` (`arXiv:2502.02887v2`), Section 4:
  Theorem 6 (`\label{TheoremDecember23at13h22in2024Nice}`,
  Eq. (28) `\label{EqDecember26at12h48in2024Nice}`),
  Corollary 7 (Eqs. (29)–(30)), Lebesgue conditional
  differential entropy paragraph (lines 561–565), and counting conditional discrete entropy
  paragraph (lines 567–571, Eq. (31)).

## Formalization Notes

None in Section 4.
-/

@[expose] public section

namespace Papers.arxiv_2502_02887

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

section ExpectedVariationTheorems

variable {n m : ℕ}

/-- Closed-form representation of the expected variation
$\bar{\mathsf{G}}_h(P_{Y|X}^{(1)}, P_{Y|X}^{(2)}, P_X)$ with respect to a $\sigma$-finite
reference measure $Q$ and an $(h, Q, \lambda)$-Gibbs conditional probability measure $P_0$
($\lambda \neq 0$):
$\bar{\mathsf{G}}_h(P_{Y|X}^{(1)}, P_{Y|X}^{(2)}, P_X) = \frac{1}{\lambda} \int
\bigl(D(P_{Y|X=x}^{(1)} \Vert P_0(x)) - D(P_{Y|X=x}^{(2)} \Vert P_0(x)) +
D(P_{Y|X=x}^{(2)} \Vert Q) - D(P_{Y|X=x}^{(1)} \Vert Q)\bigr)\,\mathrm{d}P_X(x)$. -/
theorem theorem6_expected_variation
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] {lam : ℝ} (hlam : lam ≠ 0)
    {P₀ P₁ P₂ : CondProbMeasure n m} (PX : Measure (EuclideanSpace ℝ (Fin n)))
    (hP₀ : IsGibbsCondProbMeasure h Q lam P₀) [IsMarkovKernel P₁] [IsMarkovKernel P₂]
    (hP₁Q : ∀ x, P₁ x ≪ Q) (hP₂Q : ∀ x, P₂ x ≪ Q)
    (hi₀ : ∀ x, Integrable (fun y ↦ h x y) (P₀ x))
    (hi₁ : ∀ x, Integrable (fun y ↦ h x y) (P₁ x))
    (hi₂ : ∀ x, Integrable (fun y ↦ h x y) (P₂ x))
    (hllr₁ : ∀ x, Integrable (MeasureTheory.llr (P₁ x) Q) (P₁ x))
    (hllr₂ : ∀ x, Integrable (MeasureTheory.llr (P₂ x) Q) (P₂ x)) :
    GBar h P₁ P₂ PX =
      (1 / lam) * ∫ x, (relEntropy (P₁ x) (P₀ x) - relEntropy (P₂ x) (P₀ x) +
        relEntropy (P₂ x) Q - relEntropy (P₁ x) Q) ∂PX := by
  rw [GBar_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact theorem4_measure_variation hlam (hP₀.2 x) (hi₀ x) (hP₁Q x) (hP₂Q x) (hi₁ x) (hi₂ x)
    (hllr₁ x) (hllr₂ x)

/-- Version of `theorem6_expected_variation` expressed using `(InformationTheory.klDiv ...).toReal`
when $Q$ is a probability measure. -/
theorem theorem6_expected_variation_klDiv
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure Q] {lam : ℝ} (hlam : lam ≠ 0)
    {P₀ P₁ P₂ : CondProbMeasure n m} (PX : Measure (EuclideanSpace ℝ (Fin n)))
    (hP₀ : IsGibbsCondProbMeasure h Q lam P₀) [IsMarkovKernel P₁] [IsMarkovKernel P₂]
    (hP₁Q : ∀ x, P₁ x ≪ Q) (hP₂Q : ∀ x, P₂ x ≪ Q)
    (hi₀ : ∀ x, Integrable (fun y ↦ h x y) (P₀ x))
    (hi₁ : ∀ x, Integrable (fun y ↦ h x y) (P₁ x))
    (hi₂ : ∀ x, Integrable (fun y ↦ h x y) (P₂ x))
    (hllr₁ : ∀ x, Integrable (MeasureTheory.llr (P₁ x) Q) (P₁ x))
    (hllr₂ : ∀ x, Integrable (MeasureTheory.llr (P₂ x) Q) (P₂ x)) :
    GBar h P₁ P₂ PX =
      (1 / lam) * ∫ x, ((InformationTheory.klDiv (P₁ x) (P₀ x)).toReal -
        (InformationTheory.klDiv (P₂ x) (P₀ x)).toReal +
        (InformationTheory.klDiv (P₂ x) Q).toReal -
        (InformationTheory.klDiv (P₁ x) Q).toReal) ∂PX := by
  rw [GBar_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact theorem4_measure_variation_klDiv hlam (hP₀.2 x) (hi₀ x) (hP₁Q x) (hP₂Q x) (hi₁ x) (hi₂ x)
    (hllr₁ x) (hllr₂ x)

/-- Self-referenced expected variation identity under left absolute continuity: when
$P_{Y|X=x}^{(1)} \ll P_{Y|X=x}^{(2)}$ for every $x \in \mathbb{R}^n$ and $P_0(x)$ is an
$(h, P_{Y|X=x}^{(2)}, \lambda)$-Gibbs probability measure ($\lambda \neq 0$),
$\bar{\mathsf{G}}_h(P_{Y|X}^{(1)}, P_{Y|X}^{(2)}, P_X) = \frac{1}{\lambda} \int
\bigl(D(P_{Y|X=x}^{(1)} \Vert P_0(x)) - D(P_{Y|X=x}^{(2)} \Vert P_0(x)) -
D(P_{Y|X=x}^{(1)} \Vert P_{Y|X=x}^{(2)})\bigr)\,\mathrm{d}P_X(x)$. -/
theorem corollary7_ac_left
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {lam : ℝ} (hlam : lam ≠ 0) {P₀ P₁ P₂ : CondProbMeasure n m}
    (PX : Measure (EuclideanSpace ℝ (Fin n))) [IsMarkovKernel P₁] [IsMarkovKernel P₂]
    (hP₀ : ∀ x, IsGibbsProbMeasure h (P₂ x) lam x (P₀ x))
    (hP₁₂ : ∀ x, P₁ x ≪ P₂ x)
    (hi₀ : ∀ x, Integrable (fun y ↦ h x y) (P₀ x))
    (hi₁ : ∀ x, Integrable (fun y ↦ h x y) (P₁ x))
    (hi₂ : ∀ x, Integrable (fun y ↦ h x y) (P₂ x))
    (hllr₁ : ∀ x, Integrable (MeasureTheory.llr (P₁ x) (P₂ x)) (P₁ x)) :
    GBar h P₁ P₂ PX =
      (1 / lam) * ∫ x, (relEntropy (P₁ x) (P₀ x) - relEntropy (P₂ x) (P₀ x) -
        relEntropy (P₁ x) (P₂ x)) ∂PX := by
  rw [GBar_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact corollary5_ac_left hlam (hP₀ x) (hi₀ x) (hP₁₂ x) (hi₁ x) (hi₂ x) (hllr₁ x)

/-- Version of `corollary7_ac_left` using `(InformationTheory.klDiv ...).toReal`. -/
theorem corollary7_ac_left_klDiv
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {lam : ℝ} (hlam : lam ≠ 0) {P₀ P₁ P₂ : CondProbMeasure n m}
    (PX : Measure (EuclideanSpace ℝ (Fin n))) [IsMarkovKernel P₁] [IsMarkovKernel P₂]
    (hP₀ : ∀ x, IsGibbsProbMeasure h (P₂ x) lam x (P₀ x))
    (hP₁₂ : ∀ x, P₁ x ≪ P₂ x)
    (hi₀ : ∀ x, Integrable (fun y ↦ h x y) (P₀ x))
    (hi₁ : ∀ x, Integrable (fun y ↦ h x y) (P₁ x))
    (hi₂ : ∀ x, Integrable (fun y ↦ h x y) (P₂ x))
    (hllr₁ : ∀ x, Integrable (MeasureTheory.llr (P₁ x) (P₂ x)) (P₁ x)) :
    GBar h P₁ P₂ PX =
      (1 / lam) * ∫ x, ((InformationTheory.klDiv (P₁ x) (P₀ x)).toReal -
        (InformationTheory.klDiv (P₂ x) (P₀ x)).toReal -
        (InformationTheory.klDiv (P₁ x) (P₂ x)).toReal) ∂PX := by
  rw [GBar_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact corollary5_ac_left_klDiv hlam (hP₀ x) (hi₀ x) (hP₁₂ x) (hi₁ x) (hi₂ x) (hllr₁ x)

/-- Self-referenced expected variation identity under right absolute continuity: when
$P_{Y|X=x}^{(2)} \ll P_{Y|X=x}^{(1)}$ for every $x \in \mathbb{R}^n$ and $P_0(x)$ is an
$(h, P_{Y|X=x}^{(1)}, \lambda)$-Gibbs probability measure ($\lambda \neq 0$),
$\bar{\mathsf{G}}_h(P_{Y|X}^{(1)}, P_{Y|X}^{(2)}, P_X) = \frac{1}{\lambda} \int
\bigl(D(P_{Y|X=x}^{(1)} \Vert P_0(x)) - D(P_{Y|X=x}^{(2)} \Vert P_0(x)) +
D(P_{Y|X=x}^{(2)} \Vert P_{Y|X=x}^{(1)})\bigr)\,\mathrm{d}P_X(x)$. -/
theorem corollary7_ac_right
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {lam : ℝ} (hlam : lam ≠ 0) {P₀ P₁ P₂ : CondProbMeasure n m}
    (PX : Measure (EuclideanSpace ℝ (Fin n))) [IsMarkovKernel P₁] [IsMarkovKernel P₂]
    (hP₀ : ∀ x, IsGibbsProbMeasure h (P₁ x) lam x (P₀ x))
    (hP₂₁ : ∀ x, P₂ x ≪ P₁ x)
    (hi₀ : ∀ x, Integrable (fun y ↦ h x y) (P₀ x))
    (hi₁ : ∀ x, Integrable (fun y ↦ h x y) (P₁ x))
    (hi₂ : ∀ x, Integrable (fun y ↦ h x y) (P₂ x))
    (hllr₂ : ∀ x, Integrable (MeasureTheory.llr (P₂ x) (P₁ x)) (P₂ x)) :
    GBar h P₁ P₂ PX =
      (1 / lam) * ∫ x, (relEntropy (P₁ x) (P₀ x) - relEntropy (P₂ x) (P₀ x) +
        relEntropy (P₂ x) (P₁ x)) ∂PX := by
  rw [GBar_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact corollary5_ac_right hlam (hP₀ x) (hi₀ x) (hP₂₁ x) (hi₁ x) (hi₂ x) (hllr₂ x)

/-- Version of `corollary7_ac_right` using `(InformationTheory.klDiv ...).toReal`. -/
theorem corollary7_ac_right_klDiv
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {lam : ℝ} (hlam : lam ≠ 0) {P₀ P₁ P₂ : CondProbMeasure n m}
    (PX : Measure (EuclideanSpace ℝ (Fin n))) [IsMarkovKernel P₁] [IsMarkovKernel P₂]
    (hP₀ : ∀ x, IsGibbsProbMeasure h (P₁ x) lam x (P₀ x))
    (hP₂₁ : ∀ x, P₂ x ≪ P₁ x)
    (hi₀ : ∀ x, Integrable (fun y ↦ h x y) (P₀ x))
    (hi₁ : ∀ x, Integrable (fun y ↦ h x y) (P₁ x))
    (hi₂ : ∀ x, Integrable (fun y ↦ h x y) (P₂ x))
    (hllr₂ : ∀ x, Integrable (MeasureTheory.llr (P₂ x) (P₁ x)) (P₂ x)) :
    GBar h P₁ P₂ PX =
      (1 / lam) * ∫ x, ((InformationTheory.klDiv (P₁ x) (P₀ x)).toReal -
        (InformationTheory.klDiv (P₂ x) (P₀ x)).toReal +
        (InformationTheory.klDiv (P₂ x) (P₁ x)).toReal) ∂PX := by
  rw [GBar_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact corollary5_ac_right_klDiv hlam (hP₀ x) (hi₀ x) (hP₂₁ x) (hi₁ x) (hi₂ x) (hllr₂ x)

end ExpectedVariationTheorems

section ConditionalEntropySpecializations

variable {n m : ℕ}

/-- Shannon differential conditional entropy
$\mathsf{h}(P_{Y|X} \mid P_X) = \int \mathsf{h}(P_{Y|X=x})\,\mathrm{d}P_X(x)$. -/
noncomputable def condDiffEntropy (PYX : CondProbMeasure n m)
    (PX : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ x, lebesgueDiffEntropy (PYX x) ∂PX

/-- Definitional unfolding of `condDiffEntropy`. -/
theorem condDiffEntropy_def (PYX : CondProbMeasure n m)
    (PX : Measure (EuclideanSpace ℝ (Fin n))) :
    condDiffEntropy PYX PX = ∫ x, lebesgueDiffEntropy (PYX x) ∂PX :=
  rfl

/-- Bridge identifying $-\int D(P_{Y|X=x} \Vert \mathrm{volume})\,\mathrm{d}P_X(x)$ with Shannon
differential conditional entropy $\mathsf{h}(P_{Y|X} \mid P_X)$. -/
theorem integral_relEntropy_volume_eq_neg_condDiffEntropy (PYX : CondProbMeasure n m)
    (PX : Measure (EuclideanSpace ℝ (Fin n))) [IsMarkovKernel PYX]
    (hP : ∀ x, PYX x ≪ volume)
    (hent : ∀ x, Integrable
      (fun y ↦ ((PYX x).rnDeriv volume y).toReal * Real.log ((PYX x).rnDeriv volume y).toReal)
      volume) :
    -∫ x, relEntropy (PYX x) volume ∂PX = condDiffEntropy PYX PX := by
  rw [condDiffEntropy_def, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [relEntropy_volume_eq_neg_lebesgueDiffEntropy (PYX x) (hP x) (hent x), neg_neg]

/-- Specialization of `theorem6_expected_variation` to Lebesgue measure, replacing the reference
divergences with Shannon differential conditional entropies $\mathsf{h}(P_{Y|X}^{(1)} \mid P_X)$
and $\mathsf{h}(P_{Y|X}^{(2)} \mid P_X)$. -/
theorem theorem6_lebesgue_condDiffEntropy
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {lam : ℝ} (hlam : lam ≠ 0) {P₀ P₁ P₂ : CondProbMeasure n m}
    (PX : Measure (EuclideanSpace ℝ (Fin n)))
    (hP₀ : IsGibbsCondProbMeasure h volume lam P₀) [IsMarkovKernel P₁] [IsMarkovKernel P₂]
    (hP₁ : ∀ x, P₁ x ≪ volume) (hP₂ : ∀ x, P₂ x ≪ volume)
    (hi₀ : ∀ x, Integrable (fun y ↦ h x y) (P₀ x))
    (hi₁ : ∀ x, Integrable (fun y ↦ h x y) (P₁ x))
    (hi₂ : ∀ x, Integrable (fun y ↦ h x y) (P₂ x))
    (hent₁ : ∀ x, Integrable
      (fun y ↦ ((P₁ x).rnDeriv volume y).toReal * Real.log ((P₁ x).rnDeriv volume y).toReal)
      volume)
    (hent₂ : ∀ x, Integrable
      (fun y ↦ ((P₂ x).rnDeriv volume y).toReal * Real.log ((P₂ x).rnDeriv volume y).toReal)
      volume)
    (hint_diff : Integrable (fun x ↦ relEntropy (P₁ x) (P₀ x) - relEntropy (P₂ x) (P₀ x)) PX)
    (hint_h₁ : Integrable (fun x ↦ lebesgueDiffEntropy (P₁ x)) PX)
    (hint_h₂ : Integrable (fun x ↦ lebesgueDiffEntropy (P₂ x)) PX) :
    GBar h P₁ P₂ PX =
      (1 / lam) * ((∫ x, (relEntropy (P₁ x) (P₀ x) - relEntropy (P₂ x) (P₀ x)) ∂PX) -
        condDiffEntropy P₂ PX + condDiffEntropy P₁ PX) := by
  have hllr₁ : ∀ x, Integrable (MeasureTheory.llr (P₁ x) volume) (P₁ x) := fun x ↦
    (integrable_toReal_rnDeriv_mul_iff (hP₁ x)).mp (hent₁ x)
  have hllr₂ : ∀ x, Integrable (MeasureTheory.llr (P₂ x) volume) (P₂ x) := fun x ↦
    (integrable_toReal_rnDeriv_mul_iff (hP₂ x)).mp (hent₂ x)
  rw [theorem6_expected_variation hlam PX hP₀ hP₁ hP₂ hi₀ hi₁ hi₂ hllr₁ hllr₂]
  have hcongr : (fun x ↦ relEntropy (P₁ x) (P₀ x) - relEntropy (P₂ x) (P₀ x) +
        relEntropy (P₂ x) volume - relEntropy (P₁ x) volume) =
      fun x ↦ (relEntropy (P₁ x) (P₀ x) - relEntropy (P₂ x) (P₀ x)) -
        lebesgueDiffEntropy (P₂ x) + lebesgueDiffEntropy (P₁ x) := by
    ext x
    rw [relEntropy_volume_eq_neg_lebesgueDiffEntropy (P₁ x) (hP₁ x) (hent₁ x),
      relEntropy_volume_eq_neg_lebesgueDiffEntropy (P₂ x) (hP₂ x) (hent₂ x)]
    ring
  have hadd := integral_add (hint_diff.sub hint_h₂) hint_h₁
  have hsub := integral_sub hint_diff hint_h₂
  dsimp only [Pi.sub_apply] at hadd hsub
  rw [hcongr, hadd, hsub, condDiffEntropy_def, condDiffEntropy_def]

/-- Shannon discrete conditional entropy on a countable subset $\mathcal{Y} \subseteq \mathbb{R}^m$:
$\mathsf{H}(P_{Y|X} \mid P_X) = \int \mathsf{H}(P_{Y|X=x})\,\mathrm{d}P_X(x)$. -/
noncomputable def condDiscreteEntropy (Yset : Set (EuclideanSpace ℝ (Fin m)))
    (PYX : CondProbMeasure n m) (PX : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ x, discreteEntropy Yset (PYX x) ∂PX

/-- Definitional unfolding of `condDiscreteEntropy`. -/
theorem condDiscreteEntropy_def (Yset : Set (EuclideanSpace ℝ (Fin m)))
    (PYX : CondProbMeasure n m) (PX : Measure (EuclideanSpace ℝ (Fin n))) :
    condDiscreteEntropy Yset PYX PX = ∫ x, discreteEntropy Yset (PYX x) ∂PX :=
  rfl

/-- Bridge expressing `condDiscreteEntropy Yset PYX PX` directly as the expectation of canonical
`(InformationTheory.shannonEntropy (PYX x)).toReal`. -/
theorem condDiscreteEntropy_eq_integral_toReal_shannonEntropy
    {Yset : Set (EuclideanSpace ℝ (Fin m))} (hY : Yset.Countable)
    (PYX : CondProbMeasure n m) (PX : Measure (EuclideanSpace ℝ (Fin n))) [IsMarkovKernel PYX]
    (hP : ∀ x, PYX x ≪ countingMeasureOn Yset)
    (hllr : ∀ x, Integrable (MeasureTheory.llr (PYX x) (countingMeasureOn Yset)) (PYX x)) :
    condDiscreteEntropy Yset PYX PX =
      ∫ x, (InformationTheory.shannonEntropy (PYX x)).toReal ∂PX := by
  rw [condDiscreteEntropy_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact discreteEntropy_eq_toReal_shannonEntropy hY (PYX x) (hP x) (hllr x)

/-- Bridge identifying $-\int D(P_{Y|X=x} \Vert \mathrm{count}|_{\mathcal{Y}})\,\mathrm{d}P_X(x)$
with Shannon discrete conditional entropy $\mathsf{H}(P_{Y|X} \mid P_X)$. -/
theorem integral_relEntropy_countingMeasureOn_eq_neg_condDiscreteEntropy
    {Yset : Set (EuclideanSpace ℝ (Fin m))} (hY : Yset.Countable)
    (PYX : CondProbMeasure n m) (PX : Measure (EuclideanSpace ℝ (Fin n))) [IsMarkovKernel PYX]
    (hP : ∀ x, PYX x ≪ countingMeasureOn Yset)
    (hllr : ∀ x, Integrable (MeasureTheory.llr (PYX x) (countingMeasureOn Yset)) (PYX x)) :
    -∫ x, relEntropy (PYX x) (countingMeasureOn Yset) ∂PX = condDiscreteEntropy Yset PYX PX := by
  rw [condDiscreteEntropy_def, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [relEntropy_countingMeasureOn_eq_neg_discreteEntropy hY (PYX x) (hP x) (hllr x), neg_neg]

/-- Specialization of `theorem6_expected_variation` to counting measure on a countable subset
$\mathcal{Y} \subseteq \mathbb{R}^m$, replacing the reference divergences with Shannon discrete
conditional entropies $\mathsf{H}(P_{Y|X}^{(1)} \mid P_X)$ and
$\mathsf{H}(P_{Y|X}^{(2)} \mid P_X)$. -/
theorem theorem6_counting_condDiscreteEntropy
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Yset : Set (EuclideanSpace ℝ (Fin m))} (hY : Yset.Countable)
    {lam : ℝ} (hlam : lam ≠ 0) {P₀ P₁ P₂ : CondProbMeasure n m}
    (PX : Measure (EuclideanSpace ℝ (Fin n)))
    (hP₀ : IsGibbsCondProbMeasure h (countingMeasureOn Yset) lam P₀)
    [IsMarkovKernel P₁] [IsMarkovKernel P₂]
    (hP₁ : ∀ x, P₁ x ≪ countingMeasureOn Yset) (hP₂ : ∀ x, P₂ x ≪ countingMeasureOn Yset)
    (hi₀ : ∀ x, Integrable (fun y ↦ h x y) (P₀ x))
    (hi₁ : ∀ x, Integrable (fun y ↦ h x y) (P₁ x))
    (hi₂ : ∀ x, Integrable (fun y ↦ h x y) (P₂ x))
    (hllr₁ : ∀ x, Integrable (MeasureTheory.llr (P₁ x) (countingMeasureOn Yset)) (P₁ x))
    (hllr₂ : ∀ x, Integrable (MeasureTheory.llr (P₂ x) (countingMeasureOn Yset)) (P₂ x))
    (hint_diff : Integrable (fun x ↦ relEntropy (P₁ x) (P₀ x) - relEntropy (P₂ x) (P₀ x)) PX)
    (hint_H₁ : Integrable (fun x ↦ discreteEntropy Yset (P₁ x)) PX)
    (hint_H₂ : Integrable (fun x ↦ discreteEntropy Yset (P₂ x)) PX) :
    GBar h P₁ P₂ PX =
      (1 / lam) * ((∫ x, (relEntropy (P₁ x) (P₀ x) - relEntropy (P₂ x) (P₀ x)) ∂PX) -
        condDiscreteEntropy Yset P₂ PX + condDiscreteEntropy Yset P₁ PX) := by
  have : SigmaFinite (countingMeasureOn Yset) := sigmaFinite_countingMeasureOn hY
  rw [theorem6_expected_variation hlam PX hP₀ hP₁ hP₂ hi₀ hi₁ hi₂ hllr₁ hllr₂]
  have hcongr : (fun x ↦ relEntropy (P₁ x) (P₀ x) - relEntropy (P₂ x) (P₀ x) +
        relEntropy (P₂ x) (countingMeasureOn Yset) -
        relEntropy (P₁ x) (countingMeasureOn Yset)) =
      fun x ↦ (relEntropy (P₁ x) (P₀ x) - relEntropy (P₂ x) (P₀ x)) -
        discreteEntropy Yset (P₂ x) + discreteEntropy Yset (P₁ x) := by
    ext x
    rw [relEntropy_countingMeasureOn_eq_neg_discreteEntropy hY (P₁ x) (hP₁ x) (hllr₁ x),
      relEntropy_countingMeasureOn_eq_neg_discreteEntropy hY (P₂ x) (hP₂ x) (hllr₂ x)]
    ring
  have hadd := integral_add (hint_diff.sub hint_H₂) hint_H₁
  have hsub := integral_sub hint_diff hint_H₂
  dsimp only [Pi.sub_apply] at hadd hsub
  rw [hcongr, hadd, hsub, condDiscreteEntropy_def, condDiscreteEntropy_def]

end ConditionalEntropySpecializations

end Papers.arxiv_2502_02887
