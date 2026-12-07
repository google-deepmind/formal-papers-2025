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

public import PaperLib.InformationTheory.Entropy.Differential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pointwise and Expected Expectation Variations on Euclidean Spaces

This module formalizes Section 1 of Samir M. Perlaza and Gaetan Bisson,
*"Variations on the Expectation due to Changes in the Probability Measure"* (`arXiv:2502.02887v2`),
introducing pointwise expectation variations $\mathsf{G}_h(x, P_1, P_2)$, Borel conditional
probability measures $\triangle(\mathbb{R}^m \mid \mathbb{R}^n)$ as Markov kernels, expected
variations $\bar{\mathsf{G}}_h(P_{Y|X}^{(1)}, P_{Y|X}^{(2)}, P_X)$ with their joint
composition-product representation, output marginal measures $P_Y = P_{Y|X} \circ_m P_X$, and
log-likelihood relative entropy bridged to `InformationTheory.klDiv`,
`TauCeti.boltzmannEntropy`, and `InformationTheory.relDiffEntropy`.

## Main declarations

* `Papers.arxiv_2502_02887.G`, `Papers.arxiv_2502_02887.G_def`,
  `Papers.arxiv_2502_02887.G_self`, `Papers.arxiv_2502_02887.G_antisymm`,
  `Papers.arxiv_2502_02887.G_add`, `Papers.arxiv_2502_02887.G_eq_sub_add_sub`: pointwise
  expectation variation $\mathsf{G}_h(x, P_1, P_2)$ and its algebraic cocycle identities.
* `Papers.arxiv_2502_02887.CondProbMeasure`,
  `Papers.arxiv_2502_02887.CondProbMeasure.ofFamily`,
  `Papers.arxiv_2502_02887.CondProbMeasure.ofFamily_apply`,
  `Papers.arxiv_2502_02887.CondProbMeasure.isMarkovKernel_ofFamily`: conditional probability
  measures $\triangle(\mathbb{R}^m \mid \mathbb{R}^n)$ represented on canonical
  `ProbabilityTheory.Kernel`.
* `Papers.arxiv_2502_02887.GBar`, `Papers.arxiv_2502_02887.GBar_def`,
  `Papers.arxiv_2502_02887.GBar_self`,
  `Papers.arxiv_2502_02887.GBar_eq_integral_compProd_sub`: expected variation
  $\bar{\mathsf{G}}_h(P_{Y|X}^{(1)}, P_{Y|X}^{(2)}, P_X)$ and its composition-product
  expectation difference identity.
* `Papers.arxiv_2502_02887.marginalMeasure`, `Papers.arxiv_2502_02887.marginalMeasure_def`,
  `Papers.arxiv_2502_02887.marginalMeasure_apply`,
  `Papers.arxiv_2502_02887.marginalMeasure_real_apply`,
  `Papers.arxiv_2502_02887.isProbabilityMeasure_marginalMeasure`,
  `Papers.arxiv_2502_02887.GBar_marginal_eq`: output marginal probability measure
  $P_Y(A) = \int P_{Y|X=x}(A)\,\mathrm{d}P_X(x)$ and marginal-versus-conditional variation
  $\bar{\mathsf{G}}_h(P_Y, P_{Y|X}, P_X)$.
* `Papers.arxiv_2502_02887.relEntropy`, `Papers.arxiv_2502_02887.relEntropy_def`,
  `Papers.arxiv_2502_02887.relEntropy_self`,
  `Papers.arxiv_2502_02887.relEntropy_eq_toReal_klDiv`,
  `Papers.arxiv_2502_02887.klDiv_eq_ofReal_relEntropy`,
  `Papers.arxiv_2502_02887.relEntropy_nonneg`,
  `Papers.arxiv_2502_02887.relEntropy_eq_zero_iff`,
  `Papers.arxiv_2502_02887.relEntropy_eq_toReal_boltzmannEntropy`,
  `Papers.arxiv_2502_02887.relEntropy_eq_neg_toReal_relDiffEntropy`: integral log-likelihood
  relative entropy $D(P \Vert Q) = \int \log(\mathrm{d}P/\mathrm{d}Q)\,\mathrm{d}P$ and its exact
  bridges to `InformationTheory.klDiv`, `TauCeti.boltzmannEntropy`, and
  `InformationTheory.relDiffEntropy`.

## Source correspondence

* `V2-PerlazaBisson-Arxiv.tex` (`arXiv:2502.02887v2`), Section 1:
  Eq. (1), Definition 1,
  Eq. (2), Eq. (3) (joint expectation identity,
  lines 147–151), Eq. (4), and
  Eq. (5).

## Formalization Notes

None in Section 1.
-/

@[expose] public section

namespace Papers.arxiv_2502_02887

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

section PointwiseAndConditional

variable {n m : ℕ}

/-- Pointwise expectation variation of $y \mapsto h(x, y)$ when changing the probability measure on
$\mathbb{R}^m$ from $P_2$ to $P_1$:
$\mathsf{G}_h(x, P_1, P_2) = \int h(x, y)\,\mathrm{d}P_1(y) - \int h(x, y)\,\mathrm{d}P_2(y)$. -/
noncomputable def G (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin m))) : ℝ :=
  (∫ y, h x y ∂P₁) - ∫ y, h x y ∂P₂

/-- Definitional unfolding of `G`. -/
theorem G_def (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin m))) :
    G h x P₁ P₂ = (∫ y, h x y ∂P₁) - ∫ y, h x y ∂P₂ :=
  rfl

/-- Pointwise expectation variation vanishes when the two probability measures coincide. -/
@[simp, grind =]
theorem G_self (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Measure (EuclideanSpace ℝ (Fin m))) :
    G h x P P = 0 :=
  sub_self _

/-- Reversing the order of probability measures negates `G`. -/
theorem G_antisymm (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin m))) :
    G h x P₁ P₂ = -G h x P₂ P₁ :=
  (neg_sub _ _).symm

/-- Cocycle additivity of `G` across three probability measures. -/
theorem G_add (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P₁ P₂ P₃ : Measure (EuclideanSpace ℝ (Fin m))) :
    G h x P₁ P₂ + G h x P₂ P₃ = G h x P₁ P₃ :=
  sub_add_sub_cancel _ _ _

/-- Expressing `G h x P₁ P₂` via an intermediate reference probability measure `P₀`. -/
theorem G_eq_sub_add_sub (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P₁ P₂ P₀ : Measure (EuclideanSpace ℝ (Fin m))) :
    G h x P₁ P₂ = G h x P₁ P₀ - G h x P₂ P₀ :=
  (sub_sub_sub_cancel_right _ _ _).symm

/-- Conditional probability measure $P_{Y|X} = (P_{Y|X=x})_{x \in \mathbb{R}^n}$ on $\mathbb{R}^m$
given $\mathbb{R}^n$, represented on canonical `ProbabilityTheory.Kernel` (Markov kernels when
`[IsMarkovKernel]`). -/
abbrev CondProbMeasure (n m : ℕ) :=
  ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))

/-- Constructs a `CondProbMeasure n m` from a family of measures $x \mapsto P(x)$ such that
$x \mapsto P(x)(A)$ is Borel measurable for every Borel set $A \subseteq \mathbb{R}^m$. -/
noncomputable def CondProbMeasure.ofFamily
    (P : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin m)))
    (hmeas : ∀ A : Set (EuclideanSpace ℝ (Fin m)), MeasurableSet A →
      Measurable (fun x ↦ P x A)) :
    CondProbMeasure n m :=
  ⟨P, Measure.measurable_of_measurable_coe P hmeas⟩

/-- Evaluating `CondProbMeasure.ofFamily` at $x \in \mathbb{R}^n$ returns $P(x)$. -/
@[simp, grind =]
theorem CondProbMeasure.ofFamily_apply
    (P : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin m)))
    (hmeas : ∀ A : Set (EuclideanSpace ℝ (Fin m)), MeasurableSet A →
      Measurable (fun x ↦ P x A))
    (x : EuclideanSpace ℝ (Fin n)) :
    (CondProbMeasure.ofFamily P hmeas) x = P x :=
  rfl

/-- A family of Borel probability measures with Borel measurable set evaluations induces a Markov
kernel. -/
theorem CondProbMeasure.isMarkovKernel_ofFamily
    (P : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin m)))
    (hprob : ∀ x, IsProbabilityMeasure (P x))
    (hmeas : ∀ A : Set (EuclideanSpace ℝ (Fin m)), MeasurableSet A →
      Measurable (fun x ↦ P x A)) :
    IsMarkovKernel (CondProbMeasure.ofFamily P hmeas) :=
  ⟨fun x ↦ hprob x⟩

/-- Expected variation of $h$ across two conditional probability measures $P_{Y|X}^{(1)}$ and
$P_{Y|X}^{(2)}$ averaged against an input probability measure $P_X$ on $\mathbb{R}^n$:
$\bar{\mathsf{G}}_h(P_{Y|X}^{(1)}, P_{Y|X}^{(2)}, P_X) =
\int \mathsf{G}_h(x, P_{Y|X=x}^{(1)}, P_{Y|X=x}^{(2)})\,\mathrm{d}P_X(x)$. -/
noncomputable def GBar (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (P₁ P₂ : CondProbMeasure n m) (PX : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ x, G h x (P₁ x) (P₂ x) ∂PX

/-- Definitional unfolding of `GBar`. -/
theorem GBar_def (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (P₁ P₂ : CondProbMeasure n m) (PX : Measure (EuclideanSpace ℝ (Fin n))) :
    GBar h P₁ P₂ PX = ∫ x, G h x (P₁ x) (P₂ x) ∂PX :=
  rfl

/-- Expected variation vanishes when the two conditional probability measures coincide. -/
@[simp, grind =]
theorem GBar_self (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (P : CondProbMeasure n m) (PX : Measure (EuclideanSpace ℝ (Fin n))) :
    GBar h P P PX = 0 := by
  simp [GBar_def]

private lemma integrable_kernel_integral_of_compProd
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {κ : CondProbMeasure n m} {PX : Measure (EuclideanSpace ℝ (Fin n))}
    [SFinite PX] [IsSFiniteKernel κ]
    (hi : Integrable (Function.uncurry h) (PX ⊗ₘ κ)) :
    Integrable (fun x ↦ ∫ y, h x y ∂κ x) PX := by
  have hnorm : Integrable (fun x ↦ ∫ y, ‖h x y‖ ∂κ x) PX := by
    rw [Measure.compProd, ProbabilityTheory.integrable_compProd_iff hi.1] at hi
    simpa [Kernel.prodMkLeft_apply, Kernel.const_apply] using hi.2
  have haesm : AEStronglyMeasurable (fun x ↦ ∫ y, h x y ∂κ x) PX := by
    rw [Measure.compProd] at hi
    simpa [Kernel.prodMkLeft_apply, Kernel.const_apply] using hi.1.integral_kernel_compProd
  refine hnorm.mono haesm (ae_of_all _ fun x ↦ ?_)
  have hnn : 0 ≤ ∫ y, ‖h x y‖ ∂κ x :=
    integral_nonneg (α := EuclideanSpace ℝ (Fin m)) fun y ↦ norm_nonneg (h x y)
  rw [Real.norm_of_nonneg hnn]
  exact norm_integral_le_integral_norm _

/-- Joint expectation representation of $\bar{\mathsf{G}}_h$: difference of Bochner integrals of $h$
under the composition-product joint laws $P_X \otimes_m P_{Y|X}^{(1)}$ and
$P_X \otimes_m P_{Y|X}^{(2)}$. -/
theorem GBar_eq_integral_compProd_sub
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (P₁ P₂ : CondProbMeasure n m) (PX : Measure (EuclideanSpace ℝ (Fin n)))
    [SFinite PX] [IsSFiniteKernel P₁] [IsSFiniteKernel P₂]
    (hi₁ : Integrable (Function.uncurry h) (PX ⊗ₘ P₁))
    (hi₂ : Integrable (Function.uncurry h) (PX ⊗ₘ P₂)) :
    GBar h P₁ P₂ PX =
      (∫ p, h p.1 p.2 ∂(PX ⊗ₘ P₁)) - ∫ p, h p.1 p.2 ∂(PX ⊗ₘ P₂) := by
  have hint₁ := integrable_kernel_integral_of_compProd hi₁
  have hint₂ := integrable_kernel_integral_of_compProd hi₂
  have hcp₁ : ∫ p, h p.1 p.2 ∂(PX ⊗ₘ P₁) = ∫ x, ∫ y, h x y ∂P₁ x ∂PX := by
    change ∫ p, Function.uncurry h p ∂(PX ⊗ₘ P₁) =
      ∫ x, ∫ y, Function.uncurry h (x, y) ∂P₁ x ∂PX
    exact Measure.integral_compProd hi₁
  have hcp₂ : ∫ p, h p.1 p.2 ∂(PX ⊗ₘ P₂) = ∫ x, ∫ y, h x y ∂P₂ x ∂PX := by
    change ∫ p, Function.uncurry h p ∂(PX ⊗ₘ P₂) =
      ∫ x, ∫ y, Function.uncurry h (x, y) ∂P₂ x ∂PX
    exact Measure.integral_compProd hi₂
  rw [GBar_def]
  simp_rw [G_def]
  rw [integral_sub hint₁ hint₂, hcp₁, hcp₂]

/-- Output marginal probability measure $P_Y$ of the joint law $P_X \otimes_m P_{Y|X}$:
$P_Y(A) = \int P_{Y|X=x}(A)\,\mathrm{d}P_X(x)$. -/
noncomputable def marginalMeasure (PYX : CondProbMeasure n m)
    (PX : Measure (EuclideanSpace ℝ (Fin n))) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  PYX ∘ₘ PX

/-- Definitional unfolding of `marginalMeasure`. -/
theorem marginalMeasure_def (PYX : CondProbMeasure n m)
    (PX : Measure (EuclideanSpace ℝ (Fin n))) :
    marginalMeasure PYX PX = PYX ∘ₘ PX :=
  rfl

/-- Extended-nonnegative set evaluation of `marginalMeasure`:
$P_Y(A) = \int P_{Y|X=x}(A)\,\mathrm{d}P_X(x)$. -/
theorem marginalMeasure_apply (PYX : CondProbMeasure n m)
    (PX : Measure (EuclideanSpace ℝ (Fin n)))
    {A : Set (EuclideanSpace ℝ (Fin m))} (hA : MeasurableSet A) :
    marginalMeasure PYX PX A = ∫⁻ x, PYX x A ∂PX :=
  Measure.bind_apply hA PYX.aemeasurable

/-- Real-valued set evaluation of `marginalMeasure` as a Bochner integral against $P_X$:
$P_Y(A) = \int P_{Y|X=x}(A)\,\mathrm{d}P_X(x)$. -/
theorem marginalMeasure_real_apply (PYX : CondProbMeasure n m)
    (PX : Measure (EuclideanSpace ℝ (Fin n))) [IsMarkovKernel PYX]
    {A : Set (EuclideanSpace ℝ (Fin m))} (hA : MeasurableSet A) :
    (marginalMeasure PYX PX).real A = ∫ x, (PYX x).real A ∂PX := by
  rw [measureReal_def, marginalMeasure_apply PYX PX hA,
    ← integral_toReal (Kernel.measurable_coe PYX hA).aemeasurable
      (ae_of_all _ fun x ↦ measure_lt_top (PYX x) A)]
  rfl

/-- The marginal measure `marginalMeasure PYX PX` of a Markov kernel under a probability measure is
a probability measure. -/
theorem isProbabilityMeasure_marginalMeasure (PYX : CondProbMeasure n m)
    (PX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure PX] [IsMarkovKernel PYX] :
    IsProbabilityMeasure (marginalMeasure PYX PX) := by
  rw [marginalMeasure_def]
  infer_instance

/-- Joint product-versus-conditional expectation identity:
$\bar{\mathsf{G}}_h(P_Y, P_{Y|X}, P_X) =
\int h(x, y)\,\mathrm{d}(P_X \otimes P_Y)(x, y) -
\int h(x, y)\,\mathrm{d}(P_X \otimes_m P_{Y|X})(x, y)$. -/
theorem GBar_marginal_eq (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (PY : Measure (EuclideanSpace ℝ (Fin m))) (PYX : CondProbMeasure n m)
    (PX : Measure (EuclideanSpace ℝ (Fin n))) [SFinite PX] [SFinite PY] [IsSFiniteKernel PYX]
    (hi₁ : Integrable (Function.uncurry h) (PX.prod PY))
    (hi₂ : Integrable (Function.uncurry h) (PX ⊗ₘ PYX)) :
    GBar h (ProbabilityTheory.Kernel.const _ PY) PYX PX =
      (∫ p, h p.1 p.2 ∂(PX.prod PY)) - ∫ p, h p.1 p.2 ∂(PX ⊗ₘ PYX) := by
  have hi₁' : Integrable (Function.uncurry h) (PX ⊗ₘ Kernel.const _ PY) := by
    rwa [Measure.compProd_const]
  rw [GBar_eq_integral_compProd_sub h (Kernel.const _ PY) PYX PX hi₁' hi₂,
    Measure.compProd_const]

end PointwiseAndConditional

section RelativeEntropyBridges

variable {m : ℕ}

/-- Real-valued relative entropy (Kullback–Leibler divergence) defined via the integral of the
log-likelihood ratio:
$D(P \Vert Q) = \int \log\bigl(\frac{\mathrm{d}P}{\mathrm{d}Q}(y)\bigr)\,\mathrm{d}P(y)$.
Bridges seamlessly between `(InformationTheory.klDiv P Q).toReal` for probability measures,
`(TauCeti.boltzmannEntropy Q P).toReal` for general $\sigma$-finite $Q$, and
`-(InformationTheory.relDiffEntropy Q P).toReal` for Lebesgue and counting measures. -/
noncomputable def relEntropy (P Q : Measure (EuclideanSpace ℝ (Fin m))) : ℝ :=
  ∫ y, MeasureTheory.llr P Q y ∂P

/-- Definitional unfolding of `relEntropy`. -/
theorem relEntropy_def (P Q : Measure (EuclideanSpace ℝ (Fin m))) :
    relEntropy P Q = ∫ y, MeasureTheory.llr P Q y ∂P :=
  rfl

/-- Relative entropy of a $\sigma$-finite measure with respect to itself vanishes. -/
@[simp, grind =]
theorem relEntropy_self (P : Measure (EuclideanSpace ℝ (Fin m))) [SigmaFinite P] :
    relEntropy P P = 0 := by
  rw [relEntropy_def, integral_congr_ae (llr_self P)]
  simp

/-- For finite measures of equal total mass with $P \ll Q$, `relEntropy P Q` agrees with
`(InformationTheory.klDiv P Q).toReal`. -/
theorem relEntropy_eq_toReal_klDiv {P Q : Measure (EuclideanSpace ℝ (Fin m))}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) (h_eq : P Set.univ = Q Set.univ) :
    relEntropy P Q = (InformationTheory.klDiv P Q).toReal :=
  (InformationTheory.toReal_klDiv_of_measure_eq hPQ h_eq).symm

/-- For measures of equal total mass with $P \ll Q$ and integrable log-likelihood ratio,
`InformationTheory.klDiv P Q = ENNReal.ofReal (relEntropy P Q)`. -/
theorem klDiv_eq_ofReal_relEntropy {P Q : Measure (EuclideanSpace ℝ (Fin m))}
    (hPQ : P ≪ Q) (hi : Integrable (MeasureTheory.llr P Q) P) (h_eq : P Set.univ = Q Set.univ) :
    InformationTheory.klDiv P Q = ENNReal.ofReal (relEntropy P Q) := by
  rw [InformationTheory.klDiv_of_ac_of_integrable hPQ hi, relEntropy_def]
  have hreal : Q.real Set.univ = P.real Set.univ := by simp [measureReal_def, h_eq]
  rw [hreal, add_sub_cancel_right]

/-- Gibbs' inequality for `relEntropy`: $0 \le D(P \Vert Q)$ when $P \ll Q$,
$Q(\mathbb{R}^m) = P(\mathbb{R}^m)$, and the log-likelihood ratio is $P$-integrable. -/
theorem relEntropy_nonneg {P Q : Measure (EuclideanSpace ℝ (Fin m))}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (hi : Integrable (MeasureTheory.llr P Q) P)
    (h_eq : Q.real Set.univ = P.real Set.univ) :
    0 ≤ relEntropy P Q := by
  have h := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hPQ hi
  rwa [h_eq, add_sub_cancel_right] at h

/-- Positivity and uniqueness characterization: for finite measures of equal total mass with
$P \ll Q$ and integrable log-likelihood ratio, $D(P \Vert Q) = 0 \iff P = Q$. -/
theorem relEntropy_eq_zero_iff {P Q : Measure (EuclideanSpace ℝ (Fin m))}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (hi : Integrable (MeasureTheory.llr P Q) P) (h_eq : P Set.univ = Q Set.univ) :
    relEntropy P Q = 0 ↔ P = Q := by
  rw [← InformationTheory.klDiv_eq_zero_iff, klDiv_eq_ofReal_relEntropy hPQ hi h_eq,
    ENNReal.ofReal_eq_zero]
  have hreal : Q.real Set.univ = P.real Set.univ := by simp [measureReal_def, h_eq]
  exact le_antisymm_iff.trans (and_iff_left (relEntropy_nonneg hPQ hi hreal))

/-- Bridge between `relEntropy P Q` and `TauCeti.boltzmannEntropy Q P` for $\sigma$-finite
reference measures $Q$. -/
theorem relEntropy_eq_toReal_boltzmannEntropy {P Q : Measure (EuclideanSpace ℝ (Fin m))}
    [SigmaFinite Q] [SigmaFinite P] (hPQ : P ≪ Q)
    (hi : Integrable (fun y ↦ (P.rnDeriv Q y).toReal * Real.log (P.rnDeriv Q y).toReal) Q) :
    relEntropy P Q = (TauCeti.boltzmannEntropy Q P).toReal := by
  have hrel := InformationTheory.relDiffEntropy_eq_neg_integral_llr hPQ hi
  rw [InformationTheory.relDiffEntropy_def] at hrel
  have hboltz : TauCeti.boltzmannEntropy Q P = ((∫ y, MeasureTheory.llr P Q y ∂P : ℝ) : EReal) := by
    have hneg := congrArg Neg.neg hrel
    simpa [EReal.coe_neg] using hneg
  rw [hboltz, EReal.toReal_coe, relEntropy_def]

/-- Bridge between `relEntropy P Q` and `InformationTheory.relDiffEntropy Q P` for $\sigma$-finite
reference measures $Q$. -/
theorem relEntropy_eq_neg_toReal_relDiffEntropy {P Q : Measure (EuclideanSpace ℝ (Fin m))}
    [SigmaFinite Q] [SigmaFinite P] (hPQ : P ≪ Q)
    (hi : Integrable (fun y ↦ (P.rnDeriv Q y).toReal * Real.log (P.rnDeriv Q y).toReal) Q) :
    relEntropy P Q = -(InformationTheory.relDiffEntropy Q P).toReal := by
  rw [InformationTheory.relDiffEntropy_eq_neg_integral_llr hPQ hi, EReal.toReal_coe, neg_neg,
    relEntropy_def]

end RelativeEntropyBridges

end Papers.arxiv_2502_02887
