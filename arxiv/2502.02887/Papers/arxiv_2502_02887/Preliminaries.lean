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

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2502_02887.Defs

import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Kernel.WithDensity

/-!
# Gibbs Measures, Variational Optimality, and Pythagorean Geometry

This module formalizes Section 2 of Samir M. Perlaza and Gaetan Bisson,
*"Variations on the Expectation due to Changes in the Probability Measure"* (`arXiv:2502.02887v2`),
defining the cumulant generating function $\mathsf{K}_{h,Q,x}(t)$ via `ProbabilityTheory.cgf`,
$(h, Q, \lambda)$-Gibbs probability and conditional probability measures via
`MeasureTheory.gibbsMeasure` (exponential tilting `Measure.tilted`), and proving unweakened
variational free-energy optimality and uniqueness (Lemma 1), primal and dual log-partition
identities with the finite-measure mass repair (Lemma 2), the fundamental three-divergence Gibbs
variation identity (Lemma 3), and the right-triangle Euclidean construction (Figure 1).

## Main declarations

* `Papers.arxiv_2502_02887.K`, `Papers.arxiv_2502_02887.K_def`,
  `Papers.arxiv_2502_02887.K_neg_eq_logPartition`, `Papers.arxiv_2502_02887.exp_K`:
  cumulant generating function $\mathsf{K}_{h,Q,x}(t) = \log \int \exp(t h(x, y))\,\mathrm{d}Q(y)$
  bridged to `ProbabilityTheory.cgf` and `MeasureTheory.logPartition`.
* `Papers.arxiv_2502_02887.IsGibbsProbMeasure`,
  `Papers.arxiv_2502_02887.isGibbsProbMeasure_iff`,
  `Papers.arxiv_2502_02887.IsGibbsCondProbMeasure`,
  `Papers.arxiv_2502_02887.isGibbsCondProbMeasure_iff`,
  `Papers.arxiv_2502_02887.gibbsProbMeasure`, `Papers.arxiv_2502_02887.gibbsCondProbMeasure`,
  `Papers.arxiv_2502_02887.isGibbsProbMeasure_gibbsProbMeasure`,
  `Papers.arxiv_2502_02887.eq_gibbsProbMeasure_of_isGibbsProbMeasure`,
  `Papers.arxiv_2502_02887.isGibbsCondProbMeasure_gibbsCondProbMeasure`,
  `Papers.arxiv_2502_02887.sufficient_condition_eq8_nonneg_lambda`: $(h, Q, \lambda)$-Gibbs
  probability measures and conditional probability measures, canonical exponential tilting
  construction, mutual absolute continuity, uniqueness, and repaired exponential-integrability
  criterion for $h \ge 0$ and $\lambda \ge 0$.
* `Papers.arxiv_2502_02887.admissibleMeasures`, `Papers.arxiv_2502_02887.freeEnergyObj`,
  `Papers.arxiv_2502_02887.lemma1_isGibbs_of_isMinOn`,
  `Papers.arxiv_2502_02887.lemma1_isGibbs_of_isMaxOn`,
  `Papers.arxiv_2502_02887.lemma1_unique_minimizer`,
  `Papers.arxiv_2502_02887.lemma1_unique_maximizer`: unweakened variational characterization
  proving that any solution to Eq. (10) ($\lambda > 0$) or Eq. (11) ($\lambda < 0$) automatically
  forces exponential integrability and uniquely equals the $(h, Q, \lambda)$-Gibbs probability
  measure, together with the converse attainment theorems.
* `Papers.arxiv_2502_02887.lemma2_repaired_dual_identity`,
  `Papers.arxiv_2502_02887.lemma2_prob_dual_identity`,
  `Papers.arxiv_2502_02887.lemma2_primal_identity`,
  `Papers.arxiv_2502_02887.lemma2_min_val`, `Papers.arxiv_2502_02887.lemma2_max_val`:
  primal and dual log-partition identities (Eqs. (12)–(13)) and optimal values (Eqs. (14)–(15)).
* `Papers.arxiv_2502_02887.lemma3_variation_gibbs`,
  `Papers.arxiv_2502_02887.lemma3_variation_gibbs_klDiv`: fundamental Gibbs variation identity
  (Lemma 3, Eqs. (16)–(21)).
* `Papers.arxiv_2502_02887.fig1_pythagorean_identity`,
  `Papers.arxiv_2502_02887.fig1_converse_pythagorean`,
  `Papers.arxiv_2502_02887.fig1_triangle_realization`: Pythagorean divergence identity, converse
  of the Pythagorean theorem, and right-triangle realization in `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* `V2-PerlazaBisson-Arxiv.tex` (`arXiv:2502.02887v2`), Section 2:
  Eq. (7), Definition 2 with Eqs. (8)–(9),
  sufficient-condition remark (line 240), Eqs. (10)–(11), Lemma 1,
  Lemma 2 (Eqs. (12)–(15): `\label{EqDecember19at14h36in2024Nice}`), Lemma 3 (Eqs. (16)–(21)), and
  Figure 1.

## Formalization Notes

* In Lemma 2, Eq. (12) omits the factor $Q(\mathbb{R}^m)$ on the left-hand side when $Q$ is a
  finite measure with $Q(\mathbb{R}^m) \neq 1$; repaired in `lemma2_repaired_dual_identity` and
  refuted in `Papers.arxiv_2502_02887.erratum1_lemma2_eq12_counterexample`.
* In Section 2 (line 240), the sufficient condition for Eq. (8) when $h \ge 0$ and $Q$ is finite
  states $\lambda \in (-\infty, 0)$ instead of $\lambda \in [0, \infty)$; repaired in
  `sufficient_condition_eq8_nonneg_lambda` and refuted in
  `Papers.arxiv_2502_02887.erratum2_eq8_neg_lambda_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2502_02887

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

section GibbsDefinitions

variable {n m : ℕ}

/-- Cumulant generating function (log-partition function) of $y \mapsto h(x, y)$ with respect to a
$\sigma$-finite reference measure $Q$:
$\mathsf{K}_{h,Q,x}(t) = \log\left(\int \exp(t\,h(x, y))\,\mathrm{d}Q(y)\right)$,
defined directly on canonical `ProbabilityTheory.cgf`. -/
noncomputable def K (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin m))) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ProbabilityTheory.cgf (h x) Q t

/-- Definitional unfolding of `K`. -/
theorem K_def (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin m))) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    K h Q x t = Real.log (∫ y, Real.exp (t * h x y) ∂Q) :=
  rfl

/-- Bridge between `K h Q x (-lam)` and `MeasureTheory.logPartition Q lam (h x)`. -/
theorem K_neg_eq_logPartition (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin m))) (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    K h Q x (-lam) = MeasureTheory.logPartition Q lam (h x) := by
  simp only [K_def, MeasureTheory.logPartition_def, MeasureTheory.gibbsPartition_def, neg_mul]

/-- When $Q$ is nonzero and $y \mapsto \exp(t h(x, y))$ is $Q$-integrable,
$\exp(\mathsf{K}_{h,Q,x}(t)) = \int \exp(t h(x, y))\,\mathrm{d}Q(y)$. -/
theorem exp_K {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [NeZero Q] {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hint : Integrable (fun y ↦ Real.exp (t * h x y)) Q) :
    Real.exp (K h Q x t) = ∫ y, Real.exp (t * h x y) ∂Q :=
  Real.exp_log (integral_exp_pos hint)

/-- Predicate asserting that $P \in \triangle(\mathbb{R}^m)$ is an $(h, Q, \lambda)$-Gibbs
probability measure at $x \in \mathbb{R}^n$: $P$ is a probability measure with $P \ll Q$,
$y \mapsto \exp(-\lambda h(x, y))$ is $Q$-integrable ($\mathsf{K}_{h,Q,x}(-\lambda) < +\infty$),
and $\frac{\mathrm{d}P}{\mathrm{d}Q}(y) = \exp(-\lambda h(x, y) - \mathsf{K}_{h,Q,x}(-\lambda))$
$Q$-almost everywhere. -/
def IsGibbsProbMeasure (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin m))) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (P : Measure (EuclideanSpace ℝ (Fin m))) : Prop :=
  IsProbabilityMeasure P ∧
    Integrable (fun y ↦ Real.exp (-lam * h x y)) Q ∧
    P ≪ Q ∧
    ∀ᵐ y ∂Q, (P.rnDeriv Q y).toReal = Real.exp (-lam * h x y - K h Q x (-lam))

/-- Definitional unfolding of `IsGibbsProbMeasure`. -/
@[simp, grind =]
theorem isGibbsProbMeasure_iff (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin m))) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (P : Measure (EuclideanSpace ℝ (Fin m))) :
    IsGibbsProbMeasure h Q lam x P ↔
      IsProbabilityMeasure P ∧
      Integrable (fun y ↦ Real.exp (-lam * h x y)) Q ∧
      P ≪ Q ∧
      ∀ᵐ y ∂Q, (P.rnDeriv Q y).toReal = Real.exp (-lam * h x y - K h Q x (-lam)) :=
  Iff.rfl

/-- An $(h, Q, \lambda)$-Gibbs probability measure is a probability measure. -/
theorem IsGibbsProbMeasure.isProbabilityMeasure
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {P : Measure (EuclideanSpace ℝ (Fin m))} (hP : IsGibbsProbMeasure h Q lam x P) :
    IsProbabilityMeasure P :=
  hP.1

/-- An $(h, Q, \lambda)$-Gibbs probability measure witnesses $Q$-integrability of
$y \mapsto \exp(-\lambda h(x, y))$. -/
theorem IsGibbsProbMeasure.integrable_exp
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {P : Measure (EuclideanSpace ℝ (Fin m))} (hP : IsGibbsProbMeasure h Q lam x P) :
    Integrable (fun y ↦ Real.exp (-lam * h x y)) Q :=
  hP.2.1

/-- An $(h, Q, \lambda)$-Gibbs probability measure is absolutely continuous with respect to $Q$. -/
theorem IsGibbsProbMeasure.absolutelyContinuous
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {P : Measure (EuclideanSpace ℝ (Fin m))} (hP : IsGibbsProbMeasure h Q lam x P) :
    P ≪ Q :=
  hP.2.2.1

/-- An $(h, Q, \lambda)$-Gibbs probability measure has the exponential Radon–Nikodym density
$\exp(-\lambda h(x, y) - \mathsf{K}_{h,Q,x}(-\lambda))$ $Q$-almost everywhere. -/
theorem IsGibbsProbMeasure.ae_rnDeriv
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {P : Measure (EuclideanSpace ℝ (Fin m))} (hP : IsGibbsProbMeasure h Q lam x P) :
    ∀ᵐ y ∂Q, (P.rnDeriv Q y).toReal = Real.exp (-lam * h x y - K h Q x (-lam)) :=
  hP.2.2.2

/-- The reference measure of an $(h, Q, \lambda)$-Gibbs probability measure is nonzero. -/
theorem IsGibbsProbMeasure.neZero_ref
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {P : Measure (EuclideanSpace ℝ (Fin m))} (hP : IsGibbsProbMeasure h Q lam x P) :
    NeZero Q := by
  refine ⟨fun hQ ↦ ?_⟩
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have h0 : P = 0 := by
    ext s _
    exact hP.absolutelyContinuous (by simp [hQ])
  exact IsProbabilityMeasure.ne_zero P h0

/-- Any $(h, Q, \lambda)$-Gibbs probability measure is mutually absolutely continuous with its
$\sigma$-finite reference measure $Q$ because its density is strictly positive everywhere. -/
theorem IsGibbsProbMeasure.ref_absolutelyContinuous
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] {lam : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {P : Measure (EuclideanSpace ℝ (Fin m))}
    (hP : IsGibbsProbMeasure h Q lam x P) :
    Q ≪ P := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  refine Measure.AbsolutelyContinuous.mk fun s hs hsP ↦ ?_
  have hwd : (Q.withDensity (P.rnDeriv Q)) s = 0 := by
    rwa [Measure.withDensity_rnDeriv_eq P Q hP.absolutelyContinuous]
  rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff hs (Measure.measurable_rnDeriv P Q)] at hwd
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hwd, hP.ae_rnDeriv, Measure.rnDeriv_lt_top P Q] with y hy0 hyval hytop hys
  have h0 : P.rnDeriv Q y = 0 := hy0 hys
  rw [h0, ENNReal.toReal_zero] at hyval
  exact (Real.exp_pos _).ne' hyval.symm

/-- Canonical $(h, Q, \lambda)$-Gibbs probability measure at $x \in \mathbb{R}^n$, defined
directly via canonical `MeasureTheory.gibbsMeasure Q lam (h x)`. -/
noncomputable def gibbsProbMeasure (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin m))) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  MeasureTheory.gibbsMeasure Q lam (h x)

/-- Definitional unfolding of `gibbsProbMeasure` as `MeasureTheory.gibbsMeasure Q lam (h x)`. -/
theorem gibbsProbMeasure_def (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin m))) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gibbsProbMeasure h Q lam x = MeasureTheory.gibbsMeasure Q lam (h x) :=
  rfl

/-- Bridge expressing `gibbsProbMeasure h Q lam x` as `Q.tilted (fun y ↦ -lam * h x y)`. -/
theorem gibbsProbMeasure_eq_tilted (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin m))) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gibbsProbMeasure h Q lam x = Q.tilted (fun y ↦ -lam * h x y) := by
  rw [gibbsProbMeasure_def, MeasureTheory.gibbsMeasure_def]
  simp only [neg_mul]

/-- The canonical exponential tilting `gibbsProbMeasure` satisfies `IsGibbsProbMeasure`. -/
theorem isGibbsProbMeasure_gibbsProbMeasure
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [NeZero Q] {lam : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hint : Integrable (fun y ↦ Real.exp (-lam * h x y)) Q) :
    IsGibbsProbMeasure h Q lam x (gibbsProbMeasure h Q lam x) := by
  have hint' : Integrable (fun y ↦ Real.exp (-(lam * h x y))) Q := by
    simpa only [neg_mul] using hint
  refine ⟨MeasureTheory.isProbabilityMeasure_gibbsMeasure hint', hint,
    MeasureTheory.gibbsMeasure_absolutelyContinuous Q lam (h x), ?_⟩
  filter_upwards [MeasureTheory.rnDeriv_gibbsMeasure_eq_exp_sub_logPartition hint'] with y hy
  rw [gibbsProbMeasure_def, hy, ENNReal.toReal_ofReal (Real.exp_pos _).le, neg_mul,
    ← K_neg_eq_logPartition]

/-- Uniqueness of the $(h, Q, \lambda)$-Gibbs probability measure at $x \in \mathbb{R}^n$. -/
theorem eq_gibbsProbMeasure_of_isGibbsProbMeasure
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] {lam : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {P : Measure (EuclideanSpace ℝ (Fin m))}
    (hP : IsGibbsProbMeasure h Q lam x P) :
    P = gibbsProbMeasure h Q lam x := by
  have : NeZero Q := hP.neZero_ref
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  rw [gibbsProbMeasure_eq_tilted, Measure.tilted,
    ← Measure.withDensity_rnDeriv_eq P Q hP.absolutelyContinuous]
  refine withDensity_congr_ae ?_
  filter_upwards [hP.ae_rnDeriv, Measure.rnDeriv_lt_top P Q] with y hyval hytop
  rw [← ENNReal.ofReal_toReal hytop.ne, hyval, Real.exp_sub, exp_K hP.integrable_exp]

/-- Predicate asserting that $P_{Y|X} \in \triangle(\mathbb{R}^m \mid \mathbb{R}^n)$ is an
$(h, Q, \lambda)$-Gibbs conditional probability measure. -/
def IsGibbsCondProbMeasure (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin m))) (lam : ℝ) (PYX : CondProbMeasure n m) : Prop :=
  IsMarkovKernel PYX ∧ ∀ x, IsGibbsProbMeasure h Q lam x (PYX x)

/-- Definitional unfolding of `IsGibbsCondProbMeasure`. -/
@[simp, grind =]
theorem isGibbsCondProbMeasure_iff (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin m))) (lam : ℝ) (PYX : CondProbMeasure n m) :
    IsGibbsCondProbMeasure h Q lam PYX ↔
      IsMarkovKernel PYX ∧ ∀ x, IsGibbsProbMeasure h Q lam x (PYX x) :=
  Iff.rfl

/-- Canonical $(h, Q, \lambda)$-Gibbs conditional probability measure assigning
`gibbsProbMeasure h Q lam x` to each $x \in \mathbb{R}^n$. -/
noncomputable def gibbsCondProbMeasure
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin m))) (lam : ℝ) [SigmaFinite Q] :
    CondProbMeasure n m :=
  Kernel.withDensity (Kernel.const _ Q) fun x y ↦
    ENNReal.ofReal (Real.exp (-lam * h x y) / ∫ z, Real.exp (-lam * h x z) ∂Q)

/-- Evaluating `gibbsCondProbMeasure` at $x \in \mathbb{R}^n$ returns
`gibbsProbMeasure h Q lam x`. -/
@[simp, grind =]
theorem gibbsCondProbMeasure_apply
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin m))) (lam : ℝ) [SigmaFinite Q]
    (hm : Measurable (Function.uncurry h)) (x : EuclideanSpace ℝ (Fin n)) :
    gibbsCondProbMeasure h Q lam x = gibbsProbMeasure h Q lam x := by
  have hmeas_exp : Measurable (Function.uncurry fun a b ↦ Real.exp (-lam * h a b)) :=
    (measurable_const.mul hm).exp
  have hmeas_int : Measurable fun a ↦ ∫ z, Real.exp (-lam * h a z) ∂Q :=
    hmeas_exp.stronglyMeasurable.integral_prod_right.measurable
  have hmeas_dens : Measurable (Function.uncurry fun a b ↦
      ENNReal.ofReal (Real.exp (-lam * h a b) / ∫ z, Real.exp (-lam * h a z) ∂Q)) :=
    (hmeas_exp.div (hmeas_int.comp measurable_fst)).ennreal_ofReal
  rw [gibbsCondProbMeasure, Kernel.withDensity_apply _ hmeas_dens, Kernel.const_apply,
    gibbsProbMeasure_eq_tilted, Measure.tilted]

/-- The canonical Gibbs kernel `gibbsCondProbMeasure` satisfies `IsGibbsCondProbMeasure`. -/
theorem isGibbsCondProbMeasure_gibbsCondProbMeasure
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] [NeZero Q] {lam : ℝ}
    (hm : Measurable (Function.uncurry h))
    (hint : ∀ x, Integrable (fun y ↦ Real.exp (-lam * h x y)) Q) :
    IsGibbsCondProbMeasure h Q lam (gibbsCondProbMeasure h Q lam) := by
  refine ⟨⟨fun x ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [gibbsCondProbMeasure_apply h Q lam hm]
    exact (isGibbsProbMeasure_gibbsProbMeasure (hint x)).isProbabilityMeasure
  · rw [gibbsCondProbMeasure_apply h Q lam hm]
    exact isGibbsProbMeasure_gibbsProbMeasure (hint x)

/-- Exponential integrability criterion: if $h(x, \cdot) \ge 0$ is measurable and $Q$ is a finite
measure, then $y \mapsto \exp(-\lambda h(x, y))$ is $Q$-integrable for all
$\lambda \in [0, \infty)$. -/
theorem sufficient_condition_eq8_nonneg_lambda
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [IsFiniteMeasure Q] {lam : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hm : Measurable (fun y ↦ h x y))
    (h_nonneg : ∀ y, 0 ≤ h x y) (hlam : 0 ≤ lam) :
    Integrable (fun y ↦ Real.exp (-lam * h x y)) Q := by
  refine Integrable.of_bound ((measurable_const.mul hm).exp.aestronglyMeasurable) 1
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (h_nonneg y))

end GibbsDefinitions

section VariationalLemmas

variable {n m : ℕ}

/-- Admissible set $\triangle_Q(\mathbb{R}^m)$ of Borel probability measures $P \ll Q$ with
finite expectation of $h(x, \cdot)$ and finite relative entropy $D(P \Vert Q)$. -/
def admissibleMeasures (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin m))) (x : EuclideanSpace ℝ (Fin n)) :
    Set (Measure (EuclideanSpace ℝ (Fin m))) :=
  {P | IsProbabilityMeasure P ∧ P ≪ Q ∧ Integrable (fun y ↦ h x y) P ∧
    Integrable (MeasureTheory.llr P Q) P}

/-- Regularized variational free-energy objective
$J(P) = \int h(x, y)\,\mathrm{d}P(y) + \frac{1}{\lambda} D(P \Vert Q)$. -/
noncomputable def freeEnergyObj (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin m))) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (P : Measure (EuclideanSpace ℝ (Fin m))) : ℝ :=
  (∫ y, h x y ∂P) + (1 / lam) * relEntropy P Q

private lemma llr_gibbs_ae
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {P₀ : Measure (EuclideanSpace ℝ (Fin m))} (hP₀ : IsGibbsProbMeasure h Q lam x P₀) :
    MeasureTheory.llr P₀ Q =ᵐ[P₀] fun y ↦ -lam * h x y - K h Q x (-lam) := by
  filter_upwards [hP₀.absolutelyContinuous.ae_le hP₀.ae_rnDeriv] with y hy
  simp only [MeasureTheory.llr, hy, Real.log_exp]

private lemma gibbs_mem_admissibleMeasures
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {P₀ : Measure (EuclideanSpace ℝ (Fin m))} (hP₀ : IsGibbsProbMeasure h Q lam x P₀)
    (hi₀ : Integrable (fun y ↦ h x y) P₀) :
    P₀ ∈ admissibleMeasures h Q x := by
  have : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  exact ⟨this, hP₀.absolutelyContinuous, hi₀,
    ((hi₀.const_mul (-lam)).sub (integrable_const _)).congr (llr_gibbs_ae hP₀).symm⟩

private lemma llr_comp_gibbs_ae
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] {lam : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {P₀ P : Measure (EuclideanSpace ℝ (Fin m))}
    (hP₀ : IsGibbsProbMeasure h Q lam x P₀) [IsProbabilityMeasure P] (hPQ : P ≪ Q) :
    MeasureTheory.llr P P₀ =ᵐ[P]
      fun y ↦ lam * h x y + K h Q x (-lam) + MeasureTheory.llr P Q y := by
  have : NeZero Q := hP₀.neZero_ref
  rw [eq_gibbsProbMeasure_of_isGibbsProbMeasure hP₀, gibbsProbMeasure_eq_tilted]
  filter_upwards [llr_tilted_right hPQ hP₀.integrable_exp] with y hy
  rw [hy, K_def]
  ring

private lemma relEntropy_comp_gibbs_eq
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] {lam : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {P₀ P : Measure (EuclideanSpace ℝ (Fin m))}
    (hP₀ : IsGibbsProbMeasure h Q lam x P₀) [IsProbabilityMeasure P] (hPQ : P ≪ Q)
    (hiP : Integrable (fun y ↦ h x y) P) (hllrP : Integrable (MeasureTheory.llr P Q) P) :
    Integrable (MeasureTheory.llr P P₀) P ∧
      relEntropy P P₀ = lam * (∫ y, h x y ∂P) + K h Q x (-lam) + relEntropy P Q := by
  have hae := llr_comp_gibbs_ae hP₀ hPQ
  have hint : Integrable (MeasureTheory.llr P P₀) P :=
    ((hiP.const_mul lam).add (integrable_const _)).add hllrP |>.congr hae.symm
  refine ⟨hint, ?_⟩
  have hadd1 : ∫ y, (lam * h x y + K h Q x (-lam) + MeasureTheory.llr P Q y) ∂P =
      (∫ y, (lam * h x y + K h Q x (-lam)) ∂P) + ∫ y, MeasureTheory.llr P Q y ∂P :=
    integral_add ((hiP.const_mul lam).add (integrable_const _)) hllrP
  have hadd2 : ∫ y, (lam * h x y + K h Q x (-lam)) ∂P =
      (∫ y, lam * h x y ∂P) + ∫ _ : EuclideanSpace ℝ (Fin m), K h Q x (-lam) ∂P :=
    integral_add (hiP.const_mul lam) (integrable_const _)
  rw [relEntropy_def, integral_congr_ae hae, hadd1, hadd2, integral_const_mul]
  simp [relEntropy_def]

private lemma truncGibbs_admissible_and_freeEnergyObj
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] {lam : ℝ} (hlam : lam ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hm : Measurable (fun y ↦ h x y))
    {A : Set (EuclideanSpace ℝ (Fin m))} (hA : MeasurableSet A) (hQA : Q A < ⊤)
    (hQA_pos : Q A ≠ 0) {M : ℝ} (hbound : ∀ y ∈ A, |h x y| ≤ M) :
    let Z : ℝ := ∫ y in A, Real.exp (-lam * h x y) ∂Q
    0 < Z ∧
      ∃ Pk ∈ admissibleMeasures h Q x,
        freeEnergyObj h Q lam x Pk = -(1 / lam) * Real.log Z := by
  intro Z
  let QA : Measure (EuclideanSpace ℝ (Fin m)) := Q.restrict A
  have hQA_fin : IsFiniteMeasure QA := ⟨by rw [Measure.restrict_apply_univ]; exact hQA⟩
  have hQA_nz : NeZero QA := ⟨fun h0 ↦ hQA_pos (by
    have := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin m)) ↦ μ Set.univ) h0
    simpa [QA] using this)⟩
  have hA_ae : ∀ᵐ y ∂QA, y ∈ A := ae_restrict_mem hA
  have hint_exp : Integrable (fun y ↦ Real.exp (-lam * h x y)) QA := by
    refine Integrable.of_bound ((measurable_const.mul hm).exp.aestronglyMeasurable)
      (Real.exp (|lam| * M)) ?_
    filter_upwards [hA_ae] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    calc
      -lam * h x y ≤ |-lam * h x y| := le_abs_self _
      _ = |lam| * |h x y| := by rw [abs_mul, abs_neg]
      _ ≤ |lam| * M := mul_le_mul_of_nonneg_left (hbound y hy) (abs_nonneg _)
  have hZ_pos : 0 < Z := integral_exp_pos hint_exp
  let f : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ :=
    A.indicator fun y ↦ ENNReal.ofReal (Real.exp (-lam * h x y) / Z)
  have hf_meas : Measurable f :=
    (((measurable_const.mul hm).exp.div_const Z).ennreal_ofReal).indicator hA
  let Pk : Measure (EuclideanSpace ℝ (Fin m)) := Q.withDensity f
  have hPk_eq : Pk = QA.tilted (fun y ↦ -lam * h x y) := by
    ext s hs
    rw [Measure.tilted, withDensity_apply _ hs, withDensity_apply _ hs,
      Measure.restrict_restrict hs, setLIntegral_indicator hA, Set.inter_comm]
  have hPk_prob : IsProbabilityMeasure Pk := hPk_eq ▸ isProbabilityMeasure_tilted hint_exp
  have hPk_ac : Pk ≪ Q := withDensity_absolutelyContinuous Q f
  have hPk_ac_QA : Pk ≪ QA := hPk_eq ▸ withDensity_absolutelyContinuous QA _
  have hPk_A_ae : ∀ᵐ y ∂Pk, y ∈ A := hPk_ac_QA.ae_le hA_ae
  have hPk_int_h : Integrable (fun y ↦ h x y) Pk := by
    refine Integrable.of_bound hm.aestronglyMeasurable M ?_
    filter_upwards [hPk_A_ae] with y hy
    simpa [Real.norm_eq_abs] using hbound y hy
  have hrn_ae : Pk.rnDeriv Q =ᵐ[Q] f := Measure.rnDeriv_withDensity Q hf_meas
  have hllr_ae : MeasureTheory.llr Pk Q =ᵐ[Pk] fun y ↦ -lam * h x y - Real.log Z := by
    filter_upwards [hPk_ac.ae_le hrn_ae, hPk_A_ae] with y hy hyA
    simp only [MeasureTheory.llr, hy, f, Set.indicator_of_mem hyA,
      ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ_pos.le),
      Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
  have hPk_llr : Integrable (MeasureTheory.llr Pk Q) Pk :=
    ((hPk_int_h.const_mul (-lam)).sub (integrable_const _)).congr hllr_ae.symm
  refine ⟨hZ_pos, Pk, ⟨hPk_prob, hPk_ac, hPk_int_h, hPk_llr⟩, ?_⟩
  have hrel : relEntropy Pk Q = -lam * (∫ y, h x y ∂Pk) - Real.log Z := by
    rw [relEntropy_def, integral_congr_ae hllr_ae,
      integral_sub (hPk_int_h.const_mul (-lam)) (integrable_const _), integral_const_mul]
    simp
  rw [freeEnergyObj, hrel]
  field_simp
  ring

private lemma exists_exp_integrable_and_bound_of_opt
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] {lam : ℝ} (hlam : lam ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hm : Measurable (fun y ↦ h x y))
    {P : Measure (EuclideanSpace ℝ (Fin m))} (hP_adm : P ∈ admissibleMeasures h Q x)
    (hopt : ∀ Pk ∈ admissibleMeasures h Q x,
      lam * freeEnergyObj h Q lam x P ≤ lam * freeEnergyObj h Q lam x Pk) :
    Integrable (fun y ↦ Real.exp (-lam * h x y)) Q ∧
      lam * freeEnergyObj h Q lam x P ≤ -K h Q x (-lam) := by
  rcases hP_adm with ⟨hprob, hPQ, _, _⟩
  have hQ_nz : NeZero Q := ⟨fun hQ ↦ by
    have h0 : P = 0 := by ext s _; exact hPQ (by simp [hQ])
    exact IsProbabilityMeasure.ne_zero P h0⟩
  let S : ℕ → Set (EuclideanSpace ℝ (Fin m)) :=
    fun k ↦ spanningSets Q k ∩ {y | |h x y| ≤ (k : ℝ)}
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    (measurableSet_spanningSets Q k).inter
      (measurableSet_le (continuous_abs.measurable.comp hm) measurable_const)
  have hS_mono : Monotone S := fun a b hab y hy ↦ by
    refine ⟨monotone_spanningSets Q hab hy.1, ?_⟩
    exact Set.mem_ofPred.mpr (le_trans (Set.mem_ofPred.mp hy.2) (Nat.cast_le.mpr hab))
  have hS_lt_top : ∀ k, Q (S k) < ⊤ := fun k ↦
    (measure_mono Set.inter_subset_left).trans_lt (measure_spanningSets_lt_top Q k)
  have hS_union : ⋃ k, S k = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hy1 : y ∈ ⋃ k, spanningSets Q k := by rw [iUnion_spanningSets]; trivial
    obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp hy1
    obtain ⟨k₂, hk₂⟩ := exists_nat_ge |h x y|
    refine ⟨max k₁ k₂, monotone_spanningSets Q (le_max_left _ _) hk₁,
      hk₂.trans (Nat.cast_le.mpr (le_max_right _ _))⟩
  let g : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (-lam * h x y))
  have hg_meas : Measurable g := (measurable_const.mul hm).exp.ennreal_ofReal
  let I : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ y in S k, g y ∂Q
  have hI_iSup : ⨆ k, I k = ∫⁻ y, g y ∂Q := by
    have h1 : ∀ k, I k = ∫⁻ y, (S k).indicator g y ∂Q :=
      fun k ↦ (lintegral_indicator (hS_meas k) g).symm
    simp_rw [h1]
    rw [← lintegral_iSup (fun k ↦ hg_meas.indicator (hS_meas k))
      (fun a b hab y ↦ Set.indicator_le_indicator_of_subset (hS_mono hab) (fun _ ↦ zero_le) y)]
    refine lintegral_congr fun y ↦ ?_
    have hy : y ∈ ⋃ k, S k := by rw [hS_union]; trivial
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy
    refine le_antisymm (iSup_le fun j ↦ Set.indicator_le_self _ _ _) ?_
    exact le_iSup_of_le k (by simp [Set.indicator_of_mem hk])
  have hC_bound : ∀ k, I k ≤ ENNReal.ofReal (Real.exp (-lam * freeEnergyObj h Q lam x P)) := by
    intro k
    by_cases hQk : Q (S k) = 0
    · have h0 : I k = 0 := by
        dsimp only [I]
        rw [Measure.restrict_eq_zero.mpr hQk, lintegral_zero_measure]
      rw [h0]
      exact zero_le
    · obtain ⟨hZ_pos, Pk, hPk_adm, hPk_obj⟩ :=
        truncGibbs_admissible_and_freeEnergyObj hlam hm (hS_meas k) (hS_lt_top k) hQk
          (fun _ hy ↦ hy.2)
      have hle_opt := hopt Pk hPk_adm
      rw [hPk_obj] at hle_opt
      have hlog_le : Real.log (∫ y in S k, Real.exp (-lam * h x y) ∂Q) ≤
          -lam * freeEnergyObj h Q lam x P := by
        have hmul : lam * (-(1 / lam) * Real.log (∫ y in S k, Real.exp (-lam * h x y) ∂Q)) =
            -Real.log (∫ y in S k, Real.exp (-lam * h x y) ∂Q) := by
          field_simp
        linarith
      have hZ_le : (∫ y in S k, Real.exp (-lam * h x y) ∂Q) ≤
          Real.exp (-lam * freeEnergyObj h Q lam x P) := by
        rw [← Real.exp_log hZ_pos]
        exact Real.exp_le_exp.mpr hlog_le
      have hI_eq : I k = ENNReal.ofReal (∫ y in S k, Real.exp (-lam * h x y) ∂Q) := by
        have hint_k : Integrable (fun y ↦ Real.exp (-lam * h x y)) (Q.restrict (S k)) := by
          have : IsFiniteMeasure (Q.restrict (S k)) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact hS_lt_top k⟩
          refine Integrable.of_bound ((measurable_const.mul hm).exp.aestronglyMeasurable)
            (Real.exp (|lam| * (k : ℝ))) ?_
          filter_upwards [ae_restrict_mem (hS_meas k)] with y hy
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr ?_
          calc
            -lam * h x y ≤ |-lam * h x y| := le_abs_self _
            _ = |lam| * |h x y| := by rw [abs_mul, abs_neg]
            _ ≤ |lam| * (k : ℝ) := mul_le_mul_of_nonneg_left hy.2 (abs_nonneg _)
        rw [ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      rw [hI_eq]
      exact ENNReal.ofReal_le_ofReal hZ_le
  have hlint_le : ∫⁻ y, g y ∂Q ≤ ENNReal.ofReal (Real.exp (-lam * freeEnergyObj h Q lam x P)) :=
    hI_iSup ▸ iSup_le hC_bound
  have hint_exp : Integrable (fun y ↦ Real.exp (-lam * h x y)) Q := by
    refine ⟨(measurable_const.mul hm).exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_exp, ?_⟩
  have hofReal : ENNReal.ofReal (∫ y, Real.exp (-lam * h x y) ∂Q) ≤
      ENNReal.ofReal (Real.exp (-lam * freeEnergyObj h Q lam x P)) := by
    rwa [ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  have hint_le : (∫ y, Real.exp (-lam * h x y) ∂Q) ≤
      Real.exp (-lam * freeEnergyObj h Q lam x P) :=
    (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hofReal
  have hlog := Real.log_le_log (integral_exp_pos hint_exp) hint_le
  rw [Real.log_exp, ← K_def] at hlog
  linarith

/-- Variational characterization of Gibbs minimizers ($\lambda > 0$): if the regularized
free-energy functional $\int h(x, y)\,\mathrm{d}P(y) + \frac{1}{\lambda} D(P \Vert Q)$ admits a
minimizer $P$ over $\triangle_Q(\mathbb{R}^m)$, then $\mathsf{K}_{h,Q,x}(-\lambda) < +\infty$
holds automatically, $P$ is an $(h, Q, \lambda)$-Gibbs probability measure, and $P$ is uniquely
given by `gibbsProbMeasure h Q lam x`. -/
theorem lemma1_isGibbs_of_isMinOn
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin n)} (hm : Measurable (fun y ↦ h x y))
    {P : Measure (EuclideanSpace ℝ (Fin m))}
    (hP_adm : P ∈ admissibleMeasures h Q x)
    (hmin : IsMinOn (freeEnergyObj h Q lam x) (admissibleMeasures h Q x) P) :
    IsGibbsProbMeasure h Q lam x P ∧ P = gibbsProbMeasure h Q lam x := by
  have hopt : ∀ Pk ∈ admissibleMeasures h Q x,
      lam * freeEnergyObj h Q lam x P ≤ lam * freeEnergyObj h Q lam x Pk :=
    fun Pk hPk ↦ mul_le_mul_of_nonneg_left (hmin hPk) hlam.le
  obtain ⟨hint_exp, hbound⟩ := exists_exp_integrable_and_bound_of_opt hlam.ne' hm hP_adm hopt
  rcases hP_adm with ⟨hprob, hPQ, hiP, hllrP⟩
  have hQ_nz : NeZero Q := ⟨fun hQ ↦ by
    have h0 : P = 0 := by ext s _; exact hPQ (by simp [hQ])
    exact IsProbabilityMeasure.ne_zero P h0⟩
  let P₀ := gibbsProbMeasure h Q lam x
  have hP₀ : IsGibbsProbMeasure h Q lam x P₀ := isGibbsProbMeasure_gibbsProbMeasure hint_exp
  have : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  obtain ⟨hint_llr, hrel⟩ := relEntropy_comp_gibbs_eq hP₀ hPQ hiP hllrP
  have hlam_obj : lam * freeEnergyObj h Q lam x P = relEntropy P P₀ - K h Q x (-lam) := by
    have hne : lam ≠ 0 := hlam.ne'
    rw [freeEnergyObj, hrel]
    field_simp
    ring
  have hnonneg : 0 ≤ relEntropy P P₀ :=
    relEntropy_nonneg (hPQ.trans hP₀.ref_absolutelyContinuous) hint_llr (by simp)
  have hzero : relEntropy P P₀ = 0 := by linarith
  have hEq : P = P₀ :=
    (relEntropy_eq_zero_iff (hPQ.trans hP₀.ref_absolutelyContinuous) hint_llr (by simp)).mp hzero
  exact ⟨hEq ▸ hP₀, hEq⟩

/-- Variational characterization of Gibbs maximizers ($\lambda < 0$): if the regularized
free-energy functional $\int h(x, y)\,\mathrm{d}P(y) + \frac{1}{\lambda} D(P \Vert Q)$ admits a
maximizer $P$ over $\triangle_Q(\mathbb{R}^m)$, then $\mathsf{K}_{h,Q,x}(-\lambda) < +\infty$
holds automatically, $P$ is an $(h, Q, \lambda)$-Gibbs probability measure, and $P$ is uniquely
given by `gibbsProbMeasure h Q lam x`. -/
theorem lemma1_isGibbs_of_isMaxOn
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] {lam : ℝ} (hlam : lam < 0)
    {x : EuclideanSpace ℝ (Fin n)} (hm : Measurable (fun y ↦ h x y))
    {P : Measure (EuclideanSpace ℝ (Fin m))}
    (hP_adm : P ∈ admissibleMeasures h Q x)
    (hmax : IsMaxOn (freeEnergyObj h Q lam x) (admissibleMeasures h Q x) P) :
    IsGibbsProbMeasure h Q lam x P ∧ P = gibbsProbMeasure h Q lam x := by
  have hopt : ∀ Pk ∈ admissibleMeasures h Q x,
      lam * freeEnergyObj h Q lam x P ≤ lam * freeEnergyObj h Q lam x Pk :=
    fun Pk hPk ↦ mul_le_mul_of_nonpos_left (hmax hPk) hlam.le
  obtain ⟨hint_exp, hbound⟩ := exists_exp_integrable_and_bound_of_opt hlam.ne hm hP_adm hopt
  rcases hP_adm with ⟨hprob, hPQ, hiP, hllrP⟩
  have hQ_nz : NeZero Q := ⟨fun hQ ↦ by
    have h0 : P = 0 := by ext s _; exact hPQ (by simp [hQ])
    exact IsProbabilityMeasure.ne_zero P h0⟩
  let P₀ := gibbsProbMeasure h Q lam x
  have hP₀ : IsGibbsProbMeasure h Q lam x P₀ := isGibbsProbMeasure_gibbsProbMeasure hint_exp
  have : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  obtain ⟨hint_llr, hrel⟩ := relEntropy_comp_gibbs_eq hP₀ hPQ hiP hllrP
  have hlam_obj : lam * freeEnergyObj h Q lam x P = relEntropy P P₀ - K h Q x (-lam) := by
    have hne : lam ≠ 0 := hlam.ne
    rw [freeEnergyObj, hrel]
    field_simp
    ring
  have hnonneg : 0 ≤ relEntropy P P₀ :=
    relEntropy_nonneg (hPQ.trans hP₀.ref_absolutelyContinuous) hint_llr (by simp)
  have hzero : relEntropy P P₀ = 0 := by linarith
  have hEq : P = P₀ :=
    (relEntropy_eq_zero_iff (hPQ.trans hP₀.ref_absolutelyContinuous) hint_llr (by simp)).mp hzero
  exact ⟨hEq ▸ hP₀, hEq⟩

/-- Primal log-partition identity for an $(h, Q, \lambda)$-Gibbs probability measure $P_0$:
$-\frac{1}{\lambda} \mathsf{K}_{h,Q,x}(-\lambda) =
\int h(x, y)\,\mathrm{d}P_0(y) + \frac{1}{\lambda} D(P_0 \Vert Q)$. -/
theorem lemma2_primal_identity
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} {lam : ℝ} (hlam : lam ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} {P₀ : Measure (EuclideanSpace ℝ (Fin m))}
    (hP₀ : IsGibbsProbMeasure h Q lam x P₀) (hi₀ : Integrable (fun y ↦ h x y) P₀) :
    -(1 / lam) * K h Q x (-lam) = (∫ y, h x y ∂P₀) + (1 / lam) * relEntropy P₀ Q := by
  have : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  have hrel : relEntropy P₀ Q = -lam * (∫ y, h x y ∂P₀) - K h Q x (-lam) := by
    rw [relEntropy_def, integral_congr_ae (llr_gibbs_ae hP₀),
      integral_sub (hi₀.const_mul (-lam)) (integrable_const _), integral_const_mul]
    simp
  rw [hrel]
  field_simp
  ring

/-- Repaired dual log-partition identity for a general finite reference measure $Q$:
$-\frac{Q(\mathbb{R}^m)}{\lambda} \mathsf{K}_{h,Q,x}(-\lambda) =
\int h(x, y)\,\mathrm{d}Q(y) - \frac{1}{\lambda} D(Q \Vert P_0)$. -/
theorem lemma2_repaired_dual_identity
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [IsFiniteMeasure Q] {lam : ℝ} (hlam : lam ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} {P₀ : Measure (EuclideanSpace ℝ (Fin m))}
    (hP₀ : IsGibbsProbMeasure h Q lam x P₀) (hiQ : Integrable (fun y ↦ h x y) Q) :
    -(Q.real Set.univ / lam) * K h Q x (-lam) =
      (∫ y, h x y ∂Q) - (1 / lam) * relEntropy Q P₀ := by
  have : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  have hllr : MeasureTheory.llr Q P₀ =ᵐ[Q] fun y ↦ lam * h x y + K h Q x (-lam) := by
    have hneg := neg_llr hP₀.ref_absolutelyContinuous
    have hgibbs : MeasureTheory.llr P₀ Q =ᵐ[Q] fun y ↦ -lam * h x y - K h Q x (-lam) := by
      filter_upwards [hP₀.ae_rnDeriv] with y hy
      simp only [MeasureTheory.llr, hy, Real.log_exp]
    filter_upwards [hneg, hgibbs] with y hy1 hy2
    have hy1' : -MeasureTheory.llr Q P₀ y = MeasureTheory.llr P₀ Q y := hy1
    linarith
  have hrel : relEntropy Q P₀ = lam * (∫ y, h x y ∂Q) + Q.real Set.univ * K h Q x (-lam) := by
    rw [relEntropy_def, integral_congr_ae hllr,
      integral_add (hiQ.const_mul lam) (integrable_const _), integral_const_mul,
      integral_const, smul_eq_mul, mul_comm (Q.real Set.univ)]
  rw [hrel]
  field_simp
  ring

/-- Dual log-partition identity when the reference measure $Q$ is a probability measure
($Q(\mathbb{R}^m) = 1$):
$-\frac{1}{\lambda} \mathsf{K}_{h,Q,x}(-\lambda) =
\int h(x, y)\,\mathrm{d}Q(y) - \frac{1}{\lambda} D(Q \Vert P_0)$. -/
theorem lemma2_prob_dual_identity
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure Q] {lam : ℝ} (hlam : lam ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} {P₀ : Measure (EuclideanSpace ℝ (Fin m))}
    (hP₀ : IsGibbsProbMeasure h Q lam x P₀) (hiQ : Integrable (fun y ↦ h x y) Q) :
    -(1 / lam) * K h Q x (-lam) = (∫ y, h x y ∂Q) - (1 / lam) * relEntropy Q P₀ := by
  simpa using lemma2_repaired_dual_identity hlam hP₀ hiQ

private lemma freeEnergyObj_ge_of_pos
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin n)} {P₀ P : Measure (EuclideanSpace ℝ (Fin m))}
    (hP₀ : IsGibbsProbMeasure h Q lam x P₀) [IsProbabilityMeasure P] (hPQ : P ≪ Q)
    (hiP : Integrable (fun y ↦ h x y) P) (hllrP : Integrable (MeasureTheory.llr P Q) P) :
    -(1 / lam) * K h Q x (-lam) ≤ freeEnergyObj h Q lam x P := by
  have : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  obtain ⟨hint, hrel⟩ := relEntropy_comp_gibbs_eq hP₀ hPQ hiP hllrP
  have hnonneg : 0 ≤ relEntropy P P₀ :=
    relEntropy_nonneg (hPQ.trans hP₀.ref_absolutelyContinuous) hint (by simp)
  have hne : lam ≠ 0 := hlam.ne'
  have hid : freeEnergyObj h Q lam x P - (-(1 / lam) * K h Q x (-lam)) =
      relEntropy P P₀ / lam := by
    rw [freeEnergyObj, hrel]
    field_simp
    ring
  have hdiv : 0 ≤ relEntropy P P₀ / lam := div_nonneg hnonneg hlam.le
  linarith

private lemma freeEnergyObj_le_of_neg
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] {lam : ℝ} (hlam : lam < 0)
    {x : EuclideanSpace ℝ (Fin n)} {P₀ P : Measure (EuclideanSpace ℝ (Fin m))}
    (hP₀ : IsGibbsProbMeasure h Q lam x P₀) [IsProbabilityMeasure P] (hPQ : P ≪ Q)
    (hiP : Integrable (fun y ↦ h x y) P) (hllrP : Integrable (MeasureTheory.llr P Q) P) :
    freeEnergyObj h Q lam x P ≤ -(1 / lam) * K h Q x (-lam) := by
  have : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  obtain ⟨hint, hrel⟩ := relEntropy_comp_gibbs_eq hP₀ hPQ hiP hllrP
  have hnonneg : 0 ≤ relEntropy P P₀ :=
    relEntropy_nonneg (hPQ.trans hP₀.ref_absolutelyContinuous) hint (by simp)
  have hne : lam ≠ 0 := hlam.ne
  have hid : freeEnergyObj h Q lam x P - (-(1 / lam) * K h Q x (-lam)) =
      relEntropy P P₀ / lam := by
    rw [freeEnergyObj, hrel]
    field_simp
    ring
  have hdiv : relEntropy P P₀ / lam ≤ 0 := div_nonpos_of_nonneg_of_nonpos hnonneg hlam.le
  linarith

/-- For $\lambda > 0$, any $(h, Q, \lambda)$-Gibbs probability measure $P_0$ with
$h(x, \cdot) \in L^1(P_0)$ is the unique minimizer of `freeEnergyObj h Q lam x` over
$\triangle_Q(\mathbb{R}^m)$. -/
theorem lemma1_unique_minimizer
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin n)} {P₀ : Measure (EuclideanSpace ℝ (Fin m))}
    (hP₀ : IsGibbsProbMeasure h Q lam x P₀) (hi₀ : Integrable (fun y ↦ h x y) P₀) :
    ∃! P, P ∈ admissibleMeasures h Q x ∧
      IsMinOn (freeEnergyObj h Q lam x) (admissibleMeasures h Q x) P := by
  have : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  refine ⟨P₀, ⟨gibbs_mem_admissibleMeasures hP₀ hi₀, fun P hP ↦ ?_⟩, fun P hP ↦ ?_⟩
  · rcases hP with ⟨_, hPQ, hiP, hllrP⟩
    change freeEnergyObj h Q lam x P₀ ≤ freeEnergyObj h Q lam x P
    rw [freeEnergyObj, ← lemma2_primal_identity hlam.ne' hP₀ hi₀]
    exact freeEnergyObj_ge_of_pos hlam hP₀ hPQ hiP hllrP
  · rcases hP.1 with ⟨_, hPQ, hiP, hllrP⟩
    have hle : freeEnergyObj h Q lam x P ≤ freeEnergyObj h Q lam x P₀ :=
      hP.2 (gibbs_mem_admissibleMeasures hP₀ hi₀)
    obtain ⟨hint, hrel⟩ := relEntropy_comp_gibbs_eq hP₀ hPQ hiP hllrP
    have hprimal := lemma2_primal_identity hlam.ne' hP₀ hi₀
    have hne : lam ≠ 0 := hlam.ne'
    have hid : freeEnergyObj h Q lam x P - freeEnergyObj h Q lam x P₀ =
        relEntropy P P₀ / lam := by
      rw [freeEnergyObj, freeEnergyObj, ← hprimal, hrel]
      field_simp
      ring
    have hnonneg : 0 ≤ relEntropy P P₀ :=
      relEntropy_nonneg (hPQ.trans hP₀.ref_absolutelyContinuous) hint (by simp)
    have hdiv_le : relEntropy P P₀ / lam ≤ 0 := by linarith
    have hzero : relEntropy P P₀ = 0 :=
      le_antisymm (by nlinarith [div_mul_cancel₀ (relEntropy P P₀) hne]) hnonneg
    exact (relEntropy_eq_zero_iff (hPQ.trans hP₀.ref_absolutelyContinuous) hint (by simp)).mp hzero

/-- For $\lambda < 0$, any $(h, Q, \lambda)$-Gibbs probability measure $P_0$ with
$h(x, \cdot) \in L^1(P_0)$ is the unique maximizer of `freeEnergyObj h Q lam x` over
$\triangle_Q(\mathbb{R}^m)$. -/
theorem lemma1_unique_maximizer
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] {lam : ℝ} (hlam : lam < 0)
    {x : EuclideanSpace ℝ (Fin n)} {P₀ : Measure (EuclideanSpace ℝ (Fin m))}
    (hP₀ : IsGibbsProbMeasure h Q lam x P₀) (hi₀ : Integrable (fun y ↦ h x y) P₀) :
    ∃! P, P ∈ admissibleMeasures h Q x ∧
      IsMaxOn (freeEnergyObj h Q lam x) (admissibleMeasures h Q x) P := by
  have : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  refine ⟨P₀, ⟨gibbs_mem_admissibleMeasures hP₀ hi₀, fun P hP ↦ ?_⟩, fun P hP ↦ ?_⟩
  · rcases hP with ⟨_, hPQ, hiP, hllrP⟩
    change freeEnergyObj h Q lam x P ≤ freeEnergyObj h Q lam x P₀
    nth_rw 2 [freeEnergyObj]
    rw [← lemma2_primal_identity hlam.ne hP₀ hi₀]
    exact freeEnergyObj_le_of_neg hlam hP₀ hPQ hiP hllrP
  · rcases hP.1 with ⟨_, hPQ, hiP, hllrP⟩
    have hge : freeEnergyObj h Q lam x P₀ ≤ freeEnergyObj h Q lam x P :=
      hP.2 (gibbs_mem_admissibleMeasures hP₀ hi₀)
    obtain ⟨hint, hrel⟩ := relEntropy_comp_gibbs_eq hP₀ hPQ hiP hllrP
    have hprimal := lemma2_primal_identity hlam.ne hP₀ hi₀
    have hne : lam ≠ 0 := hlam.ne
    have hid : freeEnergyObj h Q lam x P - freeEnergyObj h Q lam x P₀ =
        relEntropy P P₀ / lam := by
      rw [freeEnergyObj, freeEnergyObj, ← hprimal, hrel]
      field_simp
      ring
    have hnonneg : 0 ≤ relEntropy P P₀ :=
      relEntropy_nonneg (hPQ.trans hP₀.ref_absolutelyContinuous) hint (by simp)
    have hdiv_ge : 0 ≤ relEntropy P P₀ / lam := by linarith
    have hzero : relEntropy P P₀ = 0 :=
      le_antisymm (by nlinarith [div_mul_cancel₀ (relEntropy P P₀) hne]) hnonneg
    exact (relEntropy_eq_zero_iff (hPQ.trans hP₀.ref_absolutelyContinuous) hint (by simp)).mp hzero

/-- Optimal free-energy value for $\lambda > 0$:
$-\frac{1}{\lambda} \mathsf{K}_{h,Q,x}(-\lambda)$ is the minimum and infimum of
$\int h(x, y)\,\mathrm{d}P(y) + \frac{1}{\lambda} D(P \Vert Q)$ over
$P \in \triangle_Q(\mathbb{R}^m)$. -/
theorem lemma2_min_val
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin n)} {P₀ : Measure (EuclideanSpace ℝ (Fin m))}
    (hP₀ : IsGibbsProbMeasure h Q lam x P₀) (hi₀ : Integrable (fun y ↦ h x y) P₀) :
    IsLeast (freeEnergyObj h Q lam x '' admissibleMeasures h Q x)
        (-(1 / lam) * K h Q x (-lam)) ∧
      sInf (freeEnergyObj h Q lam x '' admissibleMeasures h Q x) =
        -(1 / lam) * K h Q x (-lam) := by
  have hleast : IsLeast (freeEnergyObj h Q lam x '' admissibleMeasures h Q x)
      (-(1 / lam) * K h Q x (-lam)) := by
    refine ⟨⟨P₀, gibbs_mem_admissibleMeasures hP₀ hi₀,
      (lemma2_primal_identity hlam.ne' hP₀ hi₀).symm⟩, ?_⟩
    rintro _ ⟨P, ⟨_, hPQ, hiP, hllrP⟩, rfl⟩
    exact freeEnergyObj_ge_of_pos hlam hP₀ hPQ hiP hllrP
  exact ⟨hleast, hleast.csInf_eq⟩

/-- Optimal free-energy value for $\lambda < 0$:
$-\frac{1}{\lambda} \mathsf{K}_{h,Q,x}(-\lambda)$ is the maximum and supremum of
$\int h(x, y)\,\mathrm{d}P(y) + \frac{1}{\lambda} D(P \Vert Q)$ over
$P \in \triangle_Q(\mathbb{R}^m)$. -/
theorem lemma2_max_val
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] {lam : ℝ} (hlam : lam < 0)
    {x : EuclideanSpace ℝ (Fin n)} {P₀ : Measure (EuclideanSpace ℝ (Fin m))}
    (hP₀ : IsGibbsProbMeasure h Q lam x P₀) (hi₀ : Integrable (fun y ↦ h x y) P₀) :
    IsGreatest (freeEnergyObj h Q lam x '' admissibleMeasures h Q x)
        (-(1 / lam) * K h Q x (-lam)) ∧
      sSup (freeEnergyObj h Q lam x '' admissibleMeasures h Q x) =
        -(1 / lam) * K h Q x (-lam) := by
  have hgreat : IsGreatest (freeEnergyObj h Q lam x '' admissibleMeasures h Q x)
      (-(1 / lam) * K h Q x (-lam)) := by
    refine ⟨⟨P₀, gibbs_mem_admissibleMeasures hP₀ hi₀,
      (lemma2_primal_identity hlam.ne hP₀ hi₀).symm⟩, ?_⟩
    rintro _ ⟨P, ⟨_, hPQ, hiP, hllrP⟩, rfl⟩
    exact freeEnergyObj_le_of_neg hlam hP₀ hPQ hiP hllrP
  exact ⟨hgreat, hgreat.csSup_eq⟩

/-- Fundamental Gibbs variation identity: when $P_0$ is an $(h, Q, \lambda)$-Gibbs probability
measure ($\lambda \neq 0$) and $P \in \triangle_Q(\mathbb{R}^m)$,
$\mathsf{G}_h(x, P, P_0) = \frac{1}{\lambda}\bigl(D(P \Vert P_0) + D(P_0 \Vert Q) -
D(P \Vert Q)\bigr)$. -/
theorem lemma3_variation_gibbs
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] {lam : ℝ} (hlam : lam ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} {P₀ P : Measure (EuclideanSpace ℝ (Fin m))}
    (hP₀ : IsGibbsProbMeasure h Q lam x P₀) (hi₀ : Integrable (fun y ↦ h x y) P₀)
    [IsProbabilityMeasure P] (hPQ : P ≪ Q) (hiP : Integrable (fun y ↦ h x y) P)
    (hllrP : Integrable (MeasureTheory.llr P Q) P) :
    G h x P P₀ =
      (1 / lam) * (relEntropy P P₀ + relEntropy P₀ Q - relEntropy P Q) := by
  obtain ⟨_, hrel⟩ := relEntropy_comp_gibbs_eq hP₀ hPQ hiP hllrP
  have hprimal := lemma2_primal_identity hlam hP₀ hi₀
  have hK : K h Q x (-lam) = -lam * (∫ y, h x y ∂P₀) - relEntropy P₀ Q := by
    have hmul := congrArg (lam * ·) hprimal
    have h1 : lam * (-(1 / lam) * K h Q x (-lam)) = -K h Q x (-lam) := by field_simp
    have h2 : lam * ((∫ y, h x y ∂P₀) + (1 / lam) * relEntropy P₀ Q) =
        lam * (∫ y, h x y ∂P₀) + relEntropy P₀ Q := by field_simp
    linarith
  rw [G_def, hrel, hK]
  field_simp
  ring

/-- Version of `lemma3_variation_gibbs` using `(InformationTheory.klDiv ...).toReal` when $Q$ is
a probability measure. -/
theorem lemma3_variation_gibbs_klDiv
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure Q] {lam : ℝ} (hlam : lam ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} {P₀ P : Measure (EuclideanSpace ℝ (Fin m))}
    (hP₀ : IsGibbsProbMeasure h Q lam x P₀) (hi₀ : Integrable (fun y ↦ h x y) P₀)
    [IsProbabilityMeasure P] (hPQ : P ≪ Q) (hiP : Integrable (fun y ↦ h x y) P)
    (hllrP : Integrable (MeasureTheory.llr P Q) P) :
    G h x P P₀ =
      (1 / lam) * ((InformationTheory.klDiv P P₀).toReal +
        (InformationTheory.klDiv P₀ Q).toReal - (InformationTheory.klDiv P Q).toReal) := by
  have : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  rw [lemma3_variation_gibbs hlam hP₀ hi₀ hPQ hiP hllrP,
    relEntropy_eq_toReal_klDiv (hPQ.trans hP₀.ref_absolutelyContinuous) (by simp),
    relEntropy_eq_toReal_klDiv hP₀.absolutelyContinuous (by simp),
    relEntropy_eq_toReal_klDiv hPQ (by simp)]

end VariationalLemmas

section GeometricConstruction

variable {n m : ℕ}

/-- Pythagorean divergence identity when $Q$ is a probability measure:
$\bigl(\sqrt{\lambda \mathsf{G}_h(x, P, P_0) + D(P \Vert Q)}\bigr)^2 =
\bigl(\sqrt{D(P_0 \Vert Q)}\bigr)^2 + \bigl(\sqrt{D(P \Vert P_0)}\bigr)^2$. -/
theorem fig1_pythagorean_identity
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure Q] {lam : ℝ} (hlam : lam ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} {P₀ P : Measure (EuclideanSpace ℝ (Fin m))}
    (hP₀ : IsGibbsProbMeasure h Q lam x P₀) (hi₀ : Integrable (fun y ↦ h x y) P₀)
    [IsProbabilityMeasure P] (hPQ : P ≪ Q) (hiP : Integrable (fun y ↦ h x y) P)
    (hllrP : Integrable (MeasureTheory.llr P Q) P) :
    Real.sqrt (lam * G h x P P₀ + relEntropy P Q) ^ 2 =
      Real.sqrt (relEntropy P₀ Q) ^ 2 + Real.sqrt (relEntropy P P₀) ^ 2 := by
  have : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  have hllr₀ : Integrable (MeasureTheory.llr P₀ Q) P₀ :=
    (gibbs_mem_admissibleMeasures hP₀ hi₀).2.2.2
  have h0Q : 0 ≤ relEntropy P₀ Q := relEntropy_nonneg hP₀.absolutelyContinuous hllr₀ (by simp)
  have hP0 : 0 ≤ relEntropy P P₀ :=
    relEntropy_nonneg (hPQ.trans hP₀.ref_absolutelyContinuous)
      (relEntropy_comp_gibbs_eq hP₀ hPQ hiP hllrP).1 (by simp)
  have hid : lam * G h x P P₀ + relEntropy P Q = relEntropy P₀ Q + relEntropy P P₀ := by
    rw [lemma3_variation_gibbs hlam hP₀ hi₀ hPQ hiP hllrP]
    field_simp
    ring
  have hhyp : 0 ≤ lam * G h x P P₀ + relEntropy P Q := by
    rw [hid]
    exact add_nonneg h0Q hP0
  rw [Real.sq_sqrt hhyp, Real.sq_sqrt h0Q, Real.sq_sqrt hP0, hid]

/-- Converse of the Pythagorean theorem on `EuclideanSpace ℝ (Fin 2)`: if three points $O, A, B$
satisfy $\|A - B\|^2 = \|A - O\|^2 + \|B - O\|^2$, then the vectors $A - O$ and $B - O$ are
orthogonal and form an undirected angle of $\pi / 2$. -/
theorem fig1_converse_pythagorean {O A B : EuclideanSpace ℝ (Fin 2)}
    (hpyth : ‖A - B‖ ^ 2 = ‖A - O‖ ^ 2 + ‖B - O‖ ^ 2) :
    inner ℝ (A - O) (B - O) = 0 ∧ InnerProductGeometry.angle (A - O) (B - O) = Real.pi / 2 := by
  have hsub : A - B = (A - O) - (B - O) := by abel
  have hexp : ‖(A - O) - (B - O)‖ ^ 2 =
      ‖A - O‖ ^ 2 - 2 * inner ℝ (A - O) (B - O) + ‖B - O‖ ^ 2 :=
    norm_sub_sq_real (A - O) (B - O)
  rw [← hsub, hpyth] at hexp
  have hinner : inner ℝ (A - O) (B - O) = 0 := by linarith
  refine ⟨hinner, ?_⟩
  rw [InnerProductGeometry.angle, hinner, zero_div, Real.arccos_zero]

/-- Explicit right-triangle geometric realization in `EuclideanSpace ℝ (Fin 2)`:
vertices $O = (0, 0)$, $A = (\sqrt{D(P_0 \Vert Q)}, 0)$, and $B = (0, \sqrt{D(P \Vert P_0)})$
realize the three divergence side lengths with a right angle $\pi / 2$ at $O$ and strictly positive
leg lengths whenever $P_0 \neq Q$ and $P \neq P_0$. -/
theorem fig1_triangle_realization
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure Q] {lam : ℝ} (hlam : lam ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} {P₀ P : Measure (EuclideanSpace ℝ (Fin m))}
    (hP₀ : IsGibbsProbMeasure h Q lam x P₀) (hi₀ : Integrable (fun y ↦ h x y) P₀)
    [IsProbabilityMeasure P] (hPQ : P ≪ Q) (hiP : Integrable (fun y ↦ h x y) P)
    (hllrP : Integrable (MeasureTheory.llr P Q) P) :
    ∃ O A B : EuclideanSpace ℝ (Fin 2),
      ‖A - O‖ = Real.sqrt (relEntropy P₀ Q) ∧
      ‖B - O‖ = Real.sqrt (relEntropy P P₀) ∧
      ‖A - B‖ = Real.sqrt (lam * G h x P P₀ + relEntropy P Q) ∧
      InnerProductGeometry.angle (A - O) (B - O) = Real.pi / 2 ∧
      (P₀ ≠ Q → 0 < ‖A - O‖) ∧
      (P ≠ P₀ → 0 < ‖B - O‖) := by
  have : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  let a : ℝ := Real.sqrt (relEntropy P₀ Q)
  let b : ℝ := Real.sqrt (relEntropy P P₀)
  let O : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0]
  let A : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, 0]
  let B : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, b]
  have hAO_sq : ‖A - O‖ ^ 2 = a ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [O, A, Fin.sum_univ_two]
  have hBO_sq : ‖B - O‖ ^ 2 = b ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [O, B, Fin.sum_univ_two]
  have hAB_sq : ‖A - B‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [A, B, Fin.sum_univ_two]
  have hAO : ‖A - O‖ = a := by
    rw [← Real.sqrt_sq (norm_nonneg _), hAO_sq, Real.sqrt_sq (Real.sqrt_nonneg _)]
  have hBO : ‖B - O‖ = b := by
    rw [← Real.sqrt_sq (norm_nonneg _), hBO_sq, Real.sqrt_sq (Real.sqrt_nonneg _)]
  have hpyth_div : Real.sqrt (lam * G h x P P₀ + relEntropy P Q) ^ 2 = a ^ 2 + b ^ 2 :=
    fig1_pythagorean_identity hlam hP₀ hi₀ hPQ hiP hllrP
  have hAB : ‖A - B‖ = Real.sqrt (lam * G h x P P₀ + relEntropy P Q) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hAB_sq, ← hpyth_div, Real.sqrt_sq (Real.sqrt_nonneg _)]
  refine ⟨O, A, B, hAO, hBO, hAB,
    (fig1_converse_pythagorean (by rw [hAB_sq, hAO_sq, hBO_sq])).2, ?_, ?_⟩
  · intro hne
    rw [hAO]
    have hllr₀ : Integrable (MeasureTheory.llr P₀ Q) P₀ :=
      (gibbs_mem_admissibleMeasures hP₀ hi₀).2.2.2
    have hnn : 0 ≤ relEntropy P₀ Q := relEntropy_nonneg hP₀.absolutelyContinuous hllr₀ (by simp)
    have hne0 : relEntropy P₀ Q ≠ 0 :=
      mt (relEntropy_eq_zero_iff hP₀.absolutelyContinuous hllr₀ (by simp)).mp hne
    exact Real.sqrt_pos.mpr (lt_of_le_of_ne hnn (Ne.symm hne0))
  · intro hne
    rw [hBO]
    have hac : P ≪ P₀ := hPQ.trans hP₀.ref_absolutelyContinuous
    have hllrP₀ : Integrable (MeasureTheory.llr P P₀) P :=
      (relEntropy_comp_gibbs_eq hP₀ hPQ hiP hllrP).1
    have hnn : 0 ≤ relEntropy P P₀ := relEntropy_nonneg hac hllrP₀ (by simp)
    have hne0 : relEntropy P P₀ ≠ 0 :=
      mt (relEntropy_eq_zero_iff hac hllrP₀ (by simp)).mp hne
    exact Real.sqrt_pos.mpr (lt_of_le_of_ne hnn (Ne.symm hne0))

end GeometricConstruction

end Papers.arxiv_2502_02887
