module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Li, Matthias Frey, Ehsan Tohidi,
   Igor Bjelaković, Sławomir Stańczak, "RIS-assisted Physical Layer Security", arXiv:2501.18236
   (v1), https://arxiv.org/abs/2501.18236. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.RadonNikodym

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Monotonicity
import PaperLib.Probability.Concentration.BoundedDifferences
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# Auxiliary Results for RIS-Assisted Physical Layer Security

Measure-theoretic, concentration, and information-theoretic foundations for `arXiv:2501.18236v1`
under standard Lean axioms:

- **Total variation positive-part identity, singular-part correction, and kernel measurability**
  (`sections/8-Appendix.tex:3-8`, Lemma 7, and `sections/4-Main_Results.tex:51-53`):
  `probTvDist_eq_integral_posPart_add_singular`, `probTvDist_eq_integral_posPart_of_ac`,
  `integrable_posPart_rnDeriv_sub_one`, `exists_counterexample_probTvDist_posPart_without_ac`,
  `exists_counterexample_kernel_marginal_ac`, and `measurable_probTvDist_kernel`.
- **Tonelli product integration and tail-probability expectation** (`sections/8-Appendix.tex:11-25`,
  Theorem 8.1 and Lemma 8): `lintegral_prod_eq_iterated`,
  `integral_nonneg_prod_eq_iterated`, `integral_prod_eq_iterated`,
  `integral_iterated_swap_of_nonneg`, `integral_nonneg_eq_integral_tail`, and
  `integral_posPart_sub_one_eq_integral_tail`.
- **Multiplicative Chernoff–Bernstein and McDiarmid concentration inequalities**
  (`sections/8-Appendix.tex:27-33`, Lemma 9, and `sections/4-Main_Results.tex:77-86`,
  Theorem 4.3): `measureReal_sum_ge_one_add_mul_le_exp_chernoff`,
  `measureReal_sub_integral_ge_le_mcdiarmid`, and
  `measureReal_sub_integral_ge_le_mcdiarmid_indep`.
- **Information density, finite MGF regularity, Rényi Definition 8 bridge, and additivity**
  (`sections/4-Main_Results.tex` and `sections/8-Appendix.tex`): `infoDensity`,
  `HasFiniteInfoDensityMGF`, `mutualInfo_compProd`, `hellingerIntegral_toReal_eq_exp_mul_renyiDiv`,
  `renyiDiv_toReal_eq_def_renyi`, and `renyiDiv_pi_const`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_18236

/-! ### Total variation positive-part representation, counterexamples, and measurability

Source correspondence: `sections/8-Appendix.tex:3-8` (Lemma 7) and
`sections/4-Main_Results.tex:51-53`. -/

section TotalVariation

private lemma posPart_sub_one_eq_half_abs_sub {x : ℝ} :
    max (x - 1) 0 = (|1 - x| - (1 - x)) / 2 := by
  rcases le_or_gt 1 x with h | h
  · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_right (by linarith), abs_of_pos (by linarith)]; ring

/-- Unconditional positive-part and singular-mass decomposition of the normalized total variation
distance between probability measures $P$ and $Q$:
$d_{\mathrm{TV}}(P, Q) = \int \max((dP/dQ) - 1, 0)\,dQ + P_{\perp}(\Omega)$. -/
theorem probTvDist_eq_integral_posPart_add_singular {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probTvDist P Q =
      (∫ ω, max ((P.rnDeriv Q ω).toReal - 1) 0 ∂Q) + (P.singularPart Q).real Set.univ := by
  have hr : Integrable (fun ω ↦ (P.rnDeriv Q ω).toReal) Q := Measure.integrable_toReal_rnDeriv
  have h1r : Integrable (fun ω ↦ 1 - (P.rnDeriv Q ω).toReal) Q := (integrable_const 1).sub hr
  have hmass : ∫ ω, (1 - (P.rnDeriv Q ω).toReal) ∂Q = (P.singularPart Q).real Set.univ := by
    rw [integral_sub (integrable_const 1) hr, Measure.integral_toReal_rnDeriv']; simp
  have hpos : ∫ ω, max ((P.rnDeriv Q ω).toReal - 1) 0 ∂Q =
      ((∫ ω, |1 - (P.rnDeriv Q ω).toReal| ∂Q) - (P.singularPart Q).real Set.univ) / 2 := by
    simp_rw [posPart_sub_one_eq_half_abs_sub]; rw [integral_div, integral_sub h1r.abs h1r, hmass]
  rw [probTvDist_def, tvDist_eq_integral_abs_rnDeriv_add_singularPart, hpos]; ring
/-- Positive-part expectation identity for normalized total variation distance under absolute
continuity $P \ll Q$: $d_{\mathrm{TV}}(P, Q) = \int \max((dP/dQ) - 1, 0)\,dQ$. -/
theorem probTvDist_eq_integral_posPart_of_ac {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    probTvDist P Q = ∫ ω, max ((P.rnDeriv Q ω).toReal - 1) 0 ∂Q := by
  rw [probTvDist_eq_integral_posPart_add_singular, Measure.singularPart_eq_zero_of_ac hPQ]; simp
/-- Integrability of the positive-part Radon–Nikodym excess $\max((dP/dQ) - 1, 0)$ under any
finite reference measure $Q$ for a finite measure $P$. -/
theorem integrable_posPart_rnDeriv_sub_one {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    Integrable (fun ω ↦ max ((P.rnDeriv Q ω).toReal - 1) 0) Q := by
  have h1r : Integrable (fun ω ↦ 1 - (P.rnDeriv Q ω).toReal) Q :=
    (integrable_const 1).sub Measure.integrable_toReal_rnDeriv
  simp_rw [posPart_sub_one_eq_half_abs_sub]; exact (h1r.abs.sub h1r).div_const 2
/-- Counterexample showing that without $P \ll Q$, the positive-part Radon–Nikodym integral can
vanish while $d_{\mathrm{TV}}(P, Q) = 1$: taking $P = \delta_0$ and $Q = \mathcal{N}(0, 1)$ on
$\mathbb{R}$ gives $d_{\mathrm{TV}}(P, Q) = 1$ and $\int \max((dP/dQ) - 1, 0)\,dQ = 0$. -/
theorem exists_counterexample_probTvDist_posPart_without_ac :
    ∃ P Q : Measure ℝ, P = Measure.dirac 0 ∧ Q = gaussianReal 0 1 ∧
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ probTvDist P Q = 1 ∧
      ∫ ω, max ((P.rnDeriv Q ω).toReal - 1) 0 ∂Q = 0 := by
  let P : Measure ℝ := Measure.dirac 0
  let Q : Measure ℝ := gaussianReal 0 1
  have hno : NullSingletonClass Q := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hsing : P ⟂ₘ Q := ⟨{0}ᶜ, (measurableSet_singleton (0 : ℝ)).compl, by simp [P], by simp⟩
  have hrn : P.rnDeriv Q =ᵐ[Q] 0 := (Measure.rnDeriv_eq_zero P Q).mpr hsing
  refine ⟨P, Q, rfl, rfl, inferInstance, inferInstance, ?_, ?_⟩
  · rw [probTvDist_dirac_left, measureReal_def, measure_singleton (0 : ℝ), ENNReal.toReal_zero,
      sub_zero]
  · have hae : (fun ω ↦ max ((P.rnDeriv Q ω).toReal - 1) 0) =ᵐ[Q] fun _ ↦ (0 : ℝ) :=
      hrn.mono fun _ hω ↦ by simp [hω]
    rw [integral_congr_ae hae, integral_zero]
/-- Counterexample refuting the deduction from marginal null-preservation to fiberwise absolute
continuity: for $Q_X = \mathcal{N}(0, 1)$ on $\mathbb{R}$ and $\kappa = \mathrm{id}$, every
$Q_Z$-null measurable set $A$ satisfies $\kappa(x, A) = 0$ for $Q_X$-a.e. $x$, yet
$\kappa(x, \cdot) \not\ll Q_Z$ for *every* $x \in \mathbb{R}$. -/
theorem exists_counterexample_kernel_marginal_ac :
    ∃ (Q_X : Measure ℝ) (κ : Kernel ℝ ℝ), Q_X = gaussianReal 0 1 ∧ κ = Kernel.id ∧
      IsProbabilityMeasure Q_X ∧ IsMarkovKernel κ ∧
      (∀ A : Set ℝ, MeasurableSet A → (κ ∘ₘ Q_X) A = 0 → ∀ᵐ x ∂Q_X, κ x A = 0) ∧
      (∀ x : ℝ, ¬ (κ x ≪ κ ∘ₘ Q_X)) := by
  let Q_X : Measure ℝ := gaussianReal 0 1
  let κ : Kernel ℝ ℝ := Kernel.id
  have hno : NullSingletonClass Q_X :=
    nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hcomp : κ ∘ₘ Q_X = Q_X := by
    ext s hs; rw [Measure.bind_apply hs κ.aemeasurable]
    simp_rw [κ, Kernel.id_apply, Measure.dirac_apply' _ hs]; exact lintegral_indicator_one hs
  refine ⟨Q_X, κ, rfl, rfl, inferInstance, inferInstance, ?_, ?_⟩
  · intro A hA hzero
    rwa [Measure.bind_apply hA κ.aemeasurable,
      lintegral_eq_zero_iff (Kernel.measurable_coe κ hA)] at hzero
  · intro x h_ac; rw [hcomp] at h_ac
    have h1 : κ x {x} = 1 := by simp [κ, Kernel.id_apply]
    exact one_ne_zero (h1 ▸ h_ac (measure_singleton x))
/-- Measurability of the normalized total variation distance $a \mapsto d_{\mathrm{TV}}(\pi(a), Q)$
along a finite kernel $\pi$ into a countably generated measurable space. -/
theorem measurable_probTvDist_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated β] (π : Kernel α β) [IsFiniteKernel π]
    (Q : Measure β) [IsFiniteMeasure Q] :
    Measurable (fun a : α ↦ probTvDist (π a) Q) := by
  let η : Kernel α β := Kernel.const α Q
  have heq : (fun a : α ↦ probTvDist (π a) Q) = fun a : α ↦ (1 / 2 : ℝ) *
      ((∫⁻ z, ‖1 - (Kernel.rnDeriv π η a z).toReal‖ₑ ∂Q) +
        Kernel.singularPart π η a Set.univ).toReal := by
    ext a; rw [probTvDist_def, tvDist, etvDist_eq_lintegral_eNorm_rnDeriv_add_singularPart]
    congr 2
    have hsing : Kernel.singularPart π η a = (π a).singularPart Q :=
      Kernel.singularPart_eq_singularPart_measure (κ := π) (η := η) (a := a)
    rw [hsing]; congr 1
    exact (lintegral_congr_ae
      ((Kernel.rnDeriv_eq_rnDeriv_measure (κ := π) (η := η) (a := a)).mono fun _ hz ↦ by
        rw [hz]; rfl)).symm
  rw [heq]
  have hmeas_int : Measurable (fun a : α ↦ ∫⁻ z, ‖1 - (Kernel.rnDeriv π η a z).toReal‖ₑ ∂Q) :=
    ((measurable_const.sub
      (Kernel.measurable_rnDeriv π η).ennreal_toReal).eNorm).lintegral_prod_right'
  have hmeas_sing : Measurable (fun a : α ↦ Kernel.singularPart π η a Set.univ) :=
    Kernel.measurable_coe (Kernel.singularPart π η) MeasurableSet.univ
  exact measurable_const.mul (hmeas_int.add hmeas_sing).ennreal_toReal

end TotalVariation

/-! ### Tonelli's theorem and tail-probability expectation formula

Source correspondence: `sections/8-Appendix.tex:11-25` (Theorem 8.1 and Lemma 8) and
`sections/8-Appendix.tex:39-42`. -/

section TonelliAndLayerCake

/-- Tonelli's theorem for non-negative extended-real measurable functions on a product of
$\sigma$-finite measure spaces, giving both iterated Lebesgue integrals. -/
theorem lintegral_prod_eq_iterated {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂(μ.prod ν) = ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ) ∧
      (∫⁻ p, f p ∂(μ.prod ν) = ∫⁻ y, ∫⁻ x, f (x, y) ∂μ ∂ν) :=
  ⟨lintegral_prod f hf.aemeasurable, lintegral_prod_symm f hf.aemeasurable⟩
/-- Fubini–Tonelli iterated Bochner integral identities for integrable real-valued functions on a
product of $\sigma$-finite measure spaces. -/
theorem integral_prod_eq_iterated {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    {f : X × Y → ℝ} (hf : Integrable f (μ.prod ν)) :
    (∫ p, f p ∂(μ.prod ν) = ∫ x, ∫ y, f (x, y) ∂ν ∂μ) ∧
      (∫ p, f p ∂(μ.prod ν) = ∫ y, ∫ x, f (x, y) ∂μ ∂ν) :=
  ⟨integral_prod f hf, integral_prod_symm f hf⟩
/-- Bochner-integral Tonelli theorem for measurable non-negative real functions with finite
product Lebesgue integral on $\sigma$-finite spaces. -/
theorem integral_nonneg_prod_eq_iterated {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    {f : X × Y → ℝ} (hf : Measurable f) (hnn : ∀ p, 0 ≤ f p)
    (hfin : ∫⁻ p, ENNReal.ofReal (f p) ∂(μ.prod ν) < ⊤) :
    Integrable f (μ.prod ν) ∧
      (∫ p, f p ∂(μ.prod ν) = ∫ x, ∫ y, f (x, y) ∂ν ∂μ) ∧
      (∫ p, f p ∂(μ.prod ν) = ∫ y, ∫ x, f (x, y) ∂μ ∂ν) := by
  have hint : Integrable f (μ.prod ν) := ⟨hf.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun p ↦ ‖f p‖ₑ) = fun p ↦ ENNReal.ofReal (f p) :=
      funext fun p ↦ Real.eNorm_of_nonneg (hnn p)
    rwa [heq]⟩
  exact ⟨hint, integral_prod_eq_iterated μ ν hint⟩
/-- Non-negative iterated Bochner integral exchange: if $f : X \times Y \to \mathbb{R}$ is
jointly measurable and non-negative with $y \mapsto f(x, y)$ $\nu$-integrable for $\mu$-a.e. $x$
and $x \mapsto \int f(x, y)\,d\nu(y)$ $\mu$-integrable, then $f$ is $(\mu \otimes \nu)$-integrable
and the iterated Bochner integrals commute. -/
theorem integral_iterated_swap_of_nonneg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    {f : X × Y → ℝ} (hf : Measurable f) (hnn : ∀ p, 0 ≤ f p)
    (hy : ∀ᵐ x ∂μ, Integrable (fun y ↦ f (x, y)) ν)
    (hx : Integrable (fun x ↦ ∫ y, f (x, y) ∂ν) μ) :
    Integrable f (μ.prod ν) ∧ (∫ x, ∫ y, f (x, y) ∂ν ∂μ = ∫ y, ∫ x, f (x, y) ∂μ ∂ν) := by
  have hjoint : Integrable f (μ.prod ν) := by
    rw [integrable_prod_iff hf.aestronglyMeasurable]; refine ⟨hy, ?_⟩
    have hnorm : (fun x ↦ ∫ y, ‖f (x, y)‖ ∂ν) = fun x ↦ ∫ y, f (x, y) ∂ν := by
      ext x; congr with y; exact Real.norm_of_nonneg (hnn (x, y))
    rwa [hnorm]
  exact ⟨hjoint, (integral_prod f hjoint).symm.trans (integral_prod_symm f hjoint)⟩
/-- Layer-cake tail-probability formula for the expectation of an almost-everywhere non-negative
integrable random variable: $\mathbb{E}[X] = \int_0^\infty P(X \ge t)\,dt$. -/
theorem integral_nonneg_eq_integral_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : Integrable X P) (hnn : 0 ≤ᵐ[P] X) :
    ∫ ω, X ω ∂P = ∫ t in Set.Ioi (0 : ℝ), P.real {ω | t ≤ X ω} := by
  rw [hX.integral_eq_integral_meas_lt hnn]; refine integral_congr_ae ?_
  filter_upwards [meas_le_ae_eq_meas_lt P (volume.restrict (Set.Ioi (0 : ℝ))) X] with t ht
  simp [measureReal_def, ht]
/-- Shifted tail-probability representation for $\mathbb{E}[\max(Y - 1, 0)]$:
$\int \max(Y - 1, 0)\,dP = \int_0^\infty P(Y \ge t + 1)\,dt$. -/
theorem integral_posPart_sub_one_eq_integral_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hY : Integrable (fun ω ↦ max (Y ω - 1) 0) P) :
    ∫ ω, max (Y ω - 1) 0 ∂P = ∫ t in Set.Ioi (0 : ℝ), P.real {ω | t + 1 ≤ Y ω} := by
  rw [integral_nonneg_eq_integral_tail hY (Eventually.of_forall fun _ ↦ le_max_right _ _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  congr 1; ext ω; simp only [mem_ofPred_eq, le_max_iff, not_le.mpr ht, or_false]
  constructor <;> intro h <;> linarith

end TonelliAndLayerCake

/-! ### Multiplicative Chernoff–Bernstein and McDiarmid concentration inequalities

Source correspondence: `sections/8-Appendix.tex:27-33` (Lemma 9) and
`sections/4-Main_Results.tex:77-86` (Theorem 4.3). -/

section Concentration

private lemma integrable_and_integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {X : ι → Ω → ℝ} (hX : ∀ k ∈ s, Integrable (X k) P) :
    Integrable (fun ω ↦ ∑ k ∈ s, X k ω) P ∧ ∫ ω, (∑ k ∈ s, X k ω) ∂P = ∑ k ∈ s, ∫ ω, X k ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨integrable_zero _ _ _, by simp⟩
  | insert a s ha ih =>
    have ha_int : Integrable (X a) P := hX a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun k hk ↦ hX k (Finset.mem_insert_of_mem hk)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩
/-- Multiplicative Chernoff–Bernstein upper-tail bound for sums of mutually independent random
variables valued in $[0, J]$ with expectation upper bound $\mathbb{E}[\sum_{k \in s} X_k] \le \mu'$:
$P(\sum_{k \in s} X_k \ge (1 + \varepsilon)\mu') \le
\exp(-\varepsilon^2 \mu' / (2 (1 + \varepsilon / 3) J))$. -/
theorem measureReal_sum_ge_one_add_mul_le_exp_chernoff {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Finset ι} {X : ι → Ω → ℝ} {J μ' ε : ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ k ∈ s, AEMeasurable (X k) P) (hJ : 0 < J)
    (hbdd : ∀ k ∈ s, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) J)
    (hμ' : ∫ ω, (∑ k ∈ s, X k ω) ∂P ≤ μ') (hε : 0 < ε) :
    P.real {ω | (1 + ε) * μ' ≤ ∑ k ∈ s, X k ω} ≤
      Real.exp (-(ε ^ 2 * μ') / (2 * (1 + ε / 3) * J)) := by
  let Y : ι → Ω → ℝ := fun k ω ↦ X k ω / J
  have hY_indep : iIndepFun Y P :=
    h_indep.comp (fun _ x ↦ x / J) (fun _ ↦ measurable_id.div_const J)
  have hY_meas : ∀ k ∈ s, AEMeasurable (Y k) P := fun k hk ↦ (hX k hk).div_const J
  have hY_01 : ∀ k ∈ s, ∀ᵐ ω ∂P, Y k ω ∈ Set.Icc (0 : ℝ) 1 := fun k hk ↦
    (hbdd k hk).mono fun _ hω ↦ ⟨div_nonneg hω.1 hJ.le, (div_le_one hJ).mpr hω.2⟩
  have hX_int : ∀ k ∈ s, Integrable (X k) P := fun k hk ↦
    Integrable.of_mem_Icc 0 J (hX k hk) (hbdd k hk)
  have hm_sum : ∑ k ∈ s, ∫ ω, X k ω ∂P = ∫ ω, (∑ k ∈ s, X k ω) ∂P :=
    (integrable_and_integral_finset_sum_fun s hX_int).2.symm
  have hm_nonneg : 0 ≤ ∑ k ∈ s, ∫ ω, X k ω ∂P :=
    Finset.sum_nonneg fun k hk ↦ integral_nonneg_of_ae ((hbdd k hk).mono fun _ hω ↦ hω.1)
  have hμ'_nonneg : 0 ≤ μ' := hm_nonneg.trans (hm_sum.trans_le hμ')
  have hY_mean_le : ∑ k ∈ s, ∫ ω, Y k ω ∂P ≤ μ' / J := by
    have hdiv : ∑ k ∈ s, ∫ ω, Y k ω ∂P = (∑ k ∈ s, ∫ ω, X k ω ∂P) / J := by
      simp_rw [Y, integral_div, ← Finset.sum_div]
    rw [hdiv, hm_sum]; exact div_le_div_of_nonneg_right hμ' hJ.le
  have hevent : {ω | (1 + ε) * μ' ≤ ∑ k ∈ s, X k ω} =
      {ω | (1 + ε) * (μ' / J) ≤ ∑ k ∈ s, Y k ω} := by
    ext ω; simp only [mem_ofPred_eq, Y, ← Finset.sum_div]
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hJ]
  set t : ℝ := Real.log (1 + ε)
  have h1ε : 0 < 1 + ε := by linarith
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  rw [hevent]
  calc
    P.real {ω | (1 + ε) * (μ' / J) ≤ ∑ k ∈ s, Y k ω}
      ≤ Real.exp (-t * ((1 + ε) * (μ' / J))) * mgf (fun ω ↦ ∑ k ∈ s, Y k ω) P t :=
        measure_ge_le_exp_mul_mgf ((1 + ε) * (μ' / J)) ht
          (hY_indep.integrable_exp_mul_sum_of_ae_mem_Icc hY_meas hY_01 t)
    _ ≤ Real.exp (-t * ((1 + ε) * (μ' / J))) *
          Real.exp ((∑ k ∈ s, ∫ ω, Y k ω ∂P) * (Real.exp t - 1)) :=
        mul_le_mul_of_nonneg_left
          (hY_indep.mgf_sum_le_exp_mul_exp_sub_one hY_meas hY_01 t) (Real.exp_nonneg _)
    _ ≤ Real.exp (-t * ((1 + ε) * (μ' / J))) * Real.exp ((μ' / J) * ε) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
        rw [Real.exp_log h1ε, add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_right hY_mean_le hε.le
    _ = Real.exp (-(μ' / J) * bennettRate ε) := by
        rw [← Real.exp_add]; congr 1; dsimp only [t]; rw [bennettRate_def]; ring
    _ ≤ Real.exp (-(ε ^ 2 * μ') / (2 * (1 + ε / 3) * J)) := by
        refine Real.exp_le_exp.mpr ?_
        have hrate := mul_le_mul_of_nonneg_left (bernstein_rate_le_bennettRate hε.le)
          (div_nonneg hμ'_nonneg hJ.le)
        have halg : -(μ' / J * (ε ^ 2 / (2 * (1 + ε / 3)))) =
            -(ε ^ 2 * μ') / (2 * (1 + ε / 3) * J) := by
          have hden : (2 * (1 + ε / 3) : ℝ) ≠ 0 := by positivity
          field_simp [hJ.ne', hden]
        linarith
/-- McDiarmid's bounded-differences concentration inequality on a finite product probability space
$\prod_{i \in \iota} V_i$ with uniform coordinate oscillation bound $c > 0$:
$(P_{\otimes})\{x \mid f(x) - \mathbb{E}[f] \ge \varepsilon\} \le
\exp(-2\varepsilon^2 / (c^2 |\iota|))$. -/
theorem measureReal_sub_integral_ge_le_mcdiarmid {ι : Type*} [Fintype ι] [Nonempty ι]
    {V : ι → Type*} [∀ i, MeasurableSpace (V i)] (μ : ∀ i, Measure (V i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, V i) → ℝ} (hf : Measurable f)
    {c ε : ℝ} (hc : 0 < c)
    (hbd : ∀ (p : ι) (x x' : ∀ i, V i), (∀ q, q ≠ p → x q = x' q) → |f x - f x'| ≤ c)
    (hε : 0 < ε) :
    (Measure.pi μ).real {x | ε ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤
      Real.exp (-2 * ε ^ 2 / (c ^ 2 * (Fintype.card ι : ℝ))) := by
  have hbd' : HasBoundedDifferences f (fun _ : ι ↦ c) := hasBoundedDifferences_iff.mpr hbd
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hden : 0 < c ^ 2 * (Fintype.card ι : ℝ) := by positivity
  set t : ℝ := 4 * ε / (c ^ 2 * (Fintype.card ι : ℝ))
  have ht : 0 ≤ t := by positivity
  have hint : Integrable (fun x ↦ Real.exp (t * (f x - ∫ y, f y ∂Measure.pi μ)))
      (Measure.pi μ) :=
    (hbd'.hasSubgaussianMGF_sub_integral μ hf).integrable_exp_mul t
  calc
    (Measure.pi μ).real {x | ε ≤ f x - ∫ y, f y ∂Measure.pi μ}
      ≤ Real.exp (-t * ε) *
          mgf (fun x ↦ f x - ∫ y, f y ∂Measure.pi μ) (Measure.pi μ) t :=
        measure_ge_le_exp_mul_mgf ε ht hint
    _ ≤ Real.exp (-t * ε) * Real.exp (t ^ 2 / 8 * ∑ _i : ι, c ^ 2) :=
        mul_le_mul_of_nonneg_left (by
          simpa [ProbabilityTheory.mgf] using hbd'.integral_exp_mul_sub_integral_le μ hf t)
          (Real.exp_nonneg _)
    _ = Real.exp (-2 * ε ^ 2 / (c ^ 2 * (Fintype.card ι : ℝ))) := by
        rw [← Real.exp_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        congr 1; dsimp only [t]; field_simp [hden.ne', hc.ne', hcard.ne']; ring
/-- Random-variable form of McDiarmid's bounded-differences inequality for a family of mutually
independent random variables $(X_i)_{i \in \iota}$ on $(\Omega, P)$ with uniform coordinate
oscillation bound $c > 0$. -/
theorem measureReal_sub_integral_ge_le_mcdiarmid_indep {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {V : ι → Type*} [∀ i, MeasurableSpace (V i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ∀ i, Ω → V i}
    (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {f : (∀ i, V i) → ℝ} (hf : Measurable f) {c ε : ℝ} (hc : 0 < c)
    (hbd : ∀ (p : ι) (x x' : ∀ i, V i), (∀ q, q ≠ p → x q = x' q) → |f x - f x'| ≤ c)
    (hε : 0 < ε) :
    P.real {ω | ε ≤ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P} ≤
      Real.exp (-2 * ε ^ 2 / (c ^ 2 * (Fintype.card ι : ℝ))) := by
  let μ : ∀ i, Measure (V i) := fun i ↦ P.map (X i)
  have hprob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hX i)).mpr inferInstance
  let Φ : Ω → ∀ i, V i := fun ω i ↦ X i ω
  have hΦ : AEMeasurable Φ P := AEMeasurable.of_eval hX
  have hmap : P.map Φ = Measure.pi μ := (iIndepFun_iff_map_fun_eq_pi_map hX).mp h_indep
  have hint_eq : ∫ ω', f (Φ ω') ∂P = ∫ y, f y ∂Measure.pi μ := by
    rw [← hmap, integral_map hΦ hf.aestronglyMeasurable]
  have hmeas_set : MeasurableSet {x : ∀ i, V i | ε ≤ f x - ∫ y, f y ∂Measure.pi μ} :=
    measurableSet_le measurable_const (hf.sub measurable_const)
  have hprob_eq : P.real {ω | ε ≤ f (Φ ω) - ∫ ω', f (Φ ω') ∂P} =
      (Measure.pi μ).real {x | ε ≤ f x - ∫ y, f y ∂Measure.pi μ} := by
    let E : Set (∀ i, V i) := {x | ε ≤ f x - ∫ y, f y ∂Measure.pi μ}
    have hpre : {ω | ε ≤ f (Φ ω) - ∫ ω', f (Φ ω') ∂P} = Φ ⁻¹' E := by ext ω; simp [E, hint_eq]
    rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hΦ hmeas_set, hmap,
      ← measureReal_def]
  rw [hprob_eq]; exact measureReal_sub_integral_ge_le_mcdiarmid μ hf hc hbd hε

end Concentration

/-! ### Information density, finite MGF regularity, Rényi Definition 8 bridge, and additivity

Source correspondence: `sections/4-Main_Results.tex:47-60` (Eq. (13)),
`sections/4-Main_Results.tex:160-165` (Definition 8, Eq. (29)), and
`sections/8-Appendix.tex:104-128`. -/

section InfoDensityAndRenyi

section CountablyGenerated
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace.CountablyGenerated β]

/-- Information density $i(x; z) = \log \frac{d\kappa(x, \cdot)}{dQ_{\mathrm{out}}}(z)$ valued in
$\overline{\mathbb{R}}$, defined via the jointly measurable kernel Radon–Nikodym derivative
`ProbabilityTheory.Kernel.rnDeriv`. -/
noncomputable def infoDensity (κ : Kernel α β) (Q_out : Measure β) (x : α) (z : β) : EReal :=
  ENNReal.log (Kernel.rnDeriv κ (Kernel.const α Q_out) x z)
/-- Unapplied definitional unfolding of `infoDensity`. -/
theorem infoDensity_def (κ : Kernel α β) (Q_out : Measure β) :
    infoDensity κ Q_out =
      fun x z ↦ ENNReal.log (Kernel.rnDeriv κ (Kernel.const α Q_out) x z) := by rfl
/-- Pointwise evaluation of `infoDensity`. -/
theorem infoDensity_apply (κ : Kernel α β) (Q_out : Measure β) (x : α) (z : β) :
    infoDensity κ Q_out x z = ENNReal.log (Kernel.rnDeriv κ (Kernel.const α Q_out) x z) := by rfl
/-- Joint measurability of $(x, z) \mapsto i(x; z)$ on $\alpha \times \beta$. -/
@[fun_prop]
theorem measurable_infoDensity (κ : Kernel α β) (Q_out : Measure β) :
    Measurable (fun p : α × β ↦ infoDensity κ Q_out p.1 p.2) := by
  rw [infoDensity_def]; exact (Kernel.measurable_rnDeriv κ (Kernel.const α Q_out)).ennreal_log
/-- Fiberwise measurability of $z \mapsto i(x; z)$ for any fixed input $x \in \alpha$. -/
@[fun_prop]
theorem measurable_infoDensity_right (κ : Kernel α β) (Q_out : Measure β) (x : α) :
    Measurable (fun z : β ↦ infoDensity κ Q_out x z) :=
  (measurable_infoDensity κ Q_out).comp measurable_prodMk_left
/-- Extended-exponential identity $\exp(t \cdot i(x; z)) = (d\kappa(x, \cdot)/dQ_{\mathrm{out}})^t$
for all $t \in \mathbb{R}$. -/
@[simp, grind =]
theorem ereal_exp_mul_infoDensity (κ : Kernel α β) (Q_out : Measure β) (t : ℝ) (x : α) (z : β) :
    EReal.exp ((t : EReal) * infoDensity κ Q_out x z) =
      Kernel.rnDeriv κ (Kernel.const α Q_out) x z ^ t := by
  rw [infoDensity_apply, ← ENNReal.rpow_eq_exp_mul_log]
/-- Almost-everywhere agreement under $Q_X \times Q_{\mathrm{out}}$ between the kernel
Radon–Nikodym derivative `Kernel.rnDeriv κ (Kernel.const α Q_out)` and the joint derivative
`∂(Q_X ⊗ₘ κ)/∂(Q_X × Q_out)`. -/
theorem kernel_rnDeriv_ae_eq_compProd_rnDeriv_prod (Q_X : Measure α) [IsFiniteMeasure Q_X]
    (κ : Kernel α β) [IsFiniteKernel κ] (Q_out : Measure β) [IsFiniteMeasure Q_out] :
    (fun p : α × β ↦ Kernel.rnDeriv κ (Kernel.const α Q_out) p.1 p.2) =ᵐ[Q_X.prod Q_out]
      (Q_X ⊗ₘ κ).rnDeriv (Q_X.prod Q_out) := by
  have h := rnDeriv_measure_compProd_right Q_X κ (Kernel.const α Q_out)
  rw [Measure.compProd_const] at h; exact h.symm
/-- When $Q_X \otimes \kappa \ll Q_X \times Q_{\mathrm{out}}$, the kernel Radon–Nikodym derivative
agrees $(Q_X \otimes \kappa)$-almost everywhere with `∂(Q_X ⊗ₘ κ)/∂(Q_X × Q_out)`. -/
theorem kernel_rnDeriv_ae_eq_compProd_rnDeriv {Q_X : Measure α} [IsFiniteMeasure Q_X]
    {κ : Kernel α β} [IsFiniteKernel κ] {Q_out : Measure β} [IsFiniteMeasure Q_out]
    (h_ac : Q_X ⊗ₘ κ ≪ Q_X.prod Q_out) :
    (fun p : α × β ↦ Kernel.rnDeriv κ (Kernel.const α Q_out) p.1 p.2) =ᵐ[Q_X ⊗ₘ κ]
      (Q_X ⊗ₘ κ).rnDeriv (Q_X.prod Q_out) :=
  h_ac.ae_le (kernel_rnDeriv_ae_eq_compProd_rnDeriv_prod Q_X κ Q_out)
/-- When $Q_X \otimes \kappa \ll Q_X \times (\kappa \circ Q_X)$, `infoDensity` agrees
$(Q_X \otimes \kappa)$-almost everywhere with
$\log \frac{d(Q_X \otimes \kappa)}{d(Q_X \times (\kappa \circ Q_X))}$. -/
theorem infoDensity_ae_eq_log_rnDeriv_compProd {Q_X : Measure α} [IsFiniteMeasure Q_X]
    {κ : Kernel α β} [IsFiniteKernel κ] (h_ac : Q_X ⊗ₘ κ ≪ Q_X.prod (κ ∘ₘ Q_X)) :
    (fun p : α × β ↦ infoDensity κ (κ ∘ₘ Q_X) p.1 p.2) =ᵐ[Q_X ⊗ₘ κ]
      fun p ↦ ENNReal.log ((Q_X ⊗ₘ κ).rnDeriv (Q_X.prod (κ ∘ₘ Q_X)) p) := by
  filter_upwards [kernel_rnDeriv_ae_eq_compProd_rnDeriv h_ac] with p hp
  rw [infoDensity_apply, hp]
/-- Moment-generating-function regularity condition $\exists t > 0,\ \mathbb{E}[\exp(t\,i(X; Z))]
< \infty$ under the joint law $Q_X \otimes \kappa$. -/
def HasFiniteInfoDensityMGF (Q_X : Measure α) (κ : Kernel α β) : Prop :=
  ∃ t : ℝ, 0 < t ∧
    ∫⁻ p : α × β,
      Kernel.rnDeriv κ (Kernel.const α (κ ∘ₘ Q_X)) p.1 p.2 ^ t ∂(Q_X ⊗ₘ κ) < ⊤
/-- Definitional unfolding of `HasFiniteInfoDensityMGF`. -/
theorem hasFiniteInfoDensityMGF_def (Q_X : Measure α) (κ : Kernel α β) :
    HasFiniteInfoDensityMGF Q_X κ =
      (∃ t : ℝ, 0 < t ∧
        ∫⁻ p : α × β,
          Kernel.rnDeriv κ (Kernel.const α (κ ∘ₘ Q_X)) p.1 p.2 ^ t ∂(Q_X ⊗ₘ κ) < ⊤) := by rfl
/-- Characterization of `HasFiniteInfoDensityMGF` by a positive-tilt `rnDeriv` moment. -/
@[grind =]
theorem hasFiniteInfoDensityMGF_iff {Q_X : Measure α} {κ : Kernel α β} :
    HasFiniteInfoDensityMGF Q_X κ ↔
      ∃ t : ℝ, 0 < t ∧
        ∫⁻ p : α × β,
          Kernel.rnDeriv κ (Kernel.const α (κ ∘ₘ Q_X)) p.1 p.2 ^ t ∂(Q_X ⊗ₘ κ) < ⊤ := by rfl
/-- Equivalence of `HasFiniteInfoDensityMGF` with finiteness of
$\int \exp(t\,i(x; z))\,d(Q_X \otimes \kappa)$ for some $t > 0$. -/
theorem hasFiniteInfoDensityMGF_iff_exp_infoDensity {Q_X : Measure α} {κ : Kernel α β} :
    HasFiniteInfoDensityMGF Q_X κ ↔
      ∃ t : ℝ, 0 < t ∧
        ∫⁻ p : α × β, EReal.exp ((t : EReal) * infoDensity κ (κ ∘ₘ Q_X) p.1 p.2)
          ∂(Q_X ⊗ₘ κ) < ⊤ := by
  rw [hasFiniteInfoDensityMGF_iff]; simp
/-- Fiberwise absolute continuity $\kappa(x, \cdot) \ll \kappa \circ Q_X$ for $Q_X$-a.e. $x$
deduced from `HasFiniteInfoDensityMGF Q_X κ`. -/
theorem HasFiniteInfoDensityMGF.ae_kernel_ac {Q_X : Measure α} [IsProbabilityMeasure Q_X]
    {κ : Kernel α β} [IsMarkovKernel κ] (h : HasFiniteInfoDensityMGF Q_X κ) :
    ∀ᵐ x ∂Q_X, κ x ≪ κ ∘ₘ Q_X := by
  obtain ⟨t, ht, hlt⟩ := hasFiniteInfoDensityMGF_iff.mp h
  let η : Kernel α β := Kernel.const α (κ ∘ₘ Q_X)
  let S : Set (α × β) := Kernel.mutuallySingularSet κ η
  have hS : MeasurableSet S := Kernel.measurableSet_mutuallySingularSet κ η
  have hS_zero : (Q_X ⊗ₘ κ) S = 0 := by
    by_contra hne
    have htop_on : ∫⁻ p in S, Kernel.rnDeriv κ η p.1 p.2 ^ t ∂(Q_X ⊗ₘ κ) = ⊤ := by
      have hcongr : ∫⁻ p in S, Kernel.rnDeriv κ η p.1 p.2 ^ t ∂(Q_X ⊗ₘ κ) =
          ∫⁻ _p in S, (⊤ : ℝ≥0∞) ∂(Q_X ⊗ₘ κ) :=
        setLIntegral_congr_fun hS fun p hp ↦ by
          rw [(Kernel.rnDeriv_eq_top_iff κ η p.1 p.2).mpr hp, ENNReal.top_rpow_of_pos ht]
      rw [hcongr, setLIntegral_const, ENNReal.top_mul hne]
    exact ((setLIntegral_le_lintegral S _).trans_lt hlt).ne htop_on
  rw [Measure.compProd_apply hS,
    lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS)] at hS_zero
  filter_upwards [hS_zero] with x hx
  simp only [Pi.zero_apply] at hx
  have hslice : Prod.mk x ⁻¹' S = Kernel.mutuallySingularSetSlice κ η x := rfl
  rwa [hslice, ← Kernel.singularPart_eq_zero_iff_measure_eq_zero κ η x,
    Kernel.singularPart_eq_zero_iff_absolutelyContinuous κ η x] at hx
/-- Joint absolute continuity $Q_X \otimes \kappa \ll Q_X \times (\kappa \circ Q_X)$ deduced from
`HasFiniteInfoDensityMGF Q_X κ`. -/
theorem HasFiniteInfoDensityMGF.ac_compProd {Q_X : Measure α} [IsProbabilityMeasure Q_X]
    {κ : Kernel α β} [IsMarkovKernel κ] (h : HasFiniteInfoDensityMGF Q_X κ) :
    Q_X ⊗ₘ κ ≪ Q_X.prod (κ ∘ₘ Q_X) := by
  rw [← Measure.compProd_const, Measure.absolutelyContinuous_compProd_right_iff]
  exact h.ae_kernel_ac
private lemma ennreal_mul_rpow_eq_rpow_one_add (x : ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    x * x ^ t = x ^ (1 + t) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [ENNReal.zero_rpow_of_pos ht, ENNReal.zero_rpow_of_pos (by linarith : 0 < 1 + t)]
  rcases eq_or_ne x ⊤ with rfl | hxtop
  · simp [ENNReal.top_rpow_of_pos ht, ENNReal.top_rpow_of_pos (by linarith : 0 < 1 + t)]
  conv_lhs => arg 1; rw [← ENNReal.rpow_one x]
  rw [← ENNReal.rpow_add 1 t hx0 hxtop]
/-- Identity between the tilted information-density moment
$\int \exp(t\,i(x; z))\,d(Q_X \otimes \kappa)$ and the Hellinger integral
$H_{1 + t}(Q_X \otimes \kappa \Vert Q_X \times (\kappa \circ Q_X))$ under joint absolute
continuity ($t > 0$). -/
theorem hellingerIntegral_one_add_eq_lintegral_rnDeriv_rpow {Q_X : Measure α}
    [IsProbabilityMeasure Q_X] {κ : Kernel α β} [IsMarkovKernel κ]
    (h_ac : Q_X ⊗ₘ κ ≪ Q_X.prod (κ ∘ₘ Q_X)) {t : ℝ} (ht : 0 < t) :
    hellingerIntegral (1 + t) (Q_X ⊗ₘ κ) (Q_X.prod (κ ∘ₘ Q_X)) =
      ∫⁻ p : α × β,
        Kernel.rnDeriv κ (Kernel.const α (κ ∘ₘ Q_X)) p.1 p.2 ^ t ∂(Q_X ⊗ₘ κ) := by
  let P := Q_X ⊗ₘ κ
  let Q := Q_X.prod (κ ∘ₘ Q_X)
  rw [hellingerIntegral_of_one_lt_of_ac (by linarith) h_ac]
  have hrpow : ∫⁻ p, P.rnDeriv Q p ^ (1 + t) ∂Q = ∫⁻ p, P.rnDeriv Q p ^ t ∂P := by
    rw [← lintegral_rnDeriv_mul h_ac ((Measure.measurable_rnDeriv P Q).pow_const t).aemeasurable]
    exact lintegral_congr fun p ↦ (ennreal_mul_rpow_eq_rpow_one_add (P.rnDeriv Q p) ht).symm
  rw [hrpow]; refine lintegral_congr_ae ?_
  filter_upwards [kernel_rnDeriv_ae_eq_compProd_rnDeriv h_ac] with p hp; rw [hp]
/-- Existence of an order $\alpha_0 > 1$ with finite Rényi divergence
$D_{\alpha_0}(Q_X \otimes \kappa \Vert Q_X \times (\kappa \circ Q_X)) < \infty$ from
`HasFiniteInfoDensityMGF Q_X κ`. -/
theorem HasFiniteInfoDensityMGF.exists_renyiDiv_ne_top {Q_X : Measure α}
    [IsProbabilityMeasure Q_X] {κ : Kernel α β} [IsMarkovKernel κ]
    (h : HasFiniteInfoDensityMGF Q_X κ) :
    ∃ α₀ : ℝ, 1 < α₀ ∧
      renyiDiv (ENNReal.ofReal α₀) (Q_X ⊗ₘ κ) (Q_X.prod (κ ∘ₘ Q_X)) ≠ ⊤ := by
  have h_ac := h.ac_compProd
  obtain ⟨t, ht, hlt⟩ := hasFiniteInfoDensityMGF_iff.mp h
  let P := Q_X ⊗ₘ κ
  let Q := Q_X.prod (κ ∘ₘ Q_X)
  refine ⟨1 + t, by linarith, ?_⟩
  have h1t : 1 < 1 + t := by linarith
  have hH_lt : hellingerIntegral (1 + t) P Q < ⊤ := by
    rwa [hellingerIntegral_one_add_eq_lintegral_rnDeriv_rpow h_ac ht]
  have hH_pos : 0 < (hellingerIntegral (1 + t) P Q).toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_hellingerIntegral h1t)).ne' hH_lt.ne
  rw [renyiDiv_ofReal (by linarith) (by linarith), ENNReal.log_pos_real' hH_pos]
  simp only [add_sub_cancel_left, ne_eq, EReal.toENNReal_eq_top_iff]
  rw [← EReal.coe_mul]; exact EReal.coe_ne_top _

end CountablyGenerated

/-- Mutual information of a measure-kernel composition product equals the Kullback–Leibler
divergence $D_{\mathrm{KL}}(Q_X \otimes \kappa \Vert Q_X \times (\kappa \circ Q_X))$. -/
theorem mutualInfo_compProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (Q_X : Measure α) [IsProbabilityMeasure Q_X] (κ : Kernel α β) [IsMarkovKernel κ] :
    mutualInfo (Q_X ⊗ₘ κ) = klDiv (Q_X ⊗ₘ κ) (Q_X.prod (κ ∘ₘ Q_X)) := by
  rw [mutualInfo_def, Measure.fst_compProd, Measure.snd_compProd]
/-- Finiteness of mutual information $I(X; Z) < \infty$ under `HasFiniteInfoDensityMGF Q_X κ`. -/
theorem HasFiniteInfoDensityMGF.mutualInfo_ne_top {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace.CountablyGenerated β] {Q_X : Measure α}
    [IsProbabilityMeasure Q_X] {κ : Kernel α β} [IsMarkovKernel κ]
    (h : HasFiniteInfoDensityMGF Q_X κ) :
    mutualInfo (Q_X ⊗ₘ κ) ≠ ⊤ := by
  obtain ⟨α₀, hα₀, hfin⟩ := h.exists_renyiDiv_ne_top
  rw [mutualInfo_compProd, ← renyiDiv_one]
  exact ((renyiDiv_mono (ENNReal.one_le_ofReal.mpr hα₀.le)).trans_lt hfin.lt_top).ne
/-- Upper-tail Rényi continuity exponent: under `HasFiniteInfoDensityMGF Q_X κ`, for every
$\varepsilon > 0$ there exists $\alpha > 1$ with finite Rényi divergence such that
$(\alpha - 1)(I(X; Z) + \varepsilon -
D_\alpha(Q_X \otimes \kappa \Vert Q_X \times (\kappa \circ Q_X))) > 0$. -/
theorem HasFiniteInfoDensityMGF.exists_renyi_exponent_pos {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace.CountablyGenerated β] {Q_X : Measure α}
    [IsProbabilityMeasure Q_X] {κ : Kernel α β} [IsMarkovKernel κ]
    (h : HasFiniteInfoDensityMGF Q_X κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℝ, 1 < α ∧
      renyiDiv (ENNReal.ofReal α) (Q_X ⊗ₘ κ) (Q_X.prod (κ ∘ₘ Q_X)) ≠ ⊤ ∧
      0 < (α - 1) * ((mutualInfo (Q_X ⊗ₘ κ)).toReal + ε -
        (renyiDiv (ENNReal.ofReal α) (Q_X ⊗ₘ κ) (Q_X.prod (κ ∘ₘ Q_X))).toReal) := by
  let P := Q_X ⊗ₘ κ
  let Q := Q_X.prod (κ ∘ₘ Q_X)
  obtain ⟨α₀, hα₀, hfin₀⟩ := h.exists_renyiDiv_ne_top
  have hI_ne : klDiv P Q ≠ ⊤ := by rw [← mutualInfo_compProd]; exact h.mutualInfo_ne_top
  have hlim_real : Tendsto (fun α : ℝ ↦ (renyiDiv (ENNReal.ofReal α) P Q).toReal)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (klDiv P Q).toReal) :=
    (ENNReal.continuousAt_toReal hI_ne).tendsto.comp
      (tendsto_renyiDiv_ofReal_nhdsGT_one hα₀ hfin₀)
  have hev₁ : ∀ᶠ α : ℝ in nhdsWithin 1 (Set.Ioi 1),
      (renyiDiv (ENNReal.ofReal α) P Q).toReal < (klDiv P Q).toReal + ε :=
    hlim_real.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨α, hlt_ε, ⟨h1α, hα_lt⟩⟩ := (hev₁.and (Ioo_mem_nhdsGT hα₀)).exists
  have hfin_α : renyiDiv (ENNReal.ofReal α) P Q ≠ ⊤ :=
    ((renyiDiv_mono (ENNReal.ofReal_le_ofReal hα_lt.le)).trans_lt hfin₀.lt_top).ne
  refine ⟨α, h1α, hfin_α, ?_⟩
  rw [mutualInfo_compProd]; exact mul_pos (sub_pos.mpr h1α) (by linarith)
/-- Lower-tail Rényi continuity exponent: whenever $I(X; Z) < \infty$ and $\varepsilon > 0$, there
exists $\alpha \in (0, 1)$ with finite Rényi divergence such that
$(1 - \alpha)(\varepsilon - (I(X; Z) -
D_\alpha(Q_X \otimes \kappa \Vert Q_X \times (\kappa \circ Q_X)))) > 0$. -/
theorem exists_renyi_lower_exponent_pos {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (Q_X : Measure α) [IsProbabilityMeasure Q_X] (κ : Kernel α β) [IsMarkovKernel κ]
    (hI : mutualInfo (Q_X ⊗ₘ κ) ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      renyiDiv (ENNReal.ofReal α) (Q_X ⊗ₘ κ) (Q_X.prod (κ ∘ₘ Q_X)) ≠ ⊤ ∧
      0 < (1 - α) * (ε - ((mutualInfo (Q_X ⊗ₘ κ)).toReal -
        (renyiDiv (ENNReal.ofReal α) (Q_X ⊗ₘ κ) (Q_X.prod (κ ∘ₘ Q_X))).toReal)) := by
  let P := Q_X ⊗ₘ κ
  let Q := Q_X.prod (κ ∘ₘ Q_X)
  have hkl_ne : klDiv P Q ≠ ⊤ := by rwa [← mutualInfo_compProd]
  have hlim_real : Tendsto (fun α : ℝ ↦ (renyiDiv (ENNReal.ofReal α) P Q).toReal)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (klDiv P Q).toReal) :=
    (ENNReal.continuousAt_toReal hkl_ne).tendsto.comp tendsto_renyiDiv_ofReal_nhdsLT_one
  have hev₁ : ∀ᶠ α : ℝ in nhdsWithin 1 (Set.Iio 1),
      (klDiv P Q).toReal - ε < (renyiDiv (ENNReal.ofReal α) P Q).toReal :=
    hlim_real.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨α, hgt_ε, ⟨h0α, hα1⟩⟩ := (hev₁.and (Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1))).exists
  have hfin_α : renyiDiv (ENNReal.ofReal α) P Q ≠ ⊤ := by
    have hle : renyiDiv (ENNReal.ofReal α) P Q ≤ renyiDiv 1 P Q :=
      renyiDiv_mono (ENNReal.ofReal_le_one.mpr hα1.le)
    rw [renyiDiv_one] at hle; exact (hle.trans_lt hkl_ne.lt_top).ne
  refine ⟨α, h0α, hα1, hfin_α, ?_⟩
  rw [mutualInfo_compProd]; exact mul_pos (sub_pos.mpr hα1) (by linarith)
/-- Real-valued exponential reconstruction of the Hellinger integral from a finite Rényi
divergence of order $\alpha \in (0, 1) \cup (1, \infty)$:
$H_\alpha(P \Vert Q) < \infty$ and
$\mathrm{toReal}(H_\alpha(P \Vert Q)) = \exp((\alpha - 1) D_\alpha(P \Vert Q))$. -/
theorem hellingerIntegral_toReal_eq_exp_mul_renyiDiv {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (hfin : renyiDiv (ENNReal.ofReal α) P Q ≠ ⊤) :
    hellingerIntegral α P Q ≠ ⊤ ∧
      (hellingerIntegral α P Q).toReal =
        Real.exp ((α - 1) * (renyiDiv (ENNReal.ofReal α) P Q).toReal) := by
  have h0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα₀).ne'
  have h1 : ENNReal.ofReal α ≠ 1 := fun h ↦
    hα₁ (by simpa [hα₀.le] using congrArg ENNReal.toReal h)
  have hexp := exp_mul_renyiDiv (μ := P) (ν := Q) h0 h1 ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hα₀.le] at hexp
  set d : ℝ := (renyiDiv (ENNReal.ofReal α) P Q).toReal
  have hd_coe : (renyiDiv (ENNReal.ofReal α) P Q : EReal) = (d : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  rw [hd_coe, ← EReal.coe_mul, EReal.exp_coe] at hexp; rw [← hexp]
  exact ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (Real.exp_pos _).le⟩
/-- Bridge between `InformationTheory.renyiDiv` and the Radon–Nikodym integral formula
$D_\alpha(P \Vert Q) = \frac{1}{\alpha - 1} \log \int (dQ / dP)^{1 - \alpha}\,dP$ for mutually
absolutely continuous probability measures $P, Q$ and $\alpha \in (0, 1) \cup (1, \infty)$ with
$D_\alpha(P \Vert Q) < \infty$. -/
theorem renyiDiv_toReal_eq_def_renyi {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi 1)
    (hfin : renyiDiv (ENNReal.ofReal α) P Q ≠ ⊤) :
    (renyiDiv (ENNReal.ofReal α) P Q).toReal =
      (1 / (α - 1)) * Real.log (∫ ω, (Q.rnDeriv P ω).toReal ^ (1 - α) ∂P) := by
  have hα₀ : 0 < α := by
    rcases hα with ⟨h0, _⟩ | h1 <;> [exact h0; exact zero_lt_one.trans (mem_Ioi.mp h1)]
  have hα₁ : α ≠ 1 := by
    rcases hα with ⟨_, h1⟩ | h1 <;> [exact h1.ne; exact (mem_Ioi.mp h1).ne']
  obtain ⟨_hH_ne_top, hH_toReal⟩ := hellingerIntegral_toReal_eq_exp_mul_renyiDiv hα₀ hα₁ hfin
  have hH_eq : hellingerIntegral α P Q =
      ∫⁻ ω, ENNReal.ofReal ((Q.rnDeriv P ω).toReal ^ (1 - α)) ∂P := by
    rw [hellingerIntegral_of_pos_of_ac hα₀ hPQ]
    have hwd : ∫⁻ ω, P.rnDeriv Q ω ^ α ∂Q = ∫⁻ ω, P.rnDeriv Q ω ^ (α - 1) ∂P := by
      rw [← lintegral_rnDeriv_mul hPQ
        ((Measure.measurable_rnDeriv P Q).pow_const (α - 1)).aemeasurable]
      refine lintegral_congr_ae ?_
      filter_upwards [hQP.ae_le (Measure.rnDeriv_pos hPQ), Measure.rnDeriv_ne_top P Q]
        with ω hpos htop
      conv_rhs => arg 1; rw [← ENNReal.rpow_one (P.rnDeriv Q ω)]
      rw [← ENNReal.rpow_add 1 (α - 1) hpos.ne' htop, add_sub_cancel]
    rw [hwd]; refine lintegral_congr_ae ?_
    filter_upwards [Measure.inv_rnDeriv hPQ, hPQ.ae_le (Measure.rnDeriv_pos hQP),
      Measure.rnDeriv_ne_top Q P] with ω hinv hQpos hQtop
    rw [Pi.inv_apply] at hinv
    have hQr_pos : 0 < (Q.rnDeriv P ω).toReal := ENNReal.toReal_pos hQpos.ne' hQtop
    have hPr : P.rnDeriv Q ω = (Q.rnDeriv P ω)⁻¹ := by rw [← hinv, inv_inv]
    rw [hPr, ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_sub,
      ← ENNReal.ofReal_rpow_of_pos hQr_pos, ENNReal.ofReal_toReal hQtop]
  have hg_meas : Measurable (fun ω ↦ (Q.rnDeriv P ω).toReal ^ (1 - α)) :=
    (Measure.measurable_rnDeriv Q P).ennreal_toReal.pow_const (1 - α)
  have hg_nn : 0 ≤ᵐ[P] fun ω ↦ (Q.rnDeriv P ω).toReal ^ (1 - α) :=
    Eventually.of_forall fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hint_eq : ∫ ω, (Q.rnDeriv P ω).toReal ^ (1 - α) ∂P =
      (hellingerIntegral α P Q).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae hg_nn hg_meas.aestronglyMeasurable, ← hH_eq]
  rw [hint_eq, hH_toReal, Real.log_exp]
  have hsub_ne : α - 1 ≠ 0 := sub_ne_zero.mpr hα₁
  field_simp [hsub_ne]
/-- $n$-fold additivity of extended-order Rényi divergence on homogeneous product probability
measures: $D_\alpha(P^{\otimes n} \Vert Q^{\otimes n}) = n \, D_\alpha(P \Vert Q)$. -/
theorem renyiDiv_pi_const {Ω : Type*} [MeasurableSpace Ω] (α : ℝ≥0∞)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (n : ℕ) :
    renyiDiv α (Measure.pi fun _ : Fin n ↦ P) (Measure.pi fun _ : Fin n ↦ Q) =
      (n : ℝ≥0∞) * renyiDiv α P Q := by
  induction n with
  | zero =>
    have hsub : Subsingleton (Fin 0 → Ω) := inferInstance
    have heq : (Measure.pi fun _ : Fin 0 ↦ P) = Measure.pi fun _ : Fin 0 ↦ Q := by
      ext s _hs; rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have huniv : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
        rw [huniv, measure_univ, measure_univ]
    rw [heq, renyiDiv_self, Nat.cast_zero, zero_mul]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) 0
    have hP : (Measure.pi fun _ : Fin (n + 1) ↦ P).map e =
        P.prod (Measure.pi fun _ : Fin n ↦ P) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P) 0).map_eq
    have hQ : (Measure.pi fun _ : Fin (n + 1) ↦ Q).map e =
        Q.prod (Measure.pi fun _ : Fin n ↦ Q) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ Q) 0).map_eq
    rw [← renyiDiv_map_measurableEquiv α e, hP, hQ, renyiDiv_prod, ih, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm]

end InfoDensityAndRenyi

end Papers.arxiv_2501_18236
