module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiuyuan Cheng, Zheng Dong, Yao Xie, "Deep
   spatio-temporal point processes: Advances and new directions", arXiv:2504.06364 (v2),
   https://arxiv.org/abs/2504.06364v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2504_06364.CausalCompensator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Measurable
import TauCeti.Probability.Kernel.Integral

/-!
# Maximum-Likelihood Perturbation Bound and Influence-Kernel Identifiability

Formalizes Section 4.2.2 (Eqs. (11)–(13) and Theorem 2) of
Cheng, Dong, and Xie, *Deep Spatio-temporal Point Processes: Advances and New Directions*
(`arXiv:2504.06364v2`):

1. **Trajectory intensities, perturbations, and multi-trajectory log-likelihood**:
   `trajKernelIntensity`, `deltaLambda`, `multiTrajLogLikelihood`, and
   `expectedMultiTrajLogLikelihood`.
2. **Assumption 1 (`AssumptionB1B2`)**: uniform boundedness of $\overline{\mathcal{K}}$ in $C^0$,
   $k^* \in \overline{\mathcal{K}}$, and almost-sure uniform intensity bounds
   $0 < c_1 \le \lambda_j[k](x) \le c_2$.
3. **Lemma 4.1 (`multiTrajLogLikelihood_sub_ge_perturbation`,
   `ae_multiTrajLogLikelihood_sub_ge_perturbation`)**: deterministic and almost-sure lower bounds on
   $\ell[k^*] - \ell[\tilde{k}]$ decomposing into martingale and quadratic compensator terms.
4. **Theorem 2 (`isMaxOn_expectedMultiTrajLogLikelihood`,
   `isLocalMaxOn_expectedMultiTrajLogLikelihood`,
   `isMaxOn_expectedMultiTrajLogLikelihood_subset`,
   `isLocalMaxOn_expectedMultiTrajLogLikelihood_subset`,
   `expectedMultiTrajLogLikelihood_lt_of_perturbation_pos`)**: martingale cancellation, quadratic
   $c_1$ lower bound, and global/local identifiability in expectation over both
   $\overline{\mathcal{K}}$ and restricted classes $\mathcal{K} \subseteq \overline{\mathcal{K}}$,
   together with an infinite continuous-space witness (`kernelIdentifiability_nontrivial_witness`).

## Main declarations

- `Papers.arxiv_2504_06364.trajKernelIntensity`, `Papers.arxiv_2504_06364.deltaLambda`,
  `Papers.arxiv_2504_06364.multiTrajLogLikelihood`,
  `Papers.arxiv_2504_06364.expectedMultiTrajLogLikelihood`,
  `Papers.arxiv_2504_06364.AssumptionB1B2`,
  `Papers.arxiv_2504_06364.isBounded_iff_exists_uniform_bound`,
  `Papers.arxiv_2504_06364.multiTrajLogLikelihood_sub_ge_perturbation`,
  `Papers.arxiv_2504_06364.ae_multiTrajLogLikelihood_sub_ge_perturbation`,
  `Papers.arxiv_2504_06364.integrable_multiTrajLogLikelihood`,
  `Papers.arxiv_2504_06364.integral_martingale_perturbation_eq_zero`,
  `Papers.arxiv_2504_06364.integral_quadratic_perturbation_eq`,
  `Papers.arxiv_2504_06364.integral_quadratic_perturbation_ge`,
  `Papers.arxiv_2504_06364.expectedMultiTrajLogLikelihood_sub_ge`,
  `Papers.arxiv_2504_06364.isMaxOn_expectedMultiTrajLogLikelihood`,
  `Papers.arxiv_2504_06364.isLocalMaxOn_expectedMultiTrajLogLikelihood`,
  `Papers.arxiv_2504_06364.isMaxOn_expectedMultiTrajLogLikelihood_subset`,
  `Papers.arxiv_2504_06364.isLocalMaxOn_expectedMultiTrajLogLikelihood_subset`,
  `Papers.arxiv_2504_06364.expectedMultiTrajLogLikelihood_lt_of_perturbation_pos`,
  `Papers.arxiv_2504_06364.kernelIdentifiability_nontrivial_witness`.

## Source correspondence

- `final.tex` (`arXiv:2504.06364v2`):
  - Section 4.2.2 (Eqs. (11)–(13), lines 641–730).

## Formalization Notes

None.
-/

public section
noncomputable section
open Filter Finset Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_06364

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable f μ := (integrable_const B).mono' hf.aestronglyMeasurable
  (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hB x))
private lemma norm_integral_le_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    ‖∫ x, f x ∂μ‖ ≤ B * μ.real Set.univ := by
  calc ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm f
    _ ≤ ∫ _, B ∂μ := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const B) (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hB x))
    _ = B * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
private lemma mul_real_le_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Integrable f μ) (hnn : ∀ x, 0 ≤ f x) {S : Set α}
    (hS : MeasurableSet S) {c : ℝ} (hc : ∀ x ∈ S, c ≤ f x) : c * μ.real S ≤ ∫ x, f x ∂μ := by
  calc c * μ.real S = ∫ _ in S, c ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in S, f x ∂μ := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
        hf.integrableOn hS hc
    _ ≤ ∫ x, f x ∂μ := setIntegral_le_integral hf (Eventually.of_forall hnn)
/-! ### 1. Trajectory Intensity, Kernel Perturbation, and Multi-Trajectory Log-Likelihood -/
section Defs
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {M : ℕ} {Ω : Type*}
  [MeasurableSpace Ω]
/-- Trajectory intensity $\lambda[k](x) = \mu(x) + \int_{\{t < t(x)\}} k(x', x)\,d\mathbb{N}$. -/
def trajKernelIntensity (timeOf : X → ℝ) (μ : C(X, ℝ)) (N : Measure X) (k : C(X × X, ℝ))
    (x : X) : ℝ := μ x + ∫ x' in {x' : X | timeOf x' < timeOf x}, k (x', x) ∂N
/-- Definitional expansion of `trajKernelIntensity`. -/
theorem trajKernelIntensity_def (timeOf : X → ℝ) (μ : C(X, ℝ)) (N : Measure X) (k : C(X × X, ℝ))
    (x : X) : trajKernelIntensity timeOf μ N k x =
      μ x + ∫ x' in {x' : X | timeOf x' < timeOf x}, k (x', x) ∂N := by rfl
/-- Pointwise evaluation of `trajKernelIntensity`. -/
@[simp, grind =] theorem trajKernelIntensity_apply (timeOf : X → ℝ) (μ : C(X, ℝ)) (N : Measure X)
    (k : C(X × X, ℝ)) (x : X) : trajKernelIntensity timeOf μ N k x =
      μ x + ∫ x' in {x' : X | timeOf x' < timeOf x}, k (x', x) ∂N := by rfl
/-- Causal intensity perturbation (Eq. (13)). -/
def deltaLambda (timeOf : X → ℝ) (N : Measure X) (δk : C(X × X, ℝ)) (x : X) : ℝ :=
  ∫ x' in {x' : X | timeOf x' < timeOf x}, δk (x', x) ∂N
/-- Definitional expansion of `deltaLambda`. -/
theorem deltaLambda_def (timeOf : X → ℝ) (N : Measure X) (δk : C(X × X, ℝ)) (x : X) :
    deltaLambda timeOf N δk x = ∫ x' in {x' : X | timeOf x' < timeOf x}, δk (x', x) ∂N := by rfl
/-- Pointwise evaluation of `deltaLambda`. -/
@[simp, grind =] theorem deltaLambda_apply (timeOf : X → ℝ) (N : Measure X) (δk : C(X × X, ℝ))
    (x : X) : deltaLambda timeOf N δk x =
      ∫ x' in {x' : X | timeOf x' < timeOf x}, δk (x', x) ∂N := by rfl
/-- Strict causality (`IsCausalProcess`) of `deltaLambda`. -/
theorem isCausalProcess_deltaLambda {Ω' : Type*} (timeOf : X → ℝ) (N : Ω' → Measure X)
    (δk : C(X × X, ℝ)) : IsCausalProcess timeOf N (fun ω x ↦ deltaLambda timeOf (N ω) δk x) :=
  isCausalProcess_iff.2 fun _ _ _ hr ↦ by rw [deltaLambda_def, deltaLambda_def, hr]
/-- Strict causality (`IsCausalProcess`) of `trajKernelIntensity`. -/
theorem isCausalProcess_trajKernelIntensity {Ω' : Type*} (timeOf : X → ℝ) (μ : C(X, ℝ))
    (N : Ω' → Measure X) (k : C(X × X, ℝ)) :
    IsCausalProcess timeOf N (fun ω x ↦ trajKernelIntensity timeOf μ (N ω) k x) :=
  isCausalProcess_iff.2 fun ω₁ ω₂ x hr ↦ congrArg (μ x + ·)
    ((isCausalProcess_iff.1 (isCausalProcess_deltaLambda timeOf N k)) ω₁ ω₂ x hr)
/-- Variational multi-trajectory log-likelihood objective (Eq. (11)). -/
def multiTrajLogLikelihood (timeOf : X → ℝ) (ν : Measure X) (μ : C(X, ℝ)) (N : Fin M → Measure X)
    (k : C(X × X, ℝ)) : ℝ := (M : ℝ)⁻¹ * ∑ j : Fin M,
  ((∫ x, Real.log (trajKernelIntensity timeOf μ (N j) k x) ∂(N j)) -
    ∫ x, trajKernelIntensity timeOf μ (N j) k x ∂ν)
/-- Definitional expansion of `multiTrajLogLikelihood`. -/
theorem multiTrajLogLikelihood_def (timeOf : X → ℝ) (ν : Measure X) (μ : C(X, ℝ))
    (N : Fin M → Measure X) (k : C(X × X, ℝ)) : multiTrajLogLikelihood timeOf ν μ N k =
      (M : ℝ)⁻¹ * ∑ j : Fin M, ((∫ x, Real.log (trajKernelIntensity timeOf μ (N j) k x) ∂(N j)) -
        ∫ x, trajKernelIntensity timeOf μ (N j) k x ∂ν) := by rfl
/-- Evaluation of `multiTrajLogLikelihood`. -/
@[simp, grind =] theorem multiTrajLogLikelihood_apply (timeOf : X → ℝ) (ν : Measure X)
    (μ : C(X, ℝ)) (N : Fin M → Measure X) (k : C(X × X, ℝ)) :
    multiTrajLogLikelihood timeOf ν μ N k = (M : ℝ)⁻¹ * ∑ j : Fin M,
      ((∫ x, Real.log (trajKernelIntensity timeOf μ (N j) k x) ∂(N j)) -
        ∫ x, trajKernelIntensity timeOf μ (N j) k x ∂ν) := by rfl
/-- Expected multi-trajectory log-likelihood $\mathbb{E}[\ell[k]]$ under sample measure `P`. -/
def expectedMultiTrajLogLikelihood (P : Measure Ω) (timeOf : X → ℝ) (ν : Measure X) (μ : C(X, ℝ))
    (N : Fin M → Ω → Measure X) (k : C(X × X, ℝ)) : ℝ :=
  ∫ ω, multiTrajLogLikelihood timeOf ν μ (fun j ↦ N j ω) k ∂P
/-- Definitional expansion of `expectedMultiTrajLogLikelihood`. -/
theorem expectedMultiTrajLogLikelihood_def (P : Measure Ω) (timeOf : X → ℝ) (ν : Measure X)
    (μ : C(X, ℝ)) (N : Fin M → Ω → Measure X) (k : C(X × X, ℝ)) :
    expectedMultiTrajLogLikelihood P timeOf ν μ N k =
      ∫ ω, multiTrajLogLikelihood timeOf ν μ (fun j ↦ N j ω) k ∂P := by rfl
/-- Evaluation of `expectedMultiTrajLogLikelihood`. -/
@[simp, grind =] theorem expectedMultiTrajLogLikelihood_apply (P : Measure Ω) (timeOf : X → ℝ)
    (ν : Measure X) (μ : C(X, ℝ)) (N : Fin M → Ω → Measure X) (k : C(X × X, ℝ)) :
    expectedMultiTrajLogLikelihood P timeOf ν μ N k =
      ∫ ω, multiTrajLogLikelihood timeOf ν μ (fun j ↦ N j ω) k ∂P := by rfl
end Defs
section MeasurabilityAndSub
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
/-- Exact linearity of trajectory intensity differences (Eq. (13)). -/
theorem trajKernelIntensity_sub_eq_deltaLambda [CompactSpace X] (timeOf : X → ℝ) (μ : C(X, ℝ))
    (N : Measure X) [IsFiniteMeasure N] (kTilde kStar : C(X × X, ℝ)) (x : X) :
    trajKernelIntensity timeOf μ N kTilde x - trajKernelIntensity timeOf μ N kStar x =
      deltaLambda timeOf N (kTilde - kStar) x := by
  have hint : ∀ k : C(X × X, ℝ), Integrable (fun x' : X ↦ k (x', x)) N := fun k ↦
    (integrable_const ‖k‖).mono'
      (k.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun x' ↦ k.norm_coe_le_norm (x', x))
  rw [trajKernelIntensity_def, trajKernelIntensity_def, deltaLambda_def, add_sub_add_left_eq_sub,
    ← integral_sub (hint kTilde).integrableOn (hint kStar).integrableOn]; rfl
/-- Joint measurability of `(ω, x) ↦ deltaLambda timeOf (N ω) δk x` on `Ω × X`. -/
theorem measurable_uncurry_deltaLambda [SecondCountableTopology X] {Ω : Type*} [MeasurableSpace Ω]
    {timeOf : X → ℝ} (htime : Measurable timeOf) {N : Ω → Measure X} (hN : Measurable N)
    [∀ ω, IsFiniteMeasure (N ω)] (δk : C(X × X, ℝ)) :
    Measurable (uncurry fun ω x ↦ deltaLambda timeOf (N ω) δk x) := by
  let κ := (Kernel.mk (fun p : Ω × X ↦ N p.1) (hN.comp measurable_fst))
  let f : (Ω × X) → X → ℝ :=
    fun p x' ↦ {y : X | timeOf y < timeOf p.2}.indicator (fun y ↦ δk (y, p.2)) x'
  have hf : Measurable (uncurry f) := (δk.continuous.measurable.comp
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator
      (measurableSet_lt (htime.comp measurable_snd) (htime.comp (measurable_snd.comp
        measurable_fst)))
  have hm : Measurable (fun p : Ω × X ↦ (1 + N p.1 Set.univ).toReal) :=
    (measurable_const.add ((Measure.measurable_coe .univ).comp
      (hN.comp measurable_fst))).ennreal_toReal
  have heq : (uncurry fun ω x ↦ deltaLambda timeOf (N ω) δk x) =
      fun p : Ω × X ↦ (1 + N p.1 Set.univ).toReal • ∫ x', f p x' ∂(κ.normalize p) := by
    ext ⟨ω, x⟩; rw [uncurry_apply_pair, deltaLambda_def,
      ← integral_indicator (measurableSet_lt htime measurable_const)]
    exact κ.integral_eq_smul_normalize (show (κ (ω, x)) Set.univ ≠ ∞ from measure_ne_top (N ω) _)
      (f (ω, x))
  exact heq ▸ (hm.stronglyMeasurable.smul
    (hf.stronglyMeasurable.integral_kernel_prod_right (κ := κ.normalize))).measurable
/-- Joint measurability of `(ω, x) ↦ trajKernelIntensity timeOf μ (N ω) k x` on `Ω × X`. -/
theorem measurable_uncurry_trajKernelIntensity [SecondCountableTopology X] {Ω : Type*}
    [MeasurableSpace Ω] {timeOf : X → ℝ} (htime : Measurable timeOf) (μ : C(X, ℝ))
    {N : Ω → Measure X} (hN : Measurable N) [∀ ω, IsFiniteMeasure (N ω)] (k : C(X × X, ℝ)) :
    Measurable (uncurry fun ω x ↦ trajKernelIntensity timeOf μ (N ω) k x) :=
  (μ.continuous.measurable.comp measurable_snd).add (measurable_uncurry_deltaLambda htime hN k)
private lemma measurable_dLam [SecondCountableTopology X] {timeOf : X → ℝ}
    (htime : Measurable timeOf) (N : Measure X) [IsFiniteMeasure N] (δk : C(X × X, ℝ)) :
    Measurable (deltaLambda timeOf N δk) :=
  (measurable_uncurry_deltaLambda (Ω := Unit) htime (N := fun _ ↦ N) measurable_const δk).comp
    ((measurable_const (a := ())).prodMk measurable_id)
private lemma measurable_trajInt [SecondCountableTopology X] {timeOf : X → ℝ}
    (htime : Measurable timeOf) (μ : C(X, ℝ)) (N : Measure X) [IsFiniteMeasure N]
    (k : C(X × X, ℝ)) : Measurable (trajKernelIntensity timeOf μ N k) :=
  μ.continuous.measurable.add (measurable_dLam htime N k)
end MeasurabilityAndSub
/-! ### 2. Assumption 1 and Uniform Boundedness in $C^0$ -/
section Assumptions
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] {M : ℕ} {Ω : Type*}
  [MeasurableSpace Ω]
/-- **Assumption 1**: **(A1)** `Bornology.IsBounded Kbar`,
$k^* \in \overline{\mathcal{K}}$; **(A2)** $0 < c_1, c_2$, a.s. $c_1 \le \lambda_j[k] \le c_2$. -/
structure AssumptionB1B2 (P : Measure Ω) (timeOf : X → ℝ) (μ : C(X, ℝ))
    (N : Fin M → Ω → Measure X) (Kbar : Set C(X × X, ℝ)) (kStar : C(X × X, ℝ))
    (c₁ c₂ : ℝ) : Prop where
  /-- **(A1)** Uniform boundedness of $\overline{\mathcal{K}}$ in $C^0$. -/
  isBounded_Kbar : Bornology.IsBounded Kbar
  /-- **(A1)** Membership of the true kernel $k^* \in \overline{\mathcal{K}}$. -/
  kStar_mem : kStar ∈ Kbar
  /-- **(A2)** Strict positivity of the lower intensity bound $c_1 > 0$. -/
  c₁_pos : 0 < c₁
  /-- **(A2)** Strict positivity of the upper intensity bound $c_2 > 0$. -/
  c₂_pos : 0 < c₂
  /-- **(A2)** Almost-sure uniform intensity bounds $c_1 \le \lambda_j[k](x) \le c_2$. -/
  ae_intensity_bounds : ∀ k ∈ Kbar, ∀ j : Fin M, ∀ᵐ ω ∂P, ∀ x : X,
    c₁ ≤ trajKernelIntensity timeOf μ (N j ω) k x ∧ trajKernelIntensity timeOf μ (N j ω) k x ≤ c₂
/-- Definitional characterization of `AssumptionB1B2`. -/
theorem assumptionB1B2_def (P : Measure Ω) (timeOf : X → ℝ) (μ : C(X, ℝ))
    (N : Fin M → Ω → Measure X) (Kbar : Set C(X × X, ℝ)) (kStar : C(X × X, ℝ)) (c₁ c₂ : ℝ) :
    AssumptionB1B2 P timeOf μ N Kbar kStar c₁ c₂ ↔ Bornology.IsBounded Kbar ∧ kStar ∈ Kbar ∧
      0 < c₁ ∧ 0 < c₂ ∧ (∀ k ∈ Kbar, ∀ j : Fin M, ∀ᵐ ω ∂P, ∀ x : X,
        c₁ ≤ trajKernelIntensity timeOf μ (N j ω) k x ∧
          trajKernelIntensity timeOf μ (N j ω) k x ≤ c₂) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩
/-- Equivalence characterization of `AssumptionB1B2`. -/
theorem assumptionB1B2_iff {P : Measure Ω} {timeOf : X → ℝ} {μ : C(X, ℝ)}
    {N : Fin M → Ω → Measure X} {Kbar : Set C(X × X, ℝ)} {kStar : C(X × X, ℝ)} {c₁ c₂ : ℝ} :
    AssumptionB1B2 P timeOf μ N Kbar kStar c₁ c₂ ↔ Bornology.IsBounded Kbar ∧ kStar ∈ Kbar ∧
      0 < c₁ ∧ 0 < c₂ ∧ (∀ k ∈ Kbar, ∀ j : Fin M, ∀ᵐ ω ∂P, ∀ x : X,
        c₁ ≤ trajKernelIntensity timeOf μ (N j ω) k x ∧
          trajKernelIntensity timeOf μ (N j ω) k x ≤ c₂) :=
  assumptionB1B2_def P timeOf μ N Kbar kStar c₁ c₂
end Assumptions
/-- Metric boundedness (`Bornology.IsBounded`) in $C^0(\mathcal{X} \times \mathcal{X})$ on compact
$\mathcal{X}$ is equivalent to a uniform pointwise sup-bound across `Kbar`. -/
theorem isBounded_iff_exists_uniform_bound {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (Kbar : Set C(X × X, ℝ)) :
    Bornology.IsBounded Kbar ↔ ∃ B : ℝ, ∀ k ∈ Kbar, ∀ p : X × X, |k p| ≤ B := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨B, fun k hk p ↦ ?_⟩, fun ⟨B, hB⟩ ↦ ⟨max B 0, fun k hk ↦ ?_⟩⟩
  · exact (Real.norm_eq_abs (k p)).symm.le.trans ((k.norm_coe_le_norm p).trans (hB k hk))
  · exact (k.norm_le (le_max_right B 0)).2 fun p ↦
      (Real.norm_eq_abs _).trans_le ((hB k hk p).trans (le_max_left B 0))
/-! ### 3. Lemma 4.1: Local Perturbation of Log-Likelihood -/
private lemma log_sub_ge_quad {c₁ c₂ a b : ℝ} (hc₁ : 0 < c₁) (ha : a ∈ Set.Icc c₁ c₂)
    (hb : b ∈ Set.Icc c₁ c₂) : -(b - a) / a + (b - a) ^ 2 / (2 * c₂ ^ 2) ≤
      Real.log a - Real.log b := by
  have ha_pos := lt_of_lt_of_le hc₁ ha.1; have hc₂_pos := lt_of_lt_of_le ha_pos ha.2
  let g : ℝ → ℝ := fun x ↦ Real.log a - Real.log x + (x - a) / a - (x - a) ^ 2 / (2 * c₂ ^ 2)
  suffices hgb : 0 ≤ g b by dsimp only [g] at hgb; rw [neg_div]; linarith
  have hg_d : ∀ x > 0, HasDerivAt g ((x - a) * (c₂ ^ 2 - a * x) / (a * x * c₂ ^ 2)) x := by
    intro x hx; convert (((hasDerivAt_const x (Real.log a)).sub (Real.hasDerivAt_log hx.ne')).add
      (((hasDerivAt_id x).sub (hasDerivAt_const x a)).div_const a)).sub
      ((((hasDerivAt_id x).sub (hasDerivAt_const x a)).pow 2).div_const (2 * c₂ ^ 2)) using 1
    · ext y; rfl
    · have := ha_pos.ne'; have := hx.ne'; have := hc₂_pos.ne'
      simp only [Pi.sub_apply, id_eq]; field_simp; ring
  have hg_c : ContinuousOn g (Set.Icc c₁ c₂) := fun x hx ↦
    (hg_d x (lt_of_lt_of_le hc₁ hx.1)).continuousAt.continuousWithinAt
  have hga : g a = 0 := by simp [g]
  rcases le_total b a with hba | hab
  · refine hga ▸ antitoneOn_of_deriv_nonpos (convex_Icc c₁ a)
      (hg_c.mono (Set.Icc_subset_Icc_right ha.2))
      (fun x hx ↦ (hg_d x (lt_of_lt_of_le hc₁ (interior_subset hx).1)).differentiableAt
        |>.differentiableWithinAt) (fun x hx ↦ ?_) ⟨hb.1, hba⟩ ⟨ha.1, le_rfl⟩ hba
    have hxI := interior_subset hx; have hxp := lt_of_lt_of_le hc₁ hxI.1
    rw [(hg_d x hxp).deriv]; exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 hxI.2) (sub_nonneg.2 (by nlinarith [ha.2, hxI.2, ha_pos.le, hxp.le])))
      (by positivity)
  · refine hga ▸ monotoneOn_of_deriv_nonneg (convex_Icc a c₂)
      (hg_c.mono (Set.Icc_subset_Icc_left ha.1))
      (fun x hx ↦ (hg_d x (lt_of_lt_of_le ha_pos (interior_subset hx).1)).differentiableAt
        |>.differentiableWithinAt) (fun x hx ↦ ?_) ⟨le_rfl, ha.2⟩ ⟨hab, hb.2⟩ hab
    have hxI := interior_subset hx; have hxp := lt_of_lt_of_le ha_pos hxI.1
    rw [(hg_d x hxp).deriv]; exact div_nonneg (mul_nonneg (sub_nonneg.2 hxI.1)
      (sub_nonneg.2 (by nlinarith [ha.2, hxI.2, ha_pos.le, hxp.le]))) (by positivity)
private lemma abs_log_le_max {c₁ c₂ y : ℝ} (hc₁ : 0 < c₁) (hy : c₁ ≤ y ∧ y ≤ c₂) :
    |Real.log y| ≤ max |Real.log c₁| |Real.log c₂| :=
  abs_le.2 ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans
    (Real.log_le_log hc₁ hy.1)), (Real.log_le_log (lt_of_lt_of_le hc₁ hy.1) hy.2).trans
      ((le_abs_self _).trans (le_max_right _ _))⟩
private lemma ratio_sq_bounds {c₁ c₂ a b : ℝ} (hc₁ : 0 < c₁) (ha : c₁ ≤ a ∧ a ≤ c₂)
    (hb : c₁ ≤ b ∧ b ≤ c₂) : |(b - a) / a| ≤ |c₂ - c₁| / c₁ ∧ |(b - a) ^ 2| ≤ (c₂ - c₁) ^ 2 := by
  have ha_pos := lt_of_lt_of_le hc₁ ha.1
  refine ⟨?_, by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [ha.1, ha.2, hb.1, hb.2]⟩
  rw [abs_div, abs_of_pos ha_pos, div_le_iff₀ ha_pos]
  have hd : |b - a| ≤ |c₂ - c₁| := abs_le.2 ⟨by linarith [hb.1, ha.2, le_abs_self (c₂ - c₁)],
    by linarith [hb.2, ha.1, le_abs_self (c₂ - c₁)]⟩
  exact hd.trans ((div_mul_cancel₀ |c₂ - c₁| hc₁.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left ha.1 (div_nonneg (abs_nonneg _) hc₁.le)))
section PerturbationLemma
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {timeOf : X → ℝ} {Kbar : Set C(X × X, ℝ)} {kStar kTilde : C(X × X, ℝ)} {c₁ c₂ : ℝ}
/-- **Lemma 4.1, deterministic trajectory form** (Eq. (12)). -/
theorem multiTrajLogLikelihood_sub_ge_perturbation (htime : Measurable timeOf)
    (ν : Measure X) [IsFiniteMeasure ν] (μ : C(X, ℝ)) (N : Fin M → Measure X)
    [∀ j, IsFiniteMeasure (N j)] (kStar kTilde : C(X × X, ℝ)) (hc₁ : 0 < c₁)
    (hkStar : ∀ j : Fin M, ∀ x : X, c₁ ≤ trajKernelIntensity timeOf μ (N j) kStar x ∧
      trajKernelIntensity timeOf μ (N j) kStar x ≤ c₂)
    (hkTilde : ∀ j : Fin M, ∀ x : X, c₁ ≤ trajKernelIntensity timeOf μ (N j) kTilde x ∧
      trajKernelIntensity timeOf μ (N j) kTilde x ≤ c₂) :
    multiTrajLogLikelihood timeOf ν μ N kStar - multiTrajLogLikelihood timeOf ν μ N kTilde ≥
      (M : ℝ)⁻¹ * (-(∑ j : Fin M, ((∫ x, deltaLambda timeOf (N j) (kTilde - kStar) x /
          trajKernelIntensity timeOf μ (N j) kStar x ∂(N j)) -
        ∫ x, deltaLambda timeOf (N j) (kTilde - kStar) x ∂ν)) + (1 / (2 * c₂ ^ 2)) *
          ∑ j : Fin M, ∫ x, (deltaLambda timeOf (N j) (kTilde - kStar) x) ^ 2 ∂(N j)) := by
  rw [multiTrajLogLikelihood_def, multiTrajLogLikelihood_def, ← mul_sub, ← sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg M))
  rw [← sum_neg_distrib, mul_sum, ← sum_add_distrib]; refine sum_le_sum fun j _ ↦ ?_
  let f := trajKernelIntensity timeOf μ (N j); let mf := measurable_trajInt htime μ (N j)
  let lS := f kStar; let lT := f kTilde; let dL := deltaLambda timeOf (N j) (kTilde - kStar)
  have hlSm := mf kStar; have hlTm := mf kTilde
  have hdLm := measurable_dLam htime (N j) (kTilde - kStar)
  have hd_eq : ∀ x, dL x = lT x - lS x := fun x ↦
    (trajKernelIntensity_sub_eq_deltaLambda timeOf μ (N j) kTilde kStar x).symm
  have hlogS : Integrable (fun x ↦ Real.log (lS x)) (N j) :=
    integrable_of_abs_le hlSm.log fun x ↦ abs_log_le_max hc₁ (hkStar j x)
  have hlogT : Integrable (fun x ↦ Real.log (lT x)) (N j) :=
    integrable_of_abs_le hlTm.log fun x ↦ abs_log_le_max hc₁ (hkTilde j x)
  have hSν : Integrable lS ν := integrable_of_abs_le hlSm fun x ↦
    (abs_of_pos (lt_of_lt_of_le hc₁ (hkStar j x).1)).trans_le (hkStar j x).2
  have hTν : Integrable lT ν := integrable_of_abs_le hlTm fun x ↦
    (abs_of_pos (lt_of_lt_of_le hc₁ (hkTilde j x).1)).trans_le (hkTilde j x).2
  have hrat : Integrable (fun x ↦ dL x / lS x) (N j) := integrable_of_abs_le (hdLm.div hlSm)
    fun x ↦ hd_eq x ▸ (ratio_sq_bounds hc₁ (hkStar j x) (hkTilde j x)).1
  have hsq : Integrable (fun x ↦ (dL x) ^ 2) (N j) := integrable_of_abs_le (hdLm.pow_const 2)
    fun x ↦ hd_eq x ▸ (ratio_sq_bounds hc₁ (hkStar j x) (hkTilde j x)).2
  have hlog_int : (1 / (2 * c₂ ^ 2)) * (∫ x, (dL x) ^ 2 ∂(N j)) - ∫ x, dL x / lS x ∂(N j) ≤
      (∫ x, Real.log (lS x) ∂(N j)) - ∫ x, Real.log (lT x) ∂(N j) := by
    rw [← integral_const_mul, ← integral_sub (hsq.const_mul _) hrat, ← integral_sub hlogS hlogT]
    refine integral_mono ((hsq.const_mul _).sub hrat) (hlogS.sub hlogT) fun x ↦ ?_
    have hpt := log_sub_ge_quad hc₁ (hkStar j x) (hkTilde j x); dsimp only; rw [hd_eq x]
    rw [neg_div] at hpt; linarith [show 1 / (2 * c₂ ^ 2) * (lT x - lS x) ^ 2 -
      (lT x - lS x) / lS x = -((lT x - lS x) / lS x) + (lT x - lS x) ^ 2 / (2 * c₂ ^ 2) by ring]
  have hν_eq : ∫ x, dL x ∂ν = (∫ x, lT x ∂ν) - ∫ x, lS x ∂ν := by
    rw [show dL = fun x ↦ lT x - lS x from funext hd_eq, integral_sub hTν hSν]
  change -((∫ x, dL x / lS x ∂(N j)) - ∫ x, dL x ∂ν) + (1 / (2 * c₂ ^ 2)) *
      ∫ x, (dL x) ^ 2 ∂(N j) ≤ ((∫ x, Real.log (lS x) ∂(N j)) - ∫ x, lS x ∂ν) -
      ((∫ x, Real.log (lT x) ∂(N j)) - ∫ x, lT x ∂ν)
  linarith [hlog_int, hν_eq]
/-- **Lemma 4.1 (Eq. (12))**: almost-sure perturbation bound
for $\ell[k^*] - \ell[\tilde{k}]$ under `AssumptionB1B2`. -/
theorem ae_multiTrajLogLikelihood_sub_ge_perturbation (htime : Measurable timeOf) (ν : Measure X)
    [IsFiniteMeasure ν] (μ : C(X, ℝ)) (N : Fin M → Ω → Measure X) [∀ j ω, IsFiniteMeasure (N j ω)]
    (hAssump : AssumptionB1B2 P timeOf μ N Kbar kStar c₁ c₂) (hkTilde : kTilde ∈ Kbar) :
    ∀ᵐ ω ∂P, multiTrajLogLikelihood timeOf ν μ (fun j ↦ N j ω) kStar -
        multiTrajLogLikelihood timeOf ν μ (fun j ↦ N j ω) kTilde ≥
      (M : ℝ)⁻¹ * (-(∑ j : Fin M, ((∫ x, deltaLambda timeOf (N j ω) (kTilde - kStar) x /
          trajKernelIntensity timeOf μ (N j ω) kStar x ∂(N j ω)) -
        ∫ x, deltaLambda timeOf (N j ω) (kTilde - kStar) x ∂ν)) + (1 / (2 * c₂ ^ 2)) *
          ∑ j : Fin M, ∫ x, (deltaLambda timeOf (N j ω) (kTilde - kStar) x) ^ 2 ∂(N j ω)) := by
  filter_upwards [eventually_all.2 fun j ↦ hAssump.ae_intensity_bounds kStar hAssump.kStar_mem j,
    eventually_all.2 fun j ↦ hAssump.ae_intensity_bounds kTilde hkTilde j] with ω hωS hωT
  exact multiTrajLogLikelihood_sub_ge_perturbation htime ν μ (fun j ↦ N j ω) kStar kTilde
    hAssump.c₁_pos hωS hωT
end PerturbationLemma
/-! ### 4. Expectation Decomposition and Theorem 2 (Kernel Identifiability) -/
section IdentifiabilityTheorem
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {timeOf : X → ℝ} {ν : Measure X} [IsFiniteMeasure ν] {μ : C(X, ℝ)}
  {N : Fin M → Ω → Measure X} [∀ j ω, IsFiniteMeasure (N j ω)] {Kbar : Set C(X × X, ℝ)}
  {kStar kTilde k : C(X × X, ℝ)} {c₁ c₂ : ℝ}
private abbrev HasTrueCI (timeOf : X → ℝ) (ν : Measure X) (P : Measure Ω) (μ : C(X, ℝ))
    (N : Fin M → Ω → Measure X) (kStar : C(X × X, ℝ)) : Prop :=
  ∀ j : Fin M, HasCausalConditionalIntensity timeOf ν P (N j)
    (fun ω x ↦ trajKernelIntensity timeOf μ (N j ω) kStar x)
private lemma causal_pert_integral_eq (htime : Measurable timeOf)
    (hAssump : AssumptionB1B2 P timeOf μ N Kbar kStar c₁ c₂)
    (hTrue : HasTrueCI timeOf ν P μ N kStar) (kTilde : C(X × X, ℝ)) (j : Fin M) {Φ : ℝ → ℝ → ℝ}
    (hΦ : Measurable (uncurry Φ)) {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ᵐ ω ∂P, ∀ x, |Φ (deltaLambda timeOf (N j ω) (kTilde - kStar) x)
      (trajKernelIntensity timeOf μ (N j ω) kStar x)| ≤ B) :
    let g := fun ω x ↦ Φ (deltaLambda timeOf (N j ω) (kTilde - kStar) x)
      (trajKernelIntensity timeOf μ (N j ω) kStar x)
    Integrable (fun ω ↦ ∫ x, g ω x ∂(N j ω)) P ∧
      Integrable (fun ω ↦ ∫ x, g ω x * trajKernelIntensity timeOf μ (N j ω) kStar x ∂ν) P ∧
      (∫ ω, (∫ x, g ω x ∂(N j ω)) ∂P) =
        ∫ ω, (∫ x, g ω x * trajKernelIntensity timeOf μ (N j ω) kStar x ∂ν) ∂P := by
  intro g; have hNj_m := (hasCausalConditionalIntensity_iff.1 (hTrue j)).1
  have hg_meas : Measurable (uncurry g) := hΦ.comp
    ((measurable_uncurry_deltaLambda htime hNj_m (kTilde - kStar)).prodMk
      (measurable_uncurry_trajKernelIntensity htime μ hNj_m kStar))
  have hg_causal : IsCausalProcess timeOf (N j) g := isCausalProcess_iff.2 fun ω₁ ω₂ x hr ↦ by
    dsimp only [g]; rw [(isCausalProcess_iff.1 (isCausalProcess_deltaLambda timeOf (N j)
      (kTilde - kStar))) ω₁ ω₂ x hr, (isCausalProcess_iff.1 (isCausalProcess_trajKernelIntensity
        timeOf μ (N j) kStar)) ω₁ ω₂ x hr]
  obtain ⟨_, h1, h2, h3⟩ := (hTrue j).integral_eq hg_meas hg_causal hB hbd
    ((hAssump.ae_intensity_bounds kStar hAssump.kStar_mem j).mono fun _ h x ↦ (h x).2)
  exact ⟨h1, h2, h3⟩
/-- `multiTrajLogLikelihood` is `P`-integrable for every $k \in \overline{\mathcal{K}}$. -/
theorem integrable_multiTrajLogLikelihood (htime : Measurable timeOf)
    (hAssump : AssumptionB1B2 P timeOf μ N Kbar kStar c₁ c₂)
    (hTrue : ∀ j : Fin M, HasCausalConditionalIntensity timeOf ν P (N j)
      (fun ω x ↦ trajKernelIntensity timeOf μ (N j ω) kStar x)) (hk : k ∈ Kbar) :
    Integrable (fun ω ↦ multiTrajLogLikelihood timeOf ν μ (fun j ↦ N j ω) k) P := by
  simp_rw [multiTrajLogLikelihood_def]
  refine (integrable_finsetSum univ fun j _ ↦ ?_).const_mul _
  have hNj_m : Measurable (N j) := (hasCausalConditionalIntensity_iff.1 (hTrue j)).1
  have hlam_m := measurable_uncurry_trajKernelIntensity htime μ hNj_m k
  have hae_k := hAssump.ae_intensity_bounds k hk j
  have hae_fin := ((hTrue j).ae_univ_lt_top ((hAssump.ae_intensity_bounds kStar
    hAssump.kStar_mem j).mono fun _ h x ↦ (h x).2)).mono fun _ ↦ ne_of_lt
  have hmass_int : Integrable (fun ω ↦ (N j ω).real Set.univ) P := by
    simpa [integral_const] using (causal_pert_integral_eq htime hAssump hTrue kStar j
      (Φ := fun _ _ ↦ 1) measurable_const zero_le_one (.of_forall fun _ _ ↦ by norm_num)).1
  refine Integrable.sub ((hmass_int.const_mul (max |Real.log c₁| |Real.log c₂|)).mono'
    (hlam_m.log.stronglyMeasurable.aestronglyMeasurable_integral_measure (ν := P) hNj_m hae_fin)
    (hae_k.mono fun ω hω ↦ norm_integral_le_mul (N j ω) fun x ↦
      abs_log_le_max hAssump.c₁_pos (hω x)))
    ((integrable_const (c₂ * ν.real Set.univ)).mono'
      hlam_m.stronglyMeasurable.integral_prod_right.aestronglyMeasurable (hae_k.mono fun _ hω ↦
        norm_integral_le_mul ν fun x ↦
          (abs_of_pos (lt_of_lt_of_le hAssump.c₁_pos (hω x).1)).trans_le (hω x).2))
private def martTerm (timeOf : X → ℝ) (ν : Measure X) (μ : C(X, ℝ)) (N : Measure X)
    (kStar kTilde : C(X × X, ℝ)) : ℝ :=
  (∫ x, deltaLambda timeOf N (kTilde - kStar) x / trajKernelIntensity timeOf μ N kStar x ∂N) -
    ∫ x, deltaLambda timeOf N (kTilde - kStar) x ∂ν
private lemma mart_pert_props (htime : Measurable timeOf)
    (hAssump : AssumptionB1B2 P timeOf μ N Kbar kStar c₁ c₂)
    (hTrue : HasTrueCI timeOf ν P μ N kStar) (hkTilde : kTilde ∈ Kbar) (j : Fin M) :
    Integrable (fun ω ↦ martTerm timeOf ν μ (N j ω) kStar kTilde) P ∧
      (∫ ω, martTerm timeOf ν μ (N j ω) kStar kTilde ∂P) = 0 := by
  let hB := hAssump.ae_intensity_bounds
  have haeS := hB kStar hAssump.kStar_mem j; have haeT := hB kTilde hkTilde j
  obtain ⟨hIntN, hIntProd, hEq⟩ := causal_pert_integral_eq htime hAssump hTrue kTilde j
    (Φ := fun a b ↦ a / b) (measurable_fst.div measurable_snd)
    (div_nonneg (abs_nonneg _) hAssump.c₁_pos.le) (by
      filter_upwards [haeS, haeT] with ω hωS hωT x
      rw [← trajKernelIntensity_sub_eq_deltaLambda timeOf μ (N j ω) kTilde kStar x]
      exact (ratio_sq_bounds hAssump.c₁_pos (hωS x) (hωT x)).1)
  let dL := fun ω x ↦ deltaLambda timeOf (N j ω) (kTilde - kStar) x
  let lS := fun ω x ↦ trajKernelIntensity timeOf μ (N j ω) kStar x
  have hae_congr : (fun ω ↦ ∫ x, dL ω x / lS ω x * lS ω x ∂ν) =ᵐ[P] fun ω ↦ ∫ x, dL ω x ∂ν := by
    filter_upwards [haeS] with ω hωS; exact integral_congr_ae (Eventually.of_forall fun x ↦
      div_mul_cancel₀ _ (lt_of_lt_of_le hAssump.c₁_pos (hωS x).1).ne')
  have hIntν := hIntProd.congr hae_congr; refine ⟨hIntN.sub hIntν, ?_⟩; dsimp only [martTerm]
  rw [integral_sub hIntN hIntν, ← integral_congr_ae hae_congr, hEq, sub_self]
/-- **Martingale perturbation zero-expectation identity** (`final.tex` line 713). -/
theorem integral_martingale_perturbation_eq_zero (htime : Measurable timeOf)
    (hAssump : AssumptionB1B2 P timeOf μ N Kbar kStar c₁ c₂)
    (hTrue : ∀ j : Fin M, HasCausalConditionalIntensity timeOf ν P (N j)
      (fun ω x ↦ trajKernelIntensity timeOf μ (N j ω) kStar x)) (hkTilde : kTilde ∈ Kbar)
    (j : Fin M) : (∫ ω, ((∫ x, deltaLambda timeOf (N j ω) (kTilde - kStar) x /
        trajKernelIntensity timeOf μ (N j ω) kStar x ∂(N j ω)) -
      ∫ x, deltaLambda timeOf (N j ω) (kTilde - kStar) x ∂ν) ∂P) = 0 :=
  (mart_pert_props htime hAssump hTrue hkTilde j).2
private lemma quad_pert_props (htime : Measurable timeOf)
    (hAssump : AssumptionB1B2 P timeOf μ N Kbar kStar c₁ c₂)
    (hTrue : HasTrueCI timeOf ν P μ N kStar) (hkTilde : kTilde ∈ Kbar) (j : Fin M) :
    let q := fun ω x ↦ (deltaLambda timeOf (N j ω) (kTilde - kStar) x) ^ 2
    Integrable (fun ω ↦ ∫ x, q ω x ∂ν) P ∧ Integrable (fun ω ↦ ∫ x, q ω x ∂(N j ω)) P ∧
      ((∫ ω, (∫ x, q ω x ∂(N j ω)) ∂P) =
        ∫ ω, (∫ x, q ω x * trajKernelIntensity timeOf μ (N j ω) kStar x ∂ν) ∂P) ∧
      c₁ * ∫ ω, (∫ x, q ω x ∂ν) ∂P ≤ ∫ ω, (∫ x, q ω x ∂(N j ω)) ∂P := by
  intro q; have hNj_m := (hasCausalConditionalIntensity_iff.1 (hTrue j)).1
  have hq_meas := (measurable_uncurry_deltaLambda htime hNj_m (kTilde - kStar)).pow_const 2
  let hB := hAssump.ae_intensity_bounds
  have haeS := hB kStar hAssump.kStar_mem j; have haeT := hB kTilde hkTilde j
  have hq_bd : ∀ᵐ ω ∂P, ∀ x, |q ω x| ≤ (c₂ - c₁) ^ 2 := by
    filter_upwards [haeS, haeT] with ω hωS hωT x; dsimp only [q]
    rw [← trajKernelIntensity_sub_eq_deltaLambda timeOf μ (N j ω) kTilde kStar x]
    exact (ratio_sq_bounds hAssump.c₁_pos (hωS x) (hωT x)).2
  obtain ⟨hIntN, hIntProd, hEq⟩ := causal_pert_integral_eq htime hAssump hTrue kTilde j
    (Φ := fun a _ ↦ a ^ 2) (measurable_fst.pow_const 2) (sq_nonneg _) hq_bd
  have hIntBase : Integrable (fun ω ↦ ∫ x, q ω x ∂ν) P :=
    (integrable_const ((c₂ - c₁) ^ 2 * ν.real Set.univ)).mono'
      hq_meas.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      (hq_bd.mono fun _ hω ↦ norm_integral_le_mul ν hω)
  refine ⟨hIntBase, hIntN, hEq, hEq.symm ▸ ?_⟩
  rw [← integral_const_mul]; refine integral_mono_ae (hIntBase.const_mul c₁) hIntProd ?_
  filter_upwards [haeS, hq_bd] with ω hωS hωq
  have hqm := (measurable_dLam htime (N j ω) (kTilde - kStar)).pow_const 2
  have hlSm := measurable_trajInt htime μ (N j ω) kStar
  change c₁ * (∫ x, q ω x ∂ν) ≤ ∫ x, q ω x * trajKernelIntensity timeOf μ (N j ω) kStar x ∂ν
  rw [← integral_const_mul]; refine integral_mono ((integrable_of_abs_le hqm hωq).const_mul c₁)
    (integrable_of_abs_le (hqm.mul hlSm) (B := (c₂ - c₁) ^ 2 * c₂) fun x ↦ ?_) fun x ↦ by
      dsimp only [q]; nlinarith [sq_nonneg (deltaLambda timeOf (N j ω) (kTilde - kStar) x),
        (hωS x).1]
  have hpos := (lt_of_lt_of_le hAssump.c₁_pos (hωS x).1).le
  rw [abs_mul, abs_of_nonneg hpos]; exact mul_le_mul (hωq x) (hωS x).2 hpos (sq_nonneg _)
/-- **Quadratic perturbation compensator identity** (`final.tex` lines 715–717). -/
theorem integral_quadratic_perturbation_eq (htime : Measurable timeOf)
    (hAssump : AssumptionB1B2 P timeOf μ N Kbar kStar c₁ c₂)
    (hTrue : ∀ j : Fin M, HasCausalConditionalIntensity timeOf ν P (N j)
      (fun ω x ↦ trajKernelIntensity timeOf μ (N j ω) kStar x)) (hkTilde : kTilde ∈ Kbar)
    (j : Fin M) : (∫ ω, (∫ x, (deltaLambda timeOf (N j ω) (kTilde - kStar) x) ^ 2 ∂(N j ω)) ∂P) =
      ∫ ω, (∫ x, (deltaLambda timeOf (N j ω) (kTilde - kStar) x) ^ 2 *
        trajKernelIntensity timeOf μ (N j ω) kStar x ∂ν) ∂P :=
  (quad_pert_props htime hAssump hTrue hkTilde j).2.2.1
/-- **Quadratic perturbation $c_1$ lower bound** (`final.tex` lines 715–720). -/
theorem integral_quadratic_perturbation_ge (htime : Measurable timeOf)
    (hAssump : AssumptionB1B2 P timeOf μ N Kbar kStar c₁ c₂)
    (hTrue : ∀ j : Fin M, HasCausalConditionalIntensity timeOf ν P (N j)
      (fun ω x ↦ trajKernelIntensity timeOf μ (N j ω) kStar x)) (hkTilde : kTilde ∈ Kbar)
    (j : Fin M) : c₁ * ∫ ω, (∫ x, (deltaLambda timeOf (N j ω) (kTilde - kStar) x) ^ 2 ∂ν) ∂P ≤
      ∫ ω, (∫ x, (deltaLambda timeOf (N j ω) (kTilde - kStar) x) ^ 2 ∂(N j ω)) ∂P :=
  (quad_pert_props htime hAssump hTrue hkTilde j).2.2.2
/-- **Quantitative expected log-likelihood gap** (`final.tex` lines 712–721). -/
theorem expectedMultiTrajLogLikelihood_sub_ge (htime : Measurable timeOf)
    (hAssump : AssumptionB1B2 P timeOf μ N Kbar kStar c₁ c₂)
    (hTrue : ∀ j : Fin M, HasCausalConditionalIntensity timeOf ν P (N j)
      (fun ω x ↦ trajKernelIntensity timeOf μ (N j ω) kStar x)) (hkTilde : kTilde ∈ Kbar) :
    expectedMultiTrajLogLikelihood P timeOf ν μ N kStar -
        expectedMultiTrajLogLikelihood P timeOf ν μ N kTilde ≥
      (c₁ / (2 * c₂ ^ 2 * (M : ℝ))) * ∑ j : Fin M,
        ∫ ω, (∫ x, (deltaLambda timeOf (N j ω) (kTilde - kStar) x) ^ 2 ∂ν) ∂P := by
  have hintS := integrable_multiTrajLogLikelihood htime hAssump hTrue hAssump.kStar_mem
  have hintT := integrable_multiTrajLogLikelihood htime hAssump hTrue hkTilde
  let mart : Fin M → Ω → ℝ := fun j ω ↦ martTerm timeOf ν μ (N j ω) kStar kTilde
  let quad : Fin M → Ω → ℝ := fun j ω ↦
    ∫ x, (deltaLambda timeOf (N j ω) (kTilde - kStar) x) ^ 2 ∂(N j ω)
  have hmart_int : ∀ j, Integrable (mart j) P := fun j ↦
    (mart_pert_props htime hAssump hTrue hkTilde j).1
  have hquad_int : ∀ j, Integrable (quad j) P := fun j ↦
    (quad_pert_props htime hAssump hTrue hkTilde j).2.1
  have hsum_m : Integrable (fun ω ↦ -∑ j : Fin M, mart j ω) P :=
    (integrable_finsetSum univ fun j _ ↦ hmart_int j).neg
  let α : ℝ := 1 / (2 * c₂ ^ 2)
  have hsum_q := (integrable_finsetSum univ fun j _ ↦ hquad_int j).const_mul α
  have hmono := integral_mono_ae ((hsum_m.add hsum_q).const_mul (M : ℝ)⁻¹) (hintS.sub hintT)
    (ae_multiTrajLogLikelihood_sub_ge_perturbation htime ν μ N hAssump hkTilde)
  rw [expectedMultiTrajLogLikelihood_def, expectedMultiTrajLogLikelihood_def,
    ← integral_sub hintS hintT]
  refine le_trans ?_ hmono; rw [integral_const_mul]; dsimp only [Pi.add_apply]
  rw [integral_add hsum_m hsum_q, integral_neg, integral_finsetSum univ fun j _ ↦ hmart_int j,
    sum_eq_zero fun j _ ↦ (mart_pert_props htime hAssump hTrue hkTilde j).2,
    neg_zero, zero_add, integral_const_mul, integral_finsetSum univ fun j _ ↦ hquad_int j]
  have hsum_ge : c₁ * ∑ j : Fin M,
      ∫ ω, (∫ x, (deltaLambda timeOf (N j ω) (kTilde - kStar) x) ^ 2 ∂ν) ∂P ≤
        ∑ j : Fin M, ∫ ω, quad j ω ∂P := by
    rw [mul_sum]; exact sum_le_sum fun j _ ↦ (quad_pert_props htime hAssump hTrue hkTilde j).2.2.2
  dsimp only [α]; exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum_ge (by positivity)) (inv_nonneg.2 (Nat.cast_nonneg M)))
/-- **Theorem 2, global maximization form**: under `AssumptionB1B2` and
causal conditional intensity `kStar`, $k^*$ maximizes $\mathbb{E}[\ell[k]]$ on `Kbar`. -/
theorem isMaxOn_expectedMultiTrajLogLikelihood (htime : Measurable timeOf)
    (hAssump : AssumptionB1B2 P timeOf μ N Kbar kStar c₁ c₂)
    (hTrue : ∀ j : Fin M, HasCausalConditionalIntensity timeOf ν P (N j)
      (fun ω x ↦ trajKernelIntensity timeOf μ (N j ω) kStar x)) :
    IsMaxOn (expectedMultiTrajLogLikelihood P timeOf ν μ N) Kbar kStar := fun kTilde hkTilde ↦ by
  change expectedMultiTrajLogLikelihood P timeOf ν μ N kTilde ≤
    expectedMultiTrajLogLikelihood P timeOf ν μ N kStar
  have hnn : 0 ≤ (c₁ / (2 * c₂ ^ 2 * (M : ℝ))) * ∑ j : Fin M,
      ∫ ω, (∫ x, (deltaLambda timeOf (N j ω) (kTilde - kStar) x) ^ 2 ∂ν) ∂P :=
    mul_nonneg (div_nonneg hAssump.c₁_pos.le (by positivity))
      (sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  linarith [expectedMultiTrajLogLikelihood_sub_ge htime hAssump hTrue hkTilde]
/-- **Theorem 2 (Kernel identifiability)**: under `AssumptionB1B2` and causal
conditional intensity `kStar`, $k^*$ is a local maximizer of $\mathbb{E}[\ell[k]]$ on `Kbar`. -/
theorem isLocalMaxOn_expectedMultiTrajLogLikelihood (htime : Measurable timeOf)
    (hAssump : AssumptionB1B2 P timeOf μ N Kbar kStar c₁ c₂)
    (hTrue : ∀ j : Fin M, HasCausalConditionalIntensity timeOf ν P (N j)
      (fun ω x ↦ trajKernelIntensity timeOf μ (N j ω) kStar x)) :
    IsLocalMaxOn (expectedMultiTrajLogLikelihood P timeOf ν μ N) Kbar kStar :=
  (isMaxOn_expectedMultiTrajLogLikelihood htime hAssump hTrue).isLocalMaxOn
/-- **Theorem 2, restricted kernel class maximization form (Eq. (11))**:
if $\mathcal{K} \subseteq \overline{\mathcal{K}}$, then $k^*$
maximizes $\mathbb{E}[\ell[k]]$ over $\mathcal{K}$. -/
theorem isMaxOn_expectedMultiTrajLogLikelihood_subset (htime : Measurable timeOf)
    (hAssump : AssumptionB1B2 P timeOf μ N Kbar kStar c₁ c₂)
    (hTrue : ∀ j : Fin M, HasCausalConditionalIntensity timeOf ν P (N j)
      (fun ω x ↦ trajKernelIntensity timeOf μ (N j ω) kStar x))
    {K : Set C(X × X, ℝ)} (hK_sub : K ⊆ Kbar) :
    IsMaxOn (expectedMultiTrajLogLikelihood P timeOf ν μ N) K kStar :=
  fun _ hk ↦ isMaxOn_expectedMultiTrajLogLikelihood htime hAssump hTrue (hK_sub hk)
/-- **Theorem 2, restricted kernel class local identifiability (Eq. (11))**:
if $\mathcal{K} \subseteq \overline{\mathcal{K}}$, then $k^*$ is
a local maximizer of $\mathbb{E}[\ell[k]]$ on $\mathcal{K}$. -/
theorem isLocalMaxOn_expectedMultiTrajLogLikelihood_subset (htime : Measurable timeOf)
    (hAssump : AssumptionB1B2 P timeOf μ N Kbar kStar c₁ c₂)
    (hTrue : ∀ j : Fin M, HasCausalConditionalIntensity timeOf ν P (N j)
      (fun ω x ↦ trajKernelIntensity timeOf μ (N j ω) kStar x))
    {K : Set C(X × X, ℝ)} (hK_sub : K ⊆ Kbar) :
    IsLocalMaxOn (expectedMultiTrajLogLikelihood P timeOf ν μ N) K kStar :=
  (isMaxOn_expectedMultiTrajLogLikelihood_subset htime hAssump hTrue hK_sub).isLocalMaxOn
/-- **Strict identifiability under nonzero intensity perturbation**. -/
theorem expectedMultiTrajLogLikelihood_lt_of_perturbation_pos (htime : Measurable timeOf)
    (hAssump : AssumptionB1B2 P timeOf μ N Kbar kStar c₁ c₂)
    (hTrue : ∀ j : Fin M, HasCausalConditionalIntensity timeOf ν P (N j)
      (fun ω x ↦ trajKernelIntensity timeOf μ (N j ω) kStar x)) (hkTilde : kTilde ∈ Kbar)
    (hpert : ∃ j : Fin M,
      0 < ∫ ω, (∫ x, (deltaLambda timeOf (N j ω) (kTilde - kStar) x) ^ 2 ∂ν) ∂P) :
    expectedMultiTrajLogLikelihood P timeOf ν μ N kTilde <
      expectedMultiTrajLogLikelihood P timeOf ν μ N kStar := by
  rcases hpert with ⟨j₀, hj₀⟩; have hM : 0 < (M : ℝ) := Nat.cast_pos.2 j₀.pos
  have hc₁ := hAssump.c₁_pos; have hc₂ := hAssump.c₂_pos
  have hcoef : 0 < c₁ / (2 * c₂ ^ 2 * (M : ℝ)) := by positivity
  have hsum := lt_of_lt_of_le hj₀ (single_le_sum
    (f := fun j ↦ ∫ ω, (∫ x, (deltaLambda timeOf (N j ω) (kTilde - kStar) x) ^ 2 ∂ν) ∂P)
    (fun _ _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (mem_univ j₀))
  linarith [expectedMultiTrajLogLikelihood_sub_ge htime hAssump hTrue hkTilde, mul_pos hcoef hsum]
end IdentifiabilityTheorem
/-! ### 5. Intended-Domain Infinite Continuous-Space Witness -/
section Witness
private abbrev UIcc : Type := Set.Icc (0 : ℝ) 1
private abbrev WDom : Type := Bool × UIcc
private abbrev WSamp : Type := UIcc × (UIcc × UIcc)
private noncomputable def uMeas : Measure UIcc := Measure.comap (Subtype.val : UIcc → ℝ) volume
private lemma uMeas_apply (s : Set UIcc) : uMeas s = volume (Subtype.val '' s) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply volume s
private instance instProbU : IsProbabilityMeasure uMeas := ⟨by
  rw [uMeas_apply, Subtype.coe_image_univ, Real.volume_Icc]; norm_num⟩
private lemma uMeas_lt_eq {p : ℝ} (hp1 : p ≤ 1) :
    uMeas {u : UIcc | (u : ℝ) < p} = ENNReal.ofReal p := by
  rw [uMeas_apply, show Subtype.val '' {u : UIcc | (u : ℝ) < p} = Set.Ico 0 p by
    ext r; simp only [Set.mem_image, Subtype.exists, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨a, ⟨h0, _⟩, hp, hr⟩ ↦ ⟨hr ▸ h0, hr ▸ hp⟩,
      fun ⟨h0, hp⟩ ↦ ⟨r, ⟨h0, hp.le.trans hp1⟩, hp, rfl⟩⟩, Real.volume_Ico, sub_zero]
private lemma uMeas_ge_half :
    uMeas {u : UIcc | (1 / 2 : ℝ) ≤ (u : ℝ)} = ENNReal.ofReal (1 / 2) := by
  rw [uMeas_apply, show Subtype.val '' {u : UIcc | (1 / 2 : ℝ) ≤ (u : ℝ)} = Set.Icc (1 / 2) 1 by
    ext r; simp only [Set.mem_image, Subtype.exists, Set.mem_Icc]
    exact ⟨fun ⟨a, ⟨_, h1⟩, ha, hr⟩ ↦ ⟨hr ▸ ha, hr ▸ h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨r, ⟨by linarith, h2⟩, h1, rfl⟩⟩, Real.volume_Icc]; norm_num
private noncomputable def bMeas : Measure Bool :=
  Measure.dirac false + Measure.dirac false + Measure.dirac true
private noncomputable def rMeas : Measure WDom := bMeas.prod uMeas
private instance instFinR : IsFiniteMeasure rMeas := by unfold rMeas bMeas; infer_instance
private noncomputable def pMeas : Measure WSamp := uMeas.prod (uMeas.prod uMeas)
private instance instPrP : IsProbabilityMeasure pMeas := by unfold pMeas; infer_instance
private def wT (x : WDom) : ℝ := if x.1 then 1 else 0
private def wB : C(WDom, ℝ) := ContinuousMap.const WDom (1 / 2 : ℝ)
private def wK : C(WDom × WDom, ℝ) := ⟨fun q ↦ (1 / 4) * (q.1.2 : ℝ) * (q.2.2 : ℝ), by fun_prop⟩
private def wR (u₁ s : UIcc) : ℝ := (1 / 2 : ℝ) + (1 / 4 : ℝ) * (u₁ : ℝ) * (s : ℝ)
private lemma measurable_wR : Measurable (uncurry wR) := (show Continuous fun p : UIcc × UIcc ↦
  (1 / 2 : ℝ) + (1 / 4 : ℝ) * (p.1 : ℝ) * (p.2 : ℝ) by fun_prop).measurable
private noncomputable def wN1 (ω : WSamp) : Measure WDom :=
  if (ω.2.1 : ℝ) < wR ω.1 ω.2.2 then Measure.dirac (true, ω.2.2) else 0
private noncomputable def wN (ω : WSamp) : Measure WDom := Measure.dirac (false, ω.1) + wN1 ω
private instance instFinWN (ω : WSamp) : IsFiniteMeasure (wN ω) := by
  have : IsFiniteMeasure (wN1 ω) := by dsimp only [wN1]; split_ifs <;> infer_instance
  unfold wN; infer_instance
private lemma wN_res_f (ω : WSamp) (s : UIcc) :
    (wN ω).restrict {x' : WDom | wT x' < wT (false, s)} = 0 := by
  rw [show {x' : WDom | wT x' < wT (false, s)} = ∅ by ext ⟨b, _⟩; cases b <;> simp [wT],
    Measure.restrict_empty]
private lemma wN_res_t (ω : WSamp) (s : UIcc) :
    (wN ω).restrict {x' : WDom | wT x' < wT (true, s)} = Measure.dirac (false, ω.1) := by
  let S : Set WDom := {x' : WDom | x'.1 = false}
  have hS : MeasurableSet S := measurableSet_eq_fun measurable_fst measurable_const
  rw [show {x' : WDom | wT x' < wT (true, s)} = S by ext ⟨b, _⟩; cases b <;> simp [wT, S],
    wN, Measure.restrict_add]
  have h0 : (Measure.dirac (false, ω.1)).restrict S = Measure.dirac (false, ω.1) := by
    ext A hA; rw [Measure.restrict_apply hA, Measure.dirac_apply' _ (hA.inter hS),
      Measure.dirac_apply' _ hA]; by_cases h : (false, ω.1) ∈ A <;> simp [h, S]
  have h1 : (wN1 ω).restrict S = 0 := by
    dsimp only [wN1]; split_ifs
    · ext A hA; rw [Measure.restrict_apply hA, Measure.dirac_apply' _ (hA.inter hS)]; simp [S]
    · exact Measure.restrict_zero S
  rw [h0, h1, add_zero]
private lemma w_dL_t (ω : WSamp) (δk : C(WDom × WDom, ℝ)) (s : UIcc) :
    deltaLambda wT (wN ω) δk (true, s) = δk ((false, ω.1), (true, s)) := by
  rw [deltaLambda_def, wN_res_t, integral_dirac]
private lemma w_lam_f (ω : WSamp) (k : C(WDom × WDom, ℝ)) (s : UIcc) :
    trajKernelIntensity wT wB (wN ω) k (false, s) = 1 / 2 := by
  rw [trajKernelIntensity_def, wN_res_f, integral_zero_measure, add_zero]; rfl
private lemma w_lam_t (ω : WSamp) (k : C(WDom × WDom, ℝ)) (s : UIcc) :
    trajKernelIntensity wT wB (wN ω) k (true, s) = (1 / 2 : ℝ) + k ((false, ω.1), (true, s)) :=
  congrArg ((1 / 2 : ℝ) + ·) (w_dL_t ω k s)
private lemma measurable_wN : Measurable wN := Measure.measurable_of_measurable_coe wN fun _ hs ↦
  ((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp
    (measurable_const.prodMk measurable_fst))).add ((Measure.measurable_coe hs).comp
      (Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp
        (measurable_fst.comp measurable_snd)) (measurable_wR.comp (measurable_fst.prodMk
          (measurable_snd.comp measurable_snd)))) (Measure.measurable_dirac.comp
            (measurable_const.prodMk (measurable_snd.comp measurable_snd))) measurable_const))
private lemma w_hasCI (htime_m : Measurable wT) : HasCausalConditionalIntensity wT rMeas pMeas wN
    (fun ω x ↦ trajKernelIntensity wT wB (wN ω) wK x) := by
  rw [hasCausalConditionalIntensity_iff]; refine ⟨measurable_wN,
    measurable_uncurry_trajKernelIntensity htime_m wB measurable_wN wK,
    isCausalProcess_trajKernelIntensity wT wB wN wK,
    Eventually.of_forall fun ω ⟨b, s⟩ ↦ ?_, fun H hH_meas hH_causal ↦ ?_⟩
  · cases b
    · rw [w_lam_f]; norm_num
    · rw [w_lam_t]; change (0 : ℝ) ≤ 1 / 2 + (1 / 4 : ℝ) * (ω.1 : ℝ) * (s : ℝ)
      nlinarith [s.2.1, ω.1.2.1]
  · have hHc := isCausalProcess_iff.1 hH_causal
    let z₀ : UIcc := ⟨0, by norm_num⟩; let p₀ : UIcc × UIcc := (z₀, z₀)
    have hH_f : ∀ ω s, H ω (false, s) = H (z₀, p₀) (false, s) := fun ω s ↦
      hHc ω (z₀, p₀) (false, s) (by rw [wN_res_f, wN_res_f])
    have hH_t : ∀ u₁ p₂ s, H (u₁, p₂) (true, s) = H (u₁, p₀) (true, s) := fun u₁ p₂ s ↦
      hHc (u₁, p₂) (u₁, p₀) (true, s) (by rw [wN_res_t, wN_res_t])
    have hN0_m : Measurable fun ω : WSamp ↦ Measure.dirac (false, ω.1) :=
      Measure.measurable_dirac.comp (measurable_const.prodMk measurable_fst)
    have hlhs : (∫⁻ ω, ∫⁻ x, H ω x ∂(wN ω) ∂pMeas) =
        (∫⁻ ω, ∫⁻ x, H ω x ∂(Measure.dirac (false, ω.1)) ∂pMeas) +
          ∫⁻ ω, ∫⁻ x, H ω x ∂(wN1 ω) ∂pMeas := by
      rw [← lintegral_add_left' (hH_meas.aemeasurable_lintegral_measure hN0_m
        (Eventually.of_forall fun _ ↦ by simp))]; exact lintegral_congr fun _ ↦
          lintegral_add_measure _ _ _
    have hHf_m : Measurable fun s : UIcc ↦ H (z₀, p₀) (false, s) :=
      hH_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hpart0 : (∫⁻ ω, ∫⁻ x, H ω x ∂(Measure.dirac (false, ω.1)) ∂pMeas) =
        ∫⁻ s : UIcc, H (z₀, p₀) (false, s) ∂uMeas := by
      rw [show (fun ω : WSamp ↦ ∫⁻ x, H ω x ∂(Measure.dirac (false, ω.1))) =
        fun ω ↦ H (z₀, p₀) (false, ω.1) by ext ω; rw [lintegral_dirac, hH_f], pMeas,
        lintegral_prod (fun ω : WSamp ↦ H (z₀, p₀) (false, ω.1))
          (hHf_m.comp measurable_fst).aemeasurable]
      simp_rw [lintegral_const, measure_univ, mul_one]
    have hpart1 : (∫⁻ ω, ∫⁻ x, H ω x ∂(wN1 ω) ∂pMeas) =
        ∫⁻ u₁, ∫⁻ s, H (u₁, p₀) (true, s) * ENNReal.ofReal (wR u₁ s) ∂uMeas ∂uMeas := by
      let f1 : WSamp → ℝ≥0∞ := fun ω ↦
        if (ω.2.1 : ℝ) < wR ω.1 ω.2.2 then H (ω.1, p₀) (true, ω.2.2) else 0
      have hf1_m : Measurable f1 := Measurable.ite
        (measurableSet_lt (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))
          (measurable_wR.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
        (hH_meas.comp ((measurable_fst.prodMk measurable_const).prodMk
          (measurable_const.prodMk (measurable_snd.comp measurable_snd)))) measurable_const
      rw [show (fun ω : WSamp ↦ ∫⁻ x, H ω x ∂(wN1 ω)) = f1 by
        ext ⟨u₁, p₂⟩; dsimp only [wN1, f1]
        split_ifs <;> [rw [lintegral_dirac, hH_t]; rw [lintegral_zero_measure]],
        pMeas, lintegral_prod f1 hf1_m.aemeasurable]; refine lintegral_congr fun u₁ ↦ ?_
      have hu₁_m : Measurable (uncurry fun u₂ s ↦ f1 (u₁, (u₂, s))) :=
        hf1_m.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod (fun p : UIcc × UIcc ↦ f1 (u₁, p)) hu₁_m.aemeasurable,
        lintegral_lintegral_swap hu₁_m.aemeasurable]; refine lintegral_congr fun s ↦ ?_
      rw [show (fun u₂ : UIcc ↦ f1 (u₁, (u₂, s))) =
        {u : UIcc | (u : ℝ) < wR u₁ s}.indicator fun _ ↦ H (u₁, p₀) (true, s) by
          ext u₂; dsimp only [f1]; by_cases h : (u₂ : ℝ) < wR u₁ s <;> simp [h],
        lintegral_indicator (measurableSet_lt measurable_subtype_coe measurable_const),
        setLIntegral_const, uMeas_lt_eq (by dsimp only [wR]; nlinarith [u₁.2.2, s.2.1, s.2.2])]
    have hprod_m := hH_meas.mul (ENNReal.measurable_ofReal.comp
      (measurable_uncurry_trajKernelIntensity htime_m wB measurable_wN wK))
    have hinner : ∀ ω : WSamp,
        (∫⁻ x, H ω x * ENNReal.ofReal (trajKernelIntensity wT wB (wN ω) wK x) ∂rMeas) =
        (∫⁻ s, H (z₀, p₀) (false, s) ∂uMeas) +
          ∫⁻ s, H (ω.1, p₀) (true, s) * ENNReal.ofReal (wR ω.1 s) ∂uMeas := fun ω ↦ by
      let qω : WDom → ℝ≥0∞ := fun x ↦
        H ω x * ENNReal.ofReal (trajKernelIntensity wT wB (wN ω) wK x)
      have hqω : Measurable qω := hprod_m.comp ((measurable_const (a := ω)).prodMk measurable_id)
      change (∫⁻ x, qω x ∂rMeas) = (∫⁻ s, H (z₀, p₀) (false, s) ∂uMeas) +
        ∫⁻ s, H (ω.1, p₀) (true, s) * ENNReal.ofReal (wR ω.1 s) ∂uMeas
      rw [rMeas, lintegral_prod qω hqω.aemeasurable]; simp_rw [bMeas, lintegral_add_measure,
        lintegral_dirac]
      rw [← lintegral_add_left (show Measurable fun y ↦ qω (false, y) from
        hqω.comp (measurable_const.prodMk measurable_id))]
      refine congrArg₂ (· + ·) (lintegral_congr fun s ↦ ?_) (lintegral_congr fun s ↦ ?_)
      · dsimp only [qω]; rw [hH_f, w_lam_f, ← mul_add,
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      · dsimp only [qω]; rw [hH_t ω.1 ω.2 s, w_lam_t]; rfl
    let g1 : UIcc → ℝ≥0∞ := fun u₁ ↦ ∫⁻ s, H (u₁, p₀) (true, s) * ENNReal.ofReal (wR u₁ s) ∂uMeas
    have hg1_m : Measurable g1 :=
      ((hH_meas.comp (((measurable_fst (β := UIcc)).prodMk (measurable_const (a := p₀))).prodMk
        ((measurable_const (a := true)).prodMk measurable_snd))).mul
          (ENNReal.measurable_ofReal.comp measurable_wR)).lintegral_prod_right'
    rw [hlhs, hpart0, hpart1]; simp_rw [hinner]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, pMeas,
      lintegral_prod (fun ω : WSamp ↦ g1 ω.1) (hg1_m.comp measurable_fst).aemeasurable]
    simp_rw [lintegral_const, measure_univ, mul_one]; rfl
/-- **Intended-domain infinite continuous-space witness** on $X = \mathrm{Bool} \times [0, 1]$:
$k^* \ne 0$, $k^*((t', s'), (t, s)) = \frac{1}{4} s' s$, $\mathbb{E}[\ell[0]] <
\mathbb{E}[\ell[k^*]]$. -/
theorem kernelIdentifiability_nontrivial_witness :
    let X := Bool × Set.Icc (0 : ℝ) 1
    Infinite X ∧ ∃ (ν : Measure X) (_ : IsFiniteMeasure ν) (Ω : Type) (_ : MeasurableSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (timeOf : X → ℝ) (μ : C(X, ℝ))
      (N : Fin 1 → Ω → Measure X) (_ : ∀ j ω, IsFiniteMeasure (N j ω)) (Kbar : Set C(X × X, ℝ))
      (kStar : C(X × X, ℝ)), Measurable timeOf ∧
      (∀ t' (s' : Set.Icc (0 : ℝ) 1) t (s : Set.Icc (0 : ℝ) 1),
        kStar ((t', s'), (t, s)) = (1 / 4 : ℝ) * (s' : ℝ) * (s : ℝ)) ∧
      kStar ≠ 0 ∧ (0 : C(X × X, ℝ)) ∈ Kbar ∧
      AssumptionB1B2 P timeOf μ N Kbar kStar (1 / 4) (3 / 4) ∧
      (∀ j : Fin 1, HasCausalConditionalIntensity timeOf ν P (N j)
        (fun ω x ↦ trajKernelIntensity timeOf μ (N j ω) kStar x)) ∧
      IsLocalMaxOn (expectedMultiTrajLogLikelihood P timeOf ν μ N) Kbar kStar ∧
      expectedMultiTrajLogLikelihood P timeOf ν μ N 0 <
        expectedMultiTrajLogLikelihood P timeOf ν μ N kStar := by
  have hInf : Infinite WDom := Infinite.of_injective
    (fun n : ℕ ↦ ((false, ⟨1 / ((n : ℝ) + 1), ⟨by positivity,
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩⟩) : WDom))
    fun m n hmn ↦ Nat.cast_injective (R := ℝ) (by linarith [inv_inj.1 (show ((m : ℝ) + 1)⁻¹ =
      ((n : ℝ) + 1)⁻¹ by simpa [one_div] using congrArg (fun p : WDom ↦ (p.2 : ℝ)) hmn)])
  let Kbar : Set C(WDom × WDom, ℝ) := closedBall 0 (1 / 4)
  let Nfam : Fin 1 → WSamp → Measure WDom := fun _ ↦ wN
  refine ⟨hInf, rMeas, inferInstance, WSamp, inferInstance, pMeas, inferInstance, wT, wB, Nfam,
    fun _ _ ↦ inferInstance, Kbar, wK, ?_⟩
  have htime_m : Measurable wT := ((continuous_bot : Continuous fun b : Bool ↦
    if b then (1 : ℝ) else 0).comp continuous_fst).measurable
  have hkStar_ne : wK ≠ 0 := fun h0 ↦ by have hval := congrArg (fun k : C(WDom × WDom, ℝ) ↦
    k ((false, ⟨1, by norm_num⟩), (true, ⟨1, by norm_num⟩))) h0; norm_num [wK] at hval
  have hzero_mem : (0 : C(WDom × WDom, ℝ)) ∈ Kbar := mem_closedBall_self (by norm_num)
  have hkStar_mem : wK ∈ Kbar := by
    rw [mem_closedBall, dist_zero_right]; refine (wK.norm_le (by norm_num)).2 fun ⟨⟨_, s'⟩,
      ⟨_, s⟩⟩ ↦ ?_; rw [Real.norm_eq_abs]; change |(1 / 4 : ℝ) * (s' : ℝ) * (s : ℝ)| ≤ 1 / 4
    rw [abs_of_nonneg (by nlinarith [s'.2.1, s.2.1])]; nlinarith [s'.2.1, s'.2.2, s.2.1, s.2.2]
  have hAssump : AssumptionB1B2 pMeas wT wB Nfam Kbar wK (1 / 4) (3 / 4) := by
    refine ⟨isBounded_closedBall, hkStar_mem, by norm_num, by norm_num, fun k hk _ ↦ ?_⟩
    rw [mem_closedBall, dist_zero_right] at hk; refine Eventually.of_forall fun ω ⟨b, s⟩ ↦ ?_
    cases b
    · rw [w_lam_f]; constructor <;> norm_num
    · rw [w_lam_t]; have hpt := abs_le.1 ((Real.norm_eq_abs _).symm.le.trans
        ((k.norm_coe_le_norm ((false, ω.1), (true, s))).trans hk)); constructor <;> linarith
  have hTrue : ∀ j : Fin 1, HasCausalConditionalIntensity wT rMeas pMeas (Nfam j)
      (fun ω x ↦ trajKernelIntensity wT wB (Nfam j ω) wK x) := fun _ ↦ w_hasCI htime_m
  refine ⟨htime_m, fun _ _ _ _ ↦ rfl, hkStar_ne, hzero_mem, hAssump, hTrue,
    isLocalMaxOn_expectedMultiTrajLogLikelihood htime_m hAssump hTrue,
    expectedMultiTrajLogLikelihood_lt_of_perturbation_pos htime_m hAssump hTrue hzero_mem ⟨0, ?_⟩⟩
  let A : Set WSamp := {u : UIcc | (1 / 2 : ℝ) ≤ (u : ℝ)} ×ˢ Set.univ
  have hA_meas : MeasurableSet A :=
    (measurableSet_le measurable_const measurable_subtype_coe).prod MeasurableSet.univ
  have hPA : pMeas.real A = 1 / 2 := by rw [measureReal_def, pMeas, Measure.prod_prod,
    measure_univ, mul_one, uMeas_ge_half, ENNReal.toReal_ofReal (by norm_num)]
  let Sx : Set WDom := {true} ×ˢ {s : UIcc | (1 / 2 : ℝ) ≤ (s : ℝ)}
  have hSx_meas : MeasurableSet Sx := (measurableSet_singleton true).prod
    (measurableSet_le measurable_const measurable_subtype_coe)
  have hνSx : rMeas.real Sx = 1 / 2 := by rw [measureReal_def, rMeas, Measure.prod_prod,
    show bMeas {true} = 1 by simp [bMeas], one_mul, uMeas_ge_half,
    ENNReal.toReal_ofReal (by norm_num)]
  have hF_int := (quad_pert_props htime_m hAssump hTrue hzero_mem 0).1
  have hinner_ge : ∀ ω ∈ A, (1 / 512 : ℝ) ≤
      ∫ x, (deltaLambda wT (wN ω) (0 - wK) x) ^ 2 ∂rMeas := fun ω hωA ↦ by
    have hω1 : (1 / 2 : ℝ) ≤ (ω.1 : ℝ) := hωA.1
    have hqx_int : Integrable (fun x ↦ (deltaLambda wT (wN ω) (0 - wK) x) ^ 2) rMeas :=
      integrable_of_abs_le ((measurable_dLam htime_m (wN ω) (0 - wK)).pow_const 2) (B := 1)
        fun ⟨b, s⟩ ↦ by
          rw [abs_of_nonneg (sq_nonneg _)]; cases b
          · rw [deltaLambda_def, wN_res_f, integral_zero_measure]; norm_num
          · rw [w_dL_t]; change ((0 : ℝ) - (1 / 4 : ℝ) * (ω.1 : ℝ) * (s : ℝ)) ^ 2 ≤ 1
            have hp1 := (mul_le_mul ω.1.2.2 s.2.2 s.2.1 zero_le_one).trans_eq (mul_one 1)
            nlinarith [mul_nonneg ω.1.2.1 s.2.1]
    have hle := mul_real_le_integral hqx_int (fun _ ↦ sq_nonneg _) hSx_meas (c := 1 / 256)
      fun ⟨b, s⟩ ⟨hb, hs⟩ ↦ by
        subst hb; have hs_ge : (1 / 2 : ℝ) ≤ (s : ℝ) := hs; rw [w_dL_t]
        change (1 / 256 : ℝ) ≤ ((0 : ℝ) - (1 / 4 : ℝ) * (ω.1 : ℝ) * (s : ℝ)) ^ 2
        nlinarith [mul_le_mul hω1 hs_ge (by norm_num : (0 : ℝ) ≤ 1 / 2) ω.1.2.1]
    linarith [hνSx]
  linarith [mul_real_le_integral hF_int
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hA_meas hinner_ge, hPA]
end Witness
end Papers.arxiv_2504_06364
