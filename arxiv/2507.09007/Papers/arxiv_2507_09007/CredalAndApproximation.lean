module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Possibilistic inferential
   models: a review", arXiv:2507.09007 (v2), https://arxiv.org/abs/2507.09007, DOI:
   https://doi.org/10.1080/01621459.2025.2606127. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.InferentialModel.CredalSet
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Papers.arxiv_2507_09007.Defs
public import Papers.arxiv_2507_09007.FalseConfidenceAndValidity

import TauCeti.Probability.StochasticOrder

/-!
# Conditional Coherence, Credal Mixture Disintegration, and Inner Probabilistic Approximations

This module formalizes the fixed-data decision-theoretic coherence, credal set characterizations,
Monte Carlo mixture disintegration, inner probabilistic approximations, and possibility-primer
results of `arXiv:2507.09007v2`:

1. **Conditional fixed-data coherence and no-sure-loss**: identification of `possibilisticIMLower`
   with `ProbabilityTheory.conjugateNecessity`, credal set non-emptiness for data admitting a
   positive-likelihood MLE, and Walley no-sure-loss coherence for finite indicator portfolios.
2. **Alpha-cut confidence distributions and inner probabilistic approximations**: equivalence of
   $Q_z \in \mathcal{C}(\pi_z)$ with weak-cut (`imConfidenceSet`) and strong-cut (`imStrongCut`)
   $(1 - \alpha)$-credibility bounds, `IsInnerProbabilisticApprox` (and its strong-cut equivalence
   `isInnerProbabilisticApprox_iff_imStrongCut`), uniform contour pushforward
   $Q_z^\star \circ \pi_z^{-1} = \mathrm{Unif}(0, 1)$, exact credibility–confidence probability
   matching, a continuous witness on $\mathbb{R}$, and conservative outer-bound coverage.
3. **Kernel mixture characterization of the credal set and level-set concentration**: sufficiency
   and standard-Borel necessity of $Q_z = M_z.\mathrm{bind}\;K_z$ with
   $\mathrm{Unif}(0, 1) \preceq_{\mathrm{st}} M_z$ on $[0, 1]$ and $(K_z\;\beta)(C_\beta(z)) = 1$,
   plus necessary and sufficient conditions for `IsInnerProbabilisticApprox` via strict-sublevel
   vanishing and $\mathrm{Unif}(0, 1)$-a.e. concentration on level sets.
4. **Possibility-theory primer bridges and comonotonicity sharpness**: necessity bounds on
   `imConfidenceSet`, comonotone credal minimality of `probToPossTransform`, the Gaussian
   counterexample without comonotonicity, and Gaussian possibility outer approximations on
   $\mathbb{R}^d$.

## Main declarations

- `possibilisticIMLower_eq_conjugateNecessity`, `nonempty_possibilisticCredalSet_possibilisticIM`,
  `exists_nonneg_netPayoff_possibilisticIM`, `exists_pos_netPayoff_possibilisticIM`
- `mem_imCredalSet_iff_imConfidenceSet`, `mem_imCredalSet_iff_imStrongCut`,
  `IsInnerProbabilisticApprox`, `IsInnerProbabilisticApprox.imStrongCut_eq`,
  `isInnerProbabilisticApprox_iff_imStrongCut`,
  `IsInnerProbabilisticApprox.map_contour_eq_uniformMeasure`,
  `innerProbabilisticApprox_credibility_confidence_matching`,
  `exists_isInnerProbabilisticApprox_real`, `coverage_outerBound_of_imConfidenceSet_subset`
- `bind_mem_possibilisticCredalSet_of_kernel_confidenceSet`,
  `mem_possibilisticCredalSet_iff_exists_mixture`, `isInnerProbabilisticApprox_bind_iff`,
  `isInnerProbabilisticApprox_bind_iff_ae_levelSet`
- `one_sub_le_necessity_imConfidenceSet`, `necessity_imConfidenceSet_eq_one_sub`,
  `probToPoss_mem_credalSet_and_subset_comonotone`,
  `not_probToPoss_credalSet_subset_all_contours`, `gaussianPossibilityContour_credal_and_chiSquared`

## Source correspondence

Corresponds to `imreview.tex` (`arXiv:2507.09007v2`):
- Section 3.4, Eq. (8), and Appendix D (`imreview.tex:541-544`, `563-566`, `1079-1111`):
  `possibilisticIMLower_eq_conjugateNecessity`, `mem_possibilisticCredalSet_possibilisticIM_iff`,
  `nonempty_possibilisticCredalSet_possibilisticIM`, `exists_nonneg_netPayoff_possibilisticIM`,
  `exists_pos_netPayoff_possibilisticIM`.
- Section 3.5, Eqs. (9)–(11), and Section 4.2 (`imreview.tex:568-589`, `689`):
  `mem_imCredalSet_iff_imConfidenceSet`, `mem_imCredalSet_iff_imStrongCut`,
  `IsInnerProbabilisticApprox`, `IsInnerProbabilisticApprox.imStrongCut_eq`,
  `isInnerProbabilisticApprox_iff_imStrongCut`,
  `IsInnerProbabilisticApprox.map_contour_eq_uniformMeasure`,
  `innerProbabilisticApprox_credibility_confidence_matching`,
  `bind_mem_possibilisticCredalSet_of_kernel_confidenceSet`,
  `mem_possibilisticCredalSet_iff_exists_mixture`, `isInnerProbabilisticApprox_bind_iff`,
  `isInnerProbabilisticApprox_bind_iff_ae_levelSet`,
  `coverage_outerBound_of_imConfidenceSet_subset`.
- Appendix A and Eq. (16) (`imreview.tex:929-954`):
  `one_sub_le_necessity_imConfidenceSet`, `necessity_imConfidenceSet_eq_one_sub`,
  `exists_strict_gt_necessity_imConfidenceSet`, `probToPoss_mem_credalSet_and_subset_comonotone`,
  `not_probToPoss_credalSet_subset_all_contours`,
  `gaussianPossibilityContour_credal_and_chiSquared`.

## Formalization Notes

1. **Appendix A (`imreview.tex:950`, `arXiv:2507.09007v2`)**: Credal minimality
   $\mathcal{C}(\overline{\Pi}) \subseteq \mathcal{C}(\overline{\Pi}')$ for
   $\pi(z) = P\{f(Z) \le f(z)\}$ requires $f(w) \le f(z) \implies \pi'(w) \le \pi'(z)$
   (`probToPoss_mem_credalSet_and_subset_comonotone`), refuted without comonotonicity by
   `not_probToPoss_credalSet_subset_all_contours`.
-/

public section
noncomputable section

namespace Papers.arxiv_2507_09007

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Conditional Fixed-Data Coherence and No-Sure-Loss -/

section ConditionalCoherence

variable {Z TT : Type*} [MeasurableSpace Z]

/-- Identification of `possibilisticIMLower P p z` with `ProbabilityTheory.conjugateNecessity` of
`possibilisticIMContour P p z`. -/
theorem possibilisticIMLower_eq_conjugateNecessity (P : TT → Measure Z)
    (p : TT → Z → ℝ) (z : Z) (H : Set TT) :
    possibilisticIMLower P p z H = conjugateNecessity (possibilisticIMContour P p z) H := by
  rw [possibilisticIMLower_apply, conjugateNecessity_apply]

/-- Two-sided lower/upper probability characterization of membership in the possibilistic IM credal
set at fixed data $z$. -/
theorem mem_possibilisticCredalSet_possibilisticIM_iff [MeasurableSpace TT]
    (P : TT → Measure Z) (p : TT → Z → ℝ) (z : Z) {Q_z : Measure TT} :
    Q_z ∈ possibilisticCredalSet (possibilisticIMContour P p z) ↔
      IsProbabilityMeasure Q_z ∧ ∀ H : Set TT, MeasurableSet H →
        possibilisticIMLower P p z H ≤ Q_z.real H ∧ Q_z.real H ≤ possibilisticIMUpper P p z H := by
  refine ⟨fun h ↦ ?_, fun ⟨hprob, hlu⟩ ↦ mem_possibilisticCredalSet_iff.mpr ⟨hprob, fun H hH ↦ ?_⟩⟩
  · obtain ⟨hprob, hupp⟩ := mem_possibilisticCredalSet_iff.mp h
    refine ⟨hprob, fun H hH ↦ ?_⟩
    rw [possibilisticIMLower_eq_conjugateNecessity, possibilisticIMUpper_eq_possibilityMeasure]
    exact ⟨(mem_possibilisticCredalSet_iff_conjugateNecessity.mp h).2 H hH, hupp H hH⟩
  · rw [← possibilisticIMUpper_eq_possibilityMeasure]; exact (hlu H hH).2

/-- **Credal Non-Emptiness of the Possibilistic IM**: whenever data $z$ admits a maximum likelihood
estimator $\hat{\theta}_z$ with $p_{\hat{\theta}_z}(z) > 0$ and $P_{\hat{\theta}_z}$-a.e.
nonnegative bounded likelihoods, `possibilisticCredalSet (possibilisticIMContour P p z)` is
nonempty. -/
theorem nonempty_possibilisticCredalSet_possibilisticIM [MeasurableSpace TT]
    (P : TT → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)] (p : TT → Z → ℝ) (z : Z)
    (hmle : ∃ θHat : TT, 0 < p θHat z ∧ (∀ ϑ : TT, p ϑ z ≤ p θHat z) ∧
      ∀ᵐ w ∂(P θHat), (∀ ϑ : TT, 0 ≤ p ϑ w) ∧ BddAbove (Set.range fun ϑ : TT ↦ p ϑ w)) :
    (possibilisticCredalSet (possibilisticIMContour P p z)).Nonempty := by
  have hcontour : IsPossibilityContour (possibilisticIMContour P p z) :=
    isPossibilityContour_possibilisticIMContour P p z hmle
  exact (nonempty_possibilisticCredalSet_iff_isPossibilityContour hcontour.1).mpr hcontour

/-- **Fixed-Data No-Sure-Loss Coherence of the Possibilistic IM**: for any fixed observation $z$
admitting an MLE with positive likelihood, every finite portfolio buying indicator gambles at prices
at most `possibilisticIMLower P p z (A i)` and selling indicator gambles at prices at least
`possibilisticIMUpper P p z (B j)` achieves a nonnegative net payoff at some $\theta \in
\mathbb{T}$. -/
theorem exists_nonneg_netPayoff_possibilisticIM {ι κ : Type*}
    (P : TT → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)] (p : TT → Z → ℝ) (z : Z)
    (hmle : ∃ θHat : TT, 0 < p θHat z ∧ (∀ ϑ : TT, p ϑ z ≤ p θHat z) ∧
      ∀ᵐ w ∂(P θHat), (∀ ϑ : TT, 0 ≤ p ϑ w) ∧ BddAbove (Set.range fun ϑ : TT ↦ p ϑ w))
    (s : Finset ι) (A : ι → Set TT) (lam buyPrice : ι → ℝ) (hlam : ∀ i ∈ s, 0 ≤ lam i)
    (hbuy : ∀ i ∈ s, buyPrice i ≤ possibilisticIMLower P p z (A i))
    (t : Finset κ) (B : κ → Set TT) (mu sellPrice : κ → ℝ) (hmu : ∀ j ∈ t, 0 ≤ mu j)
    (hsell : ∀ j ∈ t, possibilisticIMUpper P p z (B j) ≤ sellPrice j) :
    ∃ θ : TT, 0 ≤ portfolioNetPayoff s A lam buyPrice t B mu sellPrice θ :=
  exists_nonneg_netPayoff_of_isPossibilityContour
    (isPossibilityContour_possibilisticIMContour P p z hmle) s A lam buyPrice hlam
    (fun i hi ↦ by simpa only [possibilisticIMLower_eq_conjugateNecessity] using hbuy i hi)
    t B mu sellPrice hmu
    (fun j hj ↦ by simpa only [possibilisticIMUpper_eq_possibilityMeasure] using hsell j hj)

/-- **Strict-Margin Fixed-Data No-Sure-Loss Coherence**: when buying strictly below
`possibilisticIMLower P p z (A i) - ε` and selling strictly above `possibilisticIMUpper P p z (B j)
+ ε` ($\varepsilon > 0$) with positive total stake, some $\theta \in \mathbb{T}$ yields a strictly
positive net payoff. -/
theorem exists_pos_netPayoff_possibilisticIM {ι κ : Type*}
    (P : TT → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)] (p : TT → Z → ℝ) (z : Z)
    (hmle : ∃ θHat : TT, 0 < p θHat z ∧ (∀ ϑ : TT, p ϑ z ≤ p θHat z) ∧
      ∀ᵐ w ∂(P θHat), (∀ ϑ : TT, 0 ≤ p ϑ w) ∧ BddAbove (Set.range fun ϑ : TT ↦ p ϑ w))
    (s : Finset ι) (A : ι → Set TT) (lam buyPrice : ι → ℝ) (hlam : ∀ i ∈ s, 0 ≤ lam i)
    {ε : ℝ} (hε : 0 < ε) (hbuy : ∀ i ∈ s, buyPrice i ≤ possibilisticIMLower P p z (A i) - ε)
    (t : Finset κ) (B : κ → Set TT) (mu sellPrice : κ → ℝ) (hmu : ∀ j ∈ t, 0 ≤ mu j)
    (hsell : ∀ j ∈ t, possibilisticIMUpper P p z (B j) + ε ≤ sellPrice j)
    (hstake : 0 < (∑ i ∈ s, lam i) + ∑ j ∈ t, mu j) :
    ∃ θ : TT, 0 < portfolioNetPayoff s A lam buyPrice t B mu sellPrice θ :=
  exists_pos_netPayoff_of_isPossibilityContour
    (isPossibilityContour_possibilisticIMContour P p z hmle) s A lam buyPrice hlam hε
    (fun i hi ↦ by simpa only [possibilisticIMLower_eq_conjugateNecessity] using hbuy i hi)
    t B mu sellPrice hmu
    (fun j hj ↦ by simpa only [possibilisticIMUpper_eq_possibilityMeasure] using hsell j hj)
    hstake

end ConditionalCoherence

/-! ### 2. Confidence-Distribution Characterizations and Inner Probabilistic Approximations -/

section ConfidenceDistributionsAndInnerApprox

/-- **Weak-Cut Confidence-Distribution Characterization of the IM Credal Set**: for measurable
$\pi_z : \mathbb{T} \to [0, 1]$ and any probability measure $Q_z$ on $\mathbb{T}$,
$Q_z \in \mathcal{C}(\pi_z)$ if and only if $1 - \alpha \le Q_z^{\mathrm{r}}(C_\alpha(z))$ for all
$\alpha \in [0, 1]$. -/
theorem mem_imCredalSet_iff_imConfidenceSet {Z TT : Type*} [MeasurableSpace TT]
    {π : Z → TT → ℝ} {z : Z} (hπ : Measurable (π z)) (h01 : ∀ θ : TT, 0 ≤ π z θ ∧ π z θ ≤ 1)
    {Q_z : Measure TT} [IsProbabilityMeasure Q_z] :
    Q_z ∈ possibilisticCredalSet (π z) ↔
      ∀ α ∈ Icc (0 : ℝ) 1, 1 - α ≤ Q_z.real (imConfidenceSet π α z) := by
  simpa only [imConfidenceSet_def] using mem_possibilisticCredalSet_iff_weakCut hπ h01

/-- **Strong-Cut Confidence-Distribution Characterization of the IM Credal Set**: for measurable
$\pi_z : \mathbb{T} \to [0, 1]$ and any probability measure $Q_z$ on $\mathbb{T}$,
$Q_z \in \mathcal{C}(\pi_z)$ if and only if
$1 - \alpha \le Q_z^{\mathrm{r}}(\{\theta \mid \alpha < \pi_z(\theta)\})$ for all $\alpha \in
[0, 1]$. -/
theorem mem_imCredalSet_iff_imStrongCut {Z TT : Type*} [MeasurableSpace TT]
    {π : Z → TT → ℝ} {z : Z} (hπ : Measurable (π z)) (h01 : ∀ θ : TT, 0 ≤ π z θ ∧ π z θ ≤ 1)
    {Q_z : Measure TT} [IsProbabilityMeasure Q_z] :
    Q_z ∈ possibilisticCredalSet (π z) ↔
      ∀ α ∈ Icc (0 : ℝ) 1, 1 - α ≤ Q_z.real (imStrongCut π α z) := by
  simpa only [imStrongCut_def] using mem_possibilisticCredalSet_iff_strongCut hπ h01

/-- A probability measure $Q_\star$ on $\mathbb{T}$ is an **inner probabilistic approximation** of
the contour $\pi_z$ at observed data $z$ if $Q_\star \in \mathcal{C}(\pi_z)$ and $Q_\star$ achieves
exact tail matching $Q_\star^{\mathrm{r}}(C_\alpha(z)) = 1 - \alpha$ for every $\alpha \in [0, 1]$.
-/
def IsInnerProbabilisticApprox {Z TT : Type*} [MeasurableSpace TT]
    (π : Z → TT → ℝ) (z : Z) (Q_star : Measure TT) : Prop :=
  Q_star ∈ possibilisticCredalSet (π z) ∧
    ∀ α ∈ Icc (0 : ℝ) 1, Q_star.real (imConfidenceSet π α z) = 1 - α

lemma isInnerProbabilisticApprox_def {Z TT : Type*} [MeasurableSpace TT]
    (π : Z → TT → ℝ) (z : Z) (Q_star : Measure TT) :
    IsInnerProbabilisticApprox π z Q_star = (Q_star ∈ possibilisticCredalSet (π z) ∧
      ∀ α ∈ Icc (0 : ℝ) 1, Q_star.real (imConfidenceSet π α z) = 1 - α) := by rfl

@[simp, grind =] lemma isInnerProbabilisticApprox_iff {Z TT : Type*} [MeasurableSpace TT]
    {π : Z → TT → ℝ} {z : Z} {Q_star : Measure TT} :
    IsInnerProbabilisticApprox π z Q_star ↔ Q_star ∈ possibilisticCredalSet (π z) ∧
      ∀ α ∈ Icc (0 : ℝ) 1, Q_star.real (imConfidenceSet π α z) = 1 - α := by rfl

/-- Every inner probabilistic approximation also assigns exact probability $1 - \alpha$ to every
strong upper $\alpha$-cut `imStrongCut π α z` for $\alpha \in [0, 1]$. -/
theorem IsInnerProbabilisticApprox.imStrongCut_eq {Z TT : Type*} [MeasurableSpace TT]
    {π : Z → TT → ℝ} {z : Z} {Q_star : Measure TT} (h : IsInnerProbabilisticApprox π z Q_star)
    (hπ : Measurable (π z)) (h01 : ∀ θ : TT, 0 ≤ π z θ ∧ π z θ ≤ 1)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    Q_star.real (imStrongCut π α z) = 1 - α := by
  have hQ_prob : IsProbabilityMeasure Q_star := (mem_possibilisticCredalSet_iff.mp h.1).1
  have hge : 1 - α ≤ Q_star.real (imStrongCut π α z) :=
    (mem_imCredalSet_iff_imStrongCut hπ h01).mp h.1 α hα
  have hsub : imStrongCut π α z ⊆ imConfidenceSet π α z := fun θ hθ ↦
    mem_imConfidenceSet_iff.mpr (le_of_lt (mem_imStrongCut_iff.mp hθ))
  exact le_antisymm ((measureReal_mono hsub).trans_eq (h.2 α hα)) hge

/-- Equivalence between `IsInnerProbabilisticApprox` (weak cuts `imConfidenceSet`) and the
corresponding strong-cut probability-matching property (`imStrongCut`) for measurable
`[0, 1]`-valued contours, reconciling Eqs. (5) and (9)–(10) of `imreview.tex`. -/
theorem isInnerProbabilisticApprox_iff_imStrongCut {Z TT : Type*} [MeasurableSpace TT]
    {π : Z → TT → ℝ} {z : Z} (hπ : Measurable (π z))
    (h01 : ∀ θ : TT, 0 ≤ π z θ ∧ π z θ ≤ 1) {Q_star : Measure TT} :
    IsInnerProbabilisticApprox π z Q_star ↔
      Q_star ∈ possibilisticCredalSet (π z) ∧
        ∀ α ∈ Icc (0 : ℝ) 1, Q_star.real (imStrongCut π α z) = 1 - α := by
  refine ⟨fun h ↦ ⟨h.1, fun α hα ↦ h.imStrongCut_eq hπ h01 hα⟩, fun ⟨hcred, hstrong⟩ ↦ ?_⟩
  refine ⟨hcred, fun α hα ↦ ?_⟩
  have hQ_prob : IsProbabilityMeasure Q_star := (mem_possibilisticCredalSet_iff.mp hcred).1
  have hge : 1 - α ≤ Q_star.real (imConfidenceSet π α z) :=
    (mem_imCredalSet_iff_imConfidenceSet hπ h01).mp hcred α hα
  refine le_antisymm ?_ hge
  rcases hα.1.eq_or_lt with rfl | hα_pos
  · have huniv : imConfidenceSet π 0 z = univ :=
      eq_univ_of_forall fun θ ↦ mem_imConfidenceSet_iff.mpr (h01 θ).1
    rw [huniv, probReal_univ, sub_zero]
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let β : ℝ := max 0 (α - min (α / 2) (ε / 2))
    have hmin_pos : 0 < min (α / 2) (ε / 2) := lt_min (by linarith) (by linarith)
    have hβ_lt : β < α := max_lt hα_pos (by linarith)
    have hβ_mem : β ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, hβ_lt.le.trans hα.2⟩
    have hsub : imConfidenceSet π α z ⊆ imStrongCut π β z := fun θ hθ ↦
      mem_imStrongCut_iff.mpr (hβ_lt.trans_le (mem_imConfidenceSet_iff.mp hθ))
    have hle_strong : Q_star.real (imConfidenceSet π α z) ≤ 1 - β :=
      (measureReal_mono hsub).trans_eq (hstrong β hβ_mem)
    linarith [le_max_right (0 : ℝ) (α - min (α / 2) (ε / 2)), min_le_right (α / 2) (ε / 2)]

private lemma prob_eq_one_of_ae_mem {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {s : Set X} (h : ∀ᵐ x ∂μ, x ∈ s) : μ s = 1 := by
  have h0 : μ sᶜ = 0 := ae_iff.mp h
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = μ (s ∪ sᶜ) := by rw [union_compl_self, measure_univ]
    _ ≤ μ s + μ sᶜ := measure_union_le s sᶜ
    _ = μ s := by rw [h0, add_zero]

private lemma eq_uniformMeasure_zero_one_of_Ici {M : Measure ℝ} [IsProbabilityMeasure M]
    (hsupp : M (Icc (0 : ℝ) 1) = 1)
    (hIci : ∀ α ∈ Icc (0 : ℝ) 1, M (Ici α) = ENNReal.ofReal (1 - α)) :
    M = TauCeti.Probability.uniformMeasure 0 1 := by
  have hcompl0 : M (Icc (0 : ℝ) 1)ᶜ = 0 := by
    have hprob := prob_compl_eq_one_sub (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1)) (μ := M)
    rw [hsupp, tsub_self] at hprob; exact hprob
  have hall : ∀ t : ℝ, M (Ici t) = (TauCeti.Probability.uniformMeasure 0 1) (Ici t) := fun t ↦ by
    by_cases ht0 : t < 0
    · have hM1 : M (Ici t) = 1 := prob_eq_one_of_ae_mem <| by
        filter_upwards [compl_mem_ae_iff.mpr hcompl0] with x hx
        exact mem_Ici.mpr (ht0.le.trans (not_not.mp hx).1)
      have hU1 : (TauCeti.Probability.uniformMeasure 0 1) (Ici t) = 1 := by
        rw [TauCeti.Probability.uniformMeasure_apply]
        have hinter : Ici t ∩ Ioc (0 : ℝ) 1 = Ioc 0 1 :=
          inter_eq_right.mpr fun x hx ↦ mem_Ici.mpr (ht0.le.trans hx.1.le)
        rw [hinter, Real.volume_Ioc]; simp
      rw [hM1, hU1]
    · push Not at ht0
      by_cases ht1 : t ≤ 1
      · rw [hIci t ⟨ht0, ht1⟩, TauCeti.Probability.uniformMeasure_Ici zero_lt_one ht0, sub_zero,
          div_one]
      · push Not at ht1
        have hsub0 : Ici t ⊆ (Icc (0 : ℝ) 1)ᶜ :=
          fun x hx hmem ↦ not_lt_of_ge hmem.2 (ht1.trans_le hx)
        have hM0 : M (Ici t) = 0 := measure_mono_null hsub0 hcompl0
        have hU0 : (TauCeti.Probability.uniformMeasure 0 1) (Ici t) = 0 := by
          rw [TauCeti.Probability.uniformMeasure_apply]
          have hinter : Ici t ∩ Ioc (0 : ℝ) 1 = ∅ :=
            eq_empty_of_forall_notMem fun x ⟨hx1, hx2⟩ ↦ not_lt_of_ge hx2.2 (ht1.trans_le hx1)
          rw [hinter, measure_empty, mul_zero]
        rw [hM0, hU0]
  have hle1 : StochasticallyLe M (TauCeti.Probability.uniformMeasure 0 1) := fun t ↦ (hall t).le
  have hle2 : StochasticallyLe (TauCeti.Probability.uniformMeasure 0 1) M := fun t ↦ (hall t).ge
  exact Measure.eq_of_cdf_le_cdf_le M _ hle1.cdf_le hle2.cdf_le

/-- Under any inner probabilistic approximation $Q_\star$ of a measurable contour
$\pi_z : \mathbb{T} \to [0, 1]$, the pushforward distribution $Q_\star.\mathrm{map}\;(\pi_z)$ equals
`TauCeti.Probability.uniformMeasure 0 1`. -/
theorem IsInnerProbabilisticApprox.map_contour_eq_uniformMeasure {Z TT : Type*}
    [MeasurableSpace TT] {π : Z → TT → ℝ} {z : Z} {Q_star : Measure TT}
    (h : IsInnerProbabilisticApprox π z Q_star) (hπ : Measurable (π z))
    (h01 : ∀ θ : TT, 0 ≤ π z θ ∧ π z θ ≤ 1) :
    Q_star.map (π z) = TauCeti.Probability.uniformMeasure 0 1 := by
  have hQ_prob : IsProbabilityMeasure Q_star := (mem_possibilisticCredalSet_iff.mp h.1).1
  have hM_prob : IsProbabilityMeasure (Q_star.map (π z)) :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr hQ_prob
  refine eq_uniformMeasure_zero_one_of_Ici ?_ fun α hα ↦ ?_
  · rw [Measure.map_apply hπ measurableSet_Icc]
    have huniv : π z ⁻¹' Icc (0 : ℝ) 1 = univ := eq_univ_of_forall fun θ ↦ h01 θ
    rw [huniv, measure_univ]
  · rw [Measure.map_apply hπ measurableSet_Ici]
    have hpre : π z ⁻¹' Ici α = imConfidenceSet π α z := by ext θ; simp [imConfidenceSet_def]
    rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top Q_star _), ← measureReal_def, h.2 α hα]

/-- **Exact Credibility–Confidence Probability Matching**: any inner probabilistic approximation
$Q_z^\star$ of `possibilisticIMContour P p z` assigns exact posterior credibility $1 - \alpha$ to
`imConfidenceSet (possibilisticIMContour P p) α z` while the family of sets enjoys finite-sample
frequentist coverage at least $1 - \alpha$ uniformly over $\mathbb{T}$. -/
theorem innerProbabilisticApprox_credibility_confidence_matching {Z TT : Type*}
    [MeasurableSpace Z] [MeasurableSpace TT] (P : TT → Measure Z)
    [∀ θ, IsProbabilityMeasure (P θ)] (p : TT → Z → ℝ)
    (hmeas : ∀ θ : TT, AEMeasurable (fun w : Z ↦ relativeLikelihood p w θ) (P θ))
    {z : Z} {Q_star : Measure TT}
    (hinner : IsInnerProbabilisticApprox (possibilisticIMContour P p) z Q_star) :
    ∀ α ∈ Icc (0 : ℝ) 1,
      Q_star.real (imConfidenceSet (possibilisticIMContour P p) α z) = 1 - α ∧
        sSup (Set.range fun θ : TT ↦
          (P θ).real {w : Z | θ ∉ imConfidenceSet (possibilisticIMContour P p) α w}) ≤ α ∧
        IsConfidenceRegion P univ (imConfidenceSet (possibilisticIMContour P p) α) α :=
  fun α hα ↦ ⟨hinner.2 α hα, coverage_imConfidenceSet P p hmeas α hα,
    isConfidenceRegion_imConfidenceSet P p hmeas hα⟩

/-- Concrete non-vacuity witness on $\mathbb{R}$: `TauCeti.Probability.uniformMeasure 0 1` is an
inner probabilistic approximation of the unit-interval ramp contour. -/
theorem exists_isInnerProbabilisticApprox_real :
    ∃ (π : Unit → ℝ → ℝ) (Q_star : Measure ℝ),
      IsPossibilityContour (π ()) ∧ Measurable (π ()) ∧
        IsInnerProbabilisticApprox π () Q_star := by
  classical
  let π : Unit → ℝ → ℝ := fun _ θ ↦ if θ ∈ Icc (0 : ℝ) 1 then θ else 0
  let Q_star : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hπ_meas : Measurable (π ()) := measurable_id.piecewise measurableSet_Icc measurable_const
  have h01 : ∀ θ : ℝ, 0 ≤ π () θ ∧ π () θ ≤ 1 := fun θ ↦ by
    dsimp [π]; split_ifs with hθ
    · exact hθ
    · exact ⟨le_rfl, zero_le_one⟩
  have hcontour : IsPossibilityContour (π ()) :=
    isPossibilityContour_of_exists_eq_one h01 ⟨1, by simp [π]⟩
  have hexact : ∀ α ∈ Icc (0 : ℝ) 1, Q_star.real (imConfidenceSet π α ()) = 1 - α := fun α hα ↦ by
    rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
    · have huniv : imConfidenceSet π 0 () = univ :=
        eq_univ_of_forall fun θ ↦ mem_imConfidenceSet_iff.mpr (h01 θ).1
      rw [huniv, probReal_univ, sub_zero]
    · have hset : imConfidenceSet π α () = Icc α 1 := by
        ext θ; simp only [mem_imConfidenceSet_iff, mem_Icc, π]
        split_ifs with hθ
        · exact ⟨fun h ↦ ⟨h, hθ.2⟩, fun h ↦ h.1⟩
        · exact ⟨fun h ↦ False.elim (not_le_of_gt hα_pos h),
            fun h ↦ False.elim (hθ ⟨hα_pos.le.trans h.1, h.2⟩)⟩
      have hIcc_eq : Q_star (Icc α 1) = ENNReal.ofReal (1 - α) := by
        rw [TauCeti.Probability.uniformMeasure_apply]
        have hinter : Icc α 1 ∩ Ioc (0 : ℝ) 1 = Icc α 1 :=
          inter_eq_left.mpr fun x hx ↦ ⟨hα_pos.trans_le hx.1, hx.2⟩
        rw [hinter, Real.volume_Icc]; simp
      rw [hset, measureReal_def, hIcc_eq, ENNReal.toReal_ofReal (sub_nonneg.mpr hα.2)]
  have hcredal : Q_star ∈ possibilisticCredalSet (π ()) :=
    (mem_imCredalSet_iff_imConfidenceSet hπ_meas h01).mpr fun α hα ↦ (hexact α hα).ge
  exact ⟨π, Q_star, hcontour, hπ_meas, hcredal, hexact⟩

/-- **Conservative Outer-Bound (Ellipsoidal) Coverage Preservation**: if `C_outer z` contains
`imConfidenceSet π α z` for every observation $z$ under a strongly valid contour $\pi$, then
`C_outer` preserves $(1 - \alpha)$-confidence coverage uniformly over $\mathbb{T}$. -/
theorem coverage_outerBound_of_imConfidenceSet_subset {Z TT : Type*} [MeasurableSpace Z]
    {P : TT → Measure Z} [∀ θ, IsProbabilityMeasure (P θ)] {π : Z → TT → ℝ}
    (hvalid : IsStronglyValidContour P π) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    {C_outer : Z → Set TT} (hsub : ∀ z : Z, imConfidenceSet π α z ⊆ C_outer z) :
    sSup (Set.range fun θ : TT ↦ (P θ).real {z : Z | θ ∉ C_outer z}) ≤ α ∧
      IsConfidenceRegion P univ C_outer α := by
  have hcov : sSup (Set.range fun θ : TT ↦ (P θ).real {z : Z | θ ∉ C_outer z}) ≤ α := by
    rcases isEmpty_or_nonempty TT with hE | hNE
    · rw [Set.range_eq_empty, Real.sSup_empty]; exact hα.1
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨θ, rfl⟩
      have hmono : {z : Z | θ ∉ C_outer z} ⊆ {z : Z | θ ∉ imConfidenceSet π α z} :=
        fun z hz hmem ↦ hz (hsub z hmem)
      have hbdd : BddAbove
          (Set.range fun ϑ : TT ↦ (P ϑ).real {z : Z | ϑ ∉ imConfidenceSet π α z}) :=
        ⟨1, by rintro _ ⟨ϑ, rfl⟩; exact measureReal_le_one⟩
      have hcov0 := coverage_imConfidenceSet_of_isStronglyValidContour hvalid α hα
      exact (measureReal_mono hmono).trans ((le_csSup hbdd ⟨θ, rfl⟩).trans hcov0)
  refine ⟨hcov, isConfidenceRegion_iff.mpr ⟨fun _ ↦ subset_univ _, fun θ _ ↦ ?_⟩⟩
  let E : Set Z := {z : Z | θ ∈ C_outer z}
  have huniv : (1 : ℝ) ≤ (P θ).real E + (P θ).real Eᶜ := by
    calc (1 : ℝ) = (P θ).real (E ∪ Eᶜ) := by rw [union_compl_self, probReal_univ]
      _ ≤ (P θ).real E + (P θ).real Eᶜ := measureReal_union_le E Eᶜ
  have hcompl_le : (P θ).real Eᶜ ≤ α := by
    have hbdd : BddAbove (Set.range fun ϑ : TT ↦ (P ϑ).real {z : Z | ϑ ∉ C_outer z}) :=
      ⟨1, by rintro _ ⟨ϑ, rfl⟩; exact measureReal_le_one⟩
    exact (le_csSup hbdd ⟨θ, rfl⟩).trans hcov
  linarith

end ConfidenceDistributionsAndInnerApprox

/-! ### 3. Mixture Disintegration of the Credal Set and Level-Set Concentration -/

section MixtureCharacterization

private lemma bind_imConfidenceSet_lintegral_split {Z TT : Type*} [MeasurableSpace TT]
    {π : Z → TT → ℝ} {z : Z} (hπ : Measurable (π z))
    {M_z : Measure ℝ} (hM_supp : M_z (Icc (0 : ℝ) 1)ᶜ = 0)
    {K_z : Kernel ℝ TT} [IsMarkovKernel K_z]
    (hK_conf : ∀ β ∈ Icc (0 : ℝ) 1, (K_z β).real (imConfidenceSet π β z) = 1) (α : ℝ) :
    (M_z.bind K_z) (imConfidenceSet π α z) =
      M_z (Ici α) + ∫⁻ β in Iio α, K_z β (imConfidenceSet π α z) ∂M_z := by
  have hmC : MeasurableSet (imConfidenceSet π α z) := by
    rw [imConfidenceSet_def]; exact measurableSet_Ici.preimage hπ
  rw [Measure.bind_apply hmC K_z.aemeasurable]
  let g : ℝ → ℝ≥0∞ := fun β ↦ K_z β (imConfidenceSet π α z)
  have hae_eq : ∀ᵐ β ∂M_z,
      g β = (Ici α).indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) β + (Iio α).indicator g β := by
    filter_upwards [compl_mem_ae_iff.mpr hM_supp] with β hβ
    have hβ' : β ∈ Icc (0 : ℝ) 1 := not_not.mp hβ
    rcases le_or_gt α β with hle | hlt
    · rw [indicator_of_mem (mem_Ici.mpr hle), indicator_of_notMem (not_lt.mpr hle), add_zero]
      have hsub : imConfidenceSet π β z ⊆ imConfidenceSet π α z := fun θ hθ ↦
        mem_imConfidenceSet_iff.mpr (hle.trans (mem_imConfidenceSet_iff.mp hθ))
      have h1 : (1 : ℝ) ≤ (K_z β).real (imConfidenceSet π α z) :=
        (hK_conf β hβ').symm.trans_le (measureReal_mono hsub)
      have hr : (K_z β).real (imConfidenceSet π α z) = 1 := le_antisymm measureReal_le_one h1
      change K_z β (imConfidenceSet π α z) = 1
      rw [← ENNReal.ofReal_toReal (measure_ne_top (K_z β) _), ← measureReal_def, hr,
        ENNReal.ofReal_one]
    · rw [indicator_of_notMem (not_le.mpr hlt), indicator_of_mem (mem_Iio.mpr hlt), zero_add]
  rw [lintegral_congr_ae hae_eq,
    lintegral_add_left (measurable_const.indicator measurableSet_Ici),
    lintegral_indicator measurableSet_Ici, lintegral_indicator measurableSet_Iio]
  simp [g]

/-- **Mixture Sufficiency for the Possibilistic Credal Set**: if $M_z$ is a probability measure on
$\mathbb{R}$ stochastically dominating `TauCeti.Probability.uniformMeasure 0 1` with
$M_z([0, 1]) = 1$, and $K_z : \mathrm{Kernel}\;\mathbb{R}\;\mathbb{T}$ is a Markov kernel satisfying
$(K_z\;\beta)^{\mathrm{r}}(C_\beta(z)) = 1$ for every $\beta \in [0, 1]$, then the mixture
`M_z.bind K_z` belongs to `possibilisticCredalSet (π z)`. -/
theorem bind_mem_possibilisticCredalSet_of_kernel_confidenceSet {Z TT : Type*}
    [MeasurableSpace TT] {π : Z → TT → ℝ} {z : Z} (hπ : Measurable (π z))
    (h01 : ∀ θ : TT, 0 ≤ π z θ ∧ π z θ ≤ 1)
    {M_z : Measure ℝ} [IsProbabilityMeasure M_z] (hM_supp : M_z (Icc (0 : ℝ) 1) = 1)
    (hM_dom : StochasticallyLe (TauCeti.Probability.uniformMeasure 0 1) M_z)
    {K_z : Kernel ℝ TT} [IsMarkovKernel K_z]
    (hK_conf : ∀ β ∈ Icc (0 : ℝ) 1, (K_z β).real (imConfidenceSet π β z) = 1) :
    M_z.bind K_z ∈ possibilisticCredalSet (π z) := by
  have hcompl0 : M_z (Icc (0 : ℝ) 1)ᶜ = 0 := by
    have hprob := prob_compl_eq_one_sub
      (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1)) (μ := M_z)
    rw [hM_supp, tsub_self] at hprob; exact hprob
  rw [mem_imCredalSet_iff_imConfidenceSet hπ h01]; intro α hα
  have hsplit := bind_imConfidenceSet_lintegral_split hπ hcompl0 hK_conf α
  have hge : ENNReal.ofReal (1 - α) ≤ (M_z.bind K_z) (imConfidenceSet π α z) := by
    calc ENNReal.ofReal (1 - α)
        = (TauCeti.Probability.uniformMeasure 0 1) (Ici α) := by
            rw [TauCeti.Probability.uniformMeasure_Ici zero_lt_one hα.1, sub_zero, div_one]
      _ ≤ M_z (Ici α) := hM_dom α
      _ ≤ M_z (Ici α) + ∫⁻ β in Iio α, K_z β (imConfidenceSet π α z) ∂M_z := le_self_add
      _ = (M_z.bind K_z) (imConfidenceSet π α z) := hsplit.symm
  rw [measureReal_def, ← ENNReal.toReal_ofReal (sub_nonneg.mpr hα.2)]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hge

/-- **Mixture Disintegration Characterization of the Possibilistic Credal Set**: on a standard Borel
parameter space $\mathbb{T}$ where `imConfidenceSet π 1 z` is nonempty and $\pi_z : \mathbb{T} \to
[0, 1]$ is measurable, $Q_z \in \mathcal{C}(\pi_z)$ if and only if $Q_z = M_z.\mathrm{bind}\;K_z$
for a probability measure $M_z$ on $[0, 1]$ stochastically dominating $\mathrm{Unif}(0, 1)$ and a
Markov kernel $K_z$ fully supported on $C_\beta(z)$ for every $\beta \in [0, 1]$. -/
theorem mem_possibilisticCredalSet_iff_exists_mixture {Z TT : Type*}
    [MeasurableSpace TT] [StandardBorelSpace TT] {π : Z → TT → ℝ} {z : Z}
    (hπ : Measurable (π z)) (h01 : ∀ θ : TT, 0 ≤ π z θ ∧ π z θ ≤ 1)
    (hmax : (imConfidenceSet π 1 z).Nonempty) {Q_z : Measure TT} :
    Q_z ∈ possibilisticCredalSet (π z) ↔
      ∃ (M_z : Measure ℝ) (K_z : Kernel ℝ TT),
        IsProbabilityMeasure M_z ∧ M_z (Icc (0 : ℝ) 1) = 1 ∧
          StochasticallyLe (TauCeti.Probability.uniformMeasure 0 1) M_z ∧
          IsMarkovKernel K_z ∧
          (∀ β ∈ Icc (0 : ℝ) 1, (K_z β).real (imConfidenceSet π β z) = 1) ∧
          Q_z = M_z.bind K_z := by
  refine ⟨fun hQ ↦ ?_, ?_⟩
  · obtain ⟨θ₁, hθ₁⟩ := hmax
    have hne : Nonempty TT := ⟨θ₁⟩
    have hQ_prob : IsProbabilityMeasure Q_z := (mem_possibilisticCredalSet_iff.mp hQ).1
    let f : TT → ℝ × TT := fun θ ↦ (π z θ, θ)
    have hf_meas : Measurable f := hπ.prodMk measurable_id
    let ρ : Measure (ℝ × TT) := Q_z.map f
    have hρ_prob : IsProbabilityMeasure ρ :=
      (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr hQ_prob
    let M_z : Measure ℝ := Q_z.map (π z)
    have hM_prob : IsProbabilityMeasure M_z :=
      (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr hQ_prob
    have hρ_fst : ρ.fst = M_z := by rw [Measure.fst, Measure.map_map measurable_fst hf_meas]; rfl
    have hρ_snd : ρ.snd = Q_z := by
      rw [Measure.snd, Measure.map_map measurable_snd hf_meas]; exact Measure.map_id
    have hM_supp : M_z (Icc (0 : ℝ) 1) = 1 := by
      rw [Measure.map_apply hπ measurableSet_Icc]
      have huniv : π z ⁻¹' Icc (0 : ℝ) 1 = univ := eq_univ_of_forall fun θ ↦ h01 θ
      rw [huniv, measure_univ]
    have hM_dom : StochasticallyLe (TauCeti.Probability.uniformMeasure 0 1) M_z := fun t ↦ by
      by_cases ht0 : t < 0
      · have hM1 : M_z (Ici t) = 1 := by
          rw [Measure.map_apply hπ measurableSet_Ici]
          have huniv : π z ⁻¹' Ici t = univ :=
            eq_univ_of_forall fun θ ↦ mem_Ici.mpr (ht0.le.trans (h01 θ).1)
          rw [huniv, measure_univ]
        rw [hM1]; exact prob_le_one
      · push Not at ht0
        by_cases ht1 : t ≤ 1
        · rw [TauCeti.Probability.uniformMeasure_Ici zero_lt_one ht0, sub_zero, div_one,
            Measure.map_apply hπ measurableSet_Ici]
          have hpre : π z ⁻¹' Ici t = imConfidenceSet π t z := by ext θ; simp [imConfidenceSet_def]
          rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top Q_z _), ← measureReal_def]
          exact ENNReal.ofReal_le_ofReal
            ((mem_imCredalSet_iff_imConfidenceSet hπ h01).mp hQ t ⟨ht0, ht1⟩)
        · push Not at ht1
          have hU0 : (TauCeti.Probability.uniformMeasure 0 1) (Ici t) = 0 := by
            rw [TauCeti.Probability.uniformMeasure_apply]
            have hinter : Ici t ∩ Ioc (0 : ℝ) 1 = ∅ :=
              eq_empty_of_forall_notMem fun x ⟨hx1, hx2⟩ ↦ not_lt_of_ge hx2.2 (ht1.trans_le hx1)
            rw [hinter, measure_empty, mul_zero]
          rw [hU0]; exact zero_le
    let K₀ : Kernel ℝ TT := ρ.condKernel
    let D : Set (ℝ × TT) := {p : ℝ × TT | p.1 ≤ π z p.2}
    have hD_meas : MeasurableSet D := measurableSet_le measurable_fst (hπ.comp measurable_snd)
    have hρ_ae : ∀ᵐ p ∂ρ, p ∈ D := by
      rw [ae_iff]; change (Q_z.map f) Dᶜ = 0; rw [Measure.map_apply hf_meas hD_meas.compl]
      have hempty : f ⁻¹' Dᶜ = ∅ :=
        eq_empty_of_forall_notMem fun θ hθ ↦ hθ (mem_ofPred.mpr (le_refl (π z θ)))
      rw [hempty, measure_empty]
    have hdis : M_z ⊗ₘ K₀ = ρ := by rw [← hρ_fst]; exact Measure.disintegrate ρ K₀
    have hK₀_ae_one : ∀ᵐ β ∂M_z, K₀ β (Prod.mk β ⁻¹' D) = 1 := by
      have hae2 := (Measure.ae_compProd_iff hD_meas).mp (hdis.symm ▸ hρ_ae)
      filter_upwards [hae2] with β hβ using prob_eq_one_of_ae_mem hβ
    let G : Set ℝ := {β : ℝ | K₀ β (Prod.mk β ⁻¹' D) = 1}
    have hG_meas : MeasurableSet G :=
      (Kernel.measurable_kernel_prodMk_left hD_meas) (measurableSet_singleton 1)
    classical
    let K_z : Kernel ℝ TT := Kernel.piecewise hG_meas K₀ (Kernel.const ℝ (Measure.dirac θ₁))
    have hK_mk : IsMarkovKernel K_z := inferInstance
    have hK_ae : (K₀ : ℝ → Measure TT) =ᵐ[M_z] K_z := by
      filter_upwards [hK₀_ae_one] with β hβ
      have hmem : β ∈ G := mem_ofPred_eq.mpr hβ
      simp [K_z, Kernel.piecewise_apply, hmem]
    have hbind_eq : Q_z = M_z.bind K_z := by
      calc Q_z = ρ.snd := hρ_snd.symm
        _ = (M_z ⊗ₘ K₀).snd := by rw [hdis]
        _ = M_z.bind K₀ := Measure.snd_compProd M_z K₀
        _ = M_z.bind K_z := Measure.bind_congr_right hK_ae
    have hK_conf : ∀ β ∈ Icc (0 : ℝ) 1, (K_z β).real (imConfidenceSet π β z) = 1 := fun β hβ ↦ by
      have hpre : imConfidenceSet π β z = Prod.mk β ⁻¹' D := by
        ext θ; simp [imConfidenceSet_def, D]
      rw [measureReal_def, Kernel.piecewise_apply]
      split_ifs with hmem
      · rw [hpre, mem_ofPred_eq.mp hmem, ENNReal.toReal_one]
      · have hθ₁_mem : θ₁ ∈ imConfidenceSet π β z :=
          mem_imConfidenceSet_iff.mpr (hβ.2.trans (mem_imConfidenceSet_iff.mp hθ₁))
        have hmC : MeasurableSet (imConfidenceSet π β z) := by
          rw [imConfidenceSet_def]; exact measurableSet_Ici.preimage hπ
        rw [Kernel.const_apply, Measure.dirac_apply' θ₁ hmC, indicator_of_mem hθ₁_mem,
          Pi.one_apply, ENNReal.toReal_one]
    exact ⟨M_z, K_z, hM_prob, hM_supp, hM_dom, hK_mk, hK_conf, hbind_eq⟩
  · rintro ⟨M_z, K_z, hM_prob, hM_supp, hM_dom, hK_mk, hK_conf, rfl⟩
    exact bind_mem_possibilisticCredalSet_of_kernel_confidenceSet hπ h01 hM_supp hM_dom hK_conf

/-- **Mixture Equality Characterization for Inner Probabilistic Approximations**: for any mixture
$M_z.\mathrm{bind}\;K_z$ with $M_z([0, 1]) = 1$, $\mathrm{Unif}(0, 1) \preceq_{\mathrm{st}} M_z$,
and $(K_z\;\beta)^{\mathrm{r}}(C_\beta(z)) = 1$ on $[0, 1]$, `IsInnerProbabilisticApprox π z
(M_z.bind K_z)` holds if and only if $M_z = \mathrm{Unif}(0, 1)$ and for every $\alpha \in [0, 1]$,
$(K_z\;\beta)^{\mathrm{r}}(C_\alpha(z)) = 0$ for $M_z$-almost every $\beta < \alpha$. -/
theorem isInnerProbabilisticApprox_bind_iff {Z TT : Type*} [MeasurableSpace TT]
    {π : Z → TT → ℝ} {z : Z} (hπ : Measurable (π z))
    (h01 : ∀ θ : TT, 0 ≤ π z θ ∧ π z θ ≤ 1)
    {M_z : Measure ℝ} [IsProbabilityMeasure M_z] (hM_supp : M_z (Icc (0 : ℝ) 1) = 1)
    (hM_dom : StochasticallyLe (TauCeti.Probability.uniformMeasure 0 1) M_z)
    {K_z : Kernel ℝ TT} [IsMarkovKernel K_z]
    (hK_conf : ∀ β ∈ Icc (0 : ℝ) 1, (K_z β).real (imConfidenceSet π β z) = 1) :
    IsInnerProbabilisticApprox π z (M_z.bind K_z) ↔
      M_z = TauCeti.Probability.uniformMeasure 0 1 ∧
        ∀ α ∈ Icc (0 : ℝ) 1, ∀ᵐ β ∂M_z, β < α → (K_z β).real (imConfidenceSet π α z) = 0 := by
  have hcompl0 : M_z (Icc (0 : ℝ) 1)ᶜ = 0 := by
    have hprob := prob_compl_eq_one_sub
      (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1)) (μ := M_z)
    rw [hM_supp, tsub_self] at hprob; exact hprob
  have hcredal : M_z.bind K_z ∈ possibilisticCredalSet (π z) :=
    bind_mem_possibilisticCredalSet_of_kernel_confidenceSet hπ h01 hM_supp hM_dom hK_conf
  refine ⟨fun hinner ↦ ?_, fun ⟨hM_eq, hzero⟩ ↦ ⟨hcredal, fun α hα ↦ ?_⟩⟩
  · have hboth : ∀ α ∈ Icc (0 : ℝ) 1,
        M_z (Ici α) = ENNReal.ofReal (1 - α) ∧
          ∫⁻ β in Iio α, K_z β (imConfidenceSet π α z) ∂M_z = 0 := fun α hα ↦ by
      have hsplit := bind_imConfidenceSet_lintegral_split hπ hcompl0 hK_conf α
      have htot : (M_z.bind K_z) (imConfidenceSet π α z) = ENNReal.ofReal (1 - α) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, hinner.2 α hα]
      rw [htot] at hsplit
      have hge : ENNReal.ofReal (1 - α) ≤ M_z (Ici α) := by
        calc ENNReal.ofReal (1 - α)
            = (TauCeti.Probability.uniformMeasure 0 1) (Ici α) := by
                rw [TauCeti.Probability.uniformMeasure_Ici zero_lt_one hα.1, sub_zero, div_one]
          _ ≤ M_z (Ici α) := hM_dom α
      have hfin1 : M_z (Ici α) ≠ ⊤ := measure_ne_top _ _
      have hfin2 : (∫⁻ β in Iio α, K_z β (imConfidenceSet π α z) ∂M_z) ≠ ⊤ :=
        ne_of_lt ((setLIntegral_le_lintegral _ _).trans_lt
          ((lintegral_mono fun _ ↦ prob_le_one).trans_lt (by simp)))
      have hr : (M_z (Ici α)).toReal +
          (∫⁻ β in Iio α, K_z β (imConfidenceSet π α z) ∂M_z).toReal = 1 - α := by
        rw [← ENNReal.toReal_add hfin1 hfin2, ← hsplit,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hα.2)]
      have hge_r : 1 - α ≤ (M_z (Ici α)).toReal := by
        rw [← ENNReal.toReal_ofReal (sub_nonneg.mpr hα.2)]; exact ENNReal.toReal_mono hfin1 hge
      have hnn_int : 0 ≤ (∫⁻ β in Iio α, K_z β (imConfidenceSet π α z) ∂M_z).toReal :=
        ENNReal.toReal_nonneg
      have heq1 : (M_z (Ici α)).toReal = 1 - α := by linarith
      have heq2 : (∫⁻ β in Iio α, K_z β (imConfidenceSet π α z) ∂M_z).toReal = 0 := by linarith
      exact ⟨by rw [← ENNReal.ofReal_toReal hfin1, heq1],
        (ENNReal.toReal_eq_zero_iff _).mp heq2 |>.resolve_right hfin2⟩
    refine ⟨eq_uniformMeasure_zero_one_of_Ici hM_supp (fun α hα ↦ (hboth α hα).1), fun α hα ↦ ?_⟩
    have hmC : MeasurableSet (imConfidenceSet π α z) := by
      rw [imConfidenceSet_def]; exact measurableSet_Ici.preimage hπ
    have hae0 := (setLIntegral_eq_zero_iff measurableSet_Iio (K_z.measurable_coe hmC)).mp
      (hboth α hα).2
    filter_upwards [hae0] with β hβ hlt
    rw [measureReal_def, hβ hlt, ENNReal.toReal_zero]
  · have hsplit := bind_imConfidenceSet_lintegral_split hπ hcompl0 hK_conf α
    have hmC : MeasurableSet (imConfidenceSet π α z) := by
      rw [imConfidenceSet_def]; exact measurableSet_Ici.preimage hπ
    have hint0 : ∫⁻ β in Iio α, K_z β (imConfidenceSet π α z) ∂M_z = 0 := by
      rw [setLIntegral_eq_zero_iff measurableSet_Iio (K_z.measurable_coe hmC)]
      filter_upwards [hzero α hα] with β hβ hlt
      have hr := hβ hlt; rw [measureReal_def] at hr
      exact ((ENNReal.toReal_eq_zero_iff _).mp hr).resolve_right (measure_ne_top _ _)
    have hIci : M_z (Ici α) = ENNReal.ofReal (1 - α) := by
      rw [hM_eq, TauCeti.Probability.uniformMeasure_Ici zero_lt_one hα.1, sub_zero, div_one]
    rw [measureReal_def, hsplit, hint0, add_zero, hIci,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hα.2)]

/-- **Level-Set Concentration Characterization of Inner Probabilistic Approximations**: in the
credal mixture representation $M_z.\mathrm{bind}\;K_z$, `IsInnerProbabilisticApprox π z (M_z.bind
K_z)` holds if and only if $M_z = \mathrm{Unif}(0, 1)$ and $K_z\;\beta$ concentrates full mass $1$
on the contour level set $\{\theta \in \mathbb{T} \mid \pi_z(\theta) = \beta\}$ for
$\mathrm{Unif}(0, 1)$-almost every $\beta$. -/
theorem isInnerProbabilisticApprox_bind_iff_ae_levelSet {Z TT : Type*} [MeasurableSpace TT]
    {π : Z → TT → ℝ} {z : Z} (hπ : Measurable (π z))
    (h01 : ∀ θ : TT, 0 ≤ π z θ ∧ π z θ ≤ 1)
    {M_z : Measure ℝ} [IsProbabilityMeasure M_z] (hM_supp : M_z (Icc (0 : ℝ) 1) = 1)
    (hM_dom : StochasticallyLe (TauCeti.Probability.uniformMeasure 0 1) M_z)
    {K_z : Kernel ℝ TT} [IsMarkovKernel K_z]
    (hK_conf : ∀ β ∈ Icc (0 : ℝ) 1, (K_z β).real (imConfidenceSet π β z) = 1) :
    IsInnerProbabilisticApprox π z (M_z.bind K_z) ↔
      M_z = TauCeti.Probability.uniformMeasure 0 1 ∧
        ∀ᵐ β ∂(TauCeti.Probability.uniformMeasure 0 1),
          (K_z β).real {θ : TT | π z θ = β} = 1 := by
  rw [isInnerProbabilisticApprox_bind_iff hπ h01 hM_supp hM_dom hK_conf]
  refine and_congr_right fun hM_eq ↦ ?_
  rw [hM_eq]
  let U : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hU_Ioc : ∀ᵐ β ∂U, β ∈ Ioc (0 : ℝ) 1 := by
    rw [ae_iff]; change U (Ioc (0 : ℝ) 1)ᶜ = 0
    rw [TauCeti.Probability.uniformMeasure_apply, compl_inter_self, measure_empty, mul_zero]
  refine ⟨fun hall ↦ ?_, fun hlevel α hα ↦ ?_⟩
  · have hrat : ∀ q : ℚ, ∀ᵐ β ∂U, (q : ℝ) ∈ Icc (0 : ℝ) 1 → β < (q : ℝ) →
        K_z β (imConfidenceSet π (q : ℝ) z) = 0 := fun q ↦ by
      by_cases hq : (q : ℝ) ∈ Icc (0 : ℝ) 1
      · filter_upwards [hall (q : ℝ) hq] with β hβ _ hlt
        have hr := hβ hlt; rw [measureReal_def] at hr
        exact ((ENNReal.toReal_eq_zero_iff _).mp hr).resolve_right (measure_ne_top _ _)
      · exact Eventually.of_forall fun _ hmem ↦ False.elim (hq hmem)
    filter_upwards [hU_Ioc, ae_all_iff.mpr hrat] with β hβ hβ_rat
    have hstrict0 : K_z β {θ : TT | β < π z θ} = 0 := by
      let S_rat : Set ℚ := {q : ℚ | β < (q : ℝ) ∧ (q : ℝ) ≤ 1}
      have hcov : {θ : TT | β < π z θ} ⊆ ⋃ q : S_rat, imConfidenceSet π (q.1 : ℝ) z :=
        fun θ hθ ↦ by
          obtain ⟨q, hβq, hqπ⟩ := exists_rat_btwn (mem_ofPred_eq.mp hθ)
          have hq1 : (q : ℝ) ≤ 1 := hqπ.le.trans (h01 θ).2
          exact mem_iUnion.mpr ⟨⟨q, hβq, hq1⟩, mem_imConfidenceSet_iff.mpr hqπ.le⟩
      refine measure_mono_null hcov (measure_iUnion_null fun q ↦ ?_)
      exact hβ_rat q.1 ⟨(hβ.1.trans q.2.1).le, q.2.2⟩ q.2.1
    have hpart : imConfidenceSet π β z = {θ : TT | π z θ = β} ∪ {θ : TT | β < π z θ} := by
      ext θ; simp [imConfidenceSet_def, le_iff_eq_or_lt, eq_comm]
    have hle1 : (1 : ℝ) ≤ (K_z β).real {θ : TT | π z θ = β} := by
      have hc1 : (K_z β).real (imConfidenceSet π β z) = 1 := hK_conf β ⟨hβ.1.le, hβ.2⟩
      rw [hpart] at hc1
      have hu := measureReal_union_le {θ : TT | π z θ = β} {θ : TT | β < π z θ} (μ := K_z β)
      have hs0 : (K_z β).real {θ : TT | β < π z θ} = 0 := by simp [measureReal_def, hstrict0]
      linarith
    exact le_antisymm measureReal_le_one hle1
  · filter_upwards [hlevel] with β hβ hlt
    have hm_eq : MeasurableSet {θ : TT | π z θ = β} := (measurableSet_singleton β).preimage hπ
    have hcompl0 : (K_z β).real {θ : TT | π z θ = β}ᶜ = 0 := by
      rw [probReal_compl_eq_one_sub hm_eq, hβ, sub_self]
    have hsub : imConfidenceSet π α z ⊆ {θ : TT | π z θ = β}ᶜ := fun θ hθ heq ↦ by
      have hge : α ≤ π z θ := mem_imConfidenceSet_iff.mp hθ
      have heq' : π z θ = β := mem_ofPred_eq.mp heq
      linarith
    exact le_antisymm ((measureReal_mono hsub).trans_eq hcompl0) measureReal_nonneg

end MixtureCharacterization

/-! ### 4. Appendix A: Possibility Primer Bridges and Comonotonicity Sharpness -/

section PossibilityPrimer

/-- Universal necessity lower bound $1 - \alpha \le \mathrm{Nec}_{\pi_z}(C_\alpha(z))$ on the IM
confidence set for every $\alpha \ge 0$. -/
theorem one_sub_le_necessity_imConfidenceSet {Z TT : Type*} (π : Z → TT → ℝ) (z : Z)
    {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ conjugateNecessity (π z) (imConfidenceSet π α z) := by
  rw [imConfidenceSet_def]; exact one_sub_le_conjugateNecessity_weakCut (π z) hα

/-- Exact necessity evaluation $\mathrm{Nec}_{\pi_z}(C_\alpha(z)) = 1 - \alpha$ when the strict
sublevel supremum $\sup\{\pi_z(\theta) \mid \pi_z(\theta) < \alpha\}$ equals $\alpha$. -/
theorem necessity_imConfidenceSet_eq_one_sub {Z TT : Type*} {π : Z → TT → ℝ} {z : Z} {α : ℝ}
    (hsup : sSup (π z '' {θ : TT | π z θ < α}) = α) :
    conjugateNecessity (π z) (imConfidenceSet π α z) = 1 - α := by
  rw [imConfidenceSet_def]; exact conjugateNecessity_weakCut_eq_one_sub hsup

/-- Discrete-gap witness: on the constant possibility contour $\pi_z \equiv 1$ at $\alpha = 1 / 2$,
`conjugateNecessity (π z) (imConfidenceSet π (1 / 2) z) = 1 > 1 - 1 / 2`. -/
theorem exists_strict_gt_necessity_imConfidenceSet :
    let π : Unit → Unit → ℝ := fun _ _ ↦ 1
    IsPossibilityContour (π ()) ∧
      (1 : ℝ) - 1 / 2 < conjugateNecessity (π ()) (imConfidenceSet π (1 / 2) ()) := by
  intro π
  refine ⟨isPossibilityContour_of_exists_eq_one (fun _ ↦ ⟨zero_le_one, le_rfl⟩) ⟨(), rfl⟩, ?_⟩
  have huniv : imConfidenceSet π (1 / 2) () = univ :=
    eq_univ_of_forall fun _ ↦ mem_imConfidenceSet_iff.mpr (by norm_num [π])
  rw [huniv, conjugateNecessity_univ]; norm_num

/-- **Probability-to-Possibility Self-Containment and Comonotone Credal Minimality**: for any
probability measure $P$ on $Z$ and measurable ranking/density $f : Z \to \mathbb{R}$,
`P ∈ possibilisticCredalSet (probToPossTransform P f)` and
`possibilisticCredalSet (probToPossTransform P f) ⊆ possibilisticCredalSet π'` for every bounded
contour $\pi'$ comonotone with $f$ containing $P$ in its credal set. -/
theorem probToPoss_mem_credalSet_and_subset_comonotone {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {f : Z → ℝ} (hf : Measurable f) :
    P ∈ possibilisticCredalSet (probToPossTransform P f) ∧
      ∀ π' : Z → ℝ, BddAbove (Set.range π') →
        (∀ w z : Z, f w ≤ f z → π' w ≤ π' z) →
        P ∈ possibilisticCredalSet π' →
        possibilisticCredalSet (probToPossTransform P f) ⊆ possibilisticCredalSet π' :=
  ⟨self_mem_possibilisticCredalSet_probToPossTransform P hf,
    fun _ hbdd hcomo hP ↦ possibilisticCredalSet_probToPossTransform_subset hf hbdd hcomo hP⟩

/-- **Counterexample to Unqualified Credal Minimality Without Comonotonicity**: for
$P = \mathcal{N}(0, 1)$ with Lebesgue density $f = \phi_{0, 1}$ and possibility contour
$\pi'(z) = \Phi(z)$, $P \in \mathcal{C}(\pi')$ yet
$\delta_0 \in \mathcal{C}(\pi_{P, f}) \setminus \mathcal{C}(\pi')$. -/
theorem not_probToPoss_credalSet_subset_all_contours :
    let P : Measure ℝ := gaussianReal 0 1
    let f : ℝ → ℝ := gaussianPDFReal 0 1
    let π' : ℝ → ℝ := cdf P
    P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
      IsPossibilityContour π' ∧ P ∈ possibilisticCredalSet π' ∧
      Measure.dirac (0 : ℝ) ∈ possibilisticCredalSet (probToPossTransform P f) ∧
      Measure.dirac (0 : ℝ) ∉ possibilisticCredalSet π' ∧
      ¬ (possibilisticCredalSet (probToPossTransform P f) ⊆ possibilisticCredalSet π') :=
  not_forall_possibilisticCredalSet_probToPossTransform_subset_gaussian

/-- **Gaussian Possibility Outer Approximation on $\mathbb{R}^d$**: for $d \ge 1$ and
positive-definite covariance $S$, `gaussianPossibilityContour m S` contains
`multivariateGaussian m S` in its credal set, minimizes the credal set among bounded contours
comonotone with `multivariateGaussianPDFReal m S`, and equals the central $\chi^2(d)$ survival
probability at `mahalanobisForm S (y - m)`. -/
theorem gaussianPossibilityContour_credal_and_chiSquared {d : ℕ} [NeZero d]
    (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    IsPossibilityContour (gaussianPossibilityContour m S) ∧
      multivariateGaussian m S ∈ possibilisticCredalSet (gaussianPossibilityContour m S) ∧
      (∀ π' : EuclideanSpace ℝ (Fin d) → ℝ, BddAbove (Set.range π') →
        (∀ w y, TauCeti.Probability.multivariateGaussianPDFReal m S w ≤
          TauCeti.Probability.multivariateGaussianPDFReal m S y → π' w ≤ π' y) →
        multivariateGaussian m S ∈ possibilisticCredalSet π' →
        possibilisticCredalSet (gaussianPossibilityContour m S) ⊆ possibilisticCredalSet π') ∧
      ∀ y : EuclideanSpace ℝ (Fin d),
        gaussianPossibilityContour m S y =
          1 - cdf (TauCeti.Probability.chiSquaredMeasure d) (mahalanobisForm S (y - m)) := by
  have hne : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  have heq : gaussianPossibilityContour m S =
      probToPossTransform (multivariateGaussian m S)
        (TauCeti.Probability.multivariateGaussianPDFReal m S) :=
    funext (gaussianPossibilityContour_def m S)
  refine ⟨isPossibilityContour_gaussianPossibilityContour m S, ?_, ?_, fun y ↦ ?_⟩
  · rw [heq]
    exact self_mem_possibilisticCredalSet_probToPossTransform (multivariateGaussian m S)
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S)
  · intro π' hbdd hcomo hmem
    rw [heq]
    exact possibilisticCredalSet_probToPossTransform_subset
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S) hbdd hcomo hmem
  · simpa [Fintype.card_fin] using gaussianPossibilityContour_eq_one_sub_cdf_chiSquared m hS y

end PossibilityPrimer

end Papers.arxiv_2507_09007

end
