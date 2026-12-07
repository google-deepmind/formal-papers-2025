module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Zoen-Git Hiew, Tongseok Lim, Brendan
   Pass, Marcelo Cruz de Souza, "Data denoising with self consistency, variance maximization,
   and the Kantorovich dominance", arXiv:2502.02925 (v2), https://arxiv.org/abs/2502.02925.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02925.Defs
public import Papers.arxiv_2502_02925.KantorovichDominance
public import Papers.arxiv_2502_02925.KantorovichOptimization
import all Papers.arxiv_2502_02925.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Counterexamples and Repaired Statements for Source Discrepancies (`arxiv:2502.02925`)

Self-contained one-dimensional counterexamples on the canonical Wasserstein space
`W2Space 1 = TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1))`, satisfying every standing
and local assumption of Joshua Zoen-Git Hiew, Tongseok Lim, Brendan Pass, and Marcelo Cruz de
Souza, *"Data denoising with self consistency, variance maximization, and the Kantorovich
dominance"* (`arXiv:2502.02925v2`), together with the sharp repaired theorems proved under
standard Lean axioms.

## Source discrepancies verified

1. **Denoising recovery bound without $\Omega$-support (Section 4, Theorem 4.1(ii),
   `KantorovichOrder-SIMODS-ver3.tex`, lines 826–830, `arXiv:2502.02925v2`)**:
   On $\Omega = \overline{B}_1(0) \subset \mathbb{R}^1$ and
   $\nu = \sigma_1 \in \mathcal{P}_{2,0}(\Omega)$, the rational two-shell measure
   $\rho = \frac{8}{11}\sigma_{9/10} + \frac{3}{11}\sigma_{6/5}$ (`denoisingCounterexampleRho`)
   satisfies $\rho \in \mathcal{M}_\nu^K \cap \mathcal{P}_{2,0}(\mathbb{R}^1)$ with
   $\mathcal{W}_2^2(\rho, \nu) = \frac{1}{55} = \int |y|^2\,d\nu - \int |z|^2\,d\rho$, while on
   the $\mathcal{W}_2$-closed domain $\mathcal{D} = \{\delta_0, \rho\}$ problem `(12)` has unique
   maximizer $\mu^* = \delta_0$ and
   $\mathcal{W}_2(\mu^*, \rho) = \sqrt{54/55} > 2/\sqrt{55} =
   \sqrt{\int |y|^2\,d\nu - \int |z|^2\,d\rho} + \mathcal{W}_2(\nu, \rho)$
   (`denoisingCounterexample_strict_violation`,
   `exists_denoising_bound_counterexample_without_support`). Adding
   $\rho \in \mathcal{P}_2(\Omega)$ restores the bound (`kdrOptSet_denoising_bound_repaired`).
2. **Domain $\mathcal{W}_2$-closedness in stability (Section 2 Proposition `Stability of the
   relaxed problem`, lines 646–648, and Section 4.1 Theorem 4.5 `thm:stability`, lines 868–870,
   `arXiv:2502.02925v2`)**:
   The contraction-closed domain $\mathcal{D} = \{c_\#\nu \mid c \in [0, 1)\}$
   (`openContractionDomain`) satisfies both `IsApproachableFromInterior` and
   `IsApproachableFromInteriorIn` on $\Omega = \overline{B}_1(0)$, and for
   $\nu_n = (1 - \frac{1}{n+2})_\#\nu \to \nu$ the sequence $\mu_n = \nu_n$ belongs to both
   `relaxedOptSet` and `kdrOptSet` while its limit $\nu$ belongs to neither
   (`exists_relaxedOptSet_stability_counterexample_without_isClosed`,
   `exists_kdrOptSet_stability_counterexample_without_isClosed`). Adding `IsClosed D` repairs
   the relaxed stability proposition (`relaxedOptSet_stability_repaired`).
3. **$\Omega$-support of interior approximants in stability (Section 4.1 Definition 4.2 and
   Theorem 4.5, lines 849–851 and 868–877, `arXiv:2502.02925v2`)**:
   Even when $\mathcal{D}$ is $\mathcal{W}_2$-compact and $\mathcal{W}_2$-closed
   (`errataClosedStabilityDomain`), $\Omega = \overline{B}_1(0)$ is compact, convex, and contains
   $0$, $\nu, \nu_n \in \mathcal{P}_{2,0}(\Omega)$ with $\nu_n \to \nu$, and Definition 4.2
   (`IsApproachableFromInterior`) holds via exterior two-shell approximants
   $\xi_m = \frac{9}{10}\sigma_{1-\varepsilon_m} + \frac{1}{10}\sigma_{1+\varepsilon_m} \notin
   \mathcal{P}_2(\Omega)$, the unique solutions $\mu_n = \delta_0$ converge to $\delta_0 \notin
   \mathrm{kdrOptSet}(\mathcal{D}, \nu, \Omega)$
   (`exists_kdrOptSet_stability_counterexample_without_interior_support`). Requiring
   `IsClosed D` and $\Omega$-supported interior approximants (`IsApproachableFromInteriorIn`,
   automatically satisfied by contraction-closed domains on convex $\Omega \ni 0$) restores
   stability (`kdrOptSet_stability_repaired`,
   `kdrOptSet_stability_of_isClosedUnderContractions_repaired`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open scoped Papers.arxiv_2502_02925

namespace Papers.arxiv_2502_02925

section StandingOneDimSetup

/-- Closed unit ball $\overline{B}_1(0) \subset \mathbb{R}^1$, a compact convex set containing
the origin. -/
def errataOmega : Set (Euc 1) :=
  Metric.closedBall (0 : Euc 1) 1

/-- Definitional unfolding of `errataOmega`. -/
theorem errataOmega_def : errataOmega = Metric.closedBall (0 : Euc 1) 1 := by rfl

/-- Membership criterion for `errataOmega`. -/
@[simp, grind =]
theorem mem_errataOmega_iff {x : Euc 1} : x ∈ errataOmega ↔ ‖x‖ ≤ 1 := by
  rw [errataOmega_def, Metric.mem_closedBall, dist_zero_right]

/-- `errataOmega` is compact in $\mathbb{R}^1$. -/
theorem isCompact_errataOmega : IsCompact errataOmega := by
  rw [errataOmega_def]
  exact isCompact_closedBall (0 : Euc 1) 1

/-- `errataOmega` is closed in $\mathbb{R}^1$. -/
theorem isClosed_errataOmega : IsClosed errataOmega := by
  rw [errataOmega_def]
  exact Metric.isClosed_closedBall

/-- `errataOmega` is convex over $\mathbb{R}$. -/
theorem convex_errataOmega : Convex ℝ errataOmega := by
  rw [errataOmega_def]
  exact convex_closedBall (0 : Euc 1) 1

/-- `errataOmega` contains the origin. -/
theorem zero_mem_errataOmega : (0 : Euc 1) ∈ errataOmega := by
  rw [mem_errataOmega_iff, norm_zero]
  exact zero_le_one

/-- Canonical unit-sphere reference measure $\nu = \sigma_1 \in \mathcal{P}_{2,0}(\Omega)$ in
dimension one. -/
def errataNu : W2Space 1 :=
  sphereMeasure 1 1

/-- Definitional unfolding of `errataNu`. -/
theorem errataNu_def : errataNu = sphereMeasure 1 1 := by rfl

/-- `errataNu` is centered. -/
theorem isCentered_errataNu : isCentered errataNu := by
  rw [errataNu_def]
  exact isCentered_sphereMeasure 1 1

/-- Unit second moment of `errataNu`. -/
theorem w2SecondMoment_errataNu : w2SecondMoment errataNu = 1 := by
  rw [errataNu_def, w2SecondMoment_sphereMeasure]
  norm_num

/-- Unit variance of `errataNu`. -/
theorem w2Variance_errataNu : w2Variance errataNu = 1 := by
  rw [w2Variance_eq_secondMoment_of_centered isCentered_errataNu, w2SecondMoment_errataNu]

private lemma isSupportedIn_errataOmega_sphereMeasure {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    isSupportedIn errataOmega (sphereMeasure 1 c) := by
  have hf : Measurable (fun u : Metric.sphere (0 : Euc 1) 1 ↦ c • (u : Euc 1)) :=
    ((continuous_const_smul c).comp continuous_subtype_val).measurable
  rw [isSupportedIn_iff, w2Measure_sphereMeasure,
    Measure.map_apply hf isClosed_errataOmega.measurableSet]
  have hpre : (fun u : Metric.sphere (0 : Euc 1) 1 ↦ c • (u : Euc 1)) ⁻¹' errataOmega =
      Set.univ := by
    ext u
    simp only [Set.mem_preimage, mem_errataOmega_iff, Set.mem_univ, iff_true]
    have hu : ‖(u : Euc 1)‖ = 1 := by simp
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0, hu, mul_one]
    exact hc1
  rw [hpre, measure_univ]

/-- `errataNu` is supported in `errataOmega`. -/
theorem isSupportedIn_errataOmega_errataNu : isSupportedIn errataOmega errataNu := by
  rw [errataNu_def]
  exact isSupportedIn_errataOmega_sphereMeasure zero_le_one le_rfl

/-- `errataNu` dominates itself in the Kantorovich dominance relation. -/
theorem kdr_errataNu_self : kdr errataNu errataNu := by
  rw [kdr_iff_w2Sq_le isCentered_errataNu, w2Sq_self, sub_self]

private lemma isSupportedIn_errataOmega_diracW2_zero :
    isSupportedIn errataOmega (diracW2 (0 : Euc 1)) := by
  rw [isSupportedIn_iff, w2Measure_diracW2,
    Measure.dirac_apply' (0 : Euc 1) isClosed_errataOmega.measurableSet,
    Set.indicator_of_mem zero_mem_errataOmega, Pi.one_apply]

private lemma not_isSupportedIn_errataOmega_sphereConvexComb {r R lam : ℝ} (hR : 1 < R)
    (h0 : 0 < lam) (h1 : lam ≤ 1) :
    ¬ isSupportedIn errataOmega (sphereConvexComb 1 r R lam h0.le h1) := by
  intro hsup
  have hcompl := (isSupportedIn_iff_compl_eq_zero isClosed_errataOmega.measurableSet).mp hsup
  rw [sphereConvexComb_def, w2Measure_convexCombW2, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul] at hcompl
  have hf : Measurable (fun u : Metric.sphere (0 : Euc 1) 1 ↦ R • (u : Euc 1)) :=
    ((continuous_const_smul R).comp continuous_subtype_val).measurable
  have hR_compl : w2Measure (sphereMeasure 1 R) errataOmegaᶜ = 1 := by
    rw [w2Measure_sphereMeasure,
      Measure.map_apply hf isClosed_errataOmega.measurableSet.compl]
    have hpre : (fun u : Metric.sphere (0 : Euc 1) 1 ↦ R • (u : Euc 1)) ⁻¹' errataOmegaᶜ =
        Set.univ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_compl_iff, mem_errataOmega_iff, not_le,
        Set.mem_univ, iff_true]
      have hu : ‖(u : Euc 1)‖ = 1 := by simp
      have hR0 : 0 ≤ R := zero_le_one.trans hR.le
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR0, hu, mul_one]
      exact hR
    rw [hpre, measure_univ]
  rw [hR_compl, mul_one] at hcompl
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal lam := ENNReal.ofReal_pos.mpr h0
  have hle : ENNReal.ofReal lam ≤
      ENNReal.ofReal (1 - lam) * w2Measure (sphereMeasure 1 r) errataOmegaᶜ +
        ENNReal.ofReal lam := le_add_self
  exact lt_irrefl (0 : ℝ≥0∞) (hpos.trans_le (hle.trans_eq hcompl))

private lemma isCentered_convexCombW2 {d : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {μ ν : W2Space d} (hμ : isCentered μ) (hν : isCentered ν) :
    isCentered (convexCombW2 ht0 ht1 μ ν) := by
  have hidμ : Integrable (fun x : Euc d ↦ x) (w2Measure μ) := w2Measure_integrable_id μ
  have hidν : Integrable (fun x : Euc d ↦ x) (w2Measure ν) := w2Measure_integrable_id ν
  rw [isCentered_iff, w2Mean_apply, w2Measure_convexCombW2,
    integral_add_measure (hidμ.smul_measure ENNReal.ofReal_ne_top)
      (hidν.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ← w2Mean_apply, ← w2Mean_apply, isCentered_iff.mp hμ, isCentered_iff.mp hν,
    smul_zero, smul_zero, add_zero]

private lemma isCentered_sphereConvexComb (r R lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    isCentered (sphereConvexComb 1 r R lam h0 h1) := by
  rw [sphereConvexComb_def]
  exact isCentered_convexCombW2 h0 h1 (isCentered_sphereMeasure 1 r)
    (isCentered_sphereMeasure 1 R)

private lemma w2Sq_diracW2_zero {d : ℕ} (μ : W2Space d) :
    w2Sq (diracW2 (0 : Euc d)) μ = w2SecondMoment μ := by
  obtain ⟨π, hπ, hπeq⟩ := exists_optimal_coupling_w2Sq (diracW2 (0 : Euc d)) μ
  have hπ' := isCoupling_iff.mp hπ
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hinner : couplingInnerIntegral π = 0 := by
    rw [couplingInnerIntegral_apply, ← Measure.integral_condKernel (integrable_inner_coupling hπ),
      hπ'.fst_eq, w2Measure_diracW2, integral_dirac]
    simp
  rw [hπeq, integral_norm_sub_sq_eq_secondMoment_sub_two_inner hπ, w2SecondMoment_diracW2,
    norm_zero, sq, mul_zero, zero_add, hinner, mul_zero, sub_zero]

private lemma dist_diracW2_zero {d : ℕ} (μ : W2Space d) :
    dist (diracW2 (0 : Euc d)) μ = Real.sqrt (w2SecondMoment μ) := by
  rw [← Real.sqrt_sq dist_nonneg, ← w2Sq_apply, w2Sq_diracW2_zero]

private lemma kdr_diracW2_zero_of_isCentered {d : ℕ} {ν : W2Space d} (hν : isCentered ν) :
    kdr (diracW2 (0 : Euc d)) ν := by
  rw [kdr_iff_w2Sq_le hν, w2Sq_diracW2_zero, w2SecondMoment_diracW2, norm_zero, sq, mul_zero,
    sub_zero]

end StandingOneDimSetup

section DenoisingBoundCounterexample

/-- Rational two-shell probability measure
$\rho = \frac{8}{11}\sigma_{9/10} + \frac{3}{11}\sigma_{6/5} \in \mathcal{P}_{2,0}(\mathbb{R}^1)$
satisfying $\rho \preceq_{\mathrm{K}} \sigma_1$ while putting positive mass outside
$\overline{B}_1(0)$. -/
def denoisingCounterexampleRho : W2Space 1 :=
  sphereConvexComb 1 (9 / 10) (6 / 5) (3 / 11) (by norm_num) (by norm_num)

/-- Definitional unfolding of `denoisingCounterexampleRho`. -/
theorem denoisingCounterexampleRho_def :
    denoisingCounterexampleRho =
      sphereConvexComb 1 (9 / 10) (6 / 5) (3 / 11) (by norm_num) (by norm_num) := by rfl

/-- `denoisingCounterexampleRho` is centered. -/
theorem isCentered_denoisingCounterexampleRho : isCentered denoisingCounterexampleRho := by
  rw [denoisingCounterexampleRho_def]
  exact isCentered_sphereConvexComb (9 / 10) (6 / 5) (3 / 11) (by norm_num) (by norm_num)

/-- Exact second moment $\int |z|^2\,d\rho(z) = \frac{54}{55}$ of `denoisingCounterexampleRho`. -/
theorem w2SecondMoment_denoisingCounterexampleRho :
    w2SecondMoment denoisingCounterexampleRho = 54 / 55 := by
  rw [denoisingCounterexampleRho_def, sphereConvexComb_def, w2SecondMoment_convexCombW2,
    w2SecondMoment_sphereMeasure, w2SecondMoment_sphereMeasure]
  norm_num

/-- Exact squared $2$-Wasserstein distance $\mathcal{W}_2^2(\rho, \nu) = \frac{1}{55}$ between
`denoisingCounterexampleRho` and `errataNu`. -/
theorem w2Sq_denoisingCounterexampleRho_errataNu :
    w2Sq denoisingCounterexampleRho errataNu = 1 / 55 := by
  rw [denoisingCounterexampleRho_def, errataNu_def,
    w2Sq_sphereConvexComb_sphereMeasure_one 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]
  norm_num

/-- `denoisingCounterexampleRho` is dominated by `errataNu` in the Kantorovich dominance
relation. -/
theorem kdr_denoisingCounterexampleRho_errataNu :
    kdr denoisingCounterexampleRho errataNu := by
  rw [kdr_iff_w2Sq_le isCentered_errataNu, w2Sq_denoisingCounterexampleRho_errataNu,
    w2SecondMoment_errataNu, w2SecondMoment_denoisingCounterexampleRho]
  norm_num

/-- `denoisingCounterexampleRho` is not supported in `errataOmega`. -/
theorem not_isSupportedIn_errataOmega_denoisingCounterexampleRho :
    ¬ isSupportedIn errataOmega denoisingCounterexampleRho := by
  rw [denoisingCounterexampleRho_def]
  exact not_isSupportedIn_errataOmega_sphereConvexComb (by norm_num) (by norm_num) (by norm_num)

/-- Two-element $\mathcal{W}_2$-compact domain $\mathcal{D} = \{\delta_0, \rho\}$ in
$\mathcal{P}_2(\mathbb{R}^1)$. -/
def denoisingCounterexampleDomain : Set (W2Space 1) :=
  {diracW2 0, denoisingCounterexampleRho}

/-- Definitional unfolding of `denoisingCounterexampleDomain`. -/
theorem denoisingCounterexampleDomain_def :
    denoisingCounterexampleDomain = {diracW2 0, denoisingCounterexampleRho} := by rfl

/-- Membership criterion for `denoisingCounterexampleDomain`. -/
@[simp, grind =]
theorem mem_denoisingCounterexampleDomain_iff {μ : W2Space 1} :
    μ ∈ denoisingCounterexampleDomain ↔ μ = diracW2 0 ∨ μ = denoisingCounterexampleRho := by
  rw [denoisingCounterexampleDomain_def, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- `denoisingCounterexampleDomain` is compact in $\mathcal{P}_2(\mathbb{R}^1)$. -/
theorem isCompact_denoisingCounterexampleDomain : IsCompact denoisingCounterexampleDomain := by
  rw [denoisingCounterexampleDomain_def]
  exact (isCompact_singleton (x := denoisingCounterexampleRho)).insert (diracW2 0)

/-- `denoisingCounterexampleDomain` is closed in $\mathcal{P}_2(\mathbb{R}^1)$. -/
theorem isClosed_denoisingCounterexampleDomain : IsClosed denoisingCounterexampleDomain :=
  isCompact_denoisingCounterexampleDomain.isClosed

/-- The feasible set $\mathcal{D} \cap \mathcal{M}_{\nu, \Omega}^K$ is nonempty on
`denoisingCounterexampleDomain`. -/
theorem nonempty_denoisingCounterexampleDomain_inter :
    (denoisingCounterexampleDomain ∩ kdrSublevelOn errataNu errataOmega).Nonempty :=
  ⟨diracW2 0, mem_denoisingCounterexampleDomain_iff.mpr (Or.inl rfl),
    mem_kdrSublevelOn_iff.mpr ⟨isSupportedIn_errataOmega_diracW2_zero,
      kdr_diracW2_zero_of_isCentered isCentered_errataNu⟩⟩

/-- On `denoisingCounterexampleDomain`, $\delta_0$ is the unique variance maximizer in
`kdrOptSet`. -/
theorem kdrOptSet_denoisingCounterexampleDomain_eq :
    kdrOptSet denoisingCounterexampleDomain errataNu errataOmega = {diracW2 0} := by
  ext μ
  rw [mem_kdrOptSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hμD, hμΩ, -, -⟩
    rcases mem_denoisingCounterexampleDomain_iff.mp hμD with h0 | hρ
    · exact h0
    · rw [hρ] at hμΩ
      exact False.elim (not_isSupportedIn_errataOmega_denoisingCounterexampleRho hμΩ)
  · rintro rfl
    refine ⟨mem_denoisingCounterexampleDomain_iff.mpr (Or.inl rfl),
      isSupportedIn_errataOmega_diracW2_zero,
      kdr_diracW2_zero_of_isCentered isCentered_errataNu, fun ξ hξD hξΩ _ ↦ ?_⟩
    rcases mem_denoisingCounterexampleDomain_iff.mp hξD with rfl | rfl
    · exact le_rfl
    · exact False.elim (not_isSupportedIn_errataOmega_denoisingCounterexampleRho hξΩ)

/-- $\delta_0$ belongs to `kdrOptSet denoisingCounterexampleDomain errataNu errataOmega`. -/
theorem diracW2_zero_mem_kdrOptSet_denoisingCounterexampleDomain :
    diracW2 0 ∈ kdrOptSet denoisingCounterexampleDomain errataNu errataOmega := by
  rw [kdrOptSet_denoisingCounterexampleDomain_eq, Set.mem_singleton_iff]

/-- Strict failure of the KDR denoising bound when $\rho \in \mathcal{D} \cap \mathcal{M}_\nu^K
\cap \mathcal{P}_{2,0}(\mathbb{R}^1)$ is not required to lie in $\mathcal{P}_2(\Omega)$:
$\sqrt{\int |y|^2\,d\nu - \int |z|^2\,d\rho} + \mathcal{W}_2(\nu, \rho) = 2/\sqrt{55} <
\sqrt{54/55} = \mathcal{W}_2(\delta_0, \rho)$. -/
theorem denoisingCounterexample_strict_violation :
    Real.sqrt (w2SecondMoment errataNu - w2SecondMoment denoisingCounterexampleRho) +
        dist errataNu denoisingCounterexampleRho <
      dist (diracW2 0) denoisingCounterexampleRho := by
  have hdist_νρ : dist errataNu denoisingCounterexampleRho = Real.sqrt (1 / 55) := by
    rw [dist_comm, ← Real.sqrt_sq dist_nonneg, ← w2Sq_apply,
      w2Sq_denoisingCounterexampleRho_errataNu]
  rw [w2SecondMoment_errataNu, w2SecondMoment_denoisingCounterexampleRho, hdist_νρ,
    dist_diracW2_zero, w2SecondMoment_denoisingCounterexampleRho]
  have hsub : (1 : ℝ) - 54 / 55 = 1 / 55 := by norm_num
  rw [hsub]
  have hlt_sq :
      (Real.sqrt (1 / 55) + Real.sqrt (1 / 55)) ^ 2 < (Real.sqrt (54 / 55)) ^ 2 := by
    have htwo : Real.sqrt (1 / 55) + Real.sqrt (1 / 55) = 2 * Real.sqrt (1 / 55) := by ring
    rw [htwo, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hlt_sq

/-- Existence of a genuine counterexample on $\mathcal{P}_2(\mathbb{R}^1)$ satisfying every
standing and local hypothesis of the KDR variance-maximization theorem while violating the
denoising bound in the absence of $\rho \in \mathcal{P}_2(\Omega)$. -/
theorem exists_denoising_bound_counterexample_without_support :
    ∃ (Ω : Set (Euc 1)) (ν : W2Space 1) (D : Set (W2Space 1)) (μStar ρ : W2Space 1),
      IsCompact Ω ∧ Convex ℝ Ω ∧ (0 : Euc 1) ∈ Ω ∧
      isCentered ν ∧ isSupportedIn Ω ν ∧
      IsClosed D ∧ (D ∩ kdrSublevelOn ν Ω).Nonempty ∧
      μStar ∈ kdrOptSet D ν Ω ∧
      ρ ∈ D ∧ kdr ρ ν ∧ isCentered ρ ∧
      ¬ (dist μStar ρ ≤ Real.sqrt (w2SecondMoment ν - w2SecondMoment ρ) + dist ν ρ) :=
  ⟨errataOmega, errataNu, denoisingCounterexampleDomain, diracW2 0, denoisingCounterexampleRho,
    isCompact_errataOmega, convex_errataOmega, zero_mem_errataOmega,
    isCentered_errataNu, isSupportedIn_errataOmega_errataNu,
    isClosed_denoisingCounterexampleDomain, nonempty_denoisingCounterexampleDomain_inter,
    diracW2_zero_mem_kdrOptSet_denoisingCounterexampleDomain,
    mem_denoisingCounterexampleDomain_iff.mpr (Or.inr rfl),
    kdr_denoisingCounterexampleRho_errataNu, isCentered_denoisingCounterexampleRho,
    not_le_of_gt denoisingCounterexample_strict_violation⟩

/-- Sharp repaired denoising recovery bound: adding `isSupportedIn Ω ρ` ($\rho \in
\mathcal{P}_2(\Omega)$, i.e., $\rho \in \mathcal{D} \cap \mathcal{M}_{\nu, \Omega}^K \cap
\mathcal{P}_{2,0}(\mathbb{R}^d)$) makes the bound unconditionally valid. -/
theorem kdrOptSet_denoising_bound_repaired {d : ℕ} {D : Set (W2Space d)} {ν μStar ρ : W2Space d}
    {Ω : Set (Euc d)} (hν : isCentered ν) (hμStar : μStar ∈ kdrOptSet D ν Ω)
    (hρD : ρ ∈ D) (hρΩ : isSupportedIn Ω ρ) (hρK : kdr ρ ν) (hρc : isCentered ρ) :
    dist μStar ρ ≤ Real.sqrt (w2SecondMoment ν - w2SecondMoment ρ) + dist ν ρ :=
  kdrOptSet_denoising_bound hν hμStar hρD hρΩ hρK hρc

end DenoisingBoundCounterexample

section ClosednessStabilityCounterexample

private lemma dilation_mul_eq {d : ℕ} (a b : ℝ) (μ : W2Space d) :
    dilation a (dilation b μ) = dilation (a * b) μ := by
  apply w2_ext
  rw [w2Measure_dilation, w2Measure_dilation, w2Measure_dilation,
    Measure.map_map (continuous_const_smul a).measurable (continuous_const_smul b).measurable]
  exact congrArg (w2Measure μ).map (funext fun x ↦ smul_smul a b x)

private lemma w2Mean_dilation_eq {d : ℕ} (c : ℝ) (μ : W2Space d) :
    w2Mean (dilation c μ) = c • w2Mean μ := by
  rw [w2Mean_def, w2Measure_dilation, ProbabilityTheory.measureMean_map_smul, ← w2Mean_def]

private lemma w2SecondMoment_dilation_eq {d : ℕ} (c : ℝ) (μ : W2Space d) :
    w2SecondMoment (dilation c μ) = c ^ 2 * w2SecondMoment μ := by
  rw [w2SecondMoment_apply, w2Measure_dilation,
    integral_map (f := fun x : Euc d ↦ ‖x‖ ^ 2) (continuous_const_smul c).measurable.aemeasurable
      ((continuous_norm.pow 2).aestronglyMeasurable)]
  simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [integral_const_mul, ← w2SecondMoment_apply]

private lemma isSupportedIn_dilation_errataOmega {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {μ : W2Space 1} (hμ : isSupportedIn errataOmega μ) :
    isSupportedIn errataOmega (dilation c μ) := by
  rw [isSupportedIn_iff, w2Measure_dilation,
    Measure.map_apply (continuous_const_smul c).measurable isClosed_errataOmega.measurableSet]
  refine le_antisymm prob_le_one ((isSupportedIn_iff.mp hμ).symm.trans_le
    (measure_mono fun x hx ↦ ?_))
  simpa using convex_errataOmega zero_mem_errataOmega hx (sub_nonneg.mpr hc1) hc0
    (sub_add_cancel 1 c)

/-- Contracting data sequence $\nu_n = (1 - \frac{1}{n+2})_\# \nu \in \mathcal{P}_{2,0}(\Omega)$
converging in $\mathcal{W}_2$ to `errataNu`. -/
def errataStabilityDataSeq (n : ℕ) : W2Space 1 :=
  dilation (1 - 1 / ((n : ℝ) + 2)) errataNu

/-- Definitional unfolding of `errataStabilityDataSeq`. -/
theorem errataStabilityDataSeq_def (n : ℕ) :
    errataStabilityDataSeq n = dilation (1 - 1 / ((n : ℝ) + 2)) errataNu := by rfl

private lemma errataStabilityScale_bounds (n : ℕ) :
    0 < 1 - 1 / ((n : ℝ) + 2) ∧ 1 - 1 / ((n : ℝ) + 2) < 1 := by
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hlt1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨by linarith, by linarith⟩

/-- Each `errataStabilityDataSeq n` is centered. -/
theorem isCentered_errataStabilityDataSeq (n : ℕ) : isCentered (errataStabilityDataSeq n) := by
  rw [errataStabilityDataSeq_def, isCentered_iff, w2Mean_dilation_eq,
    isCentered_iff.mp isCentered_errataNu, smul_zero]

/-- Each `errataStabilityDataSeq n` is supported in `errataOmega`. -/
theorem isSupportedIn_errataOmega_errataStabilityDataSeq (n : ℕ) :
    isSupportedIn errataOmega (errataStabilityDataSeq n) := by
  rw [errataStabilityDataSeq_def]
  exact isSupportedIn_dilation_errataOmega (errataStabilityScale_bounds n).1.le
    (errataStabilityScale_bounds n).2.le isSupportedIn_errataOmega_errataNu

/-- Exact second moment of `errataStabilityDataSeq n`. -/
theorem w2SecondMoment_errataStabilityDataSeq (n : ℕ) :
    w2SecondMoment (errataStabilityDataSeq n) = (1 - 1 / ((n : ℝ) + 2)) ^ 2 := by
  rw [errataStabilityDataSeq_def, w2SecondMoment_dilation_eq, w2SecondMoment_errataNu, mul_one]

/-- Each `errataStabilityDataSeq n` has second moment strictly less than $1$. -/
theorem w2SecondMoment_errataStabilityDataSeq_lt_one (n : ℕ) :
    w2SecondMoment (errataStabilityDataSeq n) < 1 := by
  rw [w2SecondMoment_errataStabilityDataSeq]
  have ⟨h0, h1⟩ := errataStabilityScale_bounds n
  nlinarith

/-- `errataStabilityDataSeq` converges in $\mathcal{W}_2$ to `errataNu`. -/
theorem tendsto_errataStabilityDataSeq :
    Tendsto errataStabilityDataSeq atTop (𝓝 errataNu) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hbound : ∀ n : ℕ, dist (errataStabilityDataSeq n) errataNu ≤ 1 / ((n : ℝ) + 2) := by
    intro n
    set c : ℝ := 1 - 1 / ((n : ℝ) + 2)
    have hmap_meas : Measurable (fun x : Euc 1 ↦ (c • x, x)) :=
      (continuous_const_smul c).measurable.prodMk measurable_id
    let π : Measure (Euc 1 × Euc 1) :=
      (w2Measure errataNu).map (fun x : Euc 1 ↦ (c • x, x))
    have hπ : isCoupling π (errataStabilityDataSeq n) errataNu := by
      rw [isCoupling_iff, errataStabilityDataSeq_def, w2Measure_dilation]
      exact TauCeti.isCoupling_map_prodMk_of_aemeasurable
        (continuous_const_smul c).measurable.aemeasurable aemeasurable_id rfl Measure.map_id
    have hsq : dist (errataStabilityDataSeq n) errataNu ^ 2 ≤ (1 / ((n : ℝ) + 2)) ^ 2 := by
      rw [← w2Sq_apply]
      refine (w2Sq_le_integral hπ).trans_eq ?_
      dsimp only [π]
      rw [integral_map (f := fun z : Euc 1 × Euc 1 ↦ ‖z.1 - z.2‖ ^ 2) hmap_meas.aemeasurable
        (integrable_norm_sq_coupling hπ).aestronglyMeasurable]
      have hfun : (fun x : Euc 1 ↦ ‖c • x - x‖ ^ 2) =
          fun x ↦ (1 / ((n : ℝ) + 2)) ^ 2 * ‖x‖ ^ 2 := by
        ext x
        have hc : c - 1 = -(1 / ((n : ℝ) + 2)) := by dsimp [c]; ring
        have hcx : c • x - x = (c - 1) • x := by rw [sub_smul c 1 x, one_smul]
        rw [hcx, hc, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
      rw [hfun, integral_const_mul, ← w2SecondMoment_apply, w2SecondMoment_errataNu, mul_one]
    exact le_of_sq_le_sq hsq (by positivity)
  have hlim0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact squeeze_zero (fun _ ↦ dist_nonneg) hbound hlim0

/-- Half-open contraction ray $\mathcal{D} = \{c_\# \nu \mid c \in [0, 1)\} \subset
\mathcal{P}_{2,0}(\Omega)$, closed under contractions in $(0, 1)$ but not $\mathcal{W}_2$-closed.
-/
def openContractionDomain : Set (W2Space 1) :=
  {μ : W2Space 1 | ∃ c ∈ Set.Ico (0 : ℝ) 1, μ = dilation c errataNu}

/-- Definitional unfolding of `openContractionDomain`. -/
theorem openContractionDomain_def :
    openContractionDomain =
      {μ : W2Space 1 | ∃ c ∈ Set.Ico (0 : ℝ) 1, μ = dilation c errataNu} := by rfl

/-- Membership criterion for `openContractionDomain`. -/
@[simp, grind =]
theorem mem_openContractionDomain_iff {μ : W2Space 1} :
    μ ∈ openContractionDomain ↔ ∃ c ∈ Set.Ico (0 : ℝ) 1, μ = dilation c errataNu := by rfl

/-- `openContractionDomain` is closed under contractions $\lambda \in (0, 1)$. -/
theorem isClosedUnderContractions_openContractionDomain :
    IsClosedUnderContractions openContractionDomain := by
  rw [isClosedUnderContractions_iff]
  rintro μ ⟨c, ⟨hc0, hc1⟩, rfl⟩ lam hlam0 hlam1
  refine ⟨lam * c, ⟨mul_nonneg hlam0.le hc0, ?_⟩, dilation_mul_eq lam c errataNu⟩
  nlinarith

/-- `openContractionDomain` is approachable from the interior with respect to `errataNu`. -/
theorem isApproachableFromInterior_openContractionDomain :
    IsApproachableFromInterior openContractionDomain errataNu :=
  isApproachableFromInterior_of_isClosedUnderContractions
    isClosedUnderContractions_openContractionDomain isCentered_errataNu

/-- `openContractionDomain` is approachable from the interior relative to `errataOmega` with
respect to `errataNu`. -/
theorem isApproachableFromInteriorIn_openContractionDomain :
    IsApproachableFromInteriorIn openContractionDomain errataNu errataOmega :=
  isApproachableFromInteriorIn_of_isClosedUnderContractions
    isClosedUnderContractions_openContractionDomain isCentered_errataNu
    convex_errataOmega zero_mem_errataOmega isClosed_errataOmega.measurableSet

/-- Each `errataStabilityDataSeq n` minimizes $\mathcal{W}_2^2(\cdot, \nu_n)$ over
`openContractionDomain`. -/
theorem errataStabilityDataSeq_mem_relaxedOptSet (n : ℕ) :
    errataStabilityDataSeq n ∈
      relaxedOptSet openContractionDomain (errataStabilityDataSeq n) := by
  rw [mem_relaxedOptSet_iff]
  refine ⟨⟨1 - 1 / ((n : ℝ) + 2), ⟨(errataStabilityScale_bounds n).1.le,
    (errataStabilityScale_bounds n).2⟩, rfl⟩, fun ξ _ ↦ ?_⟩
  rw [w2Sq_self]
  exact w2Sq_nonneg ξ (errataStabilityDataSeq n)

/-- Each `errataStabilityDataSeq n` maximizes variance over
`openContractionDomain ∩ kdrSublevelOn (errataStabilityDataSeq n) errataOmega`. -/
theorem errataStabilityDataSeq_mem_kdrOptSet (n : ℕ) :
    errataStabilityDataSeq n ∈
      kdrOptSet openContractionDomain (errataStabilityDataSeq n) errataOmega := by
  have hcent := isCentered_errataStabilityDataSeq n
  rw [mem_kdrOptSet_iff]
  refine ⟨⟨1 - 1 / ((n : ℝ) + 2), ⟨(errataStabilityScale_bounds n).1.le,
      (errataStabilityScale_bounds n).2⟩, rfl⟩,
    isSupportedIn_errataOmega_errataStabilityDataSeq n,
    (kdr_iff_w2Sq_le hcent).mpr (by rw [w2Sq_self, sub_self]),
    fun ξ _ _ hξK ↦ ?_⟩
  rw [w2Variance_eq_secondMoment_of_centered hcent]
  exact (w2Variance_le_secondMoment ξ).trans (secondMoment_le_of_kdr hcent hξK)

/-- The limit measure `errataNu` does not belong to `openContractionDomain`. -/
theorem errataNu_not_mem_openContractionDomain : errataNu ∉ openContractionDomain := by
  rintro ⟨c, ⟨hc0, hc1⟩, hEq⟩
  have hm := congrArg w2SecondMoment hEq
  rw [w2SecondMoment_errataNu, w2SecondMoment_dilation_eq, w2SecondMoment_errataNu, mul_one] at hm
  nlinarith

/-- The limit `errataNu` is not a relaxed $\mathcal{W}_2^2$ minimizer over
`openContractionDomain`. -/
theorem errataNu_not_mem_relaxedOptSet_openContractionDomain :
    errataNu ∉ relaxedOptSet openContractionDomain errataNu :=
  fun h ↦ errataNu_not_mem_openContractionDomain (mem_relaxedOptSet_iff.mp h).1

/-- The limit `errataNu` is not a KDR variance maximizer over `openContractionDomain`. -/
theorem errataNu_not_mem_kdrOptSet_openContractionDomain :
    errataNu ∉ kdrOptSet openContractionDomain errataNu errataOmega :=
  fun h ↦ errataNu_not_mem_openContractionDomain (mem_kdrOptSet_iff.mp h).1

/-- Counterexample on $\mathcal{P}_2(\mathbb{R}^1)$ showing that $\mathcal{W}_2$-stability of
the relaxed problem fails when `IsClosed D` is omitted. -/
theorem exists_relaxedOptSet_stability_counterexample_without_isClosed :
    ∃ (D : Set (W2Space 1)) (ν μStar : W2Space 1) (νs μs : ℕ → W2Space 1),
      Tendsto νs atTop (𝓝 ν) ∧
      (∀ n, μs n ∈ relaxedOptSet D (νs n)) ∧
      Tendsto μs atTop (𝓝 μStar) ∧
      μStar ∉ relaxedOptSet D ν :=
  ⟨openContractionDomain, errataNu, errataNu, errataStabilityDataSeq, errataStabilityDataSeq,
    tendsto_errataStabilityDataSeq, errataStabilityDataSeq_mem_relaxedOptSet,
    tendsto_errataStabilityDataSeq, errataNu_not_mem_relaxedOptSet_openContractionDomain⟩

/-- Counterexample on $\mathcal{P}_2(\mathbb{R}^1)$ showing that $\mathcal{W}_2$-stability of
the KDR variance-maximization problem fails when `IsClosed D` is omitted, even when $\mathcal{D}$
is closed under contractions and satisfies both `IsApproachableFromInterior` and
`IsApproachableFromInteriorIn` on a compact convex $\Omega \ni 0$. -/
theorem exists_kdrOptSet_stability_counterexample_without_isClosed :
    ∃ (Ω : Set (Euc 1)) (D : Set (W2Space 1)) (ν μStar : W2Space 1) (νs μs : ℕ → W2Space 1),
      IsCompact Ω ∧ Convex ℝ Ω ∧ (0 : Euc 1) ∈ Ω ∧
      isCentered ν ∧ isSupportedIn Ω ν ∧
      (∀ n, isCentered (νs n) ∧ isSupportedIn Ω (νs n)) ∧
      IsClosedUnderContractions D ∧
      IsApproachableFromInterior D ν ∧
      IsApproachableFromInteriorIn D ν Ω ∧
      Tendsto νs atTop (𝓝 ν) ∧
      (∀ n, μs n ∈ kdrOptSet D (νs n) Ω) ∧
      Tendsto μs atTop (𝓝 μStar) ∧
      μStar ∉ kdrOptSet D ν Ω :=
  ⟨errataOmega, openContractionDomain, errataNu, errataNu,
    errataStabilityDataSeq, errataStabilityDataSeq,
    isCompact_errataOmega, convex_errataOmega, zero_mem_errataOmega,
    isCentered_errataNu, isSupportedIn_errataOmega_errataNu,
    fun n ↦ ⟨isCentered_errataStabilityDataSeq n,
      isSupportedIn_errataOmega_errataStabilityDataSeq n⟩,
    isClosedUnderContractions_openContractionDomain,
    isApproachableFromInterior_openContractionDomain,
    isApproachableFromInteriorIn_openContractionDomain,
    tendsto_errataStabilityDataSeq, errataStabilityDataSeq_mem_kdrOptSet,
    tendsto_errataStabilityDataSeq, errataNu_not_mem_kdrOptSet_openContractionDomain⟩

/-- Sharp repaired $\mathcal{W}_2$-stability of the relaxed projection problem under
`IsClosed D`. -/
theorem relaxedOptSet_stability_repaired {d : ℕ} {D : Set (W2Space d)} {ν μStar : W2Space d}
    {νs μs : ℕ → W2Space d} (hD : IsClosed D) (hν : Tendsto νs atTop (𝓝 ν))
    (hμs : ∀ n, μs n ∈ relaxedOptSet D (νs n)) (hμ : Tendsto μs atTop (𝓝 μStar)) :
    μStar ∈ relaxedOptSet D ν := by
  rw [mem_relaxedOptSet_iff]
  refine ⟨hD.isSeqClosed (fun n ↦ (mem_relaxedOptSet_iff.mp (hμs n)).1) hμ, fun ξ hξ ↦ ?_⟩
  simp only [w2Sq_apply]
  have hlhs : Tendsto (fun n ↦ dist (μs n) (νs n) ^ 2) atTop (𝓝 (dist μStar ν ^ 2)) :=
    (hμ.dist hν).pow 2
  have hrhs : Tendsto (fun n ↦ dist ξ (νs n) ^ 2) atTop (𝓝 (dist ξ ν ^ 2)) :=
    ((tendsto_const_nhds (x := ξ)).dist hν).pow 2
  exact le_of_tendsto_of_tendsto' hlhs hrhs fun n ↦ by
    simpa only [w2Sq_apply] using (mem_relaxedOptSet_iff.mp (hμs n)).2 ξ hξ

end ClosednessStabilityCounterexample

section InteriorSupportStabilityCounterexample

/-- Two-shell interior-approximating sequence
$\xi_m = \frac{9}{10}\sigma_{1 - 1/(m+2)} + \frac{1}{10}\sigma_{1 + 1/(m+2)} \in
\mathcal{P}_{2,0}(\mathbb{R}^1)$ converging in $\mathcal{W}_2$ to `errataNu` with strictly
positive KDR discrepancy while putting mass $\frac{1}{10}$ outside `errataOmega`. -/
def errataExteriorApproxSeq (m : ℕ) : W2Space 1 :=
  sphereConvexComb 1 (1 - 1 / ((m : ℝ) + 2)) (1 + 1 / ((m : ℝ) + 2)) (1 / 10)
    (by norm_num) (by norm_num)

/-- Definitional unfolding of `errataExteriorApproxSeq`. -/
theorem errataExteriorApproxSeq_def (m : ℕ) :
    errataExteriorApproxSeq m =
      sphereConvexComb 1 (1 - 1 / ((m : ℝ) + 2)) (1 + 1 / ((m : ℝ) + 2)) (1 / 10)
        (by norm_num) (by norm_num) := by rfl

private lemma errataExteriorEps_bounds (m : ℕ) :
    0 < 1 / ((m : ℝ) + 2) ∧ (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / 2 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Exact squared $\mathcal{W}_2$ distance $\mathcal{W}_2^2(\xi_m, \nu) = \frac{1}{(m+2)^2}$. -/
theorem w2Sq_errataExteriorApproxSeq_errataNu (m : ℕ) :
    w2Sq (errataExteriorApproxSeq m) errataNu = (1 / ((m : ℝ) + 2)) ^ 2 := by
  have ⟨h0, hle⟩ := errataExteriorEps_bounds m
  rw [errataExteriorApproxSeq_def, errataNu_def,
    w2Sq_sphereConvexComb_sphereMeasure_one 1 (by linarith) (by linarith)
      (by norm_num) (by norm_num)]
  ring

/-- `errataExteriorApproxSeq` converges in $\mathcal{W}_2$ to `errataNu`. -/
theorem tendsto_errataExteriorApproxSeq :
    Tendsto errataExteriorApproxSeq atTop (𝓝 errataNu) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hdist : ∀ m : ℕ, dist (errataExteriorApproxSeq m) errataNu = 1 / ((m : ℝ) + 2) := by
    intro m
    have hpos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 2) := (errataExteriorEps_bounds m).1.le
    rw [← Real.sqrt_sq dist_nonneg, ← w2Sq_apply, w2Sq_errataExteriorApproxSeq_errataNu,
      Real.sqrt_sq hpos]
  simp_rw [hdist]
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Every `errataExteriorApproxSeq m` has strictly positive KDR discrepancy with respect to
`errataNu`: $D(\xi_m, \nu) = \varepsilon_m (\frac{4}{5} - \varepsilon_m) > 0$. -/
theorem kdrDiscrepancy_errataExteriorApproxSeq_pos (m : ℕ) :
    0 < kdrDiscrepancy (errataExteriorApproxSeq m) errataNu := by
  have ⟨hpos, hle⟩ := errataExteriorEps_bounds m
  rw [kdrDiscrepancy_eq_of_centered isCentered_errataNu, w2SecondMoment_errataNu,
    w2Sq_errataExteriorApproxSeq_errataNu, errataExteriorApproxSeq_def, sphereConvexComb_def,
    w2SecondMoment_convexCombW2, w2SecondMoment_sphereMeasure, w2SecondMoment_sphereMeasure]
  set ε : ℝ := 1 / ((m : ℝ) + 2)
  have hident :
      (1 - ((1 - 1 / 10) * (1 - ε) ^ 2 + 1 / 10 * (1 + ε) ^ 2) - ε ^ 2) / 2 =
        ε * (4 / 5 - ε) := by ring
  rw [hident]
  exact mul_pos hpos (by linarith)

/-- No `errataExteriorApproxSeq m` is supported in `errataOmega`. -/
theorem not_isSupportedIn_errataOmega_errataExteriorApproxSeq (m : ℕ) :
    ¬ isSupportedIn errataOmega (errataExteriorApproxSeq m) := by
  have ⟨hpos, _⟩ := errataExteriorEps_bounds m
  rw [errataExteriorApproxSeq_def]
  exact not_isSupportedIn_errataOmega_sphereConvexComb (by linarith) (by norm_num) (by norm_num)

/-- $\mathcal{W}_2$-compact domain
$\mathcal{D} = \{\delta_0, \nu\} \cup \{\xi_m \mid m \in \mathbb{N}\}$ that is approachable from
the interior with respect to `errataNu` via `errataExteriorApproxSeq`, yet whose intersection
with $\mathcal{P}_2(\Omega)$ isolates `errataNu`. -/
def errataClosedStabilityDomain : Set (W2Space 1) :=
  insert (diracW2 0) (insert errataNu (Set.range errataExteriorApproxSeq))

/-- Definitional unfolding of `errataClosedStabilityDomain`. -/
theorem errataClosedStabilityDomain_def :
    errataClosedStabilityDomain =
      insert (diracW2 0) (insert errataNu (Set.range errataExteriorApproxSeq)) := by rfl

/-- Membership criterion for `errataClosedStabilityDomain`. -/
@[simp, grind =]
theorem mem_errataClosedStabilityDomain_iff {μ : W2Space 1} :
    μ ∈ errataClosedStabilityDomain ↔
      μ = diracW2 0 ∨ μ = errataNu ∨ μ ∈ Set.range errataExteriorApproxSeq := by
  rw [errataClosedStabilityDomain_def, Set.mem_insert_iff, Set.mem_insert_iff]

/-- `errataClosedStabilityDomain` is $\mathcal{W}_2$-compact. -/
theorem isCompact_errataClosedStabilityDomain : IsCompact errataClosedStabilityDomain := by
  rw [errataClosedStabilityDomain_def]
  exact (tendsto_errataExteriorApproxSeq.isCompact_insert_range).insert (diracW2 0)

/-- `errataClosedStabilityDomain` is $\mathcal{W}_2$-closed. -/
theorem isClosed_errataClosedStabilityDomain : IsClosed errataClosedStabilityDomain :=
  isCompact_errataClosedStabilityDomain.isClosed

/-- `errataClosedStabilityDomain` is approachable from the interior with respect to `errataNu`. -/
theorem isApproachableFromInterior_errataClosedStabilityDomain :
    IsApproachableFromInterior errataClosedStabilityDomain errataNu := by
  rw [isApproachableFromInterior_iff]
  intro μ hμD hμ0 _
  rcases mem_errataClosedStabilityDomain_iff.mp hμD with rfl | rfl | ⟨m, rfl⟩
  · exact False.elim (hμ0 rfl)
  · exact ⟨errataExteriorApproxSeq,
      fun k ↦ mem_errataClosedStabilityDomain_iff.mpr (Or.inr (Or.inr ⟨k, rfl⟩)),
      tendsto_errataExteriorApproxSeq, kdrDiscrepancy_errataExteriorApproxSeq_pos⟩
  · exact ⟨fun _ ↦ errataExteriorApproxSeq m,
      fun _ ↦ mem_errataClosedStabilityDomain_iff.mpr (Or.inr (Or.inr ⟨m, rfl⟩)),
      tendsto_const_nhds, fun _ ↦ kdrDiscrepancy_errataExteriorApproxSeq_pos m⟩

/-- For every $n \in \mathbb{N}$, $\delta_0$ is the unique variance maximizer in
`kdrOptSet errataClosedStabilityDomain (errataStabilityDataSeq n) errataOmega`. -/
theorem kdrOptSet_errataClosedStabilityDomain_seq_eq (n : ℕ) :
    kdrOptSet errataClosedStabilityDomain (errataStabilityDataSeq n) errataOmega =
      {diracW2 0} := by
  have hcent := isCentered_errataStabilityDataSeq n
  have hfeas : ∀ ξ ∈ errataClosedStabilityDomain, isSupportedIn errataOmega ξ →
      kdr ξ (errataStabilityDataSeq n) → ξ = diracW2 0 := by
    rintro ξ hξD hξΩ hξK
    rcases mem_errataClosedStabilityDomain_iff.mp hξD with rfl | rfl | ⟨m, rfl⟩
    · rfl
    · have hle := secondMoment_le_of_kdr hcent hξK
      have hlt := w2SecondMoment_errataStabilityDataSeq_lt_one n
      rw [w2SecondMoment_errataNu] at hle
      linarith
    · exact False.elim (not_isSupportedIn_errataOmega_errataExteriorApproxSeq m hξΩ)
  ext μ
  rw [mem_kdrOptSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hμD, hμΩ, hμK, -⟩
    exact hfeas μ hμD hμΩ hμK
  · rintro rfl
    refine ⟨mem_errataClosedStabilityDomain_iff.mpr (Or.inl rfl),
      isSupportedIn_errataOmega_diracW2_zero,
      kdr_diracW2_zero_of_isCentered hcent, fun ξ hξD hξΩ hξK ↦ ?_⟩
    rw [hfeas ξ hξD hξΩ hξK]

/-- For every $n \in \mathbb{N}$, $\delta_0$ belongs to
`kdrOptSet errataClosedStabilityDomain (errataStabilityDataSeq n) errataOmega`. -/
theorem diracW2_zero_mem_kdrOptSet_errataClosedStabilityDomain (n : ℕ) :
    diracW2 0 ∈ kdrOptSet errataClosedStabilityDomain (errataStabilityDataSeq n) errataOmega := by
  rw [kdrOptSet_errataClosedStabilityDomain_seq_eq, Set.mem_singleton_iff]

/-- At the limit measure `errataNu`, $\delta_0$ is not optimal in
`kdrOptSet errataClosedStabilityDomain errataNu errataOmega` because `errataNu` is feasible and
has strictly larger variance $1 > 0$. -/
theorem diracW2_zero_not_mem_kdrOptSet_errataClosedStabilityDomain_limit :
    diracW2 0 ∉ kdrOptSet errataClosedStabilityDomain errataNu errataOmega := by
  intro hopt
  have hvar := (mem_kdrOptSet_iff.mp hopt).2.2.2 errataNu
    (mem_errataClosedStabilityDomain_iff.mpr (Or.inr (Or.inl rfl)))
    isSupportedIn_errataOmega_errataNu kdr_errataNu_self
  rw [w2Variance_errataNu, w2Variance_diracW2] at hvar
  linarith

/-- Counterexample on $\mathcal{P}_2(\mathbb{R}^1)$ showing that even when $\mathcal{D}$ is
$\mathcal{W}_2$-compact and $\mathcal{W}_2$-closed, $\Omega$ is compact, convex, and contains
$0$, $\nu, \nu_n \in \mathcal{P}_{2,0}(\Omega)$ with $\nu_n \to \nu$, and
`IsApproachableFromInterior D ν` holds, $\mathcal{W}_2$-stability of `kdrOptSet` fails if the
interior-approximating sequence is not required to remain supported in $\Omega$. -/
theorem exists_kdrOptSet_stability_counterexample_without_interior_support :
    ∃ (Ω : Set (Euc 1)) (D : Set (W2Space 1)) (ν μStar : W2Space 1) (νs μs : ℕ → W2Space 1),
      IsCompact Ω ∧ Convex ℝ Ω ∧ (0 : Euc 1) ∈ Ω ∧
      isCentered ν ∧ isSupportedIn Ω ν ∧
      (∀ n, isCentered (νs n) ∧ isSupportedIn Ω (νs n)) ∧
      IsCompact D ∧ IsClosed D ∧
      IsApproachableFromInterior D ν ∧
      Tendsto νs atTop (𝓝 ν) ∧
      (∀ n, μs n ∈ kdrOptSet D (νs n) Ω) ∧
      Tendsto μs atTop (𝓝 μStar) ∧
      μStar ∉ kdrOptSet D ν Ω :=
  ⟨errataOmega, errataClosedStabilityDomain, errataNu, diracW2 0,
    errataStabilityDataSeq, fun _ ↦ diracW2 0,
    isCompact_errataOmega, convex_errataOmega, zero_mem_errataOmega,
    isCentered_errataNu, isSupportedIn_errataOmega_errataNu,
    fun n ↦ ⟨isCentered_errataStabilityDataSeq n,
      isSupportedIn_errataOmega_errataStabilityDataSeq n⟩,
    isCompact_errataClosedStabilityDomain, isClosed_errataClosedStabilityDomain,
    isApproachableFromInterior_errataClosedStabilityDomain,
    tendsto_errataStabilityDataSeq,
    diracW2_zero_mem_kdrOptSet_errataClosedStabilityDomain,
    tendsto_const_nhds,
    diracW2_zero_not_mem_kdrOptSet_errataClosedStabilityDomain_limit⟩

/-- Sharp repaired $\mathcal{W}_2$-stability of KDR variance maximization: requiring `IsClosed Ω`,
`IsClosed D`, and $\Omega$-supported interior approachability `IsApproachableFromInteriorIn D ν Ω`
guarantees that any $\mathcal{W}_2$-limit of optimizers for $\nu_n \to \nu$ is optimal for $\nu$.
-/
theorem kdrOptSet_stability_repaired {d : ℕ} {D : Set (W2Space d)} {ν μStar : W2Space d}
    {Ω : Set (Euc d)} {νs μs : ℕ → W2Space d}
    (hΩ_closed : IsClosed Ω) (hD_closed : IsClosed D)
    (hD_app : IsApproachableFromInteriorIn D ν Ω) (hνlim : Tendsto νs atTop (𝓝 ν))
    (hμs : ∀ n, μs n ∈ kdrOptSet D (νs n) Ω) (hμlim : Tendsto μs atTop (𝓝 μStar)) :
    μStar ∈ kdrOptSet D ν Ω :=
  kdrOptSet_stability hΩ_closed hD_closed hD_app hνlim hμs hμlim

/-- Sharp repaired $\mathcal{W}_2$-stability corollary for contraction-closed domains: on any
closed convex set $\Omega$ containing $0$, contraction closure of a $\mathcal{W}_2$-closed domain
$\mathcal{D}$ automatically supplies $\Omega$-supported interior approximants and hence
$\mathcal{W}_2$-stability of `kdrOptSet`. -/
theorem kdrOptSet_stability_of_isClosedUnderContractions_repaired {d : ℕ} {D : Set (W2Space d)}
    {ν μStar : W2Space d} {Ω : Set (Euc d)} {νs μs : ℕ → W2Space d}
    (hΩ_closed : IsClosed Ω) (hΩ_convex : Convex ℝ Ω) (h0 : (0 : Euc d) ∈ Ω)
    (hD_closed : IsClosed D) (hD_contr : IsClosedUnderContractions D) (hν : isCentered ν)
    (hνlim : Tendsto νs atTop (𝓝 ν)) (hμs : ∀ n, μs n ∈ kdrOptSet D (νs n) Ω)
    (hμlim : Tendsto μs atTop (𝓝 μStar)) :
    μStar ∈ kdrOptSet D ν Ω :=
  kdrOptSet_stability hΩ_closed hD_closed
    (isApproachableFromInteriorIn_of_isClosedUnderContractions hD_contr hν hΩ_convex h0
      hΩ_closed.measurableSet)
    hνlim hμs hμlim

end InteriorSupportStabilityCounterexample

end Papers.arxiv_2502_02925
