module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Hashmi, Spyridon Pougkakiotis,
   Dionysis Kalogerias, "Data-Driven Two-Stage IRS-Aided Sumrate Maximization with Inexact
   Precoding", arXiv:2509.16776 (v1), https://arxiv.org/abs/2509.16776v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import Papers.arxiv_2509_16776.Defs
public import Papers.arxiv_2509_16776.MoreauDescent
public import Papers.arxiv_2509_16776.SimulationModel
public import Papers.arxiv_2509_16776.SumrateRegularity

import PaperLib.MeasureTheory.Constructions.BergeMaximum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Measurable Second-Stage Maximizer Selection and Weak Convexity under Assumption A

Measurable distance-minimizing selection of second-stage optimal precoders for inexact precoding
oracles via the Kuratowski–Ryll-Nardzewski selection theorem, derivation of weak convexity of the
negative expected first-stage objective $-f(\boldsymbol{\theta})$ on $\Theta$ directly from full
Assumption A (`SatisfiesAssumptionA`) with Łojasiewicz exponent $\xi \ge 1/2$, a deterministic
counterexample showing that channel regularity alone (`HasChannelRegularity`) does not imply weak
convexity of $-f$, and strict non-constancy and non-zero Moreau envelope gradient witnesses on
`stochasticDiagChannel` for `arXiv:2509.16776v1`.

## Main declarations

- `nearestSecondStageMaximizer`, `measurable_nearestSecondStageMaximizer`,
  `nearestSecondStageMaximizer_mem`, `dist_nearestSecondStageMaximizer_eq`: Borel-measurable
  nearest-maximizer selector into $\arg\max_{\mathbf{W} \in \mathcal{W}} F(\mathbf{W}, \mathbf{H})$.
- `exists_measurable_argmax_selector_of_isInexactOracle`: constructs a jointly measurable exact
  maximizer map $\mathbf{W}^*(\boldsymbol{\theta}, \omega)$ achieving the a.e. oracle distance
  bound from `IsInexactOracle` alone.
- `continuous_firstStageObj`: continuity of the expected first-stage objective $f$ under
  `HasChannelRegularity`.
- `exists_isWeaklyConvexOn_neg_firstStageObj_of_assumptionA`: derives weak convexity of $-f$ on
  compact convex $\Theta$ directly from `SatisfiesAssumptionA` with $1/2 \le \xi$, together with
  the uniform smoothness constant $L_1 \le \rho$.
- `not_forall_isWeaklyConvexOn_of_channelRegularity_alone`: counterexample demonstrating that
  $C^2$ bounded Lipschitz channel regularity alone fails to guarantee weak convexity of $-f$ for
  any $\rho \in \mathbb{R}$.
- `firstStageObj_stochasticDiagChannel_sub_ge`, `firstStageObj_stochasticDiagChannel_lt`,
  `gradient_moreauObj_stochasticDiagChannel_ne_zero`: quantitative strict suboptimality and
  non-zero Moreau envelope gradient at $\boldsymbol{\theta}_0 = (1/2, 0)$ for
  `stochasticDiagChannel`.

## Source correspondence

- `izosga_icassp.tex` (`definition: oracle assumption`, `eqn: solution distance error`):
  `nearestSecondStageMaximizer` and `exists_measurable_argmax_selector_of_isInexactOracle`.
- `izosga_icassp.tex` (`sec:conv_anal`, line 266, `assumption: two-stage problem`):
  `exists_isWeaklyConvexOn_neg_firstStageObj_of_assumptionA` (sharp repair under Assumption A with
  $\xi \ge 1/2$) and `not_forall_isWeaklyConvexOn_of_channelRegularity_alone` (counterexample to
  the uncoupled weak-convexity claim under channel regularity alone).
- `izosga_icassp.tex` (`sec:simulations`): non-constancy and non-zero Moreau gradient on
  `stochasticDiagChannel`.

## Formalization notes

- `izosga_icassp.tex` (line 266, `arXiv:2509.16776v1`): weak convexity of
  $\phi = -f + \delta_\Theta$ fails in general under channel regularity alone
  (`not_forall_isWeaklyConvexOn_of_channelRegularity_alone`), and holds sharply under full
  Assumption A with $\xi \ge 1/2$ (`exists_isWeaklyConvexOn_neg_firstStageObj_of_assumptionA`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2509_16776

/-! ### Measurable Nearest-Maximizer Selection -/

section MeasurableSelection

attribute [local irreducible] weightedSumrate sinr receiverVec

private def nearestArgmaxSet {M K : ℕ} (alpha sigmaSq : Fin K → ℝ) (P : ℝ)
    (p : PrecoderSpace M K × PrecoderSpace M K) : Set (PrecoderSpace M K) :=
  {Wstar ∈ secondStageArgmax alpha sigmaSq P p.1 |
    dist p.2 Wstar ≤ Metric.infDist p.2 (secondStageArgmax alpha sigmaSq P p.1)}

private lemma mem_secondStageArgmax_of_tendsto {M K : ℕ} {alpha sigmaSq : Fin K → ℝ}
    (hσ : ∀ k, 0 < sigmaSq k) {P : ℝ} (hP : 0 ≤ P)
    {Hseq Wseq : ℕ → PrecoderSpace M K} {H Wstar : PrecoderSpace M K}
    (hH : Tendsto Hseq atTop (𝓝 H)) (hW : Tendsto Wseq atTop (𝓝 Wstar))
    (harg : ∀ n, Wseq n ∈ secondStageArgmax alpha sigmaSq P (Hseq n)) :
    Wstar ∈ secondStageArgmax alpha sigmaSq P H := by
  have hW_mem : Wstar ∈ feasiblePrecoders M K P :=
    (isCompact_feasiblePrecoders M K P).isClosed.mem_of_tendsto hW
      (Filter.Eventually.of_forall fun n ↦ (mem_secondStageArgmax_iff.mp (harg n)).1)
  have heq_n : ∀ n, weightedSumrate alpha sigmaSq (Wseq n) (Hseq n) =
      secondStageVal alpha sigmaSq P (Hseq n) := fun n ↦ by
    obtain ⟨hmem, hmax⟩ := mem_secondStageArgmax_iff.mp (harg n)
    exact (secondStageVal_eq_of_isMaxOn hmem hmax).symm
  have hlhs : Tendsto (fun n ↦ weightedSumrate alpha sigmaSq (Wseq n) (Hseq n)) atTop
      (𝓝 (weightedSumrate alpha sigmaSq Wstar H)) :=
    ((continuous_weightedSumrate M alpha hσ).tendsto (Wstar, H)).comp (hW.prodMk_nhds hH)
  have hrhs : Tendsto (fun n ↦ secondStageVal alpha sigmaSq P (Hseq n)) atTop
      (𝓝 (secondStageVal alpha sigmaSq P H)) :=
    ((continuous_secondStageVal M alpha hσ hP).tendsto H).comp hH
  have hval_eq : weightedSumrate alpha sigmaSq Wstar H = secondStageVal alpha sigmaSq P H :=
    tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ (heq_n n).symm)
  refine mem_secondStageArgmax_iff.mpr ⟨hW_mem, fun W' hW' ↦ ?_⟩
  change weightedSumrate alpha sigmaSq W' H ≤ weightedSumrate alpha sigmaSq Wstar H
  rw [hval_eq]
  exact le_secondStageVal alpha hσ P hW'

private lemma isClosed_sublevel_infDist_secondStageArgmax {M K : ℕ}
    (alpha sigmaSq : Fin K → ℝ) (hσ : ∀ k, 0 < sigmaSq k) {P : ℝ} (hP : 0 ≤ P) (r : ℝ) :
    IsClosed {p : PrecoderSpace M K × PrecoderSpace M K |
      Metric.infDist p.2 (secondStageArgmax alpha sigmaSq P p.1) ≤ r} := by
  refine IsSeqClosed.isClosed fun pSeq p hpSeq hp_tend ↦ ?_
  have hex : ∀ n, ∃ W ∈ secondStageArgmax alpha sigmaSq P (pSeq n).1,
      dist (pSeq n).2 W ≤ r := fun n ↦ by
    obtain ⟨W, hW_arg, hW_eq⟩ :=
      (isCompact_secondStageArgmax alpha hσ P (pSeq n).1).exists_infDist_eq_dist
        (nonempty_secondStageArgmax alpha hσ hP (pSeq n).1) (pSeq n).2
    exact ⟨W, hW_arg, hW_eq ▸ hpSeq n⟩
  choose Wseq hW_arg hW_dist using hex
  have hW_feas : ∀ n, Wseq n ∈ feasiblePrecoders M K P :=
    fun n ↦ (mem_secondStageArgmax_iff.mp (hW_arg n)).1
  obtain ⟨Wstar, _, φ, hφ_mono, hW_sub⟩ :=
    (isCompact_feasiblePrecoders M K P).tendsto_subseq hW_feas
  have hp_sub : Tendsto (pSeq ∘ φ) atTop (𝓝 p) := hp_tend.comp hφ_mono.tendsto_atTop
  have hH_sub : Tendsto (fun n ↦ (pSeq (φ n)).1) atTop (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp hp_sub
  have hW2_sub : Tendsto (fun n ↦ (pSeq (φ n)).2) atTop (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp hp_sub
  have hWstar_arg : Wstar ∈ secondStageArgmax alpha sigmaSq P p.1 :=
    mem_secondStageArgmax_of_tendsto hσ hP hH_sub hW_sub (fun n ↦ hW_arg (φ n))
  have hdist_tend : Tendsto (fun n ↦ dist (pSeq (φ n)).2 (Wseq (φ n))) atTop (𝓝 (dist p.2 Wstar)) :=
    hW2_sub.dist hW_sub
  have hdist_le : dist p.2 Wstar ≤ r :=
    le_of_tendsto hdist_tend (Filter.Eventually.of_forall fun n ↦ hW_dist (φ n))
  exact (Metric.infDist_le_dist_of_mem hWstar_arg).trans hdist_le

private lemma measurable_infDist_secondStageArgmax {M K : ℕ}
    (alpha sigmaSq : Fin K → ℝ) (hσ : ∀ k, 0 < sigmaSq k) {P : ℝ} (hP : 0 ≤ P) :
    Measurable (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
      Metric.infDist p.2 (secondStageArgmax alpha sigmaSq P p.1)) :=
  measurable_of_Iic fun r ↦
    (isClosed_sublevel_infDist_secondStageArgmax alpha sigmaSq hσ hP r).measurableSet

private lemma isClosed_preimage_argmaxBall_of_isCompact {M K : ℕ}
    (alpha sigmaSq : Fin K → ℝ) (hσ : ∀ k, 0 < sigmaSq k) {P : ℝ} (hP : 0 ≤ P)
    {C : Set (PrecoderSpace M K)} (hC : IsCompact C) :
    IsClosed (SetValuedMap.preimage
      (fun q : (PrecoderSpace M K × PrecoderSpace M K) × ℝ ↦
        {Wstar ∈ secondStageArgmax alpha sigmaSq P q.1.1 | dist q.1.2 Wstar ≤ q.2}) C) := by
  refine IsSeqClosed.isClosed fun qSeq q hqSeq hq_tend ↦ ?_
  have hex : ∀ n, ∃ W ∈ C, W ∈ secondStageArgmax alpha sigmaSq P (qSeq n).1.1 ∧
      dist (qSeq n).1.2 W ≤ (qSeq n).2 := fun n ↦ by
    obtain ⟨W, ⟨harg, hdist⟩, hWC⟩ := hqSeq n
    exact ⟨W, hWC, harg, hdist⟩
  choose Wseq hW_C hW_arg hW_dist using hex
  obtain ⟨Wstar, hWstar_C, φ, hφ_mono, hW_sub⟩ := hC.tendsto_subseq hW_C
  have hq_sub : Tendsto (qSeq ∘ φ) atTop (𝓝 q) := hq_tend.comp hφ_mono.tendsto_atTop
  have hH_sub : Tendsto (fun n ↦ (qSeq (φ n)).1.1) atTop (𝓝 q.1.1) :=
    (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hq_sub
  have hW2_sub : Tendsto (fun n ↦ (qSeq (φ n)).1.2) atTop (𝓝 q.1.2) :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp hq_sub
  have hr_sub : Tendsto (fun n ↦ (qSeq (φ n)).2) atTop (𝓝 q.2) :=
    continuous_snd.continuousAt.tendsto.comp hq_sub
  have hWstar_arg : Wstar ∈ secondStageArgmax alpha sigmaSq P q.1.1 :=
    mem_secondStageArgmax_of_tendsto hσ hP hH_sub hW_sub (fun n ↦ hW_arg (φ n))
  have hdist_le : dist q.1.2 Wstar ≤ q.2 :=
    le_of_tendsto_of_tendsto (hW2_sub.dist hW_sub) hr_sub
      (Filter.Eventually.of_forall fun n ↦ hW_dist (φ n))
  exact ⟨Wstar, ⟨hWstar_arg, hdist_le⟩, hWstar_C⟩

private lemma nearestArgmaxSet_nonempty {M K : ℕ} (alpha sigmaSq : Fin K → ℝ)
    (hσ : ∀ k, 0 < sigmaSq k) {P : ℝ} (hP : 0 ≤ P)
    (p : PrecoderSpace M K × PrecoderSpace M K) :
    (nearestArgmaxSet alpha sigmaSq P p).Nonempty := by
  obtain ⟨Wstar, hWstar, heq⟩ :=
    (isCompact_secondStageArgmax alpha hσ P p.1).exists_infDist_eq_dist
      (nonempty_secondStageArgmax alpha hσ hP p.1) p.2
  exact ⟨Wstar, hWstar, heq.ge⟩

private lemma isClosed_nearestArgmaxSet {M K : ℕ} (alpha sigmaSq : Fin K → ℝ)
    (hσ : ∀ k, 0 < sigmaSq k) (P : ℝ) (p : PrecoderSpace M K × PrecoderSpace M K) :
    IsClosed (nearestArgmaxSet alpha sigmaSq P p) :=
  (isCompact_secondStageArgmax alpha hσ P p.1).isClosed.inter
    (isClosed_le (continuous_const.dist continuous_id) continuous_const)

private lemma isEffrosMeasurable_nearestArgmaxSet {M K : ℕ} (alpha sigmaSq : Fin K → ℝ)
    (hσ : ∀ k, 0 < sigmaSq k) {P : ℝ} (hP : 0 ≤ P) :
    MeasureTheory.IsEffrosMeasurable (nearestArgmaxSet (M := M) alpha sigmaSq P) := by
  intro U hU
  rcases hU.exists_iUnion_isClosed with ⟨F, hF_closed, _, hU_eq, _⟩
  have hdecomp : U =
      ⋃ n : ℕ, ⋃ m : ℕ, (F m ∩ Metric.closedBall (0 : PrecoderSpace M K) (n : ℝ)) := by
    ext W
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · intro hWU
      have hWm : ∃ m, W ∈ F m := by
        rw [← hU_eq] at hWU
        exact mem_iUnion.mp hWU
      have hWn : ∃ n : ℕ, W ∈ Metric.closedBall (0 : PrecoderSpace M K) (n : ℝ) := by
        have hmem : W ∈ ⋃ n : ℕ, Metric.closedBall (0 : PrecoderSpace M K) (n : ℝ) := by
          rw [Metric.iUnion_closedBall_nat (0 : PrecoderSpace M K)]
          trivial
        exact mem_iUnion.mp hmem
      obtain ⟨m, hm⟩ := hWm
      obtain ⟨n, hn⟩ := hWn
      exact ⟨n, m, hm, hn⟩
    · rintro ⟨_, m, hm, _⟩
      rw [← hU_eq]
      exact mem_iUnion.mpr ⟨m, hm⟩
  rw [hdecomp, SetValuedMap.preimage_iUnion]
  refine MeasurableSet.iUnion fun n ↦ ?_
  rw [SetValuedMap.preimage_iUnion]
  refine MeasurableSet.iUnion fun m ↦ ?_
  set Kset : Set (PrecoderSpace M K) := F m ∩ Metric.closedBall (0 : PrecoderSpace M K) (n : ℝ)
  have hK_cpt : IsCompact Kset := (isCompact_closedBall 0 (n : ℝ)).inter_left (hF_closed m)
  let g : PrecoderSpace M K × PrecoderSpace M K →
      (PrecoderSpace M K × PrecoderSpace M K) × ℝ :=
    fun p ↦ (p, Metric.infDist p.2 (secondStageArgmax alpha sigmaSq P p.1))
  have hg_meas : Measurable g :=
    measurable_id.prodMk (measurable_infDist_secondStageArgmax alpha sigmaSq hσ hP)
  have hpre_eq : SetValuedMap.preimage (nearestArgmaxSet alpha sigmaSq P) Kset =
      g ⁻¹' (SetValuedMap.preimage
        (fun q : (PrecoderSpace M K × PrecoderSpace M K) × ℝ ↦
          {Wstar ∈ secondStageArgmax alpha sigmaSq P q.1.1 | dist q.1.2 Wstar ≤ q.2}) Kset) := rfl
  rw [hpre_eq]
  exact hg_meas (isClosed_preimage_argmaxBall_of_isCompact alpha sigmaSq hσ hP hK_cpt).measurableSet

/-- Borel-measurable selector mapping a channel-precoder pair $(\mathbf{H}, \mathbf{W})$ to a
second-stage maximizer $\mathbf{W}^* \in \arg\max_{\mathbf{W}' \in \mathcal{W}}
F(\mathbf{W}', \mathbf{H})$ attaining the distance to $\arg\max_{\mathbf{W}' \in \mathcal{W}}
F(\mathbf{W}', \mathbf{H})$. -/
noncomputable def nearestSecondStageMaximizer {M K : ℕ} (alpha sigmaSq : Fin K → ℝ)
    (hσ : ∀ k, 0 < sigmaSq k) {P : ℝ} (hP : 0 ≤ P) :
    PrecoderSpace M K × PrecoderSpace M K → PrecoderSpace M K :=
  MeasureTheory.measurableSelection
    (nearestArgmaxSet_nonempty alpha sigmaSq hσ hP)
    (isClosed_nearestArgmaxSet alpha sigmaSq hσ P)
    (isEffrosMeasurable_nearestArgmaxSet alpha sigmaSq hσ hP)

/-- Borel measurability of `nearestSecondStageMaximizer`. -/
theorem measurable_nearestSecondStageMaximizer {M K : ℕ} (alpha sigmaSq : Fin K → ℝ)
    (hσ : ∀ k, 0 < sigmaSq k) {P : ℝ} (hP : 0 ≤ P) :
    Measurable (nearestSecondStageMaximizer (M := M) alpha sigmaSq hσ hP) :=
  MeasureTheory.measurable_measurableSelection _ _ _

/-- Every output of `nearestSecondStageMaximizer` belongs to `secondStageArgmax`. -/
theorem nearestSecondStageMaximizer_mem {M K : ℕ} (alpha sigmaSq : Fin K → ℝ)
    (hσ : ∀ k, 0 < sigmaSq k) {P : ℝ} (hP : 0 ≤ P) (H W : PrecoderSpace M K) :
    nearestSecondStageMaximizer alpha sigmaSq hσ hP (H, W) ∈
      secondStageArgmax alpha sigmaSq P H :=
  (MeasureTheory.measurableSelection_mem
    (nearestArgmaxSet_nonempty alpha sigmaSq hσ hP)
    (isClosed_nearestArgmaxSet alpha sigmaSq hσ P)
    (isEffrosMeasurable_nearestArgmaxSet alpha sigmaSq hσ hP) (H, W)).1

/-- The output of `nearestSecondStageMaximizer` attains the exact infimum distance from `W` to
`secondStageArgmax alpha sigmaSq P H`. -/
theorem dist_nearestSecondStageMaximizer_eq {M K : ℕ} (alpha sigmaSq : Fin K → ℝ)
    (hσ : ∀ k, 0 < sigmaSq k) {P : ℝ} (hP : 0 ≤ P) (H W : PrecoderSpace M K) :
    dist W (nearestSecondStageMaximizer alpha sigmaSq hσ hP (H, W)) =
      Metric.infDist W (secondStageArgmax alpha sigmaSq P H) := by
  have hmem := MeasureTheory.measurableSelection_mem
    (nearestArgmaxSet_nonempty alpha sigmaSq hσ hP)
    (isClosed_nearestArgmaxSet alpha sigmaSq hσ P)
    (isEffrosMeasurable_nearestArgmaxSet alpha sigmaSq hσ hP) (H, W)
  exact le_antisymm hmem.2 (Metric.infDist_le_dist_of_mem hmem.1)

/-- Given jointly measurable channel and inexact oracle maps satisfying `IsInexactOracle`, there
exists a jointly measurable exact second-stage maximizer selector
$\mathbf{W}^*(\boldsymbol{\theta}, \omega) \in \arg\max_{\mathbf{W} \in \mathcal{W}}
F(\mathbf{W}, \mathbf{H}(\boldsymbol{\theta}, \omega))$ satisfying
$\|\widetilde{\mathbf{W}}(\boldsymbol{\theta}, \omega) -
\mathbf{W}^*(\boldsymbol{\theta}, \omega)\| \le \varepsilon(\boldsymbol{\theta}, \omega)$
almost surely for all $\boldsymbol{\theta} \in \Theta$. -/
theorem exists_measurable_argmax_selector_of_isInexactOracle {M K S : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {volume : Measure Ω}
    {alpha sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) {P : ℝ} (hP : 0 ≤ P)
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    (hH_meas : Measurable (Function.uncurry H))
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    {Wtilde : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    (hWtilde_meas : Measurable (Function.uncurry Wtilde))
    {eps : EuclideanSpace ℝ (Fin S) → Ω → ℝ}
    (horacle : IsInexactOracle volume alpha sigmaSq P H Theta Wtilde eps) :
    ∃ Wstar : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K,
      Measurable (Function.uncurry Wstar) ∧
      (∀ theta omega, Wstar theta omega ∈ secondStageArgmax alpha sigmaSq P (H theta omega)) ∧
      (∀ theta ∈ Theta, ∀ᵐ omega ∂volume,
        ‖Wtilde theta omega - Wstar theta omega‖ ≤ eps theta omega) := by
  let Wstar : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K :=
    fun theta omega ↦ nearestSecondStageMaximizer alpha sigmaSq hσ hP
      (H theta omega, Wtilde theta omega)
  refine ⟨Wstar, ?_, fun theta omega ↦ nearestSecondStageMaximizer_mem alpha sigmaSq hσ hP _ _,
    fun theta htheta ↦ ?_⟩
  · exact (measurable_nearestSecondStageMaximizer alpha sigmaSq hσ hP).comp
      (hH_meas.prodMk hWtilde_meas)
  · filter_upwards [horacle.2 theta htheta] with omega ⟨_, _, hdist⟩
    rw [← dist_eq_norm, dist_nearestSecondStageMaximizer_eq alpha sigmaSq hσ hP]
    exact hdist

end MeasurableSelection

/-! ### Weak Convexity of `-firstStageObj` under Assumption A with `1 / 2 ≤ xi` -/

section WeakConvexityAssumptionA

/-- Under `HasChannelRegularity` on a probability space, the expected first-stage objective
$f(\boldsymbol{\theta})$ is continuous everywhere. -/
theorem continuous_firstStageObj {M K S : ℕ} {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {alpha sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) {P : ℝ} (hP : 0 ≤ P)
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    {C : PrecoderSpace M K → ℝ} {CH BH LH LgradH : ℝ}
    (hreg : HasChannelRegularity H Theta C CH BH LH LgradH) :
    Continuous (firstStageObj alpha sigmaSq P H) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hprob⟩ :=
    exists_composed_weightedSumrate_smooth_bounds alpha hσ hP hreg
  exact hprob.2.continuous

private lemma norm_convex_combo_sq_local {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
    mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
  conv_rhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
  ring

private lemma pointwise_secant_bound_of_lojasiewicz {M K S : ℕ} {Ω : Type*}
    {alpha sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) {P : ℝ} (hP : 0 ≤ P)
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {C : PrecoderSpace M K → ℝ} {xi CH BH LH L1 LFW DTheta : ℝ}
    (hCH : 0 < CH) (hLH : 0 < LH) (hLFW : 0 < LFW) (hxi : 1 / 2 ≤ xi) (_hD_nn : 0 ≤ DTheta)
    (hF_grad_diff : ∀ W ∈ feasiblePrecoders M K P, ∀ W' ∈ feasiblePrecoders M K P,
      ∀ H' ∈ Metric.closedBall (0 : PrecoderSpace M K) BH,
        ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) H' -
          fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W' z) H'‖ ≤ LFW * ‖W - W'‖)
    {omega : Ω}
    (hHc2 : ContDiff ℝ 2 (fun z ↦ H z omega))
    (hHbd : ∀ z, ‖H z omega‖ ≤ BH)
    (hHlip : LipschitzWith (Real.toNNReal LH) (fun z ↦ H z omega))
    (hcomp_lip : ∀ W ∈ feasiblePrecoders M K P, ∀ z₁ z₂,
      ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W (H z omega)) z₁ -
        fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W (H z omega)) z₂‖ ≤ L1 * ‖z₁ - z₂‖)
    {theta₁ theta₂ : EuclideanSpace ℝ (Fin S)} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hdist : ‖theta₁ - theta₂‖ ≤ DTheta)
    (hC1_nn : 0 ≤ C (H theta₁ omega)) (hC1_le : C (H theta₁ omega) ≤ CH)
    (hC2_nn : 0 ≤ C (H theta₂ omega)) (hC2_le : C (H theta₂ omega) ≤ CH)
    (hloj₁ : ∀ W ∈ feasiblePrecoders M K P,
      Metric.infDist W (secondStageArgmax alpha sigmaSq P (H theta₁ omega)) ≤
        C (H theta₁ omega) * (secondStageVal alpha sigmaSq P (H theta₁ omega) -
          weightedSumrate alpha sigmaSq W (H theta₁ omega)) ^ xi)
    (hloj₂ : ∀ W ∈ feasiblePrecoders M K P,
      Metric.infDist W (secondStageArgmax alpha sigmaSq P (H theta₂ omega)) ≤
        C (H theta₂ omega) * (secondStageVal alpha sigmaSq P (H theta₂ omega) -
          weightedSumrate alpha sigmaSq W (H theta₂ omega)) ^ xi) :
    let theta := a • theta₁ + b • theta₂
    let M_bar := LFW * LH * DTheta * (2 * Real.sqrt P) + 1
    let C_bar := (CH * M_bar ^ (xi - 1 / 2)) ^ 2 * LFW * LH
    let rho₀ := 2 * LFW * LH * C_bar + L1
    a * secondStageVal alpha sigmaSq P (H theta₁ omega) +
        b * secondStageVal alpha sigmaSq P (H theta₂ omega) -
        (rho₀ / 2) * a * b * ‖theta₁ - theta₂‖ ^ 2 ≤
      secondStageVal alpha sigmaSq P (H theta omega) := by
  intro theta M_bar C_bar rho₀
  obtain ⟨Wstar_om, hWstar_arg⟩ := nonempty_secondStageArgmax alpha hσ hP (H theta omega)
  let gStar_om : EuclideanSpace ℝ (Fin S) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S))).symm
      (fderiv ℝ (fun y ↦ weightedSumrate alpha sigmaSq Wstar_om (H y omega)) theta)
  have h1_eq : (1 - (1 : ℝ)) • theta + (1 : ℝ) • theta₁ = theta₁ := by simp
  have h2_eq : (1 - (1 : ℝ)) • theta + (1 : ℝ) • theta₂ = theta₂ := by simp
  have hstep1 := pointwise_secondStageVal_sub_le (CH := CH) hσ hP hLH hLFW hxi hF_grad_diff
    hHc2 hHbd hHlip hcomp_lip hWstar_arg (gStar_om := gStar_om) rfl (thetaHat := theta₁)
    zero_lt_one le_rfl (by rw [h1_eq]; exact hC1_nn) (by rw [h1_eq]; exact hC1_le)
    (by rw [h1_eq]; exact hloj₁)
  have hstep2 := pointwise_secondStageVal_sub_le (CH := CH) hσ hP hLH hLFW hxi hF_grad_diff
    hHc2 hHbd hHlip hcomp_lip hWstar_arg (gStar_om := gStar_om) rfl (thetaHat := theta₂)
    zero_lt_one le_rfl (by rw [h2_eq]; exact hC2_nn) (by rw [h2_eq]; exact hC2_le)
    (by rw [h2_eq]; exact hloj₂)
  simp only [h1_eq, h2_eq, one_pow, mul_one] at hstep1 hstep2
  have hsub1 : theta - theta₁ = (-b) • (theta₁ - theta₂) := by
    calc theta - theta₁ = (a • theta₁ + b • theta₂) - (a + b) • theta₁ := by rw [hab, one_smul]
      _ = (-b) • (theta₁ - theta₂) := by module
  have hsub2 : theta - theta₂ = a • (theta₁ - theta₂) := by
    calc theta - theta₂ = (a • theta₁ + b • theta₂) - (a + b) • theta₂ := by rw [hab, one_smul]
      _ = a • (theta₁ - theta₂) := by module
  have hnorm1 : ‖theta - theta₁‖ = b * ‖theta₁ - theta₂‖ := by
    rw [hsub1, norm_smul, norm_neg, Real.norm_of_nonneg hb]
  have hnorm2 : ‖theta - theta₂‖ = a * ‖theta₁ - theta₂‖ := by
    rw [hsub2, norm_smul, Real.norm_of_nonneg ha]
  have hb_le_one : b ≤ 1 := by linarith
  have ha_le_one : a ≤ 1 := by linarith
  have hC_bound : ∀ d : ℝ, 0 ≤ d → d ≤ DTheta →
      (CH * (LFW * LH * d * (2 * Real.sqrt P)) ^ (xi - 1 / 2)) ^ 2 * LFW * LH ≤ C_bar := by
    intro d hd_nn hd_le
    have hM_nn : 0 ≤ LFW * LH * d * (2 * Real.sqrt P) := by positivity
    have hM_le : LFW * LH * d * (2 * Real.sqrt P) ≤ M_bar := by
      have hmul : LFW * LH * d * (2 * Real.sqrt P) ≤ LFW * LH * DTheta * (2 * Real.sqrt P) := by
        gcongr
      dsimp only [M_bar]
      linarith
    have hrpow := Real.rpow_le_rpow hM_nn hM_le (sub_nonneg.mpr hxi)
    have hbase : CH * (LFW * LH * d * (2 * Real.sqrt P)) ^ (xi - 1 / 2) ≤
        CH * M_bar ^ (xi - 1 / 2) :=
      mul_le_mul_of_nonneg_left hrpow hCH.le
    have hsq : (CH * (LFW * LH * d * (2 * Real.sqrt P)) ^ (xi - 1 / 2)) ^ 2 ≤
        (CH * M_bar ^ (xi - 1 / 2)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hCH.le (Real.rpow_nonneg hM_nn _)) hbase 2
    dsimp only [C_bar]
    gcongr
  have hC1_bar := hC_bound ‖theta - theta₁‖ (norm_nonneg _)
    (by rw [hnorm1]; calc b * ‖theta₁ - theta₂‖ ≤ 1 * DTheta := by gcongr
        _ = DTheta := one_mul _)
  have hC2_bar := hC_bound ‖theta - theta₂‖ (norm_nonneg _)
    (by rw [hnorm2]; calc a * ‖theta₁ - theta₂‖ ≤ 1 * DTheta := by gcongr
        _ = DTheta := one_mul _)
  have hstep1' : secondStageVal alpha sigmaSq P (H theta₁ omega) -
        secondStageVal alpha sigmaSq P (H theta omega) ≤
      -⟪gStar_om, theta - theta₁⟫ + (rho₀ / 2) * (b ^ 2 * ‖theta₁ - theta₂‖ ^ 2) := by
    have hcoef : LFW * LH * ((CH * (LFW * LH * ‖theta - theta₁‖ *
        (2 * Real.sqrt P)) ^ (xi - 1 / 2)) ^ 2 * LFW * LH) + L1 / 2 ≤ rho₀ / 2 := by
      dsimp only [rho₀]
      have hmul : LFW * LH * ((CH * (LFW * LH * ‖theta - theta₁‖ *
          (2 * Real.sqrt P)) ^ (xi - 1 / 2)) ^ 2 * LFW * LH) ≤ LFW * LH * C_bar :=
        mul_le_mul_of_nonneg_left hC1_bar (mul_nonneg hLFW.le hLH.le)
      linarith
    have hq := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖theta - theta₁‖)
    have hnsq1 : ‖theta - theta₁‖ ^ 2 = b ^ 2 * ‖theta₁ - theta₂‖ ^ 2 := by
      rw [hnorm1, mul_pow]
    rw [← hnsq1]
    linarith [hstep1, hq]
  have hstep2' : secondStageVal alpha sigmaSq P (H theta₂ omega) -
        secondStageVal alpha sigmaSq P (H theta omega) ≤
      -⟪gStar_om, theta - theta₂⟫ + (rho₀ / 2) * (a ^ 2 * ‖theta₁ - theta₂‖ ^ 2) := by
    have hcoef : LFW * LH * ((CH * (LFW * LH * ‖theta - theta₂‖ *
        (2 * Real.sqrt P)) ^ (xi - 1 / 2)) ^ 2 * LFW * LH) + L1 / 2 ≤ rho₀ / 2 := by
      dsimp only [rho₀]
      have hmul : LFW * LH * ((CH * (LFW * LH * ‖theta - theta₂‖ *
          (2 * Real.sqrt P)) ^ (xi - 1 / 2)) ^ 2 * LFW * LH) ≤ LFW * LH * C_bar :=
        mul_le_mul_of_nonneg_left hC2_bar (mul_nonneg hLFW.le hLH.le)
      linarith
    have hq := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖theta - theta₂‖)
    have hnsq2 : ‖theta - theta₂‖ ^ 2 = a ^ 2 * ‖theta₁ - theta₂‖ ^ 2 := by
      rw [hnorm2, mul_pow]
    rw [← hnsq2]
    linarith [hstep2, hq]
  have hcancel : a * (-⟪gStar_om, theta - theta₁⟫) + b * (-⟪gStar_om, theta - theta₂⟫) = 0 := by
    rw [hsub1, hsub2, real_inner_smul_right, real_inner_smul_right]
    ring
  have hquad : a * ((rho₀ / 2) * (b ^ 2 * ‖theta₁ - theta₂‖ ^ 2)) +
      b * ((rho₀ / 2) * (a ^ 2 * ‖theta₁ - theta₂‖ ^ 2)) =
      (rho₀ / 2) * a * b * ‖theta₁ - theta₂‖ ^ 2 := by
    calc a * ((rho₀ / 2) * (b ^ 2 * ‖theta₁ - theta₂‖ ^ 2)) +
          b * ((rho₀ / 2) * (a ^ 2 * ‖theta₁ - theta₂‖ ^ 2))
        = (rho₀ / 2) * a * b * (a + b) * ‖theta₁ - theta₂‖ ^ 2 := by ring
      _ = (rho₀ / 2) * a * b * 1 * ‖theta₁ - theta₂‖ ^ 2 := by rw [hab]
      _ = (rho₀ / 2) * a * b * ‖theta₁ - theta₂‖ ^ 2 := by ring
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hstep1' ha)
    (mul_le_mul_of_nonneg_left hstep2' hb)
  have hlhs_eq : a * (secondStageVal alpha sigmaSq P (H theta₁ omega) -
        secondStageVal alpha sigmaSq P (H theta omega)) +
      b * (secondStageVal alpha sigmaSq P (H theta₂ omega) -
        secondStageVal alpha sigmaSq P (H theta omega)) =
      a * secondStageVal alpha sigmaSq P (H theta₁ omega) +
        b * secondStageVal alpha sigmaSq P (H theta₂ omega) -
        secondStageVal alpha sigmaSq P (H theta omega) := by
    calc a * (secondStageVal alpha sigmaSq P (H theta₁ omega) -
            secondStageVal alpha sigmaSq P (H theta omega)) +
          b * (secondStageVal alpha sigmaSq P (H theta₂ omega) -
            secondStageVal alpha sigmaSq P (H theta omega))
        = a * secondStageVal alpha sigmaSq P (H theta₁ omega) +
            b * secondStageVal alpha sigmaSq P (H theta₂ omega) -
            (a + b) * secondStageVal alpha sigmaSq P (H theta omega) := by ring
      _ = a * secondStageVal alpha sigmaSq P (H theta₁ omega) +
            b * secondStageVal alpha sigmaSq P (H theta₂ omega) -
            secondStageVal alpha sigmaSq P (H theta omega) := by rw [hab, one_mul]
  linarith

/-- Under full Assumption A (`SatisfiesAssumptionA`) with Łojasiewicz exponent `1 / 2 ≤ xi` on a
nonempty compact convex constraint set `Theta`, the negative expected first-stage objective
`-firstStageObj alpha sigmaSq P H` is `rho`-weakly convex on `Theta` for every `rho ≥ rho₀`,
where `rho₀ ≥ L1 > 0` dominates the uniform smoothness constant `L1` of the composed sumrate. -/
theorem exists_isWeaklyConvexOn_neg_firstStageObj_of_assumptionA {M K S : ℕ} {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {alpha sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) {P : ℝ} (hP : 0 ≤ P)
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    (hne : Theta.Nonempty) (hconv : Convex ℝ Theta) (hcomp : IsCompact Theta)
    {C : PrecoderSpace M K → ℝ} {xi CH BH LH LgradH : ℝ}
    (hA : SatisfiesAssumptionA alpha sigmaSq P H Theta C xi CH BH LH LgradH)
    (hxi : 1 / 2 ≤ xi) :
    ∃ rho₀ > 0, ∃ L1 > 0,
      (∀ rho ≥ rho₀,
        L1 ≤ rho ∧
        NonsmoothOptimization.IsWeaklyConvexOn rho Theta
          (fun theta ↦ -firstStageObj alpha sigmaSq P H theta)) ∧
      (∀ᵐ omega, ∀ W ∈ feasiblePrecoders M K P, ∀ theta₁ theta₂,
        ‖fderiv ℝ (fun theta ↦ weightedSumrate alpha sigmaSq W (H theta omega)) theta₁ -
          fderiv ℝ (fun theta ↦ weightedSumrate alpha sigmaSq W (H theta omega)) theta₂‖ ≤
          L1 * ‖theta₁ - theta₂‖) := by
  rcases hA with ⟨hloj, hreg⟩
  have ⟨hCH, hBH, hLH, _, hC_bd, _, hH_ae⟩ := hreg
  obtain ⟨_, _, LFW, hLFW, hF_grad⟩ := exists_weightedSumrate_channel_grad_bounds alpha hσ hP hBH
  have hF_grad_diff : ∀ W ∈ feasiblePrecoders M K P, ∀ W' ∈ feasiblePrecoders M K P,
      ∀ H' ∈ Metric.closedBall (0 : PrecoderSpace M K) BH,
        ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) H' -
          fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W' z) H'‖ ≤ LFW * ‖W - W'‖ :=
    fun W hW W' hW' H' hH' ↦ (hF_grad W hW W' hW' H' hH').2
  obtain ⟨_, _, _, _, L1, hL1, _, _, hae_c, _, hprob⟩ :=
    exists_composed_weightedSumrate_smooth_bounds alpha hσ hP hreg
  obtain ⟨hint, _⟩ := hprob
  obtain ⟨x₀, _, hx₀_max⟩ := hcomp.exists_isMaxOn hne continuous_norm.continuousOn
  set DTheta : ℝ := 2 * ‖x₀‖
  have hD_nn : 0 ≤ DTheta := by positivity
  have hD_le : ∀ theta₁ ∈ Theta, ∀ theta₂ ∈ Theta, ‖theta₁ - theta₂‖ ≤ DTheta := by
    intro theta₁ h1 theta₂ h2
    calc ‖theta₁ - theta₂‖ ≤ ‖theta₁‖ + ‖theta₂‖ := norm_sub_le _ _
      _ ≤ ‖x₀‖ + ‖x₀‖ := add_le_add (hx₀_max h1) (hx₀_max h2)
      _ = DTheta := by dsimp only [DTheta]; ring
  set M_bar : ℝ := LFW * LH * DTheta * (2 * Real.sqrt P) + 1
  set C_bar : ℝ := (CH * M_bar ^ (xi - 1 / 2)) ^ 2 * LFW * LH
  set rho₀ : ℝ := 2 * LFW * LH * C_bar + L1
  have hC_bar_nn : 0 ≤ C_bar := by positivity
  have hL1_le_rho₀ : L1 ≤ rho₀ := by
    dsimp only [rho₀]
    linarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * LFW) hLH.le) hC_bar_nn]
  have hrho₀_pos : 0 < rho₀ := lt_of_lt_of_le hL1 hL1_le_rho₀
  have hwc₀ : NonsmoothOptimization.IsWeaklyConvexOn rho₀ Theta
      (fun theta ↦ -firstStageObj alpha sigmaSq P H theta) := by
    rw [NonsmoothOptimization.isWeaklyConvexOn_iff]
    refine ⟨hconv, fun theta₁ h1 theta₂ h2 a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    set theta := a • theta₁ + b • theta₂
    set c : ℝ := (rho₀ / 2) * a * b * ‖theta₁ - theta₂‖ ^ 2
    have hae : ∀ᵐ omega,
        a * secondStageVal alpha sigmaSq P (H theta₁ omega) +
          b * secondStageVal alpha sigmaSq P (H theta₂ omega) - c ≤
        secondStageVal alpha sigmaSq P (H theta omega) := by
      filter_upwards [hloj.2 theta₁ h1, hloj.2 theta₂ h2, hC_bd theta₁ h1, hC_bd theta₂ h2,
        hH_ae, hae_c] with omega ⟨hC1_nn, hloj₁⟩ ⟨hC2_nn, hloj₂⟩ hC1_le hC2_le
        ⟨hHc2, hHbd, hHlip, _⟩ hcomp_lip
      exact pointwise_secant_bound_of_lojasiewicz hσ hP hCH hLH hLFW hxi hD_nn hF_grad_diff
        hHc2 hHbd hHlip hcomp_lip ha hb hab (hD_le theta₁ h1 theta₂ h2)
        hC1_nn hC1_le hC2_nn hC2_le hloj₁ hloj₂
    have hint_ab : Integrable (fun omega ↦
        a * secondStageVal alpha sigmaSq P (H theta₁ omega) +
          b * secondStageVal alpha sigmaSq P (H theta₂ omega)) :=
      ((hint theta₁).const_mul a).add ((hint theta₂).const_mul b)
    have hint_le := integral_mono_ae (hint_ab.sub (integrable_const c)) (hint theta) hae
    dsimp only [Pi.sub_apply, Pi.add_apply] at hint_le
    rw [integral_sub hint_ab (integrable_const c),
      integral_add ((hint theta₁).const_mul a) ((hint theta₂).const_mul b),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
      ← firstStageObj_def, ← firstStageObj_def, ← firstStageObj_def] at hint_le
    have hnsq := norm_convex_combo_sq_local theta₁ theta₂ ha hb hab
    dsimp only [theta, c] at hint_le ⊢
    rw [hnsq]
    linarith
  exact ⟨rho₀, hrho₀_pos, L1, hL1,
    fun rho hrho ↦ ⟨hL1_le_rho₀.trans hrho, hwc₀.mono hrho⟩, hae_c⟩

end WeakConvexityAssumptionA

/-! ### Uncoupled Weak-Convexity Counterexample (`izosga_icassp.tex:266`) and Non-Zero Gradient -/

section CounterexampleAndNonConstantGradient

private lemma half_mul_le_sin_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ Real.sin t := by
  let φ : ℝ → ℝ := fun x ↦ Real.sin x - x / 2
  have hderiv : ∀ x : ℝ, HasDerivAt φ (Real.cos x - 1 / 2) x := fun x ↦
    (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).div_const 2)
  have hmono : MonotoneOn φ (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hderiv x).deriv]
    have hcos : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
    have hxsq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    linarith
  have h0t := hmono (left_mem_Icc.2 zero_le_one) ⟨ht0, ht1⟩ ht0
  dsimp only [φ] at h0t
  simp only [Real.sin_zero, zero_div, sub_self] at h0t
  linarith

private lemma log_sub_log_ge_of_le_local {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    (B - A) / B ≤ Real.log B - Real.log A := by
  have hB : 0 < B := hA.trans_le hAB
  rw [← Real.log_div hB.ne' hA.ne']
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hB hA)
  rw [inv_div] at h1
  have h_eq : 1 - A / B = (B - A) / B := by field_simp
  linarith

private noncomputable def cuspChannel (theta : EuclideanSpace ℝ (Fin 1))
    (_ : EuclideanSpace ℝ (Fin 1)) : PrecoderSpace 1 2 :=
  WithLp.toLp 2 (fun p : Fin 2 × Fin 1 ↦
    if p.1 = 0 then ((2 + Real.sin (theta 0) : ℝ) : ℂ) else ((2 - Real.sin (theta 0) : ℝ) : ℂ))

private lemma cuspChannel_eq_add_smul (theta omega : EuclideanSpace ℝ (Fin 1)) :
    cuspChannel theta omega =
      WithLp.toLp 2 (fun _ : Fin 2 × Fin 1 ↦ (2 : ℂ)) +
        Real.sin (theta 0) •
          WithLp.toLp 2 (fun p : Fin 2 × Fin 1 ↦ if p.1 = 0 then (1 : ℂ) else (-1 : ℂ)) := by
  ext ⟨k, m⟩
  fin_cases k <;>
    simp [cuspChannel, PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, sub_eq_add_neg]

private lemma cuspChannel_secondStageVal_zero_le :
    secondStageVal (fun _ ↦ 1) (fun _ ↦ 1) 1 (cuspChannel 0 0) ≤ Real.log 5 / Real.log 2 := by
  rw [secondStageVal_def]
  have hne : ((fun W ↦ weightedSumrate (fun _ ↦ 1) (fun _ ↦ 1) W (cuspChannel 0 0)) ''
      feasiblePrecoders 1 2 1).Nonempty :=
    ⟨_, ⟨0, by simp [mem_feasiblePrecoders_iff], rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨W, hW, rfl⟩
  set p₀ : ℝ := ‖W (0, 0)‖ ^ 2
  set p₁ : ℝ := ‖W (1, 0)‖ ^ 2
  have hp0 : 0 ≤ p₀ := sq_nonneg _
  have hp1 : 0 ≤ p₁ := sq_nonneg _
  have hsum : p₀ + p₁ ≤ 1 := by
    have hsq : ‖W‖ ^ 2 ≤ 1 := mem_feasiblePrecoders_iff.mp hW
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at hsq
    simpa [Fin.sum_univ_two, p₀, p₁] using hsq
  have hinner : ∀ k j : Fin 2,
      ‖inner ℂ (receiverVec (cuspChannel 0 0) k) (receiverVec W j)‖ ^ 2 =
        4 * ‖W (j, 0)‖ ^ 2 := fun k j ↦ by
    have hk : cuspChannel 0 0 (k, 0) = (2 : ℂ) := by
      fin_cases k <;> simp [cuspChannel]
    rw [PiLp.inner_apply, Fin.sum_univ_one, receiverVec_apply, receiverVec_apply, hk,
      RCLike.inner_apply, norm_mul, Complex.norm_conj, Complex.norm_ofNat, mul_pow]
    ring
  have hsinr0 : 1 + sinr (fun _ ↦ 1) 0 W (cuspChannel 0 0) =
      (1 + 4 * (p₀ + p₁)) / (1 + 4 * p₁) := by
    rw [sinr_def]
    have her : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
    rw [her, Finset.sum_singleton, hinner 0 0, hinner 0 1]
    dsimp only [p₀, p₁]
    have hden : 4 * ‖W (1, 0)‖ ^ 2 + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hsinr1 : 1 + sinr (fun _ ↦ 1) 1 W (cuspChannel 0 0) =
      (1 + 4 * (p₀ + p₁)) / (1 + 4 * p₀) := by
    rw [sinr_def]
    have her : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
    rw [her, Finset.sum_singleton, hinner 1 1, hinner 1 0]
    dsimp only [p₀, p₁]
    have hden : 4 * ‖W (0, 0)‖ ^ 2 + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hprod_le : (1 + sinr (fun _ ↦ 1) 0 W (cuspChannel 0 0)) *
      (1 + sinr (fun _ ↦ 1) 1 W (cuspChannel 0 0)) ≤ 5 := by
    rw [hsinr0, hsinr1, div_mul_div_comm, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (p₀ + p₁), mul_nonneg hp0 hp1]
  have hpos0 : 0 < 1 + sinr (fun _ ↦ 1) 0 W (cuspChannel 0 0) := by
    rw [hsinr0]; positivity
  have hpos1 : 0 < 1 + sinr (fun _ ↦ 1) 1 W (cuspChannel 0 0) := by
    rw [hsinr1]; positivity
  dsimp only
  rw [weightedSumrate_def, Fin.sum_univ_two]
  simp only [one_mul]
  rw [← add_div, ← Real.log_mul hpos0.ne' hpos1.ne']
  exact div_le_div_of_nonneg_right (Real.log_le_log (mul_pos hpos0 hpos1) hprod_le)
    (Real.log_nonneg (by norm_num))

private lemma cuspChannel_secondStageVal_single_ge (t : ℝ) :
    Real.log (1 + (2 + Real.sin t) ^ 2) / Real.log 2 ≤
      secondStageVal (fun _ ↦ 1) (fun _ ↦ 1) 1 (cuspChannel (EuclideanSpace.single 0 t) 0) ∧
    Real.log (1 + (2 + Real.sin t) ^ 2) / Real.log 2 ≤
      secondStageVal (fun _ ↦ 1) (fun _ ↦ 1) 1 (cuspChannel (EuclideanSpace.single 0 (-t)) 0) := by
  have hσ : ∀ _ : Fin 2, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  refine ⟨?_, ?_⟩
  · let W₀ : PrecoderSpace 1 2 := EuclideanSpace.single (0, 0) (1 : ℂ)
    have hW₀ : W₀ ∈ feasiblePrecoders 1 2 1 := by
      rw [mem_feasiblePrecoders_iff, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp [W₀, Fin.sum_univ_two]
    have hval : weightedSumrate (fun _ ↦ 1) (fun _ ↦ 1) W₀
        (cuspChannel (EuclideanSpace.single 0 t) 0) =
        Real.log (1 + (2 + Real.sin t) ^ 2) / Real.log 2 := by
      have her0 : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
      have her1 : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
      rw [weightedSumrate_def, Fin.sum_univ_two]
      simp only [one_mul, sinr_def, her0, her1, Finset.sum_singleton, PiLp.inner_apply,
        Fin.sum_univ_one, receiverVec_apply, cuspChannel, W₀, PiLp.single_apply,
        Prod.mk.injEq, Fin.reduceEq, and_true, ↓reduceIte, zero_mul,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        div_one, zero_div, add_zero, Real.log_one, RCLike.inner_apply, one_mul,
        Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← hval]
    exact le_secondStageVal (fun _ ↦ 1) hσ 1 hW₀
  · let W₁ : PrecoderSpace 1 2 := EuclideanSpace.single (1, 0) (1 : ℂ)
    have hW₁ : W₁ ∈ feasiblePrecoders 1 2 1 := by
      rw [mem_feasiblePrecoders_iff, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp [W₁, Fin.sum_univ_two]
    have hval : weightedSumrate (fun _ ↦ 1) (fun _ ↦ 1) W₁
        (cuspChannel (EuclideanSpace.single 0 (-t)) 0) =
        Real.log (1 + (2 + Real.sin t) ^ 2) / Real.log 2 := by
      have her0 : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
      have her1 : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
      rw [weightedSumrate_def, Fin.sum_univ_two]
      simp only [one_mul, sinr_def, her0, her1, Finset.sum_singleton, PiLp.inner_apply,
        Fin.sum_univ_one, receiverVec_apply, cuspChannel, W₁, PiLp.single_apply,
        Prod.mk.injEq, Fin.reduceEq, and_true, ↓reduceIte, zero_mul,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        div_one, zero_div, add_zero, Real.log_one, RCLike.inner_apply, one_mul,
        Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sin_neg,
        sub_neg_eq_add]
    rw [← hval]
    exact le_secondStageVal (fun _ ↦ 1) hσ 1 hW₁

/-- Counterexample to the uncoupled weak-convexity claim (`izosga_icassp.tex:266`): there exists a
smooth, uniformly bounded, Lipschitz, Lipschitz-gradient channel satisfying `HasChannelRegularity`
on a compact convex nonempty ball `Theta` for which `-firstStageObj` is not `rho`-weakly convex on
`Theta` for any `rho : ℝ`. -/
theorem not_forall_isWeaklyConvexOn_of_channelRegularity_alone :
    ∃ (Ω : Type) (instMS : MeasureSpace Ω)
      (H : EuclideanSpace ℝ (Fin 1) → Ω → PrecoderSpace 1 2)
      (Theta : Set (EuclideanSpace ℝ (Fin 1)))
      (alpha sigmaSq : Fin 2 → ℝ) (P : ℝ)
      (C : PrecoderSpace 1 2 → ℝ) (CH BH LH LgradH : ℝ),
      @IsProbabilityMeasure Ω (@MeasureSpace.toMeasurableSpace Ω instMS) (@volume Ω instMS) ∧
      (∀ k, 0 < alpha k) ∧
      (∀ k, 0 < sigmaSq k) ∧
      0 < P ∧
      Theta.Nonempty ∧
      IsCompact Theta ∧
      Convex ℝ Theta ∧
      @HasChannelRegularity 1 2 1 Ω instMS H Theta C CH BH LH LgradH ∧
      ∀ rho : ℝ, ¬ NonsmoothOptimization.IsWeaklyConvexOn rho Theta
        (fun theta ↦ -@firstStageObj 1 2 1 Ω instMS alpha sigmaSq P H theta) := by
  let Ω := EuclideanSpace ℝ (Fin 1)
  let instMS : MeasureSpace Ω := ⟨ProbabilityTheory.stdGaussian Ω⟩
  let Theta : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let v₀ : PrecoderSpace 1 2 := WithLp.toLp 2 (fun _ : Fin 2 × Fin 1 ↦ (2 : ℂ))
  let v₁ : PrecoderSpace 1 2 :=
    WithLp.toLp 2 (fun p : Fin 2 × Fin 1 ↦ if p.1 = 0 then (1 : ℂ) else (-1 : ℂ))
  let BH : ℝ := ‖v₀‖ + ‖v₁‖ + 1
  let LH : ℝ := ‖v₁‖ + 1
  let L₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hL₀_norm : ‖L₀‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa [L₀, Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 1)
  have hprob : @IsProbabilityMeasure Ω (@MeasureSpace.toMeasurableSpace Ω instMS)
      (@volume Ω instMS) :=
    ProbabilityTheory.isProbabilityMeasure_stdGaussian
  have hfderiv : ∀ (omega : Ω) (theta : EuclideanSpace ℝ (Fin 1)),
      HasFDerivAt (fun t ↦ cuspChannel t omega)
        (Real.cos (theta 0) • L₀.smulRight v₁) theta := fun omega theta ↦ by
    have heq : (fun t ↦ cuspChannel t omega) = fun t ↦ v₀ + Real.sin (t 0) • v₁ :=
      funext fun t ↦ cuspChannel_eq_add_smul t omega
    rw [heq]
    have hsin : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (L₀ t))
        (Real.cos (L₀ theta) • L₀) theta :=
      (Real.hasDerivAt_sin (L₀ theta)).comp_hasFDerivAt theta L₀.hasFDerivAt
    have hsin' : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (t 0))
        (Real.cos (theta 0) • L₀) theta := hsin
    convert (hsin'.smul_const v₁).const_add v₀ using 1
    ext u ⟨i, j⟩
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
    ring
  have hsmul_norm : ‖L₀.smulRight v₁‖ ≤ ‖v₁‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v₁) fun x ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_comm]
    have hx : ‖L₀ x‖ ≤ ‖x‖ := by
      calc ‖L₀ x‖ ≤ ‖L₀‖ * ‖x‖ := ContinuousLinearMap.le_opNorm L₀ x
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hL₀_norm (norm_nonneg x)
        _ = ‖x‖ := one_mul _
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg v₁)
  have hreg : @HasChannelRegularity 1 2 1 Ω instMS cuspChannel Theta (fun _ ↦ 0) 1 BH LH LH := by
    refine ⟨zero_lt_one, by positivity, by positivity, by positivity,
      fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ zero_le_one,
      fun _ ↦ measurable_const, Filter.Eventually.of_forall fun omega ↦ ?_⟩
    have hc2 : ContDiff ℝ 2 (fun t ↦ cuspChannel t omega) := by
      have heq : (fun t ↦ cuspChannel t omega) = fun t ↦ v₀ + Real.sin (t 0) • v₁ :=
        funext fun t ↦ cuspChannel_eq_add_smul t omega
      rw [heq]
      exact (contDiff_const.add
        ((Real.contDiff_sin.comp L₀.contDiff).smul contDiff_const)).of_le le_top
    have hbd : ∀ theta, ‖cuspChannel theta omega‖ ≤ BH := fun theta ↦ by
      rw [cuspChannel_eq_add_smul]
      have hsin_le : |Real.sin (theta 0)| ≤ 1 := Real.abs_sin_le_one (theta 0)
      calc ‖v₀ + Real.sin (theta 0) • v₁‖ ≤ ‖v₀‖ + ‖Real.sin (theta 0) • v₁‖ := norm_add_le _ _
        _ = ‖v₀‖ + |Real.sin (theta 0)| * ‖v₁‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖v₀‖ + 1 * ‖v₁‖ := by gcongr
        _ ≤ BH := by dsimp only [BH]; linarith
    have hlip : LipschitzWith (Real.toNNReal LH) (fun t ↦ cuspChannel t omega) := by
      refine lipschitzWith_of_nnNorm_fderiv_le (hc2.differentiable (by decide)) fun theta ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal LH (by positivity),
        (hfderiv omega theta).fderiv, norm_smul, Real.norm_eq_abs]
      calc |Real.cos (theta 0)| * ‖L₀.smulRight v₁‖ ≤ 1 * ‖v₁‖ :=
            mul_le_mul (Real.abs_cos_le_one _) hsmul_norm (norm_nonneg _) zero_le_one
        _ ≤ LH := by dsimp only [LH]; linarith
    have hgrad_lip : ∀ theta₁ theta₂,
        ‖fderiv ℝ (fun t ↦ cuspChannel t omega) theta₁ -
          fderiv ℝ (fun t ↦ cuspChannel t omega) theta₂‖ ≤ LH * ‖theta₁ - theta₂‖ := by
      intro theta₁ theta₂
      rw [(hfderiv omega theta₁).fderiv, (hfderiv omega theta₂).fderiv, ← sub_smul, norm_smul,
        Real.norm_eq_abs]
      have hcos : |Real.cos (theta₁ 0) - Real.cos (theta₂ 0)| ≤ |theta₁ 0 - theta₂ 0| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (theta₁ 0) (theta₂ 0)
      have hcoord : |theta₁ 0 - theta₂ 0| ≤ ‖theta₁ - theta₂‖ := by
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (theta₁ - theta₂) 0
      calc |Real.cos (theta₁ 0) - Real.cos (theta₂ 0)| * ‖L₀.smulRight v₁‖
          ≤ ‖theta₁ - theta₂‖ * ‖v₁‖ :=
            mul_le_mul (hcos.trans hcoord) hsmul_norm (norm_nonneg _) (norm_nonneg _)
        _ ≤ LH * ‖theta₁ - theta₂‖ := by
            dsimp only [LH]
            nlinarith [norm_nonneg (theta₁ - theta₂)]
    exact ⟨hc2, hbd, hlip, hgrad_lip⟩
  refine ⟨Ω, instMS, cuspChannel, Theta, (fun _ ↦ 1), (fun _ ↦ 1), 1, (fun _ ↦ 0), 1, BH, LH, LH,
    hprob, (fun _ ↦ zero_lt_one), (fun _ ↦ zero_lt_one), zero_lt_one,
    Metric.nonempty_closedBall.mpr zero_le_one, isCompact_closedBall 0 1,
    convex_closedBall 0 1, hreg, ?_⟩
  intro rho hwc
  let f : EuclideanSpace ℝ (Fin 1) → ℝ :=
    @firstStageObj 1 2 1 Ω instMS (fun _ ↦ 1) (fun _ ↦ 1) 1 cuspChannel
  have hf_eq : ∀ theta, f theta =
      secondStageVal (fun _ ↦ 1) (fun _ ↦ 1) 1 (cuspChannel theta 0) := fun theta ↦ by
    change ∫ _ : Ω, secondStageVal (fun _ ↦ 1) (fun _ ↦ 1) 1 (cuspChannel theta 0) ∂volume = _
    rw [integral_const, probReal_univ, one_smul]
  set t : ℝ := min 1 (1 / (7 * (max rho 0 + 1)))
  have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_le2 : t ≤ 1 / (7 * (max rho 0 + 1)) := min_le_right _ _
  let xPos : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 t
  let xNeg : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-t)
  have hxPos_mem : xPos ∈ Theta := by
    simp [Theta, xPos, Metric.mem_closedBall, dist_zero_right, abs_of_pos ht_pos, ht_le1]
  have hxNeg_mem : xNeg ∈ Theta := by
    simp [Theta, xNeg, Metric.mem_closedBall, dist_zero_right, abs_of_pos ht_pos, ht_le1]
  have hmid : ((1 : ℝ) / 2) • xPos + ((1 : ℝ) / 2) • xNeg = 0 := by
    ext i
    fin_cases i
    simp [xPos, xNeg]
  have hnorm_pos : ‖xPos‖ = t := by simp [xPos, abs_of_pos ht_pos]
  have hnorm_neg : ‖xNeg‖ = t := by simp [xNeg, abs_of_pos ht_pos]
  have hconv_ineq := (NonsmoothOptimization.isWeaklyConvexOn_iff.1 hwc).2
    hxPos_mem hxNeg_mem (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul, hmid, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, hnorm_pos, hnorm_neg] at hconv_ineq
  have hupper : f 0 ≤ Real.log 5 / Real.log 2 := by
    rw [hf_eq 0]; exact cuspChannel_secondStageVal_zero_le
  have hlower := cuspChannel_secondStageVal_single_ge t
  have hsin_lb : t / 2 ≤ Real.sin t := half_mul_le_sin_of_mem_Icc ht_pos.le ht_le1
  have harg_lb : 5 + 2 * t ≤ 1 + (2 + Real.sin t) ^ 2 := by
    nlinarith [sq_nonneg (Real.sin t)]
  have hlog_lb : (2 / 7 : ℝ) * t ≤ Real.log (1 + (2 + Real.sin t) ^ 2) - Real.log 5 := by
    have h1 := log_sub_log_ge_of_le_local (A := 5) (B := 5 + 2 * t) (by norm_num) (by linarith)
    have h2 : Real.log (5 + 2 * t) ≤ Real.log (1 + (2 + Real.sin t) ^ 2) :=
      Real.log_le_log (by linarith) harg_lb
    have h3 : (2 / 7 : ℝ) * t ≤ (5 + 2 * t - 5) / (5 + 2 * t) := by
      rw [show (5 + 2 * t - 5) = 2 * t by ring, div_mul_eq_mul_div,
        div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hdiv_lb : (2 / 7 : ℝ) * t ≤
      Real.log (1 + (2 + Real.sin t) ^ 2) / Real.log 2 - Real.log 5 / Real.log 2 := by
    rw [← sub_div, le_div_iff₀ hlog2_pos]
    have hmul : (2 / 7 : ℝ) * t * Real.log 2 ≤ (2 / 7 : ℝ) * t * 1 :=
      mul_le_mul_of_nonneg_left hlog2_le (by positivity)
    linarith
  have hquad_ub : (2 / 7 : ℝ) * t ≤ (rho / 2) * t ^ 2 := by
    have h1 : Real.log (1 + (2 + Real.sin t) ^ 2) / Real.log 2 ≤ f xPos := by
      rw [hf_eq xPos]; exact hlower.1
    have h2 : Real.log (1 + (2 + Real.sin t) ^ 2) / Real.log 2 ≤ f xNeg := by
      rw [hf_eq xNeg]; exact hlower.2
    linarith
  have hdiv_t : (2 / 7 : ℝ) ≤ (rho / 2) * t := by
    have hmul : t * (2 / 7 : ℝ) ≤ t * ((rho / 2) * t) := by nlinarith
    exact le_of_mul_le_mul_left hmul ht_pos
  have hrho_le : rho / 2 ≤ max rho 0 + 1 := by linarith [le_max_left rho 0, le_max_right rho 0]
  have hcontra : (rho / 2) * t ≤ 1 / 7 := by
    calc (rho / 2) * t ≤ (max rho 0 + 1) * (1 / (7 * (max rho 0 + 1))) :=
          mul_le_mul hrho_le ht_le2 ht_pos.le (by positivity)
      _ = 1 / 7 := by field_simp
  linarith

private lemma diag2_secondStageVal_sub_ge_of_gain_sub {H₁ H₂ : PrecoderSpace 2 2}
    (h1_01 : H₁ (0, 1) = 0) (h1_10 : H₁ (1, 0) = 0)
    (h1_0_lo : 5 ≤ ‖H₁ (0, 0)‖ ^ 2) (h1_0_hi : ‖H₁ (0, 0)‖ ^ 2 ≤ 13)
    (h1_1_lo : 5 ≤ ‖H₁ (1, 1)‖ ^ 2) (h1_1_hi : ‖H₁ (1, 1)‖ ^ 2 ≤ 13)
    (h2_01 : H₂ (0, 1) = 0) (h2_10 : H₂ (1, 0) = 0)
    (h2_0_lo : 5 ≤ ‖H₂ (0, 0)‖ ^ 2) (h2_0_hi : ‖H₂ (0, 0)‖ ^ 2 ≤ 13)
    (h2_1_lo : 5 ≤ ‖H₂ (1, 1)‖ ^ 2) (h2_1_hi : ‖H₂ (1, 1)‖ ^ 2 ≤ 13)
    {δ : ℝ} (hδ : 0 ≤ δ) (hgap : δ ≤ ‖H₂ (0, 0)‖ ^ 2 - ‖H₁ (0, 0)‖ ^ 2)
    (heq : ‖H₁ (1, 1)‖ ^ 2 = ‖H₂ (1, 1)‖ ^ 2) :
    δ / 3000 ≤
      secondStageVal (fun _ ↦ 1) (fun _ ↦ 1) 1 H₂ -
        secondStageVal (fun _ ↦ 1) (fun _ ↦ 1) 1 H₁ := by
  rw [secondStageVal_diag2_eq h1_01 h1_10 h1_0_lo h1_0_hi h1_1_lo h1_1_hi,
    secondStageVal_diag2_eq h2_01 h2_10 h2_0_lo h2_0_hi h2_1_lo h2_1_hi, ← heq]
  set a := ‖H₁ (0, 0)‖ ^ 2
  set b := ‖H₂ (0, 0)‖ ^ 2
  set c := ‖H₁ (1, 1)‖ ^ 2
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  set A := (a * c + a + c) ^ 2 / (4 * a * c)
  set B := (b * c + b + c) ^ 2 / (4 * b * c)
  have hA_pos : 0 < A := by positivity
  have hB_ub : B ≤ 400 := by
    have hnum : b * c + b + c ≤ 195 := by nlinarith
    have hden : (100 : ℝ) ≤ 4 * b * c := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hBA_id : B - A = (b - a) * (a * b * (c + 1) ^ 2 - c ^ 2) / (4 * a * b * c) := by
    dsimp only [A, B]
    field_simp
    ring
  have hBA_lb : (30 / 169 : ℝ) * δ ≤ B - A := by
    rw [hBA_id, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    have hpoly : 24 * c ^ 2 ≤ a * b * (c + 1) ^ 2 - c ^ 2 := by
      have hab25 : 25 ≤ a * b := by nlinarith
      have h1 : 25 * (c + 1) ^ 2 ≤ a * b * (c + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right hab25 (sq_nonneg _)
      nlinarith
    have h1 : 24 * c ^ 2 * δ ≤ (b - a) * (a * b * (c + 1) ^ 2 - c ^ 2) := by
      calc 24 * c ^ 2 * δ = δ * (24 * c ^ 2) := by ring
        _ ≤ (b - a) * (a * b * (c + 1) ^ 2 - c ^ 2) :=
            mul_le_mul hgap hpoly (by positivity) (by linarith)
    have h2 : 30 * (4 * a * b * c) ≤ 169 * (24 * c ^ 2) := by
      have hab169 : a * b ≤ 169 := by nlinarith
      nlinarith
    nlinarith
  have hAB : A ≤ B := by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 30 / 169) hδ]
  have hlog_lb : δ / 3000 ≤ Real.log B - Real.log A := by
    have h1 := log_sub_log_ge_of_le_local hA_pos hAB
    have h2 : δ / 3000 ≤ (B - A) / B := by
      rw [div_le_div_iff₀ (by norm_num) (hA_pos.trans_le hAB)]
      nlinarith
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  rw [← sub_div, le_div_iff₀ hlog2_pos]
  have hmul : δ / 3000 * Real.log 2 ≤ δ / 3000 * 1 :=
    mul_le_mul_of_nonneg_left hlog2_le (by positivity)
  linarith

private lemma norm_sq_real_mul_exp_I_add_one_local (r θ : ℝ) :
    ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + 1‖ ^ 2 =
      r ^ 2 + 2 * r * Real.cos θ + 1 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal, one_pow, mul_one, Complex.normSq_one]
  have h_re : (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * starRingEnd ℂ 1).re =
      r * Real.cos θ := by
    simp only [map_one, mul_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  rw [h_re]
  ring

private lemma cos_sub_cos_half_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    t / 16 ≤ Real.cos ((1 - t) / 2) - Real.cos (1 / 2) := by
  let φ : ℝ → ℝ := fun u ↦ Real.cos u + u / 8
  have hderiv : ∀ u : ℝ, HasDerivAt φ (-Real.sin u + 1 / 8) u := fun u ↦
    (Real.hasDerivAt_cos u).add ((hasDerivAt_id u).div_const 8)
  have hanti : AntitoneOn φ (Set.Icc ((1 : ℝ) / 4) (1 / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hderiv u).deriv]
    have hsin := half_mul_le_sin_of_mem_Icc (t := u) (by linarith [hu.1]) (by linarith [hu.2])
    linarith [hu.1]
  have hle := hanti (a := (1 - t) / 2) (b := (1 : ℝ) / 2)
    ⟨by linarith, by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)
  dsimp only [φ] at hle
  linarith

private lemma firstStageObj_stochasticDiagChannel_ray_sub_ge
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hcos : c ≤ Real.cos ((1 - t) / 2) - Real.cos (1 / 2)) :
    let instMS : MeasureSpace (EuclideanSpace ℝ (Fin 2)) := ⟨μ⟩
    (3 * c) / 3000 ≤
      @firstStageObj 2 2 2 (EuclideanSpace ℝ (Fin 2)) instMS
        (fun _ ↦ 1) (fun _ ↦ 1) 1 stochasticDiagChannel
        (EuclideanSpace.single 0 ((1 - t) / 2)) -
      @firstStageObj 2 2 2 (EuclideanSpace ℝ (Fin 2)) instMS
        (fun _ ↦ 1) (fun _ ↦ 1) 1 stochasticDiagChannel
        (EuclideanSpace.single 0 ((1 : ℝ) / 2)) := by
  intro instMS
  let _ : MeasureSpace (EuclideanSpace ℝ (Fin 2)) := instMS
  have hprob_v : IsProbabilityMeasure (volume : Measure (EuclideanSpace ℝ (Fin 2))) := ‹_›
  obtain ⟨_, _, _, _, hreg⟩ := satisfiesAssumptionA_stochasticDiagChannel μ
  have hσ : ∀ _ : Fin 2, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hprob⟩ :=
    exists_composed_weightedSumrate_smooth_bounds (fun _ ↦ 1) hσ zero_le_one hreg
  obtain ⟨hint, _⟩ := hprob
  set z₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 ((1 : ℝ) / 2)
  set z₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 ((1 - t) / 2)
  have hz₁_mem : z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((1 : ℝ) / 2) := by
    simp [z₁, Metric.mem_closedBall, dist_zero_right]
  have hz₂_mem : z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((1 : ℝ) / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖z₂‖ = |1 - t| / 2 := by simp [z₂]
    rw [hnorm, abs_of_nonneg (by linarith)]
    linarith
  have hpt : ∀ omega : EuclideanSpace ℝ (Fin 2),
      (3 * c) / 3000 ≤
        secondStageVal (fun _ ↦ 1) (fun _ ↦ 1) 1 (stochasticDiagChannel z₂ omega) -
          secondStageVal (fun _ ↦ 1) (fun _ ↦ 1) 1 (stochasticDiagChannel z₁ omega) := by
    intro omega
    obtain ⟨h1_01, h1_10, h1_0_lo, h1_0_hi, h1_1_lo, h1_1_hi⟩ :=
      stochasticDiagChannel_bounds hz₁_mem omega
    obtain ⟨h2_01, h2_10, h2_0_lo, h2_0_hi, h2_1_lo, h2_1_hi⟩ :=
      stochasticDiagChannel_bounds hz₂_mem omega
    have h11_eq : ‖stochasticDiagChannel z₁ omega (1, 1)‖ ^ 2 =
        ‖stochasticDiagChannel z₂ omega (1, 1)‖ ^ 2 := by
      simp [z₁, z₂]
    have hgap : 3 * c ≤ ‖stochasticDiagChannel z₂ omega (0, 0)‖ ^ 2 -
        ‖stochasticDiagChannel z₁ omega (0, 0)‖ ^ 2 := by
      rw [stochasticDiagChannel_zero_zero, stochasticDiagChannel_zero_zero,
        norm_sq_real_mul_exp_I_add_one_local, norm_sq_real_mul_exp_I_add_one_local]
      have hz1_0 : z₁ 0 = 1 / 2 := by simp [z₁]
      have hz2_0 : z₂ 0 = (1 - t) / 2 := by simp [z₂]
      rw [hz1_0, hz2_0]
      have hr : (3 : ℝ) / 2 ≤ 2 + (1 / 2 : ℝ) * Real.cos (omega 0) := by
        linarith [Real.neg_one_le_cos (omega 0)]
      nlinarith
    exact diag2_secondStageVal_sub_ge_of_gain_sub h1_01 h1_10 h1_0_lo h1_0_hi h1_1_lo h1_1_hi
      h2_01 h2_10 h2_0_lo h2_0_hi h2_1_lo h2_1_hi (by positivity) hgap h11_eq
  have hmono := integral_mono_ae (integrable_const ((3 * c) / 3000))
    ((hint z₂).sub (hint z₁)) (Filter.Eventually.of_forall hpt)
  rw [integral_const, probReal_univ, one_smul] at hmono
  change (3 * c) / 3000 ≤
      ∫ omega : EuclideanSpace ℝ (Fin 2),
        (secondStageVal (fun _ ↦ 1) (fun _ ↦ 1) 1 (stochasticDiagChannel z₂ omega) -
          secondStageVal (fun _ ↦ 1) (fun _ ↦ 1) 1 (stochasticDiagChannel z₁ omega)) at hmono
  rw [integral_sub (hint z₂) (hint z₁), ← firstStageObj_def, ← firstStageObj_def] at hmono
  exact hmono

/-- Quantitative strict gap of `firstStageObj` for `stochasticDiagChannel` between `0` and
`theta0 = EuclideanSpace.single 0 (1 / 2)` under any probability measure on `Ω = ℝ²`. -/
theorem firstStageObj_stochasticDiagChannel_sub_ge
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ] :
    let instMS : MeasureSpace (EuclideanSpace ℝ (Fin 2)) := ⟨μ⟩
    (1 : ℝ) / 16000 ≤
      @firstStageObj 2 2 2 (EuclideanSpace ℝ (Fin 2)) instMS
        (fun _ ↦ 1) (fun _ ↦ 1) 1 stochasticDiagChannel 0 -
      @firstStageObj 2 2 2 (EuclideanSpace ℝ (Fin 2)) instMS
        (fun _ ↦ 1) (fun _ ↦ 1) 1 stochasticDiagChannel
        (EuclideanSpace.single 0 ((1 : ℝ) / 2)) := by
  intro instMS
  have hcos : (1 : ℝ) / 16 ≤ Real.cos ((1 - 1) / 2) - Real.cos (1 / 2) := by
    let φ : ℝ → ℝ := fun u ↦ Real.cos u + u ^ 2 / 4
    have hderiv : ∀ u : ℝ, HasDerivAt φ (-Real.sin u + u / 2) u := fun u ↦ by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 4) (u / 2) u := by
        convert (hasDerivAt_pow 2 u).div_const 4 using 1
        ring
      exact (Real.hasDerivAt_cos u).add hsq
    have hanti : AntitoneOn φ (Set.Icc (0 : ℝ) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
      rw [interior_Icc] at hu
      rw [(hderiv u).deriv]
      linarith [half_mul_le_sin_of_mem_Icc hu.1.le hu.2.le]
    have hle := hanti (a := (0 : ℝ)) (b := (1 : ℝ) / 2) (left_mem_Icc.2 zero_le_one)
      ⟨by norm_num, by norm_num⟩ (by norm_num)
    dsimp only [φ] at hle
    norm_num at hle ⊢
    linarith
  have hray := firstStageObj_stochasticDiagChannel_ray_sub_ge μ zero_le_one le_rfl
    (by norm_num) hcos
  have hzero : EuclideanSpace.single (0 : Fin 2) ((1 - (1 : ℝ)) / 2) = 0 := by
    ext i
    fin_cases i <;> simp
  rw [hzero] at hray
  linarith

/-- Strict inequality `firstStageObj ... theta0 < firstStageObj ... 0` for
`stochasticDiagChannel` at `theta0 = EuclideanSpace.single 0 (1 / 2)`. -/
theorem firstStageObj_stochasticDiagChannel_lt
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ] :
    let instMS : MeasureSpace (EuclideanSpace ℝ (Fin 2)) := ⟨μ⟩
    @firstStageObj 2 2 2 (EuclideanSpace ℝ (Fin 2)) instMS
      (fun _ ↦ 1) (fun _ ↦ 1) 1 stochasticDiagChannel
      (EuclideanSpace.single 0 ((1 : ℝ) / 2)) <
    @firstStageObj 2 2 2 (EuclideanSpace ℝ (Fin 2)) instMS
      (fun _ ↦ 1) (fun _ ↦ 1) 1 stochasticDiagChannel 0 := by
  intro instMS
  have hgap := firstStageObj_stochasticDiagChannel_sub_ge μ
  linarith

/-- Non-stationarity of the Moreau envelope on `stochasticDiagChannel` at
`theta0 = EuclideanSpace.single 0 (1 / 2)`: for any `rho > 0` witnessing weak convexity of
`-firstStageObj` on `closedBall 0 (1 / 2)`, the Moreau envelope gradient at `theta0` is
strictly non-zero. -/
theorem gradient_moreauObj_stochasticDiagChannel_ne_zero
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    {rho : ℝ} (hrho : 0 < rho)
    (hwc : let instMS : MeasureSpace (EuclideanSpace ℝ (Fin 2)) := ⟨μ⟩
      NonsmoothOptimization.IsWeaklyConvexOn rho
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((1 : ℝ) / 2))
        (fun theta ↦ -@firstStageObj 2 2 2 (EuclideanSpace ℝ (Fin 2)) instMS
          (fun _ ↦ 1) (fun _ ↦ 1) 1 stochasticDiagChannel theta)) :
    let instMS : MeasureSpace (EuclideanSpace ℝ (Fin 2)) := ⟨μ⟩
    gradient (@moreauObj 2 2 2 (EuclideanSpace ℝ (Fin 2)) instMS
        (fun _ ↦ 1) (fun _ ↦ 1) 1 stochasticDiagChannel
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((1 : ℝ) / 2)) (2 * rho))
      (EuclideanSpace.single 0 ((1 : ℝ) / 2)) ≠ 0 := by
  intro instMS hgrad_zero
  let _ : MeasureSpace (EuclideanSpace ℝ (Fin 2)) := instMS
  have hprob_v : IsProbabilityMeasure (volume : Measure (EuclideanSpace ℝ (Fin 2))) := ‹_›
  set Theta : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 ((1 : ℝ) / 2)
  set theta0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 ((1 : ℝ) / 2)
  obtain ⟨_, _, _, _, hreg⟩ := satisfiesAssumptionA_stochasticDiagChannel μ
  have hσ : ∀ _ : Fin 2, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hcont : Continuous (firstStageObj (fun _ ↦ 1) (fun _ ↦ 1) 1 stochasticDiagChannel) :=
    continuous_firstStageObj hσ zero_le_one hreg
  have hne : Theta.Nonempty := Metric.nonempty_closedBall.mpr (by norm_num)
  have hclosed : IsClosed Theta := Metric.isClosed_closedBall
  have hconv : Convex ℝ Theta := convex_closedBall 0 ((1 : ℝ) / 2)
  set p := TauCeti.proximalMap
    (compositeObj (fun _ ↦ 1) (fun _ ↦ 1) 1 stochasticDiagChannel Theta)
    (Real.toNNReal (1 / (2 * rho))) theta0
  have hgrad := hasGradientAt_moreauObj hne hclosed hconv hcont hwc hrho theta0
  have hgrad_eq : (2 * rho) • (theta0 - p) = 0 := by
    rw [← hgrad.gradient]
    exact hgrad_zero
  have hp_eq : p = theta0 := by
    rcases smul_eq_zero.mp hgrad_eq with h2rho | hsub
    · linarith
    · exact (sub_eq_zero.mp hsub).symm
  obtain ⟨_, _, _, _, heq_moreau, hle_moreau⟩ :=
    existsUnique_proximal_compositeObj hne hclosed hconv hcont hwc hrho theta0
  set t : ℝ := min ((1 : ℝ) / 2) (1 / (8000 * (rho + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ (1 : ℝ) / 2 := min_le_left _ _
  have ht_le_rho : t ≤ 1 / (8000 * (rho + 1)) := min_le_right _ _
  set z : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 ((1 - t) / 2)
  have hz_mem : z ∈ Theta := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖z‖ = |1 - t| / 2 := by simp [z]
    rw [hnorm, abs_of_nonneg (by linarith)]
    linarith
  have hvar := hle_moreau z hz_mem
  change moreauObj (fun _ ↦ 1) (fun _ ↦ 1) 1 stochasticDiagChannel Theta (2 * rho) theta0 =
    -firstStageObj (fun _ ↦ 1) (fun _ ↦ 1) 1 stochasticDiagChannel p +
      rho * ‖theta0 - p‖ ^ 2 at heq_moreau
  rw [heq_moreau, hp_eq, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
    add_zero] at hvar
  have hdist_sq : ‖theta0 - z‖ ^ 2 = t ^ 2 / 4 := by
    have hdiff : theta0 - z = EuclideanSpace.single (0 : Fin 2) (t / 2) := by
      ext i
      fin_cases i <;> simp [theta0, z]
      ring
    have hnorm : ‖theta0 - z‖ = |t| / 2 := by rw [hdiff]; simp
    rw [hnorm, div_pow, sq_abs]
    ring
  have hupper : firstStageObj (fun _ ↦ 1) (fun _ ↦ 1) 1 stochasticDiagChannel z -
      firstStageObj (fun _ ↦ 1) (fun _ ↦ 1) 1 stochasticDiagChannel theta0 ≤
      rho * (t ^ 2 / 4) := by
    rw [← hdist_sq]
    linarith
  have hlower := firstStageObj_stochasticDiagChannel_ray_sub_ge μ ht_pos.le (by linarith)
    (by positivity) (cos_sub_cos_half_ge ht_pos.le ht_le_half)
  have hdiv : (3 / 48000 : ℝ) ≤ (rho / 4) * t := by
    have h1 : t * (3 / 48000 : ℝ) ≤ t * ((rho / 4) * t) := by
      have h2 : (3 * (t / 16)) / 3000 = t * (3 / 48000 : ℝ) := by ring
      have h3 : rho * (t ^ 2 / 4) = t * ((rho / 4) * t) := by ring
      linarith
    exact le_of_mul_le_mul_left h1 ht_pos
  have hcontra : (rho / 4) * t ≤ (1 : ℝ) / 32000 := by
    calc (rho / 4) * t ≤ ((rho + 1) / 4) * (1 / (8000 * (rho + 1))) :=
          mul_le_mul (by linarith) ht_le_rho ht_pos.le (by positivity)
      _ = 1 / 32000 := by field_simp; ring
  linarith

end CounterexampleAndNonConstantGradient

end Papers.arxiv_2509_16776
