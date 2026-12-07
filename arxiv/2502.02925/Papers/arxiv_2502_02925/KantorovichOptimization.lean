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
import all Papers.arxiv_2502_02925.Defs

import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness

/-!
# Variance Maximization under Kantorovich Dominance (`arxiv:2502.02925`)

Formalization of Sections 4.0–4.3, Proposition `bilinear_form` (Section 5), and Supplement A
(`counterexample_Kramkov`) of Joshua Zoen-Git Hiew, Tongseok Lim, Brendan Pass, and Marcelo Cruz
de Souza, *"Data denoising with self consistency, variance maximization, and the Kantorovich
dominance"* (`arXiv:2502.02925v2`), proved under standard Lean axioms.

## Main declarations

* `exists_mem_kdrOptSet_of_isCompact`, `kdrOptSet_denoising_bound`,
  `tendsto_kdrOptSet_of_tendsto_data`: existence, denoising bound, and consistency for `(12)`
  (Section 4, Theorem 4.1).
* `IsApproachableFromInteriorIn`, `isApproachableFromInterior_of_isClosedUnderContractions`,
  `isApproachableFromInteriorIn_of_isClosedUnderContractions`, `kdrOptSet_stability`,
  `kdrOptSet_stability_univ`: interior approachability and $\mathcal{W}_2$-stability of `(12)`
  (Section 4.1, Theorem 4.5).
* `isClosedUnderContractions_of_isCone`, `kantorovich_same_mean_sq_eq`, `kantorovich_same_mean`,
  `optimality_cone_inner_eq`, `optimality_cone_isCentered_of_centeringInvariant`,
  `optimality_cone_isCentered`, `kdrOptSet_eq_relaxedOptSet_of_centeringInvariant`,
  `kdrOptSet_eq_relaxedOptSet`: translation alignment and cone-domain equivalence of `(12)` and
  `(5)` (Section 4.2).
* `kdrOptSet_convexOrder_of_isClosedUnderWeakOptimizers`,
  `kdrOptSet_mem_maxVarOptSet_of_isClosedUnderWeakOptimizers`,
  `kdrOptSet_mem_selfConsistOptSet_of_isClosedUnderWeakOptimizers`: self-consistency and
  optimality in `(2)` and `(4)` under weak optimizer closedness (Section 4.3).
* `bilinearOptSet`, `kdrCouplingOptSet`, `bilinear_form_of_mem_kdrOptSet`,
  `kdrCouplingOptSet_of_mem_bilinearOptSet`: variance-constrained inner-product maximization
  equivalence (Section 5, Proposition `bilinear_form`).
* `kramkovCost`, `kramkovNu`, `kramkovMuK`, `kramkovMuM`, `kramkovPiK`, `kramkovPiM`,
  `kramkov_cyclic_monotonicity`, `kramkov_transport_cost_strict_lt`, `kramkov_variance_strict_lt`,
  `kramkovMuK_not_mem_selfConsistOptSet`: Supplement A counterexample comparing `(2)` with
  Kramkov–Xu backwards martingale optimal transport.

## Source correspondence & errata

Sections 4.0–4.3, Section 5 (`bilinear_form`), and Supplement A (`counterexample_Kramkov`) of
`KantorovichOrder-SIMODS-ver3.tex` (`arXiv:2502.02925v2`).
In `arXiv:2502.02925v2`, Section 4 Theorem 4.1(ii) omits $\rho \in \mathcal{P}_2(\Omega)$, and
Theorem 4.5 (`thm:stability`) omits $\mathcal{W}_2$-closedness of $\mathcal{D}$ and
$\Omega$-support of the interior approximations; this module proves the sharp repaired statements.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open scoped Papers.arxiv_2502_02925

namespace Papers.arxiv_2502_02925

section KDRBridge

private lemma secondMoment_pos_of_ne_dirac {d : ℕ} {μ : W2Space d} (hμ : μ ≠ diracW2 0) :
    0 < w2SecondMoment μ :=
  lt_of_le_of_ne (w2SecondMoment_nonneg μ) (Ne.symm (w2SecondMoment_eq_zero_iff.not.mpr hμ))
private lemma kdr_pointwise_identity {d : ℕ} (x y b : Euc d) :
    2 * ⟪x - b, y - x⟫ = ‖y - b‖ ^ 2 - ‖x - b‖ ^ 2 - ‖x - y‖ ^ 2 := by
  rw [show x - y = (x - b) - (y - b) by abel, show y - x = (y - b) - (x - b) by abel,
    norm_sub_sq_real (x - b) (y - b), inner_sub_right, real_inner_self_eq_norm_sq]; ring
private lemma integrable_norm_sub_const_sq {d : ℕ} (μ : W2Space d) (b : Euc d) :
    Integrable (fun x : Euc d ↦ ‖x - b‖ ^ 2) (w2Measure μ) :=
  ((w2Measure_memLp_id μ).sub (memLp_const b)).integrable_norm_pow two_ne_zero
private lemma integrable_kdr_inner {d : ℕ} {π : Measure (Euc d × Euc d)} {μ ν : W2Space d}
    (hπ : isCoupling π μ ν) (b : Euc d) :
    Integrable (fun z : Euc d × Euc d ↦ ⟪z.1 - b, z.2 - z.1⟫) π := by
  have hπ' := isCoupling_iff.mp hπ; have : IsProbabilityMeasure π := hπ'.isProbabilityMeasure
  exact (((w2Measure_memLp_id μ).comp_measurePreserving hπ'.measurePreserving_fst).sub
    (memLp_const b)).integrable_inner
    (((w2Measure_memLp_id ν).comp_measurePreserving hπ'.measurePreserving_snd).sub
      ((w2Measure_memLp_id μ).comp_measurePreserving hπ'.measurePreserving_fst))
private lemma kdr_coupling_integral_eq {d : ℕ} {π : Measure (Euc d × Euc d)} {μ ν : W2Space d}
    (hπ : isCoupling π μ ν) :
    2 * ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫ ∂π =
      w2Variance ν - ∫ x, ‖x - w2Mean ν‖ ^ 2 ∂(w2Measure μ) -
        ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ^ 2 ∂π := by
  have hπ' := isCoupling_iff.mp hπ
  have h1 := hπ'.integrable_comp_fst (integrable_norm_sub_const_sq μ (w2Mean ν))
  have h2 := hπ'.integrable_comp_snd (integrable_norm_sub_const_sq ν (w2Mean ν))
  have h21 : Integrable (fun z : Euc d × Euc d ↦ ‖z.2 - w2Mean ν‖ ^ 2 - ‖z.1 - w2Mean ν‖ ^ 2) π :=
    h2.sub h1
  rw [← integral_const_mul,
    show (fun z : Euc d × Euc d ↦ 2 * ⟪z.1 - w2Mean ν, z.2 - z.1⟫) =
      fun z ↦ (‖z.2 - w2Mean ν‖ ^ 2 - ‖z.1 - w2Mean ν‖ ^ 2) - ‖z.1 - z.2‖ ^ 2 by
      ext z; exact kdr_pointwise_identity z.1 z.2 (w2Mean ν),
    integral_sub h21 (integrable_norm_sq_coupling hπ), integral_sub h2 h1,
    hπ'.integral_comp_snd (integrable_norm_sub_const_sq ν (w2Mean ν)).aestronglyMeasurable,
    hπ'.integral_comp_fst (integrable_norm_sub_const_sq μ (w2Mean ν)).aestronglyMeasurable,
    ← w2Variance_apply]
private lemma kdr_coupling_integral_eq_centered {d : ℕ} {π : Measure (Euc d × Euc d)}
    {μ ν : W2Space d} (hπ : isCoupling π μ ν) :
    ∫ z : Euc d × Euc d, ⟪z.1, z.2 - z.1⟫ ∂π = couplingInnerIntegral π - w2SecondMoment μ := by
  have hπ' := isCoupling_iff.mp hπ
  rw [show (fun z : Euc d × Euc d ↦ ⟪z.1, z.2 - z.1⟫) = fun z ↦ ⟪z.1, z.2⟫ - ‖z.1‖ ^ 2 by
      ext z; rw [inner_sub_right, real_inner_self_eq_norm_sq],
    integral_sub (integrable_inner_coupling hπ)
      (hπ'.integrable_comp_fst (w2Measure_integrable_norm_sq μ)),
    hπ'.integral_comp_fst (w2Measure_integrable_norm_sq μ).aestronglyMeasurable,
    ← couplingInnerIntegral_def, ← w2SecondMoment_def]
private lemma kdr_integral_prod_coupling {d : ℕ} (μ ν : W2Space d) :
    ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫ ∂((w2Measure μ).prod (w2Measure ν)) =
      - ∫ x, ‖x - w2Mean ν‖ ^ 2 ∂(w2Measure μ) := by
  have hcp : isCoupling ((w2Measure μ).prod (w2Measure ν)) μ ν :=
    isCoupling_iff.mpr (TauCeti.isCoupling_prod (w2Measure μ) (w2Measure ν))
  rw [integral_prod _ (integrable_kdr_inner hcp (w2Mean ν))]
  simp_rw [fun x : Euc d ↦ show ∫ y : Euc d, ⟪x - w2Mean ν, y - x⟫ ∂(w2Measure ν) =
      - ‖x - w2Mean ν‖ ^ 2 by
    have hid_ν : Integrable (fun y : Euc d ↦ y) (w2Measure ν) := w2Measure_integrable_id ν
    have hy : Integrable (fun y : Euc d ↦ y - x) (w2Measure ν) := hid_ν.sub (integrable_const x)
    rw [integral_inner hy (x - w2Mean ν), integral_sub hid_ν (integrable_const x),
      integral_const, probReal_univ, one_smul, ← w2Mean_apply,
      show w2Mean ν - x = -(x - w2Mean ν) by abel, inner_neg_right,
      real_inner_self_eq_norm_sq], integral_neg]
private lemma kdrDiscrepancy_eq {d : ℕ} (μ ν : W2Space d) :
    kdrDiscrepancy μ ν =
      (w2Variance ν - ∫ x, ‖x - w2Mean ν‖ ^ 2 ∂(w2Measure μ) - w2Sq μ ν) / 2 := by
  obtain ⟨π₀, hπ₀, hπ₀eq⟩ := exists_optimal_coupling_w2Sq μ ν
  have hπ₀_val : ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫ ∂π₀ =
      (w2Variance ν - ∫ x, ‖x - w2Mean ν‖ ^ 2 ∂(w2Measure μ) - w2Sq μ ν) / 2 := by
    linarith [kdr_coupling_integral_eq hπ₀, hπ₀eq]
  have hle : ∀ r ∈ {x : ℝ | ∃ π : Measure (Euc d × Euc d),
      isCoupling π μ ν ∧ x = ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫ ∂π},
      r ≤ (w2Variance ν - ∫ x, ‖x - w2Mean ν‖ ^ 2 ∂(w2Measure μ) - w2Sq μ ν) / 2 := by
    rintro r ⟨π, hπ, rfl⟩; linarith [kdr_coupling_integral_eq hπ, w2Sq_le_integral hπ]
  rw [kdrDiscrepancy_def]
  exact le_antisymm (csSup_le ⟨_, ⟨π₀, hπ₀, rfl⟩⟩ hle) (le_csSup ⟨_, hle⟩ ⟨π₀, hπ₀, hπ₀_val.symm⟩)
private lemma kdr_coupling_le_kdrDiscrepancy {d : ℕ} {π : Measure (Euc d × Euc d)}
    {μ ν : W2Space d} (hπ : isCoupling π μ ν) :
    ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫ ∂π ≤ kdrDiscrepancy μ ν := by
  rw [kdrDiscrepancy_eq]; linarith [kdr_coupling_integral_eq hπ, w2Sq_le_integral hπ]
private lemma kdr_iff_nonneg_kdrDiscrepancy {d : ℕ} {μ ν : W2Space d} :
    kdr μ ν ↔ 0 ≤ kdrDiscrepancy μ ν := by
  rw [kdr_iff]
  refine ⟨fun ⟨π, hπ, h0⟩ ↦ h0 ▸ kdr_coupling_le_kdrDiscrepancy hπ, fun hD ↦ ?_⟩
  obtain ⟨π₀, hπ₀, hπ₀eq⟩ := exists_optimal_coupling_w2Sq μ ν
  have hb : 0 ≤ ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫ ∂π₀ := by
    have h0 := kdr_coupling_integral_eq hπ₀; rw [← hπ₀eq] at h0; rw [kdrDiscrepancy_eq] at hD
    linarith
  rcases eq_or_lt_of_le hb with hzero | hpos
  · exact ⟨π₀, hπ₀, hzero.symm⟩
  · let π₁ : Measure (Euc d × Euc d) := (w2Measure μ).prod (w2Measure ν)
    have hπ₁' := TauCeti.isCoupling_prod (w2Measure μ) (w2Measure ν)
    have hπ₁ : isCoupling π₁ μ ν := isCoupling_iff.mpr hπ₁'
    set a : ℝ := ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫ ∂π₁
    set b : ℝ := ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫ ∂π₀
    have ha_nonpos : a ≤ 0 := by
      dsimp [a, π₁]; rw [kdr_integral_prod_coupling]; linarith [integral_nonneg (μ := w2Measure μ)
        fun x ↦ sq_nonneg ‖x - w2Mean ν‖]
    have hba : 0 < b - a := by linarith
    set t : ℝ := (-a) / (b - a)
    let t0 : ℝ≥0 := ⟨1 - t, by linarith [(div_le_one hba).mpr (by linarith : -a ≤ b - a)]⟩
    let t1 : ℝ≥0 := ⟨t, div_nonneg (by linarith) hba.le⟩
    have htsum : t0 + t1 = 1 := by ext; change (1 - t) + t = 1; ring
    refine ⟨t0 • π₁ + t1 • π₀,
      isCoupling_iff.mpr (hπ₁'.smul_add_smul (isCoupling_iff.mp hπ₀) htsum), ?_⟩
    change ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫
        ∂((t0 : ℝ≥0∞) • π₁ + (t1 : ℝ≥0∞) • π₀) = 0
    rw [integral_add_measure ((integrable_kdr_inner hπ₁ _).smul_measure ENNReal.coe_ne_top)
        ((integrable_kdr_inner hπ₀ _).smul_measure ENNReal.coe_ne_top),
      integral_smul_measure, integral_smul_measure]
    change (1 - t) * a + t * b = 0; dsimp [t]; field_simp [hba.ne']; ring
private lemma kdrDiscrepancy_eq_centered {d : ℕ} {μ ν : W2Space d} (hν : isCentered ν) :
    kdrDiscrepancy μ ν = (w2SecondMoment ν - w2SecondMoment μ - w2Sq μ ν) / 2 := by
  rw [kdrDiscrepancy_eq, isCentered_iff.mp hν, w2Variance_eq_secondMoment_of_centered hν]
  simp only [sub_zero, ← w2SecondMoment_def]
private lemma kdr_iff_w2Sq_le_centered {d : ℕ} {μ ν : W2Space d} (hν : isCentered ν) :
    kdr μ ν ↔ w2Sq μ ν ≤ w2SecondMoment ν - w2SecondMoment μ := by
  rw [kdr_iff_nonneg_kdrDiscrepancy, kdrDiscrepancy_eq_centered hν]
  constructor <;> intro h <;> linarith
private lemma kdr_iff_exists_le_couplingInnerIntegral {d : ℕ} {μ ν : W2Space d}
    (hν : isCentered ν) :
    kdr μ ν ↔ ∃ π : Measure (Euc d × Euc d),
      isCoupling π μ ν ∧ w2SecondMoment μ ≤ couplingInnerIntegral π := by
  refine ⟨fun hk ↦ ?_, fun ⟨π, hπ, hle⟩ ↦ ?_⟩
  · obtain ⟨π, hπ, h0⟩ := (kdr_iff_centered hν).mp hk
    exact ⟨π, hπ, by linarith [kdr_coupling_integral_eq_centered hπ]⟩
  · rw [kdr_iff_nonneg_kdrDiscrepancy]
    have h0 : 0 ≤ ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫ ∂π := by
      rw [isCentered_iff.mp hν]; simp only [sub_zero]
      linarith [kdr_coupling_integral_eq_centered hπ]
    exact h0.trans (kdr_coupling_le_kdrDiscrepancy hπ)
private lemma kdrDiscrepancy_expand {d : ℕ} (μ ν : W2Space d) :
    kdrDiscrepancy μ ν = (w2SecondMoment ν - w2SecondMoment μ -
      2 * ⟪w2Mean ν - w2Mean μ, w2Mean ν⟫ - w2Sq μ ν) / 2 := by
  rw [kdrDiscrepancy_eq, w2Variance_eq_secondMoment_sub_norm_mean_sq]
  have hid_μ : Integrable (fun x : Euc d ↦ x) (w2Measure μ) := w2Measure_integrable_id μ
  have h1 : Integrable (fun x : Euc d ↦ ‖x‖ ^ 2) (w2Measure μ) := w2Measure_integrable_norm_sq μ
  have h2 : Integrable (fun x : Euc d ↦ 2 * ⟪x, w2Mean ν⟫) (w2Measure μ) :=
    (hid_μ.inner_const (w2Mean ν)).const_mul 2
  have h12 : Integrable (fun x : Euc d ↦ ‖x‖ ^ 2 - 2 * ⟪x, w2Mean ν⟫) (w2Measure μ) := h1.sub h2
  rw [show ∫ x : Euc d, ‖x - w2Mean ν‖ ^ 2 ∂(w2Measure μ) =
      w2SecondMoment μ - 2 * ⟪w2Mean μ, w2Mean ν⟫ + ‖w2Mean ν‖ ^ 2 by
    rw [show (fun x : Euc d ↦ ‖x - w2Mean ν‖ ^ 2) =
        fun x ↦ (‖x‖ ^ 2 - 2 * ⟪x, w2Mean ν⟫) + ‖w2Mean ν‖ ^ 2 by ext x; rw [norm_sub_sq_real],
      integral_add h12 (integrable_const _), integral_sub h1 h2, integral_const_mul,
      integral_inner_left hid_μ (w2Mean ν), integral_const, probReal_univ, one_smul,
      ← w2SecondMoment_def, ← w2Mean_apply],
    inner_sub_left, ← real_inner_self_eq_norm_sq]; ring
private lemma continuous_kdrDiscrepancy {d : ℕ} :
    Continuous (fun p : W2Space d × W2Space d ↦ kdrDiscrepancy p.1 p.2) := by
  rw [show (fun p : W2Space d × W2Space d ↦ kdrDiscrepancy p.1 p.2) =
      fun p ↦ (w2SecondMoment p.2 - w2SecondMoment p.1 -
        2 * ⟪w2Mean p.2 - w2Mean p.1, w2Mean p.2⟫ - w2Sq p.1 p.2) / 2 by
    ext p; exact kdrDiscrepancy_expand p.1 p.2]
  exact ((((continuous_w2SecondMoment.comp continuous_snd).sub
    (continuous_w2SecondMoment.comp continuous_fst)).sub
      ((((continuous_w2Mean.comp continuous_snd).sub
        (continuous_w2Mean.comp continuous_fst)).inner
          (continuous_w2Mean.comp continuous_snd)).const_mul 2)).sub
    (by simp_rw [w2Sq_apply]; exact continuous_dist.pow 2)).div_const 2
private lemma isSupportedIn_univ {d : ℕ} (μ : W2Space d) : isSupportedIn Set.univ μ := by
  rw [isSupportedIn_iff]; simp
private lemma isClosed_isSupportedIn {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsClosed Ω) :
    IsClosed {μ : W2Space d | isSupportedIn Ω μ} := by
  refine IsSeqClosed.isClosed fun μs μ hmem hlim ↦ ?_
  have hprob : Tendsto (fun n ↦ w2Proba (μs n)) atTop (𝓝 (w2Proba μ)) := by
    simp_rw [w2Proba_def]
    exact TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.continuousAt.tendsto.comp hlim
  have hopen := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hprob hΩ.isOpen_compl
  rw [show (fun n ↦ (w2Proba (μs n) : Measure (Euc d)) Ωᶜ) = fun _ ↦ 0 by
    ext n; rw [w2Proba_toMeasure]; exact (isSupportedIn_iff_compl_eq_zero hΩ.measurableSet).mp
      (hmem n), liminf_const, w2Proba_toMeasure] at hopen
  exact (isSupportedIn_iff_compl_eq_zero hΩ.measurableSet).mpr (le_antisymm hopen bot_le)
private lemma isCompact_isSupportedIn {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsCompact Ω) :
    IsCompact {μ : W2Space d | isSupportedIn Ω μ} := by
  rw [← (isClosed_isSupportedIn hΩ.isClosed).closure_eq]
  refine (TauCeti.WassersteinSpace.isCompact_closure_iff_exists_setLIntegral_edist_rpow_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (0 : Euc d)).2 fun _ _ ↦ ?_
  obtain ⟨r, hr⟩ := hΩ.isBounded.subset_ball (0 : Euc d)
  let R : ℝ≥0 := ⟨max r 1, le_trans zero_le_one (le_max_right r 1)⟩
  refine ⟨R, fun μ hμ ↦ ?_⟩
  have hsub : {y : Euc d | R ≤ nndist (0 : Euc d) y} ⊆ Ωᶜ := fun y hy hmem ↦ by
    have hyb : dist y 0 < r := hr hmem; rw [dist_comm, ← coe_nndist] at hyb
    have : (R : ℝ) ≤ nndist (0 : Euc d) y := hy; have : (r : ℝ) ≤ (R : ℝ) := le_max_left r 1
    linarith
  rw [← w2Measure_def, setLIntegral_measure_zero _ _
    (measure_mono_null hsub ((isSupportedIn_iff_compl_eq_zero hΩ.isClosed.measurableSet).mp hμ))]
  exact bot_le
private lemma isClosed_kdrSublevel {d : ℕ} (ν : W2Space d) : IsClosed (kdrSublevel ν) := by
  rw [show kdrSublevel ν = (fun μ : W2Space d ↦ kdrDiscrepancy μ ν) ⁻¹' Ici 0 by
    ext μ; rw [mem_kdrSublevel_iff, Set.mem_preimage, Set.mem_Ici]
    exact kdr_iff_nonneg_kdrDiscrepancy]
  exact isClosed_Ici.preimage
    (continuous_kdrDiscrepancy.comp (continuous_id.prodMk continuous_const))
private lemma isCompact_kdrSublevelOn {d : ℕ} (ν : W2Space d) {Ω : Set (Euc d)}
    (hΩ : IsCompact Ω) : IsCompact (kdrSublevelOn ν Ω) := by
  rw [show kdrSublevelOn ν Ω = {μ : W2Space d | isSupportedIn Ω μ} ∩ kdrSublevel ν by
    ext μ; simp [mem_kdrSublevelOn_iff, mem_kdrSublevel_iff]]
  exact (isCompact_isSupportedIn hΩ).inter_right (isClosed_kdrSublevel ν)
private lemma martingale_kdr_inner_eq_zero {d : ℕ} {π : Measure (Euc d × Euc d)} {μ ν : W2Space d}
    (hπ : isMartingaleCoupling π μ ν) (b : Euc d) :
    ∫ z : Euc d × Euc d, ⟪z.1 - b, z.2 - z.1⟫ ∂π = 0 := by
  have hπ' := isMartingaleCoupling_iff.mp hπ; have hcp' := hπ'.isCoupling
  have hcp : isCoupling π μ ν := isCoupling_iff.mpr hcp'
  have : IsProbabilityMeasure π := hcp'.isProbabilityMeasure
  have hint_snd : ∀ᵐ x ∂(w2Measure μ), Integrable (fun y : Euc d ↦ y) (π.condKernel x) := by
    have h := (hcp'.integrable_comp_snd (w2Measure_integrable_id ν)).condKernel_ae
    rwa [hcp'.fst_eq] at h
  rw [← Measure.integral_condKernel (integrable_kdr_inner hcp b), hcp'.fst_eq]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ProbabilityTheory.IsMartingaleCouplingMeasure.ae_integral_condKernel_eq hπ',
    hint_snd] with x hxm hxint
  have hsub : Integrable (fun y : Euc d ↦ y - x) (π.condKernel x) :=
    hxint.sub (integrable_const x)
  rw [integral_inner hsub (x - b), integral_sub hxint (integrable_const x),
    integral_const, probReal_univ, one_smul, hxm, sub_self, inner_zero_right]; rfl
private lemma isMartingaleCoupling_kdr {d : ℕ} {π : Measure (Euc d × Euc d)} {μ ν : W2Space d}
    (hπ : isMartingaleCoupling π μ ν) : kdr μ ν :=
  kdr_iff.mpr ⟨π, isCoupling_iff.mpr (isMartingaleCoupling_iff.mp hπ).isCoupling,
    martingale_kdr_inner_eq_zero hπ (w2Mean ν)⟩
private lemma convexOrder_kdr {d : ℕ} {μ ν : W2Space d} (h : convexOrder μ ν) : kdr μ ν :=
  let ⟨_, hπ⟩ :=
    ProbabilityTheory.exists_isMartingaleCouplingMeasure_of_convexOrder (convexOrder_iff.mp h)
  isMartingaleCoupling_kdr (isMartingaleCoupling_iff.mpr hπ)
private lemma w2Mean_dilation {d : ℕ} (c : ℝ) (μ : W2Space d) :
    w2Mean (dilation c μ) = c • w2Mean μ := by
  rw [w2Mean_def, w2Measure_dilation, ProbabilityTheory.measureMean_map_smul, ← w2Mean_def]
private lemma isCentered_dilation {d : ℕ} {c : ℝ} {μ : W2Space d} (hμ : isCentered μ) :
    isCentered (dilation c μ) := by
  rw [isCentered_iff, w2Mean_dilation, isCentered_iff.mp hμ, smul_zero]
private lemma w2SecondMoment_dilation {d : ℕ} (c : ℝ) (μ : W2Space d) :
    w2SecondMoment (dilation c μ) = c ^ 2 * w2SecondMoment μ := by
  rw [w2SecondMoment_apply, w2Measure_dilation,
    integral_map (f := fun x : Euc d ↦ ‖x‖ ^ 2) (continuous_const_smul c).measurable.aemeasurable
      ((continuous_norm.pow 2).aestronglyMeasurable)]
  simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [integral_const_mul, ← w2SecondMoment_apply]
private lemma w2Variance_dilation {d : ℕ} (c : ℝ) (μ : W2Space d) :
    w2Variance (dilation c μ) = c ^ 2 * w2Variance μ := by
  rw [w2Variance_def, w2Measure_dilation, ProbabilityTheory.measureVariance_map_smul,
    ← w2Variance_def]
private lemma w2Mean_translate {d : ℕ} (k : Euc d) (μ : W2Space d) :
    w2Mean (translate k μ) = w2Mean μ + k := by
  rw [w2Mean_def, w2Measure_translate,
    ProbabilityTheory.measureMean_map_add_const (w2Measure_integrable_id μ) k, ← w2Mean_def]
private lemma w2Variance_translate {d : ℕ} (k : Euc d) (μ : W2Space d) :
    w2Variance (translate k μ) = w2Variance μ := by
  rw [w2Variance_def, w2Measure_translate, ProbabilityTheory.measureVariance_map_add_const,
    ← w2Variance_def]
private lemma isCentered_translate_neg_mean {d : ℕ} (μ : W2Space d) :
    isCentered (translate (-w2Mean μ) μ) := by
  rw [isCentered_iff, w2Mean_translate, add_neg_cancel]
private lemma isCoupling_map_smul_left {d : ℕ} {π : Measure (Euc d × Euc d)} {μ ν : W2Space d}
    (hπ : isCoupling π μ ν) (c : ℝ) :
    isCoupling (π.map fun z : Euc d × Euc d ↦ (c • z.1, z.2)) (dilation c μ) ν := by
  rw [isCoupling_iff, w2Measure_dilation]
  exact (isCoupling_iff.mp hπ).map_left (continuous_const_smul c).measurable
private lemma isCoupling_map_add_left {d : ℕ} {π : Measure (Euc d × Euc d)} {μ ν : W2Space d}
    (hπ : isCoupling π μ ν) (k : Euc d) :
    isCoupling (π.map fun z : Euc d × Euc d ↦ (z.1 + k, z.2)) (translate k μ) ν := by
  rw [isCoupling_iff, w2Measure_translate]
  exact (isCoupling_iff.mp hπ).map_left (continuous_add_const k).measurable
private lemma couplingInnerIntegral_map_smul_left {d : ℕ} {π : Measure (Euc d × Euc d)}
    {μ ν : W2Space d} (hπ : isCoupling π μ ν) (c : ℝ) :
    couplingInnerIntegral (π.map fun z : Euc d × Euc d ↦ (c • z.1, z.2)) =
      c * couplingInnerIntegral π := by
  have : IsProbabilityMeasure π := (isCoupling_iff.mp hπ).isProbabilityMeasure
  have hm : Measurable (fun z : Euc d × Euc d ↦ (c • z.1, z.2)) :=
    (((continuous_const_smul c).comp continuous_fst).prodMk continuous_snd).measurable
  rw [couplingInnerIntegral_apply,
    integral_map (f := fun z : Euc d × Euc d ↦ ⟪z.1, z.2⟫) hm.aemeasurable
      (continuous_fst.inner continuous_snd).aestronglyMeasurable]
  simp_rw [inner_smul_left, RCLike.conj_to_real]
  rw [integral_const_mul, ← couplingInnerIntegral_apply]
private lemma couplingInnerIntegral_map_add_left {d : ℕ} {π : Measure (Euc d × Euc d)}
    {μ ν : W2Space d} (hπ : isCoupling π μ ν) (hν : isCentered ν) (k : Euc d) :
    couplingInnerIntegral (π.map fun z : Euc d × Euc d ↦ (z.1 + k, z.2)) =
      couplingInnerIntegral π := by
  have hπ' := isCoupling_iff.mp hπ; have : IsProbabilityMeasure π := hπ'.isProbabilityMeasure
  have hsnd : Integrable (fun z : Euc d × Euc d ↦ z.2) π :=
    hπ'.integrable_comp_snd (w2Measure_integrable_id ν)
  have hm : Measurable (fun z : Euc d × Euc d ↦ (z.1 + k, z.2)) :=
    (((continuous_add_const k).comp continuous_fst).prodMk continuous_snd).measurable
  rw [couplingInnerIntegral_apply,
    integral_map (f := fun z : Euc d × Euc d ↦ ⟪z.1, z.2⟫) hm.aemeasurable
      (continuous_fst.inner continuous_snd).aestronglyMeasurable,
    show (fun z : Euc d × Euc d ↦ ⟪z.1 + k, z.2⟫) = fun z ↦ ⟪z.1, z.2⟫ + ⟪k, z.2⟫ by
      ext z; exact inner_add_left _ _ _,
    integral_add (integrable_inner_coupling hπ) (hsnd.const_inner k), integral_inner hsnd k,
    hπ'.integral_comp_snd (f := fun y : Euc d ↦ y) continuous_id.aestronglyMeasurable,
    ← w2Mean_apply, isCentered_iff.mp hν, inner_zero_right, add_zero,
    ← couplingInnerIntegral_apply]

end KDRBridge

section ExistenceAndDenoising

/-- **Existence of solutions to problem `(12)`** (Section 4, Theorem 4.1(i)). -/
theorem exists_mem_kdrOptSet_of_isCompact {d : ℕ} {D : Set (W2Space d)} {ν : W2Space d}
    {Ω : Set (Euc d)} (hD : IsClosed D) (hΩ : IsCompact Ω)
    (hne : (D ∩ kdrSublevelOn ν Ω).Nonempty) : (kdrOptSet D ν Ω).Nonempty := by
  obtain ⟨μStar, hmem, hmax⟩ := ((isCompact_kdrSublevelOn ν hΩ).inter_left hD).exists_isMaxOn
    hne continuous_w2Variance.continuousOn
  rw [Set.mem_inter_iff, mem_kdrSublevelOn_iff] at hmem
  exact ⟨μStar, mem_kdrOptSet_iff.mpr ⟨hmem.1, hmem.2.1, hmem.2.2,
    fun ξ hξD hξΩ hξK ↦ hmax ⟨hξD, mem_kdrSublevelOn_iff.mpr ⟨hξΩ, hξK⟩⟩⟩⟩

/-- **Denoising recovery bound for problem `(12)`** (repaired Section 4, Theorem 4.1(ii)). -/
theorem kdrOptSet_denoising_bound {d : ℕ} {D : Set (W2Space d)} {ν μStar ρ : W2Space d}
    {Ω : Set (Euc d)} (hν : isCentered ν) (hμStar : μStar ∈ kdrOptSet D ν Ω)
    (hρD : ρ ∈ D) (hρΩ : isSupportedIn Ω ρ) (hρK : kdr ρ ν) (hρc : isCentered ρ) :
    dist μStar ρ ≤ Real.sqrt (w2SecondMoment ν - w2SecondMoment ρ) + dist ν ρ := by
  obtain ⟨_, _, hμK, hopt⟩ := mem_kdrOptSet_iff.mp hμStar
  have hvar := hopt ρ hρD hρΩ hρK
  have hm_le : w2SecondMoment ρ ≤ w2SecondMoment μStar := by
    linarith [w2Variance_eq_secondMoment_of_centered hρc, w2Variance_le_secondMoment μStar]
  have hdist_μν : dist μStar ν ≤ Real.sqrt (w2SecondMoment ν - w2SecondMoment μStar) := by
    rw [← Real.sqrt_sq dist_nonneg, ← w2Sq_apply]
    exact Real.sqrt_le_sqrt ((kdr_iff_w2Sq_le_centered hν).mp hμK)
  have hsqrt_le := Real.sqrt_le_sqrt (by linarith :
    w2SecondMoment ν - w2SecondMoment μStar ≤ w2SecondMoment ν - w2SecondMoment ρ)
  linarith [dist_triangle μStar ν ρ]

/-- **Noise-vanishing consistency of problem `(12)`** (Section 4, Theorem 4.1(ii) consequence). -/
theorem tendsto_kdrOptSet_of_tendsto_data {d : ℕ} {D : Set (W2Space d)}
    {νs μs : ℕ → W2Space d} {ρ : W2Space d} {Ω : Set (Euc d)}
    (hνs : ∀ n, isCentered (νs n)) (hμs : ∀ n, μs n ∈ kdrOptSet D (νs n) Ω)
    (hρD : ρ ∈ D) (hρΩ : isSupportedIn Ω ρ) (hρK : ∀ n, kdr ρ (νs n))
    (hρc : isCentered ρ) (hlim : Tendsto νs atTop (𝓝 ρ)) : Tendsto μs atTop (𝓝 ρ) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hdiff : Tendsto (fun n ↦ w2SecondMoment (νs n) - w2SecondMoment ρ) atTop (𝓝 0) := by
    simpa [sub_self] using ((continuous_w2SecondMoment.continuousAt.tendsto).comp hlim).sub
      (tendsto_const_nhds (x := w2SecondMoment ρ))
  have hrhs : Tendsto (fun n ↦
      Real.sqrt (w2SecondMoment (νs n) - w2SecondMoment ρ) + dist (νs n) ρ) atTop (𝓝 0) := by
    simpa [Real.sqrt_zero, add_zero] using
      ((Real.continuous_sqrt.continuousAt.tendsto).comp hdiff).add
        (tendsto_iff_dist_tendsto_zero.mp hlim)
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ kdrOptSet_denoising_bound (hνs n) (hμs n) hρD hρΩ (hρK n) hρc) hrhs

end ExistenceAndDenoising

section Stability

private lemma w2Sq_dilation_self_le {d : ℕ} (c : ℝ) (μ : W2Space d) :
    w2Sq (dilation c μ) μ ≤ (1 - c) ^ 2 * w2SecondMoment μ := by
  let π : Measure (Euc d × Euc d) := (w2Measure μ).map (fun x : Euc d ↦ (c • x, x))
  have hπ' : TauCeti.IsCoupling π (w2Measure (dilation c μ)) (w2Measure μ) := by
    rw [w2Measure_dilation]; exact TauCeti.isCoupling_map_prodMk_of_aemeasurable
      (continuous_const_smul c).measurable.aemeasurable aemeasurable_id rfl Measure.map_id
  have hπ : isCoupling π (dilation c μ) μ := isCoupling_iff.mpr hπ'
  have hfun : (fun x : Euc d ↦ ‖c • x - x‖ ^ 2) = fun x ↦ (1 - c) ^ 2 * ‖x‖ ^ 2 := by
    ext x; rw [show c • x - x = (c - 1) • x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  calc w2Sq (dilation c μ) μ ≤ ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ^ 2 ∂π := w2Sq_le_integral hπ
    _ = ∫ x : Euc d, ‖c • x - x‖ ^ 2 ∂(w2Measure μ) :=
      integral_map (f := fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ 2)
        ((continuous_const_smul c).measurable.prodMk measurable_id).aemeasurable
        (integrable_norm_sq_coupling hπ).aestronglyMeasurable
    _ = (1 - c) ^ 2 * w2SecondMoment μ := by rw [hfun, integral_const_mul, ← w2SecondMoment_apply]
private lemma dilation_seq_mem_Ioo (n : ℕ) :
    0 < 1 - 1 / ((n : ℝ) + 2) ∧ 1 - 1 / ((n : ℝ) + 2) < 1 := by
  have hlt1 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
  exact ⟨by linarith, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]⟩
private lemma tendsto_dilation_one {d : ℕ} (μ : W2Space d) :
    Tendsto (fun n : ℕ ↦ dilation (1 - 1 / ((n : ℝ) + 2)) μ) atTop (𝓝 μ) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hbound : ∀ n : ℕ, dist (dilation (1 - 1 / ((n : ℝ) + 2)) μ) μ ≤
      (1 / ((n : ℝ) + 2)) * Real.sqrt (w2SecondMoment μ) := fun n ↦ by
    have hsq : dist (dilation (1 - 1 / ((n : ℝ) + 2)) μ) μ ^ 2 ≤
        ((1 / ((n : ℝ) + 2)) * Real.sqrt (w2SecondMoment μ)) ^ 2 := by
      rw [← w2Sq_apply, mul_pow, Real.sq_sqrt (w2SecondMoment_nonneg μ)]
      have h := w2Sq_dilation_self_le (1 - 1 / ((n : ℝ) + 2)) μ
      rwa [show 1 - (1 - 1 / ((n : ℝ) + 2)) = 1 / ((n : ℝ) + 2) by ring] at h
    exact le_of_sq_le_sq hsq (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  have hlim0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) * Real.sqrt (w2SecondMoment μ))
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using h2.mul_const (Real.sqrt (w2SecondMoment μ))
  exact squeeze_zero (fun _ ↦ dist_nonneg) hbound hlim0
private lemma isSupportedIn_dilation_of_convex {d : ℕ} {Ω : Set (Euc d)} (hΩ : Convex ℝ Ω)
    (h0 : (0 : Euc d) ∈ Ω) (hΩ_meas : MeasurableSet Ω) {μ : W2Space d}
    (hμ : isSupportedIn Ω μ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    isSupportedIn Ω (dilation c μ) := by
  rw [isSupportedIn_iff, w2Measure_dilation,
    Measure.map_apply (continuous_const_smul c).measurable hΩ_meas]
  refine le_antisymm prob_le_one ((isSupportedIn_iff.mp hμ).symm.trans_le
    (measure_mono fun x hx ↦ ?_))
  simpa using hΩ h0 hx (sub_nonneg.mpr hc1) hc0 (sub_add_cancel 1 c)
private lemma kdrDiscrepancy_dilation_pos {d : ℕ} {μ ν : W2Space d} (hν : isCentered ν)
    (hk : kdr μ ν) (hμ0 : μ ≠ diracW2 0) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    0 < kdrDiscrepancy (dilation c μ) ν := by
  have hm_pos : 0 < w2SecondMoment μ := secondMoment_pos_of_ne_dirac hμ0
  obtain ⟨π, hπ, hle⟩ := (kdr_iff_exists_le_couplingInnerIntegral hν).mp hk
  have hπc := isCoupling_map_smul_left hπ c
  have hcalc : ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫
      ∂(π.map fun z : Euc d × Euc d ↦ (c • z.1, z.2)) =
      c * couplingInnerIntegral π - c ^ 2 * w2SecondMoment μ := by
    rw [isCentered_iff.mp hν]; simp only [sub_zero]
    rw [kdr_coupling_integral_eq_centered hπc, couplingInnerIntegral_map_smul_left hπ c,
      w2SecondMoment_dilation]
  have hpos : 0 < c * couplingInnerIntegral π - c ^ 2 * w2SecondMoment μ := by
    have := mul_le_mul_of_nonneg_left hle hc0.le
    have := mul_pos (mul_pos hc0 (sub_pos.mpr hc1)) hm_pos; linarith
  rw [← hcalc] at hpos; exact hpos.trans_le (kdr_coupling_le_kdrDiscrepancy hπc)

/-- Interior approachability of $\mathcal{D}$ relative to $\Omega$ with respect to $\nu$
(repaired Section 4.1, Definition `def: approachability` for general $\Omega$). -/
def IsApproachableFromInteriorIn {d : ℕ} (D : Set (W2Space d)) (ν : W2Space d) (Ω : Set (Euc d)) :
    Prop :=
  ∀ μ ∈ D, isSupportedIn Ω μ → μ ≠ diracW2 0 → kdr μ ν → ∃ μs : ℕ → W2Space d,
    (∀ n, μs n ∈ D ∧ isSupportedIn Ω (μs n)) ∧ Tendsto μs atTop (𝓝 μ) ∧
      ∀ n, 0 < kdrDiscrepancy (μs n) ν

@[simp, grind =]
theorem isApproachableFromInteriorIn_iff {d : ℕ} {D : Set (W2Space d)} {ν : W2Space d}
    {Ω : Set (Euc d)} : IsApproachableFromInteriorIn D ν Ω ↔
      ∀ μ ∈ D, isSupportedIn Ω μ → μ ≠ diracW2 0 → kdr μ ν → ∃ μs : ℕ → W2Space d,
        (∀ n, μs n ∈ D ∧ isSupportedIn Ω (μs n)) ∧ Tendsto μs atTop (𝓝 μ) ∧
          ∀ n, 0 < kdrDiscrepancy (μs n) ν := Iff.rfl

/-- On $\Omega = \mathbb{R}^d$, `IsApproachableFromInteriorIn` agrees with
`IsApproachableFromInterior`. -/
theorem isApproachableFromInteriorIn_univ_iff {d : ℕ} {D : Set (W2Space d)} {ν : W2Space d} :
    IsApproachableFromInteriorIn D ν Set.univ ↔ IsApproachableFromInterior D ν := by
  simp only [isApproachableFromInteriorIn_iff, isApproachableFromInterior_iff, isSupportedIn_univ,
    true_implies, and_true]

/-- **Contraction closure implies interior approachability** (Section 4.1, Lemma). -/
theorem isApproachableFromInterior_of_isClosedUnderContractions {d : ℕ} {D : Set (W2Space d)}
    {ν : W2Space d} (hD : IsClosedUnderContractions D) (hν : isCentered ν) :
    IsApproachableFromInterior D ν :=
  isApproachableFromInterior_iff.mpr fun μ hμD hμ0 hμK ↦
    ⟨fun n : ℕ ↦ dilation (1 - 1 / ((n : ℝ) + 2)) μ, fun n ↦ (isClosedUnderContractions_iff.mp hD)
      μ hμD _ (dilation_seq_mem_Ioo n).1 (dilation_seq_mem_Ioo n).2, tendsto_dilation_one μ,
      fun n ↦ kdrDiscrepancy_dilation_pos hν hμK hμ0
        (dilation_seq_mem_Ioo n).1 (dilation_seq_mem_Ioo n).2⟩

/-- Contraction closure implies interior approachability relative to any measurable convex set
$\Omega$ containing $0$. -/
theorem isApproachableFromInteriorIn_of_isClosedUnderContractions {d : ℕ} {D : Set (W2Space d)}
    {ν : W2Space d} {Ω : Set (Euc d)} (hD : IsClosedUnderContractions D) (hν : isCentered ν)
    (hΩ : Convex ℝ Ω) (h0 : (0 : Euc d) ∈ Ω) (hΩ_meas : MeasurableSet Ω) :
    IsApproachableFromInteriorIn D ν Ω := fun μ hμD hμΩ hμ0 hμK ↦
  ⟨fun n : ℕ ↦ dilation (1 - 1 / ((n : ℝ) + 2)) μ,
    fun n ↦ ⟨(isClosedUnderContractions_iff.mp hD) μ hμD _
        (dilation_seq_mem_Ioo n).1 (dilation_seq_mem_Ioo n).2,
      isSupportedIn_dilation_of_convex hΩ h0 hΩ_meas hμΩ
        (dilation_seq_mem_Ioo n).1.le (dilation_seq_mem_Ioo n).2.le⟩,
    tendsto_dilation_one μ,
    fun n ↦ kdrDiscrepancy_dilation_pos hν hμK hμ0
      (dilation_seq_mem_Ioo n).1 (dilation_seq_mem_Ioo n).2⟩

/-- **$\mathcal{W}_2$-stability of problem `(12)`** (repaired Section 4.1, Theorem 4.5). -/
theorem kdrOptSet_stability {d : ℕ} {D : Set (W2Space d)} {ν μStar : W2Space d}
    {Ω : Set (Euc d)} {νs μs : ℕ → W2Space d}
    (hΩ_closed : IsClosed Ω) (hD_closed : IsClosed D)
    (hD_app : IsApproachableFromInteriorIn D ν Ω) (hνlim : Tendsto νs atTop (𝓝 ν))
    (hμs : ∀ n, μs n ∈ kdrOptSet D (νs n) Ω) (hμlim : Tendsto μs atTop (𝓝 μStar)) :
    μStar ∈ kdrOptSet D ν Ω := by
  have hprod : Tendsto (fun n ↦ (μs n, νs n)) atTop (𝓝 (μStar, ν)) := by
    rw [nhds_prod_eq]; exact hμlim.prodMk hνlim
  refine mem_kdrOptSet_iff.mpr
    ⟨hD_closed.isSeqClosed (fun n ↦ (mem_kdrOptSet_iff.mp (hμs n)).1) hμlim,
     (isClosed_isSupportedIn hΩ_closed).isSeqClosed
       (fun n ↦ (mem_kdrOptSet_iff.mp (hμs n)).2.1) hμlim,
     kdr_iff_nonneg_kdrDiscrepancy.mpr
       (ge_of_tendsto' ((continuous_kdrDiscrepancy.continuousAt.tendsto).comp hprod) fun n ↦
         kdr_iff_nonneg_kdrDiscrepancy.mp (mem_kdrOptSet_iff.mp (hμs n)).2.2.1),
     fun ξ hξD hξΩ hξK ↦ ?_⟩
  rcases eq_or_ne ξ (diracW2 0) with rfl | hξ0
  · rw [w2Variance_diracW2]; exact w2Variance_nonneg μStar
  · obtain ⟨ξs, hξs_mem, hξs_lim, hξs_pos⟩ := hD_app ξ hξD hξΩ hξ0 hξK
    refine le_of_tendsto' ((continuous_w2Variance.continuousAt.tendsto).comp hξs_lim) fun m ↦ ?_
    have hprod_m : Tendsto (fun n ↦ (ξs m, νs n)) atTop (𝓝 (ξs m, ν)) := by
      rw [nhds_prod_eq]; exact (tendsto_const_nhds (x := ξs m)).prodMk hνlim
    exact ge_of_tendsto ((continuous_w2Variance.continuousAt.tendsto).comp hμlim)
      ((((continuous_kdrDiscrepancy.continuousAt.tendsto).comp hprod_m).eventually
        (Ioi_mem_nhds (hξs_pos m))).mono fun n hn ↦
          (mem_kdrOptSet_iff.mp (hμs n)).2.2.2 (ξs m) (hξs_mem m).1 (hξs_mem m).2
            (kdr_iff_nonneg_kdrDiscrepancy.mpr hn.le))

/-- $\mathcal{W}_2$-stability of problem `(12)` on $\Omega = \mathbb{R}^d$ under
`IsApproachableFromInterior` (Section 4.1, Theorem 4.5 on $\mathbb{R}^d$). -/
theorem kdrOptSet_stability_univ {d : ℕ} {D : Set (W2Space d)} {ν μStar : W2Space d}
    {νs μs : ℕ → W2Space d}
    (hD_closed : IsClosed D) (hD_app : IsApproachableFromInterior D ν)
    (hνlim : Tendsto νs atTop (𝓝 ν)) (hμs : ∀ n, μs n ∈ kdrOptSet D (νs n) Set.univ)
    (hμlim : Tendsto μs atTop (𝓝 μStar)) :
    μStar ∈ kdrOptSet D ν Set.univ :=
  kdrOptSet_stability isClosed_univ hD_closed
    (isApproachableFromInteriorIn_univ_iff.mpr hD_app) hνlim hμs hμlim

end Stability

section ConicDomains

/-- Every cone domain is closed under contractions $\lambda \in (0, 1)$ (Section 4.2). -/
theorem isClosedUnderContractions_of_isCone {d : ℕ} {D : Set (W2Space d)} (hD : IsCone D) :
    IsClosedUnderContractions D :=
  isClosedUnderContractions_iff.mpr fun μ hμ c hc0 _ ↦ (isCone_iff.mp hD) μ hμ c hc0.le

private lemma diracW2_zero_mem_of_isCone {d : ℕ} {D : Set (W2Space d)} (hcone : IsCone D)
    {μ : W2Space d} (hμ : μ ∈ D) : diracW2 0 ∈ D := by
  have h0 : dilation 0 μ = diracW2 0 := by
    apply w2_ext; rw [w2Measure_dilation, w2Measure_diracW2]; simp
  rw [← h0]; exact (isCone_iff.mp hcone) μ hμ 0 le_rfl
private lemma couplingInnerIntegral_dirac_zero {d : ℕ} {ν : W2Space d}
    {π : Measure (Euc d × Euc d)} (hπ : isCoupling π (diracW2 0) ν) :
    couplingInnerIntegral π = 0 := by
  have hπ' := isCoupling_iff.mp hπ; have : IsProbabilityMeasure π := hπ'.isProbabilityMeasure
  rw [couplingInnerIntegral_apply, ← Measure.integral_condKernel (integrable_inner_coupling hπ),
    hπ'.fst_eq, w2Measure_diracW2, integral_dirac]; simp
private lemma w2Sq_dirac_zero {d : ℕ} (ν : W2Space d) :
    w2Sq (diracW2 0) ν = w2SecondMoment ν := by
  obtain ⟨π0, hπ0, hπ0eq⟩ := exists_optimal_coupling_w2Sq (diracW2 0) ν
  rw [hπ0eq, integral_norm_sub_sq_eq_secondMoment_sub_two_inner hπ0, w2SecondMoment_diracW2,
    couplingInnerIntegral_dirac_zero hπ0]; simp
private lemma kdr_dirac_zero {d : ℕ} {ν : W2Space d} (hν : isCentered ν) : kdr (diracW2 0) ν := by
  rw [kdr_iff_w2Sq_le_centered hν, w2Sq_dirac_zero, w2SecondMoment_diracW2]; simp
private lemma w2Sq_translate_le_translate {d : ℕ} (μ ν : W2Space d) (a b : Euc d) :
    w2Sq (translate a μ) ν ≤ w2Sq (translate b μ) ν +
      ‖a - (w2Mean ν - w2Mean μ)‖ ^ 2 - ‖b - (w2Mean ν - w2Mean μ)‖ ^ 2 := by
  set kStar : Euc d := w2Mean ν - w2Mean μ
  obtain ⟨πb, hπb, hπb_eq⟩ := exists_optimal_coupling_w2Sq (translate b μ) ν
  let f_back : Euc d × Euc d → Euc d × Euc d := fun z ↦ (z.1 - b, z.2)
  have hf_back : Measurable f_back :=
    ((continuous_fst.sub continuous_const).prodMk continuous_snd).measurable
  let π : Measure (Euc d × Euc d) := πb.map f_back
  have hπ' : TauCeti.IsCoupling π (w2Measure μ) (w2Measure ν) := by
    have hmap := (isCoupling_iff.mp hπb).map_left (continuous_sub_right b).measurable
    rw [w2Measure_translate, Measure.map_map (continuous_sub_right b).measurable
      (continuous_add_const b).measurable] at hmap
    rwa [show ((fun x : Euc d ↦ x - b) ∘ fun x : Euc d ↦ x + b) = id by ext x; simp,
      Measure.map_id] at hmap
  have hπ : isCoupling π μ ν := isCoupling_iff.mpr hπ'
  have : IsProbabilityMeasure π := hπ'.isProbabilityMeasure
  have hpi_id : ∀ c : Euc d,
      ∫ z : Euc d × Euc d, ‖z.1 + c - z.2‖ ^ 2 ∂π =
        ∫ z : Euc d × Euc d, ‖z.1 + kStar - z.2‖ ^ 2 ∂π + ‖c - kStar‖ ^ 2 := fun c ↦ by
    have hi1 : Integrable (fun z : Euc d × Euc d ↦ z.1) π :=
      hπ'.integrable_comp_fst (w2Measure_integrable_id μ)
    have hi2 : Integrable (fun z : Euc d × Euc d ↦ z.2) π :=
      hπ'.integrable_comp_snd (w2Measure_integrable_id ν)
    have hi1k : Integrable (fun z : Euc d × Euc d ↦ z.1 + kStar) π :=
      hi1.add (integrable_const kStar)
    have h_base : Integrable (fun z : Euc d × Euc d ↦ ‖z.1 + kStar - z.2‖ ^ 2) π :=
      (((w2Measure_memLp_id μ).comp_measurePreserving hπ'.measurePreserving_fst).add
        (memLp_const kStar) |>.sub ((w2Measure_memLp_id ν).comp_measurePreserving
          hπ'.measurePreserving_snd)).integrable_norm_pow two_ne_zero
    have h_lin : Integrable (fun z : Euc d × Euc d ↦ z.1 + kStar - z.2) π := hi1k.sub hi2
    have h_cross : Integrable (fun z : Euc d × Euc d ↦ 2 * ⟪z.1 + kStar - z.2, c - kStar⟫) π :=
      (h_lin.inner_const (c - kStar)).const_mul 2
    have hint1 : Integrable (fun z : Euc d × Euc d ↦
        ‖z.1 + kStar - z.2‖ ^ 2 + 2 * ⟪z.1 + kStar - z.2, c - kStar⟫) π := h_base.add h_cross
    have hmean_zero : ∫ z : Euc d × Euc d, z.1 + kStar - z.2 ∂π = 0 := by
      rw [integral_sub hi1k hi2, integral_add hi1 (integrable_const kStar),
        hπ'.integral_comp_fst (f := fun x : Euc d ↦ x) continuous_id.aestronglyMeasurable,
        hπ'.integral_comp_snd (f := fun y : Euc d ↦ y) continuous_id.aestronglyMeasurable,
        integral_const, probReal_univ, one_smul, ← w2Mean_apply, ← w2Mean_apply]
      dsimp [kStar]; abel
    rw [show (fun z : Euc d × Euc d ↦ ‖z.1 + c - z.2‖ ^ 2) =
        fun z ↦ (‖z.1 + kStar - z.2‖ ^ 2 + 2 * ⟪z.1 + kStar - z.2, c - kStar⟫) +
          ‖c - kStar‖ ^ 2 by
        ext z; rw [show z.1 + c - z.2 = (z.1 + kStar - z.2) + (c - kStar) by abel,
          norm_add_sq_real],
      integral_add hint1 (integrable_const _), integral_add h_base h_cross,
      integral_const_mul, integral_inner_left h_lin (c - kStar),
      hmean_zero, inner_zero_left, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  have hπa := isCoupling_map_add_left hπ a
  have ha_le : w2Sq (translate a μ) ν ≤ ∫ z : Euc d × Euc d, ‖z.1 + a - z.2‖ ^ 2 ∂π :=
    (w2Sq_le_integral hπa).trans_eq (integral_map (f := fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ 2)
      ((continuous_fst.add continuous_const).prodMk continuous_snd).measurable.aemeasurable
      (integrable_norm_sq_coupling hπa).aestronglyMeasurable)
  have hb_eq : ∫ z : Euc d × Euc d, ‖z.1 + b - z.2‖ ^ 2 ∂π = w2Sq (translate b μ) ν := by
    have hcm : AEStronglyMeasurable
        (fun z : Euc d × Euc d ↦ ‖z.1 + b - z.2‖ ^ 2) (πb.map f_back) :=
      (((continuous_fst.add continuous_const).sub continuous_snd).norm.pow 2).aestronglyMeasurable
    dsimp [π]; rw [integral_map (f := fun z : Euc d × Euc d ↦ ‖z.1 + b - z.2‖ ^ 2)
      hf_back.aemeasurable hcm, hπb_eq]
    exact integral_congr_ae (.of_forall fun z ↦ by
      dsimp [f_back]; rw [show z.1 - b + b - z.2 = z.1 - z.2 by abel])
  linarith [hpi_id a, hpi_id b]

/-- **Translation alignment minimizing $\mathcal{W}_2^2$** (Section 4.2, Lemma
`lemma:Kantorovich_same_mean`). -/
theorem kantorovich_same_mean_sq_eq {d : ℕ} (μ ν : W2Space d) (k : Euc d) :
    w2Sq (translate k μ) ν =
      w2Sq (translate (w2Mean ν - w2Mean μ) μ) ν + ‖k - (w2Mean ν - w2Mean μ)‖ ^ 2 := by
  have h1 := w2Sq_translate_le_translate μ ν k (w2Mean ν - w2Mean μ)
  have h2 := w2Sq_translate_le_translate μ ν (w2Mean ν - w2Mean μ) k
  simp only [sub_self, norm_zero, sq, mul_zero, add_zero, sub_zero] at h1 h2; linarith

/-- Among all translations $(T_k)_\#\mu$, the mean-matching shift $k^* = \int y\,d\nu - \int
x\,d\mu$ uniquely minimizes $\mathcal{W}_2((T_k)_\#\mu, \nu)$ (Section 4.2, Lemma
`lemma:Kantorovich_same_mean`). -/
theorem kantorovich_same_mean {d : ℕ} (μ ν : W2Space d) (k : Euc d) :
    w2Mean (translate (w2Mean ν - w2Mean μ) μ) = w2Mean ν ∧
      w2Sq (translate (w2Mean ν - w2Mean μ) μ) ν ≤ w2Sq (translate k μ) ν ∧
      (w2Sq (translate k μ) ν = w2Sq (translate (w2Mean ν - w2Mean μ) μ) ν ↔
        w2Mean (translate k μ) = w2Mean ν) := by
  refine ⟨by rw [w2Mean_translate]; abel, ?_, ?_⟩
  · rw [kantorovich_same_mean_sq_eq μ ν k]; linarith [sq_nonneg ‖k - (w2Mean ν - w2Mean μ)‖]
  · rw [kantorovich_same_mean_sq_eq μ ν k, w2Mean_translate]
    refine ⟨fun h ↦ ?_, fun hm ↦ by
      rw [show k - (w2Mean ν - w2Mean μ) = (w2Mean μ + k) - w2Mean ν by abel,
        sub_eq_zero.mpr hm]; simp⟩
    have hk : k = w2Mean ν - w2Mean μ :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
    rw [hk]; abel

private lemma optimal_coupling_maximizes_inner {d : ℕ} {μ ν : W2Space d}
    {πStar : Measure (Euc d × Euc d)} (hπStar : isCoupling πStar μ ν)
    (hπStar_eq : w2Sq μ ν = ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ^ 2 ∂πStar)
    {π : Measure (Euc d × Euc d)} (hπ : isCoupling π μ ν) :
    couplingInnerIntegral π ≤ couplingInnerIntegral πStar := by
  have hle := w2Sq_le_integral hπ
  rw [hπStar_eq, integral_norm_sub_sq_eq_secondMoment_sub_two_inner hπStar,
    integral_norm_sub_sq_eq_secondMoment_sub_two_inner hπ] at hle; linarith
private lemma dilation_opt_coupling_mem_kdr {d : ℕ} {ν ξ : W2Space d}
    {π : Measure (Euc d × Euc d)} (hν : isCentered ν) (hπ : isCoupling π ξ ν)
    (hm_pos : 0 < w2SecondMoment ξ) (hpos : 0 < couplingInnerIntegral π) :
    let lam := couplingInnerIntegral π / w2SecondMoment ξ
    0 < lam ∧ kdr (dilation lam ξ) ν ∧
      w2SecondMoment (dilation lam ξ) = couplingInnerIntegral π ^ 2 / w2SecondMoment ξ := by
  dsimp only; set lam : ℝ := couplingInnerIntegral π / w2SecondMoment ξ
  have hK : kdr (dilation lam ξ) ν := by
    rw [kdr_iff_exists_le_couplingInnerIntegral hν]
    refine ⟨π.map fun z ↦ (lam • z.1, z.2), isCoupling_map_smul_left hπ lam, ?_⟩
    rw [w2SecondMoment_dilation, couplingInnerIntegral_map_smul_left hπ lam]
    dsimp [lam]; field_simp [hm_pos.ne']; exact le_rfl
  refine ⟨div_pos hpos hm_pos, hK, ?_⟩
  rw [w2SecondMoment_dilation]; dsimp [lam]; field_simp [hm_pos.ne']

/-- **Conic optimality identity** (Section 4.2, Lemma `lemma:optimality_cone` part 1). -/
theorem optimality_cone_inner_eq {d : ℕ} {D : Set (W2Space d)} {ν μStar : W2Space d}
    {πStar : Measure (Euc d × Euc d)}
    (hν : isCentered ν) (hcone : IsCone D) (hμStar : μStar ∈ kdrOptSet D ν Set.univ)
    (hπStar : isCoupling πStar μStar ν)
    (hπMax : ∀ π : Measure (Euc d × Euc d), isCoupling π μStar ν →
      couplingInnerIntegral π ≤ couplingInnerIntegral πStar) :
    couplingInnerIntegral πStar = w2SecondMoment μStar := by
  obtain ⟨hμD, _, hμK, hopt⟩ := mem_kdrOptSet_iff.mp hμStar
  obtain ⟨π₀, hπ₀, hle₀⟩ := (kdr_iff_exists_le_couplingInnerIntegral hν).mp hμK
  refine (eq_or_lt_of_le (hle₀.trans (hπMax π₀ hπ₀))).elim Eq.symm fun hlt ↦ False.elim ?_
  have hm_pos : 0 < w2SecondMoment μStar := (w2SecondMoment_nonneg μStar).lt_of_ne' fun hm0 ↦ by
    obtain rfl := w2SecondMoment_eq_zero_iff.mp hm0
    rw [w2SecondMoment_diracW2, couplingInnerIntegral_dirac_zero hπStar] at hlt; simp at hlt
  have hvar_pos : 0 < w2Variance μStar := (w2Variance_nonneg μStar).lt_of_ne' fun hv0 ↦ by
    have hdir_mean := w2Variance_eq_zero_iff.mp hv0
    have hπStar' := isCoupling_iff.mp hπStar
    have : IsProbabilityMeasure πStar := hπStar'.isProbabilityMeasure
    have hcond_eq : πStar.condKernel (w2Mean μStar) = w2Measure ν := by
      have hcomp := hπStar'.condKernel_comp; rw [hdir_mean, w2Measure_diracW2] at hcomp
      exact Measure.ext fun s hs ↦ by
        rw [← hcomp, Measure.bind_apply hs πStar.condKernel.aemeasurable, lintegral_dirac]
    have hinner_mean : couplingInnerIntegral πStar = 0 := by
      rw [couplingInnerIntegral_apply,
        ← Measure.integral_condKernel (integrable_inner_coupling hπStar), hπStar'.fst_eq,
        hdir_mean, w2Measure_diracW2, integral_dirac, hcond_eq]; dsimp only
      exact (integral_inner (w2Measure_integrable_id ν) (w2Mean μStar)).trans
        (by dsimp only [id]; rw [← w2Mean_apply, isCentered_iff.mp hν, inner_zero_right])
    linarith
  have hpos_star : 0 < couplingInnerIntegral πStar := hm_pos.trans hlt
  obtain ⟨hlam_pos, hK_lam, _⟩ := dilation_opt_coupling_mem_kdr hν hπStar hm_pos hpos_star
  set lam : ℝ := couplingInnerIntegral πStar / w2SecondMoment μStar
  have hlam_gt : 1 < lam := (one_lt_div hm_pos).mpr hlt
  have hvar_le := hopt (dilation lam μStar) ((isCone_iff.mp hcone) μStar hμD lam hlam_pos.le)
    (isSupportedIn_univ _) hK_lam
  rw [w2Variance_dilation] at hvar_le
  have : 1 < lam ^ 2 := by nlinarith
  nlinarith

/-- **Centering of conic optimizers** (Section 4.2, Lemma `lemma:optimality_cone` part 2). -/
theorem optimality_cone_isCentered_of_centeringInvariant {d : ℕ} {D : Set (W2Space d)}
    {ν μStar : W2Space d} (hν : isCentered ν) (hcone : IsCone D)
    (hcent : ∀ μ ∈ D, translate (-w2Mean μ) μ ∈ D) (hμStar : μStar ∈ kdrOptSet D ν Set.univ) :
    isCentered μStar := by
  obtain ⟨πStar, hπStar, hπStar_eq⟩ := exists_optimal_coupling_w2Sq μStar ν
  have hinner_eq := optimality_cone_inner_eq hν hcone hμStar hπStar
    (fun _ hπ ↦ optimal_coupling_maximizes_inner hπStar hπStar_eq hπ)
  obtain ⟨hμD, _, _, hopt⟩ := mem_kdrOptSet_iff.mp hμStar
  set k : Euc d := -w2Mean μStar; let μk : W2Space d := translate k μStar
  have hmom_rel : w2SecondMoment μStar = w2SecondMoment μk + ‖w2Mean μStar‖ ^ 2 := by
    linarith [w2Variance_eq_secondMoment_sub_norm_mean_sq μStar,
      w2Variance_eq_secondMoment_of_centered (isCentered_translate_neg_mean μStar),
      w2Variance_translate k μStar]
  have hKk : kdr μk ν := (kdr_iff_exists_le_couplingInnerIntegral hν).mpr
    ⟨_, isCoupling_map_add_left hπStar k, by
      rw [couplingInnerIntegral_map_add_left hπStar hν k, hinner_eq, hmom_rel]
      linarith [sq_nonneg ‖w2Mean μStar‖]⟩
  have hopt_k : μk ∈ kdrOptSet D ν Set.univ := mem_kdrOptSet_iff.mpr
    ⟨hcent μStar hμD, isSupportedIn_univ _, hKk,
      fun ξ hξD hξΩ hξK ↦ by rw [w2Variance_translate]; exact hopt ξ hξD hξΩ hξK⟩
  obtain ⟨πkStar, hπkStar, hπkStar_eq⟩ := exists_optimal_coupling_w2Sq μk ν
  have hinner_kStar := optimality_cone_inner_eq hν hcone hopt_k hπkStar
    (fun _ hπ ↦ optimal_coupling_maximizes_inner hπkStar hπkStar_eq hπ)
  have hle_kStar := optimal_coupling_maximizes_inner hπkStar hπkStar_eq
    (isCoupling_map_add_left hπStar k)
  rw [couplingInnerIntegral_map_add_left hπStar hν k, hinner_eq, hmom_rel] at hle_kStar
  exact isCentered_iff.mpr (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith [sq_nonneg ‖w2Mean μStar‖] : ‖w2Mean μStar‖ ^ 2 = 0)))

/-- Corollary for translation-invariant cone domains (Section 4.2, Lemma `lemma:optimality_cone`
part 2). -/
theorem optimality_cone_isCentered {d : ℕ} {D : Set (W2Space d)} {ν μStar : W2Space d}
    (hν : isCentered ν) (hcone : IsCone D) (htrans : IsTranslationInvariant D)
    (hμStar : μStar ∈ kdrOptSet D ν Set.univ) :
    isCentered μStar :=
  optimality_cone_isCentered_of_centeringInvariant hν hcone
    (fun μ hμ ↦ (isTranslationInvariant_iff.mp htrans) μ hμ (-w2Mean μ)) hμStar

private lemma kantorovich_zero_shift_sq_eq {d : ℕ} (μ : W2Space d) {ν : W2Space d}
    (hν : isCentered ν) :
    w2Sq μ ν = w2Sq (translate (-w2Mean μ) μ) ν + ‖w2Mean μ‖ ^ 2 := by
  have hsm := kantorovich_same_mean_sq_eq μ ν 0
  rwa [show translate (0 : Euc d) μ = μ by apply w2_ext; rw [w2Measure_translate]; simp,
    isCentered_iff.mp hν, zero_sub, zero_sub, neg_neg] at hsm
private lemma w2Sq_translate_neg_mean_le {d : ℕ} {μ ν : W2Space d} (hν : isCentered ν) :
    w2Sq (translate (-w2Mean μ) μ) ν ≤ w2Sq μ ν := by
  linarith [kantorovich_zero_shift_sq_eq μ hν, sq_nonneg ‖w2Mean μ‖]
private lemma exists_centered_kdr_le_variance {d : ℕ} {D : Set (W2Space d)} {ν ξ : W2Space d}
    (hν : isCentered ν) (hcent : (∀ μ ∈ D, translate (-w2Mean μ) μ ∈ D) ∨ ∀ μ ∈ D, isCentered μ)
    (hξD : ξ ∈ D) (hξK : kdr ξ ν) :
    ∃ ξ₀ ∈ D, isCentered ξ₀ ∧ kdr ξ₀ ν ∧ w2Variance ξ₀ = w2Variance ξ := by
  rcases hcent with hshift | hall
  · refine ⟨translate (-w2Mean ξ) ξ, hshift ξ hξD, isCentered_translate_neg_mean ξ, ?_,
      w2Variance_translate _ _⟩
    rw [kdr_iff_w2Sq_le_centered hν] at hξK ⊢
    linarith [w2Variance_eq_secondMoment_of_centered (isCentered_translate_neg_mean ξ),
      w2Variance_translate (-w2Mean ξ) ξ, w2Variance_le_secondMoment ξ,
      w2Sq_translate_neg_mean_le (μ := ξ) hν]
  · exact ⟨ξ, hξD, hall ξ hξD, hξK, rfl⟩
private lemma relaxedOptSet_subset_kdrOptSet_of_cone {d : ℕ} {D : Set (W2Space d)}
    {ν : W2Space d} (hν : isCentered ν) (hcone : IsCone D)
    (hcent : (∀ μ ∈ D, translate (-w2Mean μ) μ ∈ D) ∨ ∀ μ ∈ D, isCentered μ) :
    relaxedOptSet D ν ⊆ kdrOptSet D ν Set.univ := by
  intro μStar hμStar
  obtain ⟨hμD, hmin⟩ := mem_relaxedOptSet_iff.mp hμStar
  have hμ_cent : isCentered μStar := hcent.elim
    (fun hshift ↦ isCentered_iff.mpr (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      linarith [hmin _ (hshift μStar hμD), kantorovich_zero_shift_sq_eq μStar hν,
        sq_nonneg ‖w2Mean μStar‖] : ‖w2Mean μStar‖ ^ 2 = 0))))
    (fun hall ↦ hall μStar hμD)
  obtain ⟨πStar, hπStar, hπStar_eq⟩ := exists_optimal_coupling_w2Sq μStar ν
  have hw_μ : w2Sq μStar ν =
      w2SecondMoment μStar + w2SecondMoment ν - 2 * couplingInnerIntegral πStar := by
    rw [hπStar_eq, integral_norm_sub_sq_eq_secondMoment_sub_two_inner hπStar]
  have hinner_eq : couplingInnerIntegral πStar = w2SecondMoment μStar := by
    rcases (w2SecondMoment_nonneg μStar).eq_or_lt with hm0 | hm_pos
    · obtain rfl := w2SecondMoment_eq_zero_iff.mp hm0.symm
      rw [couplingInnerIntegral_dirac_zero hπStar, w2SecondMoment_diracW2]; simp
    · have hpos : 0 < couplingInnerIntegral πStar := not_le.mp fun hle ↦ by
        have hle0 := hmin (diracW2 0) (diracW2_zero_mem_of_isCone hcone hμD)
        rw [w2Sq_dirac_zero] at hle0; linarith
      set lam : ℝ := couplingInnerIntegral πStar / w2SecondMoment μStar
      have hle_lam := hmin (dilation lam μStar)
        ((isCone_iff.mp hcone) μStar hμD lam (div_pos hpos hm_pos).le)
      have hπ_lam := isCoupling_map_smul_left hπStar lam
      have hle_lam' := (w2Sq_le_integral hπ_lam).trans_eq
        (integral_norm_sub_sq_eq_secondMoment_sub_two_inner hπ_lam)
      rw [w2SecondMoment_dilation, couplingInnerIntegral_map_smul_left hπStar lam] at hle_lam'
      have hquad_le : (lam - 1) ^ 2 * w2SecondMoment μStar ≤ 0 := by
        have : lam ^ 2 * w2SecondMoment μStar - 2 * (lam * couplingInnerIntegral πStar) -
            (w2SecondMoment μStar - 2 * couplingInnerIntegral πStar) =
            -((lam - 1) ^ 2 * w2SecondMoment μStar) := by
          dsimp [lam]; field_simp [hm_pos.ne']; ring
        linarith
      exact (div_eq_one_iff_eq hm_pos.ne').mp (sub_eq_zero.mp (sq_eq_zero_iff.mp
        (by nlinarith [mul_nonneg (sq_nonneg (lam - 1)) hm_pos.le])))
  refine mem_kdrOptSet_iff.mpr ⟨hμD, isSupportedIn_univ _,
    (kdr_iff_exists_le_couplingInnerIntegral hν).mpr ⟨πStar, hπStar, hinner_eq.ge⟩,
    fun ξ hξD _ hξK ↦ ?_⟩
  have := (kdr_iff_w2Sq_le_centered hν).mp hξK; have := hmin ξ hξD
  rw [w2Variance_eq_secondMoment_of_centered hμ_cent]; linarith [w2Variance_le_secondMoment ξ]

/-- **Equivalence between problem `(12)` and the relaxed problem `(5)` on cone domains**
(Section 4.2, Theorem `thm: kant equivalence to relaxed prob` and the centering remark). -/
theorem kdrOptSet_eq_relaxedOptSet_of_centeringInvariant {d : ℕ} {D : Set (W2Space d)}
    {ν : W2Space d} (hν : isCentered ν) (hcone : IsCone D)
    (hcent : (∀ μ ∈ D, translate (-w2Mean μ) μ ∈ D) ∨ ∀ μ ∈ D, isCentered μ) :
    kdrOptSet D ν Set.univ = relaxedOptSet D ν := by
  refine Set.Subset.antisymm (fun μStar hμStar ↦ ?_)
    (relaxedOptSet_subset_kdrOptSet_of_cone hν hcone hcent)
  have hμ_cent : isCentered μStar := hcent.elim
    (fun hshift ↦ optimality_cone_isCentered_of_centeringInvariant hν hcone hshift hμStar)
    (fun hall ↦ hall μStar (mem_kdrOptSet_iff.mp hμStar).1)
  obtain ⟨πStar, hπStar, hπStar_eq⟩ := exists_optimal_coupling_w2Sq μStar ν
  have hinner_eq := optimality_cone_inner_eq hν hcone hμStar hπStar
    (fun _ hπ ↦ optimal_coupling_maximizes_inner hπStar hπStar_eq hπ)
  obtain ⟨hμD, _, _, hopt⟩ := mem_kdrOptSet_iff.mp hμStar
  refine mem_relaxedOptSet_iff.mpr ⟨hμD, fun ξ hξD ↦ ?_⟩
  have hw_μ : w2Sq μStar ν = w2SecondMoment ν - w2SecondMoment μStar := by
    rw [hπStar_eq, integral_norm_sub_sq_eq_secondMoment_sub_two_inner hπStar, hinner_eq]; ring
  obtain ⟨ξ₀, hξ₀D, hξ₀_cent, hξ₀_le⟩ : ∃ ξ₀ ∈ D, isCentered ξ₀ ∧ w2Sq ξ₀ ν ≤ w2Sq ξ ν :=
    hcent.elim (fun hs ↦ ⟨_, hs ξ hξD, isCentered_translate_neg_mean ξ,
      w2Sq_translate_neg_mean_le (μ := ξ) hν⟩) (fun hall ↦ ⟨ξ, hξD, hall ξ hξD, le_rfl⟩)
  suffices hgoal : w2Sq μStar ν ≤ w2Sq ξ₀ ν from hgoal.trans hξ₀_le
  rcases (w2SecondMoment_nonneg ξ₀).eq_or_lt with hm0 | hm_pos
  · obtain rfl := w2SecondMoment_eq_zero_iff.mp hm0.symm
    have hvar_le := hopt (diracW2 0) hξ₀D (isSupportedIn_univ _) (kdr_dirac_zero hν)
    rw [w2Variance_diracW2, w2Variance_eq_secondMoment_of_centered hμ_cent] at hvar_le
    rw [w2Sq_dirac_zero]; linarith
  · obtain ⟨πξ, hπξ, hπξ_eq⟩ := exists_optimal_coupling_w2Sq ξ₀ ν
    rcases le_or_gt (couplingInnerIntegral πξ) 0 with hnonpos | hpos
    · have hvar0 := hopt (diracW2 0) (diracW2_zero_mem_of_isCone hcone hξ₀D)
        (isSupportedIn_univ _) (kdr_dirac_zero hν)
      rw [w2Variance_diracW2, w2Variance_eq_secondMoment_of_centered hμ_cent] at hvar0
      rw [hπξ_eq, integral_norm_sub_sq_eq_secondMoment_sub_two_inner hπξ]
      linarith [w2SecondMoment_nonneg ξ₀]
    · obtain ⟨hlam_pos, hK_lam, _⟩ := dilation_opt_coupling_mem_kdr hν hπξ hm_pos hpos
      set lam : ℝ := couplingInnerIntegral πξ / w2SecondMoment ξ₀
      have hvar_le := hopt (dilation lam ξ₀) ((isCone_iff.mp hcone) ξ₀ hξ₀D lam hlam_pos.le)
        (isSupportedIn_univ _) hK_lam
      rw [w2Variance_dilation, w2Variance_eq_secondMoment_of_centered hξ₀_cent,
        w2Variance_eq_secondMoment_of_centered hμ_cent] at hvar_le
      have hid_quad : lam ^ 2 * w2SecondMoment ξ₀ =
          2 * couplingInnerIntegral πξ - w2SecondMoment ξ₀ +
            (lam - 1) ^ 2 * w2SecondMoment ξ₀ := by dsimp [lam]; field_simp [hm_pos.ne']; ring
      rw [hπξ_eq, integral_norm_sub_sq_eq_secondMoment_sub_two_inner hπξ]
      linarith [mul_nonneg (sq_nonneg (lam - 1)) hm_pos.le]

/-- **Equivalence between problem `(12)` and the relaxed problem `(5)`** (Section 4.2,
Theorem `thm: kant equivalence to relaxed prob`). -/
theorem kdrOptSet_eq_relaxedOptSet {d : ℕ} {D : Set (W2Space d)} {ν : W2Space d}
    (hν : isCentered ν) (hcone : IsCone D)
    (hinv : IsTranslationInvariant D ∨ ∀ μ ∈ D, isCentered μ) :
    kdrOptSet D ν Set.univ = relaxedOptSet D ν :=
  kdrOptSet_eq_relaxedOptSet_of_centeringInvariant hν hcone
    (hinv.imp (fun ht μ hμ ↦ (isTranslationInvariant_iff.mp ht) μ hμ (-w2Mean μ)) id)

end ConicDomains

section WeakOptimizerClosedness

private lemma isSupportedIn_barycentricMarginal {d : ℕ} {Ω : Set (Euc d)} (hΩ_closed : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) {μ ν : W2Space d} {π : Measure (Euc d × Euc d)}
    (hπ : isCoupling π μ ν) (hνΩ : isSupportedIn Ω ν) :
    isSupportedIn Ω (barycentricMarginal hπ) := by
  have hπ' := isCoupling_iff.mp hπ; have : IsProbabilityMeasure π := hπ'.isProbabilityMeasure
  have hΩc_meas : MeasurableSet (Ωᶜ) := hΩ_closed.isOpen_compl.measurableSet
  have hint_ind : Integrable (fun z : Euc d × Euc d ↦ (Ωᶜ).indicator (fun _ ↦ (1 : ℝ)) z.2) π :=
    (integrable_const (1 : ℝ)).indicator (measurable_snd hΩc_meas)
  have hae_cond_null : ∀ᵐ x ∂(w2Measure μ), π.condKernel x Ωᶜ = 0 := by
    have hdis := Measure.integral_condKernel hint_ind
    rw [show ∫ z : Euc d × Euc d, (Ωᶜ).indicator (fun _ ↦ (1 : ℝ)) z.2 ∂π = 0 by
      rw [hπ'.integral_comp_snd
          ((measurable_indicator_const_iff 1).mpr hΩc_meas).aestronglyMeasurable,
        integral_indicator_const _ hΩc_meas, smul_eq_mul, mul_one, Measure.real_def,
        (isSupportedIn_iff_compl_eq_zero hΩ_closed.measurableSet).mp hνΩ]; simp,
      hπ'.fst_eq] at hdis
    have hint_k : Integrable (fun x : Euc d ↦
        ∫ y : Euc d, (Ωᶜ).indicator (fun _ ↦ (1 : ℝ)) y ∂(π.condKernel x)) (w2Measure μ) := by
      rw [← hπ'.fst_eq]; exact hint_ind.integral_condKernel
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦
      integral_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _) hint_k).mp hdis]
      with x hx
    rw [integral_indicator_const _ hΩc_meas, smul_eq_mul, mul_one, Measure.real_def,
      Pi.zero_apply, ENNReal.toReal_eq_zero_iff] at hx
    exact hx.resolve_right (measure_ne_top _ _)
  have hsnd_int : ∀ᵐ x ∂(w2Measure μ), Integrable (fun y : Euc d ↦ y) (π.condKernel x) := by
    have h := (hπ'.integrable_comp_snd (w2Measure_integrable_id ν)).condKernel_ae
    rwa [hπ'.fst_eq] at h
  rw [isSupportedIn_iff_compl_eq_zero hΩ_closed.measurableSet, w2Measure_barycentricMarginal hπ,
    Measure.map_apply (measurable_barycentricMap π) hΩc_meas]
  change (w2Measure μ) (barycentricMap π ⁻¹' Ω)ᶜ = 0
  rw [← mem_ae_iff]
  filter_upwards [hae_cond_null, hsnd_int] with x hnull hxint
  rw [Set.mem_preimage, barycentricMap_apply]; refine hΩ_conv.integral_mem hΩ_closed ?_ hxint
  filter_upwards [mem_ae_iff.mpr hnull] with y hy; simpa using hy
private lemma martingale_coupling_inner_eq {d : ℕ} {π : Measure (Euc d × Euc d)}
    {μ ν : W2Space d} (hπ : isMartingaleCoupling π μ ν) :
    couplingInnerIntegral π = w2SecondMoment μ := by
  have hcp : isCoupling π μ ν := isCoupling_iff.mpr (isMartingaleCoupling_iff.mp hπ).isCoupling
  have hk0 := martingale_kdr_inner_eq_zero hπ 0; simp only [sub_zero] at hk0
  linarith [kdr_coupling_integral_eq_centered hcp]
private lemma isCentered_of_isMartingaleCoupling {d : ℕ} {π : Measure (Euc d × Euc d)}
    {μ ν : W2Space d} (hπ : isMartingaleCoupling π μ ν) (hν : isCentered ν) : isCentered μ := by
  rw [isCentered_iff, w2Mean_apply, (isMartingaleCoupling_iff.mp hπ).integral_id_eq,
    ← w2Mean_apply, isCentered_iff.mp hν]
private lemma martingale_coupling_cost_eq {d : ℕ} {π : Measure (Euc d × Euc d)}
    {μ ν : W2Space d} (hπ : isMartingaleCoupling π μ ν) :
    ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ^ 2 ∂π = w2SecondMoment ν - w2SecondMoment μ := by
  have hcp : isCoupling π μ ν := isCoupling_iff.mpr (isMartingaleCoupling_iff.mp hπ).isCoupling
  rw [integral_norm_sub_sq_eq_secondMoment_sub_two_inner hcp,
    martingale_coupling_inner_eq hπ]; ring
private lemma barycentric_secondMoment_sub_eq {d : ℕ} {μ ν : W2Space d}
    {π : Measure (Euc d × Euc d)} [IsFiniteMeasure π] (hπ : isCoupling π μ ν) :
    w2SecondMoment (barycentricMarginal hπ) - w2SecondMoment μ =
      2 * (couplingInnerIntegral π - w2SecondMoment μ) +
        ∫ x, ‖x - barycentricMap π x‖ ^ 2 ∂(w2Measure μ) := by
  have hπ' := isCoupling_iff.mp hπ; have : IsProbabilityMeasure π := hπ'.isProbabilityMeasure
  let γ : Measure (Euc d × Euc d) := barycentricCoupling π
  have hγ_w2 := martingale_coupling_cost_eq (isMartingaleCoupling_barycentricCoupling hπ)
  have hπ_w2 := integral_norm_sub_sq_eq_secondMoment_sub_two_inner hπ
  have hmeas_map : Measurable (fun z : Euc d × Euc d ↦ (barycentricMap π z.1, z.2)) :=
    ((measurable_barycentricMap π).comp measurable_fst).prodMk measurable_snd
  have hint_c : Integrable (fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ 2) γ :=
    integrable_norm_sq_coupling (isCoupling_barycentricCoupling hπ)
  have hint_c_map : Integrable (fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ 2)
      (π.map fun z : Euc d × Euc d ↦ (barycentricMap π z.1, z.2)) := by
    dsimp [γ] at hint_c; rwa [barycentricCoupling_apply] at hint_c
  have hint_c_π : Integrable (fun z : Euc d × Euc d ↦ ‖barycentricMap π z.1 - z.2‖ ^ 2) π :=
    (integrable_map_measure hint_c_map.aestronglyMeasurable hmeas_map.aemeasurable).mp hint_c_map
  have hcond_eq : ∀ᵐ x ∂π.fst, ∫ y, ‖x - y‖ ^ 2 ∂(π.condKernel x) -
      ∫ y, ‖barycentricMap π x - y‖ ^ 2 ∂(π.condKernel x) = ‖x - barycentricMap π x‖ ^ 2 := by
    have hae_id : ∀ᵐ x ∂π.fst, Integrable (fun y : Euc d ↦ y) (π.condKernel x) :=
      (hπ'.integrable_comp_snd (w2Measure_integrable_id ν)).condKernel_ae
    filter_upwards [hint_c_π.condKernel_ae, (integrable_norm_sq_coupling hπ).condKernel_ae,
      hae_id] with x hx1 hx2 hxid
    have hinner_int : Integrable (fun y : Euc d ↦
        ⟪x - barycentricMap π x, barycentricMap π x - y⟫) (π.condKernel x) :=
      ((integrable_const (barycentricMap π x)).sub hxid).const_inner (x - barycentricMap π x)
    have hlin : (fun y : Euc d ↦ ⟪x - barycentricMap π x, barycentricMap π x - y⟫) =
        fun y ↦ ⟪x - barycentricMap π x, barycentricMap π x⟫ -
          ⟪x - barycentricMap π x, y⟫ := by ext y; rw [inner_sub_right]
    rw [← integral_sub hx2 hx1]
    simp_rw [fun y ↦ show ‖x - y‖ ^ 2 - ‖barycentricMap π x - y‖ ^ 2 =
      ‖x - barycentricMap π x‖ ^ 2 + 2 * ⟪x - barycentricMap π x, barycentricMap π x - y⟫ by
        rw [show x - y = (x - barycentricMap π x) + (barycentricMap π x - y) by abel,
          norm_add_sq_real]; ring]
    rw [integral_add (integrable_const _) (hinner_int.const_mul 2), integral_const_mul,
      hlin, integral_sub (integrable_const _) (hxid.const_inner _), integral_const,
      probReal_univ, one_smul, integral_const, probReal_univ, one_smul,
      integral_inner hxid (x - barycentricMap π x),
      ← barycentricMap_apply π x, sub_self, mul_zero, add_zero]
  have hdiff_π : ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ^ 2 ∂π -
      ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ^ 2 ∂γ =
      ∫ x, ‖x - barycentricMap π x‖ ^ 2 ∂(w2Measure μ) := by
    rw [show ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ^ 2 ∂γ =
        ∫ z : Euc d × Euc d, ‖barycentricMap π z.1 - z.2‖ ^ 2 ∂π by
      dsimp [γ]; rw [barycentricCoupling_apply,
        integral_map (f := fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ 2)
          hmeas_map.aemeasurable hint_c_map.aestronglyMeasurable],
      ← Measure.integral_condKernel (integrable_norm_sq_coupling hπ),
      ← Measure.integral_condKernel hint_c_π,
      ← integral_sub (integrable_norm_sq_coupling hπ).integral_condKernel
        hint_c_π.integral_condKernel, hπ'.fst_eq]
    refine integral_congr_ae ?_; rw [← hπ'.fst_eq]; exact hcond_eq
  linarith

/-- **Self-consistency of optimizers under weak optimizer closedness** (Section 4.3, Theorem
`equivalencetheorem` part 1). -/
theorem kdrOptSet_convexOrder_of_isClosedUnderWeakOptimizers {d : ℕ} {D : Set (W2Space d)}
    {ν μ : W2Space d} {Ω : Set (Euc d)} (hνc : isCentered ν) (hνΩ : isSupportedIn Ω ν)
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hD : IsClosedUnderWeakOptimizers D ν Ω)
    (hμ : μ ∈ kdrOptSet D ν Ω) : convexOrder μ ν := by
  obtain ⟨π, hπ, hrecenter, hbarD⟩ := (isClosedUnderWeakOptimizers_iff.mp hD) μ hμ
  have hπ' := isCoupling_iff.mp hπ; have : IsProbabilityMeasure π := hπ'.isProbabilityMeasure
  let μ' : W2Space d := barycentricMarginal hπ
  have hμ'C : convexOrder μ' ν := barycentricMarginal_convexOrder hπ
  have hvar_le := (mem_kdrOptSet_iff.mp hμ).2.2.2 μ' hbarD
    (isSupportedIn_barycentricMarginal hΩ_closed hΩ_conv hπ hνΩ) (convexOrder_kdr hμ'C)
  have hμ'c : isCentered μ' :=
    isCentered_of_isMartingaleCoupling (isMartingaleCoupling_barycentricCoupling hπ) hνc
  have hint_zero : ∫ x, ‖x - barycentricMap π x‖ ^ 2 ∂(w2Measure μ) = 0 := by
    linarith [barycentric_secondMoment_sub_eq hπ, w2Variance_eq_secondMoment_of_centered hμ'c,
      w2Variance_eq_secondMoment_sub_norm_mean_sq μ,
      integral_nonneg (μ := w2Measure μ) fun x ↦ sq_nonneg ‖x - barycentricMap π x‖,
      sq_nonneg ‖w2Mean μ‖]
  have hint_bm : Integrable (fun x : Euc d ↦ ‖x - barycentricMap π x‖ ^ 2) (w2Measure μ) := by
    have hm := w2Measure_memLp_id μ'; rw [w2Measure_barycentricMarginal hπ] at hm
    exact ((w2Measure_memLp_id μ).sub ((memLp_map_measure_iff hm.aestronglyMeasurable
      (measurable_barycentricMap π).aemeasurable).mp hm)).integrable_norm_pow two_ne_zero
  have hae_eq : barycentricMap π =ᵐ[w2Measure μ] id := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_bm).mp hint_zero]
      with x hx
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))).symm
  have hμ_eq : μ' = μ := by
    apply w2_ext; rw [w2Measure_barycentricMarginal hπ, Measure.map_congr hae_eq, Measure.map_id]
  rwa [← hμ_eq]

/-- **Optimality in problem `(4)` under weak optimizer closedness** (Section 4.3, Theorem
`equivalencetheorem` part 2). -/
theorem kdrOptSet_mem_maxVarOptSet_of_isClosedUnderWeakOptimizers {d : ℕ} {D : Set (W2Space d)}
    {ν μ : W2Space d} {Ω : Set (Euc d)} (hνc : isCentered ν) (hνΩ : isSupportedIn Ω ν)
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hD_sub : ∀ ξ ∈ D, isSupportedIn Ω ξ)
    (hD : IsClosedUnderWeakOptimizers D ν Ω) (hμ : μ ∈ kdrOptSet D ν Ω) :
    μ ∈ maxVarOptSet D ν :=
  mem_maxVarOptSet_iff.mpr ⟨(mem_kdrOptSet_iff.mp hμ).1,
    kdrOptSet_convexOrder_of_isClosedUnderWeakOptimizers hνc hνΩ hΩ_closed hΩ_conv hD hμ,
    fun ξ hξD hξC ↦ (mem_kdrOptSet_iff.mp hμ).2.2.2 ξ hξD (hD_sub ξ hξD) (convexOrder_kdr hξC)⟩

/-- **Optimality in the self-consistent denoising problem `(2)` under weak optimizer closedness**
(Section 4.3, Theorem `equivalencetheorem` part 3). -/
theorem kdrOptSet_mem_selfConsistOptSet_of_isClosedUnderWeakOptimizers {d : ℕ}
    {D : Set (W2Space d)} {ν μ : W2Space d} {Ω : Set (Euc d)} (hνc : isCentered ν)
    (hνΩ : isSupportedIn Ω ν) (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hD_sub : ∀ ξ ∈ D, isSupportedIn Ω ξ) (hD : IsClosedUnderWeakOptimizers D ν Ω)
    (hμ : μ ∈ kdrOptSet D ν Ω) : μ ∈ selfConsistOptSet D ν := by
  have hμC :=
    kdrOptSet_convexOrder_of_isClosedUnderWeakOptimizers hνc hνΩ hΩ_closed hΩ_conv hD hμ
  obtain ⟨π₀, hπ₀⟩ :=
    ProbabilityTheory.exists_isMartingaleCouplingMeasure_of_convexOrder (convexOrder_iff.mp hμC)
  have hπ₀' : isMartingaleCoupling π₀ μ ν := isMartingaleCoupling_iff.mpr hπ₀
  refine mem_selfConsistOptSet_iff.mpr ⟨⟨(mem_kdrOptSet_iff.mp hμ).1, hμC⟩,
    fun ξ hξD π hπ ↦ ⟨π₀, hπ₀', ?_⟩⟩
  have hvar_le := (mem_kdrOptSet_iff.mp hμ).2.2.2 ξ hξD (hD_sub ξ hξD)
    (convexOrder_kdr (convexOrder_iff.mpr (isMartingaleCoupling_iff.mp hπ).convexOrder))
  rw [w2Variance_eq_secondMoment_of_centered (isCentered_of_isMartingaleCoupling hπ hνc),
    w2Variance_eq_secondMoment_of_centered (isCentered_of_isMartingaleCoupling hπ₀' hνc)]
    at hvar_le
  linarith [martingale_coupling_cost_eq hπ₀', martingale_coupling_cost_eq hπ]

end WeakOptimizerClosedness

section BilinearForm

/-- Solution set of the variance-constrained inner-product maximization problem `(P₁)`
(Section 5, Proposition `bilinear_form`). -/
def bilinearOptSet {d : ℕ} (D : Set (W2Space d)) (ν : W2Space d) :
    Set (W2Space d × Measure (Euc d × Euc d)) :=
  {p | p.1 ∈ D ∧ isCentered p.1 ∧ isCoupling p.2 p.1 ν ∧ w2Variance p.1 ≤ 1 ∧
    ∀ (ξ : W2Space d) (π : Measure (Euc d × Euc d)),
      ξ ∈ D → isCentered ξ → isCoupling π ξ ν → w2Variance ξ ≤ 1 →
        couplingInnerIntegral π ≤ couplingInnerIntegral p.2}

@[simp, grind =]
theorem mem_bilinearOptSet_iff {d : ℕ} {D : Set (W2Space d)} {ν : W2Space d}
    {p : W2Space d × Measure (Euc d × Euc d)} :
    p ∈ bilinearOptSet D ν ↔
      p.1 ∈ D ∧ isCentered p.1 ∧ isCoupling p.2 p.1 ν ∧ w2Variance p.1 ≤ 1 ∧
        ∀ (ξ : W2Space d) (π : Measure (Euc d × Euc d)),
          ξ ∈ D → isCentered ξ → isCoupling π ξ ν → w2Variance ξ ≤ 1 →
            couplingInnerIntegral π ≤ couplingInnerIntegral p.2 := Iff.rfl

/-- Solution set of the inner-product maximization problem `(P₂)` subject to
$\int \langle x, y \rangle \, d\pi = \int \|x\|^2 \, d\mu$ (Section 5, Proposition
`bilinear_form`). -/
def kdrCouplingOptSet {d : ℕ} (D : Set (W2Space d)) (ν : W2Space d) :
    Set (W2Space d × Measure (Euc d × Euc d)) :=
  {p | p.1 ∈ kdrOptSet D ν Set.univ ∧ isCoupling p.2 p.1 ν ∧
    couplingInnerIntegral p.2 = w2SecondMoment p.1}

@[simp, grind =]
theorem mem_kdrCouplingOptSet_iff {d : ℕ} {D : Set (W2Space d)} {ν : W2Space d}
    {p : W2Space d × Measure (Euc d × Euc d)} :
    p ∈ kdrCouplingOptSet D ν ↔
      p.1 ∈ kdrOptSet D ν Set.univ ∧ isCoupling p.2 p.1 ν ∧
        couplingInnerIntegral p.2 = w2SecondMoment p.1 := Iff.rfl

private lemma bilinear_feasible_inner_sq_le_kdrOpt {d : ℕ} {D : Set (W2Space d)}
    {ν μStar ξ : W2Space d} {π : Measure (Euc d × Euc d)}
    (hν : isCentered ν) (hcone : IsCone D) (hμStar : μStar ∈ kdrOptSet D ν Set.univ)
    (hξD : ξ ∈ D) (hξc : isCentered ξ) (hπ : isCoupling π ξ ν) (hξ_var : w2Variance ξ ≤ 1)
    (hpos : 0 < couplingInnerIntegral π) : couplingInnerIntegral π ^ 2 ≤ w2Variance μStar := by
  have hξ0 : ξ ≠ diracW2 0 := by
    rintro rfl; rw [couplingInnerIntegral_dirac_zero hπ] at hpos; exact lt_irrefl 0 hpos
  have hm_pos : 0 < w2SecondMoment ξ := secondMoment_pos_of_ne_dirac hξ0
  have hv_eq := w2Variance_eq_secondMoment_of_centered hξc
  obtain ⟨hlam_pos, hK_lam, _⟩ := dilation_opt_coupling_mem_kdr hν hπ hm_pos hpos
  set lam : ℝ := couplingInnerIntegral π / w2SecondMoment ξ
  have hvar_le := (mem_kdrOptSet_iff.mp hμStar).2.2.2 (dilation lam ξ)
    ((isCone_iff.mp hcone) ξ hξD lam hlam_pos.le) (isSupportedIn_univ _) hK_lam
  rw [w2Variance_dilation, hv_eq] at hvar_le
  have hlam_sq : couplingInnerIntegral π ^ 2 ≤ lam ^ 2 * w2SecondMoment ξ := by
    rw [show lam ^ 2 * w2SecondMoment ξ = couplingInnerIntegral π ^ 2 / w2SecondMoment ξ by
      dsimp [lam]; field_simp [hm_pos.ne'], le_div_iff₀ hm_pos]
    nlinarith [sq_nonneg (couplingInnerIntegral π), (hv_eq ▸ hξ_var : w2SecondMoment ξ ≤ 1)]
  exact hlam_sq.trans hvar_le
private lemma dilation_inv_sqrt_variance {d : ℕ} {ξ : W2Space d} (hv : 0 < w2Variance ξ) :
    let c := (Real.sqrt (w2Variance ξ))⁻¹
    0 < c ∧ w2Variance (dilation c ξ) = 1 ∧ c * w2Variance ξ = Real.sqrt (w2Variance ξ) := by
  dsimp only; set c : ℝ := (Real.sqrt (w2Variance ξ))⁻¹
  refine ⟨inv_pos.mpr (Real.sqrt_pos.mpr hv), ?_, ?_⟩
  · rw [w2Variance_dilation]; dsimp [c]; rw [inv_pow, Real.sq_sqrt hv.le, inv_mul_cancel₀ hv.ne']
  · dsimp [c]
    rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr hv).ne', Real.mul_self_sqrt hv.le]
private lemma exists_normalized_coupling_ge_sqrt_variance {d : ℕ} {ν ξ : W2Space d}
    (hν : isCentered ν) (hξc : isCentered ξ) (hξK : kdr ξ ν) (hξne : ξ ≠ diracW2 0) :
    ∃ (c : ℝ) (π : Measure (Euc d × Euc d)),
      0 < c ∧ isCentered (dilation c ξ) ∧ isCoupling π (dilation c ξ) ν ∧
        w2Variance (dilation c ξ) = 1 ∧ Real.sqrt (w2Variance ξ) ≤ couplingInnerIntegral π := by
  have hv_eq := w2Variance_eq_secondMoment_of_centered hξc
  have hv_pos : 0 < w2Variance ξ := hv_eq ▸ secondMoment_pos_of_ne_dirac hξne
  obtain ⟨πξ, hπξ, hleξ⟩ := (kdr_iff_exists_le_couplingInnerIntegral hν).mp hξK
  obtain ⟨hc_pos, hvc, hmul⟩ := dilation_inv_sqrt_variance hv_pos
  set c : ℝ := (Real.sqrt (w2Variance ξ))⁻¹
  refine ⟨c, πξ.map fun z ↦ (c • z.1, z.2), hc_pos, isCentered_dilation hξc,
    isCoupling_map_smul_left hπξ c, hvc, ?_⟩
  rw [couplingInnerIntegral_map_smul_left hπξ c, ← hmul]
  exact mul_le_mul_of_nonneg_left (hv_eq ▸ hleξ) hc_pos.le
private lemma kdr_variance_le_sq_of_bilinear_max {d : ℕ} {D : Set (W2Space d)}
    {ν ξ : W2Space d} {πHat : Measure (Euc d × Euc d)} (hν : isCentered ν) (hcone : IsCone D)
    (hcent : (∀ μ ∈ D, translate (-w2Mean μ) μ ∈ D) ∨ ∀ μ ∈ D, isCentered μ)
    (hnonneg : 0 ≤ couplingInnerIntegral πHat)
    (hmax : ∀ (ξ' : W2Space d) (π' : Measure (Euc d × Euc d)),
      ξ' ∈ D → isCentered ξ' → isCoupling π' ξ' ν → w2Variance ξ' ≤ 1 →
        couplingInnerIntegral π' ≤ couplingInnerIntegral πHat)
    (hξD : ξ ∈ D) (hξK : kdr ξ ν) : w2Variance ξ ≤ couplingInnerIntegral πHat ^ 2 := by
  obtain ⟨ξ₀, hξ₀D, hξ₀c, hξ₀K, hξ₀v⟩ := exists_centered_kdr_le_variance hν hcent hξD hξK
  rw [← hξ₀v]
  rcases eq_or_ne ξ₀ (diracW2 0) with rfl | hξ₀ne
  · rw [w2Variance_diracW2]; exact sq_nonneg _
  · obtain ⟨c, πc, hc_pos, hcc, hπc, hvc, hge_sqrt⟩ :=
      exists_normalized_coupling_ge_sqrt_variance hν hξ₀c hξ₀K hξ₀ne
    have hle_hat := hmax (dilation c ξ₀) πc ((isCone_iff.mp hcone) ξ₀ hξ₀D c hc_pos.le)
      hcc hπc hvc.le
    nlinarith [Real.sq_sqrt (w2Variance_nonneg ξ₀), Real.sqrt_nonneg (w2Variance ξ₀)]

/-- **Bilinear variance-constrained equivalence for conic domains** (Section 5, Proposition
`bilinear_form`): forward direction from problem `(12)` optimizers to `(P₁)` optimizers. -/
theorem bilinear_form_of_mem_kdrOptSet {d : ℕ} {D : Set (W2Space d)} {ν μStar : W2Space d}
    (hν : isCentered ν) (hcone : IsCone D)
    (hcent : (∀ μ ∈ D, translate (-w2Mean μ) μ ∈ D) ∨ ∀ μ ∈ D, isCentered μ)
    (hμStar : μStar ∈ kdrOptSet D ν Set.univ) :
    ∃ πStar : Measure (Euc d × Euc d),
      (μStar, πStar) ∈ kdrCouplingOptSet D ν ∧
      (μStar = diracW2 0 →
        (diracW2 0, (w2Measure (diracW2 0)).prod (w2Measure ν)) ∈ bilinearOptSet D ν) ∧
      (μStar ≠ diracW2 0 →
        let lam : ℝ := (Real.sqrt (w2Variance μStar))⁻¹
        (dilation lam μStar, πStar.map fun z ↦ (lam • z.1, z.2)) ∈ bilinearOptSet D ν ∧
          w2Variance (dilation lam μStar) = 1) := by
  have hcp0 : isCoupling ((w2Measure (diracW2 0)).prod (w2Measure ν)) (diracW2 0) ν :=
    isCoupling_iff.mpr (TauCeti.isCoupling_prod _ _)
  have hμ_cent : isCentered μStar := hcent.elim
    (fun hshift ↦ optimality_cone_isCentered_of_centeringInvariant hν hcone hshift hμStar)
    (fun hall ↦ hall μStar (mem_kdrOptSet_iff.mp hμStar).1)
  obtain ⟨πStar, hπStar, hπStar_eq⟩ := exists_optimal_coupling_w2Sq μStar ν
  have hinner_eq := optimality_cone_inner_eq hν hcone hμStar hπStar
    (fun _ hπ ↦ optimal_coupling_maximizes_inner hπStar hπStar_eq hπ)
  refine ⟨πStar, ⟨hμStar, hπStar, hinner_eq⟩, fun hdir ↦ ?_, fun hne ↦ ?_⟩
  · subst hdir
    refine ⟨(mem_kdrOptSet_iff.mp hμStar).1, isCentered_diracW2_zero, hcp0,
      by rw [w2Variance_diracW2]; exact zero_le_one, fun ξ π hξD hξc hπ hξv ↦ ?_⟩
    rw [couplingInnerIntegral_dirac_zero hcp0]
    rcases le_or_gt (couplingInnerIntegral π) 0 with hle0 | hpos
    · exact hle0
    · have hsq := bilinear_feasible_inner_sq_le_kdrOpt hν hcone hμStar hξD hξc hπ hξv hpos
      rw [w2Variance_diracW2] at hsq; nlinarith [sq_nonneg (couplingInnerIntegral π)]
  · have hv_eq := w2Variance_eq_secondMoment_of_centered hμ_cent
    have hv_pos : 0 < w2Variance μStar := hv_eq ▸ secondMoment_pos_of_ne_dirac hne
    dsimp only; set lam : ℝ := (Real.sqrt (w2Variance μStar))⁻¹
    obtain ⟨hlam_pos, hvar_check, hmul⟩ := dilation_inv_sqrt_variance hv_pos
    refine ⟨⟨(isCone_iff.mp hcone) μStar (mem_kdrOptSet_iff.mp hμStar).1 lam hlam_pos.le,
      isCentered_dilation hμ_cent, isCoupling_map_smul_left hπStar lam, hvar_check.le,
      fun ξ π hξD hξc hπ hξv ↦ ?_⟩, hvar_check⟩
    rw [couplingInnerIntegral_map_smul_left hπStar lam, hinner_eq, ← hv_eq, hmul]
    rcases le_or_gt (couplingInnerIntegral π) 0 with hle0 | hpos
    · exact hle0.trans (Real.sqrt_nonneg _)
    · exact Real.le_sqrt_of_sq_le
        (bilinear_feasible_inner_sq_le_kdrOpt hν hcone hμStar hξD hξc hπ hξv hpos)

/-- **Bilinear variance-constrained equivalence for conic domains** (Section 5, Proposition
`bilinear_form`): reverse direction from `(P₁)` optimizers to `(P₂)` / `(12)` optimizers. -/
theorem kdrCouplingOptSet_of_mem_bilinearOptSet {d : ℕ} {D : Set (W2Space d)} {ν : W2Space d}
    {p : W2Space d × Measure (Euc d × Euc d)} (hν : isCentered ν) (hcone : IsCone D)
    (hcent : (∀ μ ∈ D, translate (-w2Mean μ) μ ∈ D) ∨ ∀ μ ∈ D, isCentered μ)
    (hp : p ∈ bilinearOptSet D ν) :
    (couplingInnerIntegral p.2 = 0 ∧ diracW2 0 ∈ kdrOptSet D ν Set.univ) ∨
    (0 < couplingInnerIntegral p.2 ∧
      let lam : ℝ := couplingInnerIntegral p.2 / w2SecondMoment p.1
      (dilation lam p.1, p.2.map fun z ↦ (lam • z.1, z.2)) ∈ kdrCouplingOptSet D ν ∧
        w2Variance p.1 = 1 ∧
        w2Variance (dilation lam p.1) = couplingInnerIntegral p.2 ^ 2) := by
  have hcp0 : isCoupling ((w2Measure (diracW2 0)).prod (w2Measure ν)) (diracW2 0) ν :=
    isCoupling_iff.mpr (TauCeti.isCoupling_prod _ _)
  rcases p with ⟨μHat, πHat⟩; obtain ⟨hμD, hμc, hπHat, hμ_var, hmax⟩ := hp
  have hdir0 : diracW2 0 ∈ D := diracW2_zero_mem_of_isCone hcone hμD
  have hnonneg : 0 ≤ couplingInnerIntegral πHat := by
    have h0 := hmax (diracW2 0) _ hdir0 isCentered_diracW2_zero hcp0
      (by rw [w2Variance_diracW2]; exact zero_le_one)
    rwa [couplingInnerIntegral_dirac_zero hcp0] at h0
  rcases hnonneg.eq_or_lt with hzero | hpos
  · refine Or.inl ⟨hzero.symm, mem_kdrOptSet_iff.mpr
      ⟨hdir0, isSupportedIn_univ _, kdr_dirac_zero hν, fun ξ hξD _ hξK ↦ ?_⟩⟩
    have hle := kdr_variance_le_sq_of_bilinear_max hν hcone hcent hnonneg hmax hξD hξK
    rw [w2Variance_diracW2, ← hzero] at *; linarith
  · refine Or.inr ⟨hpos, ?_⟩
    have hμne : μHat ≠ diracW2 0 := by
      rintro rfl; rw [couplingInnerIntegral_dirac_zero hπHat] at hpos; exact lt_irrefl 0 hpos
    have hv_eq := w2Variance_eq_secondMoment_of_centered hμc
    have hm_pos : 0 < w2SecondMoment μHat := secondMoment_pos_of_ne_dirac hμne
    dsimp only
    obtain ⟨hlam_pos, hK_lam, hmom_lam⟩ := dilation_opt_coupling_mem_kdr hν hπHat hm_pos hpos
    set lam : ℝ := couplingInnerIntegral πHat / w2SecondMoment μHat
    have hvar_lam : w2Variance (dilation lam μHat) =
        couplingInnerIntegral πHat ^ 2 / w2Variance μHat := by
      rw [w2Variance_eq_secondMoment_of_centered (isCentered_dilation hμc), hmom_lam, hv_eq]
    have hopt_lam : dilation lam μHat ∈ kdrOptSet D ν Set.univ :=
      mem_kdrOptSet_iff.mpr ⟨(isCone_iff.mp hcone) μHat hμD lam hlam_pos.le,
        isSupportedIn_univ _, hK_lam, fun ξ hξD _ hξK ↦
          (kdr_variance_le_sq_of_bilinear_max hν hcone hcent hnonneg hmax hξD hξK).trans (by
            rw [hvar_lam, le_div_iff₀ (hv_eq ▸ hm_pos)]
            nlinarith [sq_nonneg (couplingInnerIntegral πHat)])⟩
    have hv_one : w2Variance μHat = 1 := by
      refine le_antisymm hμ_var (not_lt.mp fun hlt ↦ ?_)
      have hv_pos : 0 < w2Variance μHat := hv_eq ▸ hm_pos
      set c : ℝ := (Real.sqrt (w2Variance μHat))⁻¹
      obtain ⟨hc_pos, hvc, _⟩ := dilation_inv_sqrt_variance hv_pos
      have hsqrt_lt1 : Real.sqrt (w2Variance μHat) < 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hv_pos.le hlt
      have hc_gt1 : 1 < c := by
        have := inv_mul_cancel₀ (Real.sqrt_pos.mpr hv_pos).ne'; nlinarith
      have hle := hmax (dilation c μHat) (πHat.map fun z ↦ (c • z.1, z.2))
        ((isCone_iff.mp hcone) μHat hμD c hc_pos.le) (isCentered_dilation hμc)
        (isCoupling_map_smul_left hπHat c) hvc.le
      rw [couplingInnerIntegral_map_smul_left hπHat c] at hle; nlinarith
    refine ⟨⟨hopt_lam, isCoupling_map_smul_left hπHat lam, ?_⟩, hv_one, ?_⟩
    · rw [couplingInnerIntegral_map_smul_left hπHat lam, hmom_lam]; dsimp [lam]; ring
    · rw [hvar_lam, hv_one, div_one]

end BilinearForm

section KramkovCounterexample

private def pt2 (x y : ℝ) : Euc 2 := WithLp.toLp 2 ![x, y]
private lemma norm_pt2_sq (x y : ℝ) : ‖pt2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [pt2, Real.norm_eq_abs, sq_abs]
private lemma pt2_sub (x₁ y₁ x₂ y₂ : ℝ) : pt2 x₁ y₁ - pt2 x₂ y₂ = pt2 (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> rfl
private lemma pt2_smul (c x y : ℝ) : c • pt2 x y = pt2 (c * x) (c * y) := by
  ext i; fin_cases i <;> rfl
private lemma pt2_add (x₁ y₁ x₂ y₂ : ℝ) : pt2 x₁ y₁ + pt2 x₂ y₂ = pt2 (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> rfl
private def discreteW2 {ι : Type*} [Fintype ι] (x : ι → Euc 2) {w : ι → ℝ} (hw : IsWeightVec w) :
    W2Space 2 :=
  @mkW2 2 (finiteProbMeasure x w) (isProbabilityMeasure_finiteProbMeasure _ hw)
    (hw.hasFiniteMoment_finiteProbMeasure _ 2)
private lemma w2Measure_discreteW2 {ι : Type*} [Fintype ι] (x : ι → Euc 2) {w : ι → ℝ}
    (hw : IsWeightVec w) : w2Measure (discreteW2 x hw) = finiteProbMeasure x w :=
  @w2Measure_mkW2 2 (finiteProbMeasure x w) (isProbabilityMeasure_finiteProbMeasure _ hw)
    (hw.hasFiniteMoment_finiteProbMeasure _ 2)
private lemma w2Mean_discreteW2 {ι : Type*} [Fintype ι] (x : ι → Euc 2) {w : ι → ℝ}
    (hw : IsWeightVec w) : w2Mean (discreteW2 x hw) = ∑ i : ι, w i • x i := by
  rw [w2Mean_apply, w2Measure_discreteW2, integral_finiteProbMeasure x hw.nonneg]
private lemma w2Variance_discreteW2 {ι : Type*} [Fintype ι] (x : ι → Euc 2) {w : ι → ℝ}
    (hw : IsWeightVec w) :
    w2Variance (discreteW2 x hw) = ∑ i : ι, w i * ‖x i - w2Mean (discreteW2 x hw)‖ ^ 2 := by
  rw [w2Variance_apply, w2Measure_discreteW2, integral_finiteProbMeasure x hw.nonneg]
  simp only [smul_eq_mul]

/-- Backwards martingale cost $c_k(u, v) = (u_1 - v_1)(u_2 - v_2)$ on $\mathbb{R}^2$
(Supplement A, equation `(Kram)`). -/
def kramkovCost (u v : Euc 2) : ℝ := (u 0 - v 0) * (u 1 - v 1)
/-- Definitional unfolding of `kramkovCost`. -/
theorem kramkovCost_def (u v : Euc 2) : kramkovCost u v = (u 0 - v 0) * (u 1 - v 1) := by rfl
@[simp, grind =]
theorem kramkovCost_apply (u v : Euc 2) : kramkovCost u v = (u 0 - v 0) * (u 1 - v 1) := by rfl

private def kramkovNuX : Fin 4 → Euc 2
  | 0 => pt2 0 0 | 1 => pt2 (-3) 3 | 2 => pt2 2 2 | 3 => pt2 (-1) 5
private def kramkovNuW : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
private lemma isWeightVec_kramkovNuW : IsWeightVec kramkovNuW :=
  ⟨fun i ↦ by fin_cases i <;> norm_num [kramkovNuW],
   by rw [Fin.sum_univ_four]; norm_num [kramkovNuW]⟩
private def kramkovMuKX : Fin 2 → Euc 2
  | 0 => pt2 (-3 / 2) (3 / 2) | 1 => pt2 (1 / 2) (7 / 2)
private def kramkovMuKW : Fin 2 → ℝ := ![1 / 2, 1 / 2]
private lemma isWeightVec_kramkovMuKW : IsWeightVec kramkovMuKW :=
  ⟨fun i ↦ by fin_cases i <;> norm_num [kramkovMuKW],
   by rw [Fin.sum_univ_two]; norm_num [kramkovMuKW]⟩
private def kramkovMuMX : Fin 3 → Euc 2
  | 0 => pt2 (-1 / 2) (1 / 2) | 1 => pt2 (-1 / 2) (5 / 2) | 2 => pt2 (-1 / 2) (9 / 2)
private def kramkovMuMW : Fin 3 → ℝ := ![3 / 10, 2 / 5, 3 / 10]
private lemma isWeightVec_kramkovMuMW : IsWeightVec kramkovMuMW :=
  ⟨fun i ↦ by fin_cases i <;> norm_num [kramkovMuMW],
   by rw [Fin.sum_univ_three]; norm_num [kramkovMuMW]⟩
private def kramkovPiKW : Fin 2 → Fin 4 → ℝ
  | 0 => ![1 / 4, 1 / 4, 0, 0] | 1 => ![0, 0, 1 / 4, 1 / 4]
private lemma isDiscreteCoupling_kramkovPiKW :
    IsDiscreteCoupling kramkovMuKW kramkovNuW kramkovPiKW :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [kramkovPiKW],
   fun i ↦ by fin_cases i <;> (rw [Fin.sum_univ_four]; norm_num [kramkovPiKW, kramkovMuKW]),
   fun j ↦ by fin_cases j <;> (rw [Fin.sum_univ_two]; norm_num [kramkovPiKW, kramkovNuW])⟩
private def kramkovPiMW : Fin 3 → Fin 4 → ℝ
  | 0 => ![1 / 4, 1 / 20, 0, 0] | 1 => ![0, 1 / 5, 1 / 5, 0] | 2 => ![0, 0, 1 / 20, 1 / 4]
private lemma isDiscreteCoupling_kramkovPiMW :
    IsDiscreteCoupling kramkovMuMW kramkovNuW kramkovPiMW :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [kramkovPiMW],
   fun i ↦ by fin_cases i <;> (rw [Fin.sum_univ_four]; norm_num [kramkovPiMW, kramkovMuMW]),
   fun j ↦ by fin_cases j <;> (rw [Fin.sum_univ_three]; norm_num [kramkovPiMW, kramkovNuW])⟩

/-- Target measure $\nu$ in Supplement A. -/
def kramkovNu : W2Space 2 := discreteW2 kramkovNuX isWeightVec_kramkovNuW
/-- Marginal $\mu_k = \frac{1}{2}\delta_{(-3/2, 3/2)} + \frac{1}{2}\delta_{(1/2, 7/2)}$ in
Supplement A. -/
def kramkovMuK : W2Space 2 := discreteW2 kramkovMuKX isWeightVec_kramkovMuKW
/-- Competing marginal $\mu_m$ in Supplement A. -/
def kramkovMuM : W2Space 2 := discreteW2 kramkovMuMX isWeightVec_kramkovMuMW
/-- Martingale coupling $\pi_k \in \mathcal{M}(\mu_k, \nu)$ in Supplement A. -/
def kramkovPiK : Measure (Euc 2 × Euc 2) :=
  discreteCouplingMeasure kramkovMuKX kramkovNuX kramkovPiKW
/-- Martingale coupling $\pi_m \in \mathcal{M}(\mu_m, \nu)$ in Supplement A. -/
def kramkovPiM : Measure (Euc 2 × Euc 2) :=
  discreteCouplingMeasure kramkovMuMX kramkovNuX kramkovPiMW

private lemma isMartingaleCoupling_discrete {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : ι → Euc 2} {y : κ → Euc 2} {w : ι → ℝ} {v : κ → ℝ} {W : ι → κ → ℝ}
    (hw : IsWeightVec w) (hv : IsWeightVec v) (hW : IsDiscreteCoupling w v W)
    (hmart : ∀ i : ι, ∑ j : κ, W i j • y j = w i • x i)
    {μ ν : W2Space 2} (hμ : w2Measure μ = finiteProbMeasure x w)
    (hν : w2Measure ν = finiteProbMeasure y v) :
    isMartingaleCoupling (discreteCouplingMeasure x y W) μ ν := by
  rw [isMartingaleCoupling_iff, hμ, hν,
    ProbabilityTheory.isMartingaleCouplingMeasure_iff_forall_setIntegral_eq]
  have := isProbabilityMeasure_finiteProbMeasure x hw
  have := isProbabilityMeasure_finiteProbMeasure y hv
  refine ⟨isCoupling_discreteCouplingMeasure x y hW, inferInstance,
    integrable_finiteProbMeasure x w id, integrable_finiteProbMeasure y v id, fun s hs ↦ ?_⟩
  rw [← integral_indicator (hs.prod MeasurableSet.univ),
    integral_discreteCouplingMeasure x y hW.nonneg,
    ← integral_indicator hs, integral_finiteProbMeasure x hw.nonneg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxi : x i ∈ s
  · simp_rw [show ∀ j : κ,
        (s ×ˢ Set.univ).indicator (fun z : Euc 2 × Euc 2 ↦ z.2) (x i, y j) = y j
      from fun j ↦ Set.indicator_of_mem (Set.mk_mem_prod hxi (Set.mem_univ _)) _]
    rw [Set.indicator_of_mem hxi]; exact hmart i
  · simp_rw [show ∀ j : κ,
        (s ×ˢ Set.univ).indicator (fun z : Euc 2 × Euc 2 ↦ z.2) (x i, y j) = 0
      from fun j ↦ Set.indicator_of_notMem (fun hmem ↦ hxi (Set.mem_prod.mp hmem).1) _,
      smul_zero, Finset.sum_const_zero]
    rw [Set.indicator_of_notMem hxi, smul_zero]

/-- $\pi_k$ is a martingale coupling between $\mu_k$ and $\nu$ (Supplement A). -/
theorem isMartingaleCoupling_kramkovPiK :
    isMartingaleCoupling kramkovPiK kramkovMuK kramkovNu := by
  refine isMartingaleCoupling_discrete isWeightVec_kramkovMuKW isWeightVec_kramkovNuW
    isDiscreteCoupling_kramkovPiKW (fun i ↦ ?_)
    (w2Measure_discreteW2 _ _) (w2Measure_discreteW2 _ _)
  fin_cases i <;>
    (rw [Fin.sum_univ_four]; ext k; fin_cases k <;>
      norm_num [kramkovPiKW, kramkovNuX, kramkovMuKW, kramkovMuKX, pt2_smul, pt2_add, pt2])

/-- $\pi_m$ is a martingale coupling between $\mu_m$ and $\nu$ (Supplement A). -/
theorem isMartingaleCoupling_kramkovPiM :
    isMartingaleCoupling kramkovPiM kramkovMuM kramkovNu := by
  refine isMartingaleCoupling_discrete isWeightVec_kramkovMuMW isWeightVec_kramkovNuW
    isDiscreteCoupling_kramkovPiMW (fun i ↦ ?_)
    (w2Measure_discreteW2 _ _) (w2Measure_discreteW2 _ _)
  fin_cases i <;>
    (rw [Fin.sum_univ_four]; ext k; fin_cases k <;>
      norm_num [kramkovPiMW, kramkovNuX, kramkovMuMW, kramkovMuMX, pt2_smul, pt2_add, pt2])

/-- The four support pairs $(x_i, y_i)$ of $\pi_k$ in Supplement A. -/
def kramkovSupportPair : Fin 4 → Euc 2 × Euc 2
  | 0 => (pt2 (-3 / 2) (3 / 2), pt2 0 0) | 1 => (pt2 (-3 / 2) (3 / 2), pt2 (-3) 3)
  | 2 => (pt2 (1 / 2) (7 / 2), pt2 2 2) | 3 => (pt2 (1 / 2) (7 / 2), pt2 (-1) 5)

/-- **Kramkov–Xu backwards cyclic monotonicity** (Supplement A, equation `(Kram)`). -/
theorem kramkov_cyclic_monotonicity (i j : Fin 4) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * kramkovCost (kramkovSupportPair i).1 (kramkovSupportPair i).2 +
      t * kramkovCost (kramkovSupportPair j).1 (kramkovSupportPair j).2 ≤
        t * (1 - t) * kramkovCost (kramkovSupportPair i).2 (kramkovSupportPair j).2 := by
  have ht0 := ht.1; have ht1 := ht.2
  have hquad : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  fin_cases i <;> fin_cases j <;>
    (simp only [kramkovCost_apply, kramkovSupportPair, pt2]; norm_num; nlinarith)

/-- **Strict transport cost improvement of $\pi_m$ over $\pi_k$** (Supplement A):
$\int \|x - y\|^2 \, d\pi_m = \frac{41}{10} < \frac{9}{2} = \int \|x - y\|^2 \, d\pi_k$. -/
theorem kramkov_transport_cost_strict_lt :
    ∫ z : Euc 2 × Euc 2, ‖z.1 - z.2‖ ^ 2 ∂kramkovPiM <
      ∫ z : Euc 2 × Euc 2, ‖z.1 - z.2‖ ^ 2 ∂kramkovPiK := by
  rw [kramkovPiK, kramkovPiM,
    integral_discreteCouplingMeasure _ _ isDiscreteCoupling_kramkovPiKW.nonneg,
    integral_discreteCouplingMeasure _ _ isDiscreteCoupling_kramkovPiMW.nonneg,
    Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [Fin.sum_univ_four, smul_eq_mul, kramkovPiKW, kramkovPiMW, kramkovMuKX, kramkovMuMX,
    kramkovNuX, pt2_sub, norm_pt2_sq]; norm_num

/-- **Strict variance advantage of $\mu_m$ over $\mu_k$** (Supplement A):
$\mathrm{Var}(\mu_k) = 2 < \frac{12}{5} = \mathrm{Var}(\mu_m)$. -/
theorem kramkov_variance_strict_lt : w2Variance kramkovMuK < w2Variance kramkovMuM := by
  have hmeanK : w2Mean kramkovMuK = pt2 (-1 / 2) (5 / 2) := by
    rw [kramkovMuK, w2Mean_discreteW2, Fin.sum_univ_two]; ext k; fin_cases k <;>
      norm_num [kramkovMuKW, kramkovMuKX, pt2_smul, pt2_add, pt2]
  have hmeanM : w2Mean kramkovMuM = pt2 (-1 / 2) (5 / 2) := by
    rw [kramkovMuM, w2Mean_discreteW2, Fin.sum_univ_three]; ext k; fin_cases k <;>
      norm_num [kramkovMuMW, kramkovMuMX, pt2_smul, pt2_add, pt2]
  rw [kramkovMuK, w2Variance_discreteW2, ← kramkovMuK, hmeanK, Fin.sum_univ_two,
    kramkovMuM, w2Variance_discreteW2, ← kramkovMuM, hmeanM, Fin.sum_univ_three]
  simp only [kramkovMuKW, kramkovMuMW, kramkovMuKX, kramkovMuMX, pt2_sub, norm_pt2_sq]; norm_num

/-- **Suboptimality of $\mu_k$ in the self-consistent denoising problem `(2)`** (Supplement A):
for any domain $\mathcal{D}$ containing $\mu_m$, $\mu_k$ does not solve `(2)`. -/
theorem kramkovMuK_not_mem_selfConsistOptSet {D : Set (W2Space 2)}
    (hM : kramkovMuM ∈ D) : kramkovMuK ∉ selfConsistOptSet D kramkovNu := by
  intro hmem
  obtain ⟨π₀, hπ₀, hle⟩ := (mem_selfConsistOptSet_iff.mp hmem).2 kramkovMuM hM kramkovPiM
    isMartingaleCoupling_kramkovPiM
  have := martingale_coupling_cost_eq hπ₀
  have := martingale_coupling_cost_eq isMartingaleCoupling_kramkovPiK
  linarith [kramkov_transport_cost_strict_lt]

end KramkovCounterexample

end Papers.arxiv_2502_02925
