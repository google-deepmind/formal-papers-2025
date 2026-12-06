module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2510_17551.DwellSchedules
public import Papers.arxiv_2510_17551.Model

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Existence, Clarke KKT, and Unconditional Dini Stationarity for Fixed-Stop Dwell Times

Section 4.5 (`prop:polish`, `rem:kkt`) of Benjamin Marsh, *The Algorithmic Geometry of
Decompression Schedules* (`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `convexOn_runningPenalty`, `lipschitzOnWith_runningPenalty_ball`,
  `lipschitzWith_one_transitFlow`, `locallyLipschitz_psi_clampNonneg`: convexity and local
  Lipschitz estimates for stagewise penalties, transit flows, and terminal risk.
* `locallyLipschitz_dwellRisk`, `locallyLipschitz_dwellScalarCost`, `norm_le_dwellScalarCost`,
  `exists_globalMin_dwellScalarCost`: coercive global existence of optimal dwell vectors.
* `mem_convexNormalCone_nonnegOrthant_iff`, `clarkeKKT_of_isLocalMinOn_dwellScalarCost`,
  `nonneg_liminf_right_dwellScalarCost_of_isLocalMinOn`: Clarke subdifferential KKT conditions
  and unconditional lower right Dini directional stationarity at local minimizers.

## Source correspondence

* `main.tex`: Section 4.5 (`prop:polish`, `rem:kkt`).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology RealInnerProductSpace NNReal

namespace Papers.arxiv_2510_17551

private lemma runningPenalty_eq {G : Type*} (m : DecompressionModel G) (z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    m.runningPenalty z P = ∑ i : Fin m.n, m.phi i (m.normOversat i z (P i)) := rfl

private lemma tissueCoord_eq (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    tissueCoord k p0 q t =
      Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s := rfl

/-! ## Proposition `prop:polish`: Existence, Clarke KKT, and Unconditional Dini Stationarity -/

section PropPolish
variable {G : Type*} {m : DecompressionModel G} {kStops : ℕ}

/-- Convexity of `m.runningPenalty z` on `EuclideanSpace ℝ (Fin m.n)` for `0 ≤ z`. -/
theorem convexOn_runningPenalty (m : DecompressionModel G) {z : ℝ} (_hz : 0 ≤ z) :
    ConvexOn ℝ Set.univ (m.runningPenalty z) := by
  refine ⟨convex_univ, fun P _ Q _ a b ha hb hab => ?_⟩
  simp only [runningPenalty_eq, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : m.normOversat i z ((a • P + b • Q) i) ≤
      a * m.normOversat i z (P i) + b * m.normOversat i z (Q i) := by
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      (m.normOversat_convexOn i z).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  exact (m.hphi_mono i (m.normOversat_nonneg i z _)
    (add_nonneg (mul_nonneg ha (m.normOversat_nonneg i z _))
      (mul_nonneg hb (m.normOversat_nonneg i z _))) h1).trans
    ((m.hphi_convex i).2 (m.normOversat_nonneg i z _) (m.normOversat_nonneg i z _) ha hb hab)

/-- Uniform Lipschitz constant on any closed ball for `m.runningPenalty z` over `z ∈ [0, zMax]`. -/
theorem lipschitzOnWith_runningPenalty_ball (P₀ : EuclideanSpace ℝ (Fin m.n))
    {R_rad : ℝ} (hR : 0 ≤ R_rad) :
    ∃ K : ℝ≥0, ∀ z ∈ Set.Icc 0 m.zMax,
      LipschitzOnWith K (m.runningPenalty z) (Metric.closedBall P₀ R_rad) := by
  classical
  let B : ℝ := ‖P₀‖ + R_rad
  have hB : 0 ≤ B := add_nonneg (norm_nonneg _) hR
  have hphiK : ∀ i : Fin m.n, ∃ Kᵢ : ℝ≥0, LipschitzOnWith Kᵢ (m.phi i)
      (Set.Icc 0 (B / m.a i)) := fun i =>
    ((m.hphi_lip i).mono Set.Icc_subset_Ici_self).exists_lipschitzOnWith_of_compact isCompact_Icc
  choose Kᵢ hKᵢ using hphiK
  refine ⟨∑ i : Fin m.n, Kᵢ i * (m.a i)⁻¹.toNNReal,
    fun z hz => LipschitzOnWith.of_dist_le_mul fun P hP Q hQ => ?_⟩
  have hmem_ov : ∀ R ∈ Metric.closedBall P₀ R_rad, ∀ i,
      m.normOversat i z (R i) ∈ Set.Icc 0 (B / m.a i) := fun R hRmem i => by
    have hRle : R i ≤ B := (le_abs_self _).trans ((PiLp.norm_apply_le R i).trans (by
      have h1 : ‖R‖ ≤ ‖R - P₀‖ + ‖P₀‖ := by
        have htri := norm_add_le (R - P₀) P₀; rwa [sub_add_cancel] at htri
      have h2 : ‖R - P₀‖ ≤ R_rad := by simpa [Metric.mem_closedBall, dist_eq_norm] using hRmem
      linarith))
    refine ⟨m.normOversat_nonneg i z (R i), max_le (div_nonneg hB (m.ha_pos i).le) ?_⟩
    calc (R i - m.ceiling i z) / m.ceiling i z
        ≤ B / m.ceiling i z := div_le_div_of_nonneg_right (by linarith [m.ceiling_pos i hz.1])
          (m.ceiling_pos i hz.1).le
      _ ≤ B / m.a i := div_le_div_of_nonneg_left hB (m.ha_pos i) (m.a_le_ceiling i hz.1)
  rw [Real.dist_eq, runningPenalty_eq, runningPenalty_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i : Fin m.n, |m.phi i (m.normOversat i z (P i)) -
      m.phi i (m.normOversat i z (Q i))| ≤ (Kᵢ i : ℝ) * (m.a i)⁻¹ * dist P Q := fun i => by
    have h1 := (hKᵢ i).dist_le_mul _ (hmem_ov P hP i) _ (hmem_ov Q hQ i)
    rw [Real.dist_eq, Real.dist_eq] at h1
    have hc : 0 < m.ceiling i z := m.ceiling_pos i hz.1
    have h2 : |m.normOversat i z (P i) - m.normOversat i z (Q i)| ≤ (m.a i)⁻¹ * dist P Q := by
      have hmax : |m.normOversat i z (P i) - m.normOversat i z (Q i)| ≤
          |(P i - m.ceiling i z) / m.ceiling i z - (Q i - m.ceiling i z) / m.ceiling i z| :=
        (abs_max_sub_max_le_max 0 _ 0 _).trans_eq (by simp)
      refine hmax.trans ?_
      rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hc, div_eq_inv_mul]
      exact mul_le_mul (inv_anti₀ (m.ha_pos i) (m.a_le_ceiling i hz.1))
        (by simpa [Real.dist_eq, dist_eq_norm, PiLp.sub_apply] using PiLp.norm_apply_le (P - Q) i)
        (abs_nonneg _) (inv_pos.mpr (m.ha_pos i)).le
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (Kᵢ i).2).trans_eq (mul_assoc _ _ _).symm)
  refine (Finset.sum_le_sum fun i _ => hterm i).trans_eq ?_
  rw [← Finset.sum_mul]; congr 1
  simp only [NNReal.coe_sum, NNReal.coe_mul, Real.coe_toNNReal _ (inv_pos.mpr (m.ha_pos _)).le]

/-- Sum of two locally Lipschitz real-valued functions is locally Lipschitz. -/
theorem locallyLipschitz_add_real {α : Type*} [PseudoMetricSpace α] {f g : α → ℝ}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) : LocallyLipschitz (fun x => f x + g x) :=
  fun x => let ⟨Kf, Uf, hUf, hfL⟩ := hf x; let ⟨Kg, Ug, hUg, hgL⟩ := hg x
  ⟨Kf + Kg, Uf ∩ Ug, Filter.inter_mem hUf hUg, LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
    have h1 := hfL.dist_le_mul a ha.1 b hb.1; have h2 := hgL.dist_le_mul a ha.2 b hb.2
    rw [Real.dist_eq] at h1 h2 ⊢
    calc |f a + g a - (f b + g b)| ≤ |f a - f b| + |g a - g b| := by
            simpa only [sub_add_sub_comm] using abs_add_le (f a - f b) (g a - g b)
      _ ≤ ((Kf + Kg : ℝ≥0) : ℝ) * dist a b := by push_cast; linarith⟩

/-- `P ↦ seq.transitFlow r s P` is `1`-Lipschitz for `0 ≤ s`. -/
theorem lipschitzWith_one_transitFlow [MeasurableSpace G] (seq : FixedStopSequence m kStops)
    (r : Fin (kStops + 1)) {s : ℝ} (hs : 0 ≤ s) : LipschitzWith 1 (seq.transitFlow r s) := by
  refine LipschitzWith.of_dist_le_mul fun P Q => ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [PiLp.sub_apply, seq.transitFlow_apply, tissueCoord_eq,
    add_sub_add_right_eq_sub, ← mul_sub, mul_pow]
  have hexp : Real.exp (-m.rateConst i * s) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [m.rateConst_pos i]
  exact mul_le_of_le_one_left (sq_nonneg _) hexp

/-- `P ↦ m.psi (clampNonneg P)` is locally Lipschitz on `EuclideanSpace ℝ (Fin m.n)`. -/
theorem locallyLipschitz_psi_clampNonneg (m : DecompressionModel G) :
    LocallyLipschitz (fun P : EuclideanSpace ℝ (Fin m.n) => m.psi (clampNonneg P)) := by
  intro P₀
  obtain ⟨K, U, hU, hKU⟩ := m.hpsi_lip (clampNonneg_mem P₀)
  rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU with ⟨V, hV, hVU⟩
  refine ⟨K, clampNonneg ⁻¹' V,
    ((lipschitzWith_one_clampNonneg (Fin m.n)).continuous.continuousAt).preimage_mem_nhds hV,
    LipschitzOnWith.of_dist_le_mul fun P hP Q hQ => ?_⟩
  have hd := hKU (hVU ⟨hP, clampNonneg_mem P⟩) (hVU ⟨hQ, clampNonneg_mem Q⟩)
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg K), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_one, one_mul] using
    (lipschitzWith_one_clampNonneg (Fin m.n)).dist_le_mul P Q) K.2)

private lemma locallyLipschitz_holdFlow [MeasurableSpace G] (seq : FixedStopSequence m kStops)
    (j : Fin kStops) :
    LocallyLipschitz (fun p : ℝ × EuclideanSpace ℝ (Fin m.n) => seq.holdFlow j p.1 p.2) := by
  have hcoord : ∀ i : Fin m.n, ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin m.n) =>
      seq.holdInspired j + (p.2 i - seq.holdInspired j) * Real.exp (-m.rateConst i * p.1)) :=
    fun i => contDiff_const.add
      ((((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).sub contDiff_const).mul
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)))
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m.n => ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr hcoord)).locallyLipschitz

private lemma locallyLipschitz_holdRisk [MeasurableSpace G] (seq : FixedStopSequence m kStops)
    (j : Fin kStops) :
    LocallyLipschitz (fun p : ℝ × EuclideanSpace ℝ (Fin m.n) => seq.holdRisk j p.1 p.2) := by
  intro ⟨t₀, P₀⟩
  let T : ℝ := |t₀| + 1
  let K_box : Set (ℝ × EuclideanSpace ℝ (Fin m.n)) := Set.Icc (-T) T ×ˢ Metric.closedBall P₀ 1
  let F : ℝ × EuclideanSpace ℝ (Fin m.n) → ℝ :=
    fun p => m.runningPenalty (seq.zStop j) (seq.holdFlow j p.1 p.2)
  have hF_lip : LocallyLipschitz F :=
    (convexOn_runningPenalty m (seq.hzStop_nonneg j)).locallyLipschitz.comp
      (locallyLipschitz_holdFlow seq j)
  have hK_comp : IsCompact K_box := isCompact_Icc.prod (isCompact_closedBall P₀ 1)
  obtain ⟨K_F, hKF⟩ := hF_lip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK_comp
  obtain ⟨p_max, _, hp_max⟩ := hK_comp.exists_isMaxOn
    ⟨(0, P₀), ⟨by linarith [abs_nonneg t₀], by linarith [abs_nonneg t₀]⟩,
      Metric.mem_closedBall_self zero_le_one⟩ hF_lip.continuous.continuousOn
  set M_f : ℝ := F p_max
  have hMf : 0 ≤ M_f := m.runningPenalty_nonneg _ _
  refine ⟨(T * K_F + M_f).toNNReal, Metric.closedBall (t₀, P₀) 1,
    Metric.closedBall_mem_nhds (t₀, P₀) zero_lt_one,
    LipschitzOnWith.of_dist_le_mul fun ⟨t, P⟩ hp ⟨t', P'⟩ hp' => ?_⟩
  simp only [Metric.mem_closedBall, dist_eq_norm] at hp hp'
  have htp : |t - t₀| ≤ 1 := (le_max_left _ _).trans hp
  have htp' : |t' - t₀| ≤ 1 := (le_max_left _ _).trans hp'
  have ht_mem : t ∈ Set.Icc (-T) T :=
    ⟨by linarith [(abs_le.mp htp).1, neg_abs_le t₀],
      by linarith [(abs_le.mp htp).2, le_abs_self t₀]⟩
  have ht'_mem : t' ∈ Set.Icc (-T) T :=
    ⟨by linarith [(abs_le.mp htp').1, neg_abs_le t₀],
      by linarith [(abs_le.mp htp').2, le_abs_self t₀]⟩
  have hP_mem : P ∈ Metric.closedBall P₀ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact show ‖((t, P) - (t₀, P₀)).2‖ ≤ 1 from (le_max_right _ _).trans hp
  have hP'_mem : P' ∈ Metric.closedBall P₀ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact show ‖((t', P') - (t₀, P₀)).2‖ ≤ 1 from (le_max_right _ _).trans hp'
  have hint (a b : ℝ) (R : EuclideanSpace ℝ (Fin m.n)) :
      IntervalIntegrable (fun s => m.runningPenalty (seq.zStop j) (seq.holdFlow j s R))
        volume a b :=
    (seq.continuous_holdIntegrand j R).intervalIntegrable a b
  rw [Real.dist_eq, FixedStopSequence.holdRisk_def, FixedStopSequence.holdRisk_def]
  have hsplit : (∫ s in (0 : ℝ)..t, F (s, P)) - (∫ s in (0 : ℝ)..t', F (s, P')) =
      (∫ s in (0 : ℝ)..t, (F (s, P) - F (s, P'))) + ∫ s in t'..t, F (s, P') := by
    rw [intervalIntegral.integral_sub (hint 0 t P) (hint 0 t P')]
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint 0 t' P') (hint t' t P')]
  have hI1 : |∫ s in (0 : ℝ)..t, (F (s, P) - F (s, P'))| ≤ (T * (K_F : ℝ)) * ‖P - P'‖ := by
    have hnorm : ‖∫ s in (0 : ℝ)..t, (F (s, P) - F (s, P'))‖ ≤
        ((K_F : ℝ) * ‖P - P'‖) * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
        have hsT : s ∈ Set.Icc (-T) T := by
          rcases Set.mem_uIoc.mp hs with ⟨_, _⟩ | ⟨_, _⟩ <;>
            exact ⟨by linarith [ht_mem.1, ht_mem.2], by linarith [ht_mem.1, ht_mem.2]⟩
        simpa [Real.norm_eq_abs, Real.dist_eq, Prod.dist_eq, dist_eq_norm] using
          hKF.dist_le_mul (s, P) ⟨hsT, hP_mem⟩ (s, P') ⟨hsT, hP'_mem⟩
    rw [Real.norm_eq_abs, sub_zero] at hnorm
    have hmul := mul_le_mul_of_nonneg_left (abs_le.mpr ht_mem)
      (mul_nonneg K_F.2 (norm_nonneg (P - P')))
    rw [show (T * (K_F : ℝ)) * ‖P - P'‖ = (K_F : ℝ) * ‖P - P'‖ * T by ring]
    exact hnorm.trans hmul
  have hI2 : |∫ s in t'..t, F (s, P')| ≤ M_f * |t - t'| := by
    have hnorm : ‖∫ s in t'..t, F (s, P')‖ ≤ M_f * |t - t'| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
        have hsT : s ∈ Set.Icc (-T) T := by
          rcases Set.mem_uIoc.mp hs with ⟨_, _⟩ | ⟨_, _⟩ <;>
            exact ⟨by linarith [ht_mem.1, ht'_mem.1], by linarith [ht_mem.2, ht'_mem.2]⟩
        rw [Real.norm_of_nonneg (m.runningPenalty_nonneg _ _)]; exact hp_max ⟨hsT, hP'_mem⟩
    simpa [Real.norm_eq_abs] using hnorm
  have hdist_prod : |t - t'| ≤ dist (t, P) (t', P') ∧ ‖P - P'‖ ≤ dist (t, P) (t', P') := by
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]; exact ⟨le_max_left _ _, le_max_right _ _⟩
  rw [show ((T * (K_F : ℝ) + M_f).toNNReal : ℝ) = T * (K_F : ℝ) + M_f from
    Real.coe_toNNReal _ (by positivity)]
  change |(∫ s in (0 : ℝ)..t, F (s, P)) - (∫ s in (0 : ℝ)..t', F (s, P'))| ≤ _
  rw [hsplit]
  calc |(∫ s in (0 : ℝ)..t, (F (s, P) - F (s, P'))) + ∫ s in t'..t, F (s, P')|
      ≤ |∫ s in (0 : ℝ)..t, (F (s, P) - F (s, P'))| + |∫ s in t'..t, F (s, P')| := abs_add_le _ _
    _ ≤ (T * (K_F : ℝ)) * dist (t, P) (t', P') + M_f * dist (t, P) (t', P') :=
        add_le_add (hI1.trans (mul_le_mul_of_nonneg_left hdist_prod.2 (by positivity)))
          (hI2.trans (mul_le_mul_of_nonneg_left hdist_prod.1 hMf))
    _ = (T * (K_F : ℝ) + M_f) * dist (t, P) (t', P') := by ring

/-- Explicit characterization of the convex normal cone to `ODE.nonnegOrthant (Fin kStops)`. -/
theorem mem_convexNormalCone_nonnegOrthant_iff {τ v : EuclideanSpace ℝ (Fin kStops)}
    (hτ : τ ∈ ODE.nonnegOrthant (Fin kStops)) :
    v ∈ VariationalAnalysis.convexNormalCone (ODE.nonnegOrthant (Fin kStops)) τ ↔
      ∀ j : Fin kStops, v j ≤ 0 ∧ (0 < τ j → v j = 0) := by
  classical
  rw [VariationalAnalysis.mem_convexNormalCone_iff, and_iff_right hτ]
  have hle_fn : ∀ (hv : ∀ y ∈ ODE.nonnegOrthant (Fin kStops), inner ℝ v (y - τ) ≤ 0)
      (j : Fin kStops), v j ≤ 0 := fun hv j => by
    have h1 := hv (τ + EuclideanSpace.single j (1 : ℝ)) fun i => by
      by_cases hij : i = j
      · subst hij; simp; linarith [hτ i]
      · simp [hij, hτ i]
    rw [add_sub_cancel_left] at h1
    simpa [EuclideanSpace.inner_single_right] using h1
  refine ⟨fun hv j => ⟨hle_fn hv j, fun hpos => ?_⟩, fun h y hy => ?_⟩
  · have h1 := hv (τ - (τ j / 2) • EuclideanSpace.single j (1 : ℝ)) fun i => by
      by_cases hij : i = j
      · subst hij; simp; linarith
      · simp [hij, hτ i]
    rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right] at h1
    simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul] at h1
    linarith [hle_fn hv j, show 0 ≤ v j from by nlinarith]
  · rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun j _ => ?_
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    rcases lt_or_eq_of_le (hτ j) with hpos | hzero
    · rw [(h j).2 hpos]; simp
    · rw [← hzero, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos (hy j) (h j).1

/-- Approaching `τStar` along `+e_j` from `(0, ∞)` stays inside `ODE.nonnegOrthant`. -/
theorem tendsto_add_single_nhdsWithin (τStar : EuclideanSpace ℝ (Fin kStops))
    (hτ : τStar ∈ ODE.nonnegOrthant (Fin kStops)) (j : Fin kStops) :
    Filter.Tendsto (fun h : ℝ => τStar + h • EuclideanSpace.single j (1 : ℝ))
      (𝓝[>] 0) (𝓝[ODE.nonnegOrthant (Fin kStops)] τStar) := by
  classical
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun h : ℝ => τStar + h • EuclideanSpace.single j (1 : ℝ)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul, add_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) i
    by_cases hij : i = j
    · subst hij; simp; linarith [hτ i]
    · simp [hij, hτ i]

section LipschitzSeq
variable [MeasurableSpace G] [Finite G] [MeasurableSingletonClass G]

private lemma locallyLipschitz_transitRisk (seq : FixedStopSequence m kStops)
    (r : Fin (kStops + 1)) : LocallyLipschitz (seq.transitRisk r) := by
  intro P₀
  obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, ⟨le_rfl, seq.transitDur_nonneg r⟩⟩
    (continuous_norm.comp_continuousOn (seq.continuousOn_transitFlow r P₀))
  obtain ⟨K, hK⟩ := lipschitzOnWith_runningPenalty_ball (m := m) (0 : EuclideanSpace ℝ (Fin m.n))
    (by positivity : 0 ≤ ‖seq.transitFlow r s_max P₀‖ + 1)
  refine ⟨K * (seq.transitDur r).toNNReal, Metric.closedBall P₀ 1,
    Metric.closedBall_mem_nhds P₀ zero_lt_one, LipschitzOnWith.of_dist_le_mul fun P hP Q hQ => ?_⟩
  rw [Real.dist_eq, FixedStopSequence.transitRisk_def, FixedStopSequence.transitRisk_def,
    ← intervalIntegral.integral_sub (seq.transitIntegrand_intervalIntegrable r P)
      (seq.transitIntegrand_intervalIntegrable r Q)]
  have hle : ‖∫ s in (0 : ℝ)..seq.transitDur r,
      (m.runningPenalty (seq.transitDepth r s) (seq.transitFlow r s P) -
       m.runningPenalty (seq.transitDepth r s) (seq.transitFlow r s Q))‖ ≤
      ((K : ℝ) * ‖P - Q‖) * |seq.transitDur r - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Set.uIoc_of_le (seq.transitDur_nonneg r)] at hs
    have hsm : s ∈ Set.Icc 0 (seq.transitDur r) := ⟨hs.1.le, hs.2⟩
    have hmem : ∀ R ∈ Metric.closedBall P₀ 1,
        seq.transitFlow r s R ∈ Metric.closedBall 0 (‖seq.transitFlow r s_max P₀‖ + 1) :=
      fun R hR => by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hfl := (lipschitzWith_one_transitFlow seq r hsm.1).dist_le_mul R P₀
        simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hfl
        have hR' : ‖R - P₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hR
        have htri := norm_add_le (seq.transitFlow r s R - seq.transitFlow r s P₀)
          (seq.transitFlow r s P₀)
        rw [sub_add_cancel] at htri
        have hmax : ‖seq.transitFlow r s P₀‖ ≤ ‖seq.transitFlow r s_max P₀‖ := hs_max hsm
        linarith [htri, hmax]
    have hpen := (hK _ (seq.transitDepth_mem_zMax hsm)).dist_le_mul _ (hmem P hP) _ (hmem Q hQ)
    have hfl := (lipschitzWith_one_transitFlow seq r hsm.1).dist_le_mul P Q
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hpen hfl
    exact hpen.trans (mul_le_mul_of_nonneg_left hfl K.2)
  rw [sub_zero, abs_of_nonneg (seq.transitDur_nonneg r)] at hle
  rw [Real.norm_eq_abs] at hle
  calc |∫ s in (0 : ℝ)..seq.transitDur r,
        (m.runningPenalty (seq.transitDepth r s) (seq.transitFlow r s P) -
         m.runningPenalty (seq.transitDepth r s) (seq.transitFlow r s Q))|
      ≤ (K : ℝ) * ‖P - Q‖ * seq.transitDur r := hle
    _ = ↑(K * (seq.transitDur r).toNNReal) * dist P Q := by
        rw [NNReal.coe_mul, Real.coe_toNNReal _ (seq.transitDur_nonneg r), dist_eq_norm]; ring

private lemma locallyLipschitz_transitSuffixRisk_prod (seq : FixedStopSequence m kStops) :
    ∀ d r, r + d = kStops + 1 →
      LocallyLipschitz (fun p : EuclideanSpace ℝ (Fin kStops) × EuclideanSpace ℝ (Fin m.n) =>
        transitSuffixRisk seq p.1 r p.2) := by
  let fstL : LocallyLipschitz
      (Prod.fst : EuclideanSpace ℝ (Fin kStops) × EuclideanSpace ℝ (Fin m.n) → _) :=
    (ContinuousLinearMap.fst ℝ
      (EuclideanSpace ℝ (Fin kStops)) (EuclideanSpace ℝ (Fin m.n))).lipschitzWith.locallyLipschitz
  let sndL : LocallyLipschitz
      (Prod.snd : EuclideanSpace ℝ (Fin kStops) × EuclideanSpace ℝ (Fin m.n) → _) :=
    (ContinuousLinearMap.snd ℝ
      (EuclideanSpace ℝ (Fin kStops)) (EuclideanSpace ℝ (Fin m.n))).lipschitzWith.locallyLipschitz
  intro d; induction d with
  | zero =>
    intro r hdr
    rw [show (fun p : EuclideanSpace ℝ (Fin kStops) × EuclideanSpace ℝ (Fin m.n) =>
        transitSuffixRisk seq p.1 r p.2) = fun _ => (0 : ℝ) from
      funext fun p => transitSuffixRisk_gt seq p.1 (by omega) p.2]
    exact (LipschitzWith.const 0).locallyLipschitz
  | succ d ih =>
    intro r hdr
    rcases lt_trichotomy r kStops with hrk | hr_eq | hrk
    · let j : Fin kStops := ⟨r, hrk⟩
      have hxHold : LocallyLipschitz (fun p : EuclideanSpace ℝ (Fin kStops) ×
          EuclideanSpace ℝ (Fin m.n) => seq.transitExit j.castSucc p.2) :=
        (lipschitzWith_one_transitFlow seq j.castSucc
          (seq.transitDur_nonneg j.castSucc)).locallyLipschitz.comp sndL
      have hτj : LocallyLipschitz (fun p : EuclideanSpace ℝ (Fin kStops) ×
          EuclideanSpace ℝ (Fin m.n) => p.1 j) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).lipschitzWith.locallyLipschitz.comp fstL
      have hyHold := (locallyLipschitz_holdFlow seq j).comp (hτj.prodMk hxHold)
      have h1 := (locallyLipschitz_transitRisk seq j.castSucc).comp sndL
      have h2 := (locallyLipschitz_holdRisk seq j).comp (hτj.prodMk hxHold)
      have h3 := (ih (r + 1) (by omega)).comp (fstL.prodMk hyHold)
      rw [show (fun p : EuclideanSpace ℝ (Fin kStops) × EuclideanSpace ℝ (Fin m.n) =>
          transitSuffixRisk seq p.1 r p.2) = fun p =>
          (seq.transitRisk j.castSucc p.2 +
            seq.holdRisk j (p.1 j) (seq.transitExit j.castSucc p.2)) +
            transitSuffixRisk seq p.1 (r + 1)
              (seq.holdFlow j (p.1 j) (seq.transitExit j.castSucc p.2)) from
        funext fun p => transitSuffixRisk_lt seq p.1 hrk p.2]
      exact locallyLipschitz_add_real (locallyLipschitz_add_real h1 h2) h3
    · rw [hr_eq]
      let rFin : Fin (kStops + 1) := ⟨kStops, Nat.lt_succ_self kStops⟩
      have h1 := (locallyLipschitz_transitRisk seq rFin).comp sndL
      have h2 := (locallyLipschitz_psi_clampNonneg m).comp
        ((lipschitzWith_one_transitFlow seq rFin
          (seq.transitDur_nonneg rFin)).locallyLipschitz.comp sndL)
      rw [show (fun p : EuclideanSpace ℝ (Fin kStops) × EuclideanSpace ℝ (Fin m.n) =>
          transitSuffixRisk seq p.1 kStops p.2) = fun p =>
          seq.transitRisk rFin p.2 + m.psi (clampNonneg (seq.transitExit rFin p.2)) from
        funext fun p => transitSuffixRisk_eq seq p.1 p.2]
      exact locallyLipschitz_add_real h1 h2
    · rw [show (fun p : EuclideanSpace ℝ (Fin kStops) × EuclideanSpace ℝ (Fin m.n) =>
          transitSuffixRisk seq p.1 r p.2) = fun _ => (0 : ℝ) from
        funext fun p => transitSuffixRisk_gt seq p.1 hrk p.2]
      exact (LipschitzWith.const 0).locallyLipschitz

/-- `dwellRisk seq` is locally Lipschitz on `EuclideanSpace ℝ (Fin kStops)` (`prop:polish`). -/
theorem locallyLipschitz_dwellRisk (seq : FixedStopSequence m kStops) :
    LocallyLipschitz (dwellRisk seq) :=
  (locallyLipschitz_transitSuffixRisk_prod seq (kStops + 1) 0 (by omega)).comp
    (LocallyLipschitz.id.prodMk (LipschitzWith.const m.pInit).locallyLipschitz)

/-- `dwellScalarCost seq lam` is locally Lipschitz on `EuclideanSpace ℝ (Fin kStops)`
(`prop:polish`). -/
theorem locallyLipschitz_dwellScalarCost (seq : FixedStopSequence m kStops) (lam : ℝ) :
    LocallyLipschitz (dwellScalarCost seq lam) := by
  have hsum : LipschitzWith (kStops : ℝ≥0) (fun τ : EuclideanSpace ℝ (Fin kStops) =>
      ∑ j : Fin kStops, τ j) := by
    refine LipschitzWith.of_dist_le_mul fun τ₁ τ₂ => ?_
    rw [Real.dist_eq, ← Finset.sum_sub_distrib, dist_eq_norm]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => PiLp.norm_apply_le (τ₁ - τ₂) j)).trans_eq
      (by simp [Finset.sum_const])
  have hmul : LocallyLipschitz (fun y : ℝ => lam * y) :=
    (LipschitzWith.of_dist_le_mul (K := ‖lam‖₊) fun a b => by
      simp [Real.dist_eq, ← mul_sub, abs_mul]).locallyLipschitz
  exact locallyLipschitz_add_real (locallyLipschitz_add_real hsum.locallyLipschitz
    (LipschitzWith.const seq.fixedTransitTime).locallyLipschitz)
    (hmul.comp (locallyLipschitz_dwellRisk seq))

end LipschitzSeq

/-- Coercive lower bound `‖τ‖ ≤ dwellScalarCost seq lam τ` on `ODE.nonnegOrthant (Fin kStops)`
for `0 ≤ lam` (`prop:polish`). -/
theorem norm_le_dwellScalarCost [MeasurableSpace G] (seq : FixedStopSequence m kStops) {lam : ℝ}
    (hlam : 0 ≤ lam) {τ : EuclideanSpace ℝ (Fin kStops)} (hτ : τ ∈ ODE.nonnegOrthant (Fin kStops)) :
    ‖τ‖ ≤ dwellScalarCost seq lam τ := by
  have hnorm_sum : ‖τ‖ ≤ ∑ j : Fin kStops, τ j := by
    rw [← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun j _ => hτ j),
      EuclideanSpace.real_norm_sq_eq]
    simpa only [sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (f := fun j => τ j) fun j _ => hτ j
  linarith [mul_nonneg hlam (dwellRisk_nonneg seq hτ), seq.fixedTransitTime_nonneg,
    dwellScalarCost_def seq lam τ]

section MinKKT
variable [MeasurableSpace G] [Finite G] [MeasurableSingletonClass G]

/-- Existence of a global minimizer of `dwellScalarCost seq lam` over
`ODE.nonnegOrthant (Fin kStops)` when `0 ≤ lam` (`prop:polish`). -/
theorem exists_globalMin_dwellScalarCost (seq : FixedStopSequence m kStops) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ∃ τStar ∈ ODE.nonnegOrthant (Fin kStops),
      IsMinOn (dwellScalarCost seq lam) (ODE.nonnegOrthant (Fin kStops)) τStar := by
  let S := ODE.nonnegOrthant (Fin kStops)
  let R₀ : ℝ := dwellScalarCost seq lam 0
  let K₀ : Set (EuclideanSpace ℝ (Fin kStops)) := S ∩ Metric.closedBall 0 R₀
  have hK₀_comp : IsCompact K₀ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin kStops)) R₀).of_isClosed_subset
      ((ODE.isClosed_nonnegOrthant (Fin kStops)).inter Metric.isClosed_closedBall)
      Set.inter_subset_right
  have h0S : (0 : EuclideanSpace ℝ (Fin kStops)) ∈ S := ODE.zero_mem_nonnegOrthant (Fin kStops)
  have h0R : 0 ≤ R₀ := (norm_zero : ‖(0 : EuclideanSpace ℝ (Fin kStops))‖ = 0) ▸
    norm_le_dwellScalarCost seq hlam h0S
  obtain ⟨τStar, hτK, hτmin⟩ := hK₀_comp.exists_isMinOn ⟨0, h0S, Metric.mem_closedBall_self h0R⟩
    (locallyLipschitz_dwellScalarCost seq lam).continuous.continuousOn
  refine ⟨τStar, hτK.1, fun τ hτ => ?_⟩
  by_cases hball : τ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin kStops)) R₀
  · exact hτmin ⟨hτ, hball⟩
  · have hlt : R₀ < ‖τ‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hball
    exact (hτmin ⟨h0S, Metric.mem_closedBall_self h0R⟩).trans
      (hlt.le.trans (norm_le_dwellScalarCost seq hlam hτ))

/-- Clarke KKT necessary optimality conditions (vector and coordinate forms) for any local
minimizer of `dwellScalarCost seq lam` over `ODE.nonnegOrthant (Fin kStops)` (`prop:polish`). -/
theorem clarkeKKT_of_isLocalMinOn_dwellScalarCost (seq : FixedStopSequence m kStops) (lam : ℝ)
    {τStar : EuclideanSpace ℝ (Fin kStops)} (hτ : τStar ∈ ODE.nonnegOrthant (Fin kStops))
    (hmin : IsLocalMinOn (dwellScalarCost seq lam) (ODE.nonnegOrthant (Fin kStops)) τStar) :
    ∃ ξ ∈ VariationalAnalysis.clarkeGradSubdiff (dwellRisk seq) τStar,
      -(WithLp.toLp 2 (fun _ : Fin kStops => (1 : ℝ)) + lam • ξ) ∈
        VariationalAnalysis.clarkeNormalCone (ODE.nonnegOrthant (Fin kStops)) τStar ∧
      (∀ j : Fin kStops, 0 < τStar j → 1 + lam * ξ j = 0) ∧
      (∀ j : Fin kStops, τStar j = 0 → 0 ≤ 1 + lam * ξ j) := by
  have hlip_cost := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp
    (locallyLipschitz_dwellScalarCost seq lam) τStar
  have hlip_risk := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp
    (locallyLipschitz_dwellRisk seq) τStar
  have h0 := VariationalAnalysis.zero_mem_clarkeGradSubdiff_add_convexNormalCone_of_isLocalMinOn
    (ODE.convex_nonnegOrthant (Fin kStops)) hτ hlip_cost hmin
  let onesVec : EuclideanSpace ℝ (Fin kStops) := WithLp.toLp 2 fun _ => 1
  let linFn : EuclideanSpace ℝ (Fin kStops) → ℝ := fun τ => (∑ j, τ j) + seq.fixedTransitTime
  have hlin_strict : HasStrictFDerivAt linFn (innerSL ℝ onesVec) τStar := by
    have hL : HasStrictFDerivAt (fun τ : EuclideanSpace ℝ (Fin kStops) =>
        inner ℝ onesVec τ + seq.fixedTransitTime) (innerSL ℝ onesVec) τStar := by
      simpa using ((innerSL ℝ onesVec).hasStrictFDerivAt).add_const seq.fixedTransitTime
    convert hL using 1; ext τ; simp [linFn, PiLp.inner_apply, onesVec]
  have hdecomp : dwellScalarCost seq lam = (lam • dwellRisk seq) + linFn := by
    ext τ; simp [dwellScalarCost_def, linFn, add_comm, add_left_comm]
  rw [hdecomp, VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hlin_strict,
    VariationalAnalysis.clarkeGradSubdiff_smul hlip_risk lam] at h0
  obtain ⟨u, hu, n, hn, hun⟩ := Set.mem_add.mp h0
  obtain ⟨g, ⟨ξ, hξ, rfl⟩, w, hw_sing, rfl⟩ := Set.mem_add.mp hu
  rw [Set.mem_singleton_iff] at hw_sing; subst hw_sing
  rw [show n = -(onesVec + lam • ξ) from by
    rw [add_comm (lam • ξ) onesVec] at hun; exact eq_neg_of_add_eq_zero_right hun] at hn
  have hcoord := (mem_convexNormalCone_nonnegOrthant_iff hτ).mp hn
  have hclarke := (VariationalAnalysis.clarkeNormalCone_eq_convexNormalCone
    (ODE.convex_nonnegOrthant (Fin kStops)) hτ).symm ▸ hn
  refine ⟨ξ, hξ, hclarke, fun j hj => ?_, fun j _ => ?_⟩
  · simpa only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec,
      neg_eq_zero] using (hcoord j).2 hj
  · simpa only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec,
      neg_nonpos] using (hcoord j).1

/-- Unconditional lower right Dini directional derivative stationarity at any local minimizer
of `dwellScalarCost seq lam` over `ODE.nonnegOrthant (Fin kStops)` (`prop:polish` repair). -/
theorem nonneg_liminf_right_dwellScalarCost_of_isLocalMinOn (seq : FixedStopSequence m kStops)
    (lam : ℝ) {τStar : EuclideanSpace ℝ (Fin kStops)} (hτ : τStar ∈ ODE.nonnegOrthant (Fin kStops))
    (hmin : IsLocalMinOn (dwellScalarCost seq lam) (ODE.nonnegOrthant (Fin kStops)) τStar)
    (j : Fin kStops) :
    0 ≤ Filter.liminf (fun h : ℝ =>
      (dwellScalarCost seq lam (τStar + h • EuclideanSpace.single j (1 : ℝ)) -
        dwellScalarCost seq lam τStar) / h) (𝓝[>] 0) := by
  classical
  have hpath := tendsto_add_single_nhdsWithin τStar hτ j
  have hq_nonneg : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤
      (dwellScalarCost seq lam (τStar + h • EuclideanSpace.single j (1 : ℝ)) -
        dwellScalarCost seq lam τStar) / h := by
    filter_upwards [hpath.eventually hmin, self_mem_nhdsWithin] with h hm (hh : 0 < h)
    exact div_nonneg (sub_nonneg.mpr hm) hh.le
  obtain ⟨K, U, hU, hKU⟩ := locallyLipschitz_dwellScalarCost seq lam τStar
  have hnorm_single : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
    have hsq : ‖EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    nlinarith [norm_nonneg (EuclideanSpace.single j (1 : ℝ))]
  have hq_bddAbove : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (fun h : ℝ =>
      (dwellScalarCost seq lam (τStar + h • EuclideanSpace.single j (1 : ℝ)) -
        dwellScalarCost seq lam τStar) / h) := by
    refine ⟨K, eventually_map.mpr ?_⟩
    filter_upwards [(hpath.mono_right nhdsWithin_le_nhds).eventually hU, self_mem_nhdsWithin] with
      h h1 (hh : 0 < h)
    have hd := hKU.dist_le_mul _ h1 _ (mem_of_mem_nhds hU)
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le,
      hnorm_single, mul_one] at hd
    exact (div_le_iff₀ hh).mpr ((le_abs_self _).trans hd)
  exact Filter.le_liminf_of_le hq_bddAbove.isCoboundedUnder_ge hq_nonneg

end MinKKT

end PropPolish

end Papers.arxiv_2510_17551
