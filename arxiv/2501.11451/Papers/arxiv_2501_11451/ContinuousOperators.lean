module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, "A Novel Interpretation of
   the Radon Transform's Ray- and Pixel-Driven Discretizations under Balanced Resolutions",
   arXiv:2501.11451 (v1), https://arxiv.org/abs/2501.11451, DOI:
   https://doi.org/10.1007/978-3-031-92366-1_11. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11451.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous Radon Transform, Backprojection, and Dense Subspaces

This module constructs the bounded linear Radon transform
$\mathcal{R} : L^2(\Omega) \to L^2(\mathcal{S})$ and continuous backprojection
$\mathcal{R}^* : L^2(\mathcal{S}) \to L^2(\Omega)$ of Richard Huber's
*A Novel Interpretation of the Radon Transform's Ray- and Pixel-Driven Discretizations under
Balanced Resolutions* (`arXiv:2501.11451v1`), Section 1 (eqs. (1)–(3)), proves their exact
Hilbert-space adjoint identity $\mathcal{R}^* = \mathcal{R}^\dagger$, and establishes $L^2$-density
of compactly supported continuous functions on $\Omega$ and $\mathcal{S}$.

## Main declarations

- `eLpNorm_radonFun_le`, `aestronglyMeasurable_radonFun`, `memLp_radonFun`, `ae_radonFun_congr`,
  `radonCLM`, `radonCLM_def`, `coeFn_radonCLM`, `norm_radonCLM_le`:
  $L^2(\Omega) \to L^2(\mathcal{S})$ continuity and operator norm bound $\|\mathcal{R}\| \le
  \sqrt{2\pi}$.
- `eLpNorm_backprojFun_le`, `aestronglyMeasurable_backprojFun`, `memLp_backprojFun`,
  `ae_backprojFun_congr`, `backprojCLM`, `backprojCLM_def`, `coeFn_backprojCLM`,
  `norm_backprojCLM_le`: $L^2(\mathcal{S}) \to L^2(\Omega)$ continuity and operator norm bound
  $\|\mathcal{R}^*\| \le \sqrt{2\pi}$.
- `inner_radonCLM_eq_inner_backprojCLM`, `backprojCLM_eq_adjoint`: exact Hilbert-space adjoint
  identity $\langle \mathcal{R} f, g \rangle_{L^2(\mathcal{S})} =
  \langle f, \mathcal{R}^* g \rangle_{L^2(\Omega)}$ and $\mathcal{R}^* = \mathcal{R}^\dagger$.
- `diskCcSet`, `sinoCcSet`, `dense_diskCcSet`, `dense_sinoCcSet`: $L^2$-density of continuous
  functions compactly supported strictly inside $\Omega$ and $\mathcal{S}$.
-/

public section

namespace Papers.arxiv_2501_11451

open MeasureTheory Set Filter
open scoped Real ENNReal NNReal InnerProductSpace Topology BoundedContinuousFunction

/-! ### Geometric frame, measure, and $L^2$ helpers -/

private lemma planarFrameEquiv_unitCircleMap_apply (φ s t : ℝ) :
    planarFrameEquiv (unitCircleMap φ) (s, t) = s • unitDir φ + t • unitPerp φ := by
  have hω : ‖(unitCircleMap φ).1‖ = 1 := by simp
  change orthogonalSliceMeasurableEquiv (unitCircleMap φ).1 hω
      (s, (orthogonalHyperplaneEquivReal (unitCircleMap φ).1 hω) t) = _
  rw [orthogonalSliceMeasurableEquiv_apply, orthogonalHyperplaneEquivReal_apply,
    unitPerp_def, unitDir_def]

private lemma inner_planarFrameEquiv_unitDir (φ : ℝ) (q : ℝ × ℝ) :
    ⟪planarFrameEquiv (unitCircleMap φ) q, unitDir φ⟫_ℝ = q.1 := by
  rw [planarFrameEquiv_unitCircleMap_apply φ q.1 q.2, inner_add_left, inner_smul_left,
    inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    norm_unitDir, one_pow, mul_one, unitPerp_def, unitDir_def, inner_perpUnit2_left,
    mul_zero, add_zero]

private lemma norm_sq_planarFrame (φ s t : ℝ) :
    ‖s • unitDir φ + t • unitPerp φ‖ ^ 2 = s ^ 2 + t ^ 2 := by
  rw [norm_add_sq_real, inner_smul_left, inner_smul_right, unitPerp_def, unitDir_def,
    inner_perpUnit2_right, norm_smul, norm_smul, norm_perpUnit2,
    mem_sphere_zero_iff_norm.mp (unitCircleMap φ).2, RCLike.conj_to_real, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
  ring

private lemma mem_ball_planarFrame_iff (φ : ℝ) {s : ℝ} (hs : |s| ≤ 1) (t : ℝ) :
    s • unitDir φ + t • unitPerp φ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
      t ∈ Ioo (-Real.sqrt (1 - s ^ 2)) (Real.sqrt (1 - s ^ 2)) := by
  have hnn : 0 ≤ 1 - s ^ 2 := by nlinarith [abs_le.mp hs]
  rw [Metric.mem_ball, dist_zero_right, mem_Ioo, ← abs_lt]
  have hsq_norm : ‖s • unitDir φ + t • unitPerp φ‖ < 1 ↔ s ^ 2 + t ^ 2 < 1 := by
    have hn := norm_sq_planarFrame φ s t
    exact ⟨fun h ↦ by nlinarith [norm_nonneg (s • unitDir φ + t • unitPerp φ)],
      fun h ↦ by nlinarith [norm_nonneg (s • unitDir φ + t • unitPerp φ)]⟩
  rw [hsq_norm]
  refine ⟨fun h ↦ Real.sqrt_sq_eq_abs t ▸ Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith), fun h ↦ ?_⟩
  have hsq := sq_lt_sq.mpr (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)] :
    |t| < |Real.sqrt (1 - s ^ 2)|)
  rw [Real.sq_sqrt hnn] at hsq
  linarith

private lemma continuous_unitDir : Continuous unitDir := by
  rw [show unitDir = Subtype.val ∘ unitCircleMap from funext unitDir_def]
  exact continuous_subtype_val.comp continuous_unitCircleMap

private lemma continuous_unitPerp : Continuous unitPerp := by
  rw [show unitPerp = perpUnit2 ∘ unitDir from funext unitPerp_def]
  exact continuous_perpUnit2.comp continuous_unitDir

private lemma measurable_planarSlice :
    Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2 • unitDir q.1.1 + q.2 • unitPerp q.1.1) :=
  ((continuous_fst.snd.smul (continuous_unitDir.comp continuous_fst.fst)).add
    (continuous_snd.smul (continuous_unitPerp.comp continuous_fst.fst))).measurable

private lemma continuous_angleInnerMap :
    Continuous (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (q.2, ⟪q.1, unitDir q.2⟫_ℝ)) :=
  continuous_snd.prodMk (continuous_fst.inner (continuous_unitDir.comp continuous_snd))

private lemma inner_unitDir_mem_Ioo_of_mem_ball {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (φ : ℝ) :
    ⟪x, unitDir φ⟫_ℝ ∈ Ioo (-1 : ℝ) 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  exact mem_Ioo.mpr (abs_lt.mp ((abs_inner_unitDir_le_norm x φ).trans_lt hx))

private lemma holderConjugate_two : Real.HolderConjugate (2 : ℝ) 2 :=
  Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩

private lemma ofReal_pi_mul_two : ENNReal.ofReal Real.pi * 2 = ENNReal.ofReal (2 * Real.pi) := by
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul Real.pi_pos.le, mul_comm]

private lemma rpow_inv_two_le_sqrt_two_pi_mul {A B : ℝ≥0∞}
    (h : A ≤ ENNReal.ofReal (2 * Real.pi) * B) :
    A ^ (2 : ℝ)⁻¹ ≤ ENNReal.ofReal (Real.sqrt (2 * Real.pi)) * B ^ (2 : ℝ)⁻¹ := by
  calc A ^ (2 : ℝ)⁻¹
      ≤ (ENNReal.ofReal (2 * Real.pi) * B) ^ (2 : ℝ)⁻¹ := ENNReal.rpow_le_rpow h (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt (2 * Real.pi)) * B ^ (2 : ℝ)⁻¹ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← one_div, ← Real.sqrt_eq_rpow]

private lemma norm_toLp_le_of_eLpNorm_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : Lp ℝ 2 μ} {g : β → ℝ} (hg : MemLp g 2 ν)
    {C : ℝ} (hC : 0 ≤ C) (hle : eLpNorm g 2 ν ≤ ENNReal.ofReal C * eLpNorm f 2 μ) :
    ‖hg.toLp g‖ ≤ C * ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hg.coeFn_toLp]
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_ne_top) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at htoReal

private lemma lintegral_sq_enorm_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
  have h := hf.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    ENNReal.toReal_ofNat, one_div] at h
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
  exact lt_irrefl ⊤ h

private lemma ae_lt_top_of_lintegral_sq_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ≥0∞} (hF : Measurable F) (hfin : ∫⁻ x, F x ^ (2 : ℝ) ∂μ < ⊤) :
    ∀ᵐ x ∂μ, F x < ⊤ := by
  refine (ae_lt_top (hF.pow_const (2 : ℝ)) hfin.ne).mono fun x hx ↦ ?_
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hx
  exact lt_irrefl ⊤ hx

private lemma lintegral_ball_slice_le (φ s : ℝ) :
    (∫⁻ t : ℝ, (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
      (fun _ ↦ (1 : ℝ≥0∞)) (s • unitDir φ + t • unitPerp φ)) ≤ 2 := by
  by_cases hs : |s| ≤ 1
  · have heq : (fun t : ℝ ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (s • unitDir φ + t • unitPerp φ)) =
        (Ioo (-Real.sqrt (1 - s ^ 2)) (Real.sqrt (1 - s ^ 2))).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext t
      by_cases ht : t ∈ Ioo (-Real.sqrt (1 - s ^ 2)) (Real.sqrt (1 - s ^ 2))
      · rw [indicator_of_mem ((mem_ball_planarFrame_iff φ hs t).mpr ht), indicator_of_mem ht]
      · rw [indicator_of_notMem (mt (mem_ball_planarFrame_iff φ hs t).mp ht),
          indicator_of_notMem ht]
    rw [heq, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo, one_mul]
    have hL : Real.sqrt (1 - s ^ 2) - -Real.sqrt (1 - s ^ 2) ≤ 2 := by
      have h1 : Real.sqrt (1 - s ^ 2) ≤ 1 := by
        simpa using Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s] : 1 - s ^ 2 ≤ 1)
      linarith
    simpa using ENNReal.ofReal_le_ofReal hL
  · have heq : (fun t : ℝ ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (s • unitDir φ + t • unitPerp φ)) = fun _ ↦ 0 := by
      ext t
      refine indicator_of_notMem (fun hm ↦ hs ?_) _
      rw [Metric.mem_ball, dist_zero_right] at hm
      have hnsq := norm_sq_planarFrame φ s t
      have hs_sq : s ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (s • unitDir φ + t • unitPerp φ), sq_nonneg t]
      exact (sq_le_one_iff_abs_le_one s).mp hs_sq
    simp [heq]

private lemma lintegral_ball_indicator_mul_slice_le (φ : ℝ) {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ x : EuclideanSpace ℝ (Fin 2),
      (Metric.ball 0 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x * H ⟪x, unitDir φ⟫_ℝ) ≤
      2 * ∫⁻ s : ℝ, H s := by
  rw [← (measurePreserving_planarFrameEquiv (unitCircleMap φ)).lintegral_comp_emb
    (planarFrameEquiv (unitCircleMap φ)).measurableEmbedding
    (fun x ↦ (Metric.ball 0 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x * H ⟪x, unitDir φ⟫_ℝ)]
  simp_rw [inner_planarFrameEquiv_unitDir, planarFrameEquiv_unitCircleMap_apply φ]
  have hm_q : Measurable (fun q : ℝ × ℝ ↦
      (Metric.ball 0 1).indicator (fun _ ↦ (1 : ℝ≥0∞))
        (q.1 • unitDir φ + q.2 • unitPerp φ) * H q.1) :=
    ((measurable_const.indicator measurableSet_ball).comp
      ((measurable_fst.smul_const (unitDir φ)).add (measurable_snd.smul_const (unitPerp φ)))).mul
      (hH.comp measurable_fst)
  rw [lintegral_prod _ hm_q.aemeasurable]
  refine (lintegral_mono fun s ↦ ?_).trans_eq (lintegral_const_mul 2 hH)
  have hm_t : Measurable (fun t : ℝ ↦
      (Metric.ball 0 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (s • unitDir φ + t • unitPerp φ)) :=
    (measurable_const.indicator measurableSet_ball).comp
      (measurable_const.add (measurable_id.smul_const (unitPerp φ)))
  change (∫⁻ t : ℝ, (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
      (fun _ ↦ (1 : ℝ≥0∞)) (s • unitDir φ + t • unitPerp φ) * H s) ≤ 2 * H s
  rw [lintegral_mul_const _ hm_t]
  exact mul_le_mul_left (lintegral_ball_slice_le φ s) (H s)

private lemma lintegral_null_sino_slices {N : Set (ℝ × ℝ)} (hN : MeasurableSet N)
    (hN0 : volume N = 0) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂diskMeasure,
      ∀ᵐ φ : ℝ ∂(volume.restrict (Ico (0 : ℝ) Real.pi)),
        (φ, ⟪x, unitDir φ⟫_ℝ) ∉ N := by
  let indN : ℝ × ℝ → ℝ≥0∞ := N.indicator (fun _ ↦ 1)
  have hindN : Measurable indN := measurable_const.indicator hN
  have h_m : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (Metric.ball 0 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) q.1 * indN (q.2, ⟪q.1, unitDir q.2⟫_ℝ)) :=
    ((measurable_const.indicator measurableSet_ball).comp measurable_fst).mul
      (hindN.comp continuous_angleInnerMap.measurable)
  have h_all : ∫⁻ p : ℝ × ℝ, indN p = 0 := by
    rw [lintegral_indicator hN, setLIntegral_const, hN0, one_mul]
  rw [Measure.volume_eq_prod, lintegral_prod _ hindN.aemeasurable] at h_all
  have h_ae_phi : ∀ᵐ φ : ℝ ∂(volume.restrict (Ico (0 : ℝ) Real.pi)),
      ∫⁻ s : ℝ, indN (φ, s) = 0 :=
    ae_restrict_of_ae ((lintegral_eq_zero_iff hindN.lintegral_prod_right').mp h_all)
  have h_zero : ∫⁻ x : EuclideanSpace ℝ (Fin 2),
      ∫⁻ φ in Ico (0 : ℝ) Real.pi,
        (Metric.ball 0 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x *
          indN (φ, ⟪x, unitDir φ⟫_ℝ) = 0 := by
    rw [lintegral_lintegral_swap h_m.aemeasurable]
    refine (setLIntegral_eq_zero_iff' measurableSet_Ico
      (h_m.comp measurable_swap).lintegral_prod_right'.aemeasurable).mpr ?_
    rw [← ae_restrict_iff' measurableSet_Ico]
    filter_upwards [h_ae_phi] with φ hφ
    refine le_antisymm ?_ zero_le
    calc
      ∫⁻ x : EuclideanSpace ℝ (Fin 2),
          (Metric.ball 0 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x * indN (φ, ⟪x, unitDir φ⟫_ℝ)
        ≤ 2 * ∫⁻ s : ℝ, indN (φ, s) :=
          lintegral_ball_indicator_mul_slice_le φ
            (hindN.comp (measurable_const.prodMk measurable_id))
      _ = 0 := by rw [hφ, mul_zero]
  rw [diskMeasure_def, ae_restrict_iff' measurableSet_ball]
  refine ((lintegral_eq_zero_iff h_m.lintegral_prod_right').mp h_zero).mono fun x hx hball ↦ ?_
  have h_ae := (lintegral_eq_zero_iff (h_m.comp (measurable_const.prodMk measurable_id))).mp hx
  filter_upwards [h_ae] with φ hφ hmemN
  dsimp only [indN, Function.comp_def, id_eq] at hφ
  rw [indicator_of_mem hball, one_mul, indicator_of_mem hmemN] at hφ
  exact one_ne_zero hφ

private lemma lintegral_null_disk_lines {N : Set (EuclideanSpace ℝ (Fin 2))} (hN : MeasurableSet N)
    (hN0 : volume N = 0) :
    ∀ᵐ p : ℝ × ℝ ∂sinoMeasure,
      ∀ᵐ t : ℝ ∂volume, p.2 • unitDir p.1 + t • unitPerp p.1 ∉ N := by
  let indN : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := N.indicator 1
  have hindN : Measurable indN := measurable_const.indicator hN
  have h_l : Measurable (fun p : ℝ × ℝ ↦
      ∫⁻ t : ℝ, indN (p.2 • unitDir p.1 + t • unitPerp p.1)) :=
    (hindN.comp measurable_planarSlice).lintegral_prod_right'
  have hz : ∫⁻ p, (∫⁻ t : ℝ, indN (p.2 • unitDir p.1 + t • unitPerp p.1)) ∂sinoMeasure = 0 := by
    rw [sinoMeasure_def, Measure.volume_eq_prod, sinoDomain_def, ← Measure.prod_restrict,
      lintegral_prod _ h_l.aemeasurable]
    refine (setLIntegral_eq_zero_iff' measurableSet_Ico
      h_l.lintegral_prod_right'.aemeasurable).mpr (.of_forall fun φ _ ↦ ?_)
    have hm : Measurable (fun q : ℝ × ℝ ↦ indN (planarFrameEquiv (unitCircleMap φ) q)) :=
      hindN.comp (planarFrameEquiv (unitCircleMap φ)).measurable
    have h_all : (∫⁻ s : ℝ, ∫⁻ t : ℝ, indN (s • unitDir φ + t • unitPerp φ)) = 0 := by
      simp_rw [← planarFrameEquiv_unitCircleMap_apply φ]
      rw [← lintegral_prod _ hm.aemeasurable,
        (measurePreserving_planarFrameEquiv (unitCircleMap φ)).lintegral_comp_emb
          (planarFrameEquiv (unitCircleMap φ)).measurableEmbedding indN,
        lintegral_indicator_one hN, hN0]
    exact le_antisymm ((setLIntegral_le_lintegral _ _).trans_eq h_all) zero_le
  refine ((lintegral_eq_zero_iff h_l).mp hz).mono fun p hp ↦ ?_
  have h_ae_t := (lintegral_eq_zero_iff (hindN.comp
    (measurable_const.add (measurable_id.smul_const (unitPerp p.1))))).mp hp
  exact h_ae_t.mono fun t ht hmem ↦ by simp [indN, indicator_of_mem hmem] at ht

/-! ### Continuous Radon transform on $L^2(\Omega)$ -/

private lemma ae_indicator_ball_eq_of_ae_diskMeasure {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : f₁ =ᵐ[diskMeasure] f₂) :
    (Metric.ball 0 1).indicator f₁ =ᵐ[volume] (Metric.ball 0 1).indicator f₂ := by
  rw [Filter.EventuallyEq, diskMeasure_def, ae_restrict_iff' measurableSet_ball] at h
  exact h.mono fun x hx ↦ by
    by_cases hmem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 <;> simp [hmem, hx]

/-- If $f_1 = f_2$ almost everywhere on $\Omega$, then $\mathcal{R} f_1 = \mathcal{R} f_2$
almost everywhere on $\mathcal{S}$. -/
theorem ae_radonFun_congr {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : f₁ =ᵐ[diskMeasure] f₂) :
    radonFun f₁ =ᵐ[sinoMeasure] radonFun f₂ := by
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ :=
    exists_measurable_superset_of_null (ae_indicator_ball_eq_of_ae_diskMeasure h)
  refine (lintegral_null_disk_lines hN_meas hN_zero).mono fun p hp ↦ ?_
  rcases p with ⟨φ, s⟩
  rw [radonFun_apply, radonFun_apply, radonDiskFun_apply, radonDiskFun_apply,
    realRadonTransform_apply, realRadonTransform_apply, ← unitDir_def, ← unitPerp_def]
  exact integral_congr_ae (hp.mono fun t ht ↦ by_contra fun hne ↦ ht (hN_sub hne))

private lemma radonFun_eq_integral (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    radonFun f = fun p : ℝ × ℝ ↦
      ∫ t : ℝ, (Metric.ball 0 1).indicator f (p.2 • unitDir p.1 + t • unitPerp p.1) := by
  ext ⟨φ, s⟩
  rw [radonFun_apply, radonDiskFun_apply, realRadonTransform_apply, ← unitDir_def, ← unitPerp_def]

/-- Strong measurability on $\Omega$ propagates to $\mathcal{R} f$ on $\mathcal{S}$. -/
theorem aestronglyMeasurable_radonFun {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : AEStronglyMeasurable f diskMeasure) :
    AEStronglyMeasurable (radonFun f) sinoMeasure := by
  have h_joint : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦
      (Metric.ball 0 1).indicator (hf.mk f) (q.1.2 • unitDir q.1.1 + q.2 • unitPerp q.1.1)) :=
    (hf.stronglyMeasurable_mk.indicator measurableSet_ball).comp_measurable measurable_planarSlice
  have hsm : StronglyMeasurable (radonFun (hf.mk f)) := by
    rw [radonFun_eq_integral]; exact h_joint.integral_prod_right'
  exact hsm.aestronglyMeasurable.congr (ae_radonFun_congr hf.ae_eq_mk.symm)

private lemma lintegral_sq_radonFun_slice_le
    {F : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p : ℝ × ℝ,
        (∫⁻ t : ℝ, (Metric.ball 0 1).indicator F
          (p.2 • unitDir p.1 + t • unitPerp p.1)) ^ (2 : ℝ) ∂sinoMeasure) ≤
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, F x ^ (2 : ℝ) := by
  let Fb := (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator F
  have hFb : Measurable Fb := hF.indicator measurableSet_ball
  have hslice_m : Measurable (fun p : ℝ × ℝ ↦
      ∫⁻ t : ℝ, Fb (p.2 • unitDir p.1 + t • unitPerp p.1)) :=
    (hFb.comp measurable_planarSlice).lintegral_prod_right'
  rw [sinoMeasure_def, Measure.volume_eq_prod, sinoDomain_def, ← Measure.prod_restrict,
    lintegral_prod _ (hslice_m.pow_const (2 : ℝ)).aemeasurable]
  have h_phi : ∀ φ : ℝ,
      (∫⁻ s in Ioo (-1 : ℝ) 1,
        (∫⁻ t : ℝ, Fb (s • unitDir φ + t • unitPerp φ)) ^ (2 : ℝ)) ≤
      2 * ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, F x ^ (2 : ℝ) := fun φ ↦ by
    have h_pt : ∀ s : ℝ,
        (∫⁻ t : ℝ, Fb (s • unitDir φ + t • unitPerp φ)) ^ (2 : ℝ) ≤
        2 * ∫⁻ t : ℝ, Fb (s • unitDir φ + t • unitPerp φ) ^ (2 : ℝ) := fun s ↦ by
      have h_mul : (fun t : ℝ ↦ Fb (s • unitDir φ + t • unitPerp φ)) =
          fun t : ℝ ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (s • unitDir φ + t • unitPerp φ) *
            Fb (s • unitDir φ + t • unitPerp φ) := by
        ext t
        by_cases ht : s • unitDir φ + t • unitPerp φ ∈
            Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 <;> simp [Fb, ht]
      have hm1 : Measurable (fun t : ℝ ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (s • unitDir φ + t • unitPerp φ)) :=
        (measurable_const.indicator measurableSet_ball).comp
          (measurable_const.add (measurable_id.smul_const (unitPerp φ)))
      have hm2 : Measurable (fun t : ℝ ↦ Fb (s • unitDir φ + t • unitPerp φ)) :=
        hFb.comp (measurable_const.add (measurable_id.smul_const (unitPerp φ)))
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq
        volume holderConjugate_two hm1.aemeasurable hm2.aemeasurable
      simp only [Pi.mul_apply] at hcs
      rw [← h_mul] at hcs
      have hsq := ENNReal.rpow_le_rpow hcs (by norm_num : (0 : ℝ) ≤ 2)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
      have h_ind_sq : (fun t : ℝ ↦ ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (s • unitDir φ + t • unitPerp φ)) ^ (2 : ℝ)) =
          fun t : ℝ ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (s • unitDir φ + t • unitPerp φ) := by
        ext t
        by_cases ht : s • unitDir φ + t • unitPerp φ ∈
            Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 <;> simp [ht]
      rw [h_ind_sq] at hsq
      exact hsq.trans (mul_le_mul_left (lintegral_ball_slice_le φ s) _)
    calc
      ∫⁻ s in Ioo (-1 : ℝ) 1, (∫⁻ t : ℝ, Fb (s • unitDir φ + t • unitPerp φ)) ^ (2 : ℝ)
        ≤ ∫⁻ s in Ioo (-1 : ℝ) 1, 2 * ∫⁻ t : ℝ, Fb (s • unitDir φ + t • unitPerp φ) ^ (2 : ℝ) :=
          setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun s _ ↦ h_pt s)
      _ ≤ ∫⁻ s : ℝ, 2 * ∫⁻ t : ℝ, Fb (s • unitDir φ + t • unitPerp φ) ^ (2 : ℝ) :=
          setLIntegral_le_lintegral _ _
      _ = 2 * ∫⁻ s : ℝ, ∫⁻ t : ℝ, Fb (s • unitDir φ + t • unitPerp φ) ^ (2 : ℝ) :=
          lintegral_const_mul 2 (((hFb.pow_const (2 : ℝ)).comp
            ((measurable_fst.smul_const (unitDir φ)).add
              (measurable_snd.smul_const (unitPerp φ)))).lintegral_prod_right')
      _ = 2 * ∫⁻ x : EuclideanSpace ℝ (Fin 2), Fb x ^ (2 : ℝ) := by
          congr 1
          have hm : Measurable (fun q : ℝ × ℝ ↦
              Fb (planarFrameEquiv (unitCircleMap φ) q) ^ (2 : ℝ)) :=
            (hFb.comp (planarFrameEquiv (unitCircleMap φ)).measurable).pow_const (2 : ℝ)
          simp_rw [← planarFrameEquiv_unitCircleMap_apply φ]
          rw [← lintegral_prod _ hm.aemeasurable,
            (measurePreserving_planarFrameEquiv (unitCircleMap φ)).lintegral_comp_emb
              (planarFrameEquiv (unitCircleMap φ)).measurableEmbedding (fun x ↦ Fb x ^ (2 : ℝ))]
      _ = 2 * ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, F x ^ (2 : ℝ) := by
          congr 1
          rw [← lintegral_indicator measurableSet_ball]
          exact lintegral_congr fun x ↦ by
            by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 <;> simp [Fb, hx]
  calc
    ∫⁻ φ in Ico (0 : ℝ) Real.pi,
        ∫⁻ s in Ioo (-1 : ℝ) 1, (∫⁻ t : ℝ, Fb (s • unitDir φ + t • unitPerp φ)) ^ (2 : ℝ)
      ≤ ∫⁻ _ in Ico (0 : ℝ) Real.pi,
          2 * ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, F x ^ (2 : ℝ) :=
        setLIntegral_mono_ae' measurableSet_Ico (.of_forall fun φ _ ↦ h_phi φ)
    _ = ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, F x ^ (2 : ℝ) := by
        rw [setLIntegral_const, Real.volume_Ico, sub_zero,
          mul_comm _ (ENNReal.ofReal Real.pi), ← mul_assoc, ofReal_pi_mul_two]

/-- Sharp $L^2(\Omega) \to L^2(\mathcal{S})$ estimate for `radonFun` with constant
$\sqrt{2\pi}$. -/
theorem eLpNorm_radonFun_le (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    eLpNorm (radonFun f) 2 sinoMeasure ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi)) * eLpNorm f 2 diskMeasure := by
  by_cases hf : AEStronglyMeasurable f diskMeasure
  · let f₀ := hf.mk f
    have hf₀_sm : AEStronglyMeasurable f₀ diskMeasure :=
      hf.stronglyMeasurable_mk.aestronglyMeasurable
    rw [eLpNorm_congr_ae (ae_radonFun_congr hf.ae_eq_mk), eLpNorm_congr_ae hf.ae_eq_mk,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (aestronglyMeasurable_radonFun hf₀_sm),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf₀_sm]
    simp only [ENNReal.toReal_ofNat, one_div]
    have h_pt : (∫⁻ p : ℝ × ℝ, ‖radonFun f₀ p‖ₑ ^ (2 : ℝ) ∂sinoMeasure) ≤
        ∫⁻ p : ℝ × ℝ,
          (∫⁻ t : ℝ, (Metric.ball 0 1).indicator
            (fun x ↦ ‖f₀ x‖ₑ) (p.2 • unitDir p.1 + t • unitPerp p.1)) ^ (2 : ℝ)
          ∂sinoMeasure := by
      rw [radonFun_eq_integral f₀]
      refine lintegral_mono fun p ↦ ENNReal.rpow_le_rpow
        ((eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun t ↦ ?_)) (by norm_num)
      by_cases hmem : p.2 • unitDir p.1 + t • unitPerp p.1 ∈
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 <;> simp [hmem]
    have h_sq :=
      h_pt.trans (lintegral_sq_radonFun_slice_le hf.stronglyMeasurable_mk.measurable.eNorm)
    rw [← diskMeasure_def] at h_sq
    exact rpow_inv_two_le_sqrt_two_pi_mul h_sq
  · rw [eLpNorm_of_not_aestronglyMeasurable hf,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne']
    exact le_top

/-- If $f \in L^2(\Omega)$, then $\mathcal{R} f \in L^2(\mathcal{S})$. -/
theorem memLp_radonFun {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : MemLp f 2 diskMeasure) :
    MemLp (radonFun f) 2 sinoMeasure :=
  (eLpNorm_radonFun_le f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

private lemma ae_integrable_radonFun_line {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MemLp f 2 diskMeasure) :
    ∀ᵐ p : ℝ × ℝ ∂sinoMeasure,
      Integrable (fun t : ℝ ↦
        ((Metric.ball 0 1).indicator f) (p.2 • unitDir p.1 + t • unitPerp p.1)) volume := by
  let f₀ := hf.aestronglyMeasurable.mk f
  have hf₀_mem : MemLp f₀ 2 diskMeasure := hf.ae_eq hf.aestronglyMeasurable.ae_eq_mk
  have hf₀_meas : Measurable (fun x ↦ ‖f₀ x‖ₑ) :=
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.eNorm
  have hfin : (∫⁻ p : ℝ × ℝ,
      (∫⁻ t : ℝ, (Metric.ball 0 1).indicator
        (fun x ↦ ‖f₀ x‖ₑ) (p.2 • unitDir p.1 + t • unitPerp p.1)) ^ (2 : ℝ)
      ∂sinoMeasure) < ⊤ :=
    (lintegral_sq_radonFun_slice_le hf₀_meas).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_sq_enorm_lt_top hf₀_mem))
  have hT_meas : Measurable (fun p : ℝ × ℝ ↦
      ∫⁻ t : ℝ, (Metric.ball 0 1).indicator
        (fun x ↦ ‖f₀ x‖ₑ) (p.2 • unitDir p.1 + t • unitPerp p.1)) :=
    ((hf₀_meas.indicator measurableSet_ball).comp measurable_planarSlice).lintegral_prod_right'
  have h_ae_lt := ae_lt_top_of_lintegral_sq_lt_top hT_meas hfin
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null
    (ae_indicator_ball_eq_of_ae_diskMeasure hf.aestronglyMeasurable.ae_eq_mk)
  have h_ae_eq : ∀ᵐ p : ℝ × ℝ ∂sinoMeasure,
      (fun t : ℝ ↦ ((Metric.ball 0 1).indicator f) (p.2 • unitDir p.1 + t • unitPerp p.1)) =ᵐ[
        volume]
      fun t : ℝ ↦ ((Metric.ball 0 1).indicator f₀) (p.2 • unitDir p.1 + t • unitPerp p.1) :=
    (lintegral_null_disk_lines hN_meas hN_zero).mono fun p hp ↦
      hp.mono fun t ht ↦ by_contra fun hne ↦ ht (hN_sub hne)
  refine (h_ae_lt.and h_ae_eq).mono fun p ⟨hp_lt, hp_eq⟩ ↦ ?_
  have hsm : AEStronglyMeasurable (fun t : ℝ ↦
      ((Metric.ball 0 1).indicator f₀) (p.2 • unitDir p.1 + t • unitPerp p.1)) volume :=
    ((hf.aestronglyMeasurable.stronglyMeasurable_mk.indicator measurableSet_ball).comp_measurable
      (measurable_const.add (measurable_id.smul_const (unitPerp p.1)))).aestronglyMeasurable
  have hp_lt' : (∫⁻ t : ℝ, ‖((Metric.ball 0 1).indicator f₀)
      (p.2 • unitDir p.1 + t • unitPerp p.1)‖ₑ) < ⊤ :=
    (lintegral_congr fun t ↦ by
      by_cases hmem : p.2 • unitDir p.1 + t • unitPerp p.1 ∈
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 <;> simp [hmem]).trans_lt hp_lt
  exact Integrable.congr ⟨hsm, hp_lt'⟩ hp_eq.symm

/-- The continuous Radon transform $\mathcal{R} : L^2(\Omega) \to L^2(\mathcal{S})$ as a
bounded linear operator. -/
noncomputable def radonCLM : Lp ℝ 2 diskMeasure →L[ℝ] Lp ℝ 2 sinoMeasure :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_radonFun (Lp.memLp f)).toLp (radonFun f)
      map_add' := fun f₁ f₂ ↦ by
        have hm₁ := memLp_radonFun (Lp.memLp f₁)
        have hm₂ := memLp_radonFun (Lp.memLp f₂)
        rw [← MemLp.toLp_add hm₁ hm₂]
        refine MemLp.toLp_congr (memLp_radonFun (Lp.memLp (f₁ + f₂))) (hm₁.add hm₂) ?_
        filter_upwards [ae_radonFun_congr (Lp.coeFn_add f₁ f₂),
          ae_integrable_radonFun_line (Lp.memLp f₁),
          ae_integrable_radonFun_line (Lp.memLp f₂)] with p hp hp₁ hp₂
        have hind_add : ((Metric.ball 0 1).indicator (⇑f₁ + ⇑f₂)) =
            (Metric.ball 0 1).indicator ⇑f₁ + (Metric.ball 0 1).indicator ⇑f₂ :=
          indicator_add _ _ _
        have hpt : radonFun (⇑f₁ + ⇑f₂) p = radonFun f₁ p + radonFun f₂ p := by
          rcases p with ⟨φ, s⟩
          rw [radonFun_apply, radonFun_apply, radonFun_apply, radonDiskFun_apply,
            radonDiskFun_apply, radonDiskFun_apply, hind_add]
          simpa only [unitDir_def, unitPerp_def] using
            realRadonTransform_add (unitCircleMap φ) s
              (by simpa only [unitDir_def, unitPerp_def] using hp₁)
              (by simpa only [unitDir_def, unitPerp_def] using hp₂)
        simpa [Pi.add_apply] using hp.trans hpt
      map_smul' := fun c f ↦ by
        have hm := memLp_radonFun (Lp.memLp f)
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul c hm]
        refine MemLp.toLp_congr (memLp_radonFun (Lp.memLp (c • f))) (hm.const_smul c) ?_
        filter_upwards [ae_radonFun_congr (Lp.coeFn_smul c f)] with p hp
        have hind_smul : ((Metric.ball 0 1).indicator (c • ⇑f)) =
            c • (Metric.ball 0 1).indicator ⇑f := by
          ext x; by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 <;> simp [hx]
        have hpt : radonFun (c • ⇑f) p = c * radonFun f p := by
          rcases p with ⟨φ, s⟩
          rw [radonFun_apply, radonFun_apply, radonDiskFun_apply, radonDiskFun_apply, hind_smul]
          exact realRadonTransform_smul c ((Metric.ball 0 1).indicator ⇑f) (unitCircleMap φ) s
        simpa [Pi.smul_apply, smul_eq_mul] using hp.trans hpt }
    (Real.sqrt (2 * Real.pi))
    (fun f ↦ norm_toLp_le_of_eLpNorm_le (memLp_radonFun (Lp.memLp f))
      (Real.sqrt_nonneg _) (eLpNorm_radonFun_le f))

lemma radonCLM_def :
    (radonCLM : Lp ℝ 2 diskMeasure → Lp ℝ 2 sinoMeasure) =
      fun f ↦ (memLp_radonFun (Lp.memLp f)).toLp (radonFun f) := by
  ext f; rfl

@[simp]
theorem radonCLM_apply (f : Lp ℝ 2 diskMeasure) :
    radonCLM f = (memLp_radonFun (Lp.memLp f)).toLp (radonFun f) := by
  rfl

/-- Almost-everywhere evaluation of `radonCLM`. -/
theorem coeFn_radonCLM (f : Lp ℝ 2 diskMeasure) :
    (radonCLM f : ℝ × ℝ → ℝ) =ᵐ[sinoMeasure] radonFun f :=
  (memLp_radonFun (Lp.memLp f)).coeFn_toLp

/-- Operator norm bound $\|\mathcal{R}\| \le \sqrt{2\pi}$. -/
theorem norm_radonCLM_le : ‖radonCLM‖ ≤ Real.sqrt (2 * Real.pi) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-! ### Continuous backprojection on $L^2(\mathcal{S})$ and exact adjointness -/

private lemma ae_sinoDomain_eq_of_ae_sinoMeasure {g₁ g₂ : ℝ × ℝ → ℝ}
    (h : g₁ =ᵐ[sinoMeasure] g₂) :
    sinoDomain.indicator g₁ =ᵐ[volume] sinoDomain.indicator g₂ := by
  rw [Filter.EventuallyEq, sinoMeasure_def, ae_restrict_iff' measurableSet_sinoDomain] at h
  exact h.mono fun p hp ↦ by
    by_cases hmem : p ∈ sinoDomain <;> simp [hmem, hp]

/-- If $g_1 = g_2$ almost everywhere on $\mathcal{S}$, then $\mathcal{R}^* g_1 = \mathcal{R}^* g_2$
almost everywhere on $\Omega$. -/
theorem ae_backprojFun_congr {g₁ g₂ : ℝ × ℝ → ℝ}
    (h : g₁ =ᵐ[sinoMeasure] g₂) :
    backprojFun g₁ =ᵐ[diskMeasure] backprojFun g₂ := by
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ :=
    exists_measurable_superset_of_null (ae_sinoDomain_eq_of_ae_sinoMeasure h)
  let N' := N ∩ sinoDomain
  have hN'_meas : MeasurableSet N' := hN_meas.inter measurableSet_sinoDomain
  have hN'_zero : volume N' = 0 :=
    le_antisymm ((measure_mono inter_subset_left).trans_eq hN_zero) zero_le
  have h_slices := lintegral_null_sino_slices hN'_meas hN'_zero
  rw [Filter.EventuallyEq, diskMeasure_def, ae_restrict_iff' measurableSet_ball]
  rw [diskMeasure_def, ae_restrict_iff' measurableSet_ball] at h_slices
  filter_upwards [h_slices] with x hx hball
  rw [backprojFun_apply, backprojFun_apply]
  refine integral_congr_ae ?_
  filter_upwards [hx hball, ae_restrict_mem measurableSet_Ico] with φ hφ hφ_mem
  by_contra hne
  have hs_mem : (φ, ⟪x, unitDir φ⟫_ℝ) ∈ sinoDomain := by
    rw [mem_sinoDomain_iff]
    exact ⟨hφ_mem, inner_unitDir_mem_Ioo_of_mem_ball hball φ⟩
  exact hφ ⟨hN_sub (by simp [hs_mem, hne]), hs_mem⟩

/-- Strong measurability on $\mathcal{S}$ propagates to $\mathcal{R}^* g$ on $\Omega$. -/
theorem aestronglyMeasurable_backprojFun {g : ℝ × ℝ → ℝ}
    (hg : AEStronglyMeasurable g sinoMeasure) :
    AEStronglyMeasurable (backprojFun g) diskMeasure := by
  have h_m : StronglyMeasurable (backprojFun (hg.mk g)) := by
    simp_rw [backprojFun_def]
    exact (hg.stronglyMeasurable_mk.comp_measurable
      continuous_angleInnerMap.measurable).integral_prod_right'
  exact h_m.aestronglyMeasurable.congr (ae_backprojFun_congr hg.ae_eq_mk.symm)

private lemma lintegral_sq_backprojFun_le
    {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∫⁻ φ in Ico (0 : ℝ) Real.pi, G (φ, ⟪x, unitDir φ⟫_ℝ)) ^ (2 : ℝ)) ≤
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ p in sinoDomain, G p ^ (2 : ℝ) := by
  let Gb : ℝ × ℝ → ℝ≥0∞ := sinoDomain.indicator (fun p ↦ G p ^ (2 : ℝ))
  have hGb : Measurable Gb := (hG.pow_const (2 : ℝ)).indicator measurableSet_sinoDomain
  have h_cs : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∫⁻ φ in Ico (0 : ℝ) Real.pi, G (φ, ⟪x, unitDir φ⟫_ℝ)) ^ (2 : ℝ) ≤
        ENNReal.ofReal Real.pi * ∫⁻ φ in Ico (0 : ℝ) Real.pi, Gb (φ, ⟪x, unitDir φ⟫_ℝ) := by
    intro x hx
    have hm_g : Measurable (fun φ : ℝ ↦ G (φ, ⟪x, unitDir φ⟫_ℝ)) :=
      hG.comp (measurable_id.prodMk (continuous_const.inner continuous_unitDir).measurable)
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq
      (volume.restrict (Ico (0 : ℝ) Real.pi)) holderConjugate_two
      (aemeasurable_const : AEMeasurable (fun _ : ℝ ↦ (1 : ℝ≥0∞)) _) hm_g.aemeasurable
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, MeasurableSet.univ,
      Measure.restrict_apply, univ_inter, Real.volume_Ico, sub_zero] at hcs
    have hsq := ENNReal.rpow_le_rpow hcs (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
    refine hsq.trans_eq ?_
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ico fun φ hφ ↦ ?_
    have hmem : (φ, ⟪x, unitDir φ⟫_ℝ) ∈ sinoDomain := by
      rw [mem_sinoDomain_iff]
      exact ⟨hφ, inner_unitDir_mem_Ioo_of_mem_ball hx φ⟩
    simp [Gb, indicator_of_mem hmem]
  have h_inner_m : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (Metric.ball 0 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) q.1 * Gb (q.2, ⟪q.1, unitDir q.2⟫_ℝ)) :=
    ((measurable_const.indicator measurableSet_ball).comp measurable_fst).mul
      (hGb.comp continuous_angleInnerMap.measurable)
  calc
    ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∫⁻ φ in Ico (0 : ℝ) Real.pi, G (φ, ⟪x, unitDir φ⟫_ℝ)) ^ (2 : ℝ)
      ≤ ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ENNReal.ofReal Real.pi * ∫⁻ φ in Ico (0 : ℝ) Real.pi, Gb (φ, ⟪x, unitDir φ⟫_ℝ) :=
        setLIntegral_mono_ae' measurableSet_ball (.of_forall h_cs)
    _ = ENNReal.ofReal Real.pi *
          ∫⁻ x : EuclideanSpace ℝ (Fin 2), ∫⁻ φ in Ico (0 : ℝ) Real.pi,
            (Metric.ball 0 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x * Gb (φ, ⟪x, unitDir φ⟫_ℝ) := by
        rw [← lintegral_const_mul _ (h_inner_m.lintegral_prod_right'),
          ← lintegral_indicator measurableSet_ball]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
        · rw [indicator_of_mem hx]
          congr 1
          exact setLIntegral_congr_fun measurableSet_Ico fun φ _ ↦ by simp [hx]
        · simp [hx]
    _ = ENNReal.ofReal Real.pi *
          ∫⁻ φ in Ico (0 : ℝ) Real.pi, ∫⁻ x : EuclideanSpace ℝ (Fin 2),
            (Metric.ball 0 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x * Gb (φ, ⟪x, unitDir φ⟫_ℝ) := by
        rw [lintegral_lintegral_swap h_inner_m.aemeasurable]
    _ ≤ ENNReal.ofReal Real.pi *
          ∫⁻ φ in Ico (0 : ℝ) Real.pi, 2 * ∫⁻ s : ℝ, Gb (φ, s) :=
        mul_le_mul_right (setLIntegral_mono_ae' measurableSet_Ico (.of_forall fun φ _ ↦
          lintegral_ball_indicator_mul_slice_le φ
            (hGb.comp (measurable_const.prodMk measurable_id)))) _
    _ = ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ φ in Ico (0 : ℝ) Real.pi, ∫⁻ s : ℝ, Gb (φ, s) := by
        rw [lintegral_const_mul _ (hGb.lintegral_prod_right'), ← mul_assoc, ofReal_pi_mul_two]
    _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ p in sinoDomain, G p ^ (2 : ℝ) := by
        congr 1
        rw [← lintegral_indicator measurableSet_sinoDomain]
        change (∫⁻ φ in Ico (0 : ℝ) Real.pi, ∫⁻ s : ℝ, Gb (φ, s)) = ∫⁻ p : ℝ × ℝ, Gb p
        rw [← lintegral_indicator measurableSet_Ico, Measure.volume_eq_prod,
          lintegral_prod _ hGb.aemeasurable]
        refine lintegral_congr fun φ ↦ ?_
        by_cases hφ : φ ∈ Ico (0 : ℝ) Real.pi
        · rw [indicator_of_mem hφ]
        · rw [indicator_of_notMem hφ]
          have h0 : ∀ s : ℝ, Gb (φ, s) = 0 :=
            fun s ↦ indicator_of_notMem (by simp [sinoDomain_def, hφ]) _
          simp [h0]

/-- Sharp $L^2(\mathcal{S}) \to L^2(\Omega)$ estimate for `backprojFun` with constant
$\sqrt{2\pi}$. -/
theorem eLpNorm_backprojFun_le (g : ℝ × ℝ → ℝ) :
    eLpNorm (backprojFun g) 2 diskMeasure ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi)) * eLpNorm g 2 sinoMeasure := by
  by_cases hg : AEStronglyMeasurable g sinoMeasure
  · let g₀ := hg.mk g
    have hg₀_sm : AEStronglyMeasurable g₀ sinoMeasure :=
      hg.stronglyMeasurable_mk.aestronglyMeasurable
    rw [eLpNorm_congr_ae (ae_backprojFun_congr hg.ae_eq_mk), eLpNorm_congr_ae hg.ae_eq_mk,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (aestronglyMeasurable_backprojFun hg₀_sm),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg₀_sm]
    simp only [ENNReal.toReal_ofNat, one_div]
    have h_pt : (∫⁻ x : EuclideanSpace ℝ (Fin 2), ‖backprojFun g₀ x‖ₑ ^ (2 : ℝ) ∂diskMeasure) ≤
        ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (∫⁻ φ in Ico (0 : ℝ) Real.pi, ‖g₀ (φ, ⟪x, unitDir φ⟫_ℝ)‖ₑ) ^ (2 : ℝ) := by
      rw [diskMeasure_def]
      refine setLIntegral_mono_ae' measurableSet_ball (.of_forall fun x _ ↦ ?_)
      rw [backprojFun_apply]
      exact ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (by norm_num)
    have h_sq := h_pt.trans (lintegral_sq_backprojFun_le hg.stronglyMeasurable_mk.measurable.eNorm)
    rw [← sinoMeasure_def] at h_sq
    exact rpow_inv_two_le_sqrt_two_pi_mul h_sq
  · rw [eLpNorm_of_not_aestronglyMeasurable hg,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne']
    exact le_top

/-- If $g \in L^2(\mathcal{S})$, then $\mathcal{R}^* g \in L^2(\Omega)$. -/
theorem memLp_backprojFun {g : ℝ × ℝ → ℝ} (hg : MemLp g 2 sinoMeasure) :
    MemLp (backprojFun g) 2 diskMeasure :=
  (eLpNorm_backprojFun_le g).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)

private lemma ae_integrable_backprojFun_angle {g : ℝ × ℝ → ℝ}
    (hg : MemLp g 2 sinoMeasure) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂diskMeasure,
      Integrable (fun φ : ℝ ↦ g (φ, ⟪x, unitDir φ⟫_ℝ)) (volume.restrict (Ico (0 : ℝ) Real.pi)) := by
  let g₀ := hg.aestronglyMeasurable.mk g
  have hg₀_mem : MemLp g₀ 2 sinoMeasure := hg.ae_eq hg.aestronglyMeasurable.ae_eq_mk
  have hg₀_meas : Measurable (fun p ↦ ‖g₀ p‖ₑ) :=
    hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable.eNorm
  have hfin : (∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∫⁻ φ in Ico (0 : ℝ) Real.pi, ‖g₀ (φ, ⟪x, unitDir φ⟫_ℝ)‖ₑ) ^ (2 : ℝ)) < ⊤ :=
    (lintegral_sq_backprojFun_le hg₀_meas).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (by rw [← sinoMeasure_def]; exact lintegral_sq_enorm_lt_top hg₀_mem))
  have hT_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ∫⁻ φ in Ico (0 : ℝ) Real.pi, ‖g₀ (φ, ⟪x, unitDir φ⟫_ℝ)‖ₑ) :=
    (hg₀_meas.comp continuous_angleInnerMap.measurable).lintegral_prod_right'
  have h_ae_lt : ∀ᵐ x ∂diskMeasure,
      (∫⁻ φ in Ico (0 : ℝ) Real.pi, ‖g₀ (φ, ⟪x, unitDir φ⟫_ℝ)‖ₑ) < ⊤ := by
    rw [diskMeasure_def]
    exact ae_lt_top_of_lintegral_sq_lt_top hT_meas hfin
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null
    (ae_sinoDomain_eq_of_ae_sinoMeasure hg.aestronglyMeasurable.ae_eq_mk)
  let N' := N ∩ sinoDomain
  have hN'_meas : MeasurableSet N' := hN_meas.inter measurableSet_sinoDomain
  have hN'_zero : volume N' = 0 :=
    le_antisymm ((measure_mono inter_subset_left).trans_eq hN_zero) zero_le
  have h_ae_eq : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂diskMeasure,
      (fun φ : ℝ ↦ g (φ, ⟪x, unitDir φ⟫_ℝ)) =ᵐ[volume.restrict (Ico (0 : ℝ) Real.pi)]
      fun φ : ℝ ↦ g₀ (φ, ⟪x, unitDir φ⟫_ℝ) := by
    have h_slices := lintegral_null_sino_slices hN'_meas hN'_zero
    rw [diskMeasure_def, ae_restrict_iff' measurableSet_ball] at h_slices ⊢
    filter_upwards [h_slices] with x hx hball
    filter_upwards [hx hball, ae_restrict_mem measurableSet_Ico] with φ hφ hφ_mem
    by_contra hne
    have hs_mem : (φ, ⟪x, unitDir φ⟫_ℝ) ∈ sinoDomain := by
      rw [mem_sinoDomain_iff]
      exact ⟨hφ_mem, inner_unitDir_mem_Ioo_of_mem_ball hball φ⟩
    refine hφ ⟨hN_sub fun heq ↦ hne ?_, hs_mem⟩
    change sinoDomain.indicator g (φ, ⟪x, unitDir φ⟫_ℝ) =
      sinoDomain.indicator g₀ (φ, ⟪x, unitDir φ⟫_ℝ) at heq
    rwa [indicator_of_mem hs_mem, indicator_of_mem hs_mem] at heq
  refine (h_ae_lt.and h_ae_eq).mono fun x ⟨hx_lt, hx_eq⟩ ↦ ?_
  have hsm : AEStronglyMeasurable (fun φ : ℝ ↦ g₀ (φ, ⟪x, unitDir φ⟫_ℝ))
      (volume.restrict (Ico (0 : ℝ) Real.pi)) :=
    (hg.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
      (measurable_id.prodMk
        (continuous_const.inner continuous_unitDir).measurable)).aestronglyMeasurable
  exact Integrable.congr ⟨hsm, hx_lt⟩ hx_eq.symm

/-- The continuous backprojection $\mathcal{R}^* : L^2(\mathcal{S}) \to L^2(\Omega)$ as a
bounded linear operator. -/
noncomputable def backprojCLM : Lp ℝ 2 sinoMeasure →L[ℝ] Lp ℝ 2 diskMeasure :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_backprojFun (Lp.memLp g)).toLp (backprojFun g)
      map_add' := fun g₁ g₂ ↦ by
        have hm₁ := memLp_backprojFun (Lp.memLp g₁)
        have hm₂ := memLp_backprojFun (Lp.memLp g₂)
        rw [← MemLp.toLp_add hm₁ hm₂]
        refine MemLp.toLp_congr (memLp_backprojFun (Lp.memLp (g₁ + g₂))) (hm₁.add hm₂) ?_
        filter_upwards [ae_backprojFun_congr (Lp.coeFn_add g₁ g₂),
          ae_integrable_backprojFun_angle (Lp.memLp g₁),
          ae_integrable_backprojFun_angle (Lp.memLp g₂)] with x hx hx₁ hx₂
        have hpt : backprojFun (⇑g₁ + ⇑g₂) x = backprojFun g₁ x + backprojFun g₂ x := by
          simp only [backprojFun_apply, Pi.add_apply]
          exact integral_add hx₁ hx₂
        simpa [Pi.add_apply] using hx.trans hpt
      map_smul' := fun c g ↦ by
        have hm := memLp_backprojFun (Lp.memLp g)
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul c hm]
        refine MemLp.toLp_congr (memLp_backprojFun (Lp.memLp (c • g))) (hm.const_smul c) ?_
        filter_upwards [ae_backprojFun_congr (Lp.coeFn_smul c g)] with x hx
        have hpt : backprojFun (c • ⇑g) x = c * backprojFun g x := by
          simp only [backprojFun_apply, Pi.smul_apply, smul_eq_mul]
          exact integral_const_mul c _
        simpa [Pi.smul_apply, smul_eq_mul] using hx.trans hpt }
    (Real.sqrt (2 * Real.pi))
    (fun g ↦ norm_toLp_le_of_eLpNorm_le (memLp_backprojFun (Lp.memLp g))
      (Real.sqrt_nonneg _) (eLpNorm_backprojFun_le g))

lemma backprojCLM_def :
    (backprojCLM : Lp ℝ 2 sinoMeasure → Lp ℝ 2 diskMeasure) =
      fun g ↦ (memLp_backprojFun (Lp.memLp g)).toLp (backprojFun g) := by
  ext g; rfl

@[simp]
theorem backprojCLM_apply (g : Lp ℝ 2 sinoMeasure) :
    backprojCLM g = (memLp_backprojFun (Lp.memLp g)).toLp (backprojFun g) := by
  rfl

/-- Almost-everywhere evaluation of `backprojCLM`. -/
theorem coeFn_backprojCLM (g : Lp ℝ 2 sinoMeasure) :
    (backprojCLM g : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskMeasure] backprojFun g :=
  (memLp_backprojFun (Lp.memLp g)).coeFn_toLp

/-- Operator norm bound $\|\mathcal{R}^*\| \le \sqrt{2\pi}$. -/
theorem norm_backprojCLM_le : ‖backprojCLM‖ ≤ Real.sqrt (2 * Real.pi) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Exact Hilbert-space adjointness $\langle \mathcal{R} f, g \rangle_{L^2(\mathcal{S})} =
\langle f, \mathcal{R}^* g \rangle_{L^2(\Omega)}$ (Section 1, eq. (3)). -/
theorem inner_radonCLM_eq_inner_backprojCLM
    (f : Lp ℝ 2 diskMeasure) (g : Lp ℝ 2 sinoMeasure) :
    ⟪radonCLM f, g⟫_ℝ = ⟪f, backprojCLM g⟫_ℝ := by
  let f₀ := (Lp.aestronglyMeasurable f).mk f
  let g₀ := (Lp.aestronglyMeasurable g).mk g
  have hf₀_eq : (f : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskMeasure] f₀ :=
    (Lp.aestronglyMeasurable f).ae_eq_mk
  have hg₀_eq : (g : ℝ × ℝ → ℝ) =ᵐ[sinoMeasure] g₀ :=
    (Lp.aestronglyMeasurable g).ae_eq_mk
  have hf₀_mem : MemLp f₀ 2 diskMeasure := (Lp.memLp f).ae_eq hf₀_eq
  have hg₀_mem : MemLp g₀ 2 sinoMeasure := (Lp.memLp g).ae_eq hg₀_eq
  have hf₀_sm : StronglyMeasurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have hg₀_sm : StronglyMeasurable g₀ := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
  have hlhs_inner : ⟪radonCLM f, g⟫_ℝ = ∫ p, radonFun f₀ p * g₀ p ∂sinoMeasure := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_radonCLM f, ae_radonFun_congr hf₀_eq, hg₀_eq] with p hp1 hp2 hp3
    rw [RCLike.inner_apply, RCLike.conj_to_real, hp1, hp2, hp3, mul_comm]
  have hrhs_inner : ⟪f, backprojCLM g⟫_ℝ = ∫ x, f₀ x * backprojFun g₀ x ∂diskMeasure := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf₀_eq, coeFn_backprojCLM g, ae_backprojFun_congr hg₀_eq] with x hx1 hx2 hx3
    rw [RCLike.inner_apply, RCLike.conj_to_real, hx1, hx2, hx3, mul_comm]
  rw [hlhs_inner, hrhs_inner]
  let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := (Metric.ball 0 1).indicator f₀
  let g₁ : ℝ × ℝ → ℝ := sinoDomain.indicator g₀
  have hf₁_sm : StronglyMeasurable f₁ := hf₀_sm.indicator measurableSet_ball
  have hg₁_sm : StronglyMeasurable g₁ := hg₀_sm.indicator measurableSet_sinoDomain
  have hlhs_vol : ∫ p, radonFun f₀ p * g₀ p ∂sinoMeasure = ∫ p : ℝ × ℝ, radonFun f₀ p * g₁ p := by
    rw [sinoMeasure_def, ← integral_indicator measurableSet_sinoDomain]
    exact integral_congr_ae (.of_forall fun p ↦ by by_cases hp : p ∈ sinoDomain <;> simp [g₁, hp])
  have hrhs_vol : ∫ x, f₀ x * backprojFun g₀ x ∂diskMeasure =
      ∫ x : EuclideanSpace ℝ (Fin 2), f₁ x * backprojFun g₁ x := by
    rw [diskMeasure_def, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    · rw [indicator_of_mem hx]
      change f₀ x * backprojFun g₀ x = f₁ x * backprojFun g₁ x
      rw [show f₁ x = f₀ x by simp [f₁, hx], backprojFun_apply, backprojFun_apply]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ico fun φ hφ ↦ ?_
      have hs_mem : (φ, ⟪x, unitDir φ⟫_ℝ) ∈ sinoDomain := by
        rw [mem_sinoDomain_iff]
        exact ⟨hφ, inner_unitDir_mem_Ioo_of_mem_ball hx φ⟩
      simp [g₁, indicator_of_mem hs_mem]
    · simp [f₁, hx]
  rw [hlhs_vol, hrhs_vol]
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ radonFun f₀ p * g₁ p) volume := by
    have hint : Integrable (fun p : ℝ × ℝ ↦ radonFun f₀ p * g₀ p) sinoMeasure :=
      (memLp_radonFun hf₀_mem).integrable_mul hg₀_mem
    rw [sinoMeasure_def] at hint
    refine ((integrable_indicator_iff measurableSet_sinoDomain).mpr hint).congr
      (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p ∈ sinoDomain <;> simp [g₁, hp]
  have h_joint_int : Integrable
      (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ f₁ q.1 * g₁ (q.2, ⟪q.1, unitDir q.2⟫_ℝ))
      (volume.prod (volume.restrict (Ico (0 : ℝ) Real.pi))) := by
    refine ⟨((hf₁_sm.comp_measurable measurable_fst).mul
      (hg₁_sm.comp_measurable continuous_angleInnerMap.measurable)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hm_en : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        ‖f₁ q.1 * g₁ (q.2, ⟪q.1, unitDir q.2⟫_ℝ)‖ₑ) :=
      ((hf₁_sm.measurable.comp measurable_fst).mul
        (hg₁_sm.measurable.comp continuous_angleInnerMap.measurable)).eNorm
    rw [lintegral_prod _ hm_en.aemeasurable, lintegral_lintegral_swap hm_en.aemeasurable]
    have h_inner_φ : ∀ φ : ℝ,
        (∫⁻ x : EuclideanSpace ℝ (Fin 2), ‖f₁ x * g₁ (φ, ⟪x, unitDir φ⟫_ℝ)‖ₑ) =
        ∫⁻ s : ℝ, (∫⁻ t : ℝ, ‖f₁ (s • unitDir φ + t • unitPerp φ)‖ₑ) * ‖g₁ (φ, s)‖ₑ := by
      intro φ
      rw [← (measurePreserving_planarFrameEquiv (unitCircleMap φ)).lintegral_comp_emb
        (planarFrameEquiv (unitCircleMap φ)).measurableEmbedding
        (fun x ↦ ‖f₁ x * g₁ (φ, ⟪x, unitDir φ⟫_ℝ)‖ₑ)]
      simp_rw [inner_planarFrameEquiv_unitDir, eNorm_mul]
      have hm_q : Measurable (fun q : ℝ × ℝ ↦
          ‖f₁ (planarFrameEquiv (unitCircleMap φ) q)‖ₑ * ‖g₁ (φ, q.1)‖ₑ) :=
        (hf₁_sm.measurable.eNorm.comp (planarFrameEquiv (unitCircleMap φ)).measurable).mul
          (hg₁_sm.measurable.eNorm.comp (measurable_const.prodMk measurable_fst))
      rw [lintegral_prod _ hm_q.aemeasurable]
      refine lintegral_congr fun s ↦ ?_
      have hm_t : Measurable (fun t : ℝ ↦ ‖f₁ (planarFrameEquiv (unitCircleMap φ) (s, t))‖ₑ) :=
        hf₁_sm.measurable.eNorm.comp ((planarFrameEquiv (unitCircleMap φ)).measurable.comp
          (measurable_const.prodMk measurable_id))
      change ∫⁻ t : ℝ, ‖f₁ (planarFrameEquiv (unitCircleMap φ) (s, t))‖ₑ * ‖g₁ (φ, s)‖ₑ = _
      rw [lintegral_mul_const _ hm_t]
      simp_rw [planarFrameEquiv_unitCircleMap_apply φ]
    simp_rw [h_inner_φ]
    have h_eq_sino :
        (∫⁻ φ in Ico (0 : ℝ) Real.pi, ∫⁻ s : ℝ,
          (∫⁻ t : ℝ, ‖f₁ (s • unitDir φ + t • unitPerp φ)‖ₑ) * ‖g₁ (φ, s)‖ₑ) =
        ∫⁻ p : ℝ × ℝ,
          (∫⁻ t : ℝ, (Metric.ball 0 1).indicator
            (fun x ↦ ‖f₀ x‖ₑ) (p.2 • unitDir p.1 + t • unitPerp p.1)) * ‖g₀ p‖ₑ ∂sinoMeasure := by
      rw [sinoMeasure_def, Measure.volume_eq_prod, sinoDomain_def, ← Measure.prod_restrict]
      have hm_p : Measurable (fun p : ℝ × ℝ ↦
          (∫⁻ t : ℝ, (Metric.ball 0 1).indicator
            (fun x ↦ ‖f₀ x‖ₑ) (p.2 • unitDir p.1 + t • unitPerp p.1)) * ‖g₀ p‖ₑ) :=
        (((hf₀_sm.measurable.eNorm.indicator measurableSet_ball).comp
          measurable_planarSlice).lintegral_prod_right').mul hg₀_sm.measurable.eNorm
      rw [lintegral_prod _ hm_p.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ico fun φ hφ ↦ ?_
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ Ioo (-1 : ℝ) 1
      · have hmem : (φ, s) ∈ sinoDomain := by rw [mem_sinoDomain_iff]; exact ⟨hφ, hs⟩
        rw [indicator_of_mem hs]
        have heq_t : (∫⁻ t : ℝ, ‖f₁ (s • unitDir φ + t • unitPerp φ)‖ₑ) =
            ∫⁻ t : ℝ, (Metric.ball 0 1).indicator
              (fun x ↦ ‖f₀ x‖ₑ) (s • unitDir φ + t • unitPerp φ) :=
          lintegral_congr fun t ↦ by
            by_cases hball : s • unitDir φ + t • unitPerp φ ∈
                Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 <;> simp [f₁, hball]
        rw [heq_t]
        simp [g₁, indicator_of_mem hmem]
      · have hnot : (φ, s) ∉ sinoDomain := by simp [sinoDomain_def, hs]
        simp [g₁, hnot, hs]
    rw [h_eq_sino]
    have hm1 : Measurable (fun p : ℝ × ℝ ↦
        ∫⁻ t : ℝ, (Metric.ball 0 1).indicator
          (fun x ↦ ‖f₀ x‖ₑ) (p.2 • unitDir p.1 + t • unitPerp p.1)) :=
      ((hf₀_sm.measurable.eNorm.indicator measurableSet_ball).comp
        measurable_planarSlice).lintegral_prod_right'
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq sinoMeasure holderConjugate_two
      hm1.aemeasurable hg₀_sm.measurable.eNorm.aemeasurable
    refine hcs.trans_lt (ENNReal.mul_lt_top ?_ ?_)
    · refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
      have h_l2 := lintegral_sq_radonFun_slice_le hf₀_sm.measurable.eNorm
      rw [← diskMeasure_def] at h_l2
      exact (h_l2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lintegral_sq_enorm_lt_top hf₀_mem))).ne
    · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lintegral_sq_enorm_lt_top hg₀_mem).ne
  have h_ae_phi : ∀ᵐ φ : ℝ ∂(volume.restrict (Ico (0 : ℝ) Real.pi)),
      Integrable (fun q : ℝ × ℝ ↦ f₁ (planarFrameEquiv (unitCircleMap φ) q) * g₁ (φ, q.1))
        (volume.prod volume) := by
    refine h_joint_int.prod_left_ae.mono fun φ hφ ↦ ?_
    dsimp only at hφ
    have h_emb : Integrable
        ((fun x : EuclideanSpace ℝ (Fin 2) ↦ f₁ x * g₁ (φ, ⟪x, unitDir φ⟫_ℝ)) ∘
          planarFrameEquiv (unitCircleMap φ)) (volume.prod volume) :=
      (MeasurePreserving.integrable_comp_emb (measurePreserving_planarFrameEquiv (unitCircleMap φ))
        (planarFrameEquiv (unitCircleMap φ)).measurableEmbedding).mpr hφ
    simpa only [Function.comp_def, inner_planarFrameEquiv_unitDir] using h_emb
  have hlhs_iter : ∫ p : ℝ × ℝ, radonFun f₀ p * g₁ p =
      ∫ φ in Ico (0 : ℝ) Real.pi, ∫ s : ℝ, radonFun f₀ (φ, s) * g₁ (φ, s) := by
    rw [Measure.volume_eq_prod, integral_prod _ hprod_int, ← integral_indicator measurableSet_Ico]
    refine integral_congr_ae (.of_forall fun φ ↦ ?_)
    by_cases hφ : φ ∈ Ico (0 : ℝ) Real.pi
    · rw [indicator_of_mem hφ]
    · have h0 : ∀ s : ℝ, g₁ (φ, s) = 0 :=
        fun s ↦ indicator_of_notMem (by simp [sinoDomain_def, hφ]) _
      simp [hφ, h0]
  have hrhs_iter : ∫ x : EuclideanSpace ℝ (Fin 2), f₁ x * backprojFun g₁ x =
      ∫ φ in Ico (0 : ℝ) Real.pi,
        ∫ x : EuclideanSpace ℝ (Fin 2), f₁ x * g₁ (φ, ⟪x, unitDir φ⟫_ℝ) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ f₁ x * backprojFun g₁ x) =
        fun x ↦ ∫ φ in Ico (0 : ℝ) Real.pi, f₁ x * g₁ (φ, ⟪x, unitDir φ⟫_ℝ) := by
      ext x
      rw [backprojFun_apply, integral_const_mul]
    rw [heq, integral_integral_swap h_joint_int]
  rw [hlhs_iter, hrhs_iter]
  refine setIntegral_congr_ae measurableSet_Ico ?_
  rw [← ae_restrict_iff' measurableSet_Ico]
  filter_upwards [h_ae_phi] with φ hφ_int
  rw [← (measurePreserving_planarFrameEquiv (unitCircleMap φ)).integral_comp'
    (fun x ↦ f₁ x * g₁ (φ, ⟪x, unitDir φ⟫_ℝ))]
  simp_rw [inner_planarFrameEquiv_unitDir]
  rw [integral_prod _ hφ_int]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only
  rw [radonFun_apply, radonDiskFun_apply, realRadonTransform_apply, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [planarFrameEquiv_unitCircleMap_apply φ s t, unitPerp_def, unitDir_def]

/-- Exact adjoint identity $\mathcal{R}^* = \mathcal{R}^\dagger$ (Section 1, eq. (3)). -/
theorem backprojCLM_eq_adjoint : backprojCLM = radonCLM.adjoint := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro g f
  simpa only [real_inner_comm] using (inner_radonCLM_eq_inner_backprojCLM f g).symm

/-! ### Dense compactly-supported continuous subspaces in $L^2(\Omega)$ and $L^2(\mathcal{S})$ -/

/-- The subspace of $L^2(\Omega)$ represented by continuous functions vanishing outside a closed
disk $\overline{B(0, r)}$ with $0 < r < 1$. -/
noncomputable def diskCcSet : Set (Lp ℝ 2 diskMeasure) :=
  {u : Lp ℝ 2 diskMeasure | ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (r : ℝ),
    Continuous f ∧ r ∈ Ioo (0 : ℝ) 1 ∧ (∀ x, r ≤ ‖x‖ → f x = 0) ∧
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskMeasure] f}

@[simp]
theorem mem_diskCcSet_iff (u : Lp ℝ 2 diskMeasure) :
    u ∈ diskCcSet ↔
      ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (r : ℝ),
        Continuous f ∧ r ∈ Ioo (0 : ℝ) 1 ∧ (∀ x, r ≤ ‖x‖ → f x = 0) ∧
        (u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskMeasure] f := Iff.rfl

lemma diskCcSet_def :
    diskCcSet =
      {u : Lp ℝ 2 diskMeasure | ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (r : ℝ),
        Continuous f ∧ r ∈ Ioo (0 : ℝ) 1 ∧ (∀ x, r ≤ ‖x‖ → f x = 0) ∧
        (u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskMeasure] f} := by
  ext u
  rw [mem_diskCcSet_iff]
  rfl

/-- The subspace of $L^2(\mathcal{S})$ represented by continuous functions vanishing outside a
compact rectangle $[\eta, \pi - \eta] \times [-r, r]$ with $0 < \eta < \pi / 2$ and $0 < r < 1$. -/
noncomputable def sinoCcSet : Set (Lp ℝ 2 sinoMeasure) :=
  {v : Lp ℝ 2 sinoMeasure | ∃ (g : ℝ × ℝ → ℝ) (η r : ℝ),
    Continuous g ∧ η ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧ r ∈ Ioo (0 : ℝ) 1 ∧
    (∀ p, ¬(p.1 ∈ Icc η (Real.pi - η) ∧ p.2 ∈ Icc (-r) r) → g p = 0) ∧
    (v : ℝ × ℝ → ℝ) =ᵐ[sinoMeasure] g}

@[simp]
theorem mem_sinoCcSet_iff (v : Lp ℝ 2 sinoMeasure) :
    v ∈ sinoCcSet ↔
      ∃ (g : ℝ × ℝ → ℝ) (η r : ℝ),
        Continuous g ∧ η ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧ r ∈ Ioo (0 : ℝ) 1 ∧
        (∀ p, ¬(p.1 ∈ Icc η (Real.pi - η) ∧ p.2 ∈ Icc (-r) r) → g p = 0) ∧
        (v : ℝ × ℝ → ℝ) =ᵐ[sinoMeasure] g := Iff.rfl

lemma sinoCcSet_def :
    sinoCcSet =
      {v : Lp ℝ 2 sinoMeasure | ∃ (g : ℝ × ℝ → ℝ) (η r : ℝ),
        Continuous g ∧ η ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧ r ∈ Ioo (0 : ℝ) 1 ∧
        (∀ p, ¬(p.1 ∈ Icc η (Real.pi - η) ∧ p.2 ∈ Icc (-r) r) → g p = 0) ∧
        (v : ℝ × ℝ → ℝ) =ᵐ[sinoMeasure] g} := by
  ext v
  rw [mem_sinoCcSet_iff]
  rfl

private noncomputable def trapCutoff (a b c d t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - a) / (b - a)) ((d - t) / (d - c))))

private lemma continuous_trapCutoff (a b c d : ℝ) : Continuous (trapCutoff a b c d) := by
  unfold trapCutoff
  fun_prop

private lemma trapCutoff_nonneg (a b c d t : ℝ) : 0 ≤ trapCutoff a b c d t :=
  le_max_left 0 _

private lemma trapCutoff_le_one (a b c d t : ℝ) : trapCutoff a b c d t ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private lemma trapCutoff_eq_one_of_mem_Icc {a b c d t : ℝ} (hab : a < b) (hcd : c < d)
    (ht : t ∈ Icc b c) : trapCutoff a b c d t = 1 := by
  have h1 : 1 ≤ (t - a) / (b - a) := (one_le_div (sub_pos.mpr hab)).mpr (by linarith [ht.1])
  have h2 : 1 ≤ (d - t) / (d - c) := (one_le_div (sub_pos.mpr hcd)).mpr (by linarith [ht.2])
  simp [trapCutoff, min_eq_left (le_min h1 h2)]

private lemma trapCutoff_eq_zero_of_notMem_Icc {a b c d t : ℝ} (hab : a < b) (hcd : c < d)
    (ht : t ∉ Icc a d) : trapCutoff a b c d t = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with hlt | hgt
  · have h1 : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp [trapCutoff, (min_le_right _ _).trans ((min_le_left _ _).trans h1)]
  · have h1 : (d - t) / (d - c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp [trapCutoff, (min_le_right _ _).trans ((min_le_right _ _).trans h1)]

private lemma exists_nat_measure_mul_rpow_lt {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {B : ℕ → Set α} (hB_meas : ∀ n, MeasurableSet (B n))
    (hB_anti : Antitone B) (hB_inter : (⋂ n : ℕ, B n) = ∅) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ENNReal.ofReal C * μ (B n) ^ (1 / 2 : ℝ) < ENNReal.ofReal (ε / 2) := by
  have ht := tendsto_measure_iInter_atTop (fun n ↦ (hB_meas n).nullMeasurableSet) hB_anti
    ⟨0, measure_ne_top μ _⟩
  rw [hB_inter, measure_empty] at ht
  have h_lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal C * μ (B n) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos ENNReal.ofReal_ne_top (by norm_num)).comp ht
  exact (h_lim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))).exists

private lemma dist_toLp_cutoff_lt {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {u : Lp ℝ 2 μ} (g : BoundedContinuousFunction α ℝ) {ε : ℝ}
    (hu : dist u (BoundedContinuousFunction.toLp 2 μ ℝ g) < ε / 2)
    {χ : α → ℝ} (hχ_cont : Continuous χ) (hχ_nn : ∀ x, 0 ≤ χ x) (hχ_le : ∀ x, χ x ≤ 1)
    {E : Set α} (hE_meas : MeasurableSet E) (hE_eq : ∀ᵐ x ∂μ, x ∉ E → χ x = 1)
    (h_small : ENNReal.ofReal (‖g‖ + 1) * μ E ^ (1 / 2 : ℝ) < ENNReal.ofReal (ε / 2))
    (hε : 0 < ε) :
    ∃ hh_mem : MemLp (fun x ↦ χ x * g x) 2 μ,
      dist (hh_mem.toLp (fun x ↦ χ x * g x)) u < ε := by
  let h : α → ℝ := fun x ↦ χ x * g x
  let C : ℝ := ‖g‖ + 1
  have hC_pos : 0 < C := by positivity
  have hh_cont : Continuous h := hχ_cont.mul g.continuous
  have hh_mem : MemLp h 2 μ := MemLp.of_bound hh_cont.aestronglyMeasurable C (.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_nn x)]
    calc χ x * |g x| ≤ 1 * ‖g‖ :=
          mul_le_mul (hχ_le x) (g.norm_coe_le_norm x) (abs_nonneg _) zero_le_one
      _ ≤ C := by linarith [norm_nonneg g])
  refine ⟨hh_mem, ?_⟩
  let gLp := BoundedContinuousFunction.toLp 2 μ ℝ g
  let w := hh_mem.toLp h
  have h_ae_sub : (fun x ↦ ((w - gLp : Lp ℝ 2 μ) : α → ℝ) x) =ᵐ[μ] fun x ↦ h x - g x := by
    filter_upwards [Lp.coeFn_sub w gLp, hh_mem.coeFn_toLp,
      BoundedContinuousFunction.coeFn_toLp 2 μ ℝ g] with x hx1 hx2 hx3
    simp only [Pi.sub_apply] at hx1 ⊢
    rw [hx1, hx2, hx3]
  have h_pt : ∀ᵐ x ∂μ, ‖h x - g x‖ ≤ ‖E.indicator (fun _ ↦ C) x‖ := by
    refine hE_eq.mono fun x hx ↦ ?_
    by_cases hxE : x ∈ E
    · rw [indicator_of_mem hxE, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hC_pos,
        show h x - g x = (χ x - 1) * g x by dsimp [h]; ring, abs_mul,
        abs_of_nonpos (by linarith [hχ_le x])]
      calc -(χ x - 1) * |g x| = (1 - χ x) * |g x| := by ring
        _ ≤ 1 * ‖g‖ :=
            mul_le_mul (by linarith [hχ_nn x]) (g.norm_coe_le_norm x) (abs_nonneg _) zero_le_one
        _ ≤ C := by linarith [norm_nonneg g]
    · simp [h, hx hxE]
  have h_elp : eLpNorm (fun x ↦ h x - g x) 2 μ < ENNReal.ofReal (ε / 2) := by
    calc eLpNorm (fun x ↦ h x - g x) 2 μ
        ≤ eLpNorm (E.indicator (fun _ ↦ C)) 2 μ :=
          eLpNorm_mono_ae (hh_cont.aestronglyMeasurable.sub g.continuous.aestronglyMeasurable) h_pt
      _ = ENNReal.ofReal ‖C‖ * μ E ^ (1 / 2 : ℝ) := by
          rw [eLpNorm_indicator_const hE_meas.nullMeasurableSet (by norm_num) (by norm_num),
            ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
      _ = ENNReal.ofReal C * μ E ^ (1 / 2 : ℝ) := by rw [Real.norm_eq_abs, abs_of_pos hC_pos]
      _ < ENNReal.ofReal (ε / 2) := h_small
  have h_dist : dist w gLp < ε / 2 := by
    rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae h_ae_sub]
    have h_toReal := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top h_elp
    rwa [ENNReal.toReal_ofReal (half_pos hε).le] at h_toReal
  exact (dist_triangle w gLp u).trans_lt (by rw [dist_comm gLp u]; linarith)

/-- Density of `diskCcSet` in $L^2(\Omega)$. -/
theorem dense_diskCcSet : Dense diskCcSet := by
  rw [Metric.dense_iff]
  intro u ε hε
  obtain ⟨g, hg⟩ := (BoundedContinuousFunction.toLp_denseRange ℝ diskMeasure ℝ
    (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).exists_dist_lt u (half_pos hε)
  let rSeq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  let A : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun n ↦ Metric.ball 0 1 \ Metric.closedBall 0 (rSeq n)
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) :=
    fun _ ↦ measurableSet_ball.diff measurableSet_closedBall
  have hA_anti : Antitone A := fun m n hmn ↦ sdiff_subset_sdiff_right
    (Metric.closedBall_subset_closedBall (sub_le_sub_left
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)) 1))
  have hA_inter : (⋂ n : ℕ, A n) = ∅ := by
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    by_cases hx : ‖x‖ < 1
    · obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖x‖))
      refine ⟨n, fun hmem ↦ ?_⟩
      have hnot : ¬(‖x‖ ≤ rSeq n) := by
        simpa [A, Metric.mem_closedBall, dist_zero_right] using hmem.2
      have h1 : 0 < 1 - ‖x‖ := sub_pos.mpr hx
      have h3 : 1 / ((n : ℝ) + 2) < 1 - ‖x‖ := by
        rw [div_lt_iff₀ (by positivity)]
        have h4 : 1 < (n : ℝ) * (1 - ‖x‖) := (div_lt_iff₀ h1).mp hn
        nlinarith
      linarith [show rSeq n = 1 - 1 / ((n : ℝ) + 2) from rfl]
    · exact ⟨0, fun hmem ↦ hx (by simpa [A, Metric.mem_ball, dist_zero_right] using hmem.1)⟩
  obtain ⟨n, hn⟩ := exists_nat_measure_mul_rpow_lt diskMeasure hA_meas hA_anti hA_inter (‖g‖ + 1) hε
  let r₀ : ℝ := rSeq n
  let r₁ : ℝ := (r₀ + 1) / 2
  have hr₀_pos : 0 < r₀ := by
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith [show r₀ = 1 - 1 / ((n : ℝ) + 2) from rfl]
  have hr₀_lt_one : r₀ < 1 := by
    have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith [show r₀ = 1 - 1 / ((n : ℝ) + 2) from rfl]
  have hr₀_lt_r₁ : r₀ < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt_one : r₁ < 1 := by dsimp [r₁]; linarith
  let χ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ trapCutoff (-1) 0 r₀ r₁ ‖x‖
  have hχ_cont : Continuous χ := (continuous_trapCutoff (-1) 0 r₀ r₁).comp continuous_norm
  have hA_eq : ∀ᵐ x ∂diskMeasure, x ∉ A n → χ x = 1 := by
    rw [diskMeasure_def, ae_restrict_iff' measurableSet_ball]
    refine .of_forall fun x hx hnotA ↦ ?_
    have hcb : ‖x‖ ≤ r₀ := by
      have : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₀ :=
        by_contra fun h ↦ hnotA ⟨hx, h⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    exact trapCutoff_eq_one_of_mem_Icc (by norm_num) hr₀_lt_r₁ ⟨norm_nonneg x, hcb⟩
  obtain ⟨hf_mem, h_dist⟩ := dist_toLp_cutoff_lt g hg hχ_cont
    (fun _ ↦ trapCutoff_nonneg _ _ _ _ _) (fun _ ↦ trapCutoff_le_one _ _ _ _ _)
    (hA_meas n) hA_eq hn hε
  refine ⟨hf_mem.toLp _, h_dist, ?_⟩
  rw [mem_diskCcSet_iff]
  refine ⟨fun x ↦ χ x * g x, r₁, hχ_cont.mul g.continuous, ⟨by linarith, hr₁_lt_one⟩,
    fun x hx ↦ ?_, hf_mem.coeFn_toLp⟩
  have h1 : (r₁ - ‖x‖) / (r₁ - r₀) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hr₀_lt_r₁).le
  have hcut : trapCutoff (-1) 0 r₀ r₁ ‖x‖ = 0 := by
    simp [trapCutoff, (min_le_right _ _).trans ((min_le_right _ _).trans h1)]
  simp [χ, hcut]

/-- Density of `sinoCcSet` in $L^2(\mathcal{S})$. -/
theorem dense_sinoCcSet : Dense sinoCcSet := by
  rw [Metric.dense_iff]
  intro v ε hε
  obtain ⟨g, hg⟩ := (BoundedContinuousFunction.toLp_denseRange ℝ sinoMeasure ℝ
    (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).exists_dist_lt v (half_pos hε)
  let ηSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let rSeq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  let K : ℕ → Set (ℝ × ℝ) := fun n ↦ Icc (ηSeq n) (Real.pi - ηSeq n) ×ˢ Icc (-rSeq n) (rSeq n)
  let S₀ : Set (ℝ × ℝ) := Ioo (0 : ℝ) Real.pi ×ˢ Ioo (-1 : ℝ) 1
  let B : ℕ → Set (ℝ × ℝ) := fun n ↦ S₀ \ K n
  have hK_meas : ∀ n : ℕ, MeasurableSet (K n) :=
    fun _ ↦ measurableSet_Icc.prod measurableSet_Icc
  have hB_meas : ∀ n : ℕ, MeasurableSet (B n) :=
    fun n ↦ (measurableSet_Ioo.prod measurableSet_Ioo).diff (hK_meas n)
  have hB_anti : Antitone B := fun m n hmn ↦ by
    have hη : ηSeq n ≤ ηSeq m :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
    have hr : rSeq m ≤ rSeq n := sub_le_sub_left hη 1
    exact sdiff_subset_sdiff_right
      (prod_mono (Icc_subset_Icc hη (by linarith)) (Icc_subset_Icc (by linarith) hr))
  have hB_inter : (⋂ n : ℕ, B n) = ∅ := by
    ext p
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    by_cases hp : p ∈ S₀
    · obtain ⟨⟨hp1_pos, hp1_lt⟩, ⟨hp2_gt, hp2_lt⟩⟩ := hp
      let δ : ℝ := min (min p.1 (Real.pi - p.1)) (min (1 + p.2) (1 - p.2))
      have hδ_pos : 0 < δ :=
        lt_min (lt_min hp1_pos (sub_pos.mpr hp1_lt)) (lt_min (by linarith) (sub_pos.mpr hp2_lt))
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
      refine ⟨n, fun hmem ↦ hmem.2 ?_⟩
      have h_inv : 1 / ((n : ℝ) + 2) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have h4 : 1 < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn
        nlinarith
      have hδ1 : δ ≤ p.1 := (min_le_left _ _).trans (min_le_left _ _)
      have hδ2 : δ ≤ Real.pi - p.1 := (min_le_left _ _).trans (min_le_right _ _)
      have hδ3 : δ ≤ 1 + p.2 := (min_le_right _ _).trans (min_le_left _ _)
      have hδ4 : δ ≤ 1 - p.2 := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨⟨by linarith [show ηSeq n = 1 / ((n : ℝ) + 2) from rfl],
        by linarith [show ηSeq n = 1 / ((n : ℝ) + 2) from rfl]⟩,
        ⟨by linarith [show -rSeq n = -(1 - 1 / ((n : ℝ) + 2)) from rfl],
        by linarith [show rSeq n = 1 - 1 / ((n : ℝ) + 2) from rfl]⟩⟩
    · exact ⟨0, fun hmem ↦ hp hmem.1⟩
  obtain ⟨n, hn⟩ := exists_nat_measure_mul_rpow_lt sinoMeasure hB_meas hB_anti hB_inter (‖g‖ + 1) hε
  let η₀ : ℝ := ηSeq n
  let r₀ : ℝ := rSeq n
  let η₁ : ℝ := η₀ / 2
  let r₁ : ℝ := (r₀ + 1) / 2
  have hη₀_pos : 0 < η₀ := one_div_pos.mpr (by positivity)
  have hη₀_le : η₀ ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hr₀_eq : r₀ = 1 - η₀ := rfl
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hη₁_pos : 0 < η₁ := by dsimp [η₁]; linarith
  have hη₁_lt : η₁ < η₀ := by dsimp [η₁]; linarith
  have hη₀_mid : η₀ < Real.pi - η₀ := by linarith
  have hη_hi : Real.pi - η₀ < Real.pi - η₁ := by linarith
  have hη_ord : η₁ < η₀ ∧ η₀ < Real.pi - η₀ ∧ Real.pi - η₀ < Real.pi - η₁ :=
    ⟨hη₁_lt, hη₀_mid, hη_hi⟩
  have hr₀_pos : 0 < r₀ := by linarith
  have hr₀_lt_one : r₀ < 1 := by linarith
  have hr₁_lt_one : r₁ < 1 := by dsimp [r₁]; linarith
  have hr_ord : -r₁ < -r₀ ∧ -r₀ < r₀ ∧ r₀ < r₁ := by
    dsimp [r₁]
    exact ⟨by linarith, by linarith, by linarith⟩
  let χ : ℝ × ℝ → ℝ :=
    fun p ↦ trapCutoff η₁ η₀ (Real.pi - η₀) (Real.pi - η₁) p.1 * trapCutoff (-r₁) (-r₀) r₀ r₁ p.2
  have hχ_cont : Continuous χ :=
    ((continuous_trapCutoff _ _ _ _).comp continuous_fst).mul
      ((continuous_trapCutoff _ _ _ _).comp continuous_snd)
  have h_null_edge : sinoMeasure ({(0 : ℝ)} ×ˢ Ioo (-1 : ℝ) 1) = 0 := by
    refine le_antisymm ?_ zero_le
    rw [sinoMeasure_def,
      Measure.restrict_apply ((measurableSet_singleton _).prod measurableSet_Ioo)]
    refine (measure_mono inter_subset_left).trans_eq ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have h_sino_diff_le : sinoMeasure (sinoDomain \ K n) ≤ sinoMeasure (B n) := by
    have hsub : sinoDomain \ K n ⊆ ({(0 : ℝ)} ×ˢ Ioo (-1 : ℝ) 1) ∪ B n := by
      rintro ⟨φ, s⟩ ⟨hp, hnotK⟩
      rw [mem_sinoDomain_iff] at hp
      rcases eq_or_lt_of_le hp.1.1 with rfl | hφ_pos
      · exact Or.inl ⟨mem_singleton 0, hp.2⟩
      · exact Or.inr ⟨⟨⟨hφ_pos, hp.1.2⟩, hp.2⟩, hnotK⟩
    calc sinoMeasure (sinoDomain \ K n)
        ≤ sinoMeasure (({(0 : ℝ)} ×ˢ Ioo (-1 : ℝ) 1) ∪ B n) := measure_mono hsub
      _ ≤ sinoMeasure ({(0 : ℝ)} ×ˢ Ioo (-1 : ℝ) 1) + sinoMeasure (B n) :=
          measure_union_le _ _
      _ = sinoMeasure (B n) := by rw [h_null_edge, zero_add]
  have h_small : ENNReal.ofReal (‖g‖ + 1) * sinoMeasure (sinoDomain \ K n) ^ (1 / 2 : ℝ) <
      ENNReal.ofReal (ε / 2) :=
    (mul_le_mul_right (ENNReal.rpow_le_rpow h_sino_diff_le (by norm_num)) _).trans_lt hn
  have hK_eq : ∀ᵐ p ∂sinoMeasure, p ∉ sinoDomain \ K n → χ p = 1 := by
    rw [sinoMeasure_def, ae_restrict_iff' measurableSet_sinoDomain]
    refine .of_forall fun p hp hnot ↦ ?_
    have hpK : p ∈ K n := by_contra fun hmem ↦ hnot ⟨hp, hmem⟩
    simp [χ, trapCutoff_eq_one_of_mem_Icc hη_ord.1 hη_ord.2.2 hpK.1,
      trapCutoff_eq_one_of_mem_Icc hr_ord.1 hr_ord.2.2 hpK.2]
  have hχ_le : ∀ p : ℝ × ℝ, χ p ≤ 1 := fun p ↦
    calc χ p
        ≤ 1 * trapCutoff (-r₁) (-r₀) r₀ r₁ p.2 :=
          mul_le_mul_of_nonneg_right (trapCutoff_le_one _ _ _ _ _) (trapCutoff_nonneg _ _ _ _ _)
      _ ≤ 1 := by rw [one_mul]; exact trapCutoff_le_one _ _ _ _ _
  obtain ⟨hh_mem, h_dist⟩ := dist_toLp_cutoff_lt g hg hχ_cont
    (fun _ ↦ mul_nonneg (trapCutoff_nonneg _ _ _ _ _) (trapCutoff_nonneg _ _ _ _ _))
    hχ_le (measurableSet_sinoDomain.diff (hK_meas n)) hK_eq h_small hε
  refine ⟨hh_mem.toLp _, h_dist, ?_⟩
  rw [mem_sinoCcSet_iff]
  refine ⟨fun p ↦ χ p * g p, η₁, r₁, hχ_cont.mul g.continuous,
    ⟨hη₁_pos, by linarith⟩, ⟨by linarith, hr₁_lt_one⟩, fun p hp ↦ ?_, hh_mem.coeFn_toLp⟩
  rw [not_and_or] at hp
  rcases hp with hp1 | hp2
  · simp [χ, trapCutoff_eq_zero_of_notMem_Icc hη_ord.1 hη_ord.2.2 hp1]
  · simp [χ, trapCutoff_eq_zero_of_notMem_Icc hr_ord.1 hr_ord.2.2 hp2]

end Papers.arxiv_2501_11451
