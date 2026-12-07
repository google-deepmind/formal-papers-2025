module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: De-xuan Xu, Zhun Gou, Nan-jing Huang,
   "Linear-quadratic stochastic nonzero-sum differential games between graphon teams",
   arXiv:2506.11468, https://arxiv.org/abs/2506.11468. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11468.C12ItoStep

import PaperLib.Probability.VariationalSPDE.CylindricalQuadVar

/-!
# Integrability and Asymptotic Vanishing of Dyadic Itô Discretization Errors

Establishes `L¹(μP)` integrability and `L¹`-expectation convergence to `0` as the dyadic
refinement `m → ∞` for all six dyadic discretization error terms `c12Error1`–`c12Error5`,
including the second-order Taylor remainder via Hilbert–Schmidt quadratic variation convergence,
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.11468».c12Error_integrable`: `L¹(μP)` integrability of all six dyadic
  discretization errors at every dyadic level `m`.
* `Papers.«arxiv-2506.11468».c12_lim_helpers`: `Tendsto (fun m ↦ ∫ ω, c12Error* m ω ∂μP) atTop
  (𝓝 0)` for all six dyadic error terms.

## Source correspondence

Cites `LQSNDGBGFT.tex` (`arXiv:2506.11468v1`):
* Proposition 2.1, lines 231–239: convergence of dyadic Itô approximation sums used to prove
  Eq. (5).

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory ContinuousLinearMap Filter Set
open scoped NNReal ENNReal InnerProductSpace lp Topology Interval

namespace Papers.arxiv_2506_11468

variable {Ω κ₁ κ₂ : Type*} {mΩ : MeasurableSpace Ω}

/-! ### Section 1: Dominated convergence and shared pathwise error bounds -/

private lemma tendsto_integral_of_ae_tendsto_zero_of_le_add_L1
    {μ : Measure Ω} {f g : ℕ → Ω → ℝ} {g₀ : Ω → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) μ)
    (hg_meas : ∀ n, AEStronglyMeasurable (g n) μ)
    (hg_nn : ∀ n ω, 0 ≤ g n ω)
    (hg_int : ∀ n, Integrable (g n) μ)
    (hg0_nn : ∀ ω, 0 ≤ g₀ ω)
    (hg0_int : Integrable g₀ μ)
    (hbound : ∀ n, ∀ᵐ ω ∂μ, |f n ω| ≤ g n ω + g₀ ω)
    (hf_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 0))
    (hg_tendsto : Tendsto (fun n ↦ ∫ ω, g n ω ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, f n ω ∂μ) atTop (𝓝 0) := by
  have hf_abs_int (n : ℕ) : Integrable (fun ω ↦ |f n ω|) μ :=
    ((hg_int n).add hg0_int).mono' (hf_meas n).norm (by
      filter_upwards [hbound n] with ω hω
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hω)
  have hlim_abs : Tendsto (fun n ↦ ∫ ω, |f n ω| ∂μ) atTop (𝓝 0) := by
    let I₀ := ∫ ω, g₀ ω ∂μ
    have hI₀_nn : 0 ≤ I₀ := integral_nonneg hg0_nn
    rcases eq_or_lt_of_le hI₀_nn with hI₀_zero | hI₀_pos
    · refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
        hg_tendsto
      calc ∫ ω, |f n ω| ∂μ ≤ ∫ ω, (g n ω + g₀ ω) ∂μ :=
            integral_mono_ae (hf_abs_int n) ((hg_int n).add hg0_int) (hbound n)
        _ = (∫ ω, g n ω ∂μ) + I₀ := integral_add (hg_int n) hg0_int
        _ = ∫ ω, g n ω ∂μ := by rw [← hI₀_zero, add_zero]
    · let h : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (g n ω + g₀ ω - |f n ω|)
      have hh_meas (n : ℕ) : AEMeasurable (h n) μ :=
        (((hg_meas n).aemeasurable.add hg0_int.aemeasurable).sub
          (hf_meas n).norm.aemeasurable).ennreal_ofReal
      have hfatou := MeasureTheory.lintegral_liminf_le' (u := (atTop : Filter ℕ)) hh_meas
      have hlhs : ENNReal.ofReal I₀ ≤ ∫⁻ ω, liminf (fun n ↦ h n ω) atTop ∂μ := by
        rw [ofReal_integral_eq_lintegral_ofReal hg0_int (Eventually.of_forall hg0_nn)]
        refine lintegral_mono_ae ?_
        filter_upwards [hf_ae] with ω hω
        have ht1 : Tendsto (fun n ↦ ENNReal.ofReal (g₀ ω - |f n ω|)) atTop
            (𝓝 (ENNReal.ofReal (g₀ ω))) :=
          ENNReal.continuous_ofReal.tendsto _ |>.comp
            (by simpa using tendsto_const_nhds.sub hω.norm)
        rw [← ht1.liminf_eq]
        exact liminf_le_liminf
          (Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal (by linarith [hg_nn n ω]))
      have hrhs (n : ℕ) : ∫⁻ ω, h n ω ∂μ =
          ENNReal.ofReal ((∫ ω, g n ω ∂μ) + I₀ - ∫ ω, |f n ω| ∂μ) := by
        have hi : Integrable (fun ω ↦ g n ω + g₀ ω - |f n ω|) μ :=
          ((hg_int n).fun_add hg0_int).sub (hf_abs_int n)
        rw [← ofReal_integral_eq_lintegral_ofReal hi
            (by filter_upwards [hbound n] with ω hω; exact sub_nonneg.mpr hω),
          integral_sub ((hg_int n).fun_add hg0_int) (hf_abs_int n),
          integral_add (hg_int n) hg0_int]
      simp_rw [hrhs] at hfatou
      have hle := hlhs.trans hfatou
      rw [Metric.tendsto_atTop]
      intro ε hε
      let δ := min (ε / 2) (I₀ / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hI₀_pos)
      have hlt : ENNReal.ofReal (I₀ - δ) < liminf (fun n ↦
          ENNReal.ofReal ((∫ ω, g n ω ∂μ) + I₀ - ∫ ω, |f n ω| ∂μ)) atTop :=
        lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff hI₀_pos |>.mpr (by linarith)) hle
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hlt)
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hg_tendsto.eventually (gt_mem_nhds hδ_pos))
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have h1 : I₀ - δ ≤ (∫ ω, g n ω ∂μ) + I₀ - ∫ ω, |f n ω| ∂μ :=
        (ENNReal.ofReal_le_ofReal_iff (by
          have : 0 ≤ (∫ ω, g n ω ∂μ) + I₀ - ∫ ω, |f n ω| ∂μ := by
            have hm := integral_mono_ae (hf_abs_int n) ((hg_int n).fun_add hg0_int) (hbound n)
            rw [integral_add (hg_int n) hg0_int] at hm; linarith
          exact this)).mp (hN₁ n (le_of_max_le_left hn)).le
      have h2 : ∫ ω, g n ω ∂μ < δ := hN₂ n (le_of_max_le_right hn)
      have h3 : 0 ≤ ∫ ω, |f n ω| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h3]
      linarith [min_le_left (ε / 2) (I₀ / 2)]
  refine squeeze_zero_norm (fun n ↦ ?_) hlim_abs
  rw [Real.norm_eq_abs]; exact abs_integral_le_integral_abs

private lemma dyadicTime_diff_sum (T : ℝ≥0) (m : ℕ) :
    (∑ k ∈ Finset.range (2 ^ m),
      ((dyadicTime T m (k + 1) : ℝ) - (dyadicTime T m k : ℝ))) = T := by
  rw [Finset.sum_range_sub (fun k ↦ (dyadicTime T m k : ℝ)), dyadicTime_zero, dyadicTime_pow]
  simp

private lemma one_sub_half_intervalIntegral : (∫ θ in (0 : ℝ)..1, (1 - θ)) = 1 / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun θ : ℝ ↦ θ - θ ^ 2 / 2) (f' := fun θ : ℝ ↦ 1 - θ)
    (fun θ _ ↦ ((hasDerivAt_id θ).sub
      (((hasDerivAt_pow 2 θ).div_const 2).congr_deriv (by ring))))
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
  rw [h]; norm_num

private lemma dyadicTime_coe_mem_Icc {T : ℝ≥0} {m k : ℕ} (hk : k ∈ Finset.range (2 ^ m)) :
    (dyadicTime T m k : ℝ) ∈ Icc (0 : ℝ) T :=
  ⟨(dyadicTime T m k).2, NNReal.coe_le_coe.mpr <|
    (dyadicTime_mono (T := T) m (Nat.le_succ k)).trans
      (dyadicTime_le (T := T) (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))⟩

private lemma e1_norm_le {T : ℝ≥0} {x : ℝ≥0 → Ω → JointStateSpace}
    (hx_cont : ∀ ω, ContinuousOn (fun r : ℝ≥0 ↦ x r ω) (Iic T))
    {Vt : ℝ → JointStateSpace → ℝ}
    (hVt_cont : ContinuousOn (fun p : ℝ × JointStateSpace ↦ Vt p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ))
    {Ct : ℝ} (hCt_nn : 0 ≤ Ct)
    (hCt : ∀ t ∈ Icc (0 : ℝ) T, ∀ y, |Vt t y| ≤ Ct * (1 + ‖y‖ ^ 2))
    (m : ℕ) (ω : Ω) :
    |c12Error1 T Vt x m ω| ≤
      2 * Ct * (T : ℝ) * (1 + (sSup ((fun r : ℝ≥0 ↦ ‖x r ω‖) '' Iic T)) ^ 2) := by
  let Sx : ℝ := sSup ((fun r : ℝ≥0 ↦ ‖x r ω‖) '' Iic T)
  have hterm (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
      |∫ s in Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ),
          (Vt s (x (dyadicTime T m (k + 1)) ω) - Vt s (x s.toNNReal ω))| ≤
        ((dyadicTime T m (k + 1) : ℝ) - (dyadicTime T m k : ℝ)) * (2 * Ct * (1 + Sx ^ 2)) := by
    have hk_lt := Finset.mem_range.mp hk
    have hab : dyadicTime T m k ≤ dyadicTime T m (k + 1) :=
      dyadicTime_mono (T := T) m (Nat.le_succ k)
    have hbT : dyadicTime T m (k + 1) ≤ T := dyadicTime_le (T := T) (Nat.succ_le_of_lt hk_lt)
    have hsub : Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ) ⊆ Icc (0 : ℝ) T :=
      Ioc_subset_Icc_self.trans
        (Icc_subset_Icc (dyadicTime T m k).2 (NNReal.coe_le_coe.mpr hbT))
    have hcont : ContinuousOn
        (fun s ↦ Vt s (x (dyadicTime T m (k + 1)) ω) - Vt s (x s.toNNReal ω))
        (Icc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ)) :=
      (hVt_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨Icc_subset_Icc (dyadicTime T m k).2 (NNReal.coe_le_coe.mpr hbT) hs,
          mem_univ _⟩).sub
        (hVt_cont.comp (continuousOn_id.prodMk
          ((hx_cont ω).comp continuous_real_toNNReal.continuousOn
            fun s (hs : s ∈ Icc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ)) ↦
              Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans (NNReal.coe_le_coe.mpr hbT))))
          fun s hs ↦ ⟨Icc_subset_Icc (dyadicTime T m k).2 (NNReal.coe_le_coe.mpr hbT) hs,
            mem_univ _⟩)
    refine (abs_integral_le_integral_abs).trans ?_
    refine (setIntegral_mono_on (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).abs
      (integrableOn_const (C := 2 * Ct * (1 + Sx ^ 2)) (hs := by simp [Real.volume_Ioc]))
      measurableSet_Ioc fun s hs ↦ ?_).trans_eq ?_
    · have hx1 := norm_le_sSup_image_Iic hbT (hx_cont ω)
      have hxs := norm_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr (hsub hs).2) (hx_cont ω)
      have h1 : |Vt s (x (dyadicTime T m (k + 1)) ω)| ≤ Ct * (1 + Sx ^ 2) :=
        (hCt s (hsub hs) _).trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hx1 2)) hCt_nn)
      have h2 : |Vt s (x s.toNNReal ω)| ≤ Ct * (1 + Sx ^ 2) :=
        (hCt s (hsub hs) _).trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hxs 2)) hCt_nn)
      have hsub_le := abs_sub (Vt s (x (dyadicTime T m (k + 1)) ω)) (Vt s (x s.toNNReal ω))
      linarith
    · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]
  rw [c12Error1_def]
  calc |∑ k ∈ Finset.range (2 ^ m),
        ∫ s in Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ),
          (Vt s (x (dyadicTime T m (k + 1)) ω) - Vt s (x s.toNNReal ω))|
      ≤ ∑ k ∈ Finset.range (2 ^ m),
          |∫ s in Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ),
            (Vt s (x (dyadicTime T m (k + 1)) ω) - Vt s (x s.toNNReal ω))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (2 ^ m),
          ((dyadicTime T m (k + 1) : ℝ) - (dyadicTime T m k : ℝ)) * (2 * Ct * (1 + Sx ^ 2)) :=
        Finset.sum_le_sum hterm
    _ = 2 * Ct * (T : ℝ) * (1 + Sx ^ 2) := by
        rw [← Finset.sum_mul, dyadicTime_diff_sum]; ring

private lemma e2_interval_integrableOn {T : ℝ≥0}
    {x : ℝ≥0 → Ω → JointStateSpace}
    (hx_cont : ∀ ω, ContinuousOn (fun r : ℝ≥0 ↦ x r ω) (Iic T))
    {b₀ : ℝ≥0 → Ω → JointStateSpace} {V : ℝ → JointStateSpace → ℝ}
    (hVx_cont : ContinuousOn
      (fun p : ℝ × JointStateSpace ↦ stateGrad (V p.1) p.2) (Icc (0 : ℝ) T ×ˢ univ))
    {m k : ℕ} {ω : Ω} (hbT : dyadicTime T m (k + 1) ≤ T)
    (hb1 : IntegrableOn (fun s : ℝ ↦ b₀ s.toNNReal ω) (Icc (0 : ℝ) T)) :
    IntegrableOn (fun s : ℝ ↦
        ⟪stateGrad (V (dyadicTime T m k : ℝ)) (x (dyadicTime T m k) ω) -
          stateGrad (V s) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ)
      (Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ)) := by
  have hsub : Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ) ⊆ Icc (0 : ℝ) T :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc (dyadicTime T m k).2 (NNReal.coe_le_coe.mpr hbT))
  have hdiff_cont : ContinuousOn (fun s : ℝ ↦
      stateGrad (V (dyadicTime T m k : ℝ)) (x (dyadicTime T m k) ω) -
        stateGrad (V s) (x s.toNNReal ω))
      (Icc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ)) :=
    continuousOn_const.sub (hVx_cont.comp (continuousOn_id.prodMk
      ((hx_cont ω).comp continuous_real_toNNReal.continuousOn
        fun s (hs : s ∈ Icc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ)) ↦
          Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans (NNReal.coe_le_coe.mpr hbT))))
      fun s hs ↦ ⟨Icc_subset_Icc (dyadicTime T m k).2 (NNReal.coe_le_coe.mpr hbT) hs, mem_univ _⟩)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hdiff_cont
  refine ((hb1.mono_set hsub).norm.const_mul (max M 0)).mono'
    ((hdiff_cont.aestronglyMeasurable measurableSet_Icc |>.mono_set
      Ioc_subset_Icc_self).inner (hb1.mono_set hsub).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((hM s (Ioc_subset_Icc_self hs)).trans (le_max_left _ _)) (norm_nonneg _)))

private lemma e2_norm_le {T : ℝ≥0}
    {x : ℝ≥0 → Ω → JointStateSpace}
    (hx_cont : ∀ ω, ContinuousOn (fun r : ℝ≥0 ↦ x r ω) (Iic T))
    {b₀ : ℝ≥0 → Ω → JointStateSpace} {V : ℝ → JointStateSpace → ℝ}
    (hVx_cont : ContinuousOn
      (fun p : ℝ × JointStateSpace ↦ stateGrad (V p.1) p.2) (Icc (0 : ℝ) T ×ˢ univ))
    {Cx : ℝ} (hCx_nn : 0 ≤ Cx)
    (hCx : ∀ t ∈ Icc (0 : ℝ) T, ∀ y, ‖stateGrad (V t) y‖ ≤ Cx * (1 + ‖y‖))
    {m : ℕ} {ω : Ω}
    (hb1 : IntegrableOn (fun s : ℝ ↦ b₀ s.toNNReal ω) (Icc (0 : ℝ) T))
    (hj : (∫ s in Icc (0 : ℝ) T, ‖b₀ s.toNNReal ω‖) ^ 2 ≤
      (T : ℝ) * ∫ s in Icc (0 : ℝ) T, ‖b₀ s.toNNReal ω‖ ^ 2) :
    |c12Error2 T V x b₀ m ω| ≤
      (Cx * (1 + sSup ((fun r : ℝ≥0 ↦ ‖x r ω‖) '' Iic T))) ^ 2 +
        (T : ℝ) * ∫ s in Icc (0 : ℝ) T, ‖b₀ s.toNNReal ω‖ ^ 2 := by
  let Sx : ℝ := sSup ((fun r : ℝ≥0 ↦ ‖x r ω‖) '' Iic T)
  have hterm (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
      |∫ s in Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ),
          ⟪stateGrad (V (dyadicTime T m k : ℝ)) (x (dyadicTime T m k) ω) -
            stateGrad (V s) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ| ≤
        ∫ s in Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ),
          2 * Cx * (1 + Sx) * ‖b₀ s.toNNReal ω‖ := by
    have hk_lt := Finset.mem_range.mp hk
    have hab : dyadicTime T m k ≤ dyadicTime T m (k + 1) :=
      dyadicTime_mono (T := T) m (Nat.le_succ k)
    have hbT : dyadicTime T m (k + 1) ≤ T := dyadicTime_le (T := T) (Nat.succ_le_of_lt hk_lt)
    have haT := hab.trans hbT
    have hsub : Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ) ⊆ Icc (0 : ℝ) T :=
      Ioc_subset_Icc_self.trans
        (Icc_subset_Icc (dyadicTime T m k).2 (NNReal.coe_le_coe.mpr hbT))
    have hin_int := e2_interval_integrableOn hx_cont hVx_cont hbT hb1
    refine (abs_integral_le_integral_abs).trans ?_
    refine setIntegral_mono_on hin_int.abs ((hb1.mono_set hsub).norm.const_mul _)
      measurableSet_Ioc fun s hs ↦ ?_
    have hxk := norm_le_sSup_image_Iic haT (hx_cont ω)
    have hxs := norm_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr (hsub hs).2) (hx_cont ω)
    have ha_mem : (dyadicTime T m k : ℝ) ∈ Icc (0 : ℝ) T :=
      ⟨(dyadicTime T m k).2, NNReal.coe_le_coe.mpr haT⟩
    have h1 : ‖stateGrad (V (dyadicTime T m k : ℝ)) (x (dyadicTime T m k) ω)‖ ≤ Cx * (1 + Sx) :=
      (hCx _ ha_mem _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hxk) hCx_nn)
    have h2 : ‖stateGrad (V s) (x s.toNNReal ω)‖ ≤ Cx * (1 + Sx) :=
      (hCx s (hsub hs) _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hxs) hCx_nn)
    have htri := (norm_sub_le _ _).trans (add_le_add h1 h2)
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  rw [c12Error2_def]
  calc |∑ k ∈ Finset.range (2 ^ m),
        ∫ s in Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ),
          ⟪stateGrad (V (dyadicTime T m k : ℝ)) (x (dyadicTime T m k) ω) -
            stateGrad (V s) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ|
      ≤ ∑ k ∈ Finset.range (2 ^ m),
          |∫ s in Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ),
            ⟪stateGrad (V (dyadicTime T m k : ℝ)) (x (dyadicTime T m k) ω) -
              stateGrad (V s) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (2 ^ m),
          ∫ s in Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ),
            2 * Cx * (1 + Sx) * ‖b₀ s.toNNReal ω‖ :=
        Finset.sum_le_sum hterm
    _ = 2 * Cx * (1 + Sx) * ∫ s in Icc (0 : ℝ) T, ‖b₀ s.toNNReal ω‖ := by
        simp_rw [integral_const_mul, ← Finset.mul_sum, dyadic_Ioc_sum_eq m T hb1.norm]
    _ ≤ (Cx * (1 + Sx)) ^ 2 + (T : ℝ) * ∫ s in Icc (0 : ℝ) T, ‖b₀ s.toNNReal ω‖ ^ 2 := by
        have hcs : 2 * (Cx * (1 + Sx)) * (∫ s in Icc (0 : ℝ) T, ‖b₀ s.toNNReal ω‖) ≤
            (Cx * (1 + Sx)) ^ 2 + (∫ s in Icc (0 : ℝ) T, ‖b₀ s.toNNReal ω‖) ^ 2 := by
          linarith [sq_nonneg (Cx * (1 + Sx) - ∫ s in Icc (0 : ℝ) T, ‖b₀ s.toNNReal ω‖)]
        linarith

private lemma e3a_norm_le {P : TeamGameParams} {x₀ : JointStateSpace}
    {V : ℝ → JointStateSpace → ℝ} {Cxx : ℝ} (hCxx_nn : 0 ≤ Cxx)
    (hCxx : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y, ‖stateHessOp (V t) y‖ ≤ Cxx)
    {b₀ I x : ℝ≥0 → Ω → JointStateSpace} (m : ℕ) {ω : Ω}
    (hb1 : IntegrableOn (fun s : ℝ ↦ b₀ s.toNNReal ω) (Icc (0 : ℝ) P.T))
    (hb2 : IntegrableOn (fun s : ℝ ↦ ‖b₀ s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) P.T))
    (hω : ∀ r ≤ P.T, x r ω = x₀ + (∫ t in Icc (0 : ℝ) r, b₀ t.toNNReal ω) + I r ω) :
    |c12Error3a P.T V x b₀ m ω| ≤
      (1 / 2 : ℝ) * Cxx * ((P.T : ℝ) / (2 : ℝ) ^ m) *
        ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2 := by
  let ΔB : ℕ → JointStateSpace := fun k ↦
    ∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ), b₀ s.toNNReal ω
  have ⟨hΔB_le, _⟩ := dyadic_sum_db_dx_sq_le (I := I) m hb1 hb2 hω
  have hterm (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
      |⟪stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) (ΔB k),
          ΔB k⟫_ℝ| ≤ Cxx * ‖ΔB k‖ ^ 2 := by
    have hq := ((stateHessOp (V (dyadicTime P.T m k : ℝ))
        (x (dyadicTime P.T m k) ω)).le_opNorm (ΔB k)).trans
      (mul_le_mul_of_nonneg_right (hCxx _ (dyadicTime_coe_mem_Icc hk) _) (norm_nonneg _))
    exact (abs_real_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans_eq (by ring)
  rw [c12Error3a_def, abs_mul, abs_of_nonneg (by norm_num)]
  calc (1 / 2 : ℝ) * |∑ k ∈ Finset.range (2 ^ m),
        ⟪stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) (ΔB k), ΔB k⟫_ℝ|
      ≤ (1 / 2 : ℝ) * ∑ k ∈ Finset.range (2 ^ m),
          |⟪stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) (ΔB k),
            ΔB k⟫_ℝ| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∑ k ∈ Finset.range (2 ^ m), Cxx * ‖ΔB k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
    _ = (1 / 2 : ℝ) * Cxx * ∑ k ∈ Finset.range (2 ^ m), ‖ΔB k‖ ^ 2 := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (1 / 2 : ℝ) * Cxx *
          (((P.T : ℝ) / (2 : ℝ) ^ m) * ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hΔB_le (by positivity)
    _ = (1 / 2 : ℝ) * Cxx * ((P.T : ℝ) / (2 : ℝ) ^ m) *
          ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2 := by ring

private lemma e3b_norm_le {P : TeamGameParams} {x₀ : JointStateSpace}
    {V : ℝ → JointStateSpace → ℝ} {Cxx : ℝ} (hCxx_nn : 0 ≤ Cxx)
    (hCxx : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y, ‖stateHessOp (V t) y‖ ≤ Cxx)
    {b₀ I x : ℝ≥0 → Ω → JointStateSpace} (m : ℕ) {ω : Ω}
    (hb1 : IntegrableOn (fun s : ℝ ↦ b₀ s.toNNReal ω) (Icc (0 : ℝ) P.T))
    (hb2 : IntegrableOn (fun s : ℝ ↦ ‖b₀ s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) P.T))
    (hω : ∀ r ≤ P.T, x r ω = x₀ + (∫ t in Icc (0 : ℝ) r, b₀ t.toNNReal ω) + I r ω) :
    |c12Error3b P.T V x b₀ I m ω| ≤
      Cxx * Real.sqrt ((P.T : ℝ) / (2 : ℝ) ^ m * ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) *
        Real.sqrt (∑ k ∈ Finset.range (2 ^ m),
          ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2) := by
  let ΔB : ℕ → JointStateSpace := fun k ↦
    ∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ), b₀ s.toNNReal ω
  let ΔI : ℕ → JointStateSpace :=
    fun k ↦ I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω
  have ⟨hΔB_le, _⟩ := dyadic_sum_db_dx_sq_le (I := I) m hb1 hb2 hω
  have hterm (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
      |⟪stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) (ΔB k), ΔI k⟫_ℝ +
        ⟪stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) (ΔI k),
          ΔB k⟫_ℝ| ≤ 2 * Cxx * (‖ΔB k‖ * ‖ΔI k‖) := by
    have ha_mem := dyadicTime_coe_mem_Icc (T := P.T) hk
    have h1 : |⟪stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) (ΔB k),
          ΔI k⟫_ℝ| ≤ Cxx * ‖ΔB k‖ * ‖ΔI k‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (((stateHessOp (V (dyadicTime P.T m k : ℝ))
          (x (dyadicTime P.T m k) ω)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hCxx _ ha_mem _) (norm_nonneg _))) (norm_nonneg _))
    have h2 : |⟪stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) (ΔI k),
          ΔB k⟫_ℝ| ≤ Cxx * ‖ΔI k‖ * ‖ΔB k‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (((stateHessOp (V (dyadicTime P.T m k : ℝ))
          (x (dyadicTime P.T m k) ω)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hCxx _ ha_mem _) (norm_nonneg _))) (norm_nonneg _))
    have htri := abs_add_le
      ⟪stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) (ΔB k), ΔI k⟫_ℝ
      ⟪stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) (ΔI k), ΔB k⟫_ℝ
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (2 ^ m))
    (fun k ↦ ‖ΔB k‖) (fun k ↦ ‖ΔI k‖)
  have hsqrt_le : (∑ k ∈ Finset.range (2 ^ m), ‖ΔB k‖ * ‖ΔI k‖) ≤
      Real.sqrt (∑ k ∈ Finset.range (2 ^ m), ‖ΔB k‖ ^ 2) *
        Real.sqrt (∑ k ∈ Finset.range (2 ^ m), ‖ΔI k‖ ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  have hsqrt_B : Real.sqrt (∑ k ∈ Finset.range (2 ^ m), ‖ΔB k‖ ^ 2) ≤
      Real.sqrt ((P.T : ℝ) / (2 : ℝ) ^ m * ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) :=
    Real.sqrt_le_sqrt hΔB_le
  rw [c12Error3b_def, abs_mul, abs_of_nonneg (by norm_num)]
  calc (1 / 2 : ℝ) * |∑ k ∈ Finset.range (2 ^ m),
        (⟪stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) (ΔB k), ΔI k⟫_ℝ +
          ⟪stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) (ΔI k),
            ΔB k⟫_ℝ)|
      ≤ (1 / 2 : ℝ) * ∑ k ∈ Finset.range (2 ^ m), (2 * Cxx * (‖ΔB k‖ * ‖ΔI k‖)) :=
        mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)) (by norm_num)
    _ = Cxx * ∑ k ∈ Finset.range (2 ^ m), ‖ΔB k‖ * ‖ΔI k‖ := by
        rw [← Finset.mul_sum]; ring
    _ ≤ Cxx * (Real.sqrt (∑ k ∈ Finset.range (2 ^ m), ‖ΔB k‖ ^ 2) *
          Real.sqrt (∑ k ∈ Finset.range (2 ^ m), ‖ΔI k‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsqrt_le hCxx_nn
    _ ≤ Cxx * Real.sqrt ((P.T : ℝ) / (2 : ℝ) ^ m *
          ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) *
          Real.sqrt (∑ k ∈ Finset.range (2 ^ m), ‖ΔI k‖ ^ 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt_B (Real.sqrt_nonneg _))
          hCxx_nn

private lemma e4_interval_le {T : ℝ≥0} {V : ℝ → JointStateSpace → ℝ}
    (hVxx_cont : ContinuousOn
      (fun p : ℝ × JointStateSpace ↦ stateHessOp (V p.1) p.2) (Icc (0 : ℝ) T ×ˢ univ))
    {x : ℝ≥0 → Ω → JointStateSpace} {m k : ℕ} {ω : Ω}
    (ha_mem : (dyadicTime T m k : ℝ) ∈ Icc (0 : ℝ) T) (M : ℝ)
    (hM : ∀ θ ∈ Icc (0 : ℝ) 1,
      ‖stateHessOp (V (dyadicTime T m k : ℝ))
          ((1 - θ) • x (dyadicTime T m k) ω + θ • x (dyadicTime T m (k + 1)) ω) -
        stateHessOp (V (dyadicTime T m k : ℝ)) (x (dyadicTime T m k) ω)‖ ≤ M) :
    |∫ θ in (0 : ℝ)..1, (1 - θ) *
        ⟪(stateHessOp (V (dyadicTime T m k : ℝ))
              ((1 - θ) • x (dyadicTime T m k) ω + θ • x (dyadicTime T m (k + 1)) ω) -
            stateHessOp (V (dyadicTime T m k : ℝ)) (x (dyadicTime T m k) ω))
            (x (dyadicTime T m (k + 1)) ω - x (dyadicTime T m k) ω),
          x (dyadicTime T m (k + 1)) ω - x (dyadicTime T m k) ω⟫_ℝ| ≤
      (1 / 2 : ℝ) * M * ‖x (dyadicTime T m (k + 1)) ω - x (dyadicTime T m k) ω‖ ^ 2 := by
  let Δx := x (dyadicTime T m (k + 1)) ω - x (dyadicTime T m k) ω
  have hcont_int : Continuous fun θ : ℝ ↦ (1 - θ) *
      ⟪(stateHessOp (V (dyadicTime T m k : ℝ))
            ((1 - θ) • x (dyadicTime T m k) ω + θ • x (dyadicTime T m (k + 1)) ω) -
          stateHessOp (V (dyadicTime T m k : ℝ)) (x (dyadicTime T m k) ω)) Δx, Δx⟫_ℝ :=
    (continuous_const.sub continuous_id).mul
      ((((hVxx_cont.comp_continuous (continuous_const.prodMk
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)))
        fun _ ↦ ⟨ha_mem, mem_univ _⟩).sub continuous_const).clm_apply
        continuous_const).inner continuous_const)
  calc |∫ θ in (0 : ℝ)..1, (1 - θ) *
        ⟪(stateHessOp (V (dyadicTime T m k : ℝ))
              ((1 - θ) • x (dyadicTime T m k) ω + θ • x (dyadicTime T m (k + 1)) ω) -
            stateHessOp (V (dyadicTime T m k : ℝ)) (x (dyadicTime T m k) ω)) Δx, Δx⟫_ℝ|
      ≤ ∫ θ in (0 : ℝ)..1, |(1 - θ) *
          ⟪(stateHessOp (V (dyadicTime T m k : ℝ))
                ((1 - θ) • x (dyadicTime T m k) ω + θ • x (dyadicTime T m (k + 1)) ω) -
              stateHessOp (V (dyadicTime T m k : ℝ)) (x (dyadicTime T m k) ω)) Δx, Δx⟫_ℝ| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ θ in (0 : ℝ)..1, (1 - θ) * (M * ‖Δx‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hcont_int.norm.intervalIntegrable 0 1)
          (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
          fun θ hθ ↦ ?_
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ.2)]
        refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_)
          (sub_nonneg.mpr hθ.2)
        have hq := ((stateHessOp (V (dyadicTime T m k : ℝ))
            ((1 - θ) • x (dyadicTime T m k) ω + θ • x (dyadicTime T m (k + 1)) ω) -
            stateHessOp (V (dyadicTime T m k : ℝ)) (x (dyadicTime T m k) ω)).le_opNorm Δx).trans
          (mul_le_mul_of_nonneg_right (hM θ hθ) (norm_nonneg _))
        exact (mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans_eq (by ring)
    _ = (1 / 2 : ℝ) * M * ‖Δx‖ ^ 2 := by
        rw [intervalIntegral.integral_mul_const, one_sub_half_intervalIntegral]; ring

private lemma e4_norm_le {P : TeamGameParams} {x₀ : JointStateSpace}
    {V : ℝ → JointStateSpace → ℝ}
    (hVxx_cont : ContinuousOn
      (fun p : ℝ × JointStateSpace ↦ stateHessOp (V p.1) p.2) (Icc (0 : ℝ) P.T ×ˢ univ))
    {Cxx : ℝ} (hCxx_nn : 0 ≤ Cxx)
    (hCxx : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y, ‖stateHessOp (V t) y‖ ≤ Cxx)
    {b₀ I x : ℝ≥0 → Ω → JointStateSpace} (m : ℕ) {ω : Ω}
    (hb1 : IntegrableOn (fun s : ℝ ↦ b₀ s.toNNReal ω) (Icc (0 : ℝ) P.T))
    (hb2 : IntegrableOn (fun s : ℝ ↦ ‖b₀ s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) P.T))
    (hω : ∀ r ≤ P.T, x r ω = x₀ + (∫ t in Icc (0 : ℝ) r, b₀ t.toNNReal ω) + I r ω) :
    |c12Error4 P.T V x m ω| ≤
      Cxx * (2 * ((P.T : ℝ) / (2 : ℝ) ^ m) * (∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) +
        2 * ∑ k ∈ Finset.range (2 ^ m),
          ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2) := by
  have ⟨_, hΔx_le⟩ := dyadic_sum_db_dx_sq_le (I := I) m hb1 hb2 hω
  have hterm (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
      |∫ θ in (0 : ℝ)..1, (1 - θ) *
          ⟪(stateHessOp (V (dyadicTime P.T m k : ℝ))
                ((1 - θ) • x (dyadicTime P.T m k) ω + θ • x (dyadicTime P.T m (k + 1)) ω) -
              stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω))
              (x (dyadicTime P.T m (k + 1)) ω - x (dyadicTime P.T m k) ω),
            x (dyadicTime P.T m (k + 1)) ω - x (dyadicTime P.T m k) ω⟫_ℝ| ≤
        Cxx * ‖x (dyadicTime P.T m (k + 1)) ω - x (dyadicTime P.T m k) ω‖ ^ 2 := by
    have ha_mem := dyadicTime_coe_mem_Icc (T := P.T) hk
    refine (e4_interval_le hVxx_cont ha_mem (2 * Cxx) fun θ _ ↦ (norm_sub_le _ _).trans ?_).trans_eq
      (by ring)
    linarith [hCxx (dyadicTime P.T m k : ℝ) ha_mem
        ((1 - θ) • x (dyadicTime P.T m k) ω + θ • x (dyadicTime P.T m (k + 1)) ω),
      hCxx (dyadicTime P.T m k : ℝ) ha_mem (x (dyadicTime P.T m k) ω)]
  rw [c12Error4_def]
  calc |∑ k ∈ Finset.range (2 ^ m),
        ∫ θ in (0 : ℝ)..1, (1 - θ) *
          ⟪(stateHessOp (V (dyadicTime P.T m k : ℝ))
                ((1 - θ) • x (dyadicTime P.T m k) ω + θ • x (dyadicTime P.T m (k + 1)) ω) -
              stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω))
              (x (dyadicTime P.T m (k + 1)) ω - x (dyadicTime P.T m k) ω),
            x (dyadicTime P.T m (k + 1)) ω - x (dyadicTime P.T m k) ω⟫_ℝ|
      ≤ ∑ k ∈ Finset.range (2 ^ m),
          Cxx * ‖x (dyadicTime P.T m (k + 1)) ω - x (dyadicTime P.T m k) ω‖ ^ 2 :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = Cxx * ∑ k ∈ Finset.range (2 ^ m),
          ‖x (dyadicTime P.T m (k + 1)) ω - x (dyadicTime P.T m k) ω‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Cxx * (2 * ((P.T : ℝ) / (2 : ℝ) ^ m) * (∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) +
          2 * ∑ k ∈ Finset.range (2 ^ m),
            ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hΔx_le hCxx_nn

private lemma e5_interval_trace_continuousOn {P : TeamGameParams}
    (e₁ : HilbertBasis κ₁ ℝ TeamSpace) {lam₁ : κ₁ → ℝ}
    (hlam₁_nn : ∀ k, 0 ≤ lam₁ k) (hlam₁_sum : Summable lam₁)
    (e₂ : HilbertBasis κ₂ ℝ TeamSpace) {lam₂ : κ₂ → ℝ}
    (hlam₂_nn : ∀ k, 0 ≤ lam₂ k) (hlam₂_sum : Summable lam₂)
    {x : ℝ≥0 → Ω → JointStateSpace}
    (hx_cont : ∀ ω, ContinuousOn (fun r : ℝ≥0 ↦ x r ω) (Iic P.T))
    {V : ℝ → JointStateSpace → ℝ}
    (hVxx_cont : ContinuousOn
      (fun p : ℝ × JointStateSpace ↦ stateHessOp (V p.1) p.2) (Icc (0 : ℝ) P.T ×ˢ univ))
    {m k : ℕ} {ω : Ω} (hbT : dyadicTime P.T m (k + 1) ≤ P.T) :
    ContinuousOn (fun s : ℝ ↦
      ((stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) -
          stateHessOp (V s) (x s.toNNReal ω)) ∘L
        (noiseOp P ∘L jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum ∘L
          (noiseOp P).adjoint)).operatorTrace)
      (Icc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ)) := by
  have h1 : ContinuousOn (fun s : ℝ ↦
      stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) -
        stateHessOp (V s) (x s.toNNReal ω))
      (Icc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ)) :=
    continuousOn_const.sub (hVxx_cont.comp (continuousOn_id.prodMk
      ((hx_cont ω).comp continuous_real_toNNReal.continuousOn
        fun s (hs : s ∈ Icc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ)) ↦
          Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans (NNReal.coe_le_coe.mpr hbT))))
      fun s hs ↦ ⟨Icc_subset_Icc (dyadicTime P.T m k).2 (NNReal.coe_le_coe.mpr hbT) hs,
        mem_univ _⟩)
  exact (continuous_noiseCov_operatorTrace P e₁ hlam₁_nn hlam₁_sum
    e₂ hlam₂_nn hlam₂_sum).comp_continuousOn h1

private lemma e5_norm_le {P : TeamGameParams}
    (e₁ : HilbertBasis κ₁ ℝ TeamSpace) {lam₁ : κ₁ → ℝ}
    (hlam₁_nn : ∀ k, 0 ≤ lam₁ k) (hlam₁_sum : Summable lam₁)
    (e₂ : HilbertBasis κ₂ ℝ TeamSpace) {lam₂ : κ₂ → ℝ}
    (hlam₂_nn : ∀ k, 0 ≤ lam₂ k) (hlam₂_sum : Summable lam₂)
    {x : ℝ≥0 → Ω → JointStateSpace}
    (hx_cont : ∀ ω, ContinuousOn (fun r : ℝ≥0 ↦ x r ω) (Iic P.T))
    {V : ℝ → JointStateSpace → ℝ}
    (hVxx_cont : ContinuousOn
      (fun p : ℝ × JointStateSpace ↦ stateHessOp (V p.1) p.2) (Icc (0 : ℝ) P.T ×ˢ univ))
    {Cxx : ℝ} (hCxx : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y, ‖stateHessOp (V t) y‖ ≤ Cxx)
    (m : ℕ) (ω : Ω) :
    let Q := jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
    let Φ₀ := noiseOp P ∘L jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
    |c12Error5 P Q V x m ω| ≤ (P.T : ℝ) * (Φ₀.hilbertSchmidtNorm ^ 2 * Cxx) := by
  intro Q Φ₀
  let Nop := noiseOp P ∘L Q ∘L (noiseOp P).adjoint
  have hterm (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
      |∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
          ((stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) -
              stateHessOp (V s) (x s.toNNReal ω)) ∘L Nop).operatorTrace| ≤
        ((dyadicTime P.T m (k + 1) : ℝ) - (dyadicTime P.T m k : ℝ)) *
          (2 * Φ₀.hilbertSchmidtNorm ^ 2 * Cxx) := by
    have hk_lt := Finset.mem_range.mp hk
    have hab : dyadicTime P.T m k ≤ dyadicTime P.T m (k + 1) :=
      dyadicTime_mono (T := P.T) m (Nat.le_succ k)
    have hbT : dyadicTime P.T m (k + 1) ≤ P.T := dyadicTime_le (T := P.T) (Nat.succ_le_of_lt hk_lt)
    have haT := hab.trans hbT
    have hsub : Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ) ⊆ Icc (0 : ℝ) P.T :=
      Ioc_subset_Icc_self.trans
        (Icc_subset_Icc (dyadicTime P.T m k).2 (NNReal.coe_le_coe.mpr hbT))
    have htr_cont := e5_interval_trace_continuousOn e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
      hx_cont hVxx_cont (ω := ω) hbT
    refine (abs_integral_le_integral_abs).trans ?_
    refine (setIntegral_mono_on (htr_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).abs
      (integrableOn_const (C := 2 * Φ₀.hilbertSchmidtNorm ^ 2 * Cxx)
        (hs := by simp [Real.volume_Ioc])) measurableSet_Ioc
      fun s hs ↦ ?_).trans_eq ?_
    · have ha_mem : (dyadicTime P.T m k : ℝ) ∈ Icc (0 : ℝ) P.T :=
        ⟨(dyadicTime P.T m k).2, NNReal.coe_le_coe.mpr haT⟩
      have hno : ‖stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) -
          stateHessOp (V s) (x s.toNNReal ω)‖ ≤ 2 * Cxx :=
        (norm_sub_le _ _).trans (by
          linarith [hCxx _ ha_mem (x (dyadicTime P.T m k) ω), hCxx s (hsub hs) (x s.toNNReal ω)])
      exact (abs_noiseCov_operatorTrace_le P e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum _).trans
        ((mul_le_mul_of_nonneg_left hno (sq_nonneg _)).trans_eq (by ring))
    · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]
  rw [c12Error5_def, abs_mul, abs_of_nonneg (by norm_num)]
  calc (1 / 2 : ℝ) * |∑ k ∈ Finset.range (2 ^ m),
        ∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
          ((stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) -
              stateHessOp (V s) (x s.toNNReal ω)) ∘L Nop).operatorTrace|
      ≤ (1 / 2 : ℝ) * ∑ k ∈ Finset.range (2 ^ m),
          ((dyadicTime P.T m (k + 1) : ℝ) - (dyadicTime P.T m k : ℝ)) *
            (2 * Φ₀.hilbertSchmidtNorm ^ 2 * Cxx) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum hterm)) (by norm_num)
    _ = (P.T : ℝ) * (Φ₀.hilbertSchmidtNorm ^ 2 * Cxx) := by
        rw [← Finset.sum_mul, dyadicTime_diff_sum]; ring

private lemma integrable_sum_dyadic_inc_sq
    {P : TeamGameParams} {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω}
    {β : κ₁ ⊕ κ₂ → ℝ≥0 → Ω → ℝ}
    {e₁ : HilbertBasis κ₁ ℝ TeamSpace} {lam₁ : κ₁ → ℝ}
    {hlam₁_nn : ∀ k, 0 ≤ lam₁ k} {hlam₁_sum : Summable lam₁}
    {e₂ : HilbertBasis κ₂ ℝ TeamSpace} {lam₂ : κ₂ → ℝ}
    {hlam₂_nn : ∀ k, 0 ≤ lam₂ k} {hlam₂_sum : Summable lam₂}
    {I : ℝ≥0 → Ω → JointStateSpace}
    (hI : IsCylindricalHSWienerIntegral ℱ μP β (jointBasis e₁ e₂) P.T
      (fun _ _ ↦ noiseOp P ∘L
        jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum) I)
    (m : ℕ) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range (2 ^ m),
      ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2) μP := by
  refine integrable_finsetSum _ fun k hk ↦ ?_
  have hbT : dyadicTime P.T m (k + 1) ≤ P.T :=
    dyadicTime_le (T := P.T) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
  have haT := (dyadicTime_mono (T := P.T) m (Nat.le_succ k)).trans hbT
  exact ((hI.hasContinuousSupMoment.memLp_eval hbT).sub
    (hI.hasContinuousSupMoment.memLp_eval haT)).norm.integrable_sq

private lemma memLp_sqrt_dyadic_drift {T : ℝ≥0} {μP : Measure Ω}
    {b₀ : ℝ≥0 → Ω → JointStateSpace}
    (hb₀_sq_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖b₀ s.toNNReal ω‖ ^ 2) μP)
    (m : ℕ) :
    MemLp (fun ω ↦ Real.sqrt
      ((T : ℝ) / (2 : ℝ) ^ m * ∫ s in Icc (0 : ℝ) T, ‖b₀ s.toNNReal ω‖ ^ 2)) 2 μP := by
  refine (memLp_two_iff_integrable_sq_norm
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      (hb₀_sq_int.const_mul _).aestronglyMeasurable)).mpr ?_
  exact (hb₀_sq_int.const_mul ((T : ℝ) / (2 : ℝ) ^ m)).congr
    (Eventually.of_forall fun ω ↦ by
      dsimp only
      have hnn : 0 ≤ (T : ℝ) / (2 : ℝ) ^ m * ∫ s in Icc (0 : ℝ) T, ‖b₀ s.toNNReal ω‖ ^ 2 :=
        mul_nonneg (div_nonneg T.2 (by positivity))
          (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hnn])

private lemma memLp_sqrt_dyadic_inc
    {P : TeamGameParams} {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω}
    {β : κ₁ ⊕ κ₂ → ℝ≥0 → Ω → ℝ}
    {e₁ : HilbertBasis κ₁ ℝ TeamSpace} {lam₁ : κ₁ → ℝ}
    {hlam₁_nn : ∀ k, 0 ≤ lam₁ k} {hlam₁_sum : Summable lam₁}
    {e₂ : HilbertBasis κ₂ ℝ TeamSpace} {lam₂ : κ₂ → ℝ}
    {hlam₂_nn : ∀ k, 0 ≤ lam₂ k} {hlam₂_sum : Summable lam₂}
    {I : ℝ≥0 → Ω → JointStateSpace}
    (hI : IsCylindricalHSWienerIntegral ℱ μP β (jointBasis e₁ e₂) P.T
      (fun _ _ ↦ noiseOp P ∘L
        jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum) I)
    (m : ℕ) :
    MemLp (fun ω ↦ Real.sqrt (∑ k ∈ Finset.range (2 ^ m),
      ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2)) 2 μP := by
  have hsum := integrable_sum_dyadic_inc_sq hI m
  refine (memLp_two_iff_integrable_sq_norm
    (Real.continuous_sqrt.comp_aestronglyMeasurable hsum.aestronglyMeasurable)).mpr ?_
  exact hsum.congr (Eventually.of_forall fun ω ↦ by
    dsimp only
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)])

/-! ### Section 2: Integrability and `m → ∞` limits of dyadic error terms -/

/-- `L¹(μP)` integrability of all six dyadic discretization errors `c12Error1`–`c12Error5` at
every dyadic level `m`. -/
theorem c12Error_integrable
    {P : TeamGameParams} {ε : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω}
    {β : κ₁ ⊕ κ₂ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β μP)
    {e₁ : HilbertBasis κ₁ ℝ TeamSpace} {lam₁ : κ₁ → ℝ}
    {hlam₁_nn : ∀ k, 0 ≤ lam₁ k} {hlam₁_sum : Summable lam₁}
    {e₂ : HilbertBasis κ₂ ℝ TeamSpace} {lam₂ : κ₂ → ℝ}
    {hlam₂_nn : ∀ k, 0 ≤ lam₂ k} {hlam₂_sum : Summable lam₂}
    {x₀ : JointStateSpace} {u₁ u₂ : ℝ≥0 → Ω → TeamSpace}
    (hu₁ : IsAdmissibleControl ℱ μP P.T u₁) (hu₂ : IsAdmissibleControl ℱ μP P.T u₂)
    {W x : ℝ≥0 → Ω → JointStateSpace}
    (hx : IsStateTrajectory P ε ℱ μP x₀ u₁ u₂ W x)
    {I : ℝ≥0 → Ω → JointStateSpace}
    (hI : IsCylindricalHSWienerIntegral ℱ μP β (jointBasis e₁ e₂) P.T
      (fun _ _ ↦ noiseOp P ∘L
        jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum) I)
    (hI_eq : ∀ r ω, I r ω = noiseOp P (W r ω))
    {V Vt : ℝ → JointStateSpace → ℝ}
    (hVt_cont : ContinuousOn (fun p : ℝ × JointStateSpace ↦ Vt p.1 p.2) (Icc (0 : ℝ) P.T ×ˢ univ))
    (hVx_cont : ContinuousOn
      (fun p : ℝ × JointStateSpace ↦ stateGrad (V p.1) p.2) (Icc (0 : ℝ) P.T ×ˢ univ))
    (hVxx_cont : ContinuousOn
      (fun p : ℝ × JointStateSpace ↦ stateHessOp (V p.1) p.2) (Icc (0 : ℝ) P.T ×ˢ univ))
    {Ct Cx Cxx : ℝ} (hCt_nn : 0 ≤ Ct) (hCx_nn : 0 ≤ Cx) (hCxx_nn : 0 ≤ Cxx)
    (hCt : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y, |Vt t y| ≤ Ct * (1 + ‖y‖ ^ 2))
    (hCx : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y, ‖stateGrad (V t) y‖ ≤ Cx * (1 + ‖y‖))
    (hCxx : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y, ‖stateHessOp (V t) y‖ ≤ Cxx)
    (m : ℕ) :
    let b₀ := trajDriftProcess P ε x u₁ u₂
    let Q := jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
    Integrable (c12Error1 P.T Vt x m) μP ∧
    Integrable (c12Error2 P.T V x b₀ m) μP ∧
    Integrable (c12Error3a P.T V x b₀ m) μP ∧
    Integrable (c12Error3b P.T V x b₀ I m) μP ∧
    Integrable (c12Error4 P.T V x m) μP ∧
    Integrable (c12Error5 P Q V x m) μP := by
  let _ : IsProbabilityMeasure μP := hβ.isProbabilityMeasure
  intro b₀ Q
  let Φ₀ := noiseOp P ∘L jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
  let Sx : Ω → ℝ := fun ω ↦ sSup ((fun r : ℝ≥0 ↦ ‖x r ω‖) '' Iic P.T)
  have hSx_sq : Integrable (fun ω ↦ Sx ω ^ 2) μP := by
    simpa [Real.norm_eq_abs, sq_abs] using hx.1.memLp_sSup_norm.integrable_sq
  have hSx_int : Integrable Sx μP :=
    (hx.1.memLp_sSup_norm.mono_exponent one_le_two).integrable le_rfl
  obtain ⟨hb₀_prog, hb₀_ae, hb₀_sq_int⟩ := b₀_integrableOn_and_sq_le (ε := ε) hx.1 hu₁ hu₂
  have hae := c12_aem_helpers hβ hx.1 hb₀_prog hI hVt_cont hVx_cont hVxx_cont m
  have hx_eq_I : ∀ᵐ ω ∂μP, ∀ r ≤ P.T,
      x r ω = x₀ + (∫ t in Icc (0 : ℝ) r, b₀ t.toNNReal ω) + I r ω :=
    hx.2.mono fun ω hω r hr ↦ by rw [hI_eq]; exact hω r hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (((integrable_const (1 : ℝ)).fun_add hSx_sq).const_mul (2 * Ct * (P.T : ℝ))).mono'
        hae.1 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; exact e1_norm_le hx.1.continuousOn_path hVt_cont hCt_nn hCt m ω
  · have h1 : Integrable (fun ω ↦ (Cx * (1 + Sx ω)) ^ 2) μP := by
      have heq : (fun ω ↦ (Cx * (1 + Sx ω)) ^ 2) =
          fun ω ↦ Cx ^ 2 + (2 * Cx ^ 2) * Sx ω + Cx ^ 2 * Sx ω ^ 2 := by funext ω; ring
      rw [heq]
      exact ((integrable_const _).fun_add (hSx_int.const_mul _)).fun_add (hSx_sq.const_mul _)
    refine (h1.fun_add (hb₀_sq_int.const_mul (P.T : ℝ))).mono' hae.2.1 ?_
    filter_upwards [hb₀_ae] with ω ⟨hb1, _, _, hj⟩
    rw [Real.norm_eq_abs]; exact e2_norm_le hx.1.continuousOn_path hVx_cont hCx_nn hCx hb1 hj
  · refine (hb₀_sq_int.const_mul ((1 / 2 : ℝ) * Cxx * ((P.T : ℝ) / (2 : ℝ) ^ m))).mono'
        hae.2.2.1 ?_
    filter_upwards [hb₀_ae, hx_eq_I] with ω ⟨hb1, hb2, _⟩ hω
    rw [Real.norm_eq_abs]; exact e3a_norm_le hCxx_nn hCxx m hb1 hb2 hω
  · refine (((hb₀_sq_int.const_mul ((P.T : ℝ) / (2 : ℝ) ^ m)).fun_add
        (integrable_sum_dyadic_inc_sq hI m)).const_mul Cxx).mono' hae.2.2.2.1 ?_
    filter_upwards [hb₀_ae, hx_eq_I] with ω ⟨hb1, hb2, _⟩ hω
    rw [Real.norm_eq_abs]
    have he3 := e3b_norm_le hCxx_nn hCxx m hb1 hb2 hω
    have ha_nn : 0 ≤ (P.T : ℝ) / (2 : ℝ) ^ m *
        ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2 :=
      mul_nonneg (div_nonneg (NNReal.coe_nonneg P.T) (by positivity))
        (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
    have hb_nn : 0 ≤ ∑ k ∈ Finset.range (2 ^ m),
        ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hprod : 0 ≤ Real.sqrt ((P.T : ℝ) / (2 : ℝ) ^ m *
          ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) *
        Real.sqrt (∑ k ∈ Finset.range (2 ^ m),
          ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2) := by
      positivity
    have hsq : Real.sqrt ((P.T : ℝ) / (2 : ℝ) ^ m *
          ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) *
        Real.sqrt (∑ k ∈ Finset.range (2 ^ m),
          ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2) ≤
        ((P.T : ℝ) / (2 : ℝ) ^ m * ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) +
          ∑ k ∈ Finset.range (2 ^ m),
            ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt ((P.T : ℝ) / (2 : ℝ) ^ m *
          ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) -
        Real.sqrt (∑ k ∈ Finset.range (2 ^ m),
          ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2)),
        Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn, hprod]
    dsimp only [b₀] at hsq
    exact he3.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq hCxx_nn)
  · have hdom : Integrable (fun ω ↦ Cxx *
        (2 * ((P.T : ℝ) / (2 : ℝ) ^ m) * (∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) +
          2 * ∑ k ∈ Finset.range (2 ^ m),
            ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2)) μP :=
      (((hb₀_sq_int.const_mul (2 * ((P.T : ℝ) / (2 : ℝ) ^ m))).fun_add
        ((integrable_sum_dyadic_inc_sq hI m).const_mul 2)).const_mul Cxx)
    refine hdom.mono' hae.2.2.2.2.1 ?_
    filter_upwards [hb₀_ae, hx_eq_I] with ω ⟨hb1, hb2, _⟩ hω
    rw [Real.norm_eq_abs]; exact e4_norm_le hVxx_cont hCxx_nn hCxx m hb1 hb2 hω
  · refine (integrable_const ((P.T : ℝ) * (Φ₀.hilbertSchmidtNorm ^ 2 * Cxx))).mono'
        hae.2.2.2.2.2 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact e5_norm_le e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
      hx.1.continuousOn_path hVxx_cont hCxx m ω

/-- Convergence to `0` of the expected dyadic discretization errors `c12Error1`–`c12Error5`
as `m → ∞`. -/
theorem c12_lim_helpers
    {P : TeamGameParams} {ε : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω}
    {β : κ₁ ⊕ κ₂ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β μP)
    {e₁ : HilbertBasis κ₁ ℝ TeamSpace} {lam₁ : κ₁ → ℝ}
    {hlam₁_nn : ∀ k, 0 ≤ lam₁ k} {hlam₁_sum : Summable lam₁}
    {e₂ : HilbertBasis κ₂ ℝ TeamSpace} {lam₂ : κ₂ → ℝ}
    {hlam₂_nn : ∀ k, 0 ≤ lam₂ k} {hlam₂_sum : Summable lam₂}
    {x₀ : JointStateSpace} {u₁ u₂ : ℝ≥0 → Ω → TeamSpace}
    (hu₁ : IsAdmissibleControl ℱ μP P.T u₁) (hu₂ : IsAdmissibleControl ℱ μP P.T u₂)
    {W x : ℝ≥0 → Ω → JointStateSpace}
    (hx : IsStateTrajectory P ε ℱ μP x₀ u₁ u₂ W x)
    {I : ℝ≥0 → Ω → JointStateSpace}
    (hI : IsCylindricalHSWienerIntegral ℱ μP β (jointBasis e₁ e₂) P.T
      (fun _ _ ↦ noiseOp P ∘L
        jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum) I)
    (hI_eq : ∀ r ω, I r ω = noiseOp P (W r ω))
    {V Vt : ℝ → JointStateSpace → ℝ}
    (hVt_cont : ContinuousOn (fun p : ℝ × JointStateSpace ↦ Vt p.1 p.2) (Icc (0 : ℝ) P.T ×ˢ univ))
    (hVx_cont : ContinuousOn
      (fun p : ℝ × JointStateSpace ↦ stateGrad (V p.1) p.2) (Icc (0 : ℝ) P.T ×ˢ univ))
    (hVxx_cont : ContinuousOn
      (fun p : ℝ × JointStateSpace ↦ stateHessOp (V p.1) p.2) (Icc (0 : ℝ) P.T ×ˢ univ))
    {Ct Cx Cxx : ℝ} (hCt_nn : 0 ≤ Ct) (hCx_nn : 0 ≤ Cx) (hCxx_nn : 0 ≤ Cxx)
    (hCt : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y, |Vt t y| ≤ Ct * (1 + ‖y‖ ^ 2))
    (hCx : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y, ‖stateGrad (V t) y‖ ≤ Cx * (1 + ‖y‖))
    (hCxx : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y, ‖stateHessOp (V t) y‖ ≤ Cxx) :
    let b₀ := trajDriftProcess P ε x u₁ u₂
    let Q := jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
    Tendsto (fun m ↦ ∫ ω, c12Error1 P.T Vt x m ω ∂μP) atTop (𝓝 0) ∧
    Tendsto (fun m ↦ ∫ ω, c12Error2 P.T V x b₀ m ω ∂μP) atTop (𝓝 0) ∧
    Tendsto (fun m ↦ ∫ ω, c12Error3a P.T V x b₀ m ω ∂μP) atTop (𝓝 0) ∧
    Tendsto (fun m ↦ ∫ ω, c12Error3b P.T V x b₀ I m ω ∂μP) atTop (𝓝 0) ∧
    Tendsto (fun m ↦ ∫ ω, c12Error4 P.T V x m ω ∂μP) atTop (𝓝 0) ∧
    Tendsto (fun m ↦ ∫ ω, c12Error5 P Q V x m ω ∂μP) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure μP := hβ.isProbabilityMeasure
  intro b₀ Q
  let Φ₀ := noiseOp P ∘L jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
  let Sx : Ω → ℝ := fun ω ↦ sSup ((fun r : ℝ≥0 ↦ ‖x r ω‖) '' Iic P.T)
  have hSx_sq : Integrable (fun ω ↦ Sx ω ^ 2) μP := by
    simpa [Real.norm_eq_abs, sq_abs] using hx.1.memLp_sSup_norm.integrable_sq
  have hSx_int : Integrable Sx μP :=
    (hx.1.memLp_sSup_norm.mono_exponent one_le_two).integrable le_rfl
  obtain ⟨hb₀_prog, hb₀_ae_all, hb₀_sq_int⟩ := b₀_integrableOn_and_sq_le (ε := ε) hx.1 hu₁ hu₂
  have hx_eq_I : ∀ᵐ ω ∂μP, ∀ r ≤ P.T,
      x r ω = x₀ + (∫ t in Icc (0 : ℝ) r, b₀ t.toNNReal ω) + I r ω :=
    hx.2.mono fun ω hω r hr ↦ by rw [hI_eq]; exact hω r hr
  have hae_m (m : ℕ) := c12_aem_helpers hβ hx.1 hb₀_prog hI hVt_cont hVx_cont hVxx_cont m
  have hint_m (m : ℕ) := c12Error_integrable hβ hu₁ hu₂ hx hI hI_eq hVt_cont hVx_cont hVxx_cont
    hCt_nn hCx_nn hCxx_nn hCt hCx hCxx m
  have hdt_lim : Tendsto (fun m : ℕ ↦ (P.T : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hsum_ΔI_eq (m : ℕ) :
      (∫ ω, (∑ k ∈ Finset.range (2 ^ m),
          ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2) ∂μP) =
        (P.T : ℝ) * Φ₀.hilbertSchmidtNorm ^ 2 := by
    have hterm (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
        ∫ ω, ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2 ∂μP =
          ((dyadicTime P.T m (k + 1) : ℝ) - (dyadicTime P.T m k : ℝ)) *
            Φ₀.hilbertSchmidtNorm ^ 2 := by
      have hk_lt := Finset.mem_range.mp hk
      have hab : dyadicTime P.T m k ≤ dyadicTime P.T m (k + 1) :=
        dyadicTime_mono (T := P.T) m (Nat.le_succ k)
      have hbT : dyadicTime P.T m (k + 1) ≤ P.T :=
        dyadicTime_le (T := P.T) (Nat.succ_le_of_lt hk_lt)
      have h0 := hI.norm_sub_sq_eq hβ hab hbT
      have h1 : (∫ ω, (∫ r in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
            Φ₀.hilbertSchmidtNorm ^ 2) ∂μP) =
          ((dyadicTime P.T m (k + 1) : ℝ) - (dyadicTime P.T m k : ℝ)) *
            Φ₀.hilbertSchmidtNorm ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)), integral_const,
          smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
      exact h0.trans h1
    rw [integral_finsetSum _ fun k hk ↦ ?_]
    · rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, dyadicTime_diff_sum]
    · have hbT : dyadicTime P.T m (k + 1) ≤ P.T :=
        dyadicTime_le (T := P.T) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
      have haT := (dyadicTime_mono (T := P.T) m (Nat.le_succ k)).trans hbT
      exact ((hI.hasContinuousSupMoment.memLp_eval hbT).sub
        (hI.hasContinuousSupMoment.memLp_eval haT)).norm.integrable_sq
  have hE1_lim : Tendsto (fun m ↦ ∫ ω, c12Error1 P.T Vt x m ω ∂μP) atTop (𝓝 0) := by
    have hbd (m : ℕ) : ∀ᵐ ω ∂μP,
        |c12Error1 P.T Vt x m ω| ≤ 0 + (2 * Ct * (P.T : ℝ)) * (1 + Sx ω ^ 2) :=
      Eventually.of_forall fun ω ↦
        (e1_norm_le hx.1.continuousOn_path hVt_cont hCt_nn hCt m ω).trans_eq (zero_add _).symm
    have hae : ∀ᵐ ω ∂μP, Tendsto (fun m ↦ c12Error1 P.T Vt x m ω) atTop (𝓝 0) := by
      refine Eventually.of_forall fun ω ↦ ?_
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := dyadic_path_osc_bound (hx.1.continuousOn_path) hVt_cont ω
        (div_pos hδ (add_pos_of_nonneg_of_pos (NNReal.coe_nonneg P.T) zero_lt_one))
      refine ⟨N, fun m hm ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, c12Error1_def]
      have hterm (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
          |∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
              (Vt s (x (dyadicTime P.T m (k + 1)) ω) - Vt s (x s.toNNReal ω))| ≤
            ((dyadicTime P.T m (k + 1) : ℝ) - (dyadicTime P.T m k : ℝ)) *
              (δ / ((P.T : ℝ) + 1)) := by
        have hk_lt := Finset.mem_range.mp hk
        have hab : dyadicTime P.T m k ≤ dyadicTime P.T m (k + 1) :=
          dyadicTime_mono (T := P.T) m (Nat.le_succ k)
        have hbT : dyadicTime P.T m (k + 1) ≤ P.T :=
          dyadicTime_le (T := P.T) (Nat.succ_le_of_lt hk_lt)
        have hcont : ContinuousOn
            (fun s ↦ Vt s (x (dyadicTime P.T m (k + 1)) ω) - Vt s (x s.toNNReal ω))
            (Icc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ)) :=
          (hVt_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun s hs ↦ ⟨Icc_subset_Icc (dyadicTime P.T m k).2 (NNReal.coe_le_coe.mpr hbT) hs,
              mem_univ _⟩).sub
            (hVt_cont.comp (continuousOn_id.prodMk
              ((hx.1.continuousOn_path ω).comp continuous_real_toNNReal.continuousOn
                fun s (hs : s ∈ Icc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ)) ↦
                  Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans (NNReal.coe_le_coe.mpr hbT))))
              fun s hs ↦ ⟨Icc_subset_Icc (dyadicTime P.T m k).2 (NNReal.coe_le_coe.mpr hbT) hs,
                mem_univ _⟩)
        refine (abs_integral_le_integral_abs).trans ?_
        refine (setIntegral_mono_on (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).abs
          (integrableOn_const (C := δ / ((P.T : ℝ) + 1)) (hs := by simp [Real.volume_Ioc]))
          measurableSet_Ioc fun s hs ↦ ?_).trans_eq ?_
        · have h1 := (hN m hm k hk_lt s hs 0 (left_mem_Icc.mpr zero_le_one)).1.le
          rwa [Real.dist_eq] at h1
        · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]
      calc |∑ k ∈ Finset.range (2 ^ m),
            ∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
              (Vt s (x (dyadicTime P.T m (k + 1)) ω) - Vt s (x s.toNNReal ω))|
          ≤ ∑ k ∈ Finset.range (2 ^ m),
              ((dyadicTime P.T m (k + 1) : ℝ) - (dyadicTime P.T m k : ℝ)) *
                (δ / ((P.T : ℝ) + 1)) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
        _ = (P.T : ℝ) * (δ / ((P.T : ℝ) + 1)) := by rw [← Finset.sum_mul, dyadicTime_diff_sum]
        _ < δ := by
            rw [mul_div_assoc', div_lt_iff₀ (add_pos_of_nonneg_of_pos (NNReal.coe_nonneg P.T)
              zero_lt_one)]
            linarith
    exact tendsto_integral_of_ae_tendsto_zero_of_le_add_L1 (fun m ↦ (hae_m m).1)
      (fun _ ↦ aestronglyMeasurable_const) (fun _ _ ↦ le_rfl) (fun _ ↦ integrable_const 0)
      (fun ω ↦ by positivity)
      (((integrable_const (1 : ℝ)).fun_add hSx_sq).const_mul (2 * Ct * (P.T : ℝ)))
      hbd hae (by simp)
  have hE2_lim : Tendsto (fun m ↦ ∫ ω, c12Error2 P.T V x b₀ m ω ∂μP) atTop (𝓝 0) := by
    let g₀ : Ω → ℝ := fun ω ↦
      (Cx * (1 + Sx ω)) ^ 2 + (P.T : ℝ) * (∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2)
    have hg₀_nn (ω : Ω) : 0 ≤ g₀ ω := add_nonneg (sq_nonneg _) (mul_nonneg P.T.2
      (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _))
    have hg₀_int : Integrable g₀ μP := by
      have h1 : Integrable (fun ω ↦ (Cx * (1 + Sx ω)) ^ 2) μP := by
        have heq : (fun ω ↦ (Cx * (1 + Sx ω)) ^ 2) =
            fun ω ↦ Cx ^ 2 + (2 * Cx ^ 2) * Sx ω + Cx ^ 2 * Sx ω ^ 2 := by funext ω; ring
        rw [heq]
        exact ((integrable_const _).fun_add (hSx_int.const_mul _)).fun_add (hSx_sq.const_mul _)
      exact h1.fun_add (hb₀_sq_int.const_mul _)
    have hbd (m : ℕ) : ∀ᵐ ω ∂μP, |c12Error2 P.T V x b₀ m ω| ≤ 0 + g₀ ω := by
      filter_upwards [hb₀_ae_all] with ω ⟨hb1, _, _, hj⟩
      exact (e2_norm_le hx.1.continuousOn_path hVx_cont hCx_nn hCx hb1 hj).trans_eq
        (zero_add _).symm
    have hae : ∀ᵐ ω ∂μP, Tendsto (fun m ↦ c12Error2 P.T V x b₀ m ω) atTop (𝓝 0) := by
      filter_upwards [hb₀_ae_all] with ω ⟨hb1, _, _⟩
      rw [Metric.tendsto_atTop]
      intro δ hδ
      let Bω := ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖
      have hBω_nn : 0 ≤ Bω := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
      obtain ⟨N, hN⟩ := dyadic_path_osc_bound (hx.1.continuousOn_path)
        (F := fun t y ↦ stateGrad (V t) y) hVx_cont ω
        (div_pos hδ (add_pos_of_nonneg_of_pos hBω_nn zero_lt_one))
      refine ⟨N, fun m hm ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, c12Error2_def]
      have hterm (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
          |∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
              ⟪stateGrad (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) -
                stateGrad (V s) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ| ≤
            (δ / (Bω + 1)) *
              ∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
                ‖b₀ s.toNNReal ω‖ := by
        have hk_lt := Finset.mem_range.mp hk
        have hbT : dyadicTime P.T m (k + 1) ≤ P.T :=
          dyadicTime_le (T := P.T) (Nat.succ_le_of_lt hk_lt)
        have hsub : Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ) ⊆ Icc (0 : ℝ) P.T :=
          Ioc_subset_Icc_self.trans
            (Icc_subset_Icc (dyadicTime P.T m k).2 (NNReal.coe_le_coe.mpr hbT))
        have hin_int := e2_interval_integrableOn hx.1.continuousOn_path hVx_cont hbT hb1
        rw [← integral_const_mul]
        refine (abs_integral_le_integral_abs).trans
          (setIntegral_mono_on hin_int.abs ((hb1.mono_set hsub).norm.const_mul _)
            measurableSet_Ioc fun s hs ↦ ?_)
        have hosc := (hN m hm k hk_lt s hs 0 (left_mem_Icc.mpr zero_le_one)).2.1.le
        rw [dist_eq_norm] at hosc
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right hosc (norm_nonneg _))
      calc |∑ k ∈ Finset.range (2 ^ m),
            ∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
              ⟪stateGrad (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) -
                stateGrad (V s) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ|
          ≤ ∑ k ∈ Finset.range (2 ^ m), (δ / (Bω + 1)) *
              ∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
                ‖b₀ s.toNNReal ω‖ :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
        _ = (δ / (Bω + 1)) * Bω := by
            rw [← Finset.mul_sum, dyadic_Ioc_sum_eq m P.T hb1.norm]
        _ < δ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (add_pos_of_nonneg_of_pos hBω_nn zero_lt_one)]
            linarith
    exact tendsto_integral_of_ae_tendsto_zero_of_le_add_L1 (fun m ↦ (hae_m m).2.1)
      (fun _ ↦ aestronglyMeasurable_const) (fun _ _ ↦ le_rfl) (fun _ ↦ integrable_const 0)
      hg₀_nn hg₀_int hbd hae (by simp)
  have hE3a_lim : Tendsto (fun m ↦ ∫ ω, c12Error3a P.T V x b₀ m ω ∂μP) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m ↦ ?_) (by
      simpa using (hdt_lim.const_mul ((1 / 2 : ℝ) * Cxx)).mul_const
        (∫ ω, (∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) ∂μP))
    rw [Real.norm_eq_abs]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_ae (hint_m m).2.2.1.abs
      (hb₀_sq_int.const_mul ((1 / 2 : ℝ) * Cxx * ((P.T : ℝ) / (2 : ℝ) ^ m))) ?_).trans_eq ?_
    · filter_upwards [hb₀_ae_all, hx_eq_I] with ω ⟨hb1, hb2, _⟩ hω
      exact e3a_norm_le hCxx_nn hCxx m hb1 hb2 hω
    · rw [integral_const_mul]; ring
  have hE3b_lim : Tendsto (fun m ↦ ∫ ω, c12Error3b P.T V x b₀ I m ω ∂μP) atTop (𝓝 0) := by
    let g₁ : ℕ → Ω → ℝ := fun m ω ↦
      Cxx * Real.sqrt ((P.T : ℝ) / (2 : ℝ) ^ m * ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) *
        Real.sqrt (∑ k ∈ Finset.range (2 ^ m),
          ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2)
    have hE3b_bd (m : ℕ) : ∀ᵐ ω ∂μP, |c12Error3b P.T V x b₀ I m ω| ≤ g₁ m ω := by
      filter_upwards [hb₀_ae_all, hx_eq_I] with ω ⟨hb1, hb2, _⟩ hω
      exact e3b_norm_le hCxx_nn hCxx m hb1 hb2 hω
    have hg₁_int (m : ℕ) : Integrable (g₁ m) μP := by
      have hsm : AEStronglyMeasurable (g₁ m) μP :=
        (aestronglyMeasurable_const.mul
          (Real.continuous_sqrt.comp_aestronglyMeasurable
            (hb₀_sq_int.const_mul _).aestronglyMeasurable)).mul
          (Real.continuous_sqrt.comp_aestronglyMeasurable
            (integrable_sum_dyadic_inc_sq hI m).aestronglyMeasurable)
      refine (((hb₀_sq_int.const_mul ((P.T : ℝ) / (2 : ℝ) ^ m)).fun_add
          (integrable_sum_dyadic_inc_sq hI m)).const_mul Cxx).mono' hsm
          (Eventually.of_forall fun ω ↦ ?_)
      have ha_nn : 0 ≤ (P.T : ℝ) / (2 : ℝ) ^ m *
          ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2 :=
        mul_nonneg (div_nonneg (NNReal.coe_nonneg P.T) (by positivity))
          (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
      have hb_nn : 0 ≤ ∑ k ∈ Finset.range (2 ^ m),
          ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hprod : 0 ≤ Real.sqrt ((P.T : ℝ) / (2 : ℝ) ^ m *
            ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) *
          Real.sqrt (∑ k ∈ Finset.range (2 ^ m),
            ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2) := by
        positivity
      have hsq : Real.sqrt ((P.T : ℝ) / (2 : ℝ) ^ m *
            ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) *
          Real.sqrt (∑ k ∈ Finset.range (2 ^ m),
            ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2) ≤
          ((P.T : ℝ) / (2 : ℝ) ^ m * ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) +
            ∑ k ∈ Finset.range (2 ^ m),
              ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2 := by
        nlinarith [sq_nonneg (Real.sqrt ((P.T : ℝ) / (2 : ℝ) ^ m *
            ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) -
          Real.sqrt (∑ k ∈ Finset.range (2 ^ m),
            ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2)),
          Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn, hprod]
      rw [Real.norm_of_nonneg (by dsimp only [g₁]; positivity)]
      dsimp only [g₁]
      rw [mul_assoc]
      dsimp only [b₀] at hsq ⊢
      exact mul_le_mul_of_nonneg_left hsq hCxx_nn
    have hg₁_lim : Tendsto (fun m ↦ ∫ ω, g₁ m ω ∂μP) atTop (𝓝 0) := by
      have hsq_bd (m : ℕ) : ∫ ω, g₁ m ω ∂μP ≤
          Cxx * Real.sqrt ((P.T : ℝ) / (2 : ℝ) ^ m *
            ∫ ω, (∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) ∂μP) *
            Real.sqrt ((P.T : ℝ) * Φ₀.hilbertSchmidtNorm ^ 2) := by
        have hho := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
          (p := 2) (q := 2) Real.HolderConjugate.two_two
          (by rw [ENNReal.ofReal_ofNat]; exact memLp_sqrt_dyadic_drift hb₀_sq_int m)
          (by rw [ENNReal.ofReal_ofNat]; exact memLp_sqrt_dyadic_inc hI m)
        have hlhs_eq : (∫ ω, Cxx * (‖Real.sqrt ((P.T : ℝ) / (2 : ℝ) ^ m *
              ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2)‖ *
              ‖Real.sqrt (∑ k ∈ Finset.range (2 ^ m),
                ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2)‖) ∂μP) =
            ∫ ω, g₁ m ω ∂μP := by
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          dsimp only [g₁]
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          ring
        have hr1 : (∫ ω, ‖Real.sqrt ((P.T : ℝ) / (2 : ℝ) ^ m *
              ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2)‖ ^ (2 : ℝ) ∂μP) ^ (1 / (2 : ℝ)) =
            Real.sqrt ((P.T : ℝ) / (2 : ℝ) ^ m *
              ∫ ω, (∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) ∂μP) := by
          rw [Real.sqrt_eq_rpow]; congr 1; rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          have hnn : 0 ≤ (P.T : ℝ) / (2 : ℝ) ^ m *
              ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2 :=
            mul_nonneg (div_nonneg (NNReal.coe_nonneg P.T) (by positivity))
              (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
          dsimp only
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt hnn]
        have hr2 : (∫ ω, ‖Real.sqrt (∑ k ∈ Finset.range (2 ^ m),
              ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2)‖ ^
              (2 : ℝ) ∂μP) ^ (1 / (2 : ℝ)) =
            Real.sqrt ((P.T : ℝ) * Φ₀.hilbertSchmidtNorm ^ 2) := by
          rw [Real.sqrt_eq_rpow, ← hsum_ΔI_eq m]; congr 1
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          dsimp only
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        have hho' := mul_le_mul_of_nonneg_left hho hCxx_nn
        rw [← integral_const_mul, hlhs_eq, hr1, hr2] at hho'
        linarith
      refine squeeze_zero (fun m ↦ integral_nonneg fun ω ↦ by dsimp only [g₁]; positivity)
        hsq_bd ?_
      have h1 : Tendsto (fun m : ℕ ↦ (P.T : ℝ) / (2 : ℝ) ^ m *
            ∫ ω, (∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) ∂μP) atTop (𝓝 0) := by
        simpa using hdt_lim.mul_const
          (∫ ω, (∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) ∂μP)
      have h2 := (((Real.continuous_sqrt.tendsto 0).comp h1).const_mul Cxx).mul_const
        (Real.sqrt ((P.T : ℝ) * Φ₀.hilbertSchmidtNorm ^ 2))
      simpa using h2
    refine squeeze_zero_norm (fun m ↦ ?_) hg₁_lim
    rw [Real.norm_eq_abs]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono_ae (hint_m m).2.2.2.1.abs (hg₁_int m) (hE3b_bd m))
  have hE4_lim : Tendsto (fun m ↦ ∫ ω, c12Error4 P.T V x m ω ∂μP) atTop (𝓝 0) := by
    let g₂ : ℕ → Ω → ℝ := fun m ω ↦
      2 * Cxx * ((P.T : ℝ) / (2 : ℝ) ^ m * ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2)
    have hg₂_int (m : ℕ) : Integrable (g₂ m) μP := by
      have heq : g₂ m = fun ω ↦
          (2 * Cxx * ((P.T : ℝ) / (2 : ℝ) ^ m)) *
            ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2 := by
        funext ω; dsimp only [g₂]; ring
      rw [heq]; exact hb₀_sq_int.const_mul _
    have hg₂_lim : Tendsto (fun m ↦ ∫ ω, g₂ m ω ∂μP) atTop (𝓝 0) := by
      have heq (m : ℕ) : ∫ ω, g₂ m ω ∂μP =
          2 * Cxx * ((P.T : ℝ) / (2 : ℝ) ^ m) *
            ∫ ω, (∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) ∂μP := by
        dsimp only [g₂]; simp_rw [← mul_assoc, integral_const_mul]
      simp_rw [heq]; simpa using ((hdt_lim.const_mul (2 * Cxx)).mul_const _)
    let oscH : ℕ → Ω → ℝ := fun m ω ↦
      Finset.sup' (Finset.range (2 ^ m))
        (⟨0, Finset.mem_range.mpr (pow_pos (by norm_num : 0 < 2) m)⟩)
        fun k ↦ sSup ((fun θ : ℝ ↦
          ‖stateHessOp (V (dyadicTime P.T m k : ℝ))
              ((1 - θ) • x (dyadicTime P.T m k) ω + θ • x (dyadicTime P.T m (k + 1)) ω) -
            stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω)‖) '' Icc 0 1)
    have hT4_lim := hI.tendsto_dyadic_quadVar hβ le_rfl
    let Q₀ : ℝ := (P.T : ℝ) * Φ₀.hilbertSchmidtNorm ^ 2
    let err4 : ℕ → Ω → ℝ := fun m ω ↦
      g₂ m ω + 2 * Cxx * |∑ k ∈ Finset.range (2 ^ m),
        ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2 - Q₀|
    let f4 : ℕ → Ω → ℝ := fun m ω ↦ max (|c12Error4 P.T V x m ω| - err4 m ω) 0
    have herr4_int (m : ℕ) : Integrable (err4 m) μP :=
      (hg₂_int m).fun_add
        (((integrable_sum_dyadic_inc_sq hI m).sub (integrable_const Q₀)).abs.const_mul (2 * Cxx))
    have herr4_lim : Tendsto (fun m ↦ ∫ ω, err4 m ω ∂μP) atTop (𝓝 0) := by
      have heq (m : ℕ) : ∫ ω, err4 m ω ∂μP = (∫ ω, g₂ m ω ∂μP) +
          2 * Cxx * ∫ ω, |∑ k ∈ Finset.range (2 ^ m),
            ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2 - Q₀| ∂μP := by
        change ∫ ω, (g₂ m ω + 2 * Cxx * |∑ k ∈ Finset.range (2 ^ m),
          ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2 - Q₀|) ∂μP = _
        have hint2 : Integrable (fun ω ↦ 2 * Cxx * |∑ k ∈ Finset.range (2 ^ m),
            ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2 - Q₀|) μP :=
          ((integrable_sum_dyadic_inc_sq hI m).sub (integrable_const Q₀)).abs.const_mul (2 * Cxx)
        rw [integral_add (hg₂_int m) hint2]
        congr 1
        exact integral_const_mul _ _
      simp_rw [heq]
      have hT4' : Tendsto (fun m ↦ ∫ ω, |∑ k ∈ Finset.range (2 ^ m),
            ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2 - Q₀| ∂μP)
          atTop (𝓝 0) := by
        refine hT4_lim.congr fun m ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        have hconst_int :
            (∫ _ in Icc (0 : ℝ) P.T, Φ₀.hilbertSchmidtNorm ^ 2) = Q₀ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal (NNReal.coe_nonneg P.T)]
        simpa only [dyadicTime_def] using congrArg (fun z ↦
          |∑ k ∈ Finset.range (2 ^ m),
              ‖I (↑(k + 1) / 2 ^ m * P.T) ω - I (↑k / 2 ^ m * P.T) ω‖ ^ 2 - z|) hconst_int
      simpa using hg₂_lim.add (hT4'.const_mul (2 * Cxx))
    have hf4_meas (m : ℕ) : AEStronglyMeasurable (f4 m) μP :=
      ((hae_m m).2.2.2.2.1.norm.sub (herr4_int m).aestronglyMeasurable).sup
        aestronglyMeasurable_const
    have hf4_bound (m : ℕ) : ∀ᵐ ω ∂μP, |f4 m ω| ≤ 0 + 2 * Cxx * Q₀ := by
      filter_upwards [hb₀_ae_all, hx_eq_I] with ω ⟨hb1, hb2, _⟩ hω
      have hE4_bd := e4_norm_le hVxx_cont hCxx_nn hCxx m hb1 hb2 hω
      have h2 : ∑ k ∈ Finset.range (2 ^ m),
            ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2 ≤
          |∑ k ∈ Finset.range (2 ^ m),
            ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2 - Q₀| + Q₀ := by
        linarith [le_abs_self ((∑ k ∈ Finset.range (2 ^ m),
          ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2) - Q₀)]
      have h3 : 2 * Cxx * (∑ k ∈ Finset.range (2 ^ m),
            ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2) ≤
          2 * Cxx * |∑ k ∈ Finset.range (2 ^ m),
            ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2 - Q₀| +
          2 * Cxx * Q₀ := by
        linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * Cxx)]
      have hE4_le : |c12Error4 P.T V x m ω| ≤ err4 m ω + 2 * Cxx * Q₀ := by
        dsimp only [err4, g₂]; linarith
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith)
        (by positivity [mul_nonneg P.T.2 (sq_nonneg Φ₀.hilbertSchmidtNorm)])
    have hf4_ae : ∀ᵐ ω ∂μP, Tendsto (fun m ↦ f4 m ω) atTop (𝓝 0) := by
      filter_upwards [hb₀_ae_all, hx_eq_I] with ω ⟨hb1, hb2, _⟩ hω
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := dyadic_path_osc_bound (hx.1.continuousOn_path)
        (F := fun t y ↦ stateHessOp (V t) y) hVxx_cont ω
        (div_pos hδ (add_pos_of_nonneg_of_pos (mul_nonneg P.T.2 (sq_nonneg Φ₀.hilbertSchmidtNorm))
          zero_lt_one))
      refine ⟨N, fun m hm ↦ ?_⟩
      have hosc_lt : oscH m ω < δ / (Q₀ + 1) := by
        dsimp only [oscH]
        refine (Finset.sup'_lt_iff _).mpr fun k hk ↦ ?_
        have hk_lt := Finset.mem_range.mp hk
        have ha_mem := dyadicTime_coe_mem_Icc (T := P.T) hk
        have hcont : ContinuousOn (fun θ : ℝ ↦
            ‖stateHessOp (V (dyadicTime P.T m k : ℝ))
                ((1 - θ) • x (dyadicTime P.T m k) ω + θ • x (dyadicTime P.T m (k + 1)) ω) -
              stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω)‖)
            (Icc 0 1) :=
          ((hVxx_cont.comp_continuous (continuous_const.prodMk
            (((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const)))
            fun _ ↦ ⟨ha_mem, mem_univ _⟩).sub continuous_const).norm.continuousOn
        obtain ⟨θ₀, hθ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
          ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont
        have hsup_eq : sSup ((fun θ : ℝ ↦
            ‖stateHessOp (V (dyadicTime P.T m k : ℝ))
                ((1 - θ) • x (dyadicTime P.T m k) ω + θ • x (dyadicTime P.T m (k + 1)) ω) -
              stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω)‖) ''
              Icc 0 1) =
            ‖stateHessOp (V (dyadicTime P.T m k : ℝ))
                ((1 - θ₀) • x (dyadicTime P.T m k) ω + θ₀ • x (dyadicTime P.T m (k + 1)) ω) -
              stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω)‖ :=
          le_antisymm
            (csSup_le (Set.Nonempty.image _ ⟨0, left_mem_Icc.mpr zero_le_one⟩)
              fun _ ⟨θ, hθ, hy⟩ ↦ hy ▸ hmax hθ)
            (le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove ⟨θ₀, hθ₀, rfl⟩)
        rw [hsup_eq]
        rcases eq_or_lt_of_le P.T.2 with hT0 | hTpos
        · have hT0' : (P.T : ℝ) = 0 := hT0.symm
          have hpt0 : dyadicTime P.T m k = 0 :=
            NNReal.coe_eq_zero.mp (by simp [dyadicTime_def, hT0'])
          have hpt1 : dyadicTime P.T m (k + 1) = 0 :=
            NNReal.coe_eq_zero.mp (by simp [dyadicTime_def, hT0'])
          have hconv : (1 - θ₀) • x (dyadicTime P.T m k) ω +
              θ₀ • x (dyadicTime P.T m (k + 1)) ω = x (dyadicTime P.T m k) ω := by
            rw [hpt0, hpt1, ← add_smul, sub_add_cancel, one_smul]
          rw [hconv, sub_self, norm_zero]
          exact div_pos hδ (add_pos_of_nonneg_of_pos
            (mul_nonneg P.T.2 (sq_nonneg Φ₀.hilbertSchmidtNorm)) zero_lt_one)
        · have hlt : (dyadicTime P.T m k : ℝ) < (dyadicTime P.T m (k + 1) : ℝ) := by
            rw [dyadicTime_def, dyadicTime_def]; push_cast
            exact mul_lt_mul_of_pos_right
              (div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k) (by positivity))
              hTpos
          have hosc := (hN m hm k hk_lt (dyadicTime P.T m (k + 1) : ℝ) ⟨hlt, le_rfl⟩ θ₀ hθ₀).2.2
          simpa [dist_eq_norm] using hosc
      have ⟨_, hΔx_le⟩ := dyadic_sum_db_dx_sq_le (I := I) m hb1 hb2 hω
      have hterm (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
          |∫ θ in (0 : ℝ)..1, (1 - θ) *
              ⟪(stateHessOp (V (dyadicTime P.T m k : ℝ))
                    ((1 - θ) • x (dyadicTime P.T m k) ω + θ • x (dyadicTime P.T m (k + 1)) ω) -
                  stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω))
                  (x (dyadicTime P.T m (k + 1)) ω - x (dyadicTime P.T m k) ω),
                x (dyadicTime P.T m (k + 1)) ω - x (dyadicTime P.T m k) ω⟫_ℝ| ≤
            (1 / 2 : ℝ) * oscH m ω *
              ‖x (dyadicTime P.T m (k + 1)) ω - x (dyadicTime P.T m k) ω‖ ^ 2 := by
        have ha_mem := dyadicTime_coe_mem_Icc (T := P.T) hk
        have hcont : ContinuousOn (fun θ : ℝ ↦
            ‖stateHessOp (V (dyadicTime P.T m k : ℝ))
                ((1 - θ) • x (dyadicTime P.T m k) ω + θ • x (dyadicTime P.T m (k + 1)) ω) -
              stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω)‖)
            (Icc 0 1) :=
          ((hVxx_cont.comp_continuous (continuous_const.prodMk
            (((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const)))
            fun _ ↦ ⟨ha_mem, mem_univ _⟩).sub continuous_const).norm.continuousOn
        refine e4_interval_le hVxx_cont ha_mem (oscH m ω) fun θ hθ ↦ ?_
        exact (le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove ⟨θ, hθ, rfl⟩).trans
          (Finset.le_sup' (f := fun j ↦ sSup ((fun θ' : ℝ ↦
            ‖stateHessOp (V (dyadicTime P.T m j : ℝ))
                ((1 - θ') • x (dyadicTime P.T m j) ω + θ' • x (dyadicTime P.T m (j + 1)) ω) -
              stateHessOp (V (dyadicTime P.T m j : ℝ)) (x (dyadicTime P.T m j) ω)‖) ''
            Icc 0 1)) hk)
      have hosc_nn : 0 ≤ oscH m ω := by
        refine le_trans ?_ (Finset.le_sup' (f := fun k ↦ sSup ((fun θ : ℝ ↦
          ‖stateHessOp (V (dyadicTime P.T m k : ℝ))
              ((1 - θ) • x (dyadicTime P.T m k) ω + θ • x (dyadicTime P.T m (k + 1)) ω) -
            stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω)‖) ''
          Icc 0 1)) (Finset.mem_range.mpr (pow_pos (by norm_num : 0 < 2) m)))
        exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
      have hosc_le : oscH m ω ≤ 2 * Cxx := by
        dsimp only [oscH]
        refine Finset.sup'_le _ _ fun k hk ↦ ?_
        have ha_mem := dyadicTime_coe_mem_Icc (T := P.T) hk
        refine csSup_le (Set.Nonempty.image _ ⟨0, left_mem_Icc.mpr zero_le_one⟩) fun _ hmem ↦ ?_
        rcases hmem with ⟨θ, _, rfl⟩
        have h1 := hCxx (dyadicTime P.T m k : ℝ) ha_mem
          ((1 - θ) • x (dyadicTime P.T m k) ω + θ • x (dyadicTime P.T m (k + 1)) ω)
        have h2 := hCxx (dyadicTime P.T m k : ℝ) ha_mem (x (dyadicTime P.T m k) ω)
        exact (norm_sub_le _ _).trans (by linarith)
      have h_le : |c12Error4 P.T V x m ω| ≤ (1 / 2 : ℝ) * oscH m ω *
          ∑ k ∈ Finset.range (2 ^ m),
            ‖x (dyadicTime P.T m (k + 1)) ω - x (dyadicTime P.T m k) ω‖ ^ 2 := by
        rw [c12Error4_def, Finset.mul_sum]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
      have hE4_le_osc : |c12Error4 P.T V x m ω| ≤ err4 m ω + oscH m ω * Q₀ := by
        have h1 : |c12Error4 P.T V x m ω| ≤ oscH m ω *
              ((P.T : ℝ) / (2 : ℝ) ^ m * ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) +
            oscH m ω * ∑ k ∈ Finset.range (2 ^ m),
              ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2 := by
          calc |c12Error4 P.T V x m ω|
              ≤ (1 / 2 : ℝ) * oscH m ω *
                  (2 * ((P.T : ℝ) / (2 : ℝ) ^ m) *
                    (∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) +
                    2 * ∑ k ∈ Finset.range (2 ^ m),
                      ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2) :=
                h_le.trans (mul_le_mul_of_nonneg_left hΔx_le (by positivity))
            _ = oscH m ω * ((P.T : ℝ) / (2 : ℝ) ^ m *
                  ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) +
                oscH m ω * ∑ k ∈ Finset.range (2 ^ m),
                  ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2 := by ring
        have h2 : oscH m ω * ((P.T : ℝ) / (2 : ℝ) ^ m *
              ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) ≤ g₂ m ω := by
          have hb_nn : 0 ≤ (P.T : ℝ) / (2 : ℝ) ^ m *
              ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2 :=
            mul_nonneg (div_nonneg P.T.2 (by positivity))
              (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
          exact (mul_le_mul_of_nonneg_right hosc_le hb_nn)
        have h3 : ∑ k ∈ Finset.range (2 ^ m),
              ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2 ≤
            |∑ k ∈ Finset.range (2 ^ m),
              ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2 - Q₀| + Q₀ := by
          linarith [le_abs_self ((∑ k ∈ Finset.range (2 ^ m),
            ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2) - Q₀)]
        have h4 : oscH m ω * (∑ k ∈ Finset.range (2 ^ m),
              ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2) ≤
            2 * Cxx * |∑ k ∈ Finset.range (2 ^ m),
              ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2 - Q₀| +
            oscH m ω * Q₀ := by
          calc oscH m ω * (∑ k ∈ Finset.range (2 ^ m),
                ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2)
              ≤ oscH m ω * (|∑ k ∈ Finset.range (2 ^ m),
                  ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2 - Q₀| +
                  Q₀) :=
                mul_le_mul_of_nonneg_left h3 hosc_nn
            _ = oscH m ω * |∑ k ∈ Finset.range (2 ^ m),
                  ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2 - Q₀| +
                  oscH m ω * Q₀ := by ring
            _ ≤ 2 * Cxx * |∑ k ∈ Finset.range (2 ^ m),
                  ‖I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω‖ ^ 2 - Q₀| +
                  oscH m ω * Q₀ :=
                add_le_add (mul_le_mul_of_nonneg_right hosc_le (abs_nonneg _)) le_rfl
        dsimp only [err4]; linarith
      have hf4_nn : 0 ≤ f4 m ω := le_max_right _ _
      have hf4_le : f4 m ω ≤ oscH m ω * Q₀ := max_le (by linarith) (by positivity)
      have hQ₀_nn : 0 ≤ Q₀ := mul_nonneg P.T.2 (sq_nonneg _)
      have hosc_mul_lt : oscH m ω * Q₀ < δ := by
        have h1 : oscH m ω * Q₀ ≤ (δ / (Q₀ + 1)) * Q₀ :=
          mul_le_mul_of_nonneg_right hosc_lt.le hQ₀_nn
        have h2 : (δ / (Q₀ + 1)) * Q₀ < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (add_pos_of_nonneg_of_pos hQ₀_nn zero_lt_one)]
          linarith
        exact h1.trans_lt h2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hf4_nn]
      exact hf4_le.trans_lt hosc_mul_lt
    have hf4_lim : Tendsto (fun m ↦ ∫ ω, f4 m ω ∂μP) atTop (𝓝 0) :=
      tendsto_integral_of_ae_tendsto_zero_of_le_add_L1 hf4_meas
        (fun _ ↦ aestronglyMeasurable_const) (fun _ _ ↦ le_rfl) (fun _ ↦ integrable_const 0)
        (fun _ ↦ by positivity [mul_nonneg P.T.2 (sq_nonneg Φ₀.hilbertSchmidtNorm)])
        (integrable_const (2 * Cxx * Q₀)) hf4_bound hf4_ae (by simp)
    have hf4_int (m : ℕ) : Integrable (f4 m) μP :=
      (integrable_const (2 * Cxx * Q₀)).mono' (hf4_meas m)
        ((hf4_bound m).mono fun _ h ↦ by simpa only [Real.norm_eq_abs, zero_add] using h)
    refine squeeze_zero_norm (fun m ↦ ?_) (by simpa using hf4_lim.add herr4_lim)
    rw [Real.norm_eq_abs]
    calc |∫ ω, c12Error4 P.T V x m ω ∂μP| ≤ ∫ ω, |c12Error4 P.T V x m ω| ∂μP :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, (f4 m ω + err4 m ω) ∂μP :=
          integral_mono_ae (hint_m m).2.2.2.2.1.abs ((hf4_int m).fun_add (herr4_int m))
            (Eventually.of_forall fun ω ↦ by
              dsimp only [f4]; linarith [le_max_left (|c12Error4 P.T V x m ω| - err4 m ω) 0])
      _ = (∫ ω, f4 m ω ∂μP) + ∫ ω, err4 m ω ∂μP := integral_add (hf4_int m) (herr4_int m)
  have hE5_lim : Tendsto (fun m ↦ ∫ ω, c12Error5 P Q V x m ω ∂μP) atTop (𝓝 0) := by
    have hbd (m : ℕ) : ∀ᵐ ω ∂μP,
        |c12Error5 P Q V x m ω| ≤ 0 + (P.T : ℝ) * (Φ₀.hilbertSchmidtNorm ^ 2 * Cxx) :=
      Eventually.of_forall fun ω ↦
        (e5_norm_le e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
          hx.1.continuousOn_path hVxx_cont hCxx m ω).trans_eq (zero_add _).symm
    have hae : ∀ᵐ ω ∂μP, Tendsto (fun m ↦ c12Error5 P Q V x m ω) atTop (𝓝 0) := by
      refine Eventually.of_forall fun ω ↦ ?_
      rw [Metric.tendsto_atTop]
      intro δ hδ
      let c := Φ₀.hilbertSchmidtNorm ^ 2 * (P.T : ℝ) + 1
      have hc : 0 < c := by positivity
      obtain ⟨N, hN⟩ := dyadic_path_osc_bound (hx.1.continuousOn_path)
        (F := fun t y ↦ stateHessOp (V t) y) hVxx_cont ω (div_pos hδ hc)
      refine ⟨N, fun m hm ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, c12Error5_def, abs_mul, abs_of_nonneg (by norm_num)]
      have hterm (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
          |∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
              ((stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) -
                  stateHessOp (V s) (x s.toNNReal ω)) ∘L
                (noiseOp P ∘L Q ∘L (noiseOp P).adjoint)).operatorTrace| ≤
            ((dyadicTime P.T m (k + 1) : ℝ) - (dyadicTime P.T m k : ℝ)) *
              (Φ₀.hilbertSchmidtNorm ^ 2 * (δ / c)) := by
        have hk_lt := Finset.mem_range.mp hk
        have hab : dyadicTime P.T m k ≤ dyadicTime P.T m (k + 1) :=
          dyadicTime_mono (T := P.T) m (Nat.le_succ k)
        have hbT : dyadicTime P.T m (k + 1) ≤ P.T :=
          dyadicTime_le (T := P.T) (Nat.succ_le_of_lt hk_lt)
        have htr_cont := e5_interval_trace_continuousOn e₁ hlam₁_nn hlam₁_sum
          e₂ hlam₂_nn hlam₂_sum hx.1.continuousOn_path hVxx_cont (ω := ω) hbT
        refine (abs_integral_le_integral_abs).trans ?_
        refine (setIntegral_mono_on (htr_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).abs
          (integrableOn_const (C := Φ₀.hilbertSchmidtNorm ^ 2 * (δ / c))
            (hs := by simp [Real.volume_Ioc])) measurableSet_Ioc
          fun s hs ↦ ?_).trans_eq ?_
        · have hosc := (hN m hm k hk_lt s hs 0 (left_mem_Icc.mpr zero_le_one)).2.1.le
          rw [dist_eq_norm] at hosc
          exact (abs_noiseCov_operatorTrace_le P e₁ hlam₁_nn hlam₁_sum
            e₂ hlam₂_nn hlam₂_sum _).trans (mul_le_mul_of_nonneg_left hosc (sq_nonneg _))
        · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]
      calc (1 / 2 : ℝ) * |∑ k ∈ Finset.range (2 ^ m),
            ∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
              ((stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) -
                  stateHessOp (V s) (x s.toNNReal ω)) ∘L
                (noiseOp P ∘L Q ∘L (noiseOp P).adjoint)).operatorTrace|
          ≤ (1 / 2 : ℝ) * ∑ k ∈ Finset.range (2 ^ m),
              ((dyadicTime P.T m (k + 1) : ℝ) - (dyadicTime P.T m k : ℝ)) *
                (Φ₀.hilbertSchmidtNorm ^ 2 * (δ / c)) :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum hterm)) (by norm_num)
        _ = (1 / 2 : ℝ) * (Φ₀.hilbertSchmidtNorm ^ 2 * (P.T : ℝ)) * (δ / c) := by
            rw [← Finset.sum_mul, dyadicTime_diff_sum]; ring
        _ < δ := by
            have h1 : (1 / 2 : ℝ) * (Φ₀.hilbertSchmidtNorm ^ 2 * (P.T : ℝ)) * (δ / c) ≤
                (Φ₀.hilbertSchmidtNorm ^ 2 * (P.T : ℝ)) * (δ / c) := by
              have hnn : 0 ≤ (Φ₀.hilbertSchmidtNorm ^ 2 * (P.T : ℝ)) * (δ / c) := by positivity
              linarith
            have h2 : (Φ₀.hilbertSchmidtNorm ^ 2 * (P.T : ℝ)) * (δ / c) < δ := by
              rw [mul_div_assoc', div_lt_iff₀ hc]
              nlinarith [hδ, show Φ₀.hilbertSchmidtNorm ^ 2 * (P.T : ℝ) + 1 = c from rfl]
            linarith
    exact tendsto_integral_of_ae_tendsto_zero_of_le_add_L1 (fun m ↦ (hae_m m).2.2.2.2.2)
      (fun _ ↦ aestronglyMeasurable_const) (fun _ _ ↦ le_rfl) (fun _ ↦ integrable_const 0)
      (fun _ ↦ by positivity)
      (integrable_const ((P.T : ℝ) * (Φ₀.hilbertSchmidtNorm ^ 2 * Cxx)))
      hbd hae (by simp)
  exact ⟨hE1_lim, hE2_lim, hE3a_lim, hE3b_lim, hE4_lim, hE5_lim⟩

end Papers.arxiv_2506_11468
