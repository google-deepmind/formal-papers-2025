module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien-Tai Nguyen, "A nonlinear instability
   result to the Navier-Stokes equations with Navier slip boundary conditions",
   arXiv:2512.23946, https://arxiv.org/abs/2512.23946. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NavierSlip.WellPosedness
public import Papers.arxiv_2512_23946.CriticalViscosityLimits
public import Papers.arxiv_2512_23946.DifferenceEnergy

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# End-to-End Nonlinear Instability Theorem (`\label{ThmNonlinear}`)

Complete end-to-end PDE proof of Theorem 2.2 (`\label{ThmNonlinear}`) on the periodic 2D channel
slab $\Omega_L = 2\pi L \mathbb{T} \times (-1, 1)$:

* `Papers.arxiv_2512_23946.nonlinear_instability_of_lt_muCritK`: for every $L > 0$,
  $\Xi = (\xi_-, \xi_+) \in \mathbb{R}^2$, and $0 < \mu < \mu_c(1/L, \Xi)$, normalizing the
  dominant unstable normal mode $\mathbf{v}_0$ so $\|\mathbf{v}_0\|_{H^2(\Omega_L)} = 1$, every
  sufficiently small $\delta \in (0, \delta_0)$ ($\delta_0 \le e^{-1}$) yields two global periodic
  Navier–slip solutions $(\mathbf{u}_1, q_1)$ (launched from $\delta \mathbf{v}_0$ via
  `PaperLib.NavierSlip.clopeauMikelicRobert_periodic_navierSlip_globalWellPosedness`) and
  $(\mathbf{u}_2, q_2) = (0, 0)$ satisfying
  $\|\mathbf{u}_1(0)\|_{H^2(\Omega_L)} + \|\mathbf{u}_2(0)\|_{H^2(\Omega_L)} \le \delta$ and
  $\|\mathbf{u}_1(T^\delta) - \mathbf{u}_2(T^\delta)\|_{L^2(\Omega_L)} \ge m_0 \varepsilon_0 > 0$
  with $m_0 = 1/2$ independent of $\delta$, $0 < T^\delta \le C_T |\log \delta|$, and
  $T^\delta \to +\infty$ as $\delta \to 0^+$.
* `Papers.arxiv_2512_23946.nonlinear_instability_of_lt_muCrit`: full statement of Theorem 2.2
  for every $0 < \mu < \mu_c(\Xi)$, selecting a horizontal period $L > 0$ via
  `tendsto_muCritK_nhdsGT` so that $\mu < \mu_c(1/L, \Xi)$ and concluding two-solution nonlinear
  instability of the trivial steady state $(0, 0)$ with escape time $T^\delta = O(|\log \delta|)$
  (under standard Lean axioms plus the `PaperLib.NavierSlip` well-posedness megatheorem and the
  unconditionally proved `PaperLib.NavierSlip.dingLiXin_navierSlip_h2_apriori_estimate`).

## Source correspondence

- Theorem 2.2 (`Navier-revision.tex`, `arXiv:2512.23946v2`,
  `\label{ThmNonlinear}`, lines 284–294) and Section 4 (`lines 495–665`):
  `nonlinear_instability_of_lt_muCritK`, `nonlinear_instability_of_lt_muCrit`.

## Formalization notes

- `nonlinear_instability_of_lt_muCritK` formalizes the fixed-period subcritical condition
  $0 < \mu < \mu_c(1/L, \Xi)$ (`\eqref{mu-c}`), while `nonlinear_instability_of_lt_muCrit`
  handles $0 < \mu < \mu_c(\Xi)$ by choosing $L > 0$ sufficiently large via
  `tendsto_muCritK_nhdsGT`. Both establish the logarithmic escape-time upper bound
  $T^\delta \le C_T |\log \delta|$ for $\delta \in (0, \delta_0)$ ($\delta_0 \le e^{-1}$)
  alongside $T^\delta \to +\infty$ as $\delta \to 0^+$.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_23946

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE TauCeti.PDE.ChannelStokes
open scoped ContDiff Topology

private lemma nonlinear_instability_raw {L μ : ℝ} {Ξ : ℝ × ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hμc : μ < muCritK (1 / L) Ξ) :
    ∃ (δ₀ ε₀ Λ C_T : ℝ) (v₀ : Vec2 → Vec2) (T_esc : ℝ → ℝ),
      0 < δ₀ ∧ δ₀ ≤ Real.exp (-1) ∧ 0 < ε₀ ∧ Λ = maxGrowthRate L μ Ξ ∧ 0 < Λ ∧
      0 < C_T ∧
      ContDiff ℝ 2 v₀ ∧
      IsClassicalDivergenceFreeOn channelStrip v₀ ∧
      NavierSlip.IsNavierSlipVelocity L μ Ξ v₀ ∧
      0 < NavierSlip.cellL2Norm L v₀ ∧
      Tendsto T_esc (𝓝[>] 0) atTop ∧
      ∀ {δ : ℝ}, 0 < δ → δ < δ₀ →
        0 < T_esc δ ∧
        T_esc δ ≤ C_T * |Real.log δ| ∧
        ∃ (u : ℝ × Vec2 → Vec2) (q : ℝ × Vec2 → ℝ),
          NavierSlip.IsGlobalPeriodicNavierSlipSolution L μ Ξ (fun x ↦ δ • v₀ x) u q ∧
          NavierSlip.cellH2Norm L (fun x ↦ δ • v₀ x) = δ * NavierSlip.cellH2Norm L v₀ ∧
          ε₀ / 2 ≤ NavierSlip.cellL2Norm L (fun x ↦ u (T_esc δ, x)) := by
  obtain ⟨n, ϕ₀, ϕ₀Ext, hn_pos, hΛ_pos, hϕ₀_ne, hsol, hext⟩ :=
    exists_dominant_eigenmode hL hμ hμc
  set Λ := maxGrowthRate L μ Ξ
  set k : ℝ := (n : ℝ) / L
  have hk_pos : 0 < k := div_pos (Int.cast_pos.mpr hn_pos) hL
  let ψ : ℝ → ℝ := horizontalProfileOfVertical k ϕ₀Ext
  let πProf : ℝ → ℝ := pressureProfileOfVertical k μ Λ ϕ₀Ext
  let v₀ : Vec2 → Vec2 := fun x ↦ normalModeVelocity k Λ ϕ₀Ext ψ 0 x
  have hlin := isLinearizedNavierSlipSlab_of_isFourthOrderEigenSol hL hn_pos.ne' hsol
  have hC4 : ContDiff ℝ 4 ϕ₀Ext := (isFourthOrderEigenSol_iff.mp hsol).1
  have hC2_ϕ : ContDiff ℝ 2 ϕ₀Ext := hC4.of_le (by decide)
  have hC3_d1 : ContDiff ℝ 3 (deriv ϕ₀Ext) := hC4.deriv' (n := 3)
  have hC2_ψ : ContDiff ℝ 2 ψ := by
    have hψ_eq : ψ = fun y ↦ (-k⁻¹) * deriv ϕ₀Ext y := by
      ext y; simp only [ψ, horizontalProfileOfVertical_apply, div_eq_mul_inv]; ring
    rw [hψ_eq]; exact (contDiff_const.mul hC3_d1).of_le (by decide)
  have hC1_π : ContDiff ℝ 1 πProf :=
    (isNormalModeSystemSol_iff.1
      (isNormalModeSystemSol_of_isFourthOrderEigenSol hk_pos.ne' hsol)).2.2.1
  have hu_cd : ContDiff ℝ 2 (fun p : ℝ × Vec2 ↦ normalModeVelocity k Λ ϕ₀Ext ψ p.1 p.2) :=
    normalModeVelocity_contDiff hC2_ϕ hC2_ψ
  have hq_cd : ContDiff ℝ 1 (fun p : ℝ × Vec2 ↦ normalModePressure k Λ πProf p.1 p.2) :=
    normalModePressure_contDiff hC1_π
  have hv₀_cd : ContDiff ℝ 2 v₀ := hu_cd.comp (contDiff_const.prodMk contDiff_id)
  have hv₀_div : IsClassicalDivergenceFreeOn channelStrip v₀ := by
    rw [show channelStrip = slabStrip by ext x; simp [mem_slabStrip_iff, mem_channelStrip_iff]]
    exact (isLinearizedNavierSlipSlab_iff.1 hlin 0 (Set.mem_univ 0)).2.1
  have hv₀_bc : NavierSlip.IsNavierSlipVelocity L μ Ξ v₀ :=
    (isLinearizedNavierSlipSlab_iff.1 hlin 0 (Set.mem_univ 0)).2.2.2.1.2
  have hv₀_sym : NavierSlip.IsOddEvenSymmetric v₀ := isOddEvenSymmetric_normalMode 0
  have hv₀_h2 : NavierSlip.IsInChannelH2 v₀ := NavierSlip.isInChannelH2_of_contDiff hv₀_cd
  have hv₀_l2_pos : 0 < NavierSlip.cellL2Norm L v₀ := by
    obtain ⟨y₀, hy₀, hval_ne⟩ := exists_val_ne_zero_of_ne_zero hϕ₀_ne
    have hne_pt : v₀ (NavierSlip.pt2 (Real.pi * L) y₀) ≠ 0 := fun h0 ↦ by
      have h1 := congrFun (congrArg WithLp.ofLp h0) 1
      have hnat : ((n.natAbs : ℤ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Int.natAbs_of_nonneg hn_pos.le
      have harg : k * (Real.pi * L) = (n.natAbs : ℝ) * Real.pi := by
        dsimp [k]; rw [← hnat, Int.cast_natCast]; field_simp [hL.ne']
      have hcos : Real.cos (k * (Real.pi * L)) = (-1 : ℝ) ^ n.natAbs := by
        rw [harg, Real.cos_nat_mul_pi]
      have heq := (hext y₀ (Ioo_subset_Icc_self hy₀)).1
      simp only [v₀, normalModeVelocity_apply_one, NavierSlip.pt2_apply_zero,
        NavierSlip.pt2_apply_one, mul_zero, Real.exp_zero, one_mul, PiLp.zero_apply] at h1
      rw [hcos, heq] at h1
      exact hval_ne ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (by norm_num)))
    exact cellL2Norm_pos_of_continuous_pt hL hv₀_cd.continuous
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩ hy₀ hne_pt
  set c₀ : ℝ := NavierSlip.cellL2Norm L v₀
  set Ca_H2 : ℝ := NavierSlip.cellH2Norm L v₀
  set Ca : ℝ := Ca_H2 / c₀
  let c : ℕ → ℝ := fun _ ↦ c₀
  let lam : ℕ → ℝ := fun _ ↦ Λ
  let c2 : ℕ → ℝ := fun _ ↦ c₀ ^ 2
  let lam2 : ℕ → ℝ := fun _ ↦ 2 * Λ
  obtain ⟨δ_dlx, hδ_dlx_pos, C_dlx, hC_dlx_pos, hdlx⟩ :=
    PaperLib.NavierSlip.dingLiXin_navierSlip_h2_apriori_estimate hL hμ Ξ
  obtain ⟨C_conv, hC_conv_pos, hconv⟩ := NavierSlip.cellL2Norm_directionalConvection_le hL
  set C₁ : ℝ := max 1 (max Ca_H2 Ca)
  have hC₁_ge1 : 1 ≤ C₁ := le_max_left _ _
  have hC₁_pos : 0 < C₁ := by positivity
  set δ₀_raw : ℝ := δ_dlx / (2 * C₁)
  have hδ₀_raw_pos : 0 < δ₀_raw := by positivity
  obtain ⟨C₂, hC₂_pos, hC₂_bd⟩ := linear_plus_integral_modeEnvelope_le (N := 1) (c := c)
    (lam := lam) le_rfl hv₀_l2_pos.ne' (fun _ _ ↦ hΛ_pos)
    (mul_nonneg hC_dlx_pos.le (NavierSlip.cellH2Norm_nonneg L v₀))
    (by positivity : 0 ≤ C_dlx * (3 * C₁))
  set C_gron_rhs : ℝ := (1 / Λ) * (C_conv * (2 * C₂) * Ca) ^ 2
  obtain ⟨C₃_sq, hC₃_sq_pos, hgron_ioo⟩ := gronwall_difference_bound_Ioo (N := 1) (c := c2)
    (lam := lam2) (Λ := 3 * Λ) (C := C_gron_rhs) (fun _ _ ↦ by dsimp [lam2]; linarith)
  set C₃ : ℝ := Real.sqrt C₃_sq
  have hC₃_pos : 0 < C₃ := Real.sqrt_pos.mpr hC₃_sq_pos
  set C₄ : ℝ := 1
  set ε₀ : ℝ := (1 / 2) * min (C₁ * δ₀_raw / (2 * C₂)) (min (C₁ / C₃) (1 / (4 * C₃ * C₄)))
  have hε₀_pos : 0 < ε₀ := by positivity
  obtain ⟨δ_log, C_T, hδ_log_pos, hδ_log_exp, hC_T_pos, hT_log⟩ :=
    escapeTime_le_const_mul_abs_log (c := c) (lam := lam) le_rfl hv₀_l2_pos.ne' (fun _ _ ↦ hΛ_pos)
      hε₀_pos
  set δ₀ : ℝ := min δ_log (min (δ₀_raw / 2) (ε₀ / (2 * c₀)))
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_exp : δ₀ ≤ Real.exp (-1) := (min_le_left _ _).trans hδ_log_exp
  let T_esc : ℝ → ℝ := escapeTime 1 c lam ε₀
  have hT_top : Tendsto T_esc (𝓝[>] 0) atTop :=
    tendsto_escapeTime_nhdsGT le_rfl hv₀_l2_pos.ne' (fun _ _ ↦ hΛ_pos) hε₀_pos
  refine ⟨δ₀, ε₀, Λ, C_T, v₀, T_esc, hδ₀_pos, hδ₀_exp, hε₀_pos, rfl, hΛ_pos, hC_T_pos, hv₀_cd,
    hv₀_div, hv₀_bc, hv₀_l2_pos, hT_top, fun {δ} hδ_pos hδ_lt ↦ ?_⟩
  have hδ_lt_log : δ < δ_log := lt_of_lt_of_le hδ_lt (min_le_left _ _)
  have hδ_lt_raw : δ < δ₀_raw / 2 :=
    lt_of_lt_of_le hδ_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_lt_eps : δ < ε₀ / (2 * c₀) :=
    lt_of_lt_of_le hδ_lt ((min_le_right _ _).trans (min_le_right _ _))
  have hinit : δ * modeEnvelope 1 c lam 0 < ε₀ := by
    rw [modeEnvelope_at_zero, Finset.range_one, Finset.sum_singleton, abs_of_pos hv₀_l2_pos]
    have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * c₀)).mp hδ_lt_eps
    linarith
  set Tδ : ℝ := T_esc δ
  have hTδ_pos : 0 < Tδ := escapeTime_pos le_rfl hv₀_l2_pos.ne' (fun _ _ ↦ hΛ_pos) hδ_pos hinit
  have hTδ_eq : δ * modeEnvelope 1 c lam Tδ = ε₀ :=
    mul_modeEnvelope_escapeTime le_rfl hv₀_l2_pos.ne' (fun _ _ ↦ hΛ_pos) hδ_pos hinit
  let u₀ : Vec2 → Vec2 := fun x ↦ δ • v₀ x
  have hu₀_cd : ContDiff ℝ 2 u₀ := (contDiff_const (c := δ)).smul hv₀_cd
  have hu₀_div : IsClassicalDivergenceFreeOn channelStrip u₀ := by
    refine isClassicalDivergenceFreeOn_iff.2 ⟨hu₀_cd.differentiable (by decide) |>.differentiableOn,
      fun x hx ↦ ?_⟩
    change pointwiseDiv (fun y ↦ δ • v₀ y) x = 0
    rw [pointwiseDiv_const_smul δ (hv₀_cd.differentiable (by decide) x),
      hv₀_div.pointwiseDiv_eq_zero hx, mul_zero]
  have hu₀_bc : NavierSlip.IsNavierSlipVelocity L μ Ξ u₀ := isNavierSlipVelocity_smul δ hv₀_bc
  have hu₀_sym : NavierSlip.IsOddEvenSymmetric u₀ := by
    refine NavierSlip.isOddEvenSymmetric_iff.2 fun x₁ x₂ hx₂ ↦ ?_
    have hs := NavierSlip.isOddEvenSymmetric_iff.1 hv₀_sym x₁ x₂ hx₂
    dsimp only [u₀]
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨by rw [hs.1]; ring, by rw [hs.2]⟩
  obtain ⟨u, q, hsol_nl⟩ :=
    PaperLib.NavierSlip.clopeauMikelicRobert_periodic_navierSlip_globalWellPosedness
      hL hμ Ξ isOpen_univ (subset_univ _) hu₀_cd.contDiffOn hu₀_div hu₀_bc
  have hu₀_h2_norm : NavierSlip.cellH2Norm L u₀ = δ * Ca_H2 := by
    rw [cellH2Norm_smul_paper L δ hv₀_h2, abs_of_pos hδ_pos]
  refine ⟨hTδ_pos, hT_log hδ_pos hδ_lt_log, u, q, hsol_nl, hu₀_h2_norm, ?_⟩
  obtain ⟨hu_init, _, _, _, ⟨U_open, _, hstrip, hu_open_cd, _⟩, ⟨hH2_u, hcont_u⟩⟩ :=
    NavierSlip.isGlobalPeriodicNavierSlipSolution_iff.1 hsol_nl
  let uLin : ℝ × Vec2 → Vec2 :=
    fun p ↦ δ • normalModeVelocity k Λ ϕ₀Ext ψ p.1 p.2
  let ud : ℝ × Vec2 → Vec2 := u - uLin
  have huLin_eq (t : ℝ) (x : Vec2) : uLin (t, x) = (δ * Real.exp (Λ * t)) • v₀ x := by
    ext i; fin_cases i <;> simp [uLin, v₀, mul_assoc]
  have huLin_cd : ContDiff ℝ 2 uLin := (contDiff_const (c := δ)).smul hu_cd
  have huLin_h2 (t : Set.Ici (0 : ℝ)) : NavierSlip.IsInChannelH2 (fun x ↦ uLin (t.1, x)) := by
    rw [show (fun x ↦ uLin (t.1, x)) = fun x ↦ (δ * Real.exp (Λ * t.1)) • v₀ x from
      funext (huLin_eq t.1)]
    exact NavierSlip.isInChannelH2_iff.2 fun i ↦ (NavierSlip.isInChannelH2_iff.1 hv₀_h2 i).smul _
  have hcont_lin : Continuous (fun t : Set.Ici (0 : ℝ) ↦ NavierSlip.cellH2Vec L (huLin_h2 t)) := by
    have hvec : (fun t : Set.Ici (0 : ℝ) ↦ NavierSlip.cellH2Vec L (huLin_h2 t)) =
        fun t ↦ (δ * Real.exp (Λ * t.1)) • NavierSlip.cellH2Vec L hv₀_h2 := by
      ext t i; rw [Pi.smul_apply, NavierSlip.cellH2Vec_apply, NavierSlip.cellH2Vec_apply]
      refine sliceWkp_eq_of_value_ae_eq _ ?_
      rw [← TauCeti.Wkp.valueL_apply 2, map_smul, TauCeti.Wkp.valueL_apply]
      filter_upwards [Lp.coeFn_smul (δ * Real.exp (Λ * t.1))
        (TauCeti.Wkp.value 2 (sliceWkp (NavierSlip.isInChannelH2_iff.1 hv₀_h2 i) 0
          (2 * Real.pi * L))),
        value_sliceWkp_ae (NavierSlip.isInChannelH2_iff.1 hv₀_h2 i) 0 (2 * Real.pi * L)] with
        x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, huLin_eq t.1 x, PiLp.smul_apply, smul_eq_mul]
    rw [hvec]
    exact (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_subtype_val))).smul continuous_const
  have hu_cont_slice : ∀ t ∈ Set.Ici (0 : ℝ),
      ContinuousOn (fun x ↦ u (t, x)) NavierSlip.closedChannelStrip := by
    intro t ht
    rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | ht_pos
    · exact hu₀_cd.continuous.continuousOn.congr fun x hx ↦ hu_init x hx
    · exact hu_open_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hx ↦ ⟨ht_pos, hstrip hx⟩
  have huLin_cont_slice : ∀ t ∈ Set.Ici (0 : ℝ),
      ContinuousOn (fun x ↦ uLin (t, x)) NavierSlip.closedChannelStrip := fun t _ ↦
    (huLin_cd.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hud_h2 (t : Set.Ici (0 : ℝ)) : NavierSlip.IsInChannelH2 (fun x ↦ ud (t.1, x)) :=
    (hH2_u t).sub (huLin_h2 t)
  have hcont_ud : Continuous (fun t : Set.Ici (0 : ℝ) ↦ NavierSlip.cellH2Vec L (hud_h2 t)) := by
    have hvec : (fun t : Set.Ici (0 : ℝ) ↦ NavierSlip.cellH2Vec L (hud_h2 t)) =
        fun t ↦ NavierSlip.cellH2Vec L (hH2_u t) - NavierSlip.cellH2Vec L (huLin_h2 t) :=
      funext fun t ↦ NavierSlip.cellH2Vec_sub L (hH2_u t) (huLin_h2 t)
    rw [hvec]; exact hcont_u.sub hcont_lin
  have hcont_l2_u := continuous_l2_of_continuous_cellH2Vec hL.le hH2_u hcont_u hu_cont_slice
  have hcont_l2_ud := continuous_l2_of_continuous_cellH2Vec hL.le hud_h2 hcont_ud fun t ht ↦
    (hu_cont_slice t ht).sub (huLin_cont_slice t ht)
  let h2Norm : ℝ → ℝ := fun t ↦ NavierSlip.cellH2Norm L (fun x ↦ u (t, x))
  let l2Norm : ℝ → ℝ := fun t ↦ NavierSlip.cellL2Norm L (fun x ↦ u (t, x))
  let h2Sup : ℝ → ℝ := fun t ↦ sSup (h2Norm '' Icc 0 t)
  let relL2Sup : ℝ → ℝ := fun t ↦ sSup ((fun s ↦ l2Norm s / modeEnvelope 1 c lam s) '' Icc 0 t)
  let l2Sup : ℝ → ℝ := fun t ↦ relL2Sup t * modeEnvelope 1 c lam t
  let y : ℝ → ℝ := fun t ↦ NavierSlip.cellL2NormSq L (fun x ↦ ud (t, x))
  have hH2_cont_Icc : ContinuousOn h2Norm (Icc 0 Tδ) := by
    have hsub : Continuous (fun s : Set.Ici (0 : ℝ) ↦ h2Norm s.1) := by
      rw [show (fun s : Set.Ici (0 : ℝ) ↦ h2Norm s.1) =
        fun s ↦ ‖NavierSlip.cellH2Vec L (hH2_u s)‖ from
        funext fun s ↦ NavierSlip.cellH2Norm_of_isInChannelH2 L (hH2_u s)]
      exact hcont_u.norm
    exact (continuousOn_iff_continuous_domRestrict.2 hsub).mono Icc_subset_Ici_self
  have hL2_cont_Icc : ContinuousOn l2Norm (Icc 0 Tδ) :=
    (continuousOn_iff_continuous_domRestrict.2 hcont_l2_u).mono Icc_subset_Ici_self
  have hrel_cont : ContinuousOn relL2Sup (Icc 0 Tδ) := continuousOn_runningSup
    (hL2_cont_Icc.div (continuous_modeEnvelope 1 c lam).continuousOn
      fun s _ ↦ (modeEnvelope_pos le_rfl hv₀_l2_pos.ne' s).ne')
  have hH2Sup_cont : ContinuousOn h2Sup (Icc 0 Tδ) := continuousOn_runningSup hH2_cont_Icc
  have hL2Sup_cont : ContinuousOn l2Sup (Icc 0 Tδ) :=
    hrel_cont.mul (continuous_modeEnvelope 1 c lam).continuousOn
  have hy_cont : ContinuousOn y (Icc 0 Tδ) := by
    have hsub : Continuous (fun s : Set.Ici (0 : ℝ) ↦ y s.1) := by
      have hsq : (fun s : Set.Ici (0 : ℝ) ↦ y s.1) =
          fun s ↦ (NavierSlip.cellL2Norm L (fun x ↦ ud (s.1, x))) ^ 2 := funext fun s ↦ by
        simp only [y, NavierSlip.cellL2Norm_apply,
          Real.sq_sqrt (NavierSlip.cellL2NormSq_nonneg hL.le _)]
      rw [hsq]; exact hcont_l2_ud.pow 2
    exact (continuousOn_iff_continuous_domRestrict.2 hsub).mono Icc_subset_Ici_self
  have hu0_h2 : NavierSlip.IsInChannelH2 u₀ := NavierSlip.isInChannelH2_of_contDiff hu₀_cd
  have hh2_zero : h2Norm 0 = δ * Ca_H2 := by
    have hvec0 : NavierSlip.cellH2Vec L (hH2_u ⟨0, le_rfl⟩) = NavierSlip.cellH2Vec L hu0_h2 := by
      ext i; rw [NavierSlip.cellH2Vec_apply, NavierSlip.cellH2Vec_apply]
      refine sliceWkp_eq_of_value_ae_eq _ ?_
      filter_upwards
        [value_sliceWkp_ae (NavierSlip.isInChannelH2_iff.1 hu0_h2 i) 0 (2 * Real.pi * L),
          ae_restrict_mem (NavierSlip.periodicCell L).isOpen.measurableSet] with x h2 hx
      rw [h2, hu_init x (NavierSlip.periodicCell_subset_closedChannelStrip L hx)]
    dsimp [h2Norm]
    rw [NavierSlip.cellH2Norm_of_isInChannelH2 L (hH2_u ⟨0, le_rfl⟩), hvec0,
      ← NavierSlip.cellH2Norm_of_isInChannelH2 L hu0_h2, hu₀_h2_norm]
  have hl2_zero : l2Norm 0 = δ * c₀ := by
    have hsq0 : NavierSlip.cellL2NormSq L (fun x ↦ u (0, x)) =
        NavierSlip.cellL2NormSq L u₀ := by
      rw [NavierSlip.cellL2NormSq_apply, NavierSlip.cellL2NormSq_apply]
      refine intervalIntegral.integral_congr fun x₁ _ ↦
        intervalIntegral.integral_congr fun x₂ hx₂ ↦ ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx₂
      rw [hu_init (NavierSlip.pt2 x₁ x₂)
        (NavierSlip.mem_closedChannelStrip_iff.2 (by simpa using hx₂))]
    dsimp [l2Norm]
    rw [NavierSlip.cellL2Norm_apply, hsq0, ← NavierSlip.cellL2Norm_apply,
      cellL2Norm_smul_paper, abs_of_pos hδ_pos]
  have hy_zero : y 0 = 0 := by
    dsimp [y]; rw [NavierSlip.cellL2NormSq_apply]
    refine (intervalIntegral.integral_congr fun x₁ _ ↦
      (intervalIntegral.integral_congr fun x₂ hx₂ ↦ ?_).trans intervalIntegral.integral_zero).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx₂
    have heq0 : u (0, NavierSlip.pt2 x₁ x₂) = uLin (0, NavierSlip.pt2 x₁ x₂) := by
      rw [hu_init _ (NavierSlip.mem_closedChannelStrip_iff.2 (by simpa using hx₂)),
        huLin_eq 0 (NavierSlip.pt2 x₁ x₂)]; simp [u₀]
    change ‖u (0, NavierSlip.pt2 x₁ x₂) - uLin (0, NavierSlip.pt2 x₁ x₂)‖ ^ 2 = 0
    rw [heq0, sub_self, norm_zero, zero_pow two_ne_zero]
  have h_sup0 {f : ℝ → ℝ} : sSup (f '' Icc (0 : ℝ) 0) = f 0 := by
    have himg : f '' Icc (0 : ℝ) 0 = {f 0} := by ext z; simp [Icc_self]
    rw [himg, csSup_singleton]
  have hTstar_pos : 0 < h2ExitTime Tδ C₁ δ₀_raw h2Sup := by
    have h0_lt : h2Sup 0 < 2 * C₁ * δ₀_raw := by
      dsimp [h2Sup]; rw [h_sup0, hh2_zero]
      have hCa_le : Ca_H2 ≤ C₁ := le_trans (le_max_left _ _) (le_max_right _ _)
      have h1 : δ * Ca_H2 ≤ δ * C₁ := mul_le_mul_of_nonneg_left hCa_le hδ_pos.le
      nlinarith
    have hnhds : ∀ᶠ t in 𝓝[Icc 0 Tδ] 0, h2Sup t < 2 * C₁ * δ₀_raw :=
      (tendsto_order.mp (hH2Sup_cont 0 ⟨le_rfl, hTδ_pos.le⟩)).2 _ h0_lt
    have hnhds_t : ∀ᶠ t in 𝓝[>] 0, h2Sup t < 2 * C₁ * δ₀_raw :=
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hTδ_pos) Ioo_subset_Icc_self)) hnhds
    obtain ⟨t₁, ht₁_lt, ht₁_mem⟩ := (hnhds_t.and (Ioo_mem_nhdsGT hTδ_pos)).exists
    have hbdd1 : BddAbove {r : ℝ | r ∈ Ioo 0 Tδ ∧ h2Sup r ≤ 2 * C₁ * δ₀_raw} :=
      ⟨Tδ, fun _ hs ↦ hs.1.2.le⟩
    rw [h2ExitTime_apply]
    exact lt_of_lt_of_le ht₁_mem.1 (le_csSup hbdd1 ⟨ht₁_mem, ht₁_lt.le⟩)
  have hTstar2_pos : 0 < l2ExitTime 1 c lam Tδ C₁ δ l2Sup := by
    have h0_lt : l2Sup 0 < 3 * C₁ * δ * modeEnvelope 1 c lam 0 := by
      dsimp [l2Sup, relL2Sup]; rw [h_sup0, hl2_zero, div_mul_cancel₀ _
        (modeEnvelope_pos le_rfl hv₀_l2_pos.ne' 0).ne', modeEnvelope_at_zero, Finset.range_one,
        Finset.sum_singleton, abs_of_pos hv₀_l2_pos]
      nlinarith [mul_pos hδ_pos hv₀_l2_pos]
    have hsub_cont : ContinuousOn (fun t ↦ l2Sup t - 3 * C₁ * δ * modeEnvelope 1 c lam t)
        (Icc 0 Tδ) :=
      hL2Sup_cont.sub (continuous_const.mul (continuous_modeEnvelope 1 c lam)).continuousOn
    have hnhds : ∀ᶠ t in 𝓝[Icc 0 Tδ] 0, l2Sup t - 3 * C₁ * δ * modeEnvelope 1 c lam t < 0 :=
      (tendsto_order.mp (hsub_cont 0 ⟨le_rfl, hTδ_pos.le⟩)).2 0 (sub_lt_zero.mpr h0_lt)
    have hnhds_t : ∀ᶠ t in 𝓝[>] 0, l2Sup t - 3 * C₁ * δ * modeEnvelope 1 c lam t < 0 :=
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hTδ_pos) Ioo_subset_Icc_self)) hnhds
    obtain ⟨t₂, ht₂_lt, ht₂_mem⟩ := (hnhds_t.and (Ioo_mem_nhdsGT hTδ_pos)).exists
    have hbdd2s :
        BddAbove {r : ℝ | r ∈ Ioo 0 Tδ ∧ l2Sup r ≤ 3 * C₁ * δ * modeEnvelope 1 c lam r} :=
      ⟨Tδ, fun _ hs ↦ hs.1.2.le⟩
    rw [l2ExitTime_apply]
    exact lt_of_lt_of_le ht₂_mem.1 (le_csSup hbdd2s ⟨ht₂_mem, sub_nonpos.mp ht₂_lt.le⟩)
  set Tstar := h2ExitTime Tδ C₁ δ₀_raw h2Sup
  set Tstar2 := l2ExitTime 1 c lam Tδ C₁ δ l2Sup
  set Tm := min Tstar (min Tstar2 Tδ)
  have hTm_pos : 0 < Tm := lt_min hTstar_pos (lt_min hTstar2_pos hTδ_pos)
  have hTm_le_Tstar : Tm ≤ Tstar := min_le_left _ _
  have hTm_le_Tstar2 : Tm ≤ Tstar2 := (min_le_right _ _).trans (min_le_left _ _)
  have hTm_le_Tδ : Tm ≤ Tδ := (min_le_right _ _).trans (min_le_right _ _)
  have h_below_Ioo : ∀ t ∈ Ico 0 Tm, h2Sup t ≤ δ_dlx ∧ relL2Sup t ≤ 3 * C₁ * δ := fun t ht ↦ by
    have hbdd2 (u_end : ℝ) (hu_end : u_end ≤ Tδ) :
        BddAbove ((fun s ↦ l2Norm s / modeEnvelope 1 c lam s) '' Icc 0 u_end) :=
      (isCompact_Icc.image_of_continuousOn (((hL2_cont_Icc.div
        (continuous_modeEnvelope 1 c lam).continuousOn
        fun s _ ↦ (modeEnvelope_pos le_rfl hv₀_l2_pos.ne' s).ne').mono
        (Icc_subset_Icc_right hu_end)))).bddAbove
    constructor
    · have hbdd1 : BddAbove {r : ℝ | r ∈ Ioo 0 Tδ ∧ h2Sup r ≤ 2 * C₁ * δ₀_raw} :=
        ⟨Tδ, fun _ h ↦ h.1.2.le⟩
      have hne1 : {r : ℝ | r ∈ Ioo 0 Tδ ∧ h2Sup r ≤ 2 * C₁ * δ₀_raw}.Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        simp only [Tstar, h2ExitTime_apply, hemp, Real.sSup_empty] at hTstar_pos
        linarith
      have hlt1 : t < sSup {r : ℝ | r ∈ Ioo 0 Tδ ∧ h2Sup r ≤ 2 * C₁ * δ₀_raw} := by
        simpa only [Tstar, h2ExitTime_apply] using ht.2.trans_le hTm_le_Tstar
      obtain ⟨s, ⟨hs_mem, hs_le⟩, hts⟩ := (lt_csSup_iff hbdd1 hne1).mp hlt1
      have hmono : h2Sup t ≤ h2Sup s := csSup_le_csSup
        ((isCompact_Icc.image_of_continuousOn
          (hH2_cont_Icc.mono (Icc_subset_Icc_right hs_mem.2.le))).bddAbove)
        ⟨h2Norm 0, 0, ⟨le_rfl, ht.1⟩, rfl⟩ (Set.image_mono (Icc_subset_Icc_right hts.le))
      have hdlx_eq : 2 * C₁ * δ₀_raw = δ_dlx := by dsimp [δ₀_raw]; field_simp [hC₁_pos.ne']
      exact hmono.trans (hs_le.trans hdlx_eq.le)
    · let S2 : Set ℝ :=
        {r : ℝ | r ∈ Ioo 0 Tδ ∧ l2Sup r ≤ 3 * C₁ * δ * modeEnvelope 1 c lam r}
      have hbdd2s : BddAbove S2 := ⟨Tδ, fun _ h ↦ h.1.2.le⟩
      have hne2 : S2.Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        simp only [Tstar2, l2ExitTime_apply] at hTstar2_pos
        change 0 < sSup S2 at hTstar2_pos
        rw [hemp, Real.sSup_empty] at hTstar2_pos; linarith
      have hlt2 : t < sSup S2 := by
        have h' : t < Tstar2 := ht.2.trans_le hTm_le_Tstar2
        simp only [Tstar2, l2ExitTime_apply] at h'
        exact h'
      obtain ⟨s, ⟨hs_mem, hs_le⟩, hts⟩ := (lt_csSup_iff hbdd2s hne2).mp hlt2
      have hrel_s : relL2Sup s ≤ 3 * C₁ * δ := by
        have hF : 0 < modeEnvelope 1 c lam s := modeEnvelope_pos le_rfl hv₀_l2_pos.ne' s
        exact (le_div_iff₀ hF).mpr hs_le |>.trans_eq (by field_simp [hF.ne'])
      have hmono : relL2Sup t ≤ relL2Sup s := csSup_le_csSup (hbdd2 s hs_mem.2.le)
        ⟨l2Norm 0 / modeEnvelope 1 c lam 0, 0, ⟨le_rfl, ht.1⟩, rfl⟩
        (Set.image_mono (Icc_subset_Icc_right hts.le))
      exact hmono.trans hrel_s
  have h_below : ∀ t ∈ Icc 0 Tm, h2Sup t ≤ δ_dlx ∧ relL2Sup t ≤ 3 * C₁ * δ := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hle_lim (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 Tδ)) (M : ℝ)
          (hbd : ∀ r ∈ Ico 0 Tm, f r ≤ M) : f Tm ≤ M := by
        have hcw := (hf Tm ⟨hTm_pos.le, hTm_le_Tδ⟩).tendsto.mono_left
          (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hTm_pos)
            fun r hr ↦ ⟨hr.1.le, hr.2.le.trans hTm_le_Tδ⟩))
        exact le_of_tendsto hcw (Filter.eventually_of_mem (Ioo_mem_nhdsLT hTm_pos)
          fun r hr ↦ hbd r ⟨hr.1.le, hr.2⟩)
      exact ⟨hle_lim h2Sup hH2Sup_cont δ_dlx fun r hr ↦ (h_below_Ioo r hr).1,
        hle_lim relL2Sup hrel_cont (3 * C₁ * δ) fun r hr ↦ (h_below_Ioo r hr).2⟩
    · exact h_below_Ioo t ⟨ht.1, hlt⟩
  have h_point_below : ∀ t ∈ Icc 0 Tm,
      h2Norm t ≤ δ_dlx ∧ l2Norm t ≤ 3 * C₁ * δ * modeEnvelope 1 c lam t := fun t ht ↦ by
    have ⟨h1, h2⟩ := h_below t ht
    have hbdd1 : BddAbove (h2Norm '' Icc 0 t) :=
      (isCompact_Icc.image_of_continuousOn
        (hH2_cont_Icc.mono (Icc_subset_Icc_right (ht.2.trans hTm_le_Tδ)))).bddAbove
    have hbdd2 : BddAbove ((fun s ↦ l2Norm s / modeEnvelope 1 c lam s) '' Icc 0 t) :=
      (isCompact_Icc.image_of_continuousOn (((hL2_cont_Icc.div
        (continuous_modeEnvelope 1 c lam).continuousOn
        fun s _ ↦ (modeEnvelope_pos le_rfl hv₀_l2_pos.ne' s).ne').mono
        (Icc_subset_Icc_right (ht.2.trans hTm_le_Tδ))))).bddAbove
    have hh2_le : h2Norm t ≤ h2Sup t := le_csSup hbdd1 ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩
    have hl2_le : l2Norm t / modeEnvelope 1 c lam t ≤ relL2Sup t :=
      le_csSup hbdd2 ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩
    have hF : 0 < modeEnvelope 1 c lam t := modeEnvelope_pos le_rfl hv₀_l2_pos.ne' t
    exact ⟨hh2_le.trans h1, ((div_le_iff₀ hF).mp (hl2_le.trans h2)).trans_eq (by ring)⟩
  have hH2_boot : ∀ t ∈ Icc 0 Tm, h2Sup t ≤ 2 * C₂ * δ * modeEnvelope 1 c lam t := fun t ht ↦ by
    refine csSup_le ⟨h2Norm 0, 0, ⟨le_rfl, ht.1⟩, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    have hdlx_s := hdlx hs.1 hsol_nl
      (fun r hr ↦ (h_point_below r ⟨hr.1, hr.2.trans (hs.2.trans ht.2)⟩).1)
      s ⟨hs.1, le_rfl⟩
    rw [hu₀_h2_norm] at hdlx_s
    have hl2_s : ∫ r in (0 : ℝ)..s, l2Norm r ≤
        3 * C₁ * δ * ∫ r in (0 : ℝ)..s, modeEnvelope 1 c lam r := by
      have hi1 : IntervalIntegrable l2Norm volume 0 s :=
        (hL2_cont_Icc.mono (uIcc_of_le hs.1 ▸ Icc_subset_Icc_right
          (hs.2.trans (ht.2.trans hTm_le_Tδ)))).intervalIntegrable
      have hi2 : IntervalIntegrable (fun r ↦ 3 * C₁ * δ * modeEnvelope 1 c lam r) volume 0 s :=
        ((continuous_const.mul (continuous_modeEnvelope 1 c lam)).intervalIntegrable 0 s)
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hs.1 hi1 hi2 fun r hr ↦
        (h_point_below r ⟨hr.1, hr.2.trans (hs.2.trans ht.2)⟩).2
    have hint_env : ∫ r in (0 : ℝ)..s, modeEnvelope 1 c lam r =
        c₀ / Λ * (Real.exp (Λ * s) - 1) := by
      have heq : (fun r ↦ modeEnvelope 1 c lam r) = fun r ↦ c₀ * Real.exp (Λ * r) :=
        funext fun r ↦ by
          simp [modeEnvelope_apply, Finset.range_one, abs_of_pos hv₀_l2_pos, c, lam]
      have hd (r : ℝ) : HasDerivAt (fun y ↦ (c₀ / Λ) * Real.exp (Λ * y))
          (c₀ * Real.exp (Λ * r)) r :=
        (((hasDerivAt_id r).const_mul Λ).exp).const_mul (c₀ / Λ) |>.congr_deriv
          (by dsimp; field_simp [hΛ_pos.ne'])
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := s)
        (fun r _ ↦ hd r) ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 s)
      rw [heq, hftc]; simp [mul_zero, Real.exp_zero]; ring
    have hC2s := hC₂_bd δ s hδ_pos.le hs.1
    rw [Finset.range_one, Finset.sum_singleton, abs_of_pos hv₀_l2_pos] at hC2s
    have hFmono : modeEnvelope 1 c lam s ≤ modeEnvelope 1 c lam t :=
      monotone_modeEnvelope (fun _ _ ↦ hΛ_pos.le) hs.2
    have hstep1 : C_dlx * (δ * Ca_H2) + C_dlx * ∫ r in (0 : ℝ)..s, l2Norm r ≤
        C₂ * δ * modeEnvelope 1 c lam s := by
      have hm1 := mul_le_mul_of_nonneg_left (hl2_s.trans_eq (by rw [hint_env])) hC_dlx_pos.le
      calc C_dlx * (δ * Ca_H2) + C_dlx * ∫ r in (0 : ℝ)..s, l2Norm r
          ≤ C_dlx * (δ * Ca_H2) +
              C_dlx * (3 * C₁ * δ * (c₀ / Λ * (Real.exp (Λ * s) - 1))) := by linarith
        _ = C_dlx * NavierSlip.cellH2Norm L v₀ * δ +
              C_dlx * (3 * C₁) * δ * (c₀ / Λ * (Real.exp (Λ * s) - 1)) := by ring
        _ ≤ C₂ * δ * modeEnvelope 1 c lam s := hC2s
    have hstep2 : C₂ * δ * modeEnvelope 1 c lam s ≤ 2 * C₂ * δ * modeEnvelope 1 c lam t := by
      have h1 : C₂ * δ * modeEnvelope 1 c lam s ≤ C₂ * δ * modeEnvelope 1 c lam t :=
        mul_le_mul_of_nonneg_left hFmono (mul_nonneg hC₂_pos.le hδ_pos.le)
      nlinarith [mul_nonneg hC₂_pos.le hδ_pos.le, modeEnvelope_nonneg 1 c lam t]
    exact hdlx_s.trans (hstep1.trans hstep2)
  let y' : ℝ → ℝ := fun t ↦ 2 * ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
    ⟪deriv (fun s ↦ ud (s, NavierSlip.pt2 x₁ x₂)) t, ud (t, NavierSlip.pt2 x₁ x₂)⟫_ℝ
  have hDiff_ode : ∀ t ∈ Ioo 0 Tm,
      HasDerivAt y (y' t) t ∧ y' t ≤ (3 * Λ) * y t + C_gron_rhs * (δ ^ 2) ^ 2 *
        (modeEnvelope 1 c2 lam2 t) ^ 2 := fun t ht ↦ by
    have hh2_t : h2Norm t ≤ 2 * C₂ * δ * modeEnvelope 1 c lam t := by
      have hbdd : BddAbove (h2Norm '' Icc 0 t) :=
        (isCompact_Icc.image_of_continuousOn
          (hH2_cont_Icc.mono (Icc_subset_Icc_right (ht.2.le.trans hTm_le_Tδ)))).bddAbove
      exact (le_csSup hbdd ⟨t, ⟨ht.1.le, le_rfl⟩, rfl⟩).trans (hH2_boot t ⟨ht.1.le, ht.2.le⟩)
    exact difference_energy_deriv_le hL hμ hΛ_pos hδ_pos hC_conv_pos hC₂_pos hv₀_cd hv₀_div
      hv₀_bc hv₀_h2 hv₀_l2_pos (fun _ hn ↦ firstGrowthRate_le_maxGrowthRate hμ hn) hlin hu_cd
      hq_cd hu₀_sym hsol_nl hconv ht.1 hh2_t
  have hy_gron : ∀ t ∈ Icc 0 Tm, y t ≤ C₃_sq * (δ ^ 2) ^ 2 * (modeEnvelope 1 c2 lam2 t) ^ 2 :=
    hgron_ioo hTm_pos.le hy_zero (hy_cont.mono (Icc_subset_Icc_right hTm_le_Tδ))
      (fun t ht ↦ (hDiff_ode t ht).1) (fun t ht ↦ (hDiff_ode t ht).2)
  have hDiff_boot : ∀ t ∈ Icc 0 Tm,
      NavierSlip.cellL2Norm L (fun x ↦ ud (t, x)) ≤ C₃ * δ ^ 2 * (modeEnvelope 1 c lam t) ^ 2 := by
    intro t ht
    have hm_eq : modeEnvelope 1 c2 lam2 t = (modeEnvelope 1 c lam t) ^ 2 := by
      simp only [modeEnvelope_apply, Finset.range_one, Finset.sum_singleton, c, lam, c2, lam2,
        abs_of_pos hv₀_l2_pos, abs_of_pos (sq_pos_of_pos hv₀_l2_pos), mul_pow,
        ← Real.exp_nat_mul]
      congr 2; ring_nf
    have hsq := hy_gron t ht
    rw [hm_eq] at hsq
    rw [NavierSlip.cellL2Norm_apply]
    refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
    rw [show C₃_sq * (δ ^ 2) ^ 2 * ((modeEnvelope 1 c lam t) ^ 2) ^ 2 =
        (C₃ * δ ^ 2 * (modeEnvelope 1 c lam t) ^ 2) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt hC₃_sq_pos.le]]
    exact Real.sqrt_sq (mul_nonneg (mul_nonneg hC₃_pos.le (sq_nonneg δ)) (sq_nonneg _))
  have hL2_split : ∀ t ∈ Icc 0 Tm,
      l2Sup t ≤ 2 * C₁ * δ * modeEnvelope 1 c lam t +
        C₃ * δ ^ 2 * (modeEnvelope 1 c lam t) ^ 2 := fun t ht ↦ by
    have hF_pos : 0 < modeEnvelope 1 c lam t := modeEnvelope_pos le_rfl hv₀_l2_pos.ne' t
    have hrel_ub : relL2Sup t ≤ δ + C₃ * δ ^ 2 * modeEnvelope 1 c lam t := by
      refine csSup_le ⟨l2Norm 0 / modeEnvelope 1 c lam 0, 0, ⟨le_rfl, ht.1⟩, rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      have hFs : 0 < modeEnvelope 1 c lam s := modeEnvelope_pos le_rfl hv₀_l2_pos.ne' s
      have htri : l2Norm s ≤
          NavierSlip.cellL2Norm L (fun x ↦ uLin (s, x)) +
            NavierSlip.cellL2Norm L (fun x ↦ ud (s, x)) := by
        have hadd := NavierSlip.cellL2Norm_add_le hL.le (huLin_cont_slice s hs.1)
          ((hu_cont_slice s hs.1).sub (huLin_cont_slice s hs.1))
        have heq : (fun x ↦ uLin (s, x)) + ((fun x ↦ u (s, x)) - fun x ↦ uLin (s, x)) =
            fun x ↦ u (s, x) := by ext x i; simp
        have hud_eq : (fun x ↦ u (s, x)) - (fun x ↦ uLin (s, x)) = fun x ↦ ud (s, x) := rfl
        rw [heq, hud_eq] at hadd
        exact hadd
      have hlin_l2 : NavierSlip.cellL2Norm L (fun x ↦ uLin (s, x)) =
          δ * modeEnvelope 1 c lam s := by
        rw [show (fun x ↦ uLin (s, x)) = fun x ↦ (δ * Real.exp (Λ * s)) • v₀ x from
          funext (huLin_eq s), cellL2Norm_smul_paper, abs_of_pos (mul_pos hδ_pos (Real.exp_pos _))]
        simp only [modeEnvelope_apply, Finset.range_one, Finset.sum_singleton, c, lam,
          abs_of_pos hv₀_l2_pos]
        ring
      have hud_s := hDiff_boot s ⟨hs.1, hs.2.trans ht.2⟩
      have hdiv : l2Norm s / modeEnvelope 1 c lam s ≤ δ + C₃ * δ ^ 2 * modeEnvelope 1 c lam s := by
        rw [div_le_iff₀ hFs]
        calc l2Norm s
            ≤ δ * modeEnvelope 1 c lam s + C₃ * δ ^ 2 * (modeEnvelope 1 c lam s) ^ 2 := by
              linarith only [htri, hlin_l2, hud_s]
          _ = (δ + C₃ * δ ^ 2 * modeEnvelope 1 c lam s) * modeEnvelope 1 c lam s := by ring
      have hF_mono : modeEnvelope 1 c lam s ≤ modeEnvelope 1 c lam t :=
        monotone_modeEnvelope (fun _ _ ↦ hΛ_pos.le) hs.2
      have hmul : C₃ * δ ^ 2 * modeEnvelope 1 c lam s ≤ C₃ * δ ^ 2 * modeEnvelope 1 c lam t :=
        mul_le_mul_of_nonneg_left hF_mono (mul_nonneg hC₃_pos.le (sq_nonneg δ))
      linarith only [hdiv, hmul]
    have h1 := mul_le_mul_of_nonneg_right hrel_ub hF_pos.le
    have h2 : δ * modeEnvelope 1 c lam t ≤ 2 * C₁ * δ * modeEnvelope 1 c lam t := by
      have h12 : (1 : ℝ) ≤ 2 * C₁ := by linarith only [hC₁_ge1]
      calc δ * modeEnvelope 1 c lam t
          = 1 * (δ * modeEnvelope 1 c lam t) := (one_mul _).symm
        _ ≤ (2 * C₁) * (δ * modeEnvelope 1 c lam t) :=
            mul_le_mul_of_nonneg_right h12 (mul_nonneg hδ_pos.le hF_pos.le)
        _ = 2 * C₁ * δ * modeEnvelope 1 c lam t := by ring
    calc l2Sup t
        = relL2Sup t * modeEnvelope 1 c lam t := rfl
      _ ≤ (δ + C₃ * δ ^ 2 * modeEnvelope 1 c lam t) * modeEnvelope 1 c lam t := h1
      _ = δ * modeEnvelope 1 c lam t + C₃ * δ ^ 2 * (modeEnvelope 1 c lam t) ^ 2 := by ring
      _ ≤ 2 * C₁ * δ * modeEnvelope 1 c lam t + C₃ * δ ^ 2 * (modeEnvelope 1 c lam t) ^ 2 := by
          linarith only [h2]
  have hSep_split : ∀ t ∈ Icc 0 Tm,
      δ * |c (1 - 1)| * Real.exp (lam (1 - 1) * t) -
        2 * (C₃ * δ ^ 2 * (modeEnvelope 1 c lam t) ^ 2) ≤ l2Norm t := fun t ht ↦ by
    have htri : NavierSlip.cellL2Norm L (fun x ↦ uLin (t, x)) ≤
        l2Norm t + NavierSlip.cellL2Norm L (fun x ↦ ud (t, x)) := by
      have hs := NavierSlip.cellL2Norm_sub_le hL.le (hu_cont_slice t ht.1)
        ((hu_cont_slice t ht.1).sub (huLin_cont_slice t ht.1))
      have heq : (fun x ↦ u (t, x)) - ((fun x ↦ u (t, x)) - fun x ↦ uLin (t, x)) =
          fun x ↦ uLin (t, x) := by ext x i; simp
      have hud_eq : (fun x ↦ u (t, x)) - (fun x ↦ uLin (t, x)) = fun x ↦ ud (t, x) := rfl
      rw [heq, hud_eq] at hs
      exact hs
    have hlin_l2 : NavierSlip.cellL2Norm L (fun x ↦ uLin (t, x)) =
        δ * |c (1 - 1)| * Real.exp (lam (1 - 1) * t) := by
      rw [show (fun x ↦ uLin (t, x)) = fun x ↦ (δ * Real.exp (Λ * t)) • v₀ x from
        funext (huLin_eq t), cellL2Norm_smul_paper, abs_of_pos (mul_pos hδ_pos (Real.exp_pos _))]
      simp only [Nat.sub_self, c, lam, abs_of_pos hv₀_l2_pos]; ring
    have hud_t := hDiff_boot t ht
    linarith only [htri, hlin_l2, hud_t, NavierSlip.cellL2Norm_nonneg L (fun x ↦ ud (t, x))]
  have hboot := bootstrap_exit_time_and_separation (N := 1) (c := c) (lam := lam)
    (Tmax := Tδ) (Tδ := Tδ) (δ := δ) (δ₀ := δ₀_raw) (ε₀ := ε₀)
    (C₁ := C₁) (C₂ := C₂) (C₃ := C₃) (C₄ := C₄)
    (h2Norm := h2Sup) (l2Norm := l2Sup)
    (diffL2Norm := fun t ↦ C₃ * δ ^ 2 * (modeEnvelope 1 c lam t) ^ 2) (sepL2Norm := l2Norm)
    le_rfl hv₀_l2_pos.ne' (fun _ _ ↦ hΛ_pos) hδ_pos hδ₀_raw_pos hε₀_pos hC₁_pos hC₂_pos hC₃_pos
    one_pos hTδ_pos le_rfl hTδ_eq
    (fun t _ ↦ by
      simp only [modeEnvelope_apply, Finset.range_one, Finset.sum_singleton, Nat.sub_self, C₄,
        one_mul, le_rfl])
    (by
      have hm_pos : 0 < min (C₁ * δ₀_raw / (2 * C₂)) (min (C₁ / C₃) (1 / (4 * C₃ * C₄))) := by
        positivity
      dsimp [ε₀]; linarith only [hm_pos])
    hH2Sup_cont hL2Sup_cont hTstar_pos hTstar2_pos hH2_boot (fun _ _ ↦ le_rfl) hL2_split
    hSep_split
  have hsep : (1 / (2 * C₄)) * ε₀ ≤ l2Norm Tδ := hboot.2.2.2.1
  dsimp [C₄, l2Norm, Tδ] at hsep
  linarith only [hsep]

/-- **Theorem 2.2 (`\label{ThmNonlinear}`, lattice-fixed subcritical regime)**: for every
horizontal period $L > 0$, slip parameters $\Xi = (\xi_-, \xi_+) \in \mathbb{R}^2$, and
subcritical viscosity $0 < \mu < \mu_c(1/L, \Xi)$, there exist $\delta_0 \in (0, e^{-1}]$,
$\varepsilon_0 > 0$, $m_0 > 0$ (independent of $\delta$), $C_T > 0$, a normalized perturbation
profile $\mathbf{v}_0$ with $\|\mathbf{v}_0\|_{H^2(\Omega_L)} = 1$, and an escape time
$T^\delta > 0$ ($T^\delta = O(|\log \delta|)$ and $T^\delta \to +\infty$ as $\delta \to 0^+$)
such that for every $\delta \in (0, \delta_0)$, there exist two global periodic Navier–slip
solutions $(\mathbf{u}_1, q_1)$ (with initial datum $\delta \mathbf{v}_0$) and $(\mathbf{u}_2, q_2)$
satisfying $\|\mathbf{u}_1(0)\|_{H^2(\Omega_L)} + \|\mathbf{u}_2(0)\|_{H^2(\Omega_L)} \le \delta$,
$T^\delta \le C_T |\log \delta|$, and
$m_0 \varepsilon_0 \le \|\mathbf{u}_1(T^\delta) - \mathbf{u}_2(T^\delta)\|_{L^2(\Omega_L)}$. -/
theorem nonlinear_instability_of_lt_muCritK {L μ : ℝ} {Ξ : ℝ × ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hμc : μ < muCritK (1 / L) Ξ) :
    ∃ (δ₀ ε₀ m₀ Λ C_T : ℝ) (v₀ : Vec2 → Vec2) (T_esc : ℝ → ℝ),
      0 < δ₀ ∧ δ₀ ≤ Real.exp (-1) ∧ 0 < ε₀ ∧ 0 < m₀ ∧ Λ = maxGrowthRate L μ Ξ ∧ 0 < Λ ∧
      0 < C_T ∧
      ContDiff ℝ 2 v₀ ∧
      IsClassicalDivergenceFreeOn channelStrip v₀ ∧
      NavierSlip.IsNavierSlipVelocity L μ Ξ v₀ ∧
      0 < NavierSlip.cellL2Norm L v₀ ∧
      NavierSlip.cellH2Norm L v₀ = 1 ∧
      Tendsto T_esc (𝓝[>] 0) atTop ∧
      ∀ {δ : ℝ}, 0 < δ → δ < δ₀ →
        0 < T_esc δ ∧
        T_esc δ ≤ C_T * |Real.log δ| ∧
        ∃ (u₁₀ u₂₀ : Vec2 → Vec2) (u₁ u₂ : ℝ × Vec2 → Vec2) (q₁ q₂ : ℝ × Vec2 → ℝ),
          u₁₀ = (fun x ↦ δ • v₀ x) ∧
          NavierSlip.IsGlobalPeriodicNavierSlipSolution L μ Ξ u₁₀ u₁ q₁ ∧
          NavierSlip.IsGlobalPeriodicNavierSlipSolution L μ Ξ u₂₀ u₂ q₂ ∧
          NavierSlip.cellH2Norm L (fun x ↦ u₁ (0, x)) +
            NavierSlip.cellH2Norm L (fun x ↦ u₂ (0, x)) ≤ δ ∧
          m₀ * ε₀ ≤ NavierSlip.cellL2Norm L (fun x ↦ u₁ (T_esc δ, x) - u₂ (T_esc δ, x)) := by
  obtain ⟨δ₀_raw, ε₀, Λ, C_T_raw, vRaw, T_esc_raw, hδ₀_raw, _, hε₀_pos, hΛ_eq, hΛ_pos,
    hC_T_raw, hvRaw_cd, hvRaw_div, hvRaw_bc, hvRaw_l2_pos, hT_top, hraw⟩ :=
    nonlinear_instability_raw hL hμ hμc
  have hvRaw_h2 : NavierSlip.IsInChannelH2 vRaw := NavierSlip.isInChannelH2_of_contDiff hvRaw_cd
  set A : ℝ := NavierSlip.cellH2Norm L vRaw
  have hA_pos : 0 < A := by
    have hle := NavierSlip.cellL2Norm_le_sqrt_two_mul_cellH2Norm hL.le hvRaw_h2
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    nlinarith only [hvRaw_l2_pos, hle, hsq2]
  let v₀ : Vec2 → Vec2 := fun x ↦ A⁻¹ • vRaw x
  let δ₀ : ℝ := min (Real.exp (-1)) (δ₀_raw * A)
  let m₀ : ℝ := 1 / 2
  let C_T : ℝ := C_T_raw * (1 + |Real.log A|)
  let T_esc : ℝ → ℝ := fun δ ↦ T_esc_raw (δ / A)
  have hδ₀_pos : 0 < δ₀ := lt_min (Real.exp_pos (-1)) (mul_pos hδ₀_raw hA_pos)
  have hδ₀_exp : δ₀ ≤ Real.exp (-1) := min_le_left _ _
  have hC_T_pos : 0 < C_T := mul_pos hC_T_raw (by positivity)
  have hv₀_cd : ContDiff ℝ 2 v₀ := (contDiff_const (c := A⁻¹)).smul hvRaw_cd
  have hv₀_h2 : NavierSlip.IsInChannelH2 v₀ := NavierSlip.isInChannelH2_of_contDiff hv₀_cd
  have hv₀_div : IsClassicalDivergenceFreeOn channelStrip v₀ := by
    refine isClassicalDivergenceFreeOn_iff.2
      ⟨(hv₀_cd.differentiable (by decide)).differentiableOn, fun x hx ↦ ?_⟩
    change pointwiseDiv (fun y ↦ A⁻¹ • vRaw y) x = 0
    rw [pointwiseDiv_const_smul A⁻¹ (hvRaw_cd.differentiable (by decide) x),
      hvRaw_div.pointwiseDiv_eq_zero hx, mul_zero]
  have hv₀_bc : NavierSlip.IsNavierSlipVelocity L μ Ξ v₀ := isNavierSlipVelocity_smul A⁻¹ hvRaw_bc
  have hv₀_l2_pos : 0 < NavierSlip.cellL2Norm L v₀ := by
    rw [cellL2Norm_smul_paper L A⁻¹ vRaw, abs_of_pos (inv_pos.mpr hA_pos)]
    exact mul_pos (inv_pos.mpr hA_pos) hvRaw_l2_pos
  have hv₀_h2_one : NavierSlip.cellH2Norm L v₀ = 1 := by
    rw [cellH2Norm_smul_paper L A⁻¹ hvRaw_h2, abs_of_pos (inv_pos.mpr hA_pos),
      inv_mul_cancel₀ hA_pos.ne']
  have hdiv_tend : Tendsto (fun δ : ℝ ↦ δ / A) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨(continuous_id.div_const A).tendsto 0 |>.mono_left nhdsWithin_le_nhds |>.trans_eq
          (by simp),
        eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ div_pos hδ hA_pos⟩
  have hT_top' : Tendsto T_esc (𝓝[>] 0) atTop := hT_top.comp hdiv_tend
  refine ⟨δ₀, ε₀, m₀, Λ, C_T, v₀, T_esc, hδ₀_pos, hδ₀_exp, hε₀_pos, by norm_num, hΛ_eq,
    hΛ_pos, hC_T_pos, hv₀_cd, hv₀_div, hv₀_bc, hv₀_l2_pos, hv₀_h2_one, hT_top', ?_⟩
  intro δ hδ_pos hδ_lt
  have hδ_lt_exp : δ < Real.exp (-1) := lt_of_lt_of_le hδ_lt (min_le_left _ _)
  have hδ_lt_scaled : δ < δ₀_raw * A := lt_of_lt_of_le hδ_lt (min_le_right _ _)
  set δ' : ℝ := δ / A
  have hδ'_pos : 0 < δ' := div_pos hδ_pos hA_pos
  have hδ'_lt : δ' < δ₀_raw := (div_lt_iff₀ hA_pos).mpr hδ_lt_scaled
  obtain ⟨hT'_pos, hT'_log, u₁, q₁, hsol₁_raw, hh2_raw, hsep_raw⟩ := hraw hδ'_pos hδ'_lt
  have hlog_δ_lt : Real.log δ < -1 := by
    have h := Real.log_lt_log hδ_pos hδ_lt_exp
    rwa [Real.log_exp] at h
  have h1_le_abs_log : 1 ≤ |Real.log δ| := by
    rw [abs_of_neg (by linarith)]; linarith
  have hlog_div_le : |Real.log δ'| ≤ (1 + |Real.log A|) * |Real.log δ| := by
    dsimp [δ']
    rw [Real.log_div hδ_pos.ne' hA_pos.ne']
    calc
      |Real.log δ - Real.log A| ≤ |Real.log δ| + |Real.log A| := abs_sub _ _
      _ ≤ |Real.log δ| + |Real.log A| * |Real.log δ| :=
        add_le_add_right (le_mul_of_one_le_right (abs_nonneg _) h1_le_abs_log) _
      _ = (1 + |Real.log A|) * |Real.log δ| := by ring
  have hT_log_bd : T_esc δ ≤ C_T * |Real.log δ| := by
    dsimp [T_esc, C_T]
    exact hT'_log.trans ((mul_le_mul_of_nonneg_left hlog_div_le hC_T_raw.le).trans_eq (by ring))
  let u₁₀ : Vec2 → Vec2 := fun x ↦ δ • v₀ x
  have hu10_eq : (fun x ↦ δ' • vRaw x) = u₁₀ := by
    ext x i
    simp only [u₁₀, v₀, δ', PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have hsol₁ : NavierSlip.IsGlobalPeriodicNavierSlipSolution L μ Ξ u₁₀ u₁ q₁ :=
    hu10_eq ▸ hsol₁_raw
  have hu10_cd : ContDiff ℝ 2 u₁₀ := (contDiff_const (c := δ)).smul hv₀_cd
  have hu10_h2 : NavierSlip.IsInChannelH2 u₁₀ := NavierSlip.isInChannelH2_of_contDiff hu10_cd
  have hu1_0_h2 : NavierSlip.cellH2Norm L (fun x ↦ u₁ (0, x)) = δ := by
    obtain ⟨hu_init, _, _, _, _, ⟨hH2_u, _⟩⟩ :=
      NavierSlip.isGlobalPeriodicNavierSlipSolution_iff.1 hsol₁
    have hvec0 :
        NavierSlip.cellH2Vec L (hH2_u ⟨0, le_rfl⟩) = NavierSlip.cellH2Vec L hu10_h2 := by
      ext i
      rw [NavierSlip.cellH2Vec_apply, NavierSlip.cellH2Vec_apply]
      refine sliceWkp_eq_of_value_ae_eq _ ?_
      filter_upwards
        [value_sliceWkp_ae (NavierSlip.isInChannelH2_iff.1 hu10_h2 i) 0 (2 * Real.pi * L),
          ae_restrict_mem (NavierSlip.periodicCell L).isOpen.measurableSet] with x h2 hx
      rw [h2, hu_init x (NavierSlip.periodicCell_subset_closedChannelStrip L hx)]
    rw [NavierSlip.cellH2Norm_of_isInChannelH2 L (hH2_u ⟨0, le_rfl⟩), hvec0,
      ← NavierSlip.cellH2Norm_of_isInChannelH2 L hu10_h2,
      show u₁₀ = fun x ↦ δ • v₀ x from rfl, cellH2Norm_smul_paper L δ hv₀_h2,
      abs_of_pos hδ_pos, hv₀_h2_one, mul_one]
  have hu2_0_h2 : NavierSlip.cellH2Norm L (fun x ↦ (0 : ℝ × Vec2 → Vec2) (0, x)) = 0 := by
    rw [show (fun x ↦ (0 : ℝ × Vec2 → Vec2) (0, x)) = fun x ↦ (0 : ℝ) • v₀ x from
      funext fun x ↦ (zero_smul ℝ (v₀ x)).symm, cellH2Norm_smul_paper L 0 hv₀_h2, abs_zero,
      zero_mul]
  have hsub_eq : (fun x ↦ u₁ (T_esc δ, x) - (0 : ℝ × Vec2 → Vec2) (T_esc δ, x)) =
      fun x ↦ u₁ (T_esc_raw δ', x) := by
    ext x i; simp [T_esc, δ']
  refine ⟨hT'_pos, hT_log_bd, u₁₀, 0, u₁, 0, q₁, 0, rfl, hsol₁,
    NavierSlip.isGlobalPeriodicNavierSlipSolution_zero L μ Ξ, ?_, ?_⟩
  · linarith only [hu1_0_h2, hu2_0_h2]
  · rw [hsub_eq]; dsimp [m₀]; linarith only [hsep_raw]

/-- **Theorem 2.2 (`\label{ThmNonlinear}`)**: whenever $\Xi = (\xi_-, \xi_+) \in \mathbb{R}^2$
and $0 < \mu < \mu_c(\Xi)$, there exists a horizontal period $L > 0$ such that the trivial steady
state $(0, 0)$ of the 2D periodic Navier–slip Navier–Stokes equations on
$\Omega_L = 2\pi L \mathbb{T} \times (-1, 1)$ is nonlinearly unstable in $L^2(\Omega_L)$ with
respect to $H^2(\Omega_L)$-small perturbations: two global solutions $(\mathbf{u}_1, q_1)$ and
$(\mathbf{u}_2, q_2)$ have $\|\mathbf{u}_1(0)\|_{H^2} + \|\mathbf{u}_2(0)\|_{H^2} \le \delta$ and
separate by $m_0 \varepsilon_0 \le \|\mathbf{u}_1(T^\delta) - \mathbf{u}_2(T^\delta)\|_{L^2}$
at a positive time $T^\delta = O(|\log \delta|)$ (with $T^\delta \to +\infty$ as
$\delta \to 0^+$). -/
theorem nonlinear_instability_of_lt_muCrit {μ : ℝ} {Ξ : ℝ × ℝ}
    (hμ : 0 < μ) (hμc : μ < muCrit Ξ) :
    ∃ (L δ₀ ε₀ m₀ Λ C_T : ℝ) (v₀ : Vec2 → Vec2) (T_esc : ℝ → ℝ),
      0 < L ∧ 0 < δ₀ ∧ δ₀ ≤ Real.exp (-1) ∧ 0 < ε₀ ∧ 0 < m₀ ∧ Λ = maxGrowthRate L μ Ξ ∧
      0 < Λ ∧ 0 < C_T ∧
      ContDiff ℝ 2 v₀ ∧
      IsClassicalDivergenceFreeOn channelStrip v₀ ∧
      NavierSlip.IsNavierSlipVelocity L μ Ξ v₀ ∧
      0 < NavierSlip.cellL2Norm L v₀ ∧
      NavierSlip.cellH2Norm L v₀ = 1 ∧
      Tendsto T_esc (𝓝[>] 0) atTop ∧
      ∀ {δ : ℝ}, 0 < δ → δ < δ₀ →
        0 < T_esc δ ∧
        T_esc δ ≤ C_T * |Real.log δ| ∧
        ∃ (u₁₀ u₂₀ : Vec2 → Vec2) (u₁ u₂ : ℝ × Vec2 → Vec2) (q₁ q₂ : ℝ × Vec2 → ℝ),
          u₁₀ = (fun x ↦ δ • v₀ x) ∧
          NavierSlip.IsGlobalPeriodicNavierSlipSolution L μ Ξ u₁₀ u₁ q₁ ∧
          NavierSlip.IsGlobalPeriodicNavierSlipSolution L μ Ξ u₂₀ u₂ q₂ ∧
          NavierSlip.cellH2Norm L (fun x ↦ u₁ (0, x)) +
            NavierSlip.cellH2Norm L (fun x ↦ u₂ (0, x)) ≤ δ ∧
          m₀ * ε₀ ≤ NavierSlip.cellL2Norm L (fun x ↦ u₁ (T_esc δ, x) - u₂ (T_esc δ, x)) := by
  obtain ⟨k₀, hlt, hk₀⟩ :=
    ((tendsto_order.mp (tendsto_muCritK_nhdsGT Ξ)).1 μ hμc |>.and self_mem_nhdsWithin).exists
  have hk₀_pos : 0 < k₀ := hk₀
  have hL_pos : 0 < 1 / k₀ := one_div_pos.mpr hk₀_pos
  have hμcL : μ < muCritK (1 / (1 / k₀)) Ξ := by simpa [one_div_one_div] using hlt
  obtain ⟨δ₀, ε₀, m₀, Λ, C_T, v₀, T_esc, hrest⟩ :=
    nonlinear_instability_of_lt_muCritK hL_pos hμ hμcL
  exact ⟨1 / k₀, δ₀, ε₀, m₀, Λ, C_T, v₀, T_esc, hL_pos, hrest⟩

-- Non-vacuity witness confirming the subcritical regime `0 < μ < muCrit Ξ` is inhabited.
example :
    ∃ (L δ₀ ε₀ m₀ Λ C_T : ℝ) (v₀ : Vec2 → Vec2) (T_esc : ℝ → ℝ),
      0 < L ∧ 0 < δ₀ ∧ δ₀ ≤ Real.exp (-1) ∧ 0 < ε₀ ∧ 0 < m₀ ∧
      Λ = maxGrowthRate L (1 / 2) (1, 1) ∧ 0 < Λ ∧ 0 < C_T ∧
      ContDiff ℝ 2 v₀ ∧ IsClassicalDivergenceFreeOn channelStrip v₀ ∧
      NavierSlip.IsNavierSlipVelocity L (1 / 2) (1, 1) v₀ ∧
      0 < NavierSlip.cellL2Norm L v₀ ∧ NavierSlip.cellH2Norm L v₀ = 1 ∧
      Tendsto T_esc (𝓝[>] 0) atTop ∧
      ∀ {δ : ℝ}, 0 < δ → δ < δ₀ →
        0 < T_esc δ ∧ T_esc δ ≤ C_T * |Real.log δ| ∧
        ∃ (u₁₀ u₂₀ : Vec2 → Vec2) (u₁ u₂ : ℝ × Vec2 → Vec2) (q₁ q₂ : ℝ × Vec2 → ℝ),
          u₁₀ = (fun x ↦ δ • v₀ x) ∧
          NavierSlip.IsGlobalPeriodicNavierSlipSolution L (1 / 2) (1, 1) u₁₀ u₁ q₁ ∧
          NavierSlip.IsGlobalPeriodicNavierSlipSolution L (1 / 2) (1, 1) u₂₀ u₂ q₂ ∧
          NavierSlip.cellH2Norm L (fun x ↦ u₁ (0, x)) +
            NavierSlip.cellH2Norm L (fun x ↦ u₂ (0, x)) ≤ δ ∧
          m₀ * ε₀ ≤ NavierSlip.cellL2Norm L (fun x ↦ u₁ (T_esc δ, x) - u₂ (T_esc δ, x)) :=
  nonlinear_instability_of_lt_muCrit (μ := 1 / 2) (Ξ := (1, 1)) (by norm_num) (by
    rw [muCrit_def]; norm_num [Real.sqrt_one])

end Papers.arxiv_2512_23946
