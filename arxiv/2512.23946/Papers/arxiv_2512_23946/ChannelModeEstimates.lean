module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien-Tai Nguyen, "A nonlinear instability
   result to the Navier-Stokes equations with Navier slip boundary conditions",
   arXiv:2512.23946, https://arxiv.org/abs/2512.23946. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NavierSlip.Uniqueness
public import Papers.arxiv_2512_23946.LinearInstability
public import Papers.arxiv_2512_23946.SharpGrowthRate

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Channel Mode Regularity, Domain Bridges, and Norm Estimates

Provides domain-compatibility lemmas between `Defs.lean` and `NavierSlip`, dominant normal-mode
extraction for Theorem 2.2 (`\label{ThmNonlinear}`), $C^2$/$C^1$ regularity of normal-mode
profiles, period-cell $L^2$/$H^2$ scaling, running-supremum continuity, and continuity of the
cell $L^2$ norm along $H^2$-continuous trajectories.

## Source correspondence

- Section 4 (`Navier-revision.tex`, `arXiv:2512.23946v2`,
  lines 495–572): `exists_dominant_eigenmode`, `normalModeVelocity_contDiff`,
  `normalModePressure_contDiff`, `cellL2Norm_pos_of_continuous_pt`,
  `continuous_l2_of_continuous_cellH2Vec`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_23946

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE TauCeti.PDE.ChannelStokes
open scoped ContDiff Topology

/-! ### Domain bridges, dominant normal mode extraction, and mode estimates -/

private lemma mkVec2_eq_pt2_cm (x₁ x₂ : ℝ) : mkVec2 x₁ x₂ = NavierSlip.pt2 x₁ x₂ := by
  ext i; fin_cases i <;> simp

/-- Pointwise divergence scales homogeneously under scalar multiplication. -/
theorem pointwiseDiv_const_smul (c : ℝ) {v : Vec2 → Vec2} {x : Vec2}
    (hv : DifferentiableAt ℝ v x) :
    pointwiseDiv (fun y ↦ c • v y) x = c * pointwiseDiv v x := by
  have hfd : fderiv ℝ (fun y ↦ c • v y) x = c • fderiv ℝ v x :=
    (hv.hasFDerivAt.const_smul c).fderiv
  rw [pointwiseDiv_apply, pointwiseDiv_apply, hfd]
  change LinearMap.trace ℝ Vec2 (c • (fderiv ℝ v x : Vec2 →ₗ[ℝ] Vec2)) = _
  rw [LinearMap.map_smul, smul_eq_mul]

private lemma rayleighGrowth1D_neg (k μ : ℝ) (Ξ : ℝ × ℝ) (ϕ : H2ZeroSlab) :
    rayleighGrowth1D (-k) μ Ξ ϕ = rayleighGrowth1D k μ Ξ ϕ := by
  rw [rayleighGrowth1D_def, rayleighGrowth1D_def, neg_sq k, show (-k) ^ 4 = k ^ 4 by ring]

private lemma firstGrowthRate_neg (k μ : ℝ) (Ξ : ℝ × ℝ) :
    firstGrowthRate (-k) μ Ξ = firstGrowthRate k μ Ξ := by
  rw [firstGrowthRate_def, firstGrowthRate_def]
  congr 1; ext r; simp only [mem_ofPred_eq, rayleighGrowth1D_neg]

private lemma firstGrowthRate_eq_sup_fourthOrder (k μ : ℝ) (Ξ : ℝ × ℝ) :
    firstGrowthRate k μ Ξ =
      sSup {r : ℝ | ∃ ϕ : H2ZeroSlab, ϕ ≠ 0 ∧ r = fourthOrderRayleighQuotient k μ Ξ ϕ} := by
  rw [firstGrowthRate_eq_rayleigh]; congr 1; ext r
  simp only [mem_ofPred_eq, rayleighGrowth1D_eq_navierBilinearForm_div_dirichletForm,
    fourthOrderRayleighQuotient_def, dirichletNormSq_eq_dirichletForm]

/-- Every nonzero function in $\tilde{H}^2((-1, 1))$ takes a nonzero value at some interior point
of $(-1, 1)$. -/
theorem exists_val_ne_zero_of_ne_zero {ϕ : H2ZeroSlab} (hϕ : ϕ ≠ 0) :
    ∃ y₀ ∈ Ioo (-1 : ℝ) 1, ϕ.val y₀ ≠ 0 := by
  by_contra hnone; push Not at hnone
  have hder0 : ∀ y ∈ Ioo (-1 : ℝ) 1, ϕ.deriv y = 0 := fun y hy ↦ by
    have hev : ϕ.val =ᶠ[𝓝 y] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦ hnone z hz
    simpa [hev.deriv_eq] using (ϕ.hasDerivAt_val hy).deriv.symm
  have hdir0 : dirichletForm 1 ϕ ϕ = 0 := by
    rw [dirichletForm_def, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
    exact integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ by
      simp [hnone y hy, hder0 y hy])
  linarith [dirichletForm_pos_of_ne_zero 1 hϕ]

/-- Extracts a positive integer harmonic $n > 0$ and dominant fourth-order eigenmode
$(\Lambda, \phi_0, \phi_0^{\mathrm{ext}})$ attaining $\Lambda = \max_{k \in L^{-1}\mathbb{Z}
\setminus \{0\}} \lambda_1(k) > 0$ whenever $0 < \mu < \mu_c(1/L, \Xi)$. -/
theorem exists_dominant_eigenmode {L μ : ℝ} {Ξ : ℝ × ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hμc : μ < muCritK (1 / L) Ξ) :
    ∃ (n : ℤ) (ϕ₀ : H2ZeroSlab) (ϕ₀Ext : ℝ → ℝ),
      0 < n ∧ 0 < maxGrowthRate L μ Ξ ∧ ϕ₀ ≠ 0 ∧
      IsFourthOrderEigenSol ((n : ℝ) / L) μ (maxGrowthRate L μ Ξ) Ξ ϕ₀Ext ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, ϕ₀Ext x = ϕ₀.val x ∧ deriv ϕ₀Ext x = ϕ₀.deriv x) := by
  obtain ⟨n₀, hn₀, hΛ_eq⟩ := exists_maxGrowthRate_attained hL hμ (Ξ := Ξ)
  let n : ℤ := if 0 < n₀ then n₀ else -n₀
  have hn_pos : 0 < n := by
    dsimp [n]; split_ifs with h
    · exact h
    · exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hn₀)
  have hfirst_eq : firstGrowthRate ((n : ℝ) / L) μ Ξ = firstGrowthRate ((n₀ : ℝ) / L) μ Ξ := by
    dsimp [n]; split_ifs
    · rfl
    · rw [Int.cast_neg, neg_div, firstGrowthRate_neg]
  have hΛ_pos : 0 < maxGrowthRate L μ Ξ := by
    have h1 := firstGrowthRate_pos_of_lt_muCritK (by positivity : 0 < 1 / L) hμ hμc
    have h2 : firstGrowthRate (((1 : ℤ) : ℝ) / L) μ Ξ ≤ maxGrowthRate L μ Ξ :=
      firstGrowthRate_le_maxGrowthRate hμ one_ne_zero
    simp only [Int.cast_one] at h2; linarith
  obtain ⟨lam₀, ϕ₀, ϕ₀Ext, hϕ₀_ne, hsol, hext, _, hsup, _⟩ :=
    isMaxOn_fourthOrderRayleighQuotient (k := (n : ℝ) / L) hμ Ξ
  have hlam_eq : lam₀ = maxGrowthRate L μ Ξ := by
    rw [← hsup, ← firstGrowthRate_eq_sup_fourthOrder, hfirst_eq, ← hΛ_eq]
  rw [hlam_eq] at hsol
  exact ⟨n, ϕ₀, ϕ₀Ext, hn_pos, hΛ_pos, hϕ₀_ne, hsol, hext⟩

/-- Joint $C^2$ space-time regularity of `normalModeVelocity` from $C^2$ vertical profiles
$\phi, \psi$. -/
theorem normalModeVelocity_contDiff {k lam : ℝ} {ϕ ψ : ℝ → ℝ}
    (hϕ : ContDiff ℝ 2 ϕ) (hψ : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 2 (fun p : ℝ × Vec2 ↦ normalModeVelocity k lam ϕ ψ p.1 p.2) := by
  let e₀ : Vec2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : Vec2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hfun : (fun p : ℝ × Vec2 ↦ normalModeVelocity k lam ϕ ψ p.1 p.2) =
      fun p : ℝ × Vec2 ↦
        (Real.exp (lam * p.1) * Real.sin (k * p.2 0) * ψ (p.2 1)) • e₀ +
        (Real.exp (lam * p.1) * Real.cos (k * p.2 0) * ϕ (p.2 1)) • e₁ := by
    ext p i; fin_cases i <;> simp [e₀, e₁]
  rw [hfun]
  have hxp : ContDiff ℝ 2 (fun p : ℝ × Vec2 ↦ Real.exp (lam * p.1)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)
  have hp0 : ContDiff ℝ 2 (fun p : ℝ × Vec2 ↦ p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have hp1 : ContDiff ℝ 2 (fun p : ℝ × Vec2 ↦ p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  have hsin : ContDiff ℝ 2 (fun p : ℝ × Vec2 ↦ Real.sin (k * p.2 0)) :=
    Real.contDiff_sin.comp (contDiff_const.mul hp0)
  have hcos : ContDiff ℝ 2 (fun p : ℝ × Vec2 ↦ Real.cos (k * p.2 0)) :=
    Real.contDiff_cos.comp (contDiff_const.mul hp0)
  exact (((hxp.mul hsin).mul (hψ.comp hp1)).smul contDiff_const).add
    (((hxp.mul hcos).mul (hϕ.comp hp1)).smul contDiff_const)

/-- Joint $C^1$ space-time regularity of `normalModePressure` from a $C^1$ vertical profile
$\pi$. -/
theorem normalModePressure_contDiff {k lam : ℝ} {piProf : ℝ → ℝ}
    (hπ : ContDiff ℝ 1 piProf) :
    ContDiff ℝ 1 (fun p : ℝ × Vec2 ↦ normalModePressure k lam piProf p.1 p.2) := by
  have hfun : (fun p : ℝ × Vec2 ↦ normalModePressure k lam piProf p.1 p.2) =
      fun p : ℝ × Vec2 ↦ Real.exp (lam * p.1) * Real.cos (k * p.2 0) * piProf (p.2 1) := by
    ext p; simp
  rw [hfun]
  have hxp : ContDiff ℝ 1 (fun p : ℝ × Vec2 ↦ Real.exp (lam * p.1)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)
  have hp0 : ContDiff ℝ 1 (fun p : ℝ × Vec2 ↦ p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have hp1 : ContDiff ℝ 1 (fun p : ℝ × Vec2 ↦ p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  have hcos : ContDiff ℝ 1 (fun p : ℝ × Vec2 ↦ Real.cos (k * p.2 0)) :=
    Real.contDiff_cos.comp (contDiff_const.mul hp0)
  exact (hxp.mul hcos).mul (hπ.comp hp1)

/-- Scaling homogeneity of the period-cell $L^2$ norm. -/
theorem cellL2Norm_smul_paper (L a : ℝ) (v : Vec2 → Vec2) :
    NavierSlip.cellL2Norm L (fun x ↦ a • v x) = |a| * NavierSlip.cellL2Norm L v := by
  rw [NavierSlip.cellL2Norm_apply, NavierSlip.cellL2Norm_apply,
    NavierSlip.cellL2NormSq_apply, NavierSlip.cellL2NormSq_apply]
  have hsq (x₁ x₂ : ℝ) : ‖a • v (NavierSlip.pt2 x₁ x₂)‖ ^ 2 =
      a ^ 2 * ‖v (NavierSlip.pt2 x₁ x₂)‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hsq, intervalIntegral.integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

/-- Scaling homogeneity of the period-cell $H^2$ norm on `NavierSlip.IsInChannelH2`. -/
theorem cellH2Norm_smul_paper (L a : ℝ) {v : Vec2 → Vec2}
    (hv : NavierSlip.IsInChannelH2 v) :
    NavierSlip.cellH2Norm L (fun x ↦ a • v x) = |a| * NavierSlip.cellH2Norm L v := by
  have hav : NavierSlip.IsInChannelH2 (fun x ↦ a • v x) :=
    NavierSlip.isInChannelH2_iff.2 fun i ↦ (NavierSlip.isInChannelH2_iff.1 hv i).smul a
  have hvec : NavierSlip.cellH2Vec L hav = a • NavierSlip.cellH2Vec L hv := by
    ext i; rw [Pi.smul_apply, NavierSlip.cellH2Vec_apply, NavierSlip.cellH2Vec_apply]
    exact sliceWkp_smul _ (NavierSlip.isInChannelH2_iff.1 hv i) _ _
  rw [NavierSlip.cellH2Norm_of_isInChannelH2 L hav, NavierSlip.cellH2Norm_of_isInChannelH2 L hv,
    hvec, norm_smul, Real.norm_eq_abs]

/-- Scalar multiples preserve `NavierSlip.IsNavierSlipVelocity`. -/
theorem isNavierSlipVelocity_smul {L μ : ℝ} {Ξ : ℝ × ℝ} (c : ℝ) {u : Vec2 → Vec2}
    (hu : NavierSlip.IsNavierSlipVelocity L μ Ξ u) :
    NavierSlip.IsNavierSlipVelocity L μ Ξ (fun x ↦ c • u x) := by
  obtain ⟨hper, hpt⟩ := NavierSlip.isNavierSlipVelocity_iff.1 hu
  refine NavierSlip.isNavierSlipVelocity_iff.2
    ⟨NavierSlip.isHorizPeriodic_iff.2 fun x₁ x₂ ↦ by
      simp only [NavierSlip.isHorizPeriodic_iff.1 hper x₁ x₂], fun x₁ ↦ ?_⟩
  obtain ⟨ha, hb, hd1, hd2, hs1, hs2⟩ := hpt x₁
  have hf : (fun y ↦ (c • u (NavierSlip.pt2 x₁ y)) 0) = fun y ↦ c * u (NavierSlip.pt2 x₁ y) 0 :=
    funext fun _ ↦ rfl
  refine ⟨by simp [ha], by simp [hb], hf ▸ hd1.const_mul c, hf ▸ hd2.const_mul c, ?_, ?_⟩
  · rw [hf, deriv_const_mul c hd1]; simp only [PiLp.smul_apply, smul_eq_mul]
    linear_combination c * hs1
  · rw [hf, deriv_const_mul c hd2]; simp only [PiLp.smul_apply, smul_eq_mul]
    linear_combination c * hs2

/-- Every normal-mode velocity field satisfies odd-even horizontal reflection symmetry. -/
theorem isOddEvenSymmetric_normalMode {k lam : ℝ} {ϕ ψ : ℝ → ℝ} (t : ℝ) :
    NavierSlip.IsOddEvenSymmetric (fun x ↦ normalModeVelocity k lam ϕ ψ t x) := by
  refine NavierSlip.isOddEvenSymmetric_iff.2 fun x₁ x₂ _ ↦ ⟨?_, ?_⟩
  · simp [← mkVec2_eq_pt2_cm, Real.sin_neg]
  · simp [← mkVec2_eq_pt2_cm, Real.cos_neg]

/-- A continuous planar vector field taking a nonzero value inside $(0, 2\pi L) \times (-1, 1)$
has strictly positive period-cell $L^2$ norm. -/
theorem cellL2Norm_pos_of_continuous_pt {L : ℝ} (hL : 0 < L) {v : Vec2 → Vec2}
    (hv : Continuous v) {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Ioo (0 : ℝ) (2 * Real.pi * L))
    (hx₂ : x₂ ∈ Ioo (-1 : ℝ) 1) (hne : v (NavierSlip.pt2 x₁ x₂) ≠ 0) :
    0 < NavierSlip.cellL2Norm L v := by
  rw [NavierSlip.cellL2Norm_apply, Real.sqrt_pos, NavierSlip.cellL2NormSq_apply]
  have hf_cont : Continuous (fun q : ℝ × ℝ ↦ ‖v (NavierSlip.pt2 q.1 q.2)‖ ^ 2) :=
    ((hv.comp NavierSlip.contDiff_pt2_uncurry.continuous).norm).pow 2
  have hpos : 0 < ‖v (NavierSlip.pt2 x₁ x₂)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt
    (‖v (NavierSlip.pt2 x₁ x₂)‖ ^ 2 / 2) (by positivity)
  set a := max 0 (x₁ - δ / 2); set b := min (2 * Real.pi * L) (x₁ + δ / 2)
  set c := max (-1 : ℝ) (x₂ - δ / 2); set d := min 1 (x₂ + δ / 2)
  have hab : a < b := lt_min (max_lt (by positivity) (by linarith [hx₁.2]))
    (max_lt (by linarith [hx₁.1]) (by linarith))
  have hcd : c < d := lt_min (max_lt (by norm_num) (by linarith [hx₂.2]))
    (max_lt (by linarith [hx₂.1]) (by linarith))
  have ha0 : 0 ≤ a := le_max_left _ _
  have hbL : b ≤ 2 * Real.pi * L := min_le_left _ _
  have hm : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d,
      ‖v (NavierSlip.pt2 x₁ x₂)‖ ^ 2 / 2 ≤ ‖v (NavierSlip.pt2 s t)‖ ^ 2 := fun s hs t ht ↦ by
    have hs_d : |s - x₁| ≤ δ / 2 := abs_le.mpr ⟨by linarith [hs.1, le_max_right 0 (x₁ - δ / 2)],
      by linarith [hs.2, min_le_right (2 * Real.pi * L) (x₁ + δ / 2)]⟩
    have ht_d : |t - x₂| ≤ δ / 2 := abs_le.mpr ⟨by linarith [ht.1, le_max_right (-1) (x₂ - δ / 2)],
      by linarith [ht.2, min_le_right 1 (x₂ + δ / 2)]⟩
    have hdist : dist (s, t) (x₁, x₂) < δ :=
      (Prod.dist_eq.trans_le (max_le hs_d ht_d)).trans_lt (by linarith)
    linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hδ_ball hdist)).1]
  have hi_inner (s : ℝ) (hs : s ∈ Icc a b) :
      (d - c) * (‖v (NavierSlip.pt2 x₁ x₂)‖ ^ 2 / 2) ≤
        ∫ t in (-1 : ℝ)..1, ‖v (NavierSlip.pt2 s t)‖ ^ 2 := by
    have h1 : (d - c) * (‖v (NavierSlip.pt2 x₁ x₂)‖ ^ 2 / 2) ≤
        ∫ t in c..d, ‖v (NavierSlip.pt2 s t)‖ ^ 2 := by
      rw [← smul_eq_mul, ← intervalIntegral.integral_const (a := c) (b := d)]
      exact intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const
        ((hf_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable c d)
        fun t ht ↦ hm s hs t ht
    exact h1.trans (intervalIntegral.integral_mono_interval (le_max_left _ _) hcd.le
      (min_le_left _ _) (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hf_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-1) 1))
  have hg_cont : Continuous (fun s ↦ ∫ t in (-1 : ℝ)..1, ‖v (NavierSlip.pt2 s t)‖ ^ 2) := by
    have hpar := continuous_parametric_integral_of_continuous
      (f := fun s t ↦ ‖v (NavierSlip.pt2 s t)‖ ^ 2) (μ := volume) (s := Icc (-1 : ℝ) 1)
      hf_cont isCompact_Icc
    refine hpar.congr fun s ↦ ?_
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc]
  have h1 : (b - a) * ((d - c) * (‖v (NavierSlip.pt2 x₁ x₂)‖ ^ 2 / 2)) ≤
      ∫ s in a..b, ∫ t in (-1 : ℝ)..1, ‖v (NavierSlip.pt2 s t)‖ ^ 2 := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const (a := a) (b := b)]
    exact intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      (hg_cont.intervalIntegrable a b) hi_inner
  have h2 : ∫ s in a..b, (∫ t in (-1 : ℝ)..1, ‖v (NavierSlip.pt2 s t)‖ ^ 2) ≤
      ∫ s in (0 : ℝ)..(2 * Real.pi * L), ∫ t in (-1 : ℝ)..1, ‖v (NavierSlip.pt2 s t)‖ ^ 2 :=
    intervalIntegral.integral_mono_interval ha0 hab.le hbL
      (Filter.Eventually.of_forall fun _ ↦ intervalIntegral.integral_nonneg (by norm_num)
        fun _ _ ↦ sq_nonneg _) (hg_cont.intervalIntegrable 0 (2 * Real.pi * L))
  have hpos_box : 0 < (b - a) * ((d - c) * (‖v (NavierSlip.pt2 x₁ x₂)‖ ^ 2 / 2)) :=
    mul_pos (sub_pos.mpr hab) (mul_pos (sub_pos.mpr hcd) (by positivity))
  linarith

/-! ### Running-supremum continuity and $H^2$-to-$L^2$ trajectory continuity -/

/-- Continuity of the running supremum $t \mapsto \sup_{0 \le s \le t} f(s)$ on $[0, T]$ for
continuous $f$. -/
theorem continuousOn_runningSup {f : ℝ → ℝ} {T : ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (fun t ↦ sSup (f '' Icc 0 t)) (Icc 0 T) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  have hbdd (u : ℝ) (hu : u ∈ Icc 0 T) : BddAbove (f '' Icc 0 u) :=
    (isCompact_Icc.image_of_continuousOn (hf.mono (Icc_subset_Icc_right hu.2))).bddAbove
  have hstep {u v : ℝ} (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T) (huv : u ≤ v)
      (hvd : dist v u < δ) :
      sSup (f '' Icc 0 u) ≤ sSup (f '' Icc 0 v) ∧
        sSup (f '' Icc 0 v) ≤ sSup (f '' Icc 0 u) + ε / 2 := by
    have hmono : sSup (f '' Icc 0 u) ≤ sSup (f '' Icc 0 v) :=
      csSup_le_csSup (hbdd v hv) ⟨f 0, 0, ⟨le_rfl, hu.1⟩, rfl⟩
        (Set.image_mono (Icc_subset_Icc_right huv))
    have hub : sSup (f '' Icc 0 v) ≤ sSup (f '' Icc 0 u) + ε / 2 := by
      refine csSup_le ⟨f 0, 0, ⟨le_rfl, hv.1⟩, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxu : x ≤ u
      · exact (le_csSup (hbdd u hu) ⟨x, ⟨hx.1, hxu⟩, rfl⟩).trans (by linarith)
      · have hxT : x ∈ Icc 0 T := ⟨hx.1, hx.2.trans hv.2⟩
        have hxd : dist x u < δ := by
          rw [Real.dist_eq] at hvd ⊢
          rw [abs_of_nonneg (by linarith)] at hvd
          rw [abs_of_nonneg (by linarith)]; linarith [hx.2]
        have hfx : f x < f u + ε / 2 := by
          linarith [(abs_lt.mp (Real.dist_eq (f x) (f u) ▸ hunif x hxT u hu hxd)).2]
        have hfu : f u ≤ sSup (f '' Icc 0 u) := le_csSup (hbdd u hu) ⟨u, ⟨hu.1, le_rfl⟩, rfl⟩
        linarith
    exact ⟨hmono, hub⟩
  rcases le_total s t with hst | hts
  · have ⟨h1, h2⟩ := hstep hs ht hst (by simpa [dist_comm] using hdist)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · have ⟨h1, h2⟩ := hstep ht hs hts hdist
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Continuity of the period-cell $L^2$ norm along $t \ge 0$ induced by continuity in the $H^2$
norm on `NavierSlip.cellH2Vec`. -/
theorem continuous_l2_of_continuous_cellH2Vec {L : ℝ} (hL : 0 ≤ L)
    {u : ℝ × Vec2 → Vec2}
    (hH2 : ∀ t : Set.Ici (0 : ℝ), NavierSlip.IsInChannelH2 (fun x ↦ u (t.1, x)))
    (hcont : Continuous (fun t : Set.Ici (0 : ℝ) ↦ NavierSlip.cellH2Vec L (hH2 t)))
    (hu_cont : ∀ t ∈ Set.Ici (0 : ℝ),
      ContinuousOn (fun x ↦ u (t, x)) NavierSlip.closedChannelStrip) :
    Continuous (fun t : Set.Ici (0 : ℝ) ↦ NavierSlip.cellL2Norm L (fun x ↦ u (t.1, x))) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  have hct := Metric.continuousAt_iff.mp (hcont.continuousAt (x := t)) (ε / (Real.sqrt 2 + 1))
    (by positivity)
  rcases hct with ⟨δ, hδ, hδ_ball⟩
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  have hdiff_h2 := (hH2 t).sub (hH2 s)
  have h1 : NavierSlip.cellL2Norm L (fun x ↦ u (t.1, x)) -
      NavierSlip.cellL2Norm L (fun x ↦ u (s.1, x)) ≤
      NavierSlip.cellL2Norm L ((fun x ↦ u (t.1, x)) - fun x ↦ u (s.1, x)) := by
    have htri := NavierSlip.cellL2Norm_add_le hL (hu_cont s.1 s.2)
      ((hu_cont t.1 t.2).sub (hu_cont s.1 s.2))
    have heq : ((fun x ↦ u (s.1, x)) + ((fun x ↦ u (t.1, x)) - fun x ↦ u (s.1, x))) =
        fun x ↦ u (t.1, x) := by ext x i; simp
    rw [heq] at htri; linarith
  have h2 : NavierSlip.cellL2Norm L (fun x ↦ u (s.1, x)) -
      NavierSlip.cellL2Norm L (fun x ↦ u (t.1, x)) ≤
      NavierSlip.cellL2Norm L ((fun x ↦ u (t.1, x)) - fun x ↦ u (s.1, x)) := by
    have htri2 := NavierSlip.cellL2Norm_add_le hL (hu_cont t.1 t.2)
      ((hu_cont s.1 s.2).sub (hu_cont t.1 t.2))
    have heq2 : ((fun x ↦ u (t.1, x)) + ((fun x ↦ u (s.1, x)) - fun x ↦ u (t.1, x))) =
        fun x ↦ u (s.1, x) := by ext x i; simp
    have hneg : NavierSlip.cellL2Norm L ((fun x ↦ u (s.1, x)) - fun x ↦ u (t.1, x)) =
        NavierSlip.cellL2Norm L ((fun x ↦ u (t.1, x)) - fun x ↦ u (s.1, x)) := by
      simp only [NavierSlip.cellL2Norm_apply, NavierSlip.cellL2NormSq_apply]
      congr 1; refine intervalIntegral.integral_congr fun x₁ _ ↦
        intervalIntegral.integral_congr fun x₂ _ ↦ by
        rw [show ((fun x ↦ u (s.1, x)) - fun x ↦ u (t.1, x)) (NavierSlip.pt2 x₁ x₂) =
          -(((fun x ↦ u (t.1, x)) - fun x ↦ u (s.1, x)) (NavierSlip.pt2 x₁ x₂)) by
          ext i; simp, norm_neg]
    rw [heq2, hneg] at htri2; linarith
  have hbd : NavierSlip.cellL2Norm L ((fun x ↦ u (t.1, x)) - fun x ↦ u (s.1, x)) ≤
      Real.sqrt 2 * ‖NavierSlip.cellH2Vec L (hH2 t) - NavierSlip.cellH2Vec L (hH2 s)‖ := by
    calc NavierSlip.cellL2Norm L ((fun x ↦ u (t.1, x)) - fun x ↦ u (s.1, x))
        ≤ Real.sqrt 2 * NavierSlip.cellH2Norm L ((fun x ↦ u (t.1, x)) - fun x ↦ u (s.1, x)) :=
          NavierSlip.cellL2Norm_le_sqrt_two_mul_cellH2Norm hL hdiff_h2
      _ = Real.sqrt 2 * ‖NavierSlip.cellH2Vec L hdiff_h2‖ := by
          rw [NavierSlip.cellH2Norm_of_isInChannelH2 L hdiff_h2]
      _ = Real.sqrt 2 * ‖NavierSlip.cellH2Vec L (hH2 t) - NavierSlip.cellH2Vec L (hH2 s)‖ := by
          rw [NavierSlip.cellH2Vec_sub L (hH2 t) (hH2 s)]
  have hdist : ‖NavierSlip.cellH2Vec L (hH2 t) - NavierSlip.cellH2Vec L (hH2 s)‖ <
      ε / (Real.sqrt 2 + 1) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hδ_ball hs
  have hsq2 : Real.sqrt 2 * ‖NavierSlip.cellH2Vec L (hH2 t) - NavierSlip.cellH2Vec L (hH2 s)‖ <
      ε := by
    have hmul := mul_lt_mul_of_pos_left hdist (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))
    have hdiv : Real.sqrt 2 * (ε / (Real.sqrt 2 + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith [Real.sqrt_nonneg 2]
    exact hmul.trans hdiv
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Papers.arxiv_2512_23946
