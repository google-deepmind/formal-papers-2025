module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Barker, Le Xuan Dong, Vu Trong
   Luong, Nguyen Duong Toan, "Traveling waves in nonclassical diffusion equations",
   arXiv:2510.22349, https://arxiv.org/abs/2510.22349. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22349.PiecewiseSolutions

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Section 3 (Part VI): Regularity Bootstrap and Quasi-Solution Existence

Formalization of the regularity bootstrap (Theorem 3.15) and existence results
(Corollary 3.16, Lemma 3.17, Lemma 3.18) from Section 3
(*Main Results*, lines 1550–1707) of Barker, Dong, Luong, and Toan, "Traveling waves in
nonclassical diffusion equations" (`arXiv:2510.22349`).

## Main declarations

* `Papers.arxiv_2510_22349.F_op_memBCk_three`,
  `Papers.arxiv_2510_22349.F_op_mem_gamma`,
  `Papers.arxiv_2510_22349.F_op_mem_w2Infty`,
  `Papers.arxiv_2510_22349.F_op_iter`,
  `Papers.arxiv_2510_22349.F_op_iter_zero`,
  `Papers.arxiv_2510_22349.F_op_iter_succ`,
  `Papers.arxiv_2510_22349.F_op_iter2_w3Infty`,
  `Papers.arxiv_2510_22349.F_op_iter3_memBCk_three`,
  `Papers.arxiv_2510_22349.isUpperSolution_F_op_iter3`,
  `Papers.arxiv_2510_22349.isLowerSolution_F_op_iter3`.
* `Papers.arxiv_2510_22349.exists_travelingWave_between_quasi_upper_lower`,
  `Papers.arxiv_2510_22349.exists_travelingWave_of_quasiLowerSolution_limit_pos`.

## Source correspondence

* Section 3 (*Main Results*, lines 1550–1707),
  `Traveling_waves_in_nonclassical_diffusion_equations.tex`:
  * Theorem 3.15 (lines 1550–1654): `F_op_memBCk_three`, `F_op_mem_gamma`,
    `F_op_mem_w2Infty`, `F_op_iter2_w3Infty`, `F_op_iter3_memBCk_three`,
    `isUpperSolution_F_op_iter3`, `isLowerSolution_F_op_iter3`.
  * Corollary 3.16 (lines 1658–1668):
    `exists_travelingWave_between_quasi_upper_lower`.
  * Lemmas 3.17 and 3.18 (lines 1675–1707):
    `exists_travelingWave_of_quasiLowerSolution_limit_pos`.

## Formalization notes

* Theorems/lemmas at lines 1550–1707 (Theorem 3.15, Corollary 3.16,
  Lemma 3.17, Lemma 3.18) require `BC^1` quasi upper/lower solutions with
  compatible second-derivative jump signs (`ϕ''(t_i^+) ≤ ϕ''(t_i^-)` / `ϕ''(t_i^-) ≤ ϕ''(t_i^+)`)
  rather than merely `C^0` cornered supersolutions/subsolutions (`README.md#formalization-notes`
  §4.2), and Lemma 3.17 also requires `(C3)` and corrects the `\le \phi \le` typo at line 1679.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_22349

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Interval Topology

/-! ### 3. Regularity bootstrap and iteration (Theorem 3.15) -/

section RegularityBootstrap

private def liftBmu0 {K : ℝ} (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ)
    (hbd : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) : B_mu 0 :=
  Dynamics.ExpWeightedMap.mkOfBound ϕ hϕ K fun t ↦ by
    rw [neg_zero, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs, abs_of_nonneg (hbd t).1]
    exact (hbd t).2

private lemma integrable_greenKernel_mul_bounded {c lam₁ lam₂ lam₃ M : ℝ}
    (hc : 0 < c) (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃)
    {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_bd : ∀ s : ℝ, |h s| ≤ M) (t₀ : ℝ) :
    Integrable (fun s : ℝ ↦ greenKernel c lam₁ lam₂ lam₃ (t₀ - s) * h s) := by
  have h₂₃ : lam₂ < lam₃ := h₂₀.trans h₀₃; have h₁₃ : lam₁ < lam₃ := h₁₂.trans h₂₃
  obtain ⟨γ, hγ, hdec⟩ := greenKernel_exp_decay hc h₁₂ h₂₀ h₀₃
  obtain ⟨C₀, _, hb0⟩ := hdec 0 (by norm_num)
  let C_G : ℝ := max C₀ (|greenKernel c lam₁ lam₂ lam₃ 0| + 1)
  have hG_bd : ∀ ξ : ℝ, |greenKernel c lam₁ lam₂ lam₃ ξ| ≤ C_G * Real.exp (-γ * |ξ|) := fun ξ ↦ by
    by_cases hξ : ξ = 0
    · subst hξ; simp only [abs_zero, mul_zero, Real.exp_zero, mul_one]
      exact le_trans (by linarith [abs_nonneg (greenKernel c lam₁ lam₂ lam₃ 0)]) (le_max_right _ _)
    · simpa [C_G, iteratedDeriv_zero] using
        (hb0 ξ hξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  have hcont : Continuous (fun s : ℝ ↦ greenKernel c lam₁ lam₂ lam₃ (t₀ - s) * h s) :=
    ((greenKernel_continuous hc.ne' h₁₂.ne h₁₃.ne h₂₃.ne).comp
      (continuous_const.sub continuous_id)).mul hh_cont
  have hint_exp : Integrable (fun s : ℝ ↦ C_G * M * Real.exp (-γ * |t₀ - s|)) :=
    (((TauCeti.integrable_exp_neg_mul_abs hγ).comp_sub_right t₀).congr
      (Eventually.of_forall fun s ↦ by simp [neg_mul, abs_sub_comm])).const_mul (C_G * M)
  refine hint_exp.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (hG_bd (t₀ - s)) (hh_bd s) (abs_nonneg _) (by positivity)).trans_eq (by ring)

private structure OpParams : Type where
  (c D β : ℝ) (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
  (τ : ℝ) (hτ : 0 ≤ τ) (K : ℝ) (f : HistorySpace τ → ℝ)
  (hC1 : CondC1 hτ K f) (hC2 : CondC2 c hc hτ K β f) (hC3 : CondC3 c hc hτ K β f)
  (lam₁ lam₂ lam₃ : ℝ) (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃)
  (hr₁ : charPoly c D β (lam₁ : ℂ) = 0) (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
  (hr₃ : charPoly c D β (lam₃ : ℂ) = 0)

private abbrev OpParams.F (P : OpParams) :=
  F_op P.c P.D P.β P.hc P.hD P.hβ P.hτ P.K P.f P.hC3

private def F_op_bc3 {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) {τ : ℝ} (hτ : 0 ≤ τ)
    {K : ℝ} {f : HistorySpace τ → ℝ} (hC3 : CondC3 c hc hτ K β f) (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ)
    (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) : BC3_mu 0 :=
  let ϕ_bc : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup ϕ hϕ K fun ξ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hbound ξ).1]; exact (hbound ξ).2
  let g : ℝ →ᵇ ℝ := Classical.choose hC3.1 ⟨ϕ_bc, hbound⟩
  diffOpInvWeighted c D β 0 hc hD hβ le_rfl (spectralGap_zero hc hD hβ)
    (Dynamics.ExpWeightedMap.mkOfBound g g.continuous ‖g‖ fun ξ ↦ by
      simpa using g.norm_coe_le_norm ξ)

private lemma F_op_eq_neg_bc3 {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) {τ : ℝ}
    (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ} (hC3 : CondC3 c hc hτ K β f) (ϕ : ℝ → ℝ)
    (hϕ : Continuous ϕ) (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) :
    F_op c D β hc hD hβ hτ K f hC3 ϕ hϕ hbound =
      ((-F_op_bc3 hc hD hβ hτ hC3 ϕ hϕ hbound : BC3_mu 0) : ℝ → ℝ) := by
  ext t; change -(F_op_bc3 hc hD hβ hτ hC3 ϕ hϕ hbound t) =
    (-F_op_bc3 hc hD hβ hτ hC3 ϕ hϕ hbound : BC3_mu 0) t; rw [BC3_mu.neg_apply]

/-- For any continuous `ϕ` with `0 ≤ ϕ ≤ K`, `F_op c D β hc hD hβ hτ K f hC3 ϕ hϕ hbound`
belongs to `BC^3(ℝ, ℝ)`. -/
theorem F_op_memBCk_three {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) {τ : ℝ} (hτ : 0 ≤ τ)
    {K : ℝ} {f : HistorySpace τ → ℝ} (hC3 : CondC3 c hc hτ K β f) {ϕ : ℝ → ℝ} (hϕ : Continuous ϕ)
    (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) :
    MemBCk 3 (F_op c D β hc hD hβ hτ K f hC3 ϕ hϕ hbound) := by
  have hu : MemBC3_mu 0 ((-F_op_bc3 hc hD hβ hτ hC3 ϕ hϕ hbound : BC3_mu 0) : ℝ → ℝ) :=
    (-F_op_bc3 hc hD hβ hτ hC3 ϕ hϕ hbound).2
  rw [F_op_eq_neg_bc3]; refine ⟨hu.1, fun j hj ↦ ?_⟩
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · obtain ⟨C, hC⟩ := hu.2.1.2
    exact ⟨C, by rintro _ ⟨t, rfl⟩; simpa [iteratedDeriv_zero] using hC t⟩
  · obtain ⟨C, hC⟩ := hu.2.2.1.2
    exact ⟨C, by rintro _ ⟨t, rfl⟩; simpa [iteratedDeriv_one] using hC t⟩
  · obtain ⟨C, hC⟩ := hu.2.2.2.1.2; exact ⟨C, by rintro _ ⟨t, rfl⟩; simpa using hC t⟩
  · obtain ⟨C, hC⟩ := hu.2.2.2.2.2; exact ⟨C, by rintro _ ⟨t, rfl⟩; simpa using hC t⟩

/-- Theorem 3.15(1): for any continuous `ϕ` with `0 ≤ ϕ ≤ K`, `F_op ... ϕ`
represents an element of `W^{2,∞}(ℝ)`. -/
theorem F_op_mem_w2Infty {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) {τ : ℝ} (hτ : 0 ≤ τ)
    {K : ℝ} {f : HistorySpace τ → ℝ} (hC3 : CondC3 c hc hτ K β f) {ϕ : ℝ → ℝ} (hϕ : Continuous ϕ)
    (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) :
    ∃ u : SobolevW2Infty,
      (TauCeti.Wkp.value 2 u : ℝ → ℝ) =ᵐ[volume] F_op c D β hc hD hβ hτ K f hC3 ϕ hϕ hbound := by
  have h3 := F_op_memBCk_three hc hD hβ hτ hC3 hϕ hbound
  exact MemBCk.exists_wkp_value_ae_eq 2
    ⟨h3.1.of_le (by norm_num), fun j hj ↦ h3.2 j (hj.trans (by norm_num))⟩

private lemma diffOp_F_op_eq {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) {τ : ℝ} (hτ : 0 ≤ τ)
    {K : ℝ} {f : HistorySpace τ → ℝ} (hC3 : CondC3 c hc hτ K β f) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hbound : ∀ t : ℝ, 0 ≤ ψ t ∧ ψ t ≤ K) (ξ : ℝ) :
    c * iteratedDeriv 3 (F_op c D β hc hD hβ hτ K f hC3 ψ hψ hbound) ξ +
      D * iteratedDeriv 2 (F_op c D β hc hD hβ hτ K f hC3 ψ hψ hbound) ξ -
      c * deriv (F_op c D β hc hD hβ hτ K f hC3 ψ hψ hbound) ξ +
      scaledReaction c hc hτ f (historySegment (c * τ) (mul_nonneg hc.le hτ)
        (F_op c D β hc hD hβ hτ K f hC3 ψ hψ hbound)
        (F_op_memBCk_three hc hD hβ hτ hC3 hψ hbound).1.continuous ξ) =
      H_op c β hc hτ f (F_op c D β hc hD hβ hτ K f hC3 ψ hψ hbound)
        (F_op_memBCk_three hc hD hβ hτ hC3 hψ hbound).1.continuous ξ -
        H_op c β hc hτ f ψ hψ ξ := by
  let ψ_bc : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup ψ hψ K fun t ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hbound t).1]; exact (hbound t).2
  let g : ℝ →ᵇ ℝ := Classical.choose hC3.1 ⟨ψ_bc, hbound⟩
  let g₀ : B_mu 0 :=
    Dynamics.ExpWeightedMap.mkOfBound g g.continuous ‖g‖ fun t ↦ by simpa using g.norm_coe_le_norm t
  have hLξ := congrArg (fun m : B_mu 0 ↦ m ξ)
    (show diffOpWeighted c D β 0 (-F_op_bc3 hc hD hβ hτ hC3 ψ hψ hbound) = -g₀ by
      dsimp [F_op_bc3]; rw [map_neg, diffOpInvWeighted_right_inv]; rfl)
  rw [diffOpWeighted_apply, diffOp_apply, ← F_op_eq_neg_bc3] at hLξ
  have hgξ : (-g₀) ξ = -H_op c β hc hτ f ψ hψ ξ := by
    change -(g ξ) = _; rw [(Classical.choose_spec hC3.1).1 ⟨ψ_bc, hbound⟩ ξ]; rfl
  rw [hgξ] at hLξ; rw [H_op_apply]; linear_combination hLξ

/-- Theorem 3.15 (invariance of `Γ`): under `(C1)`–`(C3)` and three distinct real
roots `λ₁ < λ₂ < 0 < λ₃` of `charPoly c D β`, `F_op` maps `Gamma K` into `Gamma K`. -/
theorem F_op_mem_gamma {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) {τ : ℝ} (hτ : 0 ≤ τ)
    {K : ℝ} {f : HistorySpace τ → ℝ} (hC1 : CondC1 hτ K f) (hC2 : CondC2 c hc hτ K β f)
    (hC3 : CondC3 c hc hτ K β f) {lam₁ lam₂ lam₃ : ℝ} (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0)
    (h₀₃ : 0 < lam₃) (hr₁ : charPoly c D β (lam₁ : ℂ) = 0) (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0) {ϕ : ℝ → ℝ} (hϕ : ϕ ∈ Gamma K) :
    F_op c D β hc hD hβ hτ K f hC3 ϕ hϕ.1 (mem_gamma_bounds hϕ) ∈ Gamma K := by
  have hγ₀ : 0 < min (-lam₂) lam₃ := lt_min (neg_pos.mpr h₂₀) h₀₃; let μ : ℝ := min (-lam₂) lam₃ / 2
  have hμ₀ : 0 < μ := half_pos hγ₀; have hμ : μ < min (-lam₂) lam₃ := half_lt_self hγ₀
  let u : B_mu μ := Dynamics.ExpWeightedMap.mkOfBound ϕ hϕ.1 K fun t ↦ by
    have hb := mem_gamma_bounds hϕ t; rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hμ₀.le) (abs_nonneg t))) hb.2 hb.1 zero_le_one).trans_eq (one_mul K)
  have hF_gam := F_weighted_mapsTo_gammaWeighted hc hD hβ hτ hC1 hC2 hC3
    h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ₀ hμ (show u ∈ GammaWeighted μ K from hϕ)
  have hF_eq : (F_weighted hc hD hβ hτ hC2 hμ₀.le
      (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ) u : ℝ → ℝ) =
      F_op c D β hc hD hβ hτ K f hC3 ϕ hϕ.1 (mem_gamma_bounds hϕ) :=
    funext fun t ↦ F_weighted_eq_F_op hc hD hβ hτ hC2 hC3 hμ₀.le
      (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ) (mem_gamma_bounds hϕ) t
  rwa [mem_gammaWeighted_iff, hF_eq] at hF_gam

private lemma H_op_bounds_of_bounds {c β : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ}
    {f : HistorySpace τ → ℝ} (hC1 : CondC1 hτ K f) (hC2 : CondC2 c hc hτ K β f) {ϕ : ℝ → ℝ}
    (hϕ : Continuous ϕ) (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) (s : ℝ) :
    0 ≤ H_op c β hc hτ f ϕ hϕ s ∧ H_op c β hc hτ f ϕ hϕ s ≤ β * K := by
  have hlow := lemma_3_1_order_preserving hc hτ hC2 (fun _ ↦ 0) ϕ continuous_const hϕ
    (fun x ↦ ⟨le_rfl, (hbound x).1, (hbound x).2⟩) s
  have hhigh := lemma_3_1_order_preserving hc hτ hC2 ϕ (fun _ ↦ K) hϕ continuous_const
    (fun x ↦ ⟨(hbound x).1, (hbound x).2, le_rfl⟩) s
  simp only [H_op_apply, historySegment_const, scaledReaction_const, mul_zero,
    hC1.2.1, hC1.2.2.1, add_zero] at hlow hhigh
  exact ⟨hlow, hhigh⟩

private lemma F_op_mapsTo_bounds (P : OpParams) {ϕ : ℝ → ℝ} (hϕ : Continuous ϕ)
    (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ P.K) (t : ℝ) :
    0 ≤ P.F ϕ hϕ hbound t ∧ P.F ϕ hϕ hbound t ≤ P.K := by
  rw [OpParams.F, F_op_eq_greenConvolution P.hc P.hD P.hβ P.hτ P.hC2 P.hC3
    P.h₁₂ P.h₂₀ P.h₀₃ P.hr₁ P.hr₂ P.hr₃ hϕ hbound t]
  have hH_bd := H_op_bounds_of_bounds P.hc P.hτ P.hC1 P.hC2 hϕ hbound
  have hG_int : Integrable (fun s : ℝ ↦ greenKernel P.c P.lam₁ P.lam₂ P.lam₃ (t - s)) := by
    simpa using integrable_greenKernel_mul_bounded (M := 1) P.hc P.h₁₂ P.h₂₀ P.h₀₃
      (h := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ by norm_num) t
  refine ⟨Left.nonneg_neg_iff.mpr (integral_nonpos fun s ↦ mul_nonpos_of_nonpos_of_nonneg
    (greenKernel_neg P.hc P.h₁₂ P.h₂₀ P.h₀₃ (t - s)).le (hH_bd s).1), ?_⟩
  have hmono : ∫ s : ℝ, greenKernel P.c P.lam₁ P.lam₂ P.lam₃ (t - s) * (P.β * P.K) ≤
      ∫ s : ℝ, greenKernel P.c P.lam₁ P.lam₂ P.lam₃ (t - s) * H_op P.c P.β P.hc P.hτ P.f ϕ hϕ s :=
    integral_mono (hG_int.mul_const (P.β * P.K))
      (integrable_greenKernel_mul_bounded P.hc P.h₁₂ P.h₂₀ P.h₀₃
        (H_weighted P.hc P.hτ P.hC2 le_rfl (liftBmu0 ϕ hϕ hbound)).continuous_toFun
        (fun s ↦ by change |H_op P.c P.β P.hc P.hτ P.f ϕ hϕ s| ≤ P.β * P.K
                    rw [abs_of_nonneg (hH_bd s).1]; exact (hH_bd s).2) t)
      fun s ↦ mul_le_mul_of_nonpos_left (hH_bd s).2
        (greenKernel_neg P.hc P.h₁₂ P.h₂₀ P.h₀₃ (t - s)).le
  have hconst : ∫ s : ℝ, greenKernel P.c P.lam₁ P.lam₂ P.lam₃ (t - s) * (P.β * P.K) = -P.K := by
    rw [integral_mul_const,
      integral_sub_left_eq_self (greenKernel P.c P.lam₁ P.lam₂ P.lam₃) volume t,
      integral_greenKernel P.hc P.h₁₂ P.h₂₀ P.h₀₃ P.hr₁ P.hr₂ P.hr₃]
    have hβne : P.β ≠ 0 := P.hβ.ne'; field_simp
  linarith

private lemma F_op_monotone (P : OpParams) {ψ φ : ℝ → ℝ} (hψ : Continuous ψ) (hφ : Continuous φ)
    (hψ_bd : ∀ t : ℝ, 0 ≤ ψ t ∧ ψ t ≤ P.K) (hφ_bd : ∀ t : ℝ, 0 ≤ φ t ∧ φ t ≤ P.K)
    (hle : ∀ t : ℝ, ψ t ≤ φ t) (t : ℝ) : P.F ψ hψ hψ_bd t ≤ P.F φ hφ hφ_bd t := by
  have hμ : (0 : ℝ) < min (-P.lam₂) P.lam₃ := lt_min (neg_pos.mpr P.h₂₀) P.h₀₃
  have hgap := spectralGap_of_three_roots P.hc P.h₁₂ P.h₂₀ P.h₀₃ P.hr₁ P.hr₂ P.hr₃ hμ
  exact (F_weighted_eq_F_op P.hc P.hD P.hβ P.hτ P.hC2 P.hC3 le_rfl hgap
      (ϕ := liftBmu0 ψ hψ hψ_bd) hψ_bd t).symm.trans_le
    ((F_weighted_monotoneOn P.hc P.hD P.hβ P.hτ P.hC2 P.h₁₂ P.h₂₀ P.h₀₃ P.hr₁ P.hr₂ P.hr₃
      le_rfl hμ hψ_bd hφ_bd (show liftBmu0 ψ hψ hψ_bd ≤ liftBmu0 φ hφ hφ_bd from hle) t).trans_eq
      (F_weighted_eq_F_op P.hc P.hD P.hβ P.hτ P.hC2 P.hC3 le_rfl hgap
        (ϕ := liftBmu0 φ hφ hφ_bd) hφ_bd t))

private def F_op_iter_pair (P : OpParams) (n : ℕ)
    (p : {ϕ : ℝ → ℝ // Continuous ϕ ∧ ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ P.K}) :
    {ϕ : ℝ → ℝ // Continuous ϕ ∧ ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ P.K} :=
  Nat.rec p (fun _ q ↦ ⟨P.F q.1 q.2.1 q.2.2,
    (F_op_memBCk_three P.hc P.hD P.hβ P.hτ P.hC3 q.2.1 q.2.2).1.continuous,
    F_op_mapsTo_bounds P q.2.1 q.2.2⟩) n

/-- `n`-fold iterate `F^n(ϕ)` of `F_op` on `BC(ℝ, [0, K])`. -/
noncomputable def F_op_iter {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) {τ : ℝ} (hτ : 0 ≤ τ)
    {K : ℝ} {f : HistorySpace τ → ℝ} (hC1 : CondC1 hτ K f) (hC2 : CondC2 c hc hτ K β f)
    (hC3 : CondC3 c hc hτ K β f) {lam₁ lam₂ lam₃ : ℝ} (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0)
    (h₀₃ : 0 < lam₃) (hr₁ : charPoly c D β (lam₁ : ℂ) = 0) (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0) (n : ℕ)
    (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ) (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) : ℝ → ℝ :=
  Subtype.val (F_op_iter_pair ⟨c, D, β, hc, hD, hβ, τ, hτ, K, f, hC1, hC2, hC3,
    lam₁, lam₂, lam₃, h₁₂, h₂₀, h₀₃, hr₁, hr₂, hr₃⟩ n ⟨ϕ, hϕ, hbound⟩)

/-- The `0`-th iterate of `F_op` is `ϕ`. -/
@[simp]
theorem F_op_iter_zero {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) {τ : ℝ} (hτ : 0 ≤ τ)
    {K : ℝ} {f : HistorySpace τ → ℝ} (hC1 : CondC1 hτ K f) (hC2 : CondC2 c hc hτ K β f)
    (hC3 : CondC3 c hc hτ K β f) {lam₁ lam₂ lam₃ : ℝ} (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0)
    (h₀₃ : 0 < lam₃) (hr₁ : charPoly c D β (lam₁ : ℂ) = 0) (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0)
    (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ) (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) :
    F_op_iter hc hD hβ hτ hC1 hC2 hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ 0 ϕ hϕ hbound = ϕ := by
  rfl

/-- Each iterate `F^n(ϕ)` is continuous and takes values in `[0, K]`. -/
theorem F_op_iter_mem_bounds {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) {τ : ℝ}
    (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ} (hC1 : CondC1 hτ K f)
    (hC2 : CondC2 c hc hτ K β f) (hC3 : CondC3 c hc hτ K β f) {lam₁ lam₂ lam₃ : ℝ}
    (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃) (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0) (hr₃ : charPoly c D β (lam₃ : ℂ) = 0) (n : ℕ)
    (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ) (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) :
    Continuous (F_op_iter hc hD hβ hτ hC1 hC2 hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ n ϕ hϕ hbound) ∧
      ∀ t : ℝ, 0 ≤ F_op_iter hc hD hβ hτ hC1 hC2 hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ n ϕ hϕ hbound t ∧
        F_op_iter hc hD hβ hτ hC1 hC2 hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ n ϕ hϕ hbound t ≤ K := by
  exact (F_op_iter_pair ⟨c, D, β, hc, hD, hβ, τ, hτ, K, f, hC1, hC2, hC3,
    lam₁, lam₂, lam₃, h₁₂, h₂₀, h₀₃, hr₁, hr₂, hr₃⟩ n ⟨ϕ, hϕ, hbound⟩).2

/-- Recursive step for `F_op_iter`: `F^{n+1}(ϕ) = F(F^n(ϕ))`. -/
theorem F_op_iter_succ {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) {τ : ℝ} (hτ : 0 ≤ τ)
    {K : ℝ} {f : HistorySpace τ → ℝ} (hC1 : CondC1 hτ K f) (hC2 : CondC2 c hc hτ K β f)
    (hC3 : CondC3 c hc hτ K β f) {lam₁ lam₂ lam₃ : ℝ} (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0)
    (h₀₃ : 0 < lam₃) (hr₁ : charPoly c D β (lam₁ : ℂ) = 0) (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0) (n : ℕ)
    (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ) (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) :
    F_op_iter hc hD hβ hτ hC1 hC2 hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ (n + 1) ϕ hϕ hbound =
      F_op c D β hc hD hβ hτ K f hC3
        (F_op_iter hc hD hβ hτ hC1 hC2 hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ n ϕ hϕ hbound)
        (F_op_iter_mem_bounds hc hD hβ hτ hC1 hC2 hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ n ϕ hϕ hbound).1
        (F_op_iter_mem_bounds hc hD hβ hτ hC1 hC2 hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ n ϕ hϕ hbound).2 := by
  rfl

/-- Theorem 3.15(2): `F^2(ϕ)` represents an element of `W^{3,∞}(ℝ)`. -/
theorem F_op_iter2_w3Infty {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) {τ : ℝ} (hτ : 0 ≤ τ)
    {K : ℝ} {f : HistorySpace τ → ℝ} (hC1 : CondC1 hτ K f) (hC2 : CondC2 c hc hτ K β f)
    (hC3 : CondC3 c hc hτ K β f) {lam₁ lam₂ lam₃ : ℝ} (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0)
    (h₀₃ : 0 < lam₃) (hr₁ : charPoly c D β (lam₁ : ℂ) = 0) (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0) {ϕ : ℝ → ℝ} (hϕ : Continuous ϕ)
    (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) :
    ∃ u : SobolevW3Infty,
      (TauCeti.Wkp.value 3 u : ℝ → ℝ) =ᵐ[volume]
        F_op_iter hc hD hβ hτ hC1 hC2 hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ 2 ϕ hϕ hbound :=
  MemBCk.exists_wkp_value_ae_eq 3 (F_op_memBCk_three hc hD hβ hτ hC3 _ _)

/-- Theorem 3.15(3): `F^3(ϕ)` belongs to `BC^3(ℝ, ℝ)`. -/
theorem F_op_iter3_memBCk_three {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) {τ : ℝ}
    (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ} (hC1 : CondC1 hτ K f)
    (hC2 : CondC2 c hc hτ K β f) (hC3 : CondC3 c hc hτ K β f) {lam₁ lam₂ lam₃ : ℝ}
    (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃) (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0) (hr₃ : charPoly c D β (lam₃ : ℂ) = 0) {ϕ : ℝ → ℝ}
    (hϕ : Continuous ϕ) (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) :
    MemBCk 3 (F_op_iter hc hD hβ hτ hC1 hC2 hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ 3 ϕ hϕ hbound) :=
  F_op_memBCk_three hc hD hβ hτ hC3 _ _

private lemma F_op_iter3_step_bounds (P : OpParams) {ϕ : ℝ → ℝ} (hϕ : Continuous ϕ)
    (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ P.K) :
    let p₂ := F_op_iter_pair P 2 ⟨ϕ, hϕ, hbound⟩; let p₃ := F_op_iter_pair P 3 ⟨ϕ, hϕ, hbound⟩
    ((∀ t : ℝ, P.F ϕ hϕ hbound t ≤ ϕ t) → (∀ t : ℝ, p₃.1 t ≤ p₂.1 t) ∧ (∀ t : ℝ, p₃.1 t ≤ ϕ t)) ∧
    ((∀ t : ℝ, ϕ t ≤ P.F ϕ hϕ hbound t) →
      (∀ t : ℝ, p₂.1 t ≤ p₃.1 t) ∧ (∀ t : ℝ, ϕ t ≤ p₃.1 t)) := by
  let p₁ := F_op_iter_pair P 1 ⟨ϕ, hϕ, hbound⟩; let p₂ := F_op_iter_pair P 2 ⟨ϕ, hϕ, hbound⟩
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
  · have h21 := F_op_monotone P p₁.2.1 hϕ p₁.2.2 hbound hle
    have h32 := F_op_monotone P p₂.2.1 p₁.2.1 p₂.2.2 p₁.2.2 h21
    exact ⟨h32, fun t ↦ (h32 t).trans ((h21 t).trans (hle t))⟩
  · have h12 := F_op_monotone P hϕ p₁.2.1 hbound p₁.2.2 hge
    have h23 := F_op_monotone P p₁.2.1 p₂.2.1 p₁.2.2 p₂.2.2 h12
    exact ⟨h23, fun t ↦ (hge t).trans ((h12 t).trans (h23 t))⟩

private abbrev OpParams.iter (P : OpParams) :=
  F_op_iter P.hc P.hD P.hβ P.hτ P.hC1 P.hC2 P.hC3 P.h₁₂ P.h₂₀ P.h₀₃ P.hr₁ P.hr₂ P.hr₃

private lemma isSuperSub_F_op_iter3 (P : OpParams) {ϕ : ℝ → ℝ} (hϕ : Continuous ϕ)
    (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ P.K) :
    ((∀ t : ℝ, P.F ϕ hϕ hbound t ≤ ϕ t) → IsUpperSolution P.c P.D P.hc P.hτ P.f
      (P.iter 3 ϕ hϕ hbound)) ∧
    ((∀ t : ℝ, ϕ t ≤ P.F ϕ hϕ hbound t) → IsLowerSolution P.c P.D P.hc P.hτ P.f
      (P.iter 3 ϕ hϕ hbound)) := by
  let p₂ := F_op_iter_pair P 2 ⟨ϕ, hϕ, hbound⟩; let p₃ := F_op_iter_pair P 3 ⟨ϕ, hϕ, hbound⟩
  have hmem := F_op_iter3_memBCk_three P.hc P.hD P.hβ P.hτ P.hC1 P.hC2 P.hC3 P.h₁₂ P.h₂₀ P.h₀₃
    P.hr₁ P.hr₂ P.hr₃ hϕ hbound
  refine ⟨fun hle ↦ ⟨hmem, fun ξ ↦ ?_⟩, fun hge ↦ ⟨hmem, fun ξ ↦ ?_⟩⟩
  · have hH := lemma_3_1_order_preserving P.hc P.hτ P.hC2 p₃.1 p₂.1 p₃.2.1 p₂.2.1 (fun t ↦
      ⟨(p₃.2.2 t).1, ((F_op_iter3_step_bounds P hϕ hbound).1 hle).1 t, (p₂.2.2 t).2⟩) ξ
    exact le_trans (le_of_eq (diffOp_F_op_eq P.hc P.hD P.hβ P.hτ P.hC3 p₂.2.1 p₂.2.2 ξ))
      (sub_nonpos.mpr hH)
  · have hH := lemma_3_1_order_preserving P.hc P.hτ P.hC2 p₂.1 p₃.1 p₂.2.1 p₃.2.1 (fun t ↦
      ⟨(p₂.2.2 t).1, ((F_op_iter3_step_bounds P hϕ hbound).2 hge).1 t, (p₃.2.2 t).2⟩) ξ
    exact le_trans (sub_nonneg.mpr hH)
      (le_of_eq (diffOp_F_op_eq P.hc P.hD P.hβ P.hτ P.hC3 p₂.2.1 p₂.2.2 ξ).symm)

/-- If `F(ϕ) ≤ ϕ` on `BC(ℝ, [0, K])`, then `F^3(ϕ)` is a `BC^3` upper solution. -/
theorem isUpperSolution_F_op_iter3 {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) {τ : ℝ}
    (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ} (hC1 : CondC1 hτ K f)
    (hC2 : CondC2 c hc hτ K β f) (hC3 : CondC3 c hc hτ K β f) {lam₁ lam₂ lam₃ : ℝ}
    (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃) (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0) (hr₃ : charPoly c D β (lam₃ : ℂ) = 0) {ϕ : ℝ → ℝ}
    (hϕ : Continuous ϕ) (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K)
    (hle : ∀ t : ℝ, F_op c D β hc hD hβ hτ K f hC3 ϕ hϕ hbound t ≤ ϕ t) :
    IsUpperSolution c D hc hτ f
      (F_op_iter hc hD hβ hτ hC1 hC2 hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ 3 ϕ hϕ hbound) :=
  (isSuperSub_F_op_iter3 ⟨c, D, β, hc, hD, hβ, τ, hτ, K, f, hC1, hC2, hC3,
    lam₁, lam₂, lam₃, h₁₂, h₂₀, h₀₃, hr₁, hr₂, hr₃⟩ hϕ hbound).1 hle

/-- If `ϕ ≤ F(ϕ)` on `BC(ℝ, [0, K])`, then `F^3(ϕ)` is a `BC^3` lower solution. -/
theorem isLowerSolution_F_op_iter3 {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) {τ : ℝ}
    (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ} (hC1 : CondC1 hτ K f)
    (hC2 : CondC2 c hc hτ K β f) (hC3 : CondC3 c hc hτ K β f) {lam₁ lam₂ lam₃ : ℝ}
    (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃) (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0) (hr₃ : charPoly c D β (lam₃ : ℂ) = 0) {ϕ : ℝ → ℝ}
    (hϕ : Continuous ϕ) (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K)
    (hge : ∀ t : ℝ, ϕ t ≤ F_op c D β hc hD hβ hτ K f hC3 ϕ hϕ hbound t) :
    IsLowerSolution c D hc hτ f
      (F_op_iter hc hD hβ hτ hC1 hC2 hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ 3 ϕ hϕ hbound) :=
  (isSuperSub_F_op_iter3 ⟨c, D, β, hc, hD, hβ, τ, hτ, K, f, hC1, hC2, hC3,
    lam₁, lam₂, lam₃, h₁₂, h₂₀, h₀₃, hr₁, hr₂, hr₃⟩ hϕ hbound).2 hge

end RegularityBootstrap

/-! ### 4. Traveling-wave existence for quasi upper and lower solutions -/

section QuasiExistence

private lemma F_op_iter_mem_gamma (P : OpParams) (n : ℕ) {ϕ : ℝ → ℝ} (hϕ : ϕ ∈ Gamma P.K) :
    P.iter n ϕ hϕ.1 (mem_gamma_bounds hϕ) ∈ Gamma P.K := by
  induction n with
  | zero => exact hϕ
  | succ _ ih =>
    exact F_op_mem_gamma P.hc P.hD P.hβ P.hτ P.hC1 P.hC2 P.hC3 P.h₁₂ P.h₂₀ P.h₀₃
      P.hr₁ P.hr₂ P.hr₃ ih

private lemma F_op_iter3_le_F_op_iter3 (P : OpParams) {ψ φ : ℝ → ℝ}
    (hψ : Continuous ψ) (hφ : Continuous φ)
    (hψ_bd : ∀ t : ℝ, 0 ≤ ψ t ∧ ψ t ≤ P.K) (hφ_bd : ∀ t : ℝ, 0 ≤ φ t ∧ φ t ≤ P.K)
    (hle : ∀ t : ℝ, ψ t ≤ φ t) (t : ℝ) :
    P.iter 3 ψ hψ hψ_bd t ≤ P.iter 3 φ hφ hφ_bd t := by
  let p₁ := F_op_iter_pair P 1 ⟨ψ, hψ, hψ_bd⟩; let p₂ := F_op_iter_pair P 2 ⟨ψ, hψ, hψ_bd⟩
  let q₁ := F_op_iter_pair P 1 ⟨φ, hφ, hφ_bd⟩; let q₂ := F_op_iter_pair P 2 ⟨φ, hφ, hφ_bd⟩
  exact F_op_monotone P p₂.2.1 q₂.2.1 p₂.2.2 q₂.2.2
    (F_op_monotone P p₁.2.1 q₁.2.1 p₁.2.2 q₁.2.2 (F_op_monotone P hψ hφ hψ_bd hφ_bd hle)) t

private lemma F_op_tendsto_atTop_of_tendsto (P : OpParams) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hbound : ∀ t : ℝ, 0 ≤ ψ t ∧ ψ t ≤ P.K) {a : ℝ} (hlim : Tendsto ψ atTop (nhds a)) :
    Tendsto (P.F ψ hψ hbound) atTop
      (nhds ((P.β * a + P.f (ContinuousMap.const _ a)) / P.β)) := by
  have h₂₃ : P.lam₂ < P.lam₃ := P.h₂₀.trans P.h₀₃; have h₁₃ : P.lam₁ < P.lam₃ := P.h₁₂.trans h₂₃
  let seg : ℝ → HistorySpace P.τ := fun s ↦
    scaledHistory P.c P.hc (historySegment (P.c * P.τ) (mul_nonneg P.hc.le P.hτ) ψ hψ s)
  have hseg_lim : Tendsto seg atTop (nhds (ContinuousMap.const _ a)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hlim (ε / 2) (half_pos hε))
    refine eventually_atTop.2 ⟨M + P.c * P.τ, fun s hs ↦ lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    rw [ContinuousMap.dist_le (half_pos hε).le]; intro θ
    simp only [seg, scaledHistory_apply, historySegment_apply, ContinuousMap.coe_const,
      Function.const_apply]
    exact (hM (s + P.c * θ.1) (by nlinarith [P.hc, (mem_Icc.mp θ.2).1])).le
  have hH_top : Tendsto (H_op P.c P.β P.hc P.hτ P.f ψ hψ) atTop
      (nhds (P.β * a + P.f (ContinuousMap.const _ a))) := by
    obtain ⟨⟨L, _, hLip⟩, _, _⟩ := P.hC2; rw [H_op_def]
    exact (hlim.const_mul P.β).add (hLip.continuous.continuousAt.tendsto.comp hseg_lim)
  have hF_eq : ∀ t : ℝ, P.F ψ hψ hbound t = ∫ u : ℝ, (-greenKernel P.c P.lam₁ P.lam₂ P.lam₃ u) *
      H_op P.c P.β P.hc P.hτ P.f ψ hψ (t - u) := fun t ↦ by
    rw [OpParams.F, F_op_eq_greenConvolution P.hc P.hD P.hβ P.hτ P.hC2 P.hC3 P.h₁₂ P.h₂₀ P.h₀₃
      P.hr₁ P.hr₂ P.hr₃ hψ hbound t, ← integral_neg, ← integral_sub_left_eq_self (fun u : ℝ ↦
      (-greenKernel P.c P.lam₁ P.lam₂ P.lam₃ u) * H_op P.c P.β P.hc P.hτ P.f ψ hψ (t - u)) volume t]
    congr 1; ext s; simp
  have hH_bd := H_op_bounds_of_bounds P.hc P.hτ P.hC1 P.hC2 hψ hbound
  have hG_int : Integrable (fun u : ℝ ↦ -greenKernel P.c P.lam₁ P.lam₂ P.lam₃ u) :=
    ((integrable_greenKernel_mul_bounded (M := 1) P.hc P.h₁₂ P.h₂₀ P.h₀₃
      (h := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ by norm_num) 0).comp_neg.congr
      (Eventually.of_forall fun u ↦ by dsimp only; rw [sub_neg_eq_add, zero_add, mul_one])).neg
  have hlim_int := tendsto_integral_filter_of_dominated_convergence
    (F := fun t u ↦ (-greenKernel P.c P.lam₁ P.lam₂ P.lam₃ u) *
      H_op P.c P.β P.hc P.hτ P.f ψ hψ (t - u))
    (fun u : ℝ ↦ (-greenKernel P.c P.lam₁ P.lam₂ P.lam₃ u) * (P.β * P.K))
    (Eventually.of_forall fun t ↦
      (((greenKernel_continuous P.hc.ne' P.h₁₂.ne h₁₃.ne h₂₃.ne).neg).mul
        ((H_weighted P.hc P.hτ P.hC2 le_rfl (liftBmu0 ψ hψ hbound)).continuous_toFun.comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ Eventually.of_forall fun u ↦ by
      have hG_nn : 0 ≤ -greenKernel P.c P.lam₁ P.lam₂ P.lam₃ u :=
        neg_nonneg.mpr (greenKernel_neg P.hc P.h₁₂ P.h₂₀ P.h₀₃ u).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hG_nn]
      change _ * |H_op P.c P.β P.hc P.hτ P.f ψ hψ (t - u)| ≤ _
      rw [abs_of_nonneg (hH_bd (t - u)).1]
      exact mul_le_mul_of_nonneg_left (hH_bd (t - u)).2 hG_nn)
    (hG_int.mul_const (P.β * P.K)) (Eventually.of_forall fun u ↦ ((hH_top.comp (by
      simpa [sub_eq_add_neg, add_comm] using
        (tendsto_const_nhds (x := -u)).add_atTop tendsto_id)).const_mul
      (-greenKernel P.c P.lam₁ P.lam₂ P.lam₃ u)))
  have hint_val : ∫ u : ℝ, (-greenKernel P.c P.lam₁ P.lam₂ P.lam₃ u) *
      (P.β * a + P.f (ContinuousMap.const _ a)) =
      (P.β * a + P.f (ContinuousMap.const _ a)) / P.β := by
    rw [integral_mul_const, integral_neg, integral_greenKernel P.hc P.h₁₂ P.h₂₀ P.h₀₃ P.hr₁ P.hr₂
      P.hr₃]; have hβne : P.β ≠ 0 := P.hβ.ne'; field_simp
  rw [hint_val] at hlim_int; exact hlim_int.congr fun t ↦ (hF_eq t).symm

private structure QuasiSide (ϕ : ℝ → ℝ) : Type where
  (h1 : MemBCk 1 ϕ) (m : ℕ) (t : Fin m → ℝ) (ht : StrictMono t)
  (hcd : ContDiffOn ℝ 3 ϕ {x : ℝ | x ∉ range t})
  (hb2 : BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 2 ϕ x.1‖))
  (hb3 : BddAbove (range fun x : {x : ℝ // x ∉ range t} ↦ ‖iteratedDeriv 3 ϕ x.1‖))
  (ddL ddR : Fin m → ℝ)
  (hddL : ∀ i : Fin m, Tendsto (iteratedDeriv 2 ϕ) (nhdsWithin (t i) (Iio (t i))) (nhds (ddL i)))
  (hddR : ∀ i : Fin m, Tendsto (iteratedDeriv 2 ϕ) (nhdsWithin (t i) (Ioi (t i))) (nhds (ddR i)))

private lemma quasi_pair_sandwich (P : OpParams) {overline_ϕ underline_ϕ : ℝ → ℝ}
    (hover : overline_ϕ ∈ Gamma P.K) (s₁ : QuasiSide overline_ϕ) (s₂ : QuasiSide underline_ϕ)
    (hunder_bd : ∀ t : ℝ, 0 ≤ underline_ϕ t ∧ underline_ϕ t ≤ P.K)
    (hdd_jump₁ : ∀ i : Fin s₁.m, s₁.ddR i ≤ s₁.ddL i)
    (hdd_jump₂ : ∀ i : Fin s₂.m, s₂.ddL i ≤ s₂.ddR i)
    (hineq₁ : ∀ ξ : ℝ, ξ ∉ range s₁.t → P.c * iteratedDeriv 3 overline_ϕ ξ +
      P.D * iteratedDeriv 2 overline_ϕ ξ - P.c * deriv overline_ϕ ξ + scaledReaction P.c P.hc P.hτ
        P.f (historySegment (P.c * P.τ) (mul_nonneg P.hc.le P.hτ)
          overline_ϕ s₁.h1.1.continuous ξ) ≤ 0)
    (hineq₂ : ∀ ξ : ℝ, ξ ∉ range s₂.t → 0 ≤ P.c * iteratedDeriv 3 underline_ϕ ξ +
      P.D * iteratedDeriv 2 underline_ϕ ξ - P.c * deriv underline_ϕ ξ + scaledReaction P.c P.hc P.hτ
        P.f (historySegment (P.c * P.τ) (mul_nonneg P.hc.le P.hτ)
          underline_ϕ s₂.h1.1.continuous ξ))
    (hle : ∀ t : ℝ, 0 ≤ underline_ϕ t ∧ underline_ϕ t ≤ overline_ϕ t) :
    let over₃ := P.iter 3 overline_ϕ hover.1 (mem_gamma_bounds hover)
    let under₃ := P.iter 3 underline_ϕ s₂.h1.1.continuous hunder_bd
    over₃ ∈ Gamma P.K ∧ IsUpperSolution P.c P.D P.hc P.hτ P.f over₃ ∧
      IsLowerSolution P.c P.D P.hc P.hτ P.f under₃ ∧ (∀ t : ℝ, underline_ϕ t ≤ under₃ t) ∧
      (∀ t : ℝ, over₃ t ≤ overline_ϕ t) ∧ (∀ t : ℝ, 0 ≤ under₃ t ∧ under₃ t ≤ over₃ t) := by
  have hF_over := quasiUpperSolution_imp_F_le P.hc P.hD P.hβ P.hτ P.hC2 P.hC3 P.h₁₂ P.h₂₀ P.h₀₃
    P.hr₁ P.hr₂ P.hr₃ s₁.h1 (mem_gamma_bounds hover) s₁.ht s₁.hcd s₁.hb2 s₁.hb3 s₁.hddL s₁.hddR
    hdd_jump₁ hineq₁
  have hF_under := quasiLowerSolution_imp_le_F P.hc P.hD P.hβ P.hτ P.hC2 P.hC3 P.h₁₂ P.h₂₀ P.h₀₃
    P.hr₁ P.hr₂ P.hr₃ s₂.h1 hunder_bd s₂.ht s₂.hcd s₂.hb2 s₂.hb3 s₂.hddL s₂.hddR hdd_jump₂ hineq₂
  have hover_ge := ((F_op_iter3_step_bounds P hover.1 (mem_gamma_bounds hover)).1 hF_over).2
  have hunder_le := ((F_op_iter3_step_bounds P s₂.h1.1.continuous hunder_bd).2 hF_under).2
  exact ⟨F_op_iter_mem_gamma P 3 hover,
    isUpperSolution_F_op_iter3 P.hc P.hD P.hβ P.hτ P.hC1 P.hC2 P.hC3 P.h₁₂ P.h₂₀ P.h₀₃ P.hr₁
      P.hr₂ P.hr₃ hover.1 (mem_gamma_bounds hover) hF_over,
    isLowerSolution_F_op_iter3 P.hc P.hD P.hβ P.hτ P.hC1 P.hC2 P.hC3 P.h₁₂ P.h₂₀ P.h₀₃ P.hr₁
      P.hr₂ P.hr₃ s₂.h1.1.continuous hunder_bd hF_under,
    hunder_le, hover_ge, fun t ↦ ⟨(hle t).1.trans (hunder_le t), F_op_iter3_le_F_op_iter3 P
      s₂.h1.1.continuous hover.1 hunder_bd (mem_gamma_bounds hover) (fun s ↦ (hle s).2) t⟩⟩

/-- Corollary 3.16: under `(C1)`–`(C3)` and three distinct real roots
`λ₁ < λ₂ < 0 < λ₃` of `charPoly c D β`, if `overline_ϕ, underline_ϕ ∈ Γ` are ordered piecewise
`C^3` quasi upper and lower solutions with `0 ≤ underline_ϕ t ≤ overline_ϕ t` and appropriate
second-derivative jump signs at their corners, then there exists a monotone traveling-wave
solution `ϕ ∈ Γ ∩ BC^3(ℝ, ℝ)` of `profileODE` satisfying `underline_ϕ t ≤ ϕ t ≤ overline_ϕ t`. -/
theorem exists_travelingWave_between_quasi_upper_lower {c D β : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hβ : 0 < β) {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ} (hC1 : CondC1 hτ K f)
    (hC2 : CondC2 c hc hτ K β f) (hC3 : CondC3 c hc hτ K β f) {lam₁ lam₂ lam₃ : ℝ}
    (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃) (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0) (hr₃ : charPoly c D β (lam₃ : ℂ) = 0)
    {overline_ϕ underline_ϕ : ℝ → ℝ} (hover : overline_ϕ ∈ Gamma K) (hunder : underline_ϕ ∈ Gamma K)
    (hover1 : MemBCk 1 overline_ϕ) (hunder1 : MemBCk 1 underline_ϕ) {m₁ m₂ : ℕ}
    {t₁ : Fin m₁ → ℝ} {t₂ : Fin m₂ → ℝ} (ht₁ : StrictMono t₁) (ht₂ : StrictMono t₂)
    (hcd₁ : ContDiffOn ℝ 3 overline_ϕ {x : ℝ | x ∉ Set.range t₁})
    (hcd₂ : ContDiffOn ℝ 3 underline_ϕ {x : ℝ | x ∉ Set.range t₂})
    (hb2₁ : BddAbove (Set.range fun x : {x : ℝ // x ∉ Set.range t₁} ↦
      ‖iteratedDeriv 2 overline_ϕ x.1‖)) (hb3₁ : BddAbove (Set.range fun x :
      {x : ℝ // x ∉ Set.range t₁} ↦ ‖iteratedDeriv 3 overline_ϕ x.1‖))
    (hb2₂ : BddAbove (Set.range fun x : {x : ℝ // x ∉ Set.range t₂} ↦
      ‖iteratedDeriv 2 underline_ϕ x.1‖)) (hb3₂ : BddAbove (Set.range fun x :
      {x : ℝ // x ∉ Set.range t₂} ↦ ‖iteratedDeriv 3 underline_ϕ x.1‖))
    {ddL₁ ddR₁ : Fin m₁ → ℝ} {ddL₂ ddR₂ : Fin m₂ → ℝ}
    (hddL₁ : ∀ i : Fin m₁, Filter.Tendsto (iteratedDeriv 2 overline_ϕ)
      (nhdsWithin (t₁ i) (Set.Iio (t₁ i))) (nhds (ddL₁ i)))
    (hddR₁ : ∀ i : Fin m₁, Filter.Tendsto (iteratedDeriv 2 overline_ϕ)
      (nhdsWithin (t₁ i) (Set.Ioi (t₁ i))) (nhds (ddR₁ i)))
    (hddL₂ : ∀ i : Fin m₂, Filter.Tendsto (iteratedDeriv 2 underline_ϕ)
      (nhdsWithin (t₂ i) (Set.Iio (t₂ i))) (nhds (ddL₂ i)))
    (hddR₂ : ∀ i : Fin m₂, Filter.Tendsto (iteratedDeriv 2 underline_ϕ)
      (nhdsWithin (t₂ i) (Set.Ioi (t₂ i))) (nhds (ddR₂ i)))
    (hdd_jump₁ : ∀ i : Fin m₁, ddR₁ i ≤ ddL₁ i) (hdd_jump₂ : ∀ i : Fin m₂, ddL₂ i ≤ ddR₂ i)
    (hineq₁ : ∀ ξ : ℝ, ξ ∉ Set.range t₁ → c * iteratedDeriv 3 overline_ϕ ξ +
      D * iteratedDeriv 2 overline_ϕ ξ - c * deriv overline_ϕ ξ + scaledReaction c hc hτ f
        (historySegment (c * τ) (mul_nonneg hc.le hτ) overline_ϕ hover1.1.continuous ξ) ≤ 0)
    (hineq₂ : ∀ ξ : ℝ, ξ ∉ Set.range t₂ → 0 ≤ c * iteratedDeriv 3 underline_ϕ ξ +
      D * iteratedDeriv 2 underline_ϕ ξ - c * deriv underline_ϕ ξ + scaledReaction c hc hτ f
        (historySegment (c * τ) (mul_nonneg hc.le hτ) underline_ϕ hunder1.1.continuous ξ))
    (hle : ∀ t : ℝ, 0 ≤ underline_ϕ t ∧ underline_ϕ t ≤ overline_ϕ t) :
    ∃ (ϕ : ℝ → ℝ) (hmem : MemBCk 3 ϕ), ϕ ∈ Gamma K ∧
      profileODE c D hc hτ f ϕ hmem.1.continuous ∧
      ∀ t : ℝ, underline_ϕ t ≤ ϕ t ∧ ϕ t ≤ overline_ϕ t := by
  let P : OpParams := ⟨c, D, β, hc, hD, hβ, τ, hτ, K, f, hC1, hC2, hC3,
    lam₁, lam₂, lam₃, h₁₂, h₂₀, h₀₃, hr₁, hr₂, hr₃⟩
  obtain ⟨hover₃_gam, hover₃_up, hunder₃_low, hunder_le, hover_ge, hord₃⟩ :=
    quasi_pair_sandwich P hover ⟨hover1, m₁, t₁, ht₁, hcd₁, hb2₁, hb3₁, ddL₁, ddR₁, hddL₁, hddR₁⟩
      ⟨hunder1, m₂, t₂, ht₂, hcd₂, hb2₂, hb3₂, ddL₂, ddR₂, hddL₂, hddR₂⟩
      (mem_gamma_bounds hunder) hdd_jump₁ hdd_jump₂ hineq₁ hineq₂ hle
  obtain ⟨ϕ, hmem, hgam, hode, hbtw⟩ := exists_travelingWave_between_upper_lower hc hD hτ
    hC1 hC2 hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hover₃_gam (F_op_iter_mem_gamma P 3 hunder) hover₃_up
    hunder₃_low hord₃
  exact ⟨ϕ, hmem, hgam, hode, fun t ↦
    ⟨(hunder_le t).trans (hbtw t).1, (hbtw t).2.trans (hover_ge t)⟩⟩

/-- Lemmas 3.17 and 3.18: under `(C1)`–`(C3)` and three distinct real
roots `λ₁ < λ₂ < 0 < λ₃` of `charPoly c D β`, if `overline_ϕ ∈ Γ` is a piecewise `C^3` quasi
upper solution and `underline_ϕ ∈ BC^1(ℝ, [0, K])` is a piecewise `C^3` quasi lower solution (not
necessarily in `Γ`) satisfying `0 ≤ underline_ϕ t ≤ overline_ϕ t` and
`lim_{t → +∞} underline_ϕ(t) = a` with `0 < a ≤ K`, then there exists a monotone traveling-wave
solution `ϕ ∈ Γ ∩ BC^3(ℝ, ℝ)` of `profileODE` satisfying `underline_ϕ t ≤ ϕ t ≤ overline_ϕ t`. -/
theorem exists_travelingWave_of_quasiLowerSolution_limit_pos {c D β : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hβ : 0 < β) {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ} (hC1 : CondC1 hτ K f)
    (hC2 : CondC2 c hc hτ K β f) (hC3 : CondC3 c hc hτ K β f) {lam₁ lam₂ lam₃ : ℝ}
    (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃) (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0) (hr₃ : charPoly c D β (lam₃ : ℂ) = 0)
    {overline_ϕ underline_ϕ : ℝ → ℝ} (hover : overline_ϕ ∈ Gamma K) (hover1 : MemBCk 1 overline_ϕ)
    (hunder1 : MemBCk 1 underline_ϕ) {m₁ m₂ : ℕ} {t₁ : Fin m₁ → ℝ} {t₂ : Fin m₂ → ℝ}
    (ht₁ : StrictMono t₁) (ht₂ : StrictMono t₂)
    (hcd₁ : ContDiffOn ℝ 3 overline_ϕ {x : ℝ | x ∉ Set.range t₁})
    (hcd₂ : ContDiffOn ℝ 3 underline_ϕ {x : ℝ | x ∉ Set.range t₂})
    (hb2₁ : BddAbove (Set.range fun x : {x : ℝ // x ∉ Set.range t₁} ↦
      ‖iteratedDeriv 2 overline_ϕ x.1‖)) (hb3₁ : BddAbove (Set.range fun x :
      {x : ℝ // x ∉ Set.range t₁} ↦ ‖iteratedDeriv 3 overline_ϕ x.1‖))
    (hb2₂ : BddAbove (Set.range fun x : {x : ℝ // x ∉ Set.range t₂} ↦
      ‖iteratedDeriv 2 underline_ϕ x.1‖)) (hb3₂ : BddAbove (Set.range fun x :
      {x : ℝ // x ∉ Set.range t₂} ↦ ‖iteratedDeriv 3 underline_ϕ x.1‖))
    {ddL₁ ddR₁ : Fin m₁ → ℝ} {ddL₂ ddR₂ : Fin m₂ → ℝ}
    (hddL₁ : ∀ i : Fin m₁, Filter.Tendsto (iteratedDeriv 2 overline_ϕ)
      (nhdsWithin (t₁ i) (Set.Iio (t₁ i))) (nhds (ddL₁ i)))
    (hddR₁ : ∀ i : Fin m₁, Filter.Tendsto (iteratedDeriv 2 overline_ϕ)
      (nhdsWithin (t₁ i) (Set.Ioi (t₁ i))) (nhds (ddR₁ i)))
    (hddL₂ : ∀ i : Fin m₂, Filter.Tendsto (iteratedDeriv 2 underline_ϕ)
      (nhdsWithin (t₂ i) (Set.Iio (t₂ i))) (nhds (ddL₂ i)))
    (hddR₂ : ∀ i : Fin m₂, Filter.Tendsto (iteratedDeriv 2 underline_ϕ)
      (nhdsWithin (t₂ i) (Set.Ioi (t₂ i))) (nhds (ddR₂ i)))
    (hdd_jump₁ : ∀ i : Fin m₁, ddR₁ i ≤ ddL₁ i) (hdd_jump₂ : ∀ i : Fin m₂, ddL₂ i ≤ ddR₂ i)
    (hineq₁ : ∀ ξ : ℝ, ξ ∉ Set.range t₁ → c * iteratedDeriv 3 overline_ϕ ξ +
      D * iteratedDeriv 2 overline_ϕ ξ - c * deriv overline_ϕ ξ + scaledReaction c hc hτ f
        (historySegment (c * τ) (mul_nonneg hc.le hτ) overline_ϕ hover1.1.continuous ξ) ≤ 0)
    (hineq₂ : ∀ ξ : ℝ, ξ ∉ Set.range t₂ → 0 ≤ c * iteratedDeriv 3 underline_ϕ ξ +
      D * iteratedDeriv 2 underline_ϕ ξ - c * deriv underline_ϕ ξ + scaledReaction c hc hτ f
        (historySegment (c * τ) (mul_nonneg hc.le hτ) underline_ϕ hunder1.1.continuous ξ))
    (hle : ∀ t : ℝ, 0 ≤ underline_ϕ t ∧ underline_ϕ t ≤ overline_ϕ t)
    {a : ℝ} (ha : 0 < a ∧ a ≤ K)
    (hunder_lim : Filter.Tendsto underline_ϕ Filter.atTop (nhds a)) :
    ∃ (ϕ : ℝ → ℝ) (hmem : MemBCk 3 ϕ), ϕ ∈ Gamma K ∧
      profileODE c D hc hτ f ϕ hmem.1.continuous ∧
      ∀ t : ℝ, underline_ϕ t ≤ ϕ t ∧ ϕ t ≤ overline_ϕ t := by
  let P : OpParams := ⟨c, D, β, hc, hD, hβ, τ, hτ, K, f, hC1, hC2, hC3,
    lam₁, lam₂, lam₃, h₁₂, h₂₀, h₀₃, hr₁, hr₂, hr₃⟩
  have hunder_bd : ∀ t : ℝ, 0 ≤ underline_ϕ t ∧ underline_ϕ t ≤ K := fun t ↦
    ⟨(hle t).1, (hle t).2.trans (mem_gamma_bounds hover t).2⟩
  obtain ⟨hover₃_gam, hover₃_up, hunder₃_low, hunder_le, hover_ge, hord₃⟩ :=
    quasi_pair_sandwich P hover ⟨hover1, m₁, t₁, ht₁, hcd₁, hb2₁, hb3₁, ddL₁, ddR₁, hddL₁, hddR₁⟩
      ⟨hunder1, m₂, t₂, ht₂, hcd₂, hb2₂, hb3₂, ddL₂, ddR₂, hddL₂, hddR₂⟩
      hunder_bd hdd_jump₁ hdd_jump₂ hineq₁ hineq₂ hle
  let p₁ := F_op_iter_pair P 1 ⟨underline_ϕ, hunder1.1.continuous, hunder_bd⟩
  let p₂ := F_op_iter_pair P 2 ⟨underline_ϕ, hunder1.1.continuous, hunder_bd⟩
  have hlim₁ := F_op_tendsto_atTop_of_tendsto P hunder1.1.continuous hunder_bd hunder_lim
  have hlim₂ := F_op_tendsto_atTop_of_tendsto P p₁.2.1 p₁.2.2 hlim₁
  have hlim₃ := F_op_tendsto_atTop_of_tendsto P p₂.2.1 p₂.2.2 hlim₂
  obtain ⟨ϕ, hmem, hgam, hode, hbtw⟩ := exists_travelingWave_of_lowerSolution_limit_pos hc hD hτ
    hC1 hC2 hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hover₃_gam hover₃_up hunder₃_low hord₃
    ⟨lt_of_lt_of_le ha.1
      (le_of_tendsto_of_tendsto hunder_lim hlim₃ (Eventually.of_forall hunder_le)),
      le_of_tendsto_of_tendsto hlim₃ hover₃_gam.2.2.2 (Eventually.of_forall fun t ↦ (hord₃ t).2)⟩
    hlim₃
  exact ⟨ϕ, hmem, hgam, hode, fun t ↦
    ⟨(hunder_le t).trans (hbtw t).1, (hbtw t).2.trans (hover_ge t)⟩⟩

end QuasiExistence

end Papers.arxiv_2510_22349

end
