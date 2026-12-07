module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalal Daw, Marko Nedeljkov, Sanja Ružičić,
   "Maximal dissipation and shallow water flow -- the dam-break problem", arXiv:2502.08329,
   https://arxiv.org/abs/2502.08329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08329.DamBreakDomains

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Optimal Dam-Break Connection, Non-Overtopping Corollary, and Witnesses

Formalization of Theorem 5.1, Corollary 5.1, concrete domain non-vacuity witnesses, and the
boundary-minimizer counterexample for Section 5 of Dalal Daw, Marko Nedeljkov, and Sanja Ružičić,
*Maximal dissipation and shallow water flow -- the dam-break problem* (`arXiv:2502.08329v2`).

## Main declarations

* Admissibility of candidate dam-break connections:
  `isLeftWavePattern_of_Icc`, `jumpRootResid_nonneg_of_mem_branchTwoDomain`,
  `damConnection_of_branchOne`, `damConnection_of_branchTwo`, `injOn_branchOneDepth`.
* Optimal dam-break connection (Theorem 5.1):
  `dam_break_optimal_of_left_S1`, `dam_break_optimal_selector`,
  `dam_break_optimal_connection`, `dam_break_optimal_static_of_eq`,
  `dam_break_optimal_branchTwo_boundary_ge`.
* Non-overtopping criterion (Corollary 5.1):
  `not_dam_connection_of_maxDepthRoot_lt`.
* Concrete non-vacuity & counterexample witnesses:
  `nonvacuity_branchOne_and_branchTwo`, `nonvacuity_corollary_no_overtopping`,
  `counterexample_theorem5_1_boundary_minimizer`.

## Source correspondence

Compiled source: `shallow_variable_2.tex` (`arXiv:2502.08329`).
* Section 5, Theorem 5.1 (lines 1115–1227):
  `damConnection_of_branchOne`, `damConnection_of_branchTwo`, `injOn_branchOneDepth`,
  `dam_break_optimal_of_left_S1`, `dam_break_optimal_selector`,
  `dam_break_optimal_connection`, `dam_break_optimal_static_of_eq`,
  `dam_break_optimal_branchTwo_boundary_ge`.
* Section 5, Corollary 5.1 (lines 1230–1234): `not_dam_connection_of_maxDepthRoot_lt`.

## Formalization Notes

See `README.md#formalization-notes`. In the proof of Theorem 5.1 (`shallow_variable_2.tex`,
lines 1167–1169), the claim that $[b] < \underline{h}$ forces $h_m < \underline{h}$ because
$\partial E(\underline{h})/\partial h_0 = \partial \tilde{H}(\underline{h})/\partial h_0 > 0$
omits the negative linear discharge contribution $g b_1 (h_0 u_0)'(\underline{h}) < 0$ from
$Q_{b_1}(\bar{h}_1(h_0), u_1(h_0))$. Theorem `counterexample_theorem5_1_boundary_minimizer` gives an
explicit supercritical counterexample (`g = 1, hₗ = 1, uₗ = 21/4, b₀ = 1, b₁ = 89/10`) with
$[b] = 79/10 < 8 = \underline{h}$ where the Branch 1 derivative at $h_0 = 8$ is strictly negative
and $h_m = 8 = \underline{h}$ is the strict unique minimizer on `branchOneDomain`. Additionally,
line 1223 writes strict $M_2 > E(\hat{h})\big|_{h_1=\bar{h}_1(\hat{h})} \ge M_1$ at $h_n = \hat{h}$
whereas `dam_break_optimal_branchTwo_boundary_ge` gives equality
$M_2 = E(\hat{h}, \bar{h}_1(\hat{h})) \ge M_1$, which still leaves Branch 1 selected.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08329

open PDE.ShallowWater Filter Set Topology

/-! ### 1. Admissibility of Branch 1 and Branch 2 dam-break connections -/

section CandidateConnections

/-- Every depth $h_0 \in [\tilde{h}, \underline{h}]$ produces a valid non-positive-speed left wave
pattern (constant state if $h_0 = h_l$, or $1$-shock if $h_l < h_0$) with $u_0(h_0) \ge 0$. -/
theorem isLeftWavePattern_of_Icc {g hₗ uₗ h₀ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ)
    (hh₀ : h₀ ∈ Icc (leftCriticalDepth g hₗ uₗ) (maxDepthRoot g hₗ uₗ)) :
    IsLeftWavePattern g ![hₗ, uₗ] ![h₀, oneShockVelocity g hₗ uₗ h₀] ∧
      0 ≤ oneShockVelocity g hₗ uₗ h₀ := by
  have hh₀_ge : hₗ ≤ h₀ := (left_le_leftCriticalDepth hhₗ).trans hh₀.1
  have hspd : oneShockSpeed g hₗ uₗ h₀ ≤ 0 :=
    (oneShockSpeed_le_zero_iff hg hhₗ huₗ.le hh₀_ge).mpr hh₀.1
  have hu₀ : 0 ≤ oneShockVelocity g hₗ uₗ h₀ :=
    (zero_le_oneShockVelocity_iff hg hhₗ huₗ hh₀_ge).mpr
      (((maxDepthPoly_le_zero_iff hg hhₗ huₗ).2.2 h₀ hh₀_ge).2 hh₀.2)
  refine ⟨?_, hu₀⟩
  rw [isLeftWavePattern_iff]
  rcases eq_or_lt_of_le hh₀_ge with rfl | hlt
  · left
    ext i; fin_cases i
    · rfl
    · simp [oneShockVelocity_def]
  · right; left
    refine ⟨?_, ?_⟩
    · rw [isOneShock_iff]
      exact ⟨hhₗ, hlt, rfl⟩
    · simpa using hspd

/-- When $r(\tilde{h}) \ge 0$ and $[b] \le \underline{h}$, every $h_0 \in \text{branchTwoDomain}$
satisfies $r(h_0) \ge 0$, i.e., $h_0 - [b] \le \bar{h}_1(h_0)$. -/
theorem jumpRootResid_nonneg_of_mem_branchTwoDomain {g b₀ b₁ hₗ uₗ h₀ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) (hb_le : b₁ - b₀ ≤ maxDepthRoot g hₗ uₗ)
    (hr_tilde : 0 ≤ jumpRootResid g b₀ b₁ hₗ uₗ (leftCriticalDepth g hₗ uₗ))
    (hh₀ : h₀ ∈ branchTwoDomain g b₀ b₁ hₗ uₗ) :
    0 ≤ jumpRootResid g b₀ b₁ hₗ uₗ h₀ := by
  obtain ⟨hmem_hat, _, hhat_le, hhat_gt⟩ :=
    criticalJumpDepth_mem_branchOneDomain hg hhₗ huₗ hb_le
  have hhat_res : 0 ≤ jumpRootResid g b₀ b₁ hₗ uₗ (criticalJumpDepth g b₀ b₁ hₗ uₗ) := by
    rcases eq_or_lt_of_le hr_tilde with heq | hgt
    · rw [hhat_le heq.ge, ← heq]
    · exact (hhat_gt hgt).2.ge
  have hh₀_Icc : h₀ ∈ Icc (leftCriticalDepth g hₗ uₗ) (maxDepthRoot g hₗ uₗ) :=
    ⟨hh₀.1.1, hh₀.1.2.trans hmem_hat.1.2⟩
  exact hhat_res.trans
    ((strictAntiOn_jumpRootResid hg hhₗ huₗ).antitoneOn hh₀_Icc hmem_hat.1 hh₀.1.2)

private lemma damConnection_of_root {g b₀ b₁ hₗ uₗ : ℝ}
    (hg : 0 < g) (hb₀ : 0 < b₁ - b₀) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ)
    (hb_le : b₁ - b₀ ≤ maxDepthRoot g hₗ uₗ) :
    let h₀ := maxDepthRoot g hₗ uₗ
    let u₀ := oneShockVelocity g hₗ uₗ h₀
    IsDamConnection g b₀ b₁ ![hₗ, uₗ] ![h₀, u₀] ![0, 0] := by
  intro h₀ u₀
  have hu₀_zero : u₀ = 0 := oneShockVelocity_maxDepthRoot hg hhₗ huₗ
  have hmem : h₀ ∈ Icc (leftCriticalDepth g hₗ uₗ) (maxDepthRoot g hₗ uₗ) :=
    ⟨(leftCriticalDepth_lt_maxDepthRoot hg hhₗ huₗ).le, le_rfl⟩
  have hleft := (isLeftWavePattern_of_Icc hg hhₗ huₗ hmem).1
  refine ⟨hleft, ?_, ?_, Or.inl rfl⟩
  · refine ⟨h₀ ^ 2 / (2 * (b₁ - b₀)), ?_⟩
    rw [isStationaryShadowWaveRH_iff]
    refine ⟨div_nonneg (sq_nonneg h₀) (by linarith), ?_, ?_⟩
    · simp [hu₀_zero]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hu₀_zero, mul_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      have hsub_ne : b₁ - b₀ ≠ 0 := hb₀.ne'
      field_simp [hsub_ne]
      ring
  · rw [isJumpEntropyAdmissible_iff]
    simp only [Matrix.cons_val_zero]
    linarith

/-- Every point $h_0 \in \text{branchOneDomain}$ defines a valid dam-break connection with
$h_1 = \bar{h}_1(h_0)$, $u_0 = u_0(h_0)$, and $u_1 = h_0 u_0 / h_1$ (collapsing to $(0, 0)$ at
$h_0 = \underline{h}$). -/
theorem damConnection_of_branchOne {g b₀ b₁ hₗ uₗ h₀ : ℝ}
    (hg : 0 < g) (hb₀ : 0 < b₁ - b₀) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ)
    (hh₀ : h₀ ∈ branchOneDomain g b₀ b₁ hₗ uₗ) :
    let u₀ := oneShockVelocity g hₗ uₗ h₀
    let h₁ := branchOneDepth g hₗ uₗ h₀
    IsDamConnection g b₀ b₁ ![hₗ, uₗ] ![h₀, u₀] ![h₁, jumpRightVelocity h₀ u₀ h₁] := by
  intro u₀ h₁
  have hh₀_ge : hₗ ≤ h₀ := (left_le_leftCriticalDepth hhₗ).trans hh₀.1.1
  have hh₀_pos : 0 < h₀ := hhₗ.trans_le hh₀_ge
  rcases eq_or_lt_of_le hh₀.1.2 with rfl | hh₀_lt
  · have hb_le : b₁ - b₀ ≤ maxDepthRoot g hₗ uₗ :=
      (branchOneDomain_nonempty_iff hg hhₗ huₗ).mp ⟨_, hh₀⟩
    have hu₀_zero : u₀ = 0 := oneShockVelocity_maxDepthRoot hg hhₗ huₗ
    have hh₁_zero : h₁ = 0 := branchOneDepth_maxDepthRoot hg hhₗ huₗ
    have hV_eq : ![h₁, jumpRightVelocity (maxDepthRoot g hₗ uₗ) u₀ h₁] = ![0, 0] := by
      ext i; fin_cases i <;> simp [hh₁_zero]
    rw [hV_eq]
    exact damConnection_of_root hg hb₀ hhₗ huₗ hb_le
  · have hu₀_pos : 0 < u₀ := oneShockVelocity_pos_of_lt_maxDepthRoot hg hhₗ huₗ hh₀_ge hh₀_lt
    have hh₁_pos : 0 < h₁ := branchOneDepth_pos_of_lt_maxDepthRoot hg hhₗ huₗ hh₀_ge hh₀_lt
    have hres : h₁ ≤ h₀ - (b₁ - b₀) := by
      have hr := hh₀.2
      rw [jumpRootResid_def, ← branchOneDepth_def] at hr
      linarith
    have hb₁ : b₁ - b₀ < h₀ := by linarith
    have hh₁_cube : h₁ ^ 3 = h₀ ^ 2 * u₀ ^ 2 / g := by
      dsimp [h₁, u₀]
      rw [branchOneDepth_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hy_le : froudeSq g h₀ u₀ ≤ 1 := by
      rw [froudeSq_def, div_le_one (mul_pos hg hh₀_pos)]
      have hle3 : h₁ ^ 3 ≤ h₀ ^ 3 := pow_le_pow_left₀ hh₁_pos.le (by linarith) 3
      have hmul : h₀ ^ 2 * u₀ ^ 2 ≤ g * h₀ ^ 3 := by
        calc h₀ ^ 2 * u₀ ^ 2 = g * (h₀ ^ 2 * u₀ ^ 2 / g) := by field_simp [hg.ne']
          _ = g * h₁ ^ 3 := by rw [← hh₁_cube]
          _ ≤ g * h₀ ^ 3 := mul_le_mul_of_nonneg_left hle3 hg.le
      nlinarith [sq_pos_of_pos hh₀_pos]
    have hex : b₁ - b₀ ≤ (h₀ / 2) * (3 - Real.sqrt (1 + 8 * froudeSq g h₀ u₀)) := by
      have hchi := shadowWaveChiMax_nonneg hg (sub_pos.mp hb₀) hh₀_pos hu₀_pos.le
      rw [← shadowWaveChi_hbar_eq_shadowWaveChiMax hg hh₀_pos hu₀_pos] at hchi
      have hlow := (shadowWaveChi_nonneg_iff hg (sub_pos.mp hb₀) hh₀_pos hu₀_pos hh₁_pos
        (by linarith)).mp hchi
      linarith
    have hopt_depth : optimalRightDepth g b₀ b₁ h₀ u₀ = h₁ := by
      rw [optimalRightDepth_def, ← branchOneDepth_def]
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hres)
    have hopt_state : optimalRightState g b₀ b₁ h₀ u₀ = ![h₁, jumpRightVelocity h₀ u₀ h₁] := by
      rw [optimalRightState_def, hopt_depth]
    have hopt := existsUnique_optimal_right_state hg hb₀ hb₁ hu₀_pos hex
    have hvac := optimalRightState_posOneRarefaction_speed hg hh₀_pos hb₁ hu₀_pos
    rw [hopt_state] at hopt hvac
    exact ⟨(isLeftWavePattern_of_Icc hg hhₗ huₗ hh₀.1).1,
      ⟨_, hopt.2.2.2.1⟩, hopt.2.1, Or.inr hvac⟩

/-- Every point $h_0 \in \text{branchTwoDomain}$ with $r(h_0) \ge 0$ (automatic whenever
$r(\tilde{h}) \ge 0$) defines a valid dam-break connection with $h_1 = h_0 - (b_1 - b_0)$,
$u_0 = u_0(h_0)$, and $u_1 = h_0 u_0 / h_1$ (`jumpRightVelocity`). -/
theorem damConnection_of_branchTwo {g b₀ b₁ hₗ uₗ h₀ : ℝ}
    (hg : 0 < g) (hb₀ : 0 < b₁ - b₀) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ)
    (hb_le : b₁ - b₀ ≤ maxDepthRoot g hₗ uₗ)
    (hh₀ : h₀ ∈ branchTwoDomain g b₀ b₁ hₗ uₗ)
    (hr_nonneg : 0 ≤ jumpRootResid g b₀ b₁ hₗ uₗ h₀) :
    let u₀ := oneShockVelocity g hₗ uₗ h₀
    let h₁ := h₀ - (b₁ - b₀)
    IsDamConnection g b₀ b₁ ![hₗ, uₗ] ![h₀, u₀] ![h₁, jumpRightVelocity h₀ u₀ h₁] := by
  intro u₀ h₁
  obtain ⟨hmem_hat, _, _, _⟩ := criticalJumpDepth_mem_branchOneDomain hg hhₗ huₗ hb_le
  have hh₀_Icc : h₀ ∈ Icc (leftCriticalDepth g hₗ uₗ) (maxDepthRoot g hₗ uₗ) :=
    ⟨hh₀.1.1, hh₀.1.2.trans hmem_hat.1.2⟩
  have hh₀_ge : hₗ ≤ h₀ := (left_le_leftCriticalDepth hhₗ).trans hh₀_Icc.1
  have hh₀_pos : 0 < h₀ := hhₗ.trans_le hh₀_ge
  rcases eq_or_lt_of_le hb_le with hb_eq | hb_lt
  · have hy_nonneg : 0 ≤ froudeSq g h₀ u₀ := by rw [froudeSq_def]; positivity
    have hsqrt_ge : 1 ≤ Real.sqrt (1 + 8 * froudeSq g h₀ u₀) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + 8 * froudeSq g h₀ u₀) := Real.sqrt_le_sqrt (by linarith)
    have hbd : (b₁ - b₀) / h₀ ≤ (3 - Real.sqrt (1 + 8 * froudeSq g h₀ u₀)) / 2 := hh₀.2.1
    have hx_ge : b₁ - b₀ ≤ h₀ := (div_le_one hh₀_pos).mp (by linarith)
    have hh₀_eq : h₀ = maxDepthRoot g hₗ uₗ := by linarith [hh₀_Icc.2]
    have hh₁_zero : h₁ = 0 := by dsimp [h₁]; linarith
    have hu₀_zero : u₀ = 0 := by
      dsimp [u₀]; rw [hh₀_eq]; exact oneShockVelocity_maxDepthRoot hg hhₗ huₗ
    have hV_eq : ![h₁, jumpRightVelocity h₀ u₀ h₁] = ![0, 0] := by
      ext i; fin_cases i <;> simp [hh₁_zero]
    rw [hV_eq, hh₀_eq]
    simpa [u₀, hh₀_eq] using damConnection_of_root hg hb₀ hhₗ huₗ hb_le
  · have hhat_lt : criticalJumpDepth g b₀ b₁ hₗ uₗ < maxDepthRoot g hₗ uₗ :=
      criticalJumpDepth_lt_maxDepthRoot_of_lt hg hhₗ huₗ hb_lt
    have hh₀_lt : h₀ < maxDepthRoot g hₗ uₗ := hh₀.1.2.trans_lt hhat_lt
    have hu₀_pos : 0 < u₀ := oneShockVelocity_pos_of_lt_maxDepthRoot hg hhₗ huₗ hh₀_ge hh₀_lt
    have hh₁_pos : 0 < h₁ := branchTwoDomain_sub_pos hg hhₗ huₗ hb_lt hh₀
    have hb₁ : b₁ - b₀ < h₀ := by dsimp [h₁] at hh₁_pos; linarith
    have hlow : (h₀ / 2) * (Real.sqrt (1 + 8 * froudeSq g h₀ u₀) - 1) ≤ h₁ := by
      have hbd : (b₁ - b₀) / h₀ ≤ (3 - Real.sqrt (1 + 8 * froudeSq g h₀ u₀)) / 2 := hh₀.2.1
      have hmul := (div_le_iff₀ hh₀_pos).mp hbd
      dsimp [h₁]; linarith
    have hχ_nonneg : 0 ≤ shadowWaveChi g b₀ b₁ h₀ u₀ h₁ :=
      (shadowWaveChi_nonneg_iff hg (sub_pos.mp hb₀) hh₀_pos hu₀_pos hh₁_pos
        (by dsimp [h₁]; linarith)).mpr hlow
    have hRH := isStationaryShadowWaveRH_of_shadowWaveChi hg hh₁_pos (sub_pos.mp hb₀).ne'
      hχ_nonneg
    have hadm : IsJumpEntropyAdmissible b₀ b₁ ![h₀, u₀] ![h₁, h₀ * u₀ / h₁] := by
      rw [isJumpEntropyAdmissible_iff]
      simp only [Matrix.cons_val_zero]
      dsimp [h₁]; linarith
    have hle_bar : h₁ ≤ branchOneDepth g hₗ uₗ h₀ := by
      rw [jumpRootResid_def, ← branchOneDepth_def] at hr_nonneg
      dsimp [h₁]; linarith
    have hvac : IsPosOneRarefactionVacuum g ![h₁, h₀ * u₀ / h₁] := by
      rw [isPosOneRarefactionVacuum_iff, swEigenvalues_zero, waveSpeed_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨hh₁_pos, by positivity, ?_⟩
      have hbar_cube : (branchOneDepth g hₗ uₗ h₀) ^ 3 = h₀ ^ 2 * u₀ ^ 2 / g := by
        dsimp [u₀]
        rw [branchOneDepth_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have hh₁_cube : h₁ ^ 3 ≤ h₀ ^ 2 * u₀ ^ 2 / g := by
        calc h₁ ^ 3 ≤ (branchOneDepth g hₗ uₗ h₀) ^ 3 := pow_le_pow_left₀ hh₁_pos.le hle_bar 3
          _ = h₀ ^ 2 * u₀ ^ 2 / g := hbar_cube
      have hsq : g * h₁ ≤ (h₀ * u₀ / h₁) ^ 2 := by
        have hmul : g * h₁ ^ 3 ≤ h₀ ^ 2 * u₀ ^ 2 := by
          have := mul_le_mul_of_nonneg_left hh₁_cube hg.le
          have hdiv : g * (h₀ ^ 2 * u₀ ^ 2 / g) = h₀ ^ 2 * u₀ ^ 2 := by field_simp [hg.ne']
          linarith
        rw [div_pow, le_div_iff₀ (sq_pos_of_pos hh₁_pos)]
        linarith [show g * h₁ * h₁ ^ 2 = g * h₁ ^ 3 by ring,
          show (h₀ * u₀) ^ 2 = h₀ ^ 2 * u₀ ^ 2 by ring]
      have hsqrt : Real.sqrt (g * h₁) ≤ h₀ * u₀ / h₁ := by
        have h1 := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at h1
      linarith
    rw [jumpRightVelocity_of_ne_zero _ _ hh₁_pos.ne']
    exact ⟨(isLeftWavePattern_of_Icc hg hhₗ huₗ hh₀_Icc).1, ⟨_, hRH⟩, hadm, Or.inr hvac⟩

/-- Injectivity of the Branch 1 target depth $h_0 \mapsto \bar{h}_1(h_0)$ on
$[\tilde{h}, \underline{h}]$. -/
theorem injOn_branchOneDepth {g hₗ uₗ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) :
    InjOn (branchOneDepth g hₗ uₗ)
      (Icc (leftCriticalDepth g hₗ uₗ) (maxDepthRoot g hₗ uₗ)) :=
  (strictAntiOn_branchOneDepth hg hhₗ huₗ).injOn

end CandidateConnections

/-! ### 2. Global optimality and dam-break solution selection -/

section OptimalTheorem

/-- Reduction of any dam-break connection whose left wave is a non-positive-speed $1$-shock
to either `branchOneDomain` or `branchTwoDomain`, with energy production bounded below by the
corresponding branch value. -/
theorem dam_break_optimal_of_left_S1 {g b₀ b₁ hₗ uₗ : ℝ} {V₀ V₁ : Fin 2 → ℝ}
    (hg : 0 < g) (hb₀ : 0 < b₁ - b₀) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ)
    (hS1 : IsOneShock g ![hₗ, uₗ] V₀ ∧ oneShockSpeed g hₗ uₗ (V₀ 0) ≤ 0)
    (hRH : ∃ χ : ℝ, IsStationaryShadowWaveRH g b₀ b₁ V₀ V₁ χ)
    (hadm : IsJumpEntropyAdmissible b₀ b₁ V₀ V₁)
    (hvac : IsRightVacuumConnection g V₁) :
    (V₀ 0 ∈ branchOneDomain g b₀ b₁ hₗ uₗ ∧
        damEnergyProd g b₀ b₁ hₗ uₗ (V₀ 0) (branchOneDepth g hₗ uₗ (V₀ 0)) ≤
          leftShockEnergyProd g b₀ hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁) ∨
      (V₀ 0 ∈ branchTwoDomain g b₀ b₁ hₗ uₗ ∧
        damEnergyProd g b₀ b₁ hₗ uₗ (V₀ 0) (V₀ 0 - (b₁ - b₀)) ≤
          leftShockEnergyProd g b₀ hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁) := by
  set h₀ := V₀ 0
  set u₀ := oneShockVelocity g hₗ uₗ h₀
  rcases hS1 with ⟨⟨_, hhl_0, hu₀_eq⟩, hspd⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hhl_0 hu₀_eq
  have hh₀_pos : 0 < h₀ := hhₗ.trans hhl_0
  have hV₀_eq : V₀ = ![h₀, u₀] := by
    ext i; fin_cases i
    · rfl
    · exact hu₀_eq
  rcases hRH with ⟨χ, hχ_nonneg, hmass, hmom⟩
  have hq₀_nonneg : 0 ≤ h₀ * u₀ := by
    have h1 : 0 ≤ V₁ 0 * V₁ 1 := by
      rcases hvac with rfl | ⟨h1, h2, _⟩
      · simp
      · exact mul_nonneg h1.le h2.le
    rw [hV₀_eq] at hmass
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hmass
    linarith
  have hu₀_nonneg : 0 ≤ u₀ := nonneg_of_mul_nonneg_right hq₀_nonneg hh₀_pos
  have hh₀_Icc : h₀ ∈ Icc (leftCriticalDepth g hₗ uₗ) (maxDepthRoot g hₗ uₗ) :=
    (shock_admissible_interval_iff hg hhₗ huₗ hhl_0.le).mp ⟨hspd, hu₀_nonneg⟩
  rcases hvac with rfl | ⟨hh₁_pos, hh₁_u_pos, _⟩
  · have hq0 : h₀ * u₀ = 0 := by
      rw [hV₀_eq] at hmass
      simpa using hmass.symm
    have hu0 : u₀ = 0 := (mul_eq_zero.mp hq0).resolve_left hh₀_pos.ne'
    have hpoly0 : maxDepthPoly g hₗ uₗ h₀ = 0 :=
      (oneShockVelocity_eq_zero_iff hg hhₗ huₗ hhl_0.le).mp hu0
    obtain ⟨r, _, hr_uniq⟩ := existsUnique_maxDepthRoot hg hhₗ huₗ
    have heq1 : h₀ = r := hr_uniq h₀ ⟨hhl_0.le, hpoly0⟩
    have heq2 : maxDepthRoot g hₗ uₗ = r :=
      hr_uniq (maxDepthRoot g hₗ uₗ)
        ⟨(maxDepthRoot_gt_left hg hhₗ huₗ).le, maxDepthPoly_maxDepthRoot hg hhₗ huₗ⟩
    have hh₀_eq : h₀ = maxDepthRoot g hₗ uₗ := heq1.trans heq2.symm
    have hsub_le : b₁ - b₀ ≤ h₀ := by
      rw [isJumpEntropyAdmissible_iff] at hadm
      simp only [Matrix.cons_val_zero] at hadm
      linarith
    have hmem1 : h₀ ∈ branchOneDomain g b₀ b₁ hₗ uₗ := by
      refine ⟨hh₀_Icc, ?_⟩
      rw [hh₀_eq, jumpRootResid_maxDepthRoot hg hhₗ huₗ]
      linarith
    left
    refine ⟨hmem1, ?_⟩
    rw [swEnergyFlux_vacuum, hh₀_eq, branchOneDepth_maxDepthRoot hg hhₗ huₗ,
      damEnergyProd_zero_right]
    linarith
  · rw [hV₀_eq] at hmass hmom hadm
    have hV₁_eq : V₁ = ![V₁ 0, h₀ * u₀ / V₁ 0] := by
      ext i; fin_cases i
      · rfl
      · exact eq_div_of_mul_eq hh₁_pos.ne' (by simpa [mul_comm] using hmass)
    have hq₁_pos : 0 < h₀ * u₀ := by
      have : V₁ 0 * V₁ 1 = h₀ * u₀ := by simpa using hmass
      linarith [mul_pos hh₁_pos hh₁_u_pos]
    have hu₀_pos : 0 < u₀ := pos_of_mul_pos_right hq₁_pos hh₀_pos.le
    have hh₁_le : V₁ 0 ≤ h₀ - (b₁ - b₀) := by
      rw [isJumpEntropyAdmissible_iff] at hadm
      simp only [Matrix.cons_val_zero] at hadm
      linarith
    have hb₁ : b₁ - b₀ < h₀ := by linarith
    have hex_pair : b₁ - b₀ ≤ (h₀ / 2) * (3 - Real.sqrt (1 + 8 * froudeSq g h₀ u₀)) ∧
        froudeSq g h₀ u₀ ≤ 1 := by
      refine (exists_admissible_shadowWave_iff hg hb₀ hb₁ hu₀_pos).mp ?_
      refine ⟨V₁ 0, hh₁_pos, χ, hχ_nonneg, ?_, ?_⟩
      · simpa only [← hV₁_eq] using ⟨hχ_nonneg, hmass, hmom⟩
      · simpa only [← hV₁_eq] using hadm
    have hopt := (existsUnique_optimal_right_state hg hb₀ hb₁ hu₀_pos hex_pair.1).2.2.2.2
      (V₁ 0) (V₁ 1) hh₁_pos (by simpa [← hV₁_eq] using hadm)
      ⟨χ, by simpa [← hV₁_eq] using ⟨hχ_nonneg, hmass, hmom⟩⟩
    by_cases hr_le : jumpRootResid g b₀ b₁ hₗ uₗ h₀ ≤ 0
    · left
      refine ⟨⟨hh₀_Icc, hr_le⟩, ?_⟩
      have hres : branchOneDepth g hₗ uₗ h₀ ≤ h₀ - (b₁ - b₀) := by
        rw [jumpRootResid_def, ← branchOneDepth_def] at hr_le; linarith
      have hopt_depth : optimalRightDepth g b₀ b₁ h₀ u₀ = branchOneDepth g hₗ uₗ h₀ := by
        rw [optimalRightDepth_def, ← branchOneDepth_def]
        exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hres)
      have hbr_pos : 0 < branchOneDepth g hₗ uₗ h₀ := by
        rw [branchOneDepth_def]
        exact Real.rpow_pos_of_pos (by positivity) _
      have hVopt : optimalRightState g b₀ b₁ h₀ u₀ =
          ![branchOneDepth g hₗ uₗ h₀, h₀ * u₀ / branchOneDepth g hₗ uₗ h₀] := by
        rw [optimalRightState_def, hopt_depth]
        dsimp only
        rw [jumpRightVelocity_of_ne_zero _ _ hbr_pos.ne']
      have hflux_le : swEnergyFlux g b₁
          ![branchOneDepth g hₗ uₗ h₀, h₀ * u₀ / branchOneDepth g hₗ uₗ h₀] ≤
          swEnergyFlux g b₁ V₁ := by
        have hV₁_pair : ![V₁ 0, V₁ 1] = V₁ := by ext i; fin_cases i <;> rfl
        have hopt1 : swEnergyFlux g b₁ (optimalRightState g b₀ b₁ h₀ u₀) ≤
            swEnergyFlux g b₁ V₁ := hV₁_pair ▸ hopt.1
        rw [← hVopt]
        exact hopt1
      rw [damEnergyProd_of_ne_zero _ _ _ _ _ _ hbr_pos.ne']
      exact add_le_add_right hflux_le _
    · push Not at hr_le
      have hb_le_root : b₁ - b₀ ≤ maxDepthRoot g hₗ uₗ := hb₁.le.trans hh₀_Icc.2
      obtain ⟨hmem_hat, _, _, _⟩ :=
        criticalJumpDepth_mem_branchOneDomain hg hhₗ huₗ hb_le_root
      have hh₀_le_hat : h₀ ≤ criticalJumpDepth g b₀ b₁ hₗ uₗ := by
        by_contra hgt_hat
        push Not at hgt_hat
        have hres_le : jumpRootResid g b₀ b₁ hₗ uₗ h₀ ≤
            jumpRootResid g b₀ b₁ hₗ uₗ (criticalJumpDepth g b₀ b₁ hₗ uₗ) :=
          (strictAntiOn_jumpRootResid hg hhₗ huₗ).antitoneOn hmem_hat.1 hh₀_Icc hgt_hat.le
        linarith [hmem_hat.2]
      have hmem2 : h₀ ∈ branchTwoDomain g b₀ b₁ hₗ uₗ := by
        refine ⟨⟨hh₀_Icc.1, hh₀_le_hat⟩, ?_, hex_pair.2⟩
        have hdiv : (b₁ - b₀) / h₀ ≤ (h₀ / 2) *
            (3 - Real.sqrt (1 + 8 * froudeSq g h₀ u₀)) / h₀ :=
          div_le_div_of_nonneg_right hex_pair.1 hh₀_pos.le
        have hEq : (h₀ / 2) * (3 - Real.sqrt (1 + 8 * froudeSq g h₀ u₀)) / h₀ =
            (3 - Real.sqrt (1 + 8 * froudeSq g h₀ u₀)) / 2 := by
          field_simp [hh₀_pos.ne']
        rwa [← hEq]
      right
      refine ⟨hmem2, ?_⟩
      have hres : ¬ branchOneDepth g hₗ uₗ h₀ ≤ h₀ - (b₁ - b₀) := by
        rw [jumpRootResid_def, ← branchOneDepth_def] at hr_le; linarith
      have hopt_depth : optimalRightDepth g b₀ b₁ h₀ u₀ = h₀ - (b₁ - b₀) := by
        rw [optimalRightDepth_def, ← branchOneDepth_def]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hres h)
      have hsub_pos : 0 < h₀ - (b₁ - b₀) := sub_pos.mpr hb₁
      have hVopt : optimalRightState g b₀ b₁ h₀ u₀ =
          ![h₀ - (b₁ - b₀), h₀ * u₀ / (h₀ - (b₁ - b₀))] := by
        rw [optimalRightState_def, hopt_depth]
        dsimp only
        rw [jumpRightVelocity_of_ne_zero _ _ hsub_pos.ne']
      have hflux_le : swEnergyFlux g b₁ ![h₀ - (b₁ - b₀), h₀ * u₀ / (h₀ - (b₁ - b₀))] ≤
          swEnergyFlux g b₁ V₁ := by
        have hV₁_pair : ![V₁ 0, V₁ 1] = V₁ := by ext i; fin_cases i <;> rfl
        have hopt1 : swEnergyFlux g b₁ (optimalRightState g b₀ b₁ h₀ u₀) ≤
            swEnergyFlux g b₁ V₁ := hV₁_pair ▸ hopt.1
        rw [← hVopt]
        exact hopt1
      rw [damEnergyProd_of_ne_zero _ _ _ _ _ _ hsub_pos.ne']
      exact add_le_add_right hflux_le _

/-- Piecewise optimal selector theorem: given a minimizer $h_m \in \text{branchOneDomain}$
attaining $M_1$ and (when $\mathcal{M}_2$ is nonempty) a minimizer $h_n \in \mathcal{M}_2$
attaining $M_2$, the connection $(h_n, h_n - [b])$ when $\mathcal{M}_2.\mathrm{Nonempty}$ and
$M_2 < M_1$, and $(h_m, \bar{h}_1(h_m))$ otherwise, forms an admissible dam-break connection whose
energy production is minimal among all supercritical dam-break connections. -/
theorem dam_break_optimal_selector {g b₀ b₁ hₗ uₗ : ℝ}
    (hg : 0 < g) (hb₀ : 0 < b₁ - b₀) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ)
    (hsup : Real.sqrt (g * hₗ) ≤ uₗ) (hb_le : b₁ - b₀ ≤ maxDepthRoot g hₗ uₗ)
    {hₘ : ℝ} (hm_mem : hₘ ∈ branchOneDomain g b₀ b₁ hₗ uₗ)
    (hm_min : IsMinOn (fun h₀ ↦ damEnergyProd g b₀ b₁ hₗ uₗ h₀ (branchOneDepth g hₗ uₗ h₀))
      (branchOneDomain g b₀ b₁ hₗ uₗ) hₘ)
    {hₙ : ℝ}
    (hn_spec : (branchTwoDomain g b₀ b₁ hₗ uₗ).Nonempty →
      hₙ ∈ branchTwoDomain g b₀ b₁ hₗ uₗ ∧
        IsMinOn (fun h₀ ↦ damEnergyProd g b₀ b₁ hₗ uₗ h₀ (h₀ - (b₁ - b₀)))
          (branchTwoDomain g b₀ b₁ hₗ uₗ) hₙ) :
    let M₁ := damEnergyProd g b₀ b₁ hₗ uₗ hₘ (branchOneDepth g hₗ uₗ hₘ)
    let M₂ := damEnergyProd g b₀ b₁ hₗ uₗ hₙ (hₙ - (b₁ - b₀))
    ((branchTwoDomain g b₀ b₁ hₗ uₗ).Nonempty ∧ M₂ < M₁ →
      let h₁ := hₙ - (b₁ - b₀)
      let u₀ := oneShockVelocity g hₗ uₗ hₙ
      IsDamConnection g b₀ b₁ ![hₗ, uₗ] ![hₙ, u₀] ![h₁, jumpRightVelocity hₙ u₀ h₁] ∧
        (∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀' V₁' →
          damEnergyProd g b₀ b₁ hₗ uₗ hₙ h₁ ≤
            leftShockEnergyProd g b₀ hₗ uₗ (V₀' 0) + swEnergyFlux g b₁ V₁')) ∧
    (¬ ((branchTwoDomain g b₀ b₁ hₗ uₗ).Nonempty ∧ M₂ < M₁) →
      let h₁ := branchOneDepth g hₗ uₗ hₘ
      let u₀ := oneShockVelocity g hₗ uₗ hₘ
      IsDamConnection g b₀ b₁ ![hₗ, uₗ] ![hₘ, u₀] ![h₁, jumpRightVelocity hₘ u₀ h₁] ∧
        (∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀' V₁' →
          damEnergyProd g b₀ b₁ hₗ uₗ hₘ h₁ ≤
            leftShockEnergyProd g b₀ hₗ uₗ (V₀' 0) + swEnergyFlux g b₁ V₁')) := by
  intro M₁ M₂
  constructor
  · rintro ⟨hne2, hM2_lt⟩
    obtain ⟨hn_mem, hn_min⟩ := hn_spec hne2
    have hr_nonneg : 0 ≤ jumpRootResid g b₀ b₁ hₗ uₗ hₙ := by
      by_contra hneg
      push Not at hneg
      rcases le_or_gt 0 (jumpRootResid g b₀ b₁ hₗ uₗ (leftCriticalDepth g hₗ uₗ))
          with htilde | htilde
      · exact absurd (jumpRootResid_nonneg_of_mem_branchTwoDomain hg hhₗ huₗ hb_le htilde hn_mem)
          hneg.not_ge
      · have hhat_eq : criticalJumpDepth g b₀ b₁ hₗ uₗ = leftCriticalDepth g hₗ uₗ :=
          (criticalJumpDepth_mem_branchOneDomain hg hhₗ huₗ hb_le).2.2.1 htilde.le
        have hn_eq : hₙ = leftCriticalDepth g hₗ uₗ :=
          le_antisymm (hn_mem.1.2.trans hhat_eq.le) hn_mem.1.1
        have htilde_mem : leftCriticalDepth g hₗ uₗ ∈ branchOneDomain g b₀ b₁ hₗ uₗ :=
          ⟨⟨le_rfl, (leftCriticalDepth_lt_maxDepthRoot hg hhₗ huₗ).le⟩, htilde.le⟩
        have hle_M1 : M₁ ≤ damEnergyProd g b₀ b₁ hₗ uₗ (leftCriticalDepth g hₗ uₗ)
            (branchOneDepth g hₗ uₗ (leftCriticalDepth g hₗ uₗ)) := hm_min htilde_mem
        have hge_E1 : damEnergyProd g b₀ b₁ hₗ uₗ (leftCriticalDepth g hₗ uₗ)
              (branchOneDepth g hₗ uₗ (leftCriticalDepth g hₗ uₗ)) ≤
            damEnergyProd g b₀ b₁ hₗ uₗ (leftCriticalDepth g hₗ uₗ)
              (leftCriticalDepth g hₗ uₗ - (b₁ - b₀)) :=
          damEnergyProd_branchTwo_ge_branchOne_of_nonpos hg hb₀ hhₗ huₗ htilde_mem
            (hn_eq ▸ hn_mem)
        have hlt_M1 : M₂ < M₁ := hM2_lt
        dsimp [M₂] at hlt_M1
        rw [hn_eq] at hlt_M1
        linarith
    refine ⟨damConnection_of_branchTwo hg hb₀ hhₗ huₗ hb_le hn_mem hr_nonneg,
      fun V₀' V₁' hconn' ↦ ?_⟩
    have hS1' := dam_connection_supercritical_left_S1 hg hhₗ (by simpa using hsup)
      (sub_pos.mp hb₀) hconn'
    rcases dam_break_optimal_of_left_S1 hg hb₀ hhₗ huₗ ⟨hS1'.1, hS1'.2.1⟩
        hconn'.2.1 hconn'.2.2.1 hconn'.2.2.2 with ⟨hmem1, hle1⟩ | ⟨hmem2, hle2⟩
    · exact hM2_lt.le.trans ((hm_min hmem1).trans hle1)
    · exact (hn_min hmem2).trans hle2
  · intro hnot
    refine ⟨damConnection_of_branchOne hg hb₀ hhₗ huₗ hm_mem, fun V₀' V₁' hconn' ↦ ?_⟩
    have hS1' := dam_connection_supercritical_left_S1 hg hhₗ (by simpa using hsup)
      (sub_pos.mp hb₀) hconn'
    rcases dam_break_optimal_of_left_S1 hg hb₀ hhₗ huₗ ⟨hS1'.1, hS1'.2.1⟩
        hconn'.2.1 hconn'.2.2.1 hconn'.2.2.2 with ⟨hmem1, hle1⟩ | ⟨hmem2, hle2⟩
    · exact (hm_min hmem1).trans hle1
    · obtain ⟨_, hn_min⟩ := hn_spec ⟨V₀' 0, hmem2⟩
      have hM1_le_M2 : M₁ ≤ M₂ := not_lt.mp fun hlt ↦ hnot ⟨⟨V₀' 0, hmem2⟩, hlt⟩
      exact hM1_le_M2.trans ((hn_min hmem2).trans hle2)

/-- Existence of an optimal dam-break connection minimizing total energy production over all
admissible dam-break connections under supercritical inflow $\sqrt{g h_l} \le u_l$ and
$[b] \le \underline{h}$. -/
theorem dam_break_optimal_connection {g b₀ b₁ hₗ uₗ : ℝ}
    (hg : 0 < g) (hb₀ : 0 < b₁ - b₀) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ)
    (hsup : Real.sqrt (g * hₗ) ≤ uₗ) (hb_le : b₁ - b₀ ≤ maxDepthRoot g hₗ uₗ) :
    ∃ hₘ ∈ branchOneDomain g b₀ b₁ hₗ uₗ,
      IsMinOn (fun h₀ ↦ damEnergyProd g b₀ b₁ hₗ uₗ h₀ (branchOneDepth g hₗ uₗ h₀))
        (branchOneDomain g b₀ b₁ hₗ uₗ) hₘ ∧
      ∃ hₙ : ℝ,
        ((branchTwoDomain g b₀ b₁ hₗ uₗ).Nonempty →
          hₙ ∈ branchTwoDomain g b₀ b₁ hₗ uₗ ∧
            IsMinOn (fun h₀ ↦ damEnergyProd g b₀ b₁ hₗ uₗ h₀ (h₀ - (b₁ - b₀)))
              (branchTwoDomain g b₀ b₁ hₗ uₗ) hₙ) ∧
        let M₁ := damEnergyProd g b₀ b₁ hₗ uₗ hₘ (branchOneDepth g hₗ uₗ hₘ)
        let M₂ := damEnergyProd g b₀ b₁ hₗ uₗ hₙ (hₙ - (b₁ - b₀))
        ((branchTwoDomain g b₀ b₁ hₗ uₗ).Nonempty ∧ M₂ < M₁ →
          let h₁ := hₙ - (b₁ - b₀)
          let u₀ := oneShockVelocity g hₗ uₗ hₙ
          IsDamConnection g b₀ b₁ ![hₗ, uₗ] ![hₙ, u₀] ![h₁, jumpRightVelocity hₙ u₀ h₁] ∧
            (∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀' V₁' →
              damEnergyProd g b₀ b₁ hₗ uₗ hₙ h₁ ≤
                leftShockEnergyProd g b₀ hₗ uₗ (V₀' 0) + swEnergyFlux g b₁ V₁')) ∧
        (¬ ((branchTwoDomain g b₀ b₁ hₗ uₗ).Nonempty ∧ M₂ < M₁) →
          let h₁ := branchOneDepth g hₗ uₗ hₘ
          let u₀ := oneShockVelocity g hₗ uₗ hₘ
          IsDamConnection g b₀ b₁ ![hₗ, uₗ] ![hₘ, u₀] ![h₁, jumpRightVelocity hₘ u₀ h₁] ∧
            (∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀' V₁' →
              damEnergyProd g b₀ b₁ hₗ uₗ hₘ h₁ ≤
                leftShockEnergyProd g b₀ hₗ uₗ (V₀' 0) + swEnergyFlux g b₁ V₁')) := by
  classical
  obtain ⟨hₘ, hm_mem, hm_min⟩ := exists_branchOne_minimizer (b₀ := b₀) (b₁ := b₁) hg hhₗ huₗ hb_le
  refine ⟨hₘ, hm_mem, hm_min, ?_⟩
  by_cases hne : (branchTwoDomain g b₀ b₁ hₗ uₗ).Nonempty
  · obtain ⟨hₙ, hn_mem, hn_min⟩ :=
      exists_branchTwo_minimizer (b₀ := b₀) (b₁ := b₁) hg hhₗ huₗ hb_le hne
    refine ⟨hₙ, fun _ ↦ ⟨hn_mem, hn_min⟩, ?_⟩
    exact dam_break_optimal_selector hg hb₀ hhₗ huₗ hsup hb_le hm_mem hm_min
      (fun _ ↦ ⟨hn_mem, hn_min⟩)
  · refine ⟨hₘ, fun hne' ↦ False.elim (hne hne'), ?_⟩
    exact dam_break_optimal_selector hg hb₀ hhₗ huₗ hsup hb_le hm_mem hm_min
      (fun hne' ↦ False.elim (hne hne'))

/-- Static boundary case $[b] = \underline{h}$: `branchOneDomain` reduces to the singleton
$\{\underline{h}\}$, so any Branch 1 minimizer satisfies $h_m = \underline{h}$,
$u_0(h_m) = 0$, $h_1 = 0$, and $(h_1, u_1) = (0, 0)$ (zero overtopping discharge). -/
theorem dam_break_optimal_static_of_eq {g b₀ b₁ hₗ uₗ hₘ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) (hb_eq : b₁ - b₀ = maxDepthRoot g hₗ uₗ)
    (hm_mem : hₘ ∈ branchOneDomain g b₀ b₁ hₗ uₗ) :
    hₘ = maxDepthRoot g hₗ uₗ ∧
      oneShockVelocity g hₗ uₗ hₘ = 0 ∧
      branchOneDepth g hₗ uₗ hₘ = 0 := by
  have hr : jumpRootResid g b₀ b₁ hₗ uₗ hₘ ≤ 0 := hm_mem.2
  have hle : hₘ ≤ maxDepthRoot g hₗ uₗ := hm_mem.1.2
  have h0_le : 0 ≤ branchOneDepth g hₗ uₗ hₘ := by
    rw [branchOneDepth_def]
    exact Real.rpow_nonneg (by positivity) _
  rw [jumpRootResid_def, ← branchOneDepth_def, hb_eq] at hr
  have hm_eq : hₘ = maxDepthRoot g hₗ uₗ := by linarith
  refine ⟨hm_eq, ?_, ?_⟩
  · rw [hm_eq]; exact oneShockVelocity_maxDepthRoot hg hhₗ huₗ
  · rw [hm_eq]; exact branchOneDepth_maxDepthRoot hg hhₗ huₗ

/-- Boundary comparison at $h_n = \hat{h}$ when $r(\tilde{h}) > 0$: since $r(\hat{h}) = 0$
gives $\hat{h} - [b] = \bar{h}_1(\hat{h})$, we have $M_2 = E(\hat{h}, \bar{h}_1(\hat{h})) \ge M_1$,
so Branch 1 remains selected. -/
theorem dam_break_optimal_branchTwo_boundary_ge {g b₀ b₁ hₗ uₗ hₘ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) (hb_le : b₁ - b₀ ≤ maxDepthRoot g hₗ uₗ)
    (hr_pos : 0 < jumpRootResid g b₀ b₁ hₗ uₗ (leftCriticalDepth g hₗ uₗ))
    (hm_min : IsMinOn (fun h₀ ↦ damEnergyProd g b₀ b₁ hₗ uₗ h₀ (branchOneDepth g hₗ uₗ h₀))
      (branchOneDomain g b₀ b₁ hₗ uₗ) hₘ) :
    damEnergyProd g b₀ b₁ hₗ uₗ hₘ (branchOneDepth g hₗ uₗ hₘ) ≤
      damEnergyProd g b₀ b₁ hₗ uₗ (criticalJumpDepth g b₀ b₁ hₗ uₗ)
        (criticalJumpDepth g b₀ b₁ hₗ uₗ - (b₁ - b₀)) := by
  obtain ⟨hmem_hat, _, _, hhat⟩ := criticalJumpDepth_mem_branchOneDomain hg hhₗ huₗ hb_le
  have hhat_zero : jumpRootResid g b₀ b₁ hₗ uₗ (criticalJumpDepth g b₀ b₁ hₗ uₗ) = 0 :=
    (hhat hr_pos).2
  have hh1_eq : criticalJumpDepth g b₀ b₁ hₗ uₗ - (b₁ - b₀) =
      branchOneDepth g hₗ uₗ (criticalJumpDepth g b₀ b₁ hₗ uₗ) := by
    rw [jumpRootResid_def, ← branchOneDepth_def] at hhat_zero
    linarith
  rw [hh1_eq]
  exact hm_min hmem_hat

end OptimalTheorem

/-! ### 3. Non-overtopping criterion (Corollary 5.1) -/

section NoOvertoppingCorollary

/-- Unconditional no-overtopping theorem: whenever $g > 0$, $h_l > 0$, $u_l > 0$, and
$\underline{h} < b_1 - b_0$ (which forces $b_0 < b_1$ since $h_l < \underline{h}$), no admissible
dam-break connection from $(h_l, u_l)$ to vacuum exists (regardless of whether the left inflow is
supercritical or subcritical). -/
theorem not_dam_connection_of_maxDepthRoot_lt {g b₀ b₁ hₗ uₗ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ)
    (hlt : maxDepthRoot g hₗ uₗ < b₁ - b₀) :
    ¬ ∃ V₀ V₁ : Fin 2 → ℝ, IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀ V₁ := by
  rintro ⟨V₀, V₁, hleft, hRH, hadm, hvac⟩
  have hV₁_nonneg : 0 ≤ V₁ 0 := by
    rcases hvac with rfl | ⟨h1, _, _⟩
    · simp
    · exact h1.le
  have hV₀_ge : b₁ - b₀ ≤ V₀ 0 := by
    rw [isJumpEntropyAdmissible_iff] at hadm
    linarith
  have hV₀_gt_root : maxDepthRoot g hₗ uₗ < V₀ 0 := hlt.trans_le hV₀_ge
  have hV₀_gt_left : hₗ < V₀ 0 := (maxDepthRoot_gt_left hg hhₗ huₗ).trans hV₀_gt_root
  have hq₁_nonneg : 0 ≤ V₁ 0 * V₁ 1 := by
    rcases hvac with rfl | ⟨h1, h2, _⟩
    · simp
    · exact mul_nonneg h1.le h2.le
  rw [isLeftWavePattern_iff] at hleft
  rcases hleft with rfl | hS1 | hS2 | hR1 | hR2 | hSR | hRR | hSS | hRS
  · simp only [Matrix.cons_val_zero] at hV₀_gt_left
    exact lt_irrefl _ hV₀_gt_left
  · rcases hS1 with ⟨⟨_, _, hu₀_eq⟩, _⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hu₀_eq
    have hpoly_pos : 0 < maxDepthPoly g hₗ uₗ (V₀ 0) := by
      by_contra hle
      push Not at hle
      have h1 := ((maxDepthPoly_le_zero_iff hg hhₗ huₗ).2.2 (V₀ 0) hV₀_gt_left.le).mp hle
      linarith
    have hu₀_neg : V₀ 1 < 0 := by
      rw [hu₀_eq]
      by_contra hle
      push Not at hle
      have h1 := (zero_le_oneShockVelocity_iff hg hhₗ huₗ hV₀_gt_left.le).mp hle
      linarith
    have hV₀_pos : 0 < V₀ 0 := hhₗ.trans hV₀_gt_left
    have hq₀_neg : V₀ 0 * V₀ 1 < 0 := mul_neg_of_pos_of_neg hV₀_pos hu₀_neg
    rcases hRH with ⟨_, _, hmass, _⟩
    linarith
  · rcases hS2 with ⟨⟨_, hhl_0, _⟩, hspd⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hhl_0 hspd
    linarith [twoShockSpeed_pos hg hhₗ (hhₗ.trans hV₀_gt_left) huₗ.le]
  · rcases hR1 with ⟨⟨_, hlt_l, _⟩, _⟩
    simp only [Matrix.cons_val_zero] at hlt_l
    linarith
  · rcases hR2 with ⟨⟨_, hh, hu₀⟩, hchar₂⟩
    rw [twoRarefactionVelocity_def] at hu₀
    rw [swEigenvalues_one, waveSpeed_def] at hchar₂
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hh hu₀
    have hh₀ : 0 < V₀ 0 := hhₗ.trans hh
    have hsqrt_lt : Real.sqrt (g * hₗ) < Real.sqrt (g * V₀ 0) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have hsqrt_nonneg : 0 ≤ Real.sqrt (g * V₀ 0) := Real.sqrt_nonneg _
    linarith
  · exact dam_connection_not_S1R2 hg hSR hRH hvac
  · rcases hRR with ⟨Vm, ⟨hhm_pos, hhm_lt_l, hum⟩, _, ⟨_, hhm_lt_0, hu₀⟩, hchar₂, _⟩
    rw [oneRarefactionVelocity_def] at hum
    rw [twoRarefactionVelocity_def] at hu₀
    rw [swEigenvalues_one, waveSpeed_def] at hchar₂
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hhm_lt_l hum
    have hh₀ : 0 < V₀ 0 := hhm_pos.trans hhm_lt_0
    have hlt₁ : Real.sqrt (g * Vm 0) < Real.sqrt (g * hₗ) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have hlt₂ : Real.sqrt (g * Vm 0) < Real.sqrt (g * V₀ 0) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have hsqrt_nonneg : 0 ≤ Real.sqrt (g * V₀ 0) := Real.sqrt_nonneg _
    linarith
  · exact dam_connection_not_S1S2 hg hSS hRH hvac
  · exact not_isNonposOneRarefactionTwoShock hg huₗ.le hRS

end NoOvertoppingCorollary

/-! ### 4. Concrete non-vacuity and counterexample witnesses -/

section Witnesses

/-- Joint non-vacuity witness showing that the standing hypotheses of the optimal dam-break
theorem hold on concrete positive data `(g, b₀, b₁, hₗ, uₗ) = (1, 1, 2, 1, 2)` with BOTH
`branchOneDomain` and `branchTwoDomain` nonempty and `jumpRootResid` strictly positive at
$\tilde{h}$. -/
theorem nonvacuity_branchOne_and_branchTwo :
    let g : ℝ := 1
    let b₀ : ℝ := 1
    let b₁ : ℝ := 2
    let hₗ : ℝ := 1
    let uₗ : ℝ := 2
    0 < g ∧ 0 < b₀ ∧ b₀ < b₁ ∧ 0 < hₗ ∧ 0 < uₗ ∧
      Real.sqrt (g * hₗ) ≤ uₗ ∧ b₁ - b₀ ≤ maxDepthRoot g hₗ uₗ ∧
      0 < jumpRootResid g b₀ b₁ hₗ uₗ (leftCriticalDepth g hₗ uₗ) ∧
      (branchOneDomain g b₀ b₁ hₗ uₗ).Nonempty ∧
      leftCriticalDepth g hₗ uₗ ∈ branchTwoDomain g b₀ b₁ hₗ uₗ := by
  dsimp only
  have hpoly_neg : maxDepthPoly 1 1 2 (3 : ℝ) ≤ 0 := by
    rw [maxDepthPoly_def]; norm_num
  have hroot_ge : (3 : ℝ) ≤ maxDepthRoot 1 1 2 :=
    ((maxDepthPoly_le_zero_iff (by norm_num) (by norm_num) (by norm_num)).2.2
      (3) (by norm_num)).mp hpoly_neg
  have hb_le : (2 : ℝ) - 1 ≤ maxDepthRoot 1 1 2 := by linarith
  have hz : froudeSq 1 1 2 = 4 := by rw [froudeSq_def]; norm_num
  have htilde_eq : leftCriticalDepth 1 1 2 = (Real.sqrt 33 - 1) / 2 := by
    rw [leftCriticalDepth_def, hz]
    dsimp only
    split_ifs with h
    · norm_num; ring
    · norm_num at h
  have hsqrt33_sq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hsqrt33_lo : (47 / 20 : ℝ) < (Real.sqrt 33 - 1) / 2 := by
    have h1 : (57 / 10 : ℝ) < Real.sqrt 33 := by
      calc (57 / 10 : ℝ) = Real.sqrt ((57 / 10) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 33 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hsqrt33_hi : (Real.sqrt 33 - 1) / 2 < (19 / 8 : ℝ) := by
    have h1 : Real.sqrt 33 < 23 / 4 := by
      calc Real.sqrt 33 < Real.sqrt ((23 / 4) ^ 2) :=
            Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 23 / 4 := Real.sqrt_sq (by norm_num)
    linarith
  set htilde := leftCriticalDepth 1 1 2
  have htilde_lo : (47 / 20 : ℝ) < htilde := by rw [htilde_eq]; exact hsqrt33_lo
  have htilde_hi : htilde < (19 / 8 : ℝ) := by rw [htilde_eq]; exact hsqrt33_hi
  have htilde_quad : htilde ^ 2 + htilde = 8 := by
    rw [htilde_eq]
    nlinarith [hsqrt33_sq]
  have hspd0 : oneShockSpeed 1 1 2 htilde = 0 :=
    (oneShockSpeed_leftCriticalDepth (by norm_num) (by norm_num) (by norm_num)).2
      (by rw [hz]; norm_num)
  have hu0_eq : oneShockVelocity 1 1 2 htilde =
      Real.sqrt (1 / 2 * (1 / htilde + 1)) := by
    have h1 : 1 * (htilde + 1) * htilde / (2 * 1) =
        1 / 2 * (1 / htilde + 1) * htilde ^ 2 := by
      field_simp [htilde_lo.ne']
      ring
    have hS : Real.sqrt (1 * (htilde + 1) * htilde / (2 * 1)) =
        Real.sqrt (1 / 2 * (1 / htilde + 1)) * htilde := by
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
    have hspd_eq : 2 = Real.sqrt (1 / 2 * (1 / htilde + 1)) * htilde := by
      rw [oneShockSpeed_def] at hspd0
      linarith
    rw [oneShockVelocity_def]
    linarith
  have hq_sq : htilde ^ 2 * oneShockVelocity 1 1 2 htilde ^ 2 / 1 = 4 := by
    rw [hu0_eq, Real.sq_sqrt (by positivity)]
    have h1 : htilde ^ 2 * (1 / 2 * (1 / htilde + 1)) = (htilde ^ 2 + htilde) / 2 := by
      field_simp [htilde_lo.ne']
      ring
    linarith
  have hr_pos : 0 < jumpRootResid 1 1 2 1 2 htilde := by
    rw [jumpRootResid_def, hq_sq]
    have hlt_pow : (htilde - 1) ^ 3 < ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
      have h4_eq : ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      have h11 : htilde - 1 < 11 / 8 := by linarith
      have hpow : (htilde - 1) ^ 3 < (11 / 8 : ℝ) ^ 3 := by
        nlinarith [sq_nonneg (htilde - 1), htilde_lo]
      linarith
    have hlt : htilde - 1 < (4 : ℝ) ^ ((1 : ℝ) / 3) := by
      by_contra hle
      push Not at hle
      have : ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 ≤ (htilde - 1) ^ 3 :=
        pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle 3
      linarith
    linarith
  obtain ⟨hmem_hat, _, _, _⟩ :=
    criticalJumpDepth_mem_branchOneDomain (b₀ := 1) (b₁ := 2)
      (by norm_num) (by norm_num) (by norm_num) hb_le
  have hy_eq : froudeSq 1 htilde (oneShockVelocity 1 1 2 htilde) = 4 / htilde ^ 3 := by
    rw [froudeSq_def]
    have h1 : oneShockVelocity 1 1 2 htilde ^ 2 * htilde ^ 2 = 4 := by linarith
    field_simp [htilde_lo.ne']
    linarith
  have hht3_gt : (12 : ℝ) < htilde ^ 3 := by
    have h1 : (47 / 20 : ℝ) ^ 3 < htilde ^ 3 := by nlinarith [htilde_lo, sq_nonneg htilde]
    linarith
  have hy_le : froudeSq 1 htilde (oneShockVelocity 1 1 2 htilde) ≤ 1 := by
    rw [hy_eq]
    rw [div_le_one (by positivity)]
    linarith
  have hbd_le : (2 - 1 : ℝ) / htilde ≤
      (3 - Real.sqrt (1 + 8 * froudeSq 1 htilde (oneShockVelocity 1 1 2 htilde))) / 2 := by
    rw [hy_eq]
    have hht_pos : 0 < htilde := by linarith
    have hrad_lt : 1 + 8 * (4 / htilde ^ 3) < (3 - 2 / htilde) ^ 2 := by
      have hdiv_lt : 4 / htilde ^ 3 < 4 / 12 :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hht3_gt
      have hdiv2 : 2 / htilde < 40 / 47 := by
        rw [div_lt_div_iff₀ hht_pos (by norm_num)]
        linarith
      nlinarith [sq_nonneg (3 - 2 / htilde - (3 - 40 / 47))]
    have hsqrt_lt : Real.sqrt (1 + 8 * (4 / htilde ^ 3)) ≤ 3 - 2 / htilde := by
      calc Real.sqrt (1 + 8 * (4 / htilde ^ 3)) ≤ Real.sqrt ((3 - 2 / htilde) ^ 2) :=
            Real.sqrt_le_sqrt hrad_lt.le
        _ = 3 - 2 / htilde := Real.sqrt_sq (by
            have : 2 / htilde < 40 / 47 := by
              rw [div_lt_div_iff₀ hht_pos (by norm_num)]; linarith
            linarith)
    have hbd_eq : (2 - 1 : ℝ) / htilde = (3 - (3 - 2 / htilde)) / 2 := by ring
    linarith
  have hmem2 : htilde ∈ branchTwoDomain 1 1 2 1 2 :=
    ⟨⟨le_rfl, hmem_hat.1.1⟩, hbd_le, hy_le⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hb_le,
    hr_pos, (branchOneDomain_nonempty_iff (by norm_num) (by norm_num) (by norm_num)).mpr hb_le,
    hmem2⟩

/-- Non-vacuity witness for the no-overtopping criterion: on
`(g, b₀, b₁, hₗ, uₗ) = (1, 1, 4, 1, 1)`, $\underline{h} < 3 = b_1 - b_0$ and no dam-break
connection exists. -/
theorem nonvacuity_corollary_no_overtopping :
    let g : ℝ := 1
    let b₀ : ℝ := 1
    let b₁ : ℝ := 4
    let hₗ : ℝ := 1
    let uₗ : ℝ := 1
    0 < g ∧ 0 < b₀ ∧ b₀ < b₁ ∧ 0 < hₗ ∧ 0 < uₗ ∧
      maxDepthRoot g hₗ uₗ < b₁ - b₀ ∧
      ¬ ∃ V₀ V₁ : Fin 2 → ℝ, IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀ V₁ := by
  dsimp only
  have hroot_lt : maxDepthRoot 1 1 1 < (4 - 1 : ℝ) := by
    by_contra hle
    push Not at hle
    have hle' : (3 : ℝ) ≤ maxDepthRoot 1 1 1 := by linarith
    have hpoly : maxDepthPoly 1 1 1 3 ≤ 0 :=
      ((maxDepthPoly_le_zero_iff (by norm_num) (by norm_num) (by norm_num)).2.2
        3 (by norm_num)).mpr hle'
    rw [maxDepthPoly_def] at hpoly
    norm_num at hpoly
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hroot_lt,
    not_dam_connection_of_maxDepthRoot_lt (by norm_num) (by norm_num) (by norm_num) hroot_lt⟩

private lemma test_root_eight : maxDepthRoot 1 1 (21 / 4) = 8 := by
  obtain ⟨r, _, hr_uniq⟩ :=
    existsUnique_maxDepthRoot (g := 1) (hₗ := 1) (uₗ := 21 / 4) (by norm_num) (by norm_num)
      (by norm_num)
  have h8 : maxDepthPoly 1 1 (21 / 4) 8 = 0 := by rw [maxDepthPoly_def]; norm_num
  have hr8 : (8 : ℝ) = r := hr_uniq 8 ⟨by norm_num, h8⟩
  have hrr : maxDepthRoot 1 1 (21 / 4) = r :=
    hr_uniq (maxDepthRoot 1 1 (21 / 4))
      ⟨(maxDepthRoot_gt_left (by norm_num) (by norm_num) (by norm_num)).le,
        maxDepthPoly_maxDepthRoot (by norm_num) (by norm_num) (by norm_num)⟩
  linarith

private lemma test_kernel_bounds {ξ : ℝ} (h1 : (79 / 10 : ℝ) ≤ ξ) (h2 : ξ ≤ 8) :
    (3 / 4 : ℝ) ≤ Real.sqrt ((1 : ℝ) / 2 * (1 / ξ + 1)) ∧
      Real.sqrt ((1 : ℝ) / 2 * (1 / ξ + 1)) ≤ (4 / 5 : ℝ) := by
  have hinv_lo : (1 / 8 : ℝ) ≤ 1 / ξ := one_div_le_one_div_of_le (by linarith) h2
  have hinv_hi : 1 / ξ ≤ (10 / 79 : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hsq_lo : (3 / 4 : ℝ) ^ 2 ≤ (1 : ℝ) / 2 * (1 / ξ + 1) := by linarith
  have hsq_hi : (1 : ℝ) / 2 * (1 / ξ + 1) ≤ (4 / 5 : ℝ) ^ 2 := by linarith
  refine ⟨?_, ?_⟩
  · calc (3 / 4 : ℝ) = Real.sqrt ((3 / 4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt ((1 : ℝ) / 2 * (1 / ξ + 1)) := Real.sqrt_le_sqrt hsq_lo
  · calc Real.sqrt ((1 : ℝ) / 2 * (1 / ξ + 1)) ≤ Real.sqrt ((4 / 5 : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt hsq_hi
      _ = 4 / 5 := Real.sqrt_sq (by norm_num)

private lemma test_shockDiffDeriv_pos {ξ : ℝ} (h1 : (1 : ℝ) < ξ)
    (hc_nonpos : oneShockSpeed 1 1 (21 / 4) ξ ≤ 0) :
    let K := Real.sqrt ((1 : ℝ) / 2 * (1 / ξ + 1));
    let u₀ := oneShockVelocity 1 1 (21 / 4) ξ;
    let u₀' := -(1 : ℝ) * (2 * ξ ^ 2 + ξ * 1 + 1 ^ 2) / (4 * K * ξ ^ 2 * 1);
    0 < u₀ ^ 2 / 2 + ξ * (u₀ * u₀' + 1) + 1 := by
  intro K u₀ u₀'
  have hξ_pos : 0 < ξ := by linarith
  have hrad : 0 < (1 : ℝ) / 2 * (1 / ξ + 1) := by positivity
  have hK_pos : 0 < K := Real.sqrt_pos.mpr hrad
  have hK1 : Real.sqrt ((1 : ℝ) / 2 * (1 / ξ + 1 / 1)) = K := by dsimp [K]; rw [div_one]
  have hS : Real.sqrt (1 * (ξ + 1) * ξ / (2 * 1)) = K * ξ := by
    have h1eq : (1 : ℝ) * (ξ + 1) * ξ / (2 * 1) = (1 : ℝ) / 2 * (1 / ξ + 1) * ξ ^ 2 := by
      field_simp [hξ_pos.ne']
      ring
    rw [h1eq, Real.sqrt_mul hrad.le, Real.sqrt_sq hξ_pos.le]
  have hu₀_eq : u₀ = oneShockSpeed 1 1 (21 / 4) ξ + K * 1 := by
    dsimp [u₀]
    rw [oneShockVelocity_def, oneShockSpeed_def, hS, hK1]
    ring
  have hid : ξ * (u₀ * u₀' + 1) =
      (-oneShockSpeed 1 1 (21 / 4) ξ) *
          ((1 : ℝ) * (2 * ξ ^ 2 + ξ * 1 + 1 ^ 2) / (4 * K * ξ * 1)) +
        (1 : ℝ) * (ξ - 1) * (2 * ξ + 1) / (4 * ξ) := by
    rw [hu₀_eq]
    dsimp [u₀']
    field_simp [hξ_pos.ne', hK_pos.ne']
    ring
  have hterm1 : 0 ≤ (-oneShockSpeed 1 1 (21 / 4) ξ) *
      ((1 : ℝ) * (2 * ξ ^ 2 + ξ * 1 + 1 ^ 2) / (4 * K * ξ * 1)) :=
    mul_nonneg (neg_nonneg.mpr hc_nonpos) (by positivity)
  have hterm2 : 0 < (1 : ℝ) * (ξ - 1) * (2 * ξ + 1) / (4 * ξ) := by
    have hsub : 0 < ξ - 1 := sub_pos.mpr h1
    positivity
  have hmid : 0 < ξ * (u₀ * u₀' + 1) := by linarith
  have hsq : 0 ≤ u₀ ^ 2 / 2 := by positivity
  linarith

private lemma test_deriv_bounds {ξ : ℝ} (h1 : (79 / 10 : ℝ) ≤ ξ) (h2 : ξ ≤ 8) :
    let K := Real.sqrt ((1 : ℝ) / 2 * (1 / ξ + 1));
    let c₁ := oneShockSpeed 1 1 (21 / 4) ξ;
    let c₁' := -(1 : ℝ) * (2 * ξ + 1) / (4 * K * ξ * 1);
    let d := swEnergy 1 1 ![ξ, oneShockVelocity 1 1 (21 / 4) ξ] - swEnergy 1 1 ![1, 21 / 4];
    let u₀ := oneShockVelocity 1 1 (21 / 4) ξ;
    let u₀' := -(1 : ℝ) * (2 * ξ ^ 2 + ξ * 1 + 1 ^ 2) / (4 * K * ξ ^ 2 * 1);
    let d' := u₀ ^ 2 / 2 + ξ * (u₀ * u₀' + 1) + 1;
    -c₁' * d - c₁ * d' ≤ 40 ∧
      5 ≤ -(c₁ - 1 * (ξ - 1) * (2 * ξ + 1) / (4 * K * ξ * 1)) := by
  intro K c₁ c₁' d u₀ u₀' d'
  obtain ⟨hK_lo, hK_hi⟩ := test_kernel_bounds h1 h2
  have hξ_pos : 0 < ξ := by linarith
  have hrad : 0 ≤ (1 : ℝ) / 2 * (1 / ξ + 1) := by positivity
  have hK_pos : 0 < K := by dsimp [K]; linarith
  have hK1 : Real.sqrt ((1 : ℝ) / 2 * (1 / ξ + 1 / 1)) = K := by dsimp [K]; rw [div_one]
  have hS : Real.sqrt (1 * (ξ + 1) * ξ / (2 * 1)) = K * ξ := by
    have h1eq : (1 : ℝ) * (ξ + 1) * ξ / (2 * 1) = (1 : ℝ) / 2 * (1 / ξ + 1) * ξ ^ 2 := by
      field_simp [hξ_pos.ne']
      ring
    rw [h1eq, Real.sqrt_mul hrad, Real.sqrt_sq hξ_pos.le]
  have hc₁_eq : c₁ = 21 / 4 - K * ξ := by dsimp [c₁]; rw [oneShockSpeed_def, hS]
  have hu₀_eq : u₀ = 21 / 4 - K * (ξ - 1) := by
    dsimp [u₀]; rw [oneShockVelocity_def, hK1]
  have hc_lo : (27 / 40 : ℝ) ≤ -c₁ := by
    rw [hc₁_eq]
    nlinarith [hK_lo, h1]
  have hc_hi : -c₁ ≤ (23 / 20 : ℝ) := by
    rw [hc₁_eq]
    nlinarith [hK_hi, h2]
  have hu₀_nonneg : 0 ≤ u₀ := by
    rw [← test_root_eight] at h2
    exact (zero_le_oneShockVelocity_iff (by norm_num) (by norm_num) (by norm_num)
      (by linarith)).mpr
      (((maxDepthPoly_le_zero_iff (by norm_num) (by norm_num) (by norm_num)).2.2 ξ
        (by linarith)).mpr h2)
  have hu₀_hi : u₀ ≤ (3 / 40 : ℝ) := by
    rw [hu₀_eq]
    nlinarith [hK_lo, h1]
  have hc'_le : -c₁' ≤ 1 := by
    have hc'_eq : -c₁' = (2 * ξ + 1) / (4 * K * ξ) := by dsimp [c₁']; ring
    rw [hc'_eq, div_le_one (by positivity)]
    nlinarith [hK_lo, h1, h2]
  have hd_eq : d = (ξ - 1) * (1 + c₁ ^ 2 / 2 + (1 : ℝ) / 4 * (ξ + 1)) := by
    simpa [d, c₁] using
      swEnergy_shock_diff_factor (g := 1) (b₀ := 1) (hₗ := 1) (uₗ := 21 / 4)
        (by norm_num) (by norm_num) hξ_pos
  have hc_sq : c₁ ^ 2 ≤ (23 / 20 : ℝ) ^ 2 := by nlinarith [hc_lo, hc_hi]
  have hd_nonneg : 0 ≤ d := by
    have hsub : 0 ≤ ξ - 1 := by linarith
    rw [hd_eq]; positivity
  have hd_hi : d ≤ 28 := by
    have hfac : 1 + c₁ ^ 2 / 2 + (1 : ℝ) / 4 * (ξ + 1) ≤ 4 := by linarith
    have hsub : ξ - 1 ≤ 7 := by linarith
    rw [hd_eq]
    nlinarith [hd_nonneg]
  have hu₀'_nonpos : u₀' ≤ 0 := by
    dsimp [u₀']
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  have hd'_nonneg : 0 ≤ d' := by
    have hc_le : oneShockSpeed 1 1 (21 / 4) ξ ≤ 0 := by linarith [hc_lo]
    exact le_of_lt (test_shockDiffDeriv_pos (by linarith) hc_le)
  have hd'_hi : d' ≤ 10 := by
    have hprod : u₀ * u₀' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu₀_nonneg hu₀'_nonpos
    have hmul : ξ * (u₀ * u₀' + 1) ≤ ξ := by nlinarith
    have hu_sq : u₀ ^ 2 / 2 ≤ 1 := by nlinarith [hu₀_nonneg, hu₀_hi]
    dsimp [d']
    linarith
  have hH_le : -c₁' * d - c₁ * d' ≤ 40 := by
    have h1_le : -c₁' * d ≤ 1 * 28 := mul_le_mul hc'_le hd_hi hd_nonneg (by norm_num)
    have h2_le : (-c₁) * d' ≤ (23 / 20) * 10 := mul_le_mul hc_hi hd'_hi hd'_nonneg (by norm_num)
    linarith
  have hq_ge : 5 ≤ -(c₁ - 1 * (ξ - 1) * (2 * ξ + 1) / (4 * K * ξ * 1)) := by
    have hden_pos : 0 < 4 * K * ξ * 1 := by positivity
    have hden_hi : 4 * K * ξ * 1 ≤ 26 := by nlinarith [hK_hi, h2]
    have hnum_lo : (115 : ℝ) ≤ 1 * (ξ - 1) * (2 * ξ + 1) := by nlinarith [h1]
    have hdiv_ge : (115 / 26 : ℝ) ≤ 1 * (ξ - 1) * (2 * ξ + 1) / (4 * K * ξ * 1) := by
      rw [le_div_iff₀ hden_pos]
      nlinarith
    linarith [hc_lo]
  exact ⟨hH_le, hq_ge⟩

/-- Explicit counterexample showing that the Branch 1 minimizer $h_m$ need not lie strictly below
$\underline{h}$ when $[b] < \underline{h}$: for `(g, b₀, b₁, hₗ, uₗ) = (1, 1, 89/10, 1, 21/4)`,
all supercritical dam-break hypotheses hold with `[b] = 79/10 < 8 = h̲`,
yet the Branch 1 energy-production derivative at $h_0 = \underline{h}$ is strictly negative and
$h_m = \underline{h} = 8$ is the strict unique minimizer on `branchOneDomain`. -/
theorem counterexample_theorem5_1_boundary_minimizer :
    let g : ℝ := 1
    let b₀ : ℝ := 1
    let b₁ : ℝ := 89 / 10
    let hₗ : ℝ := 1
    let uₗ : ℝ := 21 / 4
    0 < g ∧ 0 < b₀ ∧ b₀ < b₁ ∧ 0 < hₗ ∧ 0 < uₗ ∧
      Real.sqrt (g * hₗ) ≤ uₗ ∧
      maxDepthRoot g hₗ uₗ = 8 ∧
      b₁ - b₀ < maxDepthRoot g hₗ uₗ ∧
      (∃ d' : ℝ, d' < 0 ∧
        HasDerivAt (fun h₀ ↦ damEnergyProd g b₀ b₁ hₗ uₗ h₀ (branchOneDepth g hₗ uₗ h₀)) d' 8) ∧
      (∀ h₀ ∈ branchOneDomain g b₀ b₁ hₗ uₗ, h₀ ≠ 8 →
        damEnergyProd g b₀ b₁ hₗ uₗ 8 (branchOneDepth g hₗ uₗ 8) <
          damEnergyProd g b₀ b₁ hₗ uₗ h₀ (branchOneDepth g hₗ uₗ h₀)) := by
  dsimp only
  have hroot : maxDepthRoot 1 1 (21 / 4) = 8 := test_root_eight
  have hderiv8 :
      ∃ d' : ℝ, d' < 0 ∧
        HasDerivAt (fun h₀ ↦ damEnergyProd 1 1 (89 / 10) 1 (21 / 4) h₀
          (branchOneDepth 1 1 (21 / 4) h₀)) d' 8 := by
    have hH := hasDerivAt_leftShockEnergyProd (g := 1) (b₀ := 1) (hₗ := 1) (uₗ := 21 / 4) (h := 8)
      (by norm_num) (by norm_num) (by norm_num)
    have hq := hasDerivAt_shockDischarge (g := 1) (hₗ := 1) (uₗ := 21 / 4) (h := 8)
      (by norm_num) (by norm_num) (by norm_num)
    have hb_prod : HasDerivAt
        (fun x ↦ (x * oneShockVelocity 1 1 (21 / 4) x) *
          ((3 / 2 : ℝ) * branchOneDepth 1 1 (21 / 4) x))
        0 8 := by
      have hq8 : (8 : ℝ) * oneShockVelocity 1 1 (21 / 4) 8 = 0 := by
        rw [← hroot, oneShockVelocity_maxDepthRoot (by norm_num) (by norm_num) (by norm_num)]
        ring
      have hb8 : (3 / 2 : ℝ) * branchOneDepth 1 1 (21 / 4) 8 = 0 := by
        rw [← hroot, branchOneDepth_maxDepthRoot (by norm_num) (by norm_num) (by norm_num)]
        ring
      have hcont_b : ContinuousAt (fun x ↦ (3 / 2 : ℝ) * branchOneDepth 1 1 (21 / 4) x) 8 :=
        (continuousAt_const.mul ((continuousOn_branchOneDepth (g := 1) (hₗ := 1) (uₗ := 21 / 4)
          (by norm_num) (by norm_num)).continuousAt (Ioi_mem_nhds (by norm_num))))
      rw [hasDerivAt_iff_tendsto_slope]
      have hq_slope := hasDerivAt_iff_tendsto_slope.mp hq
      have hmul_lim : Tendsto
          (fun x ↦ slope (fun y ↦ y * oneShockVelocity 1 1 (21 / 4) y) 8 x *
            ((3 / 2 : ℝ) * branchOneDepth 1 1 (21 / 4) x))
          (𝓝[≠] 8)
          (𝓝 ((oneShockSpeed 1 1 (21 / 4) 8 -
              1 * (8 - 1) * (2 * 8 + 1) /
                (4 * Real.sqrt (1 / 2 * (1 / 8 + 1 / 1)) * 8 * 1)) * 0)) := by
        rw [← hb8]
        exact hq_slope.mul (hcont_b.tendsto.mono_left nhdsWithin_le_nhds)
      rw [mul_zero] at hmul_lim
      refine hmul_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [slope_def_field, slope_def_field, hq8, hb8, mul_zero, sub_zero, sub_zero]
      ring
    let d8 :=
      let K := Real.sqrt ((1 : ℝ) / 2 * (1 / 8 + 1));
      let c₁ := oneShockSpeed 1 1 (21 / 4) 8;
      let c₁' := -(1 : ℝ) * (2 * 8 + 1) / (4 * K * 8 * 1);
      let d := swEnergy 1 1 ![8, oneShockVelocity 1 1 (21 / 4) 8] - swEnergy 1 1 ![1, 21 / 4];
      let u₀ := oneShockVelocity 1 1 (21 / 4) 8;
      let u₀' := -(1 : ℝ) * (2 * 8 ^ 2 + 8 * 1 + 1 ^ 2) / (4 * K * 8 ^ 2 * 1);
      let d' := u₀ ^ 2 / 2 + 8 * (u₀ * u₀' + 1) + 1;
      (-c₁' * d - c₁ * d') +
        1 * ((89 / 10 : ℝ) * (c₁ - 1 * (8 - 1) * (2 * 8 + 1) / (4 * K * 8 * 1)))
    have htot : HasDerivAt
        (fun h₀ ↦ damEnergyProd 1 1 (89 / 10) 1 (21 / 4) h₀ (branchOneDepth 1 1 (21 / 4) h₀))
        d8 8 := by
      have hcomb := hH.add (((hq.const_mul (89 / 10 : ℝ)).const_mul 1).add (hb_prod.const_mul 1))
      refine (hcomb.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun h₀ ↦ ?_)
      · dsimp only [d8]
        have hK8 : Real.sqrt ((1 : ℝ) / 2 * (1 / 8 + 1 / 1)) =
            Real.sqrt ((1 : ℝ) / 2 * (1 / 8 + 1)) := by rw [div_one]
        rw [hK8]
        ring
      · simp only [Pi.add_apply]
        rw [damEnergyProd_branchOne_eq (by norm_num)]
        ring
    obtain ⟨hH_le, hq_ge⟩ := test_deriv_bounds (ξ := 8) (by norm_num) le_rfl
    refine ⟨d8, ?_, htot⟩
    dsimp only [d8]
    linarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hroot, by rw [hroot]; norm_num, hderiv8, fun h₀ hh₀ hne ↦ ?_⟩
  have hh₀_lt8 : h₀ < 8 := lt_of_le_of_ne (hroot ▸ hh₀.1.2) hne
  have hh₀_ge1 : (1 : ℝ) ≤ h₀ := (left_le_leftCriticalDepth (by norm_num)).trans hh₀.1.1
  have hb_pos : 0 < branchOneDepth 1 1 (21 / 4) h₀ :=
    branchOneDepth_pos_of_lt_maxDepthRoot (by norm_num) (by norm_num) (by norm_num) hh₀_ge1
      (hroot ▸ hh₀_lt8)
  have hh₀_gt : (79 / 10 : ℝ) < h₀ := by
    have hr := hh₀.2
    rw [jumpRootResid_def, ← branchOneDepth_def] at hr
    linarith
  have hu₀_pos : 0 < oneShockVelocity 1 1 (21 / 4) h₀ :=
    oneShockVelocity_pos_of_lt_maxDepthRoot (by norm_num) (by norm_num) (by norm_num) hh₀_ge1
      (hroot ▸ hh₀_lt8)
  let fH' : ℝ → ℝ := fun ξ ↦
    let K := Real.sqrt ((1 : ℝ) / 2 * (1 / ξ + 1));
    let c₁ := oneShockSpeed 1 1 (21 / 4) ξ;
    let c₁' := -(1 : ℝ) * (2 * ξ + 1) / (4 * K * ξ * 1);
    let d := swEnergy 1 1 ![ξ, oneShockVelocity 1 1 (21 / 4) ξ] - swEnergy 1 1 ![1, 21 / 4];
    let u₀ := oneShockVelocity 1 1 (21 / 4) ξ;
    let u₀' := -(1 : ℝ) * (2 * ξ ^ 2 + ξ * 1 + 1 ^ 2) / (4 * K * ξ ^ 2 * 1);
    let d' := u₀ ^ 2 / 2 + ξ * (u₀ * u₀' + 1) + 1;
    -c₁' * d - c₁ * d'
  have hH_mvt : ∃ ξ ∈ Ioo h₀ 8,
      fH' ξ = (leftShockEnergyProd 1 1 1 (21 / 4) 8 -
        leftShockEnergyProd 1 1 1 (21 / 4) h₀) / (8 - h₀) := by
    refine exists_hasDerivAt_eq_slope (leftShockEnergyProd 1 1 1 (21 / 4)) fH' hh₀_lt8 ?_ ?_
    · intro x hx
      exact (hasDerivAt_leftShockEnergyProd (g := 1) (b₀ := 1) (hₗ := 1) (uₗ := 21 / 4) (h := x)
        (by norm_num) (by norm_num) (by linarith [hx.1])).continuousAt.continuousWithinAt
    · intro x hx
      have hd := hasDerivAt_leftShockEnergyProd (g := 1) (b₀ := 1) (hₗ := 1) (uₗ := 21 / 4)
        (h := x) (by norm_num) (by norm_num) (by linarith [hx.1])
      simpa only [fH', div_one] using hd
  let fq' : ℝ → ℝ := fun η ↦
    let K := Real.sqrt ((1 : ℝ) / 2 * (1 / η + 1));
    oneShockSpeed 1 1 (21 / 4) η - 1 * (η - 1) * (2 * η + 1) / (4 * K * η * 1)
  have hq_mvt : ∃ η ∈ Ioo h₀ 8,
      fq' η = (8 * oneShockVelocity 1 1 (21 / 4) 8 -
        h₀ * oneShockVelocity 1 1 (21 / 4) h₀) / (8 - h₀) := by
    refine exists_hasDerivAt_eq_slope (fun x ↦ x * oneShockVelocity 1 1 (21 / 4) x)
      fq' hh₀_lt8 ?_ ?_
    · intro x hx
      exact (hasDerivAt_shockDischarge (g := 1) (hₗ := 1) (uₗ := 21 / 4) (h := x)
        (by norm_num) (by norm_num) (by linarith [hx.1])).continuousAt.continuousWithinAt
    · intro x hx
      have hd := hasDerivAt_shockDischarge (g := 1) (hₗ := 1) (uₗ := 21 / 4) (h := x)
        (by norm_num) (by norm_num) (by linarith [hx.1])
      simpa only [fq', div_one] using hd
  rcases hH_mvt with ⟨ξ, hξ_mem, hξ_eq⟩
  rcases hq_mvt with ⟨η, hη_mem, hη_eq⟩
  have hH_le40 := (test_deriv_bounds (by linarith [hξ_mem.1]) hξ_mem.2.le).1
  have hq_ge5 := (test_deriv_bounds (by linarith [hη_mem.1]) hη_mem.2.le).2
  have hsub_pos : 0 < 8 - h₀ := sub_pos.mpr hh₀_lt8
  have hH_diff : leftShockEnergyProd 1 1 1 (21 / 4) 8 - leftShockEnergyProd 1 1 1 (21 / 4) h₀ ≤
      40 * (8 - h₀) := by
    have hmul : (leftShockEnergyProd 1 1 1 (21 / 4) 8 - leftShockEnergyProd 1 1 1 (21 / 4) h₀) /
        (8 - h₀) ≤ 40 := by
      rw [← hξ_eq]
      exact hH_le40
    exact (div_le_iff₀ hsub_pos).mp hmul
  have hq8 : (8 : ℝ) * oneShockVelocity 1 1 (21 / 4) 8 = 0 := by
    rw [← hroot, oneShockVelocity_maxDepthRoot (by norm_num) (by norm_num) (by norm_num)]
    ring
  have hq_lo : 5 * (8 - h₀) ≤ h₀ * oneShockVelocity 1 1 (21 / 4) h₀ := by
    have hmul : 5 ≤ (h₀ * oneShockVelocity 1 1 (21 / 4) h₀) / (8 - h₀) := by
      have h1 : (h₀ * oneShockVelocity 1 1 (21 / 4) h₀) / (8 - h₀) =
          -((8 * oneShockVelocity 1 1 (21 / 4) 8 - h₀ * oneShockVelocity 1 1 (21 / 4) h₀) /
            (8 - h₀)) := by
        rw [hq8]; ring
      rw [h1, ← hη_eq]
      exact hq_ge5
    exact (le_div_iff₀ hsub_pos).mp hmul
  have hb8 : branchOneDepth 1 1 (21 / 4) 8 = 0 := by
    rw [← hroot]; exact branchOneDepth_maxDepthRoot (by norm_num) (by norm_num) (by norm_num)
  rw [damEnergyProd_branchOne_eq (by norm_num), damEnergyProd_branchOne_eq (by norm_num),
    hq8, hb8]
  have hextra_pos : 0 < 1 * (h₀ * oneShockVelocity 1 1 (21 / 4) h₀) *
      ((3 / 2 : ℝ) * branchOneDepth 1 1 (21 / 4) h₀) := by positivity
  linarith

end Witnesses

end Papers.arxiv_2502_08329
