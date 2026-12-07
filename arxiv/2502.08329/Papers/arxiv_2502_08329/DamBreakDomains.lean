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

public import Papers.arxiv_2502_08329.LeftShockEnergy

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Branch Domains, Minimizer Existence, and Total Energy Production

Formalization of the branch-domain compactness, continuity, minimizer existence, and regularized
energy-production bridge in Section 5 of Dalal Daw, Marko Nedeljkov, and Sanja Ružičić, *Maximal
dissipation and shallow water flow -- the dam-break problem* (`arXiv:2502.08329`).

## Main declarations

* Domain characterization & compactness:
  `branchOneDomain_nonempty_iff`, `isCompact_branchOneDomain`,
  `criticalJumpDepth_mem_branchOneDomain`, `criticalJumpDepth_lt_maxDepthRoot_of_lt`,
  `branchOneDomain_eq_Icc`, `isCompact_branchTwoDomain`, `branchTwoDomain_sub_pos`.
* Branch continuity & minimizer existence:
  `continuousOn_damEnergyProd_branchOne`, `continuousOn_damEnergyProd_branchTwo`,
  `exists_branchOne_minimizer`, `exists_branchTwo_minimizer`,
  `damEnergyProd_branchTwo_ge_branchOne_of_nonpos`.
* Regularized energy-rate limit:
  `swEnergyFlux_vacuum`, `tendsto_dam_total_shockEnergyProduction`.

## Source correspondence

Compiled source: `shallow_variable_2.tex` (`arXiv:2502.08329`).
* Section 5, regularized energy rate (Eq. (18), `shallow_variable_2.tex:980-1007`):
  `swEnergyFlux_vacuum`, `tendsto_dam_total_shockEnergyProduction`.
* Section 5, Theorem 5.1 domain compactness & minimizers (lines 1123–1226):
  `branchOneDomain_nonempty_iff`, `criticalJumpDepth_mem_branchOneDomain`,
  `branchOneDomain_eq_Icc`, `isCompact_branchOneDomain`, `isCompact_branchTwoDomain`,
  `branchTwoDomain_sub_pos`, `continuousOn_damEnergyProd_branchOne`,
  `continuousOn_damEnergyProd_branchTwo`, `exists_branchOne_minimizer`,
  `exists_branchTwo_minimizer`, `damEnergyProd_branchTwo_ge_branchOne_of_nonpos`.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08329

open Filter Set Topology

/-! ### 1. Branch domains, compactness, and continuity of `damEnergyProd` -/

section BranchDomains

/-- Continuity of the Branch 1 energy production functional
$h_0 \mapsto E(h_0, \bar{h}_1(h_0))$ on $(0, \infty)$. -/
theorem continuousOn_damEnergyProd_branchOne {g b₀ b₁ hₗ uₗ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) :
    ContinuousOn (fun h₀ ↦ damEnergyProd g b₀ b₁ hₗ uₗ h₀ (branchOneDepth g hₗ uₗ h₀)) (Ioi 0) := by
  have heq : (fun h₀ ↦ damEnergyProd g b₀ b₁ hₗ uₗ h₀ (branchOneDepth g hₗ uₗ h₀)) =
      fun h₀ ↦ leftShockEnergyProd g b₀ hₗ uₗ h₀ +
        g * (h₀ * oneShockVelocity g hₗ uₗ h₀) *
          (b₁ + (3 / 2 : ℝ) * branchOneDepth g hₗ uₗ h₀) :=
    funext fun _ ↦ damEnergyProd_branchOne_eq hg
  rw [heq]
  have hH : ContinuousOn (leftShockEnergyProd g b₀ hₗ uₗ) (Ioi 0) := fun _ hx ↦
    (hasDerivAt_leftShockEnergyProd (b₀ := b₀) (uₗ := uₗ) hg hhₗ hx).continuousAt
      |>.continuousWithinAt
  have hq : ContinuousOn (fun x ↦ x * oneShockVelocity g hₗ uₗ x) (Ioi 0) :=
    continuousOn_id.mul (continuousOn_oneShockVelocity hg hhₗ)
  have hb : ContinuousOn (fun x ↦ b₁ + (3 / 2 : ℝ) * branchOneDepth g hₗ uₗ x) (Ioi 0) :=
    continuousOn_const.add (continuousOn_const.mul (continuousOn_branchOneDepth hg hhₗ))
  exact hH.add ((continuousOn_const.mul hq).mul hb)

/-- Nonemptiness of `branchOneDomain` is equivalent to $[b] \le \underline{h}$. -/
theorem branchOneDomain_nonempty_iff {g b₀ b₁ hₗ uₗ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) :
    (branchOneDomain g b₀ b₁ hₗ uₗ).Nonempty ↔ b₁ - b₀ ≤ maxDepthRoot g hₗ uₗ := by
  constructor
  · rintro ⟨h₀, hh₀_mem, hr_le⟩
    have hroot_mem : maxDepthRoot g hₗ uₗ ∈
        Icc (leftCriticalDepth g hₗ uₗ) (maxDepthRoot g hₗ uₗ) :=
      ⟨(leftCriticalDepth_lt_maxDepthRoot hg hhₗ huₗ).le, le_rfl⟩
    have hle : jumpRootResid g b₀ b₁ hₗ uₗ (maxDepthRoot g hₗ uₗ) ≤
        jumpRootResid g b₀ b₁ hₗ uₗ h₀ :=
      (strictAntiOn_jumpRootResid hg hhₗ huₗ).antitoneOn hh₀_mem hroot_mem hh₀_mem.2
    rw [jumpRootResid_maxDepthRoot hg hhₗ huₗ] at hle
    linarith
  · intro hle
    refine ⟨maxDepthRoot g hₗ uₗ,
      ⟨(leftCriticalDepth_lt_maxDepthRoot hg hhₗ huₗ).le, le_rfl⟩, ?_⟩
    rw [jumpRootResid_maxDepthRoot hg hhₗ huₗ]
    linarith

/-- Closedness and compactness of `branchOneDomain`. -/
theorem isCompact_branchOneDomain {g b₀ b₁ hₗ uₗ : ℝ} (hg : 0 < g) (hhₗ : 0 < hₗ) :
    IsCompact (branchOneDomain g b₀ b₁ hₗ uₗ) := by
  have hclosed : IsClosed (branchOneDomain g b₀ b₁ hₗ uₗ) := by
    rw [branchOneDomain_def]
    refine isClosed_Icc.isClosed_le ?_ continuousOn_const
    refine (continuousOn_jumpRootResid hg hhₗ).mono fun x hx ↦ ?_
    exact hhₗ.trans_le ((left_le_leftCriticalDepth hhₗ).trans hx.1)
  exact isCompact_Icc.of_isClosed_subset hclosed fun x hx ↦ hx.1

/-- Membership and characterization of `criticalJumpDepth` when $[b] \le \underline{h}$. -/
theorem criticalJumpDepth_mem_branchOneDomain {g b₀ b₁ hₗ uₗ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) (hb : b₁ - b₀ ≤ maxDepthRoot g hₗ uₗ) :
    criticalJumpDepth g b₀ b₁ hₗ uₗ ∈ branchOneDomain g b₀ b₁ hₗ uₗ ∧
      branchOneDomain g b₀ b₁ hₗ uₗ =
        Icc (criticalJumpDepth g b₀ b₁ hₗ uₗ) (maxDepthRoot g hₗ uₗ) ∧
      (jumpRootResid g b₀ b₁ hₗ uₗ (leftCriticalDepth g hₗ uₗ) ≤ 0 →
        criticalJumpDepth g b₀ b₁ hₗ uₗ = leftCriticalDepth g hₗ uₗ) ∧
      (0 < jumpRootResid g b₀ b₁ hₗ uₗ (leftCriticalDepth g hₗ uₗ) →
        leftCriticalDepth g hₗ uₗ < criticalJumpDepth g b₀ b₁ hₗ uₗ ∧
          jumpRootResid g b₀ b₁ hₗ uₗ (criticalJumpDepth g b₀ b₁ hₗ uₗ) = 0) := by
  have hne : (branchOneDomain g b₀ b₁ hₗ uₗ).Nonempty :=
    (branchOneDomain_nonempty_iff hg hhₗ huₗ).mpr hb
  have hcomp : IsCompact (branchOneDomain g b₀ b₁ hₗ uₗ) := isCompact_branchOneDomain hg hhₗ
  have hmem : criticalJumpDepth g b₀ b₁ hₗ uₗ ∈ branchOneDomain g b₀ b₁ hₗ uₗ := by
    rw [criticalJumpDepth_def, ← branchOneDomain_def]
    exact hcomp.isClosed.csInf_mem hne (isCompact_Icc.bddBelow.mono fun _ hx ↦ hx.1)
  have hanti : AntitoneOn (jumpRootResid g b₀ b₁ hₗ uₗ)
      (Icc (leftCriticalDepth g hₗ uₗ) (maxDepthRoot g hₗ uₗ)) :=
    (strictAntiOn_jumpRootResid hg hhₗ huₗ).antitoneOn
  have heq_Icc : branchOneDomain g b₀ b₁ hₗ uₗ =
      Icc (criticalJumpDepth g b₀ b₁ hₗ uₗ) (maxDepthRoot g hₗ uₗ) := by
    ext x
    constructor
    · intro hx
      refine ⟨?_, hx.1.2⟩
      rw [criticalJumpDepth_def, ← branchOneDomain_def]
      exact csInf_le (isCompact_Icc.bddBelow.mono fun _ hy ↦ hy.1) hx
    · intro hx
      have hx_Icc : x ∈ Icc (leftCriticalDepth g hₗ uₗ) (maxDepthRoot g hₗ uₗ) :=
        ⟨hmem.1.1.trans hx.1, hx.2⟩
      exact ⟨hx_Icc, (hanti hmem.1 hx_Icc hx.1).trans hmem.2⟩
  refine ⟨hmem, heq_Icc, fun hle ↦ ?_, fun hgt ↦ ?_⟩
  · have htilde_mem : leftCriticalDepth g hₗ uₗ ∈ branchOneDomain g b₀ b₁ hₗ uₗ :=
      ⟨⟨le_rfl, (leftCriticalDepth_lt_maxDepthRoot hg hhₗ huₗ).le⟩, hle⟩
    rw [heq_Icc] at htilde_mem
    exact le_antisymm htilde_mem.1 hmem.1.1
  · have hlt : leftCriticalDepth g hₗ uₗ < criticalJumpDepth g b₀ b₁ hₗ uₗ := by
      refine lt_of_le_of_ne hmem.1.1 ?_
      intro heq
      have := hmem.2
      rw [← heq] at this
      linarith
    have hcont : ContinuousOn (jumpRootResid g b₀ b₁ hₗ uₗ)
        (Icc (leftCriticalDepth g hₗ uₗ) (maxDepthRoot g hₗ uₗ)) :=
      (continuousOn_jumpRootResid hg hhₗ).mono fun x hx ↦
        hhₗ.trans_le ((left_le_leftCriticalDepth hhₗ).trans hx.1)
    have hroot_le : jumpRootResid g b₀ b₁ hₗ uₗ (maxDepthRoot g hₗ uₗ) ≤ 0 := by
      rw [jumpRootResid_maxDepthRoot hg hhₗ huₗ]
      linarith
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc'
      (leftCriticalDepth_lt_maxDepthRoot hg hhₗ huₗ).le hcont ⟨hroot_le, hgt.le⟩
    have hr_dom : r ∈ branchOneDomain g b₀ b₁ hₗ uₗ := ⟨hr_mem, hr_eq.le⟩
    rw [heq_Icc] at hr_dom
    have hle_hat : criticalJumpDepth g b₀ b₁ hₗ uₗ ≤ r := hr_dom.1
    have hhat_le : r ≤ criticalJumpDepth g b₀ b₁ hₗ uₗ := by
      by_contra hlt_r
      push Not at hlt_r
      have hres_lt : jumpRootResid g b₀ b₁ hₗ uₗ r <
          jumpRootResid g b₀ b₁ hₗ uₗ (criticalJumpDepth g b₀ b₁ hₗ uₗ) :=
        strictAntiOn_jumpRootResid hg hhₗ huₗ hmem.1 hr_mem hlt_r
      linarith [hmem.2]
    have hhat_eq : criticalJumpDepth g b₀ b₁ hₗ uₗ = r := le_antisymm hle_hat hhat_le
    exact ⟨hlt, hhat_eq ▸ hr_eq⟩

/-- Equality `branchOneDomain g b₀ b₁ hₗ uₗ = Icc (criticalJumpDepth g b₀ b₁ hₗ uₗ)
(maxDepthRoot g hₗ uₗ)`. -/
theorem branchOneDomain_eq_Icc {g b₀ b₁ hₗ uₗ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) (hb : b₁ - b₀ ≤ maxDepthRoot g hₗ uₗ) :
    branchOneDomain g b₀ b₁ hₗ uₗ =
      Icc (criticalJumpDepth g b₀ b₁ hₗ uₗ) (maxDepthRoot g hₗ uₗ) :=
  (criticalJumpDepth_mem_branchOneDomain hg hhₗ huₗ hb).2.1

/-- Compactness of `branchTwoDomain`. -/
theorem isCompact_branchTwoDomain {g b₀ b₁ hₗ uₗ : ℝ} (hg : 0 < g) (hhₗ : 0 < hₗ) :
    IsCompact (branchTwoDomain g b₀ b₁ hₗ uₗ) := by
  have hy_cont : ContinuousOn (fun h₀ ↦ froudeSq g h₀ (oneShockVelocity g hₗ uₗ h₀)) (Ioi 0) := by
    have heq : (fun h₀ ↦ froudeSq g h₀ (oneShockVelocity g hₗ uₗ h₀)) =
        fun h₀ ↦ oneShockVelocity g hₗ uₗ h₀ ^ 2 / (g * h₀) :=
      funext fun h₀ ↦ froudeSq_def g h₀ _
    rw [heq]
    exact ((continuousOn_oneShockVelocity hg hhₗ).pow 2).div
      (continuousOn_const.mul continuousOn_id) fun _ hx ↦ (mul_pos hg hx).ne'
  have hIoi : Icc (leftCriticalDepth g hₗ uₗ) (criticalJumpDepth g b₀ b₁ hₗ uₗ) ⊆ Ioi 0 :=
    fun _ hx ↦ hhₗ.trans_le ((left_le_leftCriticalDepth hhₗ).trans hx.1)
  have hy_cont_Icc : ContinuousOn (fun h₀ ↦ froudeSq g h₀ (oneShockVelocity g hₗ uₗ h₀))
      (Icc (leftCriticalDepth g hₗ uₗ) (criticalJumpDepth g b₀ b₁ hₗ uₗ)) :=
    hy_cont.mono hIoi
  have hbd_cont : ContinuousOn (fun h₀ : ℝ ↦ (b₁ - b₀) / h₀)
      (Icc (leftCriticalDepth g hₗ uₗ) (criticalJumpDepth g b₀ b₁ hₗ uₗ)) :=
    continuousOn_const.div continuousOn_id fun _ hx ↦ (hIoi hx).ne'
  have hrhs_cont : ContinuousOn
      (fun h₀ ↦ (3 - Real.sqrt (1 + 8 * froudeSq g h₀ (oneShockVelocity g hₗ uₗ h₀))) / 2)
      (Icc (leftCriticalDepth g hₗ uₗ) (criticalJumpDepth g b₀ b₁ hₗ uₗ)) :=
    (continuousOn_const.sub
      (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.add (continuousOn_const.mul hy_cont_Icc)))).div_const 2
  have hset1 : IsClosed {h₀ ∈ Icc (leftCriticalDepth g hₗ uₗ) (criticalJumpDepth g b₀ b₁ hₗ uₗ) |
      (b₁ - b₀) / h₀ ≤
        (3 - Real.sqrt (1 + 8 * froudeSq g h₀ (oneShockVelocity g hₗ uₗ h₀))) / 2} :=
    isClosed_Icc.isClosed_le hbd_cont hrhs_cont
  have hset2 : IsClosed {h₀ ∈ Icc (leftCriticalDepth g hₗ uₗ) (criticalJumpDepth g b₀ b₁ hₗ uₗ) |
      froudeSq g h₀ (oneShockVelocity g hₗ uₗ h₀) ≤ 1} :=
    isClosed_Icc.isClosed_le hy_cont_Icc continuousOn_const
  have hclosed : IsClosed (branchTwoDomain g b₀ b₁ hₗ uₗ) := by
    have heq : branchTwoDomain g b₀ b₁ hₗ uₗ =
        {h₀ ∈ Icc (leftCriticalDepth g hₗ uₗ) (criticalJumpDepth g b₀ b₁ hₗ uₗ) |
          (b₁ - b₀) / h₀ ≤
            (3 - Real.sqrt (1 + 8 * froudeSq g h₀ (oneShockVelocity g hₗ uₗ h₀))) / 2} ∩
        {h₀ ∈ Icc (leftCriticalDepth g hₗ uₗ) (criticalJumpDepth g b₀ b₁ hₗ uₗ) |
          froudeSq g h₀ (oneShockVelocity g hₗ uₗ h₀) ≤ 1} := by
      ext h₀
      rw [branchTwoDomain_def]
      simp only [mem_inter_iff, mem_ofPred_eq]
      tauto
    rw [heq]
    exact hset1.inter hset2
  exact isCompact_Icc.of_isClosed_subset hclosed fun _ hx ↦ hx.1

/-- Strict inequality `criticalJumpDepth < maxDepthRoot` whenever `b₁ - b₀ < maxDepthRoot`. -/
theorem criticalJumpDepth_lt_maxDepthRoot_of_lt {g b₀ b₁ hₗ uₗ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) (hb : b₁ - b₀ < maxDepthRoot g hₗ uₗ) :
    criticalJumpDepth g b₀ b₁ hₗ uₗ < maxDepthRoot g hₗ uₗ := by
  have hroot_pos : 0 < maxDepthRoot g hₗ uₗ := hhₗ.trans (maxDepthRoot_gt_left hg hhₗ huₗ)
  have hcont_at : ContinuousAt (jumpRootResid g b₀ b₁ hₗ uₗ) (maxDepthRoot g hₗ uₗ) :=
    (continuousOn_jumpRootResid hg hhₗ).continuousAt (Ioi_mem_nhds hroot_pos)
  have hr_neg : jumpRootResid g b₀ b₁ hₗ uₗ (maxDepthRoot g hₗ uₗ) < 0 := by
    rw [jumpRootResid_maxDepthRoot hg hhₗ huₗ]
    linarith
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp (hcont_at.eventually (Iio_mem_nhds hr_neg))
  set x := max (leftCriticalDepth g hₗ uₗ) (maxDepthRoot g hₗ uₗ - δ / 2)
  have htilde_lt : leftCriticalDepth g hₗ uₗ < maxDepthRoot g hₗ uₗ :=
    leftCriticalDepth_lt_maxDepthRoot hg hhₗ huₗ
  have hx_lt : x < maxDepthRoot g hₗ uₗ := max_lt htilde_lt (by linarith)
  have hx_mem : x ∈ branchOneDomain g b₀ b₁ hₗ uₗ := by
    refine ⟨⟨le_max_left _ _, hx_lt.le⟩, le_of_lt (hδ ?_)⟩
    rw [Real.dist_eq, abs_lt]
    constructor
    · have : maxDepthRoot g hₗ uₗ - δ / 2 ≤ x := le_max_right _ _
      linarith
    · linarith
  have hhat_le : criticalJumpDepth g b₀ b₁ hₗ uₗ ≤ x := by
    rw [criticalJumpDepth_def, ← branchOneDomain_def]
    exact csInf_le (isCompact_Icc.bddBelow.mono fun _ hy ↦ hy.1) hx_mem
  exact hhat_le.trans_lt hx_lt

/-- Strict positivity of `h₀ - (b₁ - b₀)` on `branchTwoDomain` whenever
`b₁ - b₀ < maxDepthRoot`. -/
theorem branchTwoDomain_sub_pos {g b₀ b₁ hₗ uₗ h₀ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) (hb : b₁ - b₀ < maxDepthRoot g hₗ uₗ)
    (hh₀ : h₀ ∈ branchTwoDomain g b₀ b₁ hₗ uₗ) :
    0 < h₀ - (b₁ - b₀) := by
  have hhat_lt : criticalJumpDepth g b₀ b₁ hₗ uₗ < maxDepthRoot g hₗ uₗ :=
    criticalJumpDepth_lt_maxDepthRoot_of_lt hg hhₗ huₗ hb
  have hh₀_lt : h₀ < maxDepthRoot g hₗ uₗ := hh₀.1.2.trans_lt hhat_lt
  have hh₀_ge : hₗ ≤ h₀ := (left_le_leftCriticalDepth hhₗ).trans hh₀.1.1
  have hh₀_pos : 0 < h₀ := hhₗ.trans_le hh₀_ge
  have hu₀_pos : 0 < oneShockVelocity g hₗ uₗ h₀ :=
    oneShockVelocity_pos_of_lt_maxDepthRoot hg hhₗ huₗ hh₀_ge hh₀_lt
  have hy_pos : 0 < froudeSq g h₀ (oneShockVelocity g hₗ uₗ h₀) := by
    rw [froudeSq_def]
    positivity
  have hsqrt_gt : 1 < Real.sqrt (1 + 8 * froudeSq g h₀ (oneShockVelocity g hₗ uₗ h₀)) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 8 * froudeSq g h₀ (oneShockVelocity g hₗ uₗ h₀)) :=
        Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hbd : (b₁ - b₀) / h₀ ≤
      (3 - Real.sqrt (1 + 8 * froudeSq g h₀ (oneShockVelocity g hₗ uₗ h₀))) / 2 := hh₀.2.1
  have hdiv_lt : (b₁ - b₀) / h₀ < 1 := by linarith
  have hmul : b₁ - b₀ < h₀ := (div_lt_one hh₀_pos).mp hdiv_lt
  linarith

/-- Continuity of the Branch 2 energy production functional on `branchTwoDomain` when
$0 < b_1 - b_0 \le \underline{h}$. -/
theorem continuousOn_damEnergyProd_branchTwo {g b₀ b₁ hₗ uₗ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) (hb : b₁ - b₀ ≤ maxDepthRoot g hₗ uₗ) :
    ContinuousOn (fun h₀ ↦ damEnergyProd g b₀ b₁ hₗ uₗ h₀ (h₀ - (b₁ - b₀)))
      (branchTwoDomain g b₀ b₁ hₗ uₗ) := by
  rcases eq_or_lt_of_le hb with hb_eq | hb_lt
  · have hsub : branchTwoDomain g b₀ b₁ hₗ uₗ ⊆ {maxDepthRoot g hₗ uₗ} := by
      intro x hx
      have hx_ge : hₗ ≤ x := (left_le_leftCriticalDepth hhₗ).trans hx.1.1
      have hx_pos : 0 < x := hhₗ.trans_le hx_ge
      have hy_nonneg : 0 ≤ froudeSq g x (oneShockVelocity g hₗ uₗ x) := by
        rw [froudeSq_def]; positivity
      have hsqrt_ge : 1 ≤ Real.sqrt (1 + 8 * froudeSq g x (oneShockVelocity g hₗ uₗ x)) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + 8 * froudeSq g x (oneShockVelocity g hₗ uₗ x)) :=
            Real.sqrt_le_sqrt (by linarith)
      have hbd : (b₁ - b₀) / x ≤
          (3 - Real.sqrt (1 + 8 * froudeSq g x (oneShockVelocity g hₗ uₗ x))) / 2 := hx.2.1
      have hx_ge_b : b₁ - b₀ ≤ x := (div_le_one hx_pos).mp (by linarith)
      obtain ⟨hmem_hat, _, _, _⟩ := criticalJumpDepth_mem_branchOneDomain hg hhₗ huₗ hb
      have hx_le : x ≤ maxDepthRoot g hₗ uₗ := hx.1.2.trans hmem_hat.1.2
      exact mem_singleton_iff.mpr (by linarith)
    exact (continuousOn_singleton _ _).mono hsub
  · have hH_Ioi : ContinuousOn (leftShockEnergyProd g b₀ hₗ uₗ) (Ioi 0) := fun _ hx ↦
      (hasDerivAt_leftShockEnergyProd (b₀ := b₀) (uₗ := uₗ) hg hhₗ hx).continuousAt
        |>.continuousWithinAt
    have hH : ContinuousOn (leftShockEnergyProd g b₀ hₗ uₗ) (branchTwoDomain g b₀ b₁ hₗ uₗ) :=
      hH_Ioi.mono fun _ hx ↦ hhₗ.trans_le ((left_le_leftCriticalDepth hhₗ).trans hx.1.1)
    have hh1 : ContinuousOn (fun h₀ : ℝ ↦ h₀ - (b₁ - b₀)) (branchTwoDomain g b₀ b₁ hₗ uₗ) :=
      continuousOn_id.sub continuousOn_const
    have hu₀ : ContinuousOn (oneShockVelocity g hₗ uₗ) (branchTwoDomain g b₀ b₁ hₗ uₗ) :=
      (continuousOn_oneShockVelocity hg hhₗ).mono fun _ hx ↦
        hhₗ.trans_le ((left_le_leftCriticalDepth hhₗ).trans hx.1.1)
    have hu₁ : ContinuousOn (fun h₀ ↦ h₀ * oneShockVelocity g hₗ uₗ h₀ / (h₀ - (b₁ - b₀)))
        (branchTwoDomain g b₀ b₁ hₗ uₗ) :=
      (continuousOn_id.mul hu₀).div hh1 fun _ hx ↦
        (branchTwoDomain_sub_pos hg hhₗ huₗ hb_lt hx).ne'
    have hQ : ContinuousOn
        (fun h₀ ↦ swEnergyFlux g b₁ ![h₀ - (b₁ - b₀),
          h₀ * oneShockVelocity g hₗ uₗ h₀ / (h₀ - (b₁ - b₀))])
        (branchTwoDomain g b₀ b₁ hₗ uₗ) := by
      have heq : (fun h₀ ↦ swEnergyFlux g b₁ ![h₀ - (b₁ - b₀),
            h₀ * oneShockVelocity g hₗ uₗ h₀ / (h₀ - (b₁ - b₀))]) =
          fun h₀ ↦ g * (h₀ * oneShockVelocity g hₗ uₗ h₀ / (h₀ - (b₁ - b₀))) *
              (h₀ - (b₁ - b₀)) * ((h₀ - (b₁ - b₀)) + b₁) +
            (h₀ - (b₁ - b₀)) *
              ((h₀ * oneShockVelocity g hₗ uₗ h₀ / (h₀ - (b₁ - b₀))) ^ 3 / 2) :=
        funext fun _ ↦ swEnergyFlux_pair g b₁ _ _
      rw [heq]
      exact (((continuousOn_const.mul hu₁).mul hh1).mul (hh1.add continuousOn_const)).add
        (hh1.mul ((hu₁.pow 3).div_const 2))
    refine ContinuousOn.congr (hH.add hQ) fun h₀ hh₀ ↦ ?_
    exact damEnergyProd_of_ne_zero _ _ _ _ _ _ (branchTwoDomain_sub_pos hg hhₗ huₗ hb_lt hh₀).ne'

end BranchDomains

/-! ### 2. Minimizer existence and branch comparison -/

section Minimizers

/-- Existence of a minimizer $h_m \in \text{branchOneDomain}$ attaining the minimum $M_1$ of the
Branch 1 energy production whenever $[b] \le \underline{h}$. -/
theorem exists_branchOne_minimizer {g b₀ b₁ hₗ uₗ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) (hb : b₁ - b₀ ≤ maxDepthRoot g hₗ uₗ) :
    ∃ hₘ ∈ branchOneDomain g b₀ b₁ hₗ uₗ,
      IsMinOn (fun h₀ ↦ damEnergyProd g b₀ b₁ hₗ uₗ h₀ (branchOneDepth g hₗ uₗ h₀))
        (branchOneDomain g b₀ b₁ hₗ uₗ) hₘ := by
  have hcomp : IsCompact (branchOneDomain g b₀ b₁ hₗ uₗ) := isCompact_branchOneDomain hg hhₗ
  have hne : (branchOneDomain g b₀ b₁ hₗ uₗ).Nonempty :=
    (branchOneDomain_nonempty_iff hg hhₗ huₗ).mpr hb
  have hcont : ContinuousOn
      (fun h₀ ↦ damEnergyProd g b₀ b₁ hₗ uₗ h₀ (branchOneDepth g hₗ uₗ h₀))
      (branchOneDomain g b₀ b₁ hₗ uₗ) :=
    (continuousOn_damEnergyProd_branchOne hg hhₗ).mono fun _ hx ↦
      hhₗ.trans_le ((left_le_leftCriticalDepth hhₗ).trans hx.1.1)
  exact hcomp.exists_isMinOn hne hcont

/-- Existence of a minimizer $h_n \in \mathcal{M}_2$ attaining the minimum $M_2$ of the Branch 2
energy production whenever $\mathcal{M}_2$ is nonempty and $[b] \le \underline{h}$. -/
theorem exists_branchTwo_minimizer {g b₀ b₁ hₗ uₗ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) (hb : b₁ - b₀ ≤ maxDepthRoot g hₗ uₗ)
    (hne : (branchTwoDomain g b₀ b₁ hₗ uₗ).Nonempty) :
    ∃ hₙ ∈ branchTwoDomain g b₀ b₁ hₗ uₗ,
      IsMinOn (fun h₀ ↦ damEnergyProd g b₀ b₁ hₗ uₗ h₀ (h₀ - (b₁ - b₀)))
        (branchTwoDomain g b₀ b₁ hₗ uₗ) hₙ :=
  (isCompact_branchTwoDomain hg hhₗ).exists_isMinOn hne
    (continuousOn_damEnergyProd_branchTwo hg hhₗ huₗ hb)

/-- Whenever $h_0 \in \text{branchOneDomain} \cap \text{branchTwoDomain}$ and $0 < b_1 - b_0$,
the Branch 2 energy production at $h_0$ dominates the Branch 1 energy production at $h_0$ (with
strict inequality when $r(h_0) < 0$ and equality when $r(h_0) = 0$). In particular, at
$h_0 = \hat{h}$ with $r(\tilde{h}) > 0$, Branch 2 coincides with Branch 1. -/
theorem damEnergyProd_branchTwo_ge_branchOne_of_nonpos {g b₀ b₁ hₗ uₗ h₀ : ℝ}
    (hg : 0 < g) (hb₀ : 0 < b₁ - b₀) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ)
    (h1 : h₀ ∈ branchOneDomain g b₀ b₁ hₗ uₗ)
    (h2 : h₀ ∈ branchTwoDomain g b₀ b₁ hₗ uₗ) :
    damEnergyProd g b₀ b₁ hₗ uₗ h₀ (branchOneDepth g hₗ uₗ h₀) ≤
      damEnergyProd g b₀ b₁ hₗ uₗ h₀ (h₀ - (b₁ - b₀)) := by
  have hh₀_ge : hₗ ≤ h₀ := (left_le_leftCriticalDepth hhₗ).trans h1.1.1
  have hh₀_pos : 0 < h₀ := hhₗ.trans_le hh₀_ge
  rcases eq_or_lt_of_le h1.1.2 with rfl | hh₀_lt
  · have hr0 : jumpRootResid g b₀ b₁ hₗ uₗ (maxDepthRoot g hₗ uₗ) ≤ 0 := h1.2
    rw [jumpRootResid_maxDepthRoot hg hhₗ huₗ] at hr0
    have hge_b : b₁ - b₀ ≤ maxDepthRoot g hₗ uₗ := by linarith
    have hle_b : maxDepthRoot g hₗ uₗ ≤ b₁ - b₀ := by
      by_contra hlt_b
      push Not at hlt_b
      have hhat_lt := criticalJumpDepth_lt_maxDepthRoot_of_lt (b₀ := b₀) (b₁ := b₁) hg hhₗ huₗ hlt_b
      linarith [h2.1.2]
    have heq : maxDepthRoot g hₗ uₗ - (b₁ - b₀) = 0 := by linarith
    rw [heq, branchOneDepth_maxDepthRoot hg hhₗ huₗ]
  · have hu₀_pos : 0 < oneShockVelocity g hₗ uₗ h₀ :=
      oneShockVelocity_pos_of_lt_maxDepthRoot hg hhₗ huₗ hh₀_ge hh₀_lt
    have hh₁_pos : 0 < branchOneDepth g hₗ uₗ h₀ :=
      branchOneDepth_pos_of_lt_maxDepthRoot hg hhₗ huₗ hh₀_ge hh₀_lt
    have hy_pos : 0 < froudeSq g h₀ (oneShockVelocity g hₗ uₗ h₀) := by
      rw [froudeSq_def]; positivity
    have hsqrt_gt : 1 < Real.sqrt (1 + 8 * froudeSq g h₀ (oneShockVelocity g hₗ uₗ h₀)) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + 8 * froudeSq g h₀ (oneShockVelocity g hₗ uₗ h₀)) :=
          Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hbd : (b₁ - b₀) / h₀ ≤
        (3 - Real.sqrt (1 + 8 * froudeSq g h₀ (oneShockVelocity g hₗ uₗ h₀))) / 2 := h2.2.1
    have hdiv_lt : (b₁ - b₀) / h₀ < 1 := by linarith
    have hb₁ : b₁ - b₀ < h₀ := (div_lt_one hh₀_pos).mp hdiv_lt
    have hex : b₁ - b₀ ≤
        (h₀ / 2) * (3 - Real.sqrt (1 + 8 * froudeSq g h₀ (oneShockVelocity g hₗ uₗ h₀))) := by
      have hmul := (div_le_iff₀ hh₀_pos).mp hbd
      linarith
    have hopt_eq : optimalRightDepth g b₀ b₁ h₀ (oneShockVelocity g hₗ uₗ h₀) =
        branchOneDepth g hₗ uₗ h₀ := by
      rw [optimalRightDepth_def, ← branchOneDepth_def]
      have hres : branchOneDepth g hₗ uₗ h₀ ≤ h₀ - (b₁ - b₀) := by
        have := h1.2
        rw [jumpRootResid_def, ← branchOneDepth_def] at this
        linarith
      exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hres)
    have hsub_pos : 0 < h₀ - (b₁ - b₀) := sub_pos.mpr hb₁
    have hχ_nonneg :
        0 ≤ shadowWaveChi g b₀ b₁ h₀ (oneShockVelocity g hₗ uₗ h₀) (h₀ - (b₁ - b₀)) := by
      have hlow : (h₀ / 2) *
          (Real.sqrt (1 + 8 * froudeSq g h₀ (oneShockVelocity g hₗ uₗ h₀)) - 1) ≤
            h₀ - (b₁ - b₀) := by linarith
      exact (shadowWaveChi_nonneg_iff hg (sub_pos.mp hb₀) hh₀_pos hu₀_pos
        hsub_pos (by linarith)).mpr hlow
    have hRH := isStationaryShadowWaveRH_of_shadowWaveChi hg hsub_pos (sub_pos.mp hb₀).ne'
      hχ_nonneg
    have hadm : IsJumpEntropyAdmissible b₀ b₁ ![h₀, oneShockVelocity g hₗ uₗ h₀]
        ![h₀ - (b₁ - b₀), h₀ * oneShockVelocity g hₗ uₗ h₀ / (h₀ - (b₁ - b₀))] := by
      rw [isJumpEntropyAdmissible_iff]
      simp only [Matrix.cons_val_zero]
      linarith
    have hmin := (existsUnique_optimal_right_state hg hb₀ hb₁ hu₀_pos hex).2.2.2.2
      (h₀ - (b₁ - b₀)) (h₀ * oneShockVelocity g hₗ uₗ h₀ / (h₀ - (b₁ - b₀)))
      hsub_pos hadm ⟨_, hRH⟩
    have hV_eq : optimalRightState g b₀ b₁ h₀ (oneShockVelocity g hₗ uₗ h₀) =
        ![branchOneDepth g hₗ uₗ h₀,
          h₀ * oneShockVelocity g hₗ uₗ h₀ / branchOneDepth g hₗ uₗ h₀] := by
      rw [optimalRightState_def, hopt_eq]
      dsimp only
      rw [jumpRightVelocity_of_ne_zero _ _ hh₁_pos.ne']
    rw [damEnergyProd_of_ne_zero _ _ _ _ _ _ hh₁_pos.ne',
      damEnergyProd_of_ne_zero _ _ _ _ _ _ hsub_pos.ne', ← hV_eq]
    exact add_le_add_right hmin.1 _

end Minimizers

/-! ### 3. Regularized energy production rate -/

section RegularizedEnergyRate

/-- At the vacuum limit state $(0, u_m)$, the shallow-water energy flux vanishes:
$Q_{b_1}(0, u_m) = 0$. -/
theorem swEnergyFlux_vacuum (g b₁ uₘ : ℝ) :
    swEnergyFlux g b₁ ![0, uₘ] = 0 := by
  simp [swEnergyFlux_pair]

/-- As $\varepsilon \to 0^+$, the total local shock energy production across the left $1$-shock
plus the two $\pm \frac{\varepsilon}{2}$ discontinuities of the stationary shadow wave converges
to `damEnergyProd g b₀ b₁ hₗ uₗ h₀ h₁ - swEnergyFlux g b₀ ![hₗ, uₗ]`. -/
theorem tendsto_dam_total_shockEnergyProduction
    (g b₀ bm b₁ hₗ uₗ h₀ h₁ χ : ℝ) :
    let u₀ := oneShockVelocity g hₗ uₗ h₀
    let u₁ := jumpRightVelocity h₀ u₀ h₁
    let c₁ := oneShockSpeed g hₗ uₗ h₀
    Tendsto
      (fun ε ↦
        shockEnergyProduction g b₀ b₀ c₁ ![hₗ, uₗ] ![h₀, u₀] +
          (shockEnergyProduction g b₀ bm (-ε / 2) ![h₀, u₀] ![χ, 0] +
            shockEnergyProduction g bm b₁ (ε / 2) ![χ, 0] ![h₁, u₁]))
      (𝓝[>] 0)
      (𝓝 (damEnergyProd g b₀ b₁ hₗ uₗ h₀ h₁ - swEnergyFlux g b₀ ![hₗ, uₗ])) := by
  intro u₀ u₁ c₁
  have hsdw := tendsto_shadowWave_shockEnergyProduction g b₀ bm b₁ χ ![h₀, u₀] ![h₁, u₁]
  have hid :
      shockEnergyProduction g b₀ b₀ c₁ ![hₗ, uₗ] ![h₀, u₀] +
          (swEnergyFlux g b₁ ![h₁, u₁] - swEnergyFlux g b₀ ![h₀, u₀]) =
        damEnergyProd g b₀ b₁ hₗ uₗ h₀ h₁ - swEnergyFlux g b₀ ![hₗ, uₗ] := by
    rw [shockEnergyProduction_def, damEnergyProd_def, leftShockEnergyProd_def]
    dsimp only [c₁, u₀, u₁]
    ring
  rw [← hid]
  exact tendsto_const_nhds.add hsdw

end RegularizedEnergyRate

end Papers.arxiv_2502_08329
