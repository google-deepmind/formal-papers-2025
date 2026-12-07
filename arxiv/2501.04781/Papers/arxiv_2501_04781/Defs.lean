/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Maximiliano Lioi,
   Emilio Vilches, "Inexact Catching-Up Algorithm for Moreau's Sweeping Processes",
   arXiv:2501.04781, https://arxiv.org/abs/2501.04781. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.LocallyConvex.WeakSpace

import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Definitions and Basic Properties for Inexact Catching-Up Algorithms

Core definitions and elementary properties from Sections 2 and 3 of Garrido–Lioi–Vilches
(`arXiv:2501.04781`):

1. **Ball-compactness and tubular enlargements**: `isBallCompact`, `enlargement` $U_\rho(S)$,
   and `scaledEnlargement` $U_\rho^\gamma(S)$.
2. **Proximal subdifferentials and proximal normal cones**: `proximalSubdiff` $\partial_P f(x)$,
   `proximalNormalCone` $N^P(S; x)$, the unit-ball distance identity
   $N^P(S; x) \cap \mathbb{B} = \partial_P d_S(x)$, and inclusions into
   `VariationalAnalysis.clarkeGradSubdiff` and `VariationalAnalysis.clarkeNormalCone`.
3. **Uniform prox-regularity and subsmoothness**: `IsUniformlyProxRegular`, `IsSubsmoothAt`,
   `IsSubsmooth`, `IsUniformlySubsmooth`, and `IsEquiUniformlySubsmooth`.
4. **Approximate projections**: `approxProj` $\mathrm{proj}_S^\varepsilon(x)$,
   `approxProjEtaWith`, and `approxProjEta` $\mathrm{proj}_S^{\varepsilon,\eta}(x)$,
   with the distance sandwich (`infDist_le_infDist_add_eta`) and Minkowski-ball inclusions
   (`approxProj_subset_approxProjEta`, `approxProjEta_subset_approxProj_add_closedBall`).
5. **Sweeping process and inexact catching-up scheme**: `IsSweepingProcessSol`, `gridTime`,
   `gridStepLeft` ($\delta_n$), `gridStepRight` ($\theta_n$), `inexactCatchingUpInterp`,
   `IsInexactCatchingUpSeq`, `HypF1`, `HypF2`, and `HypF3`.

## Main declarations

- `Papers.arxiv_2501_04781.isBallCompact`, `Papers.arxiv_2501_04781.enlargement`,
  `Papers.arxiv_2501_04781.scaledEnlargement`.
- `Papers.arxiv_2501_04781.proximalSubdiff`, `Papers.arxiv_2501_04781.proximalNormalCone`,
  `Papers.arxiv_2501_04781.proximalNormalCone_inter_closedBall_eq_proximalSubdiff_infDist`,
  `Papers.arxiv_2501_04781.proximalNormalCone_subset_clarkeNormalCone`.
- `Papers.arxiv_2501_04781.IsUniformlyProxRegular`, `Papers.arxiv_2501_04781.IsSubsmoothAt`,
  `Papers.arxiv_2501_04781.IsSubsmooth`, `Papers.arxiv_2501_04781.IsUniformlySubsmooth`,
  `Papers.arxiv_2501_04781.IsEquiUniformlySubsmooth`.
- `Papers.arxiv_2501_04781.approxProj`, `Papers.arxiv_2501_04781.approxProjEtaWith`,
  `Papers.arxiv_2501_04781.approxProjEta`, `Papers.arxiv_2501_04781.infDist_le_infDist_add_eta`,
  `Papers.arxiv_2501_04781.approxProjEta_subset_approxProj_add_closedBall`.
- `Papers.arxiv_2501_04781.IsSweepingProcessSol`,
  `Papers.arxiv_2501_04781.inexactCatchingUpInterp`,
  `Papers.arxiv_2501_04781.IsInexactCatchingUpSeq`, `Papers.arxiv_2501_04781.HypF1`,
  `Papers.arxiv_2501_04781.HypF2`, `Papers.arxiv_2501_04781.HypF3`.

## Source correspondence

- `Inexact_Catching-Up_Algorithm_for_Moreau_s_Sweeping_Processes_arxiv.tex` (`arXiv:2501.04781`):
  - Section 2: `isBallCompact`, `enlargement`, `scaledEnlargement`, `proximalSubdiff`,
    `proximalNormalCone`, `IsUniformlyProxRegular` (Definition 2.1), `IsSubsmoothAt`,
    `IsSubsmooth`, `IsUniformlySubsmooth`, `IsEquiUniformlySubsmooth` (Definition 2.3),
    `approxProj`, `approxProjEta` (Definition 2.5), `infDist_le_infDist_add_eta` (Lemma 2.6),
    `approxProjEta_subset_approxProj_add_closedBall` (Proposition 2.7).
  - Section 3: `IsSweepingProcessSol` (Eq. (6)), `inexactCatchingUpInterp`
    (Eq. (7)), `IsInexactCatchingUpSeq` (Eq. (8)),
    `HypF1` ($\mathcal{H}_1^F$), `HypF2` ($\mathcal{H}_2^F$), `HypF3` ($\mathcal{H}_3^F$).

## Formalization Notes

None.
-/

public section

open Filter intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2501_04781

/-! ### Ball-Compactness and Enlargements -/

section BallCompactAndEnlargements

variable {H : Type*} [NormedAddCommGroup H]

/-- A subset `S : Set H` is *ball-compact* if `S ∩ Metric.closedBall 0 r` is compact for all
`r > 0`. -/
@[expose]
def isBallCompact (S : Set H) : Prop :=
  ∀ r : ℝ, 0 < r → IsCompact (S ∩ Metric.closedBall 0 r)

/-- Definitional unfolding of `isBallCompact`. -/
theorem isBallCompact_def (S : Set H) :
    isBallCompact S = ∀ r : ℝ, 0 < r → IsCompact (S ∩ Metric.closedBall 0 r) := rfl

/-- Logical characterization of `isBallCompact`. -/
@[grind =]
theorem isBallCompact_iff {S : Set H} :
    isBallCompact S ↔ ∀ r : ℝ, 0 < r → IsCompact (S ∩ Metric.closedBall 0 r) := Iff.rfl

/-- Every ball-compact subset of a real normed space is closed. -/
theorem isBallCompact.isClosed {S : Set H} (hS : isBallCompact S) : IsClosed S := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hlim
  obtain ⟨C, hC⟩ := (hlim.cauchySeq.isBounded_range).exists_norm_le
  set r : ℝ := max 1 (max C ‖x‖)
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hu_mem : ∀ n, u n ∈ S ∩ Metric.closedBall 0 r := fun n ↦
    ⟨hu n, Metric.mem_closedBall.mpr <| by
      rw [dist_zero_right]
      exact (hC (u n) ⟨n, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  exact ((hS r hr).isClosed.mem_of_tendsto hlim (Eventually.of_forall hu_mem)).1

/-- Any compact set is ball-compact. -/
theorem isBallCompact_of_isCompact {S : Set H} (hS : IsCompact S) : isBallCompact S :=
  fun _ _ ↦ hS.inter_right Metric.isClosed_closedBall

/-- In a finite-dimensional real normed space, every closed set is ball-compact. -/
theorem isBallCompact_of_isClosed_finiteDimensional [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {S : Set H} (hS : IsClosed S) : isBallCompact S :=
  fun _ _ ↦ (isCompact_closedBall (0 : H) _).inter_left hS

/-- The `ρ`-enlargement `U_ρ(S) = {x | Metric.infEDist x S < ρ}` for `ρ : ℝ≥0∞`. -/
@[expose]
def enlargement (ρ : ℝ≥0∞) (S : Set H) : Set H :=
  {x : H | Metric.infEDist x S < ρ}

/-- Definitional unfolding of `enlargement`. -/
theorem enlargement_def (ρ : ℝ≥0∞) (S : Set H) :
    enlargement ρ S = {x : H | Metric.infEDist x S < ρ} := rfl

/-- Membership characterization for `enlargement`. -/
@[simp, grind =]
theorem mem_enlargement_iff {ρ : ℝ≥0∞} {S : Set H} {x : H} :
    x ∈ enlargement ρ S ↔ Metric.infEDist x S < ρ := Iff.rfl

/-- Metric distance characterization of `enlargement (ENNReal.ofReal r) S` for nonempty `S` and
`0 < r`. -/
theorem mem_enlargement_ofReal_iff {S : Set H} (hS : S.Nonempty) {r : ℝ} (hr : 0 < r) {x : H} :
    x ∈ enlargement (ENNReal.ofReal r) S ↔ Metric.infDist x S < r := by
  rw [mem_enlargement_iff, ← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hS)]
  exact ENNReal.ofReal_lt_ofReal_iff hr

/-- The `γ ρ`-enlargement `U_ρ^γ(S) = {x | Metric.infEDist x S < ENNReal.ofReal γ * ρ}`. -/
@[expose]
def scaledEnlargement (γ : ℝ) (ρ : ℝ≥0∞) (S : Set H) : Set H :=
  {x : H | Metric.infEDist x S < ENNReal.ofReal γ * ρ}

/-- Definitional unfolding of `scaledEnlargement`. -/
theorem scaledEnlargement_def (γ : ℝ) (ρ : ℝ≥0∞) (S : Set H) :
    scaledEnlargement γ ρ S = {x : H | Metric.infEDist x S < ENNReal.ofReal γ * ρ} := rfl

/-- Membership characterization for `scaledEnlargement`. -/
@[simp, grind =]
theorem mem_scaledEnlargement_iff {γ : ℝ} {ρ : ℝ≥0∞} {S : Set H} {x : H} :
    x ∈ scaledEnlargement γ ρ S ↔ Metric.infEDist x S < ENNReal.ofReal γ * ρ := Iff.rfl

/-- Metric distance characterization of `scaledEnlargement γ (ENNReal.ofReal r) S` for nonempty
`S`, `0 < γ`, and `0 < r`. -/
theorem mem_scaledEnlargement_ofReal_iff {S : Set H} (hS : S.Nonempty) {γ r : ℝ}
    (hγ : 0 < γ) (hr : 0 < r) {x : H} :
    x ∈ scaledEnlargement γ (ENNReal.ofReal r) S ↔ Metric.infDist x S < γ * r := by
  rw [mem_scaledEnlargement_iff, ← ENNReal.ofReal_mul hγ.le]
  exact mem_enlargement_ofReal_iff hS (mul_pos hγ hr)

/-- For `γ < 1` and `0 < ρ`, `scaledEnlargement γ ρ S ⊆ enlargement ρ S`. -/
theorem scaledEnlargement_subset_enlargement {γ : ℝ} {ρ : ℝ≥0∞} (S : Set H)
    (hγ : γ < 1) (hρ : 0 < ρ) :
    scaledEnlargement γ ρ S ⊆ enlargement ρ S := by
  intro x hx
  rw [mem_scaledEnlargement_iff] at hx
  rw [mem_enlargement_iff]
  rcases eq_top_or_lt_top ρ with rfl | hρ_top
  · exact lt_of_lt_of_le hx le_top
  · have hlt : ENNReal.ofReal γ < 1 := ENNReal.ofReal_lt_one.mpr hγ
    calc Metric.infEDist x S < ENNReal.ofReal γ * ρ := hx
      _ < 1 * ρ := ENNReal.mul_lt_mul_left hρ.ne' hρ_top.ne hlt
      _ = ρ := one_mul ρ

end BallCompactAndEnlargements

/-! ### Proximal Subdifferentials, Proximal Normal Cones, and Regularity Classes -/

section ProximalAndSubsmooth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The proximal subdifferential `∂_P f(x)` of `f : H → ℝ` at `x : H`. -/
@[expose]
def proximalSubdiff (f : H → ℝ) (x : H) : Set H :=
  {ζ : H | ∃ σ ≥ (0 : ℝ), ∃ η > (0 : ℝ),
    ∀ y ∈ Metric.ball x η, f y ≥ f x + ⟪ζ, y - x⟫ - σ * ‖y - x‖ ^ 2}

/-- Definitional unfolding of `proximalSubdiff`. -/
theorem proximalSubdiff_def (f : H → ℝ) (x : H) :
    proximalSubdiff f x = {ζ : H | ∃ σ ≥ (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ y ∈ Metric.ball x η, f y ≥ f x + ⟪ζ, y - x⟫ - σ * ‖y - x‖ ^ 2} := rfl

/-- Membership characterization for `proximalSubdiff`. -/
@[grind =]
theorem mem_proximalSubdiff_iff {f : H → ℝ} {x ζ : H} :
    ζ ∈ proximalSubdiff f x ↔ ∃ σ ≥ (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ y ∈ Metric.ball x η, f y ≥ f x + ⟪ζ, y - x⟫ - σ * ‖y - x‖ ^ 2 := Iff.rfl

/-- The proximal normal cone `N^P(S; x)` to `S : Set H` at `x : H`. -/
@[expose]
def proximalNormalCone (S : Set H) (x : H) : Set H :=
  {ζ : H | x ∈ S ∧ ∃ σ ≥ (0 : ℝ), ∃ η > (0 : ℝ),
    ∀ y ∈ S ∩ Metric.ball x η, ⟪ζ, y - x⟫ ≤ σ * ‖y - x‖ ^ 2}

/-- Definitional unfolding of `proximalNormalCone`. -/
theorem proximalNormalCone_def (S : Set H) (x : H) :
    proximalNormalCone S x = {ζ : H | x ∈ S ∧ ∃ σ ≥ (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ y ∈ S ∩ Metric.ball x η, ⟪ζ, y - x⟫ ≤ σ * ‖y - x‖ ^ 2} := rfl

/-- Membership characterization for `proximalNormalCone`. -/
@[grind =]
theorem mem_proximalNormalCone_iff {S : Set H} {x ζ : H} :
    ζ ∈ proximalNormalCone S x ↔ x ∈ S ∧ ∃ σ ≥ (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ y ∈ S ∩ Metric.ball x η, ⟪ζ, y - x⟫ ≤ σ * ‖y - x‖ ^ 2 := Iff.rfl

/-- Outside `S`, `proximalNormalCone S x` is empty. -/
theorem proximalNormalCone_of_notMem {S : Set H} {x : H} (hx : x ∉ S) :
    proximalNormalCone S x = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hζ ↦ hx hζ.1

/-- Zero belongs to `proximalNormalCone S x` if and only if `x ∈ S`. -/
@[grind =]
theorem zero_mem_proximalNormalCone_iff {S : Set H} {x : H} :
    (0 : H) ∈ proximalNormalCone S x ↔ x ∈ S := by
  refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, 0, le_rfl, 1, zero_lt_one, fun y _ ↦ by simp⟩⟩

/-- `proximalNormalCone S x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_proximalNormalCone {S : Set H} {x ζ : H} {c : ℝ} (hc : 0 ≤ c)
    (hζ : ζ ∈ proximalNormalCone S x) : c • ζ ∈ proximalNormalCone S x := by
  obtain ⟨hx, σ, hσ, η, hη, hbound⟩ := hζ
  refine ⟨hx, c * σ, mul_nonneg hc hσ, η, hη, fun y hy ↦ ?_⟩
  rw [real_inner_smul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound y hy) hc

/-- Every proximal normal to `S` at `x ∈ S` belongs to the Clarke normal cone
`VariationalAnalysis.clarkeNormalCone S x`. -/
theorem proximalNormalCone_subset_clarkeNormalCone (S : Set H) (x : H) :
    proximalNormalCone S x ⊆ VariationalAnalysis.clarkeNormalCone S x := by
  intro ζ hζ
  obtain ⟨hx, σ, hσ, η, hη, hbound⟩ := hζ
  rw [VariationalAnalysis.mem_clarkeNormalCone_iff, Metric.mem_polarCone_iff]
  refine ⟨hx, fun v hv ↦ ?_⟩
  rw [VariationalAnalysis.mem_clarkeTangentCone_iff] at hv
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := min (min (η / (2 * (‖v‖ + 1))) (ε / (2 * (‖ζ‖ + 1))))
    (ε / (2 * (σ + 1) * (‖v‖ + 1) ^ 2 + 1))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ η / (2 * (‖v‖ + 1)) := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ ε / (2 * (‖ζ‖ + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ ε / (2 * (σ + 1) * (‖v‖ + 1) ^ 2 + 1) := min_le_right _ _
  obtain ⟨P, hP, Q, hQ, hPQ⟩ :=
    Filter.eventually_prod_iff.1 (hv.2 (min 1 δ) (lt_min zero_lt_one hδ_pos))
  have hQ' : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ Q s ∧ s < δ :=
    Filter.eventually_and.2 ⟨eventually_nhdsWithin_of_forall fun _ hs ↦ hs,
      Filter.eventually_and.2 ⟨hQ, nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos)⟩⟩
  obtain ⟨s, hs_pos, hsQ, hs_lt⟩ := hQ'.exists
  obtain ⟨w', hw'_norm, hxw'S⟩ := hPQ (mem_of_mem_nhdsWithin hx hP) hsQ
  have hw'_lt_δ : ‖w' - v‖ < δ := lt_of_lt_of_le hw'_norm (min_le_right _ _)
  have hw'_le : ‖w'‖ ≤ ‖v‖ + 1 := by
    have hw'_lt_one : ‖w' - v‖ < 1 := lt_of_lt_of_le hw'_norm (min_le_left _ _)
    linarith [norm_sub_norm_le w' v]
  have hsw'_lt : s * ‖w'‖ < η := by
    have h1 : s * ‖w'‖ ≤ δ * (‖v‖ + 1) :=
      mul_le_mul hs_lt.le hw'_le (norm_nonneg _) hδ_pos.le
    have h2 : δ * (‖v‖ + 1) ≤ η / 2 := by
      calc δ * (‖v‖ + 1) ≤ (η / (2 * (‖v‖ + 1))) * (‖v‖ + 1) :=
            mul_le_mul_of_nonneg_right hδ1 (by positivity)
        _ = η / 2 := by
            have hd : (η / (2 * (‖v‖ + 1))) * (2 * (‖v‖ + 1)) = η :=
              div_mul_cancel₀ η (by positivity : (2 * (‖v‖ + 1) : ℝ) ≠ 0)
            linear_combination (1 / 2 : ℝ) * hd
    linarith
  have hball : x + s • w' ∈ S ∩ Metric.ball x η := by
    refine ⟨hxw'S, Metric.mem_ball.mpr ?_⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le]
    exact hsw'_lt
  have hb := hbound (x + s • w') hball
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs_pos.le,
    mul_pow, ← mul_assoc] at hb
  have hb' : ⟪ζ, w'⟫ ≤ σ * s * ‖w'‖ ^ 2 :=
    le_of_mul_le_mul_left (by linarith) hs_pos
  have h1 : ⟪ζ, v - w'⟫ ≤ ε / 2 := by
    calc ⟪ζ, v - w'⟫ ≤ ‖ζ‖ * ‖v - w'‖ := real_inner_le_norm ζ (v - w')
      _ ≤ (‖ζ‖ + 1) * δ := by
          rw [norm_sub_rev]
          exact mul_le_mul (by linarith) hw'_lt_δ.le (norm_nonneg _) (by positivity)
      _ ≤ (‖ζ‖ + 1) * (ε / (2 * (‖ζ‖ + 1))) := mul_le_mul_of_nonneg_left hδ2 (by positivity)
      _ = ε / 2 := by
          have hd : (ε / (2 * (‖ζ‖ + 1))) * (2 * (‖ζ‖ + 1)) = ε :=
            div_mul_cancel₀ ε (by positivity : (2 * (‖ζ‖ + 1) : ℝ) ≠ 0)
          linear_combination (1 / 2 : ℝ) * hd
  have h2 : σ * s * ‖w'‖ ^ 2 ≤ ε / 2 := by
    have hσ1 : σ ≤ σ + 1 := by linarith
    have h2a : σ * s * ‖w'‖ ^ 2 ≤ (σ + 1) * δ * (‖v‖ + 1) ^ 2 := by gcongr
    have h2b : (σ + 1) * δ * (‖v‖ + 1) ^ 2 ≤
        (δ / 2) * (2 * (σ + 1) * (‖v‖ + 1) ^ 2 + 1) := by
      nlinarith [sq_nonneg (‖v‖ + 1)]
    have h2c : (δ / 2) * (2 * (σ + 1) * (‖v‖ + 1) ^ 2 + 1) ≤ ε / 2 := by
      calc (δ / 2) * (2 * (σ + 1) * (‖v‖ + 1) ^ 2 + 1)
          ≤ ((ε / (2 * (σ + 1) * (‖v‖ + 1) ^ 2 + 1)) / 2) *
              (2 * (σ + 1) * (‖v‖ + 1) ^ 2 + 1) := by gcongr
        _ = ε / 2 := by
            have hd : (ε / (2 * (σ + 1) * (‖v‖ + 1) ^ 2 + 1)) *
                (2 * (σ + 1) * (‖v‖ + 1) ^ 2 + 1) = ε :=
              div_mul_cancel₀ ε (by positivity : (2 * (σ + 1) * (‖v‖ + 1) ^ 2 + 1 : ℝ) ≠ 0)
            linear_combination (1 / 2 : ℝ) * hd
    linarith
  have hsplit : ⟪ζ, v⟫ = ⟪ζ, w'⟫ + ⟪ζ, v - w'⟫ := by rw [← inner_add_right, add_sub_cancel]
  linarith

/-- Characterization
`N^P(S; x) ∩ Metric.closedBall 0 1 = proximalSubdiff (fun z ↦ Metric.infDist z S) x` for `x ∈ S`. -/
theorem proximalNormalCone_inter_closedBall_eq_proximalSubdiff_infDist {S : Set H} {x : H}
    (hx : x ∈ S) :
    proximalNormalCone S x ∩ Metric.closedBall 0 1 =
      proximalSubdiff (fun z ↦ Metric.infDist z S) x := by
  ext ζ
  simp only [mem_inter_iff, mem_proximalNormalCone_iff, Metric.mem_closedBall, dist_zero_right,
    mem_proximalSubdiff_iff, Metric.infDist_zero_of_mem hx, zero_add]
  refine ⟨fun ⟨⟨_, σ, hσ, η, hη, hbound⟩, hnorm⟩ ↦ ?_, fun ⟨σ, hσ, η, hη, hbound⟩ ↦ ?_⟩
  · refine ⟨6 * σ, by positivity, η / 2, half_pos hη, fun y hy ↦ ?_⟩
    have hy_norm : ‖y - x‖ < η / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hgap : 0 < η - 2 * ‖y - x‖ := by linarith
    let δ : ℝ := min (min 1 ((η - 2 * ‖y - x‖) / 2)) (ε / (4 * σ + 2))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨s', hs'S, hys'⟩ := (Metric.infDist_lt_iff ⟨x, hx⟩).1 (lt_add_of_pos_right _ hδ)
    rw [dist_eq_norm] at hys'
    have hdy_le : Metric.infDist y S ≤ ‖y - x‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hx
    have htri : ‖s' - x‖ ≤ ‖y - s'‖ + ‖y - x‖ := by
      rw [norm_sub_rev y s']; exact norm_sub_le_norm_sub_add_norm_sub s' y x
    have hδ_le_gap : δ ≤ (η - 2 * ‖y - x‖) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hs'_ball : s' ∈ S ∩ Metric.ball x η := by
      refine ⟨hs'S, Metric.mem_ball.mpr ?_⟩
      rw [dist_eq_norm]
      linarith
    have hsq_s'x : ‖s' - x‖ ^ 2 ≤ 2 * ‖y - s'‖ ^ 2 + 2 * ‖y - x‖ ^ 2 := by
      nlinarith [sq_nonneg (‖y - s'‖ - ‖y - x‖), norm_nonneg (y - s'), norm_nonneg (y - x),
        norm_nonneg (s' - x)]
    have h1 : ⟪ζ, y - x⟫ ≤ ‖y - s'‖ + σ * ‖s' - x‖ ^ 2 := by
      have hsplit : ⟪ζ, y - x⟫ = ⟪ζ, y - s'⟫ + ⟪ζ, s' - x⟫ := by
        rw [← inner_add_right, sub_add_sub_cancel]
      have hcs : ⟪ζ, y - s'⟫ ≤ ‖y - s'‖ :=
        (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hnorm)
      linarith [hbound s' hs'_ball]
    have hδ_le_1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le_eps : δ ≤ ε / (4 * σ + 2) := min_le_right _ _
    have hys'_sq2 : ‖y - s'‖ ^ 2 ≤ 2 * ‖y - x‖ ^ 2 + 2 * δ ^ 2 := by
      have hd_nonneg := Metric.infDist_nonneg (x := y) (s := S)
      nlinarith [sq_nonneg (Metric.infDist y S - δ), norm_nonneg (y - s')]
    have herr : δ + 4 * σ * δ ^ 2 ≤ ε := by
      have hsq_le : δ ^ 2 ≤ δ := by nlinarith
      calc δ + 4 * σ * δ ^ 2 ≤ δ * (4 * σ + 2) := by nlinarith
        _ ≤ (ε / (4 * σ + 2)) * (4 * σ + 2) := mul_le_mul_of_nonneg_right hδ_le_eps (by positivity)
        _ = ε := div_mul_cancel₀ _ (by positivity : (4 * σ + 2 : ℝ) ≠ 0)
    have hσ_mul : σ * ‖s' - x‖ ^ 2 ≤ 6 * σ * ‖y - x‖ ^ 2 + 4 * σ * δ ^ 2 := by
      calc σ * ‖s' - x‖ ^ 2 ≤ σ * (2 * ‖y - s'‖ ^ 2 + 2 * ‖y - x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_s'x hσ
        _ ≤ σ * (2 * (2 * ‖y - x‖ ^ 2 + 2 * δ ^ 2) + 2 * ‖y - x‖ ^ 2) := by gcongr
        _ = 6 * σ * ‖y - x‖ ^ 2 + 4 * σ * δ ^ 2 := by ring
    linarith
  · refine ⟨⟨hx, σ, hσ, η, hη, fun y ⟨hyS, hyBall⟩ ↦ ?_⟩, ?_⟩
    · have hb := hbound y hyBall
      rw [Metric.infDist_zero_of_mem hyS] at hb
      linarith
    · by_cases hζ0 : ζ = 0
      · simp [hζ0]
      · have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
        have h_imp : ∀ ε : ℝ, 0 < ε → ‖ζ‖ ≤ 1 + ε := by
          intro ε hε
          let t : ℝ := min (η / (2 * ‖ζ‖)) (ε / ((σ + 1) * ‖ζ‖))
          have ht_pos : 0 < t := by dsimp [t]; positivity
          have ht_ball : x + t • ζ ∈ Metric.ball x η := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg ht_pos.le]
            calc t * ‖ζ‖ ≤ (η / (2 * ‖ζ‖)) * ‖ζ‖ :=
                  mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
              _ = η / 2 := by
                  have hd : (η / (2 * ‖ζ‖)) * (2 * ‖ζ‖) = η :=
                    div_mul_cancel₀ η (by positivity : (2 * ‖ζ‖ : ℝ) ≠ 0)
                  linear_combination (1 / 2 : ℝ) * hd
              _ < η := half_lt_self hη
          have hb := hbound (x + t • ζ) ht_ball
          have hdist_le : Metric.infDist (x + t • ζ) S ≤ t * ‖ζ‖ := by
            calc Metric.infDist (x + t • ζ) S ≤ dist (x + t • ζ) x :=
                  Metric.infDist_le_dist_of_mem hx
              _ = t * ‖ζ‖ := by
                  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
          rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
            Real.norm_of_nonneg ht_pos.le] at hb
          have hb1 : t * ‖ζ‖ ^ 2 ≤ t * ‖ζ‖ + σ * (t * ‖ζ‖) ^ 2 := by linarith
          have hb2 : ‖ζ‖ ^ 2 ≤ ‖ζ‖ + σ * t * ‖ζ‖ ^ 2 := by
            have hmul : t * ‖ζ‖ ^ 2 ≤ t * (‖ζ‖ + σ * t * ‖ζ‖ ^ 2) := by linarith
            exact le_of_mul_le_mul_left hmul ht_pos
          have hb3 : ‖ζ‖ ≤ 1 + σ * t * ‖ζ‖ := by
            have hmul : ‖ζ‖ * ‖ζ‖ ≤ ‖ζ‖ * (1 + σ * t * ‖ζ‖) := by
              linarith [show ‖ζ‖ * ‖ζ‖ = ‖ζ‖ ^ 2 by ring,
                show ‖ζ‖ * (1 + σ * t * ‖ζ‖) = ‖ζ‖ + σ * t * ‖ζ‖ ^ 2 by ring]
            exact le_of_mul_le_mul_left hmul hζ_pos
          have hst : σ * t * ‖ζ‖ ≤ ε := by
            have hσ_le : σ ≤ σ + 1 := by linarith
            have ht_le : t ≤ ε / ((σ + 1) * ‖ζ‖) := min_le_right _ _
            calc σ * t * ‖ζ‖ ≤ (σ + 1) * (ε / ((σ + 1) * ‖ζ‖)) * ‖ζ‖ := by gcongr
              _ = ε := by
                  have hd : (ε / ((σ + 1) * ‖ζ‖)) * ((σ + 1) * ‖ζ‖) = ε :=
                    div_mul_cancel₀ ε (by positivity : ((σ + 1) * ‖ζ‖ : ℝ) ≠ 0)
                  linear_combination hd
          linarith
        exact le_of_forall_pos_le_add h_imp

/-- Every proximal subgradient of `Metric.infDist · S` at `x` belongs to the Hilbert-space Clarke
generalized gradient `VariationalAnalysis.clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x`. -/
theorem proximalSubdiff_infDist_subset_clarkeGradSubdiff (S : Set H) (x : H) :
    proximalSubdiff (fun z ↦ Metric.infDist z S) x ⊆
      VariationalAnalysis.clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x := by
  intro ζ hζ
  obtain ⟨σ, hσ, η, hη, hbound⟩ := hζ
  rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le]
  intro v
  by_cases hv0 : v = 0
  · simp [hv0, VariationalAnalysis.clarkeDirDeriv_zero_right]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hlip_dist : VariationalAnalysis.IsLocallyLipschitzWithAt 1
        (fun z : H ↦ Metric.infDist z S) x :=
      ⟨zero_le_one, Set.univ, univ_mem, fun y _ z _ ↦ by
        simpa [one_mul, dist_eq_norm, Real.dist_eq] using
          (Metric.lipschitz_infDist_pt S).dist_le_mul y z⟩
    have hle : ∀ ε : ℝ, 0 < ε → (⟪ζ, v⟫ : EReal) ≤
        VariationalAnalysis.clarkeDirDeriv (fun z ↦ Metric.infDist z S) x v + (ε : EReal) := by
      intro ε hε
      let δ : ℝ := min (η / (2 * ‖v‖)) (ε / ((σ + 1) * ‖v‖ ^ 2))
      have hδ_pos : 0 < δ := by dsimp [δ]; positivity
      have hspec : ((⟪ζ, v⟫ - ε : ℝ) : EReal) ≤
          VariationalAnalysis.clarkeDirDeriv (fun z ↦ Metric.infDist z S) x v := by
        rw [VariationalAnalysis.clarkeDirDeriv_def, Filter.limsup_eq]
        refine le_csInf ⟨⊤, by simp⟩ ?_
        rintro b hb
        obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := Filter.mem_prod_iff.1 hb
        obtain ⟨t, ht_pos, htU₂, ht_lt⟩ :=
          (Filter.eventually_and.2 ⟨eventually_nhdsWithin_of_forall fun _ hs ↦ hs,
            Filter.eventually_and.2 ⟨hU₂, nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos)⟩⟩).exists
        have hxt_ball : x + t • v ∈ Metric.ball x η := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht_pos.le]
          calc t * ‖v‖ ≤ (η / (2 * ‖v‖)) * ‖v‖ :=
                mul_le_mul_of_nonneg_right (ht_lt.le.trans (min_le_left _ _)) (norm_nonneg _)
            _ = η / 2 := by
                have hd : (η / (2 * ‖v‖)) * (2 * ‖v‖) = η :=
                  div_mul_cancel₀ η (by positivity : (2 * ‖v‖ : ℝ) ≠ 0)
                linear_combination (1 / 2 : ℝ) * hd
            _ < η := half_lt_self hη
        have hprox := hbound (x + t • v) hxt_ball
        rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
          at hprox
        have hdiv : ⟪ζ, v⟫ - σ * t * ‖v‖ ^ 2 ≤
            (Metric.infDist (x + t • v) S - Metric.infDist x S) / t := by
          rw [le_div_iff₀ ht_pos]; nlinarith
        have hst : σ * t * ‖v‖ ^ 2 ≤ ε := by
          have hσ_le : σ ≤ σ + 1 := by linarith
          have ht_le : t ≤ ε / ((σ + 1) * ‖v‖ ^ 2) := ht_lt.le.trans (min_le_right _ _)
          have ht_nonneg : 0 ≤ t := ht_pos.le
          calc σ * t * ‖v‖ ^ 2 ≤ (σ + 1) * (ε / ((σ + 1) * ‖v‖ ^ 2)) * ‖v‖ ^ 2 := by gcongr
            _ = ε := by
                have hd : (ε / ((σ + 1) * ‖v‖ ^ 2)) * ((σ + 1) * ‖v‖ ^ 2) = ε :=
                  div_mul_cancel₀ ε (by positivity : ((σ + 1) * ‖v‖ ^ 2 : ℝ) ≠ 0)
                linear_combination hd
        exact (EReal.coe_le_coe_iff.2 (by linarith)).trans
          (hU₁₂ (Set.mk_mem_prod (mem_of_mem_nhds hU₁) htU₂))
      have h1 : (⟪ζ, v⟫ : EReal) ≤ ((⟪ζ, v⟫ - ε : ℝ) : EReal) + (ε : EReal) := by
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
      exact h1.trans (add_le_add_left hspec _)
    by_contra hnot
    push Not at hnot
    have hne_top : VariationalAnalysis.clarkeDirDeriv (fun z ↦ Metric.infDist z S) x v ≠ ⊤ :=
      hlip_dist.clarkeDirDeriv_ne_top v
    have hne_bot : VariationalAnalysis.clarkeDirDeriv (fun z ↦ Metric.infDist z S) x v ≠ ⊥ :=
      hlip_dist.clarkeDirDeriv_ne_bot v
    set d : ℝ := (VariationalAnalysis.clarkeDirDeriv (fun z ↦ Metric.infDist z S) x v).toReal
    have hd_coe : (d : EReal) =
        VariationalAnalysis.clarkeDirDeriv (fun z ↦ Metric.infDist z S) x v :=
      EReal.coe_toReal hne_top hne_bot
    rw [← hd_coe, EReal.coe_lt_coe_iff] at hnot
    have hcontra := hle ((⟪ζ, v⟫ - d) / 2) (by linarith)
    rw [← hd_coe, ← EReal.coe_add, EReal.coe_le_coe_iff] at hcontra
    linarith

/-- For `x ∈ S`,
`proximalSubdiff (fun z ↦ Metric.infDist z S) x ⊆ VariationalAnalysis.clarkeNormalCone S x`. -/
theorem proximalSubdiff_infDist_subset_clarkeNormalCone {S : Set H} {x : H} (hx : x ∈ S) :
    proximalSubdiff (fun z ↦ Metric.infDist z S) x ⊆ VariationalAnalysis.clarkeNormalCone S x := by
  intro ζ hζ
  have hmem : ζ ∈ proximalNormalCone S x ∩ Metric.closedBall 0 1 := by
    rw [proximalNormalCone_inter_closedBall_eq_proximalSubdiff_infDist hx]; exact hζ
  exact proximalNormalCone_subset_clarkeNormalCone S x hmem.1

/-- Definition 2.1 (`arXiv:2501.04781`): a closed subset `S : Set H` is `ρ`-uniformly
prox-regular (`ρ ∈ (0, +∞]`) if `⟪ζ, x' - x⟫ ≤ (‖ζ‖ / (2 * r)) * ‖x' - x‖ ^ 2` for all `x, x' ∈ S`,
`ζ ∈ proximalNormalCone S x`, and `0 < r` with `ENNReal.ofReal r ≤ ρ`. -/
@[expose]
def IsUniformlyProxRegular (ρ : ℝ≥0∞) (S : Set H) : Prop :=
  IsClosed S ∧ ∀ x ∈ S, ∀ ζ ∈ proximalNormalCone S x, ∀ x' ∈ S,
    ∀ r : ℝ, 0 < r → ENNReal.ofReal r ≤ ρ →
      ⟪ζ, x' - x⟫ ≤ (‖ζ‖ / (2 * r)) * ‖x' - x‖ ^ 2

/-- Definitional unfolding of `IsUniformlyProxRegular`. -/
theorem isUniformlyProxRegular_def (ρ : ℝ≥0∞) (S : Set H) :
    IsUniformlyProxRegular ρ S =
      (IsClosed S ∧ ∀ x ∈ S, ∀ ζ ∈ proximalNormalCone S x, ∀ x' ∈ S,
        ∀ r : ℝ, 0 < r → ENNReal.ofReal r ≤ ρ →
          ⟪ζ, x' - x⟫ ≤ (‖ζ‖ / (2 * r)) * ‖x' - x‖ ^ 2) := rfl

/-- Logical characterization of `IsUniformlyProxRegular`. -/
@[grind =]
theorem isUniformlyProxRegular_iff {ρ : ℝ≥0∞} {S : Set H} :
    IsUniformlyProxRegular ρ S ↔
      IsClosed S ∧ ∀ x ∈ S, ∀ ζ ∈ proximalNormalCone S x, ∀ x' ∈ S,
        ∀ r : ℝ, 0 < r → ENNReal.ofReal r ≤ ρ →
          ⟪ζ, x' - x⟫ ≤ (‖ζ‖ / (2 * r)) * ‖x' - x‖ ^ 2 := Iff.rfl

/-- Every closed convex set is `ρ`-uniformly prox-regular for every `ρ : ℝ≥0∞`. -/
theorem isUniformlyProxRegular_of_isClosed_convex {S : Set H} (hS_cl : IsClosed S)
    (hS_conv : Convex ℝ S) (ρ : ℝ≥0∞) : IsUniformlyProxRegular ρ S := by
  refine ⟨hS_cl, fun x hx ζ hζ x' hx' r hr _ ↦ ?_⟩
  have hclarke := proximalNormalCone_subset_clarkeNormalCone S x hζ
  rw [VariationalAnalysis.clarkeNormalCone_eq_convexNormalCone hS_conv hx] at hclarke
  have hnonpos : ⟪ζ, x' - x⟫ ≤ 0 := hclarke.2 x' hx'
  have hrhs : 0 ≤ (‖ζ‖ / (2 * r)) * ‖x' - x‖ ^ 2 := by positivity
  linarith

/-- Definition 2.3 (`arXiv:2501.04781`): `S : Set H` is *subsmooth* at `x₀ ∈ S` if for every
`ε > 0` there exists `δ > 0` such that `⟪ξ₂ - ξ₁, x₂ - x₁⟫ ≥ -ε * ‖x₂ - x₁‖` whenever
`x₁, x₂ ∈ Metric.closedBall x₀ δ ∩ S` and
`ξᵢ ∈ VariationalAnalysis.clarkeNormalCone S xᵢ ∩ Metric.closedBall 0 1`. -/
@[expose]
def IsSubsmoothAt (S : Set H) (x₀ : H) : Prop :=
  x₀ ∈ S ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ x₁ ∈ Metric.closedBall x₀ δ ∩ S, ∀ x₂ ∈ Metric.closedBall x₀ δ ∩ S,
      ∀ ξ₁ ∈ VariationalAnalysis.clarkeNormalCone S x₁ ∩ Metric.closedBall 0 1,
        ∀ ξ₂ ∈ VariationalAnalysis.clarkeNormalCone S x₂ ∩ Metric.closedBall 0 1,
          -ε * ‖x₂ - x₁‖ ≤ ⟪ξ₂ - ξ₁, x₂ - x₁⟫

/-- Definition 2.3 (`arXiv:2501.04781`): `S : Set H` is *subsmooth* if it is closed and subsmooth
at each `x₀ ∈ S`. -/
@[expose]
def IsSubsmooth (S : Set H) : Prop :=
  IsClosed S ∧ ∀ x₀ ∈ S, IsSubsmoothAt S x₀

/-- Definition 2.3 (`arXiv:2501.04781`): `S : Set H` is *uniformly subsmooth* if it is closed and
for every `ε > 0` there exists `δ > 0` such that `⟪ξ₂ - ξ₁, x₂ - x₁⟫ ≥ -ε * ‖x₂ - x₁‖` for all
`x₁, x₂ ∈ S` with `‖x₁ - x₂‖ ≤ δ` and
`ξᵢ ∈ VariationalAnalysis.clarkeNormalCone S xᵢ ∩ Metric.closedBall 0 1`. -/
@[expose]
def IsUniformlySubsmooth (S : Set H) : Prop :=
  IsClosed S ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ x₁ ∈ S, ∀ x₂ ∈ S, ‖x₁ - x₂‖ ≤ δ →
      ∀ ξ₁ ∈ VariationalAnalysis.clarkeNormalCone S x₁ ∩ Metric.closedBall 0 1,
        ∀ ξ₂ ∈ VariationalAnalysis.clarkeNormalCone S x₂ ∩ Metric.closedBall 0 1,
          -ε * ‖x₂ - x₁‖ ≤ ⟪ξ₂ - ξ₁, x₂ - x₁⟫

/-- Definition 2.3 (`arXiv:2501.04781`): a family `(C t)_{t ∈ I}` of closed sets in `H` is
*equi-uniformly subsmooth* if for every `ε > 0` there exists `δ > 0` uniform in `t ∈ I`. -/
@[expose]
def IsEquiUniformlySubsmooth {ι : Type*} (I : Set ι) (C : ι → Set H) : Prop :=
  (∀ t ∈ I, IsClosed (C t)) ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ t ∈ I, ∀ x₁ ∈ C t, ∀ x₂ ∈ C t, ‖x₁ - x₂‖ ≤ δ →
      ∀ ξ₁ ∈ VariationalAnalysis.clarkeNormalCone (C t) x₁ ∩ Metric.closedBall 0 1,
        ∀ ξ₂ ∈ VariationalAnalysis.clarkeNormalCone (C t) x₂ ∩ Metric.closedBall 0 1,
          -ε * ‖x₂ - x₁‖ ≤ ⟪ξ₂ - ξ₁, x₂ - x₁⟫

/-- Logical characterization of `IsEquiUniformlySubsmooth`. -/
@[grind =]
theorem isEquiUniformlySubsmooth_iff {ι : Type*} {I : Set ι} {C : ι → Set H} :
    IsEquiUniformlySubsmooth I C ↔
      (∀ t ∈ I, IsClosed (C t)) ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ t ∈ I, ∀ x₁ ∈ C t, ∀ x₂ ∈ C t, ‖x₁ - x₂‖ ≤ δ →
          ∀ ξ₁ ∈ VariationalAnalysis.clarkeNormalCone (C t) x₁ ∩ Metric.closedBall 0 1,
            ∀ ξ₂ ∈ VariationalAnalysis.clarkeNormalCone (C t) x₂ ∩ Metric.closedBall 0 1,
              -ε * ‖x₂ - x₁‖ ≤ ⟪ξ₂ - ξ₁, x₂ - x₁⟫ := Iff.rfl

end ProximalAndSubsmooth

/-! ### Approximate Projections and Lemma 2.6 / Proposition 2.7 -/

section ApproxProjections

variable {H : Type*} [NormedAddCommGroup H]

/-- The set of `ε`-approximate projections `proj_S^ε(x) = {z ∈ S | ‖x - z‖ ^ 2 < d_S(x) ^ 2 + ε}`.
-/
@[expose]
def approxProj (S : Set H) (ε : ℝ) (x : H) : Set H :=
  {z ∈ S | ‖x - z‖ ^ 2 < Metric.infDist x S ^ 2 + ε}

/-- Definitional unfolding of `approxProj`. -/
theorem approxProj_def (S : Set H) (ε : ℝ) (x : H) :
    approxProj S ε x = {z ∈ S | ‖x - z‖ ^ 2 < Metric.infDist x S ^ 2 + ε} := rfl

/-- Membership characterization for `approxProj`. -/
@[grind =]
theorem mem_approxProj_iff {S : Set H} {ε : ℝ} {x z : H} :
    z ∈ approxProj S ε x ↔ z ∈ S ∧ ‖x - z‖ ^ 2 < Metric.infDist x S ^ 2 + ε := Iff.rfl

/-- For nonempty `S` and `0 < ε`, `approxProj S ε x` is nonempty. -/
theorem approxProj_nonempty {S : Set H} (hS : S.Nonempty) {ε : ℝ} (hε : 0 < ε) (x : H) :
    (approxProj S ε x).Nonempty := by
  let d : ℝ := Metric.infDist x S
  have hd_nonneg : 0 ≤ d := Metric.infDist_nonneg
  let δ : ℝ := Real.sqrt (d ^ 2 + ε) - d
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    rw [sub_pos]
    calc d = Real.sqrt (d ^ 2) := (Real.sqrt_sq hd_nonneg).symm
      _ < Real.sqrt (d ^ 2 + ε) := Real.sqrt_lt_sqrt (sq_nonneg d) (by linarith)
  obtain ⟨z, hzS, hxz⟩ := (Metric.infDist_lt_iff hS).1 (lt_add_of_pos_right d hδ_pos)
  refine ⟨z, hzS, ?_⟩
  rw [dist_eq_norm] at hxz
  have hlt : ‖x - z‖ < Real.sqrt (d ^ 2 + ε) := by
    linarith [show d + δ = Real.sqrt (d ^ 2 + ε) by ring]
  calc ‖x - z‖ ^ 2 < Real.sqrt (d ^ 2 + ε) ^ 2 := by gcongr
    _ = d ^ 2 + ε := Real.sq_sqrt (by positivity)

/-- Definition 2.5 (`arXiv:2501.04781`): `ε`-`η` approximate projections relative to a closed
outer approximation `S_η` satisfying `S ⊆ S_η ⊆ S + Metric.closedBall 0 η`. -/
@[expose]
def approxProjEtaWith (S S_η : Set H) (ε : ℝ) (x : H) : Set H :=
  {z ∈ S_η | ‖x - z‖ ^ 2 < Metric.infDist x S ^ 2 + ε}

/-- Membership characterization for `approxProjEtaWith`. -/
@[grind =]
theorem mem_approxProjEtaWith_iff {S S_η : Set H} {ε : ℝ} {x z : H} :
    z ∈ approxProjEtaWith S S_η ε x ↔ z ∈ S_η ∧ ‖x - z‖ ^ 2 < Metric.infDist x S ^ 2 + ε :=
  Iff.rfl

/-- Definition 2.5 (`arXiv:2501.04781`): union over all closed sets `S_η` with
`S ⊆ S_η ⊆ S + Metric.closedBall 0 η` of `approxProjEtaWith S S_η ε x`. -/
@[expose]
def approxProjEta (S : Set H) (ε η : ℝ) (x : H) : Set H :=
  {z : H | ∃ S_η : Set H, IsClosed S_η ∧ S ⊆ S_η ∧ S_η ⊆ S + Metric.closedBall 0 η ∧
    z ∈ approxProjEtaWith S S_η ε x}

/-- Membership characterization for `approxProjEta`. -/
@[grind =]
theorem mem_approxProjEta_iff {S : Set H} {ε η : ℝ} {x z : H} :
    z ∈ approxProjEta S ε η x ↔
      ∃ S_η : Set H, IsClosed S_η ∧ S ⊆ S_η ∧ S_η ⊆ S + Metric.closedBall 0 η ∧
        z ∈ S_η ∧ ‖x - z‖ ^ 2 < Metric.infDist x S ^ 2 + ε := Iff.rfl

/-- When `S` is closed and `0 ≤ η`, membership in `approxProjEta S ε η x` is equivalent to
`z ∈ S + Metric.closedBall 0 η ∧ ‖x - z‖ ^ 2 < Metric.infDist x S ^ 2 + ε`. -/
theorem mem_approxProjEta_iff_of_isClosed {S : Set H} (hS : IsClosed S) {ε η : ℝ} (hη : 0 ≤ η)
    {x z : H} :
    z ∈ approxProjEta S ε η x ↔
      z ∈ S + Metric.closedBall 0 η ∧ ‖x - z‖ ^ 2 < Metric.infDist x S ^ 2 + ε := by
  refine ⟨fun ⟨S_η, _, _, hsub, hzS_η, hlt⟩ ↦ ⟨hsub hzS_η, hlt⟩, fun ⟨hz, hlt⟩ ↦ ?_⟩
  refine ⟨S ∪ {z}, hS.union isClosed_singleton, Set.subset_union_left, ?_,
    Set.mem_union_right _ rfl, hlt⟩
  rintro y (hyS | rfl)
  · exact ⟨y, hyS, 0, Metric.mem_closedBall.mpr (by simp [hη]), add_zero y⟩
  · exact hz

/-- Lemma 2.6 (`arXiv:2501.04781`): for `η ≥ 0` and any nonempty `S` with
`S ⊆ S_η ⊆ S + Metric.closedBall 0 η`, `d_{S_η}(x) ≤ d_S(x) ≤ d_{S_η}(x) + η`. -/
theorem infDist_le_infDist_add_eta {S S_η : Set H} (hS : S.Nonempty) {η : ℝ}
    (hsub₁ : S ⊆ S_η) (hsub₂ : S_η ⊆ S + Metric.closedBall 0 η) (x : H) :
    Metric.infDist x S_η ≤ Metric.infDist x S ∧ Metric.infDist x S ≤ Metric.infDist x S_η + η := by
  have hS_η : S_η.Nonempty := hS.mono hsub₁
  refine ⟨Metric.infDist_le_infDist_of_subset hsub₁ hS, ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨y, hyS_η, hxy⟩ := (Metric.infDist_lt_iff hS_η).1 (lt_add_of_pos_right _ hε)
  obtain ⟨s, hsS, b, hb, rfl⟩ := hsub₂ hyS_η
  rw [Metric.mem_closedBall, dist_zero_right] at hb
  have hds : Metric.infDist x S ≤ dist x s := Metric.infDist_le_dist_of_mem hsS
  rw [dist_eq_norm] at hds hxy
  have htri : ‖x - s‖ ≤ ‖x - (s + b)‖ + ‖b‖ := by
    have : x - s = (x - (s + b)) + b := by abel
    rw [this]; exact norm_add_le _ _
  linarith

/-- Proposition 2.7 (first inclusion): `proj_S^ε(x) ⊆ proj_S^{ε,η}(x)`. -/
theorem approxProj_subset_approxProjEta {S : Set H} (hS : IsClosed S) {ε η : ℝ} (hη : 0 ≤ η)
    (x : H) :
    approxProj S ε x ⊆ approxProjEta S ε η x := by
  intro z ⟨hzS, hlt⟩
  rw [mem_approxProjEta_iff_of_isClosed hS hη]
  exact ⟨⟨z, hzS, 0, Metric.mem_closedBall.mpr (by simp [hη]), add_zero z⟩, hlt⟩

/-- Proposition 2.7 (second inclusion):
`proj_S^{ε,η}(x) ⊆ proj_S^{ε + 2η(d_S(x) + √ε) + η^2}(x) + η 𝔹`. -/
theorem approxProjEta_subset_approxProj_add_closedBall {S : Set H} {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 ≤ η) (x : H) :
    approxProjEta S ε η x ⊆
      approxProj S (ε + 2 * η * (Metric.infDist x S + Real.sqrt ε) + η ^ 2) x +
        Metric.closedBall 0 η := by
  intro z ⟨S_η, _, _, hsub, hzS_η, hlt⟩
  obtain ⟨s, hsS, b, hb, rfl⟩ := hsub hzS_η
  rw [Metric.mem_closedBall, dist_zero_right] at hb
  have hd_nonneg : 0 ≤ Metric.infDist x S := Metric.infDist_nonneg
  have hxz_lt : ‖x - (s + b)‖ < Metric.infDist x S + Real.sqrt ε := by
    have hsq : ‖x - (s + b)‖ ^ 2 < (Metric.infDist x S + Real.sqrt ε) ^ 2 := by
      have hsqrt_sq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
      nlinarith [Real.sqrt_nonneg ε]
    nlinarith [norm_nonneg (x - (s + b)), Real.sqrt_nonneg ε]
  have hxs_le : ‖x - s‖ ≤ ‖x - (s + b)‖ + η := by
    have : x - s = (x - (s + b)) + b := by abel
    rw [this]; linarith [norm_add_le (x - (s + b)) b]
  have hxs_sq : ‖x - s‖ ^ 2 <
      Metric.infDist x S ^ 2 + (ε + 2 * η * (Metric.infDist x S + Real.sqrt ε) + η ^ 2) := by
    nlinarith [norm_nonneg (x - s), norm_nonneg (x - (s + b))]
  exact ⟨s, ⟨hsS, hxs_sq⟩, b, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hb), rfl⟩

end ApproxProjections

/-! ### Sweeping Process and Inexact Catching-Up Algorithm Definitions -/

section CatchingUpDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Solution predicate for the perturbed sweeping process (Eq. (6)) on `[0, T]`:
`x 0 = x₀`, `x t ∈ C t` for all `t ∈ [0, T]`, `x` is absolutely continuous on `[0, T]`, and
`HasDerivAt x (-v + w) t` with `v ∈ VariationalAnalysis.clarkeNormalCone (C t) (x t)` and
`w ∈ F t (x t)` almost everywhere on `[0, T]`. -/
@[expose]
def IsSweepingProcessSol (C : ℝ → Set H) (F : ℝ → H → Set H) (T : ℝ) (x₀ : H)
    (x : ℝ → H) : Prop :=
  x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, x t ∈ C t) ∧ ODE.IsAbsolutelyContinuousOn x 0 T ∧
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
      ∃ v ∈ VariationalAnalysis.clarkeNormalCone (C t) (x t),
        ∃ w ∈ F t (x t), HasDerivAt x (-v + w) t

/-- Uniform grid point `t_k^n = k * (T / n)`. -/
@[expose]
noncomputable def gridTime (T : ℝ) (n k : ℕ) : ℝ :=
  (k : ℝ) * (T / (n : ℝ))

/-- Definitional unfolding of `gridTime`. -/
theorem gridTime_def (T : ℝ) (n k : ℕ) :
    gridTime T n k = (k : ℝ) * (T / (n : ℝ)) := rfl

/-- Step function `δ_n(t)` equal to `t_k^n` on `[t_k^n, t_{k+1}^n)` and `t_{n-1}^n` at `t = T`. -/
@[expose]
noncomputable def gridStepLeft (T : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if t = T then gridTime T n (n - 1) else gridTime T n ⌊t / (T / (n : ℝ))⌋₊

/-- Definitional unfolding of `gridStepLeft`. -/
theorem gridStepLeft_def (T : ℝ) (n : ℕ) (t : ℝ) :
    gridStepLeft T n t =
      if t = T then gridTime T n (n - 1) else gridTime T n ⌊t / (T / (n : ℝ))⌋₊ := rfl

/-- Step function `θ_n(t)` equal to `t_{k+1}^n` on `[t_k^n, t_{k+1}^n)` and `T` at `t = T`. -/
@[expose]
noncomputable def gridStepRight (T : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if t = T then T else gridTime T n (⌊t / (T / (n : ℝ))⌋₊ + 1)

/-- Definitional unfolding of `gridStepRight`. -/
theorem gridStepRight_def (T : ℝ) (n : ℕ) (t : ℝ) :
    gridStepRight T n t =
      if t = T then T else gridTime T n (⌊t / (T / (n : ℝ))⌋₊ + 1) := rfl

/-- Piecewise linear-plus-integral interpolation `x_n(t)` (Eq. (7))
associated with a discrete grid sequence `xGrid : ℕ → H` and selection `f : ℝ → H → H`. -/
@[expose]
noncomputable def inexactCatchingUpInterp (T : ℝ) (n : ℕ) (f : ℝ → H → H)
    (xGrid : ℕ → H) (t : ℝ) : H :=
  if t ≤ 0 then xGrid 0
  else
    let k : ℕ := min (n - 1) ⌈t / (T / (n : ℝ))⌉₊.pred
    let μ : ℝ := T / (n : ℝ)
    let tk : ℝ := gridTime T n k
    xGrid k + ((t - tk) / μ) • (xGrid (k + 1) - xGrid k - ∫ s in tk..(tk + μ), f s (xGrid k)) +
      ∫ s in tk..t, f s (xGrid k)

/-- Definitional unfolding of `inexactCatchingUpInterp`. -/
theorem inexactCatchingUpInterp_def (T : ℝ) (n : ℕ) (f : ℝ → H → H)
    (xGrid : ℕ → H) (t : ℝ) :
    inexactCatchingUpInterp T n f xGrid t =
      if t ≤ 0 then xGrid 0
      else
        let k : ℕ := min (n - 1) ⌈t / (T / (n : ℝ))⌉₊.pred
        let μ : ℝ := T / (n : ℝ)
        let tk : ℝ := gridTime T n k
        xGrid k + ((t - tk) / μ) • (xGrid (k + 1) - xGrid k - ∫ s in tk..(tk + μ), f s (xGrid k)) +
          ∫ s in tk..t, f s (xGrid k) := rfl

/-- Predicate asserting that `(xGrid n, xCurve n)` is generated by the inexact catching-up
algorithm (Eq. (7)–(8)) with tolerances
`(ε n, η n)`. -/
@[expose]
def IsInexactCatchingUpSeq (C : ℝ → Set H) (f : ℝ → H → H) (T : ℝ) (x₀ : H)
    (ε η : ℕ → ℝ) (xGrid : ℕ → ℕ → H) (xCurve : ℕ → ℝ → H) : Prop :=
  ∀ n : ℕ, 0 < n →
    xGrid n 0 = x₀ ∧
    (∀ k : ℕ, k < n →
      xGrid n (k + 1) ∈ approxProjEta (C (gridTime T n (k + 1))) (ε n) (η n)
        (xGrid n k + ∫ s in gridTime T n k..gridTime T n (k + 1), f s (xGrid n k))) ∧
    ∀ t ∈ Set.Icc 0 T, xCurve n t = inexactCatchingUpInterp T n f (xGrid n) t

/-- Hypothesis `(\mathcal{H}_1^F)`: for all `t ∈ [0, T]`, `F(t, ·)` has nonempty closed convex
values and is upper semicontinuous from `H` into weak `H` (for every weakly closed `K ⊆ H`,
`{x | (F t x ∩ K).Nonempty}` is norm-closed in `H`). -/
@[expose]
def HypF1 (F : ℝ → H → Set H) (T : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T,
    (∀ x : H, (F t x).Nonempty ∧ IsClosed (F t x) ∧ Convex ℝ (F t x)) ∧
    ∀ K : Set (WeakSpace ℝ H), IsClosed K →
      IsClosed {x : H | (F t x ∩ (toWeakSpace ℝ H ⁻¹' K)).Nonempty}

/-- Hypothesis `(\mathcal{H}_2^F)`: there exists a nonnegative `L_h`-Lipschitz function `h : H → ℝ`
bounding `Metric.infDist 0 (F t x) ≤ h x` for all `x : H` and a.e. `t ∈ [0, T]`. -/
@[expose]
def HypF2 (F : ℝ → H → Set H) (T : ℝ) (h : H → ℝ) (L_h : ℝ) : Prop :=
  0 < L_h ∧ (∀ x : H, 0 ≤ h x) ∧ LipschitzWith (Real.toNNReal L_h) h ∧
    ∀ x : H, ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
      Metric.infDist 0 (F t x) ≤ h x

/-- Hypothesis `(\mathcal{H}_3^F)`: there exists `γ > 0` such that `f : ℝ → H → H` is a selection
of `approxProj (F t x) γ 0` with `f · x` Bochner a.e.-strongly measurable on `[0, T]` for all
`x : H`. -/
@[expose]
def HypF3 (F : ℝ → H → Set H) (T : ℝ) (γ : ℝ) (f : ℝ → H → H) : Prop :=
  0 < γ ∧ ∀ x : H,
    MeasureTheory.AEStronglyMeasurable (fun t ↦ f t x)
      (MeasureTheory.volume.restrict (Set.Icc 0 T)) ∧
    ∀ t ∈ Set.Icc 0 T, f t x ∈ approxProj (F t x) γ 0

end CatchingUpDefs

end Papers.arxiv_2501_04781
