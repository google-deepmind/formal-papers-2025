module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "Clarke Differentials and the
   Envelope Theorem in Dynamic Programming", arXiv:2509.17103v4, https://arxiv.org/abs/2509.17103v4,
   DOI: https://doi.org/10.23952/cot.2027.1. Original paper copyright (c) 2025 Yuhki Hosoya,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeRegularity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Preliminary Results on Locally Lipschitz Functions and Clarke Differentials

Formalization of Section 2 and Appendices A.1–A.7 of Yuhki Hosoya, *Clarke Differentials and the
Envelope Theorem in Dynamic Programming* (`arXiv:2509.17103`, `sagara2.tex`):

1. **Locally Lipschitz functions and differentiability remarks**: characterization of
   `LocallyLipschitzOn` via positive Lipschitz constants on metric balls, compactness upgrade on
   arbitrary normed spaces and characterization on proper / Euclidean spaces, local Lipschitzness of
   `C¹` maps on arbitrary open sets (without convexity) and of finite-dimensional convex/concave
   functions.
2. **Clarke directional derivatives, generalized gradients, and subdifferentials**: finiteness,
   Lipschitz bounds, and sublinearity of `clarkeDirDeriv`; nonemptiness, convexity, and weak-*
   compactness of `clarkeSubdiff`; negation duality, Fermat's optimality rule on open sets,
   coincidence of the Clarke superdifferential and Clarke subdifferential, and coincidence with
   the convex subdifferential `convexSubdiffOn` on open convex domains.
3. **Strong differentiability, continuous Gâteaux upgrade, and regularity**: the oscillatory
   `x ^ 2 * sin (1 / x)` counterexample, the differentiability hierarchy (`HasGateauxDerivAt`,
   `HasStrongDerivAt`, `HasHadamardDerivAt`, `HasFDerivAt`, `IsClarkeRegularAt`), continuous
   Gâteaux-to-Fréchet/strong differentiability, and Clarke regularity for convex functions versus
   superregularity and counterexample for concave functions.

## Main declarations

All declarations live inside `namespace Papers.arxiv_2509_17103`:

- `DynamicProgramming.locallyLipschitzOn_iff_forall_ball_pos`,
  `DynamicProgramming.locallyLipschitzOn_imp_lipschitzOn_compact`,
  `DynamicProgramming.locallyLipschitzOn_iff_forall_compact_of_properSpace`,
  `DynamicProgramming.locallyLipschitzOn_euclidean_iff_forall_compact`,
  `DynamicProgramming.locallyLipschitzOn_of_convexOn_or_concaveOn_finiteDimensional`,
  `DynamicProgramming.contDiffOn_one_and_locallyLipschitzOn_of_hasFDerivAt_continuousOn`.
- `DynamicProgramming.clarkeDirDeriv_wellDefined_and_sublinear`,
  `DynamicProgramming.clarkeSubdiff_nonempty_convex_weakStarCompact`,
  `DynamicProgramming.neg_clarkeSubdiff_eq_clarkeSubdiff_neg`,
  `DynamicProgramming.zero_mem_clarkeSubdiff_of_localExtrOn_open`,
  `DynamicProgramming.clarkeSuperdiff_eq_clarkeSubdiff_on_open`,
  `DynamicProgramming.convexSubdiffOn`, `DynamicProgramming.convexSubdiffOn_eq_clarkeSubdiff`.
- `DynamicProgramming.lipschitzOnWith_xSqSinInv_Icc`,
  `DynamicProgramming.xSqSinInv_counterexample`,
  `DynamicProgramming.clarke_differentiability_hierarchy_on_open`,
  `DynamicProgramming.hasFDerivAt_and_hasStrongDerivAt_of_continuousWithinAt_gateauxDeriv`,
  `DynamicProgramming.contDiffOn_one_and_locallyLipschitzOn_of_continuousOn_gateauxDeriv`.
- `DynamicProgramming.isClarkeRegularAt_of_locallyLipschitzOn_convexOn`,
  `DynamicProgramming.clarkeSuperDirDeriv_eq_rightDirDeriv_of_concaveOn`,
  `DynamicProgramming.propx_concave_counterexample`.

## Source correspondence

- `sagara2.tex` (`arXiv:2509.17103`):
  - Section 2.1 ((1), `\label{L}`, lines 99–105): `locallyLipschitzOn_iff_forall_ball_pos`,
    `isLocallyLipschitzAt_of_locallyLipschitzOn`.
  - `\label{prop1}` (lines 107–113, Appendix A.1 lines 539–554):
    `locallyLipschitzOn_imp_lipschitzOn_compact`,
    `locallyLipschitzOn_iff_forall_compact_of_properSpace`,
    `locallyLipschitzOn_euclidean_iff_forall_compact`.
  - Section 2.1 `C^1` and convex/concave remarks (lines 125, 129):
    `contDiffOn_one_and_locallyLipschitzOn_of_hasFDerivAt_continuousOn`,
    `locallyLipschitzOn_of_convexOn_or_concaveOn_finiteDimensional`.
  - `\label{prop2}` and weak-* compactness remark (lines 139–147, Appendix A.2 lines 556–578):
    `clarkeDirDeriv_wellDefined_and_sublinear`,
    `clarkeSubdiff_nonempty_convex_weakStarCompact`.
  - `\label{prop3}` (lines 152–155, Appendix A.3 lines 581–593):
    `neg_clarkeSubdiff_eq_clarkeSubdiff_neg`.
  - `\label{cor1}` (lines 159–167): `zero_mem_clarkeSubdiff_of_localExtrOn_open`.
  - Section 2.2 NOTE (lines 172–190): `clarkeSuperdiff_eq_clarkeSubdiff_on_open`.
  - `\label{prop4}` (lines 192–200, Appendix A.4 lines 596–607): `convexSubdiffOn`
    (with domain guard `x + v ∈ U` on totalized ambient functions `f : X → ℝ`, reducing to
    unguarded differences on `Set.univ` in `convexSubdiffOn_univ`), `convexSubdiffOn_def`,
    `mem_convexSubdiffOn_iff`, `mem_convexSubdiffOn_iff_add`, `convexSubdiffOn_eq_clarkeSubdiff`.
  - Section 2.3 example (lines 206–217): `lipschitzOnWith_xSqSinInv_Icc`,
    `xSqSinInv_counterexample`.
  - `\label{prop5}` (lines 228–239, Appendix A.5 lines 611–654):
    `clarkeSubdiff_eq_singleton_iff_hasStrongDerivAt_on_open`,
    `hasHadamardDerivAt_of_hasStrongDerivAt_on_open`,
    `hasFDerivAt_of_hasStrongDerivAt_finiteDimensional`,
    `isClarkeRegularAt_iff_hasRightDirDerivAt_on_open`,
    `clarke_differentiability_hierarchy_on_open`.
  - `\label{prop6}` (lines 243–245, Appendix A.6 lines 658–674):
    `hasFDerivAt_and_hasStrongDerivAt_of_continuousWithinAt_gateauxDeriv`,
    `contDiffOn_one_and_locallyLipschitzOn_of_continuousOn_gateauxDeriv`.
  - `\label{propx}` (lines 249–251, Appendix A.7 lines 679–696):
    `isClarkeRegularAt_of_locallyLipschitzOn_convexOn`,
    `clarkeSuperDirDeriv_eq_rightDirDeriv_of_concaveOn`, `propx_concave_counterexample`.
  - Generalities: `CompleteSpace` of the normed space is unused in Section 2 and omitted.

## Source notes

- **Statement discrepancy in `\label{propx}` (lines 249–251 of `sagara2.tex`)**: the concave branch
  asserts that a locally Lipschitz concave function `f` on a nonempty open convex set `U` is Clarke
  regular (`f°(x; v) = f'(x; v)`). In fact, `-f` is convex and therefore Clarke regular, so a
  locally Lipschitz concave function satisfies `f*(x; v) = f'(x; v)` (with `clarkeSuperDirDeriv`)
  rather than `f°(x; v) = f'(x; v)`. For `U = ℝ` and `f(x) = -|x|`, `f` is globally `1`-Lipschitz
  and concave, yet `f'(0; 1) = -1 ≠ 1 = f°(0; 1)` (`propx_concave_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2509_17103

open Filter Set Metric VariationalAnalysis
open scoped Topology NNReal ContDiff Pointwise

namespace DynamicProgramming

/-! ### Section 2.1: Locally Lipschitz Functions and Differentiability Remarks -/

section LocallyLipschitzFunctions

/-- A function `f : X → Y` is locally Lipschitz on `U : Set X` if and only if every `x ∈ U` has
an open ball `ball x r` on whose intersection with `U` the function `f` is `L`-Lipschitz for some
strictly positive constant `L > 0`. -/
theorem locallyLipschitzOn_iff_forall_ball_pos
    {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {U : Set X} {f : X → Y} :
    LocallyLipschitzOn U f ↔
      ∀ x ∈ U, ∃ r > (0 : ℝ), ∃ L > (0 : ℝ),
        ∀ y ∈ Metric.ball x r ∩ U, ∀ z ∈ Metric.ball x r ∩ U, ‖f y - f z‖ ≤ L * ‖y - z‖ := by
  constructor
  · intro hf x hx
    obtain ⟨K, t, ht, hlip⟩ := hf hx
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 ht
    refine ⟨r, hr, (K : ℝ) + 1, by positivity, fun y hy z hz ↦ ?_⟩
    have hy' : y ∈ t := hsub ⟨hy.1, hy.2⟩
    have hz' : z ∈ t := hsub ⟨hz.1, hz.2⟩
    have hdist : ‖f y - f z‖ ≤ (K : ℝ) * ‖y - z‖ := by
      simpa [dist_eq_norm] using hlip.dist_le_mul _ hy' _ hz'
    exact hdist.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · intro hf x hx
    obtain ⟨r, hr, L, hL, hbound⟩ := hf x hx
    let K : ℝ≥0 := ⟨L, hL.le⟩
    refine ⟨K, Metric.ball x r ∩ U, ?_, ?_⟩
    · rw [inter_comm]
      exact inter_mem_nhdsWithin U (Metric.ball_mem_nhds x hr)
    · rw [lipschitzOnWith_iff_norm_sub_le]
      exact fun y hy z hz ↦ hbound y hy z hz

/-- On an open set `U`, `LocallyLipschitzOn U f` implies pointwise `IsLocallyLipschitzAt f x` at
every `x ∈ U`. -/
theorem isLocallyLipschitzAt_of_locallyLipschitzOn
    {X : Type*} [SeminormedAddCommGroup X]
    {U : Set X} {f : X → ℝ} {x : X}
    (hU : IsOpen U) (hf : LocallyLipschitzOn U f) (hx : x ∈ U) :
    IsLocallyLipschitzAt f x := by
  obtain ⟨K, t, ht, hlip⟩ := hf hx
  rw [hU.nhdsWithin_eq hx] at ht
  exact ⟨(K : ℝ), isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2 ⟨t, ht, hlip⟩⟩

/-- Every function locally Lipschitz on `U` is `L`-Lipschitz for some `L > 0` on every compact
subset `C ⊆ U`. -/
theorem locallyLipschitzOn_imp_lipschitzOn_compact
    {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {U C : Set X} {f : X → Y}
    (hf : LocallyLipschitzOn U f) (hCU : C ⊆ U) (hC : IsCompact C) :
    ∃ L > (0 : ℝ), ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨K, hK⟩ := (hf.mono hCU).exists_lipschitzOnWith_of_compact hC
  refine ⟨(K : ℝ) + 1, by positivity, fun x hx y hy ↦ ?_⟩
  have hdist : ‖f x - f y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using hK.dist_le_mul _ hx _ hy
  exact hdist.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- In a proper seminormed group `X` and an open set `U ⊆ X`, a function `f : X → Y` is locally
Lipschitz on `U` if and only if it is `L`-Lipschitz for some `L > 0` on every compact subset
`C ⊆ U`. -/
theorem locallyLipschitzOn_iff_forall_compact_of_properSpace
    {X Y : Type*} [SeminormedAddCommGroup X] [ProperSpace X] [SeminormedAddCommGroup Y]
    {U : Set X} {f : X → Y} (hU : IsOpen U) :
    LocallyLipschitzOn U f ↔
      ∀ C ⊆ U, IsCompact C → ∃ L > (0 : ℝ), ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ L * ‖x - y‖ := by
  refine ⟨fun hf C hCU hC ↦ locallyLipschitzOn_imp_lipschitzOn_compact hf hCU hC, fun h x hx ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hsub : Metric.closedBall x r ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  obtain ⟨L, hL, hlip⟩ := h (Metric.closedBall x r) hsub (isCompact_closedBall x r)
  let K : ℝ≥0 := ⟨L, hL.le⟩
  refine ⟨K, Metric.ball x r ∩ U, ?_, ?_⟩
  · rw [inter_comm]
    exact inter_mem_nhdsWithin U (Metric.ball_mem_nhds x hr)
  · rw [lipschitzOnWith_iff_norm_sub_le]
    exact fun y hy z hz ↦ hlip y (Metric.ball_subset_closedBall hy.1) z
      (Metric.ball_subset_closedBall hz.1)

/-- In finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin n)`, a function defined on an open
set `U` is locally Lipschitz on `U` if and only if it is `L`-Lipschitz (`L > 0`) on every compact
subset `C ⊆ U`. -/
theorem locallyLipschitzOn_euclidean_iff_forall_compact
    {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y]
    {U : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → Y} (hU : IsOpen U) :
    LocallyLipschitzOn U f ↔
      ∀ C ⊆ U, IsCompact C → ∃ L > (0 : ℝ), ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ L * ‖x - y‖ :=
  locallyLipschitzOn_iff_forall_compact_of_properSpace hU

/-- In a finite-dimensional real normed space, every real-valued convex or concave function on an
open domain `U` is locally Lipschitz on `U`. -/
theorem locallyLipschitzOn_of_convexOn_or_concaveOn_finiteDimensional
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {U : Set X} {f : X → ℝ} (hU : IsOpen U) (hf : ConvexOn ℝ U f ∨ ConcaveOn ℝ U f) :
    LocallyLipschitzOn U f :=
  hf.elim (fun hcvx ↦ hcvx.locallyLipschitzOn hU) (fun hcnc ↦ hcnc.locallyLipschitzOn hU)

/-- Every continuously Fréchet differentiable function on an open set `U` (without assuming
convexity of `U`) is `ContDiffOn ℝ 1 f U` and locally Lipschitz on `U`. -/
theorem contDiffOn_one_and_locallyLipschitzOn_of_hasFDerivAt_continuousOn
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set X} {f : X → Y} {f' : X → X →L[ℝ] Y}
    (hU : IsOpen U) (hf : ∀ x ∈ U, HasFDerivAt f (f' x) x) (hcont : ContinuousOn f' U) :
    ContDiffOn ℝ 1 f U ∧ LocallyLipschitzOn U f := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have hdiff : DifferentiableOn ℝ f U := fun x hx ↦
      (hf x hx).differentiableAt.differentiableWithinAt
    have hcont_fderiv : ContinuousOn (fderiv ℝ f) U :=
      hcont.congr fun x hx ↦ (hf x hx).fderiv
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨hdiff, fun h ↦ absurd h (by simp), contDiffOn_zero.2 hcont_fderiv⟩
  · have hcont_at : ContinuousAt f' x := (hcont x hx).continuousAt (hU.mem_nhds hx)
    have hmem : U ∩ f' ⁻¹' Metric.ball (f' x) 1 ∈ 𝓝 x :=
      inter_mem (hU.mem_nhds hx) (hcont_at (Metric.ball_mem_nhds (f' x) zero_lt_one))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hmem
    refine ⟨‖f' x‖₊ + 1, Metric.ball x r ∩ U, ?_, ?_⟩
    · rw [inter_comm]
      exact inter_mem_nhdsWithin U (Metric.ball_mem_nhds x hr)
    · refine ((convex_ball x r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (fun y hy ↦ (hf y (hball hy).1).hasFDerivWithinAt) fun y hy ↦ ?_).mono
        inter_subset_left
      have hdiff : ‖f' y - f' x‖ < 1 := by
        simpa [Metric.mem_ball, dist_eq_norm] using (hball hy).2
      rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one, coe_nnNorm, coe_nnNorm]
      calc ‖f' y‖ = ‖(f' y - f' x) + f' x‖ := by abel_nf
        _ ≤ ‖f' y - f' x‖ + ‖f' x‖ := norm_add_le _ _
        _ ≤ 1 + ‖f' x‖ := add_le_add hdiff.le le_rfl
        _ = ‖f' x‖ + 1 := add_comm _ _

end LocallyLipschitzFunctions

/-! ### Section 2.2: Clarke Directional Derivatives and Clarke Differentials -/

section ClarkeDifferentials

/-- Properties of the Clarke generalized directional derivative for a function locally Lipschitz on
an open set `U` at `x ∈ U`: finiteness (`∃ r : ℝ, f°(x; v) = r`), the local Lipschitz bound
`|(f°(x; v)).toReal| ≤ L * ‖v‖`, positive homogeneity for `a ≥ 0`, and subadditivity. -/
theorem clarkeDirDeriv_wellDefined_and_sublinear
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {f : X → ℝ} {x : X}
    (hU : IsOpen U) (hf : LocallyLipschitzOn U f) (hx : x ∈ U) :
    (∀ v : X, ∃ r : ℝ, clarkeDirDeriv f x v = (r : EReal)) ∧
      (∀ {L : ℝ}, IsLocallyLipschitzWithAt L f x →
        ∀ v : X, |(clarkeDirDeriv f x v).toReal| ≤ L * ‖v‖) ∧
      (∀ (a : ℝ) (v : X), 0 ≤ a →
        (clarkeDirDeriv f x (a • v)).toReal = a * (clarkeDirDeriv f x v).toReal) ∧
      (∀ v w : X,
        (clarkeDirDeriv f x (v + w)).toReal ≤
          (clarkeDirDeriv f x v).toReal + (clarkeDirDeriv f x w).toReal) := by
  obtain ⟨K, hK⟩ := isLocallyLipschitzAt_of_locallyLipschitzOn hU hf hx
  refine ⟨fun v ↦ ⟨(clarkeDirDeriv f x v).toReal, (hK.coe_toReal_clarkeDirDeriv v).symm⟩,
    fun hL v ↦ hL.abs_toReal_clarkeDirDeriv_le v, fun a v ha ↦ ?_,
    fun v w ↦ hK.toReal_clarkeDirDeriv_add_le v w⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · rw [clarkeDirDeriv_smul_right_of_pos f x v ha_pos, ← hK.coe_toReal_clarkeDirDeriv v,
      ← EReal.coe_mul, EReal.toReal_coe, EReal.toReal_coe]

/-- For a function locally Lipschitz on an open set `U` and `x ∈ U`, `clarkeSubdiff f x` is
nonempty, convex, and weak-* compact in the dual space. -/
theorem clarkeSubdiff_nonempty_convex_weakStarCompact
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {f : X → ℝ} {x : X}
    (hU : IsOpen U) (hf : LocallyLipschitzOn U f) (hx : x ∈ U) :
    (clarkeSubdiff f x).Nonempty ∧ Convex ℝ (clarkeSubdiff f x) ∧
      IsCompact ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' clarkeSubdiff f x) :=
  have hlip := isLocallyLipschitzAt_of_locallyLipschitzOn hU hf hx
  ⟨hlip.nonempty_clarkeSubdiff, convex_clarkeSubdiff f x,
    hlip.isCompact_toWeakDual_preimage_clarkeSubdiff⟩

/-- Reflection identity for Clarke differentials: `-clarkeSubdiff f x = clarkeSubdiff (-f) x`.
This holds unconditionally for every `f : X → ℝ` and `x : X`, hence on any open domain. -/
theorem neg_clarkeSubdiff_eq_clarkeSubdiff_neg
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X → ℝ) (x : X) :
    -clarkeSubdiff f x = clarkeSubdiff (-f) x :=
  (clarkeSubdiff_neg f x).symm

/-- Fermat's rule for Clarke differentials on an open set: if `xStar ∈ U` is a local maximum or
local minimum of `f` on an open set `U`, then `0 ∈ clarkeSubdiff f xStar`. (Local Lipschitz
continuity is not even required when working in `EReal`.) -/
theorem zero_mem_clarkeSubdiff_of_localExtrOn_open
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {f : X → ℝ} {xStar : X}
    (hU : IsOpen U) (hx : xStar ∈ U)
    (hextr : IsLocalMaxOn f U xStar ∨ IsLocalMinOn f U xStar) :
    (0 : X →L[ℝ] ℝ) ∈ clarkeSubdiff f xStar := by
  rcases hextr with hmax | hmin
  · exact zero_mem_clarkeSubdiff_of_isLocalMax (hmax.isLocalMax (hU.mem_nhds hx))
  · exact zero_mem_clarkeSubdiff_of_isLocalMin (hmin.isLocalMin (hU.mem_nhds hx))

/-- Coincidence of the Clarke superdifferential and Clarke subdifferential, together with the
directional reflection `-clarkeSuperDirDeriv f x v = clarkeDirDeriv (-f) x v`. -/
theorem clarkeSuperdiff_eq_clarkeSubdiff_on_open
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X → ℝ) (x : X) :
    clarkeSuperdiff f x = clarkeSubdiff f x ∧
      ∀ v : X, -clarkeSuperDirDeriv f x v = clarkeDirDeriv (-f) x v :=
  ⟨clarkeSuperdiff_eq_clarkeSubdiff f x, neg_clarkeSuperDirDeriv_eq f x⟩

/-- The domain-guarded convex subdifferential of `f : X → ℝ` relative to `U : Set X` at `x : X`,
consisting of all continuous linear functionals `p` satisfying `p (y - x) ≤ f y - f x` for all
`y ∈ U`. -/
def convexSubdiffOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Set X) (f : X → ℝ) (x : X) : Set (X →L[ℝ] ℝ) :=
  {p | ∀ y ∈ U, p (y - x) ≤ f y - f x}

/-- Definitional unfolding of `DynamicProgramming.convexSubdiffOn`. -/
theorem convexSubdiffOn_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Set X) (f : X → ℝ) (x : X) :
    convexSubdiffOn U f x = {p | ∀ y ∈ U, p (y - x) ≤ f y - f x} := rfl

/-- Membership characterization for `DynamicProgramming.convexSubdiffOn`. -/
@[simp, grind =]
theorem mem_convexSubdiffOn_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {f : X → ℝ} {x : X} {p : X →L[ℝ] ℝ} :
    p ∈ convexSubdiffOn U f x ↔ ∀ y ∈ U, p (y - x) ≤ f y - f x := Iff.rfl

/-- Direction-shift characterization of `convexSubdiffOn`: `p ∈ convexSubdiffOn U f x` iff
`p v ≤ f (x + v) - f x` for every `v` with `x + v ∈ U`. -/
theorem mem_convexSubdiffOn_iff_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {f : X → ℝ} {x : X} {p : X →L[ℝ] ℝ} :
    p ∈ convexSubdiffOn U f x ↔ ∀ v : X, x + v ∈ U → p v ≤ f (x + v) - f x :=
  ⟨fun hp v hv ↦ by simpa [add_sub_cancel_left] using hp (x + v) hv,
    fun hp y hy ↦ by simpa [add_sub_cancel] using hp (y - x) (by simpa [add_sub_cancel] using hy)⟩

/-- On the whole space `Set.univ`, `convexSubdiffOn Set.univ f x` reduces to the unguarded convex
subdifferential `{p | ∀ v : X, p v ≤ f (x + v) - f x}`. -/
theorem convexSubdiffOn_univ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → ℝ) (x : X) :
    convexSubdiffOn Set.univ f x = {p : X →L[ℝ] ℝ | ∀ v : X, p v ≤ f (x + v) - f x} := by
  ext p
  rw [mem_convexSubdiffOn_iff_add]
  simp

/-- For a locally Lipschitz convex function on an open set `U` (hence `U` is convex) and `x ∈ U`,
the convex subdifferential `convexSubdiffOn U f x` coincides with `clarkeSubdiff f x`. -/
theorem convexSubdiffOn_eq_clarkeSubdiff
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {f : X → ℝ} {x : X}
    (hU : IsOpen U) (hlip : LocallyLipschitzOn U f) (hf : ConvexOn ℝ U f) (hx : x ∈ U) :
    convexSubdiffOn U f x = clarkeSubdiff f x := by
  rw [clarkeSubdiff_eq_convexSubdiffOn hU hx hf
    (isLocallyLipschitzAt_of_locallyLipschitzOn hU hlip hx)]
  ext p
  rw [mem_convexSubdiffOn_iff, Set.mem_ofPred_eq]

end ClarkeDifferentials

/-! ### Section 2.3: Strong Differentiability, Counterexamples, and Regularity -/

section StrongDifferentiabilityAndRegularity

private lemma hasDerivAt_xSqSinInv_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt xSqSinInv (2 * x * Real.sin (1 / x) - Real.cos (1 / x)) x := by
  have hfun : HasDerivAt (fun y : ℝ ↦ y ^ 2 * Real.sin (1 / y))
      (2 * x * Real.sin (1 / x) - Real.cos (1 / x)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hinv : HasDerivAt (fun y : ℝ ↦ 1 / y) (-(1 / x ^ 2)) x := by
      simpa [one_div] using hasDerivAt_inv hx
    have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (1 / y))
        (Real.cos (1 / x) * (-(1 / x ^ 2))) x :=
      (Real.hasDerivAt_sin (1 / x)).comp x hinv
    convert h1.mul hsin using 1
    field_simp
    ring
  refine hfun.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  exact xSqSinInv_of_ne_zero hy

/-- Explicit Lipschitz bound on `Set.Icc (-M) M` for `xSqSinInv`: for `0 ≤ M`, `xSqSinInv` is
`(2 * M + 1)`-Lipschitz on `[-M, M]`. -/
theorem lipschitzOnWith_xSqSinInv_Icc {M : ℝ} (hM : 0 ≤ M) :
    LipschitzOnWith ⟨2 * M + 1, by positivity⟩ xSqSinInv (Set.Icc (-M) M) := by
  let K : ℝ≥0 := ⟨2 * M + 1, by positivity⟩
  let f' : ℝ → ℝ := fun y ↦ if y = 0 then 0 else 2 * y * Real.sin (1 / y) - Real.cos (1 / y)
  refine (convex_Icc (-M) M).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := f')
    (fun y _ ↦ ?_) (fun y hy ↦ ?_)
  · dsimp [f']
    split_ifs with hy0
    · subst hy0; exact hasDerivAt_xSqSinInv_zero.hasDerivWithinAt
    · exact (hasDerivAt_xSqSinInv_of_ne_zero hy0).hasDerivWithinAt
  · have hy_abs : |y| ≤ M := abs_le.2 hy
    have hbd : |f' y| ≤ (K : ℝ) := by
      dsimp [f']
      split_ifs with hy0
      · rw [abs_zero]; exact K.coe_nonneg
      · dsimp [K]
        calc |2 * y * Real.sin (1 / y) - Real.cos (1 / y)|
            ≤ |2 * y * Real.sin (1 / y)| + |Real.cos (1 / y)| := abs_sub _ _
          _ = 2 * |y| * |Real.sin (1 / y)| + |Real.cos (1 / y)| := by
              rw [abs_mul, abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * M * 1 + 1 := add_le_add
              (mul_le_mul (by linarith) (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity))
              (Real.abs_cos_le_one _)
          _ = 2 * M + 1 := by ring
    exact_mod_cast hbd

/-- The oscillatory function `x ↦ x ^ 2 * sin (1 / x)` (with `0 ↦ 0`) is locally Lipschitz
everywhere (explicitly `(2 * M + 1)`-Lipschitz on every `[-M, M]`) and differentiable at `0` with
derivative `0`, yet `clarkeSubdiff xSqSinInv 0 = {p | |p 1| ≤ 1} ≠ {0}`, so it is not strongly
differentiable at `0`. -/
theorem xSqSinInv_counterexample :
    LocallyLipschitz xSqSinInv ∧
      (∀ (M : ℝ) (hM : 0 ≤ M),
        LipschitzOnWith ⟨2 * M + 1, by positivity⟩ xSqSinInv (Set.Icc (-M) M)) ∧
      HasDerivAt xSqSinInv 0 0 ∧
      HasFDerivAt xSqSinInv (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (0 : ℝ)) 0 ∧
      clarkeSubdiff xSqSinInv 0 = {p : ℝ →L[ℝ] ℝ | |p 1| ≤ 1} ∧
      clarkeSubdiff xSqSinInv 0 ≠ {ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (0 : ℝ)} ∧
      ∀ p : ℝ →L[ℝ] ℝ, ¬ HasStrongDerivAt xSqSinInv p 0 := by
  refine ⟨locallyLipschitz_xSqSinInv, fun _ hM ↦ lipschitzOnWith_xSqSinInv_Icc hM,
    hasDerivAt_xSqSinInv_zero, hasDerivAt_xSqSinInv_zero.hasFDerivAt,
    clarkeSubdiff_xSqSinInv_zero, ?_, not_hasStrongDerivAt_xSqSinInv_zero⟩
  intro heq
  have hid : ContinuousLinearMap.id ℝ ℝ ∈ clarkeSubdiff xSqSinInv 0 := by
    rw [clarkeSubdiff_xSqSinInv_zero]
    simp
  rw [heq, mem_singleton_iff] at hid
  have h1 := DFunLike.congr_fun hid (1 : ℝ)
  norm_num at h1

/-- On an open set `U` where `f` is locally Lipschitz, `clarkeSubdiff f x` is a singleton iff `f`
is strongly differentiable at `x ∈ U`. -/
theorem clarkeSubdiff_eq_singleton_iff_hasStrongDerivAt_on_open
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {f : X → ℝ} {x : X}
    (hU : IsOpen U) (hf : LocallyLipschitzOn U f) (hx : x ∈ U) :
    (∃ p : X →L[ℝ] ℝ, clarkeSubdiff f x = {p}) ↔ ∃ p : X →L[ℝ] ℝ, HasStrongDerivAt f p x := by
  have hlip := isLocallyLipschitzAt_of_locallyLipschitzOn hU hf hx
  exact exists_congr fun p ↦ hlip.clarkeSubdiff_eq_singleton_iff_hasStrongDerivAt

/-- On an open set `U` where `f` is locally Lipschitz, strong differentiability at `x ∈ U` implies
Hadamard differentiability at `x`. -/
theorem hasHadamardDerivAt_of_hasStrongDerivAt_on_open
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {f : X → ℝ} {p : X →L[ℝ] ℝ} {x : X}
    (hU : IsOpen U) (hf : LocallyLipschitzOn U f) (hx : x ∈ U)
    (hstr : HasStrongDerivAt f p x) :
    HasHadamardDerivAt f p x :=
  (isLocallyLipschitzAt_of_locallyLipschitzOn hU hf hx).hasHadamardDerivAt_of_hasStrongDerivAt hstr

/-- In a finite-dimensional real normed space (such as `EuclideanSpace ℝ (Fin n)`), strong
differentiability of a locally Lipschitz function on an open set `U` at `x ∈ U` implies Fréchet
differentiability at `x`. -/
theorem hasFDerivAt_of_hasStrongDerivAt_finiteDimensional
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {U : Set X} {f : X → ℝ} {p : X →L[ℝ] ℝ} {x : X}
    (hU : IsOpen U) (hf : LocallyLipschitzOn U f) (hx : x ∈ U)
    (hstr : HasStrongDerivAt f p x) :
    HasFDerivAt f p x :=
  (hasHadamardDerivAt_of_hasStrongDerivAt_on_open hU hf hx hstr).hasFDerivAt_of_finiteDimensional

/-- For a function locally Lipschitz on an open set `U`, `IsClarkeRegularAt f x` at `x ∈ U` holds
if and only if every direction `v` has classical right directional derivative equal to
`(clarkeDirDeriv f x v).toReal`. -/
theorem isClarkeRegularAt_iff_hasRightDirDerivAt_on_open
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {f : X → ℝ} {x : X}
    (hU : IsOpen U) (hf : LocallyLipschitzOn U f) (hx : x ∈ U) :
    IsClarkeRegularAt f x ↔ ∀ v : X, HasRightDirDerivAt f x v (clarkeDirDeriv f x v).toReal :=
  VariationalAnalysis.isClarkeRegularAt_iff_hasRightDirDerivAt
    (isLocallyLipschitzAt_of_locallyLipschitzOn hU hf hx)

/-- Differentiability hierarchy on an open set `U` for a locally Lipschitz function `f : X → ℝ`
at `x ∈ U`: (i) Gâteaux derivatives lie in `clarkeSubdiff f x`; (ii) `clarkeSubdiff f x` is a
singleton iff `f` is strongly differentiable at `x`, in which case it equals `{D_s f(x)}`;
(iii) strong differentiability implies Hadamard differentiability; (iv) strong differentiability
implies Clarke regularity. -/
theorem clarke_differentiability_hierarchy_on_open
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {f : X → ℝ} {x : X}
    (hU : IsOpen U) (hf : LocallyLipschitzOn U f) (hx : x ∈ U) :
    (∀ {p : X →L[ℝ] ℝ}, HasGateauxDerivAt f p x → p ∈ clarkeSubdiff f x) ∧
      ((∃ p : X →L[ℝ] ℝ, clarkeSubdiff f x = {p}) ↔
        ∃ p : X →L[ℝ] ℝ, HasStrongDerivAt f p x) ∧
      (∀ {p : X →L[ℝ] ℝ}, HasStrongDerivAt f p x → clarkeSubdiff f x = {p}) ∧
      (∀ {p : X →L[ℝ] ℝ}, HasStrongDerivAt f p x → HasHadamardDerivAt f p x) ∧
      (∀ {p : X →L[ℝ] ℝ}, HasStrongDerivAt f p x → IsClarkeRegularAt f x) := by
  have hlip := isLocallyLipschitzAt_of_locallyLipschitzOn hU hf hx
  exact ⟨fun hp ↦ hp.mem_clarkeSubdiff,
    clarkeSubdiff_eq_singleton_iff_hasStrongDerivAt_on_open hU hf hx,
    fun hstr ↦ hlip.clarkeSubdiff_eq_singleton_iff_hasStrongDerivAt.2 hstr,
    fun hstr ↦ hlip.hasHadamardDerivAt_of_hasStrongDerivAt hstr,
    fun hstr ↦ hstr.isClarkeRegularAt⟩

/-- If `f : X → ℝ` has Gâteaux derivative `D_G y` at every point of an open set `U` and `D_G` is
continuous within `U` at `x ∈ U`, then `f` is both Fréchet differentiable and strongly
differentiable at `x` with derivative `D_G x`. -/
theorem hasFDerivAt_and_hasStrongDerivAt_of_continuousWithinAt_gateauxDeriv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {f : X → ℝ} {D_G : X → X →L[ℝ] ℝ} {x : X}
    (hU : IsOpen U) (hx : x ∈ U)
    (hg : ∀ y ∈ U, HasGateauxDerivAt f (D_G y) y)
    (hcont : ContinuousWithinAt D_G U x) :
    HasFDerivAt f (D_G x) x ∧ HasStrongDerivAt f (D_G x) x :=
  VariationalAnalysis.hasFDerivAt_and_hasStrongDerivAt_of_continuousAt_gateauxDeriv
    hU hx hg (hcont.continuousAt (hU.mem_nhds hx))

/-- If `f : X → ℝ` has Gâteaux derivative `D_G y` at every point of an open set `U` and `D_G` is
continuous on `U`, then at every `x ∈ U`, `f` is Fréchet and strongly differentiable with
derivative `D_G x`, and `f` is both `ContDiffOn ℝ 1 f U` and `LocallyLipschitzOn U f` (without
assuming `U` is convex). -/
theorem contDiffOn_one_and_locallyLipschitzOn_of_continuousOn_gateauxDeriv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {f : X → ℝ} {D_G : X → X →L[ℝ] ℝ}
    (hU : IsOpen U) (hg : ∀ y ∈ U, HasGateauxDerivAt f (D_G y) y)
    (hcont : ContinuousOn D_G U) :
    (∀ x ∈ U, HasFDerivAt f (D_G x) x ∧ HasStrongDerivAt f (D_G x) x) ∧
      ContDiffOn ℝ 1 f U ∧ LocallyLipschitzOn U f := by
  have hpt : ∀ x ∈ U, HasFDerivAt f (D_G x) x ∧ HasStrongDerivAt f (D_G x) x := fun x hx ↦
    hasFDerivAt_and_hasStrongDerivAt_of_continuousWithinAt_gateauxDeriv hU hx hg (hcont x hx)
  exact ⟨hpt, contDiffOn_one_and_locallyLipschitzOn_of_hasFDerivAt_continuousOn
    hU (fun x hx ↦ (hpt x hx).1) hcont⟩

/-- Every real-valued locally Lipschitz convex function on an open set `U` (hence `U` is convex)
is Clarke regular at every `x ∈ U`. -/
theorem isClarkeRegularAt_of_locallyLipschitzOn_convexOn
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {f : X → ℝ} {x : X}
    (hU : IsOpen U) (hlip : LocallyLipschitzOn U f) (hf : ConvexOn ℝ U f) (hx : x ∈ U) :
    IsClarkeRegularAt f x :=
  VariationalAnalysis.isClarkeRegularAt_of_convexOn hU hx hf
    (isLocallyLipschitzAt_of_locallyLipschitzOn hU hlip hx)

/-- Dual identity for locally Lipschitz concave functions on an open set `U`: `-f` is Clarke
regular at `x ∈ U`, and consequently the right directional derivative of `f` at `x` exists in
every direction `v` and equals `(clarkeSuperDirDeriv f x v).toReal` (`f'(x; v) = f*(x; v)`). -/
theorem clarkeSuperDirDeriv_eq_rightDirDeriv_of_concaveOn
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {f : X → ℝ} {x : X}
    (hU : IsOpen U) (hlip : LocallyLipschitzOn U f) (hf : ConcaveOn ℝ U f) (hx : x ∈ U) :
    IsClarkeRegularAt (-f) x ∧
      ∀ v : X, HasRightDirDerivAt f x v (clarkeSuperDirDeriv f x v).toReal := by
  have hlip_neg : IsLocallyLipschitzAt (-f) x :=
    (isLocallyLipschitzAt_of_locallyLipschitzOn hU hlip hx).neg
  have hreg : IsClarkeRegularAt (-f) x :=
    VariationalAnalysis.isClarkeRegularAt_of_convexOn hU hx hf.neg hlip_neg
  refine ⟨hreg, fun v ↦ ?_⟩
  have hright := (VariationalAnalysis.isClarkeRegularAt_iff_hasRightDirDerivAt hlip_neg).1 hreg v
  have hneg_eq : (clarkeDirDeriv (-f) x v).toReal = -(clarkeSuperDirDeriv f x v).toReal := by
    rw [← neg_clarkeSuperDirDeriv_eq, EReal.toReal_neg_eq]
  rw [hneg_eq] at hright
  rw [hasRightDirDerivAt_iff] at hright ⊢
  have htend := hright.neg
  rw [neg_neg] at htend
  refine htend.congr fun t ↦ ?_
  simp only [Pi.neg_apply]
  ring

/-- Counterexample to the concave branch of Clarke regularity under all standing assumptions: on
`ℝ` (a Banach space), the set `U = Set.univ` is nonempty, open, and convex, and `f(x) = -|x|` is
locally Lipschitz and concave on `U`, yet fails `IsClarkeRegularAt f 0` because
`HasRightDirDerivAt f 0 1 (-1)` holds while `(clarkeDirDeriv f 0 1).toReal = 1`. -/
theorem propx_concave_counterexample :
    (Set.univ : Set ℝ).Nonempty ∧ IsOpen (Set.univ : Set ℝ) ∧ Convex ℝ (Set.univ : Set ℝ) ∧
      LocallyLipschitzOn (Set.univ : Set ℝ) (fun x : ℝ ↦ -|x|) ∧
      ConcaveOn ℝ (Set.univ : Set ℝ) (fun x : ℝ ↦ -|x|) ∧
      (0 : ℝ) ∈ (Set.univ : Set ℝ) ∧
      ¬ IsClarkeRegularAt (fun x : ℝ ↦ -|x|) 0 ∧
      HasRightDirDerivAt (fun x : ℝ ↦ -|x|) 0 1 (-1) ∧
      (clarkeDirDeriv (fun x : ℝ ↦ -|x|) 0 1).toReal = 1 := by
  obtain ⟨hcnc, hlip, hnot⟩ := not_isClarkeRegularAt_neg_abs_zero
  refine ⟨Set.univ_nonempty, isOpen_univ, convex_univ, hlip.locallyLipschitz.locallyLipschitzOn,
    hcnc, Set.mem_univ 0, hnot, ?_, ?_⟩
  · rw [hasRightDirDerivAt_iff]
    have hconst : (fun t : ℝ ↦ (-|(0 : ℝ) + t • (1 : ℝ)| - -|(0 : ℝ)|) / t) =ᶠ[𝓝[>] (0 : ℝ)]
        fun _ ↦ (-1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      rw [zero_add, smul_eq_mul, mul_one, abs_zero, neg_zero, sub_zero, abs_of_pos ht, neg_div,
        div_self ht.ne']
    exact tendsto_const_nhds.congr' hconst.symm
  · rw [clarkeDirDeriv_neg_abs_zero 1, abs_one, EReal.toReal_coe]

end StrongDifferentiabilityAndRegularity

end DynamicProgramming

/-! ### Extended-real correspondence marginal value and maximizer correspondences -/

section ERealCorrespondence

/-- Graph `{(x, y) | x ∈ S ∧ y ∈ Γ x}` of a correspondence `Γ : X → Set Y` restricted to `S`. -/
def correspondenceGraph {X Y : Type*} (S : Set X) (Γ : X → Set Y) : Set (X × Y) :=
  {p | p.1 ∈ S ∧ p.2 ∈ Γ p.1}

/-- Membership characterization for `correspondenceGraph`. -/
@[simp, grind =]
theorem mem_correspondenceGraph_iff {X Y : Type*} {S : Set X} {Γ : X → Set Y} {p : X × Y} :
    p ∈ correspondenceGraph S Γ ↔ p.1 ∈ S ∧ p.2 ∈ Γ p.1 := Iff.rfl

/-- Marginal supremum `x ↦ ⨆ y ∈ Γ x, f (x, y)` of an `EReal`-valued objective `f : X × Y → EReal`
along a correspondence `Γ : X → Set Y`. -/
noncomputable def erealCorrespondenceValue {X Y : Type*} (Γ : X → Set Y) (f : X × Y → EReal)
    (x : X) : EReal :=
  ⨆ y ∈ Γ x, f (x, y)

/-- Definitional unfolding of `erealCorrespondenceValue`. -/
theorem erealCorrespondenceValue_def {X Y : Type*} (Γ : X → Set Y) (f : X × Y → EReal) (x : X) :
    erealCorrespondenceValue Γ f x = ⨆ y ∈ Γ x, f (x, y) := rfl

/-- Evaluation of `erealCorrespondenceValue` as an indexed supremum over `Γ x`. -/
theorem erealCorrespondenceValue_apply {X Y : Type*} (Γ : X → Set Y) (f : X × Y → EReal)
    (x : X) :
    erealCorrespondenceValue Γ f x = ⨆ y ∈ Γ x, f (x, y) := rfl

/-- Parametric maximizer correspondence `x ↦ {y ∈ Γ x | ∀ z ∈ Γ x, f (x, z) ≤ f (x, y)}` for an
`EReal`-valued objective `f : X × Y → EReal`. -/
def erealCorrespondenceArgmax {X Y : Type*} (Γ : X → Set Y) (f : X × Y → EReal) (x : X) :
    Set Y :=
  {y ∈ Γ x | ∀ z ∈ Γ x, f (x, z) ≤ f (x, y)}

/-- Definitional unfolding of `erealCorrespondenceArgmax`. -/
theorem erealCorrespondenceArgmax_def {X Y : Type*} (Γ : X → Set Y) (f : X × Y → EReal)
    (x : X) :
    erealCorrespondenceArgmax Γ f x = {y ∈ Γ x | ∀ z ∈ Γ x, f (x, z) ≤ f (x, y)} := rfl

/-- Membership characterization for `erealCorrespondenceArgmax`. -/
@[simp, grind =]
theorem mem_erealCorrespondenceArgmax_iff {X Y : Type*} {Γ : X → Set Y} {f : X × Y → EReal}
    {x : X} {y : Y} :
    y ∈ erealCorrespondenceArgmax Γ f x ↔ y ∈ Γ x ∧ ∀ z ∈ Γ x, f (x, z) ≤ f (x, y) := Iff.rfl

/-- Every element of `erealCorrespondenceArgmax Γ f x` lies in `Γ x`. -/
theorem erealCorrespondenceArgmax_subset {X Y : Type*} (Γ : X → Set Y) (f : X × Y → EReal)
    (x : X) :
    erealCorrespondenceArgmax Γ f x ⊆ Γ x := fun _ hy ↦ hy.1

/-- Every feasible `y ∈ Γ x` satisfies `f (x, y) ≤ erealCorrespondenceValue Γ f x`. -/
theorem le_erealCorrespondenceValue {X Y : Type*} {Γ : X → Set Y} {f : X × Y → EReal}
    {x : X} {y : Y} (hy : y ∈ Γ x) :
    f (x, y) ≤ erealCorrespondenceValue Γ f x :=
  le_biSup (f := fun z ↦ f (x, z)) hy

/-- Any `y ∈ erealCorrespondenceArgmax Γ f x` attains `erealCorrespondenceValue Γ f x`. -/
theorem erealCorrespondenceValue_eq_of_mem_erealCorrespondenceArgmax {X Y : Type*}
    {Γ : X → Set Y} {f : X × Y → EReal} {x : X} {y : Y}
    (hy : y ∈ erealCorrespondenceArgmax Γ f x) :
    erealCorrespondenceValue Γ f x = f (x, y) :=
  le_antisymm (iSup₂_le fun z hz ↦ hy.2 z hz) (le_erealCorrespondenceValue hy.1)

/-- Characterization of `erealCorrespondenceArgmax` via equality with `erealCorrespondenceValue`. -/
theorem mem_erealCorrespondenceArgmax_iff_eq_erealCorrespondenceValue {X Y : Type*}
    {Γ : X → Set Y} {f : X × Y → EReal} {x : X} {y : Y} :
    y ∈ erealCorrespondenceArgmax Γ f x ↔
      y ∈ Γ x ∧ f (x, y) = erealCorrespondenceValue Γ f x := by
  refine ⟨fun hy ↦ ⟨hy.1, (erealCorrespondenceValue_eq_of_mem_erealCorrespondenceArgmax hy).symm⟩,
    fun ⟨hy, heq⟩ ↦ ⟨hy, fun z hz ↦ ?_⟩⟩
  rw [heq]
  exact le_erealCorrespondenceValue hz

/-- Nonemptiness of `erealCorrespondenceArgmax Γ f x` on a nonempty compact fiber `Γ x` where
`y ↦ f (x, y)` is upper semicontinuous. -/
theorem nonempty_erealCorrespondenceArgmax {X Y : Type*} [TopologicalSpace Y]
    {Γ : X → Set Y} {f : X × Y → EReal} {x : X}
    (hne : (Γ x).Nonempty) (hK : IsCompact (Γ x))
    (hf : UpperSemicontinuousOn (fun y ↦ f (x, y)) (Γ x)) :
    (erealCorrespondenceArgmax Γ f x).Nonempty := by
  obtain ⟨y, hy, hmax⟩ := hf.exists_isMaxOn hne hK
  exact ⟨y, hy, fun z hz ↦ isMaxOn_iff.mp hmax z hz⟩

/-- Compactness of `erealCorrespondenceArgmax Γ f x` when `Γ x` is compact and `y ↦ f (x, y)` is
upper semicontinuous on `Γ x`. -/
theorem isCompact_erealCorrespondenceArgmax {X Y : Type*} [TopologicalSpace Y]
    {Γ : X → Set Y} {f : X × Y → EReal} {x : X}
    (hK : IsCompact (Γ x)) (hf : UpperSemicontinuousOn (fun y ↦ f (x, y)) (Γ x)) :
    IsCompact (erealCorrespondenceArgmax Γ f x) := by
  have hKc : CompactSpace (Γ x) := isCompact_iff_compactSpace.mp hK
  have hg : UpperSemicontinuous ((Γ x).domRestrict (fun y ↦ f (x, y))) :=
    upperSemicontinuousOn_iff_restrict.mpr hf
  have hclosed : IsClosed {q : Γ x | ∀ w : Γ x,
      (Γ x).domRestrict (fun y ↦ f (x, y)) w ≤ (Γ x).domRestrict (fun y ↦ f (x, y)) q} := by
    have hEq : {q : Γ x | ∀ w : Γ x,
        (Γ x).domRestrict (fun y ↦ f (x, y)) w ≤ (Γ x).domRestrict (fun y ↦ f (x, y)) q} =
        ⋂ w : Γ x, (Γ x).domRestrict (fun y ↦ f (x, y)) ⁻¹'
          Ici ((Γ x).domRestrict (fun y ↦ f (x, y)) w) := by
      ext q
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ici]
    rw [hEq]
    exact isClosed_iInter fun w ↦ hg.isClosed_preimage _
  have himg : Subtype.val '' {q : Γ x | ∀ w : Γ x,
      (Γ x).domRestrict (fun y ↦ f (x, y)) w ≤ (Γ x).domRestrict (fun y ↦ f (x, y)) q} =
      erealCorrespondenceArgmax Γ f x := by
    ext z
    constructor
    · rintro ⟨⟨y', hy'T⟩, hy'max, rfl⟩
      exact ⟨hy'T, fun w hwT ↦ hy'max ⟨w, hwT⟩⟩
    · rintro ⟨hyT, hymax⟩
      exact ⟨⟨z, hyT⟩, fun w ↦ hymax w.1 w.2, rfl⟩
  rw [← himg]
  exact hclosed.isCompact.image continuous_subtype_val

/-- Berge's marginal upper semicontinuity theorem for `EReal`-valued objectives on `S`. -/
theorem upperSemicontinuousOn_erealCorrespondenceValue {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {Γ : X → Set Y} {f : X × Y → EReal} {S : Set X}
    (hK : ∀ x ∈ S, IsCompact (Γ x))
    (hΓu : UpperHemicontinuousOn Γ S) (hf : UpperSemicontinuousOn f (correspondenceGraph S Γ)) :
    UpperSemicontinuousOn (erealCorrespondenceValue Γ f) S := by
  classical
  intro x₀ hx₀ c hc
  obtain ⟨c', hvc', hc'c⟩ := exists_between hc
  have hfx₀ : UpperSemicontinuousOn (fun y ↦ f (x₀, y)) (Γ x₀) :=
    hf.comp (Continuous.prodMk_right x₀).continuousOn fun y hy ↦ ⟨hx₀, hy⟩
  have hlt_x₀ : ∀ y ∈ Γ x₀, f (x₀, y) < c' := fun y hy ↦
    (le_erealCorrespondenceValue hy).trans_lt hvc'
  have hpoint : ∀ q : Γ x₀, ∃ A : Set X, ∃ V : Set Y,
      A ∈ 𝓝[S] x₀ ∧ IsOpen V ∧ q.1 ∈ V ∧ ∀ x ∈ A, ∀ z ∈ V, (x, z) ∈ correspondenceGraph S Γ →
        f (x, z) < c' := by
    rintro ⟨y, hy⟩
    have hev : ∀ᶠ p in 𝓝[correspondenceGraph S Γ] (x₀, y), f p < c' :=
      upperSemicontinuousWithinAt_iff.mp (hf (x₀, y) ⟨hx₀, hy⟩) c' (hlt_x₀ y hy)
    rw [nhdsWithin, Filter.eventually_inf_principal, nhds_prod_eq] at hev
    obtain ⟨A₀, hA₀, B₀, hB₀, hAB⟩ := Filter.mem_prod_iff.mp hev
    obtain ⟨V, hVB₀, hVo, hyV⟩ := mem_nhds_iff.mp hB₀
    exact ⟨S ∩ A₀, V, inter_mem_nhdsWithin S hA₀, hVo, hyV,
      fun x hx z hz hxz ↦ hAB (mk_mem_prod hx.2 (hVB₀ hz)) hxz⟩
  choose A V hAmem hVo hqV hAVlt using hpoint
  have hcov : Γ x₀ ⊆ ⋃ q : Γ x₀, V q := fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hqV ⟨y, hy⟩⟩
  obtain ⟨F, hFcov⟩ := (hK x₀ hx₀).elim_finite_subcover V hVo hcov
  have hWo : IsOpen (⋃ q ∈ F, V q) := isOpen_biUnion fun q _ ↦ hVo q
  have hTuW : ∀ᶠ x in 𝓝[S] x₀, Γ x ⊆ ⋃ q ∈ F, V q :=
    UpperHemicontinuousWithinAt.forall_isOpen (hΓu x₀ hx₀) _ hWo hFcov
  have hAfin : (⋂ q ∈ F, A q) ∈ 𝓝[S] x₀ := (Finset.iInter_mem_sets F).mpr fun q _ ↦ hAmem q
  filter_upwards [self_mem_nhdsWithin, hTuW, hAfin] with x hxs hTxW hxA
  have hle : erealCorrespondenceValue Γ f x ≤ c' := by
    rw [erealCorrespondenceValue_def]
    refine iSup₂_le fun z hzT ↦ ?_
    obtain ⟨q, hqF, hzVq⟩ := mem_iUnion₂.mp (hTxW hzT)
    exact (hAVlt q x (mem_iInter₂.mp hxA q hqF) z hzVq ⟨hxs, hzT⟩).le
  exact hle.trans_lt hc'c

/-- Decoupled upper hemicontinuity of `erealCorrespondenceArgmax` within `S` at `x₀` when `Γ` is
upper hemicontinuous within `S` at `x₀` with compact fiber `Γ x₀`, `f` is upper semicontinuous on
`correspondenceGraph S Γ`, and `erealCorrespondenceValue Γ f` is lower semicontinuous within `S`
at `x₀`. -/
theorem upperHemicontinuousWithinAt_erealCorrespondenceArgmax_of_lowerSemicontinuousWithinAt
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {Γ : X → Set Y} {f : X × Y → EReal}
    {S : Set X} {x₀ : X} (hx₀ : x₀ ∈ S) (hK₀ : IsCompact (Γ x₀))
    (hΓu : UpperHemicontinuousWithinAt Γ S x₀)
    (hfu : UpperSemicontinuousOn f (correspondenceGraph S Γ))
    (hvl : LowerSemicontinuousWithinAt (erealCorrespondenceValue Γ f) S x₀) :
    UpperHemicontinuousWithinAt (erealCorrespondenceArgmax Γ f) S x₀ := by
  classical
  refine UpperHemicontinuousWithinAt.of_forall_isOpen fun G hGo hMG ↦ ?_
  let K₀ : Set Y := Γ x₀ ∩ Gᶜ
  have hK₀c : IsCompact K₀ := hK₀.inter_right hGo.isClosed_compl
  have hpoint : ∀ q : K₀, ∃ V : Set Y, ∃ N : Set X,
      IsOpen V ∧ q.1 ∈ V ∧ N ∈ 𝓝[S] x₀ ∧
        ∀ x' ∈ N, ∀ y' ∈ Γ x' ∩ V, y' ∉ erealCorrespondenceArgmax Γ f x' := by
    rintro ⟨y, hyΓ, hyG⟩
    have hynotM : y ∉ erealCorrespondenceArgmax Γ f x₀ := fun hyM ↦ hyG (hMG hyM)
    rw [mem_erealCorrespondenceArgmax_iff] at hynotM
    push Not at hynotM
    obtain ⟨z, hzΓ, hlt⟩ := hynotM hyΓ
    obtain ⟨c, hyc, hcz⟩ := exists_between (hlt.trans_le (le_erealCorrespondenceValue hzΓ))
    have hev₁ : ∀ᶠ p in 𝓝[correspondenceGraph S Γ] (x₀, y), f p < c :=
      upperSemicontinuousWithinAt_iff.mp (hfu (x₀, y) ⟨hx₀, hyΓ⟩) c hyc
    rw [nhdsWithin, Filter.eventually_inf_principal, nhds_prod_eq] at hev₁
    obtain ⟨A₀, hA₀, B₀, hB₀, hAB₁⟩ := Filter.mem_prod_iff.mp hev₁
    obtain ⟨V, hVB₀, hVo, hyV⟩ := mem_nhds_iff.mp hB₀
    have hev₂ : ∀ᶠ x' in 𝓝[S] x₀, c < erealCorrespondenceValue Γ f x' := hvl c hcz
    refine ⟨V, (S ∩ A₀) ∩ {x' | c < erealCorrespondenceValue Γ f x'}, hVo, hyV,
      Filter.inter_mem (inter_mem_nhdsWithin S hA₀) hev₂, ?_⟩
    rintro x' ⟨⟨hx'S, hx'A₀⟩, hcv⟩ y' ⟨hy'Γ, hy'V⟩ hy'M
    have h1 : f (x', y') < c := hAB₁ (mk_mem_prod hx'A₀ (hVB₀ hy'V)) ⟨hx'S, hy'Γ⟩
    exact (h1.trans hcv).not_ge
      ((erealCorrespondenceValue_eq_of_mem_erealCorrespondenceArgmax hy'M).symm.ge)
  choose V N hVo hqV hNmem hNdisj using hpoint
  have hKcov : K₀ ⊆ ⋃ q : K₀, V q := fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hqV ⟨y, hy⟩⟩
  obtain ⟨F, hFcov⟩ := hK₀c.elim_finite_subcover V hVo hKcov
  have hGo' : IsOpen (G ∪ ⋃ q ∈ F, V q) := hGo.union (isOpen_biUnion fun q _ ↦ hVo q)
  have hSub' : Γ x₀ ⊆ G ∪ ⋃ q ∈ F, V q := fun y hy ↦
    if hyG : y ∈ G then Or.inl hyG else Or.inr (hFcov ⟨hy, hyG⟩)
  filter_upwards [UpperHemicontinuousWithinAt.forall_isOpen hΓu _ hGo' hSub',
    (Finset.iInter_mem_sets F).mpr fun q _ ↦ hNmem q] with x' hx'Γ hx'N y' hy'M
  rcases hx'Γ (erealCorrespondenceArgmax_subset Γ f x' hy'M) with hy'G | hy'U
  · exact hy'G
  · obtain ⟨q, hqF, hy'Vq⟩ := mem_iUnion₂.mp hy'U
    exact absurd hy'M (hNdisj q x' (mem_iInter₂.mp hx'N q hqF) y'
      ⟨erealCorrespondenceArgmax_subset Γ f x' hy'M, hy'Vq⟩)

/-- Two-sided Berge maximizer upper hemicontinuity theorem within `S` at `x₀` for `EReal`-valued
objectives. -/
theorem upperHemicontinuousWithinAt_erealCorrespondenceArgmax {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {Γ : X → Set Y} {f : X × Y → EReal} {S : Set X} {x₀ : X}
    (hx₀ : x₀ ∈ S) (hK₀ : IsCompact (Γ x₀))
    (hΓu : UpperHemicontinuousWithinAt Γ S x₀) (hΓl : LowerHemicontinuousWithinAt Γ S x₀)
    (hf : ContinuousOn f (correspondenceGraph S Γ)) :
    UpperHemicontinuousWithinAt (erealCorrespondenceArgmax Γ f) S x₀ := by
  classical
  refine UpperHemicontinuousWithinAt.of_forall_isOpen fun G hGo hMG ↦ ?_
  let K₀ : Set Y := Γ x₀ ∩ Gᶜ
  have hK₀c : IsCompact K₀ := hK₀.inter_right hGo.isClosed_compl
  have hpoint : ∀ q : K₀, ∃ V : Set Y, ∃ N : Set X,
      IsOpen V ∧ q.1 ∈ V ∧ N ∈ 𝓝[S] x₀ ∧
        ∀ x' ∈ N, ∀ y' ∈ Γ x' ∩ V, y' ∉ erealCorrespondenceArgmax Γ f x' := by
    rintro ⟨y, hyΓ, hyG⟩
    have hynotM : y ∉ erealCorrespondenceArgmax Γ f x₀ := fun hyM ↦ hyG (hMG hyM)
    rw [mem_erealCorrespondenceArgmax_iff] at hynotM
    push Not at hynotM
    obtain ⟨z, hzΓ, hlt⟩ := hynotM hyΓ
    obtain ⟨c, hyc, hcz⟩ := exists_between hlt
    have hev₁ : ∀ᶠ p in 𝓝[correspondenceGraph S Γ] (x₀, y), f p < c :=
      upperSemicontinuousWithinAt_iff.mp (hf.upperSemicontinuousOn (x₀, y) ⟨hx₀, hyΓ⟩) c hyc
    have hev₂ : ∀ᶠ p in 𝓝[correspondenceGraph S Γ] (x₀, z), c < f p :=
      lowerSemicontinuousWithinAt_iff.mp (hf.lowerSemicontinuousOn (x₀, z) ⟨hx₀, hzΓ⟩) c hcz
    rw [nhdsWithin, Filter.eventually_inf_principal, nhds_prod_eq] at hev₁ hev₂
    obtain ⟨A₁, hA₁, B₁, hB₁, hAB₁⟩ := Filter.mem_prod_iff.mp hev₁
    obtain ⟨A₂, hA₂, B₂, hB₂, hAB₂⟩ := Filter.mem_prod_iff.mp hev₂
    obtain ⟨V, hVB₁, hVo, hyV⟩ := mem_nhds_iff.mp hB₁
    obtain ⟨W, hWB₂, hWo, hzW⟩ := mem_nhds_iff.mp hB₂
    have hΓlW : ∀ᶠ x' in 𝓝[S] x₀, (Γ x' ∩ W).Nonempty :=
      lowerHemicontinuousWithinAt_iff.mp hΓl W hWo ⟨z, hzΓ, hzW⟩
    refine ⟨V, (S ∩ (A₁ ∩ A₂)) ∩ {x' | (Γ x' ∩ W).Nonempty}, hVo, hyV,
      Filter.inter_mem (inter_mem_nhdsWithin S (Filter.inter_mem hA₁ hA₂)) hΓlW, ?_⟩
    rintro x' ⟨⟨hx'S, hx'A₁, hx'A₂⟩, z', hz'Γ, hz'W⟩ y' ⟨hy'Γ, hy'V⟩ hy'M
    have h1 : f (x', y') < c := hAB₁ (mk_mem_prod hx'A₁ (hVB₁ hy'V)) ⟨hx'S, hy'Γ⟩
    have h2 : c < f (x', z') := hAB₂ (mk_mem_prod hx'A₂ (hWB₂ hz'W)) ⟨hx'S, hz'Γ⟩
    exact (h1.trans h2).not_ge (hy'M.2 z' hz'Γ)
  choose V N hVo hqV hNmem hNdisj using hpoint
  have hKcov : K₀ ⊆ ⋃ q : K₀, V q := fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hqV ⟨y, hy⟩⟩
  obtain ⟨F, hFcov⟩ := hK₀c.elim_finite_subcover V hVo hKcov
  have hGo' : IsOpen (G ∪ ⋃ q ∈ F, V q) := hGo.union (isOpen_biUnion fun q _ ↦ hVo q)
  have hSub' : Γ x₀ ⊆ G ∪ ⋃ q ∈ F, V q := fun y hy ↦
    if hyG : y ∈ G then Or.inl hyG else Or.inr (hFcov ⟨hy, hyG⟩)
  filter_upwards [UpperHemicontinuousWithinAt.forall_isOpen hΓu _ hGo' hSub',
    (Finset.iInter_mem_sets F).mpr fun q _ ↦ hNmem q] with x' hx'Γ hx'N y' hy'M
  rcases hx'Γ (erealCorrespondenceArgmax_subset Γ f x' hy'M) with hy'G | hy'U
  · exact hy'G
  · obtain ⟨q, hqF, hy'Vq⟩ := mem_iUnion₂.mp hy'U
    exact absurd hy'M (hNdisj q x' (mem_iInter₂.mp hx'N q hqF) y'
      ⟨erealCorrespondenceArgmax_subset Γ f x' hy'M, hy'Vq⟩)

/-- Two-sided Berge maximizer upper hemicontinuity theorem on `S` for `EReal`-valued objectives. -/
theorem upperHemicontinuousOn_erealCorrespondenceArgmax {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {Γ : X → Set Y} {f : X × Y → EReal} {S : Set X}
    (hK : ∀ x ∈ S, IsCompact (Γ x)) (hΓu : UpperHemicontinuousOn Γ S)
    (hΓl : LowerHemicontinuousOn Γ S) (hf : ContinuousOn f (correspondenceGraph S Γ)) :
    UpperHemicontinuousOn (erealCorrespondenceArgmax Γ f) S :=
  fun x₀ hx₀ ↦ upperHemicontinuousWithinAt_erealCorrespondenceArgmax hx₀ (hK x₀ hx₀)
    (hΓu x₀ hx₀) (hΓl x₀ hx₀) hf

/-- Sequential extraction along an upper hemicontinuous correspondence in a pseudometric space:
if `G` is upper hemicontinuous at `xBar`, `closure (G xBar)` is compact, `z n → xBar`, and
`y n ∈ G (z n)`, then some subsequence `y ∘ φ` converges to a point `yBar ∈ closure (G xBar)`. -/
theorem exists_subseq_tendsto_closure_of_upperHemicontinuousAt {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {G : X → Set Y} {xBar : X} (hG : UpperHemicontinuousAt G xBar)
    (hK : IsCompact (closure (G xBar))) {z : ℕ → X} (hz : Tendsto z atTop (𝓝 xBar))
    {y : ℕ → Y} (hy : ∀ n, y n ∈ G (z n)) :
    ∃ yBar ∈ closure (G xBar), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 yBar) := by
  have hcl_ne : (closure (G xBar)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hGemp : G xBar = ∅ := Set.eq_empty_of_subset subset_closure hemp
    have hev : ∀ᶠ x in 𝓝 xBar, G x ⊆ ∅ :=
      UpperHemicontinuousAt.forall_isOpen hG ∅ isOpen_empty (hGemp ▸ Subset.rfl)
    obtain ⟨n, hn⟩ := (hz.eventually hev).exists
    exact hn (hy n)
  have hex : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ w ∈ closure (G xBar),
      dist (y n) w < 1 / ((k : ℝ) + 1) := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hsub : G xBar ⊆ Metric.thickening (1 / ((k : ℝ) + 1)) (closure (G xBar)) :=
      subset_closure.trans (Metric.self_subset_thickening hpos _)
    have hev := hz.eventually
      (UpperHemicontinuousAt.forall_isOpen hG _ Metric.isOpen_thickening hsub)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    exact ⟨N, fun n hn ↦ Metric.mem_thickening_iff.mp (hN n hn (hy n))⟩
  choose N hN using hex
  let idx : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hidx_ge : ∀ k, N k ≤ idx k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  choose w hw_mem hw_dist using fun k ↦ hN k (idx k) (hidx_ge k)
  obtain ⟨yBar, hyBar, ψ, hψ_mono, hw_lim⟩ := hK.tendsto_subseq hw_mem
  refine ⟨yBar, hyBar, idx ∘ ψ, hidx_mono.comp hψ_mono, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at hw_lim ⊢
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
    (by
      rw [← add_zero (0 : ℝ)]
      exact hw_lim.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop))
  calc dist (y (idx (ψ k))) yBar
      ≤ dist (y (idx (ψ k))) (w (ψ k)) + dist (w (ψ k)) yBar := dist_triangle _ _ _
    _ ≤ dist ((w ∘ ψ) k) yBar + ((fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∘ ψ) k := by
        dsimp only [Function.comp_apply]
        rw [add_comm]
        exact add_le_add le_rfl (hw_dist (ψ k)).le

end ERealCorrespondence

end Papers.arxiv_2509_17103
