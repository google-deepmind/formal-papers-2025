module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanan Zhao, Qiaoli Dong, Yufei Zhao,
   Chunlin Wu, "A fast iterative thresholding and support-and-scale shrinking algorithm (fits3)
   for non-lipschitz group sparse optimization (i): the case of least-squares fidelity",
   arXiv:2501.04491v1, https://arxiv.org/abs/2501.04491. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2501_04491.Subdifferential

/-!
# The FITS³ Algorithm, Surrogate Decomposition, Exact Solvers, and Support Stabilization

This module formalizes the fast iterative thresholding and support-and-scale shrinking (`FITS³`)
algorithm, its majorization–minimization surrogate functionals, strong convexity and subdifferential
optimality of the group subproblems, closed-form exact solvers for `p = 1` and `p = 2`, the
extrapolation threshold `tBar` and descent quadratic, finite group-support stabilization, and
recursive construction of exact `p = 1` and `p = 2` `FITS³` sequences.

## Main declarations

* Thresholding, extrapolation, gradient step, and surrogate functionals:
  `Papers.arxiv_2501_04491.groupThreshold`, `Papers.arxiv_2501_04491.thresholdSupport`,
  `Papers.arxiv_2501_04491.tildePrev`, `Papers.arxiv_2501_04491.extrapolate`,
  `Papers.arxiv_2501_04491.fits3Z`, `Papers.arxiv_2501_04491.gradStepY`,
  `Papers.arxiv_2501_04491.surrogateF`, `Papers.arxiv_2501_04491.surrogateJ0`,
  `Papers.arxiv_2501_04491.surrogateJGroup`,
  `Papers.arxiv_2501_04491.surrogateF_eq_surrogateJ0_add_sum`,
  `Papers.arxiv_2501_04491.surrogateJ0_eq_half_norm_sq_of_support_subset`,
  `Papers.arxiv_2501_04491.surrogateJGroup_eq_proximal_add_const`.
* Strong convexity and subdifferential optimality:
  `Papers.arxiv_2501_04491.strongConvexOn_surrogateJGroup`,
  `Papers.arxiv_2501_04491.mem_limitingSubdiff_surrogateJGroup_iff`,
  `Papers.arxiv_2501_04491.surrogateJGroup_subgrad_ineq`,
  `Papers.arxiv_2501_04491.surrogateJGroup_optcon_gt_one`,
  `Papers.arxiv_2501_04491.surrogateJGroup_optcon_one`.
* Closed-form exact solvers for `p = 1` and `p = 2`:
  `Papers.arxiv_2501_04491.softThreshold_eq_max_mul_sign`,
  `Papers.arxiv_2501_04491.isMinOn_surrogateJGroup_softThreshold`,
  `Papers.arxiv_2501_04491.isMinOn_surrogateJGroup_one_iff_eq_softThreshold`,
  `Papers.arxiv_2501_04491.zero_mem_limitingSubdiff_surrogateJGroup_softThreshold`,
  `Papers.arxiv_2501_04491.groupShrink`, `Papers.arxiv_2501_04491.proximal_gap_groupShrink`,
  `Papers.arxiv_2501_04491.isMinOn_surrogateJGroup_groupShrink`,
  `Papers.arxiv_2501_04491.isMinOn_surrogateJGroup_two_iff_eq_groupShrink`,
  `Papers.arxiv_2501_04491.zero_mem_limitingSubdiff_surrogateJGroup_groupShrink`.
* Extrapolation threshold and descent quadratic:
  `Papers.arxiv_2501_04491.tBar`, `Papers.arxiv_2501_04491.descentCoeff`,
  `Papers.arxiv_2501_04491.tBar_eq_source_formula`, `Papers.arxiv_2501_04491.tBar_pos`,
  `Papers.arxiv_2501_04491.tBar_le_one`, `Papers.arxiv_2501_04491.tBar_zero`,
  `Papers.arxiv_2501_04491.descentCoeff_tBar_eq_zero`,
  `Papers.arxiv_2501_04491.descentCoeff_anti`,
  `Papers.arxiv_2501_04491.descentCoeff_pos_of_lt_tBar`.
* `FITS³` sequences, finite support stabilization, and exact recursive sequences:
  `Papers.arxiv_2501_04491.IsFITS3Sequence`,
  `Papers.arxiv_2501_04491.exists_support_stabilize`,
  `Papers.arxiv_2501_04491.fits3Z_eq_of_ge_succ`,
  `Papers.arxiv_2501_04491.fits3ExactStepL1`, `Papers.arxiv_2501_04491.fits3ExactSeqL1`,
  `Papers.arxiv_2501_04491.isFITS3Sequence_fits3ExactSeqL1`,
  `Papers.arxiv_2501_04491.fits3ExactStepL2`, `Papers.arxiv_2501_04491.fits3ExactSeqL2`,
  `Papers.arxiv_2501_04491.isFITS3Sequence_fits3ExactSeqL2`.

## Source correspondence

Anchored to `FITS3-group.tex` (`arXiv:2501.04491v1`, submitted
2025-01-08):

* Algorithm 1 step 1 (`FITS3-group.tex`, lines 575–582, 717–730): `groupThreshold`,
  `thresholdSupport`, `tildePrev`, `thresholdSupport_subset_groupSupport`,
  `mem_thresholdSupport_iff`.
* Eq. (10) (`FITS3-group.tex`, lines 636–709, 731–743): `extrapolate`,
  `fits3Z`, `gradStepY`, `surrogateJGroup_eq_proximal_add_const`, `softThreshold_eq_max_mul_sign`,
  `isMinOn_surrogateJGroup_softThreshold`, `groupShrink`, `isMinOn_surrogateJGroup_groupShrink`.
* Surrogate decomposition and strong convexity (Eq. (13), `FITS3-group.tex`, lines 892–938,
  1129–1139): `surrogateF`, `surrogateJ0`, `surrogateJGroup`, `surrogateF_eq_surrogateJ0_add_sum`,
  `surrogateJ0_eq_half_norm_sq_of_support_subset`, `strongConvexOn_surrogateJGroup`,
  `surrogateJGroup_subgrad_ineq`.
* Inexact optimality condition, `tBar`, Remark 3, and finite support stabilization
  (Algorithm 1, Eq. (14), Eq. (16), `FITS3-group.tex`, lines 940–962): `IsFITS3Sequence`, `tBar`,
  `tBar_eq_source_formula`, `tBar_zero`, `descentCoeff`, `descentCoeff_pos_of_lt_tBar`,
  `exists_support_stabilize`, `fits3Z_eq_of_ge_succ`, `isFITS3Sequence_fits3ExactSeqL1`,
  `isFITS3Sequence_fits3ExactSeqL2`.
* Subproblem optimality conditions (Eq. (30)–(33), `FITS3-group.tex`, lines 1227–1255):
  `mem_limitingSubdiff_surrogateJGroup_iff`, `surrogateJGroup_optcon_gt_one`,
  `surrogateJGroup_optcon_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology VariationalAnalysis
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2501_04491

/-! ### 1. Thresholding, Extrapolation, Gradient Step, and Surrogate Decomposition -/

section SurrogateSetup

/-- Groupwise hard-thresholding operator `\tilde{x}` setting group `g_i` to `0` whenever
`‖x_{g_i}‖_p < τ`. -/
def groupThreshold {n r : ℕ} (G : GroupPartition n r) (p τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n ↦ if τ ≤ groupLpNorm G p x (G.groupOf j) then x j else 0)

/-- Definitional unfolding of `groupThreshold`. -/
theorem groupThreshold_def {n r : ℕ} (G : GroupPartition n r) (p τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    groupThreshold G p τ x =
      WithLp.toLp 2 (fun j : Fin n ↦ if τ ≤ groupLpNorm G p x (G.groupOf j) then x j else 0) :=
  by rfl

/-- Coordinatewise evaluation of `groupThreshold`. -/
@[simp, grind =]
theorem groupThreshold_apply {n r : ℕ} (G : GroupPartition n r) (p τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    groupThreshold G p τ x j = if τ ≤ groupLpNorm G p x (G.groupOf j) then x j else 0 := by rfl

/-- Restriction of `groupThreshold G p τ x` to a retained group with `τ ≤ ‖x_{g_i}‖_p`. -/
theorem restrictGroup_groupThreshold_of_ge {n r : ℕ} (G : GroupPartition n r) (p : ℝ) {τ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin r} (h : τ ≤ groupLpNorm G p x i) :
    G.restrictGroup i (groupThreshold G p τ x) = G.restrictGroup i x := by
  ext ⟨j, hj⟩
  have hgi : G.groupOf j = i := G.groupOf_eq_iff.mpr hj
  simp [hgi, h]

/-- Restriction of `groupThreshold G p τ x` to a thresholded group with `‖x_{g_i}‖_p < τ`. -/
theorem restrictGroup_groupThreshold_of_lt {n r : ℕ} (G : GroupPartition n r) (p : ℝ) {τ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin r} (h : groupLpNorm G p x i < τ) :
    G.restrictGroup i (groupThreshold G p τ x) = 0 := by
  ext ⟨j, hj⟩
  have hgi : G.groupOf j = i := G.groupOf_eq_iff.mpr hj
  simp [hgi, not_le.mpr h]

/-- Group `ℓ_p` norm of `groupThreshold G p τ x` on a retained group (`τ ≤ ‖x_{g_i}‖_p`). -/
theorem groupLpNorm_groupThreshold_of_ge {n r : ℕ} (G : GroupPartition n r) (p : ℝ) {τ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin r} (h : τ ≤ groupLpNorm G p x i) :
    groupLpNorm G p (groupThreshold G p τ x) i = groupLpNorm G p x i := by
  rw [groupLpNorm_def, groupLpNorm_def]; congr 1; funext ⟨j, hj⟩
  have hgi : G.groupOf j = i := G.groupOf_eq_iff.mpr hj
  simp [hgi, h]

/-- Group `ℓ_p` norm of `groupThreshold G p τ x` on a thresholded group (`‖x_{g_i}‖_p < τ`). -/
theorem groupLpNorm_groupThreshold_of_lt {n r : ℕ} (G : GroupPartition n r) {p : ℝ} (hp : 0 < p)
    {τ : ℝ} {x : EuclideanSpace ℝ (Fin n)} {i : Fin r} (h : groupLpNorm G p x i < τ) :
    groupLpNorm G p (groupThreshold G p τ x) i = 0 := by
  rw [groupLpNorm_eq_zero_iff G hp]
  exact restrictGroup_groupThreshold_of_lt G p h

/-- Thresholded group support set `\tilde{\mathcal{S}}^k = \mathcal{S}(\tilde{x}^k)`. -/
def thresholdSupport {n r : ℕ} (G : GroupPartition n r) (p τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin r) :=
  groupSupport G (groupThreshold G p τ x)

/-- Definitional unfolding of `thresholdSupport`. -/
theorem thresholdSupport_def {n r : ℕ} (G : GroupPartition n r) (p τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    thresholdSupport G p τ x = groupSupport G (groupThreshold G p τ x) := by rfl

/-- Thresholded group support is contained in the group support:
`\tilde{\mathcal{S}} ⊆ \mathcal{S}`. -/
theorem thresholdSupport_subset_groupSupport {n r : ℕ} (G : GroupPartition n r) (p τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : thresholdSupport G p τ x ⊆ groupSupport G x := by
  intro i hi
  rw [thresholdSupport_def, mem_groupSupport_iff] at hi
  rw [mem_groupSupport_iff]
  intro h0
  apply hi
  by_cases hge : τ ≤ groupLpNorm G p x i
  · rw [restrictGroup_groupThreshold_of_ge G p hge, h0]
  · exact restrictGroup_groupThreshold_of_lt G p (not_le.mp hge)

/-- Exact membership characterization of `thresholdSupport`: `i ∈ \tilde{\mathcal{S}}` iff
`i ∈ \mathcal{S}(x)` and `τ ≤ ‖x_{g_i}‖_p`. -/
theorem mem_thresholdSupport_iff {n r : ℕ} (G : GroupPartition n r) (p τ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin r} :
    i ∈ thresholdSupport G p τ x ↔ i ∈ groupSupport G x ∧ τ ≤ groupLpNorm G p x i := by
  refine ⟨fun hi ↦ ⟨thresholdSupport_subset_groupSupport G p τ x hi, ?_⟩, fun ⟨hi, hge⟩ ↦ ?_⟩
  · by_contra hlt
    rw [thresholdSupport_def, mem_groupSupport_iff,
      restrictGroup_groupThreshold_of_lt G p (not_le.mp hlt)] at hi
    exact hi rfl
  · rw [thresholdSupport_def, mem_groupSupport_iff, restrictGroup_groupThreshold_of_ge G p hge]
    exact (mem_groupSupport_iff G).mp hi

/-- Thresholding coincides with zeroing out all groups outside `thresholdSupport G p τ x`. -/
theorem groupThreshold_eq_zeroOutside {n r : ℕ} (G : GroupPartition n r) (p τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    groupThreshold G p τ x = G.zeroOutside (thresholdSupport G p τ x) x := by
  ext j
  simp only [groupThreshold_apply, GroupPartition.zeroOutside_apply, mem_thresholdSupport_iff,
    mem_groupSupport_iff]
  by_cases hge : τ ≤ groupLpNorm G p x (G.groupOf j)
  · simp only [hge, ↓reduceIte, and_true]
    by_cases hne : G.restrictGroup (G.groupOf j) x ≠ 0
    · simp [hne]
    · push Not at hne
      simp only [hne, ne_eq, not_true_eq_false, ↓reduceIte]
      simpa using congr_arg
        (fun v : EuclideanSpace ℝ (G.group (G.groupOf j)) ↦ v ⟨j, G.mem_group_groupOf j⟩) hne
  · simp [hge]

/-- If thresholding removes no active groups (`\tilde{\mathcal{S}} = \mathcal{S}`), then
`groupThreshold G p τ x = x`. -/
theorem groupThreshold_eq_self_of_support_eq {n r : ℕ} (G : GroupPartition n r) (p τ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (h : thresholdSupport G p τ x = groupSupport G x) :
    groupThreshold G p τ x = x := by
  rw [groupThreshold_eq_zeroOutside, h, G.zeroOutside_eq_self_of_support_subset subset_rfl]

/-- Previous thresholded iterate `\tilde{x}^{k-1}` with initial convention `\tilde{x}^{-1} = x^0`
(`FITS3-group.tex`, line 717). -/
def tildePrev {n r : ℕ} (G : GroupPartition n r) (p τ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  if k = 0 then x 0 else groupThreshold G p τ (x (k - 1))

/-- Definitional unfolding of `tildePrev`. -/
theorem tildePrev_def {n r : ℕ} (G : GroupPartition n r) (p τ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    tildePrev G p τ x k = if k = 0 then x 0 else groupThreshold G p τ (x (k - 1)) := by rfl

/-- Initial convention `\tilde{x}^{-1} = x^0` for `tildePrev` at `k = 0`. -/
@[simp]
theorem tildePrev_zero {n r : ℕ} (G : GroupPartition n r) (p τ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : tildePrev G p τ x 0 = x 0 := by rfl

/-- Successor evaluation of `tildePrev`: `\tilde{x}^{(k+1)-1} = \tilde{x}^k`. -/
@[simp]
theorem tildePrev_succ {n r : ℕ} (G : GroupPartition n r) (p τ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    tildePrev G p τ x (k + 1) = groupThreshold G p τ (x k) := by rfl

/-- Support-restricted inertial extrapolation `z`. -/
def extrapolate {n r : ℕ} (G : GroupPartition n r) (S : Finset (Fin r)) (t : ℝ)
    (xtilde xtildePrev : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  G.zeroOutside S (xtilde + t • (xtilde - xtildePrev))

/-- Definitional unfolding of `extrapolate`. -/
theorem extrapolate_def {n r : ℕ} (G : GroupPartition n r) (S : Finset (Fin r)) (t : ℝ)
    (xtilde xtildePrev : EuclideanSpace ℝ (Fin n)) :
    extrapolate G S t xtilde xtildePrev =
      G.zeroOutside S (xtilde + t • (xtilde - xtildePrev)) := by rfl

/-- Group support of `extrapolate G S t xtilde xtildePrev` is contained in `S`. -/
theorem groupSupport_extrapolate_subset {n r : ℕ} (G : GroupPartition n r) (S : Finset (Fin r))
    (t : ℝ) (xtilde xtildePrev : EuclideanSpace ℝ (Fin n)) :
    groupSupport G (extrapolate G S t xtilde xtildePrev) ⊆ S :=
  groupSupport_zeroOutside_subset G S _

/-- Block restriction of `extrapolate` on an active group `i ∈ S`. -/
theorem restrictGroup_extrapolate_of_mem {n r : ℕ} (G : GroupPartition n r) {S : Finset (Fin r)}
    {i : Fin r} (hi : i ∈ S) (t : ℝ) (xtilde xtildePrev : EuclideanSpace ℝ (Fin n)) :
    G.restrictGroup i (extrapolate G S t xtilde xtildePrev) =
      G.restrictGroup i xtilde + t • (G.restrictGroup i xtilde - G.restrictGroup i xtildePrev) := by
  rw [extrapolate_def, G.restrictGroup_zeroOutside_of_mem hi, G.restrictGroup_add,
    G.restrictGroup_smul, G.restrictGroup_sub]

/-- Block restriction of `extrapolate` vanishes outside `S`. -/
theorem restrictGroup_extrapolate_of_notMem {n r : ℕ} (G : GroupPartition n r)
    {S : Finset (Fin r)} {i : Fin r} (hi : i ∉ S) (t : ℝ)
    (xtilde xtildePrev : EuclideanSpace ℝ (Fin n)) :
    G.restrictGroup i (extrapolate G S t xtilde xtildePrev) = 0 :=
  G.restrictGroup_zeroOutside_of_notMem hi _

/-- When both `xtilde` and `xtildePrev` are supported in `S`, `extrapolate` equals the
unrestricted inertial combination `xtilde + t • (xtilde - xtildePrev)`. -/
theorem extrapolate_eq_add_smul_of_support_subset {n r : ℕ} (G : GroupPartition n r)
    {S : Finset (Fin r)} (t : ℝ) {xtilde xtildePrev : EuclideanSpace ℝ (Fin n)}
    (hx : groupSupport G xtilde ⊆ S) (hprev : groupSupport G xtildePrev ⊆ S) :
    extrapolate G S t xtilde xtildePrev = xtilde + t • (xtilde - xtildePrev) := by
  rw [extrapolate_def, G.zeroOutside_add, G.zeroOutside_smul,
    G.zeroOutside_sub_eq_of_support_subset hx hprev, G.zeroOutside_eq_self_of_support_subset hx]

/-- Extrapolated `FITS³` iterate `z^k` (Eq. (10), Algorithm 1 step 3). -/
def fits3Z {n r : ℕ} (G : GroupPartition n r) (p τ : ℝ) (t : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  extrapolate G (thresholdSupport G p τ (x k)) (t k) (groupThreshold G p τ (x k))
    (tildePrev G p τ x k)

/-- Definitional unfolding of `fits3Z`. -/
theorem fits3Z_def {n r : ℕ} (G : GroupPartition n r) (p τ : ℝ) (t : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    fits3Z G p τ t x k =
      extrapolate G (thresholdSupport G p τ (x k)) (t k) (groupThreshold G p τ (x k))
        (tildePrev G p τ x k) := by rfl

/-- Support inclusion `\mathcal{S}(z^k) ⊆ \tilde{\mathcal{S}}^k` (`FITS3-group.tex`, line 643). -/
theorem groupSupport_fits3Z_subset {n r : ℕ} (G : GroupPartition n r) (p τ : ℝ) (t : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    groupSupport G (fits3Z G p τ t x k) ⊆ thresholdSupport G p τ (x k) :=
  groupSupport_extrapolate_subset G _ _ _ _

/-- Active-subspace gradient step `y^k = (z - β⁻¹ Aᵀ(Az - b))_S` (Algorithm 1 step 4, line 674). -/
def gradStepY {m n r : ℕ} (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β : ℝ) (S : Finset (Fin r))
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  G.zeroOutside S (z - β⁻¹ • Aᵀ.toEuclideanLin (A.toEuclideanLin z - b))

/-- Definitional unfolding of `gradStepY`. -/
theorem gradStepY_def {m n r : ℕ} (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β : ℝ) (S : Finset (Fin r))
    (z : EuclideanSpace ℝ (Fin n)) :
    gradStepY G A b β S z =
      G.zeroOutside S (z - β⁻¹ • Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)) := by rfl

/-- Block restriction of `gradStepY` on an active group `i ∈ S`. -/
theorem restrictGroup_gradStepY_of_mem {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β : ℝ) {S : Finset (Fin r)}
    {i : Fin r} (hi : i ∈ S) (z : EuclideanSpace ℝ (Fin n)) :
    G.restrictGroup i (gradStepY G A b β S z) =
      G.restrictGroup i z -
        β⁻¹ • G.restrictGroup i (Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)) := by
  rw [gradStepY_def, G.restrictGroup_zeroOutside_of_mem hi, G.restrictGroup_sub,
    G.restrictGroup_smul]

/-- Block restriction of `gradStepY` vanishes outside `S`. -/
theorem restrictGroup_gradStepY_of_notMem {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β : ℝ) {S : Finset (Fin r)}
    {i : Fin r} (hi : i ∉ S) (z : EuclideanSpace ℝ (Fin n)) :
    G.restrictGroup i (gradStepY G A b β S z) = 0 :=
  G.restrictGroup_zeroOutside_of_notMem hi _

/-- Full linearized majorization surrogate `\mathcal{F}^k(x)` (`FITS3-group.tex`, lines 894–903). -/
def surrogateF {m n r : ℕ} (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α p : ℝ) (ψ : ℝ → ℝ) (β : ℝ) (S : Finset (Fin r))
    (xtilde z x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖A.toEuclideanLin z - b‖ ^ 2 +
    ⟪x - z, Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)⟫ +
    (β / 2) * ‖x - z‖ ^ 2 +
    α * ∑ i ∈ S, (ψ (groupLpNorm G p xtilde i) +
      deriv ψ (groupLpNorm G p xtilde i) * (groupLpNorm G p x i - groupLpNorm G p xtilde i))

/-- Inactive-block surrogate component `\mathcal{J}_0^k(x)` (`FITS3-group.tex`, lines 908–915). -/
def surrogateJ0 {m n r : ℕ} (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β : ℝ) (S : Finset (Fin r))
    (z x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖A.toEuclideanLin z - b‖ ^ 2 +
    ∑ i ∈ Finset.univ \ S,
      (⟪G.restrictGroup i (x - z), G.restrictGroup i (Aᵀ.toEuclideanLin (A.toEuclideanLin z - b))⟫ +
        (β / 2) * ‖G.restrictGroup i (x - z)‖ ^ 2)

/-- Groupwise surrogate subproblem `\mathcal{J}_{g_i}^k(v)` (`FITS3-group.tex`, lines 920–930). -/
def surrogateJGroup {m n r : ℕ} (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α p : ℝ) (ψ : ℝ → ℝ) (β : ℝ)
    (xtilde z : EuclideanSpace ℝ (Fin n)) (i : Fin r)
    (v : EuclideanSpace ℝ (G.group i)) : ℝ :=
  ⟪v - G.restrictGroup i z, G.restrictGroup i (Aᵀ.toEuclideanLin (A.toEuclideanLin z - b))⟫ +
    (β / 2) * ‖v - G.restrictGroup i z‖ ^ 2 +
    α * (ψ (groupLpNorm G p xtilde i) +
      deriv ψ (groupLpNorm G p xtilde i) * (lpNorm p (fun j ↦ v j) - groupLpNorm G p xtilde i))

/-- Definitional unfolding of `surrogateF`. -/
theorem surrogateF_def {m n r : ℕ} (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α p : ℝ) (ψ : ℝ → ℝ) (β : ℝ) (S : Finset (Fin r))
    (xtilde z x : EuclideanSpace ℝ (Fin n)) :
    surrogateF G A b α p ψ β S xtilde z x =
      (1 / 2 : ℝ) * ‖A.toEuclideanLin z - b‖ ^ 2 +
        ⟪x - z, Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)⟫ +
        (β / 2) * ‖x - z‖ ^ 2 +
        α * ∑ i ∈ S, (ψ (groupLpNorm G p xtilde i) +
          deriv ψ (groupLpNorm G p xtilde i) *
            (groupLpNorm G p x i - groupLpNorm G p xtilde i)) := by rfl

/-- Definitional unfolding of `surrogateJ0`. -/
theorem surrogateJ0_def {m n r : ℕ} (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β : ℝ) (S : Finset (Fin r))
    (z x : EuclideanSpace ℝ (Fin n)) :
    surrogateJ0 G A b β S z x =
      (1 / 2 : ℝ) * ‖A.toEuclideanLin z - b‖ ^ 2 +
        ∑ i ∈ Finset.univ \ S,
          (⟪G.restrictGroup i (x - z),
              G.restrictGroup i (Aᵀ.toEuclideanLin (A.toEuclideanLin z - b))⟫ +
            (β / 2) * ‖G.restrictGroup i (x - z)‖ ^ 2) := by rfl

/-- Definitional unfolding of `surrogateJGroup`. -/
theorem surrogateJGroup_def {m n r : ℕ} (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α p : ℝ) (ψ : ℝ → ℝ) (β : ℝ)
    (xtilde z : EuclideanSpace ℝ (Fin n)) (i : Fin r)
    (v : EuclideanSpace ℝ (G.group i)) :
    surrogateJGroup G A b α p ψ β xtilde z i v =
      ⟪v - G.restrictGroup i z, G.restrictGroup i (Aᵀ.toEuclideanLin (A.toEuclideanLin z - b))⟫ +
        (β / 2) * ‖v - G.restrictGroup i z‖ ^ 2 +
        α * (ψ (groupLpNorm G p xtilde i) +
          deriv ψ (groupLpNorm G p xtilde i) *
            (lpNorm p (fun j ↦ v j) - groupLpNorm G p xtilde i)) := by rfl

/-- Exact separable decomposition `\mathcal{F}^k(x) = \mathcal{J}_0^k(x) + \sum_{i \in S}
\mathcal{J}_{g_i}^k(x_{g_i})` (`FITS3-group.tex`, line 905). -/
theorem surrogateF_eq_surrogateJ0_add_sum {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (α p : ℝ) (ψ : ℝ → ℝ) (β : ℝ)
    (S : Finset (Fin r)) (xtilde z x : EuclideanSpace ℝ (Fin n)) :
    surrogateF G A b α p ψ β S xtilde z x =
      surrogateJ0 G A b β S z x +
        ∑ i ∈ S, surrogateJGroup G A b α p ψ β xtilde z i (G.restrictGroup i x) := by
  let g := Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)
  let q : Fin r → ℝ := fun i ↦
    ⟪G.restrictGroup i (x - z), G.restrictGroup i g⟫ + (β / 2) * ‖G.restrictGroup i (x - z)‖ ^ 2
  have hquad : ⟪x - z, g⟫ + (β / 2) * ‖x - z‖ ^ 2 =
      (∑ i ∈ Finset.univ \ S, q i) + ∑ i ∈ S, q i := by
    rw [G.inner_eq_sum_group, G.norm_sq_eq_sum_group, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_sdiff (Finset.subset_univ S)]
  have hsumJ : ∑ i ∈ S, surrogateJGroup G A b α p ψ β xtilde z i (G.restrictGroup i x) =
      (∑ i ∈ S, q i) +
        α * ∑ i ∈ S, (ψ (groupLpNorm G p xtilde i) +
          deriv ψ (groupLpNorm G p xtilde i) *
            (groupLpNorm G p x i - groupLpNorm G p xtilde i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [surrogateJGroup_def, q, g, G.restrictGroup_sub, groupLpNorm_def,
      G.restrictGroup_apply]
  rw [surrogateF_def, surrogateJ0_def, hsumJ]
  change (1 / 2 : ℝ) * ‖A.toEuclideanLin z - b‖ ^ 2 + ⟪x - z, g⟫ + (β / 2) * ‖x - z‖ ^ 2 + _ =
    (1 / 2 : ℝ) * ‖A.toEuclideanLin z - b‖ ^ 2 + (∑ i ∈ Finset.univ \ S, q i) + _
  linarith

/-- On vectors `x, z` supported in `S`, `\mathcal{J}_0^k(x) = \frac{1}{2}\|Az - b\|_2^2`
(`FITS3-group.tex`, line 1139). -/
theorem surrogateJ0_eq_half_norm_sq_of_support_subset {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β : ℝ) {S : Finset (Fin r)}
    {z x : EuclideanSpace ℝ (Fin n)} (hx : groupSupport G x ⊆ S) (hz : groupSupport G z ⊆ S) :
    surrogateJ0 G A b β S z x = (1 / 2 : ℝ) * ‖A.toEuclideanLin z - b‖ ^ 2 := by
  rw [surrogateJ0_def]
  have hzero : ∀ i ∈ Finset.univ \ S,
      ⟪G.restrictGroup i (x - z),
        G.restrictGroup i (Aᵀ.toEuclideanLin (A.toEuclideanLin z - b))⟫ +
      (β / 2) * ‖G.restrictGroup i (x - z)‖ ^ 2 = 0 := fun i hi ↦ by
    have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
    have hxi : G.restrictGroup i x = 0 := by
      by_contra hne; exact hiS (hx ((mem_groupSupport_iff G).mpr hne))
    have hzi : G.restrictGroup i z = 0 := by
      by_contra hne; exact hiS (hz ((mem_groupSupport_iff G).mpr hne))
    rw [G.restrictGroup_sub, hxi, hzi, sub_self, inner_zero_left, norm_zero]; ring
  rw [Finset.sum_eq_zero hzero, add_zero]

/-- Completing the square equates `\mathcal{J}_{g_i}^k(v)` with the proximal objective around
`y^k_{g_i}` up to a constant independent of `v`. -/
theorem surrogateJGroup_eq_proximal_add_const {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (α p : ℝ) (ψ : ℝ → ℝ)
    {β : ℝ} (hβ : β ≠ 0) {S : Finset (Fin r)} {i : Fin r} (hi : i ∈ S)
    (xtilde z : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (G.group i)) :
    surrogateJGroup G A b α p ψ β xtilde z i v =
      (β / 2) * ‖v - G.restrictGroup i (gradStepY G A b β S z)‖ ^ 2 +
        α * deriv ψ (groupLpNorm G p xtilde i) * lpNorm p (fun j ↦ v j) +
        (α * (ψ (groupLpNorm G p xtilde i) -
            deriv ψ (groupLpNorm G p xtilde i) * groupLpNorm G p xtilde i) -
          (1 / (2 * β)) *
            ‖G.restrictGroup i (Aᵀ.toEuclideanLin (A.toEuclideanLin z - b))‖ ^ 2) := by
  let g := G.restrictGroup i (Aᵀ.toEuclideanLin (A.toEuclideanLin z - b))
  have hsub : v - G.restrictGroup i (gradStepY G A b β S z) =
      (v - G.restrictGroup i z) + β⁻¹ • g := by
    rw [restrictGroup_gradStepY_of_mem G A b β hi z]; abel
  have hsq : (β / 2) * ‖v - G.restrictGroup i (gradStepY G A b β S z)‖ ^ 2 =
      (β / 2) * ‖v - G.restrictGroup i z‖ ^ 2 + ⟪v - G.restrictGroup i z, g⟫ +
        (1 / (2 * β)) * ‖g‖ ^ 2 := by
    rw [hsub, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hβ]
  rw [surrogateJGroup_def]
  change ⟪v - G.restrictGroup i z, g⟫ + (β / 2) * ‖v - G.restrictGroup i z‖ ^ 2 + _ = _
  linarith

end SurrogateSetup

/-! ### 2. Strong Convexity and Subdifferential Optimality of `surrogateJGroup` -/

section SubproblemConvexity

private lemma convexOn_lpNorm {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun v : EuclideanSpace ℝ ι ↦ lpNorm p (fun j ↦ v j)) := by
  have hp0 : 0 < p := by linarith
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc lpNorm p (fun j ↦ (a • u + b • v) j)
      = lpNorm p (a • (fun j ↦ u j) + b • (fun j ↦ v j)) := rfl
    _ ≤ lpNorm p (a • (fun j ↦ u j)) + lpNorm p (b • (fun j ↦ v j)) := lpNorm_add_le hp _ _
    _ = |a| * lpNorm p (fun j ↦ u j) + |b| * lpNorm p (fun j ↦ v j) := by
        rw [lpNorm_smul hp0, lpNorm_smul hp0]
    _ = a * lpNorm p (fun j ↦ u j) + b * lpNorm p (fun j ↦ v j) := by
        rw [abs_of_nonneg ha, abs_of_nonneg hb]

/-- `β`-strong convexity of `\mathcal{J}_{g_i}^k` on `EuclideanSpace ℝ (G.group i)`
(`FITS3-group.tex`, lines 701, 1129). -/
theorem strongConvexOn_surrogateJGroup {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α p : ℝ} (hα : 0 < α)
    (hp : 1 ≤ p) (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) (β : ℝ)
    {xtilde : EuclideanSpace ℝ (Fin n)} (z : EuclideanSpace ℝ (Fin n)) {i : Fin r}
    (hxtilde : 0 < groupLpNorm G p xtilde i) :
    StrongConvexOn Set.univ β (surrogateJGroup G A b α p ψ β xtilde z i) := by
  rw [strongConvexOn_iff_convex]
  let g := G.restrictGroup i (Aᵀ.toEuclideanLin (A.toEuclideanLin z - b))
  let zi := G.restrictGroup i z
  let c := α * deriv ψ (groupLpNorm G p xtilde i)
  let c₀ := -⟪zi, g⟫ + (β / 2) * ‖zi‖ ^ 2 +
    α * (ψ (groupLpNorm G p xtilde i) -
      deriv ψ (groupLpNorm G p xtilde i) * groupLpNorm G p xtilde i)
  have hc : 0 ≤ c := (mul_pos hα (hψ.deriv_pos hxtilde)).le
  have hfun : (fun v ↦ surrogateJGroup G A b α p ψ β xtilde z i v - β / 2 * ‖v‖ ^ 2) =
      (fun v ↦ c * lpNorm p (fun j ↦ v j)) + (fun v ↦ ⟪v, g - β • zi⟫ + c₀) := by
    ext v
    simp only [Pi.add_apply, surrogateJGroup_def, c, c₀, g, zi, inner_sub_left, inner_sub_right,
      inner_smul_right, norm_sub_sq_real]
    ring
  rw [hfun]
  refine ((convexOn_lpNorm hp).smul hc).add ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
  have hc0 : a * c₀ + b * c₀ = c₀ := by rw [← add_mul, hab, one_mul]
  linarith

private lemma subgradient_ineq_of_convexOn_mem_frechetSubdiff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {v : E} {η : E →L[ℝ] ℝ} (hη : η ∈ frechetSubdiff (fun u ↦ (f u : EReal)) v) (u : E) :
    f v + η (u - v) ≤ f u := by
  rcases eq_or_ne u v with rfl | huv
  · simp
  · have hpos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcont : ContinuousAt (fun t : ℝ ↦ v + t • (u - v)) 0 :=
      (continuous_const.add (continuous_id'.smul continuous_const)).continuousAt
    have hev := hcont.eventually (by
      simpa only [zero_smul, add_zero] using
        (mem_frechetSubdiff_coe_iff.mp hη) (ε / ‖u - v‖) (div_pos hε hpos))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    let t : ℝ := min (δ / 2) (1 / 2)
    have ht0 : 0 < t := lt_min (half_pos hδ) (by norm_num)
    have ht1 : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have h1 : f v + η (v + t • (u - v) - v) - (ε / ‖u - v‖) * ‖v + t • (u - v) - v‖ ≤
        f (v + t • (u - v)) :=
      hball (by rw [Real.dist_0_eq_abs, abs_of_pos ht0]; linarith [min_le_left (δ / 2) (1 / 2)])
    have hconv : f (v + t • (u - v)) ≤ (1 - t) * f v + t * f u := by
      have heq : v + t • (u - v) = (1 - t) • v + t • u := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [heq]
      exact hf.2 (Set.mem_univ v) (Set.mem_univ u) (sub_nonneg.mpr ht1) ht0.le (by ring)
    rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht0] at h1
    have hcancel : (ε / ‖u - v‖) * (t * ‖u - v‖) = t * ε := by field_simp [hpos.ne']
    rw [hcancel] at h1
    exact le_of_mul_le_mul_left (show t * (f v + η (u - v)) ≤ t * (f u + ε) by linarith) ht0

private lemma subgradient_ineq_of_convexOn_mem_limitingSubdiff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {v : E} {ξ : E →L[ℝ] ℝ} (hξ : ξ ∈ limitingSubdiff (fun u ↦ (f u : EReal)) v) (u : E) :
    f v + ξ (u - v) ≤ f u := by
  rcases hξ with ⟨_, _, w, η, hmem, hw, hval, hη⟩
  have hval' : Tendsto (fun n ↦ f (w n)) atTop (𝓝 (f v)) := by
    simpa only [EReal.toReal_coe] using hval
  have hdiff : Tendsto (fun n ↦ (η n - ξ) (u - w n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ (η n - ξ).le_opNorm (u - w n)) ?_
    simpa only [zero_mul] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp hη).mul
        ((tendsto_const_nhds.sub hw).norm))
  have hpair : Tendsto (fun n ↦ η n (u - w n)) atTop (𝓝 (ξ (u - v))) := by
    have h1 := hdiff.add ((ξ.continuous.tendsto (u - v)).comp (tendsto_const_nhds.sub hw))
    rw [zero_add] at h1
    exact h1.congr fun n ↦ by simp
  exact le_of_tendsto (hval'.add hpair)
    (Eventually.of_forall fun n ↦ subgradient_ineq_of_convexOn_mem_frechetSubdiff hf (hmem n) u)

/-- Exact limiting subdifferential characterization of `\mathcal{J}_{g_i}^k`
(Eq. (30), `FITS3-group.tex`, lines 1227–1229). -/
theorem mem_limitingSubdiff_surrogateJGroup_iff {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (α p : ℝ) (ψ : ℝ → ℝ) (β : ℝ)
    (xtilde z : EuclideanSpace ℝ (Fin n)) (i : Fin r) {v lam : EuclideanSpace ℝ (G.group i)} :
    innerSL ℝ lam ∈ limitingSubdiff
      (fun u ↦ (surrogateJGroup G A b α p ψ β xtilde z i u : EReal)) v ↔
    innerSL ℝ (lam - G.restrictGroup i (Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)) -
        β • (v - G.restrictGroup i z)) ∈
      limitingSubdiff
        (fun u : EuclideanSpace ℝ (G.group i) ↦
          (((α * deriv ψ (groupLpNorm G p xtilde i)) * lpNorm p (fun j ↦ u j) : ℝ) : EReal)) v := by
  let g := G.restrictGroup i (Aᵀ.toEuclideanLin (A.toEuclideanLin z - b))
  let zi := G.restrictGroup i z
  let c₀ := α * (ψ (groupLpNorm G p xtilde i) -
    deriv ψ (groupLpNorm G p xtilde i) * groupLpNorm G p xtilde i)
  let q : EuclideanSpace ℝ (G.group i) → ℝ := fun u ↦ ⟪u - zi, g⟫ + (β / 2) * ‖u - zi‖ ^ 2 + c₀
  have hlin : (fun u ↦ ⟪u - zi, g⟫) = fun u ↦ innerSL ℝ g (u - zi) :=
    funext fun u ↦ by rw [real_inner_comm]; rfl
  have hq_eq : q = fun u ↦ innerSL ℝ g (u - zi) + (β / 2) * ‖u - zi‖ ^ 2 + c₀ := by
    ext u; dsimp only [q]; rw [real_inner_comm]; rfl
  have hq_cont : ContDiff ℝ 1 q := by
    rw [hq_eq]
    exact (((innerSL ℝ g).contDiff.comp (contDiff_id.sub contDiff_const)).add
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))).add contDiff_const
  have hq_deriv : HasFDerivAt q (innerSL ℝ (g + β • (v - zi))) v := by
    have h1 : HasFDerivAt (fun u ↦ ⟪u - zi, g⟫) (innerSL ℝ g) v := by
      rw [hlin]
      exact ((innerSL ℝ g).hasFDerivAt.comp v ((hasFDerivAt_id v).sub_const zi)).congr_fderiv
        (by ext w; simp)
    have h2 : HasFDerivAt (fun u ↦ (β / 2) * ‖u - zi‖ ^ 2) (innerSL ℝ (β • (v - zi))) v :=
      (((hasFDerivAt_id v).sub_const zi).norm_sq.const_mul (β / 2)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by
          simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
            id_eq, innerSL_apply_apply, smul_eq_mul, inner_smul_left, conj_trivial]; ring)
    exact ((h1.add h2).add_const c₀).congr_fderiv (map_add (innerSL ℝ) g (β • (v - zi))).symm
  have hsplit : (fun u ↦ (surrogateJGroup G A b α p ψ β xtilde z i u : EReal)) =
      fun u ↦ (((α * deriv ψ (groupLpNorm G p xtilde i)) * lpNorm p (fun j ↦ u j) : ℝ) : EReal) +
        (q u : EReal) := funext fun u ↦ by
    rw [← EReal.coe_add]; congr 1; simp only [surrogateJGroup_def, q, g, zi, c₀]; ring
  rw [hsplit, mem_limitingSubdiff_add_coe_iff_of_contDiffAt hq_cont.contDiffAt, hq_deriv.fderiv,
    ← map_sub, sub_add_eq_sub_sub]

/-- `β`-strongly convex subgradient inequality for `\mathcal{J}_{g_i}^k`
(`FITS3-group.tex`, line 1132). -/
theorem surrogateJGroup_subgrad_ineq {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α p : ℝ} (hα : 0 < α)
    (hp : 1 ≤ p) (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) (β : ℝ)
    {xtilde : EuclideanSpace ℝ (Fin n)} (z : EuclideanSpace ℝ (Fin n)) {i : Fin r}
    (hxtilde : 0 < groupLpNorm G p xtilde i) {v lam : EuclideanSpace ℝ (G.group i)}
    (hlam : innerSL ℝ lam ∈ limitingSubdiff
      (fun u ↦ (surrogateJGroup G A b α p ψ β xtilde z i u : EReal)) v)
    (u : EuclideanSpace ℝ (G.group i)) :
    surrogateJGroup G A b α p ψ β xtilde z i v + ⟪lam, u - v⟫ + (β / 2) * ‖u - v‖ ^ 2 ≤
      surrogateJGroup G A b α p ψ β xtilde z i u := by
  let g := G.restrictGroup i (Aᵀ.toEuclideanLin (A.toEuclideanLin z - b))
  let zi := G.restrictGroup i z
  let c := α * deriv ψ (groupLpNorm G p xtilde i)
  have hφ_mem := (mem_limitingSubdiff_surrogateJGroup_iff G A b α p ψ β xtilde z i).mp hlam
  have hconv : ConvexOn ℝ Set.univ (fun w : EuclideanSpace ℝ (G.group i) ↦
      c * lpNorm p (fun j ↦ w j)) :=
    (convexOn_lpNorm hp).smul (mul_pos hα (hψ.deriv_pos hxtilde)).le
  have hsub := subgradient_ineq_of_convexOn_mem_limitingSubdiff hconv hφ_mem u
  simp only [innerSL_apply_apply, inner_sub_left, inner_smul_left, conj_trivial] at hsub
  have hsub' : c * lpNorm p (fun j ↦ v j) +
      (⟪lam, u - v⟫ - ⟪g, u - v⟫ - β * ⟪v - zi, u - v⟫) ≤
      c * lpNorm p (fun j ↦ u j) := by
    rw [inner_sub_left]
    exact hsub
  have hquad : ‖u - zi‖ ^ 2 = ‖u - v‖ ^ 2 + 2 * ⟪u - v, v - zi⟫ + ‖v - zi‖ ^ 2 := by
    have hsplit : u - zi = (u - v) + (v - zi) := by abel
    rw [hsplit, norm_add_sq_real]
  have hlin : ⟪u - zi, g⟫ - ⟪v - zi, g⟫ = ⟪g, u - v⟫ := by
    rw [← inner_sub_left, sub_sub_sub_cancel_right, real_inner_comm]
  have hcomm : ⟪v - zi, u - v⟫ = ⟪u - v, v - zi⟫ := real_inner_comm _ _
  simp only [surrogateJGroup_def]
  change ⟪v - zi, g⟫ + (β / 2) * ‖v - zi‖ ^ 2 +
      α * (ψ (groupLpNorm G p xtilde i) +
        deriv ψ (groupLpNorm G p xtilde i) * (lpNorm p (fun j ↦ v j) - groupLpNorm G p xtilde i)) +
      ⟪lam, u - v⟫ + (β / 2) * ‖u - v‖ ^ 2 ≤
    ⟪u - zi, g⟫ + (β / 2) * ‖u - zi‖ ^ 2 +
      α * (ψ (groupLpNorm G p xtilde i) +
        deriv ψ (groupLpNorm G p xtilde i) * (lpNorm p (fun j ↦ u j) - groupLpNorm G p xtilde i))
  have hlin_c : α * (ψ (groupLpNorm G p xtilde i) +
        deriv ψ (groupLpNorm G p xtilde i) * (lpNorm p (fun j ↦ u j) - groupLpNorm G p xtilde i)) -
      α * (ψ (groupLpNorm G p xtilde i) +
        deriv ψ (groupLpNorm G p xtilde i) * (lpNorm p (fun j ↦ v j) - groupLpNorm G p xtilde i)) =
      c * lpNorm p (fun j ↦ u j) - c * lpNorm p (fun j ↦ v j) := by dsimp only [c]; ring
  have hquad' : (β / 2) * ‖u - zi‖ ^ 2 =
      (β / 2) * ‖u - v‖ ^ 2 + β * ⟪u - v, v - zi⟫ + (β / 2) * ‖v - zi‖ ^ 2 := by
    rw [hquad]; ring
  have hcomm' : β * ⟪v - zi, u - v⟫ = β * ⟪u - v, v - zi⟫ := by rw [hcomm]
  linarith

/-- Explicit subproblem optimality equation for `p > 1` at `v ≠ 0`. -/
theorem surrogateJGroup_optcon_gt_one {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α p : ℝ} (hα : 0 < α)
    (hp : 1 < p) (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) (β : ℝ)
    {xtilde : EuclideanSpace ℝ (Fin n)} (z : EuclideanSpace ℝ (Fin n)) {i : Fin r}
    (hxtilde : 0 < groupLpNorm G p xtilde i) {v lam : EuclideanSpace ℝ (G.group i)} (hv : v ≠ 0)
    (hlam : innerSL ℝ lam ∈ limitingSubdiff
      (fun u ↦ (surrogateJGroup G A b α p ψ β xtilde z i u : EReal)) v) :
    lam = G.restrictGroup i (Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)) +
      β • (v - G.restrictGroup i z) +
      (α * deriv ψ (groupLpNorm G p xtilde i)) • lpNormGrad p v := by
  have hc : 0 < α * deriv ψ (groupLpNorm G p xtilde i) := mul_pos hα (hψ.deriv_pos hxtilde)
  have hmem := (mem_limitingSubdiff_surrogateJGroup_iff G A b α p ψ β xtilde z i).mp hlam
  rcases (mem_limitingSubdiff_const_mul_lpNorm_iff hc hp.le hv).mp hmem with ⟨_, heq⟩ | ⟨hp1, _⟩
  · rw [← heq]; abel
  · linarith

/-- Explicit coordinatewise subproblem optimality conditions for `p = 1`. -/
theorem surrogateJGroup_optcon_one {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α)
    (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) (β : ℝ) {xtilde : EuclideanSpace ℝ (Fin n)}
    (z : EuclideanSpace ℝ (Fin n)) {i : Fin r} (hxtilde : 0 < groupLpNorm G 1 xtilde i)
    {v lam : EuclideanSpace ℝ (G.group i)}
    (hlam : innerSL ℝ lam ∈ limitingSubdiff
      (fun u ↦ (surrogateJGroup G A b α 1 ψ β xtilde z i u : EReal)) v) (j : G.group i) :
    (v j ≠ 0 → lam j = (Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)) j.1 +
        β * (v j - z j.1) + α * deriv ψ (groupLpNorm G 1 xtilde i) * Real.sign (v j)) ∧
    (v j = 0 → |lam j - (Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)) j.1 - β * (v j - z j.1)| ≤
        α * deriv ψ (groupLpNorm G 1 xtilde i)) := by
  let c := α * deriv ψ (groupLpNorm G 1 xtilde i)
  have hc : 0 < c := mul_pos hα (hψ.deriv_pos hxtilde)
  have hmem := (mem_limitingSubdiff_surrogateJGroup_iff G A b α 1 ψ β xtilde z i).mp hlam
  rw [mem_limitingSubdiff_const_mul_iff hc, ← map_smul, mem_limitingSubdiff_lpNorm_one_iff] at hmem
  rcases hmem j with ⟨h1, h2⟩
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, G.restrictGroup_apply] at h1 h2
  refine ⟨fun hvj ↦ ?_, fun hvj ↦ ?_⟩
  · have heq := (inv_mul_eq_iff_eq_mul₀ hc.ne').mp (h1 hvj)
    linarith
  · have hle := h2 hvj
    rw [abs_mul, abs_inv, abs_of_pos hc, ← div_eq_inv_mul, div_le_one hc] at hle
    exact hle

end SubproblemConvexity

/-! ### 3. Closed-Form Exact Solvers for `p = 1` and `p = 2` -/

section ExactSolvers

/-- Equivalence of `Real.softThreshold lam y` with the paper's `max (|y| - lam) 0 * sign(y)`
formula for `0 ≤ lam` (`FITS3-group.tex`, line 704). -/
theorem softThreshold_eq_max_mul_sign {lam : ℝ} (hlam : 0 ≤ lam) (y : ℝ) :
    Real.softThreshold lam y = max (|y| - lam) 0 * Real.sign y := by
  rcases le_or_gt |y| lam with habs | habs
  · rw [Real.softThreshold_of_abs_le habs, max_eq_right (sub_nonpos.mpr habs), zero_mul]
  · rcases lt_abs.mp habs with hy | hy
    · have hy0 : 0 < y := lt_of_le_of_lt hlam hy
      rw [Real.softThreshold_of_ge hlam hy.le, abs_of_pos hy0, Real.sign_of_pos hy0, mul_one,
        max_eq_left (sub_nonneg.mpr hy.le)]
    · have hy0 : y < 0 := by linarith
      rw [Real.softThreshold_of_le_neg hlam (by linarith), abs_of_neg hy0, Real.sign_of_neg hy0,
        max_eq_left (by linarith)]
      ring

/-- Unique global optimality of coordinatewise soft thresholding for the `p = 1` group surrogate
`\mathcal{J}_{g_i}^k` (`FITS3-group.tex`, line 704). -/
theorem isMinOn_surrogateJGroup_one_iff_eq_softThreshold {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α)
    (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) {β : ℝ} (hβ : 0 < β) {S : Finset (Fin r)} {i : Fin r}
    (hi : i ∈ S) {xtilde : EuclideanSpace ℝ (Fin n)} (z : EuclideanSpace ℝ (Fin n))
    (hxtilde : 0 < groupLpNorm G 1 xtilde i) (v : EuclideanSpace ℝ (G.group i)) :
    IsMinOn (surrogateJGroup G A b α 1 ψ β xtilde z i) Set.univ v ↔
      v = EuclideanSpace.softThreshold (α * deriv ψ (groupLpNorm G 1 xtilde i) / β)
        (G.restrictGroup i (gradStepY G A b β S z)) := by
  let y := G.restrictGroup i (gradStepY G A b β S z)
  let lam := α * deriv ψ (groupLpNorm G 1 xtilde i) / β
  have hlam : 0 ≤ lam := (div_pos (mul_pos hα (hψ.deriv_pos hxtilde)) hβ).le
  rw [isMinOn_univ_iff, ← EuclideanSpace.proximal_le_forall_iff_eq_softThreshold hlam y v]
  refine forall_congr' fun u ↦ ?_
  rw [surrogateJGroup_eq_proximal_add_const G A b α 1 ψ hβ.ne' hi xtilde z v,
    surrogateJGroup_eq_proximal_add_const G A b α 1 ψ hβ.ne' hi xtilde z u,
    add_le_add_iff_right]
  have hrew : ∀ w : EuclideanSpace ℝ (G.group i),
      (β / 2) * ‖w - y‖ ^ 2 + α * deriv ψ (groupLpNorm G 1 xtilde i) * lpNorm 1 (fun j ↦ w j) =
        β * ((1 / 2) * ‖y - w‖ ^ 2 + lam * ∑ j : G.group i, |w j|) := fun w ↦ by
    rw [norm_sub_rev w y, lpNorm_one]; dsimp only [lam]; field_simp [hβ.ne']
  rw [hrew v, hrew u, mul_le_mul_iff_right₀ hβ]

/-- Coordinatewise soft thresholding minimizes the `p = 1` group surrogate `\mathcal{J}_{g_i}^k`
(`FITS3-group.tex`, line 704). -/
theorem isMinOn_surrogateJGroup_softThreshold {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α)
    (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) {β : ℝ} (hβ : 0 < β) {S : Finset (Fin r)} {i : Fin r}
    (hi : i ∈ S) {xtilde : EuclideanSpace ℝ (Fin n)} (z : EuclideanSpace ℝ (Fin n))
    (hxtilde : 0 < groupLpNorm G 1 xtilde i) :
    IsMinOn (surrogateJGroup G A b α 1 ψ β xtilde z i) Set.univ
      (EuclideanSpace.softThreshold (α * deriv ψ (groupLpNorm G 1 xtilde i) / β)
        (G.restrictGroup i (gradStepY G A b β S z))) :=
  (isMinOn_surrogateJGroup_one_iff_eq_softThreshold G A b hα ψ hψ hβ hi z hxtilde _).mpr rfl

/-- Exact zero subgradient inclusion at the `p = 1` soft-thresholding minimizer (Remark 3). -/
theorem zero_mem_limitingSubdiff_surrogateJGroup_softThreshold {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α)
    (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) {β : ℝ} (hβ : 0 < β) {S : Finset (Fin r)} {i : Fin r}
    (hi : i ∈ S) {xtilde : EuclideanSpace ℝ (Fin n)} (z : EuclideanSpace ℝ (Fin n))
    (hxtilde : 0 < groupLpNorm G 1 xtilde i) :
    (0 : EuclideanSpace ℝ (G.group i) →L[ℝ] ℝ) ∈ limitingSubdiff
      (fun v ↦ (surrogateJGroup G A b α 1 ψ β xtilde z i v : EReal))
      (EuclideanSpace.softThreshold (α * deriv ψ (groupLpNorm G 1 xtilde i) / β)
        (G.restrictGroup i (gradStepY G A b β S z))) :=
  zero_mem_limitingSubdiff_of_isMinOn (EReal.coe_ne_bot _) (EReal.coe_ne_top _) Filter.univ_mem
    (fun _ hu ↦ EReal.coe_le_coe_iff.mpr
      (isMinOn_surrogateJGroup_softThreshold G A b hα ψ hψ hβ hi z hxtilde hu))

/-- Multi-dimensional `ℓ₂` block-shrinkage operator `max (‖y‖ - lam) 0 / ‖y‖ • y`
(`FITS3-group.tex`, line 708). -/
def groupShrink {ι : Type*} [Fintype ι] (lam : ℝ) (y : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (max (‖y‖ - lam) 0 / ‖y‖) • y

/-- Definitional unfolding of `groupShrink`. -/
theorem groupShrink_def {ι : Type*} [Fintype ι] (lam : ℝ) (y : EuclideanSpace ℝ ι) :
    groupShrink lam y = (max (‖y‖ - lam) 0 / ‖y‖) • y := by rfl

/-- Deadzone branch of `groupShrink`: whenever `‖y‖ ≤ lam`, `groupShrink lam y = 0`. -/
theorem groupShrink_of_norm_le {ι : Type*} [Fintype ι] {lam : ℝ} {y : EuclideanSpace ℝ ι}
    (h : ‖y‖ ≤ lam) : groupShrink lam y = 0 := by
  rw [groupShrink_def, max_eq_right (sub_nonpos.mpr h), zero_div, zero_smul]

/-- Active branch of `groupShrink`: whenever `lam < ‖y‖`,
`groupShrink lam y = ((‖y‖ - lam) / ‖y‖) • y`. -/
theorem groupShrink_of_norm_gt {ι : Type*} [Fintype ι] {lam : ℝ} {y : EuclideanSpace ℝ ι}
    (h : lam < ‖y‖) : groupShrink lam y = ((‖y‖ - lam) / ‖y‖) • y := by
  rw [groupShrink_def, max_eq_left (sub_nonneg.mpr h.le)]

/-- Exact `ℓ₂` proximal strong-convexity gap for `groupShrink` when `0 ≤ lam`. -/
theorem proximal_gap_groupShrink {ι : Type*} [Fintype ι] {lam : ℝ} (hlam : 0 ≤ lam)
    (y v : EuclideanSpace ℝ ι) :
    (1 / 2) * ‖groupShrink lam y - y‖ ^ 2 + lam * ‖groupShrink lam y‖ +
        (1 / 2) * ‖v - groupShrink lam y‖ ^ 2 ≤
      (1 / 2) * ‖v - y‖ ^ 2 + lam * ‖v‖ := by
  set s := groupShrink lam y
  have hsubgrad : ⟪y - s, v - s⟫ ≤ lam * (‖v‖ - ‖s‖) := by
    rcases le_or_gt ‖y‖ lam with hle | hgt
    · have hs : s = 0 := groupShrink_of_norm_le hle
      rw [hs, sub_zero, sub_zero, norm_zero, sub_zero]
      exact (real_inner_le_norm y v).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg v))
    · have hypos : 0 < ‖y‖ := lt_of_le_of_lt hlam hgt
      have hs : s = ((‖y‖ - lam) / ‖y‖) • y := groupShrink_of_norm_gt hgt
      have hys : y - s = (lam / ‖y‖) • y := by
        rw [hs]
        calc y - ((‖y‖ - lam) / ‖y‖) • y
            = (1 - (‖y‖ - lam) / ‖y‖) • y := by rw [sub_smul, one_smul]
          _ = (lam / ‖y‖) • y := by congr 1; field_simp [hypos.ne']; ring
      have hsnorm : ‖s‖ = ‖y‖ - lam := by
        rw [hs, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (sub_pos.mpr hgt) hypos),
          div_mul_cancel₀ _ hypos.ne']
      have h1 : ⟪y - s, v⟫ ≤ lam * ‖v‖ := by
        rw [hys, real_inner_smul_left]
        exact (mul_le_mul_of_nonneg_left (real_inner_le_norm y v)
          (div_nonneg hlam hypos.le)).trans_eq (by field_simp [hypos.ne'])
      have h2 : ⟪y - s, s⟫ = lam * ‖s‖ := by
        rw [hsnorm, hys, hs, real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hypos.ne']
      rw [inner_sub_right, h2]; linarith
  have hsq : ‖v - y‖ ^ 2 = ‖v - s‖ ^ 2 - 2 * ⟪y - s, v - s⟫ + ‖s - y‖ ^ 2 := by
    have hsplit : v - y = (v - s) + (s - y) := by abel
    have hneg : ⟪v - s, s - y⟫ = -⟪y - s, v - s⟫ := by
      rw [real_inner_comm, show s - y = -(y - s) by abel, inner_neg_left]
    rw [hsplit, norm_add_sq_real, hneg]; ring
  linarith

/-- Unique global optimality of `groupShrink` for the `p = 2` group surrogate
`\mathcal{J}_{g_i}^k` (`FITS3-group.tex`, line 708). -/
theorem isMinOn_surrogateJGroup_two_iff_eq_groupShrink {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α)
    (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) {β : ℝ} (hβ : 0 < β) {S : Finset (Fin r)} {i : Fin r}
    (hi : i ∈ S) {xtilde : EuclideanSpace ℝ (Fin n)} (z : EuclideanSpace ℝ (Fin n))
    (hxtilde : 0 < groupLpNorm G 2 xtilde i) (v : EuclideanSpace ℝ (G.group i)) :
    IsMinOn (surrogateJGroup G A b α 2 ψ β xtilde z i) Set.univ v ↔
      v = groupShrink (α * deriv ψ (groupLpNorm G 2 xtilde i) / β)
        (G.restrictGroup i (gradStepY G A b β S z)) := by
  let y := G.restrictGroup i (gradStepY G A b β S z)
  let lam := α * deriv ψ (groupLpNorm G 2 xtilde i) / β
  have hlam : 0 ≤ lam := (div_pos (mul_pos hα (hψ.deriv_pos hxtilde)) hβ).le
  have hlp2 : ∀ w : EuclideanSpace ℝ (G.group i), lpNorm 2 (fun j ↦ w j) = ‖w‖ := fun w ↦ by
    rw [lpNorm_two, EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hrew : ∀ w : EuclideanSpace ℝ (G.group i),
      (β / 2) * ‖w - y‖ ^ 2 + α * deriv ψ (groupLpNorm G 2 xtilde i) * lpNorm 2 (fun j ↦ w j) =
        β * ((1 / 2) * ‖w - y‖ ^ 2 + lam * ‖w‖) := fun w ↦ by
    rw [hlp2 w]; dsimp only [lam]; field_simp [hβ.ne']
  rw [isMinOn_univ_iff]
  refine ⟨fun hmin ↦ ?_, fun hv u ↦ ?_⟩
  · have hle := hmin (groupShrink lam y)
    rw [surrogateJGroup_eq_proximal_add_const G A b α 2 ψ hβ.ne' hi xtilde z v,
      surrogateJGroup_eq_proximal_add_const G A b α 2 ψ hβ.ne' hi xtilde z (groupShrink lam y),
      add_le_add_iff_right, hrew v, hrew (groupShrink lam y), mul_le_mul_iff_right₀ hβ] at hle
    have hgap := proximal_gap_groupShrink hlam y v
    have hzero : ‖v - groupShrink lam y‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  · subst hv
    rw [surrogateJGroup_eq_proximal_add_const G A b α 2 ψ hβ.ne' hi xtilde z (groupShrink lam y),
      surrogateJGroup_eq_proximal_add_const G A b α 2 ψ hβ.ne' hi xtilde z u,
      add_le_add_iff_right, hrew (groupShrink lam y), hrew u, mul_le_mul_iff_right₀ hβ]
    have hgap := proximal_gap_groupShrink hlam y u
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖u - groupShrink lam y‖ ^ 2 := by positivity
    linarith

/-- Multi-dimensional block shrinkage minimizes the `p = 2` group surrogate `\mathcal{J}_{g_i}^k`
(`FITS3-group.tex`, line 708). -/
theorem isMinOn_surrogateJGroup_groupShrink {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α)
    (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) {β : ℝ} (hβ : 0 < β) {S : Finset (Fin r)} {i : Fin r}
    (hi : i ∈ S) {xtilde : EuclideanSpace ℝ (Fin n)} (z : EuclideanSpace ℝ (Fin n))
    (hxtilde : 0 < groupLpNorm G 2 xtilde i) :
    IsMinOn (surrogateJGroup G A b α 2 ψ β xtilde z i) Set.univ
      (groupShrink (α * deriv ψ (groupLpNorm G 2 xtilde i) / β)
        (G.restrictGroup i (gradStepY G A b β S z))) :=
  (isMinOn_surrogateJGroup_two_iff_eq_groupShrink G A b hα ψ hψ hβ hi z hxtilde _).mpr rfl

/-- Exact zero subgradient inclusion at the `p = 2` block-shrinkage minimizer (Remark 3). -/
theorem zero_mem_limitingSubdiff_surrogateJGroup_groupShrink {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α)
    (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) {β : ℝ} (hβ : 0 < β) {S : Finset (Fin r)} {i : Fin r}
    (hi : i ∈ S) {xtilde : EuclideanSpace ℝ (Fin n)} (z : EuclideanSpace ℝ (Fin n))
    (hxtilde : 0 < groupLpNorm G 2 xtilde i) :
    (0 : EuclideanSpace ℝ (G.group i) →L[ℝ] ℝ) ∈ limitingSubdiff
      (fun v ↦ (surrogateJGroup G A b α 2 ψ β xtilde z i v : EReal))
      (groupShrink (α * deriv ψ (groupLpNorm G 2 xtilde i) / β)
        (G.restrictGroup i (gradStepY G A b β S z))) :=
  zero_mem_limitingSubdiff_of_isMinOn (EReal.coe_ne_bot _) (EReal.coe_ne_top _) Filter.univ_mem
    (fun _ hu ↦ EReal.coe_le_coe_iff.mpr
      (isMinOn_surrogateJGroup_groupShrink G A b hα ψ hψ hβ hi z hxtilde hu))

end ExactSolvers

/-! ### 4. Extrapolation Threshold `tBar` and Descent Quadratic -/

section ExtrapolationThreshold

/-- Rationalized extrapolation threshold `\bar{t}(\varepsilon)` valid for all matrices `A`
(including `A = 0`), coinciding with `FITS3-group.tex`, line 951 whenever `A ≠ 0`. -/
def tBar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β ε : ℝ) : ℝ :=
  2 * β * (1 - ε) /
    (Real.sqrt ((β + gramOpNorm A) ^ 2 - 4 * β * ε * gramOpNorm A) + (β - gramOpNorm A))

/-- Lyapunov sufficient-descent quadratic coefficient
`-(\|AᵀA\|_2 / 2) t^2 - ((\beta - \|AᵀA\|_2) / 2) t + \beta (1 - \varepsilon) / 2`. -/
def descentCoeff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β ε t : ℝ) : ℝ :=
  -(gramOpNorm A / 2) * t ^ 2 - ((β - gramOpNorm A) / 2) * t + β * (1 - ε) / 2

/-- Definitional unfolding of `tBar`. -/
theorem tBar_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β ε : ℝ) :
    tBar A β ε = 2 * β * (1 - ε) /
      (Real.sqrt ((β + gramOpNorm A) ^ 2 - 4 * β * ε * gramOpNorm A) + (β - gramOpNorm A)) := by
  rfl

/-- Definitional unfolding of `descentCoeff`. -/
theorem descentCoeff_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β ε t : ℝ) :
    descentCoeff A β ε t =
      -(gramOpNorm A / 2) * t ^ 2 - ((β - gramOpNorm A) / 2) * t + β * (1 - ε) / 2 := by rfl

private lemma disc_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β ε : ℝ) :
    (β + gramOpNorm A) ^ 2 - 4 * β * ε * gramOpNorm A =
      (β - gramOpNorm A) ^ 2 + 4 * β * gramOpNorm A * (1 - ε) := by ring

private lemma disc_nonneg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {β ε : ℝ}
    (hβ : gramOpNorm A < β) (hε1 : ε < 1) :
    0 ≤ (β + gramOpNorm A) ^ 2 - 4 * β * ε * gramOpNorm A := by
  rw [disc_eq]
  have hL := gramOpNorm_nonneg A
  have hβ0 : 0 < β := lt_of_le_of_lt hL hβ
  positivity

/-- Equivalence of `tBar` with the paper's verbatim quadratic-root formula when `gramOpNorm A ≠ 0`
(`FITS3-group.tex`, line 951). -/
theorem tBar_eq_source_formula {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {β ε : ℝ}
    (hβ : gramOpNorm A < β) (hε1 : ε < 1) (hA : gramOpNorm A ≠ 0) :
    tBar A β ε =
      (Real.sqrt ((β + gramOpNorm A) ^ 2 - 4 * β * ε * gramOpNorm A) - (β - gramOpNorm A)) /
        (2 * gramOpNorm A) := by
  have hΔ : 0 ≤ (β + gramOpNorm A) ^ 2 - 4 * β * ε * gramOpNorm A := disc_nonneg hβ hε1
  have hden : 0 < Real.sqrt ((β + gramOpNorm A) ^ 2 - 4 * β * ε * gramOpNorm A) +
      (β - gramOpNorm A) := by
    linarith [Real.sqrt_nonneg ((β + gramOpNorm A) ^ 2 - 4 * β * ε * gramOpNorm A)]
  rw [tBar_def, div_eq_div_iff hden.ne' (mul_ne_zero two_ne_zero hA)]
  have hsq := Real.sq_sqrt hΔ
  nlinarith [disc_eq A β ε]

/-- Strict positivity `0 < tBar A β ε` when `gramOpNorm A < β` and `ε < 1`. -/
theorem tBar_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {β ε : ℝ}
    (hβ : gramOpNorm A < β) (hε1 : ε < 1) : 0 < tBar A β ε := by
  have hβ0 : 0 < β := lt_of_le_of_lt (gramOpNorm_nonneg A) hβ
  rw [tBar_def]
  exact div_pos (by nlinarith)
    (by linarith [Real.sqrt_nonneg ((β + gramOpNorm A) ^ 2 - 4 * β * ε * gramOpNorm A)])

/-- Upper bound `tBar A β ε ≤ 1` when `gramOpNorm A < β`, `0 ≤ ε`, and `ε < 1`. -/
theorem tBar_le_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {β ε : ℝ}
    (hβ : gramOpNorm A < β) (hε0 : 0 ≤ ε) (hε1 : ε < 1) : tBar A β ε ≤ 1 := by
  have hden : 0 < Real.sqrt ((β + gramOpNorm A) ^ 2 - 4 * β * ε * gramOpNorm A) +
      (β - gramOpNorm A) := by
    linarith [Real.sqrt_nonneg ((β + gramOpNorm A) ^ 2 - 4 * β * ε * gramOpNorm A)]
  rw [tBar_def, div_le_one hden]
  have hle : (β * (1 - 2 * ε) + gramOpNorm A) ^ 2 ≤
      (β + gramOpNorm A) ^ 2 - 4 * β * ε * gramOpNorm A := by
    have hdiff : ((β + gramOpNorm A) ^ 2 - 4 * β * ε * gramOpNorm A) -
        (β * (1 - 2 * ε) + gramOpNorm A) ^ 2 = 4 * β ^ 2 * ε * (1 - ε) := by ring
    have hnn : 0 ≤ 4 * β ^ 2 * ε * (1 - ε) := by
      have : 0 ≤ 1 - ε := sub_nonneg.mpr hε1.le
      positivity
    linarith
  linarith [Real.le_sqrt_of_sq_le hle]

/-- Exact value `tBar A β 0 = 1` in the exact-subproblem regime `ε = 0` (Remark 3, line 955). -/
theorem tBar_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {β : ℝ} (hβ : gramOpNorm A < β) :
    tBar A β 0 = 1 := by
  have hL := gramOpNorm_nonneg A
  have hβ0 : 0 < β := lt_of_le_of_lt hL hβ
  rw [tBar_def]
  simp only [sub_zero, mul_one, mul_zero, zero_mul,
    Real.sqrt_sq (by linarith : 0 ≤ β + gramOpNorm A)]
  have hden : β + gramOpNorm A + (β - gramOpNorm A) = 2 * β := by ring
  rw [hden, div_self (by positivity)]

/-- `tBar A β ε` is the positive root of `descentCoeff A β ε`. -/
theorem descentCoeff_tBar_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {β ε : ℝ}
    (hβ : gramOpNorm A < β) (hε1 : ε < 1) : descentCoeff A β ε (tBar A β ε) = 0 := by
  set L := gramOpNorm A
  set Δ := (β + L) ^ 2 - 4 * β * ε * L
  set D := Real.sqrt Δ + (β - L)
  have hΔ : 0 ≤ Δ := disc_nonneg hβ hε1
  have hD : 0 < D := by dsimp [D]; linarith [Real.sqrt_nonneg Δ]
  have hDsq : D ^ 2 - 2 * (β - L) * D = 4 * β * L * (1 - ε) := by
    have h1 : D ^ 2 - 2 * (β - L) * D = Real.sqrt Δ ^ 2 - (β - L) ^ 2 := by dsimp [D]; ring
    rw [h1, Real.sq_sqrt hΔ]; dsimp [Δ]; ring
  rw [descentCoeff_def, tBar_def]
  change -(L / 2) * (2 * β * (1 - ε) / D) ^ 2 - ((β - L) / 2) * (2 * β * (1 - ε) / D) +
    β * (1 - ε) / 2 = 0
  field_simp [hD.ne']
  have hfac : β * (1 - ε) * (2 * (-(L * 2 * β * (1 - ε)) - D * (β - L)) + D ^ 2) =
      β * (1 - ε) * (D ^ 2 - 2 * (β - L) * D - 4 * β * L * (1 - ε)) := by ring
  rw [hfac, hDsq, sub_self, mul_zero]; ring

/-- Antitonicity of `descentCoeff A β ε` on `[0, +∞)` when `gramOpNorm A < β`. -/
theorem descentCoeff_anti {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {β : ℝ}
    (hβ : gramOpNorm A < β) (ε : ℝ) {t₁ t₂ : ℝ} (ht1 : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    descentCoeff A β ε t₂ ≤ descentCoeff A β ε t₁ := by
  rw [descentCoeff_def, descentCoeff_def]
  have hL := gramOpNorm_nonneg A
  have hfact : -(gramOpNorm A / 2) * t₁ ^ 2 - ((β - gramOpNorm A) / 2) * t₁ + β * (1 - ε) / 2 -
      (-(gramOpNorm A / 2) * t₂ ^ 2 - ((β - gramOpNorm A) / 2) * t₂ + β * (1 - ε) / 2) =
      (t₂ - t₁) * ((gramOpNorm A / 2) * (t₁ + t₂) + (β - gramOpNorm A) / 2) := by ring
  have hnn : 0 ≤ (t₂ - t₁) * ((gramOpNorm A / 2) * (t₁ + t₂) + (β - gramOpNorm A) / 2) :=
    mul_nonneg (sub_nonneg.mpr ht) (by nlinarith)
  linarith

/-- Strict positivity of `descentCoeff A β ε t` for `0 ≤ t < tBar A β ε`. -/
theorem descentCoeff_pos_of_lt_tBar {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {β ε t : ℝ}
    (hβ : gramOpNorm A < β) (hε1 : ε < 1) (ht0 : 0 ≤ t) (ht : t < tBar A β ε) :
    0 < descentCoeff A β ε t := by
  have hroot := descentCoeff_tBar_eq_zero hβ hε1
  have hL := gramOpNorm_nonneg A
  have hpos_tbar := tBar_pos hβ hε1
  have hfact : descentCoeff A β ε t - descentCoeff A β ε (tBar A β ε) =
      (tBar A β ε - t) * ((gramOpNorm A / 2) * (t + tBar A β ε) + (β - gramOpNorm A) / 2) := by
    rw [descentCoeff_def, descentCoeff_def]; ring
  have hpos : 0 < (tBar A β ε - t) *
      ((gramOpNorm A / 2) * (t + tBar A β ε) + (β - gramOpNorm A) / 2) :=
    mul_pos (sub_pos.mpr ht) (by nlinarith)
  linarith

end ExtrapolationThreshold

/-! ### 5. `IsFITS3Sequence`, Finite Support Stabilization, and Exact Existence -/

section FITS3Sequences

/-- Sequence predicate for Algorithm 1 (`FITS³`) under the inexact
subproblem optimality criterion Eq. (14) (`FITS3-group.tex`, lines 940–942) with tolerance `ε`. -/
def IsFITS3Sequence {m n r : ℕ} (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α p : ℝ) (ψ : ℝ → ℝ) (β τ ε : ℝ) (t : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ k : ℕ,
    groupSupport G (x (k + 1)) ⊆ thresholdSupport G p τ (x k) ∧
    ∀ i ∈ thresholdSupport G p τ (x k),
      ∃ lam : EuclideanSpace ℝ (G.group i),
        innerSL ℝ lam ∈ limitingSubdiff
          (fun v ↦ (surrogateJGroup G A b α p ψ β (groupThreshold G p τ (x k))
            (fits3Z G p τ t x k) i v : EReal))
          (G.restrictGroup i (x (k + 1))) ∧
        ‖lam‖ ≤ (β * ε / 2) *
          ‖G.restrictGroup i (x (k + 1)) - G.restrictGroup i (groupThreshold G p τ (x k))‖

/-- Definitional unfolding of `IsFITS3Sequence`. -/
theorem isFITS3Sequence_def {m n r : ℕ} (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α p : ℝ) (ψ : ℝ → ℝ) (β τ ε : ℝ) (t : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsFITS3Sequence G A b α p ψ β τ ε t x =
      (∀ k : ℕ,
        groupSupport G (x (k + 1)) ⊆ thresholdSupport G p τ (x k) ∧
        ∀ i ∈ thresholdSupport G p τ (x k),
          ∃ lam : EuclideanSpace ℝ (G.group i),
            innerSL ℝ lam ∈ limitingSubdiff
              (fun v ↦ (surrogateJGroup G A b α p ψ β (groupThreshold G p τ (x k))
                (fits3Z G p τ t x k) i v : EReal))
              (G.restrictGroup i (x (k + 1))) ∧
            ‖lam‖ ≤ (β * ε / 2) *
              ‖G.restrictGroup i (x (k + 1)) -
                G.restrictGroup i (groupThreshold G p τ (x k))‖) := by rfl

/-- Finite group-support stabilization of any `FITS³` sequence (Eq. (16),
`FITS3-group.tex`, lines 958–962). -/
theorem exists_support_stabilize {m n r : ℕ} {G : GroupPartition n r}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {α p : ℝ} {ψ : ℝ → ℝ}
    {β τ ε : ℝ} {t : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsFITS3Sequence G A b α p ψ β τ ε t x) :
    ∃ K : ℕ, 0 < K ∧ ∀ k ≥ K,
      thresholdSupport G p τ (x k) = groupSupport G (x k) ∧
      groupSupport G (x k) = groupSupport G (x K) ∧
      groupThreshold G p τ (x k) = x k := by
  have hanti : Antitone (fun k ↦ groupSupport G (x k)) :=
    antitone_nat_of_succ_le fun k ↦
      (hseq k).1.trans (thresholdSupport_subset_groupSupport G p τ (x k))
  let S : Set ℕ := Set.range (fun k : ℕ ↦ (groupSupport G (x (k + 1))).card)
  have hS_ne : S.Nonempty := ⟨(groupSupport G (x 1)).card, 0, rfl⟩
  obtain ⟨m, hm⟩ := Nat.sInf_mem hS_ne
  refine ⟨m + 1, Nat.succ_pos m, fun k hk ↦ ?_⟩
  have hcard_min : ∀ j ≥ m + 1,
      (groupSupport G (x (m + 1))).card ≤ (groupSupport G (x j)).card := by
    intro j hj
    dsimp only at hm
    rw [hm]
    refine Nat.sInf_le ⟨j - 1, ?_⟩
    dsimp only
    rw [Nat.sub_add_cancel (by omega)]
  have heq_supp : ∀ j ≥ m + 1, groupSupport G (x j) = groupSupport G (x (m + 1)) := fun j hj ↦
    Finset.eq_of_subset_of_card_le (hanti hj) (hcard_min j hj)
  have hk_eq : groupSupport G (x k) = groupSupport G (x (m + 1)) := heq_supp k hk
  have hsucc_eq : groupSupport G (x (k + 1)) = groupSupport G (x k) :=
    (heq_supp (k + 1) (Nat.le_succ_of_le hk)).trans hk_eq.symm
  have hthresh : thresholdSupport G p τ (x k) = groupSupport G (x k) :=
    Finset.Subset.antisymm (thresholdSupport_subset_groupSupport G p τ (x k))
      (hsucc_eq ▸ (hseq k).1)
  exact ⟨hthresh, hk_eq, groupThreshold_eq_self_of_support_eq G p τ hthresh⟩

/-- After support stabilization (`k ≥ K + 1`), `\tilde{x}^{k-1} = x^{k-1}` and the extrapolated
point simplifies to `z^k = x^k + t_k (x^k - x^{k-1})`. -/
theorem fits3Z_eq_of_ge_succ {n r : ℕ} (G : GroupPartition n r) (p τ : ℝ) (t : ℕ → ℝ)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {K k : ℕ}
    (hstab : ∀ j ≥ K, thresholdSupport G p τ (x j) = groupSupport G (x K) ∧
      groupThreshold G p τ (x j) = x j)
    (hk : K + 1 ≤ k) :
    tildePrev G p τ x k = x (k - 1) ∧
      fits3Z G p τ t x k = x k + t k • (x k - x (k - 1)) := by
  have hk_ne : k ≠ 0 := by omega
  have hkm1 : K ≤ k - 1 := by omega
  have hkK : K ≤ k := by omega
  have hprev : tildePrev G p τ x k = x (k - 1) := by
    rw [tildePrev_def, ite_eq_right hk_ne, (hstab (k - 1) hkm1).2]
  have hsupp : ∀ j ≥ K, groupSupport G (x j) = groupSupport G (x K) := fun j hj ↦ by
    rw [← (hstab j hj).2, ← thresholdSupport_def, (hstab j hj).1]
  refine ⟨hprev, ?_⟩
  rw [fits3Z_def, hprev, (hstab k hkK).2]
  exact extrapolate_eq_add_smul_of_support_subset G (t k)
    (by rw [(hstab k hkK).1, hsupp k hkK])
    (by rw [(hstab k hkK).1, hsupp (k - 1) hkm1])

/-- One exact `FITS³` step for `p = 1` using coordinatewise soft thresholding on active groups. -/
def fits3ExactStepL1 {m n r : ℕ} (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (ψ : ℝ → ℝ) (β τ t : ℝ)
    (xCurr xtildePrev : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  let xtilde := groupThreshold G 1 τ xCurr
  let S := thresholdSupport G 1 τ xCurr
  let z := extrapolate G S t xtilde xtildePrev
  let y := gradStepY G A b β S z
  exact G.blockEquiv.symm fun i : Fin r ↦
    if i ∈ S then
      EuclideanSpace.softThreshold (α * deriv ψ (groupLpNorm G 1 xtilde i) / β)
        (G.restrictGroup i y)
    else 0

/-- Recursively generated exact `p = 1` `FITS³` sequence starting from `x₀`. -/
def fits3ExactSeqL1 {m n r : ℕ} (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (ψ : ℝ → ℝ) (β τ : ℝ) (t : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | 1 => fits3ExactStepL1 G A b α ψ β τ (t 0) x₀ x₀
  | k + 2 =>
    fits3ExactStepL1 G A b α ψ β τ (t (k + 1))
      (fits3ExactSeqL1 G A b α ψ β τ t x₀ (k + 1))
      (groupThreshold G 1 τ (fits3ExactSeqL1 G A b α ψ β τ t x₀ k))

/-- Initial iterate `fits3ExactSeqL1 ... 0 = x₀`. -/
@[simp]
theorem fits3ExactSeqL1_zero {m n r : ℕ} (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (ψ : ℝ → ℝ) (β τ : ℝ) (t : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    fits3ExactSeqL1 G A b α ψ β τ t x₀ 0 = x₀ := by rfl

/-- Step recurrence for `fits3ExactSeqL1`. -/
theorem fits3ExactSeqL1_succ {m n r : ℕ} (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (ψ : ℝ → ℝ) (β τ : ℝ) (t : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    fits3ExactSeqL1 G A b α ψ β τ t x₀ (k + 1) =
      fits3ExactStepL1 G A b α ψ β τ (t k) (fits3ExactSeqL1 G A b α ψ β τ t x₀ k)
        (tildePrev G 1 τ (fits3ExactSeqL1 G A b α ψ β τ t x₀) k) := by
  cases k with
  | zero => rw [tildePrev_zero G]; rfl
  | succ k => rw [tildePrev_succ G]; rfl

/-- Every recursively generated `fits3ExactSeqL1` satisfies `IsFITS3Sequence` with exact tolerance
`ε = 0` (Remark 3). -/
theorem isFITS3Sequence_fits3ExactSeqL1 {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α)
    (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) {β : ℝ} (hβ : 0 < β) (τ : ℝ) (t : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsFITS3Sequence G A b α 1 ψ β τ 0 t (fits3ExactSeqL1 G A b α ψ β τ t x₀) := by
  intro k
  set x := fits3ExactSeqL1 G A b α ψ β τ t x₀
  have hrestrict : ∀ i : Fin r,
      G.restrictGroup i (x (k + 1)) =
        if i ∈ thresholdSupport G 1 τ (x k) then
          EuclideanSpace.softThreshold
            (α * deriv ψ (groupLpNorm G 1 (groupThreshold G 1 τ (x k)) i) / β)
            (G.restrictGroup i (gradStepY G A b β (thresholdSupport G 1 τ (x k))
              (fits3Z G 1 τ t x k)))
        else 0 := fun i ↦ by
    classical
    rw [show x (k + 1) = fits3ExactStepL1 G A b α ψ β τ (t k) (x k) (tildePrev G 1 τ x k) from
        fits3ExactSeqL1_succ G A b α ψ β τ t x₀ k,
      ← G.blockEquiv_apply]
    simp only [fits3ExactStepL1, fits3Z_def, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · by_contra hiS
    rw [mem_groupSupport_iff, hrestrict i, ite_eq_right hiS] at hi
    exact hi rfl
  · have hxtilde : 0 < groupLpNorm G 1 (groupThreshold G 1 τ (x k)) i :=
      (groupLpNorm_pos_iff G zero_lt_one).mpr ((mem_groupSupport_iff G).mp hi)
    refine ⟨0, ?_, by simp⟩
    rw [map_zero, hrestrict i, ite_eq_left hi]
    exact zero_mem_limitingSubdiff_surrogateJGroup_softThreshold G A b hα ψ hψ hβ hi
      (fits3Z G 1 τ t x k) hxtilde

/-- One exact `FITS³` step for `p = 2` using multi-dimensional block shrinkage on active groups. -/
def fits3ExactStepL2 {m n r : ℕ} (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (ψ : ℝ → ℝ) (β τ t : ℝ)
    (xCurr xtildePrev : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  let xtilde := groupThreshold G 2 τ xCurr
  let S := thresholdSupport G 2 τ xCurr
  let z := extrapolate G S t xtilde xtildePrev
  let y := gradStepY G A b β S z
  exact G.blockEquiv.symm fun i : Fin r ↦
    if i ∈ S then
      groupShrink (α * deriv ψ (groupLpNorm G 2 xtilde i) / β) (G.restrictGroup i y)
    else 0

/-- Recursively generated exact `p = 2` `FITS³` sequence starting from `x₀`. -/
def fits3ExactSeqL2 {m n r : ℕ} (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (ψ : ℝ → ℝ) (β τ : ℝ) (t : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | 1 => fits3ExactStepL2 G A b α ψ β τ (t 0) x₀ x₀
  | k + 2 =>
    fits3ExactStepL2 G A b α ψ β τ (t (k + 1))
      (fits3ExactSeqL2 G A b α ψ β τ t x₀ (k + 1))
      (groupThreshold G 2 τ (fits3ExactSeqL2 G A b α ψ β τ t x₀ k))

/-- Initial iterate `fits3ExactSeqL2 ... 0 = x₀`. -/
@[simp]
theorem fits3ExactSeqL2_zero {m n r : ℕ} (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (ψ : ℝ → ℝ) (β τ : ℝ) (t : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    fits3ExactSeqL2 G A b α ψ β τ t x₀ 0 = x₀ := by rfl

/-- Step recurrence for `fits3ExactSeqL2`. -/
theorem fits3ExactSeqL2_succ {m n r : ℕ} (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (ψ : ℝ → ℝ) (β τ : ℝ) (t : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    fits3ExactSeqL2 G A b α ψ β τ t x₀ (k + 1) =
      fits3ExactStepL2 G A b α ψ β τ (t k) (fits3ExactSeqL2 G A b α ψ β τ t x₀ k)
        (tildePrev G 2 τ (fits3ExactSeqL2 G A b α ψ β τ t x₀) k) := by
  cases k with
  | zero => rw [tildePrev_zero G]; rfl
  | succ k => rw [tildePrev_succ G]; rfl

/-- Every recursively generated `fits3ExactSeqL2` satisfies `IsFITS3Sequence` with exact tolerance
`ε = 0` (Remark 3). -/
theorem isFITS3Sequence_fits3ExactSeqL2 {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α)
    (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) {β : ℝ} (hβ : 0 < β) (τ : ℝ) (t : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsFITS3Sequence G A b α 2 ψ β τ 0 t (fits3ExactSeqL2 G A b α ψ β τ t x₀) := by
  intro k
  set x := fits3ExactSeqL2 G A b α ψ β τ t x₀
  have hrestrict : ∀ i : Fin r,
      G.restrictGroup i (x (k + 1)) =
        if i ∈ thresholdSupport G 2 τ (x k) then
          groupShrink (α * deriv ψ (groupLpNorm G 2 (groupThreshold G 2 τ (x k)) i) / β)
            (G.restrictGroup i (gradStepY G A b β (thresholdSupport G 2 τ (x k))
              (fits3Z G 2 τ t x k)))
        else 0 := fun i ↦ by
    classical
    rw [show x (k + 1) = fits3ExactStepL2 G A b α ψ β τ (t k) (x k) (tildePrev G 2 τ x k) from
        fits3ExactSeqL2_succ G A b α ψ β τ t x₀ k,
      ← G.blockEquiv_apply]
    simp only [fits3ExactStepL2, fits3Z_def, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · by_contra hiS
    rw [mem_groupSupport_iff, hrestrict i, ite_eq_right hiS] at hi
    exact hi rfl
  · have hxtilde : 0 < groupLpNorm G 2 (groupThreshold G 2 τ (x k)) i :=
      (groupLpNorm_pos_iff G (by norm_num)).mpr ((mem_groupSupport_iff G).mp hi)
    refine ⟨0, ?_, by simp⟩
    rw [map_zero, hrestrict i, ite_eq_left hi]
    exact zero_mem_limitingSubdiff_surrogateJGroup_groupShrink G A b hα ψ hψ hβ hi
      (fits3Z G 2 τ t x k) hxtilde

end FITS3Sequences

end Papers.arxiv_2501_04491
