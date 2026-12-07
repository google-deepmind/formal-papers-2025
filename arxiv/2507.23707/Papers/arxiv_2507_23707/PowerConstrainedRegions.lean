module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Luis Garrido Cavalcante, Tomasz
   Piotrowski, Slawomir Stanczak, "Cellular, Cell-less, and Everything in Between: A Unified
   Framework for Utility Region Analysis in Wireless Networks", arXiv:2507.23707 (v6),
   https://arxiv.org/abs/2507.23707. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.InverseZMatrix
public import Papers.arxiv_2507_23707.NormInducing
public import Papers.arxiv_2507_23707.UplinkNetworks

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Achievable SINR and Rate Regions Under Monotone-Norm Power Constraints

Formalization of Section III.C (`sect.withpower`, Eq. (32) `eq.sp`, Eq. (33) `eq.rp`, Proposition 5,
Eq. (34) `eq.csp`, Eq. (35) `eq.brp`, Proposition 6, Corollary 2, and Remark 5, `scheduling.tex`
lines 592–660) together with the power-budget weak Pareto operating-point characterization from
Section I.A (`scheduling.tex` line 102) of Cavalcante, Piotrowski, and Stańczak,
`arXiv:2507.23707v6`.

## Main declarations

* `sinrRegion`, `rateRegion`, `IsNormCoupledPair.exists_mem_powerConstraintSet_fixedPoint_iff`,
  `IsNormCoupledPair.existsUnique_fixedPoint_of_spectralGauge_le_one`,
  `IsNormCoupledPair.sinrRegion_eq_achievable`, `UplinkNetwork.sinrRegion_eq_uplinkSINR`,
  `bijOn_logAddOneVec_sinrRegion`, `bijOn_expSubOneVec_rateRegion`: power-constrained positive SINR
  and achievable-rate regions (`eq.sp`, `eq.rp`), fixed-point feasibility and uniqueness, and the
  Shannon capacity-bound bijection.
* `IsStandardInterference.isWeakPareto_utilityRegion_iff_norm_eq_one`,
  `IsNormCoupledPair.isWeakPareto_sinrRegion_iff`, `IsNormCoupledPair.isWeakPareto_rateRegion_iff`,
  `IsNormCoupledPair.spectralGauge_eq_one_iff_norm_eq_one`,
  `IsNormCoupledPair.isWeakPareto_sinrRegion_iff_norm_eq_one`,
  `IsNormCoupledPair.isWeakPareto_rateRegion_iff_norm_eq_one`,
  `UplinkNetwork.isWeakPareto_uplinkSINR_iff_norm_eq_one`,
  `UplinkNetwork.isWeakPareto_sinrRegion_iff_norm_eq_one`: Proposition 5 (`proposition.wp`) and
  full-power operating-point equivalence on the weak Pareto boundary across the entire nonnegative
  power constraint set (`scheduling.tex:102, 608–618`, `fig.maxmin`).
* `closure_sinrRegion_eq_coneUnitBall`, `closure_rateRegion_eq`,
  `closure_sinrRegion_eq_inducedMinkowskiNorm`, `closure_rateRegion_eq_inducedMinkowskiNorm`,
  `IsNormInducing.isCompact_closure_rateRegion`, `IsNormInducing.convex_closure_rateRegion`,
  `IsNormInducing.convex_sinrRegion`, `IsNormInducing.convex_rateRegion`,
  `IsNormInducing.isCompact_and_convex_closure_rateRegion`: exact topological closures of
  `sinrRegion` and `rateRegion` (proved without convexity assumptions for general norm-coupled pairs
  and specialized to `inducedMinkowskiNorm` in `eq.csp` and `eq.brp`), and Proposition 6
  (`proposition.norm_inducing_G`).
* `AffineUplinkNetwork.isNormInducing_associatedNormMap_of_isInverseZMatrix`,
  `AffineUplinkNetwork.inducedMinkowskiNorm_associatedNormMap_eq`,
  `AffineUplinkNetwork.convex_and_compact_regions_of_isInverseZMatrix`,
  `AffineUplinkNetwork.interferenceMatrix_apply`, `AffineUplinkNetwork.noiseVec_apply`,
  `weightedLinftyNorm`, `isPolyhedralMonotoneNorm_weightedLinftyNorm`,
  `exists_pos_threshold_strongInterference_isInverseZMatrix`,
  `exists_affineUplinkNetwork_strongInterference_convex_regions`: Corollary 2 (`cor.withpc`) and
  Remark 5 (`remark.simplicity`) in the strong cross-interference, high-SNR regime.

## Source correspondence

* Source: `scheduling.tex` (`arXiv:2507.23707v6`).
* Section III.C (`sect.withpower`), Eqs. (32)–(33) (`eq.sp`, `eq.rp`), Proposition 5
  (`proposition.wp`), Eqs. (34)–(35) (`eq.csp`, `eq.brp`), Proposition 6
  (`proposition.norm_inducing_G`), Corollary 2 (`cor.withpc`), Remark 5 (`remark.simplicity`).
-/

public section

namespace Papers.arxiv_2507_23707

open Filter Set
open scoped Matrix Topology

section PrivateHelpers

variable {N : ℕ}

private lemma ort_at {x : Fin N → ℝ} (hx : x ∈ orthant N) (i : Fin N) : 0 ≤ x i :=
  mem_orthant_iff.mp hx i

private lemma mk_ort {x : Fin N → ℝ} (h : ∀ i, 0 ≤ x i) : x ∈ orthant N :=
  mem_orthant_iff.mpr h

private lemma zero_ort : (0 : Fin N → ℝ) ∈ orthant N :=
  mk_ort fun _ ↦ le_rfl

private lemma smul_ort {c : ℝ} (hc : 0 ≤ c) {x : Fin N → ℝ} (hx : x ∈ orthant N) :
    c • x ∈ orthant N :=
  mk_ort fun i ↦ mul_nonneg hc (ort_at hx i)

private lemma pos_at {x : Fin N → ℝ} (hx : x ∈ posOrthant N) (i : Fin N) : 0 < x i :=
  mem_posOrthant_iff.mp hx i

private lemma mk_pos {x : Fin N → ℝ} (h : ∀ i, 0 < x i) : x ∈ posOrthant N :=
  mem_posOrthant_iff.mpr h

private lemma add_posOrthant {x y : Fin N → ℝ} (hx : x ∈ posOrthant N) (hy : y ∈ posOrthant N) :
    x + y ∈ posOrthant N :=
  mk_pos fun i ↦ add_pos (pos_at hx i) (pos_at hy i)

private lemma smul_posOrthant {c : ℝ} (hc : 0 < c) {x : Fin N → ℝ} (hx : x ∈ posOrthant N) :
    c • x ∈ posOrthant N :=
  mk_pos fun i ↦ mul_pos hc (pos_at hx i)

private lemma ones_pos (N : ℕ) : (fun _ : Fin N ↦ (1 : ℝ)) ∈ posOrthant N :=
  mk_pos fun _ ↦ zero_lt_one

private lemma pos_ne_zero [NeZero N] {x : Fin N → ℝ} (hx : x ∈ posOrthant N) : x ≠ 0 :=
  fun h0 ↦ by
    have h1 := pos_at hx ⟨0, NeZero.pos N⟩
    have h2 : x ⟨0, NeZero.pos N⟩ = 0 := by simpa using congrFun h0 ⟨0, NeZero.pos N⟩
    linarith

private lemma continuousOn_logAddOneVec : ContinuousOn (logAddOneVec (N := N)) (orthant N) :=
  continuousOn_pi.mpr fun i ↦ by
    have hcont : ContinuousOn (fun s : Fin N → ℝ ↦ Real.log (1 + s i)) (orthant N) :=
      ContinuousOn.log (continuousOn_const.add (continuous_apply i).continuousOn) fun s hs ↦
        (by linarith [ort_at hs i] : (0 : ℝ) < 1 + s i).ne'
    exact hcont.congr fun s _ ↦ logAddOneVec_apply s i

end PrivateHelpers

/-! ### 1. Power-Constrained SINR and Rate Regions (`eq.sp`, `eq.rp`) -/

section PowerConstrainedDefinitions

variable {N : ℕ}

/-- Spectral gauge of `TNorm` at `s ∈ posOrthant N` equals the conditional eigenvalue of
`p ↦ Matrix.diagonal s *ᵥ T p` under `ν` (`proposition.cond_eig`, `scheduling.tex:595`). -/
theorem IsNormCoupledPair.spectralGauge_eq_conditionalEigenvalue_diagonal_mul [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) {s : Fin N → ℝ} (hs : s ∈ posOrthant N) :
    spectralGauge TNorm s =
      (hPair.isStandardInterference.diagonal_mul hs).conditionalEigenvalue ν := by
  rw [spectralGauge_apply]
  exact (hPair.diagonal_mul hs).nlSpectralRadius_eq_conditionalEigenvalue

/-- **Fixed-point feasibility under a monotone-norm power constraint (`fact.feasibility`,
`proposition.cond_eig`, `scheduling.tex:595–598`)**: for `s ∈ posOrthant N`, there exists a power
allocation `p ∈ powerConstraintSet ν` satisfying `Matrix.diagonal s *ᵥ T p = p` if and only if
`spectralGauge TNorm s ≤ 1`. -/
theorem IsNormCoupledPair.exists_mem_powerConstraintSet_fixedPoint_iff [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) {s : Fin N → ℝ} (hs : s ∈ posOrthant N) :
    (∃ p ∈ powerConstraintSet ν, Matrix.diagonal s *ᵥ T p = p) ↔ spectralGauge TNorm s ≤ 1 := by
  rw [hPair.spectralGauge_eq_conditionalEigenvalue_diagonal_mul hs,
    ← (hPair.isStandardInterference.diagonal_mul hs).exists_fixedPoint_norm_le_one_iff ν]
  constructor
  · rintro ⟨p, hp, hfp⟩
    obtain ⟨hp_ort, hle⟩ := mem_powerConstraintSet_iff.mp hp
    exact ⟨p, hp_ort, hfp, hle⟩
  · rintro ⟨p, hp, hfp, hle⟩
    exact ⟨p, mem_powerConstraintSet_iff.mpr ⟨hp, hle⟩, hfp⟩

/-- Positive-cone variant of `exists_mem_powerConstraintSet_fixedPoint_iff` (`scheduling.tex:595`):
any fixed point `p ∈ powerConstraintSet ν` of `Matrix.diagonal s *ᵥ T` automatically lies in
`posOrthant N`. -/
theorem IsNormCoupledPair.exists_posOrthant_mem_powerConstraintSet_fixedPoint_iff [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) {s : Fin N → ℝ} (hs : s ∈ posOrthant N) :
    (∃ p ∈ posOrthant N, p ∈ powerConstraintSet ν ∧ Matrix.diagonal s *ᵥ T p = p) ↔
      spectralGauge TNorm s ≤ 1 := by
  rw [← hPair.exists_mem_powerConstraintSet_fixedPoint_iff hs]
  constructor
  · rintro ⟨p, _, hp, hfp⟩
    exact ⟨p, hp, hfp⟩
  · rintro ⟨p, hp, hfp⟩
    have hp_ort := (mem_powerConstraintSet_iff.mp hp).1
    exact ⟨p, hfp ▸ (hPair.isStandardInterference.diagonal_mul hs).mem_posOrthant hp_ort, hp, hfp⟩

/-- **Existence, uniqueness, positivity, and power feasibility of the achieving power vector
(`scheduling.tex:595`)**: when `s ∈ posOrthant N` and `spectralGauge TNorm s ≤ 1`,
`Matrix.diagonal s *ᵥ T` has a unique fixed point in `orthant N`, and that unique fixed point lies
in `posOrthant N ∩ powerConstraintSet ν`. -/
theorem IsNormCoupledPair.existsUnique_fixedPoint_of_spectralGauge_le_one [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) {s : Fin N → ℝ} (hs : s ∈ posOrthant N)
    (hg : spectralGauge TNorm s ≤ 1) :
    (∃! p, p ∈ orthant N ∧ Matrix.diagonal s *ᵥ T p = p) ∧
      ∀ p ∈ orthant N, Matrix.diagonal s *ᵥ T p = p →
        p ∈ posOrthant N ∧ p ∈ powerConstraintSet ν := by
  have hTs := hPair.isStandardInterference.diagonal_mul hs
  obtain ⟨p₀, hp₀_pos, hp₀_pcs, hfp₀⟩ :=
    (hPair.exists_posOrthant_mem_powerConstraintSet_fixedPoint_iff hs).mpr hg
  have hp₀_ort := (mem_powerConstraintSet_iff.mp hp₀_pcs).1
  refine ⟨⟨p₀, ⟨hp₀_ort, hfp₀⟩, fun q ⟨hq, hfq⟩ ↦ hTs.fixedPoint_unique hq hp₀_ort hfq hfp₀⟩,
    fun q hq hfq ↦ ?_⟩
  have hqp : q = p₀ := hTs.fixedPoint_unique hq hp₀_ort hfq hfp₀
  exact hqp ▸ ⟨hp₀_pos, hp₀_pcs⟩

/-- **Power-constrained positive SINR region**
$\mathcal{S}_{\mathcal{P}} := \{\mathbf{s} \in \mathbb{R}_{++}^N \mid \rho(\mathrm{diag}(\mathbf{s})
T_{\|\cdot\|}) \le 1\}$ (`eq.sp`, `scheduling.tex:597–599`). -/
def sinrRegion (TNorm : (Fin N → ℝ) → (Fin N → ℝ)) : Set (Fin N → ℝ) :=
  {s ∈ posOrthant N | spectralGauge TNorm s ≤ 1}

/-- Definitional expansion of `sinrRegion`. -/
theorem sinrRegion_def (TNorm : (Fin N → ℝ) → (Fin N → ℝ)) :
    sinrRegion TNorm = {s ∈ posOrthant N | spectralGauge TNorm s ≤ 1} := by rfl

/-- Membership characterization for `sinrRegion`. -/
@[simp, grind =]
theorem mem_sinrRegion_iff {TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {s : Fin N → ℝ} :
    s ∈ sinrRegion TNorm ↔ s ∈ posOrthant N ∧ spectralGauge TNorm s ≤ 1 := by rfl

/-- `sinrRegion TNorm` is contained in `posOrthant N`. -/
theorem sinrRegion_subset_posOrthant (TNorm : (Fin N → ℝ) → (Fin N → ℝ)) :
    sinrRegion TNorm ⊆ posOrthant N :=
  fun _ hs ↦ hs.1

/-- `sinrRegion TNorm` equals `coneUnitBall TNorm ∩ posOrthant N`. -/
theorem coneUnitBall_inter_posOrthant_eq_sinrRegion (TNorm : (Fin N → ℝ) → (Fin N → ℝ)) :
    coneUnitBall TNorm ∩ posOrthant N = sinrRegion TNorm := by
  ext s
  simp only [mem_inter_iff, mem_coneUnitBall_iff, mem_sinrRegion_iff]
  exact ⟨fun ⟨⟨_, hg⟩, hs⟩ ↦ ⟨hs, hg⟩, fun ⟨hs, hg⟩ ↦ ⟨⟨posOrthant_subset_orthant N hs, hg⟩, hs⟩⟩

/-- `sinrRegion TNorm` is contained in `coneUnitBall TNorm`. -/
theorem sinrRegion_subset_coneUnitBall (TNorm : (Fin N → ℝ) → (Fin N → ℝ)) :
    sinrRegion TNorm ⊆ coneUnitBall TNorm := by
  rw [← coneUnitBall_inter_posOrthant_eq_sinrRegion]
  exact inter_subset_left

/-- Fixed-point characterization of `sinrRegion TNorm` as the set of positive SINR vectors
achievable by a transmit power vector `p ∈ powerConstraintSet ν` (`scheduling.tex:595–599`). -/
theorem IsNormCoupledPair.sinrRegion_eq_achievable [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) :
    sinrRegion TNorm =
      {s ∈ posOrthant N | ∃ p ∈ powerConstraintSet ν, Matrix.diagonal s *ᵥ T p = p} := by
  ext s
  simp only [mem_sinrRegion_iff, mem_sep_iff]
  exact and_congr_right fun hs ↦ (hPair.exists_mem_powerConstraintSet_fixedPoint_iff hs).symm

/-- Every power-constrained achievable SINR vector belongs to the unconstrained SINR region
`sinrRegionNoConstraint T` (`scheduling.tex:595`). -/
theorem IsNormCoupledPair.sinrRegion_subset_sinrRegionNoConstraint [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) :
    sinrRegion TNorm ⊆ sinrRegionNoConstraint T := by
  intro s hs
  obtain ⟨p, hp_pos, _, hfp⟩ :=
    (hPair.exists_posOrthant_mem_powerConstraintSet_fixedPoint_iff hs.1).mpr hs.2
  exact mem_sinrRegionNoConstraint_iff.mpr ⟨hs.1, p, hp_pos, hfp⟩

/-- For any `UplinkNetwork N` with continuous `associatedNormMap ν`, `sinrRegion` coincides with the
exact set of positive SINR vectors achieved by transmit power vectors `p ∈ powerConstraintSet ν`
(`scheduling.tex:496–501, 595–599`). -/
theorem UplinkNetwork.sinrRegion_eq_uplinkSINR [NeZero N] (net : UplinkNetwork N)
    (ν : MonotoneNorm N) (hcont : ContinuousOn (net.associatedNormMap ν) (orthant N)) :
    sinrRegion (net.associatedNormMap ν) =
      {s ∈ posOrthant N | ∃ p ∈ powerConstraintSet ν, ∀ n, net.uplinkSINR p n = s n} := by
  rw [(net.isNormCoupledPair ν hcont).sinrRegion_eq_achievable]
  ext s
  simp only [mem_sep_iff]
  refine and_congr_right fun _ ↦ exists_congr fun p ↦ and_congr_right fun hp ↦ ?_
  exact (net.uplinkSINR_eq_iff_diagonal_mul_interferenceMap (mem_powerConstraintSet_iff.mp hp).1
    s).symm

/-- `sinrRegion TNorm` is nonempty for any norm-coupled pair (`N ≥ 1`). -/
theorem IsNormCoupledPair.nonempty_sinrRegion [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) :
    (sinrRegion TNorm).Nonempty := by
  let e : Fin N → ℝ := fun _ ↦ 1
  have he_ort : e ∈ orthant N := posOrthant_subset_orthant N (ones_pos N)
  have hg_pos : 0 < spectralGauge TNorm e :=
    hPair.spectralGauge_pos_of_ne_zero he_ort (pos_ne_zero (ones_pos N))
  refine ⟨(spectralGauge TNorm e)⁻¹ • e, smul_posOrthant (inv_pos.mpr hg_pos) (ones_pos N), ?_⟩
  rw [hPair.spectralGauge_smul (inv_pos.mpr hg_pos) he_ort, inv_mul_cancel₀ hg_pos.ne']

/-- **Power-constrained achievable rate region**
$\mathcal{R}_{\mathcal{P}} := \{\mathbf{r} \in \mathbb{R}_{++}^N \mid
\rho((e^{\mathrm{diag}(\mathbf{r})} - \mathbf{I}) T_{\|\cdot\|}) \le 1\}$
(`eq.rp`, `scheduling.tex:601–604`). -/
def rateRegion (TNorm : (Fin N → ℝ) → (Fin N → ℝ)) : Set (Fin N → ℝ) :=
  {r ∈ posOrthant N | spectralGauge TNorm (expSubOneVec r) ≤ 1}

/-- Definitional expansion of `rateRegion`. -/
theorem rateRegion_def (TNorm : (Fin N → ℝ) → (Fin N → ℝ)) :
    rateRegion TNorm = {r ∈ posOrthant N | spectralGauge TNorm (expSubOneVec r) ≤ 1} := by rfl

/-- Membership characterization for `rateRegion`. -/
@[simp, grind =]
theorem mem_rateRegion_iff {TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {r : Fin N → ℝ} :
    r ∈ rateRegion TNorm ↔ r ∈ posOrthant N ∧ spectralGauge TNorm (expSubOneVec r) ≤ 1 := by rfl

/-- `rateRegion TNorm` is contained in `posOrthant N`. -/
theorem rateRegion_subset_posOrthant (TNorm : (Fin N → ℝ) → (Fin N → ℝ)) :
    rateRegion TNorm ⊆ posOrthant N :=
  fun _ hr ↦ hr.1

/-- Inverse-Shannon membership equivalence: `r ∈ rateRegion TNorm` iff
`expSubOneVec r ∈ sinrRegion TNorm` (`scheduling.tex:601–604, 613`). -/
theorem mem_rateRegion_iff_expSubOneVec_mem_sinrRegion {TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    {r : Fin N → ℝ} :
    r ∈ rateRegion TNorm ↔ expSubOneVec r ∈ sinrRegion TNorm := by
  rw [mem_rateRegion_iff, mem_sinrRegion_iff, expSubOneVec_mem_posOrthant_iff]

/-- Shannon membership equivalence on `orthant N`: `logAddOneVec s ∈ rateRegion TNorm` iff
`s ∈ sinrRegion TNorm`. -/
theorem logAddOneVec_mem_rateRegion_iff {TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {s : Fin N → ℝ}
    (hs : s ∈ orthant N) :
    logAddOneVec s ∈ rateRegion TNorm ↔ s ∈ sinrRegion TNorm := by
  rw [mem_rateRegion_iff_expSubOneVec_mem_sinrRegion, expSubOneVec_logAddOneVec hs]

/-- Shannon rate bijection `s ↦ log(1 + s)` from `sinrRegion TNorm` onto `rateRegion TNorm`
(`scheduling.tex:600–604, 613`). -/
theorem bijOn_logAddOneVec_sinrRegion (TNorm : (Fin N → ℝ) → (Fin N → ℝ)) :
    BijOn logAddOneVec (sinrRegion TNorm) (rateRegion TNorm) := by
  refine ⟨fun s hs ↦ (logAddOneVec_mem_rateRegion_iff (posOrthant_subset_orthant N hs.1)).mpr hs,
    fun s₁ hs₁ s₂ hs₂ heq ↦ ?_, fun r hr ↦ ?_⟩
  · rw [← expSubOneVec_logAddOneVec (posOrthant_subset_orthant N hs₁.1),
      ← expSubOneVec_logAddOneVec (posOrthant_subset_orthant N hs₂.1), heq]
  · exact ⟨expSubOneVec r, mem_rateRegion_iff_expSubOneVec_mem_sinrRegion.mp hr,
      logAddOneVec_expSubOneVec r⟩

/-- Inverse-Shannon bijection `r ↦ e^r - 1` from `rateRegion TNorm` onto `sinrRegion TNorm`. -/
theorem bijOn_expSubOneVec_rateRegion (TNorm : (Fin N → ℝ) → (Fin N → ℝ)) :
    BijOn expSubOneVec (rateRegion TNorm) (sinrRegion TNorm) := by
  refine ⟨fun r hr ↦ mem_rateRegion_iff_expSubOneVec_mem_sinrRegion.mp hr,
    fun r₁ _ r₂ _ heq ↦ by rw [← logAddOneVec_expSubOneVec r₁, ← logAddOneVec_expSubOneVec r₂, heq],
    fun s hs ↦ ⟨logAddOneVec s,
      (logAddOneVec_mem_rateRegion_iff (posOrthant_subset_orthant N hs.1)).mpr hs,
      expSubOneVec_logAddOneVec (posOrthant_subset_orthant N hs.1)⟩⟩

/-- `rateRegion TNorm` is nonempty for any norm-coupled pair (`N ≥ 1`). -/
theorem IsNormCoupledPair.nonempty_rateRegion [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) :
    (rateRegion TNorm).Nonempty := by
  obtain ⟨s, hs⟩ := hPair.nonempty_sinrRegion
  exact ⟨logAddOneVec s, (bijOn_logAddOneVec_sinrRegion TNorm).mapsTo hs⟩

end PowerConstrainedDefinitions

/-! ### 2. Proposition 5 (`proposition.wp`): Weak Pareto Boundary and Full-Power Optimality -/

section PropositionWeakPareto

variable {N : ℕ}

/-- **Proposition 5, SINR region (`proposition.wp`, `scheduling.tex:608–618`)**: for any
`s ∈ posOrthant N`, `s` lies on the weak Pareto boundary of `sinrRegion TNorm` if and only if
`spectralGauge TNorm s = 1`. -/
theorem IsNormCoupledPair.isWeakPareto_sinrRegion_iff [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) {s : Fin N → ℝ} (hs : s ∈ posOrthant N) :
    IsWeakPareto (sinrRegion TNorm) s ↔ spectralGauge TNorm s = 1 := by
  have hs_ort : s ∈ orthant N := posOrthant_subset_orthant N hs
  rw [isWeakPareto_iff]
  constructor
  · rintro ⟨⟨_, hg_le⟩, hno⟩
    rcases eq_or_lt_of_le hg_le with hg_eq | hg_lt
    · exact hg_eq
    · -- If `α := spectralGauge TNorm s < 1`, `(1/α) • s = s + (1/α - 1) • s ∈ sinrRegion TNorm`.
      set α : ℝ := spectralGauge TNorm s
      have hα_pos : 0 < α := hPair.spectralGauge_pos_of_ne_zero hs_ort (pos_ne_zero hs)
      have h1_lt : 1 < α⁻¹ := one_lt_inv_iff₀.mpr ⟨hα_pos, hg_lt⟩
      let y : Fin N → ℝ := (α⁻¹ - 1) • s
      have hy_pos : y ∈ posOrthant N := smul_posOrthant (sub_pos.mpr h1_lt) hs
      have hsy_eq : s + y = α⁻¹ • s := by
        ext i; simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hsy_mem : s + y ∈ sinrRegion TNorm := by
        rw [hsy_eq, mem_sinrRegion_iff]
        refine ⟨smul_posOrthant (inv_pos.mpr hα_pos) hs, ?_⟩
        rw [hPair.spectralGauge_smul (inv_pos.mpr hα_pos) hs_ort, inv_mul_cancel₀ hα_pos.ne']
      exact False.elim (hno y hy_pos hsy_mem)
  · intro hg_eq
    refine ⟨⟨hs, hg_eq.le⟩, fun ε hε hmem ↦ ?_⟩
    -- Follow `scheduling.tex:613–618`: extract positive eigenvector `x` of `diag(s) TNorm`.
    have hPairD := hPair.diagonal_mul hs
    let x : Fin N → ℝ := hPairD.isStandardInterference.conditionalEigenvector ν
    have hx_pos : x ∈ posOrthant N :=
      hPairD.isStandardInterference.conditionalEigenvector_mem_posOrthant ν
    have hx_ort : x ∈ orthant N := posOrthant_subset_orthant N hx_pos
    have hnx : ν x = 1 := hPairD.isStandardInterference.norm_conditionalEigenvector ν
    have hx_eig : Matrix.diagonal s *ᵥ TNorm x = x := by
      rw [hPairD.apply_eq_of_norm_eq_one hx_ort hnx,
        hPairD.isStandardInterference.map_conditionalEigenvector ν,
        ← hPairD.nlSpectralRadius_eq_conditionalEigenvalue, ← spectralGauge_apply, hg_eq, one_smul]
    have hTNorm_pos : ∀ i : Fin N, 0 < TNorm x i := fun i ↦ by
      have hi : s i * TNorm x i = x i := by simpa [Matrix.mulVec_diagonal] using congrFun hx_eig i
      exact pos_of_mul_pos_right (hi.symm ▸ pos_at hx_pos i) (pos_at hs i).le
    have hstrict : ∀ i : Fin N, x i < (Matrix.diagonal (s + ε) *ᵥ TNorm x) i := fun i ↦ by
      have hi : s i * TNorm x i = x i := by simpa [Matrix.mulVec_diagonal] using congrFun hx_eig i
      have hadd : (Matrix.diagonal (s + ε) *ᵥ TNorm x) i = x i + ε i * TNorm x i := by
        simp only [Matrix.mulVec_diagonal, Pi.add_apply]; linarith
      linarith [mul_pos (pos_at hε i) (hTNorm_pos i)]
    set lam : ℝ := Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin N ↦ (Matrix.diagonal (s + ε) *ᵥ TNorm x) i / x i)
    have hlam_gt1 : 1 < lam :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
        (one_lt_div (pos_at hx_pos i)).mpr (hstrict i)
    have hlam_le : lam • x ≤ Matrix.diagonal (s + ε) *ᵥ TNorm x := fun i ↦ by
      have hinf := Finset.inf'_le
        (fun j : Fin N ↦ (Matrix.diagonal (s + ε) *ᵥ TNorm x) j / x j) (Finset.mem_univ i)
      simpa [Pi.smul_apply, smul_eq_mul] using (le_div_iff₀ (pos_at hx_pos i)).mp hinf
    have hsε_ort : s + ε ∈ orthant N := posOrthant_subset_orthant N (add_posOrthant hs hε)
    have hgt1 : 1 < spectralGauge TNorm (s + ε) := by
      rw [spectralGauge_apply]
      exact hlam_gt1.trans_le <|
        (hPair.isGeneralInterference.diagonal_mul hsε_ort).le_nlSpectralRadius_of_smul_le
          hx_ort (pos_ne_zero hx_pos) hlam_le
    exact hgt1.not_ge hmem.2

/-- Weak Pareto optimality transfers between `rateRegion TNorm` and `sinrRegion TNorm` along the
strictly monotone coordinatewise bijection `expSubOneVec` (`scheduling.tex:613`). -/
theorem isWeakPareto_rateRegion_iff_sinrRegion {TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    (r : Fin N → ℝ) :
    IsWeakPareto (rateRegion TNorm) r ↔ IsWeakPareto (sinrRegion TNorm) (expSubOneVec r) := by
  rw [isWeakPareto_iff, isWeakPareto_iff]
  constructor
  · rintro ⟨hr_mem, hno⟩
    refine ⟨mem_rateRegion_iff_expSubOneVec_mem_sinrRegion.mp hr_mem, fun δ hδ hs_mem ↦ ?_⟩
    have hs_pos : expSubOneVec r ∈ posOrthant N := expSubOneVec_mem_posOrthant hr_mem.1
    let r' : Fin N → ℝ := logAddOneVec (expSubOneVec r + δ)
    let ε : Fin N → ℝ := r' - r
    have hε_pos : ε ∈ posOrthant N := mk_pos fun i ↦ by
      have h1 : 0 < 1 + expSubOneVec r i := by linarith [pos_at hs_pos i]
      have hlt : 1 + expSubOneVec r i < 1 + (expSubOneVec r i + δ i) := by linarith [pos_at hδ i]
      have hri : Real.log (1 + expSubOneVec r i) = r i := by simp
      simp only [ε, r', Pi.sub_apply, logAddOneVec_apply, Pi.add_apply]
      linarith [Real.log_lt_log h1 hlt]
    have hr_add : r + ε = r' := by ext i; simp [ε]
    have hr'_mem : r' ∈ rateRegion TNorm :=
      (logAddOneVec_mem_rateRegion_iff (posOrthant_subset_orthant N hs_mem.1)).mpr hs_mem
    exact hno ε hε_pos (hr_add ▸ hr'_mem)
  · rintro ⟨hs_mem, hno⟩
    refine ⟨mem_rateRegion_iff_expSubOneVec_mem_sinrRegion.mpr hs_mem, fun ε hε hr_mem ↦ ?_⟩
    let δ : Fin N → ℝ := expSubOneVec (r + ε) - expSubOneVec r
    have hδ_pos : δ ∈ posOrthant N := mk_pos fun i ↦ by
      simp only [δ, Pi.sub_apply, expSubOneVec_apply, Pi.add_apply]
      linarith [Real.exp_lt_exp.mpr (by linarith [pos_at hε i] : r i < r i + ε i)]
    have hs_add : expSubOneVec r + δ = expSubOneVec (r + ε) := by ext i; simp [δ]
    exact hno δ hδ_pos (hs_add ▸ mem_rateRegion_iff_expSubOneVec_mem_sinrRegion.mp hr_mem)

/-- **Proposition 5, rate region (`proposition.wp`, `scheduling.tex:610–613`)**: for any
`r ∈ posOrthant N`, `r` lies on the weak Pareto boundary of `rateRegion TNorm` if and only if
`spectralGauge TNorm (expSubOneVec r) = 1`. -/
theorem IsNormCoupledPair.isWeakPareto_rateRegion_iff [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) {r : Fin N → ℝ} (hr : r ∈ posOrthant N) :
    IsWeakPareto (rateRegion TNorm) r ↔ spectralGauge TNorm (expSubOneVec r) = 1 := by
  rw [isWeakPareto_rateRegion_iff_sinrRegion,
    hPair.isWeakPareto_sinrRegion_iff (expSubOneVec_mem_posOrthant hr)]

/-- **Power-budget boundary equivalence (`scheduling.tex:102, 595`)**: if `s ∈ posOrthant N`,
`p ∈ orthant N`, and `Matrix.diagonal s *ᵥ T p = p`, then `spectralGauge TNorm s = 1` if and only
if `ν p = 1`. -/
theorem IsNormCoupledPair.spectralGauge_eq_one_iff_norm_eq_one [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) {s p : Fin N → ℝ} (hs : s ∈ posOrthant N)
    (hp : p ∈ orthant N) (hfp : Matrix.diagonal s *ᵥ T p = p) :
    spectralGauge TNorm s = 1 ↔ ν p = 1 := by
  have hTs := hPair.isStandardInterference.diagonal_mul hs
  rw [hPair.spectralGauge_eq_conditionalEigenvalue_diagonal_mul hs]
  constructor
  · intro heig1
    let pStar : Fin N → ℝ := hTs.conditionalEigenvector ν
    have hfpStar : Matrix.diagonal s *ᵥ T pStar = pStar := by
      simpa [heig1] using hTs.map_conditionalEigenvector ν
    have hpp : p = pStar :=
      hTs.fixedPoint_unique hp (hTs.conditionalEigenvector_mem_orthant ν) hfp hfpStar
    exact hpp ▸ hTs.norm_conditionalEigenvector ν
  · intro hnp
    have hcond : IsConditionalEigenpair (fun x ↦ Matrix.diagonal s *ᵥ T x) ν p 1 :=
      isConditionalEigenpair_iff.mpr ⟨hp, hnp, by simpa using hfp⟩
    exact (hTs.eq_conditionalEigenpair ν hcond).2.symm

/-- Weak Pareto optimality on `sinrRegion TNorm` is equivalent to full power-budget utilization
`ν p = 1` (`scheduling.tex:102`). -/
theorem IsNormCoupledPair.isWeakPareto_sinrRegion_iff_norm_eq_one [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) {s p : Fin N → ℝ} (hs : s ∈ posOrthant N)
    (hp : p ∈ powerConstraintSet ν) (hfp : Matrix.diagonal s *ᵥ T p = p) :
    IsWeakPareto (sinrRegion TNorm) s ↔ ν p = 1 :=
  (hPair.isWeakPareto_sinrRegion_iff hs).trans
    (hPair.spectralGauge_eq_one_iff_norm_eq_one hs (mem_powerConstraintSet_iff.mp hp).1 hfp)

/-- Weak Pareto optimality on `rateRegion TNorm` is equivalent to full power-budget utilization
`ν p = 1` (`scheduling.tex:102, 737`). -/
theorem IsNormCoupledPair.isWeakPareto_rateRegion_iff_norm_eq_one [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) {r p : Fin N → ℝ} (hr : r ∈ posOrthant N)
    (hp : p ∈ powerConstraintSet ν) (hfp : Matrix.diagonal (expSubOneVec r) *ᵥ T p = p) :
    IsWeakPareto (rateRegion TNorm) r ↔ ν p = 1 :=
  (hPair.isWeakPareto_rateRegion_iff hr).trans
    (hPair.spectralGauge_eq_one_iff_norm_eq_one (expSubOneVec_mem_posOrthant hr)
      (mem_powerConstraintSet_iff.mp hp).1 hfp)

/-- **Operating-point efficiency characterization on the full nonnegative cone
(`scheduling.tex:97–103`, `fig.maxmin`)**: for any standard interference mapping `T` (`N ≥ 1`) and
monotone norm `ν`, a feasible power vector `p ∈ powerConstraintSet ν` (including boundary vectors
with zero-power coordinates) operates on the weak Pareto boundary of the utility region
`(fun q n ↦ q n / T q n) '' powerConstraintSet ν` if and only if `ν p = 1`. -/
theorem IsStandardInterference.isWeakPareto_utilityRegion_iff_norm_eq_one [NeZero N]
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T) (ν : MonotoneNorm N)
    {p : Fin N → ℝ} (hp : p ∈ powerConstraintSet ν) :
    IsWeakPareto ((fun q n ↦ q n / T q n) '' powerConstraintSet ν) (fun n ↦ p n / T p n) ↔
      ν p = 1 := by
  obtain ⟨hp_ort, hp_le⟩ := mem_powerConstraintSet_iff.mp hp
  let U : (Fin N → ℝ) → (Fin N → ℝ) := fun q n ↦ q n / T q n
  let e : Fin N → ℝ := fun _ ↦ 1
  have he_pos : e ∈ posOrthant N := ones_pos N
  have he_ort : e ∈ orthant N := posOrthant_subset_orthant N he_pos
  have hne : 0 < ν e := ν.pos_of_ne_zero (pos_ne_zero he_pos)
  constructor
  · intro hwp
    by_contra hneq
    have hlt : ν p < 1 := lt_of_le_of_ne hp_le hneq
    by_cases hp0 : p = 0
    · let q : Fin N → ℝ := (ν e)⁻¹ • e
      have hq_pos : q ∈ posOrthant N := smul_posOrthant (inv_pos.mpr hne) he_pos
      have hq_ort : q ∈ orthant N := posOrthant_subset_orthant N hq_pos
      have hq_pcs : q ∈ powerConstraintSet ν := mem_powerConstraintSet_iff.mpr ⟨hq_ort, by
        rw [ν.smul, abs_of_pos (inv_pos.mpr hne), inv_mul_cancel₀ hne.ne']⟩
      have hUq_pos : U q ∈ posOrthant N :=
        mk_pos fun n ↦ div_pos (pos_at hq_pos n) (pos_at (hT.mem_posOrthant hq_ort) n)
      have hsum : (fun n ↦ p n / T p n) + U q = U q := by ext n; simp [hp0]
      exact (isWeakPareto_iff.mp hwp).2 (U q) hUq_pos ⟨q, hq_pcs, hsum.symm⟩
    · have hnp_pos : 0 < ν p := ν.pos_of_ne_zero hp0
      have hinv_gt : 1 < (ν p)⁻¹ := (one_lt_inv₀ hnp_pos).mpr hlt
      set α : ℝ := (1 + (ν p)⁻¹) / 2
      have hα1 : 1 < α := by dsimp [α]; linarith
      have hα_pos : 0 < α := zero_lt_one.trans hα1
      let p₁ : Fin N → ℝ := α • p
      have hp₁_ort : p₁ ∈ orthant N := smul_ort hα_pos.le hp_ort
      have hnp₁_lt : ν p₁ < 1 := by
        rw [ν.smul, abs_of_pos hα_pos]
        have hmul : α * ν p = (ν p + 1) / 2 := by
          dsimp [α]; have := hnp_pos.ne'; field_simp
        linarith
      let qSeq : ℕ → Fin N → ℝ := fun m ↦ p₁ + ((m : ℝ) + 1)⁻¹ • e
      have hqSeq_pos : ∀ m, qSeq m ∈ posOrthant N := fun m ↦
        mk_pos fun n ↦ add_pos_of_nonneg_of_pos (ort_at hp₁_ort n)
          (mul_pos (by positivity) zero_lt_one)
      have hqSeq_ort : ∀ m, qSeq m ∈ orthant N :=
        fun m ↦ posOrthant_subset_orthant N (hqSeq_pos m)
      have hinv0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hq_lim : Tendsto qSeq atTop (𝓝 p₁) :=
        tendsto_pi_nhds.mpr fun n ↦ by simpa [qSeq, e] using tendsto_const_nhds.add hinv0
      have hnorm_ev : ∀ᶠ m in atTop, ν (qSeq m) < 1 :=
        (tendsto_order.mp ((ν.continuous.tendsto p₁).comp hq_lim)).2 1 hnp₁_lt
      have hT_lim : Tendsto (fun m ↦ T (qSeq m)) atTop (𝓝 (T p₁)) :=
        (hT.continuousOn.continuousWithinAt hp₁_ort).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hq_lim, Eventually.of_forall hqSeq_ort⟩)
      have hcoord_ev : ∀ n : Fin N, ∀ᶠ m in atTop, p n / T p n < U (qSeq m) n := fun n ↦ by
        rcases eq_or_lt_of_le (ort_at hp_ort n) with hpn0 | hpn_pos
        · refine Eventually.of_forall fun m ↦ ?_
          rw [← hpn0, zero_div]
          exact div_pos (pos_at (hqSeq_pos m) n) (pos_at (hT.mem_posOrthant (hqSeq_ort m)) n)
        · have hTp_pos : 0 < T p n := pos_at (hT.mem_posOrthant hp_ort) n
          have hTp₁_pos : 0 < T p₁ n := pos_at (hT.mem_posOrthant hp₁_ort) n
          have hstrict : p n / T p n < U p₁ n := by
            dsimp [U, p₁]
            rw [div_lt_div_iff₀ hTp_pos hTp₁_pos]
            calc p n * T (α • p) n < p n * (α * T p n) :=
                  mul_lt_mul_of_pos_left (hT.scalable hp_ort hα1 n) hpn_pos
              _ = α * p n * T p n := by ring
          have hU_lim : Tendsto (fun m ↦ U (qSeq m) n) atTop (𝓝 (U p₁ n)) :=
            ((tendsto_pi_nhds.mp hq_lim) n).div
              ((tendsto_pi_nhds.mp hT_lim) n) hTp₁_pos.ne'
          exact (tendsto_order.mp hU_lim).1 (p n / T p n) hstrict
      obtain ⟨m₀, hnm₀, hdom⟩ := (hnorm_ev.and (eventually_all.mpr hcoord_ev)).exists
      let q : Fin N → ℝ := qSeq m₀
      let y : Fin N → ℝ := fun n ↦ U q n - p n / T p n
      have hy_pos : y ∈ posOrthant N := mk_pos fun n ↦ sub_pos.mpr (hdom n)
      have hq_pcs : q ∈ powerConstraintSet ν :=
        mem_powerConstraintSet_iff.mpr ⟨hqSeq_ort m₀, hnm₀.le⟩
      have hsum : (fun n ↦ p n / T p n) + y = U q := by ext n; simp [y]
      exact (isWeakPareto_iff.mp hwp).2 y hy_pos ⟨q, hq_pcs, hsum.symm⟩
  · intro hnp1
    refine isWeakPareto_iff.mpr ⟨⟨p, hp, rfl⟩, fun y hy ⟨q, hq_pcs, hq_eq⟩ ↦ ?_⟩
    obtain ⟨hq_ort, hq_le⟩ := mem_powerConstraintSet_iff.mp hq_pcs
    have hlt_U : ∀ n : Fin N, p n / T p n < q n / T q n := fun n ↦ by
      have heqn : q n / T q n = p n / T p n + y n := congrFun hq_eq n
      linarith [pos_at hy n]
    have hq_pos : q ∈ posOrthant N := mk_pos fun n ↦ by
      have hUp_nn : 0 ≤ p n / T p n :=
        div_nonneg (ort_at hp_ort n) (pos_at (hT.mem_posOrthant hp_ort) n).le
      have hUq_pos : 0 < q n / T q n := hUp_nn.trans_lt (hlt_U n)
      have hTq_pos : 0 < T q n := pos_at (hT.mem_posOrthant hq_ort) n
      exact (div_pos_iff_of_pos_right hTq_pos).mp hUq_pos
    have hp0 : p ≠ 0 := fun h0 ↦ by simp [h0] at hnp1
    set α : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun n ↦ p n / q n)
    have hle : p ≤ α • q := fun n ↦ by
      have hsup := Finset.le_sup' (fun k ↦ p k / q k) (Finset.mem_univ n)
      simpa [Pi.smul_apply, smul_eq_mul] using (div_le_iff₀ (pos_at hq_pos n)).mp hsup
    obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hp0
    have hpi₁_pos : 0 < p i₁ := lt_of_le_of_ne (ort_at hp_ort i₁) (Ne.symm hi₁)
    have hα_pos : 0 < α :=
      (div_pos hpi₁_pos (pos_at hq_pos i₁)).trans_le
        (Finset.le_sup' (fun k ↦ p k / q k) (Finset.mem_univ i₁))
    have h1_le_α : 1 ≤ α := by
      have hmono := ν.mono hp_ort (smul_ort hα_pos.le hq_ort) hle
      rw [hnp1, ν.smul, abs_of_pos hα_pos] at hmono
      exact hmono.trans ((mul_le_mul_of_nonneg_left hq_le hα_pos.le).trans_eq (mul_one α))
    obtain ⟨n₀, _, hn₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun n ↦ p n / q n)
    have hp_n₀ : p n₀ = α * q n₀ := (div_eq_iff (pos_at hq_pos n₀).ne').mp hn₀.symm
    have hp_n₀_pos : 0 < p n₀ := by rw [hp_n₀]; exact mul_pos hα_pos (pos_at hq_pos n₀)
    have hT_le : T p n₀ ≤ α * T q n₀ := by
      have hm := hT.mono hp_ort (smul_ort hα_pos.le hq_ort) hle n₀
      rcases eq_or_lt_of_le h1_le_α with h1eq | h1lt
      · simpa [← h1eq] using hm
      · exact hm.trans (hT.scalable hq_ort h1lt n₀).le
    have hU_le : q n₀ / T q n₀ ≤ p n₀ / T p n₀ := by
      have hmul_div : q n₀ / T q n₀ = p n₀ / (α * T q n₀) := by
        rw [hp_n₀, mul_div_mul_left (q n₀) (T q n₀) hα_pos.ne']
      rw [hmul_div]
      exact div_le_div_of_nonneg_left hp_n₀_pos.le (pos_at (hT.mem_posOrthant hp_ort) n₀) hT_le
    exact (hlt_U n₀).not_ge hU_le

/-- **Operating-point efficiency characterization (`scheduling.tex:102`, `fig.maxmin`)**: for any
`UplinkNetwork N` and monotone norm `ν`, a feasible transmit power allocation
`p ∈ powerConstraintSet ν` (including boundary allocations with zero-power users) operates on the
weak Pareto boundary of `net.uplinkSINR '' powerConstraintSet ν` if and only if `ν p = 1`. -/
theorem UplinkNetwork.isWeakPareto_uplinkSINR_iff_norm_eq_one [NeZero N] (net : UplinkNetwork N)
    (ν : MonotoneNorm N) {p : Fin N → ℝ} (hp : p ∈ powerConstraintSet ν) :
    IsWeakPareto (net.uplinkSINR '' powerConstraintSet ν) (net.uplinkSINR p) ↔ ν p = 1 := by
  have hp_ort : p ∈ orthant N := (mem_powerConstraintSet_iff.mp hp).1
  have himg : net.uplinkSINR '' powerConstraintSet ν =
      (fun q n ↦ q n / net.interferenceMap q n) '' powerConstraintSet ν :=
    Set.image_congr fun q hq ↦ funext fun n ↦ by
      rw [net.uplinkSINR_eq_div_interferenceCoord (mem_powerConstraintSet_iff.mp hq).1 n,
        UplinkNetwork.interferenceMap_apply]
  have hp_val : net.uplinkSINR p = fun n ↦ p n / net.interferenceMap p n :=
    funext fun n ↦ by
      rw [net.uplinkSINR_eq_div_interferenceCoord hp_ort n, UplinkNetwork.interferenceMap_apply]
  rw [himg, hp_val]
  exact net.isStandardInterference_interferenceMap.isWeakPareto_utilityRegion_iff_norm_eq_one ν hp

/-- Specialization of weak Pareto efficiency to positive transmit powers `p ∈ posOrthant N` on the
positive SINR region `sinrRegion (net.associatedNormMap ν)`. -/
theorem UplinkNetwork.isWeakPareto_sinrRegion_iff_norm_eq_one [NeZero N] (net : UplinkNetwork N)
    (ν : MonotoneNorm N) (hcont : ContinuousOn (net.associatedNormMap ν) (orthant N))
    {p : Fin N → ℝ} (hp : p ∈ powerConstraintSet ν) (hp_pos : p ∈ posOrthant N) :
    IsWeakPareto (sinrRegion (net.associatedNormMap ν)) (net.uplinkSINR p) ↔ ν p = 1 := by
  have hs_pos : net.uplinkSINR p ∈ posOrthant N := mk_pos (net.uplinkSINR_pos hp_pos)
  have hfp : Matrix.diagonal (net.uplinkSINR p) *ᵥ net.interferenceMap p = p :=
    (net.uplinkSINR_eq_iff_diagonal_mul_interferenceMap (mem_powerConstraintSet_iff.mp hp).1
      (net.uplinkSINR p)).mp fun _ ↦ rfl
  exact (net.isNormCoupledPair ν hcont).isWeakPareto_sinrRegion_iff_norm_eq_one hs_pos hp hfp

end PropositionWeakPareto

/-! ### 3. Closed Regions and Proposition 6 (`eq.csp`, `eq.brp`, `proposition.norm_inducing_G`) -/

section ClosedRegionsAndProposition6

variable {N : ℕ}

/-- **Exact closure of `sinrRegion` without convexity**: for any general interference mapping `G`,
`closure (sinrRegion G) = coneUnitBall G = {s ∈ orthant N | spectralGauge G s ≤ 1}`. -/
theorem IsGeneralInterference.closure_sinrRegion_eq_coneUnitBall
    {G : (Fin N → ℝ) → (Fin N → ℝ)} (hG : IsGeneralInterference G) :
    closure (sinrRegion G) = coneUnitBall G := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hsinr : sinrRegion G = {(0 : Fin 0 → ℝ)} := by
      ext x
      rw [mem_sinrRegion_iff, mem_singleton_iff, Subsingleton.elim x 0]
      exact ⟨fun _ ↦ rfl,
        fun _ ↦ ⟨mk_pos fun i ↦ Fin.elim0 i, (spectralGauge_zero G).trans_le zero_le_one⟩⟩
    have hcone : coneUnitBall G = {(0 : Fin 0 → ℝ)} := by
      ext x
      rw [mem_coneUnitBall_iff, mem_singleton_iff, Subsingleton.elim x 0]
      exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨zero_ort, (spectralGauge_zero G).trans_le zero_le_one⟩⟩
    rw [hsinr, hcone, closure_singleton]
  · have : NeZero N := ⟨hN.ne'⟩
    have hclosed : IsClosed (coneUnitBall G) := by
      rw [coneUnitBall_def]
      exact hG.continuousOn_spectralGauge.preimage_isClosed_of_isClosed
        (isClosed_orthant N) isClosed_Iic
    refine Subset.antisymm (closure_minimal (sinrRegion_subset_coneUnitBall G) hclosed) ?_
    intro s hs_cone
    obtain ⟨hs_ort, hg_le⟩ := mem_coneUnitBall_iff.mp hs_cone
    let e : Fin N → ℝ := fun _ ↦ 1
    let θ : ℕ → ℝ := fun m ↦ 1 - ((m : ℝ) + 2)⁻¹
    have hθ_bounds : ∀ m : ℕ, 0 < θ m ∧ θ m < 1 := fun m ↦ by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hinv_pos : 0 < ((m : ℝ) + 2)⁻¹ := inv_pos.mpr (by linarith)
      have hinv_le : ((m : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
        rw [← one_div]; exact one_div_le_one_div_of_le two_pos hm2
      exact ⟨by dsimp only [θ]; linarith, by dsimp only [θ]; linarith⟩
    have hθs_mem_cl : ∀ m : ℕ, θ m • s ∈ closure (sinrRegion G) := fun m ↦ by
      obtain ⟨hθ_pos, hθ_lt1⟩ := hθ_bounds m
      have hθs_ort : θ m • s ∈ orthant N := smul_ort hθ_pos.le hs_ort
      have hg_lt1 : spectralGauge G (θ m • s) < 1 := by
        calc spectralGauge G (θ m • s)
            = θ m * spectralGauge G s := hG.spectralGauge_smul hθ_pos hs_ort
          _ ≤ θ m * 1 := mul_le_mul_of_nonneg_left hg_le hθ_pos.le
          _ < 1 := by linarith
      let ySeq : ℕ → Fin N → ℝ := fun k ↦ θ m • s + ((k : ℝ) + 1)⁻¹ • e
      have hy_pos : ∀ k : ℕ, ySeq k ∈ posOrthant N := fun k ↦
        mk_pos fun i ↦
          add_pos_of_nonneg_of_pos (ort_at hθs_ort i) (mul_pos (by positivity) zero_lt_one)
      have hinv0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hy_lim : Tendsto ySeq atTop (𝓝 (θ m • s)) :=
        tendsto_pi_nhds.mpr fun i ↦ by simpa [ySeq, e] using tendsto_const_nhds.add hinv0
      have hgy_lim : Tendsto (fun k ↦ spectralGauge G (ySeq k)) atTop
          (𝓝 (spectralGauge G (θ m • s))) :=
        (hG.continuousOn_spectralGauge.continuousWithinAt hθs_ort).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hy_lim,
            Eventually.of_forall fun k ↦ posOrthant_subset_orthant N (hy_pos k)⟩)
      have hev : ∀ᶠ k : ℕ in atTop, spectralGauge G (ySeq k) < 1 :=
        (tendsto_order.mp hgy_lim).2 1 hg_lt1
      obtain ⟨K, hK⟩ := eventually_atTop.mp hev
      refine mem_closure_iff_seq_limit.mpr ⟨fun k ↦ ySeq (k + K),
        fun k ↦ ⟨hy_pos (k + K), (hK (k + K) (Nat.le_add_left K k)).le⟩, ?_⟩
      simpa using (tendsto_add_atTop_iff_nat K).mpr hy_lim
    have hinv2 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact (h1.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by
        dsimp only [Function.comp_def]; push_cast; ring_nf
    have hθ_lim : Tendsto θ atTop (𝓝 1) := by
      simpa [θ] using tendsto_const_nhds.sub hinv2
    have hθs_lim : Tendsto (fun m ↦ θ m • s) atTop (𝓝 s) := by
      simpa using hθ_lim.smul_const s
    exact isClosed_closure.mem_of_tendsto hθs_lim (Eventually.of_forall hθs_mem_cl)

/-- **Closure of `sinrRegion TNorm` for any norm-coupled pair (without assuming convexity)**:
`closure (sinrRegion TNorm) = coneUnitBall TNorm`. -/
theorem closure_sinrRegion_eq_coneUnitBall {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    {ν : MonotoneNorm N} (hPair : IsNormCoupledPair T TNorm ν) :
    closure (sinrRegion TNorm) = coneUnitBall TNorm :=
  hPair.isGeneralInterference.closure_sinrRegion_eq_coneUnitBall

/-- Dot-notation alias of `closure_sinrRegion_eq_coneUnitBall`. -/
theorem IsNormCoupledPair.closure_sinrRegion_eq_coneUnitBall
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) :
    closure (sinrRegion TNorm) = coneUnitBall TNorm :=
  hPair.isGeneralInterference.closure_sinrRegion_eq_coneUnitBall

/-- Intersecting `closure (sinrRegion G)` with `posOrthant N` recovers `sinrRegion G`. -/
theorem IsGeneralInterference.closure_sinrRegion_inter_posOrthant
    {G : (Fin N → ℝ) → (Fin N → ℝ)} (hG : IsGeneralInterference G) :
    closure (sinrRegion G) ∩ posOrthant N = sinrRegion G := by
  rw [hG.closure_sinrRegion_eq_coneUnitBall, coneUnitBall_inter_posOrthant_eq_sinrRegion]

/-- `0` belongs to `closure (sinrRegion G)`. -/
theorem IsGeneralInterference.zero_mem_closure_sinrRegion
    {G : (Fin N → ℝ) → (Fin N → ℝ)} (hG : IsGeneralInterference G) :
    (0 : Fin N → ℝ) ∈ closure (sinrRegion G) := by
  rw [hG.closure_sinrRegion_eq_coneUnitBall]
  exact zero_mem_coneUnitBall G

/-- Compactness of `closure (sinrRegion TNorm)` for any norm-coupled pair (without convexity). -/
theorem IsNormCoupledPair.isCompact_closure_sinrRegion
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) :
    IsCompact (closure (sinrRegion TNorm)) := by
  rw [hPair.closure_sinrRegion_eq_coneUnitBall]
  exact hPair.isCompact_coneUnitBall

/-- **Exact closure of `rateRegion` without convexity**: for any general interference mapping `G`,
`closure (rateRegion G) = {r ∈ orthant N | spectralGauge G (expSubOneVec r) ≤ 1}`. -/
theorem IsGeneralInterference.closure_rateRegion_eq
    {G : (Fin N → ℝ) → (Fin N → ℝ)} (hG : IsGeneralInterference G) :
    closure (rateRegion G) = {r ∈ orthant N | spectralGauge G (expSubOneVec r) ≤ 1} := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hrate : rateRegion G = {(0 : Fin 0 → ℝ)} := by
      ext r
      rw [mem_rateRegion_iff, mem_singleton_iff, Subsingleton.elim r 0, expSubOneVec_zero]
      exact ⟨fun _ ↦ rfl,
        fun _ ↦ ⟨mk_pos fun i ↦ Fin.elim0 i, (spectralGauge_zero G).trans_le zero_le_one⟩⟩
    have hrhs : {r ∈ orthant 0 | spectralGauge G (expSubOneVec r) ≤ 1} = {(0 : Fin 0 → ℝ)} := by
      ext r
      rw [mem_sep_iff, mem_singleton_iff, Subsingleton.elim r 0, expSubOneVec_zero]
      exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨zero_ort, (spectralGauge_zero G).trans_le zero_le_one⟩⟩
    rw [hrate, hrhs, closure_singleton]
  · have : NeZero N := ⟨hN.ne'⟩
    have hcont : ContinuousOn (fun r ↦ spectralGauge G (expSubOneVec r)) (orthant N) :=
      hG.continuousOn_spectralGauge.comp continuous_expSubOneVec.continuousOn
        fun _ hr ↦ expSubOneVec_mem_orthant hr
    have hclosed : IsClosed {r ∈ orthant N | spectralGauge G (expSubOneVec r) ≤ 1} :=
      hcont.preimage_isClosed_of_isClosed (isClosed_orthant N) isClosed_Iic
    have hsub : rateRegion G ⊆ {r ∈ orthant N | spectralGauge G (expSubOneVec r) ≤ 1} :=
      fun _ hr ↦ ⟨posOrthant_subset_orthant N hr.1, hr.2⟩
    refine Subset.antisymm (closure_minimal hsub hclosed) ?_
    intro r ⟨hr_ort, hg_le⟩
    have hs_cl : expSubOneVec r ∈ closure (sinrRegion G) := by
      rw [hG.closure_sinrRegion_eq_coneUnitBall, mem_coneUnitBall_iff]
      exact ⟨expSubOneVec_mem_orthant hr_ort, hg_le⟩
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hs_cl
    have hlog_lim : Tendsto (fun k ↦ logAddOneVec (u k)) atTop (𝓝 r) := by
      have h1 := (continuousOn_logAddOneVec.continuousWithinAt
        (expSubOneVec_mem_orthant hr_ort)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨hu_lim, Eventually.of_forall fun k ↦ posOrthant_subset_orthant N (hu_mem k).1⟩)
      rwa [logAddOneVec_expSubOneVec] at h1
    exact mem_closure_iff_seq_limit.mpr ⟨fun k ↦ logAddOneVec (u k),
      fun k ↦ (bijOn_logAddOneVec_sinrRegion G).mapsTo (hu_mem k), hlog_lim⟩

/-- **Closure of `rateRegion TNorm` for any norm-coupled pair (without assuming convexity)**:
`closure (rateRegion TNorm) = {r ∈ orthant N | spectralGauge TNorm (expSubOneVec r) ≤ 1}`. -/
theorem closure_rateRegion_eq {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    {ν : MonotoneNorm N} (hPair : IsNormCoupledPair T TNorm ν) :
    closure (rateRegion TNorm) = {r ∈ orthant N | spectralGauge TNorm (expSubOneVec r) ≤ 1} :=
  hPair.isGeneralInterference.closure_rateRegion_eq

/-- Dot-notation alias of `closure_rateRegion_eq`. -/
theorem IsNormCoupledPair.closure_rateRegion_eq {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    {ν : MonotoneNorm N} (hPair : IsNormCoupledPair T TNorm ν) :
    closure (rateRegion TNorm) = {r ∈ orthant N | spectralGauge TNorm (expSubOneVec r) ≤ 1} :=
  hPair.isGeneralInterference.closure_rateRegion_eq

/-- Intersecting `closure (rateRegion G)` with `posOrthant N` recovers `rateRegion G`. -/
theorem IsGeneralInterference.closure_rateRegion_inter_posOrthant
    {G : (Fin N → ℝ) → (Fin N → ℝ)} (hG : IsGeneralInterference G) :
    closure (rateRegion G) ∩ posOrthant N = rateRegion G := by
  rw [hG.closure_rateRegion_eq]
  ext r
  simp only [mem_inter_iff, mem_sep_iff, mem_rateRegion_iff]
  exact ⟨fun ⟨⟨_, hg⟩, hr⟩ ↦ ⟨hr, hg⟩, fun ⟨hr, hg⟩ ↦ ⟨⟨posOrthant_subset_orthant N hr, hg⟩, hr⟩⟩

/-- Intersecting `closure (rateRegion TNorm)` with `posOrthant N` recovers `rateRegion TNorm`. -/
theorem IsNormCoupledPair.closure_rateRegion_inter_posOrthant
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) :
    closure (rateRegion TNorm) ∩ posOrthant N = rateRegion TNorm :=
  hPair.isGeneralInterference.closure_rateRegion_inter_posOrthant

/-- `0` belongs to `closure (rateRegion G)`. -/
theorem IsGeneralInterference.zero_mem_closure_rateRegion
    {G : (Fin N → ℝ) → (Fin N → ℝ)} (hG : IsGeneralInterference G) :
    (0 : Fin N → ℝ) ∈ closure (rateRegion G) := by
  rw [hG.closure_rateRegion_eq]
  exact ⟨zero_ort, by rw [expSubOneVec_zero, spectralGauge_zero]; exact zero_le_one⟩

/-- `0` belongs to `closure (rateRegion TNorm)` for any norm-coupled pair. -/
theorem IsNormCoupledPair.zero_mem_closure_rateRegion
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) :
    (0 : Fin N → ℝ) ∈ closure (rateRegion TNorm) :=
  hPair.isGeneralInterference.zero_mem_closure_rateRegion

/-- Compactness of `closure (rateRegion TNorm)` for any norm-coupled pair (without convexity). -/
theorem IsNormCoupledPair.isCompact_closure_rateRegion
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) :
    IsCompact (closure (rateRegion TNorm)) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hPair.isBounded_coneUnitBall
  have hR_nn : 0 ≤ R := by
    have h0 := hR (zero_mem_coneUnitBall TNorm)
    simpa using h0
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨R, fun r hr ↦ ?_⟩)
  rw [hPair.closure_rateRegion_eq] at hr
  have hs_ball := hR (mem_coneUnitBall_iff.mpr ⟨expSubOneVec_mem_orthant hr.1, hr.2⟩)
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_nn] at hs_ball ⊢
  intro i
  rw [Real.norm_of_nonneg (ort_at hr.1 i)]
  have hle_exp : r i ≤ expSubOneVec r i := by
    simp only [expSubOneVec_apply]; linarith [Real.add_one_le_exp (r i)]
  have hsi := hs_ball i
  rw [Real.norm_of_nonneg (ort_at (expSubOneVec_mem_orthant hr.1) i)] at hsi
  exact hle_exp.trans hsi

/-- **Closed SINR region under a norm-inducing mapping (`eq.csp`, `scheduling.tex:620–624`)**:
`closure (sinrRegion TNorm) = {s ∈ orthant N | inducedMinkowskiNorm TNorm hNI s ≤ 1}`. -/
theorem closure_sinrRegion_eq_inducedMinkowskiNorm [NeZero N]
    {TNorm : (Fin N → ℝ) → (Fin N → ℝ)} (hNI : IsNormInducing TNorm) :
    closure (sinrRegion TNorm) =
      {s ∈ orthant N | inducedMinkowskiNorm TNorm hNI s ≤ 1} := by
  rw [hNI.isGeneralInterference.closure_sinrRegion_eq_coneUnitBall,
    ← inducedMinkowskiNorm_orthant_le_one_eq_coneUnitBall TNorm hNI]

/-- `0` belongs to `closure (sinrRegion TNorm)` when `TNorm` is norm-inducing. -/
theorem IsNormInducing.zero_mem_closure_sinrRegion {TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    (hNI : IsNormInducing TNorm) :
    (0 : Fin N → ℝ) ∈ closure (sinrRegion TNorm) :=
  hNI.isGeneralInterference.zero_mem_closure_sinrRegion

/-- `closure (sinrRegion TNorm)` is nonempty when `TNorm` is norm-inducing. -/
theorem IsNormInducing.nonempty_closure_sinrRegion {TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    (hNI : IsNormInducing TNorm) :
    (closure (sinrRegion TNorm)).Nonempty :=
  ⟨0, hNI.zero_mem_closure_sinrRegion⟩

/-- Compactness of `closure (sinrRegion TNorm)` (`eq.csp`, `scheduling.tex:624`). -/
theorem IsNormInducing.isCompact_closure_sinrRegion {TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    (hNI : IsNormInducing TNorm) :
    IsCompact (closure (sinrRegion TNorm)) := by
  obtain ⟨⟨_, _, hPair⟩, _⟩ := isNormInducing_iff.mp hNI
  exact hPair.isCompact_closure_sinrRegion

/-- Convexity of `sinrRegion TNorm` when `TNorm` is norm-inducing (`scheduling.tex:651`). -/
theorem IsNormInducing.convex_sinrRegion {TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    (hNI : IsNormInducing TNorm) :
    Convex ℝ (sinrRegion TNorm) := by
  rw [sinrRegion_def]
  exact hNI.convexOn_posOrthant.convex_le 1

/-- Convexity of `closure (sinrRegion TNorm)` (`eq.csp`, `scheduling.tex:624`). -/
theorem IsNormInducing.convex_closure_sinrRegion {TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    (hNI : IsNormInducing TNorm) :
    Convex ℝ (closure (sinrRegion TNorm)) :=
  hNI.convex_sinrRegion.closure

/-- **Closed achievable rate region under a norm-inducing mapping (`eq.brp`,
`scheduling.tex:625–629`)**:
`closure (rateRegion TNorm)` equals
`{r ∈ orthant N | inducedMinkowskiNorm TNorm hNI (expSubOneVec r) ≤ 1}`. -/
theorem closure_rateRegion_eq_inducedMinkowskiNorm [NeZero N]
    {TNorm : (Fin N → ℝ) → (Fin N → ℝ)} (hNI : IsNormInducing TNorm) :
    closure (rateRegion TNorm) =
      {r ∈ orthant N | inducedMinkowskiNorm TNorm hNI (expSubOneVec r) ≤ 1} := by
  rw [hNI.isGeneralInterference.closure_rateRegion_eq]
  ext r
  simp only [mem_sep_iff]
  exact and_congr_right fun hr ↦ by
    rw [inducedMinkowskiNorm_apply_of_mem_orthant TNorm hNI (expSubOneVec_mem_orthant hr)]

/-- Intersecting `closure (rateRegion TNorm)` with `posOrthant N` recovers `rateRegion TNorm`. -/
theorem IsNormInducing.closure_rateRegion_inter_posOrthant {TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    (hNI : IsNormInducing TNorm) :
    closure (rateRegion TNorm) ∩ posOrthant N = rateRegion TNorm :=
  hNI.isGeneralInterference.closure_rateRegion_inter_posOrthant

/-- `0` belongs to `closure (rateRegion TNorm)` when `TNorm` is norm-inducing. -/
theorem IsNormInducing.zero_mem_closure_rateRegion {TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    (hNI : IsNormInducing TNorm) :
    (0 : Fin N → ℝ) ∈ closure (rateRegion TNorm) :=
  hNI.isGeneralInterference.zero_mem_closure_rateRegion

/-- `closure (rateRegion TNorm)` is nonempty when `TNorm` is norm-inducing. -/
theorem IsNormInducing.nonempty_closure_rateRegion {TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    (hNI : IsNormInducing TNorm) :
    (closure (rateRegion TNorm)).Nonempty :=
  ⟨0, hNI.zero_mem_closure_rateRegion⟩

/-- **Truncated induced-norm extension (`proposition.norm_inducing_G` proof,
`scheduling.tex:637–646`)**: `x ↦ inducedMinkowskiNorm TNorm hNI (posPartVec x)` is convex on all
of `Fin N → ℝ`. -/
theorem IsNormInducing.convexOn_univ_inducedMinkowskiNorm_posPartVec [NeZero N]
    {TNorm : (Fin N → ℝ) → (Fin N → ℝ)} (hNI : IsNormInducing TNorm) :
    ConvexOn ℝ univ (fun x ↦ inducedMinkowskiNorm TNorm hNI (posPartVec x)) := by
  let νG : MonotoneNorm N := inducedMinkowskiNorm TNorm hNI
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  have hcomb_ort : a • posPartVec x₁ + b • posPartVec x₂ ∈ orthant N :=
    convex_orthant N (posPartVec_mem_orthant x₁) (posPartVec_mem_orthant x₂) ha hb hab
  have hpos_le : posPartVec (a • x₁ + b • x₂) ≤ a • posPartVec x₁ + b • posPartVec x₂ := fun i ↦ by
    have hnn := ort_at hcomb_ort i
    simp only [posPartVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hnn ⊢
    exact max_le
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_left (x₁ i) 0) ha)
        (mul_le_mul_of_nonneg_left (le_max_left (x₂ i) 0) hb))
      hnn
  calc νG (posPartVec (a • x₁ + b • x₂))
      ≤ νG (a • posPartVec x₁ + b • posPartVec x₂) :=
        νG.mono (posPartVec_mem_orthant _) hcomb_ort hpos_le
    _ ≤ νG (a • posPartVec x₁) + νG (b • posPartVec x₂) := νG.add_le _ _
    _ = a * νG (posPartVec x₁) + b * νG (posPartVec x₂) := by
        rw [νG.smul, νG.smul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Convexity of `r ↦ inducedMinkowskiNorm TNorm hNI (expSubOneVec r)` on `orthant N`
(`proposition.norm_inducing_G` proof, `scheduling.tex:647`). -/
theorem IsNormInducing.convexOn_orthant_inducedMinkowskiNorm_expSubOneVec [NeZero N]
    {TNorm : (Fin N → ℝ) → (Fin N → ℝ)} (hNI : IsNormInducing TNorm) :
    ConvexOn ℝ (orthant N) (fun r ↦ inducedMinkowskiNorm TNorm hNI (expSubOneVec r)) := by
  let νG : MonotoneNorm N := inducedMinkowskiNorm TNorm hNI
  have hh_conv := hNI.convexOn_univ_inducedMinkowskiNorm_posPartVec
  refine ⟨convex_orthant N, fun r₁ hr₁ r₂ hr₂ a b ha hb hab ↦ ?_⟩
  have hexp_le : expSubOneVec (a • r₁ + b • r₂) ≤ a • expSubOneVec r₁ + b • expSubOneVec r₂ := by
    intro i
    have hce := convexOn_exp.2 (mem_univ (r₁ i)) (mem_univ (r₂ i)) ha hb hab
    simp only [expSubOneVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hce ⊢
    linarith
  have hcomb_ort : a • r₁ + b • r₂ ∈ orthant N := convex_orthant N hr₁ hr₂ ha hb hab
  calc νG (expSubOneVec (a • r₁ + b • r₂))
      = νG (posPartVec (expSubOneVec (a • r₁ + b • r₂))) := by
        rw [posPartVec_eq_self (expSubOneVec_mem_orthant hcomb_ort)]
    _ ≤ νG (posPartVec (a • expSubOneVec r₁ + b • expSubOneVec r₂)) :=
        νG.mono (posPartVec_mem_orthant _) (posPartVec_mem_orthant _) (posPartVec_mono hexp_le)
    _ ≤ a * νG (posPartVec (expSubOneVec r₁)) + b * νG (posPartVec (expSubOneVec r₂)) :=
        hh_conv.2 (mem_univ _) (mem_univ _) ha hb hab
    _ = a * νG (expSubOneVec r₁) + b * νG (expSubOneVec r₂) := by
        rw [posPartVec_eq_self (expSubOneVec_mem_orthant hr₁),
          posPartVec_eq_self (expSubOneVec_mem_orthant hr₂)]

/-- **Proposition 6, convexity (`proposition.norm_inducing_G`, `scheduling.tex:631–647`)**: if
`TNorm` is norm-inducing (`N ≥ 1`), then `closure (rateRegion TNorm)` is convex. -/
theorem IsNormInducing.convex_closure_rateRegion [NeZero N] {TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    (hNI : IsNormInducing TNorm) :
    Convex ℝ (closure (rateRegion TNorm)) := by
  rw [closure_rateRegion_eq_inducedMinkowskiNorm hNI]
  exact hNI.convexOn_orthant_inducedMinkowskiNorm_expSubOneVec.convex_le 1

/-- **Proposition 6, compactness (`proposition.norm_inducing_G`, `scheduling.tex:647–648`)**: if
`TNorm` is norm-inducing (`N ≥ 1`), then `closure (rateRegion TNorm)` is compact, proved via
boundedness of closed `inducedMinkowskiNorm` balls and coercivity of `r ↦ e^r - 1` on `orthant N`.
-/
theorem IsNormInducing.isCompact_closure_rateRegion [NeZero N] {TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    (hNI : IsNormInducing TNorm) :
    IsCompact (closure (rateRegion TNorm)) := by
  let νG : MonotoneNorm N := inducedMinkowskiNorm TNorm hNI
  obtain ⟨c, _, hc_pos, _, hnorm_equiv⟩ := νG.exists_norm_equiv
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨c⁻¹, fun r hr ↦ ?_⟩)
  rw [closure_rateRegion_eq_inducedMinkowskiNorm hNI] at hr
  have hs_norm : ‖expSubOneVec r‖ ≤ c⁻¹ := by
    have h1 : c * ‖expSubOneVec r‖ ≤ 1 := (hnorm_equiv (expSubOneVec r)).1.trans hr.2
    exact (le_inv_mul_iff₀ hc_pos).mpr (by simpa using h1) |>.trans_eq (mul_one _)
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (inv_pos.mpr hc_pos).le]
  intro i
  rw [Real.norm_of_nonneg (ort_at hr.1 i)]
  have hle_exp : r i ≤ expSubOneVec r i := by
    simp only [expSubOneVec_apply]; linarith [Real.add_one_le_exp (r i)]
  have hsi : expSubOneVec r i ≤ ‖expSubOneVec r‖ := by
    have h := norm_le_pi_norm (expSubOneVec r) i
    rwa [Real.norm_of_nonneg (ort_at (expSubOneVec_mem_orthant hr.1) i)] at h
  exact (hle_exp.trans hsi).trans hs_norm

/-- Convexity of the open-cone achievable rate region `rateRegion TNorm` when `TNorm` is
norm-inducing (`scheduling.tex:651`). -/
theorem IsNormInducing.convex_rateRegion [NeZero N] {TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    (hNI : IsNormInducing TNorm) :
    Convex ℝ (rateRegion TNorm) := by
  rw [← hNI.closure_rateRegion_inter_posOrthant]
  exact hNI.convex_closure_rateRegion.inter (convex_posOrthant N)

/-- **Proposition 6 (`proposition.norm_inducing_G`, combined statement, `scheduling.tex:631–648`)**:
when `TNorm` is norm-inducing (`N ≥ 1`), `closure (rateRegion TNorm)` is both compact and convex. -/
theorem IsNormInducing.isCompact_and_convex_closure_rateRegion [NeZero N]
    {TNorm : (Fin N → ℝ) → (Fin N → ℝ)} (hNI : IsNormInducing TNorm) :
    IsCompact (closure (rateRegion TNorm)) ∧ Convex ℝ (closure (rateRegion TNorm)) :=
  ⟨hNI.isCompact_closure_rateRegion, hNI.convex_closure_rateRegion⟩

end ClosedRegionsAndProposition6

/-! ### 4. Corollary 2 (`cor.withpc`) and Remark 5 (`remark.simplicity`) -/

section Corollary2AndRemark3

variable {N K : ℕ}

/-- **Corollary 2, norm-inducing property (`cor.withpc`, `scheduling.tex:654–657`)**: for an
`AffineUplinkNetwork N` and a polyhedral monotone norm `ν` with weights `a : Fin K → Fin N → ℝ`,
if `net.interferenceMatrix + Matrix.vecMulVec net.noiseVec (a k)` is an inverse Z-matrix for every
`k : Fin K`, then `net.toUplinkNetwork.associatedNormMap ν` is norm-inducing. -/
theorem AffineUplinkNetwork.isNormInducing_associatedNormMap_of_isInverseZMatrix
    [NeZero N] [NeZero K] (net : AffineUplinkNetwork N)
    {ν : MonotoneNorm N} {a : Fin K → Fin N → ℝ} (hpoly : IsPolyhedralMonotoneNorm ν K a)
    (hInv : ∀ k : Fin K,
      (net.interferenceMatrix + Matrix.vecMulVec net.noiseVec (a k)).IsInverseZMatrix) :
    IsNormInducing (net.toUplinkNetwork.associatedNormMap ν) := by
  have hfun : net.toUplinkNetwork.associatedNormMap ν =
      fun p ↦ net.interferenceMatrix *ᵥ p + ν p • net.noiseVec :=
    funext (net.associatedNormMap_eq ν)
  rw [hfun]
  exact isNormInducing_affine_polyhedral net.interferenceMatrix_nonneg net.noiseVec_mem_posOrthant
    hpoly hInv

/-- **Corollary 2, induced Minkowski norm formula (`cor.withpc`, `eq.Gnorm`,
`scheduling.tex:656–657`)**: on `orthant N`, the induced Minkowski norm of
`net.toUplinkNetwork.associatedNormMap ν` evaluates to
`max_k perronRoot (diagonal x * (net.interferenceMatrix + vecMulVec net.noiseVec (a k)))`. -/
theorem AffineUplinkNetwork.inducedMinkowskiNorm_associatedNormMap_eq
    [NeZero N] [NeZero K] (net : AffineUplinkNetwork N)
    {ν : MonotoneNorm N} {a : Fin K → Fin N → ℝ} (hpoly : IsPolyhedralMonotoneNorm ν K a)
    (hNI : IsNormInducing (net.toUplinkNetwork.associatedNormMap ν))
    {x : Fin N → ℝ} (hx : x ∈ orthant N) :
    inducedMinkowskiNorm (net.toUplinkNetwork.associatedNormMap ν) hNI x =
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦
        Matrix.perronRoot
          (Matrix.diagonal x *
            (net.interferenceMatrix + Matrix.vecMulVec net.noiseVec (a k)))) := by
  rw [inducedMinkowskiNorm_apply_of_mem_orthant _ hNI hx]
  have hfun : net.toUplinkNetwork.associatedNormMap ν =
      fun p ↦ net.interferenceMatrix *ᵥ p + ν p • net.noiseVec :=
    funext (net.associatedNormMap_eq ν)
  rw [hfun]
  exact spectralGauge_affine_polyhedral net.interferenceMatrix_nonneg net.noiseVec_mem_posOrthant
    hpoly hx

/-- **Corollary 2, convexity of `sinrRegion` (`cor.withpc`, `scheduling.tex:656`)**. -/
theorem AffineUplinkNetwork.convex_sinrRegion_of_isInverseZMatrix
    [NeZero N] [NeZero K] (net : AffineUplinkNetwork N)
    {ν : MonotoneNorm N} {a : Fin K → Fin N → ℝ} (hpoly : IsPolyhedralMonotoneNorm ν K a)
    (hInv : ∀ k : Fin K,
      (net.interferenceMatrix + Matrix.vecMulVec net.noiseVec (a k)).IsInverseZMatrix) :
    Convex ℝ (sinrRegion (net.toUplinkNetwork.associatedNormMap ν)) :=
  (net.isNormInducing_associatedNormMap_of_isInverseZMatrix hpoly hInv).convex_sinrRegion

/-- **Corollary 2, convexity of `rateRegion` (`cor.withpc`, `scheduling.tex:656`)**. -/
theorem AffineUplinkNetwork.convex_rateRegion_of_isInverseZMatrix
    [NeZero N] [NeZero K] (net : AffineUplinkNetwork N)
    {ν : MonotoneNorm N} {a : Fin K → Fin N → ℝ} (hpoly : IsPolyhedralMonotoneNorm ν K a)
    (hInv : ∀ k : Fin K,
      (net.interferenceMatrix + Matrix.vecMulVec net.noiseVec (a k)).IsInverseZMatrix) :
    Convex ℝ (rateRegion (net.toUplinkNetwork.associatedNormMap ν)) :=
  (net.isNormInducing_associatedNormMap_of_isInverseZMatrix hpoly hInv).convex_rateRegion

/-- **Corollary 2, convexity of `closure (sinrRegion ...)` (`cor.withpc`, `eq.csp`)**. -/
theorem AffineUplinkNetwork.convex_closure_sinrRegion_of_isInverseZMatrix
    [NeZero N] [NeZero K] (net : AffineUplinkNetwork N)
    {ν : MonotoneNorm N} {a : Fin K → Fin N → ℝ} (hpoly : IsPolyhedralMonotoneNorm ν K a)
    (hInv : ∀ k : Fin K,
      (net.interferenceMatrix + Matrix.vecMulVec net.noiseVec (a k)).IsInverseZMatrix) :
    Convex ℝ (closure (sinrRegion (net.toUplinkNetwork.associatedNormMap ν))) :=
  (net.isNormInducing_associatedNormMap_of_isInverseZMatrix hpoly hInv).convex_closure_sinrRegion

/-- **Corollary 2, convexity of `closure (rateRegion ...)` (`cor.withpc`, `eq.brp`)**. -/
theorem AffineUplinkNetwork.convex_closure_rateRegion_of_isInverseZMatrix
    [NeZero N] [NeZero K] (net : AffineUplinkNetwork N)
    {ν : MonotoneNorm N} {a : Fin K → Fin N → ℝ} (hpoly : IsPolyhedralMonotoneNorm ν K a)
    (hInv : ∀ k : Fin K,
      (net.interferenceMatrix + Matrix.vecMulVec net.noiseVec (a k)).IsInverseZMatrix) :
    Convex ℝ (closure (rateRegion (net.toUplinkNetwork.associatedNormMap ν))) :=
  (net.isNormInducing_associatedNormMap_of_isInverseZMatrix hpoly hInv).convex_closure_rateRegion

/-- **Corollary 2 (`cor.withpc`, combined statement, `scheduling.tex:654–657`)**: under the
polyhedral rank-one inverse Z-matrix condition on `AffineUplinkNetwork N`, all four
power-constrained utility sets `sinrRegion`, `rateRegion`, `closure (sinrRegion ...)`, and
`closure (rateRegion ...)` are convex, and both closures are compact. -/
theorem AffineUplinkNetwork.convex_and_compact_regions_of_isInverseZMatrix
    [NeZero N] [NeZero K] (net : AffineUplinkNetwork N)
    {ν : MonotoneNorm N} {a : Fin K → Fin N → ℝ} (hpoly : IsPolyhedralMonotoneNorm ν K a)
    (hInv : ∀ k : Fin K,
      (net.interferenceMatrix + Matrix.vecMulVec net.noiseVec (a k)).IsInverseZMatrix) :
    Convex ℝ (sinrRegion (net.toUplinkNetwork.associatedNormMap ν)) ∧
      Convex ℝ (rateRegion (net.toUplinkNetwork.associatedNormMap ν)) ∧
      Convex ℝ (closure (sinrRegion (net.toUplinkNetwork.associatedNormMap ν))) ∧
      Convex ℝ (closure (rateRegion (net.toUplinkNetwork.associatedNormMap ν))) ∧
      IsCompact (closure (sinrRegion (net.toUplinkNetwork.associatedNormMap ν))) ∧
      IsCompact (closure (rateRegion (net.toUplinkNetwork.associatedNormMap ν))) := by
  have hNI := net.isNormInducing_associatedNormMap_of_isInverseZMatrix hpoly hInv
  exact ⟨hNI.convex_sinrRegion, hNI.convex_rateRegion, hNI.convex_closure_sinrRegion,
    hNI.convex_closure_rateRegion, hNI.isCompact_closure_sinrRegion,
    hNI.isCompact_closure_rateRegion⟩

private lemma AffineUplinkNetwork.interferenceMap_apply_on_posOrthant (net : AffineUplinkNetwork N)
    {p : Fin N → ℝ} (hp : p ∈ posOrthant N) (i : Fin N) :
    (net.interferenceMatrix *ᵥ p + net.noiseVec) i =
      (net.signalGain i)⁻¹ * ((net.crossCouplingᵀ *ᵥ p) i + net.noisePower i) := by
  have hp_ort := posOrthant_subset_orthant N hp
  have hpi : 0 < p i := pos_at hp i
  have hbi : 0 < net.signalGain i := pos_at net.signalGain_mem_posOrthant i
  have hD₁ : 0 < (net.interferenceMatrix *ᵥ p + net.noiseVec) i := by
    rw [← net.interferenceMap_eq p, UplinkNetwork.interferenceMap_apply]
    exact net.toUplinkNetwork.interferenceCoord_pos hp_ort i
  have hD₂ : 0 < (net.crossCouplingᵀ *ᵥ p) i + net.noisePower i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (net.crossCoupling_nonneg k i) (pos_at hp k).le)
      (pos_at net.noisePower_mem_posOrthant i)
  have heq : p i / (net.interferenceMatrix *ᵥ p + net.noiseVec) i =
      net.signalGain i * p i / ((net.crossCouplingᵀ *ᵥ p) i + net.noisePower i) := by
    rw [← net.interferenceMap_eq p, UplinkNetwork.interferenceMap_apply,
      ← net.toUplinkNetwork.uplinkSINR_eq_div_interferenceCoord hp_ort i, net.uplinkSINR_eq p i]
  have hcross : p i * ((net.crossCouplingᵀ *ᵥ p) i + net.noisePower i) =
      p i * (net.signalGain i * (net.interferenceMatrix *ᵥ p + net.noiseVec) i) := by
    linarith [(div_eq_div_iff hD₁.ne' hD₂.ne').mp heq]
  have hmul := mul_left_cancel₀ hpi.ne' hcross
  exact (eq_inv_mul_iff_mul_eq₀ hbi.ne').mpr hmul.symm

/-- Entrywise evaluation of `AffineUplinkNetwork.interferenceMatrix` (`scheduling.tex:542`). -/
@[simp]
theorem AffineUplinkNetwork.interferenceMatrix_apply (net : AffineUplinkNetwork N) (i j : Fin N) :
    net.interferenceMatrix i j = (net.signalGain i)⁻¹ * net.crossCoupling j i := by
  let e : Fin N → ℝ := fun _ ↦ 1
  have he_pos : e ∈ posOrthant N := ones_pos N
  have hej_pos : e + Pi.single j 1 ∈ posOrthant N := mk_pos fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp [e]
    · simp [e, hkj]
  have h1 := net.interferenceMap_apply_on_posOrthant he_pos i
  have h2 := net.interferenceMap_apply_on_posOrthant hej_pos i
  have hdiff : (net.interferenceMatrix *ᵥ (e + Pi.single j 1) + net.noiseVec) i -
      (net.interferenceMatrix *ᵥ e + net.noiseVec) i = net.interferenceMatrix i j := by
    rw [Matrix.mulVec_add, Matrix.mulVec_single_one]
    simp
  rw [← hdiff, h2, h1, Matrix.mulVec_add, Matrix.mulVec_single_one]
  simp only [Pi.add_apply, Matrix.col_apply, Matrix.transpose_apply]
  ring

/-- Coordinate evaluation of `AffineUplinkNetwork.noiseVec` (`scheduling.tex:542`). -/
@[simp]
theorem AffineUplinkNetwork.noiseVec_apply (net : AffineUplinkNetwork N) (i : Fin N) :
    net.noiseVec i = (net.signalGain i)⁻¹ * net.noisePower i := by
  let e : Fin N → ℝ := fun _ ↦ 1
  have he_pos : e ∈ posOrthant N := ones_pos N
  have h2e_pos : (2 : ℝ) • e ∈ posOrthant N := smul_posOrthant two_pos he_pos
  have h1 := net.interferenceMap_apply_on_posOrthant he_pos i
  have h2 := net.interferenceMap_apply_on_posOrthant h2e_pos i
  have hu : 2 * (net.interferenceMatrix *ᵥ e + net.noiseVec) i -
      (net.interferenceMatrix *ᵥ ((2 : ℝ) • e) + net.noiseVec) i = net.noiseVec i := by
    rw [Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [← hu, h1, h2, Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Weighted $\ell_\infty$ monotone norm `x ↦ max_k (w k * |x k|)` for positive weights
`w ∈ posOrthant N`, modeling per-user power constraints `p k ≤ (w k)⁻¹` (`scheduling.tex:659`). -/
def weightedLinftyNorm [NeZero N] {w : Fin N → ℝ} (hw : w ∈ posOrthant N) : MonotoneNorm N where
  toFun x := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin N ↦ w k * |x k|)
  nonneg' x :=
    (mul_nonneg (pos_at hw ⟨0, NeZero.pos N⟩).le (abs_nonneg _)).trans
      (Finset.le_sup' (fun k : Fin N ↦ w k * |x k|) (Finset.mem_univ _))
  add_le' x y :=
    (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun k _ ↦ by
      calc w k * |x k + y k|
          ≤ w k * |x k| + w k * |y k| := by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (pos_at hw k).le
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦ w j * |x j|) +
            Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦ w j * |y j|) :=
            add_le_add
              (Finset.le_sup' (fun j : Fin N ↦ w j * |x j|) (Finset.mem_univ k))
              (Finset.le_sup' (fun j : Fin N ↦ w j * |y j|) (Finset.mem_univ k))
  smul' c x := by
    apply le_antisymm
    · refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun k _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      calc w k * (|c| * |x k|) = |c| * (w k * |x k|) := by ring
        _ ≤ |c| * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦ w j * |x j|) :=
          mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun j : Fin N ↦ w j * |x j|) (Finset.mem_univ k)) (abs_nonneg c)
    · obtain ⟨k₀, _, hk₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin N ↦ w j * |x j|)
      rw [hk₀]
      refine le_trans ?_
        (Finset.le_sup' (fun j : Fin N ↦ w j * |(c • x) j|) (Finset.mem_univ k₀))
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact le_of_eq (by ring)
  eq_zero_of_map_eq_zero' x hx := by
    ext k
    have hk : w k * |x k| ≤ 0 :=
      (Finset.le_sup' (fun j : Fin N ↦ w j * |x j|) (Finset.mem_univ k)).trans_eq hx
    have hk0 : w k * |x k| = 0 :=
      le_antisymm hk (mul_nonneg (pos_at hw k).le (abs_nonneg _))
    exact abs_eq_zero.mp ((mul_eq_zero.mp hk0).resolve_left (pos_at hw k).ne')
  mono' x y hx hy hxy :=
    (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun k _ ↦ by
      refine le_trans ?_ (Finset.le_sup' (fun j : Fin N ↦ w j * |y j|) (Finset.mem_univ k))
      rw [abs_of_nonneg (ort_at hx k), abs_of_nonneg (ort_at hy k)]
      exact mul_le_mul_of_nonneg_left (hxy k) (pos_at hw k).le

/-- Evaluation of `weightedLinftyNorm`. -/
@[simp]
theorem weightedLinftyNorm_apply [NeZero N] {w : Fin N → ℝ} (hw : w ∈ posOrthant N)
    (x : Fin N → ℝ) :
    weightedLinftyNorm hw x =
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin N ↦ w k * |x k|) := by rfl

/-- `weightedLinftyNorm hw` is a polyhedral monotone norm represented by `K = N` scaled standard
basis vectors `a k = Pi.single k (w k)` (`scheduling.tex:659`). -/
theorem isPolyhedralMonotoneNorm_weightedLinftyNorm [NeZero N] {w : Fin N → ℝ}
    (hw : w ∈ posOrthant N) :
    IsPolyhedralMonotoneNorm (weightedLinftyNorm hw) N (fun k ↦ Pi.single k (w k)) := by
  refine isPolyhedralMonotoneNorm_iff.mpr
    ⟨NeZero.pos N, fun k ↦ ⟨mk_ort fun i ↦ ?_, ?_⟩, fun x ↦ ?_⟩
  · by_cases hik : i = k
    · subst hik; simp [(pos_at hw i).le]
    · simp [hik]
  · intro h0
    have hk := congrFun h0 k
    simp [(pos_at hw k).ne'] at hk
  · rw [weightedLinftyNorm_apply]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦ ?_
    simp only [dotProduct, absVec_apply]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
      (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]

/-- **Remark 5 (`remark.simplicity`, `scheduling.tex:659–660`)**: for the strong cross-interference
matrix `M = ![![2, 10], ![1 / 10, 1]]` (`M 0 1 = 10`) and *every* noise vector `u ∈ posOrthant 2`,
there exists a positive threshold `α_max > 0` such that for all `0 < α ≤ α_max` (equivalently, all
per-user power budgets `p_max = α⁻¹ ≥ α_max⁻¹`), the scaled basis vectors `a k = Pi.single k α`
satisfy `∀ k : Fin 2, (M + Matrix.vecMulVec u (a k)).IsInverseZMatrix`, and the resulting per-user
power-constrained SINR and achievable-rate regions (and their closures) are all convex. -/
theorem exists_pos_threshold_strongInterference_isInverseZMatrix {u : Fin 2 → ℝ}
    (hu : u ∈ posOrthant 2) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 10], ![1 / 10, 1]]
    ∃ α_max : ℝ, 0 < α_max ∧ ∀ α : ℝ, ∀ hα : 0 < α, α ≤ α_max →
      let a : Fin 2 → Fin 2 → ℝ := fun k ↦ Pi.single k α
      let ν : MonotoneNorm 2 := weightedLinftyNorm (mem_posOrthant_iff.mpr fun _ ↦ hα)
      IsPolyhedralMonotoneNorm ν 2 a ∧
        (∀ k : Fin 2, (M + Matrix.vecMulVec u (a k)).IsInverseZMatrix) ∧
        IsNormInducing (fun p ↦ M *ᵥ p + ν p • u) ∧
        Convex ℝ (sinrRegion (fun p ↦ M *ᵥ p + ν p • u)) ∧
        Convex ℝ (rateRegion (fun p ↦ M *ᵥ p + ν p • u)) ∧
        Convex ℝ (closure (sinrRegion (fun p ↦ M *ᵥ p + ν p • u))) ∧
        Convex ℝ (closure (rateRegion (fun p ↦ M *ᵥ p + ν p • u))) := by
  intro M
  have hu0 : 0 < u 0 := pos_at hu 0
  have hu1 : 0 < u 1 := pos_at hu 1
  have hM_nn : ∀ i j : Fin 2, 0 ≤ M i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [M]
  let α_max : ℝ := min (1 / (20 * u 1)) (5 / u 0)
  have hα_max_pos : 0 < α_max :=
    lt_min (div_pos zero_lt_one (by positivity)) (div_pos (by norm_num) hu0)
  refine ⟨α_max, hα_max_pos, fun α hα hα_le ↦ ?_⟩
  intro a ν
  have hpoly : IsPolyhedralMonotoneNorm ν 2 a :=
    isPolyhedralMonotoneNorm_weightedLinftyNorm (mem_posOrthant_iff.mpr fun _ ↦ hα)
  have hInv : ∀ k : Fin 2, (M + Matrix.vecMulVec u (a k)).IsInverseZMatrix := fun k ↦ by
    have hnn : (M + Matrix.vecMulVec u (a k)).IsEntrywiseNonneg := fun i j ↦ by
      have hak_nn : 0 ≤ a k j := by
        by_cases hjk : j = k
        · subst hjk; simp [a, hα.le]
        · simp [a, hjk]
      exact add_nonneg (hM_nn i j) (mul_nonneg (pos_at hu i).le hak_nn)
    rw [Matrix.isInverseZMatrix_finTwo_iff_det_pos hnn, Matrix.det_fin_two]
    have hk01 : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk01 with rfl | rfl
    · have hle1 : α ≤ 1 / (20 * u 1) := hα_le.trans (min_le_left _ _)
      have hmul1 : 20 * u 1 * α ≤ 1 := by
        have h := mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ 20 * u 1)
        rwa [mul_one_div_cancel (by positivity : (20 : ℝ) * u 1 ≠ 0)] at h
      have hdet : (M + Matrix.vecMulVec u (a 0)) 0 0 * (M + Matrix.vecMulVec u (a 0)) 1 1 -
          (M + Matrix.vecMulVec u (a 0)) 0 1 * (M + Matrix.vecMulVec u (a 0)) 1 0 =
          1 + u 0 * α - 10 * (u 1 * α) := by
        simp [M, a, Matrix.vecMulVec_apply]
        ring
      rw [hdet]
      nlinarith
    · have hle0 : α ≤ 5 / u 0 := hα_le.trans (min_le_right _ _)
      have hmul0 : u 0 * α ≤ 5 := by
        have h := mul_le_mul_of_nonneg_left hle0 hu0.le
        rwa [mul_div_cancel₀ _ hu0.ne'] at h
      have hdet : (M + Matrix.vecMulVec u (a 1)) 0 0 * (M + Matrix.vecMulVec u (a 1)) 1 1 -
          (M + Matrix.vecMulVec u (a 1)) 0 1 * (M + Matrix.vecMulVec u (a 1)) 1 0 =
          1 + 2 * (u 1 * α) - (1 / 10) * (u 0 * α) := by
        simp [M, a, Matrix.vecMulVec_apply]
        ring
      rw [hdet]
      nlinarith
  have hNI : IsNormInducing (fun p ↦ M *ᵥ p + ν p • u) :=
    isNormInducing_affine_polyhedral hM_nn hu hpoly hInv
  exact ⟨hpoly, hInv, hNI, hNI.convex_sinrRegion, hNI.convex_rateRegion,
    hNI.convex_closure_sinrRegion, hNI.convex_closure_rateRegion⟩

/-- Concrete `2`-user `AffineUplinkNetwork` in the strong cross-interference, high-SNR regime of
Remark 5 (`remark.simplicity`, `net.interferenceMatrix = ![![2, 10], ![1 / 10, 1]]`, `p_max = 20`),
certifying joint non-vacuity of Corollary 2 (`cor.withpc`) and Proposition 6
(`proposition.norm_inducing_G`). -/
theorem exists_affineUplinkNetwork_strongInterference_convex_regions :
    ∃ (net : AffineUplinkNetwork 2) (ν : MonotoneNorm 2) (a : Fin 2 → Fin 2 → ℝ),
      net.interferenceMatrix = Matrix.of ![![(2 : ℝ), 10], ![1 / 10, 1]] ∧
      IsPolyhedralMonotoneNorm ν 2 a ∧
      (∀ k : Fin 2,
        (net.interferenceMatrix + Matrix.vecMulVec net.noiseVec (a k)).IsInverseZMatrix) ∧
      (sinrRegion (net.toUplinkNetwork.associatedNormMap ν)).Nonempty ∧
      (rateRegion (net.toUplinkNetwork.associatedNormMap ν)).Nonempty ∧
      Convex ℝ (sinrRegion (net.toUplinkNetwork.associatedNormMap ν)) ∧
      Convex ℝ (rateRegion (net.toUplinkNetwork.associatedNormMap ν)) ∧
      IsCompact (closure (rateRegion (net.toUplinkNetwork.associatedNormMap ν))) ∧
      Convex ℝ (closure (rateRegion (net.toUplinkNetwork.associatedNormMap ν))) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 10], ![1 / 10, 1]]
  let net : AffineUplinkNetwork 2 :=
    { signalGain := ![1, 1]
      signalGain_mem_posOrthant := mk_pos fun i ↦ by fin_cases i <;> norm_num
      crossCoupling := Mᵀ
      crossCoupling_nonneg := fun i j ↦ by
        fin_cases i <;> fin_cases j <;> norm_num [M, Matrix.transpose_apply]
      noisePower := ![1, 1]
      noisePower_mem_posOrthant := mk_pos fun i ↦ by fin_cases i <;> norm_num }
  have hM_eq : net.interferenceMatrix = M := by
    ext i j
    rw [AffineUplinkNetwork.interferenceMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [net, M]
  obtain ⟨α_max, hα_max_pos, hrem⟩ :=
    exists_pos_threshold_strongInterference_isInverseZMatrix net.noiseVec_mem_posOrthant
  let ν : MonotoneNorm 2 := weightedLinftyNorm (mem_posOrthant_iff.mpr fun _ ↦ hα_max_pos)
  let a : Fin 2 → Fin 2 → ℝ := fun k ↦ Pi.single k α_max
  obtain ⟨hpoly, hInvM, _⟩ := hrem α_max hα_max_pos le_rfl
  have hInv : ∀ k : Fin 2,
      (net.interferenceMatrix + Matrix.vecMulVec net.noiseVec (a k)).IsInverseZMatrix :=
    fun k ↦ hM_eq ▸ hInvM k
  have hPair := net.isNormCoupledPair ν
  have hcc := net.convex_and_compact_regions_of_isInverseZMatrix hpoly hInv
  exact ⟨net, ν, a, hM_eq, hpoly, hInv, hPair.nonempty_sinrRegion, hPair.nonempty_rateRegion,
    hcc.1, hcc.2.1, hcc.2.2.2.2.2, hcc.2.2.2.1⟩

end Corollary2AndRemark3

attribute [nolint defsWithUnderscore]
  sinrRegion rateRegion weightedLinftyNorm

end Papers.arxiv_2507_23707
