module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sihong Shao, Chuan Yang, Xinyang Ye,
   "Conductance Estimation in Digraphs: Submodular Transformation, Lovász Extension, and
   Dinkelbach Iteration", arXiv:2506.23131v1, https://arxiv.org/abs/2506.23131v1, DOI:
   https://doi.org/10.1137/25m1772393. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import PaperLib.Optimization.NonlinearProgramming.Dinkelbach
public import Papers.arxiv_2506_23131.ContinuousFormulation

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Two-Step Dinkelbach Iteration for Digraph Conductance

Compact `ℓ^p` sphere domain `Ω_p^1 ∪ Ω_p^2`, exact equivalence of the restricted fractional
conductance minimum with `minDirConductance`, and global convergence of the two-step Directed
Simple Iterative (DSI) Dinkelbach algorithm in Sihong Shao, Chuan Yang, and Xinyang Ye,
*Conductance Estimation in Digraphs: Submodular Transformation, Lovász Extension, and Dinkelbach
Iteration* (`arXiv:2506.23131v1`, `article.tex`, Section 3), built
in `namespace Papers.arxiv_2506_23131` on top of
`PaperLib.Optimization.NonlinearProgramming.Dinkelbach` and
`Papers.arxiv_2506_23131.ContinuousFormulation`.

## Main declarations

- **`ℓ^p` unit sphere on `V → ℝ`**: `lpUnitSphere`, `lpUnitSphere_def`, `mem_lpUnitSphere_iff`,
  `zero_notMem_lpUnitSphere`, `ne_zero_of_mem_lpUnitSphere`, `neg_mem_lpUnitSphere_iff`,
  `norm_toLp_one`, `mem_lpUnitSphere_one_iff`, `norm_toLp_top`, `mem_lpUnitSphere_top_iff`,
  `norm_le_norm_toLp`, `norm_le_one_of_mem_lpUnitSphere`, `norm_pos_of_mem_lpUnitSphere`,
  `norm_toLp_pos_of_ne_zero`, `inv_norm_toLp_smul_mem_lpUnitSphere`, `lpUnitSphere_nonempty`,
  `isClosed_lpUnitSphere`, `isCompact_lpUnitSphere`.
- **Two-step Dinkelbach domain `Ω_p^1 ∪ Ω_p^2`**: `dinkelbachOmega1`, `dinkelbachOmega2`,
  `dinkelbachDomain`, `mem_dinkelbachOmega2_iff_exists_eq_zero`,
  `dinkelbachDomain_subset_lpUnitSphere`, `isClosed_dinkelbachOmega1`,
  `isClosed_dinkelbachOmega2`, `isClosed_dinkelbachDomain`, `isCompact_dinkelbachOmega1`,
  `isCompact_dinkelbachOmega2`, `isCompact_dinkelbachDomain`,
  `isNonconstantVec_of_mem_dinkelbachOmega1`, `isNonconstantVec_of_mem_dinkelbachOmega2`,
  `isNonconstantVec_of_mem_dinkelbachDomain`, `inv_norm_toLp_smul_signedInd_mem_dinkelbachOmega1`,
  `inv_norm_toLp_smul_signedInd_mem_dinkelbachDomain`,
  `inv_norm_toLp_smul_indVec_mem_dinkelbachOmega2`,
  `inv_norm_toLp_smul_indVec_mem_dinkelbachDomain`, `dinkelbachDomain_nonempty`,
  `isLeast_dsiRatio_dinkelbachDomain`, `sInf_dsiRatio_dinkelbachDomain_eq_minDirConductance`.
- **Two-step Dinkelbach iteration and global convergence**: `IsTwoStepDinkelbachSeq`,
  `IsTwoStepDinkelbachSeq.mem_succ`, `IsTwoStepDinkelbachSeq.isMinOn_succ`,
  `IsTwoStepDinkelbachSeq.ratio_succ`, `IsTwoStepDinkelbachSeq.isNonconstantVec_succ`,
  `IsTwoStepDinkelbachSeq.isDinkelbachSeq`, `exists_isTwoStepDinkelbachSeq`,
  `tendsto_minDirConductance_of_isTwoStepDinkelbachSeq`,
  `antitone_and_tendsto_of_isTwoStepDinkelbachSeq_of_le`,
  `antitone_and_tendsto_of_isTwoStepDinkelbachSeq`.
- **Concrete `Fin 2` witnesses**: `exists_active_isTwoStepDinkelbachSeq_singleArc2`,
  `exists_exact_init_isTwoStepDinkelbachSeq_singleArc2`, `not_isTwoStepDinkelbachSeq_singleArc2`.

## Source correspondence

- `article.tex`:
  - Section 3, line 546 (`Ω_p^1`, `Ω_p^2`): Sections 1–2 below.
  - Section 3, eq. (3.2):
    `IsTwoStepDinkelbachSeq` and `exists_isTwoStepDinkelbachSeq`.
  - Section 3, Theorem 3.1 (`\label{them:convergence}`, lines 564–596):
    `tendsto_minDirConductance_of_isTwoStepDinkelbachSeq`,
    `antitone_and_tendsto_of_isTwoStepDinkelbachSeq_of_le`, and
    `antitone_and_tendsto_of_isTwoStepDinkelbachSeq`.

## Formalization Notes

None.
-/

public section

open Filter Set Matrix Optimization
open scoped BigOperators Topology

namespace Papers.arxiv_2506_23131

/-! ### 1. The `ℓ^p` unit sphere on `V → ℝ` -/

section LpUnitSphere

section AnyExponent

/-- Unit `ℓ^p` sphere `{x : V → ℝ | ‖WithLp.toLp p x‖ = 1}` on a finite vertex set `V`. -/
def lpUnitSphere (p : ENNReal) (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {x | ‖WithLp.toLp p x‖ = 1}

theorem lpUnitSphere_def (p : ENNReal) (V : Type*) [Fintype V] :
    lpUnitSphere p V = {x | ‖WithLp.toLp p x‖ = 1} := by rfl

variable {p : ENNReal} {V : Type*} [Fintype V]

@[simp, grind =] theorem mem_lpUnitSphere_iff {x : V → ℝ} :
    x ∈ lpUnitSphere p V ↔ ‖WithLp.toLp p x‖ = 1 := by rfl

private lemma norm_toLp_zero (p : ENNReal) : ‖WithLp.toLp p (0 : V → ℝ)‖ = 0 := by
  rcases p.trichotomy with rfl | rfl | hp
  · simp [PiLp.norm_eq_card]
  · simp
  · simp [PiLp.norm_eq_sum hp, Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

private lemma norm_toLp_neg (p : ENNReal) (x : V → ℝ) :
    ‖WithLp.toLp p (-x)‖ = ‖WithLp.toLp p x‖ := by
  rcases p.trichotomy with rfl | rfl | hp
  · simp [PiLp.norm_eq_card]
  · simp
  · simp [PiLp.norm_eq_sum hp]

/-- The zero vector never belongs to `lpUnitSphere p V`. -/
theorem zero_notMem_lpUnitSphere : (0 : V → ℝ) ∉ lpUnitSphere p V := by
  rw [mem_lpUnitSphere_iff, norm_toLp_zero]; exact zero_ne_one

/-- Every vector in `lpUnitSphere p V` is nonzero. -/
theorem ne_zero_of_mem_lpUnitSphere {x : V → ℝ} (hx : x ∈ lpUnitSphere p V) : x ≠ 0 :=
  fun h0 ↦ zero_notMem_lpUnitSphere (h0 ▸ hx)

/-- Every vector in `lpUnitSphere p V` has strictly positive `ℓ^∞` norm. -/
theorem norm_pos_of_mem_lpUnitSphere {x : V → ℝ} (hx : x ∈ lpUnitSphere p V) : 0 < ‖x‖ :=
  norm_pos_iff.mpr (ne_zero_of_mem_lpUnitSphere hx)

/-- Antipodal symmetry of `lpUnitSphere p V`. -/
theorem neg_mem_lpUnitSphere_iff {x : V → ℝ} :
    -x ∈ lpUnitSphere p V ↔ x ∈ lpUnitSphere p V := by
  rw [mem_lpUnitSphere_iff, mem_lpUnitSphere_iff, norm_toLp_neg]

/-- Coordinatewise `ℓ^1` norm formula `‖WithLp.toLp 1 x‖ = ∑ i, |x i|`. -/
theorem norm_toLp_one (x : V → ℝ) : ‖WithLp.toLp 1 x‖ = ∑ i, |x i| := by
  simpa only [PiLp.toLp_apply, Real.norm_eq_abs] using PiLp.norm_eq_of_L1 (WithLp.toLp 1 x)

/-- Membership in `lpUnitSphere 1 V` is equivalent to `∑ i, |x i| = 1`. -/
theorem mem_lpUnitSphere_one_iff {x : V → ℝ} : x ∈ lpUnitSphere 1 V ↔ ∑ i, |x i| = 1 := by
  rw [mem_lpUnitSphere_iff, norm_toLp_one]

/-- Identification of `‖WithLp.toLp ⊤ x‖` with the ambient sup-norm `‖x‖`. -/
theorem norm_toLp_top (x : V → ℝ) : ‖WithLp.toLp ⊤ x‖ = ‖x‖ := PiLp.norm_toLp x

/-- Membership in `lpUnitSphere ⊤ V` is equivalent to `‖x‖ = 1`. -/
theorem mem_lpUnitSphere_top_iff {x : V → ℝ} : x ∈ lpUnitSphere ⊤ V ↔ ‖x‖ = 1 := by
  rw [mem_lpUnitSphere_iff, norm_toLp_top]

end AnyExponent

section NormedExponent
variable {p : ENNReal} {V : Type*} [Fintype V] [Fact (1 ≤ p)]

/-- For `1 ≤ p`, the sup-norm `‖x‖` on `V → ℝ` is bounded above by `‖WithLp.toLp p x‖`. -/
theorem norm_le_norm_toLp (x : V → ℝ) : ‖x‖ ≤ ‖WithLp.toLp p x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.toLp p x))).mpr fun i ↦
    PiLp.norm_apply_le (WithLp.toLp p x) i

/-- Every vector in `lpUnitSphere p V` (`1 ≤ p`) has sup-norm `‖x‖ ≤ 1`. -/
theorem norm_le_one_of_mem_lpUnitSphere {x : V → ℝ} (hx : x ∈ lpUnitSphere p V) : ‖x‖ ≤ 1 :=
  (norm_le_norm_toLp x).trans_eq (mem_lpUnitSphere_iff.mp hx)

/-- For `1 ≤ p`, every nonzero vector `x : V → ℝ` has strictly positive `ℓ^p` norm. -/
theorem norm_toLp_pos_of_ne_zero {x : V → ℝ} (hx : x ≠ 0) : 0 < ‖WithLp.toLp p x‖ :=
  (norm_pos_iff.mpr hx).trans_le (norm_le_norm_toLp x)

/-- Radial projection `(‖WithLp.toLp p x‖)⁻¹ • x` maps any nonzero `x : V → ℝ` into
`lpUnitSphere p V`. -/
theorem inv_norm_toLp_smul_mem_lpUnitSphere {x : V → ℝ} (hx : x ≠ 0) :
    (‖WithLp.toLp p x‖)⁻¹ • x ∈ lpUnitSphere p V := by
  have hpos : 0 < ‖WithLp.toLp p x‖ := norm_toLp_pos_of_ne_zero hx
  rw [mem_lpUnitSphere_iff, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- On any nonempty finite vertex set `V` with `1 ≤ p`, `lpUnitSphere p V` is nonempty. -/
theorem lpUnitSphere_nonempty [Nonempty V] : (lpUnitSphere p V).Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hne : (fun _ : V ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 v)
  exact ⟨_, inv_norm_toLp_smul_mem_lpUnitSphere hne⟩

/-- Closedness of `lpUnitSphere p V` in `V → ℝ` for `1 ≤ p`. -/
theorem isClosed_lpUnitSphere : IsClosed (lpUnitSphere p V) := by
  exact isClosed_singleton.preimage (continuous_norm.comp (PiLp.continuous_toLp p fun _ : V ↦ ℝ))

/-- Compactness of `lpUnitSphere p V` in `V → ℝ` for `1 ≤ p`. -/
theorem isCompact_lpUnitSphere : IsCompact (lpUnitSphere p V) := by
  let e := PiLp.continuousLinearEquiv p ℝ (fun _ : V ↦ ℝ)
  have hfin : FiniteDimensional ℝ (PiLp p fun _ : V ↦ ℝ) := Module.Finite.equiv e.toLinearEquiv.symm
  have himg : e '' Metric.sphere (0 : PiLp p fun _ : V ↦ ℝ) 1 = lpUnitSphere p V := by
    ext x
    refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨WithLp.toLp p x, ?_, rfl⟩⟩
    · subst hxy
      simpa only [e, PiLp.coe_continuousLinearEquiv, WithLp.toLp_ofLp, mem_lpUnitSphere_iff,
        Metric.mem_sphere, dist_zero_right] using hy
    · simpa only [Metric.mem_sphere, dist_zero_right] using mem_lpUnitSphere_iff.mp hx
  rw [← himg]
  exact (isCompact_sphere (0 : PiLp p fun _ : V ↦ ℝ) 1).image e.continuous

end NormedExponent

end LpUnitSphere

/-! ### 2. Two-step Dinkelbach domain `Ω_p^1 ∪ Ω_p^2` -/

section DinkelbachDomain

section NonemptyVertexSet

/-- First branch `Ω_p^1 = {x : V → ℝ | max_i x_i + min_i x_i = 0 ∧ ‖x‖_p = 1}` of the two-step
Dinkelbach feasible domain. -/
def dinkelbachOmega1 (p : ENNReal) (V : Type*) [Fintype V] [Nonempty V] : Set (V → ℝ) :=
  {x | Finset.univ.sup' Finset.univ_nonempty x + Finset.univ.inf' Finset.univ_nonempty x = 0 ∧
    x ∈ lpUnitSphere p V}

/-- Second branch `Ω_p^2 = {x : V → ℝ | min_i |x_i| = 0 ∧ ‖x‖_p = 1}` of the two-step Dinkelbach
feasible domain. -/
def dinkelbachOmega2 (p : ENNReal) (V : Type*) [Fintype V] [Nonempty V] : Set (V → ℝ) :=
  {x | Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |x i|) = 0 ∧ x ∈ lpUnitSphere p V}

/-- Combined two-step Dinkelbach feasible domain `Ω_p^1 ∪ Ω_p^2`. -/
def dinkelbachDomain (p : ENNReal) (V : Type*) [Fintype V] [Nonempty V] : Set (V → ℝ) :=
  dinkelbachOmega1 p V ∪ dinkelbachOmega2 p V

theorem dinkelbachOmega1_def (p : ENNReal) (V : Type*) [Fintype V] [Nonempty V] :
    dinkelbachOmega1 p V =
      {x | Finset.univ.sup' Finset.univ_nonempty x +
        Finset.univ.inf' Finset.univ_nonempty x = 0 ∧ x ∈ lpUnitSphere p V} := by rfl
theorem dinkelbachOmega2_def (p : ENNReal) (V : Type*) [Fintype V] [Nonempty V] :
    dinkelbachOmega2 p V =
      {x | Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |x i|) = 0 ∧
        x ∈ lpUnitSphere p V} := by rfl
theorem dinkelbachDomain_def (p : ENNReal) (V : Type*) [Fintype V] [Nonempty V] :
    dinkelbachDomain p V = dinkelbachOmega1 p V ∪ dinkelbachOmega2 p V := by rfl

variable {p : ENNReal} {V : Type*} [Fintype V] [Nonempty V]

@[simp, grind =] theorem mem_dinkelbachOmega1_iff {x : V → ℝ} :
    x ∈ dinkelbachOmega1 p V ↔
      Finset.univ.sup' Finset.univ_nonempty x + Finset.univ.inf' Finset.univ_nonempty x = 0 ∧
        x ∈ lpUnitSphere p V := by rfl
@[simp, grind =] theorem mem_dinkelbachOmega2_iff {x : V → ℝ} :
    x ∈ dinkelbachOmega2 p V ↔
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |x i|) = 0 ∧ x ∈ lpUnitSphere p V := by
  rfl
@[simp, grind =] theorem mem_dinkelbachDomain_iff {x : V → ℝ} :
    x ∈ dinkelbachDomain p V ↔ x ∈ dinkelbachOmega1 p V ∨ x ∈ dinkelbachOmega2 p V := by rfl

/-- Membership in `dinkelbachOmega2 p V` is equivalent to lying on `lpUnitSphere p V` and having at
least one vanishing coordinate. -/
theorem mem_dinkelbachOmega2_iff_exists_eq_zero {x : V → ℝ} :
    x ∈ dinkelbachOmega2 p V ↔ (∃ i, x i = 0) ∧ x ∈ lpUnitSphere p V := by
  rw [mem_dinkelbachOmega2_iff]
  refine and_congr_left' ⟨fun hinf ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ |x j|)
    exact ⟨i, abs_eq_zero.mp (hi.symm.trans hinf)⟩
  · refine le_antisymm ?_ ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun j _ ↦ abs_nonneg _)
    exact (Finset.inf'_le (fun j ↦ |x j|) (Finset.mem_univ i)).trans_eq (by simp [hi])

/-- Every vector in `dinkelbachDomain p V` belongs to `lpUnitSphere p V`. -/
theorem dinkelbachDomain_subset_lpUnitSphere : dinkelbachDomain p V ⊆ lpUnitSphere p V := by
  rintro x (hx | hx) <;> exact hx.2

/-- Every vector in `dinkelbachOmega1 p V` is nonconstant. -/
theorem isNonconstantVec_of_mem_dinkelbachOmega1 {x : V → ℝ}
    (hx : x ∈ dinkelbachOmega1 p V) : IsNonconstantVec x := by
  by_contra hconst
  rw [not_isNonconstantVec_iff] at hconst
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hsup : Finset.univ.sup' Finset.univ_nonempty x = x i₀ :=
    le_antisymm (Finset.sup'_le Finset.univ_nonempty x fun i _ ↦ (hconst i i₀).le)
      (Finset.le_sup' x (Finset.mem_univ i₀))
  have hinf : Finset.univ.inf' Finset.univ_nonempty x = x i₀ :=
    le_antisymm (Finset.inf'_le x (Finset.mem_univ i₀))
      ((Finset.le_inf'_iff Finset.univ_nonempty x).mpr fun i _ ↦ (hconst i₀ i).le)
  have hsum : x i₀ + x i₀ = 0 := by have h := hx.1; rwa [hsup, hinf] at h
  have hi₀ : x i₀ = 0 := by linarith
  exact ne_zero_of_mem_lpUnitSphere hx.2 (funext fun i ↦ (hconst i i₀).trans hi₀)

/-- Every vector in `dinkelbachOmega2 p V` is nonconstant. -/
theorem isNonconstantVec_of_mem_dinkelbachOmega2 {x : V → ℝ}
    (hx : x ∈ dinkelbachOmega2 p V) : IsNonconstantVec x := by
  obtain ⟨⟨i, hi⟩, hsp⟩ := mem_dinkelbachOmega2_iff_exists_eq_zero.mp hx
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (ne_zero_of_mem_lpUnitSphere hsp)
  exact ⟨j, i, fun hji ↦ hj (hji.trans hi)⟩

/-- Every vector in `dinkelbachDomain p V` is nonconstant. -/
theorem isNonconstantVec_of_mem_dinkelbachDomain {x : V → ℝ}
    (hx : x ∈ dinkelbachDomain p V) : IsNonconstantVec x := by
  exact hx.elim isNonconstantVec_of_mem_dinkelbachOmega1 isNonconstantVec_of_mem_dinkelbachOmega2

end NonemptyVertexSet

section CompactDomain
variable {p : ENNReal} {V : Type*} [Fintype V] [Nonempty V] [Fact (1 ≤ p)]

/-- Closedness of `dinkelbachOmega1 p V` for `1 ≤ p`. -/
theorem isClosed_dinkelbachOmega1 : IsClosed (dinkelbachOmega1 p V) := by
  have hcont : Continuous fun x : V → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty x + Finset.univ.inf' Finset.univ_nonempty x :=
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ continuous_apply i).add
      (Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦ continuous_apply i)
  exact (isClosed_singleton.preimage hcont).inter isClosed_lpUnitSphere

/-- Closedness of `dinkelbachOmega2 p V` for `1 ≤ p`. -/
theorem isClosed_dinkelbachOmega2 : IsClosed (dinkelbachOmega2 p V) := by
  have hcont : Continuous fun x : V → ℝ ↦
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |x i|) :=
    Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
      continuous_abs.comp (continuous_apply i)
  exact (isClosed_singleton.preimage hcont).inter isClosed_lpUnitSphere

/-- Closedness of `dinkelbachDomain p V` for `1 ≤ p`. -/
theorem isClosed_dinkelbachDomain : IsClosed (dinkelbachDomain p V) := by
  exact isClosed_dinkelbachOmega1.union isClosed_dinkelbachOmega2

/-- Compactness of `dinkelbachOmega1 p V` for `1 ≤ p`. -/
theorem isCompact_dinkelbachOmega1 : IsCompact (dinkelbachOmega1 p V) := by
  exact isCompact_lpUnitSphere.of_isClosed_subset isClosed_dinkelbachOmega1 fun _ hx ↦ hx.2

/-- Compactness of `dinkelbachOmega2 p V` for `1 ≤ p`. -/
theorem isCompact_dinkelbachOmega2 : IsCompact (dinkelbachOmega2 p V) := by
  exact isCompact_lpUnitSphere.of_isClosed_subset isClosed_dinkelbachOmega2 fun _ hx ↦ hx.2

/-- Compactness of `dinkelbachDomain p V = Ω_p^1 ∪ Ω_p^2` for `1 ≤ p`. -/
theorem isCompact_dinkelbachDomain : IsCompact (dinkelbachDomain p V) := by
  exact isCompact_dinkelbachOmega1.union isCompact_dinkelbachOmega2

/-- For every proper bipartition `S ∈ properBipartitions V` (`1 ≤ p`), the `ℓ^p`-normalized signed
indicator `(‖WithLp.toLp p (signedInd S)‖)⁻¹ • signedInd S` belongs to `dinkelbachOmega1 p V`. -/
theorem inv_norm_toLp_smul_signedInd_mem_dinkelbachOmega1 {S : Finset V}
    (hS : S ∈ properBipartitions V) :
    (‖WithLp.toLp p (signedInd S)‖)⁻¹ • signedInd S ∈ dinkelbachOmega1 p V := by
  classical
  obtain ⟨⟨i, hi⟩, hSu⟩ := mem_properBipartitions_iff.mp hS
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra hall; push Not at hall; exact hSu (Finset.eq_univ_iff_forall.mpr hall)
  have hs_ne : signedInd S ≠ 0 := fun h0 ↦
    one_ne_zero ((signedInd_apply_of_mem hi).symm.trans (congrFun h0 i))
  set c : ℝ := (‖WithLp.toLp p (signedInd S)‖)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (norm_toLp_pos_of_ne_zero hs_ne)
  refine ⟨?_, inv_norm_toLp_smul_mem_lpUnitSphere hs_ne⟩
  have hsup : Finset.univ.sup' Finset.univ_nonempty (c • signedInd S) = c := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_)
      ((by simp [hi] : c = (c • signedInd S) i).trans_le
        (Finset.le_sup' (c • signedInd S) (Finset.mem_univ i)))
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hk : k ∈ S <;> simp only [hk, signedInd_apply, ↓reduceIte, mul_one, mul_neg] <;>
      linarith
  have hinf : Finset.univ.inf' Finset.univ_nonempty (c • signedInd S) = -c := by
    refine le_antisymm
      ((Finset.inf'_le (c • signedInd S) (Finset.mem_univ j)).trans_eq (by simp [hj]))
      ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun k _ ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hk : k ∈ S <;> simp only [hk, signedInd_apply, ↓reduceIte, mul_one, mul_neg] <;>
      linarith
  rw [hsup, hinf, add_neg_cancel]

/-- For every proper bipartition `S ∈ properBipartitions V` (`1 ≤ p`), the `ℓ^p`-normalized signed
indicator `(‖WithLp.toLp p (signedInd S)‖)⁻¹ • signedInd S` belongs to `dinkelbachDomain p V`. -/
theorem inv_norm_toLp_smul_signedInd_mem_dinkelbachDomain {S : Finset V}
    (hS : S ∈ properBipartitions V) :
    (‖WithLp.toLp p (signedInd S)‖)⁻¹ • signedInd S ∈ dinkelbachDomain p V := by
  exact Or.inl (inv_norm_toLp_smul_signedInd_mem_dinkelbachOmega1 hS)

/-- For every proper bipartition `S ∈ properBipartitions V` (`1 ≤ p`), the `ℓ^p`-normalized `{0, 1}`
indicator `(‖WithLp.toLp p (indVec S)‖)⁻¹ • indVec S` belongs to `dinkelbachOmega2 p V`. -/
theorem inv_norm_toLp_smul_indVec_mem_dinkelbachOmega2 {S : Finset V}
    (hS : S ∈ properBipartitions V) :
    (‖WithLp.toLp p (indVec S)‖)⁻¹ • indVec S ∈ dinkelbachOmega2 p V := by
  obtain ⟨⟨i, hi⟩, hSu⟩ := mem_properBipartitions_iff.mp hS
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra hall; push Not at hall; exact hSu (Finset.eq_univ_iff_forall.mpr hall)
  have hi_ne : indVec S ≠ 0 := fun h0 ↦
    one_ne_zero ((indVec_apply_of_mem hi).symm.trans (congrFun h0 i))
  rw [mem_dinkelbachOmega2_iff_exists_eq_zero]
  exact ⟨⟨j, by simp [indVec_apply_of_notMem hj]⟩, inv_norm_toLp_smul_mem_lpUnitSphere hi_ne⟩

/-- For every proper bipartition `S ∈ properBipartitions V` (`1 ≤ p`), the `ℓ^p`-normalized `{0, 1}`
indicator `(‖WithLp.toLp p (indVec S)‖)⁻¹ • indVec S` belongs to `dinkelbachDomain p V`. -/
theorem inv_norm_toLp_smul_indVec_mem_dinkelbachDomain {S : Finset V}
    (hS : S ∈ properBipartitions V) :
    (‖WithLp.toLp p (indVec S)‖)⁻¹ • indVec S ∈ dinkelbachDomain p V := by
  exact Or.inr (inv_norm_toLp_smul_indVec_mem_dinkelbachOmega2 hS)

end CompactDomain

section NontrivialDomain

/-- On any nontrivial finite vertex set `V` with `1 ≤ p`, `dinkelbachDomain p V` is nonempty. -/
theorem dinkelbachDomain_nonempty (p : ENNReal) (V : Type*) [Fintype V] [Nontrivial V]
    [Fact (1 ≤ p)] : (dinkelbachDomain p V).Nonempty := by
  obtain ⟨S, hS⟩ := properBipartitions_nonempty (V := V)
  exact ⟨_, inv_norm_toLp_smul_signedInd_mem_dinkelbachDomain hS⟩

variable {p : ENNReal} {V : Type*} [Fintype V] [Nontrivial V] [Fact (1 ≤ p)]

/-- Exact fractional minimum equivalence on `dinkelbachDomain p V`: for `1 ≤ p` and any nonnegative
weight matrix `W` with positive total degrees on a nontrivial finite vertex set `V`,
`minDirConductance W` is the least element of `dsiRatio W '' dinkelbachDomain p V`. -/
theorem isLeast_dsiRatio_dinkelbachDomain {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) :
    IsLeast (dsiRatio W '' dinkelbachDomain p V) (minDirConductance W) := by
  refine ⟨?_, fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸
    (isLeast_dsiRatio hW hpos).2 ⟨y, isNonconstantVec_of_mem_dinkelbachDomain hy, rfl⟩⟩
  obtain ⟨S, hS, _, hmin⟩ := exists_isLeast_dirConductance W
  obtain ⟨⟨i, hi⟩, _⟩ := mem_properBipartitions_iff.mp hS
  have hs_ne : signedInd S ≠ 0 := fun h0 ↦
    one_ne_zero ((signedInd_apply_of_mem hi).symm.trans (congrFun h0 i))
  have hc_ne : (‖WithLp.toLp p (signedInd S)‖)⁻¹ ≠ 0 :=
    inv_ne_zero (norm_toLp_pos_of_ne_zero (p := p) hs_ne).ne'
  refine ⟨(‖WithLp.toLp p (signedInd S)‖)⁻¹ • signedInd S,
    inv_norm_toLp_smul_signedInd_mem_dinkelbachDomain hS, ?_⟩
  rw [dsiRatio_smul W hc_ne, dsiRatio_signedInd hW S, hmin]

/-- The infimum of `dsiRatio W` over `dinkelbachDomain p V` (`1 ≤ p`) equals
`minDirConductance W`. -/
theorem sInf_dsiRatio_dinkelbachDomain_eq_minDirConductance {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) :
    sInf (dsiRatio W '' dinkelbachDomain p V) = minDirConductance W :=
  (isLeast_dsiRatio_dinkelbachDomain hW hpos).csInf_eq

end NontrivialDomain

end DinkelbachDomain

/-! ### 3. Two-step Dinkelbach iteration and Theorem 3.1 -/

section TwoStepDinkelbach

section SeqDefs
variable {V : Type*} [Fintype V] [Nonempty V]

/-- Predicate asserting that `(x, r)` is a two-step Dinkelbach DSI sequence for `W` on
`dinkelbachDomain p V`: at each step `k`, `x (k + 1) ∈ dinkelbachDomain p V` globally minimizes
`y ↦ ‖y‖ - dinkelbachQ W (r k) y` over `dinkelbachDomain p V`, and
`r (k + 1) = dsiRatio W (x (k + 1))`. -/
def IsTwoStepDinkelbachSeq (W : Matrix V V ℝ) (p : ENNReal) (x : ℕ → V → ℝ) (r : ℕ → ℝ) :
    Prop :=
  ∀ k, x (k + 1) ∈ dinkelbachDomain p V ∧
    IsMinOn (fun y ↦ ‖y‖ - dinkelbachQ W (r k) y) (dinkelbachDomain p V) (x (k + 1)) ∧
    r (k + 1) = dsiRatio W (x (k + 1))

theorem isTwoStepDinkelbachSeq_def (W : Matrix V V ℝ) (p : ENNReal) (x : ℕ → V → ℝ)
    (r : ℕ → ℝ) :
    IsTwoStepDinkelbachSeq W p x r =
      (∀ k, x (k + 1) ∈ dinkelbachDomain p V ∧
        IsMinOn (fun y ↦ ‖y‖ - dinkelbachQ W (r k) y) (dinkelbachDomain p V) (x (k + 1)) ∧
        r (k + 1) = dsiRatio W (x (k + 1))) := by rfl

@[grind =] theorem isTwoStepDinkelbachSeq_iff {W : Matrix V V ℝ} {p : ENNReal}
    {x : ℕ → V → ℝ} {r : ℕ → ℝ} :
    IsTwoStepDinkelbachSeq W p x r ↔
      ∀ k, x (k + 1) ∈ dinkelbachDomain p V ∧
        IsMinOn (fun y ↦ ‖y‖ - dinkelbachQ W (r k) y) (dinkelbachDomain p V) (x (k + 1)) ∧
        r (k + 1) = dsiRatio W (x (k + 1)) := by rfl

namespace IsTwoStepDinkelbachSeq

variable {W : Matrix V V ℝ} {p : ENNReal} {x : ℕ → V → ℝ} {r : ℕ → ℝ}

/-- Feasibility of `x (k + 1) ∈ dinkelbachDomain p V` at step `k`. -/
theorem mem_succ (hseq : IsTwoStepDinkelbachSeq W p x r) (k : ℕ) :
    x (k + 1) ∈ dinkelbachDomain p V := by exact (hseq k).1

/-- Global subproblem optimality of `x (k + 1)` on `dinkelbachDomain p V` at step `k`. -/
theorem isMinOn_succ (hseq : IsTwoStepDinkelbachSeq W p x r) (k : ℕ) :
    IsMinOn (fun y ↦ ‖y‖ - dinkelbachQ W (r k) y) (dinkelbachDomain p V) (x (k + 1)) := by
  exact (hseq k).2.1

/-- Ratio update identity `r (k + 1) = dsiRatio W (x (k + 1))` at step `k`. -/
theorem ratio_succ (hseq : IsTwoStepDinkelbachSeq W p x r) (k : ℕ) :
    r (k + 1) = dsiRatio W (x (k + 1)) := by exact (hseq k).2.2

/-- Every iterate `x (k + 1)` (`k : ℕ`) of a two-step Dinkelbach sequence is nonconstant. -/
theorem isNonconstantVec_succ (hseq : IsTwoStepDinkelbachSeq W p x r) (k : ℕ) :
    IsNonconstantVec (x (k + 1)) :=
  isNonconstantVec_of_mem_dinkelbachDomain (hseq.mem_succ k)

/-- Under `HasPosTotalDegree`, every `IsTwoStepDinkelbachSeq` is an instance of
`IsDinkelbachSeq` on `dinkelbachDomain p V` with numerator `dsiNumerator W` and denominator
`weightedMedianDev W`. -/
theorem isDinkelbachSeq (hpos : HasPosTotalDegree W)
    (hseq : IsTwoStepDinkelbachSeq W p x r) :
    IsDinkelbachSeq (dinkelbachDomain p V) (dsiNumerator W) (weightedMedianDev W) x r := by
  have hvol : 0 < digraphVol W Finset.univ := hpos.digraphVol_univ_pos
  refine isDinkelbachSeq_of_isMinOn_smul (c := 2 / digraphVol W Finset.univ)
    (div_pos zero_lt_two hvol) fun k ↦ ⟨hseq.mem_succ k, ?_, ?_⟩
  · have hfun : ((2 / digraphVol W Finset.univ) •
        dinkelbachObj (dsiNumerator W) (weightedMedianDev W) (r k)) =
        fun y ↦ ‖y‖ - dinkelbachQ W (r k) y := by
      ext y
      simp only [Pi.smul_apply, smul_eq_mul, dinkelbachObj_apply]
      have hid := norm_sub_dinkelbachQ_mul_digraphVol hvol.ne' (r k) y
      rw [div_mul_eq_mul_div, div_eq_iff hvol.ne']; linarith
    rw [hfun]; exact hseq.isMinOn_succ k
  · rw [hseq.ratio_succ k, dsiRatio_def]

end IsTwoStepDinkelbachSeq

end SeqDefs

section GlobalConvergence
variable {p : ENNReal} {V : Type*} [Fintype V] [Nontrivial V] [Fact (1 ≤ p)]

/-- Existence of a two-step Dinkelbach DSI sequence starting from any initial pair `(x₀, r₀)` for
any nonnegative weight matrix `W` on a nontrivial finite vertex set `V` with `1 ≤ p`. -/
theorem exists_isTwoStepDinkelbachSeq {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (x₀ : V → ℝ) (r₀ : ℝ) :
    ∃ (x : ℕ → V → ℝ) (r : ℕ → ℝ),
      x 0 = x₀ ∧ r 0 = r₀ ∧ IsTwoStepDinkelbachSeq W p x r := by
  have hex : ∀ rk : ℝ, ∃ y ∈ dinkelbachDomain p V,
      IsMinOn (fun z ↦ ‖z‖ - dinkelbachQ W rk z) (dinkelbachDomain p V) y := fun rk ↦
    isCompact_dinkelbachDomain.exists_isMinOn (dinkelbachDomain_nonempty p V)
      (continuous_norm.sub (continuous_dinkelbachQ hW rk)).continuousOn
  let stepX (rk : ℝ) : V → ℝ := (hex rk).choose
  have hstepX (rk : ℝ) : stepX rk ∈ dinkelbachDomain p V ∧
      IsMinOn (fun z ↦ ‖z‖ - dinkelbachQ W rk z) (dinkelbachDomain p V) (stepX rk) :=
    (hex rk).choose_spec
  let pair : ℕ → (V → ℝ) × ℝ :=
    Nat.rec (x₀, r₀) fun _ prev ↦ (stepX prev.2, dsiRatio W (stepX prev.2))
  exact ⟨fun k ↦ (pair k).1, fun k ↦ (pair k).2, rfl, rfl,
    fun k ↦ ⟨(hstepX (pair k).2).1, (hstepX (pair k).2).2, rfl⟩⟩

/-- Unconditional global convergence of the two-step Dinkelbach DSI ratio sequence `r` to
`minDirConductance W` for arbitrary initial `(x 0, r 0)`. -/
theorem tendsto_minDirConductance_of_isTwoStepDinkelbachSeq {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) {x : ℕ → V → ℝ} {r : ℕ → ℝ}
    (hseq : IsTwoStepDinkelbachSeq W p x r) :
    Tendsto r atTop (𝓝 (minDirConductance W)) := by
  have hgpos : ∀ y ∈ dinkelbachDomain p V, 0 < weightedMedianDev W y := fun y hy ↦
    weightedMedianDev_pos_of_isNonconstantVec hW hpos
      (isNonconstantVec_of_mem_dinkelbachDomain hy)
  have hleast : IsLeast
      ((fun y ↦ dsiNumerator W y / weightedMedianDev W y) '' dinkelbachDomain p V)
      (minDirConductance W) := by
    simpa only [← funext (dsiRatio_def W)] using isLeast_dsiRatio_dinkelbachDomain (p := p) hW hpos
  exact tendsto_of_isDinkelbachSeq_of_isLeast (dinkelbachDomain_nonempty p V)
    isCompact_dinkelbachDomain (continuous_dsiNumerator W).continuousOn
    (continuous_weightedMedianDev hW).continuousOn hgpos (hseq.isDinkelbachSeq hpos) hleast

/-- Monotone descent, global lower bound, and convergence to `minDirConductance W` for any two-step
Dinkelbach DSI sequence initialized with `minDirConductance W ≤ r 0`. -/
theorem antitone_and_tendsto_of_isTwoStepDinkelbachSeq_of_le {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) {x : ℕ → V → ℝ} {r : ℕ → ℝ}
    (hseq : IsTwoStepDinkelbachSeq W p x r) (hr₀ : minDirConductance W ≤ r 0) :
    Antitone r ∧ (∀ k, minDirConductance W ≤ r k) ∧
      Tendsto r atTop (𝓝 (minDirConductance W)) := by
  have hgpos : ∀ y ∈ dinkelbachDomain p V, 0 < weightedMedianDev W y := fun y hy ↦
    weightedMedianDev_pos_of_isNonconstantVec hW hpos
      (isNonconstantVec_of_mem_dinkelbachDomain hy)
  have hleast : IsLeast
      ((fun y ↦ dsiNumerator W y / weightedMedianDev W y) '' dinkelbachDomain p V)
      (minDirConductance W) := by
    simpa only [← funext (dsiRatio_def W)] using isLeast_dsiRatio_dinkelbachDomain (p := p) hW hpos
  obtain ⟨yStar, hyStar, hyEq⟩ := hleast.1
  have hr0_ex : ∃ y ∈ dinkelbachDomain p V, dsiNumerator W y / weightedMedianDev W y ≤ r 0 :=
    ⟨yStar, hyStar, hyEq.le.trans hr₀⟩
  have hD := hseq.isDinkelbachSeq hpos
  exact ⟨hD.antitone hgpos hr0_ex, hD.le_iter_of_isLeast hr0_ex hleast,
    tendsto_minDirConductance_of_isTwoStepDinkelbachSeq hW hpos hseq⟩

/-- Monotone descent, global lower bound, and convergence to `minDirConductance W` for any two-step
Dinkelbach DSI sequence initialized at an arbitrary nonconstant vector `x 0` with
`r 0 = dsiRatio W (x 0)` (requiring no membership assumption `x 0 ∈ dinkelbachDomain p V`). -/
theorem antitone_and_tendsto_of_isTwoStepDinkelbachSeq {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) {x : ℕ → V → ℝ} {r : ℕ → ℝ}
    (hseq : IsTwoStepDinkelbachSeq W p x r) (hx₀ : IsNonconstantVec (x 0))
    (hr₀ : r 0 = dsiRatio W (x 0)) :
    Antitone r ∧ (∀ k, minDirConductance W ≤ r k) ∧
      Tendsto r atTop (𝓝 (minDirConductance W)) :=
  antitone_and_tendsto_of_isTwoStepDinkelbachSeq_of_le hW hpos hseq
    (hr₀ ▸ (isLeast_dsiRatio hW hpos).2 ⟨x 0, hx₀, rfl⟩)

end GlobalConvergence

end TwoStepDinkelbach

/-! ### 4. Concrete non-vacuity and negative witnesses on `singleArc2` (`Fin 2`) -/

section Witnesses

private lemma digraphVol_univ_singleArc2 : digraphVol singleArc2 Finset.univ = 2 := by
  rw [digraphVol_univ_eq_two_mul_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num [singleArc2_apply]

private lemma dsiNumerator_singleArc2 (y : Fin 2 → ℝ) : dsiNumerator singleArc2 y = 0 := by
  have hsum : edgeSumAbs singleArc2 y = |y 0 + y 1| := by
    rw [edgeSumAbs_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [singleArc2_apply]
  have himb : absNetImbalance singleArc2 y = |y 0 - y 1| := by
    rw [absNetImbalance_def, netImbalance_eq_sum_mul_sub, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [singleArc2_apply]
  have hnorm : ‖y‖ = max |y 0| |y 1| := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_) ?_
    · exact Fin.forall_fin_two.mpr ⟨by simpa only [Real.norm_eq_abs] using le_max_left |y 0| |y 1|,
        by simpa only [Real.norm_eq_abs] using le_max_right |y 0| |y 1|⟩
    · exact max_le (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y 0)
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y 1)
  have habs : |y 0 + y 1| + |y 0 - y 1| = 2 * max |y 0| |y 1| := by
    rcases le_total |y 0| |y 1| with hm | hm <;>
      rcases abs_cases (y 0) with ⟨h0, h0s⟩ | ⟨h0, h0s⟩ <;>
      rcases abs_cases (y 1) with ⟨h1, h1s⟩ | ⟨h1, h1s⟩ <;>
      rcases abs_cases (y 0 + y 1) with ⟨hp, _⟩ | ⟨hp, _⟩ <;>
      rcases abs_cases (y 0 - y 1) with ⟨hq, _⟩ | ⟨hq, _⟩
    all_goals simp only [max_eq_right hm, max_eq_left hm]; linarith
  rw [dsiNumerator_def, digraphVol_univ_singleArc2, hnorm, hsum, himb]; linarith

private lemma dsiRatio_singleArc2 (y : Fin 2 → ℝ) : dsiRatio singleArc2 y = 0 := by
  rw [dsiRatio_def, dsiNumerator_singleArc2, zero_div]

private lemma weightedMedianDev_singleArc2 (y : Fin 2 → ℝ) :
    weightedMedianDev singleArc2 y = |y 0 - y 1| := by
  have hd : ∀ i : Fin 2, totalDegree singleArc2 i = 1 := fun i ↦ by
    rw [totalDegree_apply, outWeight_def, inWeight_def, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> norm_num [singleArc2_apply]
  refine le_antisymm ?_ ?_
  · refine (weightedMedianDev_le singleArc2_properties.1 y (y 1)).trans_eq ?_
    rw [Fin.sum_univ_two, hd 0, hd 1]; simp
  · obtain ⟨c, _, hc⟩ := exists_eq_weightedMedianDev singleArc2_properties.1 y
    rw [← hc, Fin.sum_univ_two, hd 0, hd 1, one_mul, one_mul, abs_sub_comm (y 1) c]
    exact abs_sub_le (y 0) c (y 1)

private lemma norm_sub_dinkelbachQ_singleArc2 (r : ℝ) (y : Fin 2 → ℝ) :
    ‖y‖ - dinkelbachQ singleArc2 r y = -(r * |y 0 - y 1|) := by
  have hvol : digraphVol singleArc2 Finset.univ ≠ 0 := by
    rw [digraphVol_univ_singleArc2]; exact two_ne_zero
  have hid := norm_sub_dinkelbachQ_mul_digraphVol hvol r y
  rw [digraphVol_univ_singleArc2, dsiNumerator_singleArc2, weightedMedianDev_singleArc2] at hid
  linarith

private lemma signedInd_zero_mem_dinkelbachDomain_top :
    signedInd ({0} : Finset (Fin 2)) ∈ dinkelbachDomain ⊤ (Fin 2) := by
  have hprop : ({0} : Finset (Fin 2)) ∈ properBipartitions (Fin 2) :=
    mem_properBipartitions_iff.mpr ⟨Finset.singleton_nonempty 0, by decide⟩
  have hmem := inv_norm_toLp_smul_signedInd_mem_dinkelbachDomain (p := ⊤) hprop
  rwa [norm_toLp_top, norm_signedInd, inv_one, one_smul] at hmem

private lemma isMinOn_singleArc2_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    IsMinOn (fun y ↦ ‖y‖ - dinkelbachQ singleArc2 r y) (dinkelbachDomain ⊤ (Fin 2))
      (signedInd ({0} : Finset (Fin 2))) := by
  rw [isMinOn_iff]; intro y hy
  rw [norm_sub_dinkelbachQ_singleArc2, norm_sub_dinkelbachQ_singleArc2]
  have hy_norm : ‖y‖ = 1 :=
    mem_lpUnitSphere_top_iff.mp (dinkelbachDomain_subset_lpUnitSphere hy)
  have hy0 : |y 0| ≤ 1 := by simpa only [Real.norm_eq_abs, hy_norm] using norm_le_pi_norm y 0
  have hy1 : |y 1| ≤ 1 := by simpa only [Real.norm_eq_abs, hy_norm] using norm_le_pi_norm y 1
  have htri : |y 0 - y 1| ≤ |y 0| + |y 1| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (y 0) (-y 1)
  have hdiff_le : |y 0 - y 1| ≤ 2 := by linarith
  have hx_diff : |signedInd ({0} : Finset (Fin 2)) 0 - signedInd ({0} : Finset (Fin 2)) 1| = 2 := by
    rw [signedInd_apply, signedInd_apply]; norm_num
  rw [hx_diff]
  exact neg_le_neg (mul_le_mul_of_nonneg_left hdiff_le hr)

/-- Concrete active witness on `Fin 2` (`singleArc2`, `p = ⊤`): starting from nonconstant
`x 0 = signedInd {0}` and `r 0 = 1`, the sequence `(x, r)` satisfies
`IsTwoStepDinkelbachSeq singleArc2 ⊤ x r`, achieves strict first-step decrease `r 1 < r 0`, and
converges to `minDirConductance singleArc2 = 0`. -/
theorem exists_active_isTwoStepDinkelbachSeq_singleArc2 :
    ∃ (x : ℕ → Fin 2 → ℝ) (r : ℕ → ℝ),
      IsNonconstantVec (x 0) ∧ minDirConductance singleArc2 ≤ r 0 ∧
      IsTwoStepDinkelbachSeq singleArc2 ⊤ x r ∧ r 1 < r 0 ∧ Antitone r ∧
      Tendsto r atTop (𝓝 (minDirConductance singleArc2)) := by
  let x : ℕ → Fin 2 → ℝ := fun _ ↦ signedInd ({0} : Finset (Fin 2))
  let r : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  have hx₀ : IsNonconstantVec (x 0) :=
    isNonconstantVec_signedInd_iff.mpr
      (mem_properBipartitions_iff.mpr ⟨Finset.singleton_nonempty 0, by decide⟩)
  have hr₀ : minDirConductance singleArc2 ≤ r 0 := by
    rw [minDirConductance_singleArc2]; norm_num [r]
  have hseq : IsTwoStepDinkelbachSeq singleArc2 ⊤ x r := fun k ↦
    ⟨signedInd_zero_mem_dinkelbachDomain_top,
      isMinOn_singleArc2_of_nonneg (by dsimp only [r]; split_ifs <;> norm_num),
      by simp [x, r, dsiRatio_singleArc2]⟩
  obtain ⟨hanti, _, htend⟩ := antitone_and_tendsto_of_isTwoStepDinkelbachSeq_of_le
    singleArc2_properties.1 singleArc2_properties.2.2 hseq hr₀
  exact ⟨x, r, hx₀, hr₀, hseq, by norm_num [r], hanti, htend⟩

/-- Concrete non-vacuity witness on `Fin 2` (`singleArc2`, `p = ⊤`) satisfying the exact ratio
initialization `r 0 = dsiRatio singleArc2 (x 0)` alongside `IsNonconstantVec (x 0)` (with
`x 0 ∉ dinkelbachDomain ⊤ (Fin 2)`). -/
theorem exists_exact_init_isTwoStepDinkelbachSeq_singleArc2 :
    ∃ (x : ℕ → Fin 2 → ℝ) (r : ℕ → ℝ),
      IsNonconstantVec (x 0) ∧ x 0 ∉ dinkelbachDomain ⊤ (Fin 2) ∧
      r 0 = dsiRatio singleArc2 (x 0) ∧ IsTwoStepDinkelbachSeq singleArc2 ⊤ x r ∧
      Antitone r ∧ Tendsto r atTop (𝓝 (minDirConductance singleArc2)) := by
  let x : ℕ → Fin 2 → ℝ := fun k ↦
    if k = 0 then (2 : ℝ) • signedInd ({0} : Finset (Fin 2))
    else signedInd ({0} : Finset (Fin 2))
  let r : ℕ → ℝ := fun _ ↦ 0
  have hx₀ : IsNonconstantVec (x 0) :=
    (isNonconstantVec_smul_iff two_ne_zero).mpr
      (isNonconstantVec_signedInd_iff.mpr
        (mem_properBipartitions_iff.mpr ⟨Finset.singleton_nonempty 0, by decide⟩))
  have hx₀_notMem : x 0 ∉ dinkelbachDomain ⊤ (Fin 2) := fun hmem ↦ by
    have hnorm : ‖x 0‖ = 1 :=
      mem_lpUnitSphere_top_iff.mp (dinkelbachDomain_subset_lpUnitSphere hmem)
    have htwo : ‖x 0‖ = 2 := by simp [x, norm_smul]
    linarith
  have hr₀ : r 0 = dsiRatio singleArc2 (x 0) := (dsiRatio_singleArc2 (x 0)).symm
  have hseq : IsTwoStepDinkelbachSeq singleArc2 ⊤ x r := fun k ↦
    ⟨signedInd_zero_mem_dinkelbachDomain_top, isMinOn_singleArc2_of_nonneg le_rfl,
      (dsiRatio_singleArc2 _).symm⟩
  obtain ⟨hanti, _, htend⟩ := antitone_and_tendsto_of_isTwoStepDinkelbachSeq
    singleArc2_properties.1 singleArc2_properties.2.2 hseq hx₀ hr₀
  exact ⟨x, r, hx₀, hx₀_notMem, hr₀, hseq, hanti, htend⟩

/-- Negative witness on `Fin 2`: a sequence `(xBad, rBad)` failing
`IsTwoStepDinkelbachSeq singleArc2 ⊤` despite feasible iterates `xBad (k + 1)`. -/
theorem not_isTwoStepDinkelbachSeq_singleArc2 :
    ¬ IsTwoStepDinkelbachSeq singleArc2 ⊤
      (fun _ ↦ signedInd ({0} : Finset (Fin 2))) (fun _ ↦ (1 : ℝ)) := by
  intro hseq
  have hr1 := hseq.ratio_succ 0
  rw [dsiRatio_singleArc2] at hr1
  exact one_ne_zero hr1

end Witnesses

end Papers.arxiv_2506_23131

end
