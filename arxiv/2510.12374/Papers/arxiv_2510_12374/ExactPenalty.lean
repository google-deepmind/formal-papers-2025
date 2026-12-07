module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zilong Cui and Ran Gu, "Heuristic Bundle Upper Bound Based Polyhedral Bundle Method for
Semidefinite Programming", arXiv:2510.12374 (v1), https://arxiv.org/abs/2510.12374.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2510_12374.Defs

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Exact Dual Penalization, Penalty Subdifferential, and Lipschitz Continuity

This module formalizes the exact penalization theorem (Theorem 2.1), the convex subdifferential
characterization of the exact dual penalty function
$F(y) = -b^T y + \rho \max\{\lambda_{\max}(\mathcal{A}^T y - C), 0\}$,
and its explicit Lipschitz constant $\|b\|_2 + \rho \|\mathcal{A}\|_{\mathrm{op}}$ (Lemma 4.2).

## Main declarations

- `Papers.arxiv_2510_12374.dualPenalty_sub_opt_ge`,
  `Papers.arxiv_2510_12374.neg_inner_opt_le_dualPenalty`,
  `Papers.arxiv_2510_12374.exact_penalty_dual_sdp`,
  `Papers.arxiv_2510_12374.dualPenalty_min_eq_dualOpt`:
  Theorem 2.1 (`jcm_template.tex:208–210`) establishing equivalence between optimal solutions of
  the dual SDP and unconstrained minimizers of `dualPenalty` under Slater's conditions
  (Assumptions 1.1–1.2) when $\rho > \sup_{X^\star \in P^\star} \mathrm{Tr}(X^\star)$.
- `Papers.arxiv_2510_12374.maxEigOuterSet`, `Papers.arxiv_2510_12374.subdiffPenaltySet`:
  explicit convex subdifferential formula for `dualPenalty` across the three cases
  $\lambda_{\min}(S) < 0$, $\lambda_{\min}(S) > 0$, and $\lambda_{\min}(S) = 0$.
- `Papers.arxiv_2510_12374.subgrad_of_mem_subdiffPenaltySet`,
  `Papers.arxiv_2510_12374.mem_subdiffPenaltySet_iff_subgrad`: exact characterization of convex
  subgradients of `dualPenalty`.
- `Papers.arxiv_2510_12374.eigenvectorSubgradient_mem_subgrad`: explicit unit-eigenvector
  subgradient $-b + \rho \mathcal{A}(v v^T)$ when $\lambda_{\max}(\mathcal{A}^T y - C) \ge 0$.
- `Papers.arxiv_2510_12374.neg_b_mem_subgrad_of_maxEig_nonpos`: exact subgradient $-b$ when
  $\lambda_{\max}(\mathcal{A}^T y - C) \le 0$.
- `Papers.arxiv_2510_12374.lipschitz_dualPenalty`: Lemma 4.2 (`jcm_template.tex:587–604`) proving
  `(\|b\| + \rho \|A.adjoint\|)`-Lipschitz continuity of `dualPenalty`.
- `Papers.arxiv_2510_12374.finTwo_exact_penalty_witness`: concrete `Fin 2` non-vacuity witness for
  Theorem 2.1, the subdifferential formula, and Lemma 4.2.

## Source correspondence

Formalizes Section 2.2 (Theorem 2.1 at `jcm_template.tex:208–210` and $\partial F(y)$ at
`jcm_template.tex:213–222`) and Section 4 (Lemma 4.2 at `jcm_template.tex:587–604`) of
`arXiv:2510.12374v1`:
- Theorem 2.1 (`jcm_template.tex:208–210`): `Papers.arxiv_2510_12374.exact_penalty_dual_sdp`,
  `Papers.arxiv_2510_12374.dualPenalty_min_eq_dualOpt`.
- Section 2.2 subdifferential $\partial F(y)$ (`jcm_template.tex:213–222`):
  `Papers.arxiv_2510_12374.maxEigOuterSet`,
  `Papers.arxiv_2510_12374.subdiffPenaltySet`,
  `Papers.arxiv_2510_12374.subgrad_of_mem_subdiffPenaltySet`,
  `Papers.arxiv_2510_12374.mem_subdiffPenaltySet_iff_subgrad`,
  `Papers.arxiv_2510_12374.eigenvectorSubgradient_mem_subgrad`,
  `Papers.arxiv_2510_12374.neg_b_mem_subgrad_of_maxEig_nonpos`.
- Lemma 4.2 (`jcm_template.tex:587–604`): `Papers.arxiv_2510_12374.lipschitz_dualPenalty`.

## Formalization Notes

None (in `arXiv:2510.12374v1`, Theorem 2.1 implicitly uses Assumptions 1.1–1.2 established in
Section 1.1; Lemma 4.2 states `\|b\|_2 + \rho \mathcal{A}_{\mathrm{op}}` using
`\mathcal{A}_{\mathrm{op}} = \|\mathcal{A}^T\|_{\mathrm{op}}`).
-/

public section

open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2510_12374

/-! ### 1. Exact penalization of the dual SDP (Theorem 2.1) -/

section ExactPenalty

variable {m n : ℕ}

/-- Penalty-gap inequality against a primal optimal `XStar` with zero duality gap:
`(ρ - XStar.trace) * maxEigPos (A.adjoint y - C) ≤ dualPenalty A b C ρ y - (-⟪b, yStar⟫_ℝ)`. -/
theorem dualPenalty_sub_opt_ge [NeZero n]
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C XStar : Matrix.SymmFrobenius (Fin n)}
    {yStar : EuclideanSpace ℝ (Fin m)}
    {ρ : ℝ}
    (hXfeas : IsPrimalFeasible A b XStar)
    (hgap : ⟪C, XStar⟫_ℝ = ⟪b, yStar⟫_ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    (ρ - XStar.toMatrix.trace) * maxEigPos (A.adjoint y - C) ≤
      dualPenalty A b C ρ y - (-⟪b, yStar⟫_ℝ) := by
  have hS_tr : 0 ≤ XStar.toMatrix.trace := hXfeas.2.trace_nonneg
  have hinner_eq : ⟪XStar, A.adjoint y - C⟫_ℝ = ⟪b, y⟫_ℝ - ⟪C, XStar⟫_ℝ := by
    rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right A XStar y, hXfeas.1,
      real_inner_comm XStar C]
  have hbound : ⟪b, y⟫_ℝ - ⟪C, XStar⟫_ℝ ≤ XStar.toMatrix.trace * maxEigPos (A.adjoint y - C) := by
    rw [← hinner_eq]
    calc ⟪XStar, A.adjoint y - C⟫_ℝ
        ≤ maxEig (A.adjoint y - C) * XStar.toMatrix.trace := inner_le_maxEig_mul_trace hXfeas.2 _
      _ ≤ maxEigPos (A.adjoint y - C) * XStar.toMatrix.trace :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hS_tr
      _ = XStar.toMatrix.trace * maxEigPos (A.adjoint y - C) := mul_comm _ _
  rw [dualPenalty_def, hgap] at *
  linarith

/-- Weak penalty lower bound: under zero duality gap against a primal feasible `XStar` with
`XStar.toMatrix.trace ≤ ρ`, `-⟪b, yStar⟫_ℝ ≤ dualPenalty A b C ρ y` for all `y`. -/
theorem neg_inner_opt_le_dualPenalty [NeZero n]
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C XStar : Matrix.SymmFrobenius (Fin n)}
    {yStar : EuclideanSpace ℝ (Fin m)}
    {ρ : ℝ} (hρ_tr : XStar.toMatrix.trace ≤ ρ)
    (hXfeas : IsPrimalFeasible A b XStar)
    (hgap : ⟪C, XStar⟫_ℝ = ⟪b, yStar⟫_ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    -⟪b, yStar⟫_ℝ ≤ dualPenalty A b C ρ y := by
  have h1 := dualPenalty_sub_opt_ge (ρ := ρ) hXfeas hgap y
  have hm0 : 0 ≤ (ρ - XStar.toMatrix.trace) * maxEigPos (A.adjoint y - C) :=
    mul_nonneg (sub_nonneg.mpr hρ_tr) (le_max_right _ _)
  linarith

/-- **Exact penalization theorem (Theorem 2.1, `jcm_template.tex:204–211`)**: under Slater's
conditions (Assumptions 1.1–1.2), let `ρ` strictly exceed the trace of every primal optimal
solution. Then `(y, sdpSlack A C y)` is dual optimal for the SDP if and only if `y` minimizes
`dualPenalty A b C ρ` over `EuclideanSpace ℝ (Fin m)`. -/
theorem exact_penalty_dual_sdp [NeZero n]
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C : Matrix.SymmFrobenius (Fin n)}
    {ρ : ℝ}
    (hP : HasPrimalSlater A b) (hD : HasDualSlater A C)
    (hρ : ∀ XStar, IsPrimalOptimal A b C XStar → XStar.toMatrix.trace < ρ)
    (y : EuclideanSpace ℝ (Fin m)) :
    IsDualOptimal A b C y (sdpSlack A C y) ↔
      ∀ y' : EuclideanSpace ℝ (Fin m), dualPenalty A b C ρ y ≤ dualPenalty A b C ρ y' := by
  obtain ⟨XStar, yStar, SStar, _, hXp, hYd, hgap, _⟩ := exists_kkt_of_slater hP hD
  have htr_lt : XStar.toMatrix.trace < ρ := hρ XStar hXp
  constructor
  · intro hyOpt y'
    rw [dualPenalty_eq_neg_inner_of_isDualFeasible ρ hyOpt.1]
    have hval : -⟪b, y⟫_ℝ = -⟪b, yStar⟫_ℝ := by
      have h1 := hyOpt.2 yStar SStar hYd.1
      have h2 := hYd.2 y (sdpSlack A C y) hyOpt.1
      linarith
    rw [hval]
    exact neg_inner_opt_le_dualPenalty htr_lt.le hXp.1 hgap y'
  · intro hyMin
    have hy_le : dualPenalty A b C ρ y ≤ dualPenalty A b C ρ yStar := hyMin yStar
    rw [dualPenalty_eq_neg_inner_of_isDualFeasible ρ hYd.1] at hy_le
    have hsub := dualPenalty_sub_opt_ge (ρ := ρ) hXp.1 hgap y
    have hmax0 : maxEigPos (A.adjoint y - C) = 0 := by
      have hgap_pos : 0 < ρ - XStar.toMatrix.trace := sub_pos.mpr htr_lt
      have hnn : 0 ≤ maxEigPos (A.adjoint y - C) := le_max_right _ _
      have hle0 : (ρ - XStar.toMatrix.trace) * maxEigPos (A.adjoint y - C) ≤ 0 := by linarith
      have hnp : maxEigPos (A.adjoint y - C) ≤ 0 := by
        by_contra! hgt0
        have := mul_pos hgap_pos hgt0
        linarith
      exact le_antisymm hnp hnn
    have hmax_le : maxEig (A.adjoint y - C) ≤ 0 := by
      rw [← hmax0]
      exact le_max_left _ _
    have hS_psd : (sdpSlack A C y).toMatrix.PosSemidef := by
      rw [posSemidef_iff_minEig_nonneg, minEig_eq_neg_maxEig_neg, sdpSlack_def, neg_sub]
      linarith
    have hy_feas : IsDualFeasible A C y (sdpSlack A C y) := ⟨rfl, hS_psd⟩
    refine ⟨hy_feas, fun y' S' hfeas' ↦ ?_⟩
    have h1 := hyMin y'
    rw [dualPenalty_eq_neg_inner_of_isDualFeasible ρ hy_feas,
      dualPenalty_eq_neg_inner_of_isDualFeasible ρ hfeas'] at h1
    exact h1

/-- Minimum-value coincidence under Theorem 2.1 hypotheses: `dualPenalty A b C ρ` attains the same
minimum value as the dual SDP minimization objective `-⟪b, y⟫_ℝ`. -/
theorem dualPenalty_min_eq_dualOpt [NeZero n]
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C : Matrix.SymmFrobenius (Fin n)}
    {ρ : ℝ}
    (hP : HasPrimalSlater A b) (hD : HasDualSlater A C)
    (hρ : ∀ XStar, IsPrimalOptimal A b C XStar → XStar.toMatrix.trace < ρ)
    {yStar : EuclideanSpace ℝ (Fin m)} {SStar : Matrix.SymmFrobenius (Fin n)}
    (hYd : IsDualOptimal A b C yStar SStar) :
    (∀ y' : EuclideanSpace ℝ (Fin m), dualPenalty A b C ρ yStar ≤ dualPenalty A b C ρ y') ∧
      dualPenalty A b C ρ yStar = -⟪b, yStar⟫_ℝ := by
  have hS : SStar = sdpSlack A C yStar := hYd.1.1
  refine ⟨?_, dualPenalty_eq_neg_inner_of_isDualFeasible ρ hYd.1⟩
  exact (exact_penalty_dual_sdp hP hD hρ yStar).mp (hS ▸ hYd)

end ExactPenalty

/-! ### 2. Subdifferential of the penalty function `F(y)` -/

section Subdifferential

variable {m n : ℕ}

/-- Set of outer products of unit eigenvectors corresponding to `maxEig M`:
`{outerSelf v | ‖v‖ = 1 ∧ M.toMatrix *ᵥ v.ofLp = maxEig M • v.ofLp}`. -/
@[expose] def maxEigOuterSet [NeZero n] (M : Matrix.SymmFrobenius (Fin n)) :
    Set (Matrix.SymmFrobenius (Fin n)) :=
  {X | ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧
    M.toMatrix *ᵥ v.ofLp = maxEig M • v.ofLp ∧ X = Matrix.SymmFrobenius.outerSelf v}

/-- Piecewise convex subdifferential formula for `dualPenalty` at `y` (with `S = C - A.adjoint y`):
- if `minEig S < 0`: `-b + ρ • A '' conv (maxEigOuterSet (-S))`
- if `0 < minEig S`: `{-b}`
- if `minEig S = 0`: `{-b + (β * ρ) • A X | β ∈ [0, 1], X ∈ conv (maxEigOuterSet (-S))}`. -/
@[expose] noncomputable def subdiffPenaltySet [NeZero n]
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n)) (ρ : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin m)) :=
  let S := sdpSlack A C y
  if minEig S < 0 then
    {g | ∃ X ∈ convexHull ℝ (maxEigOuterSet (-S)), g = -b + ρ • A X}
  else if 0 < minEig S then
    {-b}
  else
    {g | ∃ β ∈ Set.Icc (0 : ℝ) 1, ∃ X ∈ convexHull ℝ (maxEigOuterSet (-S)),
      g = -b + (β * ρ) • A X}

private lemma mem_maxEigOuterSet_psd_trace_one [NeZero n] {M X : Matrix.SymmFrobenius (Fin n)}
    (hX : X ∈ maxEigOuterSet M) :
    X.toMatrix.PosSemidef ∧ X.toMatrix.trace = 1 ∧ ⟪X, M⟫_ℝ = maxEig M := by
  obtain ⟨v, hv1, hvec, rfl⟩ := hX
  refine ⟨Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf v, ?_, ?_⟩
  · have hsq := EuclideanSpace.norm_sq_eq v
    rw [hv1, one_pow] at hsq
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
    simpa [sq, Real.norm_eq_abs, sq_abs] using hsq.symm
  · rw [Matrix.SymmFrobenius.inner_outerSelf_left, hvec, dotProduct_smul, smul_eq_mul]
    have hvv : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    rw [hvv, hv1, one_pow, mul_one]

private lemma mem_convexHull_maxEigOuterSet_props [NeZero n] {M X : Matrix.SymmFrobenius (Fin n)}
    (hX : X ∈ convexHull ℝ (maxEigOuterSet M)) :
    X.toMatrix.PosSemidef ∧ X.toMatrix.trace = 1 ∧ ⟪X, M⟫_ℝ = maxEig M := by
  let S₀ : Set (Matrix.SymmFrobenius (Fin n)) :=
    {Y | Y.toMatrix.PosSemidef ∧ Y.toMatrix.trace = 1 ∧ ⟪Y, M⟫_ℝ = maxEig M}
  have hconvS₀ : Convex ℝ S₀ := by
    intro Y₁ hY₁ Y₂ hY₂ a b ha hb hab
    refine ⟨(hY₁.1.smul ha).add (hY₂.1.smul hb), ?_, ?_⟩
    · simp only [map_add, map_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        hY₁.2.1, hY₂.2.1, mul_one]
      exact hab
    · simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hY₁.2.2, hY₂.2.2]
      calc a * maxEig M + b * maxEig M = (a + b) * maxEig M := by ring
        _ = maxEig M := by rw [hab, one_mul]
  have hsub : maxEigOuterSet M ⊆ S₀ := fun Y hY ↦ mem_maxEigOuterSet_psd_trace_one hY
  exact (convexHull_min hsub hconvS₀) hX

/-- Every point `g ∈ subdiffPenaltySet A b C ρ y` is a convex subgradient of `dualPenalty A b C ρ`
at `y` (when `0 ≤ ρ`). -/
theorem subgrad_of_mem_subdiffPenaltySet [NeZero n]
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C : Matrix.SymmFrobenius (Fin n)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {y g : EuclideanSpace ℝ (Fin m)} (hg : g ∈ subdiffPenaltySet A b C ρ y) :
    ∀ w : EuclideanSpace ℝ (Fin m),
      dualPenalty A b C ρ y + ⟪g, w - y⟫_ℝ ≤ dualPenalty A b C ρ w := by
  intro w
  let S := sdpSlack A C y
  have hSneg : -S = A.adjoint y - C := by simp [S, sdpSlack_def, neg_sub]
  dsimp only [subdiffPenaltySet] at hg
  split_ifs at hg with hlt hgt
  · obtain ⟨X, hXconv, rfl⟩ := hg
    obtain ⟨hXpsd, hXtr, hXinner⟩ := mem_convexHull_maxEigOuterSet_props hXconv
    rw [hSneg] at hXinner
    have hmax_pos : 0 < maxEig (A.adjoint y - C) := by
      have hm : minEig S = -maxEig (A.adjoint y - C) := by
        rw [← hSneg, minEig_eq_neg_maxEig_neg]
      linarith
    have hval_y : maxEigPos (A.adjoint y - C) = ⟪X, A.adjoint y - C⟫_ℝ := by
      rw [maxEigPos_def, max_eq_left hmax_pos.le, hXinner]
    have hval_w : ⟪X, A.adjoint w - C⟫_ℝ ≤ maxEigPos (A.adjoint w - C) := by
      calc ⟪X, A.adjoint w - C⟫_ℝ
          ≤ maxEig (A.adjoint w - C) * X.toMatrix.trace := inner_le_maxEig_mul_trace hXpsd _
        _ = maxEig (A.adjoint w - C) := by rw [hXtr, mul_one]
        _ ≤ maxEigPos (A.adjoint w - C) := le_max_left _ _
    have hadj : ⟪A X, w - y⟫_ℝ = ⟪X, A.adjoint w - A.adjoint y⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, map_sub]
    rw [dualPenalty_def, dualPenalty_def, inner_add_left, inner_neg_left, inner_smul_left,
      RCLike.conj_to_real, hadj, inner_sub_right b w y]
    have hsub_C : ⟪X, A.adjoint w - A.adjoint y⟫_ℝ =
        ⟪X, A.adjoint w - C⟫_ℝ - ⟪X, A.adjoint y - C⟫_ℝ := by
      rw [← inner_sub_right]
      congr 1
      abel
    rw [hsub_C, hval_y]
    nlinarith
  · rw [Set.mem_singleton_iff] at hg
    subst hg
    have hmax_neg : maxEig (A.adjoint y - C) < 0 := by
      have hm : minEig S = -maxEig (A.adjoint y - C) := by
        rw [← hSneg, minEig_eq_neg_maxEig_neg]
      linarith
    have hval_y : maxEigPos (A.adjoint y - C) = 0 := max_eq_right hmax_neg.le
    have hval_w : 0 ≤ maxEigPos (A.adjoint w - C) := le_max_right _ _
    rw [dualPenalty_def, dualPenalty_def, hval_y, mul_zero, add_zero, inner_neg_left,
      inner_sub_right]
    nlinarith
  · obtain ⟨β, ⟨hβ0, hβ1⟩, X, hXconv, rfl⟩ := hg
    obtain ⟨hXpsd, hXtr, hXinner⟩ := mem_convexHull_maxEigOuterSet_props hXconv
    rw [hSneg] at hXinner
    have hmin0 : minEig S = 0 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
    have hmax0 : maxEig (A.adjoint y - C) = 0 := by
      have hm : minEig S = -maxEig (A.adjoint y - C) := by
        rw [← hSneg, minEig_eq_neg_maxEig_neg]
      linarith
    have hval_y : maxEigPos (A.adjoint y - C) = 0 := by
      rw [maxEigPos_def, hmax0, max_self]
    have hinner_y : ⟪X, A.adjoint y - C⟫_ℝ = 0 := hXinner.trans hmax0
    have hval_w : ⟪X, A.adjoint w - C⟫_ℝ ≤ maxEigPos (A.adjoint w - C) := by
      calc ⟪X, A.adjoint w - C⟫_ℝ
          ≤ maxEig (A.adjoint w - C) * X.toMatrix.trace := inner_le_maxEig_mul_trace hXpsd _
        _ = maxEig (A.adjoint w - C) := by rw [hXtr, mul_one]
        _ ≤ maxEigPos (A.adjoint w - C) := le_max_left _ _
    have hnn_w : 0 ≤ maxEigPos (A.adjoint w - C) := le_max_right _ _
    have hβ_bound : (β * ρ) * ⟪X, A.adjoint w - C⟫_ℝ ≤ ρ * maxEigPos (A.adjoint w - C) := by
      calc (β * ρ) * ⟪X, A.adjoint w - C⟫_ℝ
          ≤ (β * ρ) * maxEigPos (A.adjoint w - C) :=
            mul_le_mul_of_nonneg_left hval_w (mul_nonneg hβ0 hρ)
        _ ≤ (1 * ρ) * maxEigPos (A.adjoint w - C) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβ1 hρ) hnn_w
        _ = ρ * maxEigPos (A.adjoint w - C) := by rw [one_mul]
    have hadj : ⟪A X, w - y⟫_ℝ = ⟪X, A.adjoint w - C⟫_ℝ - ⟪X, A.adjoint y - C⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, map_sub, ← inner_sub_right]
      congr 1
      abel
    rw [dualPenalty_def, dualPenalty_def, hval_y, mul_zero, add_zero, inner_add_left,
      inner_neg_left, inner_smul_left, RCLike.conj_to_real, hadj, hinner_y, sub_zero,
      inner_sub_right b w y]
    linarith

/-- Explicit unit-eigenvector subgradient: whenever `v` is a unit eigenvector corresponding to
`maxEig (A.adjoint y - C)` and `0 ≤ maxEig (A.adjoint y - C)` (and `0 ≤ ρ`), the vector
`-b + ρ • A (outerSelf v)` is a convex subgradient of `dualPenalty A b C ρ` at `y`. -/
theorem eigenvectorSubgradient_mem_subgrad [NeZero n]
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C : Matrix.SymmFrobenius (Fin n)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {y : EuclideanSpace ℝ (Fin m)} {v : EuclideanSpace ℝ (Fin n)}
    (hv1 : ‖v‖ = 1)
    (hvec : (A.adjoint y - C).toMatrix *ᵥ v.ofLp = maxEig (A.adjoint y - C) • v.ofLp)
    (hnonneg : 0 ≤ maxEig (A.adjoint y - C)) :
    ∀ w : EuclideanSpace ℝ (Fin m),
      dualPenalty A b C ρ y + ⟪-b + ρ • A (Matrix.SymmFrobenius.outerSelf v), w - y⟫_ℝ ≤
        dualPenalty A b C ρ w := by
  apply subgrad_of_mem_subdiffPenaltySet hρ
  let S := sdpSlack A C y
  have hSneg : -S = A.adjoint y - C := by simp [S, sdpSlack_def, neg_sub]
  have hm : minEig S = -maxEig (A.adjoint y - C) := by
    rw [← hSneg, minEig_eq_neg_maxEig_neg]
  have hXmem : Matrix.SymmFrobenius.outerSelf v ∈ convexHull ℝ (maxEigOuterSet (-S)) :=
    subset_convexHull ℝ _ ⟨v, hv1, by simpa [hSneg] using hvec, rfl⟩
  dsimp only [subdiffPenaltySet]
  rcases lt_or_eq_of_le hnonneg with hpos | heq0
  · have hlt : minEig S < 0 := by linarith
    split_ifs with h1
    · exact ⟨Matrix.SymmFrobenius.outerSelf v, hXmem, rfl⟩
    · exfalso; exact h1 hlt
  · have hmin0 : minEig S = 0 := by linarith
    split_ifs with h1 h2
    · exfalso; linarith
    · exfalso; linarith
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, Matrix.SymmFrobenius.outerSelf v, hXmem, by simp⟩

/-- When `maxEig (A.adjoint y - C) ≤ 0` (i.e. `minEig (sdpSlack A C y) ≥ 0`) and `0 ≤ ρ`, `-b` is a
convex subgradient of `dualPenalty A b C ρ` at `y`. -/
theorem neg_b_mem_subgrad_of_maxEig_nonpos [NeZero n]
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C : Matrix.SymmFrobenius (Fin n)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {y : EuclideanSpace ℝ (Fin m)}
    (hle : maxEig (A.adjoint y - C) ≤ 0) :
    ∀ w : EuclideanSpace ℝ (Fin m),
      dualPenalty A b C ρ y + ⟪-b, w - y⟫_ℝ ≤ dualPenalty A b C ρ w := by
  intro w
  have hval_y : maxEigPos (A.adjoint y - C) = 0 := max_eq_right hle
  have hnn_w : 0 ≤ maxEigPos (A.adjoint w - C) := le_max_right _ _
  rw [dualPenalty_def, dualPenalty_def, hval_y, mul_zero, add_zero, inner_neg_left,
    inner_sub_right]
  nlinarith [mul_nonneg hρ hnn_w]

private lemma norm_outerSelf_sub_le {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.SymmFrobenius.outerSelf u - Matrix.SymmFrobenius.outerSelf v‖ ^ 2 ≤
      2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) * ‖u - v‖ ^ 2 := by
  rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
  have hpt : ∀ i j : Fin n,
      (Matrix.SymmFrobenius.outerSelf u - Matrix.SymmFrobenius.outerSelf v).toMatrix i j ^ 2 ≤
        2 * ((u - v).ofLp i ^ 2 * u.ofLp j ^ 2 + v.ofLp i ^ 2 * (u - v).ofLp j ^ 2) := by
    intro i j
    simp only [map_sub, Matrix.sub_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
      WithLp.ofLp_sub, Pi.sub_apply]
    have h1 : (u.ofLp i * u.ofLp j - v.ofLp i * v.ofLp j) =
        (u.ofLp i - v.ofLp i) * u.ofLp j + v.ofLp i * (u.ofLp j - v.ofLp j) := by ring
    rw [h1]
    nlinarith [sq_nonneg ((u.ofLp i - v.ofLp i) * u.ofLp j - v.ofLp i * (u.ofLp j - v.ofLp j))]
  have hsum : ∑ i : Fin n, ∑ j : Fin n,
        (Matrix.SymmFrobenius.outerSelf u - Matrix.SymmFrobenius.outerSelf v).toMatrix i j ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n,
        2 * ((u - v).ofLp i ^ 2 * u.ofLp j ^ 2 + v.ofLp i ^ 2 * (u - v).ofLp j ^ 2) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
  have hfac : ∑ i : Fin n, ∑ j : Fin n,
        2 * ((u - v).ofLp i ^ 2 * u.ofLp j ^ 2 + v.ofLp i ^ 2 * (u - v).ofLp j ^ 2) =
      2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) * ‖u - v‖ ^ 2 := by
    have hnu : ∑ i : Fin n, u.ofLp i ^ 2 = ‖u‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq u).symm
    have hnv : ∑ i : Fin n, v.ofLp i ^ 2 = ‖v‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq v).symm
    have hnuv : ∑ i : Fin n, (u - v).ofLp i ^ 2 = ‖u - v‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq (u - v)).symm
    calc ∑ i : Fin n, ∑ j : Fin n,
          2 * ((u - v).ofLp i ^ 2 * u.ofLp j ^ 2 + v.ofLp i ^ 2 * (u - v).ofLp j ^ 2)
        = 2 * (∑ i : Fin n, ∑ j : Fin n, (u - v).ofLp i ^ 2 * u.ofLp j ^ 2) +
          2 * (∑ i : Fin n, ∑ j : Fin n, v.ofLp i ^ 2 * (u - v).ofLp j ^ 2) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * ((∑ i : Fin n, (u - v).ofLp i ^ 2) * (∑ j : Fin n, u.ofLp j ^ 2)) +
          2 * ((∑ i : Fin n, v.ofLp i ^ 2) * (∑ j : Fin n, (u - v).ofLp j ^ 2)) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
      _ = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) * ‖u - v‖ ^ 2 := by rw [hnu, hnv, hnuv]; ring
  exact hsum.trans_eq hfac

private lemma continuous_outerSelf {n : ℕ} :
    Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ Matrix.SymmFrobenius.outerSelf v) := by
  rw [Metric.continuous_iff]
  intro v ε hε
  let M : ℝ := √(2 * ((‖v‖ + 1) ^ 2 + ‖v‖ ^ 2)) + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun u huv ↦ ?_⟩
  rw [dist_eq_norm] at huv ⊢
  have hu_le1 : ‖u - v‖ < 1 := huv.trans_le (min_le_left _ _)
  have hu_leM : ‖u - v‖ < ε / M := huv.trans_le (min_le_right _ _)
  have hu_norm : ‖u‖ ≤ ‖v‖ + 1 := by
    have htri : ‖u‖ ≤ ‖u - v‖ + ‖v‖ := by
      simpa [sub_add_cancel] using norm_add_le (u - v) v
    linarith
  have hsq := norm_outerSelf_sub_le u v
  have hbound : ‖Matrix.SymmFrobenius.outerSelf u - Matrix.SymmFrobenius.outerSelf v‖ ^ 2 ≤
      (M * ‖u - v‖) ^ 2 := by
    have hle1 : 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤ 2 * ((‖v‖ + 1) ^ 2 + ‖v‖ ^ 2) := by
      nlinarith [norm_nonneg u, norm_nonneg v]
    have hle2 : 2 * ((‖v‖ + 1) ^ 2 + ‖v‖ ^ 2) ≤ M ^ 2 := by
      have hsq_rt : (√(2 * ((‖v‖ + 1) ^ 2 + ‖v‖ ^ 2))) ^ 2 =
          2 * ((‖v‖ + 1) ^ 2 + ‖v‖ ^ 2) := Real.sq_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg (2 * ((‖v‖ + 1) ^ 2 + ‖v‖ ^ 2))]
    calc ‖Matrix.SymmFrobenius.outerSelf u - Matrix.SymmFrobenius.outerSelf v‖ ^ 2
        ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) * ‖u - v‖ ^ 2 := hsq
      _ ≤ M ^ 2 * ‖u - v‖ ^ 2 := mul_le_mul_of_nonneg_right (hle1.trans hle2) (sq_nonneg _)
      _ = (M * ‖u - v‖) ^ 2 := (mul_pow _ _ 2).symm
  have hnorm_le : ‖Matrix.SymmFrobenius.outerSelf u - Matrix.SymmFrobenius.outerSelf v‖ ≤
      M * ‖u - v‖ :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM.le (norm_nonneg _))).mp hbound
  have hMlt : M * ‖u - v‖ < ε :=
    (mul_lt_mul_of_pos_left hu_leM hM).trans_eq (mul_div_cancel₀ _ hM.ne')
  exact hnorm_le.trans_lt hMlt

private lemma isCompact_maxEigOuterSet [NeZero n] (M : Matrix.SymmFrobenius (Fin n)) :
    IsCompact (maxEigOuterSet M) := by
  have hset : maxEigOuterSet M =
      (fun v : EuclideanSpace ℝ (Fin n) ↦ Matrix.SymmFrobenius.outerSelf v) ''
        {v : EuclideanSpace ℝ (Fin n) |
          ‖v‖ = 1 ∧ M.toMatrix *ᵥ v.ofLp = maxEig M • v.ofLp} := by
    ext X
    simp only [maxEigOuterSet, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨v, hv1, hv2, hv3⟩; exact ⟨v, ⟨hv1, hv2⟩, hv3.symm⟩
    · rintro ⟨v, ⟨hv1, hv2⟩, hv3⟩; exact ⟨v, hv1, hv2, hv3.symm⟩
  rw [hset]
  have hclosed1 : IsClosed {v : EuclideanSpace ℝ (Fin n) | ‖v‖ = 1} :=
    isClosed_eq continuous_norm continuous_const
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) M.toMatrix - maxEig M • ContinuousLinearMap.id ℝ _
  have hset2 : {v : EuclideanSpace ℝ (Fin n) | M.toMatrix *ᵥ v.ofLp = maxEig M • v.ofLp} =
      T ⁻¹' {(0 : EuclideanSpace ℝ (Fin n))} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, T,
      sub_apply, smul_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
    constructor
    · intro h
      ext i
      simpa [Matrix.ofLp_toEuclideanCLM] using congrFun h i
    · intro h
      ext i
      simpa [Matrix.ofLp_toEuclideanCLM] using
        congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i) h
  have hclosed2 : IsClosed {v : EuclideanSpace ℝ (Fin n) |
      M.toMatrix *ᵥ v.ofLp = maxEig M • v.ofLp} := by
    rw [hset2]
    exact isClosed_singleton.preimage T.continuous
  have hclosed : IsClosed {v : EuclideanSpace ℝ (Fin n) |
      ‖v‖ = 1 ∧ M.toMatrix *ᵥ v.ofLp = maxEig M • v.ofLp} := hclosed1.inter hclosed2
  have hbdd : Bornology.IsBounded {v : EuclideanSpace ℝ (Fin n) |
      ‖v‖ = 1 ∧ M.toMatrix *ᵥ v.ofLp = maxEig M • v.ofLp} :=
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mpr
      ⟨1, fun v hv ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hv.1.le⟩
  exact (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩).image continuous_outerSelf

private lemma isCompact_subdiffPenaltySet [NeZero n]
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n)) (ρ : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    IsCompact (subdiffPenaltySet A b C ρ y) ∧ Convex ℝ (subdiffPenaltySet A b C ρ y) := by
  let S := sdpSlack A C y
  have hK₀ : IsCompact (convexHull ℝ (maxEigOuterSet (-S))) :=
    (isCompact_maxEigOuterSet (-S)).convexHull
  have hK₀_conv : Convex ℝ (convexHull ℝ (maxEigOuterSet (-S))) := convex_convexHull ℝ _
  dsimp only [subdiffPenaltySet]
  split_ifs with hlt hgt
  · let f : Matrix.SymmFrobenius (Fin n) → EuclideanSpace ℝ (Fin m) := fun X ↦ -b + ρ • A X
    have hf_cont : Continuous f := by fun_prop
    have him : {g | ∃ X ∈ convexHull ℝ (maxEigOuterSet (-S)), g = -b + ρ • A X} =
        f '' convexHull ℝ (maxEigOuterSet (-S)) := by
      ext g; simp [f, eq_comm]
    rw [him]
    refine ⟨hK₀.image hf_cont, ?_⟩
    intro g₁ ⟨X₁, hX₁, hg₁⟩ g₂ ⟨X₂, hX₂, hg₂⟩ u v hu hv huv
    refine ⟨u • X₁ + v • X₂, hK₀_conv hX₁ hX₂ hu hv huv, ?_⟩
    rw [← hg₁, ← hg₂]
    dsimp only [f]
    rw [map_add, map_smul, map_smul]
    calc -b + ρ • (u • A X₁ + v • A X₂)
        = (u + v) • (-b) + ρ • (u • A X₁ + v • A X₂) := by rw [huv, one_smul]
      _ = u • (-b + ρ • A X₁) + v • (-b + ρ • A X₂) := by module
  · exact ⟨isCompact_singleton, convex_singleton (-b)⟩
  · let P : Set (ℝ × Matrix.SymmFrobenius (Fin n)) :=
      Set.Icc (0 : ℝ) 1 ×ˢ convexHull ℝ (maxEigOuterSet (-S))
    let f : ℝ × Matrix.SymmFrobenius (Fin n) → EuclideanSpace ℝ (Fin m) :=
      fun p ↦ -b + (p.1 * ρ) • A p.2
    have hP_comp : IsCompact P := isCompact_Icc.prod hK₀
    have hf_cont : Continuous f := by fun_prop
    have him : {g | ∃ β ∈ Set.Icc (0 : ℝ) 1,
        ∃ X ∈ convexHull ℝ (maxEigOuterSet (-S)), g = -b + (β * ρ) • A X} = f '' P := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, Set.mem_prod, P, f]
      exact ⟨fun ⟨β, hβ, X, hX, hg⟩ ↦ ⟨β, X, ⟨hβ, hX⟩, hg.symm⟩,
        fun ⟨β, X, ⟨hβ, hX⟩, hg⟩ ↦ ⟨β, hβ, X, hX, hg.symm⟩⟩
    rw [him]
    refine ⟨hP_comp.image hf_cont, ?_⟩
    intro g₁ ⟨p₁, hp₁, hg₁⟩ g₂ ⟨p₂, hp₂, hg₂⟩ u v hu hv huv
    have hw_nn : 0 ≤ u * p₁.1 + v * p₂.1 := add_nonneg (mul_nonneg hu hp₁.1.1)
      (mul_nonneg hv hp₂.1.1)
    have hw_le1 : u * p₁.1 + v * p₂.1 ≤ 1 := by
      calc u * p₁.1 + v * p₂.1 ≤ u * 1 + v * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hp₁.1.2 hu)
              (mul_le_mul_of_nonneg_left hp₂.1.2 hv)
        _ = 1 := by linarith
    rcases eq_or_lt_of_le hw_nn with hw0 | hwpos
    · obtain ⟨v₀, hv₀, hvec₀, _⟩ := exists_unit_eigenvector_maxEig (-S)
      have hX₀ : Matrix.SymmFrobenius.outerSelf v₀ ∈ convexHull ℝ (maxEigOuterSet (-S)) :=
        subset_convexHull ℝ _ ⟨v₀, hv₀, hvec₀, rfl⟩
      refine ⟨(0, Matrix.SymmFrobenius.outerSelf v₀), ⟨⟨le_rfl, zero_le_one⟩, hX₀⟩, ?_⟩
      have hp1_zero : u * p₁.1 = 0 := by linarith [mul_nonneg hu hp₁.1.1, mul_nonneg hv hp₂.1.1]
      have hp2_zero : v * p₂.1 = 0 := by linarith [mul_nonneg hu hp₁.1.1, mul_nonneg hv hp₂.1.1]
      rw [← hg₁, ← hg₂]
      dsimp only [f]
      have hlhs : -b + (0 * ρ) • A (Matrix.SymmFrobenius.outerSelf v₀) = -b := by simp
      have hrhs : u • (-b + (p₁.1 * ρ) • A p₁.2) + v • (-b + (p₂.1 * ρ) • A p₂.2) =
          (u + v) • (-b) + (u * p₁.1 * ρ) • A p₁.2 + (v * p₂.1 * ρ) • A p₂.2 := by module
      rw [hlhs, hrhs, huv, one_smul, hp1_zero, hp2_zero]
      simp
    · let a₁ : ℝ := (u * p₁.1) / (u * p₁.1 + v * p₂.1)
      let a₂ : ℝ := (v * p₂.1) / (u * p₁.1 + v * p₂.1)
      have ha₁ : 0 ≤ a₁ := div_nonneg (mul_nonneg hu hp₁.1.1) hw_nn
      have ha₂ : 0 ≤ a₂ := div_nonneg (mul_nonneg hv hp₂.1.1) hw_nn
      have ha_sum : a₁ + a₂ = 1 := by
        dsimp only [a₁, a₂]; rw [← add_div, div_self hwpos.ne']
      refine ⟨(u * p₁.1 + v * p₂.1, a₁ • p₁.2 + a₂ • p₂.2),
        ⟨⟨hw_nn, hw_le1⟩, hK₀_conv hp₁.2 hp₂.2 ha₁ ha₂ ha_sum⟩, ?_⟩
      rw [← hg₁, ← hg₂]
      dsimp only [f]
      rw [map_add, map_smul, map_smul]
      have hcoef1 : (u * p₁.1 + v * p₂.1) * ρ * a₁ = u * (p₁.1 * ρ) := by
        dsimp only [a₁]; field_simp [hwpos.ne']
      have hcoef2 : (u * p₁.1 + v * p₂.1) * ρ * a₂ = v * (p₂.1 * ρ) := by
        dsimp only [a₂]; field_simp [hwpos.ne']
      calc -b + ((u * p₁.1 + v * p₂.1) * ρ) • (a₁ • A p₁.2 + a₂ • A p₂.2)
          = -b + (((u * p₁.1 + v * p₂.1) * ρ * a₁) • A p₁.2 +
              ((u * p₁.1 + v * p₂.1) * ρ * a₂) • A p₂.2) := by
              rw [smul_add, smul_smul, smul_smul]
        _ = (u + v) • (-b) + ((u * (p₁.1 * ρ)) • A p₁.2 + (v * (p₂.1 * ρ)) • A p₂.2) := by
              rw [hcoef1, hcoef2, huv, one_smul]
        _ = u • (-b + (p₁.1 * ρ) • A p₁.2) + v • (-b + (p₂.1 * ρ) • A p₂.2) := by module

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_le_norm_symmFrobenius {n : ℕ} (M : Matrix.SymmFrobenius (Fin n)) :
    ‖M.toMatrix‖ ≤ ‖M‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun v ↦ ?_
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M.toMatrix v‖ ^ 2 ≤ (‖M‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hentry : ∀ i : Fin n,
        ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M.toMatrix v).ofLp i‖ ^ 2 ≤
          (∑ j : Fin n, M.toMatrix i j ^ 2) * ‖v‖ ^ 2 := by
      intro i
      rw [Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs]
      let row : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ M.toMatrix i j)
      have hdot : (M.toMatrix *ᵥ v.ofLp) i = ⟪row, v⟫_ℝ := by
        simp only [Matrix.mulVec, dotProduct, row, PiLp.inner_apply, RCLike.inner_apply,
          RCLike.conj_to_real]
        refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hdot]
      have hcs := abs_real_inner_le_norm row v
      have hcs2 : ⟪row, v⟫_ℝ ^ 2 ≤ (‖row‖ * ‖v‖) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
      have hrow_sq : ‖row‖ ^ 2 = ∑ j : Fin n, M.toMatrix i j ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [row]
      calc ⟪row, v⟫_ℝ ^ 2 ≤ (‖row‖ * ‖v‖) ^ 2 := hcs2
        _ = ‖row‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2
        _ = (∑ j : Fin n, M.toMatrix i j ^ 2) * ‖v‖ ^ 2 := by rw [hrow_sq]
    calc ∑ i : Fin n, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M.toMatrix v).ofLp i‖ ^ 2
        ≤ ∑ i : Fin n, (∑ j : Fin n, M.toMatrix i j ^ 2) * ‖v‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hentry i
      _ = (∑ i : Fin n, ∑ j : Fin n, M.toMatrix i j ^ 2) * ‖v‖ ^ 2 :=
            (Finset.sum_mul _ _ _).symm
      _ = ‖M‖ ^ 2 * ‖v‖ ^ 2 := by rw [← Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
      _ = (‖M‖ * ‖v‖) ^ 2 := (mul_pow _ _ 2).symm
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg v))).mp hnorm

private lemma continuous_maxEig [NeZero n] :
    Continuous (fun M : Matrix.SymmFrobenius (Fin n) ↦ maxEig M) := by
  rw [Metric.continuous_iff]
  intro M ε hε
  refine ⟨ε, hε, fun N hNM ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hNM
  open scoped Matrix.Norms.L2Operator in
  exact (abs_maxEig_sub_le_opNorm N M).trans_lt
    ((l2_opNorm_le_norm_symmFrobenius (N - M)).trans_lt hNM)

private lemma maxEig_add_smul_sub_le_o [NeZero n]
    (M H : Matrix.SymmFrobenius (Fin n)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      maxEig (M + δ • H) - maxEig M ≤
        δ * sSup ((fun X : Matrix.SymmFrobenius (Fin n) ↦ ⟪X, H⟫_ℝ) '' maxEigOuterSet M) +
          δ * ε := by
  intro ε hε
  by_contra! hnot
  have hseq : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / ((k : ℝ) + 1) ∧
      δ * sSup ((fun X : Matrix.SymmFrobenius (Fin n) ↦ ⟪X, H⟫_ℝ) '' maxEigOuterSet M) +
        δ * ε < maxEig (M + δ • H) - maxEig M :=
    fun k ↦ hnot (1 / ((k : ℝ) + 1)) (by positivity)
  choose δ hδpos hδle hδgt using hseq
  have hv_exists : ∀ k : ℕ, ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧
      (M + δ k • H).toMatrix *ᵥ v.ofLp = maxEig (M + δ k • H) • v.ofLp ∧
      v.ofLp ⬝ᵥ ((M + δ k • H).toMatrix *ᵥ v.ofLp) = maxEig (M + δ k • H) :=
    fun k ↦ exists_unit_eigenvector_maxEig (M + δ k • H)
  choose v hv1 hvec hvq using hv_exists
  have hcomp_sphere : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_sphere 0 1
  have hv_mem : ∀ k : ℕ, v k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    fun k ↦ by simpa [Metric.mem_sphere, dist_zero_right] using hv1 k
  obtain ⟨vStar, hvStar_mem, φ, hφ_strict, hv_tend⟩ :=
    hcomp_sphere.tendsto_subseq hv_mem
  have hvStar_norm : ‖vStar‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hvStar_mem
  have hδ_tend : Filter.Tendsto (fun k ↦ δ (φ k)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun k ↦ (hδpos (φ k)).le) fun k ↦ ?_
    refine (hδle (φ k)).trans ?_
    have hk_le : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ_strict.id_le k)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hmat_tend : Filter.Tendsto (fun k ↦ M + δ (φ k) • H) Filter.atTop (nhds M) := by
    have hsm : Filter.Tendsto (fun k ↦ δ (φ k) • H) Filter.atTop (nhds ((0 : ℝ) • H)) :=
      hδ_tend.smul tendsto_const_nhds
    simpa only [zero_smul, add_zero] using (tendsto_const_nhds (x := M)).add hsm
  have hlam_tend : Filter.Tendsto (fun k ↦ maxEig (M + δ (φ k) • H)) Filter.atTop
      (nhds (maxEig M)) :=
    continuous_maxEig.continuousAt.tendsto.comp hmat_tend
  have hv_coord_tend : ∀ j : Fin n,
      Filter.Tendsto (fun k ↦ (v (φ k)).ofLp j) Filter.atTop (nhds (vStar.ofLp j)) := fun j ↦
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).continuousAt.tendsto.comp hv_tend
  have hLHS_coord : ∀ i : Fin n, Filter.Tendsto
      (fun k ↦ ((M + δ (φ k) • H).toMatrix *ᵥ (v (φ k)).ofLp) i)
      Filter.atTop (nhds ((M.toMatrix *ᵥ vStar.ofLp) i)) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    have hmat_ij : Filter.Tendsto
        (fun k ↦ M.toMatrix i j + δ (φ k) * H.toMatrix i j)
        Filter.atTop (nhds (M.toMatrix i j)) := by
      have hm := (tendsto_const_nhds (x := M.toMatrix i j)).add
        (hδ_tend.mul (tendsto_const_nhds (x := H.toMatrix i j)))
      simpa only [zero_mul, add_zero] using hm
    exact hmat_ij.mul (hv_coord_tend j)
  have hRHS_coord : ∀ i : Fin n, Filter.Tendsto
      (fun k ↦ ((M + δ (φ k) • H).toMatrix *ᵥ (v (φ k)).ofLp) i)
      Filter.atTop (nhds ((maxEig M • vStar.ofLp) i)) := by
    intro i
    have hmul : Filter.Tendsto
        (fun k ↦ maxEig (M + δ (φ k) • H) * (v (φ k)).ofLp i)
        Filter.atTop (nhds (maxEig M * vStar.ofLp i)) :=
      hlam_tend.mul (hv_coord_tend i)
    refine hmul.congr fun k ↦ ?_
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun (hvec (φ k)).symm i
  have hvec_star : M.toMatrix *ᵥ vStar.ofLp = maxEig M • vStar.ofLp := by
    ext i
    exact tendsto_nhds_unique (hLHS_coord i) (hRHS_coord i)
  have hmem_star : Matrix.SymmFrobenius.outerSelf vStar ∈ maxEigOuterSet M :=
    ⟨vStar, hvStar_norm, hvec_star, rfl⟩
  let S := sSup ((fun X : Matrix.SymmFrobenius (Fin n) ↦ ⟪X, H⟫_ℝ) '' maxEigOuterSet M)
  have hbdd : BddAbove ((fun X : Matrix.SymmFrobenius (Fin n) ↦ ⟪X, H⟫_ℝ) '' maxEigOuterSet M) := by
    obtain ⟨B, hB⟩ := (isCompact_maxEigOuterSet M).isBounded.exists_norm_le
    refine ⟨B * ‖H‖, ?_⟩
    rintro _ ⟨X, hX, rfl⟩
    exact (real_inner_le_norm X H).trans (mul_le_mul_of_nonneg_right (hB X hX) (norm_nonneg H))
  have hstar_le_S : ⟪Matrix.SymmFrobenius.outerSelf vStar, H⟫_ℝ ≤ S :=
    le_csSup hbdd ⟨_, hmem_star, rfl⟩
  have hquad_le : ∀ k : ℕ, maxEig (M + δ k • H) - maxEig M ≤
      δ k * ⟪Matrix.SymmFrobenius.outerSelf (v k), H⟫_ℝ := fun k ↦ by
    have hlow := quadForm_le_maxEig M (v k)
    rw [hv1 k, one_pow, mul_one] at hlow
    have hsplit : (v k).ofLp ⬝ᵥ ((M + δ k • H).toMatrix *ᵥ (v k).ofLp) =
        (v k).ofLp ⬝ᵥ (M.toMatrix *ᵥ (v k).ofLp) +
          δ k * ⟪Matrix.SymmFrobenius.outerSelf (v k), H⟫_ℝ := by
      simp only [map_add, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul, Matrix.SymmFrobenius.inner_outerSelf_left]
    linarith [hvq k]
  have hdiv_gt : ∀ k : ℕ, S + ε < ⟪Matrix.SymmFrobenius.outerSelf (v k), H⟫_ℝ := fun k ↦ by
    have h1 : δ k * (S + ε) < δ k * ⟪Matrix.SymmFrobenius.outerSelf (v k), H⟫_ℝ :=
      by linarith [hδgt k, hquad_le k]
    exact lt_of_mul_lt_mul_left h1 (hδpos k).le
  have hinner_tend : Filter.Tendsto
      (fun k ↦ ⟪Matrix.SymmFrobenius.outerSelf (v (φ k)), H⟫_ℝ) Filter.atTop
      (nhds ⟪Matrix.SymmFrobenius.outerSelf vStar, H⟫_ℝ) :=
    (continuous_inner.comp (continuous_outerSelf.prodMk continuous_const)).continuousAt.tendsto.comp
      hv_tend
  have hlim_ge : S + ε ≤ ⟪Matrix.SymmFrobenius.outerSelf vStar, H⟫_ℝ :=
    ge_of_tendsto hinner_tend (Filter.Eventually.of_forall fun k ↦ (hdiv_gt (φ k)).le)
  linarith

private lemma dualPenalty_add_smul_sub_le_o [NeZero n]
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C : Matrix.SymmFrobenius (Fin n)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (y d : EuclideanSpace ℝ (Fin m)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      dualPenalty A b C ρ (y + δ • d) - dualPenalty A b C ρ y ≤
        δ * sSup ((fun g : EuclideanSpace ℝ (Fin m) ↦ ⟪g, d⟫_ℝ) '' subdiffPenaltySet A b C ρ y) +
          δ * ε := by
  intro ε hε
  let M : Matrix.SymmFrobenius (Fin n) := A.adjoint y - C
  let H : Matrix.SymmFrobenius (Fin n) := A.adjoint d
  let S := sdpSlack A C y
  have hSneg : -S = M := by simp [S, M, sdpSlack_def, neg_sub]
  have hm_eq : minEig S = -maxEig M := by rw [← hSneg, minEig_eq_neg_maxEig_neg]
  have hM_adj : ∀ δ : ℝ, A.adjoint (y + δ • d) - C = M + δ • H := fun δ ↦ by
    simp only [M, H, map_add, map_smul]; abel
  have hK_ne : (subdiffPenaltySet A b C ρ y).Nonempty := by
    obtain ⟨v, hv1, hvec, _⟩ := exists_unit_eigenvector_maxEig M
    let X₀ := Matrix.SymmFrobenius.outerSelf v
    have hX₀ : X₀ ∈ convexHull ℝ (maxEigOuterSet (-S)) :=
      subset_convexHull ℝ _ ⟨v, hv1, by simpa [hSneg] using hvec, rfl⟩
    dsimp only [subdiffPenaltySet]
    split_ifs with hlt hgt
    · exact ⟨-b + ρ • A X₀, X₀, hX₀, rfl⟩
    · exact ⟨-b, Set.mem_singleton _⟩
    · exact ⟨-b + (1 * ρ) • A X₀, 1, ⟨zero_le_one, le_rfl⟩, X₀, hX₀, rfl⟩
  have hK_bdd : BddAbove ((fun g : EuclideanSpace ℝ (Fin m) ↦ ⟪g, d⟫_ℝ) ''
      subdiffPenaltySet A b C ρ y) := by
    obtain ⟨B, hB⟩ := (isCompact_subdiffPenaltySet A b C ρ y).1.isBounded.exists_norm_le
    refine ⟨B * ‖d‖, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact (real_inner_le_norm g d).trans (mul_le_mul_of_nonneg_right (hB g hg) (norm_nonneg d))
  let sMax := sSup ((fun g : EuclideanSpace ℝ (Fin m) ↦ ⟪g, d⟫_ℝ) '' subdiffPenaltySet A b C ρ y)
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · refine ⟨1, zero_lt_one, fun δ hδ0 _ ↦ ?_⟩
    have hdiff : dualPenalty A b C 0 (y + δ • d) - dualPenalty A b C 0 y = δ * ⟪-b, d⟫_ℝ := by
      simp only [dualPenalty_def, zero_mul, add_zero, inner_add_right, inner_smul_right,
        inner_neg_left]
      ring
    have hmem : -b ∈ subdiffPenaltySet A b C 0 y := by
      obtain ⟨v, hv1, hvec, _⟩ := exists_unit_eigenvector_maxEig M
      have hX₀ : Matrix.SymmFrobenius.outerSelf v ∈ convexHull ℝ (maxEigOuterSet (-S)) :=
        subset_convexHull ℝ _ ⟨v, hv1, by simpa [hSneg] using hvec, rfl⟩
      dsimp only [subdiffPenaltySet]
      split_ifs
      · exact ⟨_, hX₀, by simp⟩
      · exact Set.mem_singleton _
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, _, hX₀, by simp⟩
    have hleS : ⟪-b, d⟫_ℝ ≤ sMax := le_csSup hK_bdd ⟨-b, hmem, rfl⟩
    have hmul := mul_le_mul_of_nonneg_left hleS hδ0.le
    linarith [mul_pos hδ0 hε]
  · rcases lt_trichotomy (maxEig M) 0 with hlt0 | heq0 | hgt0
    · have hmin_gt : 0 < minEig S := by linarith
      have hsub_eq : subdiffPenaltySet A b C ρ y = {-b} := by
        dsimp only [subdiffPenaltySet]
        split_ifs with h1
        · exfalso; linarith
        · rfl
      have hS_pos : sMax = ⟪-b, d⟫_ℝ := by
        simp [sMax, hsub_eq]
      have hU_open : IsOpen {N : Matrix.SymmFrobenius (Fin n) | maxEig N < 0} :=
        isOpen_Iio.preimage continuous_maxEig
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open M hlt0
      let δ₀ : ℝ := r / (‖H‖ + 1)
      have hδ₀_pos : 0 < δ₀ := div_pos hr_pos (by positivity)
      refine ⟨δ₀, hδ₀_pos, fun δ hδ0 hδle ↦ ?_⟩
      have hdist : dist (M + δ • H) M < r := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
        calc δ * ‖H‖ ≤ δ₀ * ‖H‖ := mul_le_mul_of_nonneg_right hδle (norm_nonneg H)
          _ = r * (‖H‖ / (‖H‖ + 1)) := by dsimp [δ₀]; ring
          _ < r * 1 := mul_lt_mul_of_pos_left
              (div_lt_one (by positivity) |>.mpr (lt_add_one _)) hr_pos
          _ = r := mul_one _
      have hneg_δ : maxEig (M + δ • H) < 0 := hr_sub hdist
      have hmp0 : maxEigPos (M + δ • H) = 0 := max_eq_right hneg_δ.le
      have hm0 : maxEigPos M = 0 := max_eq_right hlt0.le
      rw [dualPenalty_def, dualPenalty_def, hM_adj δ, hmp0, hm0, mul_zero, add_zero, add_zero,
        inner_add_right, inner_smul_right]
      have hs : sMax = -⟪b, d⟫_ℝ := by rw [hS_pos, inner_neg_left]
      change -(⟪b, y⟫_ℝ + δ * ⟪b, d⟫_ℝ) - -⟪b, y⟫_ℝ ≤ δ * sMax + δ * ε
      rw [hs]
      linarith [mul_pos hδ0 hε]
    · have hmin0 : minEig S = 0 := by linarith
      have hsub_eq : subdiffPenaltySet A b C ρ y =
          {g | ∃ β ∈ Set.Icc (0 : ℝ) 1,
            ∃ X ∈ convexHull ℝ (maxEigOuterSet (-S)), g = -b + (β * ρ) • A X} := by
        dsimp only [subdiffPenaltySet]
        split_ifs with h1 h2
        · exfalso; linarith
        · exfalso; linarith
        · rfl
      have hbddX : BddAbove ((fun X : Matrix.SymmFrobenius (Fin n) ↦ ⟪X, H⟫_ℝ) ''
          maxEigOuterSet M) := by
        obtain ⟨B, hB⟩ := (isCompact_maxEigOuterSet M).isBounded.exists_norm_le
        refine ⟨B * ‖H‖, ?_⟩
        rintro _ ⟨X, hX, rfl⟩
        exact (real_inner_le_norm X H).trans (mul_le_mul_of_nonneg_right (hB X hX) (norm_nonneg H))
      let σX := sSup ((fun X : Matrix.SymmFrobenius (Fin n) ↦ ⟪X, H⟫_ℝ) '' maxEigOuterSet M)
      have hneX : (maxEigOuterSet M).Nonempty := by
        obtain ⟨v, hv1, hvec, _⟩ := exists_unit_eigenvector_maxEig M
        exact ⟨_, v, hv1, hvec, rfl⟩
      have hbound_inner : ⟪-b, d⟫_ℝ ≤ sMax ∧ ⟪-b, d⟫_ℝ + ρ * σX ≤ sMax := by
        refine ⟨?_, ?_⟩
        · obtain ⟨X₀, hX₀⟩ := hneX
          have hmem0 : -b ∈ subdiffPenaltySet A b C ρ y := by
            rw [hsub_eq]
            exact ⟨0, ⟨le_rfl, zero_le_one⟩, X₀, subset_convexHull ℝ _ (by simpa [hSneg] using hX₀),
              by simp⟩
          exact le_csSup hK_bdd ⟨-b, hmem0, rfl⟩
        · suffices h : ∀ X ∈ maxEigOuterSet M, ⟪-b, d⟫_ℝ + ρ * ⟪X, H⟫_ℝ ≤ sMax by
            have hdiv : ∀ r ∈ (fun X : Matrix.SymmFrobenius (Fin n) ↦ ⟪X, H⟫_ℝ) ''
                maxEigOuterSet M, r ≤ (sMax - ⟪-b, d⟫_ℝ) / ρ := by
              rintro _ ⟨X, hX, rfl⟩
              exact (le_div_iff₀ hρ_pos).mpr (by linarith [h X hX])
            have hsle := csSup_le (hneX.image _) hdiv
            rw [le_div_iff₀ hρ_pos] at hsle
            linarith
          intro X hX
          have hmem1 : -b + ρ • A X ∈ subdiffPenaltySet A b C ρ y := by
            rw [hsub_eq]
            exact ⟨1, ⟨zero_le_one, le_rfl⟩, X, subset_convexHull ℝ _ (by simpa [hSneg] using hX),
              by simp⟩
          have hadj : ⟪A X, d⟫_ℝ = ⟪X, H⟫_ℝ :=
            (ContinuousLinearMap.adjoint_inner_right A X d).symm
          have hcs := le_csSup hK_bdd ⟨-b + ρ • A X, hmem1, rfl⟩
          change ⟪-b + ρ • A X, d⟫_ℝ ≤ sMax at hcs
          rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hadj] at hcs
          exact hcs
      obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := maxEig_add_smul_sub_le_o M H (ε / ρ) (div_pos hε hρ_pos)
      refine ⟨δ₀, hδ₀pos, fun δ hδ0 hδle ↦ ?_⟩
      have hmax_bound := hδ₀ δ hδ0 hδle
      rw [heq0, sub_zero] at hmax_bound
      have hm_pos : maxEigPos (M + δ • H) ≤ δ * max σX 0 + δ * (ε / ρ) := by
        rw [maxEigPos_def]
        refine max_le ?_ ?_
        · have hle : δ * σX ≤ δ * max σX 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hδ0.le
          change maxEig (M + δ • H) ≤ δ * σX + δ * (ε / ρ) at hmax_bound
          linarith
        · have h1 : 0 ≤ δ * max σX 0 := mul_nonneg hδ0.le (le_max_right _ _)
          have h2 : 0 ≤ δ * (ε / ρ) := by positivity
          linarith
      have hmul_ρ : ρ * maxEigPos (M + δ • H) ≤ δ * (ρ * max σX 0) + δ * ε := by
        have h1 := mul_le_mul_of_nonneg_left hm_pos hρ_pos.le
        have hrw : ρ * (δ * max σX 0 + δ * (ε / ρ)) = δ * (ρ * max σX 0) + δ * ε := by
          field_simp [hρ_pos.ne']
        linarith
      have hle_sMax : ⟪-b, d⟫_ℝ + ρ * max σX 0 ≤ sMax := by
        rcases le_total σX 0 with hσ | hσ
        · rw [max_eq_right hσ, mul_zero, add_zero]; exact hbound_inner.1
        · rw [max_eq_left hσ]; exact hbound_inner.2
      rw [dualPenalty_def, dualPenalty_def, hM_adj δ]
      have hm_y : maxEigPos (A.adjoint y - C) = 0 := by
        change maxEigPos M = 0
        rw [maxEigPos_def, heq0, max_self]
      rw [hm_y, mul_zero, add_zero]
      have hlin : -⟪b, y + δ • d⟫_ℝ - -⟪b, y⟫_ℝ = δ * ⟪-b, d⟫_ℝ := by
        rw [inner_add_right, inner_smul_right, inner_neg_left]; ring
      have hle_prod := mul_le_mul_of_nonneg_left hle_sMax hδ0.le
      linarith
    · have hmin_lt : minEig S < 0 := by linarith
      have hsub_eq : subdiffPenaltySet A b C ρ y =
          {g | ∃ X ∈ convexHull ℝ (maxEigOuterSet (-S)), g = -b + ρ • A X} := by
        dsimp only [subdiffPenaltySet]
        split_ifs with h1
        · rfl
        · exfalso; exact h1 hmin_lt
      have hbddX : BddAbove ((fun X : Matrix.SymmFrobenius (Fin n) ↦ ⟪X, H⟫_ℝ) ''
          maxEigOuterSet M) := by
        obtain ⟨B, hB⟩ := (isCompact_maxEigOuterSet M).isBounded.exists_norm_le
        refine ⟨B * ‖H‖, ?_⟩
        rintro _ ⟨X, hX, rfl⟩
        exact (real_inner_le_norm X H).trans (mul_le_mul_of_nonneg_right (hB X hX) (norm_nonneg H))
      let σX := sSup ((fun X : Matrix.SymmFrobenius (Fin n) ↦ ⟪X, H⟫_ℝ) '' maxEigOuterSet M)
      have hneX : (maxEigOuterSet M).Nonempty := by
        obtain ⟨v, hv1, hvec, _⟩ := exists_unit_eigenvector_maxEig M
        exact ⟨_, v, hv1, hvec, rfl⟩
      have hbound_inner : ⟪-b, d⟫_ℝ + ρ * σX ≤ sMax := by
        suffices h : ∀ X ∈ maxEigOuterSet M, ⟪-b, d⟫_ℝ + ρ * ⟪X, H⟫_ℝ ≤ sMax by
          have hdiv : ∀ r ∈ (fun X : Matrix.SymmFrobenius (Fin n) ↦ ⟪X, H⟫_ℝ) ''
              maxEigOuterSet M, r ≤ (sMax - ⟪-b, d⟫_ℝ) / ρ := by
            rintro _ ⟨X, hX, rfl⟩
            exact (le_div_iff₀ hρ_pos).mpr (by linarith [h X hX])
          have hsle := csSup_le (hneX.image _) hdiv
          rw [le_div_iff₀ hρ_pos] at hsle
          linarith
        intro X hX
        have hmem1 : -b + ρ • A X ∈ subdiffPenaltySet A b C ρ y := by
          rw [hsub_eq]
          exact ⟨X, subset_convexHull ℝ _ (by simpa [hSneg] using hX), rfl⟩
        have hadj : ⟪A X, d⟫_ℝ = ⟪X, H⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_right A X d).symm
        have hcs := le_csSup hK_bdd ⟨-b + ρ • A X, hmem1, rfl⟩
        change ⟪-b + ρ • A X, d⟫_ℝ ≤ sMax at hcs
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hadj] at hcs
        exact hcs
      have hU_open : IsOpen {N : Matrix.SymmFrobenius (Fin n) | 0 < maxEig N} :=
        isOpen_Ioi.preimage continuous_maxEig
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open M hgt0
      let δ₁ : ℝ := r / (‖H‖ + 1)
      have hδ₁_pos : 0 < δ₁ := div_pos hr_pos (by positivity)
      obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := maxEig_add_smul_sub_le_o M H (ε / ρ) (div_pos hε hρ_pos)
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂pos, fun δ hδ0 hδle ↦ ?_⟩
      have hdist : dist (M + δ • H) M < r := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
        calc δ * ‖H‖ ≤ δ₁ * ‖H‖ := mul_le_mul_of_nonneg_right (hδle.trans (min_le_left _ _))
              (norm_nonneg H)
          _ = r * (‖H‖ / (‖H‖ + 1)) := by dsimp [δ₁]; ring
          _ < r * 1 := mul_lt_mul_of_pos_left
              (div_lt_one (by positivity) |>.mpr (lt_add_one _)) hr_pos
          _ = r := mul_one _
      have hpos_δ : 0 < maxEig (M + δ • H) := hr_sub hdist
      have hmp_δ : maxEigPos (M + δ • H) = maxEig (M + δ • H) := max_eq_left hpos_δ.le
      have hmp_M : maxEigPos M = maxEig M := max_eq_left hgt0.le
      have hmax_bound := hδ₂ δ hδ0 (hδle.trans (min_le_right _ _))
      have hmul_ρ : ρ * (maxEig (M + δ • H) - maxEig M) ≤ δ * (ρ * σX) + δ * ε := by
        have h1 := mul_le_mul_of_nonneg_left hmax_bound hρ_pos.le
        have hrw : ρ * (δ * σX + δ * (ε / ρ)) = δ * (ρ * σX) + δ * ε := by
          field_simp [hρ_pos.ne']
        linarith
      rw [dualPenalty_def, dualPenalty_def, hM_adj δ, hmp_δ]
      change -⟪b, y + δ • d⟫_ℝ + ρ * maxEig (M + δ • H) -
          (-⟪b, y⟫_ℝ + ρ * maxEigPos M) ≤ δ * sMax + δ * ε
      rw [hmp_M]
      have hlin : -⟪b, y + δ • d⟫_ℝ - -⟪b, y⟫_ℝ = δ * ⟪-b, d⟫_ℝ := by
        rw [inner_add_right, inner_smul_right, inner_neg_left]; ring
      have hle_prod := mul_le_mul_of_nonneg_left hbound_inner hδ0.le
      linarith

/-- Exact characterization of convex subgradients of `dualPenalty A b C ρ`: for `0 ≤ ρ`,
`g ∈ subdiffPenaltySet A b C ρ y` if and only if `g` satisfies the subgradient inequality at `y`. -/
theorem mem_subdiffPenaltySet_iff_subgrad [NeZero n]
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C : Matrix.SymmFrobenius (Fin n)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {y g : EuclideanSpace ℝ (Fin m)} :
    g ∈ subdiffPenaltySet A b C ρ y ↔
      ∀ w : EuclideanSpace ℝ (Fin m),
        dualPenalty A b C ρ y + ⟪g, w - y⟫_ℝ ≤ dualPenalty A b C ρ w := by
  constructor
  · exact subgrad_of_mem_subdiffPenaltySet hρ
  · intro hg
    by_contra hg_not
    have ⟨hcomp, hconv⟩ := isCompact_subdiffPenaltySet A b C ρ y
    obtain ⟨ℓ, u, hK_lt, hu_lt_g⟩ :=
      geometric_hahn_banach_closed_point hconv hcomp.isClosed hg_not
    let d : EuclideanSpace ℝ (Fin m) := (InnerProductSpace.toDual ℝ _).symm ℓ
    have hd : ∀ v : EuclideanSpace ℝ (Fin m), ⟪v, d⟫_ℝ = ℓ v := fun v ↦ by
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    have hK_lt_d : ∀ g' ∈ subdiffPenaltySet A b C ρ y, ⟪g', d⟫_ℝ < u := fun g' hg' ↦ by
      rw [hd]
      exact hK_lt g' hg'
    have hu_lt_gd : u < ⟪g, d⟫_ℝ := by
      rw [hd]
      exact hu_lt_g
    have hK_ne : (subdiffPenaltySet A b C ρ y).Nonempty := by
      let S := sdpSlack A C y
      have hSneg : -S = A.adjoint y - C := by simp [S, sdpSlack_def, neg_sub]
      obtain ⟨v, hv1, hvec, _⟩ := exists_unit_eigenvector_maxEig (-S)
      let X₀ := Matrix.SymmFrobenius.outerSelf v
      have hX₀ : X₀ ∈ convexHull ℝ (maxEigOuterSet (-S)) :=
        subset_convexHull ℝ _ ⟨v, hv1, hvec, rfl⟩
      dsimp only [subdiffPenaltySet]
      split_ifs
      · exact ⟨-b + ρ • A X₀, X₀, hX₀, rfl⟩
      · exact ⟨-b, Set.mem_singleton _⟩
      · exact ⟨-b + (1 * ρ) • A X₀, 1, ⟨zero_le_one, le_rfl⟩, X₀, hX₀, rfl⟩
    let sMax := sSup ((fun g' : EuclideanSpace ℝ (Fin m) ↦ ⟪g', d⟫_ℝ) ''
      subdiffPenaltySet A b C ρ y)
    have himg_comp : IsCompact ((fun g' : EuclideanSpace ℝ (Fin m) ↦ ⟪g', d⟫_ℝ) ''
        subdiffPenaltySet A b C ρ y) :=
      hcomp.image (continuous_inner.comp (continuous_id.prodMk continuous_const))
    obtain ⟨g₀, hg₀_mem, hg₀_eq⟩ := himg_comp.exists_isMaxOn (hK_ne.image _) continuousOn_id
    have hsMax_eq : sMax = g₀ :=
      le_antisymm (csSup_le (hK_ne.image _) fun x hx ↦ hg₀_eq hx)
        (le_csSup himg_comp.bddAbove hg₀_mem)
    have hgap : sMax < ⟪g, d⟫_ℝ := by
      obtain ⟨g', hg', hinner'⟩ := hg₀_mem
      have hs : sMax < u := by rw [hsMax_eq, ← hinner']; exact hK_lt_d g' hg'
      exact hs.trans hu_lt_gd
    let ε : ℝ := (⟪g, d⟫_ℝ - sMax) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := dualPenalty_add_smul_sub_le_o (n := n) hρ y d ε hε
    have hsub := hg (y + δ₀ • d)
    have hupper := hδ₀ δ₀ hδ₀_pos le_rfl
    have hdiff_sub : δ₀ * ⟪g, d⟫_ℝ ≤
        dualPenalty A b C ρ (y + δ₀ • d) - dualPenalty A b C ρ y := by
      rw [add_sub_cancel_left, inner_smul_right] at hsub
      linarith
    have hcontra : δ₀ * ⟪g, d⟫_ℝ ≤ δ₀ * sMax + δ₀ * ε := hdiff_sub.trans hupper
    have hcontra' : ⟪g, d⟫_ℝ ≤ sMax + ε := by
      have hneg := sub_nonneg.mpr hcontra
      have hfac : δ₀ * (sMax + ε - ⟪g, d⟫_ℝ) = δ₀ * sMax + δ₀ * ε - δ₀ * ⟪g, d⟫_ℝ := by ring
      rw [← hfac] at hneg
      have hpos_rhs : 0 ≤ sMax + ε - ⟪g, d⟫_ℝ := by
        exact (mul_nonneg_iff_of_pos_left hδ₀_pos).mp hneg
      linarith
    dsimp [ε] at hcontra'
    linarith

end Subdifferential

/-! ### 3. Lipschitz continuity of the dual penalty function (Lemma 4.2) -/

section Lipschitz

variable {m n : ℕ}

/-- **Lemma 4.2** (`jcm_template.tex:587–604`): the exact dual penalty function
$F(y) = -b^T y + \rho \max\{\lambda_{\max}(\mathcal{A}^T y - C), 0\}$ is
`(\|b\| + \rho \|A.adjoint\|)`-Lipschitz continuous on `EuclideanSpace ℝ (Fin m)` for `0 ≤ ρ`
(note `‖A.adjoint‖ = ‖A‖` is the operator norm `A_{op}` of `A` and `A^T`). -/
theorem lipschitz_dualPenalty [NeZero n]
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    |dualPenalty A b C ρ x - dualPenalty A b C ρ y| ≤ (‖b‖ + ρ * ‖A.adjoint‖) * ‖x - y‖ := by
  rw [dualPenalty_def, dualPenalty_def]
  have hlin : |-⟪b, x⟫_ℝ + ⟪b, y⟫_ℝ| ≤ ‖b‖ * ‖x - y‖ := by
    rw [show -⟪b, x⟫_ℝ + ⟪b, y⟫_ℝ = -⟪b, x - y⟫_ℝ by rw [inner_sub_right]; ring, abs_neg]
    exact abs_real_inner_le_norm b (x - y)
  have hmaxpos : |maxEigPos (A.adjoint x - C) - maxEigPos (A.adjoint y - C)| ≤
      |maxEig (A.adjoint x - C) - maxEig (A.adjoint y - C)| := by
    simp only [maxEigPos_def]
    rcases le_total (maxEig (A.adjoint x - C)) 0 with hx | hx <;>
        rcases le_total (maxEig (A.adjoint y - C)) 0 with hy | hy
    · rw [max_eq_right hx, max_eq_right hy, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy]
      have h1 : maxEig (A.adjoint y - C) ≤ maxEig (A.adjoint y - C) - maxEig (A.adjoint x - C) := by
        linarith
      exact h1.trans (le_abs_self _ |>.trans (by rw [abs_sub_comm]))
    · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx]
      have h1 : maxEig (A.adjoint x - C) ≤ maxEig (A.adjoint x - C) - maxEig (A.adjoint y - C) := by
        linarith
      exact h1.trans (le_abs_self _)
    · rw [max_eq_left hx, max_eq_left hy]
  open scoped Matrix.Norms.L2Operator in
  have hweyl : |maxEig (A.adjoint x - C) - maxEig (A.adjoint y - C)| ≤
      ‖A.adjoint‖ * ‖x - y‖ := by
    have h1 := abs_maxEig_sub_le_opNorm (A.adjoint x - C) (A.adjoint y - C)
    have hdiff : (A.adjoint x - C) - (A.adjoint y - C) = A.adjoint (x - y) := by
      rw [map_sub]; abel
    rw [hdiff] at h1
    have h2 : ‖(A.adjoint (x - y)).toMatrix‖ ≤ ‖A.adjoint (x - y)‖ :=
      l2_opNorm_le_norm_symmFrobenius _
    exact h1.trans (h2.trans (A.adjoint.le_opNorm (x - y)))
  have htri : |(-⟪b, x⟫_ℝ + ρ * maxEigPos (A.adjoint x - C)) -
        (-⟪b, y⟫_ℝ + ρ * maxEigPos (A.adjoint y - C))| ≤
      |-⟪b, x⟫_ℝ + ⟪b, y⟫_ℝ| + ρ * |maxEigPos (A.adjoint x - C) - maxEigPos (A.adjoint y - C)| := by
    have hrw : (-⟪b, x⟫_ℝ + ρ * maxEigPos (A.adjoint x - C)) -
          (-⟪b, y⟫_ℝ + ρ * maxEigPos (A.adjoint y - C)) =
        (-⟪b, x⟫_ℝ + ⟪b, y⟫_ℝ) +
          ρ * (maxEigPos (A.adjoint x - C) - maxEigPos (A.adjoint y - C)) := by ring
    rw [hrw]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_of_nonneg hρ]
  calc |(-⟪b, x⟫_ℝ + ρ * maxEigPos (A.adjoint x - C)) -
          (-⟪b, y⟫_ℝ + ρ * maxEigPos (A.adjoint y - C))|
      ≤ |-⟪b, x⟫_ℝ + ⟪b, y⟫_ℝ| +
          ρ * |maxEigPos (A.adjoint x - C) - maxEigPos (A.adjoint y - C)| := htri
    _ ≤ ‖b‖ * ‖x - y‖ + ρ * (‖A.adjoint‖ * ‖x - y‖) :=
        add_le_add hlin (mul_le_mul_of_nonneg_left (hmaxpos.trans hweyl) hρ)
    _ = (‖b‖ + ρ * ‖A.adjoint‖) * ‖x - y‖ := by ring

end Lipschitz

/-! ### 4. Concrete nontrivial Fin 2 witness -/

section Witness

/-- Concrete nontrivial `Fin 2` witness verifying Theorem 2.1 (`exact_penalty_dual_sdp`),
the subdifferential inclusion (`neg_b_mem_subgrad_of_maxEig_nonpos`),
and Lemma 4.2 (`lipschitz_dualPenalty`). -/
theorem finTwo_exact_penalty_witness :
    let A : Matrix.SymmFrobenius (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      sdpConstraintOp ![Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let C : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
    let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    (∀ y' : EuclideanSpace ℝ (Fin 1), dualPenalty A b C 2 yStar ≤ dualPenalty A b C 2 y') ∧
      dualPenalty A b C 2 yStar = 0 ∧
      (∀ w : EuclideanSpace ℝ (Fin 1),
        dualPenalty A b C 2 yStar + ⟪-b, w - yStar⟫_ℝ ≤ dualPenalty A b C 2 w) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 1),
        |dualPenalty A b C 2 x - dualPenalty A b C 2 y| ≤
          (‖b‖ + 2 * ‖A.adjoint‖) * ‖x - y‖) := by
  let A : Matrix.SymmFrobenius (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    sdpConstraintOp ![Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let C : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
  have hA0_00 : ⟪Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0,
      Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0⟫_ℝ = 1 := by
    rw [Matrix.SymmFrobenius.inner_symmSingle_self_left]
    simp
  have hA0_11 : ⟪Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0,
      Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1⟫_ℝ = 0 := by
    rw [Matrix.SymmFrobenius.inner_symmSingle_self_right]
    simp [Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hP : HasPrimalSlater A b := by
    let X₀ : Matrix.SymmFrobenius (Fin 2) :=
      Matrix.SymmFrobenius.symmSingle 0 0 + Matrix.SymmFrobenius.symmSingle 1 1
    refine ⟨X₀, ?_, ?_⟩
    · ext i; fin_cases i
      change (sdpConstraintOp ![Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0] X₀).ofLp 0 =
        b.ofLp 0
      rw [sdpConstraintOp_apply, Matrix.cons_val_fin_one, inner_add_right, hA0_00, hA0_11, add_zero]
      simp [b]
    · have hX₀_eq : X₀.toMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [X₀, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
      rw [hX₀_eq]
      exact Matrix.PosDef.one
  have hD : HasDualSlater A C := by
    let y₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    refine ⟨y₀, sdpSlack A C y₀, rfl, ?_⟩
    have hS₀_eq : (sdpSlack A C y₀).toMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [sdpSlack_def, adjoint_sdpConstraintOp_apply]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [y₀, C, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    rw [hS₀_eq]
    exact Matrix.PosDef.one
  have hρ : ∀ XStar : Matrix.SymmFrobenius (Fin 2),
      IsPrimalOptimal A b C XStar → XStar.toMatrix.trace < 2 := by
    intro XStar hXopt
    have h00 : XStar.toMatrix 0 0 = 1 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hXopt.1.1
      change (sdpConstraintOp ![Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0] XStar).ofLp 0 =
        b.ofLp 0 at h
      rw [sdpConstraintOp_apply, Matrix.cons_val_fin_one,
        Matrix.SymmFrobenius.inner_symmSingle_self_left] at h
      simpa [b] using h
    have h11 : XStar.toMatrix 1 1 = 0 := by
      have hfeas_X : IsPrimalFeasible A b (Matrix.SymmFrobenius.symmSingle 0 0) := by
        refine ⟨?_, Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self 0⟩
        ext i; fin_cases i
        change (sdpConstraintOp ![Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0] _).ofLp 0 =
          b.ofLp 0
        rw [sdpConstraintOp_apply, Matrix.cons_val_fin_one, hA0_00]
        simp [b]
      have hle := hXopt.2 _ hfeas_X
      rw [Matrix.SymmFrobenius.inner_symmSingle_self_left,
        Matrix.SymmFrobenius.inner_symmSingle_self_left] at hle
      have h00_00 : (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0).toMatrix 1 1 = 0 := by
        simp [Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
      rw [h00_00] at hle
      have h11_nn : 0 ≤ XStar.toMatrix 1 1 := hXopt.1.2.diag_nonneg
      linarith
    have htr : XStar.toMatrix.trace = 1 := by
      simp [Matrix.trace, Fin.sum_univ_two, h00, h11]
    linarith
  have hYopt : IsDualOptimal A b C yStar (sdpSlack A C yStar) := by
    refine ⟨⟨rfl, ?_⟩, fun y' S' hfeas' ↦ ?_⟩
    · have hS_eq : (sdpSlack A C yStar).toMatrix =
          (Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1).toMatrix := by
        rw [sdpSlack_def, adjoint_sdpConstraintOp_apply]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [yStar, C, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
      rw [hS_eq]
      exact Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self 1
    · have hinner_y : ⟪b, yStar⟫_ℝ = 0 := by
        simp [yStar, PiLp.inner_apply]
      have hinner_y' : ⟪b, y'⟫_ℝ ≤ 0 := by
        have hadj : (sdpSlack A C y').toMatrix 0 0 = -y'.ofLp 0 := by
          rw [sdpSlack_def, adjoint_sdpConstraintOp_apply]
          simp [C, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
        have h00_nn : 0 ≤ (sdpSlack A C y').toMatrix 0 0 := by
          rw [hfeas'.1] at *; exact (hfeas'.1 ▸ hfeas'.2).diag_nonneg
        have hy'0 : y'.ofLp 0 ≤ 0 := by linarith
        simp [b, PiLp.inner_apply, hy'0]
      linarith
  have hmin := dualPenalty_min_eq_dualOpt hP hD hρ hYopt
  have hyStar_val : dualPenalty A b C 2 yStar = 0 := by
    rw [hmin.2]
    simp [yStar, PiLp.inner_apply]
  have hsubgrad : ∀ w : EuclideanSpace ℝ (Fin 1),
      dualPenalty A b C 2 yStar + ⟪-b, w - yStar⟫_ℝ ≤ dualPenalty A b C 2 w := by
    apply neg_b_mem_subgrad_of_maxEig_nonpos (by norm_num : (0 : ℝ) ≤ 2)
    have hmax_le : maxEig (A.adjoint yStar - C) = -minEig (sdpSlack A C yStar) := by
      rw [minEig_eq_neg_maxEig_neg, neg_neg, sdpSlack_def, neg_sub]
    rw [hmax_le]
    linarith [(posSemidef_iff_minEig_nonneg _).mp hYopt.1.2]
  exact ⟨hmin.1, hyStar_val, hsubgrad, lipschitz_dualPenalty A b C (by norm_num)⟩

end Witness

end Papers.arxiv_2510_12374

