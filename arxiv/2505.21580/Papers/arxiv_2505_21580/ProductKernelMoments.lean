module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anum Fatima, Gesine Reinert, "A Pure
   Hypothesis Test for Inhomogeneous Random Graph Models Based on a Kernelised Stein
   Discrepancy", arXiv:2505.21580 (v3), https://arxiv.org/abs/2505.21580. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2505_21580.ProductKernel

import Mathlib.Probability.Independence.Integration
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Edge Independence, Stein Kernel Moments, Hoeffding Decomposition, and Exact Variance

This module formalizes mutual independence of non-diagonal edge indicators under
`SimpleGraph.inhomogeneousRandomMeasure`, exact moments and covariances of single-site Stein
factors and of the Stein kernel Gram matrix `irgSteinKernelMatrix`, and the exact expectation,
centered orthogonal Hoeffding decomposition, and exact variance formula for `irgGKSSSq` from Anum
Fatima and Gesine Reinert, *A Pure Hypothesis Test for Inhomogeneous Random Graph Models Based on
a Kernelised Stein Discrepancy* (`arXiv:2505.21580v3`).

## Main declarations

- **Edge independence and single-site moments**:
  `edgeBool`, `iIndepSet_edgeSet_inhomogeneousRandomMeasure`,
  `iIndepFun_edgeBool_inhomogeneousRandomMeasure`,
  `iIndepFun_comp_edgeBool_inhomogeneousRandomMeasure`, `iIndepFun_irgSiteFactor`,
  `iIndepFun_irgSiteCentered`, `integral_irgSiteCentered`, `integral_sq_irgSiteCentered`,
  `variance_irgSiteCentered`, `integral_irgSiteFactor`, `integral_sq_irgSiteFactor`,
  `variance_irgSiteFactor`, `integral_cube_irgSiteFactor`.
- **Stein kernel Gram matrix moments and covariances**:
  `integral_irgSteinKernelMatrix_of_ne`, `integral_sq_irgSteinKernelMatrix_of_ne`,
  `variance_irgSteinKernelMatrix_of_ne`,
  `variance_irgSteinKernelMatrix_gaussianGraphRKHS_half_eq_zero`,
  `cov_irgSteinKernelMatrix_of_disjoint`, `cov_irgSteinKernelMatrix_of_distinct`,
  `integral_irgSteinKernelMatrix_diag`, `variance_irgSteinKernelMatrix_diag`,
  `cov_irgSteinKernelMatrix_diag_offDiag`.
- **Expectation, Hoeffding decomposition, and exact variance of `irgGKSSSq`**:
  `irgLinearCoeff`, `integral_irgGKSSSq`, `irgGKSSSq_hoeffding_decomp`, `variance_irgGKSSSq_eq`.

## Source correspondence

`Paper_arXiv.tex` (`arXiv:2505.21580v3`):
- Section A (`\eqref{eq:moments}`–`\eqref{eq:3rdmomf}`, lines 783–795): `integral_irgSiteFactor`,
  `variance_irgSiteFactor`, `integral_sq_irgSiteFactor`, `integral_cube_irgSiteFactor`.
- Section A (`\eqref{eq:meanh}`–`\eqref{eq:varss}` and lines 826–844):
  `integral_irgSteinKernelMatrix_of_ne`, `integral_sq_irgSteinKernelMatrix_of_ne`,
  `variance_irgSteinKernelMatrix_of_ne`, `cov_irgSteinKernelMatrix_of_disjoint`,
  `cov_irgSteinKernelMatrix_of_distinct`, `integral_irgSteinKernelMatrix_diag`,
  `variance_irgSteinKernelMatrix_diag`, `cov_irgSteinKernelMatrix_diag_offDiag`,
  `integral_irgGKSSSq`, `irgGKSSSq_hoeffding_decomp`, `variance_irgGKSSSq_eq`.

## Formalization Notes

1. In `arXiv:2505.21580v3` Section A `\eqref{eq:var}` (p. 15, lines 806–808) and line 841,
   squaring `\eqref{eq:meanh}` (`4 p_s (1 - p_s) p_{s'} (1 - p_{s'}) d_s d_{s'}`) gives coefficient
   `16` rather than `4` inside `{1 - 16 p_s (1 - p_s) p_{s'} (1 - p_{s'})}`: at `p_s = p_{s'} = 1/2`
   (`s ≠ s'`), `h_X(s, s')` is deterministically constant with zero variance
   (`variance_irgSteinKernelMatrix_gaussianGraphRKHS_half_eq_zero`), whereas `{1 - 4 (1/4)(1/4)} =
   3/4 ≠ 0`. The exact off-diagonal variance is proved in `variance_irgSteinKernelMatrix_of_ne`.
2. In `arXiv:2505.21580v3` Section A `\eqref{eq:meanss}`–`\eqref{eq:varss}` and lines 826–844
   (p. 15), the diagonal moments propagate the signed `\eqref{eq:equals}` formula and line 828
   treats `h_X(s, s)` as `f(X_s)^2`. The exact diagonal moments and `N^4 Var(IRG-gKSS^2)` identity
   are proved in `integral_irgSteinKernelMatrix_diag`, `variance_irgSteinKernelMatrix_diag`,
   `cov_irgSteinKernelMatrix_diag_offDiag`, and `variance_irgGKSSSq_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2505_21580

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset InnerProductSpace

/-! ### 1. Edge Independence and Single-Site Moments -/

section IndependenceAndSiteMoments

/-- Boolean edge indicator `1_{s ∈ E(G)}` of unordered vertex pair `s` in `G`. -/
noncomputable def edgeBool {V : Type*} (s : Sym2 V) (G : SimpleGraph V) : Bool :=
  let _ := Classical.propDecidable (s ∈ G.edgeSet)
  decide (s ∈ G.edgeSet)

/-- `edgeBool s G` agrees with `decide (s ∈ G.edgeSet)` for any `[Decidable (s ∈ G.edgeSet)]`. -/
@[simp]
theorem edgeBool_eq_decide {V : Type*} (s : Sym2 V) (G : SimpleGraph V)
    [Decidable (s ∈ G.edgeSet)] :
    edgeBool s G = decide (s ∈ G.edgeSet) := by
  unfold edgeBool
  by_cases hs : s ∈ G.edgeSet <;> simp [hs]

/-- Mutual independence of the edge events `{G | e ∈ G.edgeSet}` across `e ∈ nonDiagSym2Finset V`
under `inhomogeneousRandomMeasure V p`. -/
theorem iIndepSet_edgeSet_inhomogeneousRandomMeasure (V : Type*) [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) :
    iIndepSet (fun e : nonDiagSym2Finset V ↦ {G : SimpleGraph V | e.1 ∈ G.edgeSet})
      (inhomogeneousRandomMeasure V p) := by
  rw [iIndepSet_iff_meas_biInter (fun _ ↦ MeasurableSet.of_discrete)]
  intro S
  have hset : (⋂ e ∈ S, {G : SimpleGraph V | e.1 ∈ G.edgeSet}) =
      {G : SimpleGraph V | (∀ s ∈ S.image Subtype.val, s ∈ G.edgeSet) ∧
        (∀ s ∈ (∅ : Finset (Sym2 V)), s ∉ G.edgeSet)} := by
    ext G; simp
  rw [hset, inhomogeneousRandomMeasure_cylinder p
    (fun s hs ↦ by
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hs
      exact mem_nonDiagSym2Finset_iff.mp e.2)
    (fun _ h ↦ (Finset.notMem_empty _ h).elim) (Finset.disjoint_empty_right _)]
  simp only [Finset.prod_empty, mul_one]
  rw [Finset.prod_image (fun _ _ _ _ h ↦ Subtype.ext h),
    ENNReal.ofReal_prod_of_nonneg (fun e _ ↦ (p e.1).2.1)]
  exact Finset.prod_congr rfl fun e _ ↦
    (inhomogeneousRandomMeasure_edge_mem p (mem_nonDiagSym2Finset_iff.mp e.2)).symm

/-- Mutual independence of the Boolean edge indicators `edgeBool e.1` across
`e ∈ nonDiagSym2Finset V` under `inhomogeneousRandomMeasure V p`. -/
theorem iIndepFun_edgeBool_inhomogeneousRandomMeasure (V : Type*) [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) :
    iIndepFun (fun (e : nonDiagSym2Finset V) (G : SimpleGraph V) ↦ edgeBool e.1 G)
      (inhomogeneousRandomMeasure V p) := by
  have hind := (iIndepSet_edgeSet_inhomogeneousRandomMeasure V p).iIndepFun_indicator
    (β := ℕ) (m := inferInstance)
  have hcomp := hind.comp (fun _ (x : ℕ) ↦ decide (x = 1)) (fun _ ↦ Measurable.of_discrete)
  refine hcomp.congr fun e ↦ Filter.Eventually.of_forall fun G ↦ ?_
  classical
  by_cases he : e.1 ∈ G.edgeSet <;> simp [Function.comp_apply, Set.indicator, he]

/-- Coordinatewise transformations `G ↦ φ e.1 (edgeBool e.1 G)` across `e ∈ nonDiagSym2Finset V`
are mutually independent under `inhomogeneousRandomMeasure V p`. -/
theorem iIndepFun_comp_edgeBool_inhomogeneousRandomMeasure {V : Type*} [Fintype V] [DecidableEq V]
    {α : Type*} [MeasurableSpace α] (p : Sym2 V → unitInterval) (φ : Sym2 V → Bool → α) :
    iIndepFun (fun (e : nonDiagSym2Finset V) (G : SimpleGraph V) ↦ φ e.1 (edgeBool e.1 G))
      (inhomogeneousRandomMeasure V p) :=
  (iIndepFun_edgeBool_inhomogeneousRandomMeasure V p).comp (fun e b ↦ φ e.1 b)
    (fun _ ↦ Measurable.of_discrete)

private lemma integral_comp_edgeBool {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {s : Sym2 V} (hs : ¬ s.IsDiag) (φ : Bool → ℝ) :
    ∫ G, φ (edgeBool s G) ∂(inhomogeneousRandomMeasure V p) =
      (1 - (p s : ℝ)) * φ false + (p s : ℝ) * φ true := by
  have hrew : (fun G : SimpleGraph V ↦ φ (edgeBool s G)) =
      fun G ↦ φ false +
        (φ true - φ false) * ({G' : SimpleGraph V | s ∈ G'.edgeSet}).indicator 1 G := by
    ext G; classical
    by_cases hG : s ∈ G.edgeSet <;> simp [hG]
  rw [hrew, integral_add (integrable_const _) Integrable.of_finite, integral_const,
    integral_const_mul, integral_indicator_one MeasurableSet.of_discrete,
    inhomogeneousRandomMeasure_real_edge_mem p hs, probReal_univ, one_smul]
  ring

private lemma irgSiteFactor_eq_comp_edgeBool {V : Type*}
    (H_s : Sym2 V → Type*) [∀ s, NormedAddCommGroup (H_s s)]
    [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
    [∀ s, RKHS ℝ (H_s s) Bool ℝ] (p : Sym2 V → unitInterval) (s : Sym2 V)
    (G : SimpleGraph V) :
    irgSiteFactor H_s p s G =
      siteKernelDiff H_s s *
        ((p s : ℝ) + (if edgeBool s G then 1 else 0) * (1 - 2 * (p s : ℝ))) := by
  classical
  rw [irgSiteFactor_def, edgeBool_eq_decide]
  by_cases hs : s ∈ G.edgeSet <;> simp [hs]

private lemma irgSiteCentered_eq_comp_edgeBool {V : Type*}
    (H_s : Sym2 V → Type*) [∀ s, NormedAddCommGroup (H_s s)]
    [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
    [∀ s, RKHS ℝ (H_s s) Bool ℝ] (p : Sym2 V → unitInterval) (s : Sym2 V)
    (G : SimpleGraph V) :
    irgSiteCentered H_s p s G =
      siteKernelDiff H_s s * (1 - 2 * (p s : ℝ)) *
        ((if edgeBool s G then 1 else 0) - (p s : ℝ)) := by
  classical
  rw [irgSiteCentered_def, edgeBool_eq_decide]
  by_cases hs : s ∈ G.edgeSet <;> simp [hs]

section SiteRV

variable {V : Type*} [Fintype V]
  (H_s : Sym2 V → Type*) [∀ s, NormedAddCommGroup (H_s s)]
  [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
  [∀ s, RKHS ℝ (H_s s) Bool ℝ]

/-- Mutual independence of `irgSiteFactor H_s p e.1` across `e ∈ nonDiagSym2Finset V`. -/
theorem iIndepFun_irgSiteFactor [DecidableEq V] (p : Sym2 V → unitInterval) :
    iIndepFun (fun e : nonDiagSym2Finset V ↦ irgSiteFactor H_s p e.1)
      (inhomogeneousRandomMeasure V p) := by
  refine (iIndepFun_comp_edgeBool_inhomogeneousRandomMeasure p
    (fun s b ↦ siteKernelDiff H_s s *
      ((p s : ℝ) + (if b then 1 else 0) * (1 - 2 * (p s : ℝ))))).congr fun e ↦
    Filter.Eventually.of_forall fun G ↦ (irgSiteFactor_eq_comp_edgeBool H_s p e.1 G).symm

/-- Mutual independence of `irgSiteCentered H_s p e.1` across `e ∈ nonDiagSym2Finset V`. -/
theorem iIndepFun_irgSiteCentered [DecidableEq V] (p : Sym2 V → unitInterval) :
    iIndepFun (fun e : nonDiagSym2Finset V ↦ irgSiteCentered H_s p e.1)
      (inhomogeneousRandomMeasure V p) := by
  refine (iIndepFun_comp_edgeBool_inhomogeneousRandomMeasure p
    (fun s b ↦ siteKernelDiff H_s s * (1 - 2 * (p s : ℝ)) *
      ((if b then 1 else 0) - (p s : ℝ)))).congr fun e ↦
    Filter.Eventually.of_forall fun G ↦ (irgSiteCentered_eq_comp_edgeBool H_s p e.1 G).symm

/-- `irgSiteCentered H_s p s` has zero mean under `inhomogeneousRandomMeasure V p`. -/
theorem integral_irgSiteCentered (p : Sym2 V → unitInterval) {s : Sym2 V} (hs : ¬ s.IsDiag) :
    ∫ G, irgSiteCentered H_s p s G ∂(inhomogeneousRandomMeasure V p) = 0 := by
  simp_rw [irgSiteCentered_eq_comp_edgeBool]
  rw [integral_comp_edgeBool p hs
    (fun b ↦ siteKernelDiff H_s s * (1 - 2 * (p s : ℝ)) * ((if b then 1 else 0) - (p s : ℝ)))]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- Second moment of `irgSiteCentered H_s p s`. -/
theorem integral_sq_irgSiteCentered (p : Sym2 V → unitInterval) {s : Sym2 V} (hs : ¬ s.IsDiag) :
    ∫ G, (irgSiteCentered H_s p s G) ^ 2 ∂(inhomogeneousRandomMeasure V p) =
      (siteKernelDiff H_s s) ^ 2 * (1 - 2 * (p s : ℝ)) ^ 2 * ((p s : ℝ) * (1 - (p s : ℝ))) := by
  simp_rw [irgSiteCentered_eq_comp_edgeBool]
  rw [integral_comp_edgeBool p hs
    (fun b ↦ (siteKernelDiff H_s s * (1 - 2 * (p s : ℝ)) *
      ((if b then 1 else 0) - (p s : ℝ))) ^ 2)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- Exact variance of `irgSiteCentered H_s p s`. -/
theorem variance_irgSiteCentered (p : Sym2 V → unitInterval) {s : Sym2 V} (hs : ¬ s.IsDiag) :
    variance (irgSiteCentered H_s p s) (inhomogeneousRandomMeasure V p) =
      (siteKernelDiff H_s s) ^ 2 * (1 - 2 * (p s : ℝ)) ^ 2 * ((p s : ℝ) * (1 - (p s : ℝ))) := by
  rw [variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable
    (integral_irgSiteCentered H_s p hs), integral_sq_irgSiteCentered H_s p hs]

/-- Exact mean `𝔼[f_s(X)] = 2 p_s (1 - p_s) (l_s(1, 0) - 1)`. -/
theorem integral_irgSiteFactor (p : Sym2 V → unitInterval) {s : Sym2 V} (hs : ¬ s.IsDiag) :
    ∫ G, irgSiteFactor H_s p s G ∂(inhomogeneousRandomMeasure V p) =
      2 * (p s : ℝ) * (1 - (p s : ℝ)) * siteKernelDiff H_s s := by
  simp_rw [irgSiteFactor_eq_comp_edgeBool]
  rw [integral_comp_edgeBool p hs
    (fun b ↦ siteKernelDiff H_s s * ((p s : ℝ) + (if b then 1 else 0) * (1 - 2 * (p s : ℝ))))]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- Exact second moment `𝔼[f_s(X)²] = (l_s(1, 0) - 1)² p_s (1 - p_s)`. -/
theorem integral_sq_irgSiteFactor (p : Sym2 V → unitInterval) {s : Sym2 V} (hs : ¬ s.IsDiag) :
    ∫ G, (irgSiteFactor H_s p s G) ^ 2 ∂(inhomogeneousRandomMeasure V p) =
      (siteKernelDiff H_s s) ^ 2 * (p s : ℝ) * (1 - (p s : ℝ)) := by
  simp_rw [irgSiteFactor_eq_comp_edgeBool]
  rw [integral_comp_edgeBool p hs
    (fun b ↦ (siteKernelDiff H_s s *
      ((p s : ℝ) + (if b then 1 else 0) * (1 - 2 * (p s : ℝ)))) ^ 2)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- Exact variance `Var(f_s(X)) = (l_s(1, 0) - 1)² (1 - 2 p_s)² p_s (1 - p_s)`. -/
theorem variance_irgSiteFactor (p : Sym2 V → unitInterval) {s : Sym2 V} (hs : ¬ s.IsDiag) :
    variance (irgSiteFactor H_s p s) (inhomogeneousRandomMeasure V p) =
      (siteKernelDiff H_s s) ^ 2 * (1 - 2 * (p s : ℝ)) ^ 2 * ((p s : ℝ) * (1 - (p s : ℝ))) := by
  rw [variance_eq_sub MemLp.of_discrete]
  change (∫ G, (irgSiteFactor H_s p s G) ^ 2 ∂(inhomogeneousRandomMeasure V p)) -
    (∫ G, irgSiteFactor H_s p s G ∂(inhomogeneousRandomMeasure V p)) ^ 2 = _
  rw [integral_sq_irgSiteFactor H_s p hs, integral_irgSiteFactor H_s p hs]
  ring

/-- Exact third moment `𝔼[f_s(X)³] = (l_s(1, 0) - 1)³ p_s (1 - p_s) ((1 - p_s)² + p_s²)`. -/
theorem integral_cube_irgSiteFactor (p : Sym2 V → unitInterval) {s : Sym2 V} (hs : ¬ s.IsDiag) :
    ∫ G, (irgSiteFactor H_s p s G) ^ 3 ∂(inhomogeneousRandomMeasure V p) =
      (siteKernelDiff H_s s) ^ 3 * (p s : ℝ) * (1 - (p s : ℝ)) *
        ((1 - (p s : ℝ)) ^ 2 + (p s : ℝ) ^ 2) := by
  simp_rw [irgSiteFactor_eq_comp_edgeBool]
  rw [integral_comp_edgeBool p hs
    (fun b ↦ (siteKernelDiff H_s s *
      ((p s : ℝ) + (if b then 1 else 0) * (1 - 2 * (p s : ℝ)))) ^ 3)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

private lemma integral_prod_pow_irgSiteCentered [DecidableEq V] (p : Sym2 V → unitInterval)
    (k : nonDiagSym2Finset V → ℕ) :
    ∫ G, (∏ e : nonDiagSym2Finset V, irgSiteCentered H_s p e.1 G ^ k e)
      ∂(inhomogeneousRandomMeasure V p) =
      ∏ e : nonDiagSym2Finset V,
        ∫ G, irgSiteCentered H_s p e.1 G ^ k e ∂(inhomogeneousRandomMeasure V p) := by
  have hind := (iIndepFun_irgSiteCentered H_s p).comp (fun e (x : ℝ) ↦ x ^ k e)
    (fun e ↦ (continuous_pow (k e)).measurable)
  exact hind.integral_fun_prod_eq_prod_integral
    (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable)

end SiteRV

end IndependenceAndSiteMoments

/-! ### 2. Stein Kernel Gram Matrix Moments, Hoeffding Decomposition, and Exact Variance -/

section MatrixMomentsAndHoeffding

variable {V : Type*} [Fintype V] [DecidableEq V]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (SimpleGraph V) ℝ]
  {H_s : Sym2 V → Type*} [∀ s, NormedAddCommGroup (H_s s)]
  [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
  [∀ s, RKHS ℝ (H_s s) Bool ℝ]

/-- Off-diagonal mean `𝔼[h_X(s, s')]` for distinct non-diagonal pairs `s ≠ s'`. -/
theorem integral_irgSteinKernelMatrix_of_ne (hH : IsProductGraphRKHS H H_s)
    (p : Sym2 V → unitInterval) {s s' : Sym2 V}
    (hs : s ∈ nonDiagSym2Finset V) (hs' : s' ∈ nonDiagSym2Finset V) (hne : s ≠ s') :
    ∫ G, irgSteinKernelMatrix H p G s s' ∂(inhomogeneousRandomMeasure V p) =
      4 * (p s : ℝ) * (1 - (p s : ℝ)) * (p s' : ℝ) * (1 - (p s' : ℝ)) *
        siteKernelDiff H_s s * siteKernelDiff H_s s' := by
  have hind : irgSiteFactor H_s p s ⟂ᵢ[inhomogeneousRandomMeasure V p] irgSiteFactor H_s p s' :=
    (iIndepFun_irgSiteFactor H_s p).indepFun (i := ⟨s, hs⟩) (j := ⟨s', hs'⟩)
      (fun h ↦ hne (congrArg Subtype.val h))
  simp_rw [irgSteinKernelMatrix_eq_mul_of_ne hH p _ hs hs' hne]
  rw [hind.integral_fun_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
    Measurable.of_discrete.aestronglyMeasurable,
    integral_irgSiteFactor H_s p (mem_nonDiagSym2Finset_iff.mp hs),
    integral_irgSiteFactor H_s p (mem_nonDiagSym2Finset_iff.mp hs')]
  ring

/-- Off-diagonal second moment `𝔼[h_X(s, s')²]` for distinct non-diagonal pairs `s ≠ s'`. -/
theorem integral_sq_irgSteinKernelMatrix_of_ne (hH : IsProductGraphRKHS H H_s)
    (p : Sym2 V → unitInterval) {s s' : Sym2 V}
    (hs : s ∈ nonDiagSym2Finset V) (hs' : s' ∈ nonDiagSym2Finset V) (hne : s ≠ s') :
    ∫ G, (irgSteinKernelMatrix H p G s s') ^ 2 ∂(inhomogeneousRandomMeasure V p) =
      (siteKernelDiff H_s s) ^ 2 * (siteKernelDiff H_s s') ^ 2 *
        (p s : ℝ) * (1 - (p s : ℝ)) * (p s' : ℝ) * (1 - (p s' : ℝ)) := by
  have hind : (fun G ↦ (irgSiteFactor H_s p s G) ^ 2) ⟂ᵢ[inhomogeneousRandomMeasure V p]
      (fun G ↦ (irgSiteFactor H_s p s' G) ^ 2) :=
    ((iIndepFun_irgSiteFactor H_s p).indepFun (i := ⟨s, hs⟩) (j := ⟨s', hs'⟩)
      (fun h ↦ hne (congrArg Subtype.val h))).comp (continuous_pow 2).measurable
      (continuous_pow 2).measurable
  have hmul : ∀ G : SimpleGraph V, (irgSteinKernelMatrix H p G s s') ^ 2 =
      (irgSiteFactor H_s p s G) ^ 2 * (irgSiteFactor H_s p s' G) ^ 2 := fun G ↦ by
    rw [irgSteinKernelMatrix_eq_mul_of_ne hH p G hs hs' hne, mul_pow]
  simp_rw [hmul]
  rw [hind.integral_fun_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
    Measurable.of_discrete.aestronglyMeasurable,
    integral_sq_irgSiteFactor H_s p (mem_nonDiagSym2Finset_iff.mp hs),
    integral_sq_irgSiteFactor H_s p (mem_nonDiagSym2Finset_iff.mp hs')]
  ring

/-- Off-diagonal variance `Var(h_X(s, s'))` for distinct non-diagonal pairs `s ≠ s'`. -/
theorem variance_irgSteinKernelMatrix_of_ne (hH : IsProductGraphRKHS H H_s)
    (p : Sym2 V → unitInterval) {s s' : Sym2 V}
    (hs : s ∈ nonDiagSym2Finset V) (hs' : s' ∈ nonDiagSym2Finset V) (hne : s ≠ s') :
    variance (fun G ↦ irgSteinKernelMatrix H p G s s') (inhomogeneousRandomMeasure V p) =
      (siteKernelDiff H_s s) ^ 2 * (siteKernelDiff H_s s') ^ 2 *
        (p s : ℝ) * (1 - (p s : ℝ)) * (p s' : ℝ) * (1 - (p s' : ℝ)) *
        (1 - 16 * (p s : ℝ) * (1 - (p s : ℝ)) * (p s' : ℝ) * (1 - (p s' : ℝ))) := by
  rw [variance_eq_sub MemLp.of_discrete]
  change (∫ G, (irgSteinKernelMatrix H p G s s') ^ 2 ∂(inhomogeneousRandomMeasure V p)) -
    (∫ G, irgSteinKernelMatrix H p G s s' ∂(inhomogeneousRandomMeasure V p)) ^ 2 = _
  rw [integral_sq_irgSteinKernelMatrix_of_ne hH p hs hs' hne,
    integral_irgSteinKernelMatrix_of_ne hH p hs hs' hne]
  ring

/-- Entries `h_X(s, s')` and `h_X(t, t')` on disjoint vertex-pair sets `{s, s'} ∩ {t, t'} = ∅`
are independent and hence have zero covariance. -/
theorem cov_irgSteinKernelMatrix_of_disjoint (hH : IsProductGraphRKHS H H_s)
    (p : Sym2 V → unitInterval) {s s' t t' : Sym2 V}
    (hs : s ∈ nonDiagSym2Finset V) (hs' : s' ∈ nonDiagSym2Finset V)
    (ht : t ∈ nonDiagSym2Finset V) (ht' : t' ∈ nonDiagSym2Finset V)
    (hst : s ≠ t) (hst' : s ≠ t') (hs't : s' ≠ t) (hs't' : s' ≠ t') :
    covariance (fun G ↦ irgSteinKernelMatrix H p G s s')
      (fun G ↦ irgSteinKernelMatrix H p G t t') (inhomogeneousRandomMeasure V p) = 0 := by
  let S : Finset (nonDiagSym2Finset V) := {⟨s, hs⟩, ⟨s', hs'⟩}
  let T : Finset (nonDiagSym2Finset V) := {⟨t, ht⟩, ⟨t', ht'⟩}
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    rintro x hx hxT
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rcases Finset.mem_insert.mp hxT with h | h
      · exact hst (congrArg Subtype.val h)
      · exact hst' (congrArg Subtype.val (Finset.mem_singleton.mp h))
    · have rfl_x := Finset.mem_singleton.mp hx'
      subst rfl_x
      rcases Finset.mem_insert.mp hxT with h | h
      · exact hs't (congrArg Subtype.val h)
      · exact hs't' (congrArg Subtype.val (Finset.mem_singleton.mp h))
  have hind_tup := (iIndepFun_edgeBool_inhomogeneousRandomMeasure V p).indepFun_finset S T hdisj
    (fun _ ↦ Measurable.of_discrete)
  let φ₁ : (S → Bool) → ℝ := fun u ↦
    let bs := u ⟨⟨s, hs⟩, Finset.mem_insert_self _ _⟩
    let bs' := u ⟨⟨s', hs'⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    if s = s' then
      2 * (1 - RKHS.kernel (H_s s) true false 1) * ((p s : ℝ) - if bs then 1 else 0) ^ 2
    else
      siteKernelDiff H_s s * ((p s : ℝ) + (if bs then 1 else 0) * (1 - 2 * (p s : ℝ))) *
        (siteKernelDiff H_s s' * ((p s' : ℝ) + (if bs' then 1 else 0) * (1 - 2 * (p s' : ℝ))))
  let φ₂ : (T → Bool) → ℝ := fun v ↦
    let bt := v ⟨⟨t, ht⟩, Finset.mem_insert_self _ _⟩
    let bt' := v ⟨⟨t', ht'⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    if t = t' then
      2 * (1 - RKHS.kernel (H_s t) true false 1) * ((p t : ℝ) - if bt then 1 else 0) ^ 2
    else
      siteKernelDiff H_s t * ((p t : ℝ) + (if bt then 1 else 0) * (1 - 2 * (p t : ℝ))) *
        (siteKernelDiff H_s t' * ((p t' : ℝ) + (if bt' then 1 else 0) * (1 - 2 * (p t' : ℝ))))
  have hind := hind_tup.comp (φ := φ₁) (ψ := φ₂) Measurable.of_discrete Measurable.of_discrete
  have heq₁ : (φ₁ ∘ fun G (i : S) ↦ edgeBool i.1.1 G) =
      fun G ↦ irgSteinKernelMatrix H p G s s' := by
    ext G; classical
    by_cases hss' : s = s'
    · subst hss'
      rw [Function.comp_apply, irgSteinKernelMatrix_diag hH p G hs]
      by_cases hG : s ∈ G.edgeSet <;> simp [φ₁, hG]
    · rw [Function.comp_apply, irgSteinKernelMatrix_eq_mul_of_ne hH p G hs hs' hss',
        irgSiteFactor_def, irgSiteFactor_def]
      by_cases hGs : s ∈ G.edgeSet <;> by_cases hGs' : s' ∈ G.edgeSet <;> simp [φ₁, hss', hGs, hGs']
  have heq₂ : (φ₂ ∘ fun G (j : T) ↦ edgeBool j.1.1 G) =
      fun G ↦ irgSteinKernelMatrix H p G t t' := by
    ext G; classical
    by_cases htt' : t = t'
    · subst htt'
      rw [Function.comp_apply, irgSteinKernelMatrix_diag hH p G ht]
      by_cases hG : t ∈ G.edgeSet <;> simp [φ₂, hG]
    · rw [Function.comp_apply, irgSteinKernelMatrix_eq_mul_of_ne hH p G ht ht' htt',
        irgSiteFactor_def, irgSiteFactor_def]
      by_cases hGt : t ∈ G.edgeSet <;> by_cases hGt' : t' ∈ G.edgeSet <;> simp [φ₂, htt', hGt, hGt']
  rw [← heq₁, ← heq₂]
  exact hind.covariance_eq_zero MemLp.of_discrete MemLp.of_discrete

/-- Exact covariance `Cov(h_X(s, s'), h_X(s, t))` for pairwise distinct non-diagonal `s, s', t`. -/
theorem cov_irgSteinKernelMatrix_of_distinct (hH : IsProductGraphRKHS H H_s)
    (p : Sym2 V → unitInterval) {s s' t : Sym2 V}
    (hs : s ∈ nonDiagSym2Finset V) (hs' : s' ∈ nonDiagSym2Finset V) (ht : t ∈ nonDiagSym2Finset V)
    (hss' : s ≠ s') (hst : s ≠ t) (hs't : s' ≠ t) :
    covariance (fun G ↦ irgSteinKernelMatrix H p G s s')
      (fun G ↦ irgSteinKernelMatrix H p G s t) (inhomogeneousRandomMeasure V p) =
      4 * (siteKernelDiff H_s s) ^ 2 * siteKernelDiff H_s s' * siteKernelDiff H_s t *
        (1 - 2 * (p s : ℝ)) ^ 2 * (p s : ℝ) * (1 - (p s : ℝ)) *
        (p s' : ℝ) * (1 - (p s' : ℝ)) * (p t : ℝ) * (1 - (p t : ℝ)) := by
  let S : Finset (nonDiagSym2Finset V) := {⟨s, hs⟩, ⟨s', hs'⟩}
  let T : Finset (nonDiagSym2Finset V) := {⟨t, ht⟩}
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_singleton_right]
    simp [S, hst.symm, hs't.symm]
  have hind_tup := (iIndepFun_irgSiteFactor H_s p).indepFun_finset S T hdisj
    (fun _ ↦ Measurable.of_discrete)
  let φ₁ : (S → ℝ) → ℝ := fun u ↦
    (u ⟨⟨s, hs⟩, Finset.mem_insert_self _ _⟩) ^ 2 *
      u ⟨⟨s', hs'⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  let φ₂ : (T → ℝ) → ℝ := fun v ↦ v ⟨⟨t, ht⟩, Finset.mem_singleton_self _⟩
  have hind_mul : (fun G ↦ (irgSiteFactor H_s p s G) ^ 2 * irgSiteFactor H_s p s' G)
      ⟂ᵢ[inhomogeneousRandomMeasure V p] irgSiteFactor H_s p t :=
    hind_tup.comp (φ := φ₁) (ψ := φ₂)
      (((measurable_pi_apply _).pow_const 2).mul (measurable_pi_apply _))
      (measurable_pi_apply _)
  have hind_ss' : (fun G ↦ (irgSiteFactor H_s p s G) ^ 2)
      ⟂ᵢ[inhomogeneousRandomMeasure V p] irgSiteFactor H_s p s' :=
    ((iIndepFun_irgSiteFactor H_s p).indepFun (i := ⟨s, hs⟩) (j := ⟨s', hs'⟩)
      (fun h ↦ hss' (congrArg Subtype.val h))).comp (continuous_pow 2).measurable measurable_id
  rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
  have hprod : (fun G ↦ irgSteinKernelMatrix H p G s s' * irgSteinKernelMatrix H p G s t) =
      fun G ↦ ((irgSiteFactor H_s p s G) ^ 2 * irgSiteFactor H_s p s' G) *
        irgSiteFactor H_s p t G := by
    ext G
    rw [irgSteinKernelMatrix_eq_mul_of_ne hH p G hs hs' hss',
      irgSteinKernelMatrix_eq_mul_of_ne hH p G hs ht hst]
    ring
  change (∫ G, irgSteinKernelMatrix H p G s s' * irgSteinKernelMatrix H p G s t
      ∂(inhomogeneousRandomMeasure V p)) -
    (∫ G, irgSteinKernelMatrix H p G s s' ∂(inhomogeneousRandomMeasure V p)) *
      (∫ G, irgSteinKernelMatrix H p G s t ∂(inhomogeneousRandomMeasure V p)) = _
  rw [hprod, hind_mul.integral_fun_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aestronglyMeasurable,
    hind_ss'.integral_fun_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aestronglyMeasurable,
    integral_sq_irgSiteFactor H_s p (mem_nonDiagSym2Finset_iff.mp hs),
    integral_irgSiteFactor H_s p (mem_nonDiagSym2Finset_iff.mp hs'),
    integral_irgSiteFactor H_s p (mem_nonDiagSym2Finset_iff.mp ht),
    integral_irgSteinKernelMatrix_of_ne hH p hs hs' hss',
    integral_irgSteinKernelMatrix_of_ne hH p hs ht hst]
  ring

/-- Exact diagonal mean `𝔼[h_X(s, s)] = 2 (1 - l_s(1, 0)) p_s (1 - p_s)`. -/
theorem integral_irgSteinKernelMatrix_diag (hH : IsProductGraphRKHS H H_s)
    (p : Sym2 V → unitInterval) {s : Sym2 V} (hs : s ∈ nonDiagSym2Finset V) :
    ∫ G, irgSteinKernelMatrix H p G s s ∂(inhomogeneousRandomMeasure V p) =
      2 * (1 - RKHS.kernel (H_s s) true false 1) * (p s : ℝ) * (1 - (p s : ℝ)) := by
  simp_rw [irgSteinKernelMatrix_diag_eq_neg_mean_sub_two_centered hH p _ hs]
  rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
    one_smul, integral_const_mul,
    integral_irgSiteCentered H_s p (mem_nonDiagSym2Finset_iff.mp hs), irgSiteMean_def,
    siteKernelDiff_def]
  ring

/-- Exact diagonal variance `Var(h_X(s, s)) = 4 (l_s(1, 0) - 1)² (1 - 2 p_s)² p_s (1 - p_s)`. -/
theorem variance_irgSteinKernelMatrix_diag (hH : IsProductGraphRKHS H H_s)
    (p : Sym2 V → unitInterval) {s : Sym2 V} (hs : s ∈ nonDiagSym2Finset V) :
    variance (fun G ↦ irgSteinKernelMatrix H p G s s) (inhomogeneousRandomMeasure V p) =
      4 * (siteKernelDiff H_s s) ^ 2 * (1 - 2 * (p s : ℝ)) ^ 2 *
        ((p s : ℝ) * (1 - (p s : ℝ))) := by
  have hrew : (fun G ↦ irgSteinKernelMatrix H p G s s) =
      fun G ↦ -irgSiteMean H_s p s + (-2) * irgSiteCentered H_s p s G := by
    ext G
    rw [irgSteinKernelMatrix_diag_eq_neg_mean_sub_two_centered hH p G hs]
    ring
  rw [hrew, variance_const_add Measurable.of_discrete.aestronglyMeasurable, variance_const_mul,
    variance_irgSiteCentered H_s p (mem_nonDiagSym2Finset_iff.mp hs)]
  ring

/-- Exact covariance `Cov(h_X(s, s), h_X(s, t))` for distinct `s ≠ t` in `nonDiagSym2Finset V`. -/
theorem cov_irgSteinKernelMatrix_diag_offDiag (hH : IsProductGraphRKHS H H_s)
    (p : Sym2 V → unitInterval) {s t : Sym2 V}
    (hs : s ∈ nonDiagSym2Finset V) (ht : t ∈ nonDiagSym2Finset V) (hst : s ≠ t) :
    covariance (fun G ↦ irgSteinKernelMatrix H p G s s)
      (fun G ↦ irgSteinKernelMatrix H p G s t) (inhomogeneousRandomMeasure V p) =
      4 * |siteKernelDiff H_s t| * (siteKernelDiff H_s s) ^ 2 * (1 - 2 * (p s : ℝ)) ^ 2 *
        (p s : ℝ) * (1 - (p s : ℝ)) * (p t : ℝ) * (1 - (p t : ℝ)) := by
  let u₁ : SimpleGraph V → ℝ := fun G ↦ irgSiteMean H_s p t * irgSiteCentered H_s p s G
  let u₂ : SimpleGraph V → ℝ := fun G ↦ irgSiteMean H_s p s * irgSiteCentered H_s p t G
  let u₃ : SimpleGraph V → ℝ := fun G ↦ irgSiteCentered H_s p s G * irgSiteCentered H_s p t G
  have hrew₁ : (fun G ↦ irgSteinKernelMatrix H p G s s) =
      fun G ↦ (-2) * irgSiteCentered H_s p s G - irgSiteMean H_s p s := by
    ext G
    rw [irgSteinKernelMatrix_diag_eq_neg_mean_sub_two_centered hH p G hs]
    ring
  have hrew₂ : (fun G ↦ irgSteinKernelMatrix H p G s t) =
      fun G ↦ (u₁ + (u₂ + u₃)) G + irgSiteMean H_s p s * irgSiteMean H_s p t := by
    ext G
    rw [irgSteinKernelMatrix_eq_mul_of_ne hH p G hs ht hst, irgSiteFactor_eq_mean_add_centered,
      irgSiteFactor_eq_mean_add_centered]
    simp only [u₁, u₂, u₃, Pi.add_apply]
    ring
  have hindZ : irgSiteCentered H_s p s ⟂ᵢ[inhomogeneousRandomMeasure V p]
      irgSiteCentered H_s p t :=
    (iIndepFun_irgSiteCentered H_s p).indepFun (i := ⟨s, hs⟩) (j := ⟨t, ht⟩)
      (fun h ↦ hst (congrArg Subtype.val h))
  have hcov_st : covariance (irgSiteCentered H_s p s) (irgSiteCentered H_s p t)
      (inhomogeneousRandomMeasure V p) = 0 :=
    hindZ.covariance_eq_zero MemLp.of_discrete MemLp.of_discrete
  have hcov_prod : covariance (irgSiteCentered H_s p s) u₃
      (inhomogeneousRandomMeasure V p) = 0 := by
    rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
    have hind_sq : (fun G ↦ (irgSiteCentered H_s p s G) ^ 2) ⟂ᵢ[inhomogeneousRandomMeasure V p]
        irgSiteCentered H_s p t :=
      hindZ.comp (continuous_pow 2).measurable measurable_id
    have hmul : (irgSiteCentered H_s p s * u₃) =
        fun G ↦ (irgSiteCentered H_s p s G) ^ 2 * irgSiteCentered H_s p t G := by
      ext G; simp [u₃, sq, mul_assoc]
    rw [hmul, hind_sq.integral_fun_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
        Measurable.of_discrete.aestronglyMeasurable,
      integral_irgSiteCentered H_s p (mem_nonDiagSym2Finset_iff.mp hs),
      integral_irgSiteCentered H_s p (mem_nonDiagSym2Finset_iff.mp ht)]
    ring
  rw [hrew₁, hrew₂, covariance_sub_const_left Integrable.of_finite,
    covariance_add_const_right Integrable.of_finite, covariance_const_mul_left,
    covariance_add_right MemLp.of_discrete MemLp.of_discrete
      (MemLp.of_discrete.add MemLp.of_discrete),
    covariance_add_right MemLp.of_discrete MemLp.of_discrete MemLp.of_discrete]
  dsimp only [u₁, u₂]
  rw [covariance_const_mul_right, covariance_const_mul_right, hcov_st, hcov_prod,
    covariance_self Measurable.of_discrete.aemeasurable,
    variance_irgSiteCentered H_s p (mem_nonDiagSym2Finset_iff.mp hs), irgSiteMean_def,
    hH.abs_siteKernelDiff ht, siteKernelDiff_def H_s t]
  ring

/-- Linear Hoeffding coefficient
`c_s = -2 (1 + 2 ∑_{s' ∈ E \ {s}} |d_{s'}| p_{s'} (1 - p_{s'}))`. -/
noncomputable def irgLinearCoeff (H_s : Sym2 V → Type*) [∀ s, NormedAddCommGroup (H_s s)]
    [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
    [∀ s, RKHS ℝ (H_s s) Bool ℝ] (p : Sym2 V → unitInterval) (s : Sym2 V) : ℝ :=
  -2 * (1 + 2 * ∑ s' ∈ (nonDiagSym2Finset V).erase s,
    |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ)))

/-- Definitional unfolding of `irgLinearCoeff`. -/
theorem irgLinearCoeff_def (p : Sym2 V → unitInterval) (s : Sym2 V) :
    irgLinearCoeff H_s p s =
      -2 * (1 + 2 * ∑ s' ∈ (nonDiagSym2Finset V).erase s,
        |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ))) := rfl

private lemma sum_erase_eq_sum_ite {α : Type*} [DecidableEq α] (E : Finset α) (s : α)
    (f : α → ℝ) :
    ∑ s' ∈ E.erase s, f s' = ∑ s' ∈ E, if s' = s then 0 else f s' := by
  have hfilt : E.erase s = E.filter (· ≠ s) := by ext s'; simp [Finset.mem_erase, and_comm]
  rw [hfilt, Finset.sum_filter]
  exact Finset.sum_congr rfl fun s' _ ↦ by by_cases h : s' = s <;> simp [h]

private lemma sum_erase_swap {α : Type*} [DecidableEq α] (E : Finset α) (φ : α → α → ℝ) :
    ∑ s ∈ E, ∑ s' ∈ E.erase s, φ s s' = ∑ s ∈ E, ∑ s' ∈ E.erase s, φ s' s := by
  simp_rw [sum_erase_eq_sum_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
  by_cases h : s' = s
  · subst h; simp
  · have h' : s ≠ s' := Ne.symm h
    simp [h, h']

private lemma sum_offDiag_eq_sum_erase {α : Type*} [DecidableEq α] (E : Finset α)
    (φ : α × α → ℝ) :
    ∑ q ∈ E.offDiag, φ q = ∑ s ∈ E, ∑ s' ∈ E.erase s, φ (s, s') := by
  have hoff : E.offDiag = (E ×ˢ E).filter (fun q ↦ q.1 ≠ q.2) := by
    ext ⟨a, b⟩; simp [Finset.mem_offDiag, and_assoc]
  rw [hoff, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [sum_erase_eq_sum_ite]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  by_cases h : s' = s
  · subst h; simp
  · have h' : s ≠ s' := Ne.symm h
    simp [h, h']

private lemma sum_irgSteinKernelMatrix_eq (hH : IsProductGraphRKHS H H_s)
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) :
    (∑ s ∈ nonDiagSym2Finset V, ∑ s' ∈ nonDiagSym2Finset V, irgSteinKernelMatrix H p G s s') =
      ((∑ s ∈ nonDiagSym2Finset V, -irgSiteMean H_s p s) +
        ∑ s ∈ nonDiagSym2Finset V, ∑ s' ∈ (nonDiagSym2Finset V).erase s,
          irgSiteMean H_s p s * irgSiteMean H_s p s') +
      (∑ s ∈ nonDiagSym2Finset V, irgLinearCoeff H_s p s * irgSiteCentered H_s p s G) +
      (∑ s ∈ nonDiagSym2Finset V, ∑ s' ∈ (nonDiagSym2Finset V).erase s,
        irgSiteCentered H_s p s G * irgSiteCentered H_s p s' G) := by
  set E := nonDiagSym2Finset V
  have hsplit : (∑ s ∈ E, ∑ s' ∈ E, irgSteinKernelMatrix H p G s s') =
      ∑ s ∈ E, ((-irgSiteMean H_s p s) + (-(2 * irgSiteCentered H_s p s G)) +
        ∑ s' ∈ E.erase s,
          (irgSiteMean H_s p s * irgSiteMean H_s p s' +
            irgSiteMean H_s p s' * irgSiteCentered H_s p s G +
            irgSiteMean H_s p s * irgSiteCentered H_s p s' G +
            irgSiteCentered H_s p s G * irgSiteCentered H_s p s' G)) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [← Finset.add_sum_erase E _ hs,
      irgSteinKernelMatrix_diag_eq_neg_mean_sub_two_centered hH p G hs, sub_eq_add_neg]
    congr 1
    refine Finset.sum_congr rfl fun s' hs' ↦ ?_
    obtain ⟨hne, hs'E⟩ := Finset.mem_erase.mp hs'
    rw [irgSteinKernelMatrix_eq_mul_of_ne hH p G hs hs'E hne.symm,
      irgSiteFactor_eq_mean_add_centered, irgSiteFactor_eq_mean_add_centered]
    ring
  rw [hsplit]
  simp_rw [Finset.sum_add_distrib]
  rw [sum_erase_swap E (fun s s' ↦ irgSiteMean H_s p s * irgSiteCentered H_s p s' G)]
  have hlin : (∑ s ∈ E, -(2 * irgSiteCentered H_s p s G)) +
      2 * (∑ s ∈ E, ∑ s' ∈ E.erase s, irgSiteMean H_s p s' * irgSiteCentered H_s p s G) =
      ∑ s ∈ E, irgLinearCoeff H_s p s * irgSiteCentered H_s p s G := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_mul, irgLinearCoeff_def]
    have hmean_erase : ∑ s' ∈ E.erase s, irgSiteMean H_s p s' =
        -(2 * ∑ s' ∈ E.erase s, |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ))) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s' hs' ↦ ?_
      have hneg := hH.siteKernelDiff_neg (Finset.mem_erase.mp hs').2
      rw [abs_of_neg hneg, irgSiteMean_def]
      ring
    rw [hmean_erase]
    ring
  linarith [hlin]

/-- Exact expectation of `irgGKSSSq H p` under `inhomogeneousRandomMeasure V p`. -/
theorem integral_irgGKSSSq (hH : IsProductGraphRKHS H H_s) (p : Sym2 V → unitInterval) :
    ∫ G, irgGKSSSq H p G ∂(inhomogeneousRandomMeasure V p) =
      (((Fintype.card V).choose 2 : ℝ) ^ 2)⁻¹ *
        ((∑ s ∈ nonDiagSym2Finset V,
            2 * |siteKernelDiff H_s s| * (p s : ℝ) * (1 - (p s : ℝ))) +
          ∑ s ∈ nonDiagSym2Finset V, ∑ s' ∈ (nonDiagSym2Finset V).erase s,
            4 * siteKernelDiff H_s s * siteKernelDiff H_s s' *
              (p s : ℝ) * (1 - (p s : ℝ)) * (p s' : ℝ) * (1 - (p s' : ℝ))) := by
  set E := nonDiagSym2Finset V
  set μ := inhomogeneousRandomMeasure V p
  simp_rw [irgGKSSSq_def, sum_irgSteinKernelMatrix_eq hH p]
  rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite,
    integral_add (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
    one_smul, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
    integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  have hlin0 : ∑ s ∈ E, ∫ G, irgLinearCoeff H_s p s * irgSiteCentered H_s p s G ∂μ = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by
      rw [integral_const_mul, integral_irgSiteCentered H_s p (mem_nonDiagSym2Finset_iff.mp hs),
        mul_zero]
  have hquad0 : ∑ s ∈ E, ∫ G, (∑ s' ∈ E.erase s,
      irgSiteCentered H_s p s G * irgSiteCentered H_s p s' G) ∂μ = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by
      rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
      refine Finset.sum_eq_zero fun s' hs' ↦ ?_
      obtain ⟨hne, hs'E⟩ := Finset.mem_erase.mp hs'
      have hind := (iIndepFun_irgSiteCentered H_s p).indepFun (i := ⟨s, hs⟩) (j := ⟨s', hs'E⟩)
        (fun h ↦ hne.symm (congrArg Subtype.val h))
      rw [hind.integral_fun_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
          Measurable.of_discrete.aestronglyMeasurable,
        integral_irgSiteCentered H_s p (mem_nonDiagSym2Finset_iff.mp hs), zero_mul]
  rw [hlin0, hquad0, add_zero, add_zero]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [abs_of_neg (hH.siteKernelDiff_neg hs), irgSiteMean_def]
    ring
  · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [irgSiteMean_def, irgSiteMean_def]
    ring

/-- Exact centered orthogonal Hoeffding decomposition of `irgGKSSSq H p` under
`IsProductGraphRKHS`. -/
theorem irgGKSSSq_hoeffding_decomp (hH : IsProductGraphRKHS H H_s)
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) :
    ((Fintype.card V).choose 2 : ℝ) ^ 2 *
        (irgGKSSSq H p G - ∫ X, irgGKSSSq H p X ∂(inhomogeneousRandomMeasure V p)) =
      (∑ s ∈ nonDiagSym2Finset V, irgLinearCoeff H_s p s * irgSiteCentered H_s p s G) +
        ∑ s ∈ nonDiagSym2Finset V, ∑ s' ∈ (nonDiagSym2Finset V).erase s,
          irgSiteCentered H_s p s G * irgSiteCentered H_s p s' G := by
  set E := nonDiagSym2Finset V
  by_cases hN : (Fintype.card V).choose 2 = 0
  · have hE : E = ∅ := Finset.card_eq_zero.mp (by rw [card_nonDiagSym2Finset, hN])
    simp [hN, hE]
  · have hNsq : (((Fintype.card V).choose 2 : ℝ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN)
    rw [irgGKSSSq_def, sum_irgSteinKernelMatrix_eq hH p G, integral_irgGKSSSq hH p, ← mul_sub,
      mul_inv_cancel_left₀ hNsq]
    have hc1 : (∑ s ∈ E, -irgSiteMean H_s p s) =
        ∑ s ∈ E, 2 * |siteKernelDiff H_s s| * (p s : ℝ) * (1 - (p s : ℝ)) :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [abs_of_neg (hH.siteKernelDiff_neg hs), irgSiteMean_def]; ring
    have hc2 : (∑ s ∈ E, ∑ s' ∈ E.erase s, irgSiteMean H_s p s * irgSiteMean H_s p s') =
        ∑ s ∈ E, ∑ s' ∈ E.erase s, 4 * siteKernelDiff H_s s * siteKernelDiff H_s s' *
          (p s : ℝ) * (1 - (p s : ℝ)) * (p s' : ℝ) * (1 - (p s' : ℝ)) :=
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ by
        rw [irgSiteMean_def, irgSiteMean_def]; ring
    rw [hc1, hc2]
    ring

/-- Exact variance formula for `irgGKSSSq H p` under `inhomogeneousRandomMeasure V p` and
`IsProductGraphRKHS`. -/
theorem variance_irgGKSSSq_eq (hH : IsProductGraphRKHS H H_s) (p : Sym2 V → unitInterval) :
    ((Fintype.card V).choose 2 : ℝ) ^ 4 *
        variance (irgGKSSSq H p) (inhomogeneousRandomMeasure V p) =
      4 * (∑ s ∈ nonDiagSym2Finset V,
          (1 + 2 * ∑ s' ∈ (nonDiagSym2Finset V).erase s,
              |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ))) ^ 2 *
            (siteKernelDiff H_s s) ^ 2 * (1 - 2 * (p s : ℝ)) ^ 2 *
            ((p s : ℝ) * (1 - (p s : ℝ)))) +
        2 * ∑ s ∈ nonDiagSym2Finset V, ∑ s' ∈ (nonDiagSym2Finset V).erase s,
          (siteKernelDiff H_s s) ^ 2 * (siteKernelDiff H_s s') ^ 2 *
            (1 - 2 * (p s : ℝ)) ^ 2 * (1 - 2 * (p s' : ℝ)) ^ 2 *
            ((p s : ℝ) * (1 - (p s : ℝ))) * ((p s' : ℝ) * (1 - (p s' : ℝ))) := by
  set E := nonDiagSym2Finset V
  set μ := inhomogeneousRandomMeasure V p
  let Z := irgSiteCentered H_s p
  let L : SimpleGraph V → ℝ := fun G ↦ ∑ s ∈ E, irgLinearCoeff H_s p s * Z s G
  let Q : SimpleGraph V → ℝ := fun G ↦ ∑ q ∈ E.offDiag, Z q.1 G * Z q.2 G
  have hQ_eq : ∀ G, (∑ s ∈ E, ∑ s' ∈ E.erase s, Z s G * Z s' G) = Q G := fun G ↦
    (sum_offDiag_eq_sum_erase E (fun q ↦ Z q.1 G * Z q.2 G)).symm
  have hscale : ((Fintype.card V).choose 2 : ℝ) ^ 4 * variance (irgGKSSSq H p) μ =
      variance (fun G ↦ L G + Q G) μ := by
    have hpow : ((Fintype.card V).choose 2 : ℝ) ^ 4 =
        (((Fintype.card V).choose 2 : ℝ) ^ 2) ^ 2 := by ring
    rw [hpow, ← variance_sub_const Measurable.of_discrete.aestronglyMeasurable
      (∫ X, irgGKSSSq H p X ∂μ), ← variance_const_mul]
    exact congrArg (fun f ↦ variance f μ) (funext fun G ↦ by
      rw [irgGKSSSq_hoeffding_decomp hH p G, hQ_eq G])
  have hprodZ : ∀ (s : Finset (nonDiagSym2Finset V)) (k : nonDiagSym2Finset V → ℕ),
      (∀ e ∉ s, k e = 0) → (∃ e₀ ∈ s, k e₀ = 1) →
      ∫ G, (∏ e ∈ s, Z e.1 G ^ k e) ∂μ = 0 := by
    intro s k hzero ⟨e₀, _, hk1⟩
    have hfull : ∀ G, (∏ e ∈ s, Z e.1 G ^ k e) = ∏ e : E, Z e.1 G ^ k e := fun G ↦
      Finset.prod_subset (Finset.subset_univ s) (fun e _ he ↦ by simp [hzero e he])
    simp_rw [hfull]
    rw [integral_prod_pow_irgSiteCentered H_s p k]
    exact Finset.prod_eq_zero (Finset.mem_univ e₀)
      (by simp [hk1, integral_irgSiteCentered H_s p (mem_nonDiagSym2Finset_iff.mp e₀.2)])
  have hmeanQ_term : ∀ q ∈ E.offDiag, ∫ G, Z q.1 G * Z q.2 G ∂μ = 0 := fun q hq ↦ by
    obtain ⟨hq1, hq2, hne⟩ := Finset.mem_offDiag.mp hq
    have hind := (iIndepFun_irgSiteCentered H_s p).indepFun (i := ⟨q.1, hq1⟩) (j := ⟨q.2, hq2⟩)
      (fun h ↦ hne (congrArg Subtype.val h))
    rw [hind.integral_fun_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
        Measurable.of_discrete.aestronglyMeasurable,
      integral_irgSiteCentered H_s p (mem_nonDiagSym2Finset_iff.mp hq1), zero_mul]
  have hcovLQ : covariance L Q μ = 0 := by
    rw [covariance_fun_sum_fun_sum' (fun _ _ ↦ MemLp.of_discrete) (fun _ _ ↦ MemLp.of_discrete)]
    refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun q hq ↦ ?_
    obtain ⟨hq1, hq2, hne⟩ := Finset.mem_offDiag.mp hq
    rw [covariance_const_mul_left, covariance_eq_sub MemLp.of_discrete MemLp.of_discrete,
      integral_irgSiteCentered H_s p (mem_nonDiagSym2Finset_iff.mp hs), zero_mul, sub_zero]
    let k : E → ℕ := fun e ↦
      (if e.1 = s then 1 else 0) + (if e.1 = q.1 then 1 else 0) + (if e.1 = q.2 then 1 else 0)
    have hpt : ∀ G, (Z s * fun G' ↦ Z q.1 G' * Z q.2 G') G = ∏ e ∈ Finset.univ, Z e.1 G ^ k e :=
      fun G ↦ by
        simp only [k, pow_add, Finset.prod_mul_distrib, Pi.mul_apply]
        have hf : ∀ x ∈ E, (∏ e : E, Z e.1 G ^ (if e.1 = x then 1 else 0)) = Z x G := fun x hx ↦ by
          rw [Finset.prod_eq_single ⟨x, hx⟩]
          · simp
          · intro e _ he; simp [show e.1 ≠ x from fun h ↦ he (Subtype.ext h)]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hf s hs, hf q.1 hq1, hf q.2 hq2, mul_assoc]
    change irgLinearCoeff H_s p s * ∫ G, (Z s * fun G' ↦ Z q.1 G' * Z q.2 G') G ∂μ = 0
    simp_rw [hpt]
    rw [hprodZ Finset.univ k (fun _ h ↦ (h (Finset.mem_univ _)).elim) ?_, mul_zero]
    by_cases hsq1 : s = q.1
    · exact ⟨⟨q.2, hq2⟩, Finset.mem_univ _, by simp [k, hsq1, hne.symm]⟩
    · exact ⟨⟨q.1, hq1⟩, Finset.mem_univ _, by simp [k, Ne.symm hsq1, hne]⟩
  have hvarL : variance L μ = 4 * ∑ s ∈ E,
      (1 + 2 * ∑ s' ∈ E.erase s, |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ))) ^ 2 *
        (siteKernelDiff H_s s) ^ 2 * (1 - 2 * (p s : ℝ)) ^ 2 *
        ((p s : ℝ) * (1 - (p s : ℝ))) := by
    have hL_sum : L = ∑ s ∈ E, fun G ↦ irgLinearCoeff H_s p s * Z s G := by ext G; simp [L]
    rw [hL_sum, IndepFun.variance_sum (fun _ _ ↦ MemLp.of_discrete)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [variance_const_mul, variance_irgSiteCentered H_s p (mem_nonDiagSym2Finset_iff.mp hs),
        irgLinearCoeff_def]
      ring
    · intro s hs t ht hst
      exact ((iIndepFun_irgSiteCentered H_s p).indepFun (i := ⟨s, hs⟩) (j := ⟨t, ht⟩)
        (fun h ↦ hst (congrArg Subtype.val h))).comp
        (measurable_const_mul _) (measurable_const_mul _)
  have hvarQ : variance Q μ = 2 * ∑ s ∈ E, ∑ s' ∈ E.erase s,
      (siteKernelDiff H_s s) ^ 2 * (siteKernelDiff H_s s') ^ 2 *
        (1 - 2 * (p s : ℝ)) ^ 2 * (1 - 2 * (p s' : ℝ)) ^ 2 *
        ((p s : ℝ) * (1 - (p s : ℝ))) * ((p s' : ℝ) * (1 - (p s' : ℝ))) := by
    rw [variance_fun_sum' (fun _ _ ↦ MemLp.of_discrete)]
    have hinner : ∀ q₁ ∈ E.offDiag,
        (∑ q₂ ∈ E.offDiag, covariance (fun G ↦ Z q₁.1 G * Z q₁.2 G)
          (fun G ↦ Z q₂.1 G * Z q₂.2 G) μ) =
        2 * ((siteKernelDiff H_s q₁.1) ^ 2 * (siteKernelDiff H_s q₁.2) ^ 2 *
          (1 - 2 * (p q₁.1 : ℝ)) ^ 2 * (1 - 2 * (p q₁.2 : ℝ)) ^ 2 *
          ((p q₁.1 : ℝ) * (1 - (p q₁.1 : ℝ))) * ((p q₁.2 : ℝ) * (1 - (p q₁.2 : ℝ)))) := by
      intro q₁ hq₁
      obtain ⟨hs, hs', hne⟩ := Finset.mem_offDiag.mp hq₁
      have hpair_sub : ({q₁, (q₁.2, q₁.1)} : Finset (Sym2 V × Sym2 V)) ⊆ E.offDiag := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact hq₁
        · rw [Finset.mem_singleton.mp hq']
          exact Finset.mem_offDiag.mpr ⟨hs', hs, hne.symm⟩
      rw [← Finset.sum_subset hpair_sub]
      · have hpair_ne : q₁ ≠ (q₁.2, q₁.1) := fun h ↦ hne (congrArg Prod.fst h)
        rw [Finset.sum_pair hpair_ne]
        have hval : ∀ q₂ : Sym2 V × Sym2 V, (q₂ = q₁ ∨ q₂ = (q₁.2, q₁.1)) →
            covariance (fun G ↦ Z q₁.1 G * Z q₁.2 G) (fun G ↦ Z q₂.1 G * Z q₂.2 G) μ =
              (siteKernelDiff H_s q₁.1) ^ 2 * (siteKernelDiff H_s q₁.2) ^ 2 *
                (1 - 2 * (p q₁.1 : ℝ)) ^ 2 * (1 - 2 * (p q₁.2 : ℝ)) ^ 2 *
                ((p q₁.1 : ℝ) * (1 - (p q₁.1 : ℝ))) * ((p q₁.2 : ℝ) * (1 - (p q₁.2 : ℝ))) := by
          intro q₂ hq₂
          have hq₂_mem : q₂ ∈ E.offDiag := hpair_sub (by aesop)
          rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete, hmeanQ_term q₁ hq₁,
            hmeanQ_term q₂ hq₂_mem, zero_mul, sub_zero]
          have hmul_eq : ((fun G ↦ Z q₁.1 G * Z q₁.2 G) * fun G ↦ Z q₂.1 G * Z q₂.2 G) =
              fun G ↦ (Z q₁.1 G) ^ 2 * (Z q₁.2 G) ^ 2 := by
            ext G; rcases hq₂ with rfl | rfl <;> simp [Pi.mul_apply] <;> ring
          have hind_sq : (fun G ↦ (Z q₁.1 G) ^ 2) ⟂ᵢ[μ] (fun G ↦ (Z q₁.2 G) ^ 2) :=
            ((iIndepFun_irgSiteCentered H_s p).indepFun (i := ⟨q₁.1, hs⟩) (j := ⟨q₁.2, hs'⟩)
              (fun h ↦ hne (congrArg Subtype.val h))).comp (continuous_pow 2).measurable
              (continuous_pow 2).measurable
          rw [hmul_eq, hind_sq.integral_fun_mul_eq_mul_integral
              Measurable.of_discrete.aestronglyMeasurable
              Measurable.of_discrete.aestronglyMeasurable,
            integral_sq_irgSiteCentered H_s p (mem_nonDiagSym2Finset_iff.mp hs),
            integral_sq_irgSiteCentered H_s p (mem_nonDiagSym2Finset_iff.mp hs')]
          ring
        rw [hval q₁ (Or.inl rfl), hval (q₁.2, q₁.1) (Or.inr rfl)]
        ring
      · intro q₂ hq₂ hnot
        obtain ⟨ht, ht', hnet⟩ := Finset.mem_offDiag.mp hq₂
        rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete, hmeanQ_term q₁ hq₁,
          hmeanQ_term q₂ hq₂, zero_mul, sub_zero]
        let k : E → ℕ := fun e ↦ (if e.1 = q₁.1 then 1 else 0) + (if e.1 = q₁.2 then 1 else 0) +
          (if e.1 = q₂.1 then 1 else 0) + (if e.1 = q₂.2 then 1 else 0)
        have hpt : ∀ G, ((fun G' ↦ Z q₁.1 G' * Z q₁.2 G') * fun G' ↦ Z q₂.1 G' * Z q₂.2 G') G =
            ∏ e ∈ Finset.univ, Z e.1 G ^ k e := fun G ↦ by
          simp only [k, pow_add, Finset.prod_mul_distrib, Pi.mul_apply]
          have hf : ∀ x ∈ E, (∏ e : E, Z e.1 G ^ (if e.1 = x then 1 else 0)) = Z x G :=
            fun x hx ↦ by
              rw [Finset.prod_eq_single ⟨x, hx⟩]
              · simp
              · intro e _ he; simp [show e.1 ≠ x from fun h ↦ he (Subtype.ext h)]
              · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hf q₁.1 hs, hf q₁.2 hs', hf q₂.1 ht, hf q₂.2 ht']
          ring
        change ∫ G, ((fun G' ↦ Z q₁.1 G' * Z q₁.2 G') * fun G' ↦ Z q₂.1 G' * Z q₂.2 G') G ∂μ = 0
        simp_rw [hpt]
        refine hprodZ Finset.univ k (fun _ h ↦ (h (Finset.mem_univ _)).elim) ?_
        by_cases h1 : q₂.1 = q₁.1 ∨ q₂.1 = q₁.2
        · have h2 : q₂.2 ≠ q₁.1 ∧ q₂.2 ≠ q₁.2 := by
            refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩
            · rcases h1 with h1' | h1'
              · exact hnet (h1'.trans hEq.symm)
              · exact hnot (Finset.mem_insert_of_mem
                  (Finset.mem_singleton.mpr (Prod.ext h1' hEq)))
            · rcases h1 with h1' | h1'
              · exact hnot (Finset.mem_insert.mpr (Or.inl (Prod.ext h1' hEq)))
              · exact hnet (h1'.trans hEq.symm)
          exact ⟨⟨q₂.2, ht'⟩, Finset.mem_univ _, by simp [k, h2.1, h2.2, hnet.symm]⟩
        · push Not at h1
          exact ⟨⟨q₂.1, ht⟩, Finset.mem_univ _, by simp [k, h1.1, h1.2, hnet]⟩
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sum_offDiag_eq_sum_erase]
  rw [hscale, variance_fun_add MemLp.of_discrete MemLp.of_discrete, hcovLQ, mul_zero, add_zero,
    hvarL, hvarQ]

end MatrixMomentsAndHoeffding

/-- Counterexample on `GaussianGraphRKHS (Fin 3) 1` showing that at `p ≡ 1 / 2` and distinct
non-diagonal pairs `s = s(0, 1)`, `s' = s(0, 2)`, the off-diagonal variance
`Var(h_X(s, s'))` vanishes whereas replacing coefficient `16` by `4` inside
`1 - 16 p_s (1 - p_s) p_{s'} (1 - p_{s'})` produces a strictly positive value. -/
theorem variance_irgSteinKernelMatrix_gaussianGraphRKHS_half_eq_zero :
    let p : Sym2 (Fin 3) → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    let s : Sym2 (Fin 3) := s(0, 1)
    let s' : Sym2 (Fin 3) := s(0, 2)
    let H_s : Sym2 (Fin 3) → Type := fun _ ↦ GaussianSiteRKHS 1
    variance (fun G ↦ irgSteinKernelMatrix (GaussianGraphRKHS (Fin 3) 1) p G s s')
        (inhomogeneousRandomMeasure (Fin 3) p) = 0 ∧
      0 < (siteKernelDiff H_s s) ^ 2 * (siteKernelDiff H_s s') ^ 2 *
        (p s : ℝ) * (1 - (p s : ℝ)) * (p s' : ℝ) * (1 - (p s' : ℝ)) *
        (1 - 4 * (p s : ℝ) * (1 - (p s : ℝ)) * (p s' : ℝ) * (1 - (p s' : ℝ))) := by
  intro p s s' H_s
  have hH := isProductGraphRKHS_gaussianGraphRKHS (Fin 3) (σ := 1) one_ne_zero
  have hs : s ∈ nonDiagSym2Finset (Fin 3) := by decide
  have hs' : s' ∈ nonDiagSym2Finset (Fin 3) := by decide
  have hne : s ≠ s' := by decide
  refine ⟨?_, ?_⟩
  · rw [variance_irgSteinKernelMatrix_of_ne hH p hs hs' hne]
    simp only [p]
    ring
  · have hd₁ : 0 < (siteKernelDiff H_s s) ^ 2 := sq_pos_of_ne_zero (hH.siteKernelDiff_neg hs).ne
    have hd₂ : 0 < (siteKernelDiff H_s s') ^ 2 := sq_pos_of_ne_zero (hH.siteKernelDiff_neg hs').ne
    simp only [p]
    positivity

end Papers.arxiv_2505_21580
