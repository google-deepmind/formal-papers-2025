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

public import Papers.arxiv_2505_21580.SparseAsymptotics

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Integration
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Alternative-Model Normal Approximation of the Null IRG-gKSS² Statistic

This module formalizes the cross-parameter Hoeffding decomposition, variance positivity, and
`1`-Wasserstein normal approximation of the null `IRG-gKSS²(p₀, X)` statistic evaluated under an
independent-edge alternative model `X ~ IRG(p₁)` from Anum Fatima and Gesine Reinert, *A Pure
Hypothesis Test for Inhomogeneous Random Graph Models Based on a Kernelised Stein Discrepancy*
(`arXiv:2505.21580v3`).

## Main declarations

- **Alternative-model standardization and constants**:
  `irgAltStandardizedGKSSSq`, `irgAltStandardizedGKSSSq_def`, `irgAltAsymMin`,
  `irgAltNormalApproxConst`.
- **Alternative-model variance positivity and `1`-Wasserstein normal approximation**:
  `variance_irgGKSSSq_alt_pos`, `wassersteinEDist_irgAltStandardizedGKSSSq_le`.

## Source correspondence

`Paper_arXiv.tex` (`arXiv:2505.21580v3`):
- Section 5 Remark 5.3(2) (`\label{rem:sssparse}`, line 439) and Section A Remark A.2
  (`\label{rem:power}`, `\eqref{power1}`, lines 941–946):
  `irgAltStandardizedGKSSSq`, `irgAltNormalApproxConst`, `variance_irgGKSSSq_alt_pos`,
  `wassersteinEDist_irgAltStandardizedGKSSSq_le`.

## Formalization Notes

None beyond the symmetric-probability (`p_s = 1 / 2`) non-degeneracy condition documented in
`VarianceBounds` and `NormalApprox` (`hasym₀ : ∀ s ∈ irgActivePairs V p₁, (p₀ s : ℝ) ≠ 1 / 2`
ensures `Var₁(IRG-gKSS²(p₀, X)) > 0` under `X ~ IRG(p₁)`).
-/

@[expose] public section

namespace Papers.arxiv_2505_21580

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset InnerProductSpace Topology

/-! ### 1. Alternative-Model Standardization and Normal Approximation Constants -/

section AltStandardization

variable {V : Type*} [Fintype V]

/-- Null `IRG-gKSS²(p₀, G)` test statistic standardized using its expectation and variance under an
independent-edge alternative model `inhomogeneousRandomMeasure V p₁`:
`W_{0,1}(G) = Var₁(IRG-gKSS²(p₀, X))^{-1/2} (IRG-gKSS²(p₀, G) - 𝔼₁[IRG-gKSS²(p₀, X)])`. -/
noncomputable def irgAltStandardizedGKSSSq (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (SimpleGraph V) ℝ]
    (p₀ p₁ : Sym2 V → unitInterval) (G : SimpleGraph V) : ℝ :=
  (Real.sqrt (variance (irgGKSSSq H p₀) (inhomogeneousRandomMeasure V p₁)))⁻¹ *
    (irgGKSSSq H p₀ G - ∫ X, irgGKSSSq H p₀ X ∂(inhomogeneousRandomMeasure V p₁))

/-- Definitional unfolding of `irgAltStandardizedGKSSSq`. -/
theorem irgAltStandardizedGKSSSq_def (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (SimpleGraph V) ℝ]
    (p₀ p₁ : Sym2 V → unitInterval) (G : SimpleGraph V) :
    irgAltStandardizedGKSSSq H p₀ p₁ G =
      (Real.sqrt (variance (irgGKSSSq H p₀) (inhomogeneousRandomMeasure V p₁)))⁻¹ *
        (irgGKSSSq H p₀ G - ∫ X, irgGKSSSq H p₀ X ∂(inhomogeneousRandomMeasure V p₁)) := rfl

end AltStandardization

section AltConstants

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Minimum squared null-asymmetry `min_{s ∈ irgActivePairs V p₁} (1 - 2 p₀(s))²` over pairs active
under the alternative `p₁`. -/
noncomputable def irgAltAsymMin (p₀ p₁ : Sym2 V → unitInterval) : ℝ :=
  if h : (irgActivePairs V p₁).Nonempty then
    (irgActivePairs V p₁).inf' h (fun s ↦ (1 - 2 * (p₀ s : ℝ)) ^ 2)
  else 0

/-- Explicit `N`-independent normal approximation constant `C_1(p₀, p₁, K)` for the null statistic
`IRG-gKSS²(p₀, X)` evaluated under `X ~ IRG(p₁)`. -/
noncomputable def irgAltNormalApproxConst (H_s : Sym2 V → Type*) [∀ s, NormedAddCommGroup (H_s s)]
    [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
    [∀ s, RKHS ℝ (H_s s) Bool ℝ] (p₀ p₁ : Sym2 V → unitInterval) : ℝ :=
  (((Real.sqrt (2 / Real.pi) + 1) *
        ((kernelDiffMax H_s / kernelDiffMin H_s) * irgVarMin p₁ +
          (kernelDiffMax H_s / kernelDiffMin H_s) ^ 2) +
      (kernelDiffMax H_s / kernelDiffMin H_s) ^ 2 * irgVarMax p₁ / Real.sqrt 2) /
    Real.sqrt (irgAltAsymMin p₀ p₁)) /
    (Real.sqrt (irgVarMin p₁)) ^ 3

end AltConstants

/-! ### 2. Alternative-Model Hoeffding Normal Approximation and Power Guarantees -/

section AltSiteHelpers

private noncomputable def altSiteMean {V : Type*}
    (H_s : Sym2 V → Type*) [∀ s, NormedAddCommGroup (H_s s)]
    [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
    [∀ s, RKHS ℝ (H_s s) Bool ℝ] (p₀ p₁ : Sym2 V → unitInterval) (s : Sym2 V) : ℝ :=
  siteKernelDiff H_s s * ((p₀ s : ℝ) * (1 - (p₁ s : ℝ)) + (1 - (p₀ s : ℝ)) * (p₁ s : ℝ))

private noncomputable def altSiteCentered {V : Type*}
    (H_s : Sym2 V → Type*) [∀ s, NormedAddCommGroup (H_s s)]
    [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
    [∀ s, RKHS ℝ (H_s s) Bool ℝ] (p₀ p₁ : Sym2 V → unitInterval) (s : Sym2 V)
    (G : SimpleGraph V) : ℝ :=
  siteKernelDiff H_s s * (1 - 2 * (p₀ s : ℝ)) *
    ((if edgeBool s G then 1 else 0) - (p₁ s : ℝ))

private lemma alt_integral_comp_edgeBool {V : Type*} [Fintype V]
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

private lemma irgSiteFactor_eq_alt {V : Type*}
    {H_s : Sym2 V → Type*} [∀ s, NormedAddCommGroup (H_s s)]
    [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
    [∀ s, RKHS ℝ (H_s s) Bool ℝ] (p₀ p₁ : Sym2 V → unitInterval) (s : Sym2 V)
    (G : SimpleGraph V) :
    irgSiteFactor H_s p₀ s G = altSiteMean H_s p₀ p₁ s + altSiteCentered H_s p₀ p₁ s G := by
  classical
  rw [irgSiteFactor_def, altSiteMean, altSiteCentered, edgeBool_eq_decide]
  by_cases hs : s ∈ G.edgeSet <;> simp [hs] <;> ring

end AltSiteHelpers

section AltNormalApproxAndPower

variable {V : Type*} [Fintype V] [DecidableEq V]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (SimpleGraph V) ℝ]
  {H_s : Sym2 V → Type*} [∀ s, NormedAddCommGroup (H_s s)]
  [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
  [∀ s, RKHS ℝ (H_s s) Bool ℝ]

private lemma iIndepFun_altSiteCentered (p₀ p₁ : Sym2 V → unitInterval) :
    iIndepFun (fun e : nonDiagSym2Finset V ↦ altSiteCentered H_s p₀ p₁ e.1)
      (inhomogeneousRandomMeasure V p₁) :=
  iIndepFun_comp_edgeBool_inhomogeneousRandomMeasure p₁
    (fun s b ↦ siteKernelDiff H_s s * (1 - 2 * (p₀ s : ℝ)) * ((if b then 1 else 0) - (p₁ s : ℝ)))

private lemma integral_altSiteCentered (p₀ p₁ : Sym2 V → unitInterval) {s : Sym2 V}
    (hs : s ∈ nonDiagSym2Finset V) :
    ∫ G, altSiteCentered H_s p₀ p₁ s G ∂(inhomogeneousRandomMeasure V p₁) = 0 := by
  unfold altSiteCentered
  rw [alt_integral_comp_edgeBool p₁ (mem_nonDiagSym2Finset_iff.mp hs)
    (fun b ↦ siteKernelDiff H_s s * (1 - 2 * (p₀ s : ℝ)) * ((if b then 1 else 0) - (p₁ s : ℝ)))]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

private lemma integral_sq_altSiteCentered (p₀ p₁ : Sym2 V → unitInterval) {s : Sym2 V}
    (hs : s ∈ nonDiagSym2Finset V) :
    ∫ G, (altSiteCentered H_s p₀ p₁ s G) ^ 2 ∂(inhomogeneousRandomMeasure V p₁) =
      (siteKernelDiff H_s s) ^ 2 * (1 - 2 * (p₀ s : ℝ)) ^ 2 *
        ((p₁ s : ℝ) * (1 - (p₁ s : ℝ))) := by
  unfold altSiteCentered
  rw [alt_integral_comp_edgeBool p₁ (mem_nonDiagSym2Finset_iff.mp hs)
    (fun b ↦ (siteKernelDiff H_s s * (1 - 2 * (p₀ s : ℝ)) *
      ((if b then 1 else 0) - (p₁ s : ℝ))) ^ 2)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

private noncomputable def altLinearCoeff (H_s : Sym2 V → Type*) [∀ s, NormedAddCommGroup (H_s s)]
    [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
    [∀ s, RKHS ℝ (H_s s) Bool ℝ] (p₀ p₁ : Sym2 V → unitInterval) (s : Sym2 V) : ℝ :=
  -2 + 2 * ∑ s' ∈ (nonDiagSym2Finset V).erase s, altSiteMean H_s p₀ p₁ s'

private noncomputable def altHoeffdingLinear (H_s : Sym2 V → Type*)
    [∀ s, NormedAddCommGroup (H_s s)] [∀ s, InnerProductSpace ℝ (H_s s)]
    [∀ s, CompleteSpace (H_s s)] [∀ s, RKHS ℝ (H_s s) Bool ℝ]
    (p₀ p₁ : Sym2 V → unitInterval) (G : SimpleGraph V) : ℝ :=
  ∑ s ∈ nonDiagSym2Finset V, altLinearCoeff H_s p₀ p₁ s * altSiteCentered H_s p₀ p₁ s G

private noncomputable def altHoeffdingQuad (H_s : Sym2 V → Type*)
    [∀ s, NormedAddCommGroup (H_s s)] [∀ s, InnerProductSpace ℝ (H_s s)]
    [∀ s, CompleteSpace (H_s s)] [∀ s, RKHS ℝ (H_s s) Bool ℝ]
    (p₀ p₁ : Sym2 V → unitInterval) (G : SimpleGraph V) : ℝ :=
  ∑ q ∈ (nonDiagSym2Finset V).offDiag,
    altSiteCentered H_s p₀ p₁ q.1 G * altSiteCentered H_s p₀ p₁ q.2 G

private lemma sum_offDiag_eq_erase {α : Type*} [DecidableEq α] (S : Finset α) (f : α × α → ℝ) :
    (∑ q ∈ S.offDiag, f q) = ∑ a ∈ S, ∑ b ∈ S.erase a, f (a, b) := by
  have hoff : S.offDiag = (S ×ˢ S).filter (fun q ↦ q.1 ≠ q.2) := by
    ext ⟨a, b⟩; simp [Finset.mem_offDiag, and_assoc]
  rw [hoff, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [← Finset.add_sum_erase S _ ha, ite_eq_right_iff.mpr (fun h ↦ (h rfl).elim), zero_add]
  exact Finset.sum_congr rfl fun b hb ↦
    ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_erase.mp hb).1.symm).elim

private lemma alt_hoeffding_decomp (hH : IsProductGraphRKHS H H_s)
    (p₀ p₁ : Sym2 V → unitInterval) :
    (∀ G, ((Fintype.card V).choose 2 : ℝ) ^ 2 *
        (irgGKSSSq H p₀ G - ∫ X, irgGKSSSq H p₀ X ∂(inhomogeneousRandomMeasure V p₁)) =
      altHoeffdingLinear H_s p₀ p₁ G + altHoeffdingQuad H_s p₀ p₁ G) ∧
      ∫ G, altHoeffdingLinear H_s p₀ p₁ G ∂(inhomogeneousRandomMeasure V p₁) = 0 ∧
      ∫ G, altHoeffdingQuad H_s p₀ p₁ G ∂(inhomogeneousRandomMeasure V p₁) = 0 ∧
      covariance (altHoeffdingLinear H_s p₀ p₁) (altHoeffdingQuad H_s p₀ p₁)
        (inhomogeneousRandomMeasure V p₁) = 0 := by
  set E := nonDiagSym2Finset V
  set μ₁ := inhomogeneousRandomMeasure V p₁
  let Z := altSiteCentered H_s p₀ p₁
  let m := altSiteMean H_s p₀ p₁
  let d0 : Sym2 V → ℝ := fun s ↦ 2 * |siteKernelDiff H_s s| *
    ((p₀ s : ℝ) ^ 2 * (1 - (p₁ s : ℝ)) + (1 - (p₀ s : ℝ)) ^ 2 * (p₁ s : ℝ))
  let C₀ : ℝ := (∑ s ∈ E, d0 s) + ∑ q ∈ E.offDiag, m q.1 * m q.2
  have hsum_mat : ∀ G : SimpleGraph V,
      (∑ s ∈ E, ∑ s' ∈ E, irgSteinKernelMatrix H p₀ G s s') =
        C₀ + altHoeffdingLinear H_s p₀ p₁ G + altHoeffdingQuad H_s p₀ p₁ G := fun G ↦ by
    have hsplit : (∑ s ∈ E, ∑ s' ∈ E, irgSteinKernelMatrix H p₀ G s s') =
        (∑ s ∈ E, irgSteinKernelMatrix H p₀ G s s) +
          ∑ q ∈ E.offDiag, irgSteinKernelMatrix H p₀ G q.1 q.2 := by
      rw [sum_offDiag_eq_erase, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s hs ↦ (Finset.add_sum_erase E _ hs).symm
    have hdiag : (∑ s ∈ E, irgSteinKernelMatrix H p₀ G s s) =
        (∑ s ∈ E, d0 s) + ∑ s ∈ E, (-2) * Z s G := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      classical
      rw [irgSteinKernelMatrix_diag hH p₀ G hs, ← hH.abs_siteKernelDiff hs]
      dsimp only [d0, Z, altSiteCentered]
      rw [edgeBool_eq_decide, abs_of_neg (hH.siteKernelDiff_neg hs)]
      by_cases hG : s ∈ G.edgeSet <;> simp [hG] <;> ring
    have hoff : (∑ q ∈ E.offDiag, irgSteinKernelMatrix H p₀ G q.1 q.2) =
        (∑ q ∈ E.offDiag, m q.1 * m q.2) +
          (∑ q ∈ E.offDiag, m q.1 * Z q.2 G + ∑ q ∈ E.offDiag, Z q.1 G * m q.2) +
          altHoeffdingQuad H_s p₀ p₁ G := by
      have hterm : (∑ q ∈ E.offDiag, irgSteinKernelMatrix H p₀ G q.1 q.2) =
          ∑ q ∈ E.offDiag,
            (m q.1 * m q.2 + (m q.1 * Z q.2 G + Z q.1 G * m q.2) + Z q.1 G * Z q.2 G) := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        obtain ⟨hq1, hq2, hne⟩ := Finset.mem_offDiag.mp hq
        rw [irgSteinKernelMatrix_eq_mul_of_ne hH p₀ G hq1 hq2 hne, irgSiteFactor_eq_alt p₀ p₁,
          irgSiteFactor_eq_alt p₀ p₁]
        dsimp only [m, Z]; ring
      rw [hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]; rfl
    have hswap : (∑ q ∈ E.offDiag, m q.1 * Z q.2 G) = ∑ s ∈ E,
        (∑ s' ∈ E.erase s, m s') * Z s G := by
      have hbij : (∑ q ∈ E.offDiag, m q.1 * Z q.2 G) = ∑ q ∈ E.offDiag, m q.2 * Z q.1 G :=
        Finset.sum_bij (fun q _ ↦ (q.2, q.1))
          (fun q hq ↦ by obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hq
                         exact Finset.mem_offDiag.mpr ⟨h2, h1, h3.symm⟩)
          (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          (fun q hq ↦ ⟨(q.2, q.1), by obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hq
                                      exact Finset.mem_offDiag.mpr ⟨h2, h1, h3.symm⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, sum_offDiag_eq_erase]
      exact Finset.sum_congr rfl fun s _ ↦ by dsimp only; rw [← Finset.sum_mul]
    have hdir : (∑ q ∈ E.offDiag, Z q.1 G * m q.2) = ∑ s ∈ E,
        (∑ s' ∈ E.erase s, m s') * Z s G := by
      rw [sum_offDiag_eq_erase]
      exact Finset.sum_congr rfl fun s _ ↦ by dsimp only; rw [← Finset.mul_sum]; ring
    have hL_eq : (∑ s ∈ E, (-2) * Z s G) +
        (∑ q ∈ E.offDiag, m q.1 * Z q.2 G + ∑ q ∈ E.offDiag, Z q.1 G * m q.2) =
        altHoeffdingLinear H_s p₀ p₁ G := by
      rw [hswap, hdir, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by dsimp only [altLinearCoeff, m, Z]; ring
    rw [hsplit, hdiag, hoff]
    dsimp only [C₀]
    linarith [hL_eq]
  have hL0 : ∫ G, altHoeffdingLinear H_s p₀ p₁ G ∂μ₁ = 0 := by
    unfold altHoeffdingLinear
    rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    exact Finset.sum_eq_zero fun s hs ↦ by
      rw [integral_const_mul, integral_altSiteCentered p₀ p₁ hs, mul_zero]
  have hQ0 : ∫ G, altHoeffdingQuad H_s p₀ p₁ G ∂μ₁ = 0 := by
    unfold altHoeffdingQuad
    rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    obtain ⟨hq1, hq2, hne⟩ := Finset.mem_offDiag.mp hq
    have hind := (iIndepFun_altSiteCentered (H_s := H_s) p₀ p₁).indepFun
      (i := ⟨q.1, hq1⟩) (j := ⟨q.2, hq2⟩) (fun h ↦ hne (congrArg Subtype.val h))
    rw [hind.integral_fun_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
        Measurable.of_discrete.aestronglyMeasurable,
      integral_altSiteCentered p₀ p₁ hq1, zero_mul]
  have hcov : covariance (altHoeffdingLinear H_s p₀ p₁) (altHoeffdingQuad H_s p₀ p₁) μ₁ = 0 := by
    rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete, hL0, zero_mul, sub_zero]
    have hmul : (altHoeffdingLinear H_s p₀ p₁ * altHoeffdingQuad H_s p₀ p₁) =
        fun G ↦ ∑ t ∈ E, ∑ q ∈ E.offDiag,
          altLinearCoeff H_s p₀ p₁ t * (Z t G * (Z q.1 G * Z q.2 G)) := by
      ext G; dsimp only [Pi.mul_apply, altHoeffdingLinear, altHoeffdingQuad, E, Z]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    refine Finset.sum_eq_zero fun ⟨q₁, q₂⟩ hq ↦ ?_
    obtain ⟨hq1, hq2, hne⟩ := Finset.mem_offDiag.mp hq
    rw [integral_const_mul]
    suffices hz : ∫ G, Z t G * (Z q₁ G * Z q₂ G) ∂μ₁ = 0 by rw [hz, mul_zero]
    by_cases ht1 : t = q₁
    · subst ht1
      have hrw : (fun G ↦ Z t G * (Z t G * Z q₂ G)) = fun G ↦ (Z t G) ^ 2 * Z q₂ G := by
        ext G; ring
      have hind : (fun G ↦ (Z t G) ^ 2) ⟂ᵢ[μ₁] Z q₂ :=
        ((iIndepFun_altSiteCentered (H_s := H_s) p₀ p₁).indepFun (i := ⟨t, ht⟩) (j := ⟨q₂, hq2⟩)
          (fun h ↦ hne (congrArg Subtype.val h))).comp (continuous_pow 2).measurable measurable_id
      rw [hrw, hind.integral_fun_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
        Measurable.of_discrete.aestronglyMeasurable, integral_altSiteCentered p₀ p₁ hq2, mul_zero]
    · by_cases ht2 : t = q₂
      · subst ht2
        have hrw : (fun G ↦ Z t G * (Z q₁ G * Z t G)) = fun G ↦ (Z t G) ^ 2 * Z q₁ G := by
          ext G; ring
        have hind : (fun G ↦ (Z t G) ^ 2) ⟂ᵢ[μ₁] Z q₁ :=
          ((iIndepFun_altSiteCentered (H_s := H_s) p₀ p₁).indepFun (i := ⟨t, ht⟩) (j := ⟨q₁, hq1⟩)
            (fun h ↦ hne.symm (congrArg Subtype.val h))).comp
            (continuous_pow 2).measurable measurable_id
        rw [hrw, hind.integral_fun_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
          Measurable.of_discrete.aestronglyMeasurable, integral_altSiteCentered p₀ p₁ hq1, mul_zero]
      · let S₁ : Finset E := {⟨t, ht⟩}
        let S₂ : Finset E := {⟨q₁, hq1⟩, ⟨q₂, hq2⟩}
        have hdisj : Disjoint S₁ S₂ := by
          rw [Finset.disjoint_singleton_left]; simp [S₂, ht1, ht2]
        have hind_tup := (iIndepFun_altSiteCentered (H_s := H_s) p₀ p₁).indepFun_finset S₁ S₂ hdisj
          (fun _ ↦ Measurable.of_discrete)
        have hind : Z t ⟂ᵢ[μ₁] fun G ↦ Z q₁ G * Z q₂ G :=
          hind_tup.comp
            (φ := fun u : S₁ → ℝ ↦ u ⟨⟨t, ht⟩, Finset.mem_singleton_self _⟩)
            (ψ := fun v : S₂ → ℝ ↦ v ⟨⟨q₁, hq1⟩, Finset.mem_insert_self _ _⟩ *
              v ⟨⟨q₂, hq2⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
            (measurable_pi_apply _) ((measurable_pi_apply _).mul (measurable_pi_apply _))
        rw [hind.integral_fun_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
          Measurable.of_discrete.aestronglyMeasurable, integral_altSiteCentered p₀ p₁ ht, zero_mul]
  refine ⟨fun G ↦ ?_, hL0, hQ0, hcov⟩
  by_cases hN : (Fintype.card V).choose 2 = 0
  · have hE : nonDiagSym2Finset V = ∅ :=
      Finset.card_eq_zero.mp (by rw [card_nonDiagSym2Finset, hN])
    simp [altHoeffdingLinear, altHoeffdingQuad, hN, hE]
  · have hNsq : (((Fintype.card V).choose 2 : ℝ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN)
    have hint : ((Fintype.card V).choose 2 : ℝ) ^ 2 * ∫ X, irgGKSSSq H p₀ X ∂μ₁ = C₀ := by
      have hfn : ∀ X, ((Fintype.card V).choose 2 : ℝ) ^ 2 * irgGKSSSq H p₀ X =
          C₀ + altHoeffdingLinear H_s p₀ p₁ X + altHoeffdingQuad H_s p₀ p₁ X := fun X ↦ by
        rw [irgGKSSSq_def, mul_inv_cancel_left₀ hNsq, hsum_mat X]
      rw [← integral_const_mul]
      simp_rw [hfn]
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_add (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
        one_smul, hL0, hQ0, add_zero, add_zero]
    rw [mul_sub, irgGKSSSq_def, mul_inv_cancel_left₀ hNsq, hsum_mat G, hint]
    ring

private lemma alt_quad_variance_le (hH : IsProductGraphRKHS H H_s)
    (p₀ p₁ : Sym2 V → unitInterval) :
    variance (altHoeffdingQuad H_s p₀ p₁) (inhomogeneousRandomMeasure V p₁) ≤
      2 * (irgActivePairCount V p₁ : ℝ) ^ 2 * kernelDiffMax H_s ^ 4 * irgVarMax p₁ ^ 2 := by
  set E := nonDiagSym2Finset V
  set μ₁ := inhomogeneousRandomMeasure V p₁
  let Z := altSiteCentered H_s p₀ p₁
  obtain ⟨_, _, hQ0, _⟩ := alt_hoeffding_decomp hH p₀ p₁
  rw [variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable hQ0]
  have hsq : (fun G ↦ (altHoeffdingQuad H_s p₀ p₁ G) ^ 2) =
      fun G ↦ ∑ q₁ ∈ E.offDiag, ∑ q₂ ∈ E.offDiag,
        (Z q₁.1 G * Z q₁.2 G) * (Z q₂.1 G * Z q₂.2 G) := by
    ext G; dsimp only [altHoeffdingQuad, E, Z]
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q₁ _ ↦ Finset.mul_sum _ _ _
  rw [hsq, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  have hinner : ∀ q₁ ∈ E.offDiag,
      ∫ G, (∑ q₂ ∈ E.offDiag, (Z q₁.1 G * Z q₁.2 G) * (Z q₂.1 G * Z q₂.2 G)) ∂μ₁ ≤
        2 * ((∫ G, (Z q₁.1 G) ^ 2 ∂μ₁) * ∫ G, (Z q₁.2 G) ^ 2 ∂μ₁) := by
    intro ⟨a, b⟩ hq₁
    obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hq₁
    rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    let P : Finset (Sym2 V × Sym2 V) := {(a, b), (b, a)}
    have hvanish : ∀ q₂ ∈ E.offDiag, q₂ ∉ P →
        ∫ G, (Z a G * Z b G) * (Z q₂.1 G * Z q₂.2 G) ∂μ₁ = 0 := by
      intro ⟨c, d⟩ hq₂ hnot
      obtain ⟨hc, hd, hcd⟩ := Finset.mem_offDiag.mp hq₂
      have hcases : (c ≠ a ∧ c ≠ b) ∨ (d ≠ a ∧ d ≠ b) := by
        simp only [P, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hnot
        by_cases hca : c = a
        · by_cases hdb : d = b
          · exact (hnot (Or.inl ⟨hca, hdb⟩)).elim
          · exact Or.inr ⟨fun hda ↦ hcd (hca.trans hda.symm), hdb⟩
        · by_cases hcb : c = b
          · by_cases hda : d = a
            · exact (hnot (Or.inr ⟨hcb, hda⟩)).elim
            · exact Or.inr ⟨hda, fun hdb ↦ hcd (hcb.trans hdb.symm)⟩
          · exact Or.inl ⟨hca, hcb⟩
      rcases hcases with ⟨hca, hcb⟩ | ⟨hda, hdb⟩
      · let S₁ : Finset E := {⟨c, hc⟩}
        let S₂ : Finset E := {⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩}
        have hdisj : Disjoint S₁ S₂ := by
          rw [Finset.disjoint_singleton_left]; simp [S₂, hca, hcb, hcd]
        have hind_tup := (iIndepFun_altSiteCentered (H_s := H_s) p₀ p₁).indepFun_finset S₁ S₂ hdisj
          (fun _ ↦ Measurable.of_discrete)
        have hind : Z c ⟂ᵢ[μ₁] fun G ↦ Z a G * Z b G * Z d G :=
          hind_tup.comp
            (φ := fun u : S₁ → ℝ ↦ u ⟨⟨c, hc⟩, Finset.mem_singleton_self _⟩)
            (ψ := fun v : S₂ → ℝ ↦ v ⟨⟨a, ha⟩, Finset.mem_insert_self _ _⟩ *
              v ⟨⟨b, hb⟩, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩ *
              v ⟨⟨d, hd⟩, Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩)
            (by fun_prop) (by fun_prop)
        have hrw : (fun G ↦ (Z a G * Z b G) * (Z c G * Z d G)) =
            fun G ↦ Z c G * (Z a G * Z b G * Z d G) := by ext G; ring
        rw [hrw, hind.integral_fun_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
          Measurable.of_discrete.aestronglyMeasurable, integral_altSiteCentered p₀ p₁ hc, zero_mul]
      · let S₁ : Finset E := {⟨d, hd⟩}
        let S₂ : Finset E := {⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩}
        have hdisj : Disjoint S₁ S₂ := by
          rw [Finset.disjoint_singleton_left]; simp [S₂, hda, hdb, hcd.symm]
        have hind_tup := (iIndepFun_altSiteCentered (H_s := H_s) p₀ p₁).indepFun_finset S₁ S₂ hdisj
          (fun _ ↦ Measurable.of_discrete)
        have hind : Z d ⟂ᵢ[μ₁] fun G ↦ Z a G * Z b G * Z c G :=
          hind_tup.comp
            (φ := fun u : S₁ → ℝ ↦ u ⟨⟨d, hd⟩, Finset.mem_singleton_self _⟩)
            (ψ := fun v : S₂ → ℝ ↦ v ⟨⟨a, ha⟩, Finset.mem_insert_self _ _⟩ *
              v ⟨⟨b, hb⟩, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩ *
              v ⟨⟨c, hc⟩, Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩)
            (by fun_prop) (by fun_prop)
        have hrw : (fun G ↦ (Z a G * Z b G) * (Z c G * Z d G)) =
            fun G ↦ Z d G * (Z a G * Z b G * Z c G) := by ext G; ring
        rw [hrw, hind.integral_fun_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
          Measurable.of_discrete.aestronglyMeasurable, integral_altSiteCentered p₀ p₁ hd, zero_mul]
    have hsubP : P ⊆ E.offDiag := fun q hq ↦ by
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩
      · exact Finset.mem_offDiag.mpr ⟨hb, ha, hab.symm⟩
    rw [← Finset.sum_subset hsubP (fun q hq hnot ↦ hvanish q hq hnot)]
    have hind_sq : (fun G ↦ (Z a G) ^ 2) ⟂ᵢ[μ₁] fun G ↦ (Z b G) ^ 2 :=
      ((iIndepFun_altSiteCentered (H_s := H_s) p₀ p₁).indepFun (i := ⟨a, ha⟩) (j := ⟨b, hb⟩)
        (fun h ↦ hab (congrArg Subtype.val h))).comp
        (continuous_pow 2).measurable (continuous_pow 2).measurable
    have heval : ∀ q ∈ P, ∫ G, (Z a G * Z b G) * (Z q.1 G * Z q.2 G) ∂μ₁ =
        (∫ G, (Z a G) ^ 2 ∂μ₁) * ∫ G, (Z b G) ^ 2 ∂μ₁ := by
      intro q hq
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;>
        · rw [show (fun G ↦ (Z a G * Z b G) * (Z _ G * Z _ G)) =
            fun G ↦ (Z a G) ^ 2 * (Z b G) ^ 2 by ext G; ring,
            hind_sq.integral_fun_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
              Measurable.of_discrete.aestronglyMeasurable]
    rw [Finset.sum_congr rfl heval, Finset.sum_const, nsmul_eq_mul]
    have hcard : (P.card : ℝ) ≤ 2 := by
      dsimp only [P]
      exact_mod_cast (Finset.card_insert_le (a, b) {(b, a)}).trans (by simp)
    exact mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hsum_Z2 : (∑ s ∈ E, ∫ G, (Z s G) ^ 2 ∂μ₁) ≤
      (irgActivePairCount V p₁ : ℝ) * kernelDiffMax H_s ^ 2 * irgVarMax p₁ := by
    have hsubA : irgActivePairs V p₁ ⊆ E := fun s hs ↦ (mem_irgActivePairs_iff.mp hs).1
    have heqA : (∑ s ∈ E, ∫ G, (Z s G) ^ 2 ∂μ₁) =
        ∑ s ∈ irgActivePairs V p₁, ∫ G, (Z s G) ^ 2 ∂μ₁ := by
      rw [← Finset.sum_subset hsubA]
      intro s hs hnot
      rw [integral_sq_altSiteCentered p₀ p₁ hs]
      rw [mem_irgActivePairs_iff, not_and_or] at hnot
      rcases hnot with h | h
      · exact (h hs).elim
      · rw [not_and_or, not_lt, not_lt] at h
        rcases h with h0 | h1
        · simp [le_antisymm h0 (p₁ s).2.1]
        · simp [le_antisymm (p₁ s).2.2 h1]
    rw [heqA]
    calc (∑ s ∈ irgActivePairs V p₁, ∫ G, (Z s G) ^ 2 ∂μ₁)
        ≤ ∑ _ ∈ irgActivePairs V p₁, (kernelDiffMax H_s ^ 2 * irgVarMax p₁) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hsE := (mem_irgActivePairs_iff.mp hs).1
          rw [integral_sq_altSiteCentered p₀ p₁ hsE]
          have hd_sq : (siteKernelDiff H_s s) ^ 2 ≤ kernelDiffMax H_s ^ 2 := by
            rw [← sq_abs (siteKernelDiff H_s s)]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (kernelDiffMin_le_and_le_kernelDiffMax hH hsE).2.2.1 2
          have hasym_le1 : (1 - 2 * (p₀ s : ℝ)) ^ 2 ≤ 1 := by
            nlinarith [(p₀ s).2.1, (p₀ s).2.2]
          have hp_le : (p₁ s : ℝ) * (1 - (p₁ s : ℝ)) ≤ irgVarMax p₁ :=
            (irgVarMin_le_and_le_irgVarMax hs).2.2.1
          calc (siteKernelDiff H_s s) ^ 2 * (1 - 2 * (p₀ s : ℝ)) ^ 2 *
                ((p₁ s : ℝ) * (1 - (p₁ s : ℝ)))
              ≤ kernelDiffMax H_s ^ 2 * 1 * irgVarMax p₁ :=
                mul_le_mul (mul_le_mul hd_sq hasym_le1 (sq_nonneg _) (sq_nonneg _))
                  hp_le (mul_nonneg (p₁ s).2.1 (sub_nonneg.mpr (p₁ s).2.2)) (by positivity)
            _ = kernelDiffMax H_s ^ 2 * irgVarMax p₁ := by ring
      _ = (irgActivePairCount V p₁ : ℝ) * kernelDiffMax H_s ^ 2 * irgVarMax p₁ := by
          rw [Finset.sum_const, nsmul_eq_mul, irgActivePairCount_def]; ring
  have hsum_nn : 0 ≤ ∑ s ∈ E, ∫ G, (Z s G) ^ 2 ∂μ₁ :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hoff_sub : E.offDiag ⊆ E ×ˢ E := fun q hq ↦
    Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hq).1, (Finset.mem_offDiag.mp hq).2.1⟩
  calc (∑ q₁ ∈ E.offDiag, ∫ G, (∑ q₂ ∈ E.offDiag,
          (Z q₁.1 G * Z q₁.2 G) * (Z q₂.1 G * Z q₂.2 G)) ∂μ₁)
      ≤ ∑ q₁ ∈ E.offDiag, 2 * ((∫ G, (Z q₁.1 G) ^ 2 ∂μ₁) * ∫ G, (Z q₁.2 G) ^ 2 ∂μ₁) :=
        Finset.sum_le_sum hinner
    _ ≤ ∑ q₁ ∈ E ×ˢ E, 2 * ((∫ G, (Z q₁.1 G) ^ 2 ∂μ₁) * ∫ G, (Z q₁.2 G) ^ 2 ∂μ₁) :=
        Finset.sum_le_sum_of_subset_of_nonneg hoff_sub fun _ _ _ ↦
          mul_nonneg zero_le_two (mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
            (integral_nonneg fun _ ↦ sq_nonneg _))
    _ = 2 * (∑ s ∈ E, ∫ G, (Z s G) ^ 2 ∂μ₁) ^ 2 := by
        rw [Finset.sum_product]
        dsimp only
        simp_rw [← Finset.mul_sum]
        congr 1
        rw [sq, Finset.sum_mul]
    _ ≤ 2 * ((irgActivePairCount V p₁ : ℝ) * kernelDiffMax H_s ^ 2 * irgVarMax p₁) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum_nn hsum_Z2 2) zero_le_two
    _ = 2 * (irgActivePairCount V p₁ : ℝ) ^ 2 * kernelDiffMax H_s ^ 4 * irgVarMax p₁ ^ 2 := by
        ring

private lemma alt_integral_abs_le_sqrt_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ2 : MemLp Z 2 P) :
    ∫ ω, |Z ω| ∂P ≤ Real.sqrt (∫ ω, (Z ω) ^ 2 ∂P) := by
  set s := Real.sqrt (∫ ω, (Z ω) ^ 2 ∂P)
  have hint_abs : Integrable (fun ω ↦ |Z ω|) P := (hZ2.integrable one_le_two).abs
  have hint_sq : Integrable (fun ω ↦ (Z ω) ^ 2) P := hZ2.integrable_sq
  have hsq_nn : 0 ≤ ∫ ω, (Z ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg (Z ω)
  by_cases hs0 : s = 0
  · have hint0 : ∫ ω, (Z ω) ^ 2 ∂P = 0 := (Real.sqrt_eq_zero hsq_nn).mp hs0
    have hae0 : ∀ᵐ ω ∂P, (Z ω) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω ↦ sq_nonneg (Z ω))
        hint_sq).mp hint0
    have habs0 : ∫ ω, |Z ω| ∂P = 0 :=
      (integral_congr_ae (hae0.mono fun ω hω ↦ by simp [sq_eq_zero_iff.mp hω])).trans
        (integral_zero Ω ℝ)
    linarith [Real.sqrt_nonneg (∫ ω, (Z ω) ^ 2 ∂P)]
  · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
    calc ∫ ω, |Z ω| ∂P
        ≤ ∫ ω, (s ^ 2 + (Z ω) ^ 2) / (2 * s) ∂P :=
          integral_mono hint_abs (((integrable_const (s ^ 2)).add hint_sq).div_const (2 * s))
            fun ω ↦ (le_div_iff₀ (by positivity)).mpr
              (by nlinarith [sq_nonneg (|Z ω| - s), sq_abs (Z ω)])
      _ = (s ^ 2 + ∫ ω, (Z ω) ^ 2 ∂P) / (2 * s) := by
          rw [integral_div, integral_add (integrable_const _) hint_sq, integral_const]
          simp [probReal_univ]
      _ = s := by rw [← Real.sq_sqrt hsq_nn]; field_simp [hs_pos.ne']; ring

private lemma alt_wasserstein_coupling_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W W_L : Ω → ℝ}
    (hW : Measurable W) (hWL : Measurable W_L)
    (hW_int : Integrable W P) (hWL_int : Integrable W_L P) {δ₁ δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (hl1 : ∫ ω, |W ω - W_L ω| ∂P ≤ δ₁)
    (hwL : TauCeti.wassersteinEDist 1 (P.map W_L) (gaussianReal 0 1) ≤ ENNReal.ofReal δ₂) :
    TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤ ENNReal.ofReal (δ₁ + δ₂) := by
  have _ : IsProbabilityMeasure (P.map W) := ⟨by rw [Measure.map_apply hW MeasurableSet.univ]; simp⟩
  have _ : IsProbabilityMeasure (P.map W_L) :=
    ⟨by rw [Measure.map_apply hWL MeasurableSet.univ]; simp⟩
  have hmom_W : TauCeti.HasFiniteMoment 1 (P.map W) := by
    rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hW.aemeasurable 0]
    exact (memLp_congr_eNorm (measurable_edist_left.comp hW).aestronglyMeasurable
      hW_int.aestronglyMeasurable
      (.of_forall fun _ ↦ by simp [eDist_eq_eNorm_sub])).2 (memLp_one_iff_integrable.mpr hW_int)
  have hγ_int : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hmom_γ : TauCeti.HasFiniteMoment 1 (gaussianReal 0 1) := by
    rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
      measurable_edist_right.aestronglyMeasurable]
    exact (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable hγ_int.aestronglyMeasurable
      (.of_forall fun _ ↦ by simp [edist_comm, eDist_eq_eNorm_sub])).2
      (memLp_one_iff_integrable.mpr hγ_int)
  rw [TauCeti.wassersteinEDist_one_eq_iSup hmom_W hmom_γ]
  refine iSup₂_le fun h hh ↦ ENNReal.ofReal_le_ofReal ?_
  have hhW_int : Integrable (fun ω ↦ h (W ω)) P :=
    ((integrable_const |h 0|).add hW_int.norm).mono'
      (hh.continuous.measurable.comp hW).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        have hlip := hh.dist_le_mul (W ω) 0
        simp only [Real.dist_eq, sub_zero, NNReal.coe_one, one_mul, Pi.add_apply,
          Real.norm_eq_abs] at hlip ⊢
        linarith [abs_sub_abs_le_abs_sub (h (W ω)) (h 0)])
  have hhWL_int : Integrable (fun ω ↦ h (W_L ω)) P :=
    ((integrable_const |h 0|).add hWL_int.norm).mono'
      (hh.continuous.measurable.comp hWL).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        have hlip := hh.dist_le_mul (W_L ω) 0
        simp only [Real.dist_eq, sub_zero, NNReal.coe_one, one_mul, Pi.add_apply,
          Real.norm_eq_abs] at hlip ⊢
        linarith [abs_sub_abs_le_abs_sub (h (W_L ω)) (h 0)])
  have hh_map_WL : Integrable h (P.map W_L) :=
    (integrable_map_measure hh.continuous.aestronglyMeasurable hWL.aemeasurable).mpr hhWL_int
  have hh_γ : Integrable h (gaussianReal 0 1) :=
    ((integrable_const |h 0|).add hγ_int.norm).mono'
      hh.continuous.aestronglyMeasurable (Eventually.of_forall fun z ↦ by
        have hlip := hh.dist_le_mul z 0
        simp only [Real.dist_eq, sub_zero, NNReal.coe_one, one_mul, Pi.add_apply, id_eq,
          Real.norm_eq_abs] at hlip ⊢
        linarith [abs_sub_abs_le_abs_sub (h z) (h 0)])
  rw [integral_map hW.aemeasurable hh.continuous.aestronglyMeasurable]
  have hstep1 : ∫ ω, h (W ω) ∂P - ∫ ω, h (W_L ω) ∂P ≤ δ₁ := by
    rw [← integral_sub hhW_int hhWL_int]
    refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
    refine (integral_mono (hhW_int.sub hhWL_int).abs (hW_int.sub hWL_int).abs fun ω ↦ ?_).trans hl1
    have hlip := hh.dist_le_mul (W ω) (W_L ω)
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, Pi.sub_apply] using hlip
  have hstep2 : ∫ ω, h (W_L ω) ∂P - ∫ z, h z ∂gaussianReal 0 1 ≤ δ₂ := by
    rw [← integral_map hWL.aemeasurable hh.continuous.aestronglyMeasurable]
    have hkr := (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hh hh_map_WL
      hh_γ).trans hwL
    exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp hkr |>.trans_eq
      (ENNReal.toReal_ofReal hδ₂)
  linarith

private lemma alt_linear_bounds (hH : IsProductGraphRKHS H H_s)
    {p₀ p₁ : Sym2 V → unitInterval} (hA₁ : (irgActivePairs V p₁).Nonempty)
    (hasym₀ : ∀ s ∈ irgActivePairs V p₁, (p₀ s : ℝ) ≠ 1 / 2) :
    0 < irgAltAsymMin p₀ p₁ ∧
      (∀ s ∈ nonDiagSym2Finset V, |altLinearCoeff H_s p₀ p₁ s| ≤
        2 + 2 * ((Fintype.card V).choose 2 : ℝ) * kernelDiffMax H_s) ∧
      4 * kernelDiffMin H_s ^ 2 * irgAltAsymMin p₀ p₁ * irgVarMin p₁ *
          (irgActivePairCount V p₁ : ℝ) ≤
        variance (altHoeffdingLinear H_s p₀ p₁) (inhomogeneousRandomMeasure V p₁) ∧
      4 * kernelDiffMin H_s ^ 4 * irgAltAsymMin p₀ p₁ * irgVarMin p₁ ^ 3 *
          (irgActivePairCount V p₁ : ℝ) ^ 3 ≤
        variance (altHoeffdingLinear H_s p₀ p₁) (inhomogeneousRandomMeasure V p₁) := by
  set E := nonDiagSym2Finset V
  set μ₁ := inhomogeneousRandomMeasure V p₁
  let Z := altSiteCentered H_s p₀ p₁
  obtain ⟨s₀, hs₀A⟩ := id hA₁
  have hs₀E : s₀ ∈ E := (mem_irgActivePairs_iff.mp hs₀A).1
  obtain ⟨hd_pos, hd1, hd2, hd_le2⟩ := kernelDiffMin_le_and_le_kernelDiffMax hH hs₀E
  obtain ⟨hp_pos, hp1, hp2, hp_le4⟩ := irgVarMin_le_and_le_irgVarMax hs₀A
  have hd_min_le2 : kernelDiffMin H_s ≤ 2 := (hd1.trans hd2).trans hd_le2
  have hp_min_le4 : irgVarMin p₁ ≤ 1 / 4 := (hp1.trans hp2).trans hp_le4
  have hdp_le1 : kernelDiffMin H_s * irgVarMin p₁ ≤ 1 := by nlinarith
  have hasym_pos : 0 < irgAltAsymMin p₀ p₁ := by
    simp only [irgAltAsymMin, hA₁, ↓reduceDIte]
    refine (Finset.lt_inf'_iff hA₁).mpr fun s hs ↦ ?_
    exact sq_pos_of_ne_zero (by intro h0; exact hasym₀ s hs (by linarith))
  have hcoeff_eq : ∀ s ∈ E, altLinearCoeff H_s p₀ p₁ s =
      -2 * (1 + ∑ s' ∈ E.erase s, |siteKernelDiff H_s s'| *
        ((p₀ s' : ℝ) * (1 - (p₁ s' : ℝ)) + (1 - (p₀ s' : ℝ)) * (p₁ s' : ℝ))) := fun s _ ↦ by
    unfold altLinearCoeff
    have hsum : (∑ s' ∈ E.erase s, altSiteMean H_s p₀ p₁ s') =
        -∑ s' ∈ E.erase s, |siteKernelDiff H_s s'| *
          ((p₀ s' : ℝ) * (1 - (p₁ s' : ℝ)) + (1 - (p₀ s' : ℝ)) * (p₁ s' : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s' hs' ↦ ?_
      rw [altSiteMean, abs_of_neg (hH.siteKernelDiff_neg (Finset.mem_erase.mp hs').2)]
      ring
    rw [hsum]; ring
  have hcross_bounds : ∀ t : Sym2 V,
      (p₁ t : ℝ) * (1 - (p₁ t : ℝ)) ≤
          (p₀ t : ℝ) * (1 - (p₁ t : ℝ)) + (1 - (p₀ t : ℝ)) * (p₁ t : ℝ) ∧
        (p₀ t : ℝ) * (1 - (p₁ t : ℝ)) + (1 - (p₀ t : ℝ)) * (p₁ t : ℝ) ≤ 1 := fun t ↦ by
    have ha0 := (p₀ t).2.1; have ha1 := (p₀ t).2.2
    have hb0 := (p₁ t).2.1; have hb1 := (p₁ t).2.2
    refine ⟨?_, ?_⟩
    · have hid : (p₀ t : ℝ) * (1 - (p₁ t : ℝ)) + (1 - (p₀ t : ℝ)) * (p₁ t : ℝ) -
          (p₁ t : ℝ) * (1 - (p₁ t : ℝ)) =
          (1 - (p₀ t : ℝ)) * (p₁ t : ℝ) ^ 2 + (p₀ t : ℝ) * (1 - (p₁ t : ℝ)) ^ 2 := by ring
      have hnn : 0 ≤ (1 - (p₀ t : ℝ)) * (p₁ t : ℝ) ^ 2 + (p₀ t : ℝ) * (1 - (p₁ t : ℝ)) ^ 2 :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr ha1) (sq_nonneg _))
          (mul_nonneg ha0 (sq_nonneg _))
      linarith
    · have hid : 1 - ((p₀ t : ℝ) * (1 - (p₁ t : ℝ)) + (1 - (p₀ t : ℝ)) * (p₁ t : ℝ)) =
          (p₀ t : ℝ) * (p₁ t : ℝ) + (1 - (p₀ t : ℝ)) * (1 - (p₁ t : ℝ)) := by ring
      have hnn : 0 ≤ (p₀ t : ℝ) * (p₁ t : ℝ) + (1 - (p₀ t : ℝ)) * (1 - (p₁ t : ℝ)) :=
        add_nonneg (mul_nonneg ha0 hb0) (mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1))
      linarith
  have hcoeff_ub : ∀ s ∈ E, |altLinearCoeff H_s p₀ p₁ s| ≤
      2 + 2 * ((Fintype.card V).choose 2 : ℝ) * kernelDiffMax H_s := fun s hs ↦ by
    have hsum_nn : 0 ≤ ∑ s' ∈ E.erase s, |siteKernelDiff H_s s'| *
        ((p₀ s' : ℝ) * (1 - (p₁ s' : ℝ)) + (1 - (p₀ s' : ℝ)) * (p₁ s' : ℝ)) :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (abs_nonneg _)
        ((mul_nonneg (p₁ t).2.1 (sub_nonneg.mpr (p₁ t).2.2)).trans (hcross_bounds t).1)
    have hsum_le : (∑ s' ∈ E.erase s, |siteKernelDiff H_s s'| *
        ((p₀ s' : ℝ) * (1 - (p₁ s' : ℝ)) + (1 - (p₀ s' : ℝ)) * (p₁ s' : ℝ))) ≤
        ((Fintype.card V).choose 2 : ℝ) * kernelDiffMax H_s := by
      calc (∑ s' ∈ E.erase s, _)
          ≤ ∑ _ ∈ E.erase s, kernelDiffMax H_s := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have htE := (Finset.mem_erase.mp ht).2
            calc |siteKernelDiff H_s t| * _ ≤ |siteKernelDiff H_s t| * 1 :=
                  mul_le_mul_of_nonneg_left (hcross_bounds t).2 (abs_nonneg _)
              _ = |siteKernelDiff H_s t| := mul_one _
              _ ≤ kernelDiffMax H_s := (kernelDiffMin_le_and_le_kernelDiffMax hH htE).2.2.1
        _ = ((E.erase s).card : ℝ) * kernelDiffMax H_s := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Fintype.card V).choose 2 : ℝ) * kernelDiffMax H_s := by
            refine mul_le_mul_of_nonneg_right ?_ (hd_pos.le.trans (hd1.trans hd2))
            rw [← card_nonDiagSym2Finset V]
            exact Nat.cast_le.mpr Finset.card_erase_le
    rw [hcoeff_eq s hs, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_nonneg (by linarith)]
    linarith
  have hvarL_eq : variance (altHoeffdingLinear H_s p₀ p₁) μ₁ = ∑ s ∈ E,
      (altLinearCoeff H_s p₀ p₁ s) ^ 2 * (siteKernelDiff H_s s) ^ 2 *
        (1 - 2 * (p₀ s : ℝ)) ^ 2 * ((p₁ s : ℝ) * (1 - (p₁ s : ℝ))) := by
    have hL_fn : altHoeffdingLinear H_s p₀ p₁ =
        ∑ s ∈ E, fun G ↦ altLinearCoeff H_s p₀ p₁ s * Z s G := by
      ext G; simp [altHoeffdingLinear, E, Z]
    rw [hL_fn, IndepFun.variance_sum (fun _ _ ↦ MemLp.of_discrete)]
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [variance_const_mul, variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable
        (integral_altSiteCentered p₀ p₁ hs), integral_sq_altSiteCentered p₀ p₁ hs]
      ring
    · intro s hs t ht hst
      exact ((iIndepFun_altSiteCentered (H_s := H_s) p₀ p₁).indepFun (i := ⟨s, hs⟩) (j := ⟨t, ht⟩)
        (fun h ↦ hst (congrArg Subtype.val h))).comp
        (measurable_const_mul _) (measurable_const_mul _)
  have hsubA : irgActivePairs V p₁ ⊆ E := fun s hs ↦ (mem_irgActivePairs_iff.mp hs).1
  have hcoeff_sq_ge : ∀ s ∈ irgActivePairs V p₁,
      4 ≤ (altLinearCoeff H_s p₀ p₁ s) ^ 2 ∧
        4 * (irgActivePairCount V p₁ : ℝ) ^ 2 * kernelDiffMin H_s ^ 2 * irgVarMin p₁ ^ 2 ≤
          (altLinearCoeff H_s p₀ p₁ s) ^ 2 := fun s hs ↦ by
    have hsE := hsubA hs
    have herase : (irgActivePairs V p₁).erase s ⊆ E.erase s :=
      Finset.erase_subset_erase s hsubA
    have hsum_nn : 0 ≤ ∑ s' ∈ E.erase s, |siteKernelDiff H_s s'| *
        ((p₀ s' : ℝ) * (1 - (p₁ s' : ℝ)) + (1 - (p₀ s' : ℝ)) * (p₁ s' : ℝ)) :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (abs_nonneg _)
        ((mul_nonneg (p₁ t).2.1 (sub_nonneg.mpr (p₁ t).2.2)).trans (hcross_bounds t).1)
    have hsum_lo : ((irgActivePairCount V p₁ : ℝ) - 1) * (kernelDiffMin H_s * irgVarMin p₁) ≤
        ∑ s' ∈ E.erase s, |siteKernelDiff H_s s'| *
          ((p₀ s' : ℝ) * (1 - (p₁ s' : ℝ)) + (1 - (p₀ s' : ℝ)) * (p₁ s' : ℝ)) := by
      have hcard_er : (((irgActivePairs V p₁).erase s).card : ℝ) =
          (irgActivePairCount V p₁ : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hs, Nat.cast_sub (Finset.card_pos.mpr ⟨s, hs⟩),
          Nat.cast_one, irgActivePairCount_def]
      rw [← hcard_er]
      calc (((irgActivePairs V p₁).erase s).card : ℝ) * (kernelDiffMin H_s * irgVarMin p₁)
          = ∑ _ ∈ (irgActivePairs V p₁).erase s, (kernelDiffMin H_s * irgVarMin p₁) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ s' ∈ (irgActivePairs V p₁).erase s, |siteKernelDiff H_s s'| *
              ((p₀ s' : ℝ) * (1 - (p₁ s' : ℝ)) + (1 - (p₀ s' : ℝ)) * (p₁ s' : ℝ)) := by
            refine Finset.sum_le_sum fun s' hs' ↦ mul_le_mul
              (kernelDiffMin_le_and_le_kernelDiffMax hH (Finset.mem_erase.mp (herase hs')).2).2.1
              ((irgVarMin_le_and_le_irgVarMax (Finset.mem_erase.mp hs').2).2.1.trans
                (hcross_bounds s').1) hp_pos.le (abs_nonneg _)
        _ ≤ ∑ s' ∈ E.erase s, _ := Finset.sum_le_sum_of_subset_of_nonneg herase fun t _ _ ↦
            mul_nonneg (abs_nonneg _)
              ((mul_nonneg (p₁ t).2.1 (sub_nonneg.mpr (p₁ t).2.2)).trans (hcross_bounds t).1)
    have h1_ge : (irgActivePairCount V p₁ : ℝ) * kernelDiffMin H_s * irgVarMin p₁ ≤
        1 + ∑ s' ∈ E.erase s, |siteKernelDiff H_s s'| *
          ((p₀ s' : ℝ) * (1 - (p₁ s' : ℝ)) + (1 - (p₀ s' : ℝ)) * (p₁ s' : ℝ)) := by nlinarith
    rw [hcoeff_eq s hsE]
    refine ⟨by nlinarith, ?_⟩
    have hsq := pow_le_pow_left₀ (by positivity) h1_ge 2
    nlinarith
  have hsite_lo : ∀ s ∈ irgActivePairs V p₁,
      kernelDiffMin H_s ^ 2 * irgAltAsymMin p₀ p₁ * irgVarMin p₁ ≤
        (siteKernelDiff H_s s) ^ 2 * (1 - 2 * (p₀ s : ℝ)) ^ 2 *
          ((p₁ s : ℝ) * (1 - (p₁ s : ℝ))) := fun s hs ↦ by
    have hd_sq : kernelDiffMin H_s ^ 2 ≤ (siteKernelDiff H_s s) ^ 2 := by
      rw [← sq_abs (siteKernelDiff H_s s)]
      exact pow_le_pow_left₀ hd_pos.le
        (kernelDiffMin_le_and_le_kernelDiffMax hH (hsubA hs)).2.1 2
    have ha_lo : irgAltAsymMin p₀ p₁ ≤ (1 - 2 * (p₀ s : ℝ)) ^ 2 := by
      simp only [irgAltAsymMin, hA₁, ↓reduceDIte]
      exact Finset.inf'_le (fun t ↦ (1 - 2 * (p₀ t : ℝ)) ^ 2) hs
    have hp_lo := (irgVarMin_le_and_le_irgVarMax hs).2.1
    exact mul_le_mul (mul_le_mul hd_sq ha_lo hasym_pos.le (sq_nonneg _))
      hp_lo hp_pos.le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  refine ⟨hasym_pos, hcoeff_ub, ?_, ?_⟩
  · rw [hvarL_eq]
    calc 4 * kernelDiffMin H_s ^ 2 * irgAltAsymMin p₀ p₁ * irgVarMin p₁ *
            (irgActivePairCount V p₁ : ℝ)
        = ∑ _ ∈ irgActivePairs V p₁,
            (4 * (kernelDiffMin H_s ^ 2 * irgAltAsymMin p₀ p₁ * irgVarMin p₁)) := by
          rw [Finset.sum_const, nsmul_eq_mul, irgActivePairCount_def]; ring
      _ ≤ ∑ s ∈ irgActivePairs V p₁, (altLinearCoeff H_s p₀ p₁ s) ^ 2 *
            ((siteKernelDiff H_s s) ^ 2 * (1 - 2 * (p₀ s : ℝ)) ^ 2 *
              ((p₁ s : ℝ) * (1 - (p₁ s : ℝ)))) :=
          Finset.sum_le_sum fun s hs ↦ mul_le_mul (hcoeff_sq_ge s hs).1 (hsite_lo s hs)
            (by positivity) (sq_nonneg _)
      _ ≤ ∑ s ∈ E, _ := by
          simp_rw [← mul_assoc]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsubA fun t _ _ ↦ by
            have := (p₁ t).2.1; have : 0 ≤ 1 - (p₁ t : ℝ) := sub_nonneg.mpr (p₁ t).2.2
            positivity
  · rw [hvarL_eq]
    calc 4 * kernelDiffMin H_s ^ 4 * irgAltAsymMin p₀ p₁ * irgVarMin p₁ ^ 3 *
            (irgActivePairCount V p₁ : ℝ) ^ 3
        = ∑ _ ∈ irgActivePairs V p₁,
            ((4 * (irgActivePairCount V p₁ : ℝ) ^ 2 * kernelDiffMin H_s ^ 2 * irgVarMin p₁ ^ 2) *
              (kernelDiffMin H_s ^ 2 * irgAltAsymMin p₀ p₁ * irgVarMin p₁)) := by
          rw [Finset.sum_const, nsmul_eq_mul, irgActivePairCount_def]; ring
      _ ≤ ∑ s ∈ irgActivePairs V p₁, (altLinearCoeff H_s p₀ p₁ s) ^ 2 *
            ((siteKernelDiff H_s s) ^ 2 * (1 - 2 * (p₀ s : ℝ)) ^ 2 *
              ((p₁ s : ℝ) * (1 - (p₁ s : ℝ)))) :=
          Finset.sum_le_sum fun s hs ↦ mul_le_mul (hcoeff_sq_ge s hs).2 (hsite_lo s hs)
            (by positivity) (sq_nonneg _)
      _ ≤ ∑ s ∈ E, _ := by
          simp_rw [← mul_assoc]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsubA fun t _ _ ↦ by
            have := (p₁ t).2.1; have : 0 ≤ 1 - (p₁ t : ℝ) := sub_nonneg.mpr (p₁ t).2.2
            positivity

/-- Under `IsProductGraphRKHS`, whenever `irgActivePairs V p₁` is nonempty and `p₀ s ≠ 1 / 2` on
every pair active under `p₁`, the null statistic `irgGKSSSq H p₀` has strictly positive variance
under `inhomogeneousRandomMeasure V p₁`. -/
theorem variance_irgGKSSSq_alt_pos (hH : IsProductGraphRKHS H H_s)
    {p₀ p₁ : Sym2 V → unitInterval} (hA₁ : (irgActivePairs V p₁).Nonempty)
    (hasym₀ : ∀ s ∈ irgActivePairs V p₁, (p₀ s : ℝ) ≠ 1 / 2) :
    0 < variance (irgGKSSSq H p₀) (inhomogeneousRandomMeasure V p₁) := by
  set μ₁ := inhomogeneousRandomMeasure V p₁
  obtain ⟨hdecomp, _, _, hcov⟩ := alt_hoeffding_decomp hH p₀ p₁
  obtain ⟨hasym_pos, _, hvarL_lin, _⟩ := alt_linear_bounds hH hA₁ hasym₀
  obtain ⟨s₀, hs₀A⟩ := id hA₁
  have hs₀E := (mem_irgActivePairs_iff.mp hs₀A).1
  have hd_pos := (kernelDiffMin_le_and_le_kernelDiffMax hH hs₀E).1
  have hp_pos := (irgVarMin_le_and_le_irgVarMax hs₀A).1
  have hN₀_pos : 0 < (irgActivePairCount V p₁ : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s₀, hs₀A⟩)
  have hvarL_pos : 0 < variance (altHoeffdingLinear H_s p₀ p₁) μ₁ :=
    lt_of_lt_of_le (by positivity) hvarL_lin
  have hscale : (((Fintype.card V).choose 2 : ℝ) ^ 2) ^ 2 * variance (irgGKSSSq H p₀) μ₁ =
      variance (fun G ↦ altHoeffdingLinear H_s p₀ p₁ G + altHoeffdingQuad H_s p₀ p₁ G) μ₁ := by
    rw [← variance_sub_const Measurable.of_discrete.aestronglyMeasurable
      (∫ X, irgGKSSSq H p₀ X ∂μ₁), ← variance_const_mul]
    exact congrArg (fun f ↦ variance f μ₁) (funext hdecomp)
  rw [variance_fun_add MemLp.of_discrete MemLp.of_discrete, hcov, mul_zero, add_zero] at hscale
  have hrhs_pos : 0 < (((Fintype.card V).choose 2 : ℝ) ^ 2) ^ 2 * variance (irgGKSSSq H p₀) μ₁ :=
    by linarith [variance_nonneg (altHoeffdingQuad H_s p₀ p₁) μ₁]
  by_contra hle
  have : (((Fintype.card V).choose 2 : ℝ) ^ 2) ^ 2 * variance (irgGKSSSq H p₀) μ₁ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.mp hle)
  linarith

private noncomputable def altStandardizedLinear (H_s : Sym2 V → Type*)
    [∀ s, NormedAddCommGroup (H_s s)] [∀ s, InnerProductSpace ℝ (H_s s)]
    [∀ s, CompleteSpace (H_s s)] [∀ s, RKHS ℝ (H_s s) Bool ℝ]
    (p₀ p₁ : Sym2 V → unitInterval) (G : SimpleGraph V) : ℝ :=
  (Real.sqrt (variance (altHoeffdingLinear H_s p₀ p₁) (inhomogeneousRandomMeasure V p₁)))⁻¹ *
    altHoeffdingLinear H_s p₀ p₁ G

private lemma alt_quot_sq_ident {dmax dmin vmax asym vmin N N₀ : ℝ}
    (hd : 0 < dmin) (ha : 0 < asym) (hv : 0 < vmin) (hN : 0 < N) (hN₀ : 0 < N₀) :
    (2 * N₀ ^ 2 * dmax ^ 4 * vmax ^ 2) / (4 * dmin ^ 4 * asym * vmin ^ 3 * N₀ ^ 3) =
      ((((dmax / dmin) ^ 2 * vmax / Real.sqrt 2) /
        Real.sqrt asym / (Real.sqrt vmin) ^ 3 / Real.sqrt N) * Real.sqrt (N / N₀)) ^ 2 := by
  rw [mul_pow, div_pow, div_pow, div_pow, div_pow, mul_pow, div_pow,
    show ((Real.sqrt vmin) ^ 3) ^ 2 = ((Real.sqrt vmin) ^ 2) ^ 3 by ring,
    Real.sq_sqrt zero_le_two, Real.sq_sqrt ha.le, Real.sq_sqrt hv.le,
    Real.sq_sqrt hN.le, Real.sq_sqrt (div_nonneg hN.le hN₀.le)]
  field_simp [hd.ne', hv.ne', ha.ne', hN₀.ne', hN.ne']
  ring

private lemma alt_mesh_ident₁ (dmax : ℝ) {dmin asym vmin N N₀ : ℝ}
    (hd : 0 < dmin) (ha : 0 < asym) (hv : 0 < vmin) (hN : 0 < N) (hN₀ : 0 < N₀) :
    (2 * dmax) / (2 * dmin * Real.sqrt asym * Real.sqrt vmin * Real.sqrt N₀) =
      ((((dmax / dmin) * vmin) / Real.sqrt asym / (Real.sqrt vmin) ^ 3) / Real.sqrt N) *
        Real.sqrt (N / N₀) := by
  rw [Real.sqrt_div hN.le]
  field_simp [hd.ne', (Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hv).ne',
    (Real.sqrt_pos.mpr hN₀).ne', (Real.sqrt_pos.mpr hN).ne']
  rw [Real.sq_sqrt hv.le]

private lemma alt_mesh_ident₂ (dmax : ℝ) {dmin asym vmin N N₀ : ℝ}
    (hd : 0 < dmin) (ha : 0 < asym) (hv : 0 < vmin) (hN : 0 < N) (hN₀ : 0 < N₀) :
    (2 * N * dmax ^ 2) /
        (2 * dmin ^ 2 * Real.sqrt asym * (Real.sqrt vmin) ^ 3 * N₀ * Real.sqrt N₀) =
      (((dmax / dmin) ^ 2 / Real.sqrt asym / (Real.sqrt vmin) ^ 3) / Real.sqrt N) *
        ((N / N₀) * Real.sqrt (N / N₀)) := by
  rw [Real.sqrt_div hN.le, show N = (Real.sqrt N) ^ 2 from (Real.sq_sqrt hN.le).symm]
  field_simp [hd.ne', (Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hv).ne', hN₀.ne',
    (Real.sqrt_pos.mpr hN₀).ne', (Real.sqrt_pos.mpr hN).ne']

private lemma alt_active_param_bounds (hH : IsProductGraphRKHS H H_s)
    {p₁ : Sym2 V → unitInterval} (hA₁ : (irgActivePairs V p₁).Nonempty) :
    0 < kernelDiffMin H_s ∧ 0 ≤ kernelDiffMax H_s ∧
      0 < irgVarMin p₁ ∧ 0 ≤ irgVarMax p₁ ∧
      0 < (irgActivePairCount V p₁ : ℝ) ∧
      (irgActivePairCount V p₁ : ℝ) ≤ ((Fintype.card V).choose 2 : ℝ) ∧
      0 < ((Fintype.card V).choose 2 : ℝ) := by
  obtain ⟨s₀, hs₀A⟩ := id hA₁
  have hs₀E := (mem_irgActivePairs_iff.mp hs₀A).1
  have hd_min_pos := (kernelDiffMin_le_and_le_kernelDiffMax hH hs₀E).1
  have hd_nn : 0 ≤ kernelDiffMax H_s := hd_min_pos.le.trans
    ((kernelDiffMin_le_and_le_kernelDiffMax hH hs₀E).2.1.trans
      (kernelDiffMin_le_and_le_kernelDiffMax hH hs₀E).2.2.1)
  have hp_min_pos := (irgVarMin_le_and_le_irgVarMax hs₀A).1
  have hp_nn : 0 ≤ irgVarMax p₁ := hp_min_pos.le.trans
    ((irgVarMin_le_and_le_irgVarMax hs₀A).2.1.trans (irgVarMin_le_and_le_irgVarMax hs₀A).2.2.1)
  have hN₀_pos : 0 < (irgActivePairCount V p₁ : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s₀, hs₀A⟩)
  have hN₀_le_N : (irgActivePairCount V p₁ : ℝ) ≤ ((Fintype.card V).choose 2 : ℝ) := by
    rw [irgActivePairCount_def, ← card_nonDiagSym2Finset V]
    exact Nat.cast_le.mpr (Finset.card_le_card fun s hs ↦ (mem_irgActivePairs_iff.mp hs).1)
  exact ⟨hd_min_pos, hd_nn, hp_min_pos, hp_nn, hN₀_pos, hN₀_le_N, lt_of_lt_of_le hN₀_pos hN₀_le_N⟩

private lemma alt_l1_diff_le (hH : IsProductGraphRKHS H H_s)
    {p₀ p₁ : Sym2 V → unitInterval} (hA₁ : (irgActivePairs V p₁).Nonempty)
    (hasym₀ : ∀ s ∈ irgActivePairs V p₁, (p₀ s : ℝ) ≠ 1 / 2) :
    ∫ G, |irgAltStandardizedGKSSSq H p₀ p₁ G - altStandardizedLinear H_s p₀ p₁ G|
        ∂(inhomogeneousRandomMeasure V p₁) ≤
      (((kernelDiffMax H_s / kernelDiffMin H_s) ^ 2 * irgVarMax p₁ / Real.sqrt 2) /
        Real.sqrt (irgAltAsymMin p₀ p₁) / (Real.sqrt (irgVarMin p₁)) ^ 3 /
        Real.sqrt ((Fintype.card V).choose 2)) *
        (((Fintype.card V).choose 2 : ℝ) / (irgActivePairCount V p₁ : ℝ)) ^ 3 := by
  set μ₁ := inhomogeneousRandomMeasure V p₁
  let L := altHoeffdingLinear H_s p₀ p₁
  let Q := altHoeffdingQuad H_s p₀ p₁
  obtain ⟨hdecomp, hL0, hQ0, hcov⟩ := alt_hoeffding_decomp hH p₀ p₁
  obtain ⟨hasym_pos, _, hvarL_lin, hvarL_cub⟩ := alt_linear_bounds hH hA₁ hasym₀
  have hvarQ_le := alt_quad_variance_le hH p₀ p₁
  obtain ⟨hd_min_pos, hd_nn, hp_min_pos, hp_nn, hN₀_pos, hN₀_le_N, hN_pos⟩ :=
    alt_active_param_bounds hH hA₁
  set r := ((Fintype.card V).choose 2 : ℝ) / (irgActivePairCount V p₁ : ℝ)
  have hr_ge1 : 1 ≤ r := (one_le_div hN₀_pos).mpr hN₀_le_N
  have hsr_le_r3 : Real.sqrt r ≤ r ^ 3 := by
    have hsq := Real.mul_self_sqrt (le_trans zero_le_one hr_ge1)
    have hsr_le_r : Real.sqrt r ≤ r := by nlinarith
    have hr_le_r3 : r ≤ r ^ 3 := by nlinarith [sq_nonneg (r - 1)]
    exact hsr_le_r.trans hr_le_r3
  have hvarL_pos : 0 < variance L μ₁ := lt_of_lt_of_le (by positivity) hvarL_lin
  set σ_L := Real.sqrt (variance L μ₁)
  have hσL_pos : 0 < σ_L := Real.sqrt_pos.mpr hvarL_pos
  have hvar_tot_eq : variance (fun G ↦ L G + Q G) μ₁ = variance L μ₁ + variance Q μ₁ := by
    rw [variance_fun_add MemLp.of_discrete MemLp.of_discrete, hcov, mul_zero, add_zero]
  have hvar_tot_pos : 0 < variance (fun G ↦ L G + Q G) μ₁ := by
    rw [hvar_tot_eq]; linarith [variance_nonneg Q μ₁]
  set σ_tot := Real.sqrt (variance (fun G ↦ L G + Q G) μ₁)
  have hσtot_pos : 0 < σ_tot := Real.sqrt_pos.mpr hvar_tot_pos
  have hσL_le_tot : σ_L ≤ σ_tot :=
    Real.sqrt_le_sqrt (by rw [hvar_tot_eq]; linarith [variance_nonneg Q μ₁])
  have hW_eq : ∀ G, irgAltStandardizedGKSSSq H p₀ p₁ G = σ_tot⁻¹ * (L G + Q G) := fun G ↦ by
    have hfn_LQ : (fun X ↦ L X + Q X) =
        fun X ↦ ((Fintype.card V).choose 2 : ℝ) ^ 2 *
          (irgGKSSSq H p₀ X - ∫ Y, irgGKSSSq H p₀ Y ∂μ₁) :=
      funext fun X ↦ (hdecomp X).symm
    have hscale : variance (fun X ↦ L X + Q X) μ₁ =
        (((Fintype.card V).choose 2 : ℝ) ^ 2) ^ 2 * variance (irgGKSSSq H p₀) μ₁ := by
      rw [hfn_LQ, variance_const_mul,
        variance_sub_const Measurable.of_discrete.aestronglyMeasurable]
    have hσ_eq : σ_tot = ((Fintype.card V).choose 2 : ℝ) ^ 2 *
        Real.sqrt (variance (irgGKSSSq H p₀) μ₁) := by
      dsimp only [σ_tot]
      rw [hscale, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hdecG := hdecomp G
    rw [irgAltStandardizedGKSSSq_def]
    change (Real.sqrt (variance (irgGKSSSq H p₀) μ₁))⁻¹ *
      (irgGKSSSq H p₀ G - ∫ X, irgGKSSSq H p₀ X ∂μ₁) = σ_tot⁻¹ * (L G + Q G)
    rw [← hdecG, hσ_eq, mul_inv]
    field_simp [hN_pos.ne']
    rfl
  have hWL_eq : ∀ G, altStandardizedLinear H_s p₀ p₁ G = σ_L⁻¹ * L G := fun _ ↦ rfl
  have hint_LQ : ∫ G, L G * Q G ∂μ₁ = 0 := by
    rwa [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete, hL0, zero_mul, sub_zero] at hcov
  have hint_L2 : ∫ G, (L G) ^ 2 ∂μ₁ = σ_L ^ 2 := by
    rw [Real.sq_sqrt hvarL_pos.le,
      variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable hL0]
  have hint_Q2 : ∫ G, (Q G) ^ 2 ∂μ₁ = variance Q μ₁ :=
    (variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable hQ0).symm
  have hsq_diff : ∫ G, (irgAltStandardizedGKSSSq H p₀ p₁ G -
      altStandardizedLinear H_s p₀ p₁ G) ^ 2 ∂μ₁ ≤ variance Q μ₁ / variance L μ₁ := by
    have hpt : (fun G ↦ (irgAltStandardizedGKSSSq H p₀ p₁ G -
        altStandardizedLinear H_s p₀ p₁ G) ^ 2) = fun G ↦
        (σ_tot⁻¹ - σ_L⁻¹) ^ 2 * (L G) ^ 2 +
          2 * (σ_tot⁻¹ - σ_L⁻¹) * σ_tot⁻¹ * (L G * Q G) +
          (σ_tot⁻¹) ^ 2 * (Q G) ^ 2 := by
      ext G; rw [hW_eq G, hWL_eq G]; ring
    rw [hpt, integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_const_mul, integral_const_mul, integral_const_mul, hint_L2, hint_LQ, hint_Q2,
      mul_zero, add_zero]
    have htot_sq : σ_tot ^ 2 = σ_L ^ 2 + variance Q μ₁ := by
      rw [Real.sq_sqrt hvar_tot_pos.le, Real.sq_sqrt hvarL_pos.le, hvar_tot_eq]
    have hident : (σ_tot⁻¹ - σ_L⁻¹) ^ 2 * σ_L ^ 2 + (σ_tot⁻¹) ^ 2 * variance Q μ₁ =
        2 * variance Q μ₁ / (σ_tot * (σ_tot + σ_L)) := by
      have hsum_pos : 0 < σ_tot + σ_L := by positivity
      field_simp [hσtot_pos.ne', hσL_pos.ne', hsum_pos.ne']
      nlinarith [htot_sq]
    rw [hident, ← Real.sq_sqrt hvarL_pos.le]
    calc 2 * variance Q μ₁ / (σ_tot * (σ_tot + σ_L))
        ≤ 2 * variance Q μ₁ / (2 * σ_L ^ 2) :=
          div_le_div_of_nonneg_left (mul_nonneg zero_le_two (variance_nonneg Q μ₁))
            (by positivity) (by nlinarith [hσL_le_tot])
      _ = variance Q μ₁ / σ_L ^ 2 := by field_simp [hσL_pos.ne']
  have hB_nn : 0 ≤ (((kernelDiffMax H_s / kernelDiffMin H_s) ^ 2 * irgVarMax p₁ / Real.sqrt 2) /
      Real.sqrt (irgAltAsymMin p₀ p₁) / (Real.sqrt (irgVarMin p₁)) ^ 3 /
      Real.sqrt ((Fintype.card V).choose 2)) :=
    div_nonneg (div_nonneg (div_nonneg (div_nonneg
      (mul_nonneg (sq_nonneg _) hp_nn) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)) (pow_nonneg (Real.sqrt_nonneg _) 3)) (Real.sqrt_nonneg _)
  have hquot_le : variance Q μ₁ / variance L μ₁ ≤
      ((((kernelDiffMax H_s / kernelDiffMin H_s) ^ 2 * irgVarMax p₁ / Real.sqrt 2) /
        Real.sqrt (irgAltAsymMin p₀ p₁) / (Real.sqrt (irgVarMin p₁)) ^ 3 /
        Real.sqrt ((Fintype.card V).choose 2)) * Real.sqrt r) ^ 2 := by
    have hnum_nn : 0 ≤ 2 * (irgActivePairCount V p₁ : ℝ) ^ 2 *
        kernelDiffMax H_s ^ 4 * irgVarMax p₁ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (pow_nonneg hd_nn 4))
        (sq_nonneg _)
    have hden_pos : 0 < 4 * kernelDiffMin H_s ^ 4 * irgAltAsymMin p₀ p₁ *
        irgVarMin p₁ ^ 3 * (irgActivePairCount V p₁ : ℝ) ^ 3 :=
      mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hd_min_pos 4)) hasym_pos)
        (pow_pos hp_min_pos 3)) (pow_pos hN₀_pos 3)
    exact (div_le_div₀ hnum_nn hvarQ_le hden_pos hvarL_cub).trans_eq
      (alt_quot_sq_ident hd_min_pos hasym_pos hp_min_pos hN_pos hN₀_pos)
  have hl1_sr : ∫ G, |irgAltStandardizedGKSSSq H p₀ p₁ G -
      altStandardizedLinear H_s p₀ p₁ G| ∂μ₁ ≤
      (((kernelDiffMax H_s / kernelDiffMin H_s) ^ 2 * irgVarMax p₁ / Real.sqrt 2) /
        Real.sqrt (irgAltAsymMin p₀ p₁) / (Real.sqrt (irgVarMin p₁)) ^ 3 /
        Real.sqrt ((Fintype.card V).choose 2)) * Real.sqrt r :=
    (alt_integral_abs_le_sqrt_sq MemLp.of_discrete).trans
      ((Real.sqrt_le_sqrt (hsq_diff.trans hquot_le)).trans_eq
        (Real.sqrt_sq (mul_nonneg hB_nn (Real.sqrt_nonneg _))))
  exact hl1_sr.trans (mul_le_mul_of_nonneg_left hsr_le_r3 hB_nn)

private lemma alt_linear_mesh_le (hH : IsProductGraphRKHS H H_s)
    {p₀ p₁ : Sym2 V → unitInterval} (hA₁ : (irgActivePairs V p₁).Nonempty)
    (hasym₀ : ∀ s ∈ irgActivePairs V p₁, (p₀ s : ℝ) ≠ 1 / 2) :
    (Real.sqrt (variance (altHoeffdingLinear H_s p₀ p₁) (inhomogeneousRandomMeasure V p₁)))⁻¹ *
        ((2 + 2 * ((Fintype.card V).choose 2 : ℝ) * kernelDiffMax H_s) * kernelDiffMax H_s) ≤
      ((((kernelDiffMax H_s / kernelDiffMin H_s) * irgVarMin p₁ +
          (kernelDiffMax H_s / kernelDiffMin H_s) ^ 2) /
        Real.sqrt (irgAltAsymMin p₀ p₁) / (Real.sqrt (irgVarMin p₁)) ^ 3) /
        Real.sqrt ((Fintype.card V).choose 2)) *
        (((Fintype.card V).choose 2 : ℝ) / (irgActivePairCount V p₁ : ℝ)) ^ 3 := by
  set μ₁ := inhomogeneousRandomMeasure V p₁
  let L := altHoeffdingLinear H_s p₀ p₁
  obtain ⟨hasym_pos, _, hvarL_lin, hvarL_cub⟩ := alt_linear_bounds hH hA₁ hasym₀
  obtain ⟨hd_min_pos, hd_nn, hp_min_pos, _, hN₀_pos, hN₀_le_N, hN_pos⟩ :=
    alt_active_param_bounds hH hA₁
  set r := ((Fintype.card V).choose 2 : ℝ) / (irgActivePairCount V p₁ : ℝ)
  have hr_ge1 : 1 ≤ r := (one_le_div hN₀_pos).mpr hN₀_le_N
  have hsr_le_r : Real.sqrt r ≤ r := by
    have hsq := Real.mul_self_sqrt (le_trans zero_le_one hr_ge1)
    nlinarith
  have hsr_le_r3 : Real.sqrt r ≤ r ^ 3 :=
    hsr_le_r.trans (by nlinarith [sq_nonneg (r - 1)])
  have hr32_le_r3 : r * Real.sqrt r ≤ r ^ 3 :=
    (mul_le_mul_of_nonneg_left hsr_le_r (by positivity)).trans
      (by nlinarith [sq_nonneg (r - 1)])
  have hvarL_pos : 0 < variance L μ₁ := lt_of_lt_of_le (by positivity) hvarL_lin
  set σ_L := Real.sqrt (variance L μ₁)
  have hσL_pos : 0 < σ_L := Real.sqrt_pos.mpr hvarL_pos
  have hσL_lo1 : 2 * kernelDiffMin H_s * Real.sqrt (irgAltAsymMin p₀ p₁) *
      Real.sqrt (irgVarMin p₁) * Real.sqrt (irgActivePairCount V p₁) ≤ σ_L := by
    have hsq : (2 * kernelDiffMin H_s * Real.sqrt (irgAltAsymMin p₀ p₁) *
        Real.sqrt (irgVarMin p₁) * Real.sqrt (irgActivePairCount V p₁)) ^ 2 =
        4 * kernelDiffMin H_s ^ 2 * irgAltAsymMin p₀ p₁ * irgVarMin p₁ *
          (irgActivePairCount V p₁ : ℝ) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hasym_pos.le,
        Real.sq_sqrt hp_min_pos.le, Real.sq_sqrt hN₀_pos.le]; ring
    exact (Real.sqrt_sq (by positivity)).symm.trans_le
      (Real.sqrt_le_sqrt (hsq.trans_le hvarL_lin))
  have hσL_lo2 : 2 * kernelDiffMin H_s ^ 2 * Real.sqrt (irgAltAsymMin p₀ p₁) *
      (Real.sqrt (irgVarMin p₁)) ^ 3 * (irgActivePairCount V p₁ : ℝ) *
      Real.sqrt (irgActivePairCount V p₁) ≤ σ_L := by
    have hsq : (2 * kernelDiffMin H_s ^ 2 * Real.sqrt (irgAltAsymMin p₀ p₁) *
        (Real.sqrt (irgVarMin p₁)) ^ 3 * (irgActivePairCount V p₁ : ℝ) *
        Real.sqrt (irgActivePairCount V p₁)) ^ 2 =
        4 * kernelDiffMin H_s ^ 4 * irgAltAsymMin p₀ p₁ * irgVarMin p₁ ^ 3 *
          (irgActivePairCount V p₁ : ℝ) ^ 3 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hasym_pos.le,
        Real.sq_sqrt hN₀_pos.le,
        show ((Real.sqrt (irgVarMin p₁)) ^ 3) ^ 2 = ((Real.sqrt (irgVarMin p₁)) ^ 2) ^ 3 by
          ring, Real.sq_sqrt hp_min_pos.le]; ring
    exact (Real.sqrt_sq (by positivity)).symm.trans_le
      (Real.sqrt_le_sqrt (hsq.trans_le hvarL_cub))
  have hsplit : σ_L⁻¹ * ((2 + 2 * ((Fintype.card V).choose 2 : ℝ) * kernelDiffMax H_s) *
      kernelDiffMax H_s) = (2 * kernelDiffMax H_s) / σ_L +
      (2 * ((Fintype.card V).choose 2 : ℝ) * kernelDiffMax H_s ^ 2) / σ_L := by
    field_simp [hσL_pos.ne']
  have hp1 : (2 * kernelDiffMax H_s) / σ_L ≤
      ((((kernelDiffMax H_s / kernelDiffMin H_s) * irgVarMin p₁) /
        Real.sqrt (irgAltAsymMin p₀ p₁) / (Real.sqrt (irgVarMin p₁)) ^ 3) /
        Real.sqrt ((Fintype.card V).choose 2)) * r ^ 3 := by
    have h1 := (div_le_div_of_nonneg_left (mul_nonneg zero_le_two hd_nn)
      (by positivity) hσL_lo1).trans_eq
      (alt_mesh_ident₁ (kernelDiffMax H_s) hd_min_pos hasym_pos hp_min_pos hN_pos hN₀_pos)
    exact h1.trans (mul_le_mul_of_nonneg_left hsr_le_r3 (by positivity))
  have hp2 : (2 * ((Fintype.card V).choose 2 : ℝ) * kernelDiffMax H_s ^ 2) / σ_L ≤
      (((kernelDiffMax H_s / kernelDiffMin H_s) ^ 2 /
        Real.sqrt (irgAltAsymMin p₀ p₁) / (Real.sqrt (irgVarMin p₁)) ^ 3) /
        Real.sqrt ((Fintype.card V).choose 2)) * r ^ 3 := by
    have h2 := (div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg zero_le_two hN_pos.le) (sq_nonneg _))
      (by positivity) hσL_lo2).trans_eq
      (alt_mesh_ident₂ (kernelDiffMax H_s) hd_min_pos hasym_pos hp_min_pos hN_pos hN₀_pos)
    exact h2.trans (mul_le_mul_of_nonneg_left hr32_le_r3 (by positivity))
  rw [hsplit]
  exact (add_le_add hp1 hp2).trans_eq (by ring)

private lemma alt_wasserstein_linear_le (hH : IsProductGraphRKHS H H_s)
    {p₀ p₁ : Sym2 V → unitInterval} (hA₁ : (irgActivePairs V p₁).Nonempty)
    (hasym₀ : ∀ s ∈ irgActivePairs V p₁, (p₀ s : ℝ) ≠ 1 / 2) :
    TauCeti.wassersteinEDist 1
        ((inhomogeneousRandomMeasure V p₁).map (altStandardizedLinear H_s p₀ p₁))
        (gaussianReal 0 1) ≤
      ENNReal.ofReal
        ((((Real.sqrt (2 / Real.pi) + 1) *
            ((kernelDiffMax H_s / kernelDiffMin H_s) * irgVarMin p₁ +
              (kernelDiffMax H_s / kernelDiffMin H_s) ^ 2) /
            Real.sqrt (irgAltAsymMin p₀ p₁) / (Real.sqrt (irgVarMin p₁)) ^ 3) /
          Real.sqrt ((Fintype.card V).choose 2)) *
          (((Fintype.card V).choose 2 : ℝ) / (irgActivePairCount V p₁ : ℝ)) ^ 3) := by
  set E := nonDiagSym2Finset V
  set μ₁ := inhomogeneousRandomMeasure V p₁
  let Z := altSiteCentered H_s p₀ p₁
  let L := altHoeffdingLinear H_s p₀ p₁
  obtain ⟨_, hL0, _, _⟩ := alt_hoeffding_decomp hH p₀ p₁
  obtain ⟨hasym_pos, hcoeff_ub, hvarL_lin, _⟩ := alt_linear_bounds hH hA₁ hasym₀
  obtain ⟨hd_min_pos, hd_nn, hp_min_pos, _, hN₀_pos, _, _⟩ := alt_active_param_bounds hH hA₁
  have hvarL_pos : 0 < variance L μ₁ := lt_of_lt_of_le (by positivity) hvarL_lin
  set σ_L := Real.sqrt (variance L μ₁)
  have hσL_pos : 0 < σ_L := Real.sqrt_pos.mpr hvarL_pos
  let ξ_L : E → SimpleGraph V → ℝ := fun e G ↦
    σ_L⁻¹ * (altLinearCoeff H_s p₀ p₁ e.1 * Z e.1 G)
  have hξ_indep : iIndepFun ξ_L μ₁ :=
    (iIndepFun_altSiteCentered (H_s := H_s) p₀ p₁).comp
      (fun e x ↦ σ_L⁻¹ * (altLinearCoeff H_s p₀ p₁ e.1 * x)) (fun _ ↦ by fun_prop)
  have hξ_mean : ∀ e : E, ∫ G, ξ_L e G ∂μ₁ = 0 := fun e ↦ by
    dsimp only [ξ_L]
    rw [integral_const_mul, integral_const_mul, integral_altSiteCentered p₀ p₁ e.2,
      mul_zero, mul_zero]
  have hWL_sum : ∀ G : SimpleGraph V, (∑ e : E, ξ_L e G) =
      altStandardizedLinear H_s p₀ p₁ G := fun G ↦ by
    dsimp only [ξ_L, altStandardizedLinear, L, μ₁, σ_L, altHoeffdingLinear]
    rw [← Finset.mul_sum]
    exact congrArg (σ_L⁻¹ * ·)
      (Finset.sum_coe_sort E (fun s ↦ altLinearCoeff H_s p₀ p₁ s * Z s G))
  have hWL_var : ∫ G, (∑ e : E, ξ_L e G) ^ 2 ∂μ₁ = 1 := by
    simp_rw [hWL_sum]
    have hm0 : ∫ G, altStandardizedLinear H_s p₀ p₁ G ∂μ₁ = 0 := by
      dsimp only [altStandardizedLinear]; rw [integral_const_mul, hL0, mul_zero]
    rw [← variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable hm0]
    change variance (fun G ↦ σ_L⁻¹ * L G) μ₁ = 1
    rw [variance_const_mul, inv_pow, Real.sq_sqrt hvarL_pos.le, inv_mul_cancel₀ hvarL_pos.ne']
  set M := σ_L⁻¹ * ((2 + 2 * ((Fintype.card V).choose 2 : ℝ) * kernelDiffMax H_s) *
    kernelDiffMax H_s)
  have hM_nn : 0 ≤ M := by positivity
  have hZ_bdd : ∀ s ∈ E, ∀ G, |Z s G| ≤ kernelDiffMax H_s := fun s hs G ↦ by
    dsimp only [Z, altSiteCentered]
    rw [abs_mul, abs_mul]
    have hd := (kernelDiffMin_le_and_le_kernelDiffMax hH hs).2.2.1
    have h1 : |1 - 2 * (p₀ s : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(p₀ s).2.2], by linarith [(p₀ s).2.1]⟩
    have h2 : |(if edgeBool s G then (1 : ℝ) else 0) - (p₁ s : ℝ)| ≤ 1 := by
      cases edgeBool s G <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact abs_le.mpr ⟨by linarith [(p₁ s).2.1, (p₁ s).2.2],
          by linarith [(p₁ s).2.1, (p₁ s).2.2]⟩
    have hprod : |1 - 2 * (p₀ s : ℝ)| *
        |(if edgeBool s G then (1 : ℝ) else 0) - (p₁ s : ℝ)| ≤ 1 := by
      nlinarith [abs_nonneg (1 - 2 * (p₀ s : ℝ)),
        abs_nonneg ((if edgeBool s G then (1 : ℝ) else 0) - (p₁ s : ℝ))]
    calc |siteKernelDiff H_s s| * |1 - 2 * (p₀ s : ℝ)| * _
        = |siteKernelDiff H_s s| * (_ * _) := mul_assoc _ _ _
      _ ≤ |siteKernelDiff H_s s| * 1 := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
      _ ≤ kernelDiffMax H_s := by linarith
  have hξ_bdd : ∀ (e : E) (G : SimpleGraph V), |ξ_L e G| ≤ M := fun e G ↦ by
    dsimp only [ξ_L, M]
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hσL_pos)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hcoeff_ub e.1 e.2) (hZ_bdd e.1 e.2 G) (abs_nonneg _) (by positivity))
      (inv_nonneg.mpr hσL_pos.le)
  have hsum_sq : ∑ e : E, ∫ G, (ξ_L e G) ^ 2 ∂μ₁ = 1 := by
    have hind_sum : variance (∑ e : E, ξ_L e) μ₁ = ∑ e : E, variance (ξ_L e) μ₁ :=
      IndepFun.variance_sum (fun _ _ ↦ MemLp.of_discrete)
        (fun e₁ _ e₂ _ hne ↦ hξ_indep.indepFun hne)
    have h1 : variance (∑ e : E, ξ_L e) μ₁ = 1 := by
      have hfn : (∑ e : E, ξ_L e) = fun G ↦ ∑ e : E, ξ_L e G := by ext G; simp
      rw [hfn, variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable
        (by rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]; simp [hξ_mean]), hWL_var]
    rw [← h1, hind_sum]
    exact Finset.sum_congr rfl fun e _ ↦
      (variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable (hξ_mean e)).symm
  have hcube_sum : ∑ e : E, ∫ G, |ξ_L e G| ^ 3 ∂μ₁ ≤ M := by
    calc ∑ e : E, ∫ G, |ξ_L e G| ^ 3 ∂μ₁
        ≤ ∑ e : E, ∫ G, M * (ξ_L e G) ^ 2 ∂μ₁ :=
          Finset.sum_le_sum fun e _ ↦ integral_mono Integrable.of_finite Integrable.of_finite
            fun G ↦ by
              dsimp only
              rw [show |ξ_L e G| ^ 3 = |ξ_L e G| * |ξ_L e G| ^ 2 by ring, sq_abs]
              exact mul_le_mul_of_nonneg_right (hξ_bdd e G) (sq_nonneg _)
      _ = M * ∑ e : E, ∫ G, (ξ_L e G) ^ 2 ∂μ₁ := by
          simp_rw [integral_const_mul]; rw [← Finset.mul_sum]
      _ = M := by rw [hsum_sq, mul_one]
  have hquad_dev : ∫ G, |∑ e : E, (ξ_L e G ^ 2 - ∫ X, ξ_L e X ^ 2 ∂μ₁)| ∂μ₁ ≤ M := by
    let U : SimpleGraph V → ℝ := fun G ↦ ∑ e : E, (ξ_L e G ^ 2 - ∫ X, ξ_L e X ^ 2 ∂μ₁)
    have hU_mean : ∫ G, U G ∂μ₁ = 0 := by
      dsimp only [U]
      rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
      exact Finset.sum_eq_zero fun e _ ↦ by
        rw [integral_sub Integrable.of_finite (integrable_const _), integral_const,
          probReal_univ, one_smul, sub_self]
    have hU_var : ∫ G, (U G) ^ 2 ∂μ₁ ≤ M ^ 2 := by
      rw [← variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable hU_mean]
      have hU_fn : U = ∑ e : E, fun G ↦ ξ_L e G ^ 2 - ∫ X, ξ_L e X ^ 2 ∂μ₁ := by ext G; simp [U]
      have hind_sq : iIndepFun (fun (e : E) G ↦ ξ_L e G ^ 2 - ∫ X, ξ_L e X ^ 2 ∂μ₁) μ₁ :=
        hξ_indep.comp (fun e x ↦ x ^ 2 - ∫ X, ξ_L e X ^ 2 ∂μ₁) (fun _ ↦ by fun_prop)
      rw [hU_fn, IndepFun.variance_sum (fun _ _ ↦ MemLp.of_discrete)
        (fun e₁ _ e₂ _ hne ↦ hind_sq.indepFun hne)]
      calc ∑ e : E, variance (fun G ↦ ξ_L e G ^ 2 - ∫ X, ξ_L e X ^ 2 ∂μ₁) μ₁
          ≤ ∑ e : E, ∫ G, M ^ 2 * (ξ_L e G) ^ 2 ∂μ₁ := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            rw [variance_sub_const Measurable.of_discrete.aestronglyMeasurable,
              variance_eq_sub MemLp.of_discrete]
            refine (sub_le_self _ (sq_nonneg _)).trans
              (integral_mono Integrable.of_finite Integrable.of_finite fun G ↦ ?_)
            simp only [Pi.pow_apply]
            have hsq_le : (ξ_L e G) ^ 2 ≤ M ^ 2 := by
              rw [← sq_abs (ξ_L e G)]; exact pow_le_pow_left₀ (abs_nonneg _) (hξ_bdd e G) 2
            nlinarith [sq_nonneg (ξ_L e G)]
        _ = M ^ 2 * ∑ e : E, ∫ G, (ξ_L e G) ^ 2 ∂μ₁ := by
            simp_rw [integral_const_mul]; rw [← Finset.mul_sum]
        _ = M ^ 2 := by rw [hsum_sq, mul_one]
    exact (alt_integral_abs_le_sqrt_sq MemLp.of_discrete).trans
      ((Real.sqrt_le_sqrt hU_var).trans_eq (Real.sqrt_sq hM_nn))
  have hM_le := alt_linear_mesh_le hH hA₁ hasym₀
  rw [← funext hWL_sum]
  refine (wassersteinEDist_one_singleton_localDependence_le hξ_indep
    (fun _ ↦ Measurable.of_discrete) (fun _ ↦ MemLp.of_discrete) hξ_mean hWL_var).trans
    (ENNReal.ofReal_le_ofReal ?_)
  calc Real.sqrt (2 / Real.pi) *
          (∫ G, |∑ e : E, (ξ_L e G ^ 2 - ∫ X, ξ_L e X ^ 2 ∂μ₁)| ∂μ₁) +
          ∑ e : E, ∫ G, |ξ_L e G| ^ 3 ∂μ₁
      ≤ Real.sqrt (2 / Real.pi) * M + M :=
        add_le_add (mul_le_mul_of_nonneg_left hquad_dev (Real.sqrt_nonneg _)) hcube_sum
    _ = (Real.sqrt (2 / Real.pi) + 1) * M := by ring
    _ ≤ (Real.sqrt (2 / Real.pi) + 1) *
          (((((kernelDiffMax H_s / kernelDiffMin H_s) * irgVarMin p₁ +
              (kernelDiffMax H_s / kernelDiffMin H_s) ^ 2) /
            Real.sqrt (irgAltAsymMin p₀ p₁) / (Real.sqrt (irgVarMin p₁)) ^ 3) /
            Real.sqrt ((Fintype.card V).choose 2)) *
            (((Fintype.card V).choose 2 : ℝ) / (irgActivePairCount V p₁ : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_left hM_le (by positivity)
    _ = ((((Real.sqrt (2 / Real.pi) + 1) *
            ((kernelDiffMax H_s / kernelDiffMin H_s) * irgVarMin p₁ +
              (kernelDiffMax H_s / kernelDiffMin H_s) ^ 2) /
            Real.sqrt (irgAltAsymMin p₀ p₁) / (Real.sqrt (irgVarMin p₁)) ^ 3) /
          Real.sqrt ((Fintype.card V).choose 2)) *
          (((Fintype.card V).choose 2 : ℝ) / (irgActivePairCount V p₁ : ℝ)) ^ 3) := by ring

/-- **Alternative-Model `1`-Wasserstein Normal Approximation Bound**: under `IsProductGraphRKHS`,
when `irgActivePairs V p₁` is nonempty and `p₀ s ≠ 1 / 2` on `irgActivePairs V p₁`, the null
statistic standardized under `IRG(p₁)` satisfies
`W₁(Law₁(W_{0,1}), N(0, 1)) ≤ (irgAltNormalApproxConst H_s p₀ p₁ / √N) * (N / N_{0,1})³`. -/
theorem wassersteinEDist_irgAltStandardizedGKSSSq_le (hH : IsProductGraphRKHS H H_s)
    {p₀ p₁ : Sym2 V → unitInterval} (hA₁ : (irgActivePairs V p₁).Nonempty)
    (hasym₀ : ∀ s ∈ irgActivePairs V p₁, (p₀ s : ℝ) ≠ 1 / 2) :
    TauCeti.wassersteinEDist 1
        ((inhomogeneousRandomMeasure V p₁).map (irgAltStandardizedGKSSSq H p₀ p₁))
        (gaussianReal 0 1) ≤
      ENNReal.ofReal
        ((irgAltNormalApproxConst H_s p₀ p₁ / Real.sqrt ((Fintype.card V).choose 2)) *
          (((Fintype.card V).choose 2 : ℝ) / (irgActivePairCount V p₁ : ℝ)) ^ 3) := by
  obtain ⟨hasym_pos, _, _, _⟩ := alt_linear_bounds hH hA₁ hasym₀
  obtain ⟨hd_min_pos, hd_nn, hp_min_pos, _, _, _, _⟩ := alt_active_param_bounds hH hA₁
  refine (alt_wasserstein_coupling_le Measurable.of_discrete Measurable.of_discrete
    Integrable.of_finite Integrable.of_finite (by positivity)
    (alt_l1_diff_le hH hA₁ hasym₀) (alt_wasserstein_linear_le hH hA₁ hasym₀)).trans_eq ?_
  congr 1
  unfold irgAltNormalApproxConst
  ring

end AltNormalApproxAndPower

end Papers.arxiv_2505_21580
