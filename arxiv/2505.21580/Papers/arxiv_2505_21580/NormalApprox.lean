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

public import PaperLib.Probability.SteinMethod.LocalDependence
public import Papers.arxiv_2505_21580.VarianceBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Integration
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Normal Approximation of the Standardized IRG-gKSS² Statistic in 1-Wasserstein Distance

This module formalizes the standardized test statistic `W = (IRG-gKSS²(p, X) - μ) / σ`, its
local-dependence decomposition over ordered pairs of non-diagonal vertex pairs, the
Chen–Goldstein–Shao local-dependence `1`-Wasserstein bound, the orthogonal Hoeffding normal
approximation bound at the sharp active-edge rate `(N_0 p_min)^{-1/2}`, the explicit `N`-independent
`1`-Wasserstein normal approximation theorem (`O(N^{-1/2} (N / N_0)³)`), and the symmetric-edge
(`p ≡ 1 / 2`) counterexample from Anum Fatima and Gesine Reinert, *A Pure Hypothesis Test for
Inhomogeneous Random Graph Models Based on a Kernelised Stein Discrepancy* (`arXiv:2505.21580v3`).

## Main declarations

- **Standardized `IRG-gKSS²` statistic**:
  `irgStandardizedGKSSSq`, `integral_irgStandardizedGKSSSq_eq_zero`,
  `variance_irgStandardizedGKSSSq_eq_one`, `integral_sq_irgStandardizedGKSSSq_eq_one`.
- **Vertex-pair local-dependence decomposition and Chen–Goldstein–Shao bound**:
  `irgPairRaw`, `irgPairSummand`, `irgPairNeighborhood`,
  `card_irgPairNeighborhood_diag`, `card_irgPairNeighborhood_offDiag`,
  `sum_irgPairSummand_eq_irgStandardizedGKSSSq`,
  `isLocalDependencyNeighborhood_irgPairSummand`,
  `wassersteinEDist_irgStandardizedGKSSSq_chen_le`.
- **Hoeffding decomposition normal approximation (sparse and fixed-parameter regimes)**:
  `irgHoeffdingLinear`, `irgHoeffdingQuad`, `covariance_irgHoeffdingLinear_irgHoeffdingQuad`,
  `irgSparseApproxConst`, `irgNormalApproxConst`, `irgUniformSparseConst`, `irgUniformNormalConst`,
  `wassersteinEDist_irgStandardizedGKSSSq_sparse_le`,
  `wassersteinEDist_irgStandardizedGKSSSq_active_le`,
  `wassersteinEDist_irgStandardizedGKSSSq_le`,
  `wassersteinEDist_irgStandardizedGKSSSq_le_of_bounds`.
- **Symmetric-probability (`p ≡ 1 / 2`) counterexample**:
  `irgStandardizedGKSSSq_eq_zero_of_forall_eq_half`,
  `not_exists_uniform_const_irgStandardizedGKSSSq_half`.

## Source correspondence

`Paper_arXiv.tex` (`arXiv:2505.21580v3`):
- Section 5 Theorem 5.2 (`\label{normal_approx}`, `\eqref{bound}`, p. 5, lines 425–449):
  `irgStandardizedGKSSSq`, `irgNormalApproxConst`, `wassersteinEDist_irgStandardizedGKSSSq_le`,
  `wassersteinEDist_irgStandardizedGKSSSq_le_of_bounds`.
- Section 5 Remark 5.3(1) (`\label{rem:sssparse}`, line 437) and Section A Remark A.1
  (`\label{rem:sparsetoo}`, lines 651–664): `irgSparseApproxConst`,
  `wassersteinEDist_irgStandardizedGKSSSq_sparse_le`.
- Section A (`\eqref{eq:overallbound}` and `\eqref{chen_theo}`, lines 628–636 and 755–769):
  `irgPairSummand`, `irgPairNeighborhood`, `isLocalDependencyNeighborhood_irgPairSummand`,
  `wassersteinEDist_irgStandardizedGKSSSq_chen_le`,
  `wassersteinEDist_irgStandardizedGKSSSq_active_le`.

## Formalization Notes

In `arXiv:2505.21580v3` Section 5 Theorem 5.2 `\eqref{bound}` (p. 5, line 428) and Section A
`\eqref{eq:sigmalower}` (p. 12, line 644), when `p_s = 1 / 2` on all non-diagonal pairs (`N_0 = N`),
`IRG-gKSS²` is deterministically constant (`σ = 0`), so the standardized variable vanishes
identically and its law is `δ_0`, at positive constant `1`-Wasserstein distance from `N(0, 1)` for
every `n ≥ 3` (`not_exists_uniform_const_irgStandardizedGKSSSq_half`). Requiring `p_s ≠ 1 / 2` on
active pairs (`∀ s ∈ irgActivePairs V p, (p s : ℝ) ≠ 1 / 2`, or a uniform asymmetry margin `γ > 0`)
yields the quantitative `1`-Wasserstein bounds `wassersteinEDist_irgStandardizedGKSSSq_sparse_le`
and `wassersteinEDist_irgStandardizedGKSSSq_le`.
-/

@[expose] public section

namespace Papers.arxiv_2505_21580

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset InnerProductSpace

/-! ### 1. Standardized IRG-gKSS² Statistic -/

section StandardizedStatistic

variable {V : Type*} [Fintype V]
  (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (SimpleGraph V) ℝ]

/-- Standardized test statistic
`W(G) = (Var(IRG-gKSS²))^{-1/2} * (IRG-gKSS²(p, G) - 𝔼[IRG-gKSS²(p, X)])`. -/
noncomputable def irgStandardizedGKSSSq (p : Sym2 V → unitInterval) (G : SimpleGraph V) : ℝ :=
  (Real.sqrt (variance (irgGKSSSq H p) (inhomogeneousRandomMeasure V p)))⁻¹ *
    (irgGKSSSq H p G - ∫ X, irgGKSSSq H p X ∂(inhomogeneousRandomMeasure V p))

/-- Definitional unfolding of `irgStandardizedGKSSSq`. -/
theorem irgStandardizedGKSSSq_def (p : Sym2 V → unitInterval) (G : SimpleGraph V) :
    irgStandardizedGKSSSq H p G =
      (Real.sqrt (variance (irgGKSSSq H p) (inhomogeneousRandomMeasure V p)))⁻¹ *
        (irgGKSSSq H p G - ∫ X, irgGKSSSq H p X ∂(inhomogeneousRandomMeasure V p)) := rfl

/-- `irgStandardizedGKSSSq H p` has zero expectation under `inhomogeneousRandomMeasure V p`. -/
theorem integral_irgStandardizedGKSSSq_eq_zero (p : Sym2 V → unitInterval) :
    ∫ G, irgStandardizedGKSSSq H p G ∂(inhomogeneousRandomMeasure V p) = 0 := by
  simp_rw [irgStandardizedGKSSSq_def]
  rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const _),
    integral_const, probReal_univ, one_smul, sub_self, mul_zero]

end StandardizedStatistic

section StandardizedStatisticMoments

variable {V : Type*} [Fintype V]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (SimpleGraph V) ℝ]

/-- Whenever `0 < variance (irgGKSSSq H p) (inhomogeneousRandomMeasure V p)`,
`irgStandardizedGKSSSq H p` has unit variance. -/
theorem variance_irgStandardizedGKSSSq_eq_one {p : Sym2 V → unitInterval}
    (hvar : 0 < variance (irgGKSSSq H p) (inhomogeneousRandomMeasure V p)) :
    variance (irgStandardizedGKSSSq H p) (inhomogeneousRandomMeasure V p) = 1 := by
  unfold irgStandardizedGKSSSq
  rw [variance_const_mul, variance_sub_const Measurable.of_discrete.aestronglyMeasurable,
    inv_pow, Real.sq_sqrt hvar.le, inv_mul_cancel₀ hvar.ne']

/-- Whenever `0 < variance (irgGKSSSq H p) (inhomogeneousRandomMeasure V p)`,
`irgStandardizedGKSSSq H p` has unit second moment. -/
theorem integral_sq_irgStandardizedGKSSSq_eq_one {p : Sym2 V → unitInterval}
    (hvar : 0 < variance (irgGKSSSq H p) (inhomogeneousRandomMeasure V p)) :
    ∫ G, (irgStandardizedGKSSSq H p G) ^ 2 ∂(inhomogeneousRandomMeasure V p) = 1 := by
  have hv := variance_irgStandardizedGKSSSq_eq_one hvar
  rwa [variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable
    (integral_irgStandardizedGKSSSq_eq_zero H p)] at hv

end StandardizedStatisticMoments

/-! ### 2. Ordered-Pair Local-Dependence Decomposition and Chen–Goldstein–Shao Bound -/

section PairLocalDependence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Uncentered normalized pair summand `Y_{(s, s')}(G) = N⁻² h_G(s, s')` indexed by
`α : nonDiagSym2Finset V × nonDiagSym2Finset V`. -/
noncomputable def irgPairRaw (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (SimpleGraph V) ℝ] (p : Sym2 V → unitInterval)
    (α : nonDiagSym2Finset V × nonDiagSym2Finset V) (G : SimpleGraph V) : ℝ :=
  (((Fintype.card V).choose 2 : ℝ) ^ 2)⁻¹ * irgSteinKernelMatrix H p G α.1.1 α.2.1

/-- Centered standardized pair summand `ξ_α(G) = σ⁻¹ (Y_α(G) - 𝔼[Y_α])` indexed by
`α : nonDiagSym2Finset V × nonDiagSym2Finset V`. -/
noncomputable def irgPairSummand (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (SimpleGraph V) ℝ] (p : Sym2 V → unitInterval)
    (α : nonDiagSym2Finset V × nonDiagSym2Finset V) (G : SimpleGraph V) : ℝ :=
  (Real.sqrt (variance (irgGKSSSq H p) (inhomogeneousRandomMeasure V p)))⁻¹ *
    (irgPairRaw H p α G - ∫ X, irgPairRaw H p α X ∂(inhomogeneousRandomMeasure V p))

/-- Local-dependence neighborhood
`A_α = {β ∈ E × E | α.1 = β.1 ∨ α.1 = β.2 ∨ α.2 = β.1 ∨ α.2 = β.2}` of pairs sharing at least one
non-diagonal vertex pair with `α`. -/
def irgPairNeighborhood (α : nonDiagSym2Finset V × nonDiagSym2Finset V) :
    Finset (nonDiagSym2Finset V × nonDiagSym2Finset V) :=
  Finset.univ.filter fun β ↦ α.1 = β.1 ∨ α.1 = β.2 ∨ α.2 = β.1 ∨ α.2 = β.2

/-- Membership characterization for `irgPairNeighborhood`. -/
@[simp]
theorem mem_irgPairNeighborhood_iff {α β : nonDiagSym2Finset V × nonDiagSym2Finset V} :
    β ∈ irgPairNeighborhood α ↔ α.1 = β.1 ∨ α.1 = β.2 ∨ α.2 = β.1 ∨ α.2 = β.2 := by
  simp [irgPairNeighborhood]

/-- For a diagonal index `α = (e, e)`, `irgPairNeighborhood (e, e)` has cardinality
`2 * (Fintype.card V).choose 2 - 1`. -/
theorem card_irgPairNeighborhood_diag (e : nonDiagSym2Finset V) :
    (irgPairNeighborhood (e, e)).card = 2 * (Fintype.card V).choose 2 - 1 := by
  have hcompl : (irgPairNeighborhood (e, e))ᶜ =
      (Finset.univ.erase e) ×ˢ (Finset.univ.erase e) := by
    ext ⟨b₁, b₂⟩
    simp only [Finset.mem_compl, mem_irgPairNeighborhood_iff, Finset.mem_product, Finset.mem_erase,
      Finset.mem_univ, and_true]
    tauto
  have hsub := Finset.card_compl_add_card (irgPairNeighborhood (e, e))
  rw [hcompl, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ e),
    Finset.card_univ, Fintype.card_prod, Fintype.card_coe, card_nonDiagSym2Finset] at hsub
  have hpos : 1 ≤ (Fintype.card V).choose 2 := by
    rw [← card_nonDiagSym2Finset V]; exact Finset.card_pos.mpr ⟨e.1, e.2⟩
  zify [hpos, show 1 ≤ 2 * (Fintype.card V).choose 2 by omega] at hsub ⊢
  nlinarith

/-- For an off-diagonal index `α = (e₁, e₂)` with `e₁ ≠ e₂`, `irgPairNeighborhood α` has
cardinality `4 * (Fintype.card V).choose 2 - 4`. -/
theorem card_irgPairNeighborhood_offDiag {e₁ e₂ : nonDiagSym2Finset V} (hne : e₁ ≠ e₂) :
    (irgPairNeighborhood (e₁, e₂)).card = 4 * (Fintype.card V).choose 2 - 4 := by
  let U := (Finset.univ.erase e₁).erase e₂
  have hcompl : (irgPairNeighborhood (e₁, e₂))ᶜ = U ×ˢ U := by
    ext ⟨b₁, b₂⟩
    simp only [Finset.mem_compl, mem_irgPairNeighborhood_iff, Finset.mem_product, U,
      Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  have hcardU : U.card = (Fintype.card V).choose 2 - 2 := by
    have he₂ : e₂ ∈ Finset.univ.erase e₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e₂⟩
    rw [Finset.card_erase_of_mem he₂, Finset.card_erase_of_mem (Finset.mem_univ e₁),
      Finset.card_univ, Fintype.card_coe, card_nonDiagSym2Finset]
    omega
  have hsub := Finset.card_compl_add_card (irgPairNeighborhood (e₁, e₂))
  rw [hcompl, Finset.card_product, hcardU, Fintype.card_prod, Fintype.card_coe,
    card_nonDiagSym2Finset] at hsub
  have h2 : 2 ≤ (Fintype.card V).choose 2 := by
    rw [← card_nonDiagSym2Finset V, ← Fintype.card_coe]
    exact Fintype.one_lt_card_iff.mpr ⟨e₁, e₂, hne⟩
  zify [h2, show 4 ≤ 4 * (Fintype.card V).choose 2 by omega] at hsub ⊢
  nlinarith

/-- Summing `irgPairSummand H p α G` over all `α : nonDiagSym2Finset V × nonDiagSym2Finset V`
recovers `irgStandardizedGKSSSq H p G`. -/
theorem sum_irgPairSummand_eq_irgStandardizedGKSSSq (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) :
    (∑ α : nonDiagSym2Finset V × nonDiagSym2Finset V, irgPairSummand H p α G) =
      irgStandardizedGKSSSq H p G := by
  have hraw : ∀ X : SimpleGraph V,
      (∑ α : nonDiagSym2Finset V × nonDiagSym2Finset V, irgPairRaw H p α X) =
        irgGKSSSq H p X := fun X ↦ by
    unfold irgPairRaw
    rw [← Finset.mul_sum, irgGKSSSq_def, Fintype.sum_prod_type]
    congr 1
    rw [← Finset.sum_coe_sort (nonDiagSym2Finset V)]
    exact Finset.sum_congr rfl fun e _ ↦
      Finset.sum_coe_sort (nonDiagSym2Finset V) (fun s' ↦ irgSteinKernelMatrix H p X e.1 s')
  unfold irgPairSummand irgStandardizedGKSSSq
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hraw G,
    ← integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
  simp_rw [hraw]

/-- Each summand `irgPairSummand H p α` has zero mean under `inhomogeneousRandomMeasure V p`. -/
theorem integral_irgPairSummand_eq_zero (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (α : nonDiagSym2Finset V × nonDiagSym2Finset V) :
    ∫ G, irgPairSummand H p α G ∂(inhomogeneousRandomMeasure V p) = 0 := by
  unfold irgPairSummand
  rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const _),
    integral_const, probReal_univ, one_smul, sub_self, mul_zero]

/-- Under `IsProductGraphRKHS`, `irgPairSummand H p` admits `irgPairNeighborhood` as a valid
local-dependence neighborhood structure under `inhomogeneousRandomMeasure V p`. -/
theorem isLocalDependencyNeighborhood_irgPairSummand {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (SimpleGraph V) ℝ]
    {H_s : Sym2 V → Type*} [∀ s, NormedAddCommGroup (H_s s)]
    [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
    [∀ s, RKHS ℝ (H_s s) Bool ℝ] (hH : IsProductGraphRKHS H H_s)
    (p : Sym2 V → unitInterval) :
    IsLocalDependencyNeighborhood (inhomogeneousRandomMeasure V p) (irgPairSummand H p)
      irgPairNeighborhood := by
  set μ := inhomogeneousRandomMeasure V p
  set σ := Real.sqrt (variance (irgGKSSSq H p) μ)
  let S : (nonDiagSym2Finset V × nonDiagSym2Finset V) → Finset (nonDiagSym2Finset V) :=
    fun α ↦ {α.1, α.2}
  let rawFn : (α : nonDiagSym2Finset V × nonDiagSym2Finset V) → (S α → Bool) → ℝ := fun α u ↦
    let b₁ := u ⟨α.1, Finset.mem_insert_self _ _⟩
    let b₂ := u ⟨α.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    (((Fintype.card V).choose 2 : ℝ) ^ 2)⁻¹ *
      if α.1.1 = α.2.1 then
        2 * (1 - RKHS.kernel (H_s α.1.1) true false 1) *
          ((p α.1.1 : ℝ) - if b₁ then 1 else 0) ^ 2
      else
        siteKernelDiff H_s α.1.1 * ((p α.1.1 : ℝ) + (if b₁ then 1 else 0) *
            (1 - 2 * (p α.1.1 : ℝ))) *
          (siteKernelDiff H_s α.2.1 * ((p α.2.1 : ℝ) + (if b₂ then 1 else 0) *
            (1 - 2 * (p α.2.1 : ℝ))))
  let g : (α : nonDiagSym2Finset V × nonDiagSym2Finset V) → (S α → Bool) → ℝ := fun α u ↦
    σ⁻¹ * (rawFn α u - ∫ X, irgPairRaw H p α X ∂μ)
  have hLD := isLocalDependencyNeighborhood_of_iIndepFun
    (iIndepFun_edgeBool_inhomogeneousRandomMeasure V p) (fun _ ↦ Measurable.of_discrete)
    (S := S) (g := g) (fun _ ↦ Measurable.of_discrete)
    (A := irgPairNeighborhood) fun α β hnd ↦ by
      obtain ⟨k, hkα, hkβ⟩ := Finset.not_disjoint_iff.mp hnd
      rw [mem_irgPairNeighborhood_iff]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hkα hkβ
      rcases hkα with rfl | rfl <;> rcases hkβ with h | h <;> simp [h]
  have heq : (fun α (G : SimpleGraph V) ↦ g α (fun k : S α ↦ edgeBool k.1.1 G)) =
      irgPairSummand H p := by
    ext α G; classical
    dsimp only [g, irgPairSummand, irgPairRaw, rawFn]
    congr 2
    by_cases h12 : α.1.1 = α.2.1
    · simp only [h12, ↓reduceIte]
      rw [← h12, irgSteinKernelMatrix_diag hH p G α.1.2]
      by_cases hG : α.1.1 ∈ G.edgeSet <;> simp [hG]
    · simp only [h12, ↓reduceIte]
      rw [irgSteinKernelMatrix_eq_mul_of_ne hH p G α.1.2 α.2.2 h12,
        irgSiteFactor_def, irgSiteFactor_def]
      by_cases hG1 : α.1.1 ∈ G.edgeSet <;> by_cases hG2 : α.2.1 ∈ G.edgeSet <;>
        simp [hG1, hG2]
  rwa [heq] at hLD

/-- **Chen–Goldstein–Shao Local-Dependence `1`-Wasserstein Bound for `irgStandardizedGKSSSq`**. -/
theorem wassersteinEDist_irgStandardizedGKSSSq_chen_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (SimpleGraph V) ℝ]
    {H_s : Sym2 V → Type*} [∀ s, NormedAddCommGroup (H_s s)]
    [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
    [∀ s, RKHS ℝ (H_s s) Bool ℝ] (hH : IsProductGraphRKHS H H_s)
    {p : Sym2 V → unitInterval}
    (hvar : 0 < variance (irgGKSSSq H p) (inhomogeneousRandomMeasure V p)) :
    let μ := inhomogeneousRandomMeasure V p
    let ξ := irgPairSummand H p
    let η := localDepNeighborhoodSum irgPairNeighborhood ξ
    TauCeti.wassersteinEDist 1 (μ.map (irgStandardizedGKSSSq H p)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.sqrt (2 / Real.pi) *
        Real.sqrt (variance (fun G ↦ ∑ α, ξ α G * η α G) μ) +
        ∑ α, ∫ G, |ξ α G * η α G ^ 2| ∂μ) := by
  intro μ ξ η
  have hsum_eq : (fun G ↦ ∑ α, ξ α G) = irgStandardizedGKSSSq H p :=
    funext (sum_irgPairSummand_eq_irgStandardizedGKSSSq H p)
  rw [← hsum_eq]
  refine wassersteinEDist_one_localDependence_variance_le
    (isLocalDependencyNeighborhood_irgPairSummand hH p) (fun _ ↦ MemLp.of_discrete)
    (integral_irgPairSummand_eq_zero H p) ?_
  dsimp only [ξ, μ]
  simp_rw [sum_irgPairSummand_eq_irgStandardizedGKSSSq H p]
  exact integral_sq_irgStandardizedGKSSSq_eq_one hvar

end PairLocalDependence

/-! ### 3. Hoeffding Normal Approximation (Sparse and Fixed-Parameter Regimes) -/

section HoeffdingNormalApprox

variable {V : Type*} [Fintype V] [DecidableEq V]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (SimpleGraph V) ℝ]
  {H_s : Sym2 V → Type*} [∀ s, NormedAddCommGroup (H_s s)]
  [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
  [∀ s, RKHS ℝ (H_s s) Bool ℝ]

/-- Linear first-order Hoeffding component `L(G) = ∑_{s ∈ E} c_s Z_s(G)`. -/
noncomputable def irgHoeffdingLinear (H_s : Sym2 V → Type*) [∀ s, NormedAddCommGroup (H_s s)]
    [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
    [∀ s, RKHS ℝ (H_s s) Bool ℝ] (p : Sym2 V → unitInterval) (G : SimpleGraph V) : ℝ :=
  ∑ s ∈ nonDiagSym2Finset V, irgLinearCoeff H_s p s * irgSiteCentered H_s p s G

/-- Degenerate quadratic second-order Hoeffding component
`Q(G) = ∑_{s ∈ E} ∑_{s' ∈ E \ {s}} Z_s(G) Z_{s'}(G)`. -/
noncomputable def irgHoeffdingQuad (H_s : Sym2 V → Type*) [∀ s, NormedAddCommGroup (H_s s)]
    [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
    [∀ s, RKHS ℝ (H_s s) Bool ℝ] (p : Sym2 V → unitInterval) (G : SimpleGraph V) : ℝ :=
  ∑ s ∈ nonDiagSym2Finset V, ∑ s' ∈ (nonDiagSym2Finset V).erase s,
    irgSiteCentered H_s p s G * irgSiteCentered H_s p s' G

/-- `irgHoeffdingLinear H_s p` has zero expectation under `inhomogeneousRandomMeasure V p`. -/
theorem integral_irgHoeffdingLinear_eq_zero (p : Sym2 V → unitInterval) :
    ∫ G, irgHoeffdingLinear H_s p G ∂(inhomogeneousRandomMeasure V p) = 0 := by
  unfold irgHoeffdingLinear
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [integral_const_mul, integral_irgSiteCentered H_s p (mem_nonDiagSym2Finset_iff.mp hs),
    mul_zero]

/-- `irgHoeffdingQuad H_s p` has zero expectation under `inhomogeneousRandomMeasure V p`. -/
theorem integral_irgHoeffdingQuad_eq_zero (p : Sym2 V → unitInterval) :
    ∫ G, irgHoeffdingQuad H_s p G ∂(inhomogeneousRandomMeasure V p) = 0 := by
  unfold irgHoeffdingQuad
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_eq_zero fun s' hs' ↦ ?_
  obtain ⟨hne, hs'E⟩ := Finset.mem_erase.mp hs'
  have hind := (iIndepFun_irgSiteCentered H_s p).indepFun (i := ⟨s, hs⟩) (j := ⟨s', hs'E⟩)
    (fun h ↦ hne.symm (congrArg Subtype.val h))
  rw [hind.integral_fun_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aestronglyMeasurable,
    integral_irgSiteCentered H_s p (mem_nonDiagSym2Finset_iff.mp hs), zero_mul]

/-- Exact variance of `irgHoeffdingLinear H_s p`. -/
theorem variance_irgHoeffdingLinear_eq (p : Sym2 V → unitInterval) :
    variance (irgHoeffdingLinear H_s p) (inhomogeneousRandomMeasure V p) =
      4 * ∑ s ∈ nonDiagSym2Finset V,
        (1 + 2 * ∑ s' ∈ (nonDiagSym2Finset V).erase s,
            |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ))) ^ 2 *
          (siteKernelDiff H_s s) ^ 2 * (1 - 2 * (p s : ℝ)) ^ 2 *
          ((p s : ℝ) * (1 - (p s : ℝ))) := by
  have hL : irgHoeffdingLinear H_s p =
      ∑ s ∈ nonDiagSym2Finset V, fun G ↦ irgLinearCoeff H_s p s * irgSiteCentered H_s p s G := by
    ext G; simp [irgHoeffdingLinear]
  rw [hL, IndepFun.variance_sum (fun _ _ ↦ MemLp.of_discrete)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [variance_const_mul, variance_irgSiteCentered H_s p (mem_nonDiagSym2Finset_iff.mp hs),
      irgLinearCoeff_def]
    ring
  · intro s hs t ht hst
    exact ((iIndepFun_irgSiteCentered H_s p).indepFun (i := ⟨s, hs⟩) (j := ⟨t, ht⟩)
      (fun h ↦ hst (congrArg Subtype.val h))).comp
      (measurable_const_mul _) (measurable_const_mul _)

/-- Orthogonality `Cov(L, Q) = 0` between the linear and quadratic Hoeffding components. -/
theorem covariance_irgHoeffdingLinear_irgHoeffdingQuad (p : Sym2 V → unitInterval) :
    covariance (irgHoeffdingLinear H_s p) (irgHoeffdingQuad H_s p)
      (inhomogeneousRandomMeasure V p) = 0 := by
  set E := nonDiagSym2Finset V
  set μ := inhomogeneousRandomMeasure V p
  let Z := irgSiteCentered H_s p
  rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete,
    integral_irgHoeffdingLinear_eq_zero p, zero_mul, sub_zero]
  have hmul : (irgHoeffdingLinear H_s p * irgHoeffdingQuad H_s p) = fun G ↦
      ∑ t ∈ E, ∑ s ∈ E, ∑ s' ∈ E.erase s,
        irgLinearCoeff H_s p t * (Z t G * (Z s G * Z s' G)) := by
    ext G
    dsimp only [Pi.mul_apply, irgHoeffdingLinear, irgHoeffdingQuad, E, Z]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_eq_zero fun s' hs' ↦ ?_
  obtain ⟨hss'_ne, hs'E⟩ := Finset.mem_erase.mp hs'
  rw [integral_const_mul]
  suffices hzero : ∫ G, Z t G * (Z s G * Z s' G) ∂μ = 0 by rw [hzero, mul_zero]
  by_cases hts : t = s
  · subst hts
    have hrew : (fun G ↦ Z t G * (Z t G * Z s' G)) = fun G ↦ (Z t G) ^ 2 * Z s' G := by
      ext G; ring
    have hind : (fun G ↦ (Z t G) ^ 2) ⟂ᵢ[μ] Z s' :=
      ((iIndepFun_irgSiteCentered H_s p).indepFun (i := ⟨t, ht⟩) (j := ⟨s', hs'E⟩)
        (fun h ↦ hss'_ne.symm (congrArg Subtype.val h))).comp
        (continuous_pow 2).measurable measurable_id
    rw [hrew, hind.integral_fun_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
        Measurable.of_discrete.aestronglyMeasurable,
      integral_irgSiteCentered H_s p (mem_nonDiagSym2Finset_iff.mp hs'E), mul_zero]
  · by_cases hts' : t = s'
    · subst hts'
      have hrew : (fun G ↦ Z t G * (Z s G * Z t G)) = fun G ↦ (Z t G) ^ 2 * Z s G := by
        ext G; ring
      have hind : (fun G ↦ (Z t G) ^ 2) ⟂ᵢ[μ] Z s :=
        ((iIndepFun_irgSiteCentered H_s p).indepFun (i := ⟨t, ht⟩) (j := ⟨s, hs⟩)
          (fun h ↦ hss'_ne (congrArg Subtype.val h))).comp
          (continuous_pow 2).measurable measurable_id
      rw [hrew, hind.integral_fun_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
          Measurable.of_discrete.aestronglyMeasurable,
        integral_irgSiteCentered H_s p (mem_nonDiagSym2Finset_iff.mp hs), mul_zero]
    · let S₁ : Finset E := {⟨t, ht⟩}
      let S₂ : Finset E := {⟨s, hs⟩, ⟨s', hs'E⟩}
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_singleton_left]; simp [S₂, hts, hts']
      have hind_tup := (iIndepFun_irgSiteCentered H_s p).indepFun_finset S₁ S₂ hdisj
        (fun _ ↦ Measurable.of_discrete)
      have hind : Z t ⟂ᵢ[μ] fun G ↦ Z s G * Z s' G :=
        hind_tup.comp
          (φ := fun u : S₁ → ℝ ↦ u ⟨⟨t, ht⟩, Finset.mem_singleton_self _⟩)
          (ψ := fun v : S₂ → ℝ ↦ v ⟨⟨s, hs⟩, Finset.mem_insert_self _ _⟩ *
            v ⟨⟨s', hs'E⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
          (measurable_pi_apply _) ((measurable_pi_apply _).mul (measurable_pi_apply _))
      rw [hind.integral_fun_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
          Measurable.of_discrete.aestronglyMeasurable,
        integral_irgSiteCentered H_s p (mem_nonDiagSym2Finset_iff.mp ht), zero_mul]

/-- Exact variance of `irgHoeffdingQuad H_s p`. -/
theorem variance_irgHoeffdingQuad_eq (hH : IsProductGraphRKHS H H_s) (p : Sym2 V → unitInterval) :
    variance (irgHoeffdingQuad H_s p) (inhomogeneousRandomMeasure V p) =
      2 * ∑ s ∈ nonDiagSym2Finset V, ∑ s' ∈ (nonDiagSym2Finset V).erase s,
        (siteKernelDiff H_s s) ^ 2 * (siteKernelDiff H_s s') ^ 2 *
          (1 - 2 * (p s : ℝ)) ^ 2 * (1 - 2 * (p s' : ℝ)) ^ 2 *
          ((p s : ℝ) * (1 - (p s : ℝ))) * ((p s' : ℝ) * (1 - (p s' : ℝ))) := by
  set μ := inhomogeneousRandomMeasure V p
  have hfn : (fun G ↦ irgHoeffdingLinear H_s p G + irgHoeffdingQuad H_s p G) =
      fun G ↦ ((Fintype.card V).choose 2 : ℝ) ^ 2 *
        (irgGKSSSq H p G - ∫ X, irgGKSSSq H p X ∂μ) :=
    funext fun G ↦ (irgGKSSSq_hoeffding_decomp hH p G).symm
  have htot : variance (fun G ↦ irgHoeffdingLinear H_s p G + irgHoeffdingQuad H_s p G) μ =
      ((Fintype.card V).choose 2 : ℝ) ^ 4 * variance (irgGKSSSq H p) μ := by
    rw [hfn, variance_const_mul, variance_sub_const Measurable.of_discrete.aestronglyMeasurable]
    ring
  rw [variance_irgGKSSSq_eq hH p, variance_fun_add MemLp.of_discrete MemLp.of_discrete,
    covariance_irgHoeffdingLinear_irgHoeffdingQuad p, mul_zero, add_zero,
    variance_irgHoeffdingLinear_eq p] at htot
  linarith

private lemma abs_irgSiteCentered_le (hH : IsProductGraphRKHS H H_s) (p : Sym2 V → unitInterval)
    {s : Sym2 V} (hs : s ∈ nonDiagSym2Finset V) (G : SimpleGraph V) :
    |irgSiteCentered H_s p s G| ≤ kernelDiffMax H_s := by
  classical
  rw [irgSiteCentered_def, abs_mul, abs_mul]
  have hd := (kernelDiffMin_le_and_le_kernelDiffMax hH hs).2.2.1
  have h1 : |1 - 2 * (p s : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [(p s).2.2], by linarith [(p s).2.1]⟩
  have h2 : |(if s ∈ G.edgeSet then (1 : ℝ) else 0) - (p s : ℝ)| ≤ 1 := by
    by_cases hsG : s ∈ G.edgeSet <;> simp only [hsG, ↓reduceIte] <;>
      exact abs_le.mpr ⟨by linarith [(p s).2.1, (p s).2.2], by linarith [(p s).2.1, (p s).2.2]⟩
  have hprod : |1 - 2 * (p s : ℝ)| * |(if s ∈ G.edgeSet then (1 : ℝ) else 0) - (p s : ℝ)| ≤ 1 := by
    nlinarith [abs_nonneg (1 - 2 * (p s : ℝ)),
      abs_nonneg ((if s ∈ G.edgeSet then (1 : ℝ) else 0) - (p s : ℝ))]
  calc |siteKernelDiff H_s s| * |1 - 2 * (p s : ℝ)| *
        |(if s ∈ G.edgeSet then (1 : ℝ) else 0) - (p s : ℝ)|
      = |siteKernelDiff H_s s| *
          (|1 - 2 * (p s : ℝ)| * |(if s ∈ G.edgeSet then (1 : ℝ) else 0) - (p s : ℝ)|) :=
        mul_assoc _ _ _
    _ ≤ |siteKernelDiff H_s s| * 1 := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
    _ = |siteKernelDiff H_s s| := mul_one _
    _ ≤ kernelDiffMax H_s := hd

private lemma abs_irgLinearCoeff_le (hH : IsProductGraphRKHS H H_s) (p : Sym2 V → unitInterval)
    {s : Sym2 V} (hs : s ∈ nonDiagSym2Finset V) :
    |irgLinearCoeff H_s p s| ≤
      2 + 4 * (irgActivePairCount V p : ℝ) * kernelDiffMax H_s * irgVarMax p := by
  set E := nonDiagSym2Finset V
  set E₀ := irgActivePairs V p
  have hd_max_nn : 0 ≤ kernelDiffMax H_s :=
    le_trans (abs_nonneg _) (kernelDiffMin_le_and_le_kernelDiffMax hH hs).2.2.1
  have hp_max_nn : 0 ≤ irgVarMax p := by
    have hne : (nonDiagSym2Finset V).Nonempty := ⟨s, hs⟩
    rw [irgVarMax_def]
    simp only [hne, ↓reduceDIte]
    exact le_trans (mul_nonneg (p s).2.1 (sub_nonneg.mpr (p s).2.2))
      (Finset.le_sup' (fun t ↦ (p t : ℝ) * (1 - (p t : ℝ))) hs)
  have hsum_nn : 0 ≤ ∑ s' ∈ E.erase s,
      |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ)) :=
    Finset.sum_nonneg fun t _ ↦
      mul_nonneg (mul_nonneg (abs_nonneg _) (p t).2.1) (sub_nonneg.mpr (p t).2.2)
  have hsum_le : (∑ s' ∈ E.erase s, |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ))) ≤
      (irgActivePairCount V p : ℝ) * (kernelDiffMax H_s * irgVarMax p) := by
    have hsub : E₀.erase s ⊆ E.erase s :=
      Finset.erase_subset_erase s fun t ht ↦ (mem_irgActivePairs_iff.mp ht).1
    have heq : (∑ s' ∈ E.erase s, |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ))) =
        ∑ s' ∈ E₀.erase s, |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ)) := by
      rw [← Finset.sum_subset hsub]
      intro t ht hnot
      have htE : t ∈ E := (Finset.mem_erase.mp ht).2
      have hna : t ∉ E₀ := fun hc ↦ hnot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht).1, hc⟩)
      rw [mem_irgActivePairs_iff, not_and_or] at hna
      rcases hna with h | h
      · exact (h htE).elim
      · rw [not_and_or, not_lt, not_lt] at h
        rcases h with hle0 | hge1
        · simp [le_antisymm hle0 (p t).2.1]
        · simp [le_antisymm (p t).2.2 hge1]
    rw [heq]
    calc (∑ s' ∈ E₀.erase s, |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ)))
        ≤ ∑ _ ∈ E₀.erase s, (kernelDiffMax H_s * irgVarMax p) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have htA : t ∈ E₀ := (Finset.mem_erase.mp ht).2
          have htE : t ∈ E := (mem_irgActivePairs_iff.mp htA).1
          rw [mul_assoc]
          exact mul_le_mul (kernelDiffMin_le_and_le_kernelDiffMax hH htE).2.2.1
            (irgVarMin_le_and_le_irgVarMax htA).2.2.1
            (mul_nonneg (p t).2.1 (sub_nonneg.mpr (p t).2.2)) hd_max_nn
      _ = ((E₀.erase s).card : ℝ) * (kernelDiffMax H_s * irgVarMax p) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (irgActivePairCount V p : ℝ) * (kernelDiffMax H_s * irgVarMax p) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hd_max_nn hp_max_nn)
          rw [irgActivePairCount_def]
          exact Nat.cast_le.mpr Finset.card_erase_le
  rw [irgLinearCoeff_def, abs_mul, show |(-2 : ℝ)| = 2 by norm_num,
    abs_of_nonneg (by linarith)]
  linarith

private lemma wassersteinEDist_one_coupling_add_le {Ω : Type*} [MeasurableSpace Ω]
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
      (Filter.Eventually.of_forall fun ω ↦ by
        have hlip := hh.dist_le_mul (W ω) 0
        simp only [Real.dist_eq, sub_zero, NNReal.coe_one, one_mul, Pi.add_apply,
          Real.norm_eq_abs] at hlip ⊢
        linarith [abs_sub_abs_le_abs_sub (h (W ω)) (h 0)])
  have hhWL_int : Integrable (fun ω ↦ h (W_L ω)) P :=
    ((integrable_const |h 0|).add hWL_int.norm).mono'
      (hh.continuous.measurable.comp hWL).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        have hlip := hh.dist_le_mul (W_L ω) 0
        simp only [Real.dist_eq, sub_zero, NNReal.coe_one, one_mul, Pi.add_apply,
          Real.norm_eq_abs] at hlip ⊢
        linarith [abs_sub_abs_le_abs_sub (h (W_L ω)) (h 0)])
  have hh_map_WL : Integrable h (P.map W_L) :=
    (integrable_map_measure hh.continuous.aestronglyMeasurable hWL.aemeasurable).mpr hhWL_int
  have hh_γ : Integrable h (gaussianReal 0 1) :=
    ((integrable_const |h 0|).add hγ_int.norm).mono'
      hh.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ by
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

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ2 : MemLp Z 2 P) :
    ∫ ω, |Z ω| ∂P ≤ Real.sqrt (∫ ω, (Z ω) ^ 2 ∂P) := by
  set s := Real.sqrt (∫ ω, (Z ω) ^ 2 ∂P)
  have hint_abs : Integrable (fun ω ↦ |Z ω|) P := (hZ2.integrable one_le_two).abs
  have hint_sq : Integrable (fun ω ↦ (Z ω) ^ 2) P := hZ2.integrable_sq
  have hsq_nn : 0 ≤ ∫ ω, (Z ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg (Z ω)
  by_cases hs0 : s = 0
  · have hint0 : ∫ ω, (Z ω) ^ 2 ∂P = 0 := (Real.sqrt_eq_zero hsq_nn).mp hs0
    have hae0 : ∀ᵐ ω ∂P, (Z ω) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun ω ↦ sq_nonneg (Z ω))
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

/-- Dimensionless sparse-regime normal approximation constant depending only on the kernel ratio
`kernelDiffMax / kernelDiffMin`, probability variance ratio `irgVarMax / irgVarMin`, and asymmetry
`irgAsymMin`. -/
noncomputable def irgSparseApproxConst (H_s : Sym2 V → Type*) [∀ s, NormedAddCommGroup (H_s s)]
    [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
    [∀ s, RKHS ℝ (H_s s) Bool ℝ] (p : Sym2 V → unitInterval) : ℝ :=
  ((Real.sqrt (2 / Real.pi) + 1) *
      (kernelDiffMax H_s / kernelDiffMin H_s +
        (kernelDiffMax H_s / kernelDiffMin H_s) ^ 2 * (irgVarMax p / irgVarMin p)) +
    (kernelDiffMax H_s / kernelDiffMin H_s) ^ 2 * (irgVarMax p / irgVarMin p) /
      (2 * Real.sqrt 2)) /
    Real.sqrt (irgAsymMin p)

/-- Explicit `N`-independent normal approximation constant `C_1(p, K)` built solely from
`kernelDiffMin`, `kernelDiffMax`, `irgVarMin`, `irgVarMax`, and `irgAsymMin`. -/
noncomputable def irgNormalApproxConst (H_s : Sym2 V → Type*) [∀ s, NormedAddCommGroup (H_s s)]
    [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
    [∀ s, RKHS ℝ (H_s s) Bool ℝ] (p : Sym2 V → unitInterval) : ℝ :=
  irgSparseApproxConst H_s p / Real.sqrt (irgVarMin p)

/-- Vertex-type-independent sparse normal approximation constant parameterized directly by scalar
extremal bounds `(d_min, d_max, p_min, p_max, γ)`. -/
noncomputable def irgUniformSparseConst (d_min d_max p_min p_max γ : ℝ) : ℝ :=
  ((Real.sqrt (2 / Real.pi) + 1) *
      (d_max / d_min + (d_max / d_min) ^ 2 * (p_max / p_min)) +
    (d_max / d_min) ^ 2 * (p_max / p_min) / (2 * Real.sqrt 2)) / γ

/-- Vertex-type-independent normal approximation constant `C_1` parameterized directly by scalar
extremal bounds `(d_min, d_max, p_min, p_max, γ)`. -/
noncomputable def irgUniformNormalConst (d_min d_max p_min p_max γ : ℝ) : ℝ :=
  irgUniformSparseConst d_min d_max p_min p_max γ / Real.sqrt p_min

/-- Definitional unfolding of `irgSparseApproxConst`. -/
theorem irgSparseApproxConst_def (p : Sym2 V → unitInterval) :
    irgSparseApproxConst H_s p =
      ((Real.sqrt (2 / Real.pi) + 1) *
          (kernelDiffMax H_s / kernelDiffMin H_s +
            (kernelDiffMax H_s / kernelDiffMin H_s) ^ 2 * (irgVarMax p / irgVarMin p)) +
        (kernelDiffMax H_s / kernelDiffMin H_s) ^ 2 * (irgVarMax p / irgVarMin p) /
          (2 * Real.sqrt 2)) /
        Real.sqrt (irgAsymMin p) := rfl

/-- Definitional unfolding of `irgUniformSparseConst`. -/
theorem irgUniformSparseConst_def (d_min d_max p_min p_max γ : ℝ) :
    irgUniformSparseConst d_min d_max p_min p_max γ =
      ((Real.sqrt (2 / Real.pi) + 1) *
          (d_max / d_min + (d_max / d_min) ^ 2 * (p_max / p_min)) +
        (d_max / d_min) ^ 2 * (p_max / p_min) / (2 * Real.sqrt 2)) / γ := rfl

/-- **Quantitative Sparse- and Dense-Regime `1`-Wasserstein Normal Approximation Bound**: under
`IsProductGraphRKHS`, when `irgActivePairs V p` is nonempty and no active pair has `p_s = 1 / 2`,
the standardized `IRG-gKSS²` statistic satisfies
`W₁(Law(W), N(0, 1)) ≤ irgSparseApproxConst H_s p / √(N_0 * p_min)`, which vanishes whenever the
expected active-edge scale `N_0 * p_min → ∞` (including sparse regimes `p(n) ≫ n⁻²`). -/
theorem wassersteinEDist_irgStandardizedGKSSSq_sparse_le (hH : IsProductGraphRKHS H H_s)
    {p : Sym2 V → unitInterval} (hA : (irgActivePairs V p).Nonempty)
    (hasym : ∀ s ∈ irgActivePairs V p, (p s : ℝ) ≠ 1 / 2) :
    TauCeti.wassersteinEDist 1
        ((inhomogeneousRandomMeasure V p).map (irgStandardizedGKSSSq H p))
        (gaussianReal 0 1) ≤
      ENNReal.ofReal
        (irgSparseApproxConst H_s p /
          Real.sqrt ((irgActivePairCount V p : ℝ) * irgVarMin p)) := by
  set E := nonDiagSym2Finset V
  set μ := inhomogeneousRandomMeasure V p
  let L := irgHoeffdingLinear H_s p
  let Q := irgHoeffdingQuad H_s p
  obtain ⟨s₀, hs₀A⟩ := id hA
  obtain ⟨hs₀E, hp₀0, hp₀1⟩ := mem_irgActivePairs_iff.mp hs₀A
  have hNS : (irgNonSymPairs V p).Nonempty :=
    ⟨s₀, mem_irgNonSymPairs_iff.mpr ⟨hs₀E, hp₀0, hp₀1, hasym s₀ hs₀A⟩⟩
  have hcnt_eq := irgNonSymPairCount_eq_irgActivePairCount hasym
  have hN₀_pos : 0 < (irgActivePairCount V p : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s₀, hs₀A⟩)
  have hd_min_pos := (kernelDiffMin_le_and_le_kernelDiffMax hH hs₀E).1
  have hd_max_ge : kernelDiffMin H_s ≤ kernelDiffMax H_s :=
    (kernelDiffMin_le_and_le_kernelDiffMax hH hs₀E).2.1.trans
      (kernelDiffMin_le_and_le_kernelDiffMax hH hs₀E).2.2.1
  have hd_nn : 0 ≤ kernelDiffMax H_s := le_trans hd_min_pos.le hd_max_ge
  have hp_min_pos := (irgVarMin_le_and_le_irgVarMax hs₀A).1
  have hp_max_ge : irgVarMin p ≤ irgVarMax p :=
    (irgVarMin_le_and_le_irgVarMax hs₀A).2.1.trans (irgVarMin_le_and_le_irgVarMax hs₀A).2.2.1
  have hp_nn : 0 ≤ irgVarMax p := le_trans hp_min_pos.le hp_max_ge
  have hasym_pos := (irgAsymMin_pos_and_le_one hNS).1
  have hvarL_lin : 4 * kernelDiffMin H_s ^ 2 * irgAsymMin p * irgVarMin p *
      (irgActivePairCount V p : ℝ) ≤ variance L μ := by
    rw [variance_irgHoeffdingLinear_eq p, ← hcnt_eq]
    exact sum_irgLinearVariance_ge_linear hH p
  have hvarL_cub : 16 * kernelDiffMin H_s ^ 4 * irgAsymMin p * irgVarMin p ^ 3 *
      (irgActivePairCount V p : ℝ) ^ 3 ≤ variance L μ := by
    rw [variance_irgHoeffdingLinear_eq p]
    have h := sum_irgLinearVariance_ge_cubic hH p
    rw [hcnt_eq] at h
    linarith [show 16 * kernelDiffMin H_s ^ 4 * irgAsymMin p * irgVarMin p ^ 3 *
        (irgActivePairCount V p : ℝ) * (irgActivePairCount V p : ℝ) ^ 2 =
        16 * kernelDiffMin H_s ^ 4 * irgAsymMin p * irgVarMin p ^ 3 *
        (irgActivePairCount V p : ℝ) ^ 3 by ring]
  have hvarL_pos : 0 < variance L μ := lt_of_lt_of_le (by positivity) hvarL_lin
  set σ_L := Real.sqrt (variance L μ)
  have hσL_pos : 0 < σ_L := Real.sqrt_pos.mpr hvarL_pos
  have hvarQ_le : variance Q μ ≤
      2 * (irgActivePairCount V p : ℝ) ^ 2 * kernelDiffMax H_s ^ 4 * irgVarMax p ^ 2 := by
    rw [variance_irgHoeffdingQuad_eq hH p]; exact sum_irgQuadVariance_le hH p
  have hN_pos : 0 < ((Fintype.card V).choose 2 : ℝ) := by
    have hcard : 0 < (Fintype.card V).choose 2 := by
      rw [← card_nonDiagSym2Finset V]; exact Finset.card_pos.mpr ⟨s₀, hs₀E⟩
    exact Nat.cast_pos.mpr hcard
  have hvar_tot_eq : variance (fun G ↦ L G + Q G) μ = variance L μ + variance Q μ := by
    rw [variance_fun_add MemLp.of_discrete MemLp.of_discrete,
      covariance_irgHoeffdingLinear_irgHoeffdingQuad p, mul_zero, add_zero]
  have hvar_tot_pos : 0 < variance (fun G ↦ L G + Q G) μ := by
    rw [hvar_tot_eq]; linarith [variance_nonneg Q μ]
  set σ_tot := Real.sqrt (variance (fun G ↦ L G + Q G) μ)
  have hσtot_pos : 0 < σ_tot := Real.sqrt_pos.mpr hvar_tot_pos
  have hσL_le_tot : σ_L ≤ σ_tot :=
    Real.sqrt_le_sqrt (by rw [hvar_tot_eq]; linarith [variance_nonneg Q μ])
  have hW_eq : irgStandardizedGKSSSq H p = fun G ↦ σ_tot⁻¹ * (L G + Q G) := by
    ext G
    have hfn_LQ : (fun X ↦ L X + Q X) =
        fun X ↦ ((Fintype.card V).choose 2 : ℝ) ^ 2 *
          (irgGKSSSq H p X - ∫ Y, irgGKSSSq H p Y ∂μ) :=
      funext fun X ↦ (irgGKSSSq_hoeffding_decomp hH p X).symm
    have hscale : variance (fun X ↦ L X + Q X) μ =
        (((Fintype.card V).choose 2 : ℝ) ^ 2) ^ 2 * variance (irgGKSSSq H p) μ := by
      rw [hfn_LQ, variance_const_mul,
        variance_sub_const Measurable.of_discrete.aestronglyMeasurable]
    have hσ_eq : σ_tot = ((Fintype.card V).choose 2 : ℝ) ^ 2 *
        Real.sqrt (variance (irgGKSSSq H p) μ) := by
      dsimp only [σ_tot]
      rw [hscale, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hdecomp : ((Fintype.card V).choose 2 : ℝ) ^ 2 *
        (irgGKSSSq H p G - ∫ X, irgGKSSSq H p X ∂μ) = L G + Q G :=
      irgGKSSSq_hoeffding_decomp hH p G
    change (Real.sqrt (variance (irgGKSSSq H p) μ))⁻¹ *
      (irgGKSSSq H p G - ∫ X, irgGKSSSq H p X ∂μ) = σ_tot⁻¹ * (L G + Q G)
    rw [← hdecomp, hσ_eq, mul_inv]
    field_simp [hN_pos.ne']
  let W_L : SimpleGraph V → ℝ := fun G ↦ σ_L⁻¹ * L G
  -- Step 1: Bound L1 distance between W and W_L via orthogonal L2 identity
  have hl1_diff : ∫ G, |irgStandardizedGKSSSq H p G - W_L G| ∂μ ≤
      ((kernelDiffMax H_s / kernelDiffMin H_s) ^ 2 * (irgVarMax p / irgVarMin p) /
        (2 * Real.sqrt 2 * Real.sqrt (irgAsymMin p))) /
        Real.sqrt ((irgActivePairCount V p : ℝ) * irgVarMin p) := by
    have hint_LQ : ∫ G, L G * Q G ∂μ = 0 := by
      have hc := covariance_irgHoeffdingLinear_irgHoeffdingQuad (H_s := H_s) p
      rwa [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete,
        integral_irgHoeffdingLinear_eq_zero p, zero_mul, sub_zero] at hc
    have hint_L2 : ∫ G, (L G) ^ 2 ∂μ = σ_L ^ 2 := by
      rw [Real.sq_sqrt hvarL_pos.le,
        variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable
          (integral_irgHoeffdingLinear_eq_zero p)]
    have hint_Q2 : ∫ G, (Q G) ^ 2 ∂μ = variance Q μ :=
      (variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable
        (integral_irgHoeffdingQuad_eq_zero p)).symm
    have hsq_diff : ∫ G, (irgStandardizedGKSSSq H p G - W_L G) ^ 2 ∂μ ≤
        variance Q μ / variance L μ := by
      have hpt : (fun G ↦ (irgStandardizedGKSSSq H p G - W_L G) ^ 2) = fun G ↦
          (σ_tot⁻¹ - σ_L⁻¹) ^ 2 * (L G) ^ 2 +
            2 * (σ_tot⁻¹ - σ_L⁻¹) * σ_tot⁻¹ * (L G * Q G) +
            (σ_tot⁻¹) ^ 2 * (Q G) ^ 2 := by
        ext G; rw [hW_eq]; dsimp only [W_L]; ring
      rw [hpt, integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite,
        integral_const_mul, integral_const_mul, integral_const_mul, hint_L2, hint_LQ, hint_Q2,
        mul_zero, add_zero]
      have htot_sq : σ_tot ^ 2 = σ_L ^ 2 + variance Q μ := by
        rw [Real.sq_sqrt hvar_tot_pos.le, Real.sq_sqrt hvarL_pos.le, hvar_tot_eq]
      have hident : (σ_tot⁻¹ - σ_L⁻¹) ^ 2 * σ_L ^ 2 + (σ_tot⁻¹) ^ 2 * variance Q μ =
          2 * variance Q μ / (σ_tot * (σ_tot + σ_L)) := by
        have hsum_pos : 0 < σ_tot + σ_L := by positivity
        field_simp [hσtot_pos.ne', hσL_pos.ne', hsum_pos.ne']
        nlinarith [htot_sq]
      rw [hident, ← Real.sq_sqrt hvarL_pos.le]
      have hden : 2 * σ_L ^ 2 ≤ σ_tot * (σ_tot + σ_L) := by nlinarith [hσL_le_tot]
      calc 2 * variance Q μ / (σ_tot * (σ_tot + σ_L))
          ≤ 2 * variance Q μ / (2 * σ_L ^ 2) :=
            div_le_div_of_nonneg_left (mul_nonneg zero_le_two (variance_nonneg Q μ))
              (by positivity) hden
        _ = variance Q μ / σ_L ^ 2 := by field_simp [hσL_pos.ne']
    have hquot_le : variance Q μ / variance L μ ≤
        (((kernelDiffMax H_s / kernelDiffMin H_s) ^ 2 * (irgVarMax p / irgVarMin p) /
          (2 * Real.sqrt 2 * Real.sqrt (irgAsymMin p))) /
          Real.sqrt ((irgActivePairCount V p : ℝ) * irgVarMin p)) ^ 2 := by
      calc variance Q μ / variance L μ
          ≤ (2 * (irgActivePairCount V p : ℝ) ^ 2 * kernelDiffMax H_s ^ 4 * irgVarMax p ^ 2) /
              (16 * kernelDiffMin H_s ^ 4 * irgAsymMin p * irgVarMin p ^ 3 *
                (irgActivePairCount V p : ℝ) ^ 3) :=
            div_le_div₀ (by positivity) hvarQ_le (by positivity) hvarL_cub
        _ = (((kernelDiffMax H_s / kernelDiffMin H_s) ^ 2 * (irgVarMax p / irgVarMin p) /
              (2 * Real.sqrt 2 * Real.sqrt (irgAsymMin p))) /
              Real.sqrt ((irgActivePairCount V p : ℝ) * irgVarMin p)) ^ 2 := by
            have h1 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
            have h2 : (Real.sqrt (irgAsymMin p)) ^ 2 = irgAsymMin p := Real.sq_sqrt hasym_pos.le
            have h3 : (Real.sqrt ((irgActivePairCount V p : ℝ) * irgVarMin p)) ^ 2 =
                (irgActivePairCount V p : ℝ) * irgVarMin p := Real.sq_sqrt (by positivity)
            field_simp [hd_min_pos.ne', hp_min_pos.ne', hasym_pos.ne', hN₀_pos.ne',
              (Real.sqrt_pos.mpr (zero_lt_two' ℝ)).ne', (Real.sqrt_pos.mpr hasym_pos).ne',
              (Real.sqrt_pos.mpr (mul_pos hN₀_pos hp_min_pos)).ne']
            rw [h1, h2, h3]
            ring
    refine (integral_abs_le_sqrt_integral_sq MemLp.of_discrete).trans ?_
    exact (Real.sqrt_le_sqrt (hsq_diff.trans hquot_le)).trans_eq
      (Real.sqrt_sq (by positivity))
  -- Step 2: Bound W1(Law(W_L), N(0, 1)) via singleton local-dependence Stein bound
  have hwL : TauCeti.wassersteinEDist 1 (μ.map W_L) (gaussianReal 0 1) ≤
      ENNReal.ofReal
        (((Real.sqrt (2 / Real.pi) + 1) *
            (kernelDiffMax H_s / kernelDiffMin H_s +
              (kernelDiffMax H_s / kernelDiffMin H_s) ^ 2 * (irgVarMax p / irgVarMin p)) /
            Real.sqrt (irgAsymMin p)) /
          Real.sqrt ((irgActivePairCount V p : ℝ) * irgVarMin p)) := by
    let ξ_L : E → SimpleGraph V → ℝ := fun e G ↦
      σ_L⁻¹ * (irgLinearCoeff H_s p e.1 * irgSiteCentered H_s p e.1 G)
    have hξ_indep : iIndepFun ξ_L μ :=
      (iIndepFun_irgSiteCentered H_s p).comp
        (fun e x ↦ σ_L⁻¹ * (irgLinearCoeff H_s p e.1 * x)) (fun _ ↦ by fun_prop)
    have hξ_mean : ∀ e : E, ∫ G, ξ_L e G ∂μ = 0 := fun e ↦ by
      dsimp only [ξ_L]
      rw [integral_const_mul, integral_const_mul,
        integral_irgSiteCentered H_s p (mem_nonDiagSym2Finset_iff.mp e.2), mul_zero, mul_zero]
    have hWL_sum : ∀ G : SimpleGraph V, (∑ e : E, ξ_L e G) = W_L G := fun G ↦ by
      dsimp only [ξ_L, W_L, L, irgHoeffdingLinear]
      rw [← Finset.mul_sum]
      exact congrArg (σ_L⁻¹ * ·)
        (Finset.sum_coe_sort E (fun s ↦ irgLinearCoeff H_s p s * irgSiteCentered H_s p s G))
    have hWL_var : ∫ G, (∑ e : E, ξ_L e G) ^ 2 ∂μ = 1 := by
      simp_rw [hWL_sum]
      have hm0 : ∫ G, W_L G ∂μ = 0 := by
        dsimp only [W_L]; rw [integral_const_mul, integral_irgHoeffdingLinear_eq_zero p, mul_zero]
      rw [← variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable hm0]
      dsimp only [W_L]
      rw [variance_const_mul, inv_pow, Real.sq_sqrt hvarL_pos.le, inv_mul_cancel₀ hvarL_pos.ne']
    set M := σ_L⁻¹ * ((2 + 4 * (irgActivePairCount V p : ℝ) * kernelDiffMax H_s * irgVarMax p) *
      kernelDiffMax H_s)
    have hM_nn : 0 ≤ M := by positivity
    have hξ_bdd : ∀ (e : E) (G : SimpleGraph V), |ξ_L e G| ≤ M := fun e G ↦ by
      dsimp only [ξ_L, M]
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hσL_pos)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (abs_irgLinearCoeff_le hH p e.2) (abs_irgSiteCentered_le hH p e.2 G)
          (abs_nonneg _) (by positivity))
        (inv_nonneg.mpr hσL_pos.le)
    have hsum_sq : ∑ e : E, ∫ G, (ξ_L e G) ^ 2 ∂μ = 1 := by
      have hind_sum : variance (∑ e : E, ξ_L e) μ = ∑ e : E, variance (ξ_L e) μ :=
        IndepFun.variance_sum (fun _ _ ↦ MemLp.of_discrete)
          (fun e₁ _ e₂ _ hne ↦ hξ_indep.indepFun hne)
      have h1 : variance (∑ e : E, ξ_L e) μ = 1 := by
        have hfn : (∑ e : E, ξ_L e) = fun G ↦ ∑ e : E, ξ_L e G := by ext G; simp
        rw [hfn, variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable
          (by rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]; simp [hξ_mean]), hWL_var]
      rw [← h1, hind_sum]
      exact Finset.sum_congr rfl fun e _ ↦
        (variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable (hξ_mean e)).symm
    have hcube_sum : ∑ e : E, ∫ G, |ξ_L e G| ^ 3 ∂μ ≤ M := by
      calc ∑ e : E, ∫ G, |ξ_L e G| ^ 3 ∂μ
          ≤ ∑ e : E, ∫ G, M * (ξ_L e G) ^ 2 ∂μ := by
            refine Finset.sum_le_sum fun e _ ↦ integral_mono Integrable.of_finite
              Integrable.of_finite fun G ↦ ?_
            dsimp only
            rw [show |ξ_L e G| ^ 3 = |ξ_L e G| * |ξ_L e G| ^ 2 by ring, sq_abs]
            exact mul_le_mul_of_nonneg_right (hξ_bdd e G) (sq_nonneg _)
        _ = M * ∑ e : E, ∫ G, (ξ_L e G) ^ 2 ∂μ := by
            simp_rw [integral_const_mul]; rw [← Finset.mul_sum]
        _ = M := by rw [hsum_sq, mul_one]
    have hquad_dev : ∫ G, |∑ e : E, (ξ_L e G ^ 2 - ∫ X, ξ_L e X ^ 2 ∂μ)| ∂μ ≤ M := by
      let U : SimpleGraph V → ℝ := fun G ↦ ∑ e : E, (ξ_L e G ^ 2 - ∫ X, ξ_L e X ^ 2 ∂μ)
      have hU_mean : ∫ G, U G ∂μ = 0 := by
        dsimp only [U]
        rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        rw [integral_sub Integrable.of_finite (integrable_const _), integral_const,
          probReal_univ, one_smul, sub_self]
      have hU_var : ∫ G, (U G) ^ 2 ∂μ ≤ M ^ 2 := by
        rw [← variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable hU_mean]
        have hU_fn : U = ∑ e : E, fun G ↦ ξ_L e G ^ 2 - ∫ X, ξ_L e X ^ 2 ∂μ := by
          ext G; simp [U]
        have hind_sq : iIndepFun (fun (e : E) G ↦ ξ_L e G ^ 2 - ∫ X, ξ_L e X ^ 2 ∂μ) μ :=
          hξ_indep.comp (fun e x ↦ x ^ 2 - ∫ X, ξ_L e X ^ 2 ∂μ) (fun _ ↦ by fun_prop)
        rw [hU_fn, IndepFun.variance_sum (fun _ _ ↦ MemLp.of_discrete)
          (fun e₁ _ e₂ _ hne ↦ hind_sq.indepFun hne)]
        calc ∑ e : E, variance (fun G ↦ ξ_L e G ^ 2 - ∫ X, ξ_L e X ^ 2 ∂μ) μ
            ≤ ∑ e : E, ∫ G, M ^ 2 * (ξ_L e G) ^ 2 ∂μ := by
              refine Finset.sum_le_sum fun e _ ↦ ?_
              rw [variance_sub_const Measurable.of_discrete.aestronglyMeasurable,
                variance_eq_sub MemLp.of_discrete]
              have hsub_le : (∫ G, (ξ_L e G ^ 2) ^ 2 ∂μ) - (∫ G, ξ_L e G ^ 2 ∂μ) ^ 2 ≤
                  ∫ G, (ξ_L e G ^ 2) ^ 2 ∂μ := sub_le_self _ (sq_nonneg _)
              refine hsub_le.trans (integral_mono Integrable.of_finite Integrable.of_finite
                fun G ↦ ?_)
              dsimp only
              have hsq_le : (ξ_L e G) ^ 2 ≤ M ^ 2 := by
                rw [← sq_abs (ξ_L e G)]; exact pow_le_pow_left₀ (abs_nonneg _) (hξ_bdd e G) 2
              nlinarith [sq_nonneg (ξ_L e G)]
          _ = M ^ 2 * ∑ e : E, ∫ G, (ξ_L e G) ^ 2 ∂μ := by
              simp_rw [integral_const_mul]; rw [← Finset.mul_sum]
          _ = M ^ 2 := by rw [hsum_sq, mul_one]
      exact (integral_abs_le_sqrt_integral_sq MemLp.of_discrete).trans
        ((Real.sqrt_le_sqrt hU_var).trans_eq (Real.sqrt_sq hM_nn))
    have hM_le : M ≤
        ((kernelDiffMax H_s / kernelDiffMin H_s +
            (kernelDiffMax H_s / kernelDiffMin H_s) ^ 2 * (irgVarMax p / irgVarMin p)) /
          Real.sqrt (irgAsymMin p)) /
          Real.sqrt ((irgActivePairCount V p : ℝ) * irgVarMin p) := by
      have hσL_lo1 : 2 * kernelDiffMin H_s * Real.sqrt (irgAsymMin p) *
          Real.sqrt ((irgActivePairCount V p : ℝ) * irgVarMin p) ≤ σ_L := by
        have hsq : (2 * kernelDiffMin H_s * Real.sqrt (irgAsymMin p) *
            Real.sqrt ((irgActivePairCount V p : ℝ) * irgVarMin p)) ^ 2 =
            4 * kernelDiffMin H_s ^ 2 * irgAsymMin p * irgVarMin p *
              (irgActivePairCount V p : ℝ) := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hasym_pos.le,
            Real.sq_sqrt (by positivity)]; ring
        exact (Real.sqrt_sq (by positivity)).symm.trans_le
          (Real.sqrt_le_sqrt (hsq.trans_le hvarL_lin))
      have hσL_lo2 : 4 * kernelDiffMin H_s ^ 2 * Real.sqrt (irgAsymMin p) * irgVarMin p *
          (irgActivePairCount V p : ℝ) *
          Real.sqrt ((irgActivePairCount V p : ℝ) * irgVarMin p) ≤ σ_L := by
        have hsq : (4 * kernelDiffMin H_s ^ 2 * Real.sqrt (irgAsymMin p) * irgVarMin p *
            (irgActivePairCount V p : ℝ) *
            Real.sqrt ((irgActivePairCount V p : ℝ) * irgVarMin p)) ^ 2 =
            16 * kernelDiffMin H_s ^ 4 * irgAsymMin p * irgVarMin p ^ 3 *
              (irgActivePairCount V p : ℝ) ^ 3 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hasym_pos.le,
            Real.sq_sqrt (by positivity)]; ring
        exact (Real.sqrt_sq (by positivity)).symm.trans_le
          (Real.sqrt_le_sqrt (hsq.trans_le hvarL_cub))
      have hsplit : M = (2 * kernelDiffMax H_s) / σ_L +
          (4 * (irgActivePairCount V p : ℝ) * kernelDiffMax H_s ^ 2 * irgVarMax p) / σ_L := by
        dsimp only [M]; field_simp [hσL_pos.ne']
      have hp1 : (2 * kernelDiffMax H_s) / σ_L ≤
          ((kernelDiffMax H_s / kernelDiffMin H_s) / Real.sqrt (irgAsymMin p)) /
            Real.sqrt ((irgActivePairCount V p : ℝ) * irgVarMin p) := by
        calc (2 * kernelDiffMax H_s) / σ_L
            ≤ (2 * kernelDiffMax H_s) / (2 * kernelDiffMin H_s * Real.sqrt (irgAsymMin p) *
                Real.sqrt ((irgActivePairCount V p : ℝ) * irgVarMin p)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hσL_lo1
          _ = ((kernelDiffMax H_s / kernelDiffMin H_s) / Real.sqrt (irgAsymMin p)) /
                Real.sqrt ((irgActivePairCount V p : ℝ) * irgVarMin p) := by
              field_simp [hd_min_pos.ne', (Real.sqrt_pos.mpr hasym_pos).ne',
                (Real.sqrt_pos.mpr (mul_pos hN₀_pos hp_min_pos)).ne']
      have hp2 : (4 * (irgActivePairCount V p : ℝ) * kernelDiffMax H_s ^ 2 * irgVarMax p) / σ_L ≤
          (((kernelDiffMax H_s / kernelDiffMin H_s) ^ 2 * (irgVarMax p / irgVarMin p)) /
            Real.sqrt (irgAsymMin p)) /
            Real.sqrt ((irgActivePairCount V p : ℝ) * irgVarMin p) := by
        calc (4 * (irgActivePairCount V p : ℝ) * kernelDiffMax H_s ^ 2 * irgVarMax p) / σ_L
            ≤ (4 * (irgActivePairCount V p : ℝ) * kernelDiffMax H_s ^ 2 * irgVarMax p) /
                (4 * kernelDiffMin H_s ^ 2 * Real.sqrt (irgAsymMin p) * irgVarMin p *
                  (irgActivePairCount V p : ℝ) *
                  Real.sqrt ((irgActivePairCount V p : ℝ) * irgVarMin p)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hσL_lo2
          _ = (((kernelDiffMax H_s / kernelDiffMin H_s) ^ 2 * (irgVarMax p / irgVarMin p)) /
                Real.sqrt (irgAsymMin p)) /
                Real.sqrt ((irgActivePairCount V p : ℝ) * irgVarMin p) := by
              field_simp [hd_min_pos.ne', hp_min_pos.ne', hN₀_pos.ne',
                (Real.sqrt_pos.mpr hasym_pos).ne',
                (Real.sqrt_pos.mpr (mul_pos hN₀_pos hp_min_pos)).ne']
      rw [hsplit]
      refine (add_le_add hp1 hp2).trans_eq ?_
      ring
    rw [← funext hWL_sum]
    refine (wassersteinEDist_one_singleton_localDependence_le hξ_indep
      (fun _ ↦ Measurable.of_discrete) (fun _ ↦ MemLp.of_discrete) hξ_mean hWL_var).trans
      (ENNReal.ofReal_le_ofReal ?_)
    calc Real.sqrt (2 / Real.pi) *
            (∫ G, |∑ e : E, (ξ_L e G ^ 2 - ∫ X, ξ_L e X ^ 2 ∂μ)| ∂μ) +
            ∑ e : E, ∫ G, |ξ_L e G| ^ 3 ∂μ
        ≤ Real.sqrt (2 / Real.pi) * M + M :=
          add_le_add (mul_le_mul_of_nonneg_left hquad_dev (Real.sqrt_nonneg _)) hcube_sum
      _ = (Real.sqrt (2 / Real.pi) + 1) * M := by ring
      _ ≤ (Real.sqrt (2 / Real.pi) + 1) *
            (((kernelDiffMax H_s / kernelDiffMin H_s +
                (kernelDiffMax H_s / kernelDiffMin H_s) ^ 2 * (irgVarMax p / irgVarMin p)) /
              Real.sqrt (irgAsymMin p)) /
              Real.sqrt ((irgActivePairCount V p : ℝ) * irgVarMin p)) :=
          mul_le_mul_of_nonneg_left hM_le (by positivity)
      _ = (((Real.sqrt (2 / Real.pi) + 1) *
              (kernelDiffMax H_s / kernelDiffMin H_s +
                (kernelDiffMax H_s / kernelDiffMin H_s) ^ 2 * (irgVarMax p / irgVarMin p)) /
              Real.sqrt (irgAsymMin p)) /
            Real.sqrt ((irgActivePairCount V p : ℝ) * irgVarMin p)) := by ring
  -- Step 3: Combine via Kantorovich-Rubinstein coupling bound
  have hd_nn : 0 ≤ kernelDiffMax H_s := le_trans hd_min_pos.le hd_max_ge
  have hp_nn : 0 ≤ irgVarMax p := le_trans hp_min_pos.le hp_max_ge
  refine (wassersteinEDist_one_coupling_add_le Measurable.of_discrete Measurable.of_discrete
    Integrable.of_finite Integrable.of_finite (by positivity) hl1_diff hwL).trans_eq ?_
  congr 1
  unfold irgSparseApproxConst
  ring

/-- Active-pair `N_0^{-1/2}` `1`-Wasserstein normal approximation bound for
`irgStandardizedGKSSSq H p`. -/
theorem wassersteinEDist_irgStandardizedGKSSSq_active_le (hH : IsProductGraphRKHS H H_s)
    {p : Sym2 V → unitInterval} (hA : (irgActivePairs V p).Nonempty)
    (hasym : ∀ s ∈ irgActivePairs V p, (p s : ℝ) ≠ 1 / 2) :
    TauCeti.wassersteinEDist 1
        ((inhomogeneousRandomMeasure V p).map (irgStandardizedGKSSSq H p))
        (gaussianReal 0 1) ≤
      ENNReal.ofReal
        (irgNormalApproxConst H_s p / Real.sqrt (irgActivePairCount V p)) := by
  obtain ⟨s₀, hs₀A⟩ := id hA
  have hp_min_pos := (irgVarMin_le_and_le_irgVarMax hs₀A).1
  have hN₀_pos : 0 < (irgActivePairCount V p : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s₀, hs₀A⟩)
  refine (wassersteinEDist_irgStandardizedGKSSSq_sparse_le hH hA hasym).trans_eq ?_
  congr 1
  unfold irgNormalApproxConst
  rw [Real.sqrt_mul hN₀_pos.le]
  field_simp [(Real.sqrt_pos.mpr hN₀_pos).ne', (Real.sqrt_pos.mpr hp_min_pos).ne']

/-- **Main `1`-Wasserstein Normal Approximation Bound (`O(N^{-1/2} (N / N_0)³)`)**: under
`IsProductGraphRKHS`, when `irgActivePairs V p` is nonempty and no active pair has `p_s = 1 / 2`,
the standardized `IRG-gKSS²` statistic satisfies
`W₁(Law(W), N(0, 1)) ≤ (irgNormalApproxConst H_s p / √N) * (N / N_0)³`, where
`irgNormalApproxConst H_s p` depends only on the extremal kernel and probability parameters and not
on `N` or `N_0`. -/
theorem wassersteinEDist_irgStandardizedGKSSSq_le (hH : IsProductGraphRKHS H H_s)
    {p : Sym2 V → unitInterval} (hA : (irgActivePairs V p).Nonempty)
    (hasym : ∀ s ∈ irgActivePairs V p, (p s : ℝ) ≠ 1 / 2) :
    TauCeti.wassersteinEDist 1
        ((inhomogeneousRandomMeasure V p).map (irgStandardizedGKSSSq H p))
        (gaussianReal 0 1) ≤
      ENNReal.ofReal
        ((irgNormalApproxConst H_s p / Real.sqrt ((Fintype.card V).choose 2)) *
          (((Fintype.card V).choose 2 : ℝ) / (irgActivePairCount V p : ℝ)) ^ 3) := by
  refine (wassersteinEDist_irgStandardizedGKSSSq_active_le hH hA hasym).trans
    (ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨s₀, hs₀A⟩ := id hA
  obtain ⟨hs₀E, hp₀0, hp₀1⟩ := mem_irgActivePairs_iff.mp hs₀A
  have hNS : (irgNonSymPairs V p).Nonempty :=
    ⟨s₀, mem_irgNonSymPairs_iff.mpr ⟨hs₀E, hp₀0, hp₀1, hasym s₀ hs₀A⟩⟩
  have hd_min_pos := (kernelDiffMin_le_and_le_kernelDiffMax hH hs₀E).1
  have hd_nn : 0 ≤ kernelDiffMax H_s :=
    le_trans hd_min_pos.le ((kernelDiffMin_le_and_le_kernelDiffMax hH hs₀E).2.1.trans
      (kernelDiffMin_le_and_le_kernelDiffMax hH hs₀E).2.2.1)
  have hp_min_pos := (irgVarMin_le_and_le_irgVarMax hs₀A).1
  have hp_nn : 0 ≤ irgVarMax p :=
    le_trans hp_min_pos.le ((irgVarMin_le_and_le_irgVarMax hs₀A).2.1.trans
      (irgVarMin_le_and_le_irgVarMax hs₀A).2.2.1)
  have hasym_pos := (irgAsymMin_pos_and_le_one hNS).1
  have hC_nn : 0 ≤ irgNormalApproxConst H_s p := by
    unfold irgNormalApproxConst irgSparseApproxConst
    positivity
  have hN₀_pos : 0 < (irgActivePairCount V p : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s₀, hs₀A⟩)
  have hN₀_le_N : (irgActivePairCount V p : ℝ) ≤ ((Fintype.card V).choose 2 : ℝ) := by
    rw [irgActivePairCount_def, ← card_nonDiagSym2Finset V]
    exact Nat.cast_le.mpr (Finset.card_le_card fun s hs ↦ (mem_irgActivePairs_iff.mp hs).1)
  have hN_pos : 0 < ((Fintype.card V).choose 2 : ℝ) := lt_of_lt_of_le hN₀_pos hN₀_le_N
  set r := ((Fintype.card V).choose 2 : ℝ) / (irgActivePairCount V p : ℝ)
  have hr_ge : 1 ≤ r := (one_le_div hN₀_pos).mpr hN₀_le_N
  have hsqrt_r : Real.sqrt r ≤ r ^ 3 := by
    have h1 : Real.sqrt r ≤ r := by
      have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt (by positivity)
      have hsr_ge : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr hr_ge
      nlinarith
    have h2 : r ≤ r ^ 3 := by nlinarith [sq_nonneg (r - 1)]
    exact h1.trans h2
  have hdiv_eq : irgNormalApproxConst H_s p / Real.sqrt (irgActivePairCount V p) =
      (irgNormalApproxConst H_s p / Real.sqrt ((Fintype.card V).choose 2)) * Real.sqrt r := by
    dsimp only [r]
    rw [Real.sqrt_div hN_pos.le]
    field_simp [(Real.sqrt_pos.mpr hN_pos).ne', (Real.sqrt_pos.mpr hN₀_pos).ne']
  rw [hdiv_eq]
  exact mul_le_mul_of_nonneg_left hsqrt_r (div_nonneg hC_nn (Real.sqrt_nonneg _))

/-- Uniform-parameter `1`-Wasserstein normal approximation bound with scalar constant
`irgUniformNormalConst d_min d_max p_min p_max γ` syntactically independent of `V`, `H`, `H_s`, and
`N`. -/
theorem wassersteinEDist_irgStandardizedGKSSSq_le_of_bounds (hH : IsProductGraphRKHS H H_s)
    {p : Sym2 V → unitInterval} (hA : (irgActivePairs V p).Nonempty)
    {d_min d_max p_min p_max γ : ℝ} (hd_min : 0 < d_min) (hp_min : 0 < p_min) (hγ : 0 < γ)
    (hd_bounds : ∀ s ∈ nonDiagSym2Finset V,
      d_min ≤ |siteKernelDiff H_s s| ∧ |siteKernelDiff H_s s| ≤ d_max)
    (hp_bounds : ∀ s ∈ irgActivePairs V p,
      p_min ≤ (p s : ℝ) * (1 - (p s : ℝ)) ∧ (p s : ℝ) * (1 - (p s : ℝ)) ≤ p_max ∧
        γ ≤ |1 - 2 * (p s : ℝ)|) :
    TauCeti.wassersteinEDist 1
        ((inhomogeneousRandomMeasure V p).map (irgStandardizedGKSSSq H p))
        (gaussianReal 0 1) ≤
      ENNReal.ofReal
        ((irgUniformNormalConst d_min d_max p_min p_max γ /
            Real.sqrt ((Fintype.card V).choose 2)) *
          (((Fintype.card V).choose 2 : ℝ) / (irgActivePairCount V p : ℝ)) ^ 3) := by
  have hasym : ∀ s ∈ irgActivePairs V p, (p s : ℝ) ≠ 1 / 2 := fun s hs hEq ↦ by
    have h := (hp_bounds s hs).2.2; rw [hEq] at h; norm_num at h; linarith
  refine (wassersteinEDist_irgStandardizedGKSSSq_le hH hA hasym).trans
    (ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨s₀, hs₀A⟩ := id hA
  obtain ⟨hs₀E, hp₀0, hp₀1⟩ := mem_irgActivePairs_iff.mp hs₀A
  have hneE : (nonDiagSym2Finset V).Nonempty := ⟨s₀, hs₀E⟩
  have hNS : (irgNonSymPairs V p).Nonempty :=
    ⟨s₀, mem_irgNonSymPairs_iff.mpr ⟨hs₀E, hp₀0, hp₀1, hasym s₀ hs₀A⟩⟩
  have hd_min_le : d_min ≤ kernelDiffMin H_s := by
    rw [kernelDiffMin_def]
    simp only [hneE, ↓reduceDIte]
    exact (Finset.le_inf'_iff hneE _).mpr fun s hs ↦ (hd_bounds s hs).1
  have hd_max_le : kernelDiffMax H_s ≤ d_max := by
    rw [kernelDiffMax_def]
    simp only [hneE, ↓reduceDIte]
    exact (Finset.sup'_le_iff hneE _).mpr fun s hs ↦ (hd_bounds s hs).2
  have hp_min_le : p_min ≤ irgVarMin p := by
    rw [irgVarMin_def]
    simp only [hA, ↓reduceDIte]
    exact (Finset.le_inf'_iff hA _).mpr fun s hs ↦ (hp_bounds s hs).1
  have hp_max_le : irgVarMax p ≤ p_max := by
    rw [irgVarMax_def]
    simp only [hneE, ↓reduceDIte]
    refine (Finset.sup'_le_iff hneE _).mpr fun s hs ↦ ?_
    by_cases hsA : s ∈ irgActivePairs V p
    · exact (hp_bounds s hsA).2.1
    · rw [mem_irgActivePairs_iff, not_and_or] at hsA
      rcases hsA with h | h
      · exact (h hs).elim
      · rw [not_and_or, not_lt, not_lt] at h
        have hpmax_nn : 0 ≤ p_max :=
          hp_min.le.trans ((hp_bounds s₀ hs₀A).1.trans (hp_bounds s₀ hs₀A).2.1)
        rcases h with hle0 | hge1
        · simp [le_antisymm hle0 (p s).2.1, hpmax_nn]
        · simp [le_antisymm (p s).2.2 hge1, hpmax_nn]
  have hγ_le : γ ≤ Real.sqrt (irgAsymMin p) := by
    have hsq : γ ^ 2 ≤ irgAsymMin p := by
      rw [irgAsymMin_def]
      simp only [hNS, ↓reduceDIte]
      refine (Finset.le_inf'_iff hNS _).mpr fun s hs ↦ ?_
      obtain ⟨h1, h2, h3, _⟩ := mem_irgNonSymPairs_iff.mp hs
      rw [← sq_abs (1 - 2 * (p s : ℝ))]
      exact pow_le_pow_left₀ hγ.le (hp_bounds s (mem_irgActivePairs_iff.mpr ⟨h1, h2, h3⟩)).2.2 2
    exact (Real.sqrt_sq hγ.le).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hd_rat : kernelDiffMax H_s / kernelDiffMin H_s ≤ d_max / d_min :=
    div_le_div₀ (hd_min.le.trans ((hd_bounds s₀ hs₀E).1.trans (hd_bounds s₀ hs₀E).2))
      hd_max_le hd_min hd_min_le
  have hp_rat : irgVarMax p / irgVarMin p ≤ p_max / p_min :=
    div_le_div₀ (hp_min.le.trans ((hp_bounds s₀ hs₀A).1.trans (hp_bounds s₀ hs₀A).2.1))
      hp_max_le hp_min hp_min_le
  have hd_rat_nn : 0 ≤ kernelDiffMax H_s / kernelDiffMin H_s :=
    div_nonneg (le_trans (abs_nonneg _) (kernelDiffMin_le_and_le_kernelDiffMax hH hs₀E).2.2.1)
      (hd_min.trans_le hd_min_le).le
  have hp_rat_nn : 0 ≤ irgVarMax p / irgVarMin p :=
    div_nonneg (le_trans hp_min.le (hp_min_le.trans ((irgVarMin_le_and_le_irgVarMax hs₀A).2.1.trans
      (irgVarMin_le_and_le_irgVarMax hs₀A).2.2.1))) (hp_min.trans_le hp_min_le).le
  have hd_rat_sq : (kernelDiffMax H_s / kernelDiffMin H_s) ^ 2 ≤ (d_max / d_min) ^ 2 :=
    pow_le_pow_left₀ hd_rat_nn hd_rat 2
  have hprod_rat : (kernelDiffMax H_s / kernelDiffMin H_s) ^ 2 * (irgVarMax p / irgVarMin p) ≤
      (d_max / d_min) ^ 2 * (p_max / p_min) :=
    mul_le_mul hd_rat_sq hp_rat hp_rat_nn (sq_nonneg _)
  have hsparse_le : irgSparseApproxConst H_s p ≤
      irgUniformSparseConst d_min d_max p_min p_max γ := by
    unfold irgSparseApproxConst irgUniformSparseConst
    refine div_le_div₀ ?_ ?_ hγ hγ_le
    · have : 0 ≤ p_max / p_min := hp_rat_nn.trans hp_rat
      have : 0 ≤ d_max / d_min := hd_rat_nn.trans hd_rat
      positivity
    · exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hd_rat hprod_rat) (by positivity))
        (div_le_div_of_nonneg_right hprod_rat (by positivity))
  have hconst_le : irgNormalApproxConst H_s p ≤
      irgUniformNormalConst d_min d_max p_min p_max γ := by
    unfold irgNormalApproxConst irgUniformNormalConst
    have hsparse_u_nn : 0 ≤ irgUniformSparseConst d_min d_max p_min p_max γ := by
      have : 0 ≤ p_max / p_min := hp_rat_nn.trans hp_rat
      have : 0 ≤ d_max / d_min := hd_rat_nn.trans hd_rat
      unfold irgUniformSparseConst; positivity
    exact div_le_div₀ hsparse_u_nn hsparse_le (Real.sqrt_pos.mpr hp_min)
      (Real.sqrt_le_sqrt hp_min_le)
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hconst_le (Real.sqrt_nonneg _)) (by positivity)

end HoeffdingNormalApprox

/-! ### 4. Symmetric-Probability (`p ≡ 1 / 2`) Counterexample -/

section SymmetricCounterexample

/-- When `(p s : ℝ) = 1 / 2` on all non-diagonal pairs, `irgStandardizedGKSSSq H p` vanishes
identically across all graphs `G : SimpleGraph V`. -/
theorem irgStandardizedGKSSSq_eq_zero_of_forall_eq_half {V : Type*} [Fintype V] [DecidableEq V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ] {H_s : Sym2 V → Type*} [∀ s, NormedAddCommGroup (H_s s)]
    [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
    [∀ s, RKHS ℝ (H_s s) Bool ℝ] (hH : IsProductGraphRKHS H H_s)
    {p : Sym2 V → unitInterval} (hp : ∀ s ∈ nonDiagSym2Finset V, (p s : ℝ) = 1 / 2)
    (G : SimpleGraph V) :
    irgStandardizedGKSSSq H p G = 0 := by
  rw [irgStandardizedGKSSSq_def, irgGKSSSq_eq_const_of_forall_eq_half hH hp G, sub_self, mul_zero]

/-- On `GaussianGraphRKHS (Fin n) 1` at `p ≡ 1 / 2`, no `n`-independent scalar `C₁ : ℝ` can satisfy
`W₁(Law(W), N(0, 1)) ≤ (C₁ / √N) * (N / N_0)³` for all `n ≥ 3`: at `p ≡ 1 / 2`, `N_0 = N`,
`Law(W) = δ_0`, and `W₁(δ_0, N(0, 1)) > 0` is constant across `n` while `C₁ / √N → 0`. -/
theorem not_exists_uniform_const_irgStandardizedGKSSSq_half :
    ¬ ∃ C₁ : ℝ, ∀ n : ℕ, 3 ≤ n →
      let p : Sym2 (Fin n) → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
      TauCeti.wassersteinEDist 1
        ((inhomogeneousRandomMeasure (Fin n) p).map
          (irgStandardizedGKSSSq (GaussianGraphRKHS (Fin n) 1) p))
        (gaussianReal 0 1) ≤
        ENNReal.ofReal
          ((C₁ / Real.sqrt ((Fintype.card (Fin n)).choose 2)) *
            (((Fintype.card (Fin n)).choose 2 : ℝ) /
              (irgActivePairCount (Fin n) p : ℝ)) ^ 3) := by
  rintro ⟨C₁, hC₁⟩
  set m : ℝ := 1 - cdf (gaussianReal 0 1) 0
  have hm_pos : 0 < m := by
    have hstrict : StrictMono (cdf (gaussianReal 0 1)) :=
      strictMono_of_deriv_pos fun u ↦ by
        rw [(TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero u).deriv,
          TauCeti.Probability.gaussianPDFReal_zero_one]
        positivity
    have hlt : cdf (gaussianReal 0 1) 0 < cdf (gaussianReal 0 1) 1 := hstrict zero_lt_one
    have hle1 : cdf (gaussianReal 0 1) 1 ≤ 1 := cdf_le_one _ 1
    dsimp only [m]
    linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (max (3 : ℝ) ((8 * max C₁ 0 / m ^ 2) ^ 2 + 2))
  have hK3_real : (3 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
  have hK3 : 3 ≤ K := Nat.le_of_lt (Nat.cast_lt.mp hK3_real)
  have hspec := hC₁ K hK3
  dsimp only at hspec
  let pK : Sym2 (Fin K) → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
  have hHK := isProductGraphRKHS_gaussianGraphRKHS (Fin K) (σ := 1) one_ne_zero
  have hzero_fn : irgStandardizedGKSSSq (GaussianGraphRKHS (Fin K) 1) pK = fun _ ↦ 0 :=
    funext (irgStandardizedGKSSSq_eq_zero_of_forall_eq_half hHK (fun _ _ ↦ rfl))
  have hmap_dirac : (inhomogeneousRandomMeasure (Fin K) pK).map
      (irgStandardizedGKSSSq (GaussianGraphRKHS (Fin K) 1) pK) = Measure.dirac 0 := by
    rw [hzero_fn, Measure.map_const, measure_univ, one_smul]
  have hactive_eq : irgActivePairCount (Fin K) pK = (Fintype.card (Fin K)).choose 2 := by
    rw [irgActivePairCount_def, ← card_nonDiagSym2Finset (Fin K)]
    refine congrArg Finset.card ?_
    ext s
    simp only [mem_irgActivePairs_iff, pK]
    exact ⟨fun hs ↦ hs.1, fun hs ↦ ⟨hs, by norm_num, by norm_num⟩⟩
  have hchoose_ge : (K : ℝ) ≤ ((Fintype.card (Fin K)).choose 2 : ℝ) := by
    rw [Fintype.card_fin]
    have hnat : K ≤ K.choose 2 := by
      rw [Nat.choose_two_right]
      have hmul : K * 2 ≤ K * (K - 1) := Nat.mul_le_mul_left K (by omega)
      omega
    exact Nat.cast_le.mpr hnat
  have hNK_pos : 0 < ((Fintype.card (Fin K)).choose 2 : ℝ) :=
    lt_of_lt_of_le (by positivity) hchoose_ge
  rw [hmap_dirac, hactive_eq, div_self hNK_pos.ne', one_pow, mul_one] at hspec
  set δ : ℝ := max C₁ 0 / Real.sqrt ((Fintype.card (Fin K)).choose 2)
  have hδ_nn : 0 ≤ δ := div_nonneg (le_max_right C₁ 0) (Real.sqrt_nonneg _)
  have hw_le : TauCeti.wassersteinEDist 1 (Measure.dirac 0) (gaussianReal 0 1) ≤
      ENNReal.ofReal δ :=
    hspec.trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (le_max_left C₁ 0) (Real.sqrt_nonneg _)))
  have hcdf_dirac : cdf (Measure.dirac 0) 0 = 1 := by
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply_of_mem (Set.mem_Iic.mpr le_rfl),
      ENNReal.toReal_one]
  have hpt := abs_cdf_sub_gaussianReal_zero_one_le_two_mul_sqrt_wasserstein
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw_le) 0
  rw [hcdf_dirac] at hpt
  have hm_le : m ≤ 2 * Real.sqrt δ :=
    (le_abs_self m).trans (hpt.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal hδ_nn hw_le)) zero_le_two))
  have hm_sq : m ^ 2 ≤ 4 * δ := by
    have h := pow_le_pow_left₀ hm_pos.le hm_le 2
    rw [mul_pow, Real.sq_sqrt hδ_nn] at h
    linarith
  have hK_gt : (8 * max C₁ 0 / m ^ 2) ^ 2 < ((Fintype.card (Fin K)).choose 2 : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_trans (by linarith) (le_max_right (3 : ℝ) _)) hK) hchoose_ge
  have hsqrt_gt : 8 * max C₁ 0 / m ^ 2 < Real.sqrt ((Fintype.card (Fin K)).choose 2) :=
    (Real.sqrt_sq (by positivity)).symm.trans_lt (Real.sqrt_lt_sqrt (by positivity) hK_gt)
  have hprod := mul_lt_mul_of_pos_left hsqrt_gt (sq_pos_of_pos hm_pos)
  have hlhs : m ^ 2 * (8 * max C₁ 0 / m ^ 2) = 8 * max C₁ 0 := by
    field_simp [(sq_pos_of_pos hm_pos).ne']
  have hrhs : m ^ 2 * Real.sqrt ((Fintype.card (Fin K)).choose 2) ≤ 4 * max C₁ 0 := by
    dsimp only [δ] at hm_sq
    rw [show 4 * (max C₁ 0 / Real.sqrt ((Fintype.card (Fin K)).choose 2)) =
      (4 * max C₁ 0) / Real.sqrt ((Fintype.card (Fin K)).choose 2) by ring] at hm_sq
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hNK_pos)).mp hm_sq
  linarith [le_max_right C₁ 0]

end SymmetricCounterexample

end Papers.arxiv_2505_21580
