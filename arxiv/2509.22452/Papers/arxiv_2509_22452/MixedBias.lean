module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rotnitzky, Ezequiel Smucler, James
   M. Robins, "A note on the relation between one-step, outcome regression and IPW-type
   estimators of parameters with the mixed bias property", arXiv:2509.22452,
   https://arxiv.org/abs/2509.22452v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Semiparametric.CanonicalGradient.Basic
public import PaperLib.Statistics.Semiparametric.InfluenceFunction.Basic
public import PaperLib.Statistics.Semiparametric.TangentSpace.Nonparametric
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2509_22452.MixedBias.Asymptotics
public import Papers.arxiv_2509_22452.MixedBias.Defs

import PaperLib.Statistics.Semiparametric.CanonicalGradient.EfficientScore
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The Mixed Bias Class, Influence Decompositions, and Riesz Representers

This module formalizes under standard Lean axioms the core structural theory of the semiparametric
mixed bias class of scalar statistical functionals (`arXiv:2509.22452v2`, Section 2), re-exporting
the core definitions from `Papers.arxiv_2509_22452.MixedBias.Defs` and the estimator and
asymptotic consistency results from `Papers.arxiv_2509_22452.MixedBias.Asymptotics`.

## Main declarations

- `Papers.arxiv_2509_22452.isNonparametricModel_probMeasureModel`,
  `Papers.arxiv_2509_22452.isInfluenceFunctionAt_iff_isCanonicalGradientAt`,
  `Papers.arxiv_2509_22452.existsUnique_isInfluenceFunctionAt_of_isNonparametricModel`,
  `Papers.arxiv_2509_22452.mem_zeroMeanL2_influenceFunction`,
  `Papers.arxiv_2509_22452.integral_influenceFunction_eq_zero`,
  `Papers.arxiv_2509_22452.isInfluenceFunctionAt_influenceFunction`,
  `Papers.arxiv_2509_22452.eq_influenceFunction_of_isInfluenceFunctionAt`: nonparametric models
  and uniqueness of scalar pathwise influence functions.
- `Papers.arxiv_2509_22452.HasMixedBiasProperty.vonMisesRemainder_eq`,
  `Papers.arxiv_2509_22452.HasMixedBiasProperty.vonMisesRemainder_influenceFunction_eq`,
  `Papers.arxiv_2509_22452.HasMixedBiasProperty.identity_of_isInfluenceFunctionAt`,
  `Papers.arxiv_2509_22452.HasMixedBiasProperty.sub_add_integral_eq_zero_of_ae_eq_or`:
  von Mises remainder identities and one-nuisance exactness for the mixed bias property.
- `Papers.arxiv_2509_22452.IsMixedBiasDecomposition.param_eq_integral_m₁_add`,
  `Papers.arxiv_2509_22452.IsMixedBiasDecomposition.param_eq_integral_m₂_add`,
  `Papers.arxiv_2509_22452.IsMixedBiasDecomposition.param_eq_neg_integral_prod_add`,
  `Papers.arxiv_2509_22452.IsMixedBiasDecomposition.hasMixedBiasProperty`,
  `Papers.arxiv_2509_22452.riesz_moment_eq_of_hasMixedBiasProperty`,
  `Papers.arxiv_2509_22452.isMixedBiasDecomposition_of_hasMixedBiasProperty`,
  `Papers.arxiv_2509_22452.exists_isRieszRepresenter_of_l2_bound`,
  `Papers.arxiv_2509_22452.IsMixedBiasDecomposition.nuisance_a_ae_eq`,
  `Papers.arxiv_2509_22452.IsMixedBiasDecomposition.nuisance_b_ae_eq`,
  `Papers.arxiv_2509_22452.brunsSmith_nuisance_a_ae_eq_condExp_of_measurable`,
  `Papers.arxiv_2509_22452.brunsSmith_nuisance_a_ae_eq_condExp`: linear-map influence
  decompositions, Theorem 1 equivalence, Theorem 2 parameter and Riesz representer identities,
  and the Bruns-Smith et al. (2025) conditional-expectation subclass.

Source statement notes:
- Section 2, item 1, line 140 (`arXiv:2509.22452v2`): the display writes
  `E_P{m_1(O, b_P)} + E_P(S_0)` in the first line of the three-way identity for `\chi(P)`, whereas
  `m_1` acts on `\mathcal{A} = \{a_P : P \in \mathcal{M}\}`. This typographical slip is repaired in
  `IsMixedBiasDecomposition.param_eq_integral_m₁_add` to `E_P{m_1(O, a_P)} + E_P(S_0)`, matching
  Theorem 2(i) of Rotnitzky, Smucler, and Robins (2021).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2509_22452

/-! ### 1. Nonparametric statistical models and unique influence functions -/

section NonparametricInfluence

/-- The full probability model `MeasureTheory.probMeasureModel 𝒪` is nonparametric. -/
theorem isNonparametricModel_probMeasureModel (𝒪 : Type*) [MeasurableSpace 𝒪] :
    IsNonparametricModel (MeasureTheory.probMeasureModel 𝒪) := fun P _ _ ↦
  MeasureTheory.semiparametricTangentSpace_probMeasureModel P

variable {𝒪 : Type*} [MeasurableSpace 𝒪]

/-- In a nonparametric model $M$, being an influence function of $\chi$ at $P \in M$ is equivalent
to being a canonical gradient of `scalarToEuclidean1 χ` at $P$. -/
theorem isInfluenceFunctionAt_iff_isCanonicalGradientAt {M : Set (Measure 𝒪)}
    (hM : IsNonparametricModel M) {χ : Measure 𝒪 → ℝ} {P : Measure 𝒪} (hP : P ∈ M)
    [IsProbabilityMeasure P] {ψ : Lp ℝ 2 P} :
    IsInfluenceFunctionAt M χ P ψ ↔
      MeasureTheory.IsCanonicalGradientAt M (scalarToEuclidean1 χ) P (fun _ : Fin 1 ↦ ψ) := by
  rw [isInfluenceFunctionAt_iff, MeasureTheory.isGradientAt_iff,
    MeasureTheory.isCanonicalGradientAt_iff]
  exact and_congr_left' (forall_congr' fun _ ↦ by rw [hM P hP])

/-- In a nonparametric model $M$, any pathwise differentiable scalar functional $\chi$ at $P \in M$
admits a unique influence function in $L^2(P)$. -/
theorem existsUnique_isInfluenceFunctionAt_of_isNonparametricModel {M : Set (Measure 𝒪)}
    (hM : IsNonparametricModel M) {χ : Measure 𝒪 → ℝ} {P : Measure 𝒪} (hP : P ∈ M)
    [IsProbabilityMeasure P]
    (hdiff : MeasureTheory.IsPathwiseDifferentiableAt M (scalarToEuclidean1 χ) P) :
    ∃! ψ : Lp ℝ 2 P, IsInfluenceFunctionAt M χ P ψ := by
  obtain ⟨D, hD, hD_uniq⟩ := hdiff.existsUnique_isCanonicalGradientAt
  have hD_const : (fun _ : Fin 1 ↦ D 0) = D := funext fun i ↦ congrArg D (Fin.eq_zero i).symm
  refine ⟨D 0, (isInfluenceFunctionAt_iff_isCanonicalGradientAt hM hP).mpr (hD_const.symm ▸ hD),
    fun ψ hψ ↦ ?_⟩
  exact congrFun (hD_uniq (fun _ : Fin 1 ↦ ψ)
    ((isInfluenceFunctionAt_iff_isCanonicalGradientAt hM hP).mp hψ)) 0

/-- The influence function `influenceFunction M χ P` always belongs to `MeasureTheory.zeroMeanL2 P`.
-/
theorem mem_zeroMeanL2_influenceFunction (M : Set (Measure 𝒪)) (χ : Measure 𝒪 → ℝ) (P : Measure 𝒪)
    [IsProbabilityMeasure P] :
    influenceFunction M χ P ∈ MeasureTheory.zeroMeanL2 P := by
  classical
  by_cases hdiff : MeasureTheory.IsPathwiseDifferentiableAt M (scalarToEuclidean1 χ) P
  · exact MeasureTheory.semiparametricTangentSpace_le_zeroMeanL2 M P
      (hdiff.isCanonicalGradientAt_canonicalGradient.1 (0 : Fin 1))
  · rw [influenceFunction_def, MeasureTheory.canonicalGradient_def, dite_eq_right hdiff]
    exact Submodule.zero_mem _

/-- Every influence function `influenceFunction M χ P` has expectation zero under $P$. -/
@[simp]
theorem integral_influenceFunction_eq_zero (M : Set (Measure 𝒪)) (χ : Measure 𝒪 → ℝ)
    (P : Measure 𝒪) [IsProbabilityMeasure P] :
    ∫ o, influenceFunction M χ P o ∂P = 0 :=
  MeasureTheory.mem_zeroMeanL2_iff.mp (mem_zeroMeanL2_influenceFunction M χ P)

/-- When `scalarToEuclidean1 χ` is pathwise differentiable at $P$ relative to $M$,
`influenceFunction M χ P` satisfies `IsInfluenceFunctionAt M χ P`. -/
theorem isInfluenceFunctionAt_influenceFunction {M : Set (Measure 𝒪)} {χ : Measure 𝒪 → ℝ}
    {P : Measure 𝒪} [IsProbabilityMeasure P]
    (hdiff : MeasureTheory.IsPathwiseDifferentiableAt M (scalarToEuclidean1 χ) P) :
    IsInfluenceFunctionAt M χ P (influenceFunction M χ P) := by
  have hcan := hdiff.isCanonicalGradientAt_canonicalGradient.isGradientAt
  have h_eq : (fun _ : Fin 1 ↦ influenceFunction M χ P) =
      MeasureTheory.canonicalGradient M (scalarToEuclidean1 χ) P :=
    funext fun i ↦ congrArg (MeasureTheory.canonicalGradient M (scalarToEuclidean1 χ) P)
      (Fin.eq_zero i).symm
  rwa [isInfluenceFunctionAt_iff, h_eq]

/-- In a nonparametric model $M$, any influence function $\psi$ of $\chi$ at $P \in M$ equals
`influenceFunction M χ P`. -/
theorem eq_influenceFunction_of_isInfluenceFunctionAt {M : Set (Measure 𝒪)}
    (hM : IsNonparametricModel M) {χ : Measure 𝒪 → ℝ} {P : Measure 𝒪} (hP : P ∈ M)
    [IsProbabilityMeasure P] {ψ : Lp ℝ 2 P} (hψ : IsInfluenceFunctionAt M χ P ψ) :
    ψ = influenceFunction M χ P :=
  congrFun (((isInfluenceFunctionAt_iff_isCanonicalGradientAt hM hP).mp hψ).eq_canonicalGradient)
    (0 : Fin 1)

end NonparametricInfluence

/-! ### 2. Mixed bias property and von Mises remainder bridge -/

section MixedBiasProperty

variable {𝒪 𝒵 : Type*} [MeasurableSpace 𝒪] [MeasurableSpace 𝒵]

/-- Bridge to `MeasureTheory.vonMisesRemainder`: under `HasMixedBiasProperty`, for any pointwise
score family `D` agreeing $P$-almost everywhere with `influenceFunction M χ P'`, the second-order
von Mises remainder `vonMisesRemainder χ D P' P` equals the product-bias integral. -/
theorem HasMixedBiasProperty.vonMisesRemainder_eq {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵}
    {χ : Measure 𝒪 → ℝ} {s_ab : 𝒪 → ℝ} {a b : Measure 𝒪 → 𝒵 → ℝ}
    (hmb : HasMixedBiasProperty M Z χ s_ab a b) {P P' : Measure 𝒪} (hP : P ∈ M) (hP' : P' ∈ M)
    [IsProbabilityMeasure P'] {D : Measure 𝒪 → 𝒪 → ℝ}
    (hD : D P' =ᵐ[P] (influenceFunction M χ P' : 𝒪 → ℝ)) :
    MeasureTheory.vonMisesRemainder χ D P' P =
      ∫ o, s_ab o * (a P' (Z o) - a P (Z o)) * (b P' (Z o) - b P (Z o)) ∂P := by
  rw [MeasureTheory.vonMisesRemainder_def, integral_congr_ae hD]
  exact hmb.2.2.2.2 P hP P' hP'

/-- Explicit specialization of `HasMixedBiasProperty.vonMisesRemainder_eq` to the canonical
pointwise influence score family. -/
theorem HasMixedBiasProperty.vonMisesRemainder_influenceFunction_eq {M : Set (Measure 𝒪)}
    {Z : 𝒪 → 𝒵} {χ : Measure 𝒪 → ℝ} {s_ab : 𝒪 → ℝ} {a b : Measure 𝒪 → 𝒵 → ℝ}
    (hmb : HasMixedBiasProperty M Z χ s_ab a b) {P P' : Measure 𝒪} (hP : P ∈ M) (hP' : P' ∈ M) :
    MeasureTheory.vonMisesRemainder χ
        (fun Q o ↦ by
          classical
          exact if hQ : IsProbabilityMeasure Q then influenceFunction M χ Q o else 0) P' P =
      ∫ o, s_ab o * (a P' (Z o) - a P (Z o)) * (b P' (Z o) - b P (Z o)) ∂P := by
  have hprob' : IsProbabilityMeasure P' := hmb.1 hP'
  refine hmb.vonMisesRemainder_eq hP hP' (ae_of_all _ fun o ↦ ?_)
  classical
  simp [hprob']

/-- In a nonparametric model $M$, any influence function $\psi'$ of $\chi$ at $P' \in M$
satisfies the mixed bias identity relative to any $P \in M$. -/
theorem HasMixedBiasProperty.identity_of_isInfluenceFunctionAt {M : Set (Measure 𝒪)}
    {Z : 𝒪 → 𝒵} {χ : Measure 𝒪 → ℝ} {s_ab : 𝒪 → ℝ} {a b : Measure 𝒪 → 𝒵 → ℝ}
    (hmb : HasMixedBiasProperty M Z χ s_ab a b) (hM : IsNonparametricModel M)
    {P P' : Measure 𝒪} (hP : P ∈ M) (hP' : P' ∈ M) [IsProbabilityMeasure P']
    {ψ' : Lp ℝ 2 P'} (hψ' : IsInfluenceFunctionAt M χ P' ψ') :
    χ P' - χ P + ∫ o, ψ' o ∂P =
      ∫ o, s_ab o * (a P' (Z o) - a P (Z o)) * (b P' (Z o) - b P (Z o)) ∂P := by
  rw [eq_influenceFunction_of_isInfluenceFunctionAt hM hP' hψ']
  exact hmb.2.2.2.2 P hP P' hP'

/-- Vanishing of the mixed-bias von Mises remainder when either $a_{P'} = a_P$ or $b_{P'} = b_P$
almost everywhere under $P_Z$. -/
theorem HasMixedBiasProperty.sub_add_integral_eq_zero_of_ae_eq_or {M : Set (Measure 𝒪)}
    {Z : 𝒪 → 𝒵} {χ : Measure 𝒪 → ℝ} {s_ab : 𝒪 → ℝ} {a b : Measure 𝒪 → 𝒵 → ℝ}
    (hmb : HasMixedBiasProperty M Z χ s_ab a b) {P P' : Measure 𝒪} (hZ : AEMeasurable Z P)
    (hP : P ∈ M) (hP' : P' ∈ M) [IsProbabilityMeasure P']
    (hdr : (a P' =ᵐ[P.map Z] a P) ∨ (b P' =ᵐ[P.map Z] b P)) :
    χ P' - χ P + ∫ o, influenceFunction M χ P' o ∂P = 0 := by
  rw [hmb.2.2.2.2 P hP P' hP']
  rcases hdr with ha_eq | hb_eq
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_of_ae_map hZ (p := fun z ↦ a P' z = a P z) ha_eq] with o ho
    change s_ab o * (a P' (Z o) - a P (Z o)) * (b P' (Z o) - b P (Z o)) = 0
    rw [ho, sub_self, mul_zero, zero_mul]
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_of_ae_map hZ (p := fun z ↦ b P' z = b P z) hb_eq] with o ho
    change s_ab o * (a P' (Z o) - a P (Z o)) * (b P' (Z o) - b P (Z o)) = 0
    rw [ho, sub_self, mul_zero]

end MixedBiasProperty

/-! ### 3. Linear-map influence decomposition and Riesz representer theorems -/

section InfluenceDecomposition

variable {𝒪 𝒵 : Type*} [MeasurableSpace 𝒪] [MeasurableSpace 𝒵]

private lemma integral_decomp_rhs {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵} {χ : Measure 𝒪 → ℝ}
    {s_ab : 𝒪 → ℝ} {a b : Measure 𝒪 → 𝒵 → ℝ} {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {s₀ : 𝒪 → ℝ}
    (hd : IsMixedBiasDecomposition M Z χ s_ab a b m₁ m₂ s₀) {P Q : Measure 𝒪} (hP : P ∈ M)
    (haQ : MemLp (a Q) 2 (P.map Z)) (hbQ : MemLp (b Q) 2 (P.map Z)) :
    Integrable (fun o ↦ s_ab o * a Q (Z o) * b Q (Z o) + m₁ (a Q) o + m₂ (b Q) o + s₀ o - χ Q)
      P ∧
    ∫ o, (s_ab o * a Q (Z o) * b Q (Z o) + m₁ (a Q) o + m₂ (b Q) o + s₀ o - χ Q) ∂P =
      (∫ o, s_ab o * a Q (Z o) * b Q (Z o) ∂P) + (∫ o, m₁ (a Q) o ∂P) +
        (∫ o, m₂ (b Q) o ∂P) + (∫ o, s₀ o ∂P) - χ Q := by
  have : IsProbabilityMeasure P := hd.1.1 hP
  have hi₁ := hd.2.2.2.1 P hP (a Q) (b Q) haQ hbQ
  have hi₂ := (hd.2.2.2.2.1 P hP (a Q) haQ).1
  have hi₃ := (hd.2.2.2.2.2 P hP (b Q) hbQ).1
  have hi₄ := hd.2.2.1 P hP
  refine ⟨(((hi₁.add hi₂).add hi₃).add hi₄).sub (integrable_const (χ Q)), ?_⟩
  have h12 : Integrable (fun o ↦ s_ab o * a Q (Z o) * b Q (Z o) + m₁ (a Q) o) P := hi₁.add hi₂
  have h123 : Integrable (fun o ↦ s_ab o * a Q (Z o) * b Q (Z o) + m₁ (a Q) o + m₂ (b Q) o) P :=
    h12.add hi₃
  have h1234 : Integrable
      (fun o ↦ s_ab o * a Q (Z o) * b Q (Z o) + m₁ (a Q) o + m₂ (b Q) o + s₀ o) P :=
    h123.add hi₄
  rw [integral_sub h1234 (integrable_const (χ Q)), integral_add h123 hi₄, integral_add h12 hi₃,
    integral_add hi₁ hi₂, integral_const, probReal_univ, one_smul]

private lemma zero_eq_sum_integrals_of_decomposition {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵}
    {χ : Measure 𝒪 → ℝ} {s_ab : 𝒪 → ℝ} {a b : Measure 𝒪 → 𝒵 → ℝ}
    {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {s₀ : 𝒪 → ℝ}
    (hd : IsMixedBiasDecomposition M Z χ s_ab a b m₁ m₂ s₀) {P : Measure 𝒪} (hP : P ∈ M) :
    0 = (∫ o, s_ab o * a P (Z o) * b P (Z o) ∂P) + (∫ o, m₁ (a P) o ∂P) +
        (∫ o, m₂ (b P) o ∂P) + (∫ o, s₀ o ∂P) - χ P := by
  have : IsProbabilityMeasure P := hd.1.1 hP
  have hzero := integral_influenceFunction_eq_zero M χ P
  rw [integral_congr_ae (hd.1.2.2 P hP),
    (integral_decomp_rhs hd hP (hd.2.1 P hP).1 (hd.2.1 P hP).2).2] at hzero
  exact hzero.symm

/-- First parameter identity (repaired outcome-regression expectation form): for every $P \in M$,
$\chi(P) = E_P[m_1(O, a_P)] + E_P[s_0(O)]$. -/
theorem IsMixedBiasDecomposition.param_eq_integral_m₁_add {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵}
    {χ : Measure 𝒪 → ℝ} {s_ab : 𝒪 → ℝ} {a b : Measure 𝒪 → 𝒵 → ℝ}
    {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {s₀ : 𝒪 → ℝ}
    (hd : IsMixedBiasDecomposition M Z χ s_ab a b m₁ m₂ s₀) {P : Measure 𝒪} (hP : P ∈ M) :
    χ P = (∫ o, m₁ (a P) o ∂P) + ∫ o, s₀ o ∂P := by
  linarith [zero_eq_sum_integrals_of_decomposition hd hP,
    (hd.2.2.2.2.2 P hP (b P) (hd.2.1 P hP).2).2]

/-- Second parameter identity (IPW-type expectation form): for every $P \in M$,
$\chi(P) = E_P[m_2(O, b_P)] + E_P[s_0(O)]$. -/
theorem IsMixedBiasDecomposition.param_eq_integral_m₂_add {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵}
    {χ : Measure 𝒪 → ℝ} {s_ab : 𝒪 → ℝ} {a b : Measure 𝒪 → 𝒵 → ℝ}
    {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {s₀ : 𝒪 → ℝ}
    (hd : IsMixedBiasDecomposition M Z χ s_ab a b m₁ m₂ s₀) {P : Measure 𝒪} (hP : P ∈ M) :
    χ P = (∫ o, m₂ (b P) o ∂P) + ∫ o, s₀ o ∂P := by
  linarith [zero_eq_sum_integrals_of_decomposition hd hP,
    (hd.2.2.2.2.1 P hP (a P) (hd.2.1 P hP).1).2]

/-- Third parameter identity (product expectation form): for every $P \in M$,
$\chi(P) = -E_P[s_{ab}(O) a_P(Z) b_P(Z)] + E_P[s_0(O)]$. -/
theorem IsMixedBiasDecomposition.param_eq_neg_integral_prod_add {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵}
    {χ : Measure 𝒪 → ℝ} {s_ab : 𝒪 → ℝ} {a b : Measure 𝒪 → 𝒵 → ℝ}
    {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {s₀ : 𝒪 → ℝ}
    (hd : IsMixedBiasDecomposition M Z χ s_ab a b m₁ m₂ s₀) {P : Measure 𝒪} (hP : P ∈ M) :
    χ P = -(∫ o, s_ab o * a P (Z o) * b P (Z o) ∂P) + ∫ o, s₀ o ∂P := by
  linarith [zero_eq_sum_integrals_of_decomposition hd hP,
    (hd.2.2.2.2.1 P hP (a P) (hd.2.1 P hP).1).2,
    (hd.2.2.2.2.2 P hP (b P) (hd.2.1 P hP).2).2]

/-- Sufficiency of the linear-map decomposition for the mixed bias property: under mutual absolute
continuity across $M$ and cross-measure $L^2(P_Z)$ integrability of $a_{P'}, b_{P'}$,
`IsMixedBiasDecomposition` implies `HasMixedBiasProperty M Z χ s_ab a b`. -/
theorem IsMixedBiasDecomposition.hasMixedBiasProperty {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵}
    {χ : Measure 𝒪 → ℝ} {s_ab : 𝒪 → ℝ} {a b : Measure 𝒪 → 𝒵 → ℝ}
    {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {s₀ : 𝒪 → ℝ}
    (hd : IsMixedBiasDecomposition M Z χ s_ab a b m₁ m₂ s₀)
    (hac : ∀ P ∈ M, ∀ P' ∈ M, P ≪ P')
    (hab : ∀ P ∈ M, ∀ P' ∈ M, MemLp (a P') 2 (P.map Z) ∧ MemLp (b P') 2 (P.map Z)) :
    HasMixedBiasProperty M Z χ s_ab a b := by
  refine ⟨hd.1.1, hd.1.2.1, hab, ?_, ?_⟩
  · intro P hP P' hP' _
    obtain ⟨ha', hb'⟩ := hab P hP P' hP'
    obtain ⟨ha, hb⟩ := hd.2.1 P hP
    have h_ae :=
      (hd.1.2.2 P' hP').filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr (hac P hP P' hP'))
    exact ⟨(integral_decomp_rhs hd hP ha' hb').1.congr h_ae.symm,
      hd.2.2.2.1 P hP (a P' - a P) (b P' - b P) (ha'.sub ha) (hb'.sub hb)⟩
  · intro P hP P' hP' _
    obtain ⟨ha', hb'⟩ := hab P hP P' hP'
    obtain ⟨ha, hb⟩ := hd.2.1 P hP
    have h_ae :=
      (hd.1.2.2 P' hP').filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr (hac P hP P' hP'))
    have hi₁ := hd.2.2.2.1 P hP (a P') (b P') ha' hb'
    have hi_ab := hd.2.2.2.1 P hP (a P') (b P) ha' hb
    have hi_ba := hd.2.2.2.1 P hP (a P) (b P') ha hb'
    have hi_00 := hd.2.2.2.1 P hP (a P) (b P) ha hb
    rw [integral_congr_ae h_ae, (integral_decomp_rhs hd hP ha' hb').2,
      (hd.2.2.2.2.1 P hP (a P') ha').2, (hd.2.2.2.2.2 P hP (b P') hb').2,
      hd.param_eq_neg_integral_prod_add hP]
    have h_expand : (fun o ↦ s_ab o * (a P' (Z o) - a P (Z o)) * (b P' (Z o) - b P (Z o))) =
        fun o ↦ s_ab o * a P' (Z o) * b P' (Z o) - s_ab o * a P' (Z o) * b P (Z o) -
          s_ab o * a P (Z o) * b P' (Z o) + s_ab o * a P (Z o) * b P (Z o) := by ext o; ring
    have hs1 : Integrable (fun o ↦ s_ab o * a P' (Z o) * b P' (Z o) -
        s_ab o * a P' (Z o) * b P (Z o)) P := hi₁.sub hi_ab
    have hs2 : Integrable (fun o ↦ s_ab o * a P' (Z o) * b P' (Z o) -
        s_ab o * a P' (Z o) * b P (Z o) - s_ab o * a P (Z o) * b P' (Z o)) P := hs1.sub hi_ba
    rw [h_expand, integral_add hs2 hi_00, integral_sub hs1 hi_ba, integral_sub hi₁ hi_ab]
    ring

private lemma abs_integral_sab_mul_le {P : Measure 𝒪} {Z : 𝒪 → 𝒵} (hZ : AEMeasurable Z P)
    {s_ab : 𝒪 → ℝ} (hs_ab : MemLp s_ab ∞ P) {h g : 𝒵 → ℝ} (hh : MemLp h 2 (P.map Z))
    (hg : MemLp g 2 (P.map Z)) :
    let hsg : MemLp (s_ab * (g ∘ Z)) 2 P := MemLp.mul (r := 2) hs_ab (hg.comp_of_map hZ)
    Integrable (fun o ↦ s_ab o * h (Z o) * g (Z o)) P ∧
      |∫ o, s_ab o * h (Z o) * g (Z o) ∂P| ≤ ‖hsg.toLp (s_ab * (g ∘ Z))‖ * ‖hh.toLp h‖ := by
  intro hsg
  have hhZ : MemLp (h ∘ Z) 2 P := hh.comp_of_map hZ
  refine ⟨(hhZ.integrable_mul hsg).congr (ae_of_all _ fun o ↦ by dsimp; ring), ?_⟩
  have h_inner : ∫ o, s_ab o * h (Z o) * g (Z o) ∂P =
      ⟪hhZ.toLp (h ∘ Z), hsg.toLp (s_ab * (g ∘ Z))⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hhZ.coeFn_toLp, hsg.coeFn_toLp] with o ho₁ ho₂
    rw [RCLike.inner_apply, RCLike.conj_to_real, ho₁, ho₂]; dsimp; ring
  have hnorm_eq : ‖hhZ.toLp (h ∘ Z)‖ = ‖hh.toLp h‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, ← eLpNorm_map_measure hh.aestronglyMeasurable hZ]
  rw [h_inner]
  calc |⟪hhZ.toLp (h ∘ Z), hsg.toLp (s_ab * (g ∘ Z))⟫_ℝ|
      ≤ ‖hhZ.toLp (h ∘ Z)‖ * ‖hsg.toLp (s_ab * (g ∘ Z))‖ := abs_real_inner_le_norm _ _
    _ = ‖hsg.toLp (s_ab * (g ∘ Z))‖ * ‖hh.toLp h‖ := by rw [hnorm_eq, mul_comm]

private lemma vanish_of_dense_span {μ : Measure 𝒵} {S : Set (Lp ℝ 2 μ)}
    (hdense : Dense (Submodule.span ℝ S : Set (Lp ℝ 2 μ))) {F : (𝒵 → ℝ) → ℝ} {K : ℝ} (hK : 0 < K)
    (hF_add : ∀ u v, MemLp u 2 μ → MemLp v 2 μ → F (u + v) = F u + F v)
    (hF_smul : ∀ (c : ℝ) u, MemLp u 2 μ → F (c • u) = c * F u)
    (hF_bd : ∀ u (hu : MemLp u 2 μ), |F u| ≤ K * ‖hu.toLp u‖)
    (hS : ∀ u ∈ S, ∃ v : 𝒵 → ℝ, ∃ hv : MemLp v 2 μ, hv.toLp v = u ∧ F v = 0)
    {h : 𝒵 → ℝ} (hh : MemLp h 2 μ) : F h = 0 := by
  have hspan : ∀ w ∈ Submodule.span ℝ S,
      ∃ v : 𝒵 → ℝ, ∃ hv : MemLp v 2 μ, hv.toLp v = w ∧ F v = 0 := fun w hw ↦
    Submodule.span_induction (fun u hu ↦ hS u hu)
      ⟨0, MemLp.zero, MemLp.toLp_zero _, by simpa using hF_smul 0 0 MemLp.zero⟩
      (by rintro x y - - ⟨v₁, hv₁, rfl, hf₁⟩ ⟨v₂, hv₂, rfl, hf₂⟩
          exact ⟨v₁ + v₂, hv₁.add hv₂, MemLp.toLp_add hv₁ hv₂,
            by rw [hF_add v₁ v₂ hv₁ hv₂, hf₁, hf₂, add_zero]⟩)
      (by rintro c x - ⟨v, hv, rfl, hf⟩
          exact ⟨c • v, hv.const_smul c, MemLp.toLp_const_smul c hv,
            by rw [hF_smul c v hv, hf, mul_zero]⟩) hw
  by_contra hne
  have hpos : 0 < |F h| := abs_pos.mpr hne
  obtain ⟨w, hw_mem, hw_dist⟩ := Metric.mem_closure_iff.mp (hdense (hh.toLp h))
    (|F h| / (2 * K)) (div_pos hpos (by positivity))
  obtain ⟨v, hv, rfl, hFv⟩ := hspan w hw_mem
  have hsub_eq : F (h - v) = F h := by
    have h2 : h - v = h + (-1 : ℝ) • v := by ext z; simp [sub_eq_add_neg]
    rw [h2, hF_add h ((-1 : ℝ) • v) hh (hv.const_smul (-1)), hF_smul (-1) v hv, hFv, mul_zero,
      add_zero]
  have hbd := hF_bd (h - v) (hh.sub hv)
  rw [hsub_eq, MemLp.toLp_sub hh hv, ← dist_eq_norm] at hbd
  have hlt : K * dist (hh.toLp h) (hv.toLp v) < K * (|F h| / (2 * K)) :=
    mul_lt_mul_of_pos_left hw_dist hK
  have hhalf : K * (|F h| / (2 * K)) = |F h| / 2 := by field_simp [hK.ne']
  linarith [hpos]

private lemma hasMixedBiasProperty_swap {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵} {χ : Measure 𝒪 → ℝ}
    {s_ab : 𝒪 → ℝ} {a b : Measure 𝒪 → 𝒵 → ℝ} (hmb : HasMixedBiasProperty M Z χ s_ab a b) :
    HasMixedBiasProperty M Z χ s_ab b a :=
  ⟨hmb.1, hmb.2.1, fun P hP P' hP' ↦ ⟨(hmb.2.2.1 P hP P' hP').2, (hmb.2.2.1 P hP P' hP').1⟩,
    fun P hP P' hP' _ ↦ ⟨(hmb.2.2.2.1 P hP P' hP').1,
      (hmb.2.2.2.1 P hP P' hP').2.congr (ae_of_all _ fun o ↦ by ring)⟩,
    fun P hP P' hP' _ ↦ (hmb.2.2.2.2 P hP P' hP').trans
      (integral_congr_ae (ae_of_all _ fun o ↦ by ring))⟩

omit [MeasurableSpace 𝒵] in
private lemma hasMixedBiasInfluenceRep_swap {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵} {χ : Measure 𝒪 → ℝ}
    {s_ab : 𝒪 → ℝ} {a b : Measure 𝒪 → 𝒵 → ℝ} {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {s₀ : 𝒪 → ℝ}
    (hrep : HasMixedBiasInfluenceRep M Z χ s_ab a b m₁ m₂ s₀) :
    HasMixedBiasInfluenceRep M Z χ s_ab b a m₂ m₁ s₀ :=
  ⟨hrep.1, hrep.2.1, fun P hP _ ↦ (hrep.2.2 P hP).mono fun o ho ↦ by rw [ho]; ring⟩

private lemma isMixedBiasDecomposition_swap {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵} {χ : Measure 𝒪 → ℝ}
    {s_ab : 𝒪 → ℝ} {a b : Measure 𝒪 → 𝒵 → ℝ} {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {s₀ : 𝒪 → ℝ}
    (hd : IsMixedBiasDecomposition M Z χ s_ab a b m₁ m₂ s₀) :
    IsMixedBiasDecomposition M Z χ s_ab b a m₂ m₁ s₀ :=
  ⟨hasMixedBiasInfluenceRep_swap hd.1, fun Q hQ ↦ ⟨(hd.2.1 Q hQ).2, (hd.2.1 Q hQ).1⟩, hd.2.2.1,
    fun Q hQ h g hh hg ↦ (hd.2.2.2.1 Q hQ g h hg hh).congr (ae_of_all _ fun o ↦ by ring),
    fun Q hQ h hh ↦ ⟨(hd.2.2.2.2.2 Q hQ h hh).1,
      (hd.2.2.2.2.2 Q hQ h hh).2.trans
        (congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun o ↦ by ring)))⟩,
    fun Q hQ g hg ↦ ⟨(hd.2.2.2.2.1 Q hQ g hg).1,
      (hd.2.2.2.2.1 Q hQ g hg).2.trans
        (congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun o ↦ by ring)))⟩⟩

private lemma riesz_moment_left_of_hasMixedBiasProperty {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵}
    (hZ : Measurable Z) {χ : Measure 𝒪 → ℝ} {s_ab : 𝒪 → ℝ} {a b : Measure 𝒪 → 𝒵 → ℝ}
    {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {s₀ : 𝒪 → ℝ}
    (hmb : HasMixedBiasProperty M Z χ s_ab a b)
    (hrep : HasMixedBiasInfluenceRep M Z χ s_ab a b m₁ m₂ s₀)
    {P : Measure 𝒪} (hP : P ∈ M) (hac : ∀ P' ∈ M, P ≪ P') (hs_ab : MemLp s_ab ∞ P) {C₁ : ℝ}
    (hm₁ : ∀ (h : 𝒵 → ℝ) (hh : MemLp h 2 (P.map Z)),
      Integrable (m₁ h) P ∧ |∫ o, m₁ h o ∂P| ≤ C₁ * ‖hh.toLp h‖)
    (hdense_a : Dense (Submodule.span ℝ
      {u : Lp ℝ 2 (P.map Z) | ∃ (P' : Measure 𝒪) (hP' : P' ∈ M), b P' = b P ∧
        u = ((hmb.2.2.1 P hP P' hP').1.sub (hmb.2.2.1 P hP P hP).1).toLp (a P' - a P)} :
      Set (Lp ℝ 2 (P.map Z)))) :
    ∀ h : 𝒵 → ℝ, MemLp h 2 (P.map Z) →
      ∫ o, m₁ h o ∂P = -∫ o, s_ab o * h (Z o) * b P (Z o) ∂P := by
  have : IsProbabilityMeasure P := hmb.1 hP
  obtain ⟨haP, hbP⟩ := hmb.2.2.1 P hP P hP
  let F₁ : (𝒵 → ℝ) → ℝ := fun h ↦ (∫ o, m₁ h o ∂P) + ∫ o, s_ab o * h (Z o) * b P (Z o) ∂P
  have hF₁_gen : ∀ P' ∈ M, b P' = b P → F₁ (a P' - a P) = 0 := by
    intro P' hP' hb_eq
    have : IsProbabilityMeasure P' := hmb.1 hP'
    have hdiff_lp : MemLp (a P' - a P) 2 (P.map Z) := (hmb.2.2.1 P hP P' hP').1.sub haP
    have hmb_eq := hmb.2.2.2.2 P hP P' hP'
    have h_rhs0 : (fun o ↦ s_ab o * (a P' (Z o) - a P (Z o)) * (b P' (Z o) - b P (Z o))) = 0 := by
      ext o; simp [hb_eq]
    rw [h_rhs0, Pi.zero_def, integral_zero] at hmb_eq
    have h_ae' :=
      (hrep.2.2 P' hP').filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr (hac P' hP'))
    have h_sub_ae : (fun o ↦ influenceFunction M χ P' o - influenceFunction M χ P o) =ᵐ[P]
        fun o ↦ (s_ab o * (a P' - a P) (Z o) * b P (Z o) + m₁ (a P' - a P) o) - (χ P' - χ P) := by
      filter_upwards [h_ae', hrep.2.2 P hP] with o ho' ho
      have hm₁_sub : m₁ (a P' - a P) o = m₁ (a P') o - m₁ (a P) o := by simp [map_sub]
      rw [ho', ho, hb_eq, hm₁_sub]; simp only [Pi.sub_apply]; ring
    have hint_prod := (abs_integral_sab_mul_le hZ.aemeasurable hs_ab hdiff_lp hbP).1
    have hint_m₁ := (hm₁ (a P' - a P) hdiff_lp).1
    have h_int_diff : ∫ o, (influenceFunction M χ P' o - influenceFunction M χ P o) ∂P =
        ∫ o, influenceFunction M χ P' o ∂P := by
      rw [integral_sub (hmb.2.2.2.1 P hP P' hP').1 ((Lp.memLp _).integrable one_le_two),
        integral_influenceFunction_eq_zero, sub_zero]
    have hint_sum : Integrable
        (fun o ↦ s_ab o * (a P' - a P) (Z o) * b P (Z o) + m₁ (a P' - a P) o) P :=
      hint_prod.add hint_m₁
    rw [integral_congr_ae h_sub_ae, integral_sub hint_sum (integrable_const _),
      integral_add hint_prod hint_m₁, integral_const, probReal_univ, one_smul] at h_int_diff
    change (∫ o, m₁ (a P' - a P) o ∂P) + ∫ o, s_ab o * (a P' - a P) (Z o) * b P (Z o) ∂P = 0
    linarith
  let hsg_b : MemLp (s_ab * (b P ∘ Z)) 2 P :=
    MemLp.mul (r := 2) hs_ab (hbP.comp_of_map hZ.aemeasurable)
  intro h hh
  suffices F₁ h = 0 by dsimp [F₁] at this; linarith
  refine vanish_of_dense_span hdense_a
    (K := max C₁ 0 + ‖hsg_b.toLp (s_ab * (b P ∘ Z))‖ + 1) (by positivity)
    (fun u v hu hv ↦ by
      have hprod_eq : (fun o ↦ s_ab o * (u (Z o) + v (Z o)) * b P (Z o)) =
          fun o ↦ s_ab o * u (Z o) * b P (Z o) + s_ab o * v (Z o) * b P (Z o) := by ext o; ring
      dsimp [F₁]
      rw [map_add, Pi.add_def, integral_add (hm₁ u hu).1 (hm₁ v hv).1, hprod_eq,
        integral_add (abs_integral_sab_mul_le hZ.aemeasurable hs_ab hu hbP).1
          (abs_integral_sab_mul_le hZ.aemeasurable hs_ab hv hbP).1]
      ring)
    (fun c u hu ↦ by
      have hprod_eq : (fun o ↦ s_ab o * (c * u (Z o)) * b P (Z o)) =
          fun o ↦ c * (s_ab o * u (Z o) * b P (Z o)) := by ext o; ring
      dsimp [F₁]
      rw [map_smul, Pi.smul_def, integral_smul, smul_eq_mul, hprod_eq, integral_const_mul]; ring)
    (fun u hu ↦ by
      have hb₁ := (hm₁ u hu).2
      have hb₂ := (abs_integral_sab_mul_le hZ.aemeasurable hs_ab hu hbP).2
      have htri := abs_add_le (∫ o, m₁ u o ∂P) (∫ o, s_ab o * u (Z o) * b P (Z o) ∂P)
      have hc := mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (norm_nonneg (hu.toLp u))
      dsimp [F₁]; nlinarith [norm_nonneg (hu.toLp u)])
    (by rintro _ ⟨P', hP', hb_eq, rfl⟩
        exact ⟨a P' - a P, (hmb.2.2.1 P hP P' hP').1.sub haP, rfl, hF₁_gen P' hP' hb_eq⟩) hh

/-- Necessity of the dual Riesz-moment equations under dense nuisance perturbations: if
`HasMixedBiasProperty` and `HasMixedBiasInfluenceRep` hold at $P \in M$ (with $P \ll P'$ across
$M$), $s_{ab} \in L^\infty(P)$, $m_1, m_2$ induce $L^2(P_Z)$-bounded expectation functionals, and
the uncoupled perturbation differences $\{a_{P'} - a_P : P' \in M,\ b_{P'} = b_P\}$ and
$\{b_{P'} - b_P : P' \in M,\ a_{P'} = a_P\}$ span dense subspaces of $L^2(P_Z)$, then both
Riesz-moment equations hold for all $h, g \in L^2(P_Z)$. -/
theorem riesz_moment_eq_of_hasMixedBiasProperty {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵}
    (hZ : Measurable Z) {χ : Measure 𝒪 → ℝ} {s_ab : 𝒪 → ℝ} {a b : Measure 𝒪 → 𝒵 → ℝ}
    {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {s₀ : 𝒪 → ℝ}
    (hmb : HasMixedBiasProperty M Z χ s_ab a b)
    (hrep : HasMixedBiasInfluenceRep M Z χ s_ab a b m₁ m₂ s₀)
    {P : Measure 𝒪} (hP : P ∈ M) (hac : ∀ P' ∈ M, P ≪ P') (hs_ab : MemLp s_ab ∞ P) {C₁ C₂ : ℝ}
    (hm₁ : ∀ (h : 𝒵 → ℝ) (hh : MemLp h 2 (P.map Z)),
      Integrable (m₁ h) P ∧ |∫ o, m₁ h o ∂P| ≤ C₁ * ‖hh.toLp h‖)
    (hm₂ : ∀ (g : 𝒵 → ℝ) (hg : MemLp g 2 (P.map Z)),
      Integrable (m₂ g) P ∧ |∫ o, m₂ g o ∂P| ≤ C₂ * ‖hg.toLp g‖)
    (hdense_a : Dense (Submodule.span ℝ
      {u : Lp ℝ 2 (P.map Z) | ∃ (P' : Measure 𝒪) (hP' : P' ∈ M), b P' = b P ∧
        u = ((hmb.2.2.1 P hP P' hP').1.sub (hmb.2.2.1 P hP P hP).1).toLp (a P' - a P)} :
      Set (Lp ℝ 2 (P.map Z))))
    (hdense_b : Dense (Submodule.span ℝ
      {u : Lp ℝ 2 (P.map Z) | ∃ (P' : Measure 𝒪) (hP' : P' ∈ M), a P' = a P ∧
        u = ((hmb.2.2.1 P hP P' hP').2.sub (hmb.2.2.1 P hP P hP).2).toLp (b P' - b P)} :
      Set (Lp ℝ 2 (P.map Z)))) :
    (∀ h : 𝒵 → ℝ, MemLp h 2 (P.map Z) →
      ∫ o, m₁ h o ∂P = -∫ o, s_ab o * h (Z o) * b P (Z o) ∂P) ∧
    (∀ g : 𝒵 → ℝ, MemLp g 2 (P.map Z) →
      ∫ o, m₂ g o ∂P = -∫ o, s_ab o * a P (Z o) * g (Z o) ∂P) := by
  refine ⟨riesz_moment_left_of_hasMixedBiasProperty hZ hmb hrep hP hac hs_ab hm₁ hdense_a,
    fun g hg ↦ ?_⟩
  have hswap := riesz_moment_left_of_hasMixedBiasProperty hZ (hasMixedBiasProperty_swap hmb)
    (hasMixedBiasInfluenceRep_swap hrep) hP hac hs_ab hm₂ hdense_b g hg
  exact hswap.trans (congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun o ↦ by ring)))

/-- Necessity direction of Theorem 1: under mutual absolute continuity, bounded $s_{ab}$,
integrable $s_0$, $L^2(P_Z)$-boundedness of $m_1, m_2$, and dense uncoupled nuisance perturbations
across $M$, `HasMixedBiasProperty` together with `HasMixedBiasInfluenceRep` yields a full
`IsMixedBiasDecomposition`. -/
theorem isMixedBiasDecomposition_of_hasMixedBiasProperty {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵}
    (hZ : Measurable Z) {χ : Measure 𝒪 → ℝ} {s_ab : 𝒪 → ℝ} {a b : Measure 𝒪 → 𝒵 → ℝ}
    {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {s₀ : 𝒪 → ℝ}
    (hmb : HasMixedBiasProperty M Z χ s_ab a b)
    (hrep : HasMixedBiasInfluenceRep M Z χ s_ab a b m₁ m₂ s₀)
    (hac : ∀ P ∈ M, ∀ P' ∈ M, P ≪ P')
    (hs_ab : ∀ P ∈ M, MemLp s_ab ∞ P)
    (hs₀ : ∀ P ∈ M, Integrable s₀ P)
    (hm₁ : ∀ P ∈ M, ∃ C₁ : ℝ, ∀ (h : 𝒵 → ℝ) (hh : MemLp h 2 (P.map Z)),
      Integrable (m₁ h) P ∧ |∫ o, m₁ h o ∂P| ≤ C₁ * ‖hh.toLp h‖)
    (hm₂ : ∀ P ∈ M, ∃ C₂ : ℝ, ∀ (g : 𝒵 → ℝ) (hg : MemLp g 2 (P.map Z)),
      Integrable (m₂ g) P ∧ |∫ o, m₂ g o ∂P| ≤ C₂ * ‖hg.toLp g‖)
    (hdense_a : ∀ P (hP : P ∈ M), Dense (Submodule.span ℝ
      {u : Lp ℝ 2 (P.map Z) | ∃ (P' : Measure 𝒪) (hP' : P' ∈ M), b P' = b P ∧
        u = ((hmb.2.2.1 P hP P' hP').1.sub (hmb.2.2.1 P hP P hP).1).toLp (a P' - a P)} :
      Set (Lp ℝ 2 (P.map Z))))
    (hdense_b : ∀ P (hP : P ∈ M), Dense (Submodule.span ℝ
      {u : Lp ℝ 2 (P.map Z) | ∃ (P' : Measure 𝒪) (hP' : P' ∈ M), a P' = a P ∧
        u = ((hmb.2.2.1 P hP P' hP').2.sub (hmb.2.2.1 P hP P hP).2).toLp (b P' - b P)} :
      Set (Lp ℝ 2 (P.map Z)))) :
    IsMixedBiasDecomposition M Z χ s_ab a b m₁ m₂ s₀ := by
  refine ⟨hrep, fun P hP ↦ hmb.2.2.1 P hP P hP, hs₀,
    fun P hP h g hh hg ↦ (abs_integral_sab_mul_le hZ.aemeasurable (hs_ab P hP) hh hg).1,
    fun P hP ↦ ?_, fun P hP ↦ ?_⟩
  · obtain ⟨C₁, hm₁P⟩ := hm₁ P hP
    obtain ⟨C₂, hm₂P⟩ := hm₂ P hP
    have hmom := (riesz_moment_eq_of_hasMixedBiasProperty hZ hmb hrep hP (hac P hP) (hs_ab P hP)
      hm₁P hm₂P (hdense_a P hP) (hdense_b P hP)).1
    exact fun h hh ↦ ⟨(hm₁P h hh).1, hmom h hh⟩
  · obtain ⟨C₁, hm₁P⟩ := hm₁ P hP
    obtain ⟨C₂, hm₂P⟩ := hm₂ P hP
    have hmom := (riesz_moment_eq_of_hasMixedBiasProperty hZ hmb hrep hP (hac P hP) (hs_ab P hP)
      hm₁P hm₂P (hdense_a P hP) (hdense_b P hP)).2
    exact fun g hg ↦ ⟨(hm₂P g hg).1, hmom g hg⟩

private lemma integral_map_eq_of_ae_eq_of_l2_bound {P : Measure 𝒪} {Z : 𝒪 → 𝒵}
    {m : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {C : ℝ}
    (hm : ∀ (h : 𝒵 → ℝ) (hh : MemLp h 2 (P.map Z)),
      Integrable (m h) P ∧ |∫ o, m h o ∂P| ≤ C * ‖hh.toLp h‖)
    {u v : 𝒵 → ℝ} (hu : MemLp u 2 (P.map Z)) (hv : MemLp v 2 (P.map Z))
    (huv : u =ᵐ[P.map Z] v) : ∫ o, m u o ∂P = ∫ o, m v o ∂P := by
  have hd_lp : MemLp (u - v) 2 (P.map Z) := hu.sub hv
  have hd0 : u - v =ᵐ[P.map Z] 0 := huv.mono fun z hz ↦ sub_eq_zero.mpr hz
  have hnorm0 : ‖hd_lp.toLp (u - v)‖ = 0 := by
    rw [Lp.norm_toLp, eLpNorm_congr_ae hd0, eLpNorm_zero, ENNReal.toReal_zero]
  have hbd := (hm (u - v) hd_lp).2
  rw [hnorm0, mul_zero, abs_nonpos_iff] at hbd
  have hm_sub : (fun o ↦ m (u - v) o) = fun o ↦ m u o - m v o := funext fun o ↦ by simp [map_sub]
  rw [hm_sub, integral_sub (hm u hu).1 (hm v hv).1] at hbd
  linarith

/-- Existence of an $L^2(P_Z)$ Riesz representer via `InnerProductSpace.toDual` whenever
$h \mapsto E_P[m(O, h)]$ is bounded with respect to the $L^2(P_Z)$ norm. -/
theorem exists_isRieszRepresenter_of_l2_bound {P : Measure 𝒪} {Z : 𝒪 → 𝒵}
    {m : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {C : ℝ}
    (hm : ∀ (h : 𝒵 → ℝ) (hh : MemLp h 2 (P.map Z)),
      Integrable (m h) P ∧ |∫ o, m h o ∂P| ≤ C * ‖hh.toLp h‖) :
    ∃ r : 𝒵 → ℝ, IsRieszRepresenter P Z m r := by
  let μ := P.map Z
  let φ_lin : Lp ℝ 2 μ →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ∫ o, m (u : 𝒵 → ℝ) o ∂P
      map_add' := fun u v ↦ by
        rw [integral_map_eq_of_ae_eq_of_l2_bound hm (Lp.memLp (u + v))
          ((Lp.memLp u).add (Lp.memLp v)) (Lp.coeFn_add u v)]
        have hm_add : (fun o ↦ m ((u : 𝒵 → ℝ) + (v : 𝒵 → ℝ)) o) =
            fun o ↦ m (u : 𝒵 → ℝ) o + m (v : 𝒵 → ℝ) o := funext fun o ↦ by simp [map_add]
        rw [hm_add, integral_add (hm _ (Lp.memLp u)).1 (hm _ (Lp.memLp v)).1]
      map_smul' := fun c u ↦ by
        rw [integral_map_eq_of_ae_eq_of_l2_bound hm (Lp.memLp (c • u))
          ((Lp.memLp u).const_smul c) (Lp.coeFn_smul c u)]
        have hm_smul : (fun o ↦ m (c • (u : 𝒵 → ℝ)) o) =
            fun o ↦ c * m (u : 𝒵 → ℝ) o := funext fun o ↦ by simp [map_smul]
        rw [hm_smul, integral_const_mul]; rfl }
  let L : Lp ℝ 2 μ →L[ℝ] ℝ := φ_lin.mkContinuous (max C 0) fun u ↦ by
    change |∫ o, m (u : 𝒵 → ℝ) o ∂P| ≤ max C 0 * ‖u‖
    have hbd := (hm (u : 𝒵 → ℝ) (Lp.memLp u)).2
    rw [Lp.toLp_coeFn] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg u))
  let r_lp : Lp ℝ 2 μ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm L
  refine ⟨(r_lp : 𝒵 → ℝ), Lp.memLp r_lp, fun h hh ↦ ?_⟩
  have h_eq_toLp : ∫ o, m h o ∂P = L (hh.toLp h) :=
    integral_map_eq_of_ae_eq_of_l2_bound hm hh (Lp.memLp _) hh.coeFn_toLp.symm
  have h_dual : ⟪r_lp, hh.toLp h⟫_ℝ = L (hh.toLp h) :=
    InnerProductSpace.toDual_symm_apply (E := Lp ℝ 2 μ)
  rw [h_eq_toLp, ← h_dual, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hh.coeFn_toLp] with z hz
  rw [RCLike.inner_apply, RCLike.conj_to_real, hz, mul_comm]

private lemma aestronglyMeasurable_comap_of_memLp_map {P : Measure 𝒪} {Z : 𝒪 → 𝒵}
    (hZ : Measurable Z) {f : 𝒵 → ℝ} (hf : MemLp f 2 (P.map Z)) :
    AEStronglyMeasurable[MeasurableSpace.comap Z inferInstance] (fun o ↦ f (Z o)) P := by
  have hf_aesm := hf.aestronglyMeasurable
  have hsm : StronglyMeasurable[MeasurableSpace.comap Z inferInstance]
      (fun o ↦ hf_aesm.mk f (Z o)) :=
    (hf_aesm.stronglyMeasurable_mk.measurable.comp (comap_measurable Z)).stronglyMeasurable
  have hae : (fun o ↦ hf_aesm.mk f (Z o)) =ᵐ[P] fun o ↦ f (Z o) :=
    (ae_of_ae_map hZ.aemeasurable (p := fun z ↦ f z = hf_aesm.mk f z) hf_aesm.ae_eq_mk).mono
      fun _ ho ↦ ho.symm
  exact hsm.aestronglyMeasurable.congr hae

private lemma setIntegral_preimage_eq_integral_mul_indicator {P : Measure 𝒪} {Z : 𝒪 → 𝒵}
    (hZ : Measurable Z) {s : Set 𝒵} (hs : MeasurableSet s) (f : 𝒪 → ℝ) :
    ∫ o in Z ⁻¹' s, f o ∂P = ∫ o, f o * (s.indicator fun _ ↦ (1 : ℝ)) (Z o) ∂P := by
  rw [← integral_indicator (hs.preimage hZ)]
  exact integral_congr_ae (ae_of_all _ fun o ↦ by by_cases ho : Z o ∈ s <;> simp [ho])

/-- Conditional-expectation characterization of $a_P(Z)$ via the Riesz representer $r_{2,P}$ of
$h \mapsto E_P[m_2(O, h)]$: if $E_P[s_{ab} \mid Z] \neq 0$ almost surely under $P$, then
$a_P(Z) = -r_{2,P}(Z) / E_P[s_{ab} \mid Z]$ almost surely under $P$. -/
theorem IsMixedBiasDecomposition.nuisance_a_ae_eq {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵}
    (hZ : Measurable Z) {χ : Measure 𝒪 → ℝ} {s_ab : 𝒪 → ℝ} {a b : Measure 𝒪 → 𝒵 → ℝ}
    {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {s₀ : 𝒪 → ℝ}
    (hd : IsMixedBiasDecomposition M Z χ s_ab a b m₁ m₂ s₀) {P : Measure 𝒪} (hP : P ∈ M)
    {r₂ : 𝒵 → ℝ} (hr₂ : IsRieszRepresenter P Z m₂ r₂)
    (hcond : ∀ᵐ o ∂P, P[s_ab | MeasurableSpace.comap Z inferInstance] o ≠ 0) :
    (fun o ↦ a P (Z o)) =ᵐ[P]
      fun o ↦ -r₂ (Z o) / P[s_ab | MeasurableSpace.comap Z inferInstance] o := by
  have : IsProbabilityMeasure P := hd.1.1 hP
  have haP : MemLp (a P) 2 (P.map Z) := (hd.2.1 P hP).1
  have h1_lp : MemLp (fun _ : 𝒵 ↦ (1 : ℝ)) 2 (P.map Z) := memLp_const 1
  have hs_ab_int : Integrable s_ab P :=
    (hd.2.2.2.1 P hP (fun _ ↦ 1) (fun _ ↦ 1) h1_lp h1_lp).congr (ae_of_all _ fun o ↦ by simp)
  have hsa_int : Integrable (fun o ↦ s_ab o * a P (Z o)) P :=
    (hd.2.2.2.1 P hP (a P) (fun _ ↦ 1) haP h1_lp).congr (ae_of_all _ fun o ↦ by simp)
  have hr₂_int : Integrable (fun o ↦ -r₂ (Z o)) P :=
    ((hr₂.1.comp_of_map hZ.aemeasurable).integrable one_le_two).neg
  have h_ce_eq : (fun o ↦ -r₂ (Z o)) =ᵐ[P]
      P[fun o ↦ s_ab o * a P (Z o) | MeasurableSpace.comap Z inferInstance] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hZ.comap_le hsa_int
      (fun _ _ _ ↦ hr₂_int.integrableOn) (fun t ht _ ↦ ?_)
      (aestronglyMeasurable_comap_of_memLp_map hZ hr₂.1).neg
    obtain ⟨s, hs, rfl⟩ := ht
    let ind_s : 𝒵 → ℝ := s.indicator fun _ ↦ 1
    have hind_lp : MemLp ind_s 2 (P.map Z) :=
      memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top (P.map Z) s))
    have h_eq_int : ∫ z, r₂ z * ind_s z ∂(P.map Z) =
        -∫ o, s_ab o * a P (Z o) * ind_s (Z o) ∂P :=
      (hr₂.2 ind_s hind_lp).symm.trans (hd.2.2.2.2.2 P hP ind_s hind_lp).2
    have h_map : ∫ z, r₂ z * ind_s z ∂(P.map Z) = ∫ o, r₂ (Z o) * ind_s (Z o) ∂P :=
      integral_map hZ.aemeasurable
        (hr₂.1.aestronglyMeasurable.mul (measurable_const.indicator hs).aestronglyMeasurable)
    rw [h_map] at h_eq_int
    rw [setIntegral_preimage_eq_integral_mul_indicator hZ hs,
      setIntegral_preimage_eq_integral_mul_indicator hZ hs]
    have hneg : ∫ o, (-r₂ (Z o)) * ind_s (Z o) ∂P = -∫ o, r₂ (Z o) * ind_s (Z o) ∂P := by
      rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun o ↦ by ring)
    rw [hneg, h_eq_int, neg_neg]
  have h_pull : P[fun o ↦ s_ab o * a P (Z o) | MeasurableSpace.comap Z inferInstance] =ᵐ[P]
      fun o ↦ P[s_ab | MeasurableSpace.comap Z inferInstance] o * a P (Z o) :=
    condExp_mul_of_aestronglyMeasurable_right (aestronglyMeasurable_comap_of_memLp_map hZ haP)
      hsa_int hs_ab_int
  filter_upwards [h_ce_eq, h_pull, hcond] with o ho₁ ho₂ hne
  rw [eq_div_iff hne, mul_comm]
  exact (ho₁.trans ho₂).symm

/-- Conditional-expectation characterization of $b_P(Z)$ via the Riesz representer $r_{1,P}$ of
$h \mapsto E_P[m_1(O, h)]$: if $E_P[s_{ab} \mid Z] \neq 0$ almost surely under $P$, then
$b_P(Z) = -r_{1,P}(Z) / E_P[s_{ab} \mid Z]$ almost surely under $P$. -/
theorem IsMixedBiasDecomposition.nuisance_b_ae_eq {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵}
    (hZ : Measurable Z) {χ : Measure 𝒪 → ℝ} {s_ab : 𝒪 → ℝ} {a b : Measure 𝒪 → 𝒵 → ℝ}
    {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {s₀ : 𝒪 → ℝ}
    (hd : IsMixedBiasDecomposition M Z χ s_ab a b m₁ m₂ s₀) {P : Measure 𝒪} (hP : P ∈ M)
    {r₁ : 𝒵 → ℝ} (hr₁ : IsRieszRepresenter P Z m₁ r₁)
    (hcond : ∀ᵐ o ∂P, P[s_ab | MeasurableSpace.comap Z inferInstance] o ≠ 0) :
    (fun o ↦ b P (Z o)) =ᵐ[P]
      fun o ↦ -r₁ (Z o) / P[s_ab | MeasurableSpace.comap Z inferInstance] o :=
  (isMixedBiasDecomposition_swap hd).nuisance_a_ae_eq hZ hP hr₁ hcond

/-- Bruns-Smith et al. (2025) parameter subclass on general measurable spaces: whenever
$Z : \mathcal{O} \to \mathcal{Z}$ is measurable, $s_{ab} = -1$, and $m_2(O, g) = Y\,g(Z)$ for an
integrable outcome $Y : \mathcal{O} \to \mathbb{R}$, any parameter with `IsMixedBiasDecomposition`
satisfies $a_P(Z) = E_P[Y \mid Z]$ almost surely under $P$. -/
theorem brunsSmith_nuisance_a_ae_eq_condExp_of_measurable {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵}
    (hZ : Measurable Z) {Y : 𝒪 → ℝ} {χ : Measure 𝒪 → ℝ} {a b : Measure 𝒪 → 𝒵 → ℝ}
    {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {s₀ : 𝒪 → ℝ}
    (hm₂ : ∀ (g : 𝒵 → ℝ) (o : 𝒪), m₂ g o = Y o * g (Z o))
    (hd : IsMixedBiasDecomposition M Z χ (fun _ ↦ -1) a b m₁ m₂ s₀)
    {P : Measure 𝒪} (hP : P ∈ M) (hY : Integrable Y P) :
    (fun o : 𝒪 ↦ a P (Z o)) =ᵐ[P] P[Y | MeasurableSpace.comap Z inferInstance] := by
  have : IsProbabilityMeasure P := hd.1.1 hP
  have haP : MemLp (a P) 2 (P.map Z) := (hd.2.1 P hP).1
  have ha_int : Integrable (fun o : 𝒪 ↦ a P (Z o)) P :=
    (haP.comp_of_map hZ.aemeasurable).integrable one_le_two
  refine ae_eq_condExp_of_forall_setIntegral_eq hZ.comap_le hY
    (fun _ _ _ ↦ ha_int.integrableOn) (fun t ht _ ↦ ?_)
    (aestronglyMeasurable_comap_of_memLp_map hZ haP)
  obtain ⟨s, hs, rfl⟩ := ht
  let ind_s : 𝒵 → ℝ := s.indicator fun _ ↦ 1
  have hind_lp : MemLp ind_s 2 (P.map Z) :=
    memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top (P.map Z) s))
  rw [setIntegral_preimage_eq_integral_mul_indicator hZ hs,
    setIntegral_preimage_eq_integral_mul_indicator hZ hs]
  have h_lhs : ∫ o, a P (Z o) * ind_s (Z o) ∂P = -∫ o, (-1 : ℝ) * a P (Z o) * ind_s (Z o) ∂P := by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun o ↦ by ring)
  have h_rhs : ∫ o, Y o * ind_s (Z o) ∂P = ∫ o, m₂ ind_s o ∂P :=
    integral_congr_ae (ae_of_all _ fun o ↦ (hm₂ ind_s o).symm)
  rw [h_lhs, h_rhs, (hd.2.2.2.2.2 P hP ind_s hind_lp).2]

/-- Bruns-Smith et al. (2025) parameter subclass: on $\mathcal{O} = \mathcal{Z} \times \mathbb{R}$
with $Z = \mathrm{fst}$, $s_{ab} = -1$, and $m_2(b)(z, y) = y\,b(z)$, any parameter with
`IsMixedBiasDecomposition` and square-integrable outcome $Y = \mathrm{snd}$ satisfies
$a_P(Z) = E_P[Y \mid Z]$ almost surely under $P$. -/
theorem brunsSmith_nuisance_a_ae_eq_condExp {M : Set (Measure (𝒵 × ℝ))}
    {χ : Measure (𝒵 × ℝ) → ℝ} {a b : Measure (𝒵 × ℝ) → 𝒵 → ℝ}
    {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒵 × ℝ → ℝ)} {s₀ : 𝒵 × ℝ → ℝ}
    (hm₂ : ∀ (g : 𝒵 → ℝ) (o : 𝒵 × ℝ), m₂ g o = o.2 * g o.1)
    (hd : IsMixedBiasDecomposition M Prod.fst χ (fun _ ↦ -1) a b m₁ m₂ s₀)
    {P : Measure (𝒵 × ℝ)} (hP : P ∈ M) (hy : MemLp Prod.snd 2 P) :
    (fun o : 𝒵 × ℝ ↦ a P o.1) =ᵐ[P]
      P[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] := by
  have : IsProbabilityMeasure P := hd.1.1 hP
  exact brunsSmith_nuisance_a_ae_eq_condExp_of_measurable measurable_fst hm₂ hd hP
    (hy.integrable one_le_two)

end InfluenceDecomposition

end Papers.arxiv_2509_22452
