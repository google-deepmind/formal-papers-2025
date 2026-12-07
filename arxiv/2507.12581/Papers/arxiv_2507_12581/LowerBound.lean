module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juraj Bodik, Yaxuan Huang, Bin Yu,
   "Cross-World Assumption and Refining Prediction Intervals for Individual Treatment Effects",
   arXiv:2507.12581 (v2), https://arxiv.org/abs/2507.12581. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Papers.arxiv_2507_12581.Basic

import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Moments.Mixture

/-!
# Auxiliary-Covariate Lower Bounds and Imputation Pseudo-Outcomes

Formalization of Section 2.3.2 (`sections/2.tex`, `sections/Lemma_lower_bound_rho_L.tex`) and the
imputation estimators of Appendix A.2 (`sections/Appendix_A_rho_estimation.tex`) of Bodik, Huang,
and Yu, *Cross-World Assumption and Refining Prediction Intervals for Individual Treatment Effects*
(`arXiv:2507.12581v2`), under standard Lean axioms. Plug-in consistency in probability
(`sections/Appendix_A_rho_estimation.tex:19-30`, `sections/lemma_rho_consistency.tex`) is proved in
`Papers.arxiv_2507_12581.LowerBoundConsistency`.

## Main declarations

* `Papers.arxiv_2507_12581.auxCondMean₀`, `Papers.arxiv_2507_12581.auxCondMean₁`,
  `Papers.arxiv_2507_12581.auxCondVar₀`, `Papers.arxiv_2507_12581.auxCondVar₁`,
  `Papers.arxiv_2507_12581.margCondVar₀`, `Papers.arxiv_2507_12581.margCondVar₁`,
  `Papers.arxiv_2507_12581.explainedCondCov`, `Papers.arxiv_2507_12581.residualCondCov`,
  `Papers.arxiv_2507_12581.residualCondCovBound`: population auxiliary conditional moments and
  covariance decomposition components built from `ProbabilityTheory.condDistrib`.
* `Papers.arxiv_2507_12581.condDistrib_pair_ae_eq_comp_condDistrib`,
  `Papers.arxiv_2507_12581.cov_condDistrib_eq_explained_add_residual`,
  `Papers.arxiv_2507_12581.neg_residualCondCovBound_le_residualCondCov`,
  `Papers.arxiv_2507_12581.rhoLowerUnrestricted_le_crossWorldCorr`,
  `Papers.arxiv_2507_12581.rhoLowerPosCov_le_crossWorldCorr`: tower disintegration of regular
  conditional distributions, the conditional law of total covariance, the conditional
  Cauchy--Schwarz residual bound, and the auxiliary-covariate lower bounds on $\rho(x)$.
* `Papers.arxiv_2507_12581.outcomeRegImpute`, `Papers.arxiv_2507_12581.cateImpute`,
  `Papers.arxiv_2507_12581.pseudoPotentialOutcome₀`,
  `Papers.arxiv_2507_12581.pseudoPotentialOutcome₁`,
  `Papers.arxiv_2507_12581.pseudoPotentialOutcome`,
  `Papers.arxiv_2507_12581.imputedCrossWorldCorr`,
  `Papers.arxiv_2507_12581.ensembleRhoImpute`: counterfactual outcome imputation, unit-level
  pseudo-potential-outcome pairs, imputation-based cross-world correlation, and multi-imputer
  ensembling.

## Source correspondence

* `eq:cov_decomp_lower` (`sections/2.tex:98-107`,
  `sections/Lemma_lower_bound_rho_L.tex:42-47`): `auxCondMean₀`, `auxCondMean₁`,
  `explainedCondCov`, `residualCondCov`, `condDistrib_pair_ae_eq_comp_condDistrib`,
  `cov_condDistrib_eq_explained_add_residual`.
* `lemma_rho_L`, `eq:rho_lower`, `eq_rho_L` (`sections/2.tex:110-121`,
  `sections/Lemma_lower_bound_rho_L.tex:2-82`): `auxCondVar₀`, `auxCondVar₁`, `margCondVar₀`,
  `margCondVar₁`, `residualCondCovBound`, `neg_residualCondCovBound_le_residualCondCov`,
  `rhoLowerUnrestricted_le_crossWorldCorr`, `rhoLowerPosCov_le_crossWorldCorr`,
  `exists_nontrivial_rhoLower_witness`.
* `eq:Yhat_counterfactual_refined`, `eq:ert_refined`,
  `eq:pseudo_pair_refined`, `eq:cov_tilde_refined`
  (`sections/Appendix_A_rho_estimation.tex:36-75`): `outcomeRegImpute`, `cateImpute`,
  `cateImpute_of_eq_false`, `cateImpute_of_eq_true`, `pseudoPotentialOutcome₀`,
  `pseudoPotentialOutcome₁`, `pseudoPotentialOutcome`, `pseudoPotentialOutcome_observed`,
  `pseudoPotentialOutcome_counterfactual`, `imputedCrossWorldCorr`, `ensembleRhoImpute`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2507_12581

/-! ### 1. Conditional Total Covariance Decomposition and Auxiliary Lower Bounds -/

section ConditionalCovarianceBounds

variable {Ω α ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace ζ]

/-- Auxiliary conditional mean $\mu_0(x, z) = \mathbb{E}[Y(0) \mid X = x, Z = z]$ evaluated via
`ProbabilityTheory.condDistrib` of `(Y₀, Y₁)` given `(X, Z)`. -/
def auxCondMean₀ (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α) (Z : Ω → ζ)
    (Y₀ Y₁ : Ω → ℝ) (x : α) (z : ζ) : ℝ :=
  ∫ p, p.1 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) (fun ω ↦ (X ω, Z ω)) P (x, z)

/-- Pointwise evaluation of `auxCondMean₀`. -/
@[simp, grind =] theorem auxCondMean₀_apply (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → α) (Z : Ω → ζ) (Y₀ Y₁ : Ω → ℝ) (x : α) (z : ζ) :
    auxCondMean₀ P X Z Y₀ Y₁ x z =
      ∫ p, p.1 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) (fun ω ↦ (X ω, Z ω)) P (x, z) := by rfl

/-- Auxiliary conditional mean $\mu_1(x, z) = \mathbb{E}[Y(1) \mid X = x, Z = z]$ evaluated via
`ProbabilityTheory.condDistrib` of `(Y₀, Y₁)` given `(X, Z)`. -/
def auxCondMean₁ (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α) (Z : Ω → ζ)
    (Y₀ Y₁ : Ω → ℝ) (x : α) (z : ζ) : ℝ :=
  ∫ p, p.2 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) (fun ω ↦ (X ω, Z ω)) P (x, z)

/-- Pointwise evaluation of `auxCondMean₁`. -/
@[simp, grind =] theorem auxCondMean₁_apply (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → α) (Z : Ω → ζ) (Y₀ Y₁ : Ω → ℝ) (x : α) (z : ζ) :
    auxCondMean₁ P X Z Y₀ Y₁ x z =
      ∫ p, p.2 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) (fun ω ↦ (X ω, Z ω)) P (x, z) := by rfl

/-- Auxiliary conditional variance $\sigma_0(x, z) = \mathrm{Var}(Y(0) \mid X = x, Z = z)$. -/
def auxCondVar₀ (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α) (Z : Ω → ζ)
    (Y₀ Y₁ : Ω → ℝ) (x : α) (z : ζ) : ℝ :=
  Var[(Prod.fst : ℝ × ℝ → ℝ); condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) (fun ω ↦ (X ω, Z ω)) P (x, z)]

/-- Pointwise evaluation of `auxCondVar₀`. -/
@[simp, grind =] theorem auxCondVar₀_apply (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → α) (Z : Ω → ζ) (Y₀ Y₁ : Ω → ℝ) (x : α) (z : ζ) :
    auxCondVar₀ P X Z Y₀ Y₁ x z = Var[(Prod.fst : ℝ × ℝ → ℝ);
      condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) (fun ω ↦ (X ω, Z ω)) P (x, z)] := by rfl

/-- Auxiliary conditional variance $\sigma_1(x, z) = \mathrm{Var}(Y(1) \mid X = x, Z = z)$. -/
def auxCondVar₁ (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α) (Z : Ω → ζ)
    (Y₀ Y₁ : Ω → ℝ) (x : α) (z : ζ) : ℝ :=
  Var[(Prod.snd : ℝ × ℝ → ℝ); condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) (fun ω ↦ (X ω, Z ω)) P (x, z)]

/-- Pointwise evaluation of `auxCondVar₁`. -/
@[simp, grind =] theorem auxCondVar₁_apply (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → α) (Z : Ω → ζ) (Y₀ Y₁ : Ω → ℝ) (x : α) (z : ζ) :
    auxCondVar₁ P X Z Y₀ Y₁ x z = Var[(Prod.snd : ℝ × ℝ → ℝ);
      condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) (fun ω ↦ (X ω, Z ω)) P (x, z)] := by rfl

/-- Baseline conditional variance $\sigma_0(x) = \mathrm{Var}(Y(0) \mid X = x)$. -/
def margCondVar₀ (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α) (Y₀ Y₁ : Ω → ℝ) (x : α) : ℝ :=
  Var[(Prod.fst : ℝ × ℝ → ℝ); condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x]

/-- Pointwise evaluation of `margCondVar₀`. -/
@[simp, grind =] theorem margCondVar₀_apply (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → α) (Y₀ Y₁ : Ω → ℝ) (x : α) : margCondVar₀ P X Y₀ Y₁ x =
      Var[(Prod.fst : ℝ × ℝ → ℝ); condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x] := by rfl

/-- Baseline conditional variance $\sigma_1(x) = \mathrm{Var}(Y(1) \mid X = x)$. -/
def margCondVar₁ (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α) (Y₀ Y₁ : Ω → ℝ) (x : α) : ℝ :=
  Var[(Prod.snd : ℝ × ℝ → ℝ); condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x]

/-- Pointwise evaluation of `margCondVar₁`. -/
@[simp, grind =] theorem margCondVar₁_apply (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → α) (Y₀ Y₁ : Ω → ℝ) (x : α) : margCondVar₁ P X Y₀ Y₁ x =
      Var[(Prod.snd : ℝ × ℝ → ℝ); condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x] := by rfl

/-- Explained conditional covariance $A(x) = \mathrm{Cov}(\mu_0(x, Z), \mu_1(x, Z) \mid X = x)$
with respect to the regular conditional law `condDistrib Z X P x`. -/
def explainedCondCov [StandardBorelSpace ζ] [Nonempty ζ] (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → α) (Z : Ω → ζ) (Y₀ Y₁ : Ω → ℝ) (x : α) : ℝ :=
  cov[auxCondMean₀ P X Z Y₀ Y₁ x, auxCondMean₁ P X Z Y₀ Y₁ x; condDistrib Z X P x]

/-- Pointwise evaluation of `explainedCondCov`. -/
@[simp, grind =] theorem explainedCondCov_apply [StandardBorelSpace ζ] [Nonempty ζ]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α) (Z : Ω → ζ) (Y₀ Y₁ : Ω → ℝ) (x : α) :
    explainedCondCov P X Z Y₀ Y₁ x =
      cov[auxCondMean₀ P X Z Y₀ Y₁ x, auxCondMean₁ P X Z Y₀ Y₁ x; condDistrib Z X P x] := by rfl

/-- Residual conditional covariance
$B(x) = \mathbb{E}[\mathrm{Cov}(Y(0), Y(1) \mid X = x, Z) \mid X = x]$. -/
def residualCondCov [StandardBorelSpace ζ] [Nonempty ζ] (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → α) (Z : Ω → ζ) (Y₀ Y₁ : Ω → ℝ) (x : α) : ℝ :=
  ∫ z, cov[(Prod.fst : ℝ × ℝ → ℝ), (Prod.snd : ℝ × ℝ → ℝ);
    condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) (fun ω ↦ (X ω, Z ω)) P (x, z)] ∂condDistrib Z X P x

/-- Pointwise evaluation of `residualCondCov`. -/
@[simp, grind =] theorem residualCondCov_apply [StandardBorelSpace ζ] [Nonempty ζ]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α) (Z : Ω → ζ) (Y₀ Y₁ : Ω → ℝ) (x : α) :
    residualCondCov P X Z Y₀ Y₁ x = ∫ z, cov[(Prod.fst : ℝ × ℝ → ℝ), (Prod.snd : ℝ × ℝ → ℝ);
      condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) (fun ω ↦ (X ω, Z ω)) P (x, z)] ∂condDistrib Z X P x := by
  rfl

/-- Conditional Cauchy--Schwarz envelope
$B_L(x) = \mathbb{E}[\sqrt{\sigma_0(x, Z)\,\sigma_1(x, Z)} \mid X = x]$. -/
def residualCondCovBound [StandardBorelSpace ζ] [Nonempty ζ] (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → α) (Z : Ω → ζ) (Y₀ Y₁ : Ω → ℝ) (x : α) : ℝ :=
  ∫ z, √(auxCondVar₀ P X Z Y₀ Y₁ x z * auxCondVar₁ P X Z Y₀ Y₁ x z) ∂condDistrib Z X P x

/-- Pointwise evaluation of `residualCondCovBound`. -/
@[simp, grind =] theorem residualCondCovBound_apply [StandardBorelSpace ζ] [Nonempty ζ]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α) (Z : Ω → ζ) (Y₀ Y₁ : Ω → ℝ) (x : α) :
    residualCondCovBound P X Z Y₀ Y₁ x =
      ∫ z, √(auxCondVar₀ P X Z Y₀ Y₁ x z * auxCondVar₁ P X Z Y₀ Y₁ x z) ∂condDistrib Z X P x := by
  rfl

private lemma memLp_condDistrib_pair_of_memLp {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y₀ Y₁ : Ω → ℝ} {g : ℝ × ℝ → ℝ}
    (hX : Measurable X) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁) (hg : Measurable g)
    (hgY : MemLp (fun ω ↦ g (Y₀ ω, Y₁ ω)) 2 P) :
    ∀ᵐ x ∂P.map X, MemLp g 2 (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x) := by
  let f : α × (ℝ × ℝ) → ℝ := fun p ↦ (g p.2) ^ 2
  have hf_meas : Measurable f := (hg.comp measurable_snd).pow_const 2
  have hf_int : Integrable f (P.map fun ω ↦ (X ω, (Y₀ ω, Y₁ ω))) :=
    (integrable_map_measure hf_meas.aestronglyMeasurable
      (hX.prodMk (hY₀.prodMk hY₁)).aemeasurable).mpr
      (by simpa only [Function.comp_def, f] using hgY.integrable_sq)
  filter_upwards [hf_int.condDistrib_ae_map hX.aemeasurable (hY₀.prodMk hY₁).aemeasurable]
    with x hx
  exact (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hx

/-- Tower disintegration of the conditional law of `(Y₀, Y₁)` given `X` through an auxiliary
covariate `Z`: for `P.map X`-a.e. `x`, `condDistrib (Y₀, Y₁) X P x` is the composition of the
`x`-section of `condDistrib (Y₀, Y₁) (X, Z) P` with `condDistrib Z X P x`. -/
theorem condDistrib_pair_ae_eq_comp_condDistrib [StandardBorelSpace ζ] [Nonempty ζ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Z : Ω → ζ} {Y₀ Y₁ : Ω → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁) :
    ∀ᵐ x ∂P.map X,
      condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x =
        (Kernel.comap (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) (fun ω ↦ (X ω, Z ω)) P)
          (Prod.mk x) measurable_prodMk_left) ∘ₘ (condDistrib Z X P x) := by
  let Y : Ω → ℝ × ℝ := fun ω ↦ (Y₀ ω, Y₁ ω)
  have hY : Measurable Y := hY₀.prodMk hY₁
  let κ : Kernel α ζ := condDistrib Z X P
  let η : Kernel (α × ζ) (ℝ × ℝ) := condDistrib Y (fun ω ↦ (X ω, Z ω)) P
  have hcomp_eq : P.map (fun ω ↦ (X ω, (Z ω, Y ω))) = P.map X ⊗ₘ (κ ⊗ₖ η) := by
    rw [← Measure.compProd_assoc', compProd_map_condDistrib hX.aemeasurable hZ.aemeasurable,
      compProd_map_condDistrib (hX.prodMk hZ).aemeasurable hY.aemeasurable,
      Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hX.prodMk hZ).prodMk hY)]
    rfl
  have hZY : condDistrib (fun ω ↦ (Z ω, Y ω)) X P =ᵐ[P.map X] κ ⊗ₖ η :=
    condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable (hZ.prodMk hY).aemeasurable hcomp_eq
  have hY_snd : condDistrib Y X P =ᵐ[P.map X]
      (condDistrib (fun ω ↦ (Z ω, Y ω)) X P).map Prod.snd :=
    condDistrib_comp hX.aemeasurable (hZ.prodMk hY).aemeasurable measurable_snd
  filter_upwards [hZY, hY_snd] with x hxZY hxY
  rw [hxY, Kernel.map_apply _ measurable_snd, hxZY, Kernel.compProd_apply_eq_compProd_sectR]
  have hsnd : (((κ x) ⊗ₘ Kernel.sectR η x).map Prod.snd) = ((κ x) ⊗ₘ Kernel.sectR η x).snd := rfl
  rw [hsnd, Measure.snd_compProd]
  have hsect : Kernel.sectR η x = Kernel.comap η (Prod.mk x) measurable_prodMk_left := by
    ext z s hs; simp [Kernel.sectR_apply, Kernel.comap_apply]
  rw [hsect]

/-- Conditional law of total covariance: for `P.map X`-a.e. `x`, the conditional cross-world
covariance decomposes into the explained covariance $A(x)$ of the conditional means plus the
expected conditional covariance $B(x)$. -/
theorem cov_condDistrib_eq_explained_add_residual [StandardBorelSpace ζ] [Nonempty ζ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Z : Ω → ζ} {Y₀ Y₁ : Ω → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hY₀_lp : MemLp Y₀ 2 P) (hY₁_lp : MemLp Y₁ 2 P) :
    ∀ᵐ x ∂P.map X,
      cov[(Prod.fst : ℝ × ℝ → ℝ), (Prod.snd : ℝ × ℝ → ℝ);
        condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x] =
        explainedCondCov P X Z Y₀ Y₁ x + residualCondCov P X Z Y₀ Y₁ x := by
  filter_upwards [condDistrib_pair_ae_eq_comp_condDistrib hX hZ hY₀ hY₁,
    memLp_condDistrib_pair_of_memLp hX hY₀ hY₁ measurable_fst hY₀_lp,
    memLp_condDistrib_pair_of_memLp hX hY₀ hY₁ measurable_snd hY₁_lp] with x hx hfx hsx
  let κx : Kernel ζ (ℝ × ℝ) :=
    Kernel.comap (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) (fun ω ↦ (X ω, Z ω)) P)
      (Prod.mk x) measurable_prodMk_left
  rw [hx] at hfx hsx ⊢
  rw [ProbabilityTheory.Kernel.covariance_comp κx hfx hsx, add_comm, explainedCondCov_apply,
    residualCondCov_apply]
  rfl

/-- Conditional Cauchy--Schwarz lower bound on the residual cross-world covariance:
for `P.map X`-a.e. `x`, $-B_L(x) \le B(x)$. -/
theorem neg_residualCondCovBound_le_residualCondCov [StandardBorelSpace ζ] [Nonempty ζ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Z : Ω → ζ} {Y₀ Y₁ : Ω → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hY₀_lp : MemLp Y₀ 2 P) (hY₁_lp : MemLp Y₁ 2 P) :
    ∀ᵐ x ∂P.map X, -residualCondCovBound P X Z Y₀ Y₁ x ≤ residualCondCov P X Z Y₀ Y₁ x := by
  filter_upwards [condDistrib_pair_ae_eq_comp_condDistrib hX hZ hY₀ hY₁,
    memLp_condDistrib_pair_of_memLp hX hY₀ hY₁ measurable_fst hY₀_lp,
    memLp_condDistrib_pair_of_memLp hX hY₀ hY₁ measurable_snd hY₁_lp] with x hx hfx hsx
  let κx : Kernel ζ (ℝ × ℝ) :=
    Kernel.comap (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) (fun ω ↦ (X ω, Z ω)) P)
      (Prod.mk x) measurable_prodMk_left
  let νx : Measure ζ := condDistrib Z X P x
  rw [hx] at hfx hsx
  have hprob : ∀ᵐ z ∂νx, IsProbabilityMeasure (κx z) :=
    Filter.Eventually.of_forall fun _ ↦ inferInstance
  have hcov_int : Integrable (fun z ↦ cov[(Prod.fst : ℝ × ℝ → ℝ), (Prod.snd : ℝ × ℝ → ℝ); κx z])
      νx := TauCeti.Probability.integrable_covariance_bind κx.measurable hprob hfx hsx
  have hv₀_int : Integrable (fun z ↦ Var[(Prod.fst : ℝ × ℝ → ℝ); κx z]) νx :=
    (TauCeti.Probability.integrable_covariance_bind κx.measurable hprob hfx hfx).congr
      (Filter.Eventually.of_forall fun _ ↦ covariance_self measurable_fst.aemeasurable)
  have hv₁_int : Integrable (fun z ↦ Var[(Prod.snd : ℝ × ℝ → ℝ); κx z]) νx :=
    (TauCeti.Probability.integrable_covariance_bind κx.measurable hprob hsx hsx).congr
      (Filter.Eventually.of_forall fun _ ↦ covariance_self measurable_snd.aemeasurable)
  have hsqrt_int : Integrable (fun z ↦
      √(Var[(Prod.fst : ℝ × ℝ → ℝ); κx z] * Var[(Prod.snd : ℝ × ℝ → ℝ); κx z])) νx := by
    refine (hv₀_int.add hv₁_int).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable
      (hv₀_int.aestronglyMeasurable.mul hv₁_int.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    have ha : 0 ≤ Var[(Prod.fst : ℝ × ℝ → ℝ); κx z] := variance_nonneg _ _
    have hb : 0 ≤ Var[(Prod.snd : ℝ × ℝ → ℝ); κx z] := variance_nonneg _ _
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq (add_nonneg ha hb)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Var[(Prod.fst : ℝ × ℝ → ℝ); κx z] -
      Var[(Prod.snd : ℝ × ℝ → ℝ); κx z])])
  obtain ⟨hf_ae, _⟩ :=
    (Measure.memLp_two_bind_iff κx.measurable measurable_fst.aestronglyMeasurable).mp hfx
  obtain ⟨hs_ae, _⟩ :=
    (Measure.memLp_two_bind_iff κx.measurable measurable_snd.aestronglyMeasurable).mp hsx
  have hcs_ae : ∀ᵐ z ∂νx,
      -√(Var[(Prod.fst : ℝ × ℝ → ℝ); κx z] * Var[(Prod.snd : ℝ × ℝ → ℝ); κx z]) ≤
        cov[(Prod.fst : ℝ × ℝ → ℝ), (Prod.snd : ℝ × ℝ → ℝ); κx z] := by
    filter_upwards [hf_ae, hs_ae] with z hfz hsz
    have habs := abs_covariance_le_sqrt_variance_mul hfz hsz
    rw [← Real.sqrt_mul (variance_nonneg _ _)] at habs
    exact (abs_le.mp habs).1
  rw [residualCondCovBound_apply, residualCondCov_apply, ← integral_neg]
  simpa only [Pi.neg_apply, auxCondVar₀_apply, auxCondVar₁_apply, κx, νx, Kernel.comap_apply]
    using integral_mono_ae hsqrt_int.neg hcov_int hcs_ae

/-- Unrestricted auxiliary-covariate lower bound on the cross-world correlation:
for `P.map X`-a.e. `x`,
$\max\{-1, (A(x) - B_L(x)) / \sqrt{\sigma_0(x)\sigma_1(x)}\} \le \rho(x)$. -/
theorem rhoLowerUnrestricted_le_crossWorldCorr [StandardBorelSpace ζ] [Nonempty ζ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Z : Ω → ζ} {Y₀ Y₁ : Ω → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hY₀_lp : MemLp Y₀ 2 P) (hY₁_lp : MemLp Y₁ 2 P) :
    ∀ᵐ x ∂P.map X,
      rhoLowerUnrestricted (explainedCondCov P X Z Y₀ Y₁ x) (residualCondCovBound P X Z Y₀ Y₁ x)
        (margCondVar₀ P X Y₀ Y₁ x) (margCondVar₁ P X Y₀ Y₁ x) ≤ crossWorldCorr P X Y₀ Y₁ x := by
  filter_upwards [cov_condDistrib_eq_explained_add_residual hX hZ hY₀ hY₁ hY₀_lp hY₁_lp,
    neg_residualCondCovBound_le_residualCondCov hX hZ hY₀ hY₁ hY₀_lp hY₁_lp,
    memLp_condDistrib_pair_of_memLp hX hY₀ hY₁ measurable_fst hY₀_lp,
    memLp_condDistrib_pair_of_memLp hX hY₀ hY₁ measurable_snd hY₁_lp] with x hdec hbx hfx hsx
  rw [rhoLowerUnrestricted_eq]
  have hσ₀ : 0 ≤ margCondVar₀ P X Y₀ Y₁ x := variance_nonneg _ _
  by_cases hprod : margCondVar₀ P X Y₀ Y₁ x * margCondVar₁ P X Y₀ Y₁ x = 0
  · rw [crossWorldCorr_apply, pearsonCorr_def, ← margCondVar₀_apply, ← margCondVar₁_apply,
      ← Real.sqrt_mul hσ₀, hprod, Real.sqrt_zero, div_zero, div_zero]
    exact max_le (by norm_num) le_rfl
  · refine max_le (crossWorldCorr_mem_Icc P X Y₀ Y₁ x hfx hsx).1 ?_
    rw [crossWorldCorr_apply, pearsonCorr_def, ← margCondVar₀_apply, ← margCondVar₁_apply,
      ← Real.sqrt_mul hσ₀, hdec]
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- Tightened auxiliary-covariate lower bound under almost-everywhere nonnegative conditional
cross-world covariance $\mathrm{Cov}(Y(0), Y(1) \mid X, Z) \ge 0$: for `P.map X`-a.e. `x`,
$0 \le B(x)$ and $A(x) / \sqrt{\sigma_0(x)\sigma_1(x)} \le \rho(x)$. -/
theorem rhoLowerPosCov_le_crossWorldCorr [StandardBorelSpace ζ] [Nonempty ζ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Z : Ω → ζ} {Y₀ Y₁ : Ω → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hY₀_lp : MemLp Y₀ 2 P) (hY₁_lp : MemLp Y₁ 2 P)
    (hpos_cov : ∀ᵐ p ∂P.map (fun ω ↦ (X ω, Z ω)),
      0 ≤ cov[(Prod.fst : ℝ × ℝ → ℝ), (Prod.snd : ℝ × ℝ → ℝ);
        condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) (fun ω ↦ (X ω, Z ω)) P p]) :
    ∀ᵐ x ∂P.map X, 0 ≤ residualCondCov P X Z Y₀ Y₁ x ∧
      rhoLowerPosCov (explainedCondCov P X Z Y₀ Y₁ x)
        (margCondVar₀ P X Y₀ Y₁ x) (margCondVar₁ P X Y₀ Y₁ x) ≤ crossWorldCorr P X Y₀ Y₁ x := by
  have hpos_ae : ∀ᵐ x ∂P.map X, ∀ᵐ z ∂condDistrib Z X P x,
      0 ≤ cov[(Prod.fst : ℝ × ℝ → ℝ), (Prod.snd : ℝ × ℝ → ℝ);
        condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) (fun ω ↦ (X ω, Z ω)) P (x, z)] := by
    rw [← compProd_map_condDistrib hX.aemeasurable hZ.aemeasurable] at hpos_cov
    exact Measure.ae_ae_of_ae_compProd hpos_cov
  filter_upwards [hpos_ae, cov_condDistrib_eq_explained_add_residual hX hZ hY₀ hY₁ hY₀_lp hY₁_lp]
    with x hx_pos hdec
  have hB_nonneg : 0 ≤ residualCondCov P X Z Y₀ Y₁ x := by
    rw [residualCondCov_apply]; exact integral_nonneg_of_ae hx_pos
  have hσ₀ : 0 ≤ margCondVar₀ P X Y₀ Y₁ x := variance_nonneg _ _
  refine ⟨hB_nonneg, ?_⟩
  rw [rhoLowerPosCov_eq, crossWorldCorr_apply, pearsonCorr_def, ← margCondVar₀_apply,
    ← margCondVar₁_apply, ← Real.sqrt_mul hσ₀, hdec]
  exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- Non-vacuity witness instantiating `rhoLowerUnrestricted_le_crossWorldCorr` and
`rhoLowerPosCov_le_crossWorldCorr` on a genuine finite probability space with strictly positive
conditional variances. -/
theorem exists_nontrivial_rhoLower_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (X Z : Bool → Bool) (Y₀ Y₁ : Bool → ℝ),
      Measurable X ∧ Measurable Z ∧ Measurable Y₀ ∧ Measurable Y₁ ∧
      MemLp Y₀ 2 P ∧ MemLp Y₁ 2 P ∧
      (∀ᵐ x ∂P.map X,
        0 < margCondVar₀ P X Y₀ Y₁ x * margCondVar₁ P X Y₀ Y₁ x ∧
        rhoLowerUnrestricted (explainedCondCov P X Z Y₀ Y₁ x) (residualCondCovBound P X Z Y₀ Y₁ x)
          (margCondVar₀ P X Y₀ Y₁ x) (margCondVar₁ P X Y₀ Y₁ x) ≤ crossWorldCorr P X Y₀ Y₁ x ∧
        rhoLowerPosCov (explainedCondCov P X Z Y₀ Y₁ x)
          (margCondVar₀ P X Y₀ Y₁ x) (margCondVar₁ P X Y₀ Y₁ x) ≤ crossWorldCorr P X Y₀ Y₁ x) := by
  have hX : Measurable (fun _ : Bool ↦ false) := measurable_const
  have hZ : Measurable (fun b : Bool ↦ b) := measurable_id'
  have hY : Measurable rademacherBool := measurable_of_finite _
  refine ⟨fairBoolMeasure, inferInstance, fun _ ↦ false, fun b ↦ b, rademacherBool, rademacherBool,
    hX, hZ, hY, hY, memLp_rademacherBool, memLp_rademacherBool, ?_⟩
  have hpos_cov : ∀ᵐ p ∂fairBoolMeasure.map (fun b : Bool ↦ (false, b)),
      0 ≤ cov[(Prod.fst : ℝ × ℝ → ℝ), (Prod.snd : ℝ × ℝ → ℝ);
        condDistrib (fun b ↦ (rademacherBool b, rademacherBool b))
          (fun b : Bool ↦ (false, b)) fairBoolMeasure p] := by
    have hdup : Measurable (fun y : ℝ ↦ (y, y)) := measurable_id'.prodMk measurable_id'
    have hdiag : condDistrib (fun b ↦ (rademacherBool b, rademacherBool b))
        (fun b : Bool ↦ (false, b)) fairBoolMeasure =ᵐ[fairBoolMeasure.map (fun b ↦ (false, b))]
        (condDistrib rademacherBool (fun b : Bool ↦ (false, b)) fairBoolMeasure).map
          (fun y : ℝ ↦ (y, y)) :=
      condDistrib_comp (hX.prodMk hZ).aemeasurable hY.aemeasurable hdup
    filter_upwards [hdiag] with p hp
    rw [hp, Kernel.map_apply _ hdup,
      covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
        hdup.aemeasurable]
    change 0 ≤ cov[(id : ℝ → ℝ), (id : ℝ → ℝ); _]
    rw [covariance_self measurable_id.aemeasurable]
    exact variance_nonneg _ _
  have hmap_X : fairBoolMeasure.map (fun _ : Bool ↦ false) = Measure.dirac false := by
    ext s hs
    rw [Measure.map_apply hX hs, Measure.dirac_apply' _ hs]
    by_cases h : false ∈ s
    · rw [Set.preimage_const_of_mem h, measure_univ, Set.indicator_of_mem h, Pi.one_apply]
    · rw [Set.preimage_const_of_notMem h, measure_empty, Set.indicator_of_notMem h]
  have hcd_const : condDistrib (fun b ↦ (rademacherBool b, rademacherBool b))
      (fun _ : Bool ↦ false) fairBoolMeasure =ᵐ[fairBoolMeasure.map (fun _ : Bool ↦ false)]
      Kernel.const Bool (fairBoolMeasure.map (fun b ↦ (rademacherBool b, rademacherBool b))) := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable (hY.prodMk hY).aemeasurable ?_
    rw [Measure.compProd_const, hmap_X]
    ext s hs
    rw [Measure.prod_apply hs, lintegral_dirac' _ (measurable_measure_prodMk_left hs),
      Measure.map_apply (hX.prodMk (hY.prodMk hY)) hs,
      Measure.map_apply (hY.prodMk hY) (measurable_prodMk_left hs)]
    rfl
  filter_upwards [rhoLowerUnrestricted_le_crossWorldCorr hX hZ hY hY
      memLp_rademacherBool memLp_rademacherBool,
    rhoLowerPosCov_le_crossWorldCorr hX hZ hY hY
      memLp_rademacherBool memLp_rademacherBool hpos_cov, hcd_const] with x hx_unr hx_pos hx_cd
  refine ⟨?_, hx_unr, hx_pos.2⟩
  rw [margCondVar₀_apply, margCondVar₁_apply, hx_cd, Kernel.const_apply,
    variance_map measurable_fst.aemeasurable (hY.prodMk hY).aemeasurable,
    variance_map measurable_snd.aemeasurable (hY.prodMk hY).aemeasurable]
  change 0 < Var[rademacherBool; fairBoolMeasure] * Var[rademacherBool; fairBoolMeasure]
  rw [variance_rademacherBool]
  norm_num

end ConditionalCovarianceBounds

/-! ### 2. Imputation Pseudo-Outcome Pairs and Ensemble Correlation Estimators -/

section Imputation

variable {Ω α ζ : Type*}

/-- Outcome-regression counterfactual imputation
$\widehat Y_i(1 - T_i) = \widehat\mu_{1 - T_i}(X_i, Z_i)$, returning
$\widehat\mu_0(X(\omega), Z(\omega))$ on treated units (`T ω = true`) and
$\widehat\mu_1(X(\omega), Z(\omega))$ on control units (`T ω = false`). -/
def outcomeRegImpute (μHat₀ μHat₁ : α → ζ → ℝ) (T : Ω → Bool) (X : Ω → α) (Z : Ω → ζ)
    (ω : Ω) : ℝ :=
  if T ω then μHat₀ (X ω) (Z ω) else μHat₁ (X ω) (Z ω)

/-- Pointwise evaluation of `outcomeRegImpute`. -/
@[simp, grind =] theorem outcomeRegImpute_apply (μHat₀ μHat₁ : α → ζ → ℝ) (T : Ω → Bool)
    (X : Ω → α) (Z : Ω → ζ) (ω : Ω) : outcomeRegImpute μHat₀ μHat₁ T X Z ω =
      if T ω then μHat₀ (X ω) (Z ω) else μHat₁ (X ω) (Z ω) := by rfl

/-- On control units (`T ω = false`), `outcomeRegImpute` imputes
$\widehat\mu_1(X(\omega), Z(\omega))$. -/
theorem outcomeRegImpute_of_eq_false (μHat₀ μHat₁ : α → ζ → ℝ) {T : Ω → Bool}
    (X : Ω → α) (Z : Ω → ζ) {ω : Ω} (hT : T ω = false) :
    outcomeRegImpute μHat₀ μHat₁ T X Z ω = μHat₁ (X ω) (Z ω) := by
  simp [outcomeRegImpute_apply, hT]

/-- On treated units (`T ω = true`), `outcomeRegImpute` imputes
$\widehat\mu_0(X(\omega), Z(\omega))$. -/
theorem outcomeRegImpute_of_eq_true (μHat₀ μHat₁ : α → ζ → ℝ) {T : Ω → Bool}
    (X : Ω → α) (Z : Ω → ζ) {ω : Ω} (hT : T ω = true) :
    outcomeRegImpute μHat₀ μHat₁ T X Z ω = μHat₀ (X ω) (Z ω) := by
  simp [outcomeRegImpute_apply, hT]

/-- CATE-based counterfactual imputation
$\widehat Y_i(1 - T_i) = Y_i + (1 - 2 T_i)\,\widehat\tau(X_i, Z_i)$ built from the realized
outcome $Y_i = Y_{T_i}(\omega)$. -/
def cateImpute (τHat : α → ζ → ℝ) (T : Ω → Bool) (Y : Bool → Ω → ℝ)
    (X : Ω → α) (Z : Ω → ζ) (ω : Ω) : ℝ :=
  realizedOutcome T Y ω + (1 - 2 * if T ω then (1 : ℝ) else 0) * τHat (X ω) (Z ω)

/-- Pointwise evaluation of `cateImpute`. -/
@[simp, grind =] theorem cateImpute_apply (τHat : α → ζ → ℝ) (T : Ω → Bool)
    (Y : Bool → Ω → ℝ) (X : Ω → α) (Z : Ω → ζ) (ω : Ω) : cateImpute τHat T Y X Z ω =
      realizedOutcome T Y ω + (1 - 2 * if T ω then (1 : ℝ) else 0) * τHat (X ω) (Z ω) := by rfl

/-- On a control unit (`T ω = false`), `cateImpute` shifts the realized outcome upward by
`+ τHat (X ω) (Z ω)`. -/
theorem cateImpute_of_eq_false (τHat : α → ζ → ℝ) {T : Ω → Bool} (Y : Bool → Ω → ℝ)
    (X : Ω → α) (Z : Ω → ζ) {ω : Ω} (hT : T ω = false) :
    cateImpute τHat T Y X Z ω = realizedOutcome T Y ω + τHat (X ω) (Z ω) := by
  simp [cateImpute_apply, hT]

/-- On a treated unit (`T ω = true`), `cateImpute` shifts the realized outcome downward by
`- τHat (X ω) (Z ω)`. -/
theorem cateImpute_of_eq_true (τHat : α → ζ → ℝ) {T : Ω → Bool} (Y : Bool → Ω → ℝ)
    (X : Ω → α) (Z : Ω → ζ) {ω : Ω} (hT : T ω = true) :
    cateImpute τHat T Y X Z ω = realizedOutcome T Y ω - τHat (X ω) (Z ω) := by
  rw [cateImpute_apply, hT]; norm_num; ring

/-- Control-arm pseudo-potential outcome
$\widetilde Y_i(0) = (1 - T_i) Y_i + T_i \widehat Y_i(0)$. -/
def pseudoPotentialOutcome₀ (T : Ω → Bool) (Y : Bool → Ω → ℝ) (YHat₀ : Ω → ℝ) (ω : Ω) : ℝ :=
  (1 - if T ω then (1 : ℝ) else 0) * realizedOutcome T Y ω +
    (if T ω then (1 : ℝ) else 0) * YHat₀ ω

/-- Pointwise evaluation of `pseudoPotentialOutcome₀`. -/
@[simp, grind =] theorem pseudoPotentialOutcome₀_apply (T : Ω → Bool) (Y : Bool → Ω → ℝ)
    (YHat₀ : Ω → ℝ) (ω : Ω) : pseudoPotentialOutcome₀ T Y YHat₀ ω =
      (1 - if T ω then (1 : ℝ) else 0) * realizedOutcome T Y ω +
        (if T ω then (1 : ℝ) else 0) * YHat₀ ω := by rfl

/-- Treated-arm pseudo-potential outcome
$\widetilde Y_i(1) = T_i Y_i + (1 - T_i) \widehat Y_i(1)$. -/
def pseudoPotentialOutcome₁ (T : Ω → Bool) (Y : Bool → Ω → ℝ) (YHat₁ : Ω → ℝ) (ω : Ω) : ℝ :=
  (if T ω then (1 : ℝ) else 0) * realizedOutcome T Y ω +
    (1 - if T ω then (1 : ℝ) else 0) * YHat₁ ω

/-- Pointwise evaluation of `pseudoPotentialOutcome₁`. -/
@[simp, grind =] theorem pseudoPotentialOutcome₁_apply (T : Ω → Bool) (Y : Bool → Ω → ℝ)
    (YHat₁ : Ω → ℝ) (ω : Ω) : pseudoPotentialOutcome₁ T Y YHat₁ ω =
      (if T ω then (1 : ℝ) else 0) * realizedOutcome T Y ω +
        (1 - if T ω then (1 : ℝ) else 0) * YHat₁ ω := by rfl

/-- Arm-indexed pseudo-potential outcome $\widetilde Y_i(t)$ combining
`pseudoPotentialOutcome₀` (`t = false`) and `pseudoPotentialOutcome₁` (`t = true`). -/
def pseudoPotentialOutcome (T : Ω → Bool) (Y : Bool → Ω → ℝ) (YHat₀ YHat₁ : Ω → ℝ)
    (t : Bool) (ω : Ω) : ℝ :=
  if t then pseudoPotentialOutcome₁ T Y YHat₁ ω else pseudoPotentialOutcome₀ T Y YHat₀ ω

/-- Pointwise evaluation of `pseudoPotentialOutcome`. -/
@[simp, grind =] theorem pseudoPotentialOutcome_apply (T : Ω → Bool) (Y : Bool → Ω → ℝ)
    (YHat₀ YHat₁ : Ω → ℝ) (t : Bool) (ω : Ω) :
    pseudoPotentialOutcome T Y YHat₀ YHat₁ t ω =
      if t then pseudoPotentialOutcome₁ T Y YHat₁ ω else pseudoPotentialOutcome₀ T Y YHat₀ ω := by
  rfl

/-- On control units (`T ω = false`), `pseudoPotentialOutcome₀` equals the realized outcome. -/
theorem pseudoPotentialOutcome₀_of_eq_false {T : Ω → Bool} (Y : Bool → Ω → ℝ)
    (YHat₀ : Ω → ℝ) {ω : Ω} (hT : T ω = false) :
    pseudoPotentialOutcome₀ T Y YHat₀ ω = realizedOutcome T Y ω := by
  simp [pseudoPotentialOutcome₀_apply, hT]

/-- On treated units (`T ω = true`), `pseudoPotentialOutcome₀` equals the imputed control outcome
`YHat₀ ω`. -/
theorem pseudoPotentialOutcome₀_of_eq_true {T : Ω → Bool} (Y : Bool → Ω → ℝ)
    (YHat₀ : Ω → ℝ) {ω : Ω} (hT : T ω = true) :
    pseudoPotentialOutcome₀ T Y YHat₀ ω = YHat₀ ω := by
  simp [pseudoPotentialOutcome₀_apply, hT]

/-- On treated units (`T ω = true`), `pseudoPotentialOutcome₁` equals the realized outcome. -/
theorem pseudoPotentialOutcome₁_of_eq_true {T : Ω → Bool} (Y : Bool → Ω → ℝ)
    (YHat₁ : Ω → ℝ) {ω : Ω} (hT : T ω = true) :
    pseudoPotentialOutcome₁ T Y YHat₁ ω = realizedOutcome T Y ω := by
  simp [pseudoPotentialOutcome₁_apply, hT]

/-- On control units (`T ω = false`), `pseudoPotentialOutcome₁` equals the imputed treated outcome
`YHat₁ ω`. -/
theorem pseudoPotentialOutcome₁_of_eq_false {T : Ω → Bool} (Y : Bool → Ω → ℝ)
    (YHat₁ : Ω → ℝ) {ω : Ω} (hT : T ω = false) :
    pseudoPotentialOutcome₁ T Y YHat₁ ω = YHat₁ ω := by
  simp [pseudoPotentialOutcome₁_apply, hT]

/-- Evaluated at the observed treatment arm `T ω`, `pseudoPotentialOutcome` always equals
`realizedOutcome T Y ω`, i.e., $\widetilde Y_i(T_i) = Y_i$. -/
theorem pseudoPotentialOutcome_observed (T : Ω → Bool) (Y : Bool → Ω → ℝ)
    (YHat₀ YHat₁ : Ω → ℝ) (ω : Ω) :
    pseudoPotentialOutcome T Y YHat₀ YHat₁ (T ω) ω = realizedOutcome T Y ω := by
  cases hT : T ω <;> simp [pseudoPotentialOutcome_apply, hT]

/-- Evaluated at the counterfactual treatment arm `!(T ω)` with counterfactual imputer `YHatCf`,
`pseudoPotentialOutcome` equals `YHatCf ω`. -/
theorem pseudoPotentialOutcome_counterfactual (T : Ω → Bool) (Y : Bool → Ω → ℝ)
    (YHatCf : Ω → ℝ) (ω : Ω) :
    pseudoPotentialOutcome T Y YHatCf YHatCf (!(T ω)) ω = YHatCf ω := by
  cases hT : T ω <;> simp [pseudoPotentialOutcome_apply, hT]

/-- Under exact counterfactual imputation (`YHat₀ = Y false`), `pseudoPotentialOutcome₀` recovers
the true control potential outcome `Y false`. -/
@[simp] theorem pseudoPotentialOutcome₀_oracle (T : Ω → Bool) (Y : Bool → Ω → ℝ) :
    pseudoPotentialOutcome₀ T Y (Y false) = Y false := by
  ext ω; cases hT : T ω <;> simp [pseudoPotentialOutcome₀_apply, hT]

/-- Under exact counterfactual imputation (`YHat₁ = Y true`), `pseudoPotentialOutcome₁` recovers
the true treated potential outcome `Y true`. -/
@[simp] theorem pseudoPotentialOutcome₁_oracle (T : Ω → Bool) (Y : Bool → Ω → ℝ) :
    pseudoPotentialOutcome₁ T Y (Y true) = Y true := by
  ext ω; cases hT : T ω <;> simp [pseudoPotentialOutcome₁_apply, hT]

/-- Imputation-based cross-world correlation
$\widehat\rho_{\mathrm{imp}}(x) = \mathrm{cor}(\widetilde Y(0), \widetilde Y(1) \mid X = x)$. -/
def imputedCrossWorldCorr [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α)
    (T : Ω → Bool) (Y : Bool → Ω → ℝ) (YHat₀ YHat₁ : Ω → ℝ) (x : α) : ℝ :=
  crossWorldCorr P X (pseudoPotentialOutcome₀ T Y YHat₀) (pseudoPotentialOutcome₁ T Y YHat₁) x

/-- Pointwise evaluation of `imputedCrossWorldCorr`. -/
@[simp, grind =] theorem imputedCrossWorldCorr_apply [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α)
    (T : Ω → Bool) (Y : Bool → Ω → ℝ) (YHat₀ YHat₁ : Ω → ℝ) (x : α) :
    imputedCrossWorldCorr P X T Y YHat₀ YHat₁ x =
      crossWorldCorr P X (pseudoPotentialOutcome₀ T Y YHat₀)
        (pseudoPotentialOutcome₁ T Y YHat₁) x := by rfl

/-- Under zero imputation error (`YHat₀ = Y false` and `YHat₁ = Y true`), `imputedCrossWorldCorr`
equals the true cross-world correlation `crossWorldCorr P X (Y false) (Y true) x`. -/
theorem imputedCrossWorldCorr_oracle [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α) (T : Ω → Bool) (Y : Bool → Ω → ℝ) (x : α) :
    imputedCrossWorldCorr P X T Y (Y false) (Y true) x =
      crossWorldCorr P X (Y false) (Y true) x := by
  rw [imputedCrossWorldCorr_apply, pseudoPotentialOutcome₀_oracle, pseudoPotentialOutcome₁_oracle]

/-- Multi-imputer ensemble cross-world correlation estimator
$\widehat\rho_{\mathrm{imp}}^{\,\mathrm{ens}}(x) = \frac{1}{M}\sum_{m=1}^M
\widehat\rho_{\mathrm{imp}}^{(m)}(x)$. -/
def ensembleRhoImpute (M : ℕ) (ρImp : Fin M → α → ℝ) (x : α) : ℝ :=
  (∑ m : Fin M, ρImp m x) / (M : ℝ)

/-- Pointwise evaluation of `ensembleRhoImpute`. -/
@[simp, grind =] theorem ensembleRhoImpute_apply (M : ℕ) (ρImp : Fin M → α → ℝ) (x : α) :
    ensembleRhoImpute M ρImp x = (∑ m : Fin M, ρImp m x) / (M : ℝ) := by rfl

/-- A single-method ensemble (`M = 1`) recovers the sole component estimator. -/
theorem ensembleRhoImpute_one (ρImp : Fin 1 → α → ℝ) (x : α) :
    ensembleRhoImpute 1 ρImp x = ρImp 0 x := by
  simp [ensembleRhoImpute_apply]

/-- Convex range preservation: for `0 < M`, if every component estimator at `x` lies in `[a, b]`,
then `ensembleRhoImpute M ρImp x` also lies in `[a, b]`. -/
theorem ensembleRhoImpute_mem_Icc {M : ℕ} (hM : 0 < M) {ρImp : Fin M → α → ℝ} {x : α}
    {a b : ℝ} (hmem : ∀ m : Fin M, ρImp m x ∈ Set.Icc a b) :
    ensembleRhoImpute M ρImp x ∈ Set.Icc a b := by
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [ensembleRhoImpute_apply, Set.mem_Icc, le_div_iff₀ hM_pos, div_le_iff₀ hM_pos]
  constructor
  · calc
      a * (M : ℝ) = ∑ _m : Fin M, a := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ m : Fin M, ρImp m x := Finset.sum_le_sum fun m _ ↦ (hmem m).1
  · calc
      ∑ m : Fin M, ρImp m x ≤ ∑ _m : Fin M, b := Finset.sum_le_sum fun m _ ↦ (hmem m).2
      _ = b * (M : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end Imputation

end Papers.arxiv_2507_12581
