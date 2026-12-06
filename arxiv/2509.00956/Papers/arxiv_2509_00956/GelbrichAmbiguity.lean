module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Cescon, Andrea Martin, Giancarlo
   Ferrari-Trecate, "On the Global Optimality of Linear Policies for Sinkhorn Distributionally
   Robust Linear Quadratic Control", arXiv:2509.00956 (v1), https://arxiv.org/abs/2509.00956.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2509_00956.SinkhornGelbrich

import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Sinkhorn and Entropy-Regularized Gelbrich Ambiguity Sets

This module formalizes the Sinkhorn ambiguity set, the entropy-regularized Gelbrich covariance
sublevel set, the inclusion of the Sinkhorn ambiguity set into the Gelbrich ambiguity set, the
convexity and compactness of the positive-definite Gelbrich covariance set, and the exact minimum
feasibility radius for Sinkhorn ambiguity sets.

## Main definitions

* `Papers.«arxiv-2509.00956».sinkhornAmbiguitySet`: zero-mean probability measures absolutely
  continuous with respect to `N(0, S)` whose Sinkhorn discrepancy from `N(0, S₁)` with
  reference `N(0, S₁) × N(0, S)` is at most `ρ`.
* `Papers.«arxiv-2509.00956».gelbrichMatrixSet`: positive-definite covariance matrices `M` with
  `entropyRegGelbrich S S₁ M ε ≤ ρ`.
* `Papers.«arxiv-2509.00956».gelbrichAmbiguitySet`: zero-mean square-integrable probability
  measures whose covariance lies in `gelbrichMatrixSet S S₁ ε ρ`.
* `Papers.«arxiv-2509.00956».trueMinRadius` and
  `Papers.«arxiv-2509.00956».minSinkhornCov`: the exact minimum Sinkhorn discrepancy over
  zero-mean probability measures and the covariance of the attaining Gaussian distribution.

## Main statements

* `Papers.«arxiv-2509.00956».memLp_two_and_posDef_of_mem_sinkhornAmbiguitySet` and
  `Papers.«arxiv-2509.00956».sinkhornAmbiguitySet_subset_gelbrichAmbiguitySet`: automatic second
  moment, covariance positive definiteness, and inclusion into the Gelbrich ambiguity set.
* `Papers.«arxiv-2509.00956».trueMinRadius_le_sinkhornDiscrepancy`,
  `Papers.«arxiv-2509.00956».sinkhornDiscrepancy_minSinkhornCov`, and
  `Papers.«arxiv-2509.00956».sinkhornAmbiguitySet_nonempty_iff`: exact minimum discrepancy and
  nonemptiness characterization of the Sinkhorn ambiguity set.

## Source correspondence

* Eq. (3): `trueMinRadius`, `minSinkhornCov`,
  `trueMinRadius_le_sinkhornDiscrepancy`, `sinkhornDiscrepancy_minSinkhornCov`,
  `sinkhornAmbiguitySet_nonempty_iff`.
* Corollary 1: `sinkhornAmbiguitySet`, `gelbrichAmbiguitySet`,
  `memLp_two_and_posDef_of_mem_sinkhornAmbiguitySet`,
  `sinkhornAmbiguitySet_subset_gelbrichAmbiguitySet`.
-/

public section

namespace Papers.arxiv_2509_00956

noncomputable section

open MeasureTheory ProbabilityTheory Real Matrix Filter Topology
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

section AmbiguitySets

variable {d : ℕ}

/-- The zero-mean Sinkhorn ambiguity set around `N(0, S₁)` with reference covariance `S`,
regularization parameter `ε`, and radius `ρ`, requiring `Q ≪ N(0, S)` as in Definition 2. -/
@[expose] def sinkhornAmbiguitySet (S S₁ : Matrix (Fin d) (Fin d) ℝ) (ε ρ : ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  {Q | IsProbabilityMeasure Q ∧ Q ≪ multivariateGaussian 0 S ∧ (∫ x, x ∂Q = 0) ∧
    sinkhornDiscrepancy (multivariateGaussian 0 S₁) (multivariateGaussian 0 S) ε
      (multivariateGaussian 0 S₁) Q ≤ ENNReal.ofReal ρ}

@[simp]
theorem mem_sinkhornAmbiguitySet {S S₁ : Matrix (Fin d) (Fin d) ℝ} {ε ρ : ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))} :
    Q ∈ sinkhornAmbiguitySet S S₁ ε ρ ↔
      IsProbabilityMeasure Q ∧ Q ≪ multivariateGaussian 0 S ∧ (∫ x, x ∂Q = 0) ∧
      sinkhornDiscrepancy (multivariateGaussian 0 S₁) (multivariateGaussian 0 S) ε
        (multivariateGaussian 0 S₁) Q ≤ ENNReal.ofReal ρ :=
  Iff.rfl

/-- The positive-definite covariance matrix set `D = {M ≻ 0 : G_ε(S₁, M) ≤ ρ}`. -/
@[expose] def gelbrichMatrixSet (S S₁ : Matrix (Fin d) (Fin d) ℝ) (ε ρ : ℝ) :
    Set (Matrix (Fin d) (Fin d) ℝ) :=
  {M | M.PosDef ∧ entropyRegGelbrich S S₁ M ε ≤ ρ}

@[simp]
theorem mem_gelbrichMatrixSet {S S₁ M : Matrix (Fin d) (Fin d) ℝ} {ε ρ : ℝ} :
    M ∈ gelbrichMatrixSet S S₁ ε ρ ↔ M.PosDef ∧ entropyRegGelbrich S S₁ M ε ≤ ρ :=
  Iff.rfl

/-- The entropy-regularized Gelbrich ambiguity set of zero-mean square-integrable probability
distributions whose covariance lies in `gelbrichMatrixSet S S₁ ε ρ`. -/
@[expose] def gelbrichAmbiguitySet (S S₁ : Matrix (Fin d) (Fin d) ℝ) (ε ρ : ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  {Q | IsProbabilityMeasure Q ∧ MemLp id 2 Q ∧ (∫ x, x ∂Q = 0) ∧
    (TauCeti.covMatrix Q).PosDef ∧ entropyRegGelbrich S S₁ (TauCeti.covMatrix Q) ε ≤ ρ}

@[simp]
theorem mem_gelbrichAmbiguitySet {S S₁ : Matrix (Fin d) (Fin d) ℝ} {ε ρ : ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))} :
    Q ∈ gelbrichAmbiguitySet S S₁ ε ρ ↔
      IsProbabilityMeasure Q ∧ MemLp id 2 Q ∧ (∫ x, x ∂Q = 0) ∧
      (TauCeti.covMatrix Q).PosDef ∧ entropyRegGelbrich S S₁ (TauCeti.covMatrix Q) ε ≤ ρ :=
  Iff.rfl

/-- A centered Gaussian `N(0, M)` with `M.PosDef` belongs to `gelbrichAmbiguitySet S S₁ ε ρ`
if and only if `M ∈ gelbrichMatrixSet S S₁ ε ρ`. -/
theorem multivariateGaussian_mem_gelbrichAmbiguitySet_iff
    {S S₁ M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) (ε ρ : ℝ) :
    multivariateGaussian 0 M ∈ gelbrichAmbiguitySet S S₁ ε ρ ↔
      M ∈ gelbrichMatrixSet S S₁ ε ρ := by
  simp only [mem_gelbrichAmbiguitySet, mem_gelbrichMatrixSet,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hM.posSemidef,
    integral_id_multivariateGaussian, hM, true_and]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨inferInstance, IsGaussian.memLp_two_id, h⟩⟩

/-- A centered Gaussian `N(0, M)` with `M.PosDef` belongs to `sinkhornAmbiguitySet S S₁ ε ρ`
if and only if `M ∈ gelbrichMatrixSet S S₁ ε ρ` (when `0 ≤ ε` and `0 ≤ ρ`). -/
theorem multivariateGaussian_mem_sinkhornAmbiguitySet_iff
    {S S₁ M : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (hS₁ : S₁.PosDef) (hM : M.PosDef)
    {ε ρ : ℝ} (hε : 0 ≤ ε) (hρ : 0 ≤ ρ) :
    multivariateGaussian 0 M ∈ sinkhornAmbiguitySet S S₁ ε ρ ↔
      M ∈ gelbrichMatrixSet S S₁ ε ρ := by
  simp only [mem_sinkhornAmbiguitySet, mem_gelbrichMatrixSet,
    integral_id_multivariateGaussian, hM, true_and,
    sinkhornDiscrepancy_gaussian_eq hS hS₁ hM hε,
    ENNReal.ofReal_le_ofReal_iff hρ]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨inferInstance,
    InformationTheory.multivariateGaussian_absolutelyContinuous_multivariateGaussian 0 0 hM hS,
    h⟩⟩

end AmbiguitySets

section CorollaryOne

variable {d : ℕ}

private lemma memLp_two_snd_of_lintegral_sub_sq_lt_top
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hP2 : MemLp id 2 P)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : TauCeti.IsCoupling γ P Q)
    (hwas : ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂γ < ⊤) :
    MemLp id 2 Q := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have h1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ ^ 2) γ := by
    have hPsq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) P := by
      simpa using (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp hP2
    rw [← hγ.fst_eq, Measure.fst] at hPsq
    exact (integrable_map_measure hPsq.aestronglyMeasurable measurable_fst.aemeasurable).mp hPsq
  have h12 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1 - p.2‖ ^ 2) γ :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (.of_forall fun _ ↦ sq_nonneg _)).1 hwas.ne
  have h2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.2‖ ^ 2) γ := by
    refine Integrable.mono' ((h12.const_mul 2).add (h1.const_mul 2)) (by fun_prop)
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖p.2‖ ≤ ‖p.1 - p.2‖ + ‖p.1‖ := by
      have h := norm_sub_le p.1 (p.1 - p.2)
      rw [sub_sub_cancel] at h
      linarith
    have h0 : 0 ≤ (‖p.1 - p.2‖ - ‖p.1‖) ^ 2 := sq_nonneg _
    have hsum : (‖p.1 - p.2‖ + ‖p.1‖) ^ 2 ≤ 2 * ‖p.1 - p.2‖ ^ 2 + 2 * ‖p.1‖ ^ 2 := by
      linarith [show (‖p.1 - p.2‖ - ‖p.1‖) ^ 2 + (‖p.1 - p.2‖ + ‖p.1‖) ^ 2 =
        2 * ‖p.1 - p.2‖ ^ 2 + 2 * ‖p.1‖ ^ 2 by ring]
    have hsq : ‖p.2‖ ^ 2 ≤ (‖p.1 - p.2‖ + ‖p.1‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg p.2, norm_nonneg (p.1 - p.2), norm_nonneg p.1]) htri
    exact hsq.trans hsum
  rw [memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable]
  simp only [id_eq]
  rw [← hγ.snd_eq, Measure.snd]
  exact (integrable_map_measure (by fun_prop) measurable_snd.aemeasurable).mpr h2

private lemma posDef_covMatrix_of_ac_multivariateGaussian
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (hQ2 : MemLp id 2 Q) (hQ0 : ∫ x, x ∂Q = 0)
    (hQac : Q ≪ multivariateGaussian 0 S) :
    (TauCeti.covMatrix Q).PosDef := by
  have hQvol : Q ≪ volume :=
    hQac.trans (InformationTheory.multivariateGaussian_absolutelyContinuous_volume 0 hS)
  have hsym : (TauCeti.covMatrix Q).IsHermitian := TauCeti.isHermitian_covMatrix Q
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsym, fun x hx ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hu : u ≠ 0 :=
    fun h ↦ hx (by ext i; exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h)
  have hquad : star x ⬝ᵥ (TauCeti.covMatrix Q) *ᵥ x =
      ⟪u, (TauCeti.covMatrix Q).toEuclideanLin u⟫ := by
    simp only [u, star_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
      RCLike.inner_apply', conj_trivial, dotProduct, mulVec, mul_comm]
  rw [hquad]
  have hcov_eq : ⟪u, (TauCeti.covMatrix Q).toEuclideanLin u⟫ =
      ∫ y : EuclideanSpace ℝ (Fin d), ⟪u, y⟫ ^ 2 ∂Q := by
    let B : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ x i * x j
    have hBsym : B.IsHermitian := by
      ext i j
      simp [B, mul_comm]
    have heq := InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add hQ2 hBsym 0
    simp only [sub_zero, hQ0, inner_zero_left, map_zero, add_zero] at heq
    have hL : (∫ y : EuclideanSpace ℝ (Fin d), ⟪y, B.toEuclideanLin y⟫ ∂Q) =
        ∫ y : EuclideanSpace ℝ (Fin d), ⟪u, y⟫ ^ 2 ∂Q := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [B, u, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
        RCLike.inner_apply', conj_trivial, Matrix.of_apply, mulVec, dotProduct]
      rw [sq]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hR : (B * TauCeti.covMatrix Q).trace = ⟪u, (TauCeti.covMatrix Q).toEuclideanLin u⟫ := by
      simp only [B, u, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply',
        conj_trivial, mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [← hL, ← hR, heq]
  rw [hcov_eq]
  have hint_sq : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪u, y⟫ ^ 2) Q := by
    have h2 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) Q := by
      simpa using (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp hQ2
    refine Integrable.mono' (h2.const_mul (‖u‖ ^ 2)) (by fun_prop) (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hcs := abs_real_inner_le_norm u y
    have h1 : |⟪u, y⟫| ^ 2 ≤ (‖u‖ * ‖y‖) ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg ⟪u, y⟫, mul_nonneg (norm_nonneg u) (norm_nonneg y)]) hcs
    rw [sq_abs, mul_pow] at h1
    exact h1
  have hnn : 0 ≤ ∫ y : EuclideanSpace ℝ (Fin d), ⟪u, y⟫ ^ 2 ∂Q :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rcases hnn.eq_or_lt with hzero | hpos
  · exfalso
    have hae : (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪u, y⟫ ^ 2) =ᵐ[Q] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hzero.symm
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      LinearMap.ker (innerSL ℝ u).toLinearMap
    have hK_ne : K ≠ ⊤ := by
      intro htop
      have huK : u ∈ K := htop ▸ Submodule.mem_top
      have hu0 : ⟪u, u⟫ = 0 := huK
      rw [real_inner_self_eq_norm_sq] at hu0
      exact hu (norm_eq_zero.mp (sq_eq_zero_iff.mp hu0))
    have hvolK : volume (K : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
      Measure.addHaar_submodule volume K hK_ne
    have hQK : Q (K : Set (EuclideanSpace ℝ (Fin d))) = 0 := hQvol hvolK
    have hQKc : Q (K : Set (EuclideanSpace ℝ (Fin d)))ᶜ = 0 := by
      change Q {y : EuclideanSpace ℝ (Fin d) | y ∉ (K : Set (EuclideanSpace ℝ (Fin d)))} = 0
      rw [← ae_iff]
      filter_upwards [hae] with y hy
      exact sq_eq_zero_iff.mp hy
    have huniv : Q Set.univ = 0 := by
      have h : Q (K : Set (EuclideanSpace ℝ (Fin d))) +
          Q (K : Set (EuclideanSpace ℝ (Fin d)))ᶜ = Q Set.univ :=
        measure_add_measure_compl K.isClosed_of_finiteDimensional.measurableSet
      rw [hQK, hQKc, zero_add] at h
      exact h.symm
    simp at huniv
  · exact hpos

/-- Any zero-mean probability measure in `sinkhornAmbiguitySet S S₁ ε ρ`
automatically has finite second moment and positive-definite covariance matrix. -/
theorem memLp_two_and_posDef_of_mem_sinkhornAmbiguitySet
    {S S₁ : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {ε ρ : ℝ} {Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hQ : Q ∈ sinkhornAmbiguitySet S S₁ ε ρ) :
    MemLp id 2 Q ∧ (TauCeti.covMatrix Q).PosDef := by
  rcases hQ with ⟨hprob, hQac, hQ0, hW⟩
  have hlt : sinkhornDiscrepancy (multivariateGaussian 0 S₁) (multivariateGaussian 0 S) ε
      (multivariateGaussian 0 S₁) Q < ⊤ :=
    lt_of_le_of_lt hW ENNReal.ofReal_lt_top
  rw [sinkhornDiscrepancy_def] at hlt
  have hne : {c | ∃ γ, TauCeti.IsCoupling γ (multivariateGaussian 0 S₁) Q ∧
      c = sinkhornCost (multivariateGaussian 0 S₁) (multivariateGaussian 0 S) ε γ}.Nonempty :=
    ⟨_, ⟨(multivariateGaussian 0 S₁).prod Q,
      @TauCeti.isCoupling_prod (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
        inferInstance inferInstance (multivariateGaussian 0 S₁) Q inferInstance hprob, rfl⟩⟩
  obtain ⟨c, ⟨γ, hγ, hc_eq⟩, hcost⟩ := exists_lt_of_csInf_lt hne hlt
  rw [hc_eq, sinkhornCost_def] at hcost
  have hwas : ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂γ < ⊤ :=
    (ENNReal.add_lt_top.mp hcost).1
  have hQ2 : MemLp id 2 Q :=
    memLp_two_snd_of_lintegral_sub_sq_lt_top IsGaussian.memLp_two_id hγ hwas
  exact ⟨hQ2, posDef_covMatrix_of_ac_multivariateGaussian hS hQ2 hQ0 hQac⟩

/-- Corollary 1 (via Proposition 3): for `0 ≤ ε` and `0 ≤ ρ`, the zero-mean
Sinkhorn ambiguity set is contained in the entropy-regularized Gelbrich ambiguity set. -/
theorem sinkhornAmbiguitySet_subset_gelbrichAmbiguitySet
    {S S₁ : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (hS₁ : S₁.PosDef)
    {ε ρ : ℝ} (hε : 0 ≤ ε) (hρ : 0 ≤ ρ) :
    sinkhornAmbiguitySet S S₁ ε ρ ⊆ gelbrichAmbiguitySet S S₁ ε ρ := by
  intro Q hQ
  obtain ⟨hQ2, hQcov⟩ := memLp_two_and_posDef_of_mem_sinkhornAmbiguitySet hS hQ
  rcases hQ with ⟨hprob, _, hQ0, hW⟩
  refine ⟨hprob, hQ2, hQ0, hQcov, ?_⟩
  have hle := entropyRegGelbrich_le_sinkhornDiscrepancy hS hS₁ hε hQ2 hQ0 hQcov
  exact (ENNReal.ofReal_le_ofReal_iff hρ).mp (hle.trans hW)

end CorollaryOne

section MinimumRadius

variable {d : ℕ}

/-- The exact minimum Sinkhorn discrepancy over zero-mean probability measures for Gaussian
nominal `N(0, S₁)`, Gaussian reference `N(0, S)`, and `0 < ε`. -/
def trueMinRadius (S S₁ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) : ℝ :=
  (ε / 2) * (((S + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ * S₁).trace +
    Real.log (S + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det - d * Real.log (ε / 2))

theorem trueMinRadius_def (S S₁ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    trueMinRadius S S₁ ε =
      (ε / 2) * (((S + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ * S₁).trace +
        Real.log (S + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det - d * Real.log (ε / 2)) := by
  rw [trueMinRadius]

/-- The covariance matrix `S (S + ε/2 I)⁻¹ S₁ (S + ε/2 I)⁻¹ S + ε/2 S (S + ε/2 I)⁻¹`
of the zero-mean Gaussian distribution attaining `trueMinRadius S S₁ ε`. -/
def minSinkhornCov (S S₁ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let M := S + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
  S * M⁻¹ * S₁ * M⁻¹ * S + (ε / 2) • (S * M⁻¹)

private lemma posDef_add_half_smul {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {ε : ℝ} (hε : 0 < ε) :
    (S + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  hS.add_posSemidef (Matrix.PosSemidef.one.smul (by positivity))

private lemma mul_add_half_smul_inv_hermitian {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {ε : ℝ} (hε : 0 < ε) :
    let M := S + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
    (S * M⁻¹).IsHermitian ∧ S * M⁻¹ = M⁻¹ * S := by
  intro M
  have hM : M.PosDef := posDef_add_half_smul hS hε
  have hcomm : S * M = M * S := by
    simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
  have hMinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hMinvR : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hcomm_inv : S * M⁻¹ = M⁻¹ * S := by
    calc S * M⁻¹ = 1 * (S * M⁻¹) := (Matrix.one_mul _).symm
      _ = (M⁻¹ * M) * (S * M⁻¹) := by rw [hMinv]
      _ = M⁻¹ * (M * S) * M⁻¹ := by simp only [Matrix.mul_assoc]
      _ = M⁻¹ * (S * M) * M⁻¹ := by rw [hcomm]
      _ = M⁻¹ * S * (M * M⁻¹) := by simp only [Matrix.mul_assoc]
      _ = M⁻¹ * S := by rw [hMinvR, Matrix.mul_one]
  refine ⟨?_, hcomm_inv⟩
  rw [Matrix.IsHermitian]
  ext i j
  calc ((S * M⁻¹)ᴴ) i j
      = (S * M⁻¹) j i := by simp
    _ = (M⁻¹ * S) j i := by rw [hcomm_inv]
    _ = ∑ k, M⁻¹ j k * S k i := by simp [Matrix.mul_apply]
    _ = ∑ k, S i k * M⁻¹ k j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h1 : S k i = S i k :=
          congrArg (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X i k) hS.isHermitian.eq
        have h2 : M⁻¹ j k = M⁻¹ k j :=
          congrArg (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X k j) hM.inv.isHermitian.eq
        rw [h1, h2, mul_comm]

private lemma posDef_mul_add_half_smul_inv {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {ε : ℝ} (hε : 0 < ε) :
    (S * (S + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹).PosDef := by
  set M := S + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hM : M.PosDef := posDef_add_half_smul hS hε
  obtain ⟨hAherm, _⟩ := mul_add_half_smul_inv_hermitian hS hε
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hAherm, fun x hx ↦ ?_⟩
  set y : Fin d → ℝ := M⁻¹ *ᵥ x
  have hMinvR : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hy : y ≠ 0 := by
    intro hy0
    apply hx
    calc x = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (M * M⁻¹) *ᵥ x := by rw [hMinvR]
      _ = M *ᵥ y := (Matrix.mulVec_mulVec x M M⁻¹).symm
      _ = 0 := by simp [hy0]
  have hx_eq : x = S *ᵥ y + (ε / 2) • y := by
    calc x = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (M * M⁻¹) *ᵥ x := by rw [hMinvR]
      _ = M *ᵥ y := (Matrix.mulVec_mulVec x M M⁻¹).symm
      _ = (S + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ y := rfl
      _ = S *ᵥ y + (ε / 2) • y := by
          simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hAy : (S * M⁻¹) *ᵥ x = S *ᵥ y := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec]
  have hcross : star ((ε / 2) • y) ⬝ᵥ (S *ᵥ y) = (ε / 2) * (star y ⬝ᵥ S *ᵥ y) := by
    simp only [dotProduct, mulVec, star_trivial, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h1 : 0 ≤ star (S *ᵥ y) ⬝ᵥ (S *ᵥ y) :=
    Finset.sum_nonneg fun i _ ↦ by simp only [star_trivial]; exact mul_self_nonneg ((S *ᵥ y) i)
  have h2 : 0 < star y ⬝ᵥ S *ᵥ y := hS.dotProduct_mulVec_pos hy
  rw [hAy, hx_eq, star_add, add_dotProduct, hcross]
  have hterm : 0 < (ε / 2) * (star y ⬝ᵥ S *ᵥ y) := mul_pos (half_pos hε) h2
  linarith

/-- `minSinkhornCov S S₁ ε` is positive definite whenever `S.PosDef`, `S₁.PosDef`, `0 < ε`. -/
theorem posDef_minSinkhornCov {S S₁ : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (hS₁ : S₁.PosDef)
    {ε : ℝ} (hε : 0 < ε) :
    (minSinkhornCov S S₁ ε).PosDef := by
  set M := S + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
  set A := S * M⁻¹
  obtain ⟨hAherm, hAcomm⟩ := mul_add_half_smul_inv_hermitian hS hε
  have hA : A.PosDef := posDef_mul_add_half_smul_inv hS hε
  have hCovEq : minSinkhornCov S S₁ ε = A * S₁ * A + (ε / 2) • A := by
    simp only [minSinkhornCov, M, A]
    rw [hAcomm]
    simp only [Matrix.mul_assoc]
  have hherm : (A * S₁ * A + (ε / 2) • A).IsHermitian := by
    refine Matrix.IsHermitian.add ?_ (hAherm.smul (IsSelfAdjoint.all (ε / 2)))
    rw [Matrix.IsHermitian]
    calc (A * S₁ * A)ᴴ
        = Aᴴ * (S₁ᴴ * Aᴴ) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = A * S₁ * A := by
          rw [hAherm.eq, hS₁.isHermitian.eq]
          dsimp only [A, M]
          simp only [Matrix.mul_assoc]
  rw [hCovEq, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hherm, fun x hx ↦ ?_⟩
  have hy : A *ᵥ x ≠ 0 := by
    intro hy0
    have h0 : star x ⬝ᵥ A *ᵥ x = 0 := by simp [hy0]
    exact (hA.dotProduct_mulVec_pos hx).ne' h0
  have hASA : star x ⬝ᵥ (A * S₁ * A) *ᵥ x = star (A *ᵥ x) ⬝ᵥ S₁ *ᵥ (A *ᵥ x) := by
    have hsym : ∀ u v, A u v = A v u := fun u v ↦
      congrArg (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X v u) hAherm.eq
    calc star x ⬝ᵥ (A * S₁ * A) *ᵥ x
        = star x ⬝ᵥ (A * (S₁ * A)) *ᵥ x := by rw [Matrix.mul_assoc]
      _ = star x ⬝ᵥ (A *ᵥ ((S₁ * A) *ᵥ x)) := by rw [← Matrix.mulVec_mulVec]
      _ = (x ᵥ* A) ⬝ᵥ ((S₁ * A) *ᵥ x) := by
          rw [Matrix.dotProduct_mulVec]
          rfl
      _ = star (A *ᵥ x) ⬝ᵥ (S₁ *ᵥ (A *ᵥ x)) := by
          rw [Matrix.mulVec_mulVec]
          congr 1
          ext i
          simp only [vecMul, mulVec, dotProduct, star_trivial]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hsym j i, mul_comm]
  have h1 : 0 < star (A *ᵥ x) ⬝ᵥ S₁ *ᵥ (A *ᵥ x) := hS₁.dotProduct_mulVec_pos hy
  have h2 : 0 < star x ⬝ᵥ A *ᵥ x := hA.dotProduct_mulVec_pos hx
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, hASA]
  nlinarith [half_pos hε]

private lemma posDef_cfcSqrt {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef :=
  Matrix.isStrictlyPositive_iff_posDef.mp
    ⟨CFC.sqrt_nonneg A, hA.isStrictlyPositive.isUnit_cfcSqrt A⟩

private lemma gelbrichD_minSinkhornCov {S S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hS₁ : S₁.PosDef) {ε : ℝ} (hε : 0 < ε) :
    gelbrichD S₁ (minSinkhornCov S S₁ ε) ε =
      CFC.sqrt S₁ * (S * (S + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹) * CFC.sqrt S₁ +
        (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  set M := S + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
  set A := S * M⁻¹
  obtain ⟨hAherm, hAcomm⟩ := mul_add_half_smul_inv_hermitian hS hε
  have hA : A.PosDef := posDef_mul_add_half_smul_inv hS hε
  have hR₁ : (CFC.sqrt S₁).PosDef := posDef_cfcSqrt hS₁
  have hstarR₁ : star (CFC.sqrt S₁) = CFC.sqrt S₁ := hR₁.isHermitian.eq
  have hR₁sq : CFC.sqrt S₁ * CFC.sqrt S₁ = S₁ := CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg
  have hCovEq : minSinkhornCov S S₁ ε = A * S₁ * A + (ε / 2) • A := by
    simp only [minSinkhornCov, M, A]
    rw [hAcomm]
    simp only [Matrix.mul_assoc]
  set B : Matrix (Fin d) (Fin d) ℝ :=
    CFC.sqrt S₁ * A * CFC.sqrt S₁ + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hB : B.PosDef := by
    have h1 : (CFC.sqrt S₁ * A * CFC.sqrt S₁).PosDef := by
      simpa only [hstarR₁] using (Matrix.IsUnit.posDef_star_left_conjugate_iff hR₁.isUnit).mpr hA
    exact h1.add_posSemidef (Matrix.PosSemidef.one.smul (by positivity))
  have hBsq : B * B = CFC.sqrt S₁ * minSinkhornCov S S₁ ε * CFC.sqrt S₁ +
      (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [hCovEq]
    have h4 : (ε / 4) * (ε / 4) = ε ^ 2 / 16 := by ring
    have h2 : (ε / 4) + (ε / 4) = ε / 2 := by ring
    calc B * B
        = (CFC.sqrt S₁ * A * CFC.sqrt S₁) * (CFC.sqrt S₁ * A * CFC.sqrt S₁) +
            ((ε / 4) • (CFC.sqrt S₁ * A * CFC.sqrt S₁) +
              (ε / 4) • (CFC.sqrt S₁ * A * CFC.sqrt S₁)) +
            (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
          simp only [B, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, add_assoc]
          rw [smul_add, smul_smul, h4]
      _ = (CFC.sqrt S₁ * A * CFC.sqrt S₁) * (CFC.sqrt S₁ * A * CFC.sqrt S₁) +
            (ε / 2) • (CFC.sqrt S₁ * A * CFC.sqrt S₁) +
            (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
          rw [← add_smul, h2]
      _ = CFC.sqrt S₁ * (A * S₁ * A) * CFC.sqrt S₁ +
            CFC.sqrt S₁ * ((ε / 2) • A) * CFC.sqrt S₁ +
            (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
          congr 2
          · calc (CFC.sqrt S₁ * A * CFC.sqrt S₁) * (CFC.sqrt S₁ * A * CFC.sqrt S₁)
                = CFC.sqrt S₁ * A * (CFC.sqrt S₁ * CFC.sqrt S₁) * A * CFC.sqrt S₁ := by
                  simp only [Matrix.mul_assoc]
              _ = CFC.sqrt S₁ * (A * S₁ * A) * CFC.sqrt S₁ := by
                  rw [hR₁sq]
                  simp only [Matrix.mul_assoc]
          · simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = CFC.sqrt S₁ * (A * S₁ * A + (ε / 2) • A) * CFC.sqrt S₁ +
            (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
          simp only [Matrix.mul_add, Matrix.add_mul]
  rw [gelbrichD_def, ← hBsq]
  exact CFC.sqrt_mul_self B hB.posSemidef.nonneg

/-- `entropyRegGelbrich S S₁ (minSinkhornCov S S₁ ε) ε = trueMinRadius S S₁ ε`. -/
theorem entropyRegGelbrich_minSinkhornCov {S S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hS₁ : S₁.PosDef) {ε : ℝ} (hε : 0 < ε) :
    entropyRegGelbrich S S₁ (minSinkhornCov S S₁ ε) ε = trueMinRadius S S₁ ε := by
  set M := S + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
  set A := S * M⁻¹
  obtain ⟨hAherm, hAcomm⟩ := mul_add_half_smul_inv_hermitian hS hε
  have hM : M.PosDef := posDef_add_half_smul hS hε
  have hA : A.PosDef := posDef_mul_add_half_smul_inv hS hε
  have hR₁ : (CFC.sqrt S₁).PosDef := posDef_cfcSqrt hS₁
  have hstarR₁ : star (CFC.sqrt S₁) = CFC.sqrt S₁ := hR₁.isHermitian.eq
  have hR₁sq : CFC.sqrt S₁ * CFC.sqrt S₁ = S₁ := CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg
  have hCovEq : minSinkhornCov S S₁ ε = A * S₁ * A + (ε / 2) • A := by
    simp only [minSinkhornCov, M, A]
    rw [hAcomm]
    simp only [Matrix.mul_assoc]
  set B : Matrix (Fin d) (Fin d) ℝ :=
    CFC.sqrt S₁ * A * CFC.sqrt S₁ + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hB : B.PosDef := by
    have h1 : (CFC.sqrt S₁ * A * CFC.sqrt S₁).PosDef := by
      simpa only [hstarR₁] using (Matrix.IsUnit.posDef_star_left_conjugate_iff hR₁.isUnit).mpr hA
    exact h1.add_posSemidef (Matrix.PosSemidef.one.smul (by positivity))
  have hD : gelbrichD S₁ (minSinkhornCov S S₁ ε) ε = B := gelbrichD_minSinkhornCov hS hS₁ hε
  have hMinvR : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hSinvA : S⁻¹ * A = M⁻¹ := by
    rw [show A = S * M⁻¹ from rfl, ← Matrix.mul_assoc, hSinvS, Matrix.one_mul]
  have hAadd : A + (ε / 2) • M⁻¹ = 1 := by
    calc A + (ε / 2) • M⁻¹
        = S * M⁻¹ + ((ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) * M⁻¹ := by
          simp only [A, Matrix.smul_mul, Matrix.one_mul]
      _ = M * M⁻¹ := by rw [← Matrix.add_mul]
      _ = 1 := hMinvR
  have htr : S₁.trace + (minSinkhornCov S S₁ ε).trace - 2 * B.trace +
      (ε / 2) * (S⁻¹ * minSinkhornCov S S₁ ε).trace =
      (ε / 2) * (M⁻¹ * S₁).trace := by
    have htrB : B.trace = (S₁ * A).trace + (ε / 4) * d := by
      simp only [B, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
        Fintype.card_fin]
      rw [Matrix.trace_mul_comm (CFC.sqrt S₁ * A) (CFC.sqrt S₁), ← Matrix.mul_assoc, hR₁sq]
    have htr1 : (minSinkhornCov S S₁ ε).trace = (A * (S₁ * A)).trace + (ε / 2) * A.trace := by
      rw [hCovEq, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
    have htr2 : (S⁻¹ * minSinkhornCov S S₁ ε).trace =
        (M⁻¹ * (S₁ * A)).trace + (ε / 2) * M⁻¹.trace := by
      rw [hCovEq, Matrix.mul_add, Matrix.mul_smul]
      have ht1 : S⁻¹ * (A * S₁ * A) = M⁻¹ * (S₁ * A) := by
        calc S⁻¹ * (A * S₁ * A) = (S⁻¹ * A) * (S₁ * A) := by simp only [Matrix.mul_assoc]
          _ = M⁻¹ * (S₁ * A) := by rw [hSinvA]
      have ht2 : S⁻¹ * A = M⁻¹ := hSinvA
      rw [ht1, ht2, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    have hcomb1 : (A * (S₁ * A)).trace + (ε / 2) * (M⁻¹ * (S₁ * A)).trace = (S₁ * A).trace := by
      calc (A * (S₁ * A)).trace + (ε / 2) * (M⁻¹ * (S₁ * A)).trace
          = ((A + (ε / 2) • M⁻¹) * (S₁ * A)).trace := by
            rw [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
        _ = (S₁ * A).trace := by rw [hAadd, Matrix.one_mul]
    have hcomb2 : (ε / 2) * A.trace + (ε / 2) * ((ε / 2) * M⁻¹.trace) = (ε / 2) * d := by
      calc (ε / 2) * A.trace + (ε / 2) * ((ε / 2) * M⁻¹.trace)
          = (ε / 2) * (A + (ε / 2) • M⁻¹).trace := by
            rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; ring
        _ = (ε / 2) * d := by rw [hAadd, Matrix.trace_one, Fintype.card_fin]
    have hcomb3 : S₁.trace - (S₁ * A).trace = (ε / 2) * (M⁻¹ * S₁).trace := by
      calc S₁.trace - (S₁ * A).trace
          = (S₁ * (1 - A)).trace := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
        _ = (S₁ * ((ε / 2) • M⁻¹)).trace := by
            have h1A : 1 - A = (ε / 2) • M⁻¹ := by
              rw [← hAadd]
              abel
            rw [h1A]
        _ = (ε / 2) * (M⁻¹ * S₁).trace := by
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]
    rw [htr1, htr2, htrB]
    linear_combination hcomb1 + hcomb2 + hcomb3
  have hdet_eq : (S.det / (minSinkhornCov S S₁ ε).det) *
      ((2 / ε) ^ d * (B + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det) =
      M.det * (2 / ε) ^ d := by
    have hK : B + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ) =
        CFC.sqrt S₁ * A * CFC.sqrt S₁ + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      simp only [B, add_assoc, ← add_smul, show ε / 4 + ε / 4 = ε / 2 by ring]
    have hR₁inv : (CFC.sqrt S₁)⁻¹ * CFC.sqrt S₁ = 1 :=
      Matrix.nonsing_inv_mul (CFC.sqrt S₁) (isUnit_iff_ne_zero.mpr hR₁.det_pos.ne')
    have hconj : (CFC.sqrt S₁)⁻¹ * (B + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)) * CFC.sqrt S₁ =
        A * S₁ + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [hK]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, ← Matrix.mul_assoc, hR₁inv, Matrix.one_mul]
      rw [Matrix.mul_assoc A (CFC.sqrt S₁) (CFC.sqrt S₁), hR₁sq]
    have hdet1 : (B + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det =
        (A * S₁ + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det := by
      have h := congrArg Matrix.det hconj
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at h
      have hne : (CFC.sqrt S₁).det ≠ 0 := hR₁.det_pos.ne'
      calc (B + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det
          = (CFC.sqrt S₁).det⁻¹ * (B + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det *
              (CFC.sqrt S₁).det := by field_simp
        _ = (A * S₁ + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det := h
    have hdet2 : (minSinkhornCov S S₁ ε).det =
        (A * S₁ + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det * A.det := by
      have hfac : minSinkhornCov S S₁ ε =
          (A * S₁ + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) * A := by
        rw [hCovEq, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
      rw [hfac, Matrix.det_mul]
    have hdetA : A.det = S.det * M.det⁻¹ := by
      rw [show A = S * M⁻¹ from rfl, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have h1 : (A * S₁ + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det ≠ 0 := by
      rw [← hdet1]
      exact (hB.add_posSemidef (Matrix.PosSemidef.one.smul (by positivity))).det_pos.ne'
    have h2 : S.det ≠ 0 := hS.det_pos.ne'
    have h3 : M.det ≠ 0 := hM.det_pos.ne'
    rw [hdet1, hdet2, hdetA]
    field_simp
  have hCovPos := posDef_minSinkhornCov hS hS₁ hε
  rw [entropyRegGelbrich_def, hD]
  have hlog : Real.log (S.det / (minSinkhornCov S S₁ ε).det) +
      Real.log ((2 / ε) ^ d * (B + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det) =
      Real.log M.det - d * Real.log (ε / 2) := by
    have hpos1 : 0 < S.det / (minSinkhornCov S S₁ ε).det :=
      div_pos hS.det_pos hCovPos.det_pos
    have hpos2 : 0 < (2 / ε) ^ d * (B + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det :=
      mul_pos (pow_pos (div_pos two_pos hε) d)
        (hB.add_posSemidef (Matrix.PosSemidef.one.smul (by positivity))).det_pos
    rw [← Real.log_mul hpos1.ne' hpos2.ne', hdet_eq,
      Real.log_mul hM.det_pos.ne' (pow_pos (div_pos two_pos hε) d).ne',
      Real.log_pow, show (2 / ε) = (ε / 2)⁻¹ by ring, Real.log_inv]
    ring
  calc S₁.trace + (minSinkhornCov S S₁ ε).trace - 2 * B.trace +
        (ε / 2) * (S⁻¹ * minSinkhornCov S S₁ ε).trace +
        (ε / 2) * Real.log (S.det / (minSinkhornCov S S₁ ε).det) +
        (ε / 2) * Real.log ((2 / ε) ^ d * (B + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det)
      = (S₁.trace + (minSinkhornCov S S₁ ε).trace - 2 * B.trace +
          (ε / 2) * (S⁻¹ * minSinkhornCov S S₁ ε).trace) +
          (ε / 2) * (Real.log (S.det / (minSinkhornCov S S₁ ε).det) +
            Real.log ((2 / ε) ^ d * (B + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det)) := by
        ring
    _ = (ε / 2) * (M⁻¹ * S₁).trace + (ε / 2) * (Real.log M.det - d * Real.log (ε / 2)) := by
        rw [htr, hlog]
    _ = trueMinRadius S S₁ ε := by
        rw [trueMinRadius_def]
        ring

/-- Exact Sinkhorn discrepancy at the attaining Gaussian `N(0, minSinkhornCov S S₁ ε)`. -/
theorem sinkhornDiscrepancy_minSinkhornCov {S S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hS₁ : S₁.PosDef) {ε : ℝ} (hε : 0 < ε) :
    sinkhornDiscrepancy (multivariateGaussian 0 S₁) (multivariateGaussian 0 S) ε
      (multivariateGaussian 0 S₁) (multivariateGaussian 0 (minSinkhornCov S S₁ ε)) =
      ENNReal.ofReal (trueMinRadius S S₁ ε) := by
  rw [sinkhornDiscrepancy_gaussian_eq hS hS₁ (posDef_minSinkhornCov hS hS₁ hε) hε.le,
    entropyRegGelbrich_minSinkhornCov hS hS₁ hε]

@[simp]
theorem trueMinRadius_zero (S S₁ : Matrix (Fin d) (Fin d) ℝ) :
    trueMinRadius S S₁ 0 = 0 := by
  simp [trueMinRadius]

/-- `trueMinRadius S S₁ ε` is nonnegative for `0 ≤ ε`. -/
theorem trueMinRadius_nonneg {S S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hS₁ : S₁.PosDef) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ trueMinRadius S S₁ ε := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp
  · rw [← entropyRegGelbrich_minSinkhornCov hS hS₁ hε_pos]
    exact entropyRegGelbrich_nonneg hS hS₁ (posDef_minSinkhornCov hS hS₁ hε_pos) hε_pos.le

/-- `trueMinRadius S S₁ ε` lower-bounds `sinkhornDiscrepancy` for every measure `Q`. -/
theorem trueMinRadius_le_sinkhornDiscrepancy {S S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hS₁ : S₁.PosDef) {ε : ℝ} (hε : 0 < ε)
    (Q : Measure (EuclideanSpace ℝ (Fin d))) :
    ENNReal.ofReal (trueMinRadius S S₁ ε) ≤
      sinkhornDiscrepancy (multivariateGaussian 0 S₁) (multivariateGaussian 0 S) ε
        (multivariateGaussian 0 S₁) Q := by
  refine le_sinkhornDiscrepancy fun γ hγ ↦ ?_
  by_cases htop : sinkhornCost (multivariateGaussian 0 S₁) (multivariateGaussian 0 S) ε γ = ⊤
  · rw [htop]
    exact le_top
  have hcost : sinkhornCost (multivariateGaussian 0 S₁) (multivariateGaussian 0 S) ε γ < ⊤ :=
    lt_top_iff_ne_top.mpr htop
  set e := (EuclideanSpace.sumEquivProd :
    EuclideanSpace ℝ (Fin d ⊕ Fin d) ≃L[ℝ]
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
  set eMeas : EuclideanSpace ℝ (Fin d ⊕ Fin d) ≃ᵐ
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    e.toHomeomorph.toMeasurableEquiv
  set M := S + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
  set covStar := minSinkhornCov S S₁ ε
  have hM : M.PosDef := posDef_add_half_smul hS hε
  have hcovStar : covStar.PosDef := posDef_minSinkhornCov hS hS₁ hε
  obtain ⟨hAherm, hAcomm⟩ := mul_add_half_smul_inv_hermitian hS hε
  set A := S * M⁻¹
  have hA : A.PosDef := posDef_mul_add_half_smul_inv hS hε
  have hR₁ : (CFC.sqrt S₁).PosDef := posDef_cfcSqrt hS₁
  have hR₁inv : (CFC.sqrt S₁)⁻¹ * CFC.sqrt S₁ = 1 :=
    Matrix.nonsing_inv_mul (CFC.sqrt S₁) (isUnit_iff_ne_zero.mpr hR₁.det_pos.ne')
  have hR₁invR : CFC.sqrt S₁ * (CFC.sqrt S₁)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (CFC.sqrt S₁) (isUnit_iff_ne_zero.mpr hR₁.det_pos.ne')
  have hX : gelbrichX S₁ covStar ε = A := by
    rw [gelbrichX_def, gelbrichD_minSinkhornCov hS hS₁ hε, add_sub_cancel_right]
    simp only [A, ← Matrix.mul_assoc, hR₁inv, Matrix.one_mul]
    rw [Matrix.mul_assoc _ (CFC.sqrt S₁) _, hR₁invR, Matrix.mul_one]
  have hMinvR : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hAinv : A⁻¹ = 1 + (ε / 2) • S⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc A * (1 + (ε / 2) • S⁻¹)
        = A * 1 + (ε / 2) • (A * S⁻¹) := by
          simp only [Matrix.mul_add, Matrix.mul_smul]
      _ = S * M⁻¹ + (ε / 2) • (M⁻¹ * S * S⁻¹) := by
          rw [Matrix.mul_one]
          nth_rw 2 [hAcomm]
      _ = S * M⁻¹ + ((ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) * M⁻¹ := by
          rw [Matrix.mul_assoc M⁻¹ S S⁻¹, Matrix.mul_nonsing_inv S
            (isUnit_iff_ne_zero.mpr hS.det_pos.ne'), Matrix.mul_one, Matrix.smul_mul,
            Matrix.one_mul]
      _ = M * M⁻¹ := by rw [← Matrix.add_mul]
      _ = 1 := hMinvR
  have hB₂zero : S⁻¹ + (2 / ε) • (1 : Matrix (Fin d) (Fin d) ℝ) -
      (2 / ε) • (gelbrichX S₁ covStar ε)⁻¹ = 0 := by
    rw [hX, hAinv, smul_add, smul_smul, show (2 / ε) * (ε / 2) = 1 by field_simp, one_smul]
    abel
  set Γ₀ := Matrix.fromBlocks S₁ (S₁ * gelbrichX S₁ covStar ε) (gelbrichX S₁ covStar ε * S₁) covStar
  set Γp := Matrix.fromBlocks S₁ (0 : Matrix (Fin d) (Fin d) ℝ) 0 S
  let _ : Invertible S₁ := hS₁.isUnit.invertible
  have hΓ₀ : Γ₀.PosDef := by
    have hherm : (gelbrichX S₁ covStar ε * S₁) = (S₁ * gelbrichX S₁ covStar ε)ᴴ := by
      rw [Matrix.conjTranspose_mul, hS₁.isHermitian.eq, hX, hAherm.eq]
    have hsub : covStar - (S₁ * gelbrichX S₁ covStar ε)ᴴ * S₁⁻¹ * (S₁ * gelbrichX S₁ covStar ε) =
        (ε / 2) • A := by
      have hS₁invR : S₁ * S₁⁻¹ = 1 :=
        Matrix.mul_nonsing_inv S₁ (isUnit_iff_ne_zero.mpr hS₁.det_pos.ne')
      rw [← hherm, hX]
      calc covStar - A * S₁ * S₁⁻¹ * (S₁ * A)
          = (A * S₁ * A + (ε / 2) • A) - A * (S₁ * S₁⁻¹) * (S₁ * A) := by
            simp only [covStar, minSinkhornCov, M, A, hAcomm, Matrix.mul_assoc]
        _ = (A * S₁ * A + (ε / 2) • A) - A * S₁ * A := by
            rw [hS₁invR, Matrix.mul_one, Matrix.mul_assoc]
        _ = (ε / 2) • A := by abel
    have hpsd : Γ₀.PosSemidef := by
      dsimp only [Γ₀]
      rw [hherm, Matrix.PosDef.fromBlocks₁₁ _ _ hS₁, hsub]
      exact (hA.smul (by positivity)).posSemidef
    refine hpsd.posDef_iff_det_ne_zero.mpr ?_
    let U : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
      Matrix.fromBlocks 1 0 (-A) 1
    have hUdet : U.det = 1 := by
      simp [U]
    have hprod : U * Γ₀ = Matrix.fromBlocks S₁ (S₁ * A) 0 ((ε / 2) • A) := by
      dsimp only [U, Γ₀]
      rw [Matrix.fromBlocks_multiply]
      congr 1
      · simp
      · simp [hX]
      · simp only [Matrix.neg_mul, Matrix.one_mul, hX]
        abel
      · simp only [Matrix.neg_mul, Matrix.one_mul, hX]
        have h1 : covStar = A * S₁ * A + (ε / 2) • A := by
          simp only [covStar, minSinkhornCov, M, A, hAcomm, Matrix.mul_assoc]
        rw [h1]
        simp only [Matrix.mul_assoc]
        abel
    have hdet_eq : U.det * Γ₀.det = (Matrix.fromBlocks S₁ (S₁ * A) 0 ((ε / 2) • A)).det := by
      rw [← Matrix.det_mul, hprod]
    rw [hUdet, one_mul, Matrix.det_fromBlocks_zero₂₁] at hdet_eq
    rw [hdet_eq]
    exact mul_ne_zero hS₁.det_pos.ne' (hA.smul (by positivity)).det_pos.ne'
  have hΓp : Γp.PosDef := by
    have hpsd : Γp.PosSemidef := by
      have h0 : (0 : Matrix (Fin d) (Fin d) ℝ) = (0 : Matrix (Fin d) (Fin d) ℝ)ᴴ :=
        Matrix.conjTranspose_zero.symm
      dsimp only [Γp]
      nth_rw 2 [h0]
      rw [Matrix.PosDef.fromBlocks₁₁ _ _ hS₁]
      simpa using hS.posSemidef
    refine hpsd.posDef_iff_det_ne_zero.mpr ?_
    dsimp only [Γp]
    rw [Matrix.det_fromBlocks_zero₁₂]
    exact mul_ne_zero hS₁.det_pos.ne' hS.det_pos.ne'
  set G₀ := multivariateGaussian 0 Γ₀
  set Gp := multivariateGaussian 0 Γp
  set γt := γ.map eMeas.symm
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have : IsProbabilityMeasure γt :=
    ⟨by rw [Measure.map_apply eMeas.symm.measurable MeasurableSet.univ]; simp⟩
  have hγ_eq : γ = γt.map eMeas := by
    rw [Measure.map_map eMeas.measurable eMeas.symm.measurable]
    simp
  have hγ₀_eq : optimalSinkhornCoupling S₁ covStar ε = G₀.map eMeas := by
    rw [optimalSinkhornCoupling_def]
    rfl
  have hprod_eq : (multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S) = Gp.map eMeas := by
    let P₁ : Matrix (Fin d) (Fin d ⊕ Fin d) ℝ :=
      Matrix.of fun i j ↦ Sum.elim (fun k ↦ if i = k then 1 else 0) (fun _ ↦ 0) j
    let P₂ : Matrix (Fin d) (Fin d ⊕ Fin d) ℝ :=
      Matrix.of fun i j ↦ Sum.elim (fun _ ↦ 0) (fun k ↦ if i = k then 1 else 0) j
    have hind : IndepFun
        (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ (EuclideanSpace.sumEquivProd z).1)
        (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ (EuclideanSpace.sumEquivProd z).2) Gp :=
      (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff 0 hΓp.posSemidef).2 rfl
    have heq1 : (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ (EuclideanSpace.sumEquivProd z).1) =
        fun z ↦ P₁.toEuclideanLin z + 0 := by
      ext z i
      simp [P₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type]
    have hcov1 : P₁ * Γp * P₁ᵀ = S₁ := by
      ext i j
      simp [P₁, Γp, Matrix.mul_apply, Fintype.sum_sum_type, Function.swap]
    have h1 : HasLaw
        (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ (EuclideanSpace.sumEquivProd z).1)
        (multivariateGaussian 0 S₁) Gp := by
      refine ⟨by fun_prop, ?_⟩
      rw [heq1]
      simpa [hcov1] using TauCeti.Probability.map_affine_multivariateGaussian 0
        hΓp.posSemidef P₁ 0
    have heq2 : (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ (EuclideanSpace.sumEquivProd z).2) =
        fun z ↦ P₂.toEuclideanLin z + 0 := by
      ext z i
      simp [P₂, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type]
    have hcov2 : P₂ * Γp * P₂ᵀ = S := by
      ext i j
      simp [P₂, Γp, Matrix.mul_apply, Fintype.sum_sum_type, Function.swap]
    have h2 : HasLaw
        (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ (EuclideanSpace.sumEquivProd z).2)
        (multivariateGaussian 0 S) Gp := by
      refine ⟨by fun_prop, ?_⟩
      rw [heq2]
      simpa [hcov2] using TauCeti.Probability.map_affine_multivariateGaussian 0
        hΓp.posSemidef P₂ 0
    exact (hind.hasLaw_prod h1 h2).map_eq.symm
  have hkl_equiv : ∀ μ ν : Measure (EuclideanSpace ℝ (Fin d ⊕ Fin d)),
      [IsFiniteMeasure μ] → [IsFiniteMeasure ν] →
      InformationTheory.klDiv (μ.map eMeas) (ν.map eMeas) = InformationTheory.klDiv μ ν := by
    intro μ ν _ _
    refine le_antisymm (InformationTheory.klDiv_map_le μ ν eMeas.measurable) ?_
    simpa [Measure.map_map eMeas.symm.measurable eMeas.measurable] using
      InformationTheory.klDiv_map_le (μ.map eMeas) (ν.map eMeas) eMeas.symm.measurable
  have hkl_p : InformationTheory.klDiv γ ((multivariateGaussian 0 S₁).prod
      (multivariateGaussian 0 S)) = InformationTheory.klDiv γt Gp := by
    rw [hγ_eq, hprod_eq]
    exact hkl_equiv γt Gp
  set f : EuclideanSpace ℝ (Fin d ⊕ Fin d) → ℝ := fun z ↦ ‖(e z).1 - (e z).2‖ ^ 2 / ε
  have hf_nn : ∀ z, 0 ≤ f z := fun z ↦ by positivity
  have hwas : (∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂γ) =
      ENNReal.ofReal ε * ∫⁻ z, ENNReal.ofReal (f z) ∂γt := by
    rw [hγ_eq, lintegral_map (by fun_prop) eMeas.measurable, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun z ↦ ?_
    change ENNReal.ofReal (‖(e z).1 - (e z).2‖ ^ 2) =
      ENNReal.ofReal ε * ENNReal.ofReal (‖(e z).1 - (e z).2‖ ^ 2 / ε)
    rw [← ENNReal.ofReal_mul hε.le, mul_div_cancel₀ _ hε.ne']
  have hmin_nn := trueMinRadius_nonneg hS hS₁ hε.le
  have hG_eq : ENNReal.ofReal (trueMinRadius S S₁ ε) =
      ENNReal.ofReal ε * ENNReal.ofReal (trueMinRadius S S₁ ε / ε) := by
    rw [← ENNReal.ofReal_mul hε.le, mul_div_cancel₀ _ hε.ne']
  rw [sinkhornCost_def] at hcost
  have hkl_lt : InformationTheory.klDiv γt Gp < ⊤ := by
    rw [← hkl_p]
    have hmul_lt := (ENNReal.add_lt_top.mp hcost).2
    by_contra hnt
    rw [not_lt_top_iff] at hnt
    rw [hnt, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hε).ne'] at hmul_lt
    exact (lt_irrefl ⊤) hmul_lt
  have hγGp : γt ≪ Gp := by
    by_contra hnac
    rw [InformationTheory.klDiv_of_not_ac hnac] at hkl_lt
    exact (lt_irrefl ⊤) hkl_lt
  have hγG₀ : γt ≪ G₀ := hγGp.trans
    (InformationTheory.multivariateGaussian_absolutelyContinuous_multivariateGaussian 0 0 hΓp hΓ₀)
  set B₁ : Matrix (Fin d) (Fin d) ℝ := 1 - gelbrichX S₁ covStar ε
  set cdet : ℝ := 2⁻¹ * (Real.log (S.det / covStar.det) +
    Real.log ((2 / ε) ^ d *
      (gelbrichD S₁ covStar ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det))
  set g : EuclideanSpace ℝ (Fin d ⊕ Fin d) → ℝ :=
    fun z ↦ cdet + ε⁻¹ * ⟪(e z).1, B₁.toEuclideanLin (e z).1⟫
  have h1 : γt.map (fun z ↦ (e z).1) = multivariateGaussian 0 S₁ := by
    have hm1 : (fun z ↦ (e z).1) = Prod.fst ∘ eMeas := rfl
    rw [hm1, ← Measure.map_map measurable_fst eMeas.measurable, ← hγ_eq, ← Measure.fst, hγ.fst_eq]
  have hm₁ : AEMeasurable (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ (e z).1) γt :=
    e.continuous.fst.aemeasurable
  have hint1 : Integrable (fun z ↦ ⟪(e z).1, B₁.toEuclideanLin (e z).1⟫) γt := by
    have hi : Integrable
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x - 0, B₁.toEuclideanLin (x - 0)⟫)
        (multivariateGaussian 0 S₁) :=
      InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
        IsGaussian.memLp_two_id B₁ 0
    simp only [sub_zero] at hi
    rw [← h1] at hi
    exact (integrable_map_measure hi.aestronglyMeasurable hm₁).mp hi
  have hg_int : Integrable g γt := (integrable_const cdet).add (hint1.const_mul _)
  have hB₁sym : B₁.IsHermitian := by
    rw [show B₁ = 1 - gelbrichX S₁ covStar ε from rfl, hX]
    exact Matrix.isHermitian_one.sub hAherm
  have heq1 : ∫ z, ⟪(e z).1, B₁.toEuclideanLin (e z).1⟫ ∂γt = (B₁ * S₁).trace := by
    have hmap : ∫ z, ⟪(e z).1, B₁.toEuclideanLin (e z).1⟫ ∂γt =
        ∫ x, ⟪x - 0, B₁.toEuclideanLin (x - 0)⟫ ∂(multivariateGaussian 0 S₁) := by
      rw [← h1, integral_map hm₁ (by fun_prop)]
      simp
    rw [hmap, InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
      IsGaussian.memLp_two_id hB₁sym 0, integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hS₁.posSemidef]
    simp
  have hg_eq : ∫ z, g z ∂γt = trueMinRadius S S₁ ε / ε := by
    have hint1' : Integrable (fun z ↦ ε⁻¹ * ⟪(e z).1, B₁.toEuclideanLin (e z).1⟫) γt :=
      hint1.const_mul _
    dsimp only [g]
    rw [integral_add (integrable_const cdet) hint1', integral_const, probReal_univ, one_smul,
      integral_const_mul, heq1]
    have htrB₁ : (B₁ * S₁).trace = (ε / 2) * (M⁻¹ * S₁).trace := by
      have h1A : B₁ = (ε / 2) • M⁻¹ := by
        rw [show B₁ = 1 - gelbrichX S₁ covStar ε from rfl, hX]
        have hadd : A + (ε / 2) • M⁻¹ = 1 := by
          calc A + (ε / 2) • M⁻¹
              = S * M⁻¹ + ((ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) * M⁻¹ := by
                simp only [A, Matrix.smul_mul, Matrix.one_mul]
            _ = M * M⁻¹ := by rw [← Matrix.add_mul]
            _ = 1 := hMinvR
        rw [← hadd]
        abel
      rw [h1A, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hB := gelbrichD_minSinkhornCov hS hS₁ hε
    have hdet_eq : (S.det / covStar.det) *
        ((2 / ε) ^ d * (gelbrichD S₁ covStar ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det) =
        M.det * (2 / ε) ^ d := by
      rw [hB]
      have hK : (CFC.sqrt S₁ * A * CFC.sqrt S₁ + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)) +
          (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ) =
          CFC.sqrt S₁ * A * CFC.sqrt S₁ + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        simp only [add_assoc, ← add_smul, show ε / 4 + ε / 4 = ε / 2 by ring]
      have hconj : (CFC.sqrt S₁)⁻¹ * (CFC.sqrt S₁ * A * CFC.sqrt S₁ +
          (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) * CFC.sqrt S₁ =
          A * S₁ + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        calc (CFC.sqrt S₁)⁻¹ * (CFC.sqrt S₁ * A * CFC.sqrt S₁ +
              (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) * CFC.sqrt S₁
            = ((CFC.sqrt S₁)⁻¹ * CFC.sqrt S₁) * A * (CFC.sqrt S₁ * CFC.sqrt S₁) +
                (ε / 2) • ((CFC.sqrt S₁)⁻¹ * CFC.sqrt S₁) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_one, Matrix.mul_assoc]
          _ = A * S₁ + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
              have hR₁sq : CFC.sqrt S₁ * CFC.sqrt S₁ = S₁ :=
                CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg
              rw [hR₁inv, Matrix.one_mul, hR₁sq]
      have hdet1 : (CFC.sqrt S₁ * A * CFC.sqrt S₁ + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ) +
          (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det =
          (A * S₁ + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det := by
        rw [hK]
        have h := congrArg Matrix.det hconj
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at h
        have hne : (CFC.sqrt S₁).det ≠ 0 := hR₁.det_pos.ne'
        calc (CFC.sqrt S₁ * A * CFC.sqrt S₁ + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det
            = (CFC.sqrt S₁).det⁻¹ * (CFC.sqrt S₁ * A * CFC.sqrt S₁ +
                (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det * (CFC.sqrt S₁).det := by
              field_simp
          _ = (A * S₁ + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det := h
      have hdet2 : covStar.det =
          (A * S₁ + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det * A.det := by
        have hCovEq : covStar = A * S₁ * A + (ε / 2) • A := by
          simp only [covStar, minSinkhornCov, M, A, hAcomm, Matrix.mul_assoc]
        have hfac : covStar = (A * S₁ + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) * A := by
          rw [hCovEq, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
        rw [hfac, Matrix.det_mul]
      have hdetA : A.det = S.det * M.det⁻¹ := by
        rw [show A = S * M⁻¹ from rfl, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      have hstarR₁ : star (CFC.sqrt S₁) = CFC.sqrt S₁ := hR₁.isHermitian.eq
      have h1' : (A * S₁ + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det ≠ 0 := by
        rw [← hdet1, hK]
        have hpos : (CFC.sqrt S₁ * A * CFC.sqrt S₁ +
            (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
          have h1'' : (CFC.sqrt S₁ * A * CFC.sqrt S₁).PosDef := by
            nth_rw 1 [← hstarR₁]
            exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hR₁.isUnit).mpr hA
          exact h1''.add_posSemidef (Matrix.PosSemidef.one.smul (by positivity))
        exact hpos.det_pos.ne'
      have h2' : S.det ≠ 0 := hS.det_pos.ne'
      have h3' : M.det ≠ 0 := hM.det_pos.ne'
      rw [hdet1, hdet2, hdetA]
      field_simp
    have hlog : Real.log (S.det / covStar.det) +
        Real.log ((2 / ε) ^ d *
          (gelbrichD S₁ covStar ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det) =
        Real.log M.det - d * Real.log (ε / 2) := by
      have hpos1 : 0 < S.det / covStar.det := div_pos hS.det_pos hcovStar.det_pos
      have hstarR₁ : star (CFC.sqrt S₁) = CFC.sqrt S₁ := hR₁.isHermitian.eq
      have hK : (CFC.sqrt S₁ * A * CFC.sqrt S₁ + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)) +
          (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ) =
          CFC.sqrt S₁ * A * CFC.sqrt S₁ + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        simp only [add_assoc, ← add_smul, show ε / 4 + ε / 4 = ε / 2 by ring]
      have hdet_pos : 0 <
          (gelbrichD S₁ covStar ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det := by
        rw [hB, hK]
        have hpos : (CFC.sqrt S₁ * A * CFC.sqrt S₁ +
            (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
          have h1'' : (CFC.sqrt S₁ * A * CFC.sqrt S₁).PosDef := by
            nth_rw 1 [← hstarR₁]
            exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hR₁.isUnit).mpr hA
          exact h1''.add_posSemidef (Matrix.PosSemidef.one.smul (by positivity))
        exact hpos.det_pos
      have hpos2 : 0 < (2 / ε) ^ d *
          (gelbrichD S₁ covStar ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det :=
        mul_pos (pow_pos (div_pos two_pos hε) d) hdet_pos
      rw [← Real.log_mul hpos1.ne' hpos2.ne', hdet_eq,
        Real.log_mul hM.det_pos.ne' (pow_pos (div_pos two_pos hε) d).ne',
        Real.log_pow, show (2 / ε) = (ε / 2)⁻¹ by ring, Real.log_inv]
      ring
    rw [htrB₁]
    simp only [cdet, trueMinRadius_def]
    rw [hlog]
    have hεne : ε ≠ 0 := hε.ne'
    field_simp
    ring
  have hchain : (fun z ↦ f z + llr γt Gp z) =ᵐ[γt] fun z ↦ llr γt G₀ z + g z := by
    have hlin : ∀ a b c d l : ℝ, a + b = c + d → a + (l + b) = l + (c + d) :=
      fun a b c d l h ↦ by linarith
    filter_upwards [TauCeti.llr_add_llr hγG₀ hγGp, hγG₀.ae_le
        (InformationTheory.llr_multivariateGaussian_ae 0 0 hΓ₀ hΓp)] with z hadd hgauss
    have hadd' : llr γt Gp z = llr γt G₀ z + llr G₀ Gp z := hadd.symm
    simp only [sub_zero] at hgauss
    have hpt := gelbrich_quadratic_pointwise hS hS₁ hcovStar hε z
    dsimp only [e, Γ₀, Γp] at hgauss hpt
    rw [hB₂zero] at hpt
    simp only [map_zero, LinearMap.zero_apply, inner_zero_right, mul_zero, add_zero] at hpt
    change f z + llr γt Gp z = llr γt G₀ z + g z
    rw [hadd', hgauss]
    exact hlin _ _ _ _ _ hpt
  have hintf : Integrable f γt := by
    refine (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (.of_forall hf_nn)).1 ?_
    have hwas_ofReal : ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂γ < ⊤ :=
      (ENNReal.add_lt_top.mp hcost).1
    have hmul : ENNReal.ofReal ε * ∫⁻ z, ENNReal.ofReal (f z) ∂γt < ⊤ := by
      rwa [← hwas]
    by_contra htop'
    rw [htop', ENNReal.mul_top (ENNReal.ofReal_pos.mpr hε).ne'] at hmul
    exact (lt_irrefl ⊤) hmul
  have hintp : Integrable (llr γt Gp) γt := by
    by_contra hni
    rw [InformationTheory.klDiv_of_not_integrable hni] at hkl_lt
    exact (lt_irrefl ⊤) hkl_lt
  have hint₀ : Integrable (llr γt G₀) γt := by
    have hsum : Integrable (fun z ↦ llr γt G₀ z + g z) γt :=
      (integrable_congr hchain).mp (hintf.add hintp)
    exact (integrable_add_iff_integrable_left' hg_int).1 hsum
  have hP := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hγGp hintp
  have hG := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hγG₀ hint₀
  simp only [probReal_univ, add_sub_cancel_right] at hP hG
  rw [sinkhornCost_def, hwas, hkl_p, InformationTheory.klDiv_of_ac_of_integrable hγGp hintp,
    probReal_univ, probReal_univ, add_sub_cancel_right,
    ← ofReal_integral_eq_lintegral_ofReal hintf (.of_forall hf_nn),
    ← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_mul hε.le,
    ← ENNReal.ofReal_add (mul_nonneg hε.le (integral_nonneg hf_nn)) (mul_nonneg hε.le hP),
    ← mul_add, ← integral_add hintf hintp, integral_congr_ae hchain,
    integral_add hint₀ hg_int, hg_eq, mul_add, mul_div_cancel₀ _ hε.ne']
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (mul_nonneg hε.le hG))

/-- `trueMinRadius S S₁ ε` lower-bounds `entropyRegGelbrich S S₁ S₂ ε` for every `S₂.PosDef`. -/
theorem trueMinRadius_le_entropyRegGelbrich {S S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {ε : ℝ} (hε : 0 < ε) :
    trueMinRadius S S₁ ε ≤ entropyRegGelbrich S S₁ S₂ ε := by
  have h1 := trueMinRadius_le_sinkhornDiscrepancy hS hS₁ hε (multivariateGaussian 0 S₂)
  rw [sinkhornDiscrepancy_gaussian_eq hS hS₁ hS₂ hε.le] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (entropyRegGelbrich_nonneg hS hS₁ hS₂ hε.le)).mp h1

/-- For `0 ≤ ε`, `gelbrichMatrixSet S S₁ ε ρ` is nonempty iff `trueMinRadius S S₁ ε ≤ ρ`. -/
theorem gelbrichMatrixSet_nonempty_iff {S S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hS₁ : S₁.PosDef) {ε : ℝ} (hε : 0 ≤ ε) (ρ : ℝ) :
    (gelbrichMatrixSet S S₁ ε ρ).Nonempty ↔ trueMinRadius S S₁ ε ≤ ρ := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · constructor
    · rintro ⟨M, hM, hle⟩
      rw [trueMinRadius_zero]
      exact (entropyRegGelbrich_nonneg hS hS₁ hM le_rfl).trans hle
    · intro hle
      rw [trueMinRadius_zero] at hle
      refine ⟨S₁, hS₁, ?_⟩
      have hsq : CFC.sqrt S₁ * S₁ * CFC.sqrt S₁ = S₁ * S₁ := by
        have hr : CFC.sqrt S₁ * CFC.sqrt S₁ = S₁ :=
          CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg
        calc CFC.sqrt S₁ * S₁ * CFC.sqrt S₁
            = CFC.sqrt S₁ * (CFC.sqrt S₁ * CFC.sqrt S₁) * CFC.sqrt S₁ := by rw [hr]
          _ = (CFC.sqrt S₁ * CFC.sqrt S₁) * (CFC.sqrt S₁ * CFC.sqrt S₁) := by
              simp only [Matrix.mul_assoc]
          _ = S₁ * S₁ := by rw [hr]
      have hrt : CFC.sqrt (S₁ * S₁) = S₁ := CFC.sqrt_mul_self S₁ hS₁.posSemidef.nonneg
      rw [entropyRegGelbrich_zero, hsq, hrt]
      linarith
  · constructor
    · rintro ⟨M, hM, hle⟩
      exact (trueMinRadius_le_entropyRegGelbrich hS hS₁ hM hε_pos).trans hle
    · intro hle
      refine ⟨minSinkhornCov S S₁ ε, posDef_minSinkhornCov hS hS₁ hε_pos, ?_⟩
      rwa [entropyRegGelbrich_minSinkhornCov hS hS₁ hε_pos]

/-- For `0 ≤ ε` and `0 ≤ ρ`, `sinkhornAmbiguitySet S S₁ ε ρ` is nonempty iff
`trueMinRadius S S₁ ε ≤ ρ`. -/
theorem sinkhornAmbiguitySet_nonempty_iff {S S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hS₁ : S₁.PosDef) {ε ρ : ℝ} (hε : 0 ≤ ε) (hρ : 0 ≤ ρ) :
    (sinkhornAmbiguitySet S S₁ ε ρ).Nonempty ↔ trueMinRadius S S₁ ε ≤ ρ := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · constructor
    · intro _
      rw [trueMinRadius_zero]
      exact hρ
    · intro hle
      obtain ⟨M, hM⟩ := (gelbrichMatrixSet_nonempty_iff hS hS₁ le_rfl ρ).mpr hle
      exact ⟨multivariateGaussian 0 M,
        (multivariateGaussian_mem_sinkhornAmbiguitySet_iff hS hS₁ hM.1 le_rfl hρ).mpr hM⟩
  · constructor
    · rintro ⟨Q, hprob, _, _, hW⟩
      have hle := (trueMinRadius_le_sinkhornDiscrepancy hS hS₁ hε_pos Q).trans hW
      exact (ENNReal.ofReal_le_ofReal_iff hρ).mp hle
    · intro hle
      refine ⟨multivariateGaussian 0 (minSinkhornCov S S₁ ε), inferInstance,
        InformationTheory.multivariateGaussian_absolutelyContinuous_multivariateGaussian
          0 0 (posDef_minSinkhornCov hS hS₁ hε_pos) hS,
        integral_id_multivariateGaussian, ?_⟩
      rw [sinkhornDiscrepancy_minSinkhornCov hS hS₁ hε_pos]
      exact ENNReal.ofReal_le_ofReal hle

end MinimumRadius

end
attribute [nolint defsWithUnderscore] sinkhornAmbiguitySet gelbrichMatrixSet gelbrichAmbiguitySet
  trueMinRadius minSinkhornCov

end Papers.arxiv_2509_00956
