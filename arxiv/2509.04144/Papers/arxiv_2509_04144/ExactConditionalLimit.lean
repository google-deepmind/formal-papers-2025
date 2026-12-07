module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Londschien, "The exact distribution
   of the conditional likelihood-ratio test in instrumental variables regression",
   arXiv:2509.04144 (v2), https://arxiv.org/abs/2509.04144. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04144.AsymptoticJointGaussian
public import Papers.arxiv_2509_04144.MainTheorems

import PaperLib.Analysis.Matrix.CompactSVD
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Cochran's Decomposition, Theorem 1 (Exact Conditional Limit), and Rotational Invariance

Formalization of Cochran's chi-squared decomposition for the conditional likelihood-ratio test
functional, the joint asymptotic distribution `(λ̂, LR(β₀)) →_d Λ ⊗ₘ clrLimitKernel` and its
regular conditional distribution (`\label{theorem:1}`, `main.tex:84-100`, `151-203`), the exact
specializations to Moreira (2003) for `m = 1` (`\label{cor:1}`, `main.tex:205-215`) and Kleibergen
(2007) stochastic dominance (`\label{cor:2}`, `main.tex:227-261`), and rotational invariance in
terms of `k`, `m`, and the eigenvalues of `μ̃ = Ω̃_{V_X}⁻¹ Π₀ᵀ Q Π₀` (`§4`, `main.tex:324-325`)
from Malte Londschien, *The exact distribution of the conditional likelihood-ratio test in
instrumental variables regression* (`arXiv:2509.04144v2`).

## Main declarations & source correspondence (`main.tex`)

- `\label{theorem:1}` (`main.tex:84-100`, `151-203`): `cochran_clrFunctional_map_gaussianEps`,
  `lambdaLimitLaw`, `clrLimitJointLaw`, `theorem_1_joint_clr_tendstoInDistribution`,
  `condDistrib_clrLimitJointLaw_ae_eq`.
- `\label{cor:1}` (`main.tex:205-215`): `cor_1_moreira_limit`.
- `\label{cor:2}` (`main.tex:227-261`): `cor_2_kleibergen_upper_bound`.
- Section 4 (`main.tex:324-325`): `tildeMu`, `charpoly_tildeMu_eq`, `canonicalSigmaMatrix`,
  `lambdaLimitLaw_eq_sigmaDiag`, `lambdaLimitLaw_eq_of_tildeMu_charpoly_eq`,
  `clrLimitJointLaw_eq_of_tildeMu_charpoly_eq`.

## Formalization notes

Compiling counterexample `erratum_201_cochran_scaling_counterexample` (`main.tex:201`): scaling
`Ψ_ε ~ N(0, σ_ε² I_k)` by `σ_ε⁻²` does not yield `N(0, I_k)` when `σ_ε² ≠ 1`; the required
standardization is `Ψ_ε / σ_ε ~ N(0, I_k)`. See `README.md#formalization-notes`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_04144

noncomputable section

universe u v

/-- **Cochran's chi-squared decomposition (`\label{theorem:1}`, `main.tex:151-175`, `199-203`)**:
for `0 < m ≤ k`, `0 < σ_ε²`, and fixed `W ∈ ℝ^{k × m}`, when `Ψ_ε ~ N(0, σ_ε² I_k)`, the law of
`clrFunctional Ψ_ε W √(σ_ε²)` equals `clrLimitLaw k m (orderedEigenvalues (Wᵀ W))`. -/
theorem cochran_clrFunctional_map_gaussianEps {k m : ℕ} (hm_pos : 0 < m) (hmk : m ≤ k)
    {sigmaSqEps : ℝ} (hsigmaSqEps : 0 < sigmaSqEps) (W : Matrix (Fin k) (Fin m) ℝ) :
    (ProbabilityTheory.multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin k)) (sigmaSqEps • (1 : Matrix (Fin k) (Fin k) ℝ))).map
      (fun psiEps : EuclideanSpace ℝ (Fin k) ↦
        clrFunctional psiEps.ofLp W (Real.sqrt sigmaSqEps)) =
      clrLimitLaw k m (orderedEigenvalues (Wᵀ * W)) := by
  have hsig_pos : 0 < Real.sqrt sigmaSqEps := Real.sqrt_pos.mpr hsigmaSqEps
  have hsig_sq : (Real.sqrt sigmaSqEps) ^ 2 = sigmaSqEps := Real.sq_sqrt hsigmaSqEps.le
  obtain ⟨B, hB⟩ := exists_orthonormal_spectral_reduction hm_pos hmk W
  let L_std : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun i j ↦ (Real.sqrt sigmaSqEps)⁻¹ * (B i).ofLp j
  have hL_cov : L_std * (sigmaSqEps • (1 : Matrix (Fin k) (Fin k) ℝ)) * L_stdᵀ = 1 := by
    ext i j
    simp only [L_std, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply,
      Matrix.of_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hinner : ∑ x : Fin k, (B i).ofLp x * (B j).ofLp x = ⟪B i, B j⟫ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have hsum : (∑ x : Fin k, ((Real.sqrt sigmaSqEps)⁻¹ * (B i).ofLp x) * sigmaSqEps *
        ((Real.sqrt sigmaSqEps)⁻¹ * (B j).ofLp x)) =
        (((Real.sqrt sigmaSqEps)⁻¹) ^ 2 * sigmaSqEps) *
          ∑ x : Fin k, (B i).ofLp x * (B j).ofLp x := by
      simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum, hinner, orthonormal_iff_ite.mp B.orthonormal i j, inv_pow, hsig_sq,
      inv_mul_cancel₀ hsigmaSqEps.ne', one_mul]
  have hstd_map :
      (ProbabilityTheory.multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin k)) (sigmaSqEps • (1 : Matrix (Fin k) (Fin k) ℝ))).map
        (fun psiEps : EuclideanSpace ℝ (Fin k) ↦ L_std.toEuclideanLin psiEps + 0) =
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) 1 := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin k)) (Matrix.PosSemidef.one.smul hsigmaSqEps.le) L_std 0
    simpa only [add_zero, map_zero, hL_cov] using haff
  let π_std : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ gaussianReal 0 1
  have hpi_toLp : π_std.map (WithLp.toLp 2) =
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) 1 :=
    (TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0).symm
  let qMap : (Fin k → ℝ) → ℝ × (Fin m → ℝ) := fun z ↦
    (∑ j : Fin (k - m), (z ⟨m + j, by omega⟩) ^ 2, fun i : Fin m ↦ (z ⟨i, by omega⟩) ^ 2)
  have hqMap_law : π_std.map qMap = chiSquaredProdMeasure k m := by
    let idx0 : Fin (k - m) → Fin k := fun j ↦ ⟨m + j.val, by omega⟩
    let idx1 : Fin m → Fin k := fun i ↦ ⟨i.val, by omega⟩
    have hinj0 : Function.Injective idx0 := fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp [idx0] at this; omega)
    have hinj1 : Function.Injective idx1 := fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp [idx1] at this; omega)
    have hind_all : iIndepFun (fun (r : Fin k) (z : Fin k → ℝ) ↦ z r) π_std :=
      iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    have hlaw_all (r : Fin k) : HasLaw (fun z : Fin k → ℝ ↦ z r) (gaussianReal 0 1) π_std :=
      ⟨(measurable_pi_apply r).aemeasurable,
        (MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) r).map_eq⟩
    have hq0_law : π_std.map (fun z : Fin k → ℝ ↦ ∑ j : Fin (k - m), (z (idx0 j)) ^ 2) =
        TauCeti.Probability.chiSquaredMeasure ((k : ℝ) - m) := by
      have hl := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian
        (hind_all.precomp hinj0) (fun j ↦ hlaw_all (idx0 j))
      have hcard : (Fintype.card (Fin (k - m)) : ℝ) = (k : ℝ) - m := by simp [Nat.cast_sub hmk]
      rw [hcard] at hl; exact hl.map_eq
    have hq1_law : π_std.map (fun z : Fin k → ℝ ↦ fun i : Fin m ↦ (z (idx1 i)) ^ 2) =
        Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1 := by
      have hlaw1 (i : Fin m) :
          HasLaw (fun z : Fin k → ℝ ↦ (z (idx1 i)) ^ 2)
            (TauCeti.Probability.chiSquaredMeasure 1) π_std := by
        refine ⟨((measurable_pi_apply (idx1 i)).pow_const 2).aemeasurable, ?_⟩
        have hcomp : (fun z : Fin k → ℝ ↦ (z (idx1 i)) ^ 2) =
            (fun x : ℝ ↦ x ^ 2) ∘ (fun z : Fin k → ℝ ↦ z (idx1 i)) := rfl
        have hmm : (π_std.map (fun z : Fin k → ℝ ↦ z (idx1 i))).map (fun x : ℝ ↦ x ^ 2) =
            π_std.map ((fun x : ℝ ↦ x ^ 2) ∘ (fun z : Fin k → ℝ ↦ z (idx1 i))) :=
          Measure.map_map (continuous_pow 2).measurable (measurable_pi_apply (idx1 i))
        rw [hcomp, ← hmm, (hlaw_all (idx1 i)).map_eq, TauCeti.Probability.gaussianReal_map_sq]
      have hind1 : iIndepFun (fun (i : Fin m) (z : Fin k → ℝ) ↦ (z (idx1 i)) ^ 2) π_std :=
        (hind_all.precomp hinj1).comp (fun _ x ↦ x ^ 2) (fun _ ↦ measurable_id.pow_const 2)
      exact (hind1.hasLaw_pi hlaw1).map_eq
    have hind_q0_q1 : IndepFun
        (fun z : Fin k → ℝ ↦ ∑ j : Fin (k - m), (z (idx0 j)) ^ 2)
        (fun z : Fin k → ℝ ↦ fun i : Fin m ↦ (z (idx1 i)) ^ 2) π_std := by
      let S0 : Finset (Fin k) := Finset.univ.image idx0
      let S1 : Finset (Fin k) := Finset.univ.image idx1
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro r hr0 hr1
        rcases Finset.mem_image.mp hr0 with ⟨j, _, rfl⟩
        rcases Finset.mem_image.mp hr1 with ⟨i, _, hi⟩
        have := congrArg Fin.val hi; dsimp [idx0, idx1] at this; omega
      have hsub := hind_all.indepFun_finset S0 S1 hdisj (fun _ ↦ measurable_pi_apply _)
      have hsub2 := hsub.comp
        (φ := fun f : S0 → ℝ ↦ ∑ r : S0, (f r) ^ 2)
        (ψ := fun f : S1 → ℝ ↦ fun i : Fin m ↦
          (f ⟨idx1 i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) ^ 2)
        (Finset.measurable_fun_sum _ fun r _ ↦ (measurable_pi_apply r).pow_const 2)
        (measurable_pi_iff.2 fun i ↦ (measurable_pi_apply _).pow_const 2)
      have hsum_s0 : (fun z : Fin k → ℝ ↦ ∑ r : S0, (z r.1) ^ 2) =
          fun z : Fin k → ℝ ↦ ∑ j : Fin (k - m), (z (idx0 j)) ^ 2 := by
        ext z; rw [Finset.sum_coe_sort S0 (fun r ↦ (z r) ^ 2),
          Finset.sum_image (fun a _ b _ h ↦ hinj0 h)]
      rw [← hsum_s0]; exact hsub2
    have heq_p := (indepFun_iff_map_prod_eq_prod_map_map
      (Finset.measurable_fun_sum _ fun j _ ↦
        (measurable_pi_apply (idx0 j)).pow_const 2).aemeasurable
      (measurable_pi_iff.2 fun i ↦ (measurable_pi_apply (idx1 i)).pow_const 2).aemeasurable
      ).1 hind_q0_q1
    rw [chiSquaredProdMeasure_def, ← hq0_law, ← hq1_law]; exact heq_p
  have hcomp_clr : (fun psiEps : EuclideanSpace ℝ (Fin k) ↦
      clrFunctional psiEps.ofLp W (Real.sqrt sigmaSqEps)) =
      ((clrStatFromChiSq (orderedEigenvalues (Wᵀ * W)) ∘ qMap) ∘ WithLp.ofLp) ∘
        (fun psiEps : EuclideanSpace ℝ (Fin k) ↦ L_std.toEuclideanLin psiEps + 0) := by
    ext psiEps
    have hcoord (idx : Fin k) :
        (L_std.toEuclideanLin psiEps + 0).ofLp idx = ⟪psiEps, B idx⟫ / Real.sqrt sigmaSqEps := by
      simp only [L_std, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.of_apply, add_zero, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hq_eq : qMap ((L_std.toEuclideanLin psiEps + 0).ofLp) =
        (((∑ j : Fin (k - m), ⟪psiEps, B ⟨m + j, by omega⟩⟫ ^ 2) / (Real.sqrt sigmaSqEps) ^ 2),
          fun i : Fin m ↦ ⟪psiEps, B ⟨i, by omega⟩⟫ ^ 2 / (Real.sqrt sigmaSqEps) ^ 2) := by
      ext <;> simp only [qMap, hcoord, div_pow, Finset.sum_div]
    obtain ⟨_, _, _, hclr⟩ := hB psiEps hsig_pos
    simp only [Function.comp_apply, hq_eq, clrStatFromChiSq_def]
    convert hclr using 2
    rw [Fin.sum_univ_succ]; simp
  have hae_clr := aemeasurable_clrStatFromChiSq k m
    (orderedEigenvalues_nonneg (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self W))
    (monotone_orderedEigenvalues (Wᵀ * W))
  have hmp_of : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin k) → Fin k → ℝ)
      (π_std.map (WithLp.toLp 2)) π_std := by
    refine ⟨(PiLp.continuous_ofLp 2 _).measurable, ?_⟩
    rw [Measure.map_map (PiLp.continuous_ofLp 2 _).measurable (PiLp.continuous_toLp 2 _).measurable]
    exact Measure.map_id
  have hae1 : AEMeasurable (clrStatFromChiSq (orderedEigenvalues (Wᵀ * W)) ∘ qMap) π_std := by
    rw [← hqMap_law] at hae_clr; exact hae_clr.comp_measurable (by fun_prop)
  have hae2 : AEMeasurable ((clrStatFromChiSq (orderedEigenvalues (Wᵀ * W)) ∘ qMap) ∘
      WithLp.ofLp) ((ProbabilityTheory.multivariateGaussian 0
        (sigmaSqEps • (1 : Matrix (Fin k) (Fin k) ℝ))).map
        (fun psiEps : EuclideanSpace ℝ (Fin k) ↦ L_std.toEuclideanLin psiEps + 0)) := by
    rw [hstd_map, ← hpi_toLp]
    exact hae1.comp_quasiMeasurePreserving hmp_of.quasiMeasurePreserving
  have hlin_m : AEMeasurable
      (fun psiEps : EuclideanSpace ℝ (Fin k) ↦ L_std.toEuclideanLin psiEps + 0)
      (ProbabilityTheory.multivariateGaussian 0
        (sigmaSqEps • (1 : Matrix (Fin k) (Fin k) ℝ))) :=
    (Continuous.measurable (by fun_prop)).aemeasurable
  have h1 : ((ProbabilityTheory.multivariateGaussian 0
        (sigmaSqEps • (1 : Matrix (Fin k) (Fin k) ℝ))).map
        (fun psiEps : EuclideanSpace ℝ (Fin k) ↦ L_std.toEuclideanLin psiEps + 0)).map
      ((clrStatFromChiSq (orderedEigenvalues (Wᵀ * W)) ∘ qMap) ∘ WithLp.ofLp) =
      clrLimitLaw k m (orderedEigenvalues (Wᵀ * W)) := by
    have hstd_eq : ((ProbabilityTheory.multivariateGaussian 0
          (sigmaSqEps • (1 : Matrix (Fin k) (Fin k) ℝ))).map
          (fun psiEps : EuclideanSpace ℝ (Fin k) ↦ L_std.toEuclideanLin psiEps + 0)).map
        ((clrStatFromChiSq (orderedEigenvalues (Wᵀ * W)) ∘ qMap) ∘ WithLp.ofLp) =
        (π_std.map (WithLp.toLp 2)).map
          ((clrStatFromChiSq (orderedEigenvalues (Wᵀ * W)) ∘ qMap) ∘ WithLp.ofLp) := by
      rw [hstd_map, ← hpi_toLp]
    have h2 : (π_std.map (WithLp.toLp 2)).map
        ((clrStatFromChiSq (orderedEigenvalues (Wᵀ * W)) ∘ qMap) ∘ WithLp.ofLp) =
        π_std.map (clrStatFromChiSq (orderedEigenvalues (Wᵀ * W)) ∘ qMap) := by
      rw [AEMeasurable.map_map_of_aemeasurable
        (hae1.comp_quasiMeasurePreserving hmp_of.quasiMeasurePreserving)
        (PiLp.continuous_toLp 2 _).measurable.aemeasurable]
      rfl
    have hae_clr' : AEMeasurable (clrStatFromChiSq (orderedEigenvalues (Wᵀ * W)))
        (π_std.map qMap) := hqMap_law ▸ hae_clr
    have hmap_q : (π_std.map qMap).map (clrStatFromChiSq (orderedEigenvalues (Wᵀ * W))) =
        π_std.map (clrStatFromChiSq (orderedEigenvalues (Wᵀ * W)) ∘ qMap) :=
      AEMeasurable.map_map_of_aemeasurable hae_clr' (by fun_prop)
    rw [hstd_eq, h2, clrLimitLaw_def, ← hqMap_law]
    exact hmap_q.symm
  rw [hcomp_clr, ← AEMeasurable.map_map_of_aemeasurable hae2 hlin_m, h1]

private lemma continuous_orderedEigenvalues_hermitian {d : ℕ} :
    ContinuousOn (orderedEigenvalues : Matrix (Fin d) (Fin d) ℝ → (Fin d → ℝ))
      {M | M.IsHermitian} := by
  rw [continuousOn_pi]; intro i; rw [Metric.continuousOn_iff]; intro A (hA : A.IsHermitian) ε hε
  refine ⟨ε / ((d : ℝ) + 1), div_pos hε (by positivity), fun B (hB : B.IsHermitian) hdist ↦ ?_⟩
  rw [Real.dist_eq]; simp only [orderedEigenvalues, hA, hB, ↓reduceDIte]
  have hweyl := hB.abs_eigenvalues₀_sub_le_of_entry_le hA (ε := ‖B - A‖)
    (fun r c ↦ by
      rw [Real.norm_eq_abs]; let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (B - A)
      have h1 : B r c - A r c =
          ⟪EuclideanSpace.single r (1 : ℝ), T (EuclideanSpace.single c (1 : ℝ))⟫ := by
        rw [Matrix.inner_toEuclideanCLM]; simp [dotProduct]
      have hnr : ‖EuclideanSpace.single r (1 : ℝ)‖ = 1 := by simp
      have hnc : ‖EuclideanSpace.single c (1 : ℝ)‖ = 1 := by simp
      calc |B r c - A r c| ≤ ‖EuclideanSpace.single r (1 : ℝ)‖ *
              (‖T‖ * ‖EuclideanSpace.single c (1 : ℝ)‖) := by
            rw [h1]; exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _))
        _ = ‖B - A‖ := by
            dsimp only [T]; rw [hnr, hnc, Matrix.l2_opNorm_toEuclideanCLM, mul_one, one_mul])
    (Fin.cast (Fintype.card_fin d).symm i.rev)
  simp only [Fintype.card_fin] at hweyl; rw [dist_eq_norm] at hdist
  have hmul : (d : ℝ) * ‖B - A‖ ≤ (d : ℝ) * (ε / ((d : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hdist.le (Nat.cast_nonneg d)
  have hlt : (d : ℝ) * (ε / ((d : ℝ) + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  exact hweyl.trans_lt (hmul.trans_lt hlt)

private lemma continuous_orderedEigenvalues_transpose_mul {k m : ℕ} :
    Continuous fun W : Matrix (Fin k) (Fin m) ℝ ↦ orderedEigenvalues (Wᵀ * W) :=
  continuous_orderedEigenvalues_hermitian.comp_continuous
    (continuous_matrix fun i j ↦ by simp only [Matrix.mul_apply, Matrix.transpose_apply]; fun_prop)
    fun W ↦ (Matrix.posSemidef_conjTranspose_mul_self W).isHermitian

private lemma measurable_orderedEigenvalues {d : ℕ} :
    Measurable (orderedEigenvalues : Matrix (Fin d) (Fin d) ℝ → (Fin d → ℝ)) := by
  have hcl : IsClosed {M : Matrix (Fin d) (Fin d) ℝ | M.IsHermitian} := by
    rw [show {M : Matrix (Fin d) (Fin d) ℝ | M.IsHermitian} =
        ⋂ (i : Fin d) (j : Fin d), {M | M j i = M i j} by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i j ↦ by simpa [Matrix.transpose_apply] using congrFun (congrFun h.eq i) j,
        fun h ↦ by ext i j; simp [h i j]⟩]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (Continuous.matrix_elem continuous_id j i)
        (Continuous.matrix_elem continuous_id i j)
  classical
  have heq : (orderedEigenvalues : Matrix (Fin d) (Fin d) ℝ → (Fin d → ℝ)) =
      Set.piecewise {M | M.IsHermitian} orderedEigenvalues 0 := by
    funext M
    by_cases hM : M.IsHermitian
    · rw [Set.piecewise_eq_of_mem _ _ _ hM]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hM]
      simp only [Pi.zero_apply, orderedEigenvalues, hM, ↓reduceDIte]
  rw [heq]
  exact continuous_orderedEigenvalues_hermitian.measurable_piecewise
    continuousOn_const hcl.measurableSet

private lemma measurable_sigmaFromWhiten {k m : ℕ} :
    Measurable (fun p : (Fin k → ℝ) × Matrix (Fin k) (Fin m) ℝ × ℝ ↦
      sigmaFromWhiten p.1 p.2.1 p.2.2) := by
  refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
  refine Fin.cases (motive := fun i ↦
      Measurable fun p : (Fin k → ℝ) × Matrix (Fin k) (Fin m) ℝ × ℝ ↦
        sigmaFromWhiten p.1 p.2.1 p.2.2 i j)
    (Fin.cases (motive := fun j ↦
        Measurable fun p : (Fin k → ℝ) × Matrix (Fin k) (Fin m) ℝ × ℝ ↦
          sigmaFromWhiten p.1 p.2.1 p.2.2 0 j)
      (by
        simp only [sigmaFromWhiten_zero_zero, dotProduct]
        exact (Finset.measurable_sum _ fun r _ ↦
          ((measurable_pi_apply r).comp measurable_fst).mul
            ((measurable_pi_apply r).comp measurable_fst)).div
          ((measurable_snd.comp measurable_snd).pow_const 2))
      (fun c ↦ by
        simp only [sigmaFromWhiten_zero_succ, dotProduct, Matrix.col_apply]
        exact (Finset.measurable_sum _ fun r _ ↦
          ((measurable_pi_apply r).comp measurable_fst).mul
            ((Matrix.measurable_apply (i := r) (j := c)).comp
              (measurable_fst.comp measurable_snd))).div
          (measurable_snd.comp measurable_snd)) j)
    (fun r ↦ Fin.cases (motive := fun j ↦
        Measurable fun p : (Fin k → ℝ) × Matrix (Fin k) (Fin m) ℝ × ℝ ↦
          sigmaFromWhiten p.1 p.2.1 p.2.2 r.succ j)
      (by
        simp only [sigmaFromWhiten_succ_zero, dotProduct, Matrix.col_apply]
        exact (Finset.measurable_sum _ fun t _ ↦
          ((Matrix.measurable_apply (i := t) (j := r)).comp
            (measurable_fst.comp measurable_snd)).mul
            ((measurable_pi_apply t).comp measurable_fst)).div
          (measurable_snd.comp measurable_snd))
      (fun c ↦ by
        simp only [sigmaFromWhiten_succ_succ, Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.measurable_sum _ fun t _ ↦
          ((Matrix.measurable_apply (i := t) (j := r)).comp
            (measurable_fst.comp measurable_snd)).mul
            ((Matrix.measurable_apply (i := t) (j := c)).comp
              (measurable_fst.comp measurable_snd))) j) i

private lemma measurable_clrFunctional {k m : ℕ} :
    Measurable (fun p : (Fin k → ℝ) × Matrix (Fin k) (Fin m) ℝ × ℝ ↦
      clrFunctional p.1 p.2.1 p.2.2) := by
  have hdot_m : Measurable fun p : (Fin k → ℝ) × Matrix (Fin k) (Fin m) ℝ × ℝ ↦
      (p.1 ⬝ᵥ p.1) / p.2.2 ^ 2 := by
    simp only [dotProduct]
    exact (Finset.measurable_sum _ fun r _ ↦
      ((measurable_pi_apply r).comp measurable_fst).mul
        ((measurable_pi_apply r).comp measurable_fst)).div
      ((measurable_snd.comp measurable_snd).pow_const 2)
  have hmin_m : Measurable (minEigenvalue : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ → ℝ) := by
    rw [show (minEigenvalue : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ → ℝ) =
        fun M ↦ orderedEigenvalues M 0 from funext fun M ↦ by
      simp only [minEigenvalue_def, Nat.zero_lt_succ, ↓reduceDIte]; rfl]
    exact (measurable_pi_apply 0).comp measurable_orderedEigenvalues
  exact hdot_m.sub (hmin_m.comp measurable_sigmaFromWhiten)

/-- Limiting probability distribution of the ordered concentration eigenvalues
`λ = orderedEigenvalues (Wᵀ W)` (`main.tex:93-95`). -/
def lambdaLimitLaw {k m : ℕ} {M : WeakIVModel.{u} k m} (A : WeakIVAssumption M) :
    Measure (Fin m → ℝ) :=
  (lawW A).map fun W ↦ orderedEigenvalues (Wᵀ * W)

/-- Joint weak-instrument limiting distribution `Λ ⊗ₘ clrLimitKernel` of `(λ̂, LR(β₀))`
(`main.tex:98-100`). -/
def clrLimitJointLaw {k m : ℕ} {M : WeakIVModel.{u} k m} (A : WeakIVAssumption M) :
    Measure ((Fin m → ℝ) × ℝ) :=
  (lambdaLimitLaw A) ⊗ₘ (clrLimitKernel k m M.hmk)

scoped instance instIsProbabilityMeasureLambdaLimitLaw {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) : IsProbabilityMeasure (lambdaLimitLaw A) :=
  (Measure.isProbabilityMeasure_map_iff
    continuous_orderedEigenvalues_transpose_mul.aemeasurable).2 inferInstance

private lemma ae_nonneg_monotone_lambdaLimitLaw {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) :
    ∀ᵐ lam ∂lambdaLimitLaw A, (∀ i, 0 ≤ lam i) ∧ Monotone lam := by
  have hset : {lam : Fin m → ℝ | (∀ i, 0 ≤ lam i) ∧ Monotone lam} =
      (⋂ i : Fin m, {lam | 0 ≤ lam i}) ∩
        (⋂ i : Fin m, ⋂ j : Fin m, ⋂ (_ : i ≤ j), {lam | lam i ≤ lam j}) := by
    ext lam; simp [Monotone]
  have hms : MeasurableSet {lam : Fin m → ℝ | (∀ i, 0 ≤ lam i) ∧ Monotone lam} := by
    rw [hset]
    exact (MeasurableSet.iInter fun i ↦
      measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        MeasurableSet.iInter fun _ ↦
          measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))
  rw [lambdaLimitLaw, ae_map_iff continuous_orderedEigenvalues_transpose_mul.aemeasurable hms]
  exact ae_of_all _ fun W ↦
    ⟨orderedEigenvalues_nonneg (Matrix.posSemidef_conjTranspose_mul_self W),
      monotone_orderedEigenvalues (Wᵀ * W)⟩

scoped instance instIsProbabilityMeasureClrLimitJointLaw {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) : IsProbabilityMeasure (clrLimitJointLaw A) := by
  let _ := isMarkovKernel_clrLimitKernel k m M.hmk
  unfold clrLimitJointLaw; infer_instance

private lemma measurable_clrFunctional_left {k m : ℕ} (W : Matrix (Fin k) (Fin m) ℝ)
    (sigmaHat : ℝ) :
    Measurable fun psiEps : EuclideanSpace ℝ (Fin k) ↦
      clrFunctional psiEps.ofLp W sigmaHat := by
  have h1 : Measurable fun psiEps : EuclideanSpace ℝ (Fin k) ↦
      (psiEps.ofLp, (W, sigmaHat)) :=
    (PiLp.continuous_ofLp 2 _).measurable.prodMk
      (measurable_const : Measurable fun _ : EuclideanSpace ℝ (Fin k) ↦ (W, sigmaHat))
  exact measurable_clrFunctional.comp h1

private lemma map_gaussianEps_prod_lawW_eq_clrLimitJointLaw {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) :
    ((gaussianEps A).prod (lawW A)).map
      (fun q : EuclideanSpace ℝ (Fin k) × Matrix (Fin k) (Fin m) ℝ ↦
        (orderedEigenvalues (q.2ᵀ * q.2), clrFunctional q.1.ofLp q.2 (Real.sqrt A.sigmaSqEps))) =
      clrLimitJointLaw A := by
  let _ := isMarkovKernel_clrLimitKernel k m M.hmk
  have hsig_ne : Real.sqrt A.sigmaSqEps ≠ 0 := (Real.sqrt_pos.mpr A.hsigmaSqEps_pos).ne'
  have hcont_phi : Continuous fun q : EuclideanSpace ℝ (Fin k) × Matrix (Fin k) (Fin m) ℝ ↦
      (orderedEigenvalues (q.2ᵀ * q.2), clrFunctional q.1.ofLp q.2 (Real.sqrt A.sigmaSqEps)) :=
    (continuous_orderedEigenvalues_transpose_mul.comp continuous_snd).prodMk
      (continuousOn_clrFunctional.comp_continuous
        (((PiLp.continuous_ofLp 2 _).comp continuous_fst).prodMk
          (continuous_snd.prodMk continuous_const)) fun _ ↦ hsig_ne)
  ext s hs
  rw [Measure.map_apply hcont_phi.measurable hs, clrLimitJointLaw, Measure.compProd_apply hs,
    Measure.prod_apply_symm (hcont_phi.measurable hs)]
  have hl_int : ∀ W : Matrix (Fin k) (Fin m) ℝ,
      (gaussianEps A) ((fun psiEps ↦ (psiEps, W)) ⁻¹'
        ((fun q : EuclideanSpace ℝ (Fin k) × Matrix (Fin k) (Fin m) ℝ ↦
          (orderedEigenvalues (q.2ᵀ * q.2),
            clrFunctional q.1.ofLp q.2 (Real.sqrt A.sigmaSqEps))) ⁻¹' s)) =
      clrLimitKernel k m M.hmk (orderedEigenvalues (Wᵀ * W))
        (Prod.mk (orderedEigenvalues (Wᵀ * W)) ⁻¹' s) := by
    intro W
    have hcoch : (gaussianEps A).map (fun psiEps : EuclideanSpace ℝ (Fin k) ↦
        clrFunctional psiEps.ofLp W (Real.sqrt A.sigmaSqEps)) =
        clrLimitLaw k m (orderedEigenvalues (Wᵀ * W)) :=
      cochran_clrFunctional_map_gaussianEps M.hm_pos M.hmk A.hsigmaSqEps_pos W
    rw [clrLimitKernel_apply_of_monotone k m M.hmk
        (orderedEigenvalues_nonneg (by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.posSemidef_conjTranspose_mul_self W))
        (monotone_orderedEigenvalues (Wᵀ * W)),
      ← hcoch,
      Measure.map_apply (measurable_clrFunctional_left W (Real.sqrt A.sigmaSqEps))
        (measurable_prodMk_left hs)]
    rfl
  simp_rw [hl_int]
  rw [lambdaLimitLaw,
    MeasureTheory.lintegral_map
      ((clrLimitKernel k m M.hmk).measurable_kernel_prodMk_left hs)
      continuous_orderedEigenvalues_transpose_mul.measurable]

private lemma annihilatorMat_transpose_and_idemp {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) :
    (annihilatorMat Z)ᵀ = annihilatorMat Z ∧
      annihilatorMat Z * annihilatorMat Z = annihilatorMat Z := by
  by_cases hZ : (Zᵀ * Z).PosDef
  · exact ⟨annihilatorMat_transpose Z, annihilatorMat_mul_self hZ⟩
  · have hdet0 : (Zᵀ * Z).det = 0 := by
      by_contra hd
      exact hZ ((Matrix.posSemidef_conjTranspose_mul_self Z).posDef_iff_det_ne_zero.mpr hd)
    have hinv0 : (Zᵀ * Z)⁻¹ = 0 := by
      rw [Matrix.inv_def, hdet0, Ring.inverse_zero, zero_smul]
    have hann1 : annihilatorMat Z = 1 := by simp [annihilatorMat_def, projMat_def, hinv0]
    rw [hann1]; exact ⟨Matrix.transpose_one, Matrix.mul_one 1⟩

private lemma exists_minimizer_annihilator_quad {n k m : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ)
    (y : Fin n → ℝ) (X : Matrix (Fin n) (Fin m) ℝ) :
    ∃ b₀ : Fin m → ℝ, ∀ b : Fin m → ℝ,
      (y - X.mulVec b₀) ⬝ᵥ (annihilatorMat Z).mulVec (y - X.mulVec b₀) ≤
        (y - X.mulVec b) ⬝ᵥ (annihilatorMat Z).mulVec (y - X.mulVec b) := by
  obtain ⟨htr, hidemp⟩ := annihilatorMat_transpose_and_idemp Z
  have hnorm_sq (v : Fin n → ℝ) :
      v ⬝ᵥ (annihilatorMat Z).mulVec v = ‖WithLp.toLp 2 ((annihilatorMat Z).mulVec v)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      WithLp.ofLp_toLp]
    calc v ⬝ᵥ (annihilatorMat Z).mulVec v
        = v ⬝ᵥ (annihilatorMat Z * annihilatorMat Z).mulVec v := by rw [hidemp]
      _ = v ⬝ᵥ ((annihilatorMat Z)ᵀ * annihilatorMat Z).mulVec v := by rw [htr]
      _ = (annihilatorMat Z).mulVec v ⬝ᵥ (annihilatorMat Z).mulVec v := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose]
  let y₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((annihilatorMat Z).mulVec y)
  let T : (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun b ↦ WithLp.toLp 2 ((annihilatorMat Z).mulVec (X.mulVec b))
      map_add' := fun a b ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun r a ↦ by ext i; simp [Matrix.mulVec_smul] }
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range T
  have _ : FiniteDimensional ℝ S := FiniteDimensional.finiteDimensional_submodule S
  have hp_mem : S.starProjection y₀ ∈ S := (S.orthogonalProjectionOnto y₀).2
  obtain ⟨b₀, hb₀⟩ := hp_mem
  refine ⟨b₀, fun b ↦ ?_⟩
  rw [hnorm_sq, hnorm_sq]
  have hdiff (u : Fin m → ℝ) :
      WithLp.toLp 2 ((annihilatorMat Z).mulVec (y - X.mulVec u)) = y₀ - T u := by
    ext i
    simp only [y₀, T, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_sub, Matrix.mulVec_sub,
      Pi.sub_apply]
  rw [hdiff b₀, hdiff b]
  have horth_mem : y₀ - T b₀ ∈ Sᗮ := hb₀.symm ▸ S.sub_starProjection_mem_orthogonal y₀
  have hsub_mem : T b₀ - T b ∈ S := S.sub_mem ⟨b₀, rfl⟩ ⟨b, rfl⟩
  have hinner : inner ℝ (y₀ - T b₀) (T b₀ - T b) = 0 := by
    rw [real_inner_comm]
    exact horth_mem (T b₀ - T b) hsub_mem
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (y₀ - T b₀) (T b₀ - T b) hinner
  have hsum_eq : (y₀ - T b₀) + (T b₀ - T b) = y₀ - T b := sub_add_sub_cancel _ _ _
  rw [hsum_eq, ← sq, ← sq, ← sq] at hpyth
  linarith [sq_nonneg ‖T b₀ - T b‖]

private lemma rat_iInf_eq_of_continuous_min {m : ℕ} {f : (Fin m → ℝ) → ℝ} (hf : Continuous f)
    (b₀ : Fin m → ℝ) (hb₀ : ∀ b, f b₀ ≤ f b) :
    (⨅ q : Fin m → ℚ, f (fun i ↦ (q i : ℝ))) = f b₀ := by
  refine le_antisymm ?_ (le_ciInf fun q ↦ hb₀ _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := b₀)) ε hε
  choose q hq_lt hq_gt using fun i : Fin m ↦
    exists_rat_btwn (show b₀ i - δ / 2 < b₀ i + δ / 2 by linarith)
  have hdist : dist (fun i : Fin m ↦ (q i : ℝ)) b₀ < δ := by
    rw [dist_pi_lt_iff hδ_pos]; intro i
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq_lt i, hq_gt i]
  have hfx := hδ hdist
  rw [Real.dist_eq, abs_lt] at hfx
  exact (ciInf_le ⟨f b₀, by rintro _ ⟨q, rfl⟩; exact hb₀ _⟩ q).trans (by linarith)

private lemma rat_iInf_le_of_continuous_bdd {m : ℕ} {f : (Fin m → ℝ) → ℝ} (hf : Continuous f)
    (hbb : BddBelow (Set.range f)) (b : Fin m → ℝ) :
    (⨅ q : Fin m → ℚ, f (fun i ↦ (q i : ℝ))) ≤ f b := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := b)) ε hε
  choose q hq_lt hq_gt using fun i : Fin m ↦
    exists_rat_btwn (show b i - δ / 2 < b i + δ / 2 by linarith)
  have hdist : dist (fun i : Fin m ↦ (q i : ℝ)) b < δ := by
    rw [dist_pi_lt_iff hδ_pos]; intro i
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq_lt i, hq_gt i]
  have hfx := hδ hdist
  rw [Real.dist_eq, abs_lt] at hfx
  obtain ⟨c, hc⟩ := hbb
  exact (ciInf_le ⟨c, by rintro _ ⟨q, rfl⟩; exact hc ⟨_, rfl⟩⟩ q).trans (by linarith)

private lemma aemeasurable_limlMinStat {k m : ℕ} (M : WeakIVModel.{u} k m) (N : ℕ) :
    AEMeasurable (fun x : M.Ω N ↦ limlMinStat (M.Z N x) (M.y N x) (M.X N x)) (M.P N) := by
  let toReal : (Fin m → ℚ) → (Fin m → ℝ) := fun q i ↦ (q i : ℝ)
  let den (x : M.Ω N) (b : Fin m → ℝ) : ℝ :=
    (M.y N x - (M.X N x).mulVec b) ⬝ᵥ
      (annihilatorMat (M.Z N x)).mulVec (M.y N x - (M.X N x).mulVec b)
  have hres_m (b : Fin m → ℝ) :
      AEMeasurable (fun x : M.Ω N ↦ M.y N x - (M.X N x).mulVec b) (M.P N) :=
    (aemeasurable_y M N).sub (aemeasurable_mulVec (aemeasurable_X M N) aemeasurable_const)
  have hden_m (b : Fin m → ℝ) : AEMeasurable (fun x : M.Ω N ↦ den x b) (M.P N) :=
    aemeasurable_dotProduct (hres_m b)
      (aemeasurable_mulVec (aemeasurable_annihilatorMat M N) (hres_m b))
  have har_b (b : Fin m → ℝ) :
      AEMeasurable (fun x : M.Ω N ↦ arStat (M.Z N x) (M.y N x) (M.X N x) b) (M.P N) :=
    AEMeasurable.div ((aemeasurable_dotProduct (hres_m b)
      (aemeasurable_mulVec (aemeasurable_projMat M N) (hres_m b))).const_mul _) (hden_m b)
  by_cases hnk : (M.n N : ℝ) < (k : ℝ)
  · have hmn : M.n N < k := Nat.cast_lt.mp hnk
    have hzero : (fun x : M.Ω N ↦ limlMinStat (M.Z N x) (M.y N x) (M.X N x)) = 0 := by
      ext x
      have hdet0 : ((M.Z N x)ᵀ * M.Z N x).det = 0 := by
        have hrk : ((M.Z N x)ᵀ * M.Z N x).rank ≤ M.n N :=
          (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_width (M.Z N x)ᵀ)
        by_contra hd
        have hfull := Matrix.rank_of_isUnit _
          ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
        simp only [Fintype.card_fin] at hfull
        omega
      have hinv0 : ((M.Z N x)ᵀ * M.Z N x)⁻¹ = 0 := by
        rw [Matrix.inv_def, hdet0, Ring.inverse_zero, zero_smul]
      have har0 : arStat (M.Z N x) (M.y N x) (M.X N x) = 0 :=
        funext fun b ↦ by simp [arStat_def, projMat_def, hinv0]
      rw [limlMinStat_def, har0]
      simp
    rw [hzero]; exact aemeasurable_const
  · push Not at hnk
    have hden_nn (x : M.Ω N) (b : Fin m → ℝ) : 0 ≤ den x b := by
      obtain ⟨htr, hidemp⟩ := annihilatorMat_transpose_and_idemp (M.Z N x)
      have hsq : den x b =
          ((annihilatorMat (M.Z N x)).mulVec (M.y N x - (M.X N x).mulVec b)) ⬝ᵥ
            ((annihilatorMat (M.Z N x)).mulVec (M.y N x - (M.X N x).mulVec b)) := by
        dsimp only [den]
        conv_lhs => rw [← hidemp]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, htr]
      rw [hsq]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hnn (x : M.Ω N) (b : Fin m → ℝ) : 0 ≤ arStat (M.Z N x) (M.y N x) (M.X N x) b := by
      rw [arStat_def]
      have hproj_nn : 0 ≤ (M.y N x - (M.X N x).mulVec b) ⬝ᵥ
          (projMat (M.Z N x)).mulVec (M.y N x - (M.X N x).mulVec b) := by
        by_cases hZ : ((M.Z N x)ᵀ * M.Z N x).PosDef
        · exact (projMat_posSemidef hZ).dotProduct_mulVec_nonneg _
        · have hdet0 : ((M.Z N x)ᵀ * M.Z N x).det = 0 := by
            by_contra hd
            exact hZ ((Matrix.posSemidef_conjTranspose_mul_self
              (M.Z N x)).posDef_iff_det_ne_zero.mpr hd)
          have hinv0 : ((M.Z N x)ᵀ * M.Z N x)⁻¹ = 0 := by
            rw [Matrix.inv_def, hdet0, Ring.inverse_zero, zero_smul]
          simp [projMat_def, hinv0]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hnk) hproj_nn) (hden_nn x b)
    have hden_inf_m : AEMeasurable (fun x : M.Ω N ↦ ⨅ q : Fin m → ℚ, den x (toReal q)) (M.P N) :=
      AEMeasurable.iInf fun q ↦ hden_m (toReal q)
    have har_inf_m :
        AEMeasurable (fun x : M.Ω N ↦
          ⨅ q : Fin m → ℚ, arStat (M.Z N x) (M.y N x) (M.X N x) (toReal q)) (M.P N) :=
      AEMeasurable.iInf fun q ↦ har_b (toReal q)
    let denMk := hden_inf_m.mk _
    let harMk := har_inf_m.mk _
    have hmeas_ite : Measurable (fun x : M.Ω N ↦ if denMk x = 0 then (0 : ℝ) else harMk x) :=
      Measurable.ite ((measurableSet_singleton 0).preimage hden_inf_m.measurable_mk)
        measurable_const har_inf_m.measurable_mk
    refine hmeas_ite.aemeasurable.congr ?_
    filter_upwards [hden_inf_m.ae_eq_mk, har_inf_m.ae_eq_mk] with x hdx hax
    dsimp only [denMk, harMk]
    simp only [← hdx, ← hax]
    obtain ⟨b₀, hb₀_min⟩ := exists_minimizer_annihilator_quad (M.Z N x) (M.y N x) (M.X N x)
    have hden_cont : Continuous (den x) := by
      unfold den; simp only [dotProduct, Matrix.mulVec]; fun_prop
    have hden_inf_eq : (⨅ q : Fin m → ℚ, den x (toReal q)) = den x b₀ :=
      rat_iInf_eq_of_continuous_min hden_cont b₀ hb₀_min
    have hrange_bdd : BddBelow (Set.range (arStat (M.Z N x) (M.y N x) (M.X N x))) :=
      ⟨0, by rintro _ ⟨b, rfl⟩; exact hnn x b⟩
    split_ifs with h0
    · have hb₀_zero : den x b₀ = 0 := hden_inf_eq ▸ h0
      rw [limlMinStat_def]
      have hsInf_nonneg : 0 ≤ sInf (Set.range (arStat (M.Z N x) (M.y N x) (M.X N x))) :=
        Real.sInf_nonneg (by rintro _ ⟨b, rfl⟩; exact hnn x b)
      have hsInf_le : sInf (Set.range (arStat (M.Z N x) (M.y N x) (M.X N x))) ≤ 0 := by
        refine (csInf_le hrange_bdd ⟨b₀, rfl⟩).trans_eq ?_
        simp [arStat_def, show (M.y N x - (M.X N x).mulVec b₀) ⬝ᵥ
          (annihilatorMat (M.Z N x)).mulVec (M.y N x - (M.X N x).mulVec b₀) = 0 from hb₀_zero]
      exact (le_antisymm hsInf_le hsInf_nonneg).symm
    · have hden_ne : ∀ b : Fin m → ℝ, den x b ≠ 0 := by
        intro b hb
        have hb₀0 : den x b₀ = 0 := le_antisymm ((hb₀_min b).trans_eq hb) (hden_nn x b₀)
        exact h0 (hden_inf_eq.trans hb₀0)
      have hcont_ar : Continuous (arStat (M.Z N x) (M.y N x) (M.X N x)) := by
        change Continuous fun b : Fin m → ℝ ↦ arStat (M.Z N x) (M.y N x) (M.X N x) b
        simp only [arStat_def, dotProduct, Matrix.mulVec]
        exact Continuous.div (by fun_prop) (by fun_prop) hden_ne
      rw [limlMinStat_def]
      refine le_antisymm ?_ ?_
      · refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_; rintro _ ⟨b, rfl⟩
        exact rat_iInf_le_of_continuous_bdd hcont_ar hrange_bdd b
      · exact le_ciInf fun q ↦ csInf_le hrange_bdd ⟨toReal q, rfl⟩

private lemma aemeasurable_symConcMatrix {k m : ℕ} (M : WeakIVModel.{u} k m) (N : ℕ) :
    AEMeasurable (fun x : M.Ω N ↦ symConcMatrix (M.Z N x) (M.y N x) (M.X N x) M.beta0) (M.P N) := by
  have heq : (fun x : M.Ω N ↦ symConcMatrix (M.Z N x) (M.y N x) (M.X N x) M.beta0) =
      fun x : M.Ω N ↦ (CFC.sqrt (M.hatTildeOmegaVX N x))⁻¹ *
        ((xTilde (M.Z N x) (M.y N x) (M.X N x) M.beta0)ᵀ * projMat (M.Z N x) *
          xTilde (M.Z N x) (M.y N x) (M.X N x) M.beta0) *
        (CFC.sqrt (M.hatTildeOmegaVX N x))⁻¹ := by
    ext x : 1
    simp only [symConcMatrix_def, WeakIVModel.hatTildeOmegaVX_def]
  rw [heq]
  have hmid : AEMeasurable (fun x : M.Ω N ↦
      (xTilde (M.Z N x) (M.y N x) (M.X N x) M.beta0)ᵀ * projMat (M.Z N x) *
        xTilde (M.Z N x) (M.y N x) (M.X N x) M.beta0) (M.P N) :=
    TauCeti.measurable_matrix_mul.comp_aemeasurable
      ((TauCeti.measurable_matrix_mul.comp_aemeasurable
        ((measurable_matrix_transpose.comp_aemeasurable (aemeasurable_xTilde M N)).prodMk
          (aemeasurable_projMat M N))).prodMk (aemeasurable_xTilde M N))
  exact TauCeti.measurable_matrix_mul.comp_aemeasurable
    ((TauCeti.measurable_matrix_mul.comp_aemeasurable
      ((aemeasurable_inv_cfc_sqrt_hatTildeOmegaVX M N).prodMk hmid)).prodMk
      (aemeasurable_inv_cfc_sqrt_hatTildeOmegaVX M N))

private lemma aemeasurable_sigmaHat {k m : ℕ} (M : WeakIVModel.{u} k m) (N : ℕ) :
    AEMeasurable (M.sigmaHat N) (M.P N) := by
  rw [show M.sigmaHat N = fun x ↦ Real.sqrt (M.hatSigmaSq N x) from funext (M.sigmaHat_def N)]
  exact Real.continuous_sqrt.measurable.comp_aemeasurable (aemeasurable_hatSigmaSq M N)

private lemma aemeasurable_clrStat {k m : ℕ} (M : WeakIVModel.{u} k m) (N : ℕ) :
    AEMeasurable (fun x : M.Ω N ↦ clrStat (M.Z N x) (M.y N x) (M.X N x) M.beta0) (M.P N) := by
  have hres : AEMeasurable (fun x : M.Ω N ↦ M.y N x - (M.X N x).mulVec M.beta0) (M.P N) :=
    (aemeasurable_y M N).sub (aemeasurable_mulVec (aemeasurable_X M N) aemeasurable_const)
  have har : AEMeasurable (fun x : M.Ω N ↦ arStat (M.Z N x) (M.y N x) (M.X N x) M.beta0) (M.P N) :=
    AEMeasurable.div
      ((aemeasurable_dotProduct hres
        (aemeasurable_mulVec (aemeasurable_projMat M N) hres)).const_mul _)
      (aemeasurable_dotProduct hres (aemeasurable_mulVec (aemeasurable_annihilatorMat M N) hres))
  exact har.sub (aemeasurable_limlMinStat M N)

/-- **Theorem 1 (`\label{theorem:1}`, `main.tex:84-100`, `177-203`)**: under `WeakIVModel` and
`WeakIVAssumption`, the joint distribution of the ordered concentration eigenvalues
`λ̂ = orderedEigenvalues (symConcMatrix Z y X β₀)` (which equal the ordered eigenvalues of
`concMatrix Z y X β₀`) and the CLR test statistic `LR(β₀)` converges weakly to the composition
product `(lambdaLimitLaw A) ⊗ₘ (clrLimitKernel k m M.hmk)`. -/
theorem theorem_1_joint_clr_tendstoInDistribution {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) :
    TendstoInDistribution
      (fun N (ω : ∀ N, M.Ω N) ↦
        (orderedEigenvalues (symConcMatrix (M.Z N (ω N)) (M.y N (ω N)) (M.X N (ω N)) M.beta0),
          clrStat (M.Z N (ω N)) (M.y N (ω N)) (M.X N (ω N)) M.beta0))
      atTop id (fun _ ↦ Measure.infinitePi M.P) (clrLimitJointLaw A) := by
  let P_inf := Measure.infinitePi M.P
  have hsig_pos : 0 < Real.sqrt A.sigmaSqEps := Real.sqrt_pos.mpr A.hsigmaSqEps_pos
  have htriple_d := (tendstoInDistribution_psiEps_prod_whitenRegressor A
      ).continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun q : (EuclideanSpace ℝ (Fin k) × Matrix (Fin k) (Fin m) ℝ) × ℝ ↦ q)
      continuous_id (tendstoInMeasure_sigmaHat A)
      (fun N ↦ aemeasurable_eval_inf M (aemeasurable_sigmaHat M) N)
  let phi : (EuclideanSpace ℝ (Fin k) × Matrix (Fin k) (Fin m) ℝ) × ℝ → (Fin m → ℝ) × ℝ :=
    fun q ↦ (orderedEigenvalues (q.1.2ᵀ * q.1.2), clrFunctional q.1.1.ofLp q.1.2 q.2)
  have hphi_meas : Measurable phi :=
    (measurable_orderedEigenvalues.comp
      (TauCeti.measurable_matrix_mul.comp
        ((measurable_matrix_transpose.comp (measurable_snd.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)))).prodMk
      (measurable_clrFunctional.comp
        (((PiLp.continuous_ofLp 2 _).measurable.comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hcont_phi : ∀ᵐ q ∂((gaussianEps A).prod (lawW A)),
      ContinuousAt phi (id q, Real.sqrt A.sigmaSqEps) := by
    refine ae_of_all _ fun q ↦ ?_
    refine (continuous_orderedEigenvalues_transpose_mul.comp
      (continuous_snd.comp continuous_fst)).continuousAt.prodMk ?_
    let g₁ : (EuclideanSpace ℝ (Fin k) × Matrix (Fin k) (Fin m) ℝ) × ℝ →
        (Fin k → ℝ) × Matrix (Fin k) (Fin m) ℝ × ℝ := fun x ↦ (x.1.1.ofLp, x.1.2, x.2)
    have hg₁ : Continuous g₁ :=
      ((PiLp.continuous_ofLp 2 _).comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    have hopen : IsOpen {p : (Fin k → ℝ) × Matrix (Fin k) (Fin m) ℝ × ℝ | p.2.2 ≠ 0} :=
      isOpen_ne.preimage (continuous_snd.comp continuous_snd)
    have hmem : g₁ (id q, Real.sqrt A.sigmaSqEps) ∈
        {p : (Fin k → ℝ) × Matrix (Fin k) (Fin m) ℝ × ℝ | p.2.2 ≠ 0} := by
      dsimp [g₁]; exact hsig_pos.ne'
    exact (continuousOn_clrFunctional.continuousAt (hopen.mem_nhds hmem)).comp hg₁.continuousAt
  have hphi_d := htriple_d.comp_of_ae_continuousAt_eval hphi_meas hcont_phi
  have hmap_phi :
      ((gaussianEps A).prod (lawW A)).map (phi ∘ fun q ↦ (id q, Real.sqrt A.sigmaSqEps)) =
        clrLimitJointLaw A :=
    map_gaussianEps_prod_lawW_eq_clrLimitJointLaw A
  have htarget_d : TendstoInDistribution
      (fun N (ω : ∀ N, M.Ω N) ↦
        phi ((WithLp.toLp 2 (M.psiEps N (ω N)), M.whitenRegressor N (ω N)), M.sigmaHat N (ω N)))
      atTop id (fun _ ↦ P_inf) (clrLimitJointLaw A) :=
    tendstoInDistribution_congr_target hphi_d aemeasurable_id
      (hmap_phi.trans (Measure.map_id (μ := clrLimitJointLaw A)).symm)
  refine tendstoInDistribution_of_tendstoInMeasure_sub
    (fun N (ω : ∀ N, M.Ω N) ↦
      (orderedEigenvalues (symConcMatrix (M.Z N (ω N)) (M.y N (ω N)) (M.X N (ω N)) M.beta0),
        clrStat (M.Z N (ω N)) (M.y N (ω N)) (M.X N (ω N)) M.beta0))
    id htarget_d ?_ fun N ↦ aemeasurable_eval_inf M (fun K ↦
      (measurable_orderedEigenvalues.comp_aemeasurable (aemeasurable_symConcMatrix M K)).prodMk
        (aemeasurable_clrStat M K)) N
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  have hnk_ev : ∀ᶠ N in atTop, (k : ℝ) < (M.n N : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp M.hn_tendsto).eventually_gt_atTop (k : ℝ)
  have hlim_Z := tendsto_measureReal_not_posDef_gram A
  have hlim_Om := tendsto_measureReal_not_posDef_of_tendstoInMeasure A.tildeOmegaVX_posDef
    (fun N x ↦ by
      rw [Matrix.IsHermitian, WeakIVModel.hatTildeOmegaVX_def, Matrix.conjTranspose_smul,
        star_trivial]
      congr 1
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, annihilatorMat_transpose,
        ← Matrix.mul_assoc])
    (aemeasurable_hatTildeOmegaVX M) (tendstoInMeasure_hatTildeOmegaVX A)
  have hlim_sig : Tendsto (fun N ↦ (M.P N).real {x | ¬ 0 < M.hatSigmaSq N x}) atTop (𝓝 0) := by
    have htm := (tendstoInMeasure_iff_measureReal_norm.mp (tendstoInMeasure_hatSigmaSq A))
      A.sigmaSqEps A.hsigmaSqEps_pos
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ htm
    filter_upwards with N
    have hpre : P_inf.real {ω : ∀ N, M.Ω N | A.sigmaSqEps ≤ ‖M.hatSigmaSq N (ω N) - A.sigmaSqEps‖} =
        (M.P N).real {x | A.sigmaSqEps ≤ ‖M.hatSigmaSq N x - A.sigmaSqEps‖} := by
      simp only [Measure.real]; congr 1
      exact (measurePreserving_eval_infinitePi M.P N).measure_preimage
        (((aemeasurable_hatSigmaSq M N).sub
          aemeasurable_const).norm.nullMeasurable measurableSet_Ici)
    rw [hpre]; refine measureReal_mono (fun x hx ↦ ?_) (measure_ne_top _ _)
    change A.sigmaSqEps ≤ ‖M.hatSigmaSq N x - A.sigmaSqEps‖
    rw [Real.norm_eq_abs]
    have hle_neg : A.sigmaSqEps ≤ -(M.hatSigmaSq N x - A.sigmaSqEps) := by linarith [not_lt.mp hx]
    exact hle_neg.trans (neg_le_abs _)
  have hsum_zero : Tendsto (fun N ↦
      (M.P N).real {x | ¬ ((M.Z N x)ᵀ * M.Z N x).PosDef} +
        ((M.P N).real {x | ¬ 0 < M.hatSigmaSq N x} +
          (M.P N).real {x | ¬ (M.hatTildeOmegaVX N x).PosDef})) atTop (𝓝 0) := by
    simpa only [add_zero] using hlim_Z.add (hlim_sig.add hlim_Om)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_zero
  filter_upwards [hnk_ev] with N hnk
  have heval : P_inf.real {ω : ∀ N, M.Ω N |
      ε ≤ ‖((orderedEigenvalues (symConcMatrix (M.Z N (ω N)) (M.y N (ω N)) (M.X N (ω N)) M.beta0),
          clrStat (M.Z N (ω N)) (M.y N (ω N)) (M.X N (ω N)) M.beta0) -
        phi ((WithLp.toLp 2 (M.psiEps N (ω N)), M.whitenRegressor N (ω N)),
          M.sigmaHat N (ω N))) - 0‖} =
      (M.P N).real {x |
        ε ≤ ‖((orderedEigenvalues (symConcMatrix (M.Z N x) (M.y N x) (M.X N x) M.beta0),
            clrStat (M.Z N x) (M.y N x) (M.X N x) M.beta0) -
          phi ((WithLp.toLp 2 (M.psiEps N x), M.whitenRegressor N x), M.sigmaHat N x)) - 0‖} := by
    simp only [Measure.real]; congr 1
    have hmeas_x : AEMeasurable (fun x : M.Ω N ↦
        ‖((orderedEigenvalues (symConcMatrix (M.Z N x) (M.y N x) (M.X N x) M.beta0),
            clrStat (M.Z N x) (M.y N x) (M.X N x) M.beta0) -
          phi ((WithLp.toLp 2 (M.psiEps N x), M.whitenRegressor N x),
            M.sigmaHat N x)) - 0‖) (M.P N) :=
      ((((measurable_orderedEigenvalues.comp_aemeasurable (aemeasurable_symConcMatrix M N)).prodMk
        (aemeasurable_clrStat M N)).sub
        (hphi_meas.comp_aemeasurable
          ((((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
            (aemeasurable_psiEps M N)).prodMk
            (aemeasurable_whitenRegressor M N)).prodMk
            (aemeasurable_sigmaHat M N)))).sub
        aemeasurable_const).norm
    exact (measurePreserving_eval_infinitePi M.P N).measure_preimage
      (hmeas_x.nullMeasurable measurableSet_Ici)
  dsimp only [Pi.sub_apply, Pi.zero_apply]
  rw [heval]
  refine (measureReal_mono (fun x hx ↦ ?_) (measure_ne_top _ _)).trans
    ((measureReal_union_le {x | ¬ ((M.Z N x)ᵀ * M.Z N x).PosDef}
      ({x | ¬ 0 < M.hatSigmaSq N x} ∪ {x | ¬ (M.hatTildeOmegaVX N x).PosDef})).trans
      (add_le_add le_rfl (measureReal_union_le {x | ¬ 0 < M.hatSigmaSq N x}
        {x | ¬ (M.hatTildeOmegaVX N x).PosDef})))
  by_cases hZ : ((M.Z N x)ᵀ * M.Z N x).PosDef
  · right
    by_cases hsig : 0 < M.hatSigmaSq N x
    · right
      intro hOm
      rw [WeakIVModel.hatSigmaSq_def] at hsig
      have heps_pos : 0 < (M.eps N x) ⬝ᵥ (annihilatorMat (M.Z N x)).mulVec (M.eps N x) :=
        (mul_pos_iff_of_pos_left (one_div_pos.mpr (sub_pos.mpr hnk))).mp hsig
      rw [WeakIVModel.hatTildeOmegaVX_def] at hOm
      have heq1 := (orderedEigenvalues_concMatrix_eq (M.Z N x) (M.y N x) (M.X N x) M.beta0
        hnk hZ hOm).1
      have heq2 := clrStat_eq_clrFunctional (M.Z N x) (M.X N x) hnk hZ
        (M.y_def N x) heps_pos hOm
      simp only [← WeakIVModel.hatTildeOmegaVX_def, ← WeakIVModel.hatSigmaSq_def,
        ← WeakIVModel.sigmaHat_def, ← WeakIVModel.psiEps_def,
        ← WeakIVModel.whitenRegressor_def] at heq1 heq2
      change _ ≤ ‖_‖ at hx; dsimp only [phi] at hx
      rw [← heq1, ← heq2, sub_self, sub_zero, norm_zero] at hx
      exact not_le_of_gt hε hx
    · left; exact hsig
  · left; exact hZ

/-- **Regular conditional distribution (`\label{theorem:1}`, `main.tex:98-100`)**:
under `clrLimitJointLaw A`, the conditional distribution of the second coordinate given `λ`
equals `clrLimitKernel k m M.hmk λ = clrLimitLaw k m λ` for `(lambdaLimitLaw A)`-a.e. `λ`. -/
theorem condDistrib_clrLimitJointLaw_ae_eq {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) :
    ProbabilityTheory.condDistrib Prod.snd Prod.fst (clrLimitJointLaw A) =ᵐ[lambdaLimitLaw A]
      clrLimitKernel k m M.hmk ∧
    ∀ᵐ lam ∂lambdaLimitLaw A,
      ProbabilityTheory.condDistrib Prod.snd Prod.fst (clrLimitJointLaw A) lam =
        clrLimitLaw k m lam := by
  let _ := isMarkovKernel_clrLimitKernel k m M.hmk
  have hfst : (clrLimitJointLaw A).map Prod.fst = lambdaLimitLaw A := by
    change (clrLimitJointLaw A).fst = lambdaLimitLaw A
    unfold clrLimitJointLaw
    exact Measure.fst_compProd (lambdaLimitLaw A) (clrLimitKernel k m M.hmk)
  have hcomp : (clrLimitJointLaw A).map (fun p ↦ (p.1, p.2)) =
      ((clrLimitJointLaw A).map Prod.fst) ⊗ₘ (clrLimitKernel k m M.hmk) := by
    rw [hfst, show (fun p : (Fin m → ℝ) × ℝ ↦ (p.1, p.2)) = id from rfl, Measure.map_id]
    rfl
  have hcond_raw := ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    measurable_fst measurable_snd hcomp
  have hcond :
      ProbabilityTheory.condDistrib Prod.snd Prod.fst (clrLimitJointLaw A) =ᵐ[lambdaLimitLaw A]
        clrLimitKernel k m M.hmk := by
    rwa [hfst] at hcond_raw
  refine ⟨hcond, ?_⟩
  filter_upwards [hcond, ae_nonneg_monotone_lambdaLimitLaw A] with lam h1 ⟨hnn, hmono⟩
  rw [h1, clrLimitKernel_apply_of_monotone k m M.hmk hnn hmono]

/-- **Corollary 1 (`\label{cor:1}`, `main.tex:205-215`)**: for `m = 1` (`1 ≤ k`), for
`(lambdaLimitLaw A)`-almost every `λ : Fin 1 → ℝ`, the conditional asymptotic distribution of the
CLR statistic equals Moreira's (2003) distribution `moreiraLimitLaw k (λ 0)`. -/
theorem cor_1_moreira_limit {k : ℕ} {M : WeakIVModel.{u} k 1} (A : WeakIVAssumption M) :
    ∀ᵐ lam ∂lambdaLimitLaw A,
      clrLimitKernel k 1 M.hmk lam = moreiraLimitLaw k (lam 0) := by
  filter_upwards [ae_nonneg_monotone_lambdaLimitLaw A] with lam ⟨hnn, hmono⟩
  rw [clrLimitKernel_apply_of_monotone k 1 M.hmk hnn hmono]
  exact clrLimitLaw_finOne_eq_moreiraLimitLaw k M.hmk (hnn 0)

/-- **Corollary 2 (`\label{cor:2}`, `main.tex:227-261`)**: for general `0 < m ≤ k`, for
`(lambdaLimitLaw A)`-almost every `λ : Fin m → ℝ`, the conditional asymptotic distribution of the
CLR statistic is first-order stochastically dominated by Kleibergen's (2007) upper-bound
distribution `kleibergenUpperLaw k m (λ 0)`. -/
theorem cor_2_kleibergen_upper_bound {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) :
    ∀ᵐ lam ∂lambdaLimitLaw A,
      ProbabilityTheory.IsStochasticallyDominated
        (clrLimitKernel k m M.hmk lam) (kleibergenUpperLaw k m (lam ⟨0, M.hm_pos⟩)) := by
  filter_upwards [ae_nonneg_monotone_lambdaLimitLaw A] with lam ⟨hnn, hmono⟩
  rw [clrLimitKernel_apply_of_monotone k m M.hmk hnn hmono]
  exact clrLimitLaw_isStochasticallyDominated_kleibergenUpperLaw k m M.hm_pos M.hmk hnn hmono

/-! ### Section 4: Rotational Invariance (`§4`, `main.tex:324-325`) and Cochran Scaling Erratum -/

/-- Population concentration matrix `μ̃ = Ω̃_{V_X}⁻¹ Π₀ᵀ Q Π₀` (`§4`, `main.tex:324`). -/
@[expose] def tildeMu {k m : ℕ} {M : WeakIVModel.{u} k m} (A : WeakIVAssumption M) :
    Matrix (Fin m) (Fin m) ℝ :=
  A.tildeOmegaVX⁻¹ * M.Pi0ᵀ * A.Q * M.Pi0

lemma tildeMu_def {k m : ℕ} {M : WeakIVModel.{u} k m} (A : WeakIVAssumption M) :
    tildeMu A = A.tildeOmegaVX⁻¹ * M.Pi0ᵀ * A.Q * M.Pi0 := rfl

/-- Characteristic polynomial equality `(μ̃).charpoly = ((meanW A)ᵀ * meanW A).charpoly`
(`§4`, `main.tex:324-325`). -/
theorem charpoly_tildeMu_eq {k m : ℕ} {M : WeakIVModel.{u} k m} (A : WeakIVAssumption M) :
    (tildeMu A).charpoly = ((meanW A)ᵀ * meanW A).charpoly := by
  have hQ_tr : (CFC.sqrt A.Q)ᵀ = CFC.sqrt A.Q := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact A.hQ_posDef.posDef_cfc_sqrt.isHermitian.eq
  have hQ_sq : CFC.sqrt A.Q * CFC.sqrt A.Q = A.Q :=
    CFC.sqrt_mul_sqrt_self A.Q A.hQ_posDef.posSemidef.nonneg
  have hOm_tr : (CFC.sqrt A.tildeOmegaVX)⁻¹ᵀ = (CFC.sqrt A.tildeOmegaVX)⁻¹ :=
    A.tildeOmegaVX_posDef.inv_cfc_sqrt_transpose
  have hOm_sq :
      (CFC.sqrt A.tildeOmegaVX)⁻¹ * (CFC.sqrt A.tildeOmegaVX)⁻¹ = A.tildeOmegaVX⁻¹ := by
    simpa only [hOm_tr] using A.tildeOmegaVX_posDef.inv_cfc_sqrt_mul_transpose
  have hW : (meanW A)ᵀ * meanW A =
      (CFC.sqrt A.tildeOmegaVX)⁻¹ * (M.Pi0ᵀ * A.Q * M.Pi0) * (CFC.sqrt A.tildeOmegaVX)⁻¹ := by
    simp only [meanW_def, Matrix.transpose_mul, hOm_tr, hQ_tr, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt A.Q), hQ_sq]
  rw [hW, Matrix.charpoly_mul_comm _ (CFC.sqrt A.tildeOmegaVX)⁻¹,
    ← Matrix.mul_assoc (CFC.sqrt A.tildeOmegaVX)⁻¹,
    ← Matrix.mul_assoc ((CFC.sqrt A.tildeOmegaVX)⁻¹ * (CFC.sqrt A.tildeOmegaVX)⁻¹),
    hOm_sq]
  simp only [tildeMu, Matrix.mul_assoc]

/-- Canonical `k × m` singular-value diagonal matrix with singular values `√(λ_{m-1-j})` built
from ordered nonnegative eigenvalues `λ₀ ≤ λ₁ ≤ … ≤ λ_{m-1}` (`§4`, `main.tex:324-325`). -/
@[expose] def canonicalSigmaMatrix (k m : ℕ) (lam : Fin m → ℝ) : Matrix (Fin k) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then Real.sqrt (lam j.rev) else 0

lemma canonicalSigmaMatrix_def (k m : ℕ) (lam : Fin m → ℝ) :
    canonicalSigmaMatrix k m lam =
      Matrix.of fun i j ↦ if i.1 = j.1 then Real.sqrt (lam j.rev) else 0 := rfl

/-- **Rotational reduction of the limiting concentration-eigenvalue distribution (`§4`,
`main.tex:324-325`)**: `lambdaLimitLaw A` equals the eigenvalue law of `Wᵀ W` when `W` has
mean `canonicalSigmaMatrix k m (orderedEigenvalues ((meanW A)ᵀ * meanW A))` and standard Gaussian
entries `I_{km}`. -/
theorem lambdaLimitLaw_eq_sigmaDiag {k m : ℕ} {M : WeakIVModel.{u} k m} (A : WeakIVAssumption M) :
    lambdaLimitLaw A =
      ((ProbabilityTheory.multivariateGaussian
          (WithLp.toLp 2 fun p : Fin k × Fin m ↦
            canonicalSigmaMatrix k m (orderedEigenvalues ((meanW A)ᵀ * meanW A)) p.1 p.2)
          (1 : Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ)).map
        fun w : EuclideanSpace ℝ (Fin k × Fin m) ↦ Matrix.of fun i j ↦ w.ofLp (i, j)).map
        fun W : Matrix (Fin k) (Fin m) ℝ ↦ orderedEigenvalues (Wᵀ * W) := by
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD (meanW A)
  rcases hD with ⟨hU, hV, hs_nn, hs_anti, hmean⟩
  have hUTU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hU
  have hUUT : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp hU
  have hVTV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hV
  let d : Fin m → ℝ :=
    fun j ↦ (D.s ⟨j.1, Nat.lt_min.2 ⟨lt_of_lt_of_le j.2 M.hmk, j.2⟩⟩) ^ 2
  have hsig_sq : D.sigmaMatrixᵀ * D.sigmaMatrix = Matrix.diagonal d := by
    ext j1 j2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply,
      Matrix.diagonal_apply]
    by_cases hj : j1 = j2
    · subst hj
      let i0 : Fin k := ⟨j1.1, lt_of_lt_of_le j1.2 M.hmk⟩
      rw [Finset.sum_eq_single i0]
      · simp [i0, d, sq]
      · intro i _ hi
        have hne : i.1 ≠ j1.1 := fun h ↦ hi (Fin.ext h)
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ i0) hmem
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi1 : i.1 = j1.1
      · have hi2 : i.1 ≠ j2.1 := fun h ↦ hj (Fin.ext (hi1.symm.trans h))
        simp [dite_eq_right hi2]
      · simp [hi1]
  have hWW : (meanW A)ᵀ * meanW A = D.V * Matrix.diagonal d * D.Vᵀ := by
    rw [hmean, Matrix.FullSVD.eval_def]
    calc (D.U * D.sigmaMatrix * D.Vᵀ)ᵀ * (D.U * D.sigmaMatrix * D.Vᵀ)
        = D.V * D.sigmaMatrixᵀ * (D.Uᵀ * D.U) * (D.sigmaMatrix * D.Vᵀ) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = D.V * (D.sigmaMatrixᵀ * D.sigmaMatrix) * D.Vᵀ := by
            rw [hUTU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.V * Matrix.diagonal d * D.Vᵀ := by rw [hsig_sq]
  let J : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r c ↦ if r = c.rev then 1 else 0
  have hJTJ : Jᵀ * J = 1 := by
    ext a b
    simp only [J, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp [Fin.rev_involutive.injective.eq_iff]
  have hJ_diag : Jᵀ * Matrix.diagonal d * J = Matrix.diagonal (d ∘ Fin.rev) := by
    ext a b
    simp only [J, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Function.comp_apply]
    rw [Finset.sum_eq_single b.rev]
    · rw [Finset.sum_eq_single a.rev]
      · by_cases hab : a = b
        · subst hab; simp
        · have hrev : a.rev ≠ b.rev := fun h ↦ hab (Fin.rev_inj.mp h)
          simp [hab, hrev]
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hVJ_orth : (D.V * J)ᵀ * (D.V * J) = 1 := by
    rw [Matrix.transpose_mul]
    calc Jᵀ * D.Vᵀ * (D.V * J) = Jᵀ * (D.Vᵀ * D.V) * J := by simp only [Matrix.mul_assoc]
      _ = Jᵀ * J := by rw [hVTV, Matrix.mul_one]
      _ = 1 := hJTJ
  have hVJ_conj : (D.V * J)ᵀ * ((meanW A)ᵀ * meanW A) * (D.V * J) =
      Matrix.diagonal (d ∘ Fin.rev) := by
    rw [hWW, Matrix.transpose_mul]
    calc Jᵀ * D.Vᵀ * (D.V * Matrix.diagonal d * D.Vᵀ) * (D.V * J)
        = Jᵀ * ((D.Vᵀ * D.V) * Matrix.diagonal d * (D.Vᵀ * D.V)) * J := by
            simp only [Matrix.mul_assoc]
      _ = Jᵀ * Matrix.diagonal d * J := by rw [hVTV, Matrix.one_mul, Matrix.mul_one]
      _ = Matrix.diagonal (d ∘ Fin.rev) := hJ_diag
  have hd_mono : Monotone (d ∘ Fin.rev) := by
    intro i j hij
    have hrev_le : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
    have hs_le : D.s ⟨i.rev.1, Nat.lt_min.2 ⟨lt_of_lt_of_le i.rev.2 M.hmk, i.rev.2⟩⟩ ≤
        D.s ⟨j.rev.1, Nat.lt_min.2 ⟨lt_of_lt_of_le j.rev.2 M.hmk, j.rev.2⟩⟩ :=
      hs_anti (Fin.mk_le_mk.mpr (Fin.val_le_of_le hrev_le))
    have hnn := hs_nn ⟨i.rev.1, Nat.lt_min.2 ⟨lt_of_lt_of_le i.rev.2 M.hmk, i.rev.2⟩⟩
    dsimp only [Function.comp_apply, d]
    nlinarith
  have hH : ((meanW A)ᵀ * meanW A).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self (meanW A)).isHermitian
  have hlam_eq : orderedEigenvalues ((meanW A)ᵀ * meanW A) = d ∘ Fin.rev := by
    rw [← orderedEigenvalues_orthogonal_conj hH hVJ_orth,
      hVJ_conj, orderedEigenvalues_diagonal_eq hd_mono]
  have hsig_eq :
      D.sigmaMatrix = canonicalSigmaMatrix k m (orderedEigenvalues ((meanW A)ᵀ * meanW A)) := by
    ext i j
    simp only [Matrix.FullSVD.sigmaMatrix_apply, canonicalSigmaMatrix, Matrix.of_apply]
    split_ifs with h
    · have hj_eq : j.rev.rev = j := Fin.rev_rev j
      have hval : orderedEigenvalues ((meanW A)ᵀ * meanW A) j.rev =
          (D.s ⟨j.1, Nat.lt_min.2 ⟨lt_of_lt_of_le j.2 M.hmk, j.2⟩⟩) ^ 2 := by
        rw [hlam_eq, Function.comp_apply, hj_eq]
      rw [hval, Real.sqrt_sq (hs_nn _)]
      congr 1; exact Fin.ext h
    · rfl
  let unvec : EuclideanSpace ℝ (Fin k × Fin m) → Matrix (Fin k) (Fin m) ℝ :=
    fun w ↦ Matrix.of fun i j ↦ w.ofLp (i, j)
  let rotW : Matrix (Fin k) (Fin m) ℝ → Matrix (Fin k) (Fin m) ℝ := fun W ↦ D.Uᵀ * W * D.V
  let Krot : Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ :=
    Matrix.of fun row col ↦ D.U col.1 row.1 * D.V col.2 row.2
  have hKrot_cov :
      Krot * (1 : Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ) * Krotᵀ = 1 := by
    rw [Matrix.mul_one]
    ext ⟨r1, c1⟩ ⟨r2, c2⟩
    simp only [Krot, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    have hsep :
        (∑ x : Fin k, ∑ y : Fin m, (D.U x r1 * D.V y c1) * (D.U x r2 * D.V y c2)) =
          (∑ x : Fin k, D.U x r1 * D.U x r2) * (∑ y : Fin m, D.V y c1 * D.V y c2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    have hUr := congrFun (congrFun hUTU r1) r2
    have hVc := congrFun (congrFun hVTV c1) c2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hUr hVc
    rw [hsep, hUr, hVc]
    by_cases hr : r1 = r2 <;> by_cases hc : c1 = c2 <;> simp [hr, hc]
  have hrot_unvec (w : EuclideanSpace ℝ (Fin k × Fin m)) :
      rotW (unvec w) = unvec (Krot.toEuclideanLin w + 0) := by
    ext r c
    dsimp only [rotW, unvec]
    rw [Matrix.of_apply, PiLp.add_apply, PiLp.zero_apply, add_zero]
    simp only [Krot, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.of_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun r' _ ↦ by ring
  have hmean_rot :
      Krot.toEuclideanLin (WithLp.toLp 2 fun p : Fin k × Fin m ↦ meanW A p.1 p.2) + 0 =
        WithLp.toLp 2 fun p : Fin k × Fin m ↦
          canonicalSigmaMatrix k m (orderedEigenvalues ((meanW A)ᵀ * meanW A)) p.1 p.2 := by
    have hmat_rot : rotW (unvec (WithLp.toLp 2 fun p : Fin k × Fin m ↦ meanW A p.1 p.2)) =
        D.sigmaMatrix := by
      have hunvec :
          unvec (WithLp.toLp 2 fun p : Fin k × Fin m ↦ meanW A p.1 p.2) = meanW A := by
        ext i j; simp [unvec]
      rw [hunvec]
      dsimp only [rotW]
      rw [hmean, Matrix.FullSVD.eval_def]
      calc D.Uᵀ * (D.U * D.sigmaMatrix * D.Vᵀ) * D.V
          = (D.Uᵀ * D.U) * D.sigmaMatrix * (D.Vᵀ * D.V) := by simp only [Matrix.mul_assoc]
        _ = D.sigmaMatrix := by rw [hUTU, hVTV, Matrix.one_mul, Matrix.mul_one]
    have h1 := hrot_unvec (WithLp.toLp 2 fun p : Fin k × Fin m ↦ meanW A p.1 p.2)
    rw [hmat_rot, hsig_eq] at h1
    ext ⟨r, c⟩
    simpa only [unvec, Matrix.of_apply, WithLp.ofLp_toLp] using (congrFun (congrFun h1 r) c).symm
  have heig_rot (W : Matrix (Fin k) (Fin m) ℝ) :
      orderedEigenvalues ((rotW W)ᵀ * rotW W) = orderedEigenvalues (Wᵀ * W) := by
    have hmat : (rotW W)ᵀ * rotW W = D.Vᵀ * (Wᵀ * W) * D.V := by
      dsimp only [rotW]
      calc (D.Uᵀ * W * D.V)ᵀ * (D.Uᵀ * W * D.V)
          = D.Vᵀ * (Wᵀ * (D.U * D.Uᵀ) * W) * D.V := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = D.Vᵀ * (Wᵀ * W) * D.V := by rw [hUUT, Matrix.mul_one]
    have hW_herm : (Wᵀ * W).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.posSemidef_conjTranspose_mul_self W).isHermitian
    rw [hmat]
    exact orderedEigenvalues_orthogonal_conj hW_herm hVTV
  have hlaw_rot :
      (lawW A).map rotW =
        (ProbabilityTheory.multivariateGaussian
          (WithLp.toLp 2 fun p : Fin k × Fin m ↦
            canonicalSigmaMatrix k m (orderedEigenvalues ((meanW A)ᵀ * meanW A)) p.1 p.2)
          (1 : Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ)).map unvec := by
    have hcont_unvec : Continuous unvec :=
      continuous_matrix fun i j ↦ (continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 _)
    have hcont_rot : Continuous rotW :=
      continuous_matrix fun i j ↦ by simp only [rotW, Matrix.mul_apply]; fun_prop
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (WithLp.toLp 2 fun p : Fin k × Fin m ↦ meanW A p.1 p.2)
      Matrix.PosSemidef.one Krot 0
    rw [hKrot_cov, hmean_rot] at haff
    rw [lawW_def, Measure.map_map hcont_rot.measurable hcont_unvec.measurable,
      show rotW ∘ unvec = unvec ∘ (fun x ↦ Krot.toEuclideanLin x + 0) from funext hrot_unvec,
      ← Measure.map_map hcont_unvec.measurable (by fun_prop), gaussianW_def, haff]
  have heig_meas : Measurable (fun W : Matrix (Fin k) (Fin m) ℝ ↦ orderedEigenvalues (Wᵀ * W)) :=
    continuous_orderedEigenvalues_transpose_mul.measurable
  have hcont_rot : Continuous rotW :=
    continuous_matrix fun i j ↦ by simp only [rotW, Matrix.mul_apply]; fun_prop
  calc lambdaLimitLaw A
      = (lawW A).map fun W ↦ orderedEigenvalues (Wᵀ * W) := rfl
    _ = (lawW A).map fun W ↦ orderedEigenvalues ((rotW W)ᵀ * rotW W) := by
          congr 1; exact (funext heig_rot).symm
    _ = ((lawW A).map rotW).map fun W ↦ orderedEigenvalues (Wᵀ * W) :=
          (Measure.map_map heig_meas hcont_rot.measurable).symm
    _ = ((ProbabilityTheory.multivariateGaussian
            (WithLp.toLp 2 fun p : Fin k × Fin m ↦
              canonicalSigmaMatrix k m (orderedEigenvalues ((meanW A)ᵀ * meanW A)) p.1 p.2)
            (1 : Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ)).map unvec).map
          fun W ↦ orderedEigenvalues (Wᵀ * W) := by rw [hlaw_rot]

/-- **Rotational invariance of `lambdaLimitLaw` (`§4`, `main.tex:324-325`)**: for fixed `(k, m)`,
if two weak-IV setups have the same concentration characteristic polynomial `(tildeMu A).charpoly`
(equivalently, the same eigenvalues of `μ̃`), then their limiting concentration-eigenvalue laws
coincide. -/
theorem lambdaLimitLaw_eq_of_tildeMu_charpoly_eq {k m : ℕ}
    {M₁ : WeakIVModel.{u} k m} (A₁ : WeakIVAssumption M₁)
    {M₂ : WeakIVModel.{v} k m} (A₂ : WeakIVAssumption M₂)
    (hchar : (tildeMu A₁).charpoly = (tildeMu A₂).charpoly) :
    lambdaLimitLaw A₁ = lambdaLimitLaw A₂ := by
  have hH1 : ((meanW A₁)ᵀ * meanW A₁).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self (meanW A₁)).isHermitian
  have hH2 : ((meanW A₂)ᵀ * meanW A₂).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self (meanW A₂)).isHermitian
  have heig : orderedEigenvalues ((meanW A₁)ᵀ * meanW A₁) =
      orderedEigenvalues ((meanW A₂)ᵀ * meanW A₂) :=
    orderedEigenvalues_eq_of_charpoly_eq hH1 hH2
      ((charpoly_tildeMu_eq A₁).symm.trans (hchar.trans (charpoly_tildeMu_eq A₂)))
  rw [lambdaLimitLaw_eq_sigmaDiag A₁, lambdaLimitLaw_eq_sigmaDiag A₂, heig]

/-- **Rotational invariance of `clrLimitJointLaw` and the marginal CLR limit (`§4`,
`main.tex:324-325`)**: for fixed `(k, m)`, if `(tildeMu A₁).charpoly = (tildeMu A₂).charpoly`,
then `clrLimitJointLaw A₁ = clrLimitJointLaw A₂` and the unconditional asymptotic CLR
distributions agree. -/
theorem clrLimitJointLaw_eq_of_tildeMu_charpoly_eq {k m : ℕ}
    {M₁ : WeakIVModel.{u} k m} (A₁ : WeakIVAssumption M₁)
    {M₂ : WeakIVModel.{v} k m} (A₂ : WeakIVAssumption M₂)
    (hchar : (tildeMu A₁).charpoly = (tildeMu A₂).charpoly) :
    clrLimitJointLaw A₁ = clrLimitJointLaw A₂ ∧
      (clrLimitJointLaw A₁).map Prod.snd = (clrLimitJointLaw A₂).map Prod.snd := by
  have hlam := lambdaLimitLaw_eq_of_tildeMu_charpoly_eq A₁ A₂ hchar
  have hjoint : clrLimitJointLaw A₁ = clrLimitJointLaw A₂ := by
    simp only [clrLimitJointLaw, hlam]
  exact ⟨hjoint, congrArg (Measure.map Prod.snd) hjoint⟩

/-- **Source erratum counterexample (`main.tex:201`)**: the proof of Theorem 1 writes
`Ψ_ε / σ_ε² ~ N(0, I_k)` instead of `Ψ_ε / σ_ε ~ N(0, I_k)` when `Ψ_ε ~ N(0, σ_ε² I_k)`.
For any `k > 0` and `σ_ε² = 2`, scaling `N(0, 2 • I_k)` by `2⁻¹` yields covariance
`(1 / 2 : ℝ) • I_k ≠ I_k`, whereas scaling by `(√2)⁻¹` yields `N(0, I_k)`. -/
theorem erratum_201_cochran_scaling_counterexample {k : ℕ} (hk : 0 < k) :
    let μ : Measure (EuclideanSpace ℝ (Fin k)) :=
      ProbabilityTheory.multivariateGaussian 0 ((2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ))
    μ.map (fun z : EuclideanSpace ℝ (Fin k) ↦ (2 : ℝ)⁻¹ • z) ≠
      ProbabilityTheory.multivariateGaussian 0 1 ∧
    μ.map (fun z : EuclideanSpace ℝ (Fin k) ↦ (Real.sqrt 2)⁻¹ • z) =
      ProbabilityTheory.multivariateGaussian 0 1 := by
  intro μ
  have hS : ((2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by norm_num)
  have hbad :
      μ.map (fun z : EuclideanSpace ℝ (Fin k) ↦ (2 : ℝ)⁻¹ • z) =
        ProbabilityTheory.multivariateGaussian 0
          ((1 / 2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)) := by
    have haff := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin k)) hS 0 (2 : ℝ)⁻¹
    have hcov : ((2 : ℝ)⁻¹) ^ 2 • ((2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)) =
        (1 / 2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
      rw [smul_smul]; norm_num
    simpa only [zero_add, smul_zero, hcov] using haff
  have hgood :
      μ.map (fun z : EuclideanSpace ℝ (Fin k) ↦ (Real.sqrt 2)⁻¹ • z) =
        ProbabilityTheory.multivariateGaussian 0 1 := by
    have haff := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin k)) hS 0 (Real.sqrt 2)⁻¹
    have hcov : ((Real.sqrt 2)⁻¹) ^ 2 • ((2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)) =
        (1 : Matrix (Fin k) (Fin k) ℝ) := by
      rw [smul_smul, inv_pow, Real.sq_sqrt (by norm_num), inv_mul_cancel₀ (by norm_num), one_smul]
    simpa only [zero_add, smul_zero, hcov] using haff
  refine ⟨fun heq ↦ ?_, hgood⟩
  rw [hbad] at heq
  have hcov := congrArg TauCeti.covMatrix heq
  rw [TauCeti.Probability.covMatrix_multivariateGaussian 0
      (Matrix.PosSemidef.one.smul (by norm_num)),
    TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one] at hcov
  have hentry := congrFun (congrFun hcov ⟨0, hk⟩) ⟨0, hk⟩
  simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at hentry
  norm_num at hentry

end

end Papers.arxiv_2509_04144
