module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. E. Egwe, "Invariant Differential
   Operators on the Heisenberg Group", arXiv:2512.11806, https://arxiv.org/abs/2512.11806.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11806.Solvability
public import PaperLib.Analysis.FockSpace.ProductFock

import PaperLib.Analysis.FockSpace.OrthogonalBergman
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Complex Lie Brackets, Full Bargmann–Fock Basis, Sublaplacian Symmetries, and 1D Action

This module completes the remaining structural statements in `Invariant_DOP_Hn.tex` §§1–3
(`arXiv:2512.11806`):
1. Remaining complex Lie algebra commutation relations (`L94`): `[Z_j, Z_k] = 0`,
   `[\bar Z_j, \bar Z_k] = 0`, `[Z_j, T] = 0`, and `[\bar Z_j, T] = 0`.
2. Multidimensional Bargmann–Fock isometric equivalence `fockSpaceEquiv` with
   `Complex.MultiBargmannFockSpace (2 * |lam|) r`, yielding the full Hilbert basis
   `fockOrthonormalMonomialBasis` (`L103–104`).
3. Carnot homogeneity `isHomogeneous_subLaplacian` for arbitrary `α : ℂ` and invariance of
   `heisenbergLaplacian n` and `subLaplacian n α` under `unitaryRotationAut U` (`L143`).
4. Local solvability `isLocallySolvableAt_heisenbergLaplacian` of `heisenbergLaplacian n`
   (`L161` consequence of the `(3.3)` erratum, since `Δ_{\mathbb{H}_n} = -4 \mathcal{L}_0`).
5. Infinitesimal action of the 1D character representations `heisenbergChar` (`L181–182`).

## Main declarations

- `pdoZ_comm`, `pdoZBar_comm`, `pdoZ_pdoT_comm`, `pdoZBar_pdoT_comm`: complex Lie brackets (`L94`).
- `fockSpaceEquiv`, `fockOrthonormalMonomialBasis`, `coe_fockOrthonormalMonomialBasis`:
  complete orthonormal basis of `FockSpace r lam` (`L103–104`).
- `isHomogeneous_subLaplacian`, `heisenbergLaplacian_apply_comp_unitaryRotationAut`,
  `subLaplacian_apply_comp_unitaryRotationAut`: homogeneity and unitary invariance (`L143`).
- `isLocallySolvableAt_heisenbergLaplacian`: local solvability of $\Delta_{\mathbb{H}_n}$.
- `charParam`, `leftXC_heisenbergChar`, `leftYC_heisenbergChar`, `vertTC_heisenbergChar`:
  infinitesimal generators of the 1D character representations (`L181–182`).

## Source correspondence

- `Invariant_DOP_Hn.tex` §§1–3 (`arXiv:2512.11806`, L94, L103–104, L143, L161, L181–182).

## Formalization Notes

- `isLocallySolvableAt_heisenbergLaplacian` complements `lewyFactor_prod_ne_heisenbergLaplacian`
  (`NonSolvability.lean`) by proving that $\Delta_{\mathbb{H}_n} = -4\mathcal{L}_0$ is locally
  solvable everywhere on `CRHeisenberg n` ($n \ge 1$), confirming that the remark at `L161`
  depends on the `(3.3)` factorization discrepancy.
-/

noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Real Topology ComplexConjugate ContDiff

public section

namespace Papers.arxiv_2512_11806

/-! ### 1. Remaining Complex Lie Bracket Relations (`L94`) -/

section ComplexBrackets

/-- Complex Lie bracket `[Z_j, Z_k] = 0` in `LeftInvariantPDO n` (`Invariant_DOP_Hn.tex`,
`L94`). -/
theorem pdoZ_comm {n : ℕ} (j k : Fin n) : pdoZ j * pdoZ k = pdoZ k * pdoZ j := by
  have hXY : pdoX j * pdoY k + pdoY j * pdoX k = pdoX k * pdoY j + pdoY k * pdoX j := by
    have h1 := pdoY_mul_pdoX_sub j k
    have h2 := pdoY_mul_pdoX_sub k j
    by_cases hjk : j = k
    · subst hjk; rfl
    · have hkj : k ≠ j := Ne.symm hjk
      simp only [hjk, hkj, ↓reduceIte, zero_smul, sub_eq_zero] at h1 h2
      rw [h1, h2, add_comm]
  have hII : Complex.I • (Complex.I • (pdoY j * pdoY k)) = -(pdoY j * pdoY k) := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hII' : Complex.I • (Complex.I • (pdoY k * pdoY j)) = -(pdoY k * pdoY j) := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hA : (pdoX j - Complex.I • pdoY j) * (pdoX k - Complex.I • pdoY k) =
      (pdoX j * pdoX k - pdoY j * pdoY k) -
        Complex.I • (pdoX j * pdoY k + pdoY j * pdoX k) := by
    simp only [sub_mul, mul_sub, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
    rw [hII]
    module
  have hB : (pdoX k - Complex.I • pdoY k) * (pdoX j - Complex.I • pdoY j) =
      (pdoX k * pdoX j - pdoY k * pdoY j) -
        Complex.I • (pdoX k * pdoY j + pdoY k * pdoX j) := by
    simp only [sub_mul, mul_sub, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
    rw [hII']
    module
  simp_rw [pdoZ_def]
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, hA,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, hB,
    pdoX_comm j k, pdoY_comm j k, hXY]

/-- Complex Lie bracket `[\bar Z_j, \bar Z_k] = 0` in `LeftInvariantPDO n`
(`Invariant_DOP_Hn.tex`, `L94`). -/
theorem pdoZBar_comm {n : ℕ} (j k : Fin n) :
    pdoZBar j * pdoZBar k = pdoZBar k * pdoZBar j := by
  have hXY : pdoX j * pdoY k + pdoY j * pdoX k = pdoX k * pdoY j + pdoY k * pdoX j := by
    have h1 := pdoY_mul_pdoX_sub j k
    have h2 := pdoY_mul_pdoX_sub k j
    by_cases hjk : j = k
    · subst hjk; rfl
    · have hkj : k ≠ j := Ne.symm hjk
      simp only [hjk, hkj, ↓reduceIte, zero_smul, sub_eq_zero] at h1 h2
      rw [h1, h2, add_comm]
  have hII : Complex.I • (Complex.I • (pdoY j * pdoY k)) = -(pdoY j * pdoY k) := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hII' : Complex.I • (Complex.I • (pdoY k * pdoY j)) = -(pdoY k * pdoY j) := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hA : (pdoX j + Complex.I • pdoY j) * (pdoX k + Complex.I • pdoY k) =
      (pdoX j * pdoX k - pdoY j * pdoY k) +
        Complex.I • (pdoX j * pdoY k + pdoY j * pdoX k) := by
    simp only [add_mul, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_add]
    rw [hII]
    module
  have hB : (pdoX k + Complex.I • pdoY k) * (pdoX j + Complex.I • pdoY j) =
      (pdoX k * pdoX j - pdoY k * pdoY j) +
        Complex.I • (pdoX k * pdoY j + pdoY k * pdoX j) := by
    simp only [add_mul, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_add]
    rw [hII']
    module
  simp_rw [pdoZBar_def]
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, hA,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, hB,
    pdoX_comm j k, pdoY_comm j k, hXY]

/-- Central complex Lie bracket `[Z_j, T] = 0` in `LeftInvariantPDO n`
(`Invariant_DOP_Hn.tex`, `L94`). -/
theorem pdoZ_pdoT_comm {n : ℕ} (j : Fin n) : pdoZ j * pdoT n = pdoT n * pdoZ j := by
  rw [pdoZ_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, sub_mul, mul_sub,
    pdoX_pdoT_comm j, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, pdoY_pdoT_comm j]

/-- Central complex Lie bracket `[\bar Z_j, T] = 0` in `LeftInvariantPDO n`
(`Invariant_DOP_Hn.tex`, `L94`). -/
theorem pdoZBar_pdoT_comm {n : ℕ} (j : Fin n) :
    pdoZBar j * pdoT n = pdoT n * pdoZBar j := by
  rw [pdoZBar_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, add_mul, mul_add,
    pdoX_pdoT_comm j, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, pdoY_pdoT_comm j]

end ComplexBrackets

/-! ### 2. Full Bargmann–Fock Hilbert Basis (`L103–104`) -/

section BargmannFockBasis

private def finMeasEquiv (r : ℕ) : EuclideanSpace ℂ (Fin r) ≃ᵐ (Fin r → ℂ) :=
  (MeasurableEquiv.toLp 2 (Fin r → ℂ)).symm

private lemma measurePreserving_finMeasEquiv (r : ℕ) :
    MeasurePreserving (finMeasEquiv r) (volume : Measure (EuclideanSpace ℂ (Fin r))) volume :=
  PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin r ↦ ℂ)

private def finToEuclidCLM (r : ℕ) : (Fin r → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin r) :=
  (WithLp.linearEquiv 2 ℂ (Fin r → ℂ)).symm.toContinuousLinearEquiv.toContinuousLinearMap

private def euclidToFinCLM (r : ℕ) : EuclideanSpace ℂ (Fin r) →L[ℂ] (Fin r → ℂ) :=
  (WithLp.linearEquiv 2 ℂ (Fin r → ℂ)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma finToEuclidCLM_eq_symm (r : ℕ) (w : Fin r → ℂ) :
    finToEuclidCLM r w = (finMeasEquiv r).symm w := rfl

private lemma euclidToFinCLM_eq (r : ℕ) (z : EuclideanSpace ℂ (Fin r)) :
    euclidToFinCLM r z = finMeasEquiv r z := rfl

private lemma norm_sq_finMeasEquiv_symm (r : ℕ) (w : Fin r → ℂ) :
    ‖(finMeasEquiv r).symm w‖ ^ 2 = ∑ j : Fin r, ‖w j‖ ^ 2 := by
  simpa [finMeasEquiv, Real.norm_eq_abs] using
    EuclideanSpace.norm_sq_eq ((finMeasEquiv r).symm w)

private lemma fockMulti_integrand_eq (r : ℕ) (lam : ℝ) (F : EuclideanSpace ℂ (Fin r) → ℂ)
    (w : Fin r → ℂ) :
    (2 * |lam| / Real.pi) ^ r *
        (Real.exp (-(2 * |lam|) * ∑ j : Fin r, ‖w j‖ ^ 2) *
          ‖((Real.sqrt (Real.pi / 2) ^ r : ℝ) : ℂ) * F (finToEuclidCLM r w)‖ ^ 2) =
      (|lam| ^ r * Real.exp (-2 * |lam| * ‖(finMeasEquiv r).symm w‖ ^ 2)) •
        ‖F ((finMeasEquiv r).symm w)‖ ^ 2 := by
  rw [finToEuclidCLM_eq_symm, norm_sq_finMeasEquiv_symm]
  simp only [smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) r), mul_pow]
  have hsq : (Real.sqrt (Real.pi / 2) ^ r) ^ 2 = (Real.pi / 2) ^ r := by
    rw [← pow_mul, mul_comm r 2, pow_mul, Real.sq_sqrt (by positivity : 0 ≤ Real.pi / 2)]
  have hpi : (2 * |lam| / Real.pi) ^ r * (Real.pi / 2) ^ r = |lam| ^ r := by
    rw [← mul_pow]; congr 1; field_simp [Real.pi_pos.ne']
  rw [hsq, show -(2 * |lam|) * ∑ j : Fin r, ‖w j‖ ^ 2 = -2 * |lam| * ∑ j : Fin r, ‖w j‖ ^ 2 by ring]
  calc (2 * |lam| / Real.pi) ^ r *
        (Real.exp (-2 * |lam| * ∑ j : Fin r, ‖w j‖ ^ 2) *
          ((Real.pi / 2) ^ r * ‖F ((finMeasEquiv r).symm w)‖ ^ 2))
      = ((2 * |lam| / Real.pi) ^ r * (Real.pi / 2) ^ r) *
          Real.exp (-2 * |lam| * ∑ j : Fin r, ‖w j‖ ^ 2) *
          ‖F ((finMeasEquiv r).symm w)‖ ^ 2 := by ring
    _ = |lam| ^ r * Real.exp (-2 * |lam| * ∑ j : Fin r, ‖w j‖ ^ 2) *
          ‖F ((finMeasEquiv r).symm w)‖ ^ 2 := by rw [hpi]

private lemma memLp_toMultiBargmannFock (r : ℕ) (lam : ℝ) [hlam : Fact (lam ≠ 0)]
    (F : FockSpace r lam) :
    MemLp (fun w : Fin r → ℂ ↦
        ((Real.sqrt (Real.pi / 2) ^ r : ℝ) : ℂ) * F (finToEuclidCLM r w)) 2
      (Complex.gaussianPiMeasure (2 * |lam|) r) := by
  have hpos : 0 < |lam| := abs_pos.mpr hlam.out
  have hc : Differentiable ℂ
      (fun w : Fin r → ℂ ↦ ((Real.sqrt (Real.pi / 2) ^ r : ℝ) : ℂ) * F (finToEuclidCLM r w)) :=
    (F.differentiable.comp (finToEuclidCLM r).differentiable).const_mul _
  rw [memLp_two_iff_integrable_sq_norm hc.continuous.aestronglyMeasurable,
    Complex.integrable_gaussianPiMeasure_iff (by positivity)]
  have hF_int : Integrable (fun z : EuclideanSpace ℂ (Fin r) ↦
      (|lam| ^ r * Real.exp (-2 * |lam| * ‖z‖ ^ 2)) • ‖F z‖ ^ 2) volume :=
    (integrable_fockMeasure_iff r lam).mp F.integrable_norm_sq
  have hvol : Integrable (fun w : Fin r → ℂ ↦
      Real.exp (-(2 * |lam|) * ∑ j : Fin r, ‖w j‖ ^ 2) *
        ‖((Real.sqrt (Real.pi / 2) ^ r : ℝ) : ℂ) * F (finToEuclidCLM r w)‖ ^ 2) volume := by
    have hcomp := ((measurePreserving_finMeasEquiv r).symm.integrable_comp_emb
      (finMeasEquiv r).symm.measurableEmbedding).mpr hF_int
    have hcongr : Integrable (fun w : Fin r → ℂ ↦
        (2 * |lam| / Real.pi) ^ r *
          (Real.exp (-(2 * |lam|) * ∑ j : Fin r, ‖w j‖ ^ 2) *
            ‖((Real.sqrt (Real.pi / 2) ^ r : ℝ) : ℂ) *
              F (finToEuclidCLM r w)‖ ^ 2)) volume :=
      hcomp.congr (ae_of_all _ fun w ↦ (fockMulti_integrand_eq r lam F w).symm)
    have hne : (2 * |lam| / Real.pi) ^ r ≠ 0 := pow_ne_zero r (by positivity)
    exact (hcongr.const_mul ((2 * |lam| / Real.pi) ^ r)⁻¹).congr (ae_of_all _ fun w ↦ by
      dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul])
  exact hvol.congr (ae_of_all _ fun _ ↦ (smul_eq_mul _ _).symm)

private lemma norm_sq_toMultiBargmannFock (r : ℕ) (lam : ℝ) [hlam : Fact (lam ≠ 0)]
    (F : FockSpace r lam) :
    (∫ w : Fin r → ℂ,
        ‖((Real.sqrt (Real.pi / 2) ^ r : ℝ) : ℂ) * F (finToEuclidCLM r w)‖ ^ 2
        ∂Complex.gaussianPiMeasure (2 * |lam|) r) = ‖F‖ ^ 2 := by
  have hpos : 0 < |lam| := abs_pos.mpr hlam.out
  rw [Complex.integral_gaussianPiMeasure (by positivity), F.norm_sq_eq_integral,
    integral_fockMeasure]
  have hLHS : (2 * |lam| / Real.pi) ^ r •
      ∫ w : Fin r → ℂ, Real.exp (-(2 * |lam|) * ∑ j : Fin r, ‖w j‖ ^ 2) •
        ‖((Real.sqrt (Real.pi / 2) ^ r : ℝ) : ℂ) * F (finToEuclidCLM r w)‖ ^ 2 =
      ∫ w : Fin r → ℂ, (|lam| ^ r * Real.exp (-2 * |lam| * ‖(finMeasEquiv r).symm w‖ ^ 2)) •
        ‖F ((finMeasEquiv r).symm w)‖ ^ 2 := by
    rw [smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [smul_eq_mul, fockMulti_integrand_eq r lam F w]
  rw [hLHS]
  exact (measurePreserving_finMeasEquiv r).symm.integral_comp'
    (g := fun z : EuclideanSpace ℂ (Fin r) ↦
      (|lam| ^ r * Real.exp (-2 * |lam| * ‖z‖ ^ 2)) • ‖F z‖ ^ 2)

private lemma memLp_ofMultiBargmannFock (r : ℕ) (lam : ℝ) [hlam : Fact (lam ≠ 0)]
    (G : Complex.MultiBargmannFockSpace (2 * |lam|) r) :
    MemLp (fun z : EuclideanSpace ℂ (Fin r) ↦
        ((Real.sqrt (2 / Real.pi) ^ r : ℝ) : ℂ) * G (euclidToFinCLM r z)) 2
      (fockMeasure r lam) := by
  have hpos : 0 < |lam| := abs_pos.mpr hlam.out
  have hdiff : Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin r) ↦
      ((Real.sqrt (2 / Real.pi) ^ r : ℝ) : ℂ) * G (euclidToFinCLM r z)) :=
    (G.differentiable.comp (euclidToFinCLM r).differentiable).const_mul _
  rw [memLp_two_iff_integrable_sq_norm hdiff.continuous.aestronglyMeasurable,
    integrable_fockMeasure_iff]
  have hG_int : Integrable (fun w : Fin r → ℂ ↦
      Real.exp (-(2 * |lam|) * ∑ j : Fin r, ‖w j‖ ^ 2) * ‖G w‖ ^ 2) volume :=
    (Complex.integrable_gaussianPiMeasure_iff (by positivity : 0 < 2 * |lam|)).mp
      G.integrable_norm_sq
  have hcomp := ((measurePreserving_finMeasEquiv r).integrable_comp_emb
    (finMeasEquiv r).measurableEmbedding).mpr hG_int
  refine (hcomp.const_mul ((2 * |lam| / Real.pi) ^ r)).congr (ae_of_all _ fun z ↦ ?_)
  dsimp only [Function.comp_apply, smul_eq_mul]
  rw [euclidToFinCLM_eq]
  have hnorm_z : ∑ j : Fin r, ‖finMeasEquiv r z j‖ ^ 2 = ‖z‖ ^ 2 := by
    simpa [finMeasEquiv, Real.norm_eq_abs] using (EuclideanSpace.norm_sq_eq z).symm
  rw [hnorm_z, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) r), mul_pow, ← pow_mul, mul_comm r 2,
    pow_mul, Real.sq_sqrt (by positivity : 0 ≤ 2 / Real.pi)]
  have hpow : (2 * |lam| / Real.pi) ^ r * (Real.pi / 2) ^ r = |lam| ^ r := by
    rw [← mul_pow]; congr 1; field_simp [Real.pi_pos.ne']
  have hpi2 : (Real.pi / 2) ^ r * (2 / Real.pi) ^ r = 1 := by
    rw [← mul_pow, show (Real.pi / 2) * (2 / Real.pi) = 1 by field_simp [Real.pi_pos.ne'], one_pow]
  rw [show -2 * |lam| * ‖z‖ ^ 2 = -(2 * |lam|) * ‖z‖ ^ 2 by ring]
  calc (2 * |lam| / Real.pi) ^ r * (Real.exp (-(2 * |lam|) * ‖z‖ ^ 2) * ‖G (finMeasEquiv r z)‖ ^ 2)
      = (2 * |lam| / Real.pi) ^ r * ((Real.pi / 2) ^ r * (2 / Real.pi) ^ r) *
          (Real.exp (-(2 * |lam|) * ‖z‖ ^ 2) * ‖G (finMeasEquiv r z)‖ ^ 2) := by
        rw [hpi2, mul_one]
    _ = ((2 * |lam| / Real.pi) ^ r * (Real.pi / 2) ^ r) *
          Real.exp (-(2 * |lam|) * ‖z‖ ^ 2) *
          ((2 / Real.pi) ^ r * ‖G (finMeasEquiv r z)‖ ^ 2) := by ring
    _ = |lam| ^ r * Real.exp (-(2 * |lam|) * ‖z‖ ^ 2) *
          ((2 / Real.pi) ^ r * ‖G (finMeasEquiv r z)‖ ^ 2) := by rw [hpow]

private def fockSpaceToMulti (r : ℕ) (lam : ℝ) [hlam : Fact (lam ≠ 0)] [Fact (0 < 2 * |lam|)] :
    FockSpace r lam →L[ℂ] Complex.MultiBargmannFockSpace (2 * |lam|) r :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ Complex.MultiBargmannFockSpace.ofEntire
        ((F.differentiable.comp (finToEuclidCLM r).differentiable).const_mul _)
        (memLp_toMultiBargmannFock r lam F)
      map_add' := fun F G ↦ by ext w; simp [mul_add]
      map_smul' := fun c F ↦ by ext w; simp [mul_left_comm] } 1 fun F ↦ by
    rw [one_mul]; refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
    rw [Complex.MultiBargmannFockSpace.norm_sq_eq_integral, ← norm_sq_toMultiBargmannFock r lam F]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    change ‖Complex.MultiBargmannFockSpace.ofEntire
      ((F.differentiable.comp (finToEuclidCLM r).differentiable).const_mul _)
      (memLp_toMultiBargmannFock r lam F) w‖ ^ 2 = _
    rw [Complex.MultiBargmannFockSpace.ofEntire_apply]; rfl

private def fockSpaceFromMulti (r : ℕ) (lam : ℝ) [Fact (lam ≠ 0)]
    (G : Complex.MultiBargmannFockSpace (2 * |lam|) r) : FockSpace r lam :=
  FockSpace.ofEntire
    (f := fun z : EuclideanSpace ℂ (Fin r) ↦
      ((Real.sqrt (2 / Real.pi) ^ r : ℝ) : ℂ) * G (euclidToFinCLM r z))
    ((G.differentiable.comp (euclidToFinCLM r).differentiable).const_mul _)
    (memLp_ofMultiBargmannFock r lam G)

/-- Isometric linear equivalence between `FockSpace r lam` and
`Complex.MultiBargmannFockSpace (2 * |lam|) r` for any `r : ℕ` and `lam ≠ 0`. -/
def fockSpaceEquiv (r : ℕ) (lam : ℝ) [hlam : Fact (lam ≠ 0)] :
    FockSpace r lam ≃ₗᵢ[ℂ] Complex.MultiBargmannFockSpace (2 * |lam|) r :=
  let : Fact (0 < 2 * |lam|) := ⟨by have := abs_pos.mpr hlam.out; positivity⟩
  { toFun := fockSpaceToMulti r lam
    invFun := fockSpaceFromMulti r lam
    left_inv := fun F ↦ by
      ext z
      rw [fockSpaceFromMulti, FockSpace.ofEntire_apply]
      change ((Real.sqrt (2 / Real.pi) ^ r : ℝ) : ℂ) *
          (fockSpaceToMulti r lam F) (euclidToFinCLM r z) = F z
      rw [fockSpaceToMulti, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Complex.MultiBargmannFockSpace.ofEntire_apply]
      dsimp only [Function.comp_apply]
      have hz : finToEuclidCLM r (euclidToFinCLM r z) = z := rfl
      rw [hz, ← mul_assoc, ← Complex.ofReal_mul, ← mul_pow,
        ← Real.sqrt_mul (by positivity : 0 ≤ 2 / Real.pi),
        show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [Real.pi_pos.ne'],
        Real.sqrt_one, one_pow, Complex.ofReal_one, one_mul]
    right_inv := fun G ↦ by
      ext w
      rw [fockSpaceToMulti, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Complex.MultiBargmannFockSpace.ofEntire_apply]
      dsimp only [Function.comp_apply]
      rw [fockSpaceFromMulti, FockSpace.ofEntire_apply]
      have hw : euclidToFinCLM r (finToEuclidCLM r w) = w := rfl
      rw [hw, ← mul_assoc, ← Complex.ofReal_mul, ← mul_pow,
        ← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / 2),
        show (Real.pi / 2) * (2 / Real.pi) = 1 by field_simp [Real.pi_pos.ne'],
        Real.sqrt_one, one_pow, Complex.ofReal_one, one_mul]
    map_add' := (fockSpaceToMulti r lam).map_add
    map_smul' := (fockSpaceToMulti r lam).map_smul
    norm_map' := fun F ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [Complex.MultiBargmannFockSpace.norm_sq_eq_integral,
        ← norm_sq_toMultiBargmannFock r lam F]
      exact integral_congr_ae (ae_of_all _ fun w ↦ by
        change ‖(fockSpaceToMulti r lam F) w‖ ^ 2 = _
        rw [fockSpaceToMulti, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          Complex.MultiBargmannFockSpace.ofEntire_apply]; rfl) }

theorem fockSpaceEquiv_apply (r : ℕ) (lam : ℝ) [hlam : Fact (lam ≠ 0)]
    (F : FockSpace r lam) (w : Fin r → ℂ) :
    fockSpaceEquiv r lam F w =
      ((Real.sqrt (Real.pi / 2) ^ r : ℝ) : ℂ) * F (WithLp.toLp 2 w) := by
  have : Fact (0 < 2 * |lam|) := ⟨by have := abs_pos.mpr hlam.out; positivity⟩
  change (fockSpaceToMulti r lam F) w = _
  rw [fockSpaceToMulti, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Complex.MultiBargmannFockSpace.ofEntire_apply]
  rfl

/-- Full orthonormal Hilbert basis of `FockSpace r lam` given by `fockOrthonormalMonomial`
(`Invariant_DOP_Hn.tex`, `L103–104`). -/
def fockOrthonormalMonomialBasis (r : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    HilbertBasis (Fin r → ℕ) ℂ (FockSpace r lam) :=
  let : Fact (lam ≠ 0) := ⟨hlam⟩
  let : Fact (0 < 2 * |lam|) := ⟨by have := abs_pos.mpr hlam; positivity⟩
  (Complex.multiFockMonomialBasis (2 * |lam|) r).mapₗᵢ (fockSpaceEquiv r lam).symm

/-- The basis elements of `fockOrthonormalMonomialBasis r hlam` coerce to
`fockOrthonormalMonomial r hlam`. -/
theorem coe_fockOrthonormalMonomialBasis (r : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    ⇑(fockOrthonormalMonomialBasis r hlam) = fockOrthonormalMonomial r hlam := by
  have : Fact (lam ≠ 0) := ⟨hlam⟩
  have h2lam : Fact (0 < 2 * |lam|) := ⟨by have := abs_pos.mpr hlam; positivity⟩
  funext k
  apply (fockSpaceEquiv r lam).injective
  rw [fockOrthonormalMonomialBasis, HilbertBasis.mapₗᵢ_apply,
    (fockSpaceEquiv r lam).apply_symm_apply, Complex.coe_multiFockMonomialBasis]
  ext w
  rw [fockSpaceEquiv_apply, Complex.multiFockMonomial_apply, fockOrthonormalMonomial_apply,
    Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← mul_assoc, ← Complex.ofReal_mul]
  have hsqrt_prod : ∀ s : Finset (Fin r),
      Real.sqrt (Real.pi / 2) ^ s.card *
          (∏ j ∈ s, Real.sqrt ((2 / Real.pi) * ((2 * |lam|) ^ k j / (k j).factorial))) =
        Real.sqrt (∏ j ∈ s, (2 * |lam|) ^ k j / (k j).factorial) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha,
        Finset.prod_insert ha]
      have hfactor : Real.sqrt (Real.pi / 2) *
          Real.sqrt ((2 / Real.pi) * ((2 * |lam|) ^ k a / (k a).factorial)) =
          Real.sqrt ((2 * |lam|) ^ k a / (k a).factorial) := by
        rw [← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / 2)]
        congr 1
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hpi]
      calc (Real.sqrt (Real.pi / 2) * Real.sqrt (Real.pi / 2) ^ s.card) *
            (Real.sqrt ((2 / Real.pi) * ((2 * |lam|) ^ k a / (k a).factorial)) *
              ∏ j ∈ s, Real.sqrt ((2 / Real.pi) * ((2 * |lam|) ^ k j / (k j).factorial)))
          = (Real.sqrt (Real.pi / 2) *
              Real.sqrt ((2 / Real.pi) * ((2 * |lam|) ^ k a / (k a).factorial))) *
              (Real.sqrt (Real.pi / 2) ^ s.card *
                ∏ j ∈ s, Real.sqrt ((2 / Real.pi) * ((2 * |lam|) ^ k j / (k j).factorial))) := by
            ring
        _ = Real.sqrt ((2 * |lam|) ^ k a / (k a).factorial) *
              Real.sqrt (∏ j ∈ s, (2 * |lam|) ^ k j / (k j).factorial) := by rw [hfactor, ih]
        _ = Real.sqrt ((2 * |lam|) ^ k a / (k a).factorial *
              ∏ j ∈ s, (2 * |lam|) ^ k j / (k j).factorial) :=
            (Real.sqrt_mul (by positivity : 0 ≤ (2 * |lam|) ^ k a / (k a).factorial) _).symm
  have h1 := hsqrt_prod Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  have hcoeff :
      ((Real.sqrt ((2 * |lam|) ^ (∑ j, k j) / (∏ j, (k j).factorial : ℝ)) : ℝ) : ℂ) =
        ((Real.sqrt (Real.pi / 2) ^ r *
          ∏ j : Fin r, Real.sqrt ((2 / Real.pi) * ((2 * |lam|) ^ k j / (k j).factorial)) : ℝ) :
          ℂ) := by
    congr 1
    rw [h1, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hcoeff]

end BargmannFockBasis

/-! ### 3. Sublaplacian Homogeneity and Unitary Rotation Invariance (`L143`) -/

section SublaplacianSymmetries

/-- The sublaplacian $\mathcal{L}_\alpha$ is Carnot-homogeneous of degree `2` for every
`α : ℂ` (`Invariant_DOP_Hn.tex`, `L143`). -/
theorem isHomogeneous_subLaplacian (n : ℕ) (α : ℂ) : IsHomogeneous (subLaplacian n α) 2 := by
  rw [subLaplacian_eq α]
  exact ((isHomogeneous_heisenbergLaplacian n).smul _).add ((isHomogeneous_pdoT n).smul _)

private def uRotEuclid {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ CRHeisenberg.euclidCoords n
        (unitaryRotationAut U ((CRHeisenberg.euclidCoords n).symm w))
      map_add' := fun w₁ w₂ ↦ by
        ext i
        generalize h : (CRHeisenberg.coordIdxEquiv n).symm i = idx
        have hi := (Equiv.symm_apply_eq _).mp h
        subst hi
        rcases idx with (j | j) | ⟨⟩
        · simp only [CRHeisenberg.euclidCoords_apply, CRHeisenberg.coords_re,
            unitaryRotationAut_horiz, PiLp.add_apply]
          have hsym : ((CRHeisenberg.euclidCoords n).symm (w₁ + w₂)).horiz =
              ((CRHeisenberg.euclidCoords n).symm w₁).horiz +
                ((CRHeisenberg.euclidCoords n).symm w₂).horiz := by
            ext k; apply Complex.ext
            · simp [CRHeisenberg.euclidCoords_symm_apply, CRHeisenberg.coords_symm_horiz]
            · simp [CRHeisenberg.euclidCoords_symm_apply, CRHeisenberg.coords_symm_horiz]
          rw [hsym, map_add, PiLp.add_apply, Complex.add_re]
        · simp only [CRHeisenberg.euclidCoords_apply, CRHeisenberg.coords_im,
            unitaryRotationAut_horiz, PiLp.add_apply]
          have hsym : ((CRHeisenberg.euclidCoords n).symm (w₁ + w₂)).horiz =
              ((CRHeisenberg.euclidCoords n).symm w₁).horiz +
                ((CRHeisenberg.euclidCoords n).symm w₂).horiz := by
            ext k; apply Complex.ext
            · simp [CRHeisenberg.euclidCoords_symm_apply, CRHeisenberg.coords_symm_horiz]
            · simp [CRHeisenberg.euclidCoords_symm_apply, CRHeisenberg.coords_symm_horiz]
          rw [hsym, map_add, PiLp.add_apply, Complex.add_im]
        · simp only [CRHeisenberg.euclidCoords_apply, PiLp.add_apply]
          rw [CRHeisenberg.coords_vert, CRHeisenberg.coords_vert, CRHeisenberg.coords_vert,
            unitaryRotationAut_vert, unitaryRotationAut_vert, unitaryRotationAut_vert,
            CRHeisenberg.euclidCoords_symm_apply, CRHeisenberg.euclidCoords_symm_apply,
            CRHeisenberg.euclidCoords_symm_apply, CRHeisenberg.coords_symm_vert,
            CRHeisenberg.coords_symm_vert, CRHeisenberg.coords_symm_vert]
          rfl
      map_smul' := fun c w ↦ by
        ext i
        generalize h : (CRHeisenberg.coordIdxEquiv n).symm i = idx
        have hi := (Equiv.symm_apply_eq _).mp h
        subst hi
        rcases idx with (j | j) | ⟨⟩
        · simp only [RingHom.id_apply, CRHeisenberg.euclidCoords_apply, CRHeisenberg.coords_re,
            unitaryRotationAut_horiz, PiLp.smul_apply, smul_eq_mul]
          have hsym : ((CRHeisenberg.euclidCoords n).symm (c • w)).horiz =
              (c : ℂ) • ((CRHeisenberg.euclidCoords n).symm w).horiz := by
            ext k; apply Complex.ext
            · simp [CRHeisenberg.euclidCoords_symm_apply, CRHeisenberg.coords_symm_horiz]
            · simp [CRHeisenberg.euclidCoords_symm_apply, CRHeisenberg.coords_symm_horiz]
          rw [hsym, U.map_smul, PiLp.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
        · simp only [RingHom.id_apply, CRHeisenberg.euclidCoords_apply, CRHeisenberg.coords_im,
            unitaryRotationAut_horiz, PiLp.smul_apply, smul_eq_mul]
          have hsym : ((CRHeisenberg.euclidCoords n).symm (c • w)).horiz =
              (c : ℂ) • ((CRHeisenberg.euclidCoords n).symm w).horiz := by
            ext k; apply Complex.ext
            · simp [CRHeisenberg.euclidCoords_symm_apply, CRHeisenberg.coords_symm_horiz]
            · simp [CRHeisenberg.euclidCoords_symm_apply, CRHeisenberg.coords_symm_horiz]
          rw [hsym, U.map_smul, PiLp.smul_apply, smul_eq_mul, Complex.im_ofReal_mul]
        · simp only [RingHom.id_apply, CRHeisenberg.euclidCoords_apply, PiLp.smul_apply,
            smul_eq_mul]
          rw [CRHeisenberg.coords_vert, CRHeisenberg.coords_vert, unitaryRotationAut_vert,
            unitaryRotationAut_vert, CRHeisenberg.euclidCoords_symm_apply,
            CRHeisenberg.euclidCoords_symm_apply, CRHeisenberg.coords_symm_vert,
            CRHeisenberg.coords_symm_vert]
          rfl }

private lemma uRotEuclid_apply {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (p : CRHeisenberg n) :
    uRotEuclid U (CRHeisenberg.euclidCoords n p) =
      CRHeisenberg.euclidCoords n (unitaryRotationAut U p) := by
  change CRHeisenberg.euclidCoords n
    (unitaryRotationAut U ((CRHeisenberg.euclidCoords n).symm (CRHeisenberg.euclidCoords n p))) = _
  rw [(CRHeisenberg.euclidCoords n).symm_apply_apply p]

private lemma uRotEuclid_apply_coord {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    uRotEuclid U w =
      CRHeisenberg.euclidCoords n (unitaryRotationAut U ((CRHeisenberg.euclidCoords n).symm w)) :=
  rfl

/-- Smoothness on `CRHeisenberg n` is preserved under composition with `unitaryRotationAut U`. -/
theorem isSmoothHn_comp_unitaryRotationAut {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    IsSmoothHn n (fun p ↦ f (unitaryRotationAut U p)) := by
  rw [isSmoothHn_iff]
  have hcomp : (fun p ↦ f (unitaryRotationAut U p)) ∘ (CRHeisenberg.euclidCoords n).symm =
      coordPull f ∘ uRotEuclid U := by
    ext w
    change f (unitaryRotationAut U ((CRHeisenberg.euclidCoords n).symm w)) =
      coordPull f (uRotEuclid U w)
    rw [uRotEuclid_apply_coord, coordPull_euclidCoords]
  rw [hcomp]
  exact hf.comp ((uRotEuclid U).contDiff.of_le (by exact_mod_cast le_top))

private lemma vertTC_comp_unitaryRotationAut {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    vertTC (fun q ↦ f (unitaryRotationAut U q)) p = vertTC f (unitaryRotationAut U p) := by
  rw [vertTC_def, vertTC_def]
  have hvb : ∀ s : ℝ, unitaryRotationAut U (CRHeisenberg.vertBasis s) =
      CRHeisenberg.vertBasis s := fun s ↦ by
    have hs : CRHeisenberg.vertBasis (n := n) s = 1 * CRHeisenberg.vertBasis s :=
      (one_mul _).symm
    rw [hs, CRHeisenberg.mul_vertBasis, CRHeisenberg.one_horiz, CRHeisenberg.one_vert, zero_add]
    ext j <;> simp
  congr 1
  ext s
  rw [map_mul, hvb s]

private def horizTangent {n : ℕ} (q : CRHeisenberg n) :
    EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        CRHeisenberg.euclidCoords n ⟨v, 2 * (inner ℂ v q.horiz).im⟩
      map_add' := fun u v ↦ by
        ext i
        generalize h : (CRHeisenberg.coordIdxEquiv n).symm i = idx
        have hi := (Equiv.symm_apply_eq _).mp h
        subst hi
        rcases idx with (j | j) | ⟨⟩
        · simp [CRHeisenberg.euclidCoords_apply, CRHeisenberg.coords_re]
        · simp [CRHeisenberg.euclidCoords_apply, CRHeisenberg.coords_im]
        · simp only [CRHeisenberg.euclidCoords_apply, PiLp.add_apply]
          rw [CRHeisenberg.coords_vert, CRHeisenberg.coords_vert, CRHeisenberg.coords_vert]
          simp [inner_add_left, Complex.add_im, mul_add]
      map_smul' := fun c v ↦ by
        ext i
        generalize h : (CRHeisenberg.coordIdxEquiv n).symm i = idx
        have hi := (Equiv.symm_apply_eq _).mp h
        subst hi
        rcases idx with (j | j) | ⟨⟩
        · simp [CRHeisenberg.euclidCoords_apply, CRHeisenberg.coords_re]
        · simp [CRHeisenberg.euclidCoords_apply, CRHeisenberg.coords_im]
        · simp only [RingHom.id_apply, CRHeisenberg.euclidCoords_apply, PiLp.smul_apply,
            smul_eq_mul]
          rw [CRHeisenberg.coords_vert, CRHeisenberg.coords_vert]
          dsimp only
          rw [show (c : ℝ) • v = (c : ℂ) • v from by ext k; simp [Complex.real_smul],
            inner_smul_left, Complex.conj_ofReal, Complex.im_ofReal_mul]
          ring }

private lemma euclidCoords_mul_horiz_vec {n : ℕ} (q : CRHeisenberg n)
    (v : EuclideanSpace ℂ (Fin n)) (s : ℝ) :
    CRHeisenberg.euclidCoords n (q * ⟨s • v, 0⟩) =
      CRHeisenberg.euclidCoords n q + s • horizTangent q v := by
  ext i
  generalize h : (CRHeisenberg.coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h
  subst hi
  rcases idx with (j | j) | ⟨⟩
  · simp [CRHeisenberg.euclidCoords_apply, CRHeisenberg.coords_re, horizTangent]
  · simp [CRHeisenberg.euclidCoords_apply, CRHeisenberg.coords_im, horizTangent]
  · simp only [CRHeisenberg.euclidCoords_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      horizTangent, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [CRHeisenberg.coords_vert, CRHeisenberg.coords_vert, CRHeisenberg.coords_vert,
      CRHeisenberg.mul_vert]
    dsimp only
    rw [add_zero, show (s : ℝ) • v = (s : ℂ) • v from by ext k; simp [Complex.real_smul],
      inner_smul_left, Complex.conj_ofReal, Complex.im_ofReal_mul]
    ring

private lemma horizTangent_mul_horiz_vec {n : ℕ} (q : CRHeisenberg n)
    (v : EuclideanSpace ℂ (Fin n)) (s : ℝ) :
    horizTangent (q * ⟨s • v, 0⟩) v = horizTangent q v := by
  ext i
  generalize h : (CRHeisenberg.coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h
  subst hi
  rcases idx with (j | j) | ⟨⟩
  · simp [horizTangent, CRHeisenberg.euclidCoords_apply, CRHeisenberg.coords_re]
  · simp [horizTangent, CRHeisenberg.euclidCoords_apply, CRHeisenberg.coords_im]
  · have him : (inner ℂ v v).im = 0 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v]
      change ((‖v‖ : ℂ) ^ 2).im = 0
      rw [← Complex.ofReal_pow, Complex.ofReal_im]
    simp only [horizTangent, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      CRHeisenberg.euclidCoords_apply]
    rw [CRHeisenberg.coords_vert, CRHeisenberg.coords_vert]
    dsimp only
    rw [CRHeisenberg.mul_horiz, inner_add_right]
    dsimp only
    rw [show (s : ℝ) • v = (s : ℂ) • v from by ext k; simp [Complex.real_smul],
      inner_smul_right, Complex.add_im, Complex.im_ofReal_mul, him, mul_zero, add_zero]

private lemma uRotEuclid_horizTangent {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (q : CRHeisenberg n) (v : EuclideanSpace ℂ (Fin n)) :
    uRotEuclid U (horizTangent q v) = horizTangent (unitaryRotationAut U q) (U v) := by
  change uRotEuclid U (CRHeisenberg.euclidCoords n ⟨v, 2 * (inner ℂ v q.horiz).im⟩) =
    CRHeisenberg.euclidCoords n ⟨U v, 2 * (inner ℂ (U v) (unitaryRotationAut U q).horiz).im⟩
  rw [uRotEuclid_apply, unitaryRotationAut_horiz, U.inner_map_map]
  congr 1
  ext j <;> simp

private lemma dirDeriv_sq_eq {n : ℕ} (v : EuclideanSpace ℂ (Fin n))
    {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) (q : CRHeisenberg n) :
    deriv (fun s : ℝ ↦
        deriv (fun t : ℝ ↦ f ((q * ⟨s • v, 0⟩) * ⟨t • v, 0⟩)) 0) 0 =
      fderiv ℝ (fderiv ℝ (coordPull f)) (CRHeisenberg.euclidCoords n q)
        (horizTangent q v) (horizTangent q v) := by
  let ξ := horizTangent q v
  have hfirst : ∀ p : CRHeisenberg n,
      deriv (fun t : ℝ ↦ f (p * ⟨t • v, 0⟩)) 0 =
        fderiv ℝ (coordPull f) (CRHeisenberg.euclidCoords n p) (horizTangent p v) := fun p ↦ by
    have hfun : (fun t : ℝ ↦ f (p * ⟨t • v, 0⟩)) =
        fun t ↦ coordPull f (CRHeisenberg.euclidCoords n p + t • horizTangent p v) :=
      funext fun t ↦ by rw [← euclidCoords_mul_horiz_vec, coordPull_euclidCoords]
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ ↦ CRHeisenberg.euclidCoords n p + t • horizTangent p v)
        (horizTangent p v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (horizTangent p v)).const_add
        (CRHeisenberg.euclidCoords n p)
    have hf' : HasFDerivAt (coordPull f)
        (fderiv ℝ (coordPull f) (CRHeisenberg.euclidCoords n p))
        (CRHeisenberg.euclidCoords n p + (0 : ℝ) • horizTangent p v) := by
      simpa using ((hf.differentiable (by simp)) (CRHeisenberg.euclidCoords n p)).hasFDerivAt
    exact (hf'.comp_hasDerivAt 0 hd).deriv
  have hinner : (fun s : ℝ ↦
      deriv (fun t : ℝ ↦ f ((q * ⟨s • v, 0⟩) * ⟨t • v, 0⟩)) 0) =
      fun s ↦ (fderiv ℝ (coordPull f) (CRHeisenberg.euclidCoords n q + s • ξ)) ξ :=
    funext fun s ↦ by
      rw [hfirst, euclidCoords_mul_horiz_vec, horizTangent_mul_horiz_vec]
  rw [hinner]
  have hd : HasDerivAt (fun s : ℝ ↦ CRHeisenberg.euclidCoords n q + s • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add (CRHeisenberg.euclidCoords n q)
  have hdf : DifferentiableAt ℝ (fderiv ℝ (coordPull f)) (CRHeisenberg.euclidCoords n q) :=
    ((hf.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by simp))
      (CRHeisenberg.euclidCoords n q)
  have hdf0 : HasFDerivAt (fderiv ℝ (coordPull f))
      (fderiv ℝ (fderiv ℝ (coordPull f)) (CRHeisenberg.euclidCoords n q))
      (CRHeisenberg.euclidCoords n q + (0 : ℝ) • ξ) := by
    simpa using hdf.hasFDerivAt
  have hcomp := (ContinuousLinearMap.apply ℝ ℂ ξ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hdf0.comp_hasDerivAt 0 hd)
  exact hcomp.deriv

private lemma horizBasisRe_eq_mk {n : ℕ} (j : Fin n) (s : ℝ) :
    CRHeisenberg.horizBasisRe j s = ⟨s • EuclideanSpace.single j (1 : ℂ), 0⟩ := by
  have hs := CRHeisenberg.mul_horizBasisRe (1 : CRHeisenberg n) j s
  rw [one_mul, CRHeisenberg.one_horiz, CRHeisenberg.one_vert, zero_add, zero_add] at hs
  rw [hs]
  ext k <;> simp

private lemma horizBasisIm_eq_mk {n : ℕ} (j : Fin n) (s : ℝ) :
    CRHeisenberg.horizBasisIm j s = ⟨s • EuclideanSpace.single j Complex.I, 0⟩ := by
  have hs := CRHeisenberg.mul_horizBasisIm (1 : CRHeisenberg n) j s
  rw [one_mul, CRHeisenberg.one_horiz, CRHeisenberg.one_vert, zero_add] at hs
  rw [hs]
  ext k <;> simp

private lemma leftXC_sq_eq {n : ℕ} (j : Fin n) {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f)
    (q : CRHeisenberg n) :
    (pdoX j ^ 2).apply f q =
      fderiv ℝ (fderiv ℝ (coordPull f)) (CRHeisenberg.euclidCoords n q)
        (horizTangent q (EuclideanSpace.single j (1 : ℂ)))
        (horizTangent q (EuclideanSpace.single j (1 : ℂ))) := by
  rw [sq, LeftInvariantPDO.apply_mul _ _ hf, apply_pdoX j hf, apply_pdoX j (hf.leftXC j)]
  have hL : leftXC j f = fun p : CRHeisenberg n ↦
      deriv (fun t : ℝ ↦ f (p * ⟨t • EuclideanSpace.single j (1 : ℂ), 0⟩)) 0 := by
    ext p
    rw [leftXC_def]
    simp_rw [horizBasisRe_eq_mk]
  rw [hL, leftXC_def]
  simp_rw [horizBasisRe_eq_mk]
  exact dirDeriv_sq_eq (EuclideanSpace.single j (1 : ℂ)) hf q

private lemma leftYC_sq_eq {n : ℕ} (j : Fin n) {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f)
    (q : CRHeisenberg n) :
    (pdoY j ^ 2).apply f q =
      fderiv ℝ (fderiv ℝ (coordPull f)) (CRHeisenberg.euclidCoords n q)
        (horizTangent q (EuclideanSpace.single j Complex.I))
        (horizTangent q (EuclideanSpace.single j Complex.I)) := by
  rw [sq, LeftInvariantPDO.apply_mul _ _ hf, apply_pdoY j hf, apply_pdoY j (hf.leftYC j)]
  have hL : leftYC j f = fun p : CRHeisenberg n ↦
      deriv (fun t : ℝ ↦ f (p * ⟨t • EuclideanSpace.single j Complex.I, 0⟩)) 0 := by
    ext p
    rw [leftYC_def]
    simp_rw [horizBasisIm_eq_mk]
  rw [hL, leftYC_def]
  simp_rw [horizBasisIm_eq_mk]
  exact dirDeriv_sq_eq (EuclideanSpace.single j Complex.I) hf q

private lemma fderiv_fderiv_comp_clm {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (L : E →L[ℝ] F) (x ξ η : E) :
    fderiv ℝ (fderiv ℝ (g ∘ L)) x ξ η = fderiv ℝ (fderiv ℝ g) (L x) (L ξ) (L η) := by
  have h1 : fderiv ℝ (g ∘ L) = fun y : E ↦ (fderiv ℝ g (L y)).comp L := by
    ext y v
    have hdg : HasFDerivAt g (fderiv ℝ g (L y)) (L y) :=
      ((hg.differentiable (by simp)) (L y)).hasFDerivAt
    exact congrArg (fun T : E →L[ℝ] G ↦ T v) (hdg.comp y L.hasFDerivAt).fderiv
  have hd2 : HasFDerivAt (fun y : E ↦ (fderiv ℝ g (L y)).comp L)
      (((ContinuousLinearMap.compL ℝ E F G).flip L).comp
        ((fderiv ℝ (fderiv ℝ g) (L x)).comp L)) x := by
    have hdf : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (L x)) (L x) :=
      (((hg.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by simp))
        (L x)).hasFDerivAt
    exact ((ContinuousLinearMap.compL ℝ E F G).flip L).hasFDerivAt.comp x
      (hdf.comp x L.hasFDerivAt)
  rw [h1]
  exact congrArg (fun T : E →L[ℝ] (E →L[ℝ] G) ↦ T ξ η) hd2.fderiv

private def stdRealBasisVec {n : ℕ} : Fin n ⊕ Fin n → EuclideanSpace ℂ (Fin n)
  | Sum.inl j => EuclideanSpace.single j (1 : ℂ)
  | Sum.inr j => EuclideanSpace.single j Complex.I

private lemma inner_re_stdRealBasisVec {n : ℕ} (x : EuclideanSpace ℂ (Fin n))
    (α : Fin n ⊕ Fin n) :
    (inner ℂ (stdRealBasisVec α) x).re = match α with
      | Sum.inl j => (x j).re
      | Sum.inr j => (x j).im := by
  cases α with
  | inl j =>
    rw [stdRealBasisVec, PiLp.inner_apply,
      Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
    simp
  | inr j =>
    rw [stdRealBasisVec, PiLp.inner_apply,
      Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
    simp

private lemma eq_sum_stdRealBasisVec {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    x = ∑ α : Fin n ⊕ Fin n, (inner ℂ (stdRealBasisVec α) x).re • stdRealBasisVec α := by
  ext j
  rw [Fintype.sum_sum_type, PiLp.add_apply]
  have h1 : ∀ (s : Finset (Fin n)) (g : Fin n → EuclideanSpace ℂ (Fin n)),
      (∑ i ∈ s, g i) j = ∑ i ∈ s, (g i) j := fun s g ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha, ih]
  rw [h1, h1]
  have hre : (∑ i : Fin n, ((inner ℂ (stdRealBasisVec (Sum.inl i)) x).re •
      stdRealBasisVec (Sum.inl i)) j) = ((x j).re : ℂ) := by
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [stdRealBasisVec, hk]) (by simp),
      PiLp.smul_apply, inner_re_stdRealBasisVec]
    simp [stdRealBasisVec, Complex.real_smul]
  have him : (∑ i : Fin n, ((inner ℂ (stdRealBasisVec (Sum.inr i)) x).re •
      stdRealBasisVec (Sum.inr i)) j) = (x j).im * Complex.I := by
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [stdRealBasisVec, hk]) (by simp),
      PiLp.smul_apply, inner_re_stdRealBasisVec]
    simp [stdRealBasisVec, Complex.real_smul]
  rw [hre, him, Complex.re_add_im]

private lemma sum_inner_re_stdRealBasisVec {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) :
    (∑ α : Fin n ⊕ Fin n,
      (inner ℂ u (stdRealBasisVec α)).re * (inner ℂ v (stdRealBasisVec α)).re) =
      (inner ℂ u v).re := by
  have hconj (x : EuclideanSpace ℂ (Fin n)) (α : Fin n ⊕ Fin n) :
      (inner ℂ x (stdRealBasisVec α)).re = (inner ℂ (stdRealBasisVec α) x).re := by
    rw [← inner_conj_symm (stdRealBasisVec α) x, Complex.conj_re]
  simp_rw [hconj]
  calc (∑ α : Fin n ⊕ Fin n,
        (inner ℂ (stdRealBasisVec α) u).re * (inner ℂ (stdRealBasisVec α) v).re)
      = ∑ α : Fin n ⊕ Fin n, (match α with
          | Sum.inl j => (u j).re * (v j).re
          | Sum.inr j => (u j).im * (v j).im) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        cases α <;> simp [inner_re_stdRealBasisVec]
    _ = ∑ j : Fin n, ((u j).re * (v j).re + (u j).im * (v j).im) := by
        rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    _ = (inner ℂ u v).re := by
        rw [PiLp.inner_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Complex.mul_re]; ring

/-- The Heisenberg Laplacian $\Delta_{\mathbb{H}_n}$ is invariant under unitary rotations
`unitaryRotationAut U` (`Invariant_DOP_Hn.tex`, `L143`). -/
theorem heisenbergLaplacian_apply_comp_unitaryRotationAut {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) (p : CRHeisenberg n) :
    (heisenbergLaplacian n).apply (fun q ↦ f (unitaryRotationAut U q)) p =
      (heisenbergLaplacian n).apply f (unitaryRotationAut U p) := by
  have hfU := isSmoothHn_comp_unitaryRotationAut U hf
  let g : CRHeisenberg n → ℂ := fun q ↦ f (unitaryRotationAut U q)
  have hLHS : (heisenbergLaplacian n).apply g p =
      ∑ α : Fin n ⊕ Fin n,
        fderiv ℝ (fderiv ℝ (coordPull g)) (CRHeisenberg.euclidCoords n p)
          (horizTangent p (stdRealBasisVec α)) (horizTangent p (stdRealBasisVec α)) := by
    rw [heisenbergLaplacian_def, Fintype.sum_sum_type]
    have hsum : (∑ j : Fin n, (pdoX j ^ 2 + pdoY j ^ 2)).apply g p =
        ∑ j : Fin n, ((pdoX j ^ 2).apply g p + (pdoY j ^ 2).apply g p) := by
      have h1 : ∀ s : Finset (Fin n),
          (∑ j ∈ s, (pdoX j ^ 2 + pdoY j ^ 2)).apply g p =
            ∑ j ∈ s, ((pdoX j ^ 2).apply g p + (pdoY j ^ 2).apply g p) := fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha,
            LeftInvariantPDO.apply_add _ _ hfU, Pi.add_apply, ih,
            LeftInvariantPDO.apply_add _ _ hfU, Pi.add_apply]
      exact h1 Finset.univ
    rw [hsum, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ leftXC_sq_eq j hfU p
    · exact Finset.sum_congr rfl fun j _ ↦ leftYC_sq_eq j hfU p
  have hRHS : (heisenbergLaplacian n).apply f (unitaryRotationAut U p) =
      ∑ β : Fin n ⊕ Fin n,
        fderiv ℝ (fderiv ℝ (coordPull f)) (CRHeisenberg.euclidCoords n (unitaryRotationAut U p))
          (horizTangent (unitaryRotationAut U p) (stdRealBasisVec β))
          (horizTangent (unitaryRotationAut U p) (stdRealBasisVec β)) := by
    rw [heisenbergLaplacian_def, Fintype.sum_sum_type]
    have hsum : (∑ j : Fin n, (pdoX j ^ 2 + pdoY j ^ 2)).apply f (unitaryRotationAut U p) =
        ∑ j : Fin n, ((pdoX j ^ 2).apply f (unitaryRotationAut U p) +
          (pdoY j ^ 2).apply f (unitaryRotationAut U p)) := by
      have h1 : ∀ s : Finset (Fin n),
          (∑ j ∈ s, (pdoX j ^ 2 + pdoY j ^ 2)).apply f (unitaryRotationAut U p) =
            ∑ j ∈ s, ((pdoX j ^ 2).apply f (unitaryRotationAut U p) +
              (pdoY j ^ 2).apply f (unitaryRotationAut U p)) := fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha,
            LeftInvariantPDO.apply_add _ _ hf, Pi.add_apply, ih,
            LeftInvariantPDO.apply_add _ _ hf, Pi.add_apply]
      exact h1 Finset.univ
    rw [hsum, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ leftXC_sq_eq j hf (unitaryRotationAut U p)
    · exact Finset.sum_congr rfl fun j _ ↦ leftYC_sq_eq j hf (unitaryRotationAut U p)
  rw [hLHS, hRHS]
  let B : EuclideanSpace ℂ (Fin n) →ₗ[ℝ] EuclideanSpace ℂ (Fin n) →ₗ[ℝ] ℂ :=
    { toFun := fun v ↦
        { toFun := fun w ↦
            fderiv ℝ (fderiv ℝ (coordPull f))
              (CRHeisenberg.euclidCoords n (unitaryRotationAut U p))
              (horizTangent (unitaryRotationAut U p) v)
              (horizTangent (unitaryRotationAut U p) w)
          map_add' := fun w₁ w₂ ↦ by simp [map_add]
          map_smul' := fun c w ↦ by simp [map_smul] }
      map_add' := fun v₁ v₂ ↦ by ext w; simp [map_add]
      map_smul' := fun c v ↦ by ext w; simp [map_smul] }
  have hterm : ∀ α : Fin n ⊕ Fin n,
      fderiv ℝ (fderiv ℝ (coordPull g)) (CRHeisenberg.euclidCoords n p)
        (horizTangent p (stdRealBasisVec α)) (horizTangent p (stdRealBasisVec α)) =
      B (U (stdRealBasisVec α)) (U (stdRealBasisVec α)) := fun α ↦ by
    have hcg : coordPull g = coordPull f ∘ uRotEuclid U := by
      ext w
      change f (unitaryRotationAut U ((CRHeisenberg.euclidCoords n).symm w)) =
        coordPull f (uRotEuclid U w)
      rw [uRotEuclid_apply_coord, coordPull_euclidCoords]
    rw [hcg, fderiv_fderiv_comp_clm hf (uRotEuclid U), uRotEuclid_apply,
      uRotEuclid_horizTangent]
    rfl
  simp_rw [hterm]
  let c (α β : Fin n ⊕ Fin n) : ℝ := (inner ℂ (stdRealBasisVec β) (U (stdRealBasisVec α))).re
  have hU_exp : ∀ α : Fin n ⊕ Fin n,
      U (stdRealBasisVec α) = ∑ β : Fin n ⊕ Fin n, c α β • stdRealBasisVec β :=
    fun α ↦ eq_sum_stdRealBasisVec (U (stdRealBasisVec α))
  have hB_exp : ∀ α : Fin n ⊕ Fin n,
      B (U (stdRealBasisVec α)) (U (stdRealBasisVec α)) =
        ∑ β : Fin n ⊕ Fin n, ∑ γ : Fin n ⊕ Fin n,
          ((c α β * c α γ : ℝ) : ℂ) * B (stdRealBasisVec β) (stdRealBasisVec γ) := fun α ↦ by
    rw [hU_exp α]
    rw [show B (∑ β : Fin n ⊕ Fin n, c α β • stdRealBasisVec β) =
        ∑ β : Fin n ⊕ Fin n, B (c α β • stdRealBasisVec β) from map_sum B _ _,
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, map_sum, Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [map_smul, Complex.real_smul]
    push_cast; ring
  simp_rw [hB_exp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.sum_comm]
  have horth : ∀ γ : Fin n ⊕ Fin n,
      (∑ α : Fin n ⊕ Fin n, c α β * c α γ) = if β = γ then 1 else 0 := fun γ ↦ by
    have hre : ∀ α : Fin n ⊕ Fin n, c α β =
        (inner ℂ (U.symm (stdRealBasisVec β)) (stdRealBasisVec α)).re := fun α ↦ by
      have h1 : U.symm (U (stdRealBasisVec α)) = stdRealBasisVec α := U.symm_apply_apply _
      have h2 := U.symm.inner_map_map (stdRealBasisVec β) (U (stdRealBasisVec α))
      rw [h1] at h2
      dsimp only [c]
      rw [← h2]
    have hre' : ∀ α : Fin n ⊕ Fin n, c α γ =
        (inner ℂ (U.symm (stdRealBasisVec γ)) (stdRealBasisVec α)).re := fun α ↦ by
      have h1 : U.symm (U (stdRealBasisVec α)) = stdRealBasisVec α := U.symm_apply_apply _
      have h2 := U.symm.inner_map_map (stdRealBasisVec γ) (U (stdRealBasisVec α))
      rw [h1] at h2
      dsimp only [c]
      rw [← h2]
    simp_rw [hre, hre', sum_inner_re_stdRealBasisVec, U.symm.inner_map_map]
    rcases β with j | j <;> rcases γ with k | k
    · by_cases hjk : j = k
      · subst hjk; simp [stdRealBasisVec]
      · simp only [stdRealBasisVec, Sum.inl.injEq, hjk, ↓reduceIte]
        rw [PiLp.inner_apply, Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp)]
        simp [Ne.symm hjk]
    · simp only [stdRealBasisVec, reduceCtorEq, ↓reduceIte]
      rw [PiLp.inner_apply]
      simp [PiLp.single_apply]
      split_ifs <;> simp
    · simp only [stdRealBasisVec, reduceCtorEq, ↓reduceIte]
      rw [PiLp.inner_apply]
      simp [PiLp.single_apply]
      split_ifs <;> simp
    · by_cases hjk : j = k
      · subst hjk; simp [stdRealBasisVec]
      · simp only [stdRealBasisVec, Sum.inr.injEq, hjk, ↓reduceIte]
        rw [PiLp.inner_apply, Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp)]
        simp [Ne.symm hjk]
  have hsum_γ : (∑ γ : Fin n ⊕ Fin n, ∑ α : Fin n ⊕ Fin n,
      ((c α β * c α γ : ℝ) : ℂ) * B (stdRealBasisVec β) (stdRealBasisVec γ)) =
      ∑ γ : Fin n ⊕ Fin n, ((if β = γ then (1 : ℝ) else 0 : ℝ) : ℂ) *
        B (stdRealBasisVec β) (stdRealBasisVec γ) := by
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, horth γ]
  rw [hsum_γ]
  have hfin : (∑ γ : Fin n ⊕ Fin n, ((if β = γ then (1 : ℝ) else 0 : ℝ) : ℂ) *
      B (stdRealBasisVec β) (stdRealBasisVec γ)) = B (stdRealBasisVec β) (stdRealBasisVec β) := by
    rw [Finset.sum_eq_single β (fun γ _ hγ ↦ by simp [hγ.symm]) (by simp)]
    simp
  exact hfin

/-- The sublaplacian $\mathcal{L}_\alpha$ is invariant under unitary rotations
`unitaryRotationAut U` for every `α : ℂ` (`Invariant_DOP_Hn.tex`, `L143`). -/
theorem subLaplacian_apply_comp_unitaryRotationAut {n : ℕ} (α : ℂ)
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) (p : CRHeisenberg n) :
    (subLaplacian n α).apply (fun q ↦ f (unitaryRotationAut U q)) p =
      (subLaplacian n α).apply f (unitaryRotationAut U p) := by
  have hfU := isSmoothHn_comp_unitaryRotationAut U hf
  rw [subLaplacian_eq α, LeftInvariantPDO.apply_add _ _ hfU, Pi.add_apply,
    LeftInvariantPDO.apply_smul _ _ hfU, LeftInvariantPDO.apply_smul _ _ hfU,
    LeftInvariantPDO.apply_add _ _ hf, Pi.add_apply,
    LeftInvariantPDO.apply_smul _ _ hf, LeftInvariantPDO.apply_smul _ _ hf,
    apply_pdoT hfU, apply_pdoT hf]
  dsimp only [Pi.smul_apply, smul_eq_mul]
  rw [heisenbergLaplacian_apply_comp_unitaryRotationAut U hf p,
    vertTC_comp_unitaryRotationAut U f p]

end SublaplacianSymmetries

/-! ### 4. Local Solvability of the Heisenberg Laplacian (`L161` Erratum Consequence) -/

section HeisenbergLaplacianSolvable

/-- For every `n ≥ 1` and `g₀ : CRHeisenberg n`, `heisenbergLaplacian n` is locally solvable
at `g₀` (confirming that `L161`'s remark relies on the erroneous `(3.3)` identity). -/
theorem isLocallySolvableAt_heisenbergLaplacian (n : ℕ) [NeZero n] (g₀ : CRHeisenberg n) :
    IsLocallySolvableAt (heisenbergLaplacian n) g₀ := by
  rw [isLocallySolvableAt_def]
  intro f hf hf_supp
  obtain ⟨U, u, hg₀U, hu⟩ :=
    (isLocallySolvableAt_def _ _).mp (isLocallySolvableAt_subLaplacian_zero n g₀) f hf hf_supp
  refine ⟨U, (-4 : ℂ)⁻¹ • u, hg₀U, ?_⟩
  rw [heisenbergLaplacian_eq_neg_four_subLaplacian_zero n, distribEval_smul, map_smul,
    smul_smul, mul_inv_cancel₀ (by norm_num : (-4 : ℂ) ≠ 0), one_smul, hu]

end HeisenbergLaplacianSolvable

/-! ### 5. Finite-Dimensional 1D Character Infinitesimal Action (`L181–182`) -/

section OneDimInfinitesimalAction

/-- Complex character parameter `w = -(a + i b)` so that
`heisenbergChar (charParam a b) (z, t) 1 = exp (i (⟨a, x⟩ + ⟨b, y⟩))`. -/
def charParam {n : ℕ} (a b : EuclidRn n) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun j ↦ ⟨-a j, -b j⟩

private lemma charParam_def_aux {n : ℕ} (a b : EuclidRn n) :
    charParam a b = WithLp.toLp 2 fun j ↦ ⟨-a j, -b j⟩ := rfl

theorem charParam_def {n : ℕ} (a b : EuclidRn n) :
    charParam a b = WithLp.toLp 2 fun j ↦ ⟨-a j, -b j⟩ :=
  charParam_def_aux a b

private lemma heisenbergChar_charParam_eq {n : ℕ} (a b : EuclidRn n) (p : CRHeisenberg n) :
    heisenbergChar (charParam a b) p 1 =
      Complex.exp (Complex.I *
        ((∑ j : Fin n, (a j * (p.horiz j).re + b j * (p.horiz j).im) : ℝ) : ℂ)) := by
  rw [heisenbergChar_apply, mul_one]
  congr 1
  have hre : (inner ℂ (charParam a b) p.horiz).re =
      -∑ j : Fin n, (a j * (p.horiz j).re + b j * (p.horiz j).im) := by
    rw [PiLp.inner_apply, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [charParam_def, Complex.mul_re]
    ring
  rw [hre, Complex.ofReal_neg, mul_neg, neg_neg]

/-- Infinitesimal action of `leftXC j` on the 1D character `heisenbergChar (charParam a b)`
(`Invariant_DOP_Hn.tex`, `L181–182`). -/
theorem leftXC_heisenbergChar {n : ℕ} (a b : EuclidRn n) (j : Fin n) (p : CRHeisenberg n) :
    leftXC j (fun q ↦ heisenbergChar (charParam a b) q 1) p =
      (Complex.I * (a j : ℂ)) * heisenbergChar (charParam a b) p 1 := by
  rw [leftXC_def]
  have hfun : (fun s : ℝ ↦ heisenbergChar (charParam a b) (p * CRHeisenberg.horizBasisRe j s) 1) =
      fun s : ℝ ↦ Complex.exp ((Complex.I * (a j : ℂ)) * (s : ℂ)) *
        heisenbergChar (charParam a b) p 1 := by
    ext s
    rw [heisenbergChar_charParam_eq, heisenbergChar_charParam_eq, ← Complex.exp_add]
    congr 1
    have hsum : (∑ k : Fin n, (a k * ((p * CRHeisenberg.horizBasisRe j s).horiz k).re +
        b k * ((p * CRHeisenberg.horizBasisRe j s).horiz k).im)) =
        a j * s + ∑ k : Fin n, (a k * (p.horiz k).re + b k * (p.horiz k).im) := by
      have hpt : ∀ k : Fin n,
          a k * ((p * CRHeisenberg.horizBasisRe j s).horiz k).re +
            b k * ((p * CRHeisenberg.horizBasisRe j s).horiz k).im =
          (if k = j then a j * s else 0) + (a k * (p.horiz k).re + b k * (p.horiz k).im) := by
        intro k
        rw [CRHeisenberg.mul_horizBasisRe, PiLp.add_apply, PiLp.smul_apply, Complex.real_smul,
          PiLp.single_apply]
        by_cases hkj : k = j
        · subst hkj; simp; ring
        · simp [hkj]
      simp_rw [hpt, Finset.sum_add_distrib]
      simp
    rw [hsum, Complex.ofReal_add, Complex.ofReal_mul, mul_add]
    ring
  rw [hfun]
  have hd : HasDerivAt (fun s : ℝ ↦ Complex.exp ((Complex.I * (a j : ℂ)) * (s : ℂ)) *
      heisenbergChar (charParam a b) p 1)
      ((Complex.I * (a j : ℂ)) * heisenbergChar (charParam a b) p 1) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (Complex.I * (a j : ℂ)) * (s : ℂ))
        (Complex.I * (a j : ℂ)) 0 := by
      have hof := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id (0 : ℝ))
      simpa using hof.const_mul (Complex.I * (a j : ℂ))
    simpa using (h1.cexp).mul_const (heisenbergChar (charParam a b) p 1)
  exact hd.deriv

/-- Infinitesimal action of `leftYC j` on the 1D character `heisenbergChar (charParam a b)`
(`Invariant_DOP_Hn.tex`, `L181–182`). -/
theorem leftYC_heisenbergChar {n : ℕ} (a b : EuclidRn n) (j : Fin n) (p : CRHeisenberg n) :
    leftYC j (fun q ↦ heisenbergChar (charParam a b) q 1) p =
      (Complex.I * (b j : ℂ)) * heisenbergChar (charParam a b) p 1 := by
  rw [leftYC_def]
  have hfun : (fun s : ℝ ↦ heisenbergChar (charParam a b) (p * CRHeisenberg.horizBasisIm j s) 1) =
      fun s : ℝ ↦ Complex.exp ((Complex.I * (b j : ℂ)) * (s : ℂ)) *
        heisenbergChar (charParam a b) p 1 := by
    ext s
    rw [heisenbergChar_charParam_eq, heisenbergChar_charParam_eq, ← Complex.exp_add]
    congr 1
    have hsum : (∑ k : Fin n, (a k * ((p * CRHeisenberg.horizBasisIm j s).horiz k).re +
        b k * ((p * CRHeisenberg.horizBasisIm j s).horiz k).im)) =
        b j * s + ∑ k : Fin n, (a k * (p.horiz k).re + b k * (p.horiz k).im) := by
      have hpt : ∀ k : Fin n,
          a k * ((p * CRHeisenberg.horizBasisIm j s).horiz k).re +
            b k * ((p * CRHeisenberg.horizBasisIm j s).horiz k).im =
          (if k = j then b j * s else 0) + (a k * (p.horiz k).re + b k * (p.horiz k).im) := by
        intro k
        rw [CRHeisenberg.mul_horizBasisIm, PiLp.add_apply, PiLp.smul_apply, Complex.real_smul,
          PiLp.single_apply]
        by_cases hkj : k = j
        · subst hkj; simp; ring
        · simp [hkj]
      simp_rw [hpt, Finset.sum_add_distrib]
      simp
    rw [hsum, Complex.ofReal_add, Complex.ofReal_mul, mul_add]
    ring
  rw [hfun]
  have hd : HasDerivAt (fun s : ℝ ↦ Complex.exp ((Complex.I * (b j : ℂ)) * (s : ℂ)) *
      heisenbergChar (charParam a b) p 1)
      ((Complex.I * (b j : ℂ)) * heisenbergChar (charParam a b) p 1) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (Complex.I * (b j : ℂ)) * (s : ℂ))
        (Complex.I * (b j : ℂ)) 0 := by
      have hof := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id (0 : ℝ))
      simpa using hof.const_mul (Complex.I * (b j : ℂ))
    simpa using (h1.cexp).mul_const (heisenbergChar (charParam a b) p 1)
  exact hd.deriv

/-- The vertical vector field `vertTC` annihilates every 1D character
`heisenbergChar (charParam a b)` (`Invariant_DOP_Hn.tex`, `L181–182`). -/
theorem vertTC_heisenbergChar {n : ℕ} (a b : EuclidRn n) (p : CRHeisenberg n) :
    vertTC (fun q ↦ heisenbergChar (charParam a b) q 1) p = 0 := by
  rw [vertTC_def]
  have hfun : (fun s : ℝ ↦ heisenbergChar (charParam a b) (p * CRHeisenberg.vertBasis s) 1) =
      fun _ ↦ heisenbergChar (charParam a b) p 1 := by
    ext s
    rw [heisenbergChar_charParam_eq, heisenbergChar_charParam_eq, CRHeisenberg.mul_vertBasis]
  rw [hfun, deriv_const]

end OneDimInfinitesimalAction

end Papers.arxiv_2512_11806

end
