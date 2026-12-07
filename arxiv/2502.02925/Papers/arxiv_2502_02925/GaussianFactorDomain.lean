module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Zoen-Git Hiew, Tongseok Lim, Brendan
   Pass, Marcelo Cruz de Souza, "Data denoising with self consistency, variance maximization,
   and the Kantorovich dominance", arXiv:2502.02925 (v2), https://arxiv.org/abs/2502.02925.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02925.Defs
public import Papers.arxiv_2502_02925.KantorovichDominance
public import Papers.arxiv_2502_02925.KantorovichOptimization
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
import all Papers.arxiv_2502_02925.Defs

import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian Factor Domain for Principal Component Analysis (`arxiv:2502.02925`, Section 4.4)

Formalization of the Gaussian latent-factor model, domain `(PCAD)`, compactness (`PCADcompact`),
and triviality of convex-order Gaussian denoising on bounded-support data (`rem: denoising with
convex order is trivial`) from Section 4.4 of Joshua Zoen-Git Hiew, Tongseok Lim, Brendan Pass,
and Marcelo Cruz de Souza, *"Data denoising with self consistency, variance maximization, and the
Kantorovich dominance"* (`arXiv:2502.02925v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_02925.gaussianW2`, `Papers.arxiv_2502_02925.factorLoadingMatrix`,
  `Papers.arxiv_2502_02925.linearGaussianLaw`, `Papers.arxiv_2502_02925.noisyFactorLaw`,
  `Papers.arxiv_2502_02925.pcaGaussianDomain`:
  Gaussian factor domain `(PCAD)` and noisy factor law $Y = L^* W + R$.
* `Papers.arxiv_2502_02925.pcaParamSlice`,
  `Papers.arxiv_2502_02925.isCompact_pcaGaussianDomain_inter_variance_le`,
  `Papers.arxiv_2502_02925.isClosed_pcaGaussianDomain`,
  `Papers.arxiv_2502_02925.isCompact_pcaGaussianDomain_inter_kdrSublevel`:
  Lemma `PCADcompact` and compactness of $\mathcal{D} \cap \mathcal{M}_\nu^K$.
* `Papers.arxiv_2502_02925.pcaGaussianDomain_inter_convexOrderSublevel_eq_singleton_of_bounded`,
  `Papers.arxiv_2502_02925.pcaGaussianDomain_inter_convexOrderSublevel_eq_singleton_of_finite`:
  Remark `rem: denoising with convex order is trivial`.

## Source correspondence & errata

`KantorovichOrder-SIMODS-ver3.tex`, lines 1037–1070
(`arXiv:2502.02925v2`). Errata: None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace MatrixOrder
open scoped Papers.arxiv_2502_02925

namespace Papers.arxiv_2502_02925

section GaussianFactorDomain

theorem hasFiniteMoment_multivariateGaussian {d : ℕ} (m : Euc d) (S : Matrix (Fin d) (Fin d) ℝ) :
    TauCeti.HasFiniteMoment 2 (multivariateGaussian m S) := by
  rw [← Measure.map_id (μ := multivariateGaussian m S),
    TauCeti.hasFiniteMoment_map_iff_memLp_edist measurable_id.aemeasurable 0]
  exact (memLp_congr_eNorm measurable_id.aestronglyMeasurable
    (measurable_edist_left.comp_aemeasurable measurable_id.aemeasurable).aestronglyMeasurable
    (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).1 IsGaussian.memLp_two_id

/-- Multivariate Gaussian law $\mathcal{N}(m, S)$ on $\mathbb{R}^d$ in
$\mathcal{P}_2(\mathbb{R}^d)$. -/
def gaussianW2 {d : ℕ} (m : Euc d) (S : Matrix (Fin d) (Fin d) ℝ) : W2Space d :=
  mkW2 (multivariateGaussian m S) (hasFiniteMoment_multivariateGaussian m S)

theorem gaussianW2_def {d : ℕ} (m : Euc d) (S : Matrix (Fin d) (Fin d) ℝ) :
    gaussianW2 m S =
      mkW2 (multivariateGaussian m S) (hasFiniteMoment_multivariateGaussian m S) := by rfl

@[simp, grind =] theorem w2Measure_gaussianW2 {d : ℕ} (m : Euc d) (S : Matrix (Fin d) (Fin d) ℝ) :
    w2Measure (gaussianW2 m S) = multivariateGaussian m S := by
  rw [gaussianW2_def, w2Measure_mkW2]

@[grind =] theorem w2Mean_gaussianW2 {d : ℕ} (m : Euc d) (S : Matrix (Fin d) (Fin d) ℝ) :
    w2Mean (gaussianW2 m S) = m := by
  rw [w2Mean_apply, w2Measure_gaussianW2]; exact integral_id_multivariateGaussian

theorem isCentered_gaussianW2_zero {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    isCentered (gaussianW2 0 S) := by rw [isCentered_iff, w2Mean_gaussianW2]

@[simp] theorem gaussianW2_zero_right {d : ℕ} (m : Euc d) :
    gaussianW2 m (0 : Matrix (Fin d) (Fin d) ℝ) = diracW2 m := by
  apply w2_ext
  rw [w2Measure_gaussianW2, TauCeti.Probability.multivariateGaussian_zero_right,
    w2Measure_diracW2]

theorem w2SecondMoment_gaussianW2_zero {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) : w2SecondMoment (gaussianW2 0 S) = Matrix.trace S := by
  have h := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (multivariateGaussian 0 S) IsGaussian.memLp_two_id (0 : Euc d)
  rw [integral_id_multivariateGaussian, sub_zero, norm_zero, sq, mul_zero, zero_add,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hS] at h
  rw [w2SecondMoment_apply, w2Measure_gaussianW2]; simpa only [sub_zero] using h

theorem w2Variance_gaussianW2 {d : ℕ} (m : Euc d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) : w2Variance (gaussianW2 m S) = Matrix.trace S := by
  have h := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (multivariateGaussian m S) IsGaussian.memLp_two_id m
  rw [integral_id_multivariateGaussian, sub_self, norm_zero, sq, mul_zero, zero_add,
    TauCeti.Probability.covMatrix_multivariateGaussian m hS] at h
  rw [w2Variance_apply, w2Measure_gaussianW2, w2Mean_gaussianW2]; exact h

/-- Factor loading matrix $L = U \Lambda^{1/2} = U \mathrm{diag}(\sqrt{\lambda_1}, \dots,
\sqrt{\lambda_m}) \in \mathbb{R}^{d \times m}$. -/
def factorLoadingMatrix {d m : ℕ} (U : Matrix (Fin d) (Fin m) ℝ) (lam : Fin m → ℝ) :
    Matrix (Fin d) (Fin m) ℝ := U * Matrix.diagonal (fun i ↦ Real.sqrt (lam i))

theorem factorLoadingMatrix_def {d m : ℕ} (U : Matrix (Fin d) (Fin m) ℝ) (lam : Fin m → ℝ) :
    factorLoadingMatrix U lam = U * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) := by rfl

@[simp, grind =]
theorem factorLoadingMatrix_apply {d m : ℕ} (U : Matrix (Fin d) (Fin m) ℝ) (lam : Fin m → ℝ)
    (i : Fin d) (j : Fin m) :
    factorLoadingMatrix U lam i j = (U * Matrix.diagonal (fun k ↦ Real.sqrt (lam k))) i j := by
  rfl

theorem factorLoadingMatrix_mul_transpose {d m : ℕ} (U : Matrix (Fin d) (Fin m) ℝ)
    {lam : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    factorLoadingMatrix U lam * (factorLoadingMatrix U lam).transpose =
      U * Matrix.diagonal lam * U.transpose := by
  rw [factorLoadingMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose,
    ← Matrix.mul_assoc, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
  rw [show (fun i ↦ Real.sqrt (lam i) * Real.sqrt (lam i)) = lam from
    funext fun i ↦ Real.mul_self_sqrt (hlam i)]

/-- Positive semidefiniteness of Gram products $L L^\top$. -/
theorem posSemidef_mul_transpose {d m : ℕ} (L : Matrix (Fin d) (Fin m) ℝ) :
    (L * L.transpose).PosSemidef := by
  simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosSemidef.one (n := Fin m) (R := ℝ)).mul_mul_conjTranspose_same L

/-- Centered Gaussian factor law $\mu_L = \mathcal{L}(L W) = \mathcal{N}(0, L L^\top)$ in
$\mathcal{P}_2(\mathbb{R}^d)$, where $W \sim \mathcal{N}(0, I_m)$. -/
def linearGaussianLaw {d m : ℕ} (L : Matrix (Fin d) (Fin m) ℝ) : W2Space d :=
  gaussianW2 0 (L * L.transpose)

theorem linearGaussianLaw_def {d m : ℕ} (L : Matrix (Fin d) (Fin m) ℝ) :
    linearGaussianLaw L = gaussianW2 0 (L * L.transpose) := by rfl

@[simp, grind =] theorem w2Measure_linearGaussianLaw {d m : ℕ} (L : Matrix (Fin d) (Fin m) ℝ) :
    w2Measure (linearGaussianLaw L) = multivariateGaussian 0 (L * L.transpose) := by
  rw [linearGaussianLaw_def, w2Measure_gaussianW2]

/-- Generative pushforward identity $\mu_L = \mathcal{L}(L W)$ for
$W \sim \mathcal{N}(0, I_m)$. -/
theorem w2Measure_linearGaussianLaw_eq_map_stdGaussian {d m : ℕ} (L : Matrix (Fin d) (Fin m) ℝ) :
    w2Measure (linearGaussianLaw L) =
      (stdGaussian (Euc m)).map (fun w : Euc m ↦ L.toEuclideanLin w) := by
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian (0 : Euc m)
    (Matrix.PosSemidef.one (n := Fin m) (R := ℝ)) L (0 : Euc d)
  simp only [multivariateGaussian_zero_one, add_zero, map_zero, Matrix.mul_one] at hmap
  rw [w2Measure_linearGaussianLaw, hmap]

theorem isCentered_linearGaussianLaw {d m : ℕ} (L : Matrix (Fin d) (Fin m) ℝ) :
    isCentered (linearGaussianLaw L) := by
  rw [linearGaussianLaw_def]; exact isCentered_gaussianW2_zero _

theorem w2SecondMoment_linearGaussianLaw {d m : ℕ} (L : Matrix (Fin d) (Fin m) ℝ) :
    w2SecondMoment (linearGaussianLaw L) = Matrix.trace (L * L.transpose) := by
  rw [linearGaussianLaw_def]; exact w2SecondMoment_gaussianW2_zero (posSemidef_mul_transpose L)

theorem w2Variance_linearGaussianLaw {d m : ℕ} (L : Matrix (Fin d) (Fin m) ℝ) :
    w2Variance (linearGaussianLaw L) = Matrix.trace (L * L.transpose) := by
  rw [linearGaussianLaw_def]; exact w2Variance_gaussianW2 0 (posSemidef_mul_transpose L)

/-- Population law $\nu = \mathcal{L}(L^* W + R) = \mathcal{N}(0, L^* (L^*)^\top + \sigma^2 I_d)$
for the noisy latent-factor model $Y = L^* W + R$. -/
def noisyFactorLaw {d m : ℕ} (LStar : Matrix (Fin d) (Fin m) ℝ) (σ : ℝ) : W2Space d :=
  gaussianW2 0 (LStar * LStar.transpose + σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))

theorem noisyFactorLaw_def {d m : ℕ} (LStar : Matrix (Fin d) (Fin m) ℝ) (σ : ℝ) :
    noisyFactorLaw LStar σ =
      gaussianW2 0 (LStar * LStar.transpose + σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by rfl

@[simp, grind =]
theorem w2Measure_noisyFactorLaw {d m : ℕ} (LStar : Matrix (Fin d) (Fin m) ℝ) (σ : ℝ) :
    w2Measure (noisyFactorLaw LStar σ) =
      multivariateGaussian 0
        (LStar * LStar.transpose + σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [noisyFactorLaw_def, w2Measure_gaussianW2]

theorem isCentered_noisyFactorLaw {d m : ℕ} (LStar : Matrix (Fin d) (Fin m) ℝ) (σ : ℝ) :
    isCentered (noisyFactorLaw LStar σ) := by
  rw [noisyFactorLaw_def]; exact isCentered_gaussianW2_zero _

/-- Positive semidefiniteness of the noisy factor covariance
$L^* (L^*)^\top + \sigma^2 I_d$. -/
theorem posSemidef_noisyFactorCov {d m : ℕ} (LStar : Matrix (Fin d) (Fin m) ℝ) (σ : ℝ) :
    (LStar * LStar.transpose + σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
  (posSemidef_mul_transpose LStar).add (Matrix.PosSemidef.one.smul (sq_nonneg σ))

/-- Generative law identity $\mathcal{L}(L^* W + R) = \mathcal{N}(0, L^* (L^*)^\top + \sigma^2
I_d)$ for independent $W \sim \mathcal{N}(0, I_m)$ and $R \sim \mathcal{N}(0, \sigma^2 I_d)$. -/
theorem w2Measure_noisyFactorLaw_eq_map_prod {d m : ℕ} (LStar : Matrix (Fin d) (Fin m) ℝ)
    (σ : ℝ) :
    w2Measure (noisyFactorLaw LStar σ) =
      ((stdGaussian (Euc m)).prod
        (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)))).map
        (fun p : Euc m × Euc d ↦ LStar.toEuclideanLin p.1 + p.2) := by
  let γR : Measure (Euc d) := multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hfL : Measurable (fun w : Euc m ↦ LStar.toEuclideanLin w) :=
    LStar.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hconv : ((stdGaussian (Euc m)).prod γR).map
      (fun p : Euc m × Euc d ↦ LStar.toEuclideanLin p.1 + p.2) =
      ((stdGaussian (Euc m)).map (fun w : Euc m ↦ LStar.toEuclideanLin w)) ∗ γR := by
    have hprod := Measure.map_prod_map (stdGaussian (Euc m)) γR hfL measurable_id
    rw [Measure.map_id] at hprod
    rw [Measure.conv, hprod, Measure.map_map (g := fun x : Euc d × Euc d ↦ x.1 + x.2)
      (continuous_fst.add continuous_snd).measurable (hfL.prodMap measurable_id)]; rfl
  rw [hconv, ← w2Measure_linearGaussianLaw_eq_map_stdGaussian, w2Measure_linearGaussianLaw,
    w2Measure_noisyFactorLaw]
  apply Measure.ext_of_charFun; ext t
  have hS1 := posSemidef_mul_transpose LStar
  have hS2 : (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  rw [charFun_conv, charFun_multivariateGaussian hS1, charFun_multivariateGaussian hS2,
    charFun_multivariateGaussian (hS1.add hS2)]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_add,
    Matrix.add_mulVec, dotProduct_add, Complex.ofReal_add]
  congr 1; ring

/-- Equivalence between $U^\top U = I_m$ and orthonormality of the columns of $U \in
\mathbb{R}^{d \times m}$. -/
theorem transpose_mul_self_eq_one_iff_orthonormal_cols {d m : ℕ} (U : Matrix (Fin d) (Fin m) ℝ) :
    U.transpose * U = 1 ↔ Orthonormal ℝ (fun j : Fin m ↦ WithLp.toLp 2 (fun i : Fin d ↦ U i j)) :=
  by
  rw [orthonormal_iff_ite, ← Matrix.ext_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  have hcol := inner_matrix_col_col U U i j
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hcol
  rw [← hcol, Matrix.one_apply]; rfl

/-- Gaussian factor cone domain $\mathcal{D}$ from `(PCAD)`: $\mu_L = \mathcal{L}(L W)$ with
$L = U \Lambda^{1/2}$, $U^\top U = I_m$, and $\lambda_1 \ge \dots \ge \lambda_m \ge 0$. -/
def pcaGaussianDomain (d m : ℕ) : Set (W2Space d) :=
  {μ | ∃ (U : Matrix (Fin d) (Fin m) ℝ) (lam : Fin m → ℝ),
    U.transpose * U = 1 ∧ Antitone lam ∧ (∀ i, 0 ≤ lam i) ∧
      μ = linearGaussianLaw (factorLoadingMatrix U lam)}

theorem pcaGaussianDomain_def (d m : ℕ) :
    pcaGaussianDomain d m =
      {μ | ∃ (U : Matrix (Fin d) (Fin m) ℝ) (lam : Fin m → ℝ),
        U.transpose * U = 1 ∧ Antitone lam ∧ (∀ i, 0 ≤ lam i) ∧
          μ = linearGaussianLaw (factorLoadingMatrix U lam)} := by rfl

@[simp, grind =] theorem mem_pcaGaussianDomain_iff {d m : ℕ} {μ : W2Space d} :
    μ ∈ pcaGaussianDomain d m ↔
      ∃ (U : Matrix (Fin d) (Fin m) ℝ) (lam : Fin m → ℝ),
        U.transpose * U = 1 ∧ Antitone lam ∧ (∀ i, 0 ≤ lam i) ∧
          μ = linearGaussianLaw (factorLoadingMatrix U lam) := by rfl

theorem isCentered_of_mem_pcaGaussianDomain {d m : ℕ} {μ : W2Space d}
    (hμ : μ ∈ pcaGaussianDomain d m) : isCentered μ := by
  obtain ⟨U, lam, _, _, _, rfl⟩ := mem_pcaGaussianDomain_iff.mp hμ
  exact isCentered_linearGaussianLaw _

/-- For $\mu_L = \mathcal{L}(U \Lambda^{1/2} W)$ with $U^\top U = I_m$ and $\lambda_i \ge 0$,
$\mathrm{Var}(\mu_L) = \sum_{i=1}^m \lambda_i$ (Section 4.4, proof of Lemma `PCADcompact`). -/
theorem w2Variance_factorLoadingMatrix {d m : ℕ} {U : Matrix (Fin d) (Fin m) ℝ}
    (hU : U.transpose * U = 1) {lam : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    w2Variance (linearGaussianLaw (factorLoadingMatrix U lam)) = ∑ i : Fin m, lam i := by
  rw [w2Variance_linearGaussianLaw, factorLoadingMatrix_mul_transpose U hlam,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace_diagonal]

theorem isCone_pcaGaussianDomain (d m : ℕ) : IsCone (pcaGaussianDomain d m) := by
  intro μ hμ c _hc
  obtain ⟨U, lam, hU, hanti, hnonneg, rfl⟩ := mem_pcaGaussianDomain_iff.mp hμ
  refine mem_pcaGaussianDomain_iff.mpr ⟨U, fun i ↦ c ^ 2 * lam i, hU,
    fun i j hij ↦ mul_le_mul_of_nonneg_left (hanti hij) (sq_nonneg c),
    fun i ↦ mul_nonneg (sq_nonneg c) (hnonneg i), ?_⟩
  apply w2_ext
  rw [w2Measure_dilation, w2Measure_linearGaussianLaw, w2Measure_linearGaussianLaw,
    factorLoadingMatrix_mul_transpose U hnonneg,
    factorLoadingMatrix_mul_transpose U (fun i ↦ mul_nonneg (sq_nonneg c) (hnonneg i))]
  have hS : (U * Matrix.diagonal lam * U.transpose).PosSemidef := by
    rw [← factorLoadingMatrix_mul_transpose U hnonneg]; exact posSemidef_mul_transpose _
  have hscale := TauCeti.Probability.map_add_smul_multivariateGaussian (0 : Euc d) hS 0 c
  simp only [zero_add, smul_zero] at hscale
  rw [hscale]; congr 1; ext i j
  simp [Matrix.mul_apply, Matrix.diagonal_apply, Finset.mul_sum, mul_assoc, mul_left_comm]

theorem exists_stiefelMatrix {d m : ℕ} (hmd : m ≤ d) :
    ∃ U : Matrix (Fin d) (Fin m) ℝ, U.transpose * U = 1 := by
  refine ⟨Matrix.of fun (i : Fin d) (j : Fin m) ↦ if i.1 = j.1 then (1 : ℝ) else 0, ?_⟩
  ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply]; simp only [Matrix.transpose_apply,
    Matrix.of_apply]
  have hsum : (∑ x : Fin d, (if x.1 = j₁.1 then (1 : ℝ) else 0) *
      (if x.1 = j₂.1 then (1 : ℝ) else 0)) =
      ∑ x : Fin d, if x = Fin.castLE hmd j₁ then (if j₁ = j₂ then (1 : ℝ) else 0) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x = Fin.castLE hmd j₁
    · subst hx; simp [Fin.ext_iff]
    · simp [hx, show x.1 ≠ j₁.1 from fun h ↦ hx (Fin.ext h)]
  rw [hsum, Finset.sum_ite_eq']; simp

theorem diracW2_zero_mem_pcaGaussianDomain {d m : ℕ} (hmd : m ≤ d) :
    diracW2 0 ∈ pcaGaussianDomain d m := by
  obtain ⟨U, hU⟩ := exists_stiefelMatrix hmd
  refine mem_pcaGaussianDomain_iff.mpr ⟨U, 0, hU, antitone_const, fun _ ↦ le_rfl, ?_⟩
  have h0 : factorLoadingMatrix U (0 : Fin m → ℝ) = 0 := by rw [factorLoadingMatrix_def]; simp
  rw [h0, linearGaussianLaw_def, Matrix.zero_mul, gaussianW2_zero_right]

/-- Equivalence between KDR variance maximization `(12)` and the relaxed $\mathcal{W}_2^2$
problem `(5)` on `(PCAD)` (Section 4.4, equation `(PCAD)` discussion). -/
theorem kdrOptSet_pcaGaussianDomain_eq_relaxedOptSet {d m : ℕ} {ν : W2Space d}
    (hν : isCentered ν) :
    kdrOptSet (pcaGaussianDomain d m) ν Set.univ = relaxedOptSet (pcaGaussianDomain d m) ν :=
  kdrOptSet_eq_relaxedOptSet hν (isCone_pcaGaussianDomain d m)
    (Or.inr fun _ ↦ isCentered_of_mem_pcaGaussianDomain)

theorem w2Sq_linearGaussianLaw_le_trace {d m : ℕ} (L₁ L₂ : Matrix (Fin d) (Fin m) ℝ) :
    w2Sq (linearGaussianLaw L₁) (linearGaussianLaw L₂) ≤
      Matrix.trace ((L₁ - L₂) * (L₁ - L₂).transpose) := by
  let f₁ : Euc m → Euc d := fun w ↦ L₁.toEuclideanLin w
  let f₂ : Euc m → Euc d := fun w ↦ L₂.toEuclideanLin w
  have hf₁ : Measurable f₁ := L₁.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hf₂ : Measurable f₂ := L₂.toEuclideanLin.continuous_of_finiteDimensional.measurable
  let π : Measure (Euc d × Euc d) := (stdGaussian (Euc m)).map (fun w ↦ (f₁ w, f₂ w))
  have hπ' : TauCeti.IsCoupling π (w2Measure (linearGaussianLaw L₁))
      (w2Measure (linearGaussianLaw L₂)) := by
    rw [w2Measure_linearGaussianLaw_eq_map_stdGaussian L₁,
      w2Measure_linearGaussianLaw_eq_map_stdGaussian L₂]
    exact TauCeti.isCoupling_map_prodMk_of_aemeasurable hf₁.aemeasurable hf₂.aemeasurable rfl rfl
  have hπ : isCoupling π (linearGaussianLaw L₁) (linearGaussianLaw L₂) := isCoupling_iff.mpr hπ'
  let fdiff : Euc m → Euc d := fun w ↦ (L₁ - L₂).toEuclideanLin w
  have hfdiff : Measurable fdiff :=
    (L₁ - L₂).toEuclideanLin.continuous_of_finiteDimensional.measurable
  calc w2Sq (linearGaussianLaw L₁) (linearGaussianLaw L₂)
      ≤ ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ^ 2 ∂π := w2Sq_le_integral hπ
    _ = ∫ w : Euc m, ‖f₁ w - f₂ w‖ ^ 2 ∂(stdGaussian (Euc m)) :=
        integral_map (f := fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ 2)
          (hf₁.prodMk hf₂).aemeasurable (integrable_norm_sq_coupling hπ).aestronglyMeasurable
    _ = ∫ w : Euc m, ‖fdiff w‖ ^ 2 ∂(stdGaussian (Euc m)) :=
        integral_congr_ae (.of_forall fun w ↦ by dsimp [f₁, f₂, fdiff]; rw [map_sub]; rfl)
    _ = ∫ x : Euc d, ‖x‖ ^ 2 ∂((stdGaussian (Euc m)).map fdiff) :=
        (integral_map (f := fun x : Euc d ↦ ‖x‖ ^ 2) hfdiff.aemeasurable
          (continuous_norm.pow 2).aestronglyMeasurable).symm
    _ = w2SecondMoment (linearGaussianLaw (L₁ - L₂)) := by
        rw [← w2Measure_linearGaussianLaw_eq_map_stdGaussian (L₁ - L₂), w2SecondMoment_apply]
    _ = Matrix.trace ((L₁ - L₂) * (L₁ - L₂).transpose) :=
        w2SecondMoment_linearGaussianLaw (L₁ - L₂)

theorem continuous_linearGaussianLaw {d m : ℕ} :
    Continuous (linearGaussianLaw (d := d) (m := m)) := by
  rw [continuous_iff_continuousAt]; intro L₀; rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have htr_cont : Continuous (fun L : Matrix (Fin d) (Fin m) ℝ ↦
      Real.sqrt (Matrix.trace ((L - L₀) * (L - L₀).transpose))) :=
    Real.continuous_sqrt.comp (Continuous.matrix_trace
      ((continuous_id.sub continuous_const).matrix_mul
        (continuous_id.sub continuous_const).matrix_transpose))
  have hlim : Tendsto (fun L : Matrix (Fin d) (Fin m) ℝ ↦
      Real.sqrt (Matrix.trace ((L - L₀) * (L - L₀).transpose))) (𝓝 L₀) (𝓝 0) := by
    simpa using (htr_cont.continuousAt (x := L₀)).tendsto
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun L ↦ ?_) hlim
  rw [← Real.sqrt_sq dist_nonneg, ← w2Sq_apply]
  exact Real.sqrt_le_sqrt (w2Sq_linearGaussianLaw_le_trace L L₀)

theorem continuous_factorLoadingMatrix {d m : ℕ} :
    Continuous (fun p : Matrix (Fin d) (Fin m) ℝ × (Fin m → ℝ) ↦
      factorLoadingMatrix p.1 p.2) := by
  have hdiag : Continuous (fun lam : Fin m → ℝ ↦ Matrix.diagonal (fun i ↦ Real.sqrt (lam i))) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      exact Real.continuous_sqrt.comp (continuous_apply i)
    · simp only [Matrix.diagonal_apply_ne _ hij]; exact continuous_const
  have hfn : (fun p : Matrix (Fin d) (Fin m) ℝ × (Fin m → ℝ) ↦ factorLoadingMatrix p.1 p.2) =
      fun p ↦ p.1 * Matrix.diagonal (fun i ↦ Real.sqrt (p.2 i)) := by
    ext p i j; rw [factorLoadingMatrix_apply]
  rw [hfn]; exact continuous_fst.matrix_mul (hdiag.comp continuous_snd)

/-- Compact parameter slice of pairs $(U, \lambda)$ with $U^\top U = I_m$,
$\lambda_1 \ge \dots \ge \lambda_m \ge 0$, and $\sum_{i=1}^m \lambda_i \le \delta$. -/
def pcaParamSlice (d m : ℕ) (δ : ℝ) : Set (Matrix (Fin d) (Fin m) ℝ × (Fin m → ℝ)) :=
  {p | p.1.transpose * p.1 = 1 ∧ Antitone p.2 ∧ (∀ i, 0 ≤ p.2 i) ∧ ∑ i : Fin m, p.2 i ≤ δ}

theorem pcaParamSlice_def (d m : ℕ) (δ : ℝ) :
    pcaParamSlice d m δ =
      {p | p.1.transpose * p.1 = 1 ∧ Antitone p.2 ∧ (∀ i, 0 ≤ p.2 i) ∧ ∑ i : Fin m, p.2 i ≤ δ} :=
  by rfl

@[simp, grind =]
theorem mem_pcaParamSlice_iff {d m : ℕ} {δ : ℝ}
    {p : Matrix (Fin d) (Fin m) ℝ × (Fin m → ℝ)} :
    p ∈ pcaParamSlice d m δ ↔
      p.1.transpose * p.1 = 1 ∧ Antitone p.2 ∧ (∀ i, 0 ≤ p.2 i) ∧ ∑ i : Fin m, p.2 i ≤ δ := by
  rfl

/-- Compactness of the parameter slice `pcaParamSlice d m δ`. -/
theorem isCompact_pcaParamSlice (d m : ℕ) (δ : ℝ) : IsCompact (pcaParamSlice d m δ) := by
  rcases lt_or_ge δ 0 with hδneg | _hδ0
  · suffices pcaParamSlice d m δ = ∅ by rw [this]; exact isCompact_empty
    ext p; simp only [mem_pcaParamSlice_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ _ hnonneg hsum
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hnonneg i]
  · let K_U : Set (Matrix (Fin d) (Fin m) ℝ) :=
      Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1
    let K_L : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) δ
    have hKU : IsCompact K_U :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hKL : IsCompact K_L := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hsub : pcaParamSlice d m δ ⊆ K_U ×ˢ K_L := by
      rintro ⟨U, lam⟩ hmem
      obtain ⟨hU, _, hnonneg, hsum⟩ := mem_pcaParamSlice_iff.mp hmem
      refine ⟨fun i _ j _ ↦ ?_, fun i _ ↦ ⟨hnonneg i,
        (Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ i)).trans hsum⟩⟩
      have hdiag : (U.transpose * U) j j = 1 := by rw [hU, Matrix.one_apply_eq]
      rw [Matrix.mul_apply] at hdiag
      have hle : U i j ^ 2 ≤ ∑ k : Fin d, U k j * U k j := by
        simpa [sq] using Finset.single_le_sum (f := fun k : Fin d ↦ U k j * U k j)
          (fun k _ ↦ mul_self_nonneg (U k j)) (Finset.mem_univ i)
      have hsq : U i j ^ 2 ≤ 1 := by simpa [Matrix.transpose_apply] using hle.trans_eq hdiag
      exact abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq))
    have hclosed : IsClosed (pcaParamSlice d m δ) := by
      simp only [pcaParamSlice, Antitone, Set.ofPred_and, Set.ofPred_forall]
      refine (isClosed_eq (continuous_fst.matrix_transpose.matrix_mul continuous_fst)
        continuous_const).inter ?_
      refine ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_le ((continuous_apply j).comp continuous_snd)
          ((continuous_apply i).comp continuous_snd)).inter ?_)
      refine (isClosed_iInter fun i : Fin m ↦ isClosed_le continuous_const
        (by fun_prop : Continuous fun p : Matrix (Fin d) (Fin m) ℝ × (Fin m → ℝ) ↦
          p.2 i)).inter ?_
      exact isClosed_le
        (by fun_prop : Continuous fun p : Matrix (Fin d) (Fin m) ℝ × (Fin m → ℝ) ↦
          ∑ i : Fin m, p.2 i)
        continuous_const
    exact (hKU.prod hKL).of_isClosed_subset hclosed hsub

/-- **$\mathcal{W}_2$-compactness of variance-bounded slices of `(PCAD)`** (Section 4.4, Lemma
`PCADcompact`). -/
theorem isCompact_pcaGaussianDomain_inter_variance_le (d m : ℕ) (δ : ℝ) :
    IsCompact (pcaGaussianDomain d m ∩ {μ | w2Variance μ ≤ δ}) := by
  have himg : pcaGaussianDomain d m ∩ {μ | w2Variance μ ≤ δ} =
      (fun p : Matrix (Fin d) (Fin m) ℝ × (Fin m → ℝ) ↦
        linearGaussianLaw (factorLoadingMatrix p.1 p.2)) '' pcaParamSlice d m δ := by
    ext μ
    simp only [Set.mem_inter_iff, mem_pcaGaussianDomain_iff, Set.mem_ofPred, Set.mem_image,
      Prod.exists, mem_pcaParamSlice_iff]
    constructor
    · rintro ⟨⟨U, lam, hU, hanti, hnonneg, rfl⟩, hvar⟩
      rw [w2Variance_factorLoadingMatrix hU hnonneg] at hvar
      exact ⟨U, lam, ⟨hU, hanti, hnonneg, hvar⟩, rfl⟩
    · rintro ⟨U, lam, ⟨hU, hanti, hnonneg, hsum⟩, rfl⟩
      exact ⟨⟨U, lam, hU, hanti, hnonneg, rfl⟩,
        (w2Variance_factorLoadingMatrix hU hnonneg).trans_le hsum⟩
  rw [himg]
  exact (isCompact_pcaParamSlice d m δ).image
    (continuous_linearGaussianLaw.comp continuous_factorLoadingMatrix)

/-- The Gaussian factor cone domain `(PCAD)` is $\mathcal{W}_2$-closed. -/
theorem isClosed_pcaGaussianDomain (d m : ℕ) : IsClosed (pcaGaussianDomain d m) := by
  refine IsSeqClosed.isClosed fun μs μ hmem hlim ↦ ?_
  obtain ⟨δ, hδ⟩ := ((continuous_w2Variance.continuousAt.tendsto).comp hlim).bddAbove_range
  have hmemK : ∀ n, μs n ∈ pcaGaussianDomain d m ∩ {η | w2Variance η ≤ δ} :=
    fun n ↦ ⟨hmem n, hδ (Set.mem_range_self n)⟩
  exact ((isCompact_pcaGaussianDomain_inter_variance_le d m δ).isClosed.isSeqClosed hmemK hlim).1

/-- For centered $\nu$, $\mathcal{D} \cap \mathcal{M}_\nu^K$ is $\mathcal{W}_2$-compact (Section
4.4, first step of proof of Theorem `PCADthm`). -/
theorem isCompact_pcaGaussianDomain_inter_kdrSublevel {d m : ℕ} {ν : W2Space d}
    (hν : isCentered ν) : IsCompact (pcaGaussianDomain d m ∩ kdrSublevel ν) := by
  have heq : pcaGaussianDomain d m ∩ kdrSublevel ν =
      (pcaGaussianDomain d m ∩ {μ | w2Variance μ ≤ w2SecondMoment ν}) ∩ kdrSublevel ν := by
    ext μ; simp only [Set.mem_inter_iff, Set.mem_ofPred, mem_kdrSublevel_iff]
    refine ⟨fun ⟨hD, hK⟩ ↦ ⟨⟨hD, ?_⟩, hK⟩, fun ⟨⟨hD, _⟩, hK⟩ ↦ ⟨hD, hK⟩⟩
    rw [w2Variance_eq_secondMoment_of_centered (isCentered_of_mem_pcaGaussianDomain hD)]
    exact secondMoment_le_of_kdr hν hK
  rw [heq]
  exact (isCompact_pcaGaussianDomain_inter_variance_le d m (w2SecondMoment ν)).inter_right
    (isClosed_kdrSublevel ν)

/-- Any centered $\nu \in \mathcal{P}_{2,0}(\mathbb{R}^d)$ dominates $\delta_0$ in convex order.
-/
theorem convexOrder_diracW2_zero {d : ℕ} {ν : W2Space d} (hν : isCentered ν) :
    convexOrder (diracW2 0) ν := by
  rw [convexOrder_iff, w2Measure_diracW2]
  exact ProbabilityTheory.convexOrder_dirac_of_integral_id_eq (w2Measure_hasFiniteFirstMoment ν)
    (by rw [← w2Mean_apply, isCentered_iff.mp hν])

/-- **Triviality of convex-order denoising on `(PCAD)` for bounded data** (Section 4.4, Remark
`rem: denoising with convex order is trivial`): for any centered $\nu$ supported in a closed ball,
$\mathcal{D} \cap \{\mu \preceq_{\mathrm{C}} \nu\} = \{\delta_0\}$. -/
theorem pcaGaussianDomain_inter_convexOrderSublevel_eq_singleton_of_bounded {d m : ℕ}
    (hmd : m ≤ d) {ν : W2Space d} (hν : isCentered ν) {R : ℝ}
    (hsupp : isSupportedIn (Metric.closedBall (0 : Euc d) R) ν) :
    pcaGaussianDomain d m ∩ convexOrderSublevel ν = {diracW2 0} := by
  ext μ; simp only [Set.mem_inter_iff, mem_convexOrderSublevel_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hμD, hcx⟩
    obtain ⟨U, lam, _, _, _, rfl⟩ := mem_pcaGaussianDomain_iff.mp hμD
    let L := factorLoadingMatrix U lam
    let R' : ℝ := max R 0
    let f : Euc d → ℝ := fun x ↦ max (‖x‖ - R') 0
    have hf_conv : ConvexOn ℝ Set.univ f :=
      (convexOn_univ_norm.add_const (-R')).sup (convexOn_const 0 convex_univ)
    have hf_lip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, f]
      calc |max (‖x‖ - R') 0 - max (‖y‖ - R') 0|
          ≤ max |(‖x‖ - R') - (‖y‖ - R')| |0 - 0| := abs_max_sub_max_le_max _ _ _ _
        _ = |‖x‖ - ‖y‖| := by
            rw [sub_sub_sub_cancel_right, sub_self, abs_zero, max_eq_left (abs_nonneg _)]
        _ ≤ dist x y := by rw [dist_eq_norm]; exact abs_norm_sub_norm_le x y
    have hf_μ : Integrable f (w2Measure (linearGaussianLaw L)) :=
      ProbabilityTheory.integrable_of_lipschitzWith_of_integrable_id
        (w2Measure_integrable_id _) hf_lip
    have hf_ν : Integrable f (w2Measure ν) :=
      ProbabilityTheory.integrable_of_lipschitzWith_of_integrable_id
        (w2Measure_integrable_id _) hf_lip
    have hν_zero : ∫ y : Euc d, f y ∂(w2Measure ν) = 0 := by
      have hae : ∀ᵐ y ∂(w2Measure ν), y ∈ Metric.closedBall (0 : Euc d) R := by
        rw [ae_iff]; exact (isSupportedIn_iff_compl_eq_zero
          Metric.isClosed_closedBall.measurableSet).mp hsupp
      refine integral_eq_zero_of_ae (hae.mono fun y hy ↦ max_eq_right ?_)
      have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      linarith [le_max_left R 0]
    have hle := (convexOrder_iff.mp hcx).integral_le hf_conv hf_lip.continuous hf_μ hf_ν
    rw [hν_zero] at hle
    have hae_f0 : f =ᵐ[w2Measure (linearGaussianLaw L)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ le_max_right _ _) hf_μ).mp
        (le_antisymm hle (integral_nonneg fun _ ↦ le_max_right _ _))
    have hball_null : w2Measure (linearGaussianLaw L) (Metric.closedBall (0 : Euc d) R')ᶜ = 0 := by
      rw [← mem_ae_iff]; refine hae_f0.mono fun x hx ↦ ?_
      have hmax0 : max (‖x‖ - R') 0 = 0 := hx
      have hleR' : ‖x‖ - R' ≤ 0 := hmax0 ▸ le_max_left _ _
      simpa [Metric.mem_closedBall, dist_zero_right] using sub_nonpos.mp hleR'
    have hL0 : L = 0 := by
      by_contra hne
      have hex : ∃ i : Fin d, ∃ j : Fin m, L i j ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (Matrix.ext hall)
      obtain ⟨i, j, hij⟩ := hex
      let S : Matrix (Fin d) (Fin d) ℝ := L * L.transpose
      have hSii_pos : 0 < S i i := by
        dsimp [S]; rw [Matrix.mul_apply]
        exact lt_of_lt_of_le (by rw [Matrix.transpose_apply]; exact mul_self_pos.mpr hij)
          (Finset.single_le_sum (f := fun k : Fin m ↦ L i k * L.transpose k i)
            (fun k _ ↦ by rw [Matrix.transpose_apply]; exact mul_self_nonneg _)
            (Finset.mem_univ j))
      let v : ℝ≥0 := (S i i).toNNReal
      have hv : v ≠ 0 := fun hv0 ↦ by
        have hv' : (v : ℝ) = 0 := by rw [hv0, NNReal.coe_zero]
        rw [Real.coe_toNNReal _ hSii_pos.le] at hv'; linarith
      have hmp := measurePreserving_eval_multivariateGaussian
        (μ := (0 : Euc d)) (posSemidef_mul_transpose L) (i := i)
      have hIoi_null : gaussianReal 0 v (Set.Ioi R') = 0 := by
        have hmap_eq : (w2Measure (linearGaussianLaw L)).map (fun x : Euc d ↦ x.ofLp i) =
            gaussianReal 0 v := by rw [w2Measure_linearGaussianLaw]; simpa [v] using hmp.map_eq
        rw [← hmap_eq, Measure.map_apply hmp.measurable measurableSet_Ioi]
        refine measure_mono_null ?_ hball_null
        intro x hx hxball
        have hxi : R' < x.ofLp i := hx
        have hnorm_le : ‖x‖ ≤ R' := by simpa [Metric.mem_closedBall, dist_zero_right] using hxball
        linarith [(le_abs_self (x.ofLp i)).trans (PiLp.norm_apply_le x i)]
      have hvol := gaussianReal_absolutelyContinuous' 0 hv hIoi_null
      rw [Real.volume_Ioi] at hvol; exact ENNReal.top_ne_zero hvol
    change linearGaussianLaw L = diracW2 0
    rw [hL0, linearGaussianLaw_def, Matrix.zero_mul, gaussianW2_zero_right]
  · rintro rfl
    exact ⟨diracW2_zero_mem_pcaGaussianDomain hmd, convexOrder_diracW2_zero hν⟩

/-- Discrete/empirical specialization of Remark `rem: denoising with convex order is trivial`:
if $\nu$ is centered and has finite topological support (e.g., an empirical sample law), then
$\mathcal{D} \cap \{\mu \preceq_{\mathrm{C}} \nu\} = \{\delta_0\}$. -/
theorem pcaGaussianDomain_inter_convexOrderSublevel_eq_singleton_of_finite {d m : ℕ}
    (hmd : m ≤ d) {ν : W2Space d} (hν : isCentered ν) (hfin : (w2Measure ν).support.Finite) :
    pcaGaussianDomain d m ∩ convexOrderSublevel ν = {diracW2 0} := by
  obtain ⟨R, hR⟩ := hfin.isCompact.isBounded.subset_closedBall (0 : Euc d)
  exact pcaGaussianDomain_inter_convexOrderSublevel_eq_singleton_of_bounded hmd hν
    (isSupportedIn_of_support_subset Metric.isClosed_closedBall.measurableSet hR)

end GaussianFactorDomain

end Papers.arxiv_2502_02925
