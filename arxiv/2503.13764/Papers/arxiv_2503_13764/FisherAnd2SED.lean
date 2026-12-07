module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Partohaghighi, Roummel Marcia,
   YangQuan Chen, "Effective Dimension Aware Fractional-Order Stochastic Gradient Descent for
   Convex Optimization Problems", arXiv:2503.13764 (v2), https://arxiv.org/abs/2503.13764.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fisher Information Matrices and Two-Scale Effective Dimension (2SED)

Formalization of Section 2 (`root.tex:161–254`) of `arXiv:2503.13764v2`:

- **Definitions 1–3 (`root.tex:171–210`)**:
  Outer-product Fisher information matrix $F(\theta)$, empirical Fisher matrix $F_N(\theta)$,
  and trace-normalized Fisher matrix $\widehat{F}(\theta)$, together with symmetry, positive
  semidefiniteness, and trace normalization identities.
- **Definition 4 (`root.tex:215–234`) & Spectral Determinant Identity (Eq. (6))**:
  Positive semidefinite matrix square root $\widehat{F}(\theta)^{1/2}$ via Hermitian continuous
  functional calculus (`Matrix.IsHermitian.cfc Real.sqrt`), the spectral determinant product
  $\det(I_d + \varepsilon^{\zeta - 1} M^{1/2}) =
  \prod_{i=1}^d (1 + \varepsilon^{\zeta - 1}\sqrt{\lambda_i})$,
  the trace-controlled determinant upper bound, and the Two-Scale Effective Dimension
  $d_\zeta(\varepsilon)$.
- **Lower 2SED (Section 2.2.1, Eqs. (7)–(8), `root.tex:236–254`)**: Markovian layerwise Fisher
  information matrix $F_j(\theta_1, \dots, \theta_j)$ and iterative layerwise complexity
  $\underline{d}_\zeta^j(\varepsilon)$ across layers $j = 1, \dots, L$.

## Main declarations

- `Papers.arxiv_2503_13764.outerProductVec`: rank-one outer product $v \otimes v$ on
  `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2503_13764.fisherInformationMatrix`: Definition 1 (`root.tex:171–183`).
- `Papers.arxiv_2503_13764.empiricalFisherMatrix`: Definition 2 (`root.tex:185–193`).
- `Papers.arxiv_2503_13764.normalizedFisherMatrix`: Definition 3 (`root.tex:195–210`).
- `Papers.arxiv_2503_13764.psdMatrixSqrt`: positive semidefinite matrix square root $M^{1/2}$.
- `Papers.arxiv_2503_13764.det_one_add_smul_psdMatrixSqrt_eq_prod`: spectral determinant product.
- `Papers.arxiv_2503_13764.curvatureEffectiveDim`,
  `Papers.arxiv_2503_13764.twoScaleEffectiveDim`: Definition 4 (`root.tex:215–228`).
- `Papers.arxiv_2503_13764.layerFisherInformationMatrix`,
  `Papers.arxiv_2503_13764.layerLower2sedLogDetIntegral`,
  `Papers.arxiv_2503_13764.lowerTwoScaleEffectiveDim`: Lower 2SED (`root.tex:236–254`).

## Source correspondence

- `root.tex`, Section 2 (`lines 161–254`).
-/

public section

open Filter MeasureTheory Matrix BigOperators
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_13764

/-! ### Rank-one outer products and Fisher information matrices (Definitions 1–3) -/

/-- Rank-one outer product `v ⊗ v` of a Euclidean vector `v : EuclideanSpace ℝ (Fin d)`. -/
@[expose] def outerProductVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec v.ofLp v.ofLp

/-- Definitional unfolding of `outerProductVec`. -/
lemma outerProductVec_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    outerProductVec v = Matrix.vecMulVec v.ofLp v.ofLp := rfl

@[simp]
lemma outerProductVec_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    outerProductVec v i j = v.ofLp i * v.ofLp j := rfl

/-- The outer product `v ⊗ v` is symmetric. -/
lemma isSymm_outerProductVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (outerProductVec v).IsSymm := by
  ext i j
  simp [mul_comm]

/-- The outer product `v ⊗ v` is positive semidefinite. -/
lemma posSemidef_outerProductVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (outerProductVec v).PosSemidef := by
  simpa [outerProductVec] using Matrix.posSemidef_vecMulVec_self_star v.ofLp

/-- The trace of `v ⊗ v` equals the squared Euclidean norm `‖v‖ ^ 2`. -/
lemma trace_outerProductVec_eq_norm_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (outerProductVec v).trace = ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Matrix.trace, outerProductVec_apply, sq]

/-- **Definition 1 (`root.tex:171–183`)**: Fisher Information Matrix $F(\theta)$ for a parametric
family of densities `p θ` with respect to base measure `μ` and score gradient
`scoreGrad θ z = ∇_θ log p_θ(z)`, defined entrywise by
$F(\theta)_{i,j} = \int p_\theta(z) (\nabla_\theta \ell_\theta(z))_i
(\nabla_\theta \ell_\theta(z))_j\,d\mu(z)$. -/
@[expose] noncomputable def fisherInformationMatrix {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (p : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (μ : Measure Ω)
    (scoreGrad : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ z, p θ z * (scoreGrad θ z).ofLp i * (scoreGrad θ z).ofLp j ∂μ

@[simp]
lemma fisherInformationMatrix_apply {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (p : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (μ : Measure Ω)
    (scoreGrad : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    fisherInformationMatrix p μ scoreGrad θ i j =
      ∫ z, p θ z * (scoreGrad θ z).ofLp i * (scoreGrad θ z).ofLp j ∂μ := rfl

/-- The Fisher Information Matrix is symmetric. -/
lemma isSymm_fisherInformationMatrix {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (p : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (μ : Measure Ω)
    (scoreGrad : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    (fisherInformationMatrix p μ scoreGrad θ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, fisherInformationMatrix_apply]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  ring

private lemma integrable_finset_sum_aux {α Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) (f : α → Ω → ℝ) (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun z ↦ ∑ a ∈ s, f a z) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma finset_sum_integral_eq {α Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) (f : α → Ω → ℝ) (hf : ∀ a ∈ s, Integrable (f a) μ) :
    ∑ a ∈ s, ∫ z, f a z ∂μ = ∫ z, ∑ a ∈ s, f a z ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun z ↦ ∑ b ∈ s, f b z) μ :=
      integrable_finset_sum_aux s f fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simp only [Finset.sum_insert ha]
    rw [ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)), ← integral_add ha_int hs_int]

/-- The Fisher Information Matrix is positive semidefinite when `p θ z ≥ 0` and all entrywise
score products are `μ`-integrable. -/
lemma posSemidef_fisherInformationMatrix {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {p : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {μ : Measure Ω}
    {scoreGrad : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {θ : EuclideanSpace ℝ (Fin d)}
    (hp : ∀ z, 0 ≤ p θ z)
    (hint : ∀ i j : Fin d,
      Integrable (fun z ↦ p θ z * (scoreGrad θ z).ofLp i * (scoreGrad θ z).ofLp j) μ) :
    (fisherInformationMatrix p μ scoreGrad θ).PosSemidef := by
  refine ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (isSymm_fisherInformationMatrix p μ scoreGrad θ).eq, fun x ↦ ?_⟩
  simp only [star_trivial, fisherInformationMatrix_apply]
  have hint_inner : ∀ i : Fin d,
      Integrable (fun z ↦ ∑ j ∈ x.support,
        x i * (p θ z * (scoreGrad θ z).ofLp i * (scoreGrad θ z).ofLp j) * x j) μ := by
    intro i
    refine integrable_finset_sum_aux _ _ fun j _ ↦ ?_
    simpa [mul_assoc, mul_left_comm, mul_comm] using ((hint i j).mul_const (x i)).mul_const (x j)
  have hquad :
      (x.sum fun i xi ↦ x.sum fun j xj ↦
        xi * (∫ z, p θ z * (scoreGrad θ z).ofLp i * (scoreGrad θ z).ofLp j ∂μ) * xj) =
        ∫ z, p θ z * (x.sum fun i xi ↦ xi * (scoreGrad θ z).ofLp i) ^ 2 ∂μ := by
    simp only [Finsupp.sum]
    have h1 : ∀ i : Fin d,
        (∑ j ∈ x.support,
          x i * (∫ z, p θ z * (scoreGrad θ z).ofLp i * (scoreGrad θ z).ofLp j ∂μ) * x j) =
          ∫ z, (∑ j ∈ x.support,
            x i * (p θ z * (scoreGrad θ z).ofLp i * (scoreGrad θ z).ofLp j) * x j) ∂μ := by
      intro i
      rw [← finset_sum_integral_eq _ _ fun j _ ↦ ?_]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← integral_const_mul, ← integral_mul_const]
      · simpa [mul_assoc, mul_left_comm, mul_comm] using
          ((hint i j).mul_const (x i)).mul_const (x j)
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i]
    rw [finset_sum_integral_eq x.support _ fun i _ ↦ hint_inner i]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr (s₁ := x.support) rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr (s₁ := x.support) rfl fun j _ ↦ ?_
    ring
  rw [hquad]
  exact integral_nonneg fun z ↦ mul_nonneg (hp z) (sq_nonneg _)

/-- **Definition 2 (`root.tex:185–193`)**: Empirical Fisher Information Matrix $F_N(\theta)$
from a sample `samples : Fin N → Ω`. -/
@[expose] noncomputable def empiricalFisherMatrix {d N : ℕ} {Ω : Type*}
    (scoreGrad : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (samples : Fin N → Ω) (θ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N, outerProductVec (scoreGrad θ (samples i))

/-- Definitional unfolding of `empiricalFisherMatrix`. -/
lemma empiricalFisherMatrix_def {d N : ℕ} {Ω : Type*}
    (scoreGrad : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (samples : Fin N → Ω) (θ : EuclideanSpace ℝ (Fin d)) :
    empiricalFisherMatrix scoreGrad samples θ =
      ((N : ℝ)⁻¹) • ∑ i : Fin N, outerProductVec (scoreGrad θ (samples i)) := rfl

/-- The Empirical Fisher Matrix is symmetric. -/
lemma isSymm_empiricalFisherMatrix {d N : ℕ} {Ω : Type*}
    (scoreGrad : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (samples : Fin N → Ω) (θ : EuclideanSpace ℝ (Fin d)) :
    (empiricalFisherMatrix scoreGrad samples θ).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, empiricalFisherMatrix, Matrix.smul_apply,
    Matrix.sum_apply, outerProductVec_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The Empirical Fisher Matrix is positive semidefinite. -/
lemma posSemidef_empiricalFisherMatrix {d N : ℕ} {Ω : Type*}
    (scoreGrad : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (samples : Fin N → Ω) (θ : EuclideanSpace ℝ (Fin d)) :
    (empiricalFisherMatrix scoreGrad samples θ).PosSemidef := by
  classical
  have hsum : (∑ i : Fin N, outerProductVec (scoreGrad θ (samples i))).PosSemidef :=
    Finset.sum_induction _ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.PosSemidef)
      (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero
      (fun i _ ↦ posSemidef_outerProductVec (scoreGrad θ (samples i)))
  exact hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- The trace of the Empirical Fisher Matrix equals the sample mean of squared score norms. -/
lemma trace_empiricalFisherMatrix {d N : ℕ} {Ω : Type*}
    (scoreGrad : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (samples : Fin N → Ω) (θ : EuclideanSpace ℝ (Fin d)) :
    (empiricalFisherMatrix scoreGrad samples θ).trace =
      ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖scoreGrad θ (samples i)‖ ^ 2 := by
  simp [empiricalFisherMatrix, Matrix.trace_smul, Matrix.trace_sum,
    trace_outerProductVec_eq_norm_sq, smul_eq_mul]

/-- **Definition 3 (`root.tex:195–210`)**: Trace-normalized Fisher matrix $\widehat{F}(\theta)$
rescaling $F(\theta)$ so that $\mathbb{E}_\theta[\mathrm{Tr}\,\widehat{F}(\theta)] = d$ whenever
$\mathbb{E}_\theta[\mathrm{Tr}\,F(\theta)] > 0$, and $0$ otherwise. -/
@[expose] noncomputable def normalizedFisherMatrix {d : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (F : Θ → Matrix (Fin d) (Fin d) ℝ) (ν : Measure Θ) (θ : Θ) :
    Matrix (Fin d) (Fin d) ℝ :=
  if 0 < ∫ θ', (F θ').trace ∂ν then
    ((d : ℝ) / ∫ θ', (F θ').trace ∂ν) • F θ
  else
    0

/-- Definitional unfolding of `normalizedFisherMatrix`. -/
lemma normalizedFisherMatrix_def {d : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (F : Θ → Matrix (Fin d) (Fin d) ℝ) (ν : Measure Θ) (θ : Θ) :
    normalizedFisherMatrix F ν θ =
      if 0 < ∫ θ', (F θ').trace ∂ν then
        ((d : ℝ) / ∫ θ', (F θ').trace ∂ν) • F θ
      else
        0 := rfl

/-- `normalizedFisherMatrix` preserves symmetry. -/
lemma isSymm_normalizedFisherMatrix {d : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {F : Θ → Matrix (Fin d) (Fin d) ℝ} {ν : Measure Θ} {θ : Θ}
    (hF : (F θ).IsSymm) :
    (normalizedFisherMatrix F ν θ).IsSymm := by
  rw [normalizedFisherMatrix]
  split_ifs
  · exact hF.smul _
  · exact Matrix.isSymm_zero

/-- `normalizedFisherMatrix` preserves positive semidefiniteness. -/
lemma posSemidef_normalizedFisherMatrix {d : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {F : Θ → Matrix (Fin d) (Fin d) ℝ} {ν : Measure Θ} {θ : Θ}
    (hF : (F θ).PosSemidef) :
    (normalizedFisherMatrix F ν θ).PosSemidef := by
  rw [normalizedFisherMatrix]
  split_ifs with hpos
  · exact hF.smul (div_nonneg (Nat.cast_nonneg d) hpos.le)
  · exact Matrix.PosSemidef.zero

/-- Normalization identity `𝔼_θ[Tr(F̂(θ))] = d` whenever `0 < 𝔼_θ[Tr(F(θ))]`. -/
lemma integral_trace_normalizedFisherMatrix_eq_dim {d : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {F : Θ → Matrix (Fin d) (Fin d) ℝ} {ν : Measure Θ}
    (hpos : 0 < ∫ θ', (F θ').trace ∂ν) :
    ∫ θ, (normalizedFisherMatrix F ν θ).trace ∂ν = (d : ℝ) := by
  have htr : ∀ θ, (normalizedFisherMatrix F ν θ).trace =
      ((d : ℝ) / ∫ θ', (F θ').trace ∂ν) * (F θ).trace := by
    intro θ
    simp [normalizedFisherMatrix, hpos, Matrix.trace_smul, smul_eq_mul]
  simp_rw [htr]
  rw [integral_const_mul, div_mul_cancel₀ _ hpos.ne']

/-! ### Matrix square root, spectral determinant identity, and 2SED (Definition 4) -/

/-- Positive semidefinite matrix square root $M^{1/2}$ defined via Hermitian continuous
functional calculus `hM.isHermitian.cfc Real.sqrt`. -/
@[expose] noncomputable def psdMatrixSqrt {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) : Matrix (Fin d) (Fin d) ℝ :=
  hM.isHermitian.cfc Real.sqrt

/-- Definitional unfolding of `psdMatrixSqrt`. -/
lemma psdMatrixSqrt_def {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) :
    psdMatrixSqrt hM = hM.isHermitian.cfc Real.sqrt := rfl

/-- Spectral determinant identity (Equation (6), `root.tex:230–234`): for any positive semidefinite
matrix `M : Matrix (Fin d) (Fin d) ℝ` and scalar `c : ℝ`,
$\det(I_d + c M^{1/2}) = \prod_{i=1}^d (1 + c \sqrt{\lambda_i(M)})$. -/
theorem det_one_add_smul_psdMatrixSqrt_eq_prod {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (c : ℝ) :
    (1 + c • psdMatrixSqrt hM).det =
      ∏ i : Fin d, (1 + c * Real.sqrt (hM.isHermitian.eigenvalues i)) := by
  let U := hM.isHermitian.eigenvectorUnitary
  have hconj_one : (Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) U) 1 = 1 := map_one _
  have hcfc : psdMatrixSqrt hM =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) U
        (Matrix.diagonal (fun i ↦ Real.sqrt (hM.isHermitian.eigenvalues i))) := by
    simp [psdMatrixSqrt, Matrix.IsHermitian.cfc, Function.comp_def, U]
  have hmat : 1 + c • psdMatrixSqrt hM =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) U
        (Matrix.diagonal (fun i ↦ 1 + c * Real.sqrt (hM.isHermitian.eigenvalues i))) := by
    rw [← hconj_one, hcfc, ← map_smul, ← map_add]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hmat, Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul, mul_comm,
    ← mul_assoc, ← Matrix.det_mul]
  have hU_det : ((star U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ)).det = 1 := by
    simp
  rw [hU_det, one_mul, Matrix.det_diagonal]

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := h a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦
      h0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hag
      (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))
      hs0 (ha0.trans hag)

/-- Lower bound `1 ≤ det(I_d + c M^{1/2})` for `0 ≤ c` and positive semidefinite `M`. -/
theorem one_le_det_one_add_smul_psdMatrixSqrt {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    1 ≤ (1 + c • psdMatrixSqrt hM).det := by
  rw [det_one_add_smul_psdMatrixSqrt_eq_prod]
  have h1 : ∏ _i : Fin d, (1 : ℝ) ≤
      ∏ i : Fin d, (1 + c * Real.sqrt (hM.isHermitian.eigenvalues i)) := by
    refine finset_prod_le_prod_nonneg Finset.univ _ _ (fun _ _ ↦ zero_le_one) (fun i _ ↦ ?_)
    have hsqrt : 0 ≤ Real.sqrt (hM.isHermitian.eigenvalues i) := Real.sqrt_nonneg _
    linarith [mul_nonneg hc hsqrt]
  simpa using h1

/-- Trace-controlled upper bound on `det(I_d + c M^{1/2})`: if `0 ≤ c` and `M.trace ≤ B`,
then `det(I_d + c M^{1/2}) ≤ (1 + c * Real.sqrt B) ^ d`. -/
theorem det_one_add_smul_psdMatrixSqrt_le_pow {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {c B : ℝ} (hc : 0 ≤ c) (htr : M.trace ≤ B) :
    (1 + c • psdMatrixSqrt hM).det ≤ (1 + c * Real.sqrt B) ^ d := by
  rw [det_one_add_smul_psdMatrixSqrt_eq_prod]
  have htr_eigs : ∑ i : Fin d, hM.isHermitian.eigenvalues i = M.trace :=
    hM.isHermitian.trace_eq_sum_eigenvalues.symm
  have hprod : ∏ i : Fin d, (1 + c * Real.sqrt (hM.isHermitian.eigenvalues i)) ≤
      ∏ _i : Fin d, (1 + c * Real.sqrt B) := by
    refine finset_prod_le_prod_nonneg Finset.univ _ _
      (fun i _ ↦ by positivity) (fun i _ ↦ ?_)
    have heig_le_tr : hM.isHermitian.eigenvalues i ≤ M.trace := by
      rw [← htr_eigs]
      exact Finset.single_le_sum (fun j _ ↦ hM.eigenvalues_nonneg j) (Finset.mem_univ i)
    have hsqrt_le : Real.sqrt (hM.isHermitian.eigenvalues i) ≤ Real.sqrt B :=
      Real.sqrt_le_sqrt (heig_le_tr.trans htr)
    linarith [mul_le_mul_of_nonneg_left hsqrt_le hc]
  simpa using hprod

/-- **Definition 4 (`root.tex:215–228`), curvature term**:
$d_{\mathrm{curv}}(\varepsilon) =
\frac{\log \mathbb{E}_\theta[\det(I_d + \varepsilon^{\zeta - 1}\widehat{F}(\theta)^{1/2})]}
{|\log(\varepsilon^{\zeta - 1})|}$. -/
@[expose] noncomputable def curvatureEffectiveDim {d : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (Fhat : Θ → Matrix (Fin d) (Fin d) ℝ) (hFhat : ∀ θ, (Fhat θ).PosSemidef)
    (ν : Measure Θ) (ζ ε : ℝ) : ℝ :=
  Real.log (∫ θ, (1 + ε ^ (ζ - 1) • psdMatrixSqrt (hFhat θ)).det ∂ν) /
    |Real.log (ε ^ (ζ - 1))|

/-- Definitional unfolding of `curvatureEffectiveDim`. -/
lemma curvatureEffectiveDim_def {d : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (Fhat : Θ → Matrix (Fin d) (Fin d) ℝ) (hFhat : ∀ θ, (Fhat θ).PosSemidef)
    (ν : Measure Θ) (ζ ε : ℝ) :
    curvatureEffectiveDim Fhat hFhat ν ζ ε =
      Real.log (∫ θ, (1 + ε ^ (ζ - 1) • psdMatrixSqrt (hFhat θ)).det ∂ν) /
        |Real.log (ε ^ (ζ - 1))| := rfl

/-- **Definition 4 (`root.tex:215–228`), Two-Scale Effective Dimension**:
$d_\zeta(\varepsilon) = \zeta d + (1 - \zeta) d_{\mathrm{curv}}(\varepsilon)$. -/
@[expose] noncomputable def twoScaleEffectiveDim {d : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (Fhat : Θ → Matrix (Fin d) (Fin d) ℝ) (hFhat : ∀ θ, (Fhat θ).PosSemidef)
    (ν : Measure Θ) (ζ ε : ℝ) : ℝ :=
  ζ * (d : ℝ) + (1 - ζ) * curvatureEffectiveDim Fhat hFhat ν ζ ε

/-- Definitional unfolding of `twoScaleEffectiveDim`. -/
lemma twoScaleEffectiveDim_def {d : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (Fhat : Θ → Matrix (Fin d) (Fin d) ℝ) (hFhat : ∀ θ, (Fhat θ).PosSemidef)
    (ν : Measure Θ) (ζ ε : ℝ) :
    twoScaleEffectiveDim Fhat hFhat ν ζ ε =
      ζ * (d : ℝ) + (1 - ζ) * curvatureEffectiveDim Fhat hFhat ν ζ ε := rfl

/-- Deterministic / pointwise eigenvalue formula (Equation (6), `root.tex:230–234`) for
`twoScaleEffectiveDim` under a Dirac probability measure `Measure.dirac θ₀` and `0 < ε`. -/
theorem twoScaleEffectiveDim_dirac_eq_sum_log {d : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ]
    (Fhat : Θ → Matrix (Fin d) (Fin d) ℝ) (hFhat : ∀ θ, (Fhat θ).PosSemidef)
    (θ₀ : Θ) (ζ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    twoScaleEffectiveDim Fhat hFhat (Measure.dirac θ₀) ζ ε =
      ζ * (d : ℝ) + (1 - ζ) *
        ((∑ i : Fin d,
          Real.log (1 + ε ^ (ζ - 1) * Real.sqrt ((hFhat θ₀).isHermitian.eigenvalues i))) /
          |Real.log (ε ^ (ζ - 1))|) := by
  simp only [twoScaleEffectiveDim, curvatureEffectiveDim, integral_dirac]
  rw [det_one_add_smul_psdMatrixSqrt_eq_prod, Real.log_prod]
  intro i _
  have hpow : 0 < ε ^ (ζ - 1) := Real.rpow_pos_of_pos hε _
  have hsqrt : 0 ≤ Real.sqrt ((hFhat θ₀).isHermitian.eigenvalues i) := Real.sqrt_nonneg _
  linarith [mul_nonneg hpow.le hsqrt]

/-! ### Lower 2SED for layerwise complexity (Section 2.2.1, Eqs. (7)–(8)) -/

/-- Prefix parameter space $\hat{\Theta}_j = \Theta_1 \times \cdots \times \Theta_{j-1}$
for layers preceding `j : Fin L`. -/
abbrev PrefixLayerParamSpace {L : ℕ} (d : Fin L → ℕ) (j : Fin L) : Type :=
  ∀ k : Fin j.1, EuclideanSpace ℝ (Fin (d (k.castLT (k.2.trans j.2))))

/-- **Equation (7) (`root.tex:239–244`)**: Markovian layerwise Fisher Information Matrix
$F_j(\theta_1, \dots, \theta_j)$ for layer `j` with previous-layer activation distribution
`ν_prev` (encoding dependence on $\theta_1, \dots, \theta_{j-1}$), base measure `μ_curr` on
layer `j` outputs, conditional density `p_cond`, and score gradient
`scoreGrad θ_j x_prev x_curr = ∇_{θ_j} log p_{θ_j}(x_j | x_{j-1})`. -/
@[expose] noncomputable def layerFisherInformationMatrix {d_j : ℕ} {X_prev X_curr : Type*}
    [MeasurableSpace X_prev] [MeasurableSpace X_curr]
    (ν_prev : Measure X_prev) (μ_curr : Measure X_curr)
    (p_cond : EuclideanSpace ℝ (Fin d_j) → X_prev → X_curr → ℝ)
    (scoreGrad : EuclideanSpace ℝ (Fin d_j) → X_prev → X_curr → EuclideanSpace ℝ (Fin d_j))
    (θ_j : EuclideanSpace ℝ (Fin d_j)) : Matrix (Fin d_j) (Fin d_j) ℝ :=
  Matrix.of fun a b ↦
    ∫ x_prev, (∫ x_curr,
      p_cond θ_j x_prev x_curr * (scoreGrad θ_j x_prev x_curr).ofLp a *
        (scoreGrad θ_j x_prev x_curr).ofLp b ∂μ_curr) ∂ν_prev

@[simp]
lemma layerFisherInformationMatrix_apply {d_j : ℕ} {X_prev X_curr : Type*}
    [MeasurableSpace X_prev] [MeasurableSpace X_curr]
    (ν_prev : Measure X_prev) (μ_curr : Measure X_curr)
    (p_cond : EuclideanSpace ℝ (Fin d_j) → X_prev → X_curr → ℝ)
    (scoreGrad : EuclideanSpace ℝ (Fin d_j) → X_prev → X_curr → EuclideanSpace ℝ (Fin d_j))
    (θ_j : EuclideanSpace ℝ (Fin d_j)) (a b : Fin d_j) :
    layerFisherInformationMatrix ν_prev μ_curr p_cond scoreGrad θ_j a b =
      ∫ x_prev, (∫ x_curr,
        p_cond θ_j x_prev x_curr * (scoreGrad θ_j x_prev x_curr).ofLp a *
          (scoreGrad θ_j x_prev x_curr).ofLp b ∂μ_curr) ∂ν_prev := rfl

/-- The layerwise Fisher Information Matrix (Eq. (7)) is symmetric. -/
lemma isSymm_layerFisherInformationMatrix {d_j : ℕ} {X_prev X_curr : Type*}
    [MeasurableSpace X_prev] [MeasurableSpace X_curr]
    (ν_prev : Measure X_prev) (μ_curr : Measure X_curr)
    (p_cond : EuclideanSpace ℝ (Fin d_j) → X_prev → X_curr → ℝ)
    (scoreGrad : EuclideanSpace ℝ (Fin d_j) → X_prev → X_curr → EuclideanSpace ℝ (Fin d_j))
    (θ_j : EuclideanSpace ℝ (Fin d_j)) :
    (layerFisherInformationMatrix ν_prev μ_curr p_cond scoreGrad θ_j).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, layerFisherInformationMatrix_apply]
  refine integral_congr_ae (ae_of_all _ fun x_prev ↦ ?_)
  refine integral_congr_ae (ae_of_all _ fun x_curr ↦ ?_)
  ring

/-- The layerwise Fisher Information Matrix (Eq. (7)) is positive semidefinite when `p_cond ≥ 0`
and all entrywise inner and outer integrals are integrable. -/
lemma posSemidef_layerFisherInformationMatrix {d_j : ℕ} {X_prev X_curr : Type*}
    [MeasurableSpace X_prev] [MeasurableSpace X_curr]
    {ν_prev : Measure X_prev} {μ_curr : Measure X_curr}
    {p_cond : EuclideanSpace ℝ (Fin d_j) → X_prev → X_curr → ℝ}
    {scoreGrad : EuclideanSpace ℝ (Fin d_j) → X_prev → X_curr → EuclideanSpace ℝ (Fin d_j)}
    {θ_j : EuclideanSpace ℝ (Fin d_j)}
    (hp : ∀ x_prev x_curr, 0 ≤ p_cond θ_j x_prev x_curr)
    (hint_in : ∀ x_prev (a b : Fin d_j),
      Integrable (fun x_curr ↦ p_cond θ_j x_prev x_curr *
        (scoreGrad θ_j x_prev x_curr).ofLp a * (scoreGrad θ_j x_prev x_curr).ofLp b) μ_curr)
    (hint_out : ∀ a b : Fin d_j,
      Integrable (fun x_prev ↦ ∫ x_curr, p_cond θ_j x_prev x_curr *
        (scoreGrad θ_j x_prev x_curr).ofLp a * (scoreGrad θ_j x_prev x_curr).ofLp b ∂μ_curr)
        ν_prev) :
    (layerFisherInformationMatrix ν_prev μ_curr p_cond scoreGrad θ_j).PosSemidef := by
  refine ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (isSymm_layerFisherInformationMatrix ν_prev μ_curr p_cond scoreGrad θ_j).eq, fun x ↦ ?_⟩
  simp only [star_trivial, layerFisherInformationMatrix_apply, Finsupp.sum]
  have hint_out_inner : ∀ a : Fin d_j,
      Integrable (fun x_prev ↦ ∑ b ∈ x.support,
        x a * (∫ x_curr, p_cond θ_j x_prev x_curr *
          (scoreGrad θ_j x_prev x_curr).ofLp a *
          (scoreGrad θ_j x_prev x_curr).ofLp b ∂μ_curr) * x b) ν_prev := by
    intro a
    refine integrable_finset_sum_aux _ _ fun b _ ↦ ?_
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      ((hint_out a b).mul_const (x a)).mul_const (x b)
  have h1 : ∀ a : Fin d_j,
      (∑ b ∈ x.support,
        x a * (∫ x_prev, (∫ x_curr, p_cond θ_j x_prev x_curr *
          (scoreGrad θ_j x_prev x_curr).ofLp a *
          (scoreGrad θ_j x_prev x_curr).ofLp b ∂μ_curr) ∂ν_prev) * x b) =
        ∫ x_prev, (∑ b ∈ x.support,
          x a * (∫ x_curr, p_cond θ_j x_prev x_curr *
            (scoreGrad θ_j x_prev x_curr).ofLp a *
            (scoreGrad θ_j x_prev x_curr).ofLp b ∂μ_curr) * x b) ∂ν_prev := by
    intro a
    rw [← finset_sum_integral_eq _ _ fun b _ ↦ ?_]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← integral_const_mul, ← integral_mul_const]
    · simpa [mul_assoc, mul_left_comm, mul_comm] using
        ((hint_out a b).mul_const (x a)).mul_const (x b)
  rw [Finset.sum_congr rfl fun a _ ↦ h1 a,
    finset_sum_integral_eq x.support _ fun a _ ↦ hint_out_inner a]
  refine integral_nonneg fun x_prev ↦ ?_
  have hint_in_inner : ∀ a : Fin d_j,
      Integrable (fun x_curr ↦ ∑ b ∈ x.support,
        x a * (p_cond θ_j x_prev x_curr *
          (scoreGrad θ_j x_prev x_curr).ofLp a *
          (scoreGrad θ_j x_prev x_curr).ofLp b) * x b) μ_curr := by
    intro a
    refine integrable_finset_sum_aux _ _ fun b _ ↦ ?_
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      ((hint_in x_prev a b).mul_const (x a)).mul_const (x b)
  have h2 : ∀ a : Fin d_j,
      (∑ b ∈ x.support,
        x a * (∫ x_curr, p_cond θ_j x_prev x_curr *
          (scoreGrad θ_j x_prev x_curr).ofLp a *
          (scoreGrad θ_j x_prev x_curr).ofLp b ∂μ_curr) * x b) =
        ∫ x_curr, (∑ b ∈ x.support,
          x a * (p_cond θ_j x_prev x_curr *
            (scoreGrad θ_j x_prev x_curr).ofLp a *
            (scoreGrad θ_j x_prev x_curr).ofLp b) * x b) ∂μ_curr := by
    intro a
    rw [← finset_sum_integral_eq _ _ fun b _ ↦ ?_]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← integral_const_mul, ← integral_mul_const]
    · simpa [mul_assoc, mul_left_comm, mul_comm] using
        ((hint_in x_prev a b).mul_const (x a)).mul_const (x b)
  rw [Finset.sum_congr rfl fun a _ ↦ h2 a,
    finset_sum_integral_eq x.support _ fun a _ ↦ hint_in_inner a]
  have hquad :
      ∫ x_curr, (∑ a ∈ x.support, ∑ b ∈ x.support,
        x a * (p_cond θ_j x_prev x_curr *
          (scoreGrad θ_j x_prev x_curr).ofLp a *
          (scoreGrad θ_j x_prev x_curr).ofLp b) * x b) ∂μ_curr =
        ∫ x_curr, p_cond θ_j x_prev x_curr *
          (∑ a ∈ x.support, x a * (scoreGrad θ_j x_prev x_curr).ofLp a) ^ 2 ∂μ_curr := by
    refine integral_congr_ae (ae_of_all _ fun x_curr ↦ ?_)
    dsimp only
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hquad]
  exact integral_nonneg fun x_curr ↦ mul_nonneg (hp x_prev x_curr) (sq_nonneg _)

/-- Double integral over $\hat{\Theta}_j$ (`Φ j`) and $\Theta_j$ (`μ_θ j`) appearing in
Equation (8) (`root.tex:246–253`) of the Lower 2SED recurrence:
$\oint_{\hat{\Theta}_j} \int_{\Theta_j}
\log \det(I_{d_j} + \varepsilon^{\zeta - 1} F_j(\theta_1, \dots, \theta_j)^{1/2})
\, d\theta_j\, d\Phi_j$. -/
@[expose] noncomputable def layerLower2sedLogDetIntegral {L : ℕ} {d : Fin L → ℕ} (j : Fin L)
    [∀ k : Fin L, MeasurableSpace (PrefixLayerParamSpace d k)]
    [∀ k : Fin L, MeasurableSpace (EuclideanSpace ℝ (Fin (d k)))]
    (F : ∀ k : Fin L, PrefixLayerParamSpace d k → EuclideanSpace ℝ (Fin (d k)) →
      Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (hF_psd : ∀ k θ_prev θ_k, (F k θ_prev θ_k).PosSemidef)
    (Φ : ∀ k : Fin L, Measure (PrefixLayerParamSpace d k))
    (μ_θ : ∀ k : Fin L, Measure (EuclideanSpace ℝ (Fin (d k))))
    (ζ ε : ℝ) : ℝ :=
  ∫ θ_prev, (∫ θ_j,
    Real.log (1 + ε ^ (ζ - 1) • psdMatrixSqrt (hF_psd j θ_prev θ_j)).det
      ∂(μ_θ j)) ∂(Φ j)

/-- Nonnegativity of `layerLower2sedLogDetIntegral` for `0 < ε`. -/
lemma layerLower2sedLogDetIntegral_nonneg {L : ℕ} {d : Fin L → ℕ} (j : Fin L)
    [∀ k : Fin L, MeasurableSpace (PrefixLayerParamSpace d k)]
    [∀ k : Fin L, MeasurableSpace (EuclideanSpace ℝ (Fin (d k)))]
    (F : ∀ k : Fin L, PrefixLayerParamSpace d k → EuclideanSpace ℝ (Fin (d k)) →
      Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (hF_psd : ∀ k θ_prev θ_k, (F k θ_prev θ_k).PosSemidef)
    (Φ : ∀ k : Fin L, Measure (PrefixLayerParamSpace d k))
    (μ_θ : ∀ k : Fin L, Measure (EuclideanSpace ℝ (Fin (d k))))
    (ζ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ layerLower2sedLogDetIntegral j F hF_psd Φ μ_θ ζ ε := by
  refine integral_nonneg fun θ_prev ↦ integral_nonneg fun θ_j ↦ ?_
  have hc : 0 ≤ ε ^ (ζ - 1) := Real.rpow_nonneg hε.le _
  exact Real.log_nonneg (one_le_det_one_add_smul_psdMatrixSqrt (hF_psd j θ_prev θ_j) hc)

/-- **Lower 2SED (`root.tex:246–253`, Eq. (8))**: iterative layerwise complexity
$\underline{d}_\zeta^j(\varepsilon)$ for $j = 1, \dots, L$ (with $\underline{d}_\zeta^0 = 0$
and first-layer base value `d1` representing $\underline{d}_\zeta^1(\varepsilon)$, which
`root.tex:253` defers to Datres et al. (2024)), accumulating
$\frac{1 - \zeta}{|\log \varepsilon|} \oint_{\hat{\Theta}_k} \int_{\Theta_k}
\log \det(I_{d_k} + \varepsilon^{\zeta - 1} F_k(\theta_1, \dots, \theta_k)^{1/2})
\, d\theta_k\, d\Phi_k$ at each subsequent layer. -/
@[expose] noncomputable def lowerTwoScaleEffectiveDim {L : ℕ} {d : Fin L → ℕ}
    [∀ k : Fin L, MeasurableSpace (PrefixLayerParamSpace d k)]
    [∀ k : Fin L, MeasurableSpace (EuclideanSpace ℝ (Fin (d k)))]
    (F : ∀ k : Fin L, PrefixLayerParamSpace d k → EuclideanSpace ℝ (Fin (d k)) →
      Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (hF_psd : ∀ k θ_prev θ_k, (F k θ_prev θ_k).PosSemidef)
    (Φ : ∀ k : Fin L, Measure (PrefixLayerParamSpace d k))
    (μ_θ : ∀ k : Fin L, Measure (EuclideanSpace ℝ (Fin (d k))))
    (d1 ζ ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => d1
  | j + 2 =>
    lowerTwoScaleEffectiveDim F hF_psd Φ μ_θ d1 ζ ε (j + 1) +
      if h : j + 1 < L then
        ((1 - ζ) / |Real.log ε|) *
          layerLower2sedLogDetIntegral ⟨j + 1, h⟩ F hF_psd Φ μ_θ ζ ε
      else
        0

@[simp]
lemma lowerTwoScaleEffectiveDim_zero {L : ℕ} {d : Fin L → ℕ}
    [∀ k : Fin L, MeasurableSpace (PrefixLayerParamSpace d k)]
    [∀ k : Fin L, MeasurableSpace (EuclideanSpace ℝ (Fin (d k)))]
    (F : ∀ k : Fin L, PrefixLayerParamSpace d k → EuclideanSpace ℝ (Fin (d k)) →
      Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (hF_psd : ∀ k θ_prev θ_k, (F k θ_prev θ_k).PosSemidef)
    (Φ : ∀ k : Fin L, Measure (PrefixLayerParamSpace d k))
    (μ_θ : ∀ k : Fin L, Measure (EuclideanSpace ℝ (Fin (d k))))
    (d1 ζ ε : ℝ) :
    lowerTwoScaleEffectiveDim F hF_psd Φ μ_θ d1 ζ ε 0 = 0 := rfl

@[simp]
lemma lowerTwoScaleEffectiveDim_one {L : ℕ} {d : Fin L → ℕ}
    [∀ k : Fin L, MeasurableSpace (PrefixLayerParamSpace d k)]
    [∀ k : Fin L, MeasurableSpace (EuclideanSpace ℝ (Fin (d k)))]
    (F : ∀ k : Fin L, PrefixLayerParamSpace d k → EuclideanSpace ℝ (Fin (d k)) →
      Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (hF_psd : ∀ k θ_prev θ_k, (F k θ_prev θ_k).PosSemidef)
    (Φ : ∀ k : Fin L, Measure (PrefixLayerParamSpace d k))
    (μ_θ : ∀ k : Fin L, Measure (EuclideanSpace ℝ (Fin (d k))))
    (d1 ζ ε : ℝ) :
    lowerTwoScaleEffectiveDim F hF_psd Φ μ_θ d1 ζ ε 1 = d1 := rfl

lemma lowerTwoScaleEffectiveDim_succ_of_lt {L : ℕ} {d : Fin L → ℕ}
    [∀ k : Fin L, MeasurableSpace (PrefixLayerParamSpace d k)]
    [∀ k : Fin L, MeasurableSpace (EuclideanSpace ℝ (Fin (d k)))]
    (F : ∀ k : Fin L, PrefixLayerParamSpace d k → EuclideanSpace ℝ (Fin (d k)) →
      Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (hF_psd : ∀ k θ_prev θ_k, (F k θ_prev θ_k).PosSemidef)
    (Φ : ∀ k : Fin L, Measure (PrefixLayerParamSpace d k))
    (μ_θ : ∀ k : Fin L, Measure (EuclideanSpace ℝ (Fin (d k))))
    (d1 ζ ε : ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hjL : j < L) :
    lowerTwoScaleEffectiveDim F hF_psd Φ μ_θ d1 ζ ε (j + 1) =
      lowerTwoScaleEffectiveDim F hF_psd Φ μ_θ d1 ζ ε j +
        ((1 - ζ) / |Real.log ε|) *
          layerLower2sedLogDetIntegral ⟨j, hjL⟩ F hF_psd Φ μ_θ ζ ε := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp [lowerTwoScaleEffectiveDim, hjL]

private noncomputable def twoPointProbMeasure {α : Type*} [MeasurableSpace α] (a b : α) :
    Measure α :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b

private lemma isProbabilityMeasure_twoPoint {α : Type*} [MeasurableSpace α] (a b : α) :
    IsProbabilityMeasure (twoPointProbMeasure a b) := by
  refine ⟨?_⟩
  simp only [twoPointProbMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

private lemma twoPoint_half_integrable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (φ : α → ℝ) :
    Integrable φ ((1 / 2 : ℝ≥0∞) • Measure.dirac a) :=
  (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)

private lemma twoPoint_integral {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a b : α) (φ : α → ℝ) :
    ∫ x, φ x ∂(twoPointProbMeasure a b) = (φ a + φ b) / 2 := by
  rw [twoPointProbMeasure,
    integral_add_measure (twoPoint_half_integrable a φ) (twoPoint_half_integrable b φ),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num
  ring

/-- Non-collapse evaluation witnesses confirming that `fisherInformationMatrix`,
`curvatureEffectiveDim`, `twoScaleEffectiveDim`, `layerFisherInformationMatrix`,
`layerLower2sedLogDetIntegral`, and `lowerTwoScaleEffectiveDim` evaluate to strictly positive /
non-trivial values on canonical Borel spaces with non-Dirac probability measures and a genuine
normalized logistic Bernoulli density whose score gradient is certified via `HasFDerivAt`. -/
theorem noncollapse_fisher_and_2sed_witnesses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Φ : ∀ k : Fin 2, @Measure (PrefixLayerParamSpace (fun _ : Fin 2 ↦ 1) k) (borel _))
      (μ_θ : Fin 2 → @Measure (EuclideanSpace ℝ (Fin 1)) (borel _))
      (Fhat : Ω → Matrix (Fin 1) (Fin 1) ℝ) (hFhat : ∀ ω, (Fhat ω).PosSemidef)
      (p : EuclideanSpace ℝ (Fin 1) → Ω → ℝ)
      (scoreGrad : EuclideanSpace ℝ (Fin 1) → Ω → EuclideanSpace ℝ (Fin 1))
      (p_cond : EuclideanSpace ℝ (Fin 1) → Ω → Ω → ℝ)
      (scoreGrad_layer : EuclideanSpace ℝ (Fin 1) → Ω → Ω → EuclideanSpace ℝ (Fin 1))
      (F : ∀ k : Fin 2, PrefixLayerParamSpace (fun _ : Fin 2 ↦ 1) k →
        EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (hF_psd : ∀ k θ_prev θ_k, (F k θ_prev θ_k).PosSemidef),
      (∃ A : Set Ω, MeasurableSet A ∧ 0 < P A ∧ P A < 1) ∧
      (∃ A : Set (PrefixLayerParamSpace (fun _ : Fin 2 ↦ 1) 1),
        @MeasurableSet _ (borel _) A ∧ 0 < Φ 1 A ∧ Φ 1 A < 1) ∧
      (∃ A : Set (EuclideanSpace ℝ (Fin 1)),
        @MeasurableSet _ (borel _) A ∧ 0 < μ_θ 1 A ∧ μ_θ 1 A < 1) ∧
      (∀ k, @IsProbabilityMeasure _ (borel _) (Φ k)) ∧
      (∀ k, @IsProbabilityMeasure _ (borel _) (μ_θ k)) ∧
      (∀ θ z, 0 < p θ z) ∧
      (∀ θ, ∫ z, p θ z ∂P = 1) ∧
      (∀ θ z, HasFDerivAt (fun θ' ↦ Real.log (p θ' z)) (innerSL ℝ (scoreGrad θ z)) θ) ∧
      (∀ θ x y, 0 < p_cond θ x y) ∧
      (∀ θ x, ∫ y, p_cond θ x y ∂P = 1) ∧
      (∀ θ x y,
        HasFDerivAt (fun θ' ↦ Real.log (p_cond θ' x y)) (innerSL ℝ (scoreGrad_layer θ x y)) θ) ∧
      (0 < (fisherInformationMatrix p P scoreGrad 0).trace) ∧
      (0 < curvatureEffectiveDim Fhat hFhat P (2 / 3) (1 / 2)) ∧
      (2 / 3 < twoScaleEffectiveDim Fhat hFhat P (2 / 3) (1 / 2)) ∧
      (0 < (layerFisherInformationMatrix P P p_cond scoreGrad_layer 0).trace) ∧
      (0 < @layerLower2sedLogDetIntegral 2 (fun _ ↦ 1) 1 (fun _ ↦ borel _) (fun _ ↦ borel _)
        F hF_psd Φ μ_θ (2 / 3) (1 / 2)) ∧
      (1 < @lowerTwoScaleEffectiveDim 2 (fun _ ↦ 1) (fun _ ↦ borel _) (fun _ ↦ borel _)
        F hF_psd Φ μ_θ 1 (2 / 3) (1 / 2) 2) := by
  let P : Measure Bool := twoPointProbMeasure true false
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_twoPoint true false
  have hmPref : ∀ k : Fin 2,
      @MeasurableSingletonClass (PrefixLayerParamSpace (fun _ : Fin 2 ↦ 1) k) (borel _) :=
    fun _ ↦ @MeasurableSingletonClass.mk _ (borel _) fun x ↦
      MeasurableSet.of_compl (m := borel _)
        (MeasurableSpace.measurableSet_generateFrom (isClosed_singleton (x := x)).isOpen_compl)
  have hmVec : @MeasurableSingletonClass (EuclideanSpace ℝ (Fin 1)) (borel _) :=
    @MeasurableSingletonClass.mk _ (borel _) fun x ↦
      MeasurableSet.of_compl (m := borel _)
        (MeasurableSpace.measurableSet_generateFrom (isClosed_singleton (x := x)).isOpen_compl)
  let q₀ : EuclideanSpace ℝ (Fin 1) := 0
  let q₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let p₀ : ∀ k : Fin 2, PrefixLayerParamSpace (fun _ : Fin 2 ↦ 1) k := fun _ _ ↦ q₀
  let p₁ : ∀ k : Fin 2, PrefixLayerParamSpace (fun _ : Fin 2 ↦ 1) k := fun _ _ ↦ q₁
  let Φ : ∀ k : Fin 2, @Measure (PrefixLayerParamSpace (fun _ : Fin 2 ↦ 1) k) (borel _) :=
    fun k ↦ @twoPointProbMeasure _ (borel _) (p₀ k) (p₁ k)
  let μ_θ : ∀ _k : Fin 2, @Measure (EuclideanSpace ℝ (Fin 1)) (borel _) :=
    fun _ ↦ @twoPointProbMeasure _ (borel _) q₀ q₁
  let Fhat : Bool → Matrix (Fin 1) (Fin 1) ℝ := fun b ↦ if b then 1 else 0
  have hFhat : ∀ b, (Fhat b).PosSemidef := fun b ↦ by
    cases b <;> simp only [Fhat, ↓reduceIte, Bool.false_eq_true]
    · exact Matrix.PosSemidef.zero
    · exact Matrix.PosSemidef.one
  let p : EuclideanSpace ℝ (Fin 1) → Bool → ℝ :=
    fun θ b ↦ if b then 2 * (1 + Real.exp (-(θ.ofLp 0)))⁻¹ else 2 * (1 + Real.exp (θ.ofLp 0))⁻¹
  let scoreGrad : EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1) :=
    fun θ b ↦ WithLp.toLp 2 fun _ ↦
      if b then (1 + Real.exp (θ.ofLp 0))⁻¹ else -(1 + Real.exp (-(θ.ofLp 0)))⁻¹
  let p_cond : EuclideanSpace ℝ (Fin 1) → Bool → Bool → ℝ := fun θ _ b₂ ↦ p θ b₂
  let scoreGrad_layer : EuclideanSpace ℝ (Fin 1) → Bool → Bool → EuclideanSpace ℝ (Fin 1) :=
    fun θ _ b₂ ↦ scoreGrad θ b₂
  have hp_pos : ∀ θ b, 0 < p θ b := by
    intro θ b
    cases b <;> dsimp [p] <;> positivity
  have hp_int : ∀ θ, ∫ b, p θ b ∂P = 1 := by
    intro θ
    rw [twoPoint_integral true false]
    dsimp [p]
    have hexp : 0 < Real.exp (θ.ofLp 0) := Real.exp_pos _
    have h1 : 1 + Real.exp (-(θ.ofLp 0)) ≠ 0 := by positivity
    have h2 : 1 + Real.exp (θ.ofLp 0) ≠ 0 := by positivity
    rw [Real.exp_neg]
    field_simp
    ring
  have hlog_deriv : ∀ θ b,
      HasFDerivAt (fun θ' ↦ Real.log (p θ' b)) (innerSL ℝ (scoreGrad θ b)) θ := by
    intro θ b
    let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ e1
    have hL_apply : ∀ θ' : EuclideanSpace ℝ (Fin 1), L θ' = θ'.ofLp 0 := by
      intro θ'
      simp [L, e1, innerSL_apply_apply, PiLp.inner_apply]
    have hL_deriv : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin 1) ↦ θ'.ofLp 0) L θ := by
      have hfun : (fun θ' : EuclideanSpace ℝ (Fin 1) ↦ θ'.ofLp 0) = L :=
        funext fun θ' ↦ (hL_apply θ').symm
      rw [hfun]
      exact L.hasFDerivAt
    have hsmul_eq : ∀ c : ℝ, c • L = innerSL ℝ (WithLp.toLp 2 fun _ ↦ c) := by
      intro c
      ext v
      simp [L, e1, innerSL_apply_apply, PiLp.inner_apply, mul_comm]
    cases b
    · have h1d : HasDerivAt (fun t : ℝ ↦ Real.log (2 * (1 + Real.exp t)⁻¹))
          (-(1 + Real.exp (-(θ.ofLp 0)))⁻¹) (θ.ofLp 0) := by
        have hden : 1 + Real.exp (θ.ofLp 0) ≠ 0 := by positivity
        have harg : 2 * (1 + Real.exp (θ.ofLp 0))⁻¹ ≠ 0 := by positivity
        have h_inner : HasDerivAt (fun t : ℝ ↦ 2 * (1 + Real.exp t)⁻¹)
            (2 * (-Real.exp (θ.ofLp 0) / (1 + Real.exp (θ.ofLp 0)) ^ 2)) (θ.ofLp 0) :=
          (((Real.hasDerivAt_exp (θ.ofLp 0)).const_add 1).inv hden).const_mul 2
        have h_log := h_inner.log harg
        convert h_log using 1
        have hexp : 0 < Real.exp (θ.ofLp 0) := Real.exp_pos _
        have hden_neg : 1 + Real.exp (-(θ.ofLp 0)) ≠ 0 := by positivity
        rw [Real.exp_neg]
        field_simp
        ring
      have hcomp := h1d.comp_hasFDerivAt θ hL_deriv
      simpa only [Function.comp_def, p, scoreGrad, Bool.false_eq_true, ↓reduceIte,
        hsmul_eq] using hcomp
    · have h1d : HasDerivAt (fun t : ℝ ↦ Real.log (2 * (1 + Real.exp (-t))⁻¹))
          ((1 + Real.exp (θ.ofLp 0))⁻¹) (θ.ofLp 0) := by
        have hden : 1 + Real.exp (-(θ.ofLp 0)) ≠ 0 := by positivity
        have harg : 2 * (1 + Real.exp (-(θ.ofLp 0)))⁻¹ ≠ 0 := by positivity
        have h_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t))
            (Real.exp (-(θ.ofLp 0)) * (-1)) (θ.ofLp 0) :=
          (Real.hasDerivAt_exp (-(θ.ofLp 0))).comp (θ.ofLp 0) (hasDerivAt_neg (θ.ofLp 0))
        have h_inner : HasDerivAt (fun t : ℝ ↦ 2 * (1 + Real.exp (-t))⁻¹)
            (2 * (-(Real.exp (-(θ.ofLp 0)) * (-1)) / (1 + Real.exp (-(θ.ofLp 0))) ^ 2))
            (θ.ofLp 0) :=
          ((h_exp.const_add 1).inv hden).const_mul 2
        have h_log := h_inner.log harg
        convert h_log using 1
        have hexp : 0 < Real.exp (θ.ofLp 0) := Real.exp_pos _
        have hden_pos : 1 + Real.exp (θ.ofLp 0) ≠ 0 := by positivity
        rw [Real.exp_neg]
        field_simp
        ring
      have hcomp := h1d.comp_hasFDerivAt θ hL_deriv
      simpa only [Function.comp_def, p, scoreGrad, ↓reduceIte, hsmul_eq] using hcomp
  let F : ∀ k : Fin 2, PrefixLayerParamSpace (fun _ : Fin 2 ↦ 1) k →
      EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ _ θ_k ↦ if θ_k = q₀ then 1 else 0
  have hF_psd : ∀ k θ_prev θ_k, (F k θ_prev θ_k).PosSemidef := by
    intro k θ_prev θ_k
    dsimp [F]
    split_ifs
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  have heig1 : (Matrix.PosSemidef.one (n := Fin 1) (R := ℝ)).isHermitian.eigenvalues 0 = 1 := by
    have htr := (Matrix.PosSemidef.one (n := Fin 1) (R := ℝ)).isHermitian.trace_eq_sum_eigenvalues
    simp only [Matrix.trace_one, Fintype.card_fin, Nat.cast_one, Fin.sum_univ_one] at htr
    exact htr.symm
  have hdet1 : (1 + ((1 / 2 : ℝ) ^ ((2 / 3 : ℝ) - 1)) •
      psdMatrixSqrt (Matrix.PosSemidef.one (n := Fin 1) (R := ℝ))).det =
      1 + (1 / 2 : ℝ) ^ ((2 / 3 : ℝ) - 1) := by
    rw [det_one_add_smul_psdMatrixSqrt_eq_prod, Fin.prod_univ_one, heig1, Real.sqrt_one, mul_one]
  have hdet0 : (1 + ((1 / 2 : ℝ) ^ ((2 / 3 : ℝ) - 1)) •
      psdMatrixSqrt (Matrix.PosSemidef.zero (n := Fin 1) (R := ℝ))).det = 1 := by
    rw [det_one_add_smul_psdMatrixSqrt_eq_prod, Fin.prod_univ_one]
    have heig0 : (Matrix.PosSemidef.zero (n := Fin 1) (R := ℝ)).isHermitian.eigenvalues 0 = 0 := by
      have htr :=
        (Matrix.PosSemidef.zero (n := Fin 1) (R := ℝ)).isHermitian.trace_eq_sum_eigenvalues
      simp only [Matrix.trace_zero, Fin.sum_univ_one] at htr
      exact htr.symm
    simp [heig0]
  have hpow_pos : 0 < (1 / 2 : ℝ) ^ ((2 / 3 : ℝ) - 1) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hlog_det_pos : 0 < Real.log (1 + (1 / 2 : ℝ) ^ ((2 / 3 : ℝ) - 1)) :=
    Real.log_pos (by linarith)
  have hden1_pos : 0 < |Real.log ((1 / 2 : ℝ) ^ ((2 / 3 : ℝ) - 1))| := by
    refine abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hpow_pos ?_)
    have hgt : 1 < (1 / 2 : ℝ) ^ ((2 / 3 : ℝ) - 1) := by
      have h1 : (2 : ℝ) ^ (1 / 3 : ℝ) = (1 / 2 : ℝ) ^ ((2 / 3 : ℝ) - 1) := by
        have h2inv : (2 : ℝ) ^ (1 / 3 : ℝ) = ((1 / 2 : ℝ)⁻¹) ^ (1 / 3 : ℝ) := by norm_num
        rw [h2inv, Real.inv_rpow (by norm_num),
          show (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg (by norm_num)]
      rw [← h1]
      exact Real.one_lt_rpow (by norm_num) (by norm_num)
    exact hgt.ne'
  have hcurv_pos : 0 < curvatureEffectiveDim Fhat hFhat P (2 / 3) (1 / 2) := by
    simp only [curvatureEffectiveDim]
    have hint : ∫ b, (1 + ((1 / 2 : ℝ) ^ ((2 / 3 : ℝ) - 1)) • psdMatrixSqrt (hFhat b)).det ∂P =
        1 + (1 / 2 : ℝ) ^ ((2 / 3 : ℝ) - 1) / 2 := by
      rw [twoPoint_integral true false]
      have ht : (1 + ((1 / 2 : ℝ) ^ ((2 / 3 : ℝ) - 1)) • psdMatrixSqrt (hFhat true)).det =
          1 + (1 / 2 : ℝ) ^ ((2 / 3 : ℝ) - 1) := by
        simpa [Fhat] using hdet1
      have hf : (1 + ((1 / 2 : ℝ) ^ ((2 / 3 : ℝ) - 1)) • psdMatrixSqrt (hFhat false)).det = 1 := by
        simpa [Fhat] using hdet0
      rw [ht, hf]
      ring
    rw [hint]
    exact div_pos (Real.log_pos (by linarith)) hden1_pos
  have h2sed : 2 / 3 < twoScaleEffectiveDim Fhat hFhat P (2 / 3) (1 / 2) := by
    simp only [twoScaleEffectiveDim, Nat.cast_one, mul_one]
    linarith
  have hq_ne : q₁ ≠ q₀ := by
    intro heq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
    simp [q₀, q₁] at h0
  have hp1_ne : p₁ 1 ≠ p₀ 1 := by
    intro heq
    have h0 := congr_fun heq ⟨0, by norm_num⟩
    exact hq_ne h0
  have hlow_int : 0 < @layerLower2sedLogDetIntegral 2 (fun _ ↦ 1) 1 (fun _ ↦ borel _)
      (fun _ ↦ borel _) F hF_psd Φ μ_θ (2 / 3) (1 / 2) := by
    have hinner : ∀ θ_prev, (@MeasureTheory.integral _ ℝ _ _ (borel _) (μ_θ 1) fun θ_j ↦
        Real.log (1 + ((1 / 2 : ℝ) ^ ((2 / 3 : ℝ) - 1)) •
          psdMatrixSqrt (hF_psd 1 θ_prev θ_j)).det) =
        Real.log (1 + (1 / 2 : ℝ) ^ ((2 / 3 : ℝ) - 1)) / 2 := by
      intro θ_prev
      rw [@twoPoint_integral _ (borel _) hmVec q₀ q₁]
      have h0 : Real.log (1 + ((1 / 2 : ℝ) ^ ((2 / 3 : ℝ) - 1)) •
          psdMatrixSqrt (hF_psd 1 θ_prev q₀)).det =
          Real.log (1 + (1 / 2 : ℝ) ^ ((2 / 3 : ℝ) - 1)) := by
        have : (1 + ((1 / 2 : ℝ) ^ ((2 / 3 : ℝ) - 1)) • psdMatrixSqrt (hF_psd 1 θ_prev q₀)).det =
            (1 + ((1 / 2 : ℝ) ^ ((2 / 3 : ℝ) - 1)) •
              psdMatrixSqrt (Matrix.PosSemidef.one (n := Fin 1) (R := ℝ))).det := by
          simp [F]
        rw [this, hdet1]
      have h1 : Real.log (1 + ((1 / 2 : ℝ) ^ ((2 / 3 : ℝ) - 1)) •
          psdMatrixSqrt (hF_psd 1 θ_prev q₁)).det = 0 := by
        rw [det_one_add_smul_psdMatrixSqrt_eq_prod, Fin.prod_univ_one]
        have heig : (hF_psd 1 θ_prev q₁).isHermitian.eigenvalues 0 = 0 := by
          have htr := (hF_psd 1 θ_prev q₁).isHermitian.trace_eq_sum_eigenvalues
          have hFq₁ : (F 1 θ_prev q₁).trace = 0 := by simp [F, hq_ne]
          rw [hFq₁] at htr
          simp only [Fin.sum_univ_one] at htr
          simpa using htr.symm
        simp [heig]
      rw [h0, h1, add_zero]
    have heq : @layerLower2sedLogDetIntegral 2 (fun _ ↦ 1) 1 (fun _ ↦ borel _) (fun _ ↦ borel _)
        F hF_psd Φ μ_θ (2 / 3) (1 / 2) =
        Real.log (1 + (1 / 2 : ℝ) ^ ((2 / 3 : ℝ) - 1)) / 2 := by
      simp only [layerLower2sedLogDetIntegral]
      trans @MeasureTheory.integral _ ℝ _ _ (borel _) (Φ 1) fun _ ↦
        Real.log (1 + (1 / 2 : ℝ) ^ ((2 / 3 : ℝ) - 1)) / 2
      · congr 1
        funext θ_prev
        exact hinner θ_prev
      · rw [@twoPoint_integral _ (borel _) (hmPref 1) (p₀ 1) (p₁ 1)]
        ring
    rw [heq]
    linarith
  have hden2_pos : 0 < |Real.log (1 / 2 : ℝ)| :=
    abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))
  have hfim_val : (fisherInformationMatrix p P scoreGrad 0).trace = 1 / 4 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, fisherInformationMatrix_apply]
    rw [twoPoint_integral true false]
    simp [p, scoreGrad]
    norm_num
  refine ⟨Bool, inferInstance, P, hP, Φ, μ_θ, Fhat, hFhat,
    p, scoreGrad, p_cond, scoreGrad_layer, F, hF_psd,
    ?_, ?_, ?_,
    fun k ↦ @isProbabilityMeasure_twoPoint _ (borel _) (p₀ k) (p₁ k),
    fun _ ↦ @isProbabilityMeasure_twoPoint _ (borel _) q₀ q₁,
    hp_pos, hp_int, hlog_deriv,
    fun θ _ b₂ ↦ hp_pos θ b₂, fun θ _ ↦ hp_int θ, fun θ _ b₂ ↦ hlog_deriv θ b₂,
    by linarith, hcurv_pos, h2sed, ?_, hlow_int, ?_⟩
  · refine ⟨{true}, measurableSet_singleton true, ?_, ?_⟩
    · simp only [P, twoPointProbMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton true),
        Set.indicator_singleton, smul_eq_mul]
      norm_num
    · simp only [P, twoPointProbMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton true),
        Set.indicator_singleton, smul_eq_mul]
      norm_num
  · refine ⟨{p₀ 1}, @MeasurableSingletonClass.measurableSet_singleton _ (borel _) (hmPref 1) (p₀ 1),
      ?_, ?_⟩
    · have hms := @MeasurableSingletonClass.measurableSet_singleton _ (borel _) (hmPref 1) (p₀ 1)
      have hne : p₁ 1 ∉ ({p₀ 1} : Set _) := by simpa using hp1_ne
      simp only [Φ, twoPointProbMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, @Measure.dirac_apply' _ (borel _) _ _ hms, Set.indicator_of_mem
        (Set.mem_singleton _), Set.indicator_of_notMem hne, smul_eq_mul, mul_zero, add_zero]
      norm_num
    · have hms := @MeasurableSingletonClass.measurableSet_singleton _ (borel _) (hmPref 1) (p₀ 1)
      have hne : p₁ 1 ∉ ({p₀ 1} : Set _) := by simpa using hp1_ne
      simp only [Φ, twoPointProbMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, @Measure.dirac_apply' _ (borel _) _ _ hms, Set.indicator_of_mem
        (Set.mem_singleton _), Set.indicator_of_notMem hne, smul_eq_mul, mul_zero, add_zero]
      norm_num
  · refine ⟨{q₀}, @MeasurableSingletonClass.measurableSet_singleton _ (borel _) hmVec q₀, ?_, ?_⟩
    · have hms := @MeasurableSingletonClass.measurableSet_singleton _ (borel _) hmVec q₀
      have hne : q₁ ∉ ({q₀} : Set _) := by simpa using hq_ne
      simp only [μ_θ, twoPointProbMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, @Measure.dirac_apply' _ (borel _) _ _ hms, Set.indicator_of_mem
        (Set.mem_singleton _), Set.indicator_of_notMem hne, smul_eq_mul, mul_zero, add_zero]
      norm_num
    · have hms := @MeasurableSingletonClass.measurableSet_singleton _ (borel _) hmVec q₀
      have hne : q₁ ∉ ({q₀} : Set _) := by simpa using hq_ne
      simp only [μ_θ, twoPointProbMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, @Measure.dirac_apply' _ (borel _) _ _ hms, Set.indicator_of_mem
        (Set.mem_singleton _), Set.indicator_of_notMem hne, smul_eq_mul, mul_zero, add_zero]
      norm_num
  · simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one,
      layerFisherInformationMatrix_apply]
    have hinner : ∀ b₁ : Bool, (∫ b₂, p_cond 0 b₁ b₂ * (scoreGrad_layer 0 b₁ b₂).ofLp 0 *
        (scoreGrad_layer 0 b₁ b₂).ofLp 0 ∂P) = 1 / 4 := by
      intro _
      rw [twoPoint_integral true false]
      simp [p_cond, scoreGrad_layer, p, scoreGrad]
      norm_num
    rw [twoPoint_integral true false, hinner true]
    norm_num
  · rw [@lowerTwoScaleEffectiveDim_succ_of_lt 2 (fun _ ↦ 1) (fun _ ↦ borel _) (fun _ ↦ borel _)
        F hF_psd Φ μ_θ 1 (2 / 3) (1 / 2) 1 le_rfl (by omega),
      @lowerTwoScaleEffectiveDim_one 2 (fun _ ↦ 1) (fun _ ↦ borel _) (fun _ ↦ borel _)]
    have hterm : 0 < ((1 - (2 / 3 : ℝ)) / |Real.log (1 / 2 : ℝ)|) *
        @layerLower2sedLogDetIntegral 2 (fun _ ↦ 1) 1 (fun _ ↦ borel _) (fun _ ↦ borel _)
          F hF_psd Φ μ_θ (2 / 3) (1 / 2) :=
      mul_pos (div_pos (by norm_num) hden2_pos) hlow_int
    change 1 < 1 + (1 - 2 / 3) / |Real.log (1 / 2)| *
      @layerLower2sedLogDetIntegral 2 (fun _ ↦ 1) 1 (fun _ ↦ borel _) (fun _ ↦ borel _)
        F hF_psd Φ μ_θ (2 / 3) (1 / 2)
    linarith

end Papers.arxiv_2503_13764
