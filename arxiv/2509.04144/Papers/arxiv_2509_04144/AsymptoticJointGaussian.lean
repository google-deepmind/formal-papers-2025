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

public import Papers.arxiv_2509_04144.NuisanceConsistency

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Asymptotic Joint Gaussianity and Independence of `(Ψ_ε, W_X)`

Formalization of the joint weak convergence of the whitened structural error vector
`Ψ_ε = (Zᵀ Z)⁻¹/² Zᵀ ε` and the whitened residualized regressor matrix
`W_X = (Zᵀ Z)⁻¹/² Zᵀ X̃(β₀) Ω̂̃_{V_X}⁻¹/²` to independent Gaussian limits
`N(0, σ_ε² I_k) × N(Q^{1/2} Π₀ Ω̃_{V_X}^{-1/2}, I_{km})` (`main.tex:191-198`) from Malte Londschien,
*The exact distribution of the conditional likelihood-ratio test in instrumental variables
regression* (`arXiv:2509.04144v2`).

## Main declarations & source correspondence (`main.tex`)

- `main.tex:191-198`: `gaussianEps`, `meanW`, `gaussianW`, `lawW`,
  `tendstoInDistribution_psiEps_prod_whitenRegressor`.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_04144

noncomputable section

universe u

/-- Limiting Gaussian distribution `N(0, σ_ε² I_k)` of `Ψ_ε` (`main.tex:194`). -/
def gaussianEps {k m : ℕ} {M : WeakIVModel.{u} k m} (A : WeakIVAssumption M) :
    Measure (EuclideanSpace ℝ (Fin k)) :=
  ProbabilityTheory.multivariateGaussian 0 (A.sigmaSqEps • (1 : Matrix (Fin k) (Fin k) ℝ))

/-- Limiting drift matrix `Q^{1/2} Π₀ Ω̃_{V_X}^{-1/2} ∈ ℝ^{k × m}` of `W_X` (`main.tex:193`). -/
def meanW {k m : ℕ} {M : WeakIVModel.{u} k m} (A : WeakIVAssumption M) :
    Matrix (Fin k) (Fin m) ℝ :=
  CFC.sqrt A.Q * M.Pi0 * (CFC.sqrt A.tildeOmegaVX)⁻¹

theorem meanW_def {k m : ℕ} {M : WeakIVModel.{u} k m} (A : WeakIVAssumption M) :
    meanW A = CFC.sqrt A.Q * M.Pi0 * (CFC.sqrt A.tildeOmegaVX)⁻¹ := rfl

/-- Limiting Gaussian distribution `N(vec(Q^{1/2} Π₀ Ω̃_{V_X}^{-1/2}), I_{km})` of `vec(W_X)`
(`main.tex:193-195`). -/
def gaussianW {k m : ℕ} {M : WeakIVModel.{u} k m} (A : WeakIVAssumption M) :
    Measure (EuclideanSpace ℝ (Fin k × Fin m)) :=
  ProbabilityTheory.multivariateGaussian
    (WithLp.toLp 2 fun p : Fin k × Fin m ↦ meanW A p.1 p.2)
    (1 : Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ)

theorem gaussianW_def {k m : ℕ} {M : WeakIVModel.{u} k m} (A : WeakIVAssumption M) :
    gaussianW A =
      ProbabilityTheory.multivariateGaussian
        (WithLp.toLp 2 fun p : Fin k × Fin m ↦ meanW A p.1 p.2)
        (1 : Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ) := rfl

/-- Limiting matrix-valued Gaussian distribution of `W_X ∈ ℝ^{k × m}` (`main.tex:193-195`). -/
def lawW {k m : ℕ} {M : WeakIVModel.{u} k m} (A : WeakIVAssumption M) :
    Measure (Matrix (Fin k) (Fin m) ℝ) :=
  (gaussianW A).map fun w ↦ Matrix.of fun i j ↦ w.ofLp (i, j)

theorem lawW_def {k m : ℕ} {M : WeakIVModel.{u} k m} (A : WeakIVAssumption M) :
    lawW A = (gaussianW A).map fun w ↦ Matrix.of fun i j ↦ w.ofLp (i, j) := rfl

scoped instance instIsProbabilityMeasureGaussianEps {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) : IsProbabilityMeasure (gaussianEps A) := by
  unfold gaussianEps; infer_instance

scoped instance instIsProbabilityMeasureLawW {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) : IsProbabilityMeasure (lawW A) := by
  unfold lawW gaussianW
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

private def whiteningOp {k m : ℕ} (gam : Fin m → ℝ) (Sinv : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin k ⊕ (Fin k × Fin m)) ((Unit ⊕ Fin m) × Fin k) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | Sum.inl r, (Sum.inl (), r') => if r = r' then 1 else 0
    | Sum.inl _, (Sum.inr _, _) => 0
    | Sum.inr (r, j), (Sum.inl (), r') => if r = r' then -(∑ c : Fin m, gam c * Sinv c j) else 0
    | Sum.inr (r, j), (Sum.inr c, r') => if r = r' then Sinv c j else 0

private lemma whiteningOp_toEuclideanLin_vecPsi {k m : ℕ} (M : WeakIVModel.{u} k m)
    (N : ℕ) (x : M.Ω N) (gam : Fin m → ℝ) (Sinv : Matrix (Fin m) (Fin m) ℝ) :
    (whiteningOp gam Sinv).toEuclideanLin (M.vecPsi N x) =
      WithLp.toLp 2 (Sum.elim (M.psiEps N x) fun p : Fin k × Fin m ↦
        ((M.psiVX N x - Matrix.vecMulVec (M.psiEps N x) gam) * Sinv) p.1 p.2) := by
  ext row
  rcases row with r | ⟨r, j⟩
  · simp [whiteningOp, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fintype.sum_sum_type, WeakIVModel.vecPsi_def, WeakIVModel.psiMat_def]
  · simp only [whiteningOp, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Sum.elim_inr, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
      Fintype.sum_sum_type, WeakIVModel.vecPsi_def, WeakIVModel.psiMat_def, colConcat_apply_inl,
      colConcat_apply_inr, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Fintype.univ_punit, Finset.sum_singleton, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.vecMulVec_apply, sub_mul]
    rw [Finset.sum_sub_distrib, sub_eq_add_neg, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
    · rw [neg_mul, Finset.sum_mul]; refine congrArg Neg.neg (Finset.sum_congr rfl fun c _ ↦ ?_)
      ring

private lemma whiteningOp_cov {k m : ℕ} {M : WeakIVModel.{u} k m} (A : WeakIVAssumption M) :
    let gam₀ := A.sigmaSqEps⁻¹ • A.omegaEpsVX
    let Sinv₀ := (CFC.sqrt A.tildeOmegaVX)⁻¹
    whiteningOp gam₀ Sinv₀ * (Matrix.kronecker A.Omega (1 : Matrix (Fin k) (Fin k) ℝ)) *
      (whiteningOp gam₀ Sinv₀)ᵀ =
      Matrix.fromBlocks (A.sigmaSqEps • (1 : Matrix (Fin k) (Fin k) ℝ)) 0 0
        (1 : Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ) := by
  intro gam₀ Sinv₀
  have hSinv_tr : Sinv₀ᵀ = Sinv₀ := A.tildeOmegaVX_posDef.inv_cfc_sqrt_transpose
  have hSinv_whiten : Sinv₀ * A.tildeOmegaVX * Sinv₀ = 1 :=
    A.tildeOmegaVX_posDef.inv_cfc_sqrt_mul_mul_inv_cfc_sqrt
  let E : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ :=
    A.elimUpper * Matrix.fromBlocks 1 0 0 Sinv₀
  have hE_eq : E = Matrix.fromBlocks 1
      (Matrix.of fun (_ : Unit) j ↦ -(∑ c : Fin m, gam₀ c * Sinv₀ c j)) 0 Sinv₀ := by
    dsimp only [E]; rw [WeakIVAssumption.elimUpper_def]
    ext i j; rcases i with ⟨⟩ | r <;> rcases j with ⟨⟩ | c
    · simp [Matrix.mul_apply, Fintype.sum_sum_type]
    · simp only [gam₀, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.of_apply,
        Matrix.zero_apply, Pi.smul_apply, smul_eq_mul, Fintype.univ_punit, Finset.sum_singleton,
        ↓reduceIte, one_mul, zero_add, neg_mul]
      rw [Finset.sum_neg_distrib]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun x _ ↦ ?_)
      rw [div_eq_inv_mul]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hEOmegaE : Eᵀ * A.Omega * E =
      Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ A.sigmaSqEps) 0 0 1 := by
    have h1 : Eᵀ * A.Omega * E = (Matrix.fromBlocks 1 0 0 Sinv₀)ᵀ *
        (A.elimUpperᵀ * A.Omega * A.elimUpper) * Matrix.fromBlocks 1 0 0 Sinv₀ := by
      dsimp only [E]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      A.elimUpper_transpose_mul_omega_mul_elimUpper, hSinv_tr]
    ext i j; rcases i with ⟨⟩ | r <;> rcases j with ⟨⟩ | c
    · simp [Matrix.mul_apply, Fintype.sum_sum_type]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type]
    · have hij := congrFun (congrFun hSinv_whiten r) c
      simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hij
  have hE_apply (a : Unit ⊕ Fin m) (j : Unit ⊕ Fin m) :
      E a j = match j, a with
        | Sum.inl (), Sum.inl () => 1
        | Sum.inl (), Sum.inr _ => 0
        | Sum.inr c, Sum.inl () => -(∑ x : Fin m, gam₀ x * Sinv₀ x c)
        | Sum.inr c, Sum.inr x => Sinv₀ x c := by
    rw [hE_eq]; rcases j with ⟨⟩ | c <;> rcases a with ⟨⟩ | x <;> simp
  have hEOmegaE_entry (a b : Unit ⊕ Fin m) :
      (Eᵀ * A.Omega * E) a b =
        ∑ i₂ : Unit ⊕ Fin m, E i₂ b * ∑ i₁ : Unit ⊕ Fin m, E i₁ a * A.Omega i₁ i₂ := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [mul_comm]
  ext row col
  rcases row with r1 | ⟨r1, j1⟩ <;> rcases col with r2 | ⟨r2, j2⟩
  · have h11 := congrFun (congrFun hEOmegaE (Sum.inl ())) (Sum.inl ())
    rw [hEOmegaE_entry] at h11
    simp only [whiteningOp, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton] at *
    by_cases hr : r1 = r2
    · subst hr; simpa [hE_apply] using h11
    · simp [hr]
  · have h12 := congrFun (congrFun hEOmegaE (Sum.inl ())) (Sum.inr j2)
    rw [hEOmegaE_entry] at h12
    simp only [whiteningOp, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Fintype.sum_prod_type,
      Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton] at *
    by_cases hr : r1 = r2
    · subst hr; simpa [hE_apply, mul_comm, mul_left_comm, mul_assoc] using h12
    · simp [hr]
  · have h21 := congrFun (congrFun hEOmegaE (Sum.inr j1)) (Sum.inl ())
    rw [hEOmegaE_entry] at h21
    simp only [whiteningOp, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Fintype.sum_prod_type,
      Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton] at *
    by_cases hr : r1 = r2
    · subst hr; simpa [hE_apply, mul_comm, mul_left_comm, mul_assoc] using h21
    · simp [hr]
  · have h22 := congrFun (congrFun hEOmegaE (Sum.inr j1)) (Sum.inr j2)
    rw [hEOmegaE_entry] at h22
    simp only [whiteningOp, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Matrix.fromBlocks_apply₂₂, Fintype.sum_prod_type,
      Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton] at *
    by_cases hr : r1 = r2
    · subst hr
      by_cases hj : j1 = j2
      · subst hj; simpa [hE_apply, mul_comm, mul_left_comm, mul_assoc] using h22
      · simp only [Prod.mk.injEq, true_and, hj, ↓reduceIte] at h22 ⊢
        simpa [hE_apply, mul_comm, mul_left_comm, mul_assoc] using h22
    · simp [hr, Prod.mk.injEq]

private lemma inv_sqrt_n_smul_cfc_sqrt_gram {n k : ℕ} (hn : 0 < (n : ℝ))
    {Z : Matrix (Fin n) (Fin k) ℝ} (hZ : (Zᵀ * Z).PosDef) :
    (1 / Real.sqrt n) • CFC.sqrt (Zᵀ * Z) = CFC.sqrt ((1 / (n : ℝ)) • (Zᵀ * Z)) := by
  let B : Matrix (Fin k) (Fin k) ℝ := (1 / Real.sqrt n) • CFC.sqrt (Zᵀ * Z)
  have hB_nn : (0 : Matrix (Fin k) (Fin k) ℝ) ≤ B :=
    smul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (CFC.sqrt_nonneg _)
  have hB_sq : B ^ 2 = (1 / (n : ℝ)) • (Zᵀ * Z) := by
    rw [sq]; dsimp only [B]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      CFC.sqrt_mul_sqrt_self _ hZ.posSemidef.nonneg, ← sq, one_div, inv_pow,
      Real.sq_sqrt hn.le, one_div]
  rw [← hB_sq, CFC.sqrt_sq B hB_nn]

private lemma whitenRegressor_eq_of_posDef {k m : ℕ} (M : WeakIVModel.{u} k m)
    {N : ℕ} (hn : 0 < (M.n N : ℝ)) {x : M.Ω N} (hZ : ((M.Z N x)ᵀ * M.Z N x).PosDef) :
    M.whitenRegressor N x =
      CFC.sqrt ((1 / (M.n N : ℝ)) • ((M.Z N x)ᵀ * M.Z N x)) * M.Pi0 *
        (CFC.sqrt (M.hatTildeOmegaVX N x))⁻¹ +
      (M.psiVX N x - Matrix.vecMulVec (M.psiEps N x) (M.hatGamma N x)) *
        (CFC.sqrt (M.hatTildeOmegaVX N x))⁻¹ := by
  let L := (CFC.sqrt ((M.Z N x)ᵀ * M.Z N x))⁻¹ * (M.Z N x)ᵀ
  have hLZ : L * M.Z N x = CFC.sqrt ((M.Z N x)ᵀ * M.Z N x) := by
    have hsq : CFC.sqrt ((M.Z N x)ᵀ * M.Z N x) * CFC.sqrt ((M.Z N x)ᵀ * M.Z N x) =
        (M.Z N x)ᵀ * M.Z N x := CFC.sqrt_mul_sqrt_self _ hZ.posSemidef.nonneg
    calc L * M.Z N x = (CFC.sqrt ((M.Z N x)ᵀ * M.Z N x))⁻¹ * ((M.Z N x)ᵀ * M.Z N x) := by
          dsimp only [L]; simp only [Matrix.mul_assoc]
      _ = ((CFC.sqrt ((M.Z N x)ᵀ * M.Z N x))⁻¹ * CFC.sqrt ((M.Z N x)ᵀ * M.Z N x)) *
            CFC.sqrt ((M.Z N x)ᵀ * M.Z N x) := by
          conv_lhs => rhs; rw [← hsq]
          rw [Matrix.mul_assoc]
      _ = CFC.sqrt ((M.Z N x)ᵀ * M.Z N x) := by
          rw [hZ.inv_cfc_sqrt_mul_cfc_sqrt, Matrix.one_mul]
  have hxT : xTilde (M.Z N x) (M.y N x) (M.X N x) M.beta0 =
      (1 / Real.sqrt (M.n N)) • (M.Z N x * M.Pi0) +
        (M.V_X N x - Matrix.vecMulVec (M.eps N x) (M.hatGamma N x)) := by
    rw [xTilde_def, M.y_sub_mulVec_beta0, WeakIVModel.hatGamma_def]
    ext i j
    simp only [WeakIVModel.X_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    ring
  have hL_vec : L * Matrix.vecMulVec (M.eps N x) (M.hatGamma N x) =
      Matrix.vecMulVec (M.psiEps N x) (M.hatGamma N x) := by
    ext i j
    simp only [L, WeakIVModel.psiEps_def, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.vecMulVec_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  rw [WeakIVModel.whitenRegressor_def]
  change L * xTilde (M.Z N x) (M.y N x) (M.X N x) M.beta0 * (CFC.sqrt (M.hatTildeOmegaVX N x))⁻¹ = _
  rw [hxT, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc L (M.Z N x),
    hLZ, ← Matrix.smul_mul, inv_sqrt_n_smul_cfc_sqrt_gram hn hZ, hL_vec, Matrix.add_mul,
    WeakIVModel.psiVX_def]

/-- `AEMeasurable` of `(CFC.sqrt (M.hatTildeOmegaVX N x))⁻¹`. -/
theorem aemeasurable_inv_cfc_sqrt_hatTildeOmegaVX {k m : ℕ} (M : WeakIVModel.{u} k m)
    (N : ℕ) :
    AEMeasurable (fun x : M.Ω N ↦ (CFC.sqrt (M.hatTildeOmegaVX N x))⁻¹) (M.P N) :=
  (TauCeti.measurable_matrix_inv).comp_aemeasurable
    (CFC.measurable_sqrt.comp_aemeasurable (aemeasurable_hatTildeOmegaVX M N))

/-- `AEMeasurable` of `M.whitenRegressor N`. -/
theorem aemeasurable_whitenRegressor {k m : ℕ} (M : WeakIVModel.{u} k m) (N : ℕ) :
    AEMeasurable (M.whitenRegressor N) (M.P N) := by
  rw [show M.whitenRegressor N = fun x ↦
      (CFC.sqrt ((M.Z N x)ᵀ * M.Z N x))⁻¹ * (M.Z N x)ᵀ *
        xTilde (M.Z N x) (M.y N x) (M.X N x) M.beta0 *
        (CFC.sqrt (M.hatTildeOmegaVX N x))⁻¹ from funext (M.whitenRegressor_def N)]
  exact TauCeti.measurable_matrix_mul.comp_aemeasurable
    ((TauCeti.measurable_matrix_mul.comp_aemeasurable
      ((aemeasurable_whitenLeft M N).prodMk (aemeasurable_xTilde M N))).prodMk
      (aemeasurable_inv_cfc_sqrt_hatTildeOmegaVX M N))

/-- Transfer `TendstoInDistribution` across limit maps having the same pushforward measure. -/
theorem tendstoInDistribution_congr_target {J E Ω₁ Ω₂ : Type*} {Ω : J → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : (i : J) → Ω i → E} {Z₁ : Ω₁ → E} {Z₂ : Ω₂ → E} {l : Filter J}
    (hX : TendstoInDistribution X l Z₁ P P₁) (hZ₂ : AEMeasurable Z₂ P₂)
    (hmap : P₁.map Z₁ = P₂.map Z₂) :
    TendstoInDistribution X l Z₂ P P₂ := by
  have hpm : (⟨P₁.map Z₁, inferInstance⟩ : ProbabilityMeasure E) = ⟨P₂.map Z₂, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmap
  exact ⟨hX.forall_aemeasurable, hZ₂, hpm ▸ hX.tendsto⟩

private lemma posSemidef_fromBlocks_smul_one {k m : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    (Matrix.fromBlocks (s • (1 : Matrix (Fin k) (Fin k) ℝ)) 0 0
      (1 : Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; rcases i with r | p <;> rcases j with c | q <;> simp [Matrix.one_apply, eq_comm]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
      smul_eq_mul, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Finset.sum_nonneg fun p _ ↦ ?_)
    · rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb.symm])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp only [↓reduceIte, mul_one]
      nlinarith [sq_nonneg (x (Sum.inl i)), hs]
    · rw [Finset.sum_eq_single p (fun b _ hb ↦ by simp [hb.symm])
        (fun h ↦ absurd (Finset.mem_univ p) h)]
      simp only [↓reduceIte, one_mul]
      exact mul_self_nonneg _

private lemma tendstoInMeasure_inv_cfc_sqrt_hatTildeOmegaVX {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) :
    TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ N, M.Ω N) ↦ (CFC.sqrt (M.hatTildeOmegaVX N (ω N)))⁻¹) atTop
      (fun _ ↦ (CFC.sqrt A.tildeOmegaVX)⁻¹) := by
  rw [exists_seq_tendstoInMeasure_atTop_iff fun N ↦
    (aemeasurable_eval_inf M
      (aemeasurable_inv_cfc_sqrt_hatTildeOmegaVX M) N).aestronglyMeasurable]
  intro ns hns
  obtain ⟨ns', hns', hae⟩ := ((tendstoInMeasure_hatTildeOmegaVX A).comp hns.tendsto_atTop
    ).exists_seq_tendsto_ae
  refine ⟨ns', hns', hae.mono fun ω hω ↦
    A.tildeOmegaVX_posDef.tendsto_inv_cfc_sqrt_of_isHermitian hω (Eventually.of_forall fun r ↦ by
      rw [Matrix.IsHermitian, WeakIVModel.hatTildeOmegaVX_def, Matrix.conjTranspose_smul,
        star_trivial]
      congr 1
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, annihilatorMat_transpose,
        ← Matrix.mul_assoc])⟩

private lemma tendstoInDistribution_whitened_centered {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) :
    TendstoInDistribution
      (fun N (ω : ∀ N, M.Ω N) ↦
        (WithLp.toLp 2 (M.psiEps N (ω N)),
          (M.psiVX N (ω N) - Matrix.vecMulVec (M.psiEps N (ω N)) (M.hatGamma N (ω N))) *
            (CFC.sqrt (M.hatTildeOmegaVX N (ω N)))⁻¹))
      atTop id (fun _ ↦ Measure.infinitePi M.P)
      ((gaussianEps A).prod (ProbabilityTheory.multivariateGaussian 0 1 |>.map
        fun w ↦ Matrix.of fun i j ↦ w.ofLp (i, j))) := by
  let P_inf := Measure.infinitePi M.P
  let gam₀ := A.sigmaSqEps⁻¹ • A.omegaEpsVX
  let Sinv₀ := (CFC.sqrt A.tildeOmegaVX)⁻¹
  have hSinv_lim := tendstoInMeasure_inv_cfc_sqrt_hatTildeOmegaVX A
  have hvec_d := tendstoInDistribution_infinitePi_of M
    ⟨aemeasurable_vecPsi M, A.htendsto_vecPsi.aemeasurable_limit, A.htendsto_vecPsi.tendsto⟩
  have hA_meas (N : ℕ) : AEMeasurable
      (fun ω : ∀ N, M.Ω N ↦
        whiteningOp (k := k) (M.hatGamma N (ω N)) (CFC.sqrt (M.hatTildeOmegaVX N (ω N)))⁻¹)
      P_inf := by
    let opMat : (Fin m → ℝ) × Matrix (Fin m) (Fin m) ℝ →
        Matrix (Fin k ⊕ (Fin k × Fin m)) ((Unit ⊕ Fin m) × Fin k) ℝ :=
      fun q ↦ whiteningOp q.1 q.2
    have hop_meas : Measurable opMat := by
      refine measurable_pi_iff.2 fun row ↦ measurable_pi_iff.2 fun col ↦ ?_
      dsimp only [opMat]
      rcases row with r | ⟨r, j⟩ <;> rcases col with ⟨⟨⟩ | c, r'⟩
      · exact measurable_const
      · exact measurable_const
      · by_cases hr : r = r'
        · simp only [whiteningOp, Matrix.of_apply, hr, ↓reduceIte]
          exact (Finset.measurable_fun_sum _ fun c _ ↦
            ((measurable_pi_apply c).comp measurable_fst).mul
              ((Matrix.measurable_apply (i := c) (j := j)).comp measurable_snd)).neg
        · simp only [whiteningOp, Matrix.of_apply, hr, ↓reduceIte]; exact measurable_const
      · by_cases hr : r = r'
        · simp only [whiteningOp, Matrix.of_apply, hr, ↓reduceIte]
          exact (Matrix.measurable_apply (i := c) (j := j)).comp measurable_snd
        · simp only [whiteningOp, Matrix.of_apply, hr, ↓reduceIte]; exact measurable_const
    exact hop_meas.comp_aemeasurable (aemeasurable_eval_inf M (fun K ↦
      (aemeasurable_hatGamma M K).prodMk (aemeasurable_inv_cfc_sqrt_hatTildeOmegaVX M K)) N)
  have hA_prob (row : Fin k ⊕ (Fin k × Fin m)) (col : (Unit ⊕ Fin m) × Fin k)
      (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun N ↦ P_inf.real {ω : ∀ N, M.Ω N |
        ε ≤ |whiteningOp (M.hatGamma N (ω N)) (CFC.sqrt (M.hatTildeOmegaVX N (ω N)))⁻¹ row col -
          whiteningOp gam₀ Sinv₀ row col|}) atTop (𝓝 0) := by
    have hprod_lim := tendstoInMeasure_prodMk_const
      (fun N ↦ (aemeasurable_eval_inf M (aemeasurable_hatGamma M) N).aestronglyMeasurable)
      (fun N ↦ (aemeasurable_eval_inf M (aemeasurable_inv_cfc_sqrt_hatTildeOmegaVX M) N
        ).aestronglyMeasurable)
      (tendstoInMeasure_hatGamma A) hSinv_lim
    have hcont_rc : Continuous fun q : (Fin m → ℝ) × Matrix (Fin m) (Fin m) ℝ ↦
        whiteningOp q.1 q.2 row col := by
      rcases row with r | ⟨r, j⟩ <;> rcases col with ⟨⟨⟩ | c, r'⟩
      · exact continuous_const
      · exact continuous_const
      · by_cases hr : r = r'
        · subst hr; simp only [whiteningOp, Matrix.of_apply, ↓reduceIte]
          exact (continuous_finsetSum _ fun c _ ↦
            ((continuous_apply c).comp continuous_fst).mul
              ((Continuous.matrix_elem continuous_id c j).comp continuous_snd)).neg
        · simp only [whiteningOp, Matrix.of_apply, hr, ↓reduceIte]; exact continuous_const
      · by_cases hr : r = r'
        · subst hr; simp only [whiteningOp, Matrix.of_apply, ↓reduceIte]
          exact (Continuous.matrix_elem continuous_id c j).comp continuous_snd
        · simp only [whiteningOp, Matrix.of_apply, hr, ↓reduceIte]; exact continuous_const
    have hentry := tendstoInMeasure_comp_continuousAt_const
      (fun N ↦ (aemeasurable_eval_inf M (fun K ↦
        (aemeasurable_hatGamma M K).prodMk (aemeasurable_inv_cfc_sqrt_hatTildeOmegaVX M K)) N
        ).aestronglyMeasurable)
      hprod_lim hcont_rc.measurable hcont_rc.continuousAt
    rw [tendstoInMeasure_iff_measureReal_norm] at hentry
    simpa only [Real.norm_eq_abs] using hentry ε hε
  have hlin_d := hvec_d.matrix_toEuclideanLin_of_tendsto_measure_entrywise hA_meas hA_prob
  let μ_block := ProbabilityTheory.multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin k ⊕ (Fin k × Fin m)))
    (Matrix.fromBlocks (A.sigmaSqEps • (1 : Matrix (Fin k) (Fin k) ℝ)) 0 0
      (1 : Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ))
  have hpsd_block := posSemidef_fromBlocks_smul_one (k := k) (m := m) A.hsigmaSqEps_pos.le
  have hmap_block :
      (ProbabilityTheory.multivariateGaussian
        (0 : EuclideanSpace ℝ ((Unit ⊕ Fin m) × Fin k))
        (Matrix.kronecker A.Omega (1 : Matrix (Fin k) (Fin k) ℝ))).map
        (fun x ↦ (whiteningOp gam₀ Sinv₀).toEuclideanLin x) = μ_block := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ ((Unit ⊕ Fin m) × Fin k))
      (A.hOmega_posDef.posSemidef.kronecker Matrix.PosSemidef.one) (whiteningOp gam₀ Sinv₀) 0
    change (ProbabilityTheory.multivariateGaussian
        (0 : EuclideanSpace ℝ ((Unit ⊕ Fin m) × Fin k))
        (Matrix.kronecker A.Omega (1 : Matrix (Fin k) (Fin k) ℝ))).map
        (fun x ↦ (whiteningOp gam₀ Sinv₀).toEuclideanLin x + 0) =
      ProbabilityTheory.multivariateGaussian _
        (whiteningOp gam₀ Sinv₀ * Matrix.kronecker A.Omega (1 : Matrix (Fin k) (Fin k) ℝ) *
          (whiteningOp gam₀ Sinv₀)ᵀ) at haff
    rw [whiteningOp_cov A] at haff
    simpa only [add_zero, map_zero] using haff
  have hprod_block : μ_block.map (EuclideanSpace.sumEquivProd) =
      (gaussianEps A).prod (ProbabilityTheory.multivariateGaussian 0 1) := by
    have hind :=
      (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff 0 hpsd_block).2 rfl
    have heq_p := (indepFun_iff_map_prod_eq_prod_map_map
      (EuclideanSpace.sumEquivProd.continuous.fst.measurable.aemeasurable)
      (EuclideanSpace.sumEquivProd.continuous.snd.measurable.aemeasurable)).1 hind
    have h1 : μ_block.map (fun x ↦ (EuclideanSpace.sumEquivProd x).1) = gaussianEps A := by
      have haff := TauCeti.Probability.map_comp_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin k ⊕ (Fin k × Fin m))) hpsd_block
        (Sum.inl : Fin k → Fin k ⊕ (Fin k × Fin m))
      rw [gaussianEps]
      refine haff.trans ?_
      congr 1
    have h2 : μ_block.map (fun x ↦ (EuclideanSpace.sumEquivProd x).2) =
        ProbabilityTheory.multivariateGaussian 0 1 := by
      have haff := TauCeti.Probability.map_comp_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin k ⊕ (Fin k × Fin m))) hpsd_block
        (Sum.inr : Fin k × Fin m → Fin k ⊕ (Fin k × Fin m))
      refine haff.trans ?_
      congr 1
    rw [heq_p, h1, h2]
  let toMat : EuclideanSpace ℝ (Fin k × Fin m) → Matrix (Fin k) (Fin m) ℝ :=
    fun w ↦ Matrix.of fun i j ↦ w.ofLp (i, j)
  have htoMat_cont : Continuous toMat :=
    continuous_matrix fun i j ↦ (continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 _)
  let toPair : EuclideanSpace ℝ (Fin k ⊕ (Fin k × Fin m)) →
      EuclideanSpace ℝ (Fin k) × Matrix (Fin k) (Fin m) ℝ :=
    fun z ↦ ((EuclideanSpace.sumEquivProd z).1, toMat (EuclideanSpace.sumEquivProd z).2)
  have hcont_toPair : Continuous toPair :=
    (continuous_fst.comp EuclideanSpace.sumEquivProd.continuous).prodMk
      (htoMat_cont.comp (continuous_snd.comp EuclideanSpace.sumEquivProd.continuous))
  have h1 := hlin_d.continuous_comp hcont_toPair
  change TendstoInDistribution (fun N (ω : ∀ K, M.Ω K) ↦ toPair ((whiteningOp (k := k)
      (M.hatGamma N (ω N)) (CFC.sqrt (M.hatTildeOmegaVX N (ω N)))⁻¹).toEuclideanLin
        (M.vecPsi N (ω N))))
    atTop (toPair ∘ fun x ↦ (whiteningOp (k := k) gam₀ Sinv₀).toEuclideanLin (id x))
    (fun _ ↦ P_inf) _ at h1
  have hmap_toPair : (ProbabilityTheory.multivariateGaussian
      (0 : EuclideanSpace ℝ ((Unit ⊕ Fin m) × Fin k))
      (Matrix.kronecker A.Omega (1 : Matrix (Fin k) (Fin k) ℝ))).map
      (toPair ∘ fun x ↦ (whiteningOp (k := k) gam₀ Sinv₀).toEuclideanLin (id x)) =
      ((gaussianEps A).prod ((ProbabilityTheory.multivariateGaussian 0 1).map toMat)).map id := by
    have hlin_eq : (fun x : EuclideanSpace ℝ ((Unit ⊕ Fin m) × Fin k) ↦
        (whiteningOp (k := k) gam₀ Sinv₀).toEuclideanLin (id x)) =
        ⇑(whiteningOp (k := k) gam₀ Sinv₀).toEuclideanLin := rfl
    rw [Measure.map_id, hlin_eq, ← Measure.map_map hcont_toPair.measurable
      ((whiteningOp (k := k) gam₀ Sinv₀).toEuclideanLin.continuous_of_finiteDimensional.measurable),
      show (ProbabilityTheory.multivariateGaussian
          (0 : EuclideanSpace ℝ ((Unit ⊕ Fin m) × Fin k))
          (Matrix.kronecker A.Omega (1 : Matrix (Fin k) (Fin k) ℝ))).map
          ⇑(whiteningOp (k := k) gam₀ Sinv₀).toEuclideanLin = μ_block from hmap_block]
    have hcomp : toPair = Prod.map id toMat ∘ EuclideanSpace.sumEquivProd := rfl
    rw [hcomp, ← Measure.map_map (measurable_id.prodMap htoMat_cont.measurable)
      EuclideanSpace.sumEquivProd.continuous.measurable, hprod_block,
      ← Measure.map_prod_map _ _ measurable_id htoMat_cont.measurable, Measure.map_id]
  have heq_fn : (fun N (ω : ∀ N, M.Ω N) ↦ toPair ((whiteningOp (k := k) (M.hatGamma N (ω N))
      (CFC.sqrt (M.hatTildeOmegaVX N (ω N)))⁻¹).toEuclideanLin (M.vecPsi N (ω N)))) =
      fun N (ω : ∀ N, M.Ω N) ↦ (WithLp.toLp 2 (M.psiEps N (ω N)),
        (M.psiVX N (ω N) - Matrix.vecMulVec (M.psiEps N (ω N)) (M.hatGamma N (ω N))) *
          (CFC.sqrt (M.hatTildeOmegaVX N (ω N)))⁻¹) := by
    ext N ω : 2
    rw [whiteningOp_toEuclideanLin_vecPsi]
    ext <;> rfl
  rw [heq_fn] at h1
  exact tendstoInDistribution_congr_target h1 aemeasurable_id hmap_toPair

private lemma aemeasurable_sqrt_scaled_gram {k m : ℕ} (M : WeakIVModel.{u} k m) (N : ℕ) :
    AEMeasurable (fun x : M.Ω N ↦ CFC.sqrt ((1 / (M.n N : ℝ)) • ((M.Z N x)ᵀ * M.Z N x)))
      (M.P N) :=
  CFC.measurable_sqrt.comp_aemeasurable
    ((continuous_const_smul (1 / (M.n N : ℝ))).measurable.comp_aemeasurable
      (TauCeti.measurable_matrix_mul.comp_aemeasurable
        ((measurable_matrix_transpose.comp_aemeasurable (M.hZ_meas N)).prodMk (M.hZ_meas N))))

private lemma tendstoInMeasure_drift_whitenRegressor {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) :
    TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ N, M.Ω N) ↦
        CFC.sqrt ((1 / (M.n N : ℝ)) • ((M.Z N (ω N))ᵀ * M.Z N (ω N))) * M.Pi0 *
          (CFC.sqrt (M.hatTildeOmegaVX N (ω N)))⁻¹)
      atTop (fun _ ↦ meanW A) := by
  let P_inf := Measure.infinitePi M.P
  have hsqrtQ : TendstoInMeasure P_inf
      (fun N (ω : ∀ N, M.Ω N) ↦ CFC.sqrt ((1 / (M.n N : ℝ)) • ((M.Z N (ω N))ᵀ * M.Z N (ω N))))
      atTop (fun _ ↦ CFC.sqrt A.Q) := by
    rw [exists_seq_tendstoInMeasure_atTop_iff fun N ↦
      (aemeasurable_eval_inf M (aemeasurable_sqrt_scaled_gram M) N).aestronglyMeasurable]
    intro ns hns
    obtain ⟨ns', hns', hae⟩ := (A.htendsto_Z_sq.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ns', hns', hae.mono fun ω hω ↦
      A.hQ_posDef.tendsto_cfc_sqrt_of_isHermitian hω (Eventually.of_forall fun r ↦ by
        have hpsd : ((1 / (M.n (ns (ns' r)) : ℝ)) •
            ((M.Z (ns (ns' r)) (ω (ns (ns' r))))ᵀ *
              M.Z (ns (ns' r)) (ω (ns (ns' r))))).PosSemidef := by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
            (Matrix.posSemidef_conjTranspose_mul_self
              (M.Z (ns (ns' r)) (ω (ns (ns' r))))).smul
              (by positivity : (0 : ℝ) ≤ 1 / (M.n (ns (ns' r)) : ℝ))
        exact hpsd.isHermitian)⟩
  have hprod := tendstoInMeasure_prodMk_const
    (fun N ↦ (aemeasurable_eval_inf M (aemeasurable_sqrt_scaled_gram M) N).aestronglyMeasurable)
    (fun N ↦ (aemeasurable_eval_inf M (aemeasurable_inv_cfc_sqrt_hatTildeOmegaVX M) N
      ).aestronglyMeasurable) hsqrtQ (tendstoInMeasure_inv_cfc_sqrt_hatTildeOmegaVX A)
  have hcont_m : Continuous fun q : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin m) (Fin m) ℝ ↦
      q.1 * M.Pi0 * q.2 :=
    continuous_matrix fun i j ↦ by simp only [Matrix.mul_apply]; fun_prop
  exact tendstoInMeasure_comp_continuousAt_const
    (fun N ↦ (aemeasurable_eval_inf M (fun K ↦
      (aemeasurable_sqrt_scaled_gram M K).prodMk
        (aemeasurable_inv_cfc_sqrt_hatTildeOmegaVX M K)) N).aestronglyMeasurable)
    hprod hcont_m.measurable hcont_m.continuousAt

/-- **Asymptotic joint Gaussianity and independence (`main.tex:191-198`)**:
`(Ψ_ε, W_X)` converges weakly to `N(0, σ_ε² I_k) × N(Q^{1/2} Π₀ Ω̃_{V_X}^{-1/2}, I_{km})`. -/
theorem tendstoInDistribution_psiEps_prod_whitenRegressor {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) :
    TendstoInDistribution
      (fun N (ω : ∀ N, M.Ω N) ↦
        (WithLp.toLp 2 (M.psiEps N (ω N)), M.whitenRegressor N (ω N)))
      atTop id (fun _ ↦ Measure.infinitePi M.P) ((gaussianEps A).prod (lawW A)) := by
  let P_inf := Measure.infinitePi M.P
  have hpair0_d := tendstoInDistribution_whitened_centered A
  have hdrift_lim := tendstoInMeasure_drift_whitenRegressor A
  have hshift_d := hpair0_d.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun q : (EuclideanSpace ℝ (Fin k) × Matrix (Fin k) (Fin m) ℝ) ×
        Matrix (Fin k) (Fin m) ℝ ↦ (q.1.1, q.2 + q.1.2))
    (continuous_fst.fst.prodMk (continuous_snd.add continuous_fst.snd))
    hdrift_lim fun N ↦ aemeasurable_eval_inf M (fun K ↦
      TauCeti.measurable_matrix_mul.comp_aemeasurable
        ((TauCeti.measurable_matrix_mul.comp_aemeasurable
          ((aemeasurable_sqrt_scaled_gram M K).prodMk aemeasurable_const)).prodMk
          (aemeasurable_inv_cfc_sqrt_hatTildeOmegaVX M K))) N
  let toMat : EuclideanSpace ℝ (Fin k × Fin m) → Matrix (Fin k) (Fin m) ℝ :=
    fun w ↦ Matrix.of fun i j ↦ w.ofLp (i, j)
  have htoMat_cont : Continuous toMat :=
    continuous_matrix fun i j ↦ (continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 _)
  have hadd_meas : Measurable fun B : Matrix (Fin k) (Fin m) ℝ ↦ meanW A + B := by fun_prop
  have hmap_lawW : ((gaussianEps A).prod (ProbabilityTheory.multivariateGaussian 0 1 |>.map
      toMat)).map
      (fun q : EuclideanSpace ℝ (Fin k) × Matrix (Fin k) (Fin m) ℝ ↦ (q.1, meanW A + q.2)) =
      (gaussianEps A).prod (lawW A) := by
    have hshift_g : (ProbabilityTheory.multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin k × Fin m)) 1).map
        (fun w ↦ (WithLp.toLp 2 fun p : Fin k × Fin m ↦ meanW A p.1 p.2) + (1 : ℝ) • w) =
        gaussianW A := by
      have haff := TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin k × Fin m)) Matrix.PosSemidef.one
        (WithLp.toLp 2 fun p : Fin k × Fin m ↦ meanW A p.1 p.2) 1
      rw [gaussianW]
      simpa only [one_pow, one_smul, smul_zero, add_zero] using haff
    have hmap2 : (ProbabilityTheory.multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin k × Fin m)) 1 |>.map toMat).map
        (fun B ↦ meanW A + B) = lawW A := by
      rw [Measure.map_map hadd_meas htoMat_cont.measurable, lawW, ← hshift_g,
        Measure.map_map htoMat_cont.measurable (by fun_prop)]
      congr 1; ext w i j; simp [toMat]
    have hcomp_p : (fun q : EuclideanSpace ℝ (Fin k) × Matrix (Fin k) (Fin m) ℝ ↦
        (q.1, meanW A + q.2)) = Prod.map id (fun B ↦ meanW A + B) := rfl
    rw [hcomp_p, ← Measure.map_prod_map _ _ measurable_id hadd_meas,
      Measure.map_id, hmap2]
  have htarget_d : TendstoInDistribution
      (fun N (ω : ∀ N, M.Ω N) ↦
        (WithLp.toLp 2 (M.psiEps N (ω N)),
          CFC.sqrt ((1 / (M.n N : ℝ)) • ((M.Z N (ω N))ᵀ * M.Z N (ω N))) * M.Pi0 *
            (CFC.sqrt (M.hatTildeOmegaVX N (ω N)))⁻¹ +
          (M.psiVX N (ω N) - Matrix.vecMulVec (M.psiEps N (ω N)) (M.hatGamma N (ω N))) *
            (CFC.sqrt (M.hatTildeOmegaVX N (ω N)))⁻¹))
      atTop id (fun _ ↦ P_inf) ((gaussianEps A).prod (lawW A)) :=
    tendstoInDistribution_congr_target hshift_d aemeasurable_id
      (hmap_lawW.trans (Measure.map_id (μ := (gaussianEps A).prod (lawW A))).symm)
  refine tendstoInDistribution_of_tendstoInMeasure_sub
    (fun N (ω : ∀ N, M.Ω N) ↦ (WithLp.toLp 2 (M.psiEps N (ω N)), M.whitenRegressor N (ω N)))
    id htarget_d ?_ fun N ↦ aemeasurable_eval_inf M (fun K ↦
      ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (aemeasurable_psiEps M K)).prodMk
        (aemeasurable_whitenRegressor M K)) N
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  have hn_pos : ∀ᶠ N in atTop, 0 < (M.n N : ℝ) :=
    (M.hn_tendsto.eventually_gt_atTop 0).mono fun _ h ↦ Nat.cast_pos.mpr h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_measureReal_not_posDef_gram A)
  filter_upwards [hn_pos] with N hN
  have hpre : P_inf.real {ω : ∀ N, M.Ω N |
      ε ≤ ‖((WithLp.toLp 2 (M.psiEps N (ω N)), M.whitenRegressor N (ω N)) -
        (WithLp.toLp 2 (M.psiEps N (ω N)),
          CFC.sqrt ((1 / (M.n N : ℝ)) • ((M.Z N (ω N))ᵀ * M.Z N (ω N))) * M.Pi0 *
            (CFC.sqrt (M.hatTildeOmegaVX N (ω N)))⁻¹ +
          (M.psiVX N (ω N) - Matrix.vecMulVec (M.psiEps N (ω N)) (M.hatGamma N (ω N))) *
            (CFC.sqrt (M.hatTildeOmegaVX N (ω N)))⁻¹)) - 0‖} ≤
      P_inf.real {ω : ∀ N, M.Ω N | ¬ ((M.Z N (ω N))ᵀ * M.Z N (ω N)).PosDef} := by
    refine measureReal_mono fun ω hω hZ ↦ ?_
    change _ ≤ ‖_‖ at hω
    rw [whitenRegressor_eq_of_posDef M hN hZ, sub_self, sub_zero, norm_zero] at hω
    exact not_le_of_gt hε hω
  have heq_p : P_inf.real {ω : ∀ N, M.Ω N | ¬ ((M.Z N (ω N))ᵀ * M.Z N (ω N)).PosDef} =
      (M.P N).real {x | ¬ ((M.Z N x)ᵀ * M.Z N x).PosDef} := by
    simp only [Measure.real]; congr 1
    exact (measurePreserving_eval_infinitePi M.P N).measure_preimage
      (nullMeasurableSet_not_posDef_gram M N)
  exact hpre.trans_eq heq_p

end

end Papers.arxiv_2509_04144
