module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Sasfi, Ivan Markovsky, Alberto
   Padoan, Florian Dörfler, "Gaussian behaviors: representations and data-driven control",
   arXiv:2504.15838 (v2), https://arxiv.org/abs/2504.15838, DOI:
   https://doi.org/10.1109/CDC57313.2025.11312426. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15838.Defs
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Independence

import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# System Representations for Gaussian Behaviors

This module formalizes the system-theoretic representation results of Section III of
András Sasfi, Ivan Markovsky, Alberto Padoan, and Florian Dörfler, *"Gaussian behaviors:
representations and data-driven control"* (`arXiv:2504.15838v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_15838.multivariateGaussian_map_affine`: Affine pushforward identity
  `(𝒩(μ, S)).map (fun x ↦ c + A x) = 𝒩(c + A μ, A S Aᵀ)`.
- `Papers.arxiv_2504_15838.predictiveMean_zero_cov`,
  `Papers.arxiv_2504_15838.predictiveCov_zero_cov`, and
  `Papers.arxiv_2504_15838.conditional_gaussian_joint_law`: Deterministic free-variable
  specialization and reconstruction of the joint Gaussian law from independent free and
  conditional predictive components.
- `Papers.arxiv_2504_15838.deterministic_behavior_law` and
  `Papers.arxiv_2504_15838.singular_linear_behavior_support`: Dirac-measure specialization
  for zero covariance and affine/linear support confinement for singular factorized
  covariances `S = B S_z Bᵀ`.
- `Papers.arxiv_2504_15838.observabilityMatrix`,
  `Papers.arxiv_2504_15838.toeplitzResponseMatrix`,
  `Papers.arxiv_2504_15838.stochastic_ss_output_eq`,
  `Papers.arxiv_2504_15838.prop_ss_stochastic_equivalence`, and
  `Papers.arxiv_2504_15838.lyapunov_steady_state_cov`: Finite-horizon observability and
  block-Toeplitz operators, unrolled stochastic LTI output representation, Proposition 1
  equivalence with finite-length Gaussian behaviors, and steady-state Lyapunov covariance
  invariance.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2504_15838

section AffinePushforward

/-- Affine pushforward of a multivariate Gaussian distribution: pushing `𝒩(μ, S)` along
`x ↦ c + A x` yields `𝒩(c + A μ, A S Aᵀ)`. -/
theorem multivariateGaussian_map_affine
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (c : EuclideanSpace ℝ κ) (A : Matrix κ ι ℝ) :
    (multivariateGaussian μ S).map (fun x ↦ c + A.toEuclideanLin x) =
      multivariateGaussian (c + A.toEuclideanLin μ) (A * S * Aᵀ) := by
  simpa only [add_comm c] using
    TauCeti.Probability.map_affine_multivariateGaussian μ hS A c

/-- Linear pushforward of a multivariate Gaussian distribution: pushing `𝒩(μ, S)` along
`x ↦ A x` yields `𝒩(A μ, A S Aᵀ)`. -/
private lemma multivariateGaussian_map_linear
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (A : Matrix κ ι ℝ) :
    (multivariateGaussian μ S).map (fun x ↦ A.toEuclideanLin x) =
      multivariateGaussian (A.toEuclideanLin μ) (A * S * Aᵀ) := by
  simpa using multivariateGaussian_map_affine μ hS 0 A

/-- Matrix multiplication corresponds to composition of `toEuclideanLin`. -/
private lemma toEuclideanLin_mul_apply
    {m n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) (x : EuclideanSpace ℝ k) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

private lemma map_comp_of_aemeasurable {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure α} {f : α → β} {g : β → γ}
    (hg : Measurable g) (hf : AEMeasurable f μ) :
    μ.map (g ∘ f) = (μ.map f).map g := by
  rw [Measure.map_congr hf.ae_eq_mk,
    Measure.map_congr (hf.ae_eq_mk.fun_comp g),
    Measure.map_map hg hf.measurable_mk]

/-- Concatenating two independent multivariate Gaussian random vectors into a direct-sum
Euclidean space produces a joint multivariate Gaussian with block-diagonal covariance. -/
private lemma hasLaw_sumEquivProd_symm_of_indepFun
    {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    {μ_X : EuclideanSpace ℝ ι} {S_X : Matrix ι ι ℝ} (hSX : S_X.PosSemidef)
    {μ_Y : EuclideanSpace ℝ κ} {S_Y : Matrix κ κ ℝ} (hSY : S_Y.PosSemidef)
    (hX : HasLaw X (multivariateGaussian μ_X S_X) P)
    (hY : HasLaw Y (multivariateGaussian μ_Y S_Y) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ (EuclideanSpace.sumEquivProd).symm (X ω, Y ω))
      (multivariateGaussian ((EuclideanSpace.sumEquivProd).symm (μ_X, μ_Y))
        (Matrix.fromBlocks S_X 0 0 S_Y)) P := by
  let μ_joint := (EuclideanSpace.sumEquivProd).symm (μ_X, μ_Y)
  let S_joint := Matrix.fromBlocks S_X 0 0 S_Y
  have hS_joint : S_joint.PosSemidef :=
    Matrix.PosSemidef.fromBlocks_diagonal_iff.mpr ⟨hSX, hSY⟩
  have hind_joint :
      IndepFun (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd x).1)
        (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd x).2)
        (multivariateGaussian μ_joint S_joint) := by
    rw [TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff μ_joint hS_joint]
    ext i j
    simp [S_joint]
  have hfst_law :
      (multivariateGaussian μ_joint S_joint).map
        (fun x ↦ (EuclideanSpace.sumEquivProd x).1) = multivariateGaussian μ_X S_X := by
    have hcomp := TauCeti.Probability.map_comp_multivariateGaussian μ_joint hS_joint
      (Sum.inl : ι → ι ⊕ κ)
    change (multivariateGaussian μ_joint S_joint).map
      (fun x ↦ WithLp.toLp 2 fun k ↦ x.ofLp (Sum.inl k)) = multivariateGaussian μ_X S_X
    rw [hcomp]
    congr 1
  have hsnd_law :
      (multivariateGaussian μ_joint S_joint).map
        (fun x ↦ (EuclideanSpace.sumEquivProd x).2) = multivariateGaussian μ_Y S_Y := by
    have hcomp := TauCeti.Probability.map_comp_multivariateGaussian μ_joint hS_joint
      (Sum.inr : κ → ι ⊕ κ)
    change (multivariateGaussian μ_joint S_joint).map
      (fun x ↦ WithLp.toLp 2 fun k ↦ x.ofLp (Sum.inr k)) = multivariateGaussian μ_Y S_Y
    rw [hcomp]
    congr 1
  have hprod_joint :
      (multivariateGaussian μ_joint S_joint).map (fun x ↦ EuclideanSpace.sumEquivProd x) =
        (multivariateGaussian μ_X S_X).prod (multivariateGaussian μ_Y S_Y) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)] at hind_joint
    rw [hind_joint, hfst_law, hsnd_law]
  have hprod_P :
      P.map (fun ω ↦ (X ω, Y ω)) =
        (multivariateGaussian μ_X S_X).prod (multivariateGaussian μ_Y S_Y) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable] at hXY
    rw [hXY, hX.map_eq, hY.map_eq]
  refine ⟨by fun_prop, ?_⟩
  have hmap_P :
      P.map (fun ω ↦ (EuclideanSpace.sumEquivProd).symm (X ω, Y ω)) =
        (P.map (fun ω ↦ (X ω, Y ω))).map (EuclideanSpace.sumEquivProd).symm :=
    map_comp_of_aemeasurable (by fun_prop) (hX.aemeasurable.prodMk hY.aemeasurable)
  have hcomp_id :
      ((EuclideanSpace.sumEquivProd).symm ∘ EuclideanSpace.sumEquivProd :
        EuclideanSpace ℝ (ι ⊕ κ) → EuclideanSpace ℝ (ι ⊕ κ)) = id :=
    funext fun x ↦ EuclideanSpace.sumEquivProd.symm_apply_apply x
  have hmap_J :
      ((multivariateGaussian μ_joint S_joint).map (fun x ↦ EuclideanSpace.sumEquivProd x)).map
        (EuclideanSpace.sumEquivProd).symm = multivariateGaussian μ_joint S_joint := by
    rw [Measure.map_map (by fun_prop) (by fun_prop), hcomp_id, Measure.map_id]
  rw [hmap_P, hprod_P, ← hprod_joint, hmap_J]

end AffinePushforward

section PredictionAndSupport

/-- When the free-variable covariance vanishes (`S_ff = 0`), the predictive mean collapses to
the prior dependent mean `μ_dep`. -/
theorem predictiveMean_zero_cov
    {ι_free ι_dep : Type*} [Fintype ι_free] [DecidableEq ι_free]
    (μ_free : EuclideanSpace ℝ ι_free) (μ_dep : EuclideanSpace ℝ ι_dep)
    {S_ff : Matrix ι_free ι_free ℝ} (hS_ff : S_ff = 0)
    (S_df : Matrix ι_dep ι_free ℝ) (w_free : EuclideanSpace ℝ ι_free) :
    predictiveMean μ_free μ_dep S_ff S_df w_free = μ_dep := by
  subst hS_ff
  simp [predictiveMean_def, Matrix.pinv_zero]

/-- When the free-variable covariance vanishes (`S_ff = 0`), the predictive covariance
collapses to the prior dependent covariance `S_dd`. -/
theorem predictiveCov_zero_cov
    {ι_free ι_dep : Type*} [Fintype ι_free]
    {S_ff : Matrix ι_free ι_free ℝ} (hS_ff : S_ff = 0)
    (S_df : Matrix ι_dep ι_free ℝ) (S_dd : Matrix ι_dep ι_dep ℝ) :
    predictiveCov S_ff S_df S_dd = S_dd := by
  subst hS_ff
  simp [predictiveCov_def, Matrix.pinv_zero]

/-- Reconstructing a joint Gaussian behavior from independent free variables
`W_free ~ 𝒩(μ_free, S_ff)` and predictive residuals `Z ~ 𝒩(0, S_pred)` via
`W_dep = predictiveMean μ_free μ_dep S_ff S_df W_free + Z` recovers the exact joint law
`𝒩([μ_free; μ_dep], S)`. -/
theorem conditional_gaussian_joint_law
    {Ω ι_free ι_dep : Type*} [MeasurableSpace Ω]
    [Fintype ι_free] [DecidableEq ι_free] [Fintype ι_dep] [DecidableEq ι_dep]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ_free : EuclideanSpace ℝ ι_free} {μ_dep : EuclideanSpace ℝ ι_dep}
    {S_ff : Matrix ι_free ι_free ℝ} {S_df : Matrix ι_dep ι_free ℝ}
    {S_dd : Matrix ι_dep ι_dep ℝ}
    (hS : (Matrix.fromBlocks S_ff S_dfᵀ S_df S_dd).PosSemidef)
    {W_free : Ω → EuclideanSpace ℝ ι_free} {Z : Ω → EuclideanSpace ℝ ι_dep}
    (hW : HasLaw W_free (multivariateGaussian μ_free S_ff) P)
    (hZ : HasLaw Z (multivariateGaussian 0 (predictiveCov S_ff S_df S_dd)) P)
    (hWZ : IndepFun W_free Z P) :
    HasLaw
      (fun ω ↦ (EuclideanSpace.sumEquivProd).symm
        (W_free ω, predictiveMean μ_free μ_dep S_ff S_df (W_free ω) + Z ω))
      (multivariateGaussian ((EuclideanSpace.sumEquivProd).symm (μ_free, μ_dep))
        (Matrix.fromBlocks S_ff S_dfᵀ S_df S_dd)) P := by
  have hS_ff : S_ff.PosSemidef :=
    ((Matrix.posSemidef_fromBlocks_transpose_iff_pinv₁₁ S_ff S_dfᵀ S_dd).mp hS).1
  have hS_pred : (predictiveCov S_ff S_df S_dd).PosSemidef :=
    predictiveCov_posSemidef_of_fromBlocks hS
  have hbase := hasLaw_sumEquivProd_symm_of_indepFun hS_ff hS_pred hW hZ hWZ
  let K : Matrix ι_dep ι_free ℝ := S_df * S_ff.pinv
  let L : Matrix (ι_free ⊕ ι_dep) (ι_free ⊕ ι_dep) ℝ :=
    Matrix.fromBlocks 1 0 K 1
  let c : EuclideanSpace ℝ (ι_free ⊕ ι_dep) :=
    (EuclideanSpace.sumEquivProd).symm (0, μ_dep - K.toEuclideanLin μ_free)
  have haffine_apply (w_free : EuclideanSpace ℝ ι_free) (z : EuclideanSpace ℝ ι_dep) :
      c + L.toEuclideanLin ((EuclideanSpace.sumEquivProd).symm (w_free, z)) =
        (EuclideanSpace.sumEquivProd).symm
          (w_free, predictiveMean μ_free μ_dep S_ff S_df w_free + z) := by
    ext idx
    cases idx with
    | inl i =>
      simp [c, L, EuclideanSpace.sumEquivProd, Matrix.toEuclideanLin, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    | inr j =>
      have h1 : ((S_df * S_ff.pinv) *ᵥ (w_free - μ_free).ofLp) j =
          ((S_df * S_ff.pinv) *ᵥ w_free.ofLp) j - ((S_df * S_ff.pinv) *ᵥ μ_free.ofLp) j := by
        change ((S_df * S_ff.pinv) *ᵥ (w_free.ofLp - μ_free.ofLp)) j = _
        rw [Matrix.mulVec_sub, Pi.sub_apply]
      simp only [c, L, predictiveMean_def, ContinuousLinearEquiv.symm_trans_apply,
        WithLp.prodContinuousLinearEquiv_symm_apply,
        LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv, PiLp.add_apply, PiLp.sub_apply,
        ofLp_toLpLin, toLin'_apply, PiLp.sumPiLpEquivProdLpPiLp_symm_apply_ofLp,
        WithLp.toLp_snd, Matrix.fromBlocks_mulVec, Sum.elim_inr, Matrix.one_mulVec]
      dsimp only [K]
      change μ_dep.ofLp j - ((S_df * S_ff.pinv) *ᵥ μ_free.ofLp) j +
          ((S_df * S_ff.pinv) *ᵥ w_free.ofLp + z.ofLp) j =
        μ_dep.ofLp j + ((S_df * S_ff.pinv) *ᵥ (w_free - μ_free).ofLp) j + z.ofLp j
      rw [Pi.add_apply, h1]
      ring
  have hmean_eq :
      c + L.toEuclideanLin ((EuclideanSpace.sumEquivProd).symm (μ_free, 0)) =
        (EuclideanSpace.sumEquivProd).symm (μ_free, μ_dep) := by
    rw [haffine_apply]
    simp [predictiveMean_def]
  have hS_ff_symm : S_ffᵀ = S_ff :=
    Matrix.isHermitian_iff_isSymm.mp hS_ff.isHermitian
  have hS_ff_pinv_symm : S_ff.pinvᵀ = S_ff.pinv :=
    Matrix.isHermitian_iff_isSymm.mp hS_ff.pinv.isHermitian
  have hKS : K * S_ff = S_df := by
    simpa [K] using Matrix.PosSemidef.transpose_mul_pinv_mul_eq_of_fromBlocks hS
  have hSKT : S_ff * Kᵀ = S_dfᵀ := by
    calc
      S_ff * Kᵀ = (K * S_ffᵀ)ᵀ := by simp [Matrix.transpose_mul]
      _ = (K * S_ff)ᵀ := by rw [hS_ff_symm]
      _ = S_dfᵀ := by rw [hKS]
  have hcov_eq :
      L * Matrix.fromBlocks S_ff 0 0 (predictiveCov S_ff S_df S_dd) * Lᵀ =
        Matrix.fromBlocks S_ff S_dfᵀ S_df S_dd := by
    have hLT : Lᵀ = Matrix.fromBlocks 1 Kᵀ 0 1 := by
      simp [L, Matrix.fromBlocks_transpose]
    rw [hLT, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add]
    have h22 : S_df * Kᵀ + predictiveCov S_ff S_df S_dd = S_dd := by
      calc
        S_df * Kᵀ + predictiveCov S_ff S_df S_dd
            = S_df * (S_df * S_ff.pinv)ᵀ + (S_dd - S_df * S_ff.pinv * S_dfᵀ) := by
              rw [predictiveCov_def]
        _ = S_df * (S_ff.pinvᵀ * S_dfᵀ) + (S_dd - S_df * S_ff.pinv * S_dfᵀ) := by
              rw [Matrix.transpose_mul]
        _ = S_df * S_ff.pinv * S_dfᵀ + (S_dd - S_df * S_ff.pinv * S_dfᵀ) := by
              rw [← Matrix.mul_assoc, hS_ff_pinv_symm]
        _ = S_dd := add_sub_cancel _ _
    rw [hSKT, hKS, h22]
  have hS_base :
      (Matrix.fromBlocks S_ff 0 0 (predictiveCov S_ff S_df S_dd)).PosSemidef :=
    Matrix.PosSemidef.fromBlocks_diagonal_iff.mpr ⟨hS_ff, hS_pred⟩
  have hmap := multivariateGaussian_map_affine
    ((EuclideanSpace.sumEquivProd).symm (μ_free, 0)) hS_base c L
  rw [hmean_eq, hcov_eq] at hmap
  have hcL_meas : Measurable (fun y ↦ c + L.toEuclideanLin y) := by fun_prop
  have hw_eq :
      (fun ω ↦ (EuclideanSpace.sumEquivProd).symm
        (W_free ω, predictiveMean μ_free μ_dep S_ff S_df (W_free ω) + Z ω)) =
      (fun y ↦ c + L.toEuclideanLin y) ∘
        (fun ω ↦ (EuclideanSpace.sumEquivProd).symm (W_free ω, Z ω)) := by
    funext ω
    exact (haffine_apply (W_free ω) (Z ω)).symm
  refine ⟨by rw [hw_eq]; exact hcL_meas.comp_aemeasurable hbase.aemeasurable, ?_⟩
  rw [hw_eq, map_comp_of_aemeasurable hcL_meas hbase.aemeasurable, hbase.map_eq, hmap]

/-- A deterministic Gaussian behavior (`cov = 0`) induces the Dirac point mass `δ_μ`. -/
@[simp]
theorem deterministic_behavior_law
    {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : EuclideanSpace ℝ ι) :
    (GaussianBehavior.mk μ 0 Matrix.PosSemidef.zero).law = Measure.dirac μ := by
  rw [GaussianBehavior.law_def]
  exact TauCeti.Probability.multivariateGaussian_zero_right μ

/-- When a Gaussian behavior has factorized covariance `gb.cov = B * S_z * Bᵀ`, the support of
`gb.law` is contained in the affine subspace `gb.mean + im(B)`. -/
theorem singular_linear_behavior_support
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (gb : GaussianBehavior ι) (B : Matrix ι κ ℝ) (S_z : Matrix κ κ ℝ)
    (hcov : gb.cov = B * S_z * Bᵀ) :
    gb.law.support ⊆
      (AffineSubspace.mk' gb.mean (LinearMap.range B.toEuclideanLin) :
        Set (EuclideanSpace ℝ ι)) := by
  rw [GaussianBehavior.law_def,
    TauCeti.Probability.support_multivariateGaussian gb.cov_posSemidef gb.mean]
  intro x hx
  rw [SetLike.mem_coe, AffineSubspace.mem_mk'] at hx ⊢
  rcases hx with ⟨v, hv⟩
  rw [hcov] at hv
  refine ⟨(S_z * Bᵀ).toEuclideanLin v, ?_⟩
  calc
    B.toEuclideanLin ((S_z * Bᵀ).toEuclideanLin v)
        = (B * (S_z * Bᵀ)).toEuclideanLin v :=
          (toEuclideanLin_mul_apply B (S_z * Bᵀ) v).symm
    _ = (B * S_z * Bᵀ).toEuclideanLin v := by
          rw [Matrix.mul_assoc]
    _ = x -ᵥ gb.mean := hv

/-- When `gb.cov = B * S_z * Bᵀ` and `gb.mean ∈ im(B)`, the support of `gb.law` lies inside the
linear subspace `im(B)`. -/
theorem singular_linear_behavior_support_subspace
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (gb : GaussianBehavior ι) (B : Matrix ι κ ℝ) (S_z : Matrix κ κ ℝ)
    (hcov : gb.cov = B * S_z * Bᵀ) (hmean : gb.mean ∈ LinearMap.range B.toEuclideanLin) :
    gb.law.support ⊆ (LinearMap.range B.toEuclideanLin : Set (EuclideanSpace ℝ ι)) := by
  intro x hx
  have haff := singular_linear_behavior_support gb B S_z hcov hx
  rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at haff
  have hadd := Submodule.add_mem (LinearMap.range B.toEuclideanLin) haff hmean
  simpa using hadd

end PredictionAndSupport

section StochasticLTI

/-- Stack a length-`L` sequence of vectors `v : Fin L → EuclideanSpace ℝ (Fin d)` into a single
vector `[v 0; v 1; ...; v (L - 1)] ∈ EuclideanSpace ℝ (Fin L × Fin d)`. -/
@[expose] noncomputable def stackTraj {L d : ℕ}
    (v : Fin L → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin L × Fin d) :=
  WithLp.toLp 2 fun ki ↦ v ki.1 ki.2

/-- Definitional unfolding of `stackTraj`. -/
theorem stackTraj_def {L d : ℕ} (v : Fin L → EuclideanSpace ℝ (Fin d)) :
    stackTraj v = WithLp.toLp 2 fun ki ↦ v ki.1 ki.2 := rfl

/-- Coordinate evaluation of `stackTraj`. -/
@[simp]
theorem stackTraj_apply {L d : ℕ} (v : Fin L → EuclideanSpace ℝ (Fin d))
    (k : Fin L) (i : Fin d) :
    stackTraj v (k, i) = v k i := rfl

/-- Measurability of `stackTraj`. -/
theorem measurable_stackTraj {L d : ℕ} :
    Measurable (stackTraj (L := L) (d := d)) := by
  unfold stackTraj
  fun_prop

/-- Finite-horizon observability matrix
`𝒪_L = [C; C A; ...; C A^(L - 1)] : Matrix (Fin L × Fin p) (Fin n) ℝ` (`main.tex:175`). -/
@[expose] def observabilityMatrix (L n p : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin L × Fin p) (Fin n) ℝ :=
  Matrix.of fun (k, i) j ↦ (C * A ^ k.val) i j

/-- Definitional unfolding of `observabilityMatrix`. -/
theorem observabilityMatrix_def (L n p : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    observabilityMatrix L n p A C = Matrix.of fun (k, i) j ↦ (C * A ^ k.val) i j := rfl

/-- Block entry of `observabilityMatrix`. -/
@[simp]
theorem observabilityMatrix_apply (L n p : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (k : Fin L) (i : Fin p) (j : Fin n) :
    observabilityMatrix L n p A C (k, i) j = (C * A ^ k.val) i j := rfl

/-- Lower-triangular block-Toeplitz impulse-response matrix `𝒯_L` (`main.tex:177–184`), with
`(k, j)` block equal to `C A^(k - 1 - j) B` for `j < k`, `D` for `j = k`, and `0` for
`k < j`. -/
@[expose] def toeplitzResponseMatrix (L n m p : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) :
    Matrix (Fin L × Fin p) (Fin L × Fin m) ℝ :=
  Matrix.of fun (k, i_p) (j, i_m) ↦
    if j.val < k.val then (C * A ^ (k.val - 1 - j.val) * B) i_p i_m
    else if j = k then D i_p i_m
    else 0

/-- Definitional unfolding of `toeplitzResponseMatrix`. -/
theorem toeplitzResponseMatrix_def (L n m p : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) :
    toeplitzResponseMatrix L n m p A B C D =
      Matrix.of fun (k, i_p) (j, i_m) ↦
        if j.val < k.val then (C * A ^ (k.val - 1 - j.val) * B) i_p i_m
        else if j = k then D i_p i_m
        else 0 := rfl

/-- Block entry of `toeplitzResponseMatrix`. -/
@[simp]
theorem toeplitzResponseMatrix_apply (L n m p : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (k : Fin L) (i_p : Fin p) (j : Fin L) (i_m : Fin m) :
    toeplitzResponseMatrix L n m p A B C D (k, i_p) (j, i_m) =
      if j.val < k.val then (C * A ^ (k.val - 1 - j.val) * B) i_p i_m
      else if j = k then D i_p i_m
      else 0 := rfl

/-- Unrolled state trajectory at step `t : Fin (L + 1)` along the linear state recurrence
`x (k + 1) = A x k + B u k + ξ k`. -/
private lemma state_unroll {L n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin (L + 1) → EuclideanSpace ℝ (Fin n))
    (u : Fin L → EuclideanSpace ℝ (Fin m))
    (ξ : Fin L → EuclideanSpace ℝ (Fin n))
    (hstate : ∀ k : Fin L,
      x k.succ = A.toEuclideanLin (x k.castSucc) + B.toEuclideanLin (u k) + ξ k)
    (t : Fin (L + 1)) :
    x t =
      (A ^ t.val).toEuclideanLin (x 0) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val < t.val),
          (A ^ (t.val - 1 - j.val) * B).toEuclideanLin (u j)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val < t.val),
          (A ^ (t.val - 1 - j.val)).toEuclideanLin (ξ j)) := by
  rcases t with ⟨t, ht⟩
  induction t with
  | zero =>
    have hzero : (⟨0, ht⟩ : Fin (L + 1)) = 0 := rfl
    rw [hzero]
    simp [Matrix.toEuclideanLin]
  | succ t ih =>
    have htL : t < L := Nat.lt_of_succ_lt_succ ht
    let k : Fin L := ⟨t, htL⟩
    have hsucc : (⟨t + 1, ht⟩ : Fin (L + 1)) = k.succ := rfl
    rw [hsucc, hstate k,
      show x k.castSucc = x ⟨t, Nat.lt_succ_of_lt htL⟩ from rfl,
      ih (Nat.lt_succ_of_lt htL)]
    have hfilter :
        Finset.univ.filter (fun j : Fin L ↦ j.val < t + 1) =
          insert k (Finset.univ.filter (fun j : Fin L ↦ j.val < t)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k,
        Fin.ext_iff]
      omega
    have hk_not_mem : k ∉ Finset.univ.filter (fun j : Fin L ↦ j.val < t) := by
      simp [k]
    simp only [Fin.val_succ]
    rw [hfilter, Finset.sum_insert hk_not_mem, Finset.sum_insert hk_not_mem]
    simp only [map_add, map_sum]
    have hA0 : A.toEuclideanLin ((A ^ t).toEuclideanLin (x 0)) =
        (A ^ (t + 1)).toEuclideanLin (x 0) := by
      rw [← toEuclideanLin_mul_apply, ← pow_succ']
    have hAu :
        ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val < t),
          A.toEuclideanLin ((A ^ (t - 1 - j.val) * B).toEuclideanLin (u j)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val < t),
          (A ^ (t + 1 - 1 - j.val) * B).toEuclideanLin (u j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjt : j.val < t := (Finset.mem_filter.mp hj).2
      rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, ← pow_succ']
      have hexp : t - 1 - j.val + 1 = k.succ.val - 1 - j.val := by
        dsimp only [k]
        simp only [Fin.val_succ]
        omega
      exact congrArg (fun m ↦ (A ^ m * B).toEuclideanLin (u j)) hexp
    have hAξ :
        ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val < t),
          A.toEuclideanLin ((A ^ (t - 1 - j.val)).toEuclideanLin (ξ j)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val < t),
          (A ^ (t + 1 - 1 - j.val)).toEuclideanLin (ξ j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjt : j.val < t := (Finset.mem_filter.mp hj).2
      rw [← toEuclideanLin_mul_apply, ← pow_succ']
      have hexp : t - 1 - j.val + 1 = k.succ.val - 1 - j.val := by
        dsimp only [k]
        simp only [Fin.val_succ]
        omega
      exact congrArg (fun m ↦ (A ^ m).toEuclideanLin (ξ j)) hexp
    have hk_exp : t + 1 - 1 - k.val = 0 := by
      simp [k]
    rw [hA0, hAu, hAξ, hk_exp, pow_zero, Matrix.one_mul]
    have hone_ξ : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (ξ k) = ξ k := by
      ext i
      simp [Matrix.toEuclideanLin]
    rw [hone_ξ]
    abel

/-- Finite-horizon linear output equation (`\label{eq:stochastic_ss_linear}`, `main.tex:170`):
`y = 𝒪_L x_0 + 𝒯_L^u u + 𝒯_L^ξ ξ + η`. -/
theorem stochastic_ss_output_eq {L n m p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (x : Fin (L + 1) → EuclideanSpace ℝ (Fin n))
    (u : Fin L → EuclideanSpace ℝ (Fin m))
    (ξ : Fin L → EuclideanSpace ℝ (Fin n))
    (η : Fin L → EuclideanSpace ℝ (Fin p))
    (y : Fin L → EuclideanSpace ℝ (Fin p))
    (hstate : ∀ k : Fin L,
      x k.succ = A.toEuclideanLin (x k.castSucc) + B.toEuclideanLin (u k) + ξ k)
    (hout : ∀ k : Fin L,
      y k = C.toEuclideanLin (x k.castSucc) + D.toEuclideanLin (u k) + η k) :
    stackTraj y =
      (observabilityMatrix L n p A C).toEuclideanLin (x 0) +
        (toeplitzResponseMatrix L n m p A B C D).toEuclideanLin (stackTraj u) +
        (toeplitzResponseMatrix L n n p A 1 C 0).toEuclideanLin (stackTraj ξ) +
        stackTraj η := by
  ext ⟨k, i⟩
  rw [stackTraj_apply, hout k, state_unroll A B x u ξ hstate k.castSucc]
  simp only [PiLp.add_apply, map_add, map_sum, Fin.val_castSucc, ← toEuclideanLin_mul_apply]
  have hobs :
      ((C * A ^ k.val).toEuclideanLin (x 0)) i =
        ((observabilityMatrix L n p A C).toEuclideanLin (x 0)) (k, i) := by
    change ∑ j, (C * A ^ k.val) i j * (x 0).ofLp j =
      ∑ j, observabilityMatrix L n p A C (k, i) j * (x 0).ofLp j
    simp only [observabilityMatrix_apply]
  have htu :
      (∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val < k.val),
        ((C * A ^ (k.val - 1 - j.val) * B).toEuclideanLin (u j)) i) +
      (D.toEuclideanLin (u k)) i =
      ((toeplitzResponseMatrix L n m p A B C D).toEuclideanLin (stackTraj u)) (k, i) := by
    change (∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val < k.val),
        ∑ i_m : Fin m, (C * A ^ (k.val - 1 - j.val) * B) i i_m * u j i_m) +
      (∑ i_m : Fin m, D i i_m * u k i_m) =
      ∑ ji : Fin L × Fin m,
        toeplitzResponseMatrix L n m p A B C D (k, i) ji * stackTraj u ji
    rw [Fintype.sum_prod_type]
    have hsplit :
        (∑ j : Fin L, ∑ i_m : Fin m,
          toeplitzResponseMatrix L n m p A B C D (k, i) (j, i_m) * stackTraj u (j, i_m)) =
        (∑ j : Fin L,
          if j.val < k.val then ∑ i_m : Fin m, (C * A ^ (k.val - 1 - j.val) * B) i i_m * u j i_m
          else if j = k then ∑ i_m : Fin m, D i i_m * u j i_m
          else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [toeplitzResponseMatrix_apply, stackTraj_apply]
      split_ifs <;> simp
    rw [hsplit, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin L ↦ j.val < k.val)]
    have hlt_part :
        (∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val < k.val),
          if j.val < k.val then ∑ i_m : Fin m, (C * A ^ (k.val - 1 - j.val) * B) i i_m * u j i_m
          else if j = k then ∑ i_m : Fin m, D i i_m * u j i_m
          else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val < k.val),
          ∑ i_m : Fin m, (C * A ^ (k.val - 1 - j.val) * B) i i_m * u j i_m :=
      Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
    have hge_part :
        (∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ ¬ j.val < k.val),
          if j.val < k.val then ∑ i_m : Fin m, (C * A ^ (k.val - 1 - j.val) * B) i i_m * u j i_m
          else if j = k then ∑ i_m : Fin m, D i i_m * u j i_m
          else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ ¬ j.val < k.val),
          if j = k then ∑ i_m : Fin m, D i i_m * u j i_m else 0 :=
      Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
    rw [hlt_part, hge_part]
    congr 1
    symm
    refine (Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (fun hk_not ↦ ?_)).trans (by simp)
    exfalso
    exact hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k, Nat.lt_irrefl k.val⟩)
  have htξ :
      (∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val < k.val),
        ((C * A ^ (k.val - 1 - j.val)).toEuclideanLin (ξ j)) i) =
      ((toeplitzResponseMatrix L n n p A 1 C 0).toEuclideanLin (stackTraj ξ)) (k, i) := by
    change (∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val < k.val),
        ∑ i_n : Fin n, (C * A ^ (k.val - 1 - j.val)) i i_n * ξ j i_n) =
      ∑ ji : Fin L × Fin n,
        toeplitzResponseMatrix L n n p A 1 C 0 (k, i) ji * stackTraj ξ ji
    rw [Fintype.sum_prod_type]
    have hsplit :
        (∑ j : Fin L, ∑ i_n : Fin n,
          toeplitzResponseMatrix L n n p A 1 C 0 (k, i) (j, i_n) * stackTraj ξ (j, i_n)) =
        (∑ j : Fin L,
          if j.val < k.val then ∑ i_n : Fin n, (C * A ^ (k.val - 1 - j.val)) i i_n * ξ j i_n
          else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [toeplitzResponseMatrix_apply, stackTraj_apply, Matrix.mul_one, Matrix.zero_apply]
      split_ifs <;> simp
    rw [hsplit, ← Finset.sum_filter]
  have hsum_ofLp : ∀ (s : Finset (Fin L)) (f : Fin L → EuclideanSpace ℝ (Fin p)),
      (∑ x ∈ s, f x).ofLp i = ∑ x ∈ s, (f x).ofLp i := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih => simp
  rw [hobs, ← htu, ← htξ, stackTraj_apply, hsum_ofLp, hsum_ofLp]
  simp only [Matrix.mul_assoc]
  abel

/-- Proposition 1 (`\label{prop:SS_stochastic_equivalence}`, `main.tex:317–336`):
For a stochastic LTI state-space model driven by independent Gaussian initial state
`x_0 ~ 𝒩(μ_x, S_x)`, input trajectory `u ~ 𝒩(μ_u, S_u)`, process noise `ξ ~ 𝒩(0, S_ξ)`, and
measurement noise `η ~ 𝒩(0, S_η)`, the stacked input-output trajectory `w = [u; y]` has
multivariate Gaussian law `𝒩(μ_w, S_w)` with exact block mean and block covariance. -/
theorem prop_ss_stochastic_equivalence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L n m p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (x : Ω → Fin (L + 1) → EuclideanSpace ℝ (Fin n))
    (u : Ω → Fin L → EuclideanSpace ℝ (Fin m))
    (ξ : Ω → Fin L → EuclideanSpace ℝ (Fin n))
    (η : Ω → Fin L → EuclideanSpace ℝ (Fin p))
    (y : Ω → Fin L → EuclideanSpace ℝ (Fin p))
    (hstate : ∀ ω (k : Fin L),
      x ω k.succ = A.toEuclideanLin (x ω k.castSucc) + B.toEuclideanLin (u ω k) + ξ ω k)
    (hout : ∀ ω (k : Fin L),
      y ω k = C.toEuclideanLin (x ω k.castSucc) + D.toEuclideanLin (u ω k) + η ω k)
    {μ_x : EuclideanSpace ℝ (Fin n)} {S_x : Matrix (Fin n) (Fin n) ℝ}
    (hSx : S_x.PosSemidef)
    {μ_u : EuclideanSpace ℝ (Fin L × Fin m)}
    {S_u : Matrix (Fin L × Fin m) (Fin L × Fin m) ℝ}
    (hSu : S_u.PosSemidef)
    {S_ξ : Matrix (Fin L × Fin n) (Fin L × Fin n) ℝ}
    (hSξ : S_ξ.PosSemidef)
    {S_η : Matrix (Fin L × Fin p) (Fin L × Fin p) ℝ}
    (hSη : S_η.PosSemidef)
    (hx₀ : HasLaw (fun ω ↦ x ω 0) (multivariateGaussian μ_x S_x) P)
    (hu : HasLaw (fun ω ↦ stackTraj (u ω)) (multivariateGaussian μ_u S_u) P)
    (hξ : HasLaw (fun ω ↦ stackTraj (ξ ω)) (multivariateGaussian 0 S_ξ) P)
    (hη : HasLaw (fun ω ↦ stackTraj (η ω)) (multivariateGaussian 0 S_η) P)
    (hind_xu : IndepFun (fun ω ↦ x ω 0) (fun ω ↦ stackTraj (u ω)) P)
    (hind_ξη : IndepFun (fun ω ↦ stackTraj (ξ ω)) (fun ω ↦ stackTraj (η ω)) P)
    (hind_xu_ξη : IndepFun
      (fun ω ↦ (x ω 0, stackTraj (u ω)))
      (fun ω ↦ (stackTraj (ξ ω), stackTraj (η ω))) P) :
    let 𝒪_L := observabilityMatrix L n p A C
    let 𝒯_u := toeplitzResponseMatrix L n m p A B C D
    let 𝒯_ξ := toeplitzResponseMatrix L n n p A 1 C 0
    HasLaw
      (fun ω ↦ (EuclideanSpace.sumEquivProd).symm (stackTraj (u ω), stackTraj (y ω)))
      (multivariateGaussian
        ((EuclideanSpace.sumEquivProd).symm
          (μ_u, 𝒪_L.toEuclideanLin μ_x + 𝒯_u.toEuclideanLin μ_u))
        (Matrix.fromBlocks
          S_u
          (S_u * 𝒯_uᵀ)
          (𝒯_u * S_u)
          (𝒪_L * S_x * 𝒪_Lᵀ + 𝒯_u * S_u * 𝒯_uᵀ + 𝒯_ξ * S_ξ * 𝒯_ξᵀ + S_η))) P := by
  dsimp only
  let 𝒪_L := observabilityMatrix L n p A C
  let 𝒯_u := toeplitzResponseMatrix L n m p A B C D
  let 𝒯_ξ := toeplitzResponseMatrix L n n p A 1 C 0
  let Z₁ : Ω → EuclideanSpace ℝ (Fin n ⊕ (Fin L × Fin m)) :=
    fun ω ↦ (EuclideanSpace.sumEquivProd).symm (x ω 0, stackTraj (u ω))
  let Z₂ : Ω → EuclideanSpace ℝ ((Fin L × Fin n) ⊕ (Fin L × Fin p)) :=
    fun ω ↦ (EuclideanSpace.sumEquivProd).symm (stackTraj (ξ ω), stackTraj (η ω))
  let Z : Ω → EuclideanSpace ℝ
      ((Fin n ⊕ (Fin L × Fin m)) ⊕ ((Fin L × Fin n) ⊕ (Fin L × Fin p))) :=
    fun ω ↦ (EuclideanSpace.sumEquivProd).symm (Z₁ ω, Z₂ ω)
  have hZ₁ :
      HasLaw Z₁
        (multivariateGaussian ((EuclideanSpace.sumEquivProd).symm (μ_x, μ_u))
          (Matrix.fromBlocks S_x 0 0 S_u)) P :=
    hasLaw_sumEquivProd_symm_of_indepFun hSx hSu hx₀ hu hind_xu
  have hZ₂ :
      HasLaw Z₂
        (multivariateGaussian ((EuclideanSpace.sumEquivProd).symm (0, 0))
          (Matrix.fromBlocks S_ξ 0 0 S_η)) P :=
    hasLaw_sumEquivProd_symm_of_indepFun hSξ hSη hξ hη hind_ξη
  have hind_Z : IndepFun Z₁ Z₂ P :=
    hind_xu_ξη.comp (by fun_prop) (by fun_prop)
  have hZ :
      HasLaw Z
        (multivariateGaussian
          ((EuclideanSpace.sumEquivProd).symm
            ((EuclideanSpace.sumEquivProd).symm (μ_x, μ_u),
             (EuclideanSpace.sumEquivProd).symm (0, 0)))
          (Matrix.fromBlocks
            (Matrix.fromBlocks S_x 0 0 S_u) 0 0 (Matrix.fromBlocks S_ξ 0 0 S_η))) P :=
    hasLaw_sumEquivProd_symm_of_indepFun
      (Matrix.PosSemidef.fromBlocks_diagonal_iff.mpr ⟨hSx, hSu⟩)
      (Matrix.PosSemidef.fromBlocks_diagonal_iff.mpr ⟨hSξ, hSη⟩)
      hZ₁ hZ₂ hind_Z
  let M₁ : Matrix ((Fin L × Fin m) ⊕ (Fin L × Fin p)) (Fin n ⊕ (Fin L × Fin m)) ℝ :=
    Matrix.fromBlocks 0 1 𝒪_L 𝒯_u
  let M₂ : Matrix ((Fin L × Fin m) ⊕ (Fin L × Fin p)) ((Fin L × Fin n) ⊕ (Fin L × Fin p)) ℝ :=
    Matrix.fromBlocks 0 0 𝒯_ξ 1
  let M : Matrix ((Fin L × Fin m) ⊕ (Fin L × Fin p))
      ((Fin n ⊕ (Fin L × Fin m)) ⊕ ((Fin L × Fin n) ⊕ (Fin L × Fin p))) ℝ :=
    Matrix.fromCols M₁ M₂
  have hM_apply
      (v_x : EuclideanSpace ℝ (Fin n))
      (v_u : EuclideanSpace ℝ (Fin L × Fin m))
      (v_ξ : EuclideanSpace ℝ (Fin L × Fin n))
      (v_η : EuclideanSpace ℝ (Fin L × Fin p)) :
      M.toEuclideanLin
        ((EuclideanSpace.sumEquivProd).symm
          ((EuclideanSpace.sumEquivProd).symm (v_x, v_u),
           (EuclideanSpace.sumEquivProd).symm (v_ξ, v_η))) =
      (EuclideanSpace.sumEquivProd).symm
        (v_u,
         𝒪_L.toEuclideanLin v_x + 𝒯_u.toEuclideanLin v_u + 𝒯_ξ.toEuclideanLin v_ξ + v_η) := by
    ext idx
    cases idx with
    | inl ku =>
      simp [M, M₁, M₂, EuclideanSpace.sumEquivProd, Matrix.toEuclideanLin, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    | inr ky =>
      simp [M, M₁, M₂, EuclideanSpace.sumEquivProd, Matrix.toEuclideanLin, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
      ring
  have hSz_psd :
      (Matrix.fromBlocks
        (Matrix.fromBlocks S_x 0 0 S_u) 0 0 (Matrix.fromBlocks S_ξ 0 0 S_η)).PosSemidef :=
    Matrix.PosSemidef.fromBlocks_diagonal_iff.mpr
      ⟨Matrix.PosSemidef.fromBlocks_diagonal_iff.mpr ⟨hSx, hSu⟩,
       Matrix.PosSemidef.fromBlocks_diagonal_iff.mpr ⟨hSξ, hSη⟩⟩
  have hmean_eq :
      M.toEuclideanLin
        ((EuclideanSpace.sumEquivProd).symm
          ((EuclideanSpace.sumEquivProd).symm (μ_x, μ_u),
           (EuclideanSpace.sumEquivProd).symm (0, 0))) =
      (EuclideanSpace.sumEquivProd).symm
        (μ_u, 𝒪_L.toEuclideanLin μ_x + 𝒯_u.toEuclideanLin μ_u) := by
    rw [hM_apply]
    simp
  have hcov_eq :
      M * Matrix.fromBlocks
        (Matrix.fromBlocks S_x 0 0 S_u) 0 0 (Matrix.fromBlocks S_ξ 0 0 S_η) * Mᵀ =
      Matrix.fromBlocks
        S_u
        (S_u * 𝒯_uᵀ)
        (𝒯_u * S_u)
        (𝒪_L * S_x * 𝒪_Lᵀ + 𝒯_u * S_u * 𝒯_uᵀ + 𝒯_ξ * S_ξ * 𝒯_ξᵀ + S_η) := by
    have hMT : Mᵀ = Matrix.fromRows M₁ᵀ M₂ᵀ := by
      simp [M, Matrix.transpose_fromCols]
    have hM1T : M₁ᵀ = Matrix.fromBlocks 0 𝒪_Lᵀ 1 𝒯_uᵀ := by
      simp [M₁, Matrix.fromBlocks_transpose]
    have hM2T : M₂ᵀ = Matrix.fromBlocks 0 𝒯_ξᵀ 0 1 := by
      simp [M₂, Matrix.fromBlocks_transpose]
    rw [hMT, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows, hM1T, hM2T]
    simp only [Matrix.mul_zero, add_zero, zero_add]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add]
    rw [Matrix.fromBlocks_add]
    simp only [add_zero, add_assoc]
  have hlin := multivariateGaussian_map_linear
    ((EuclideanSpace.sumEquivProd).symm
      ((EuclideanSpace.sumEquivProd).symm (μ_x, μ_u),
       (EuclideanSpace.sumEquivProd).symm (0, 0)))
    hSz_psd M
  rw [hmean_eq, hcov_eq] at hlin
  have hM_meas : Measurable (fun z ↦ M.toEuclideanLin z) := by fun_prop
  have hw_eq :
      (fun ω ↦ (EuclideanSpace.sumEquivProd).symm (stackTraj (u ω), stackTraj (y ω))) =
        (fun z ↦ M.toEuclideanLin z) ∘ Z := by
    funext ω
    dsimp only [Function.comp_apply, Z, Z₁, Z₂]
    rw [hM_apply, ← stochastic_ss_output_eq A B C D (x ω) (u ω) (ξ ω) (η ω) (y ω)
      (hstate ω) (hout ω)]
  refine ⟨by rw [hw_eq]; exact hM_meas.comp_aemeasurable hZ.aemeasurable, ?_⟩
  rw [hw_eq, map_comp_of_aemeasurable hM_meas hZ.aemeasurable, hZ.map_eq, hlin]

/-- Steady-state covariance invariance (`main.tex:350`): if `x_1 = A x_0 + B u_0 + ξ_0` with
independent Gaussians `x_0 ~ 𝒩(μ_x, S_x)`, `u_0 ~ 𝒩(μ_u, S_u)`, `ξ_0 ~ 𝒩(0, S_ξ)` satisfying
the discrete-time Lyapunov equation `S_x = A S_x Aᵀ + B S_u Bᵀ + S_ξ`, then `x_1` has
covariance matrix `S_x`. -/
theorem lyapunov_steady_state_cov {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin n))
    (u₀ : Ω → EuclideanSpace ℝ (Fin m))
    (ξ₀ : Ω → EuclideanSpace ℝ (Fin n))
    (hstep : ∀ ω, x₁ ω = A.toEuclideanLin (x₀ ω) + B.toEuclideanLin (u₀ ω) + ξ₀ ω)
    {μ_x : EuclideanSpace ℝ (Fin n)} {S_x : Matrix (Fin n) (Fin n) ℝ}
    (hSx : S_x.PosSemidef)
    {μ_u : EuclideanSpace ℝ (Fin m)} {S_u : Matrix (Fin m) (Fin m) ℝ}
    (hSu : S_u.PosSemidef)
    {S_ξ : Matrix (Fin n) (Fin n) ℝ} (hSξ : S_ξ.PosSemidef)
    (hx₀ : HasLaw x₀ (multivariateGaussian μ_x S_x) P)
    (hu₀ : HasLaw u₀ (multivariateGaussian μ_u S_u) P)
    (hξ₀ : HasLaw ξ₀ (multivariateGaussian 0 S_ξ) P)
    (hind_xu : IndepFun x₀ u₀ P)
    (hind_xu_ξ : IndepFun (fun ω ↦ (x₀ ω, u₀ ω)) ξ₀ P)
    (hlyap : S_x = A * S_x * Aᵀ + B * S_u * Bᵀ + S_ξ) :
    TauCeti.covMatrix (P.map x₁) = S_x := by
  let Z₁ : Ω → EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
    fun ω ↦ (EuclideanSpace.sumEquivProd).symm (x₀ ω, u₀ ω)
  let Z : Ω → EuclideanSpace ℝ ((Fin n ⊕ Fin m) ⊕ Fin n) :=
    fun ω ↦ (EuclideanSpace.sumEquivProd).symm (Z₁ ω, ξ₀ ω)
  have hZ₁ :
      HasLaw Z₁
        (multivariateGaussian ((EuclideanSpace.sumEquivProd).symm (μ_x, μ_u))
          (Matrix.fromBlocks S_x 0 0 S_u)) P :=
    hasLaw_sumEquivProd_symm_of_indepFun hSx hSu hx₀ hu₀ hind_xu
  have hind_Z : IndepFun Z₁ ξ₀ P :=
    hind_xu_ξ.comp (by fun_prop) measurable_id
  have hZ :
      HasLaw Z
        (multivariateGaussian
          ((EuclideanSpace.sumEquivProd).symm
            ((EuclideanSpace.sumEquivProd).symm (μ_x, μ_u), 0))
          (Matrix.fromBlocks (Matrix.fromBlocks S_x 0 0 S_u) 0 0 S_ξ)) P :=
    hasLaw_sumEquivProd_symm_of_indepFun
      (Matrix.PosSemidef.fromBlocks_diagonal_iff.mpr ⟨hSx, hSu⟩)
      hSξ hZ₁ hξ₀ hind_Z
  let L : Matrix (Fin n) ((Fin n ⊕ Fin m) ⊕ Fin n) ℝ :=
    Matrix.fromCols (Matrix.fromCols A B) 1
  have hL_apply
      (v_x : EuclideanSpace ℝ (Fin n))
      (v_u : EuclideanSpace ℝ (Fin m))
      (v_ξ : EuclideanSpace ℝ (Fin n)) :
      L.toEuclideanLin
        ((EuclideanSpace.sumEquivProd).symm
          ((EuclideanSpace.sumEquivProd).symm (v_x, v_u), v_ξ)) =
        A.toEuclideanLin v_x + B.toEuclideanLin v_u + v_ξ := by
    ext i
    simp [L, EuclideanSpace.sumEquivProd, Matrix.toEuclideanLin, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  have hSz_psd :
      (Matrix.fromBlocks (Matrix.fromBlocks S_x 0 0 S_u) 0 0 S_ξ).PosSemidef :=
    Matrix.PosSemidef.fromBlocks_diagonal_iff.mpr
      ⟨Matrix.PosSemidef.fromBlocks_diagonal_iff.mpr ⟨hSx, hSu⟩, hSξ⟩
  have hcov_eq :
      L * Matrix.fromBlocks (Matrix.fromBlocks S_x 0 0 S_u) 0 0 S_ξ * Lᵀ = S_x := by
    have hLT : Lᵀ = Matrix.fromRows (Matrix.fromRows Aᵀ Bᵀ) 1 := by
      simp [L, Matrix.transpose_fromCols]
    rw [hLT, Matrix.fromCols_mul_fromBlocks]
    simp only [Matrix.one_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [Matrix.fromCols_mul_fromRows, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add]
    exact hlyap.symm
  have hlin := multivariateGaussian_map_linear
    ((EuclideanSpace.sumEquivProd).symm
      ((EuclideanSpace.sumEquivProd).symm (μ_x, μ_u), 0))
    hSz_psd L
  rw [hL_apply, hcov_eq] at hlin
  have hL_meas : Measurable (fun z ↦ L.toEuclideanLin z) := by fun_prop
  have hx₁_eq : x₁ = (fun z ↦ L.toEuclideanLin z) ∘ Z := by
    funext ω
    dsimp only [Function.comp_apply, Z, Z₁]
    rw [hL_apply, hstep ω]
  have hmap_x₁ :
      P.map x₁ =
        multivariateGaussian (A.toEuclideanLin μ_x + B.toEuclideanLin μ_u + 0) S_x := by
    rw [hx₁_eq, map_comp_of_aemeasurable hL_meas hZ.aemeasurable, hZ.map_eq, hlin]
  rw [hmap_x₁]
  exact TauCeti.Probability.covMatrix_multivariateGaussian _ hSx

end StochasticLTI

end Papers.arxiv_2504_15838
