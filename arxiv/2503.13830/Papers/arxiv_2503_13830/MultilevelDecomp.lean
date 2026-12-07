module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sohail Reddy, "Hierarchical Gaussian Random
   Fields for Multilevel Markov Chain Monte Carlo: Coupling Stochastic Partial Differential
   Equation and The Karhunen-Loève Decomposition", arXiv:2503.13830 (v1),
   https://arxiv.org/abs/2503.13830. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13830.Basic
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Independence.Basic

/-!
# Hierarchical Multigrid and Coupled Karhunen–Loève–SPDE Decompositions

This module formalizes Section 3 of Sohail Reddy's paper (`formulation.tex`, lines 126–334):

* The general two-level conditioning decomposition
  $\widetilde{\eta}_L = \mathcal{Q}_L \eta_\ell^L + (I - \mathcal{Q}_L)\eta_L$ (Eq. (17)),
* Lemma 1 (`formulation.tex`, lines 152–169) on the covariance and spectral equivalence of
  prolonged coarse fields $\eta_\ell^L = \mathcal{I}\eta_\ell$,
* Theorem 1 (`formulation.tex`, lines 172–188) establishing that
  $\widetilde{\eta}_L \sim \mathcal{N}(0, K_L)$ under independence and projection-covariance
  compatibility (together with a counterexample showing spectral equivalence alone is insufficient),
* Section 3.1 (`formulation.tex`, lines 202–236): the multigrid white-noise and SPDE field
  decompositions (Eqs. (20)–(22)),
* Section 3.2 (`formulation.tex`, lines 264–300): the coupled Karhunen–Loève–multigrid projection
  $\mathcal{Q}_L = P \widehat{\mathcal{Q}} \Pi_{\mathcal{M}}$, both equivalent forms of the
  coupled white-noise decomposition (Eqs. (24) and (25)), and exact preservation of the fine-level
  target Gaussian law $\mathcal{N}(0, g^2 \mathcal{A}_L^{-1} \mathcal{M}_L \mathcal{A}_L^{-T})$.

## Main declarations

* `Papers.arxiv_2503_13830.lemma_coarse_cov_hasLaw`,
  `Papers.arxiv_2503_13830.lemma_coarse_cov_proj_hasLaw`, and
  `Papers.arxiv_2503_13830.lemma_coarse_cov_spectralEquiv`: Lemma 1.
* `Papers.arxiv_2503_13830.theorem_decomp_spectralEquiv_counterexample`,
  `Papers.arxiv_2503_13830.theorem_decomp`, and
  `Papers.arxiv_2503_13830.theorem_decomp_of_galerkin`: Theorem 1 counterexample and sharp repairs.
* `Papers.arxiv_2503_13830.hasLaw_multigridWhiteNoise` and
  `Papers.arxiv_2503_13830.hasLaw_multigridSPDESample`: Section 3.1 multigrid SPDE decomposition.
* `Papers.arxiv_2503_13830.coupledKLWhiteNoiseComplete_eq_alt` and
  `Papers.arxiv_2503_13830.hasLaw_coupledKLSPDESample`: Section 3.2 coupled KL–SPDE
  decomposition and target-law preservation.

## Source correspondence

* `formulation.tex`, Section 3 (lines 129–188): Eq. (17), Assumptions 1–2, Lemma 1, Theorem 1.
* `formulation.tex`, Section 3.1 (lines 202–236): Eqs. (20)–(22).
* `formulation.tex`, Section 3.2 (lines 264–300): Eqs. (23)–(25).

## Formalization Notes

* `formulation.tex`, Theorem 1 (lines 172–188): the theorem statement assumes only spectral
  equivalence between $K_\ell$ and $K_L$, whereas the proof (lines 180–188) requires
  $\mathcal{Q}_L P = P$ and the covariance-projection compatibility
  $\mathcal{Q}_L K_L = P K_\ell P^T$. `theorem_decomp_spectralEquiv_counterexample` proves that
  spectral equivalence (even with $K_\ell = P^T K_L P$, $P^T P = I$, $\mathcal{Q}_L^2 =
  \mathcal{Q}_L$, and $\mathcal{Q}_L P = P$) is insufficient without $\mathcal{Q}_L K_L =
  P K_\ell P^T$; `theorem_decomp` states the sharp repaired theorem and
  `theorem_decomp_of_galerkin` discharges both projection identities from $P^T A_L P = A_\ell$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2503_13830

section GeneralDecomposition

variable {Ω ι_c ι_f : Type*} [MeasurableSpace Ω]
  [Fintype ι_c] [DecidableEq ι_c] [Fintype ι_f] [DecidableEq ι_f]

/-- Two-level decomposition $\widetilde{\eta}_L = \mathcal{Q}_L \eta_\ell^L + (I - \mathcal{Q}_L)
\eta_L$ with $\eta_\ell^L = P \eta_\ell$ (Eq. (17), `formulation.tex`, lines 131–133). -/
def multilevelDecomp (Q_L : Matrix ι_f ι_f ℝ) (P : Matrix ι_f ι_c ℝ)
    (η_c : EuclideanSpace ℝ ι_c) (η_f : EuclideanSpace ℝ ι_f) : EuclideanSpace ℝ ι_f :=
  Q_L.toEuclideanLin (P.toEuclideanLin η_c) + (1 - Q_L).toEuclideanLin η_f

/-- When $\mathcal{Q}_L P = P$, the coarse term simplifies to $P \eta_\ell$. -/
theorem multilevelDecomp_of_proj_mul {Q_L : Matrix ι_f ι_f ℝ} {P : Matrix ι_f ι_c ℝ}
    (hQP : Q_L * P = P) (η_c : EuclideanSpace ℝ ι_c) (η_f : EuclideanSpace ℝ ι_f) :
    multilevelDecomp Q_L P η_c η_f = P.toEuclideanLin η_c + (1 - Q_L).toEuclideanLin η_f := by
  have hlin : Q_L.toEuclideanLin (P.toEuclideanLin η_c) = P.toEuclideanLin η_c := by
    ext r
    change (Q_L *ᵥ (P *ᵥ η_c.ofLp)) r = (P *ᵥ η_c.ofLp) r
    rw [mulVec_mulVec, hQP]
  simp only [multilevelDecomp, hlin]

/-- Lemma 1 (`formulation.tex`, lines 152–159, covariance law): if
$\eta_\ell \sim \mathcal{N}(0, K_\ell)$ with $K_\ell \succeq 0$ and
$\eta_\ell^L = \mathcal{I}\eta_\ell$, then $\eta_\ell^L \sim \mathcal{N}(0, K_\ell^L)$ with
$K_\ell^L = \mathcal{I} K_\ell \mathcal{I}^T$. -/
theorem lemma_coarse_cov_hasLaw {Prob : Measure Ω} {η_c : Ω → EuclideanSpace ℝ ι_c}
    {K_c : Matrix ι_c ι_c ℝ} (hηc : HasLaw η_c (multivariateGaussian 0 K_c) Prob)
    (hKc : K_c.PosSemidef) (I_mat : Matrix ι_f ι_c ℝ) :
    HasLaw (fun ω ↦ I_mat.toEuclideanLin (η_c ω))
      (multivariateGaussian 0 (I_mat * K_c * I_matᵀ)) Prob := by
  simpa only [map_zero] using hasLaw_toEuclideanLin_multivariateGaussian hηc hKc I_mat

/-- Lemma 1 (`formulation.tex`, lines 154, 157): when $\mathcal{Q}_L \mathcal{I} = \mathcal{I}$,
the projected prolonged coarse field $\mathcal{Q}_L \eta_\ell^L$ has Gaussian law
$\mathcal{N}(0, K_\ell^L)$ with $K_\ell^L = \mathcal{I} K_\ell \mathcal{I}^T$. -/
theorem lemma_coarse_cov_proj_hasLaw {Prob : Measure Ω} {η_c : Ω → EuclideanSpace ℝ ι_c}
    {K_c : Matrix ι_c ι_c ℝ} (hηc : HasLaw η_c (multivariateGaussian 0 K_c) Prob)
    (hKc : K_c.PosSemidef) (I_mat : Matrix ι_f ι_c ℝ) (Q_L : Matrix ι_f ι_f ℝ)
    (hQI : Q_L * I_mat = I_mat) :
    HasLaw (fun ω ↦ Q_L.toEuclideanLin (I_mat.toEuclideanLin (η_c ω)))
      (multivariateGaussian 0 (I_mat * K_c * I_matᵀ)) Prob := by
  have hfun : (fun ω ↦ Q_L.toEuclideanLin (I_mat.toEuclideanLin (η_c ω))) =
      fun ω ↦ I_mat.toEuclideanLin (η_c ω) := by
    ext ω r
    change (Q_L *ᵥ (I_mat *ᵥ (η_c ω).ofLp)) r = (I_mat *ᵥ (η_c ω).ofLp) r
    rw [mulVec_mulVec, hQI]
  rw [hfun]
  exact lemma_coarse_cov_hasLaw hηc hKc I_mat

omit [DecidableEq ι_f] in
/-- Lemma 1 (`formulation.tex`, lines 162–168, quadratic-form equivalence): when
$\mathcal{I}^T \mathcal{I} = I$, $K_\ell^L = \mathcal{I} K_\ell \mathcal{I}^T$ satisfies
$(\eta_\ell^L)^T K_\ell^L \eta_\ell^L = \eta_\ell^T K_\ell \eta_\ell$ with spectral equivalence
constants $c_1 = c_2 = 1$ (Eq. (18)). -/
theorem lemma_coarse_cov_spectralEquiv (K_c : Matrix ι_c ι_c ℝ) (I_mat : Matrix ι_f ι_c ℝ)
    (hI : I_matᵀ * I_mat = 1) (x : ι_c → ℝ) :
    (I_mat *ᵥ x) ⬝ᵥ (I_mat * K_c * I_matᵀ) *ᵥ (I_mat *ᵥ x) = x ⬝ᵥ K_c *ᵥ x :=
  quadForm_pushforward_of_transpose_mul_self K_c I_mat hI x

omit [DecidableEq ι_c] in
/-- Matrix covariance identity underlying Theorem 1 (Eq. (19), `formulation.tex`, lines 180–187):
when $\mathcal{Q}_L P = P$ and $\mathcal{Q}_L K_L = K_L \mathcal{Q}_L^T =
\mathcal{Q}_L K_L \mathcal{Q}_L^T = P K_\ell P^T$, the decomposed covariance equals $K_L$. -/
theorem theorem_decomp_cov_identity {Q_L K_f : Matrix ι_f ι_f ℝ}
    {P : Matrix ι_f ι_c ℝ} {K_c : Matrix ι_c ι_c ℝ}
    (hQP : Q_L * P = P)
    (hQK : Q_L * K_f = P * K_c * Pᵀ)
    (hKQ : K_f * Q_Lᵀ = P * K_c * Pᵀ)
    (hQKQ : Q_L * K_f * Q_Lᵀ = P * K_c * Pᵀ) :
    (Q_L * P) * K_c * (Q_L * P)ᵀ + (1 - Q_L) * K_f * (1 - Q_L)ᵀ = K_f := by
  have h1 : (Q_L * P) * K_c * (Q_L * P)ᵀ = P * K_c * Pᵀ := by rw [hQP]
  have h2 : (1 - Q_L) * K_f * (1 - Q_L)ᵀ =
      K_f - Q_L * K_f - K_f * Q_Lᵀ + Q_L * K_f * Q_Lᵀ := by
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one]
    abel
  rw [h1, h2, hQKQ, hQK, hKQ]
  abel

/-- Theorem 1 (`formulation.tex`, lines 172–188): if $\eta_\ell \sim \mathcal{N}(0, K_\ell)$ and
$\eta_L \sim \mathcal{N}(0, K_L)$ are independent centered Gaussian vectors and $\mathcal{Q}_L$
satisfies $\mathcal{Q}_L P = P$ and $\mathcal{Q}_L K_L = P K_\ell P^T$ with symmetric
$K_\ell, K_L$, then
$\widetilde{\eta}_L = \mathcal{Q}_L \eta_\ell^L + (I - \mathcal{Q}_L)\eta_L \sim
\mathcal{N}(0, K_L)$ (strictly generalizing the paper's statement without requiring idempotence
$\mathcal{Q}_L^2 = \mathcal{Q}_L$). -/
theorem theorem_decomp {Prob : Measure Ω}
    {η_c : Ω → EuclideanSpace ℝ ι_c} {η_f : Ω → EuclideanSpace ℝ ι_f}
    {K_c : Matrix ι_c ι_c ℝ} {K_f : Matrix ι_f ι_f ℝ}
    (hηc : HasLaw η_c (multivariateGaussian 0 K_c) Prob) (hKc : K_c.PosSemidef)
    (hηf : HasLaw η_f (multivariateGaussian 0 K_f) Prob) (hKf : K_f.PosSemidef)
    (hindep : IndepFun η_c η_f Prob)
    {P : Matrix ι_f ι_c ℝ} {Q_L : Matrix ι_f ι_f ℝ}
    (hQP : Q_L * P = P)
    (hQK : Q_L * K_f = P * K_c * Pᵀ) :
    HasLaw (fun ω ↦ multilevelDecomp Q_L P (η_c ω) (η_f ω))
      (multivariateGaussian 0 K_f) Prob := by
  have hKf_symm : K_fᵀ = K_f := hKf.isHermitian
  have hKc_symm : K_cᵀ = K_c := hKc.isHermitian
  have hKQ : K_f * Q_Lᵀ = P * K_c * Pᵀ := by
    have ht := congrArg Matrix.transpose hQK
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hKf_symm, hKc_symm,
      Matrix.mul_assoc] at ht
    simpa only [Matrix.mul_assoc] using ht
  have hQKQ : Q_L * K_f * Q_Lᵀ = P * K_c * Pᵀ := by
    calc
      Q_L * K_f * Q_Lᵀ = Q_L * (K_f * Q_Lᵀ) := by simp only [Matrix.mul_assoc]
      _ = Q_L * (P * K_c * Pᵀ) := by rw [hKQ]
      _ = (Q_L * P) * K_c * Pᵀ := by simp only [Matrix.mul_assoc]
      _ = P * K_c * Pᵀ := by rw [hQP]
  have hfun : (fun ω ↦ multilevelDecomp Q_L P (η_c ω) (η_f ω)) =
      fun ω ↦ (Q_L * P).toEuclideanLin (η_c ω) + (1 - Q_L).toEuclideanLin (η_f ω) := by
    ext ω r
    simp only [multilevelDecomp, Pi.add_apply, WithLp.ofLp_add]
    change (Q_L *ᵥ (P *ᵥ (η_c ω).ofLp)) r + ((1 - Q_L) *ᵥ (η_f ω).ofLp) r =
      ((Q_L * P) *ᵥ (η_c ω).ofLp) r + ((1 - Q_L) *ᵥ (η_f ω).ofLp) r
    rw [mulVec_mulVec]
  rw [hfun, ← theorem_decomp_cov_identity hQP hQK hKQ hQKQ]
  exact hasLaw_add_toEuclideanLin_of_indepFun hηc hKc hηf hKf hindep (Q_L * P) (1 - Q_L)

/-- Specialization of Theorem 1 to Galerkin precision operators $K_\ell = A_\ell^{-1}$ and
$K_L = A_L^{-1}$ under the Galerkin relation $P^T A_L P = A_\ell$ (`formulation.tex`,
lines 207–216). -/
theorem theorem_decomp_of_galerkin {Prob : Measure Ω}
    {η_c : Ω → EuclideanSpace ℝ ι_c} {η_f : Ω → EuclideanSpace ℝ ι_f}
    {A_c : Matrix ι_c ι_c ℝ} {A_f : Matrix ι_f ι_f ℝ}
    (hAc : A_c.PosDef) (hAf : A_f.PosDef)
    (hηc : HasLaw η_c (multivariateGaussian 0 A_c⁻¹) Prob)
    (hηf : HasLaw η_f (multivariateGaussian 0 A_f⁻¹) Prob)
    (hindep : IndepFun η_c η_f Prob)
    {P : Matrix ι_f ι_c ℝ} (hGalerkin : Pᵀ * A_f * P = A_c) :
    HasLaw (fun ω ↦ multilevelDecomp (galerkinProjection P A_c A_f) P (η_c ω) (η_f ω))
      (multivariateGaussian 0 A_f⁻¹) Prob := by
  have hKc : A_c⁻¹.PosSemidef := hAc.inv.posSemidef
  have hKf : A_f⁻¹.PosSemidef := hAf.inv.posSemidef
  exact theorem_decomp hηc hKc hηf hKf hindep
    (galerkinProjection_mul_prolongation hGalerkin hAc.isUnit)
    (galerkinProjection_mul_inv hAf.isUnit)

/-- Counterexample to the literal statement of Theorem 1 (`formulation.tex`, lines 172–177):
even when $K_\ell \succ 0$, $K_L \succ 0$, $P^T P = I$, $K_\ell = P^T K_L P$ (giving spectral
equivalence $(P x)^T K_L (P x) = x^T K_\ell x$ with $c_1 = c_2 = 1$, Assumption 2),
$\mathcal{Q}_L^2 = \mathcal{Q}_L$, $\mathcal{Q}_L P = P$, and $\eta_\ell, \eta_L$ are independent
centered Gaussians, the decomposed vector $\widetilde{\eta}_L$ need not follow
$\mathcal{N}(0, K_L)$ unless the projection-covariance compatibility
$\mathcal{Q}_L K_L = P K_\ell P^T$ holds. -/
theorem theorem_decomp_spectralEquiv_counterexample :
    let P : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let Q_L : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let K_f : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let K_c : Matrix (Fin 1) (Fin 1) ℝ := Pᵀ * K_f * P
    let Prob : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) :=
      (multivariateGaussian 0 K_c).prod (multivariateGaussian 0 K_f)
    K_c.PosDef ∧ K_f.PosDef ∧ Pᵀ * P = 1 ∧ Q_L * Q_L = Q_L ∧ Q_L * P = P ∧
      (∀ x : Fin 1 → ℝ, (P *ᵥ x) ⬝ᵥ K_f *ᵥ (P *ᵥ x) = x ⬝ᵥ K_c *ᵥ x) ∧
      SpectralEquiv K_c (Pᵀ * K_f * P) ∧
      HasLaw Prod.fst (multivariateGaussian 0 K_c) Prob ∧
      HasLaw Prod.snd (multivariateGaussian 0 K_f) Prob ∧
      IndepFun Prod.fst Prod.snd Prob ∧
      ¬ HasLaw (fun ω ↦ multilevelDecomp Q_L P ω.1 ω.2)
          (multivariateGaussian 0 K_f) Prob := by
  intro P Q_L K_f K_c Prob
  have hPP : Pᵀ * P = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [P, Matrix.mul_apply]
  have hQQ : Q_L * Q_L = Q_L := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q_L, Matrix.mul_apply]
  have hQP : Q_L * P = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q_L, P, Matrix.mul_apply]
  have hKf_symm : K_f.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K_f]
  have hKf : K_f.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hKf_symm fun x hx ↦ ?_
    have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i <;> simp [h.1, h.2]
    have hquad : star x ⬝ᵥ K_f *ᵥ x =
        (x 0) ^ 2 + (x 1) ^ 2 + (x 0 + x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, K_f]
      ring
    rw [hquad]
    rcases hx' with h0 | h1
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]
  have hKc : K_c.PosDef := by
    have hKc_eq : K_c = !![(2 : ℝ)] := by
      ext i j
      fin_cases i
      fin_cases j
      simp [K_c, P, K_f, Matrix.mul_apply]
    have hKc_symm : K_c.IsHermitian := by
      ext i j
      fin_cases i
      fin_cases j
      simp [hKc_eq]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hKc_symm fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    have hquad : star x ⬝ᵥ K_c *ᵥ x = 2 * (x 0) ^ 2 := by
      simp [hKc_eq, dotProduct, Matrix.mulVec]
      ring
    rw [hquad]
    exact mul_pos two_pos (sq_pos_of_ne_zero hx0)
  have hquad : ∀ x : Fin 1 → ℝ, (P *ᵥ x) ⬝ᵥ K_f *ᵥ (P *ᵥ x) = x ⬝ᵥ K_c *ᵥ x :=
    fun x ↦ quadForm_prolongation K_f P x
  have hfst : HasLaw Prod.fst (multivariateGaussian 0 K_c) Prob :=
    { aemeasurable := measurable_fst.aemeasurable
      map_eq := by simp [Prob, Measure.map_fst_prod] }
  have hsnd : HasLaw Prod.snd (multivariateGaussian 0 K_f) Prob :=
    { aemeasurable := measurable_snd.aemeasurable
      map_eq := by simp [Prob, Measure.map_snd_prod] }
  have hindep : IndepFun Prod.fst Prod.snd Prob :=
    indepFun_prod measurable_id measurable_id
  have hnot : ¬ HasLaw (fun ω ↦ multilevelDecomp Q_L P ω.1 ω.2)
      (multivariateGaussian 0 K_f) Prob := by
    intro hlaw
    let K_tilde : Matrix (Fin 2) (Fin 2) ℝ :=
      (Q_L * P) * K_c * (Q_L * P)ᵀ + (1 - Q_L) * K_f * (1 - Q_L)ᵀ
    have hfun : (fun ω : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦
          multilevelDecomp Q_L P ω.1 ω.2) =
        fun ω ↦ (Q_L * P).toEuclideanLin ω.1 + (1 - Q_L).toEuclideanLin ω.2 := by
      ext ω r
      simp only [multilevelDecomp, Pi.add_apply, WithLp.ofLp_add]
      change (Q_L *ᵥ (P *ᵥ ω.1.ofLp)) r + ((1 - Q_L) *ᵥ ω.2.ofLp) r =
        ((Q_L * P) *ᵥ ω.1.ofLp) r + ((1 - Q_L) *ᵥ ω.2.ofLp) r
      rw [mulVec_mulVec]
    have hlaw_tilde : HasLaw (fun ω ↦ multilevelDecomp Q_L P ω.1 ω.2)
        (multivariateGaussian 0 K_tilde) Prob := by
      rw [hfun]
      exact hasLaw_add_toEuclideanLin_of_indepFun hfst hKc.posSemidef hsnd hKf.posSemidef
        hindep (Q_L * P) (1 - Q_L)
    have hmeas_eq : multivariateGaussian 0 K_tilde = multivariateGaussian 0 K_f :=
      hlaw_tilde.map_eq.symm.trans hlaw.map_eq
    have hKt_psd : K_tilde.PosSemidef := by
      have h1 := hKc.posSemidef.mul_mul_conjTranspose_same (Q_L * P)
      have h2 := hKf.posSemidef.mul_mul_conjTranspose_same (1 - Q_L)
      simpa only [K_tilde, Matrix.conjTranspose_eq_transpose_of_trivial] using h1.add h2
    have hcov_eq := congrArg
      (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ cov[fun x ↦ x 0, fun x ↦ x 1; μ]) hmeas_eq
    rw [covariance_eval_multivariateGaussian hKt_psd 0 1,
      covariance_eval_multivariateGaussian hKf.posSemidef 0 1] at hcov_eq
    have h01_tilde : K_tilde 0 1 = 0 := by
      simp [K_tilde, hQP, P, Q_L, K_c, K_f, Matrix.mul_apply, vecMul, dotProduct,
        Fin.sum_univ_two]
    have h01_f : K_f 0 1 = 1 := by simp [K_f]
    linarith
  exact ⟨hKc, hKf, hPP, hQQ, hQP, hquad, SpectralEquiv.refl K_c, hfst, hsnd, hindep, hnot⟩

end GeneralDecomposition

section MultigridSPDE

variable {Ω ι_c ι_f : Type*} [MeasurableSpace Ω]
  [Fintype ι_c] [DecidableEq ι_c] [Fintype ι_f] [DecidableEq ι_f]

/-- Multigrid white-noise decomposition $\widetilde{\mathcal{W}}_L = P \mathcal{M}_\ell^{-1/2}
\xi_\ell + (I - P \Pi_{\mathcal{M}})\mathcal{M}_L^{-1/2}\xi_L$ (Eq. (20),
`formulation.tex`, lines 220–224). -/
def multigridWhiteNoise (P : Matrix ι_f ι_c ℝ)
    (M_c : Matrix ι_c ι_c ℝ) (M_f : Matrix ι_f ι_f ℝ)
    (ξ_c : EuclideanSpace ℝ ι_c) (ξ_f : EuclideanSpace ℝ ι_f) : EuclideanSpace ℝ ι_f :=
  P.toEuclideanLin ((M_c⁻¹ * CFC.sqrt M_c).toEuclideanLin ξ_c) +
    (1 - galerkinProjection P M_c M_f).toEuclideanLin ((M_f⁻¹ * CFC.sqrt M_f).toEuclideanLin ξ_f)

/-- Joint continuity of `multigridWhiteNoise`. -/
@[fun_prop]
theorem continuous_multigridWhiteNoise (P : Matrix ι_f ι_c ℝ)
    (M_c : Matrix ι_c ι_c ℝ) (M_f : Matrix ι_f ι_f ℝ) :
    Continuous (Function.uncurry (multigridWhiteNoise P M_c M_f)) := by
  unfold Function.uncurry multigridWhiteNoise
  fun_prop

/-- Multigrid white-noise realization $\widetilde{\mathcal{W}}_L$ has exact law
$\mathcal{N}(0, \mathcal{M}_L^{-1})$ when $P^T \mathcal{M}_L P = \mathcal{M}_\ell$ and
$\xi_\ell, \xi_L$ are independent standard normal vectors. -/
theorem hasLaw_multigridWhiteNoise {Prob : Measure Ω}
    {ξ_c : Ω → EuclideanSpace ℝ ι_c} {ξ_f : Ω → EuclideanSpace ℝ ι_f}
    {M_c : Matrix ι_c ι_c ℝ} {M_f : Matrix ι_f ι_f ℝ}
    (hMc : M_c.PosDef) (hMf : M_f.PosDef)
    (hξc : HasLaw ξ_c (multivariateGaussian 0 1) Prob)
    (hξf : HasLaw ξ_f (multivariateGaussian 0 1) Prob)
    (hindep : IndepFun ξ_c ξ_f Prob)
    {P : Matrix ι_f ι_c ℝ} (hGalerkin : Pᵀ * M_f * P = M_c) :
    HasLaw (fun ω ↦ multigridWhiteNoise P M_c M_f (ξ_c ω) (ξ_f ω))
      (multivariateGaussian 0 M_f⁻¹) Prob := by
  let L_c : Matrix ι_f ι_c ℝ := P * (M_c⁻¹ * CFC.sqrt M_c)
  let L_f : Matrix ι_f ι_f ℝ := (1 - galerkinProjection P M_c M_f) * (M_f⁻¹ * CFC.sqrt M_f)
  have hfun : (fun ω ↦ multigridWhiteNoise P M_c M_f (ξ_c ω) (ξ_f ω)) =
      fun ω ↦ L_c.toEuclideanLin (ξ_c ω) + L_f.toEuclideanLin (ξ_f ω) := by
    ext ω r
    simp only [multigridWhiteNoise, L_c, L_f, Pi.add_apply, WithLp.ofLp_add]
    change (P *ᵥ ((M_c⁻¹ * CFC.sqrt M_c) *ᵥ (ξ_c ω).ofLp)) r +
        ((1 - galerkinProjection P M_c M_f) *ᵥ ((M_f⁻¹ * CFC.sqrt M_f) *ᵥ (ξ_f ω).ofLp)) r =
      ((P * (M_c⁻¹ * CFC.sqrt M_c)) *ᵥ (ξ_c ω).ofLp) r +
        (((1 - galerkinProjection P M_c M_f) * (M_f⁻¹ * CFC.sqrt M_f)) *ᵥ (ξ_f ω).ofLp) r
    rw [mulVec_mulVec, mulVec_mulVec]
  have hMc_fac : (M_c⁻¹ * CFC.sqrt M_c) * (M_c⁻¹ * CFC.sqrt M_c)ᵀ = M_c⁻¹ := by
    have hsq := hMc.posSemidef.sqrt_mul_transpose_sqrt
    have hsymm : M_c⁻¹ᵀ = M_c⁻¹ := Matrix.IsSymm.inv hMc.posSemidef.isHermitian
    calc
      (M_c⁻¹ * CFC.sqrt M_c) * (M_c⁻¹ * CFC.sqrt M_c)ᵀ
          = M_c⁻¹ * (CFC.sqrt M_c * (CFC.sqrt M_c)ᵀ) * M_c⁻¹ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = M_c⁻¹ * M_c * M_c⁻¹ := by rw [hsq, hsymm]
      _ = M_c⁻¹ := by
            rw [Matrix.nonsing_inv_mul M_c ((Matrix.isUnit_iff_isUnit_det M_c).mp hMc.isUnit),
              Matrix.one_mul]
  have hMf_fac : (M_f⁻¹ * CFC.sqrt M_f) * (M_f⁻¹ * CFC.sqrt M_f)ᵀ = M_f⁻¹ := by
    have hsq := hMf.posSemidef.sqrt_mul_transpose_sqrt
    have hsymm : M_f⁻¹ᵀ = M_f⁻¹ := Matrix.IsSymm.inv hMf.posSemidef.isHermitian
    calc
      (M_f⁻¹ * CFC.sqrt M_f) * (M_f⁻¹ * CFC.sqrt M_f)ᵀ
          = M_f⁻¹ * (CFC.sqrt M_f * (CFC.sqrt M_f)ᵀ) * M_f⁻¹ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = M_f⁻¹ * M_f * M_f⁻¹ := by rw [hsq, hsymm]
      _ = M_f⁻¹ := by
            rw [Matrix.nonsing_inv_mul M_f ((Matrix.isUnit_iff_isUnit_det M_f).mp hMf.isUnit),
              Matrix.one_mul]
  have hcov : L_c * (1 : Matrix ι_c ι_c ℝ) * L_cᵀ + L_f * (1 : Matrix ι_f ι_f ℝ) * L_fᵀ =
      M_f⁻¹ := by
    rw [Matrix.mul_one, Matrix.mul_one]
    have hLc : L_c * L_cᵀ = P * M_c⁻¹ * Pᵀ := by
      simp only [L_c, Matrix.transpose_mul, Matrix.mul_assoc]
      calc
        P * (M_c⁻¹ * (CFC.sqrt M_c * ((CFC.sqrt M_c)ᵀ * (M_c⁻¹ᵀ * Pᵀ))))
            = P * ((M_c⁻¹ * CFC.sqrt M_c) * (M_c⁻¹ * CFC.sqrt M_c)ᵀ) * Pᵀ := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = P * (M_c⁻¹ * Pᵀ) := by
              rw [hMc_fac]
              simp only [Matrix.mul_assoc]
    have hLf : L_f * L_fᵀ =
        (1 - galerkinProjection P M_c M_f) * M_f⁻¹ * (1 - galerkinProjection P M_c M_f)ᵀ := by
      simp only [L_f, Matrix.transpose_mul, Matrix.mul_assoc]
      calc
        (1 - galerkinProjection P M_c M_f) *
            (M_f⁻¹ * (CFC.sqrt M_f * ((CFC.sqrt M_f)ᵀ *
              (M_f⁻¹ᵀ * (1 - galerkinProjection P M_c M_f)ᵀ))))
            = (1 - galerkinProjection P M_c M_f) *
                ((M_f⁻¹ * CFC.sqrt M_f) * (M_f⁻¹ * CFC.sqrt M_f)ᵀ) *
                (1 - galerkinProjection P M_c M_f)ᵀ := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (1 - galerkinProjection P M_c M_f) *
              (M_f⁻¹ * (1 - galerkinProjection P M_c M_f)ᵀ) := by
              rw [hMf_fac]
              simp only [Matrix.mul_assoc]
    rw [hLc, hLf]
    have hQP := galerkinProjection_mul_prolongation hGalerkin hMc.isUnit
    have hQK := galerkinProjection_mul_inv (P := P) (A_c := M_c) hMf.isUnit
    have hKQ := inv_mul_galerkinProjection_transpose (P := P) hMf.isUnit
      hMc.posSemidef.isHermitian hMf.posSemidef.isHermitian
    have hQKQ := galerkinProjection_mul_inv_mul_transpose hGalerkin hMc.isUnit hMf.isUnit
      hMc.posSemidef.isHermitian hMf.posSemidef.isHermitian
    have hid := theorem_decomp_cov_identity hQP hQK hKQ hQKQ
    rwa [hQP] at hid
  rw [hfun, ← hcov]
  exact hasLaw_add_toEuclideanLin_of_indepFun hξc Matrix.PosSemidef.one
    hξf Matrix.PosSemidef.one hindep L_c L_f

/-- Forcing-form matrix identity (Eq. (22), `formulation.tex`, lines 234–235):
$\mathcal{M}_L (I - P \Pi_{\mathcal{M}}) = (I - \Pi_{\mathcal{M}}^T P^T) \mathcal{M}_L$
for symmetric $\mathcal{M}_\ell, \mathcal{M}_L$. -/
theorem mass_mul_one_sub_galerkinProjection (P : Matrix ι_f ι_c ℝ)
    {M_c : Matrix ι_c ι_c ℝ} {M_f : Matrix ι_f ι_f ℝ}
    (hMc : M_c.IsSymm) (hMf : M_f.IsSymm) :
    M_f * (1 - galerkinProjection P M_c M_f) =
      (1 - (galerkinRestriction P M_c M_f)ᵀ * Pᵀ) * M_f := by
  have hMc_inv : M_c⁻¹ᵀ = M_c⁻¹ := Matrix.IsSymm.inv hMc
  rw [galerkinProjection_def, galerkinRestriction_def]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hMc_inv, hMf.eq, Matrix.mul_assoc]

/-- Fine-level multigrid SPDE realization $\widetilde{\theta}_L = -g \mathcal{A}_L^{-1}
\mathcal{M}_L \widetilde{\mathcal{W}}_L$ (Eq. (22), `formulation.tex`, line 235). -/
def multigridSPDESample (g : ℝ) (P : Matrix ι_f ι_c ℝ)
    (A_f M_f : Matrix ι_f ι_f ℝ) (M_c : Matrix ι_c ι_c ℝ)
    (ξ_c : EuclideanSpace ℝ ι_c) (ξ_f : EuclideanSpace ℝ ι_f) : EuclideanSpace ℝ ι_f :=
  ((-g) • (A_f⁻¹ * M_f)).toEuclideanLin (multigridWhiteNoise P M_c M_f ξ_c ξ_f)

/-- The multigrid SPDE sample $\widetilde{\theta}_L$ has the exact fine-level target Gaussian
distribution $\mathcal{N}(0, g^2 \mathcal{A}_L^{-1} \mathcal{M}_L \mathcal{A}_L^{-T})$. -/
theorem hasLaw_multigridSPDESample {Prob : Measure Ω}
    {ξ_c : Ω → EuclideanSpace ℝ ι_c} {ξ_f : Ω → EuclideanSpace ℝ ι_f}
    {M_c : Matrix ι_c ι_c ℝ} {M_f : Matrix ι_f ι_f ℝ}
    (hMc : M_c.PosDef) (hMf : M_f.PosDef)
    (hξc : HasLaw ξ_c (multivariateGaussian 0 1) Prob)
    (hξf : HasLaw ξ_f (multivariateGaussian 0 1) Prob)
    (hindep : IndepFun ξ_c ξ_f Prob)
    {P : Matrix ι_f ι_c ℝ} (hGalerkin : Pᵀ * M_f * P = M_c)
    (g : ℝ) (A_f : Matrix ι_f ι_f ℝ) :
    HasLaw (fun ω ↦ multigridSPDESample g P A_f M_f M_c (ξ_c ω) (ξ_f ω))
      (multivariateGaussian 0 (g ^ 2 • (A_f⁻¹ * M_f * A_f⁻¹ᵀ))) Prob := by
  have hW := hasLaw_multigridWhiteNoise hMc hMf hξc hξf hindep hGalerkin
  have hcov : ((-g) • (A_f⁻¹ * M_f)) * M_f⁻¹ * ((-g) • (A_f⁻¹ * M_f))ᵀ =
      g ^ 2 • (A_f⁻¹ * M_f * A_f⁻¹ᵀ) := by
    have hsymm : M_fᵀ = M_f := hMf.posSemidef.isHermitian.eq
    simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hsymm, Matrix.mul_assoc]
    have hunit := (Matrix.isUnit_iff_isUnit_det M_f).mp hMf.isUnit
    have h1 : (-g) * -g = g ^ 2 := by ring
    rw [h1]
    congr 1
    calc
      A_f⁻¹ * (M_f * (M_f⁻¹ * (M_f * A_f⁻¹ᵀ)))
          = A_f⁻¹ * ((M_f * M_f⁻¹) * (M_f * A_f⁻¹ᵀ)) := by simp only [Matrix.mul_assoc]
      _ = A_f⁻¹ * (M_f * A_f⁻¹ᵀ) := by
            rw [Matrix.mul_nonsing_inv M_f hunit, Matrix.one_mul]
  have hpush := hasLaw_toEuclideanLin_multivariateGaussian hW hMf.inv.posSemidef
    ((-g) • (A_f⁻¹ * M_f))
  simpa only [multigridSPDESample, map_zero, hcov] using hpush

end MultigridSPDE

section CoupledKLMultigrid

variable {Ω ι_m ι_c ι_f : Type*} [MeasurableSpace Ω]
  [Fintype ι_m] [DecidableEq ι_m]
  [Fintype ι_c] [DecidableEq ι_c]
  [Fintype ι_f] [DecidableEq ι_f]

/-- Coarse-level modal $L^2$ projection $\widehat{\mathcal{Q}} = \widehat{\Psi} \widehat{\Psi}^T$
onto the span of the first $m$ Karhunen–Loève modes (`formulation.tex`, line 272). -/
def klModalProjection (Psi : Matrix ι_c ι_m ℝ) : Matrix ι_c ι_c ℝ :=
  Psi * Psiᵀ

/-- Coupled Karhunen–Loève–multigrid coarse-to-fine projection
$\mathcal{Q}_L = P \widehat{\mathcal{Q}} \Pi_{\mathcal{M}}$ (`formulation.tex`, line 268). -/
def coupledKLProjection (P : Matrix ι_f ι_c ℝ)
    (M_c : Matrix ι_c ι_c ℝ) (M_f : Matrix ι_f ι_f ℝ)
    (Psi : Matrix ι_c ι_m ℝ) : Matrix ι_f ι_f ℝ :=
  P * klModalProjection Psi * galerkinRestriction P M_c M_f

omit [DecidableEq ι_c] in
/-- $\widehat{\mathcal{Q}} = \widehat{\Psi}\widehat{\Psi}^T$ is idempotent when
$\widehat{\Psi}^T \widehat{\Psi} = I_m$. -/
theorem klModalProjection_mul_self {Psi : Matrix ι_c ι_m ℝ} (hPsi : Psiᵀ * Psi = 1) :
    klModalProjection Psi * klModalProjection Psi = klModalProjection Psi := by
  unfold klModalProjection
  calc
    Psi * Psiᵀ * (Psi * Psiᵀ) = Psi * (Psiᵀ * Psi) * Psiᵀ := by simp only [Matrix.mul_assoc]
    _ = Psi * Psiᵀ := by rw [hPsi, Matrix.mul_one]

omit [DecidableEq ι_f] in
/-- The coupled projection $\mathcal{Q}_L = P \widehat{\mathcal{Q}} \Pi_{\mathcal{M}}$ is
idempotent when $\widehat{\Psi}^T \widehat{\Psi} = I_m$ and
$P^T \mathcal{M}_L P = \mathcal{M}_\ell$. -/
theorem coupledKLProjection_mul_self {P : Matrix ι_f ι_c ℝ}
    {M_c : Matrix ι_c ι_c ℝ} {M_f : Matrix ι_f ι_f ℝ} {Psi : Matrix ι_c ι_m ℝ}
    (hGalerkin : Pᵀ * M_f * P = M_c) (hMc : IsUnit M_c) (hPsi : Psiᵀ * Psi = 1) :
    coupledKLProjection P M_c M_f Psi * coupledKLProjection P M_c M_f Psi =
      coupledKLProjection P M_c M_f Psi := by
  unfold coupledKLProjection
  calc
    P * klModalProjection Psi * galerkinRestriction P M_c M_f *
        (P * klModalProjection Psi * galerkinRestriction P M_c M_f)
        = P * (klModalProjection Psi * (galerkinRestriction P M_c M_f * P) *
            klModalProjection Psi) * galerkinRestriction P M_c M_f := by
          simp only [Matrix.mul_assoc]
    _ = P * (klModalProjection Psi * klModalProjection Psi) *
          galerkinRestriction P M_c M_f := by
          rw [galerkinRestriction_mul_prolongation hGalerkin hMc, Matrix.mul_one]
    _ = P * klModalProjection Psi * galerkinRestriction P M_c M_f := by
          rw [klModalProjection_mul_self hPsi]

omit [DecidableEq ι_m] [DecidableEq ι_f] in
/-- When the KL modes form a complete orthogonal basis ($\widehat{\Psi}\widehat{\Psi}^T = I$),
the coupled projection reduces identically to the pure multigrid Galerkin projection
$P \Pi_{\mathcal{M}}$ (`formulation.tex`, line 266). -/
theorem coupledKLProjection_eq_galerkinProjection_of_complete (P : Matrix ι_f ι_c ℝ)
    (M_c : Matrix ι_c ι_c ℝ) (M_f : Matrix ι_f ι_f ℝ)
    {Psi : Matrix ι_c ι_m ℝ} (hcomplete : Psi * Psiᵀ = 1) :
    coupledKLProjection P M_c M_f Psi = galerkinProjection P M_c M_f := by
  simp [coupledKLProjection, klModalProjection, galerkinProjection_def, hcomplete]

/-- Coupled covariance projection identity (`formulation.tex`, lines 274–281):
when $\widehat{\mathcal{Q}}$ commutes with $\mathcal{M}_\ell^{-1}$ and $P^T \mathcal{M}_L P =
\mathcal{M}_\ell$,
$P \widehat{\mathcal{Q}} \Pi_{\mathcal{M}} \mathcal{M}_L^{-1} =
\mathcal{M}_L^{-1} \Pi_{\mathcal{M}}^T \widehat{\mathcal{Q}} P^T =
P \widehat{\mathcal{Q}} \Pi_{\mathcal{M}} \mathcal{M}_L^{-1} \Pi_{\mathcal{M}}^T
\widehat{\mathcal{Q}} P^T = (P \widehat{\Psi})(\widehat{\Psi}^T \mathcal{M}_\ell^{-1}
\widehat{\Psi})(P \widehat{\Psi})^T$. -/
theorem coupledKLProjection_cov_identities {P : Matrix ι_f ι_c ℝ}
    {M_c : Matrix ι_c ι_c ℝ} {M_f : Matrix ι_f ι_f ℝ} {Psi : Matrix ι_c ι_m ℝ}
    (hGalerkin : Pᵀ * M_f * P = M_c)
    (hMc_unit : IsUnit M_c) (hMf_unit : IsUnit M_f)
    (hMc_symm : M_c.IsSymm) (hMf_symm : M_f.IsSymm)
    (hPsi : Psiᵀ * Psi = 1)
    (hcomm : klModalProjection Psi * M_c⁻¹ = M_c⁻¹ * klModalProjection Psi) :
    coupledKLProjection P M_c M_f Psi * M_f⁻¹ =
      (P * Psi) * (Psiᵀ * M_c⁻¹ * Psi) * (P * Psi)ᵀ ∧
    M_f⁻¹ * (coupledKLProjection P M_c M_f Psi)ᵀ =
      (P * Psi) * (Psiᵀ * M_c⁻¹ * Psi) * (P * Psi)ᵀ ∧
    coupledKLProjection P M_c M_f Psi * M_f⁻¹ * (coupledKLProjection P M_c M_f Psi)ᵀ =
      (P * Psi) * (Psiᵀ * M_c⁻¹ * Psi) * (P * Psi)ᵀ := by
  have hunit_c := (Matrix.isUnit_iff_isUnit_det M_c).mp hMc_unit
  have hunit_f := (Matrix.isUnit_iff_isUnit_det M_f).mp hMf_unit
  have hQhat_idem := klModalProjection_mul_self hPsi
  have hleft : coupledKLProjection P M_c M_f Psi * M_f⁻¹ =
      (P * Psi) * (Psiᵀ * M_c⁻¹ * Psi) * (P * Psi)ᵀ := by
    unfold coupledKLProjection
    rw [galerkinRestriction_def]
    calc
      P * klModalProjection Psi * (M_c⁻¹ * Pᵀ * M_f) * M_f⁻¹
          = P * (klModalProjection Psi * M_c⁻¹) * Pᵀ * (M_f * M_f⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = P * klModalProjection Psi * M_c⁻¹ * Pᵀ := by
            rw [Matrix.mul_nonsing_inv M_f hunit_f, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = P * (klModalProjection Psi * klModalProjection Psi) * M_c⁻¹ * Pᵀ := by
            rw [hQhat_idem]
      _ = P * (klModalProjection Psi * (klModalProjection Psi * M_c⁻¹)) * Pᵀ := by
            simp only [Matrix.mul_assoc]
      _ = P * (klModalProjection Psi * (M_c⁻¹ * klModalProjection Psi)) * Pᵀ := by
            rw [hcomm]
      _ = (P * Psi) * (Psiᵀ * M_c⁻¹ * Psi) * (P * Psi)ᵀ := by
            unfold klModalProjection
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hright : M_f⁻¹ * (coupledKLProjection P M_c M_f Psi)ᵀ =
      (P * Psi) * (Psiᵀ * M_c⁻¹ * Psi) * (P * Psi)ᵀ := by
    have hMc_inv_symm : M_c⁻¹ᵀ = M_c⁻¹ := Matrix.IsSymm.inv hMc_symm
    have hMf_inv_symm : M_f⁻¹ᵀ = M_f⁻¹ := Matrix.IsSymm.inv hMf_symm
    have ht := congrArg Matrix.transpose hleft
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hMf_inv_symm, hMc_inv_symm,
      Matrix.mul_assoc] at ht
    simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using ht
  have hboth : coupledKLProjection P M_c M_f Psi * M_f⁻¹ *
      (coupledKLProjection P M_c M_f Psi)ᵀ =
      (P * Psi) * (Psiᵀ * M_c⁻¹ * Psi) * (P * Psi)ᵀ := by
    rw [hleft]
    have hMc_inv_symm : M_c⁻¹ᵀ = M_c⁻¹ := Matrix.IsSymm.inv hMc_symm
    have hQhat_symm : (klModalProjection Psi)ᵀ = klModalProjection Psi := by
      simp [klModalProjection, Matrix.transpose_mul]
    have h1 : (P * Psi) * (Psiᵀ * M_c⁻¹ * Psi) * (P * Psi)ᵀ =
        P * (klModalProjection Psi * M_c⁻¹) * Pᵀ := by
      calc
        (P * Psi) * (Psiᵀ * M_c⁻¹ * Psi) * (P * Psi)ᵀ
            = P * (klModalProjection Psi * (M_c⁻¹ * klModalProjection Psi)) * Pᵀ := by
              unfold klModalProjection
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = P * (klModalProjection Psi * (klModalProjection Psi * M_c⁻¹)) * Pᵀ := by
              rw [hcomm]
        _ = P * (klModalProjection Psi * M_c⁻¹) * Pᵀ := by
              rw [← Matrix.mul_assoc (klModalProjection Psi), hQhat_idem]
    rw [h1]
    unfold coupledKLProjection
    rw [galerkinRestriction_def]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hMf_symm.eq, hMc_inv_symm,
      hQhat_symm, Matrix.mul_assoc]
    calc
      P * (klModalProjection Psi * (M_c⁻¹ * (Pᵀ * (M_f * (P * (M_c⁻¹ *
          (klModalProjection Psi * Pᵀ)))))))
          = P * (klModalProjection Psi * ((M_c⁻¹ * ((Pᵀ * M_f * P) * M_c⁻¹)) *
              (klModalProjection Psi * Pᵀ))) := by
            simp only [Matrix.mul_assoc]
      _ = P * (klModalProjection Psi * ((M_c⁻¹ * (M_c * M_c⁻¹)) *
            (klModalProjection Psi * Pᵀ))) := by
            rw [hGalerkin]
      _ = P * (klModalProjection Psi * (M_c⁻¹ * klModalProjection Psi)) * Pᵀ := by
            rw [Matrix.mul_nonsing_inv M_c hunit_c, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = P * (klModalProjection Psi * (klModalProjection Psi * M_c⁻¹)) * Pᵀ := by
            rw [hcomm]
      _ = P * (klModalProjection Psi * (M_c⁻¹ * Pᵀ)) := by
            rw [← Matrix.mul_assoc (klModalProjection Psi), hQhat_idem]
            simp only [Matrix.mul_assoc]
  exact ⟨hleft, hright, hboth⟩

/-- Coupled KL–SPDE white-noise decomposition in full-space square-root form
$\widetilde{\mathcal{W}}_L = P \mathcal{M}_\ell^{-1/2}\widehat{\Psi}\widehat{\xi} +
(I - P \widehat{\Psi}\widehat{\Psi}^T \Pi_{\mathcal{M}})\mathcal{W}_L$
(Eq. (24), `formulation.tex`, lines 289–291). -/
def coupledKLWhiteNoiseComplete (P : Matrix ι_f ι_c ℝ)
    (M_c : Matrix ι_c ι_c ℝ) (M_f : Matrix ι_f ι_f ℝ) (Psi : Matrix ι_c ι_m ℝ)
    (ξ_hat : EuclideanSpace ℝ ι_m) (ξ_f : EuclideanSpace ℝ ι_f) : EuclideanSpace ℝ ι_f :=
  (P * CFC.sqrt M_c⁻¹ * Psi).toEuclideanLin ξ_hat +
    (1 - coupledKLProjection P M_c M_f Psi).toEuclideanLin
      ((M_f⁻¹ * CFC.sqrt M_f).toEuclideanLin ξ_f)

/-- Coupled KL–SPDE white-noise decomposition in reduced $m \times m$ modal square-root form
$\widetilde{\mathcal{W}}_L = P \widehat{\Psi} \widehat{\mathcal{M}}_\ell^{-1/2}\widehat{\xi} +
(I - P \widehat{\Psi}\widehat{\Psi}^T \Pi_{\mathcal{M}})\mathcal{W}_L$ with
$\widehat{\mathcal{M}}_\ell^{-1/2} = \widehat{\Psi}^T \mathcal{M}_\ell^{-1/2} \widehat{\Psi}$
(Eq. (25), `formulation.tex`, lines 297–299). -/
def coupledKLWhiteNoiseAlt (P : Matrix ι_f ι_c ℝ)
    (M_c : Matrix ι_c ι_c ℝ) (M_f : Matrix ι_f ι_f ℝ) (Psi : Matrix ι_c ι_m ℝ)
    (ξ_hat : EuclideanSpace ℝ ι_m) (ξ_f : EuclideanSpace ℝ ι_f) : EuclideanSpace ℝ ι_f :=
  (P * Psi * (Psiᵀ * CFC.sqrt M_c⁻¹ * Psi)).toEuclideanLin ξ_hat +
    (1 - coupledKLProjection P M_c M_f Psi).toEuclideanLin
      ((M_f⁻¹ * CFC.sqrt M_f).toEuclideanLin ξ_f)

/-- Equivalence of the full-space and reduced modal forms (Eqs. (24)–(25), `formulation.tex`,
lines 290–299) whenever $\widehat{\mathcal{Q}}$ commutes with $\mathcal{M}_\ell^{-1/2}$ and
$\widehat{\Psi}^T \widehat{\Psi} = I_m$. -/
theorem coupledKLWhiteNoiseComplete_eq_alt (P : Matrix ι_f ι_c ℝ)
    (M_c : Matrix ι_c ι_c ℝ) (M_f : Matrix ι_f ι_f ℝ)
    {Psi : Matrix ι_c ι_m ℝ} (hPsi : Psiᵀ * Psi = 1)
    (hcomm_sqrt : klModalProjection Psi * CFC.sqrt M_c⁻¹ =
      CFC.sqrt M_c⁻¹ * klModalProjection Psi)
    (ξ_hat : EuclideanSpace ℝ ι_m) (ξ_f : EuclideanSpace ℝ ι_f) :
    coupledKLWhiteNoiseComplete P M_c M_f Psi ξ_hat ξ_f =
      coupledKLWhiteNoiseAlt P M_c M_f Psi ξ_hat ξ_f := by
  have hmat : P * Psi * (Psiᵀ * CFC.sqrt M_c⁻¹ * Psi) = P * CFC.sqrt M_c⁻¹ * Psi := by
    calc
      P * Psi * (Psiᵀ * CFC.sqrt M_c⁻¹ * Psi)
          = P * (klModalProjection Psi * CFC.sqrt M_c⁻¹) * Psi := by
            unfold klModalProjection
            simp only [Matrix.mul_assoc]
      _ = P * (CFC.sqrt M_c⁻¹ * klModalProjection Psi) * Psi := by rw [hcomm_sqrt]
      _ = P * CFC.sqrt M_c⁻¹ * Psi * (Psiᵀ * Psi) := by
            unfold klModalProjection
            simp only [Matrix.mul_assoc]
      _ = P * CFC.sqrt M_c⁻¹ * Psi := by rw [hPsi, Matrix.mul_one]
  simp only [coupledKLWhiteNoiseComplete, coupledKLWhiteNoiseAlt, hmat]

/-- The coupled KL–SPDE white noise $\widetilde{\mathcal{W}}_L$ has exact law
$\mathcal{N}(0, \mathcal{M}_L^{-1})$, guaranteeing ergodicity and unbiasedness across the full
fine space $\Theta_L$ (`formulation.tex`, lines 288–299). -/
theorem hasLaw_coupledKLWhiteNoise {Prob : Measure Ω}
    {ξ_hat : Ω → EuclideanSpace ℝ ι_m} {ξ_f : Ω → EuclideanSpace ℝ ι_f}
    {M_c : Matrix ι_c ι_c ℝ} {M_f : Matrix ι_f ι_f ℝ}
    (hMc : M_c.PosDef) (hMf : M_f.PosDef)
    (hξhat : HasLaw ξ_hat (multivariateGaussian 0 1) Prob)
    (hξf : HasLaw ξ_f (multivariateGaussian 0 1) Prob)
    (hindep : IndepFun ξ_hat ξ_f Prob)
    {P : Matrix ι_f ι_c ℝ} (hGalerkin : Pᵀ * M_f * P = M_c)
    {Psi : Matrix ι_c ι_m ℝ} (hPsi : Psiᵀ * Psi = 1)
    (hcomm : klModalProjection Psi * M_c⁻¹ = M_c⁻¹ * klModalProjection Psi)
    (hcomm_sqrt : klModalProjection Psi * CFC.sqrt M_c⁻¹ =
      CFC.sqrt M_c⁻¹ * klModalProjection Psi) :
    HasLaw (fun ω ↦ coupledKLWhiteNoiseComplete P M_c M_f Psi (ξ_hat ω) (ξ_f ω))
      (multivariateGaussian 0 M_f⁻¹) Prob := by
  let Q_L := coupledKLProjection P M_c M_f Psi
  let L_c : Matrix ι_f ι_m ℝ := P * CFC.sqrt M_c⁻¹ * Psi
  let L_f : Matrix ι_f ι_f ℝ := (1 - Q_L) * (M_f⁻¹ * CFC.sqrt M_f)
  have hfun : (fun ω ↦ coupledKLWhiteNoiseComplete P M_c M_f Psi (ξ_hat ω) (ξ_f ω)) =
      fun ω ↦ L_c.toEuclideanLin (ξ_hat ω) + L_f.toEuclideanLin (ξ_f ω) := by
    ext ω r
    simp only [coupledKLWhiteNoiseComplete, L_c, L_f, Q_L, Pi.add_apply, WithLp.ofLp_add]
    change ((P * CFC.sqrt M_c⁻¹ * Psi) *ᵥ (ξ_hat ω).ofLp) r +
        ((1 - coupledKLProjection P M_c M_f Psi) *ᵥ
          ((M_f⁻¹ * CFC.sqrt M_f) *ᵥ (ξ_f ω).ofLp)) r =
      ((P * CFC.sqrt M_c⁻¹ * Psi) *ᵥ (ξ_hat ω).ofLp) r +
        (((1 - coupledKLProjection P M_c M_f Psi) * (M_f⁻¹ * CFC.sqrt M_f)) *ᵥ (ξ_f ω).ofLp) r
    rw [mulVec_mulVec]
  have hMc_sqrt_sq : CFC.sqrt M_c⁻¹ * (CFC.sqrt M_c⁻¹)ᵀ = M_c⁻¹ :=
    hMc.inv.posSemidef.sqrt_mul_transpose_sqrt
  have hQhat_idem := klModalProjection_mul_self hPsi
  have hLc_cov : L_c * L_cᵀ = (P * Psi) * (Psiᵀ * M_c⁻¹ * Psi) * (P * Psi)ᵀ := by
    calc
      (P * CFC.sqrt M_c⁻¹ * Psi) * (P * CFC.sqrt M_c⁻¹ * Psi)ᵀ
          = P * (CFC.sqrt M_c⁻¹ * klModalProjection Psi) * (CFC.sqrt M_c⁻¹)ᵀ * Pᵀ := by
            unfold klModalProjection
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = P * (klModalProjection Psi * CFC.sqrt M_c⁻¹) * (CFC.sqrt M_c⁻¹)ᵀ * Pᵀ := by
            rw [← hcomm_sqrt]
      _ = P * (klModalProjection Psi * (CFC.sqrt M_c⁻¹ * (CFC.sqrt M_c⁻¹)ᵀ)) * Pᵀ := by
            simp only [Matrix.mul_assoc]
      _ = P * klModalProjection Psi * M_c⁻¹ * Pᵀ := by
            rw [hMc_sqrt_sq]
            simp only [Matrix.mul_assoc]
      _ = P * (klModalProjection Psi * klModalProjection Psi) * M_c⁻¹ * Pᵀ := by
            rw [hQhat_idem]
      _ = P * (klModalProjection Psi * (klModalProjection Psi * M_c⁻¹)) * Pᵀ := by
            simp only [Matrix.mul_assoc]
      _ = P * (klModalProjection Psi * (M_c⁻¹ * klModalProjection Psi)) * Pᵀ := by
            rw [hcomm]
      _ = (P * Psi) * (Psiᵀ * M_c⁻¹ * Psi) * (P * Psi)ᵀ := by
            unfold klModalProjection
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hMf_fac : (M_f⁻¹ * CFC.sqrt M_f) * (M_f⁻¹ * CFC.sqrt M_f)ᵀ = M_f⁻¹ := by
    have hsq := hMf.posSemidef.sqrt_mul_transpose_sqrt
    have hsymm : M_f⁻¹ᵀ = M_f⁻¹ := Matrix.IsSymm.inv hMf.posSemidef.isHermitian
    calc
      (M_f⁻¹ * CFC.sqrt M_f) * (M_f⁻¹ * CFC.sqrt M_f)ᵀ
          = M_f⁻¹ * (CFC.sqrt M_f * (CFC.sqrt M_f)ᵀ) * M_f⁻¹ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = M_f⁻¹ * M_f * M_f⁻¹ := by rw [hsq, hsymm]
      _ = M_f⁻¹ := by
            rw [Matrix.nonsing_inv_mul M_f ((Matrix.isUnit_iff_isUnit_det M_f).mp hMf.isUnit),
              Matrix.one_mul]
  have hLf_cov : L_f * L_fᵀ = (1 - Q_L) * M_f⁻¹ * (1 - Q_L)ᵀ := by
    simp only [L_f, Matrix.transpose_mul, Matrix.mul_assoc]
    calc
      (1 - Q_L) * (M_f⁻¹ * (CFC.sqrt M_f * ((CFC.sqrt M_f)ᵀ * (M_f⁻¹ᵀ * (1 - Q_L)ᵀ))))
          = (1 - Q_L) * ((M_f⁻¹ * CFC.sqrt M_f) * (M_f⁻¹ * CFC.sqrt M_f)ᵀ) * (1 - Q_L)ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (1 - Q_L) * (M_f⁻¹ * (1 - Q_L)ᵀ) := by
            rw [hMf_fac]
            simp only [Matrix.mul_assoc]
  obtain ⟨hleft, hright, hboth⟩ := coupledKLProjection_cov_identities hGalerkin
    hMc.isUnit hMf.isUnit hMc.posSemidef.isHermitian hMf.posSemidef.isHermitian hPsi hcomm
  have hcov : L_c * (1 : Matrix ι_m ι_m ℝ) * L_cᵀ + L_f * (1 : Matrix ι_f ι_f ℝ) * L_fᵀ =
      M_f⁻¹ := by
    rw [Matrix.mul_one, Matrix.mul_one, hLc_cov, hLf_cov]
    have h2 : (1 - Q_L) * M_f⁻¹ * (1 - Q_L)ᵀ =
        M_f⁻¹ - Q_L * M_f⁻¹ - M_f⁻¹ * Q_Lᵀ + Q_L * M_f⁻¹ * Q_Lᵀ := by
      simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one]
      abel
    change (P * Psi) * (Psiᵀ * M_c⁻¹ * Psi) * (P * Psi)ᵀ +
        (1 - Q_L) * M_f⁻¹ * (1 - Q_L)ᵀ = M_f⁻¹
    rw [h2, hboth, hleft, hright]
    abel
  rw [hfun, ← hcov]
  exact hasLaw_add_toEuclideanLin_of_indepFun hξhat Matrix.PosSemidef.one
    hξf Matrix.PosSemidef.one hindep L_c L_f

/-- Fine-level coupled KL–SPDE field realization
$\widetilde{\theta}_L = -g \mathcal{A}_L^{-1}\mathcal{M}_L \widetilde{\mathcal{W}}_L$. -/
def coupledKLSPDESample (g : ℝ) (P : Matrix ι_f ι_c ℝ)
    (A_f M_f : Matrix ι_f ι_f ℝ) (M_c : Matrix ι_c ι_c ℝ) (Psi : Matrix ι_c ι_m ℝ)
    (ξ_hat : EuclideanSpace ℝ ι_m) (ξ_f : EuclideanSpace ℝ ι_f) : EuclideanSpace ℝ ι_f :=
  ((-g) • (A_f⁻¹ * M_f)).toEuclideanLin (coupledKLWhiteNoiseComplete P M_c M_f Psi ξ_hat ξ_f)

/-- The coupled KL–SPDE sample $\widetilde{\theta}_L$ draws from the exact target fine-level
Gaussian distribution $\mathcal{N}(0, g^2 \mathcal{A}_L^{-1}\mathcal{M}_L\mathcal{A}_L^{-T})$. -/
theorem hasLaw_coupledKLSPDESample {Prob : Measure Ω}
    {ξ_hat : Ω → EuclideanSpace ℝ ι_m} {ξ_f : Ω → EuclideanSpace ℝ ι_f}
    {M_c : Matrix ι_c ι_c ℝ} {M_f : Matrix ι_f ι_f ℝ}
    (hMc : M_c.PosDef) (hMf : M_f.PosDef)
    (hξhat : HasLaw ξ_hat (multivariateGaussian 0 1) Prob)
    (hξf : HasLaw ξ_f (multivariateGaussian 0 1) Prob)
    (hindep : IndepFun ξ_hat ξ_f Prob)
    {P : Matrix ι_f ι_c ℝ} (hGalerkin : Pᵀ * M_f * P = M_c)
    {Psi : Matrix ι_c ι_m ℝ} (hPsi : Psiᵀ * Psi = 1)
    (hcomm : klModalProjection Psi * M_c⁻¹ = M_c⁻¹ * klModalProjection Psi)
    (hcomm_sqrt : klModalProjection Psi * CFC.sqrt M_c⁻¹ =
      CFC.sqrt M_c⁻¹ * klModalProjection Psi)
    (g : ℝ) (A_f : Matrix ι_f ι_f ℝ) :
    HasLaw (fun ω ↦ coupledKLSPDESample g P A_f M_f M_c Psi (ξ_hat ω) (ξ_f ω))
      (multivariateGaussian 0 (g ^ 2 • (A_f⁻¹ * M_f * A_f⁻¹ᵀ))) Prob := by
  have hW := hasLaw_coupledKLWhiteNoise hMc hMf hξhat hξf hindep hGalerkin hPsi hcomm hcomm_sqrt
  have hcov : ((-g) • (A_f⁻¹ * M_f)) * M_f⁻¹ * ((-g) • (A_f⁻¹ * M_f))ᵀ =
      g ^ 2 • (A_f⁻¹ * M_f * A_f⁻¹ᵀ) := by
    have hsymm : M_fᵀ = M_f := hMf.posSemidef.isHermitian.eq
    simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hsymm, Matrix.mul_assoc]
    have hunit := (Matrix.isUnit_iff_isUnit_det M_f).mp hMf.isUnit
    have h1 : (-g) * -g = g ^ 2 := by ring
    rw [h1]
    congr 1
    calc
      A_f⁻¹ * (M_f * (M_f⁻¹ * (M_f * A_f⁻¹ᵀ)))
          = A_f⁻¹ * ((M_f * M_f⁻¹) * (M_f * A_f⁻¹ᵀ)) := by simp only [Matrix.mul_assoc]
      _ = A_f⁻¹ * (M_f * A_f⁻¹ᵀ) := by
            rw [Matrix.mul_nonsing_inv M_f hunit, Matrix.one_mul]
  have hpush := hasLaw_toEuclideanLin_multivariateGaussian hW hMf.inv.posSemidef
    ((-g) • (A_f⁻¹ * M_f))
  simpa only [coupledKLSPDESample, map_zero, hcov] using hpush

end CoupledKLMultigrid

end Papers.arxiv_2503_13830
