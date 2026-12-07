module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basheer Joudeh, Boris Škorić, "Numerical
   evaluation of Gaussian mixture entropy", arXiv:2503.14047 (v2),
   https://arxiv.org/abs/2503.14047. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.InformationTheory.Entropy.GaussianBoltzmann
public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate

/-!
# Gaussian Product Integrals, Multinomial Mixture Power Sums, and Polynomial Entropy Approximations

This module formalizes Section 1, Section 2.1, Appendix A, and Appendix B (plus the $a = 1$
evaluation from Appendix C, Eq. (44)) of Basheer Joudeh and Boris Škorić, *"Numerical evaluation
of Gaussian mixture entropy"* (`arXiv:2503.14047v2`).

Given a $q$-component multivariate Gaussian mixture on `EuclideanSpace ℝ ι` with simplex weights
`p : Convexity.StdSimplex ℝ≥0 κ`, component means `w : κ → EuclideanSpace ℝ ι`, and
positive-definite covariance matrices `K : κ → Matrix ι ι ℝ`, the mixture probability density is
`TauCeti.Probability.multivariateGaussianMixturePDFReal p w K`. We derive the closed-form integral
of any product of integer powers of the component Gaussian densities (Lemma 1, Eq. (5)–(8),
Appendix A) and combine it with the multinomial expansion of $f_{\mathbf{X}}(\mathbf{x})^a$
(Appendix B, Eq. (33)) to obtain the closed-form polynomial differential entropy approximation
$\bar{h}_{\vec{c}, m}(\mathbf{X})$ (Corollary 1, Eq. (9)).
-/

@[expose] public section

namespace Papers.arxiv_2503_14047

open Convexity MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal Matrix RealInnerProductSpace

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-! ### Section 2.1 & Appendix A: Combined Precision, Covariance, Mean, and $D(\hat{t})$ -/
/-- Combined precision matrix $M^{-1} = \sum_{j \in \kappa} t_j K_j^{-1}$ (Eq. (5)). -/
noncomputable def precisionSum (K : κ → Matrix ι ι ℝ) (t : κ → ℕ) : Matrix ι ι ℝ :=
  ∑ j : κ, (t j : ℝ) • (K j)⁻¹
/-- Definitional unfolding of `precisionSum`. -/
theorem precisionSum_def (K : κ → Matrix ι ι ℝ) (t : κ → ℕ) :
    precisionSum K t = ∑ j : κ, (t j : ℝ) • (K j)⁻¹ := rfl
/-- At the zero exponent vector $t = 0$, `precisionSum K 0 = 0`. -/
@[simp, grind =]
theorem precisionSum_zero (K : κ → Matrix ι ι ℝ) : precisionSum K 0 = 0 := by
  simp [precisionSum_def]
/-- Combined covariance matrix $M = \left(\sum_{j \in \kappa} t_j K_j^{-1}\right)^{-1}$
(Eq. (5)). -/
noncomputable def combinedCov (K : κ → Matrix ι ι ℝ) (t : κ → ℕ) : Matrix ι ι ℝ :=
  (precisionSum K t)⁻¹
/-- Definitional unfolding of `combinedCov`. -/
theorem combinedCov_def (K : κ → Matrix ι ι ℝ) (t : κ → ℕ) :
    combinedCov K t = (precisionSum K t)⁻¹ := rfl
/-- Combined mean vector $\bm{\mu} = \sum_{j \in \kappa} t_j M K_j^{-1} \mathbf{w}_j$ (Eq. (6)). -/
noncomputable def combinedMean (w : κ → EuclideanSpace ℝ ι) (K : κ → Matrix ι ι ℝ)
    (t : κ → ℕ) : EuclideanSpace ℝ ι :=
  ∑ j : κ, (t j : ℝ) • (combinedCov K t).toEuclideanLin ((K j)⁻¹.toEuclideanLin (w j))
/-- Definitional unfolding of `combinedMean`. -/
theorem combinedMean_def (w : κ → EuclideanSpace ℝ ι) (K : κ → Matrix ι ι ℝ) (t : κ → ℕ) :
    combinedMean w K t =
      ∑ j : κ, (t j : ℝ) • (combinedCov K t).toEuclideanLin ((K j)⁻¹.toEuclideanLin (w j)) := rfl
/-- Factoring $M = \mathrm{combinedCov}\ K\ t$ out of the sum in `combinedMean` (Eq. (6)). -/
theorem combinedMean_eq_toEuclideanLin_sum (w : κ → EuclideanSpace ℝ ι)
    (K : κ → Matrix ι ι ℝ) (t : κ → ℕ) :
    combinedMean w K t =
      (combinedCov K t).toEuclideanLin (∑ j : κ, (t j : ℝ) • (K j)⁻¹.toEuclideanLin (w j)) := by
  rw [combinedMean_def, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (LinearMap.map_smul _ _ _).symm
/-- Closed-form Gaussian product integral coefficient $D(\hat{t})$ (Lemma 1, Eq. (8)). -/
noncomputable def gaussianProductCoeff (w : κ → EuclideanSpace ℝ ι)
    (K : κ → Matrix ι ι ℝ) (t : κ → ℕ) : ℝ :=
  (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) * ((∑ i : κ, (t i : ℝ)) - 1) / 2) *
    (∏ i : κ, (K i).det ^ (-(t i : ℝ) / 2)) * (combinedCov K t).det ^ ((1 : ℝ) / 2) *
    Real.exp (-(1 / 2 : ℝ) *
      ((∑ l : κ, (t l : ℝ) * ⟪w l, (K l)⁻¹.toEuclideanLin (w l)⟫) -
        ⟪combinedMean w K t, (precisionSum K t).toEuclideanLin (combinedMean w K t)⟫))
/-- Definitional unfolding of `gaussianProductCoeff`. -/
theorem gaussianProductCoeff_def (w : κ → EuclideanSpace ℝ ι)
    (K : κ → Matrix ι ι ℝ) (t : κ → ℕ) :
    gaussianProductCoeff w K t =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) * ((∑ i : κ, (t i : ℝ)) - 1) / 2) *
        (∏ i : κ, (K i).det ^ (-(t i : ℝ) / 2)) * (combinedCov K t).det ^ ((1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) *
          ((∑ l : κ, (t l : ℝ) * ⟪w l, (K l)⁻¹.toEuclideanLin (w l)⟫) -
            ⟪combinedMean w K t, (precisionSum K t).toEuclideanLin (combinedMean w K t)⟫)) := rfl

/-! ### Positive Definiteness and Algebraic Identities for $M^{-1}$, $M$, and $\bm{\mu}$ -/
private lemma posSemidef_natCast_smul_inv {A : Matrix ι ι ℝ} (hA : A.PosDef) (n : ℕ) :
    ((n : ℝ) • A⁻¹).PosSemidef := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Matrix.PosSemidef.zero]
  · exact (hA.inv.smul (Nat.cast_pos.mpr hn)).posSemidef
/-- Positive definiteness of `precisionSum K t` ($M^{-1} = \sum_j t_j K_j^{-1}$) whenever every
component covariance $K_j$ is positive definite and $\sum_j t_j > 0$. -/
theorem posDef_precisionSum {K : κ → Matrix ι ι ℝ} {t : κ → ℕ}
    (hK : ∀ j, (K j).PosDef) (ht : 0 < ∑ j : κ, t j) : (precisionSum K t).PosDef := by
  classical
  obtain ⟨j₀, hj₀_mem, hj₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht.ne'
  rw [precisionSum_def, ← Finset.add_sum_erase Finset.univ _ hj₀_mem]
  have hj₀_pos : 0 < (t j₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj₀_ne)
  exact ((hK j₀).inv.smul hj₀_pos).add_posSemidef
    (Matrix.posSemidef_sum _ fun j _ ↦ posSemidef_natCast_smul_inv (hK j) (t j))
/-- Positive definiteness of `combinedCov K t` ($M = (M^{-1})^{-1}$) whenever every component
covariance $K_j$ is positive definite and $\sum_j t_j > 0$. -/
theorem posDef_combinedCov {K : κ → Matrix ι ι ℝ} {t : κ → ℕ}
    (hK : ∀ j, (K j).PosDef) (ht : 0 < ∑ j : κ, t j) : (combinedCov K t).PosDef :=
  (posDef_precisionSum hK ht).inv
/-- The inverse of `combinedCov K t` is `precisionSum K t` whenever $\forall j, K_j \succ 0$ and
$\sum_j t_j > 0$. -/
theorem combinedCov_inv {K : κ → Matrix ι ι ℝ} {t : κ → ℕ}
    (hK : ∀ j, (K j).PosDef) (ht : 0 < ∑ j : κ, t j) :
    (combinedCov K t)⁻¹ = precisionSum K t :=
  Matrix.nonsing_inv_nonsing_inv _ (posDef_precisionSum hK ht).det_pos.ne'.isUnit
/-- Left-inverse identity $M^{-1} M = I$ (`precisionSum K t * combinedCov K t = 1`). -/
theorem precisionSum_mul_combinedCov {K : κ → Matrix ι ι ℝ} {t : κ → ℕ}
    (hK : ∀ j, (K j).PosDef) (ht : 0 < ∑ j : κ, t j) :
    precisionSum K t * combinedCov K t = 1 :=
  Matrix.mul_nonsing_inv _ (posDef_precisionSum hK ht).det_pos.ne'.isUnit
/-- Right-inverse identity $M M^{-1} = I$ (`combinedCov K t * precisionSum K t = 1`). -/
theorem combinedCov_mul_precisionSum {K : κ → Matrix ι ι ℝ} {t : κ → ℕ}
    (hK : ∀ j, (K j).PosDef) (ht : 0 < ∑ j : κ, t j) :
    combinedCov K t * precisionSum K t = 1 :=
  Matrix.nonsing_inv_mul _ (posDef_precisionSum hK ht).det_pos.ne'.isUnit
/-- Applying $M^{-1} = \mathrm{precisionSum}\ K\ t$ to $\bm{\mu} = \mathrm{combinedMean}\ w\ K\ t$
recovers the precision-weighted mean sum $\sum_{j \in \kappa} t_j K_j^{-1} \mathbf{w}_j$. -/
theorem toEuclideanLin_precisionSum_combinedMean (w : κ → EuclideanSpace ℝ ι)
    {K : κ → Matrix ι ι ℝ} {t : κ → ℕ} (hK : ∀ j, (K j).PosDef) (ht : 0 < ∑ j : κ, t j) :
    (precisionSum K t).toEuclideanLin (combinedMean w K t) =
      ∑ j : κ, (t j : ℝ) • (K j)⁻¹.toEuclideanLin (w j) := by
  rw [combinedMean_eq_toEuclideanLin_sum]
  set v : EuclideanSpace ℝ ι := ∑ j : κ, (t j : ℝ) • (K j)⁻¹.toEuclideanLin (w j)
  have hmul : (precisionSum K t).toEuclideanLin ((combinedCov K t).toEuclideanLin v) =
      (precisionSum K t * combinedCov K t).toEuclideanLin v := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hmul, precisionSum_mul_combinedCov hK ht]; simp
/-- **Appendix A, Eq. (32)**: alternative representation of the quadratic form
$\langle \bm{\mu}, M^{-1} \bm{\mu} \rangle = \langle \sum_j t_j K_j^{-1} \mathbf{w}_j,
M \sum_l t_l K_l^{-1} \mathbf{w}_l \rangle$. -/
theorem inner_combinedMean_precisionSum_eq (w : κ → EuclideanSpace ℝ ι)
    {K : κ → Matrix ι ι ℝ} {t : κ → ℕ} (hK : ∀ j, (K j).PosDef) (ht : 0 < ∑ j : κ, t j) :
    ⟪combinedMean w K t, (precisionSum K t).toEuclideanLin (combinedMean w K t)⟫ =
      ⟪∑ j : κ, (t j : ℝ) • (K j)⁻¹.toEuclideanLin (w j),
        (combinedCov K t).toEuclideanLin
          (∑ l : κ, (t l : ℝ) • (K l)⁻¹.toEuclideanLin (w l))⟫ := by
  rw [toEuclideanLin_precisionSum_combinedMean w hK ht,
    combinedMean_eq_toEuclideanLin_sum, real_inner_comm]
/-- Strict positivity of `gaussianProductCoeff w K t` ($D(\hat{t}) > 0$) whenever every component
covariance $K_j$ is positive definite and $\sum_j t_j > 0$. -/
theorem gaussianProductCoeff_pos (w : κ → EuclideanSpace ℝ ι)
    {K : κ → Matrix ι ι ℝ} {t : κ → ℕ} (hK : ∀ j, (K j).PosDef) (ht : 0 < ∑ j : κ, t j) :
    0 < gaussianProductCoeff w K t := by
  rw [gaussianProductCoeff_def]
  have hM : 0 < (combinedCov K t).det := (posDef_combinedCov hK ht).det_pos
  have hprod : 0 < ∏ i : κ, (K i).det ^ (-(t i : ℝ) / 2) :=
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hK i).det_pos _
  positivity
/-- Nonnegativity of `gaussianProductCoeff w K t` whenever every $K_j$ is positive definite. -/
theorem gaussianProductCoeff_nonneg (w : κ → EuclideanSpace ℝ ι)
    {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef) (t : κ → ℕ) :
    0 ≤ gaussianProductCoeff w K t := by
  rw [gaussianProductCoeff_def]
  have hM : 0 ≤ (combinedCov K t).det := by
    rcases Nat.eq_zero_or_pos (∑ j : κ, t j) with h0 | hpos
    · have ht0 : t = 0 := funext fun j ↦ Finset.sum_eq_zero_iff.mp h0 j (Finset.mem_univ j)
      rw [ht0, combinedCov_def, precisionSum_zero, Matrix.inv_zero]
      rcases isEmpty_or_nonempty ι with hι | hι <;> simp [Matrix.det_zero]
    · exact (posDef_combinedCov hK hpos).det_pos.le
  have hprod : 0 ≤ ∏ i : κ, (K i).det ^ (-(t i : ℝ) / 2) :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hK i).det_pos.le _
  positivity

/-! ### Appendix A, Eq. (30)–(31) & Lemma 1: Pointwise Factorization and Product Integral -/
private lemma inner_toEuclideanLin_symm {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ ι) : ⟪u, A.toEuclideanLin v⟫ = ⟪v, A.toEuclideanLin u⟫ := by
  rw [real_inner_comm, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]
private lemma inner_sub_toEuclideanLin_sub {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u - v, A.toEuclideanLin (u - v)⟫ =
      ⟪u, A.toEuclideanLin u⟫ - 2 * ⟪u, A.toEuclideanLin v⟫ + ⟪v, A.toEuclideanLin v⟫ := by
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, inner_toEuclideanLin_symm hA v u]
  ring
/-- **Appendix A, Eq. (30) quadratic completion in the exponent**. -/
theorem sum_inner_sub_eq_inner_sub_combinedMean (w : κ → EuclideanSpace ℝ ι)
    {K : κ → Matrix ι ι ℝ} {t : κ → ℕ} (hK : ∀ j, (K j).PosDef) (ht : 0 < ∑ j : κ, t j)
    (x : EuclideanSpace ℝ ι) :
    ∑ j : κ, (t j : ℝ) * ⟪x - w j, (K j)⁻¹.toEuclideanLin (x - w j)⟫ =
      ⟪x - combinedMean w K t, (precisionSum K t).toEuclideanLin (x - combinedMean w K t)⟫ +
        (∑ j : κ, (t j : ℝ) * ⟪w j, (K j)⁻¹.toEuclideanLin (w j)⟫) -
        ⟪combinedMean w K t, (precisionSum K t).toEuclideanLin (combinedMean w K t)⟫ := by
  have hquad : ⟪x, (precisionSum K t).toEuclideanLin x⟫ =
      ∑ j : κ, (t j : ℝ) * ⟪x, (K j)⁻¹.toEuclideanLin x⟫ := by
    rw [precisionSum_def, map_sum, LinearMap.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, inner_smul_right]
  have hlin : ⟪x, (precisionSum K t).toEuclideanLin (combinedMean w K t)⟫ =
      ∑ j : κ, (t j : ℝ) * ⟪x, (K j)⁻¹.toEuclideanLin (w j)⟫ := by
    rw [toEuclideanLin_precisionSum_combinedMean w hK ht, inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ inner_smul_right _ _ _
  have hexpand_lhs : ∑ j : κ, (t j : ℝ) * ⟪x - w j, (K j)⁻¹.toEuclideanLin (x - w j)⟫ =
      (∑ j : κ, (t j : ℝ) * ⟪x, (K j)⁻¹.toEuclideanLin x⟫) -
        2 * (∑ j : κ, (t j : ℝ) * ⟪x, (K j)⁻¹.toEuclideanLin (w j)⟫) +
        ∑ j : κ, (t j : ℝ) * ⟪w j, (K j)⁻¹.toEuclideanLin (w j)⟫ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sub_toEuclideanLin_sub (hK j).inv.isHermitian x (w j)]; ring
  rw [hexpand_lhs,
    inner_sub_toEuclideanLin_sub (posDef_precisionSum hK ht).isHermitian x (combinedMean w K t),
    hquad, hlin]; ring
/-- **Appendix A, Eq. (30)–(31) pointwise Gaussian product factorization**:
$\prod_{j \in \kappa} g_j(\mathbf{x})^{t_j} = D(\hat{t}) \, \mathcal{N}_{\bm{\mu}, M}(\mathbf{x})$
for positive-definite covariances $K_j$ and $\sum_j t_j > 0$. -/
theorem prod_multivariateGaussianPDFReal_pow_eq (w : κ → EuclideanSpace ℝ ι)
    {K : κ → Matrix ι ι ℝ} {t : κ → ℕ} (hK : ∀ j, (K j).PosDef) (ht : 0 < ∑ j : κ, t j)
    (x : EuclideanSpace ℝ ι) :
    ∏ j : κ, (multivariateGaussianPDFReal (w j) (K j) x) ^ (t j) =
      gaussianProductCoeff w K t *
        multivariateGaussianPDFReal (combinedMean w K t) (combinedCov K t) x := by
  have hM : 0 < (combinedCov K t).det := (posDef_combinedCov hK ht).det_pos
  have h2π :
      ∏ j : κ, ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2)) ^ (t j) =
        (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) * ((∑ i : κ, (t i : ℝ)) - 1) / 2) *
          (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) := by
    rw [Finset.prod_pow_eq_pow_sum, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity), Nat.cast_sum]
    congr 1; ring
  have hdet_prod :
      ∏ j : κ, ((K j).det ^ (-(1 : ℝ) / 2)) ^ (t j) =
        ∏ j : κ, (K j).det ^ (-(t j : ℝ) / 2) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hK j).det_pos.le]; congr 1; ring
  have hdet_M : (combinedCov K t).det ^ (-(1 : ℝ) / 2) =
      ((combinedCov K t).det ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg hM.le]; congr 1; ring
  have hdet_ne : (combinedCov K t).det ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
  have hexp :
      ∏ j : κ, Real.exp (-⟪x - w j, (K j)⁻¹.toEuclideanLin (x - w j)⟫ / 2) ^ (t j) =
        Real.exp (-(1 / 2 : ℝ) *
          ((∑ l : κ, (t l : ℝ) * ⟪w l, (K l)⁻¹.toEuclideanLin (w l)⟫) -
            ⟪combinedMean w K t, (precisionSum K t).toEuclideanLin (combinedMean w K t)⟫)) *
          Real.exp (-⟪x - combinedMean w K t,
            (combinedCov K t)⁻¹.toEuclideanLin (x - combinedMean w K t)⟫ / 2) := by
    have hpow : ∀ j : κ,
        Real.exp (-⟪x - w j, (K j)⁻¹.toEuclideanLin (x - w j)⟫ / 2) ^ (t j) =
          Real.exp (-(1 / 2 : ℝ) * ((t j : ℝ) * ⟪x - w j, (K j)⁻¹.toEuclideanLin (x - w j)⟫)) :=
      fun j ↦ by rw [← Real.exp_nat_mul]; congr 1; ring
    simp_rw [hpow]
    rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add, combinedCov_inv hK ht]
    congr 1; linarith [sum_inner_sub_eq_inner_sub_combinedMean w hK ht x]
  simp_rw [multivariateGaussianPDFReal_def, mul_pow, Finset.prod_mul_distrib,
    h2π, hdet_prod, hexp, gaussianProductCoeff_def, hdet_M]
  field_simp [hdet_ne]
private lemma integrable_multivariateGaussianPDFReal (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : Integrable (multivariateGaussianPDFReal μ S) volume := by
  have hlaw : multivariateGaussian μ S =
      volume.withDensity fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal μ S x) := by
    rw [multivariateGaussian_eq_withDensity hS μ, multivariateGaussianPDF_def]
  exact integrable_of_eq_withDensity hlaw (measurable_multivariateGaussianPDFReal μ S).aemeasurable
    (Filter.Eventually.of_forall (multivariateGaussianPDFReal_nonneg μ S))
private lemma integral_multivariateGaussianPDFReal_eq_one (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫ x : EuclideanSpace ℝ ι, multivariateGaussianPDFReal μ S x = 1 := by
  have hlaw : multivariateGaussian μ S =
      volume.withDensity fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal μ S x) := by
    rw [multivariateGaussian_eq_withDensity hS μ, multivariateGaussianPDF_def]
  have hlint :
      ∫⁻ x : EuclideanSpace ℝ ι, ENNReal.ofReal (multivariateGaussianPDFReal μ S x) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hlaw, measure_univ]
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (multivariateGaussianPDFReal_nonneg μ S))
    (measurable_multivariateGaussianPDFReal μ S).aestronglyMeasurable, hlint, ENNReal.toReal_one]
/-- Bochner integrability of $\mathbf{x} \mapsto \prod_{j \in \kappa} g_j(\mathbf{x})^{t_j}$
whenever $\forall j, K_j \succ 0$ and $\sum_j t_j > 0$. -/
theorem integrable_prod_multivariateGaussianPDFReal_pow (w : κ → EuclideanSpace ℝ ι)
    {K : κ → Matrix ι ι ℝ} {t : κ → ℕ} (hK : ∀ j, (K j).PosDef) (ht : 0 < ∑ j : κ, t j) :
    Integrable
      (fun x : EuclideanSpace ℝ ι ↦ ∏ j : κ, (multivariateGaussianPDFReal (w j) (K j) x) ^ (t j))
      volume :=
  ((integrable_multivariateGaussianPDFReal (combinedMean w K t)
    (posDef_combinedCov hK ht)).const_mul (gaussianProductCoeff w K t)).congr
    (Filter.Eventually.of_forall fun x ↦ (prod_multivariateGaussianPDFReal_pow_eq w hK ht x).symm)
/-- **Lemma 1** (`\label{productgausslemma}`, Eq. (7)):
$\int_{\mathbb{R}^n} \prod_{j \in \kappa} g_j(\mathbf{x})^{t_j} \, \mathrm{d}\mathbf{x} =
D(\hat{t})$. -/
theorem integral_prod_multivariateGaussianPDFReal_pow (w : κ → EuclideanSpace ℝ ι)
    {K : κ → Matrix ι ι ℝ} {t : κ → ℕ} (hK : ∀ j, (K j).PosDef) (ht : 0 < ∑ j : κ, t j) :
    ∫ x : EuclideanSpace ℝ ι, ∏ j : κ, (multivariateGaussianPDFReal (w j) (K j) x) ^ (t j) =
      gaussianProductCoeff w K t := by
  simp_rw [prod_multivariateGaussianPDFReal_pow_eq w hK ht]
  rw [integral_const_mul,
    integral_multivariateGaussianPDFReal_eq_one (combinedMean w K t) (posDef_combinedCov hK ht),
    mul_one]
/-- **Lemma 1** (`\label{productgausslemma}`, Eq. (7)) with explicit total exponent
$\sum_{j \in \kappa} t_j = a$ ($a > 0$). -/
theorem integral_prod_multivariateGaussianPDFReal_pow_of_sum_eq (w : κ → EuclideanSpace ℝ ι)
    {K : κ → Matrix ι ι ℝ} {t : κ → ℕ} {a : ℕ}
    (hK : ∀ j, (K j).PosDef) (ht : ∑ j : κ, t j = a) (ha : 0 < a) :
    ∫ x : EuclideanSpace ℝ ι, ∏ j : κ, (multivariateGaussianPDFReal (w j) (K j) x) ^ (t j) =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) * ((a : ℝ) - 1) / 2) *
        (∏ i : κ, (K i).det ^ (-(t i : ℝ) / 2)) * (combinedCov K t).det ^ ((1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) *
          ((∑ l : κ, (t l : ℝ) * ⟪w l, (K l)⁻¹.toEuclideanLin (w l)⟫) -
            ⟪combinedMean w K t, (precisionSum K t).toEuclideanLin (combinedMean w K t)⟫)) := by
  have ht_pos : 0 < ∑ j : κ, t j := ht ▸ ha
  rw [integral_prod_multivariateGaussianPDFReal_pow w hK ht_pos, gaussianProductCoeff_def,
    ← Nat.cast_sum, ht]

/-! ### Single-Unit Exponent $a = 1$ Specializations (Appendix C, Eq. (44)) -/
/-- At $t = e_{j_0}$ (`Pi.single j₀ 1`), `precisionSum` evaluates to $(K_{j_0})^{-1}$. -/
@[simp, grind =]
theorem precisionSum_single [DecidableEq κ] (K : κ → Matrix ι ι ℝ) (j₀ : κ) :
    precisionSum K (Pi.single j₀ 1) = (K j₀)⁻¹ := by
  rw [precisionSum_def, Fintype.sum_eq_single j₀]
  · simp
  · intro j hj; simp [Pi.single_eq_of_ne hj]
/-- At $t = e_{j_0}$, `combinedCov` evaluates to $K_{j_0}$ whenever $K_{j_0}$ is positive
definite. -/
@[simp, grind =]
theorem combinedCov_single [DecidableEq κ] {K : κ → Matrix ι ι ℝ} {j₀ : κ}
    (hK : (K j₀).PosDef) : combinedCov K (Pi.single j₀ 1) = K j₀ := by
  rw [combinedCov_def, precisionSum_single]
  exact Matrix.nonsing_inv_nonsing_inv _ hK.det_pos.ne'.isUnit
/-- At $t = e_{j_0}$, `combinedMean` evaluates to $\mathbf{w}_{j_0}$ whenever $K_{j_0}$ is positive
definite. -/
@[simp, grind =]
theorem combinedMean_single [DecidableEq κ] (w : κ → EuclideanSpace ℝ ι)
    {K : κ → Matrix ι ι ℝ} {j₀ : κ} (hK : (K j₀).PosDef) :
    combinedMean w K (Pi.single j₀ 1) = w j₀ := by
  rw [combinedMean_def, Fintype.sum_eq_single j₀]
  · simp only [Pi.single_eq_same, Nat.cast_one, one_smul, combinedCov_single hK]
    have hmul : (K j₀).toEuclideanLin ((K j₀)⁻¹.toEuclideanLin (w j₀)) =
        (K j₀ * (K j₀)⁻¹).toEuclideanLin (w j₀) := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hmul, Matrix.mul_nonsing_inv _ hK.det_pos.ne'.isUnit]; simp
  · intro j hj; simp [Pi.single_eq_of_ne hj]
/-- At $t = e_{j_0}$, `gaussianProductCoeff` evaluates to $1$ whenever $K_{j_0}$ is positive
definite. -/
@[simp, grind =]
theorem gaussianProductCoeff_single [DecidableEq κ] (w : κ → EuclideanSpace ℝ ι)
    {K : κ → Matrix ι ι ℝ} {j₀ : κ} (hK : (K j₀).PosDef) :
    gaussianProductCoeff w K (Pi.single j₀ 1) = 1 := by
  let t : κ → ℕ := Pi.single j₀ 1
  have hsum : ∑ i : κ, (t i : ℝ) = 1 := by
    rw [Fintype.sum_eq_single j₀]; · simp [t]
    intro i hi; simp [t, Pi.single_eq_of_ne hi]
  have hprod : ∏ i : κ, (K i).det ^ (-(t i : ℝ) / 2) = (K j₀).det ^ (-(1 : ℝ) / 2) := by
    rw [Fintype.prod_eq_single j₀]; · simp [t]
    intro i hi; simp [t, Pi.single_eq_of_ne hi]
  have hquad :
      ∑ l : κ, (t l : ℝ) * ⟪w l, (K l)⁻¹.toEuclideanLin (w l)⟫ =
        ⟪w j₀, (K j₀)⁻¹.toEuclideanLin (w j₀)⟫ := by
    rw [Fintype.sum_eq_single j₀]; · simp [t]
    intro l hl; simp [t, Pi.single_eq_of_ne hl]
  change gaussianProductCoeff w K t = 1
  rw [gaussianProductCoeff_def, hsum, sub_self, mul_zero, zero_div, Real.rpow_zero, one_mul,
    hprod, combinedCov_single hK, ← Real.rpow_add hK.det_pos,
    show -(1 : ℝ) / 2 + (1 : ℝ) / 2 = 0 by ring, Real.rpow_zero,
    one_mul, hquad, combinedMean_single w hK, precisionSum_single, sub_self, mul_zero,
    Real.exp_zero]
/-- Whenever $\sum_{i \in \kappa} t_i = 1$ and every $K_j$ is positive definite,
$D(\hat{t}) = 1$. -/
theorem gaussianProductCoeff_eq_one_of_sum_eq_one (w : κ → EuclideanSpace ℝ ι)
    {K : κ → Matrix ι ι ℝ} {t : κ → ℕ} (hK : ∀ j, (K j).PosDef) (ht : ∑ i : κ, t i = 1) :
    gaussianProductCoeff w K t = 1 := by
  classical
  have ht_pos : 0 < ∑ i : κ, t i := ht ▸ Nat.one_pos
  obtain ⟨j₀, hj₀_mem, hj₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht_pos.ne'
  have hsplit := Finset.add_sum_erase Finset.univ t hj₀_mem
  rw [ht] at hsplit
  have hj₀_ge : 1 ≤ t j₀ := Nat.pos_of_ne_zero hj₀_ne
  have hj₀_eq : t j₀ = 1 := by omega
  have herase_zero : ∑ i ∈ Finset.univ.erase j₀, t i = 0 := by omega
  have ht_single : t = Pi.single j₀ 1 := by
    ext i
    by_cases hi : i = j₀
    · subst hi; simp [hj₀_eq]
    · rw [Pi.single_eq_of_ne hi]
      exact Finset.sum_eq_zero_iff.mp herase_zero i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  rw [ht_single, gaussianProductCoeff_single w (hK j₀)]

/-! ### Appendix B & Corollary 1: Multinomial Mixture Power Integral and Entropy Approximation -/
/-- Multinomial sum for the $a$-th power integral $\int f_{\mathbf{X}}(\mathbf{x})^a \,
\mathrm{d}\mathbf{x}$ of a Gaussian mixture (Corollary 1, Eq. (9) and Appendix B, Eq. (33)). -/
noncomputable def mixturePowerIntegralSum (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) (K : κ → Matrix ι ι ℝ) (a : ℕ) : ℝ :=
  ∑ t ∈ @Finset.piAntidiag κ ℕ (Classical.decEq κ) _ _ _ Finset.univ a,
    (Nat.multinomial Finset.univ t : ℝ) * (∏ i : κ, (p.weights i : ℝ) ^ (t i)) *
      gaussianProductCoeff w K t
/-- Definitional unfolding of `mixturePowerIntegralSum`. -/
theorem mixturePowerIntegralSum_def [DecidableEq κ] (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) (K : κ → Matrix ι ι ℝ) (a : ℕ) :
    mixturePowerIntegralSum p w K a =
      ∑ t ∈ Finset.piAntidiag Finset.univ a,
        (Nat.multinomial Finset.univ t : ℝ) * (∏ i : κ, (p.weights i : ℝ) ^ (t i)) *
          gaussianProductCoeff w K t := by
  unfold mixturePowerIntegralSum; congr!
/-- Nonnegativity of `mixturePowerIntegralSum p w K a` whenever $\forall j, K_j \succ 0$. -/
theorem mixturePowerIntegralSum_nonneg (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef) (a : ℕ) :
    0 ≤ mixturePowerIntegralSum p w K a := by
  classical
  rw [mixturePowerIntegralSum_def]
  refine Finset.sum_nonneg fun t _ ↦ ?_
  have hcoeff : 0 ≤ gaussianProductCoeff w K t := gaussianProductCoeff_nonneg w hK t
  have hweights : 0 ≤ ∏ i : κ, (p.weights i : ℝ) ^ (t i) :=
    Finset.prod_nonneg fun i _ ↦ pow_nonneg (NNReal.coe_nonneg _) _
  positivity
/-- **Appendix C, Eq. (44)**: for $a = 1$, `mixturePowerIntegralSum p w K 1 = 1`. -/
@[simp, grind =]
theorem mixturePowerIntegralSum_one (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef) :
    mixturePowerIntegralSum p w K 1 = 1 := by
  classical
  rw [mixturePowerIntegralSum_def]
  have hterm :
      ∑ t ∈ Finset.piAntidiag Finset.univ 1,
          (Nat.multinomial Finset.univ t : ℝ) * (∏ i : κ, (p.weights i : ℝ) ^ (t i)) *
            gaussianProductCoeff w K t =
        ∑ t ∈ Finset.piAntidiag Finset.univ 1,
          (Nat.multinomial Finset.univ t : ℝ) * (∏ i : κ, (p.weights i : ℝ) ^ (t i)) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [gaussianProductCoeff_eq_one_of_sum_eq_one w hK (Finset.mem_piAntidiag.mp ht).1, mul_one]
  rw [hterm, ← Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun i : κ ↦ (p.weights i : ℝ)) 1,
    pow_one, ← NNReal.coe_sum]
  have hsum : ∑ i : κ, p.weights i = 1 := by simp
  rw [hsum, NNReal.coe_one]
/-- Pointwise multinomial expansion of the $a$-th power of a Gaussian mixture density (Appendix B,
first equality of Eq. (33)). -/
theorem multivariateGaussianMixturePDFReal_pow_eq [DecidableEq κ] (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    (a : ℕ) (x : EuclideanSpace ℝ ι) :
    (multivariateGaussianMixturePDFReal p w K x) ^ a =
      ∑ t ∈ Finset.piAntidiag Finset.univ a,
        (Nat.multinomial Finset.univ t : ℝ) * (∏ i : κ, (p.weights i : ℝ) ^ (t i)) *
          (∏ j : κ, (multivariateGaussianPDFReal (w j) (K j) x) ^ (t j)) := by
  rw [multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun k _ ↦ hK k) x,
    Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib, mul_assoc]
/-- Bochner integrability of $f_{\mathbf{X}}(\mathbf{x})^a$ for any positive integer $a > 0$
whenever every component covariance $K_j$ is positive definite. -/
theorem integrable_multivariateGaussianMixturePDFReal_pow (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {a : ℕ} (ha : 0 < a) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ (multivariateGaussianMixturePDFReal p w K x) ^ a)
      volume := by
  classical
  simp_rw [multivariateGaussianMixturePDFReal_pow_eq p w hK a]
  refine integrable_finsetSum _ fun t ht ↦ ?_
  have ht_pos : 0 < ∑ j : κ, t j := (Finset.mem_piAntidiag.mp ht).1 ▸ ha
  exact (integrable_prod_multivariateGaussianPDFReal_pow w hK ht_pos).const_mul _
/-- **Appendix B, Eq. (33)**: exact closed-form evaluation of the $a$-th mixture power integral
$\int_{\mathbb{R}^n} f_{\mathbf{X}}(\mathbf{x})^a \, \mathrm{d}\mathbf{x}$ for $a > 0$. -/
theorem integral_multivariateGaussianMixturePDFReal_pow (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {a : ℕ} (ha : 0 < a) :
    ∫ x : EuclideanSpace ℝ ι, (multivariateGaussianMixturePDFReal p w K x) ^ a =
      mixturePowerIntegralSum p w K a := by
  classical
  simp_rw [multivariateGaussianMixturePDFReal_pow_eq p w hK a]
  rw [integral_finsetSum _ fun t ht ↦ by
    have ht_pos : 0 < ∑ j : κ, t j := (Finset.mem_piAntidiag.mp ht).1 ▸ ha
    exact (integrable_prod_multivariateGaussianPDFReal_pow w hK ht_pos).const_mul _,
    mixturePowerIntegralSum_def]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht_pos : 0 < ∑ j : κ, t j := (Finset.mem_piAntidiag.mp ht).1 ▸ ha
  rw [integral_const_mul, integral_prod_multivariateGaussianPDFReal_pow w hK ht_pos]
/-- Closed-form order-$C$ polynomial differential entropy approximation
$\bar{h}_{\vec{c}, m}(\mathbf{X})$ (Corollary 1, Eq. (9)). -/
noncomputable def polyEntropyApprox (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) (K : κ → Matrix ι ι ℝ) (C : ℕ) (c : ℕ → ℝ) (m : ℝ) : ℝ :=
  -Real.log m + ∑ a ∈ Finset.Icc 1 C, c a * mixturePowerIntegralSum p w K a
/-- Definitional unfolding of `polyEntropyApprox`. -/
theorem polyEntropyApprox_def (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) (K : κ → Matrix ι ι ℝ) (C : ℕ) (c : ℕ → ℝ) (m : ℝ) :
    polyEntropyApprox p w K C c m =
      -Real.log m + ∑ a ∈ Finset.Icc 1 C, c a * mixturePowerIntegralSum p w K a := rfl
/-- Integral order-$C$ polynomial differential entropy approximation (Eq. (4)). -/
noncomputable def polyIntegralEntropyApprox (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) (K : κ → Matrix ι ι ℝ) (C : ℕ) (c : ℕ → ℝ) (m : ℝ) : ℝ :=
  -Real.log m + ∑ a ∈ Finset.Icc 1 C,
    c a * ∫ x : EuclideanSpace ℝ ι, (multivariateGaussianMixturePDFReal p w K x) ^ a
/-- Definitional unfolding of `polyIntegralEntropyApprox`. -/
theorem polyIntegralEntropyApprox_def (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) (K : κ → Matrix ι ι ℝ) (C : ℕ) (c : ℕ → ℝ) (m : ℝ) :
    polyIntegralEntropyApprox p w K C c m =
      -Real.log m + ∑ a ∈ Finset.Icc 1 C,
        c a * ∫ x : EuclideanSpace ℝ ι, (multivariateGaussianMixturePDFReal p w K x) ^ a := rfl
/-- **Corollary 1** (`\label{fpowerintegralcorr}`, Eq. (9)): the integral polynomial differential
entropy approximation (Eq. (4)) equals the closed-form multinomial approximation
`polyEntropyApprox` (Eq. (9)) whenever every component covariance $K_j$ is positive definite. -/
theorem polyIntegralEntropyApprox_eq_polyEntropyApprox (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    (C : ℕ) (c : ℕ → ℝ) (m : ℝ) :
    polyIntegralEntropyApprox p w K C c m = polyEntropyApprox p w K C c m := by
  rw [polyIntegralEntropyApprox_def, polyEntropyApprox_def]; congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_pos : 0 < a := Nat.pos_of_ne_zero (by have := (Finset.mem_Icc.mp ha).1; omega)
  rw [integral_multivariateGaussianMixturePDFReal_pow p w hK ha_pos]

/-! ### Section 1 & Section 2.1: Differential Entropy Identities and Residual Formula -/
/-- Expanded differential entropy formula for a nondegenerate multivariate Gaussian density
$\mathcal{N}_{\bm{\mu}, S}$:
$h(\mathcal{N}_{\bm{\mu}, S}) = \frac{1}{2} (n \ln(2 \pi e) + \ln \det S)$. -/
theorem shannonDiffEntropy_multivariateGaussianPDFReal_eq (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    InformationTheory.shannonDiffEntropy (multivariateGaussianPDFReal μ S) =
      (1 / 2 : ℝ) *
        ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi * Real.exp 1) + Real.log S.det) := by
  rw [InformationTheory.shannonDiffEntropy_def,
    InformationTheory.integral_multivariateGaussianPDFReal_mul_log μ hS]
  ring
/-- Differential entropy of a nondegenerate multivariate Gaussian density
$\mathcal{N}_{\bm{\mu}, S}$:
$h(\mathcal{N}_{\bm{\mu}, S}) = \frac{1}{2} \ln \det(2 \pi e S)$ (Section 1.1). -/
theorem shannonDiffEntropy_multivariateGaussianPDFReal (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    InformationTheory.shannonDiffEntropy (multivariateGaussianPDFReal μ S) =
      (1 / 2 : ℝ) * Real.log (((2 * Real.pi * Real.exp 1) • S).det) := by
  rw [shannonDiffEntropy_multivariateGaussianPDFReal_eq μ hS, Matrix.det_smul,
    Real.log_mul (pow_pos (by positivity) _).ne' hS.det_pos.ne', Real.log_pow]
/-- A nondegenerate multivariate Gaussian mixture density (`∀ j, (K j).PosDef`) is a Lebesgue
probability density (`InformationTheory.IsProbabilityDensity`). -/
theorem isProbabilityDensity_multivariateGaussianMixturePDFReal (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef) :
    InformationTheory.IsProbabilityDensity (multivariateGaussianMixturePDFReal p w K) := by
  refine ⟨multivariateGaussianMixturePDFReal_nonneg p w K,
    by simpa using integrable_multivariateGaussianMixturePDFReal_pow p w hK Nat.one_pos, ?_⟩
  have h1 := integral_multivariateGaussianMixturePDFReal_pow p w hK Nat.one_pos
  simpa [mixturePowerIntegralSum_one p w hK] using h1
private lemma multivariateGaussianPDFReal_le_at_mean (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal μ S x ≤ multivariateGaussianPDFReal μ S μ := by
  simp_rw [multivariateGaussianPDFReal_def, sub_self, map_zero, inner_zero_right, neg_zero,
    zero_div, Real.exp_zero, mul_one]
  have hquad : 0 ≤ ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ := by
    set v : EuclideanSpace ℝ ι := x - μ
    have hdot := hS.inv.posSemidef.dotProduct_mulVec_nonneg v.ofLp
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, dotProduct_comm]
      using hdot
  have hexp : Real.exp (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hpref : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
    have hdet : 0 ≤ S.det := hS.det_pos.le
    positivity
  exact mul_le_of_le_one_right hpref hexp
/-- Automatic Lebesgue integrability of $f_{\mathbf{X}} \ln f_{\mathbf{X}}$ for any nondegenerate
multivariate Gaussian mixture (`∀ j, (K j).PosDef`). -/
theorem integrable_multivariateGaussianMixturePDFReal_mul_log (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef) :
    Integrable
      (fun x : EuclideanSpace ℝ ι ↦
        multivariateGaussianMixturePDFReal p w K x *
          Real.log (multivariateGaussianMixturePDFReal p w K x))
      volume := by
  set f := multivariateGaussianMixturePDFReal p w K
  set M : ℝ := ∑ j : κ, (p.weights j : ℝ) * multivariateGaussianPDFReal (w j) (K j) (w j)
  have hf_int : Integrable f volume :=
    (isProbabilityDensity_multivariateGaussianMixturePDFReal p w hK).integrable
  have hdom : Integrable
      (fun x : EuclideanSpace ℝ ι ↦
        f x * max 0 (Real.log M) +
          ∑ j : κ,
            ‖(p.weights j : ℝ) * multivariateGaussianPDFReal (w j) (K j) x *
              Real.log ((p.weights j : ℝ) * multivariateGaussianPDFReal (w j) (K j) x)‖)
      volume := by
    refine (hf_int.mul_const _).add (integrable_finsetSum _ fun j _ ↦ ?_)
    exact (InformationTheory.integrable_smul_multivariateGaussianPDFReal_mul_log
      (p.weights j : ℝ) (w j) (hK j)).norm
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦ f x * Real.log (f x)) volume :=
    ((measurable_multivariateGaussianMixturePDFReal p w K).mul
      (Real.measurable_log.comp
        (measurable_multivariateGaussianMixturePDFReal p w K))).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  have hf_eq : f x = ∑ j : κ, (p.weights j : ℝ) * multivariateGaussianPDFReal (w j) (K j) x :=
    multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun k _ ↦ hK k) x
  have hf_nn : 0 ≤ f x := multivariateGaussianMixturePDFReal_nonneg p w K x
  have hf_le : f x ≤ M := by
    rw [hf_eq]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (multivariateGaussianPDFReal_le_at_mean (w j) (hK j) x)
        (NNReal.coe_nonneg _)
  have hupper : f x * Real.log (f x) ≤ f x * max 0 (Real.log M) := by
    rcases hf_nn.eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left
        ((Real.log_le_log hpos hf_le).trans (le_max_right 0 (Real.log M))) hf_nn
  have hlower :
      ∑ j : κ,
          (p.weights j : ℝ) * multivariateGaussianPDFReal (w j) (K j) x *
            Real.log ((p.weights j : ℝ) * multivariateGaussianPDFReal (w j) (K j) x) ≤
        f x * Real.log (f x) := by
    have hsum_log : f x * Real.log (f x) =
        ∑ j : κ,
          (p.weights j : ℝ) * multivariateGaussianPDFReal (w j) (K j) x * Real.log (f x) := by
      rw [← Finset.sum_mul, ← hf_eq]
    rw [hsum_log]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    set a : ℝ := (p.weights j : ℝ) * multivariateGaussianPDFReal (w j) (K j) x
    have ha_nn : 0 ≤ a :=
      mul_nonneg (NNReal.coe_nonneg _) (multivariateGaussianPDFReal_nonneg (w j) (K j) x)
    have ha_le : a ≤ f x := by
      rw [hf_eq]
      exact Finset.single_le_sum
        (fun k _ ↦ mul_nonneg (NNReal.coe_nonneg _)
          (multivariateGaussianPDFReal_nonneg (w k) (K k) x))
        (Finset.mem_univ j)
    rcases ha_nn.eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos ha_le) ha_nn
  have hL_nn : 0 ≤ ∑ j : κ,
      ‖(p.weights j : ℝ) * multivariateGaussianPDFReal (w j) (K j) x *
        Real.log ((p.weights j : ℝ) * multivariateGaussianPDFReal (w j) (K j) x)‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hU_nn : 0 ≤ f x * max 0 (Real.log M) := mul_nonneg hf_nn (le_max_left 0 _)
  have hneg_L : -(∑ j : κ,
      ‖(p.weights j : ℝ) * multivariateGaussianPDFReal (w j) (K j) x *
        Real.log ((p.weights j : ℝ) * multivariateGaussianPDFReal (w j) (K j) x)‖) ≤
      ∑ j : κ,
        (p.weights j : ℝ) * multivariateGaussianPDFReal (w j) (K j) x *
          Real.log ((p.weights j : ℝ) * multivariateGaussianPDFReal (w j) (K j) x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ ↦ neg_abs_le _
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩
/-- Measure-theoretic bridge between `InformationTheory.relDiffEntropy` of
`multivariateGaussianMixtureMeasure p w K` and `InformationTheory.shannonDiffEntropy` of
`multivariateGaussianMixturePDFReal p w K`. -/
theorem relDiffEntropy_multivariateGaussianMixtureMeasure (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef) :
    InformationTheory.relDiffEntropy volume (multivariateGaussianMixtureMeasure p w K) =
      (InformationTheory.shannonDiffEntropy (multivariateGaussianMixturePDFReal p w K) :
        EReal) := by
  have hf := isProbabilityDensity_multivariateGaussianMixturePDFReal p w hK
  have hlog := integrable_multivariateGaussianMixturePDFReal_mul_log p w hK
  have hg_am : AEMeasurable
      (fun x : EuclideanSpace ℝ ι ↦ (multivariateGaussianMixturePDFReal p w K x).toNNReal)
      volume := hf.integrable.aestronglyMeasurable.aemeasurable.real_toNNReal
  have hwd : (volume : Measure (EuclideanSpace ℝ ι)).withDensity
      (multivariateGaussianMixturePDF p w K) =
      volume.withDensity fun x ↦
        ((multivariateGaussianMixturePDFReal p w K x).toNNReal : ℝ≥0∞) := by
    congr 1; ext x; rw [multivariateGaussianMixturePDF_eq_ofReal, ENNReal.ofReal]
  rw [multivariateGaussianMixtureMeasure_eq_withDensity (fun k _ ↦ hK k),
    InformationTheory.relDiffEntropy_def, hwd, TauCeti.boltzmannEntropy_withDensity hg_am,
    show (fun x : EuclideanSpace ℝ ι ↦
        ((multivariateGaussianMixturePDFReal p w K x).toNNReal : ℝ) *
          Real.log (multivariateGaussianMixturePDFReal p w K x).toNNReal) =
      fun x ↦ multivariateGaussianMixturePDFReal p w K x *
        Real.log (multivariateGaussianMixturePDFReal p w K x) from
      funext fun x ↦ by simp [hf.nonneg x],
    TauCeti.potentialEnergy_of_integrable hlog, ← EReal.coe_neg,
    ← InformationTheory.shannonDiffEntropy_def]
private lemma mul_log_div_eq {y m : ℝ} (hy : 0 ≤ y) (hm : 0 < m) :
    y * Real.log (y / m) = y * Real.log y - Real.log m * y := by
  rcases hy.eq_or_lt with rfl | hpos
  · simp
  · rw [Real.log_div hpos.ne' hm.ne']; ring
omit [DecidableEq ι] in
/-- **Section 2.1, Eq. (2) shifted-logarithm differential entropy identity**:
$h(\mathbf{X}) = -\ln m - \int_{\mathbb{R}^n} f(\mathbf{x}) \ln \frac{f(\mathbf{x})}{m} \,
\mathrm{d}\mathbf{x}$ for any Lebesgue probability density $f$ and $m > 0$. -/
theorem shannonDiffEntropy_eq_neg_log_sub_integral {f : EuclideanSpace ℝ ι → ℝ}
    (hf : InformationTheory.IsProbabilityDensity f)
    (hlog : Integrable (fun x : EuclideanSpace ℝ ι ↦ f x * Real.log (f x)) volume)
    {m : ℝ} (hm : 0 < m) :
    InformationTheory.shannonDiffEntropy f =
      -Real.log m - ∫ x : EuclideanSpace ℝ ι, f x * Real.log (f x / m) := by
  simp_rw [fun x ↦ mul_log_div_eq (hf.nonneg x) hm]
  rw [integral_sub hlog (hf.integrable.const_mul (Real.log m)),
    integral_const_mul, hf.integral_eq_one, mul_one, InformationTheory.shannonDiffEntropy_def]
  ring
/-- **Section 2.1, Eq. (2) shifted-logarithm differential entropy identity for Gaussian mixtures**:
$h(\mathbf{X}) = -\ln m - \int_{\mathbb{R}^n} f_{\mathbf{X}}(\mathbf{x})
\ln \frac{f_{\mathbf{X}}(\mathbf{x})}{m} \, \mathrm{d}\mathbf{x}$ for any nondegenerate
multivariate Gaussian mixture and $m > 0$. -/
theorem shannonDiffEntropy_multivariateGaussianMixturePDFReal_eq_neg_log_sub_integral
    (p : StdSimplex ℝ≥0 κ) (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ}
    (hK : ∀ j, (K j).PosDef) {m : ℝ} (hm : 0 < m) :
    InformationTheory.shannonDiffEntropy (multivariateGaussianMixturePDFReal p w K) =
      -Real.log m -
        ∫ x : EuclideanSpace ℝ ι,
          multivariateGaussianMixturePDFReal p w K x *
            Real.log (multivariateGaussianMixturePDFReal p w K x / m) :=
  shannonDiffEntropy_eq_neg_log_sub_integral
    (isProbabilityDensity_multivariateGaussianMixturePDFReal p w hK)
    (integrable_multivariateGaussianMixturePDFReal_mul_log p w hK) hm
/-- **Exact approximation residual identity** between the true differential entropy
$h(\mathbf{X})$ and $\bar{h}_{\vec{c}, m}(\mathbf{X})$ (combining Eq. (2), Eq. (3)–(4), and
Corollary 1). -/
theorem shannonDiffEntropy_sub_polyEntropyApprox (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    (C : ℕ) (c : ℕ → ℝ) {m : ℝ} (hm : 0 < m) :
    InformationTheory.shannonDiffEntropy (multivariateGaussianMixturePDFReal p w K) -
        polyEntropyApprox p w K C c m =
      ∫ x : EuclideanSpace ℝ ι,
        (-multivariateGaussianMixturePDFReal p w K x *
            Real.log (multivariateGaussianMixturePDFReal p w K x / m) -
          ∑ a ∈ Finset.Icc 1 C, c a * (multivariateGaussianMixturePDFReal p w K x) ^ a) := by
  set f := multivariateGaussianMixturePDFReal p w K
  have hf : InformationTheory.IsProbabilityDensity f :=
    isProbabilityDensity_multivariateGaussianMixturePDFReal p w hK
  have hlog : Integrable (fun x : EuclideanSpace ℝ ι ↦ f x * Real.log (f x)) volume :=
    integrable_multivariateGaussianMixturePDFReal_mul_log p w hK
  have hint_div : Integrable (fun x : EuclideanSpace ℝ ι ↦ -f x * Real.log (f x / m)) volume := by
    simp_rw [neg_mul, fun x ↦ mul_log_div_eq (hf.nonneg x) hm]
    exact (hlog.sub (hf.integrable.const_mul (Real.log m))).neg
  have hint_pow : ∀ a ∈ Finset.Icc 1 C,
      Integrable (fun x : EuclideanSpace ℝ ι ↦ c a * (f x) ^ a) volume := fun a ha ↦ by
    have ha_pos : 0 < a := Nat.pos_of_ne_zero (by have := (Finset.mem_Icc.mp ha).1; omega)
    exact (integrable_multivariateGaussianMixturePDFReal_pow p w hK ha_pos).const_mul (c a)
  rw [← polyIntegralEntropyApprox_eq_polyEntropyApprox p w hK C c m,
    polyIntegralEntropyApprox_def, shannonDiffEntropy_eq_neg_log_sub_integral hf hlog hm,
    integral_sub hint_div (integrable_finsetSum _ hint_pow),
    show (fun x : EuclideanSpace ℝ ι ↦ -f x * Real.log (f x / m)) =
      fun x ↦ -(f x * Real.log (f x / m)) from funext fun _ ↦ neg_mul _ _,
    integral_neg, integral_finsetSum _ hint_pow]
  simp_rw [integral_const_mul]; dsimp only [f]; ring

end Papers.arxiv_2503_14047
