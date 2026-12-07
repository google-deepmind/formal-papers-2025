module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Geoga, Paul G. Beckman,
   "Fast nonparametric spectral density estimation from irregularly sampled data",
   arXiv:2503.00492 (v3), https://arxiv.org/abs/2503.00492v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00492.Defs
public import Papers.arxiv_2503_00492.DistributionMoments
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.WithDensity

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

/-!
# Standardized Multivariate CLT for Weighted Fourier Sums (`lemma:dist`)

This module formalizes the repaired standardized multivariate central limit theorems for
`weightedFourierSumPos` under symmetric i.i.d. sampling $x_j \sim p$ and Lyapunov weight
regularity: both the fixed-frequency centered bivariate CLT converging to
$\mathcal{N}(0, S_0)$ where $S_0 = \lim_n \|\alpha_n\|_2^{-2} \Sigma_n(\omega)$ (and its
automatic real-weight diagonal specialization), and the uncentered high-frequency regime
$|\omega_n| \to \infty$ converging to $\mathcal{N}(0, \tfrac{1}{2} I_2)$ under vanishing
standardized mean drift $\|\alpha_n\|_2^{-1} \|\alpha_n\|_1 |\varphi(\omega_n)| \to 0$.

## Main declarations

- `Papers.arxiv_2503_00492.lemma_dist_clt_fixed`: fixed-frequency centered CLT for
  $\|\alpha_n\|_2^{-1} (H_{\alpha_n}(\omega) - (\sum_j \alpha_{n,j})\varphi(\omega))$
  converging in distribution to $\mathcal{N}(0, S_0)$ from normalized `distCovMatrix`.
- `Papers.arxiv_2503_00492.lemma_dist_clt_fixed_real`: real-weight specialization at fixed
  frequency $\omega$, requiring no covariance-convergence hypothesis because the normalized
  `distCovMatrix` is constant in $n$.
- `Papers.arxiv_2503_00492.lemma_dist_clt`: convergence in distribution of
  $\|\alpha_n\|_2^{-1} H_{\alpha_n}(\omega_n)$ (embedded in $\mathbb{R}^2$ via `toEuclideanTwo`)
  to $\mathcal{N}(0, \tfrac{1}{2} I_2)$ as $|\omega_n| \to \infty$.

## Source correspondence

- `main.tex` (`arXiv:2503.00492v3`):
  - Appendix `\label{app:proofs}`: `\label{lemma:dist}`.
-/

public section

namespace Papers.arxiv_2503_00492

open scoped Topology NNReal ENNReal Matrix
open MeasureTheory ProbabilityTheory Complex Filter

private lemma tendstoInDistribution_centered_weightedFourierSumPos
    {p : ℝ → ℝ} {a : ℝ} (hp : IsSymmetricSamplingPDF p a)
    {k : ℕ → ℕ} {α : (n : ℕ) → Fin (k n) → ℂ} {ω : ℕ → ℝ} {S₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hnorm_pos : ∀ n, 0 < ∑ j : Fin (k n), ‖α n j‖ ^ 2)
    (hlyap : Tendsto (fun n ↦ (∑ j : Fin (k n), ‖α n j‖ ^ 2) ^ (-(3 / 2 : ℝ)) *
      ∑ j : Fin (k n), ‖α n j‖ ^ 3) atTop (𝓝 0))
    (hcov : Tendsto (fun n ↦ (∑ j : Fin (k n), ‖α n j‖ ^ 2)⁻¹ •
      distCovMatrix (k n) (α n) p (ω n)) atTop (𝓝 S₀)) :
    @TendstoInDistribution _ _ _ _ _ _ _ _ _
      (fun n (x : Fin (k n) → ℝ) ↦
        toEuclideanTwo ((√(∑ j : Fin (k n), ‖α n j‖ ^ 2) : ℂ)⁻¹ *
          (weightedFourierSumPos (k n) x (α n) (ω n) -
            (∑ j : Fin (k n), α n j) * (samplingCharFun p (ω n) : ℂ))))
      atTop id
      (fun n ↦ Measure.pi fun _ : Fin (k n) ↦
        volume.withDensity fun x ↦ ENNReal.ofReal (p x))
      (fun _ ↦ @Measure.pi.instIsProbabilityMeasure _ _ _ _
        (fun _ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p x))
        (fun _ ↦ isProbabilityMeasure_samplingPDF hp))
      (multivariateGaussian 0 S₀)
      inferInstance := by
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) :=
    isProbabilityMeasure_samplingPDF hp
  let P : (n : ℕ) → Measure (Fin (k n) → ℝ) := fun n ↦
    Measure.pi fun _ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  let s2 : ℕ → ℝ := fun n ↦ ∑ j : Fin (k n), ‖α n j‖ ^ 2
  let r : ℕ → ℝ := fun n ↦ √(s2 n)
  let Zc : (n : ℕ) → (Fin (k n) → ℝ) → EuclideanSpace ℝ (Fin 2) := fun n x ↦
    toEuclideanTwo ((r n : ℂ)⁻¹ *
      (weightedFourierSumPos (k n) x (α n) (ω n) -
        (∑ j : Fin (k n), α n j) * (samplingCharFun p (ω n) : ℂ)))
  let Z : (n : ℕ) → (Fin (k n) → ℝ) → EuclideanSpace ℝ (Fin 2) := fun n x ↦
    toEuclideanTwo ((r n : ℂ)⁻¹ * weightedFourierSumPos (k n) x (α n) (ω n))
  let μvec : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
    toEuclideanTwo ((r n : ℂ)⁻¹ * (∑ j : Fin (k n), α n j) * (samplingCharFun p (ω n) : ℂ))
  let X : (n : ℕ) → ℕ → (Fin (k n) → ℝ) → EuclideanSpace ℝ (Fin 2) := fun n j x ↦
    if hj : j < k n then
      toEuclideanTwo ((r n : ℂ)⁻¹ * α n ⟨j, hj⟩ *
        (Complex.exp (2 * Real.pi * Complex.I * (ω n : ℂ) * (x ⟨j, hj⟩ : ℂ)) -
          (samplingCharFun p (ω n) : ℂ)))
    else 0
  have hM_psd (n : ℕ) :
      ((s2 n)⁻¹ • distCovMatrix (k n) (α n) p (ω n)).PosSemidef :=
    (lemma_dist_covMatrix_posSemidef (k n) (α n) hp (ω n)).smul
      (inv_nonneg.mpr (hnorm_pos n).le)
  have hcov_entry (a' b' : Fin 2) :
      Tendsto (fun n ↦ (s2 n)⁻¹ * distCovMatrix (k n) (α n) p (ω n) a' b')
        atTop (𝓝 (S₀ a' b')) :=
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hcov) a')) b'
  have hS : S₀.PosSemidef := by
    have hHerm : S₀.IsHermitian := by
      ext i j
      have hsymm (n : ℕ) :
          (s2 n)⁻¹ * distCovMatrix (k n) (α n) p (ω n) j i =
            (s2 n)⁻¹ * distCovMatrix (k n) (α n) p (ω n) i j := by
        fin_cases i <;> fin_cases j <;> simp [distCovMatrix_apply]
      change S₀ j i = S₀ i j
      exact tendsto_nhds_unique (hcov_entry j i)
        ((hcov_entry i j).congr fun n ↦ (hsymm n).symm)
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun u ↦ ?_⟩
    have hquad_lim :
        Tendsto (fun n ↦ star u ⬝ᵥ
            (((s2 n)⁻¹ • distCovMatrix (k n) (α n) p (ω n)) *ᵥ u))
          atTop (𝓝 (star u ⬝ᵥ (S₀ *ᵥ u))) := by
      simp only [dotProduct, Matrix.mulVec]
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      refine Tendsto.const_mul (star (u i)) ?_
      refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      exact (hcov_entry i j).mul_const (u j)
    refine ge_of_tendsto' hquad_lim fun n ↦ ?_
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hM_psd n)).2 u
  have hX_cont (n j : ℕ) : Continuous (X n j) := by
    dsimp [X]; split_ifs
    · exact continuous_toEuclideanTwo.comp (by fun_prop)
    · exact continuous_const
  have hX_bd (n j : ℕ) (hj : j < k n) (x : Fin (k n) → ℝ) :
      ‖X n j x‖ ≤ 2 * (r n)⁻¹ * ‖α n ⟨j, hj⟩‖ := by
    dsimp [X]
    rw [dite_eq_left hj, norm_toEuclideanTwo, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hph : ‖Complex.exp (2 * Real.pi * Complex.I * (ω n : ℂ) * (x ⟨j, hj⟩ : ℂ)) -
        (samplingCharFun p (ω n) : ℂ)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (ω n : ℂ) * (x ⟨j, hj⟩ : ℂ) =
          ((2 * Real.pi * ω n * x ⟨j, hj⟩ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs]
      linarith [abs_samplingCharFun_le_one hp (ω n)]
    calc (r n)⁻¹ * ‖α n ⟨j, hj⟩‖ * ‖_‖
        ≤ (r n)⁻¹ * ‖α n ⟨j, hj⟩‖ * 2 :=
            mul_le_mul_of_nonneg_left hph (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
              (norm_nonneg _))
      _ = 2 * (r n)⁻¹ * ‖α n ⟨j, hj⟩‖ := by ring
  have hLp : ∀ n, ∀ j < k n, MemLp (X n j) 2 (P n) := fun n j hj ↦
    MemLp.of_bound (hX_cont n j).aestronglyMeasurable _ (.of_forall (hX_bd n j hj))
  have hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n) := fun n ↦ by
    have hpi := iIndepFun_pi (μ := fun _ : Fin (k n) ↦
      volume.withDensity fun x ↦ ENNReal.ofReal (p x)) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
    let emb : ↥(Finset.range (k n)) → Fin (k n) := fun i ↦ ⟨i.1, Finset.mem_range.mp i.2⟩
    have hcomp := (hpi.precomp (g := emb) fun i j h ↦ Subtype.ext (congrArg Fin.val h)).comp
      (fun i (y : ℝ) ↦ toEuclideanTwo ((r n : ℂ)⁻¹ * α n (emb i) *
        (Complex.exp (2 * Real.pi * Complex.I * (ω n : ℂ) * (y : ℂ)) -
          (samplingCharFun p (ω n) : ℂ))))
      fun i ↦ (continuous_toEuclideanTwo.comp (by fun_prop)).measurable
    refine hcomp.congr fun i ↦ .of_forall fun x ↦ ?_
    change _ = X n i.1 x; dsimp [X, emb]; rw [dite_eq_left (Finset.mem_range.mp i.2)]
  have hmean_X : ∀ n, ∀ j < k n, ∫ x, X n j x ∂(P n) = 0 := fun n j hj ↦ by
    let j' : Fin (k n) := ⟨j, hj⟩
    let c : ℂ := (r n : ℂ)⁻¹ * α n j'
    have hpt (x : Fin (k n) → ℝ) : X n j x =
        toEuclideanTwo (c * Complex.exp (2 * Real.pi * Complex.I * (ω n : ℂ) * (x j' : ℂ))) -
          toEuclideanTwo (c * (samplingCharFun p (ω n) : ℂ)) := by
      dsimp [X, c, j']; rw [dite_eq_left hj, ← toEuclideanTwo_sub, mul_sub]
    have hg_cont : Continuous (fun y : ℝ ↦
        toEuclideanTwo (c * Complex.exp (2 * Real.pi * Complex.I * (ω n : ℂ) * (y : ℂ)))) :=
      continuous_toEuclideanTwo.comp (by fun_prop)
    have hg_int : Integrable (fun x : Fin (k n) → ℝ ↦
        toEuclideanTwo (c * Complex.exp (2 * Real.pi * Complex.I * (ω n : ℂ) * (x j' : ℂ))))
        (P n) :=
      Integrable.of_bound (hg_cont.comp (continuous_apply j')).aestronglyMeasurable ‖c‖
        (.of_forall fun x ↦ by
          rw [norm_toEuclideanTwo, norm_mul,
            show 2 * (Real.pi : ℂ) * Complex.I * (ω n : ℂ) * (x j' : ℂ) =
              ((2 * Real.pi * ω n * x j' : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one])
    simp_rw [hpt]
    rw [integral_sub hg_int (integrable_const _),
      integral_eval_pi j' hg_cont, integral_toEuclideanTwo_mul_exp_samplingPDF hp c (ω n),
      integral_const, probReal_univ, one_smul, sub_self]
  have hlind : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n),
        ∫ x in {x | ε < ‖X n j x‖}, ‖X n j x‖ ^ 2 ∂(P n)) atTop (𝓝 0) := fun ε hε ↦ by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hlyap.const_mul (8 / ε))
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun n ↦ ?_
    have hsum_eq : (8 / ε) * ((s2 n) ^ (-(3 / 2 : ℝ)) * ∑ j : Fin (k n), ‖α n j‖ ^ 3) =
        ∑ j ∈ Finset.range (k n), (8 / ε) * (s2 n) ^ (-(3 / 2 : ℝ)) *
          (if hj : j < k n then ‖α n ⟨j, hj⟩‖ ^ 3 else 0) := by
      have hfin : ∑ j ∈ Finset.range (k n), (if hj : j < k n then ‖α n ⟨j, hj⟩‖ ^ 3 else 0) =
          ∑ j : Fin (k n), ‖α n j‖ ^ 3 := by
        rw [← Fin.sum_univ_eq_sum_range (fun j ↦ if hj : j < k n then ‖α n ⟨j, hj⟩‖ ^ 3 else 0)]
        exact Finset.sum_congr rfl fun j _ ↦ dite_eq_left j.isLt
      rw [← hfin, mul_left_comm, ← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_eq]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjk : j < k n := Finset.mem_range.mp hj
    rw [dite_eq_left hjk]
    have hpt : ∀ x ∈ {x : Fin (k n) → ℝ | ε < ‖X n j x‖},
        ‖X n j x‖ ^ 2 ≤ (8 / ε) * (s2 n) ^ (-(3 / 2 : ℝ)) * ‖α n ⟨j, hjk⟩‖ ^ 3 := fun x hx ↦ by
      have hr_pow : ((r n)⁻¹) ^ 3 = (s2 n) ^ (-(3 / 2 : ℝ)) := by
        have hs2_nn : 0 ≤ s2 n := (hnorm_pos n).le
        dsimp [r]; rw [← Real.rpow_neg_one, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hs2_nn, ← Real.rpow_natCast _ 3,
          ← Real.rpow_mul hs2_nn]; norm_num
      calc ‖X n j x‖ ^ 2 ≤ ‖X n j x‖ ^ 2 * (‖X n j x‖ / ε) :=
            le_mul_of_one_le_right (sq_nonneg _) ((one_le_div hε).mpr (le_of_lt hx))
        _ = ‖X n j x‖ ^ 3 / ε := by ring
        _ ≤ (2 * (r n)⁻¹ * ‖α n ⟨j, hjk⟩‖) ^ 3 / ε :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hX_bd n j hjk x) 3) hε.le
        _ = (8 / ε) * (s2 n) ^ (-(3 / 2 : ℝ)) * ‖α n ⟨j, hjk⟩‖ ^ 3 := by
            rw [mul_pow, mul_pow, hr_pow]; ring
    calc ∫ x in {x | ε < ‖X n j x‖}, ‖X n j x‖ ^ 2 ∂(P n)
        ≤ ∫ _ in {x | ε < ‖X n j x‖},
            (8 / ε) * (s2 n) ^ (-(3 / 2 : ℝ)) * ‖α n ⟨j, hjk⟩‖ ^ 3 ∂(P n) :=
          setIntegral_mono_on ((memLp_two_iff_integrable_sq_norm
            (hX_cont n j).aestronglyMeasurable).mp (hLp n j hjk)).integrableOn
            integrableOn_const (isOpen_lt continuous_const (hX_cont n j).norm).measurableSet hpt
      _ ≤ (8 / ε) * (s2 n) ^ (-(3 / 2 : ℝ)) * ‖α n ⟨j, hjk⟩‖ ^ 3 := by
          rw [setIntegral_const, smul_eq_mul]
          exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg (by positivity)
            (Real.rpow_nonneg (hnorm_pos n).le _)) (pow_nonneg (norm_nonneg _) 3))
            measureReal_le_one
  have hsum_eq (n : ℕ) (x : Fin (k n) → ℝ) :
      ∑ j ∈ Finset.range (k n), X n j x = Z n x - μvec n := by
    have hfin : ∑ j ∈ Finset.range (k n), X n j x = ∑ j : Fin (k n), toEuclideanTwo ((r n : ℂ)⁻¹ *
        α n j * (Complex.exp (2 * Real.pi * Complex.I * (ω n : ℂ) * (x j : ℂ)) -
          (samplingCharFun p (ω n) : ℂ))) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [X]; exact dite_eq_left j.isLt
    rw [hfin, ← toEuclideanTwo_sum, ← toEuclideanTwo_sub]
    congr 1
    simp_rw [weightedFourierSumPos_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hZc_eq (n : ℕ) (x : Fin (k n) → ℝ) : Zc n x = Z n x - μvec n := by
    dsimp [Zc, Z, μvec]
    rw [← toEuclideanTwo_sub, mul_sub, mul_assoc]
  have hcov_mat (n : ℕ) (a' b' : Fin 2) :
      ∑ j ∈ Finset.range (k n), ∫ x, X n j x a' * X n j x b' ∂(P n) =
        (s2 n)⁻¹ * distCovMatrix (k n) (α n) p (ω n) a' b' := by
    let Yc : Fin (k n) → (Fin (k n) → ℝ) → ℝ := fun j x ↦ X n j.1 x a'
    let Yc' : Fin (k n) → (Fin (k n) → ℝ) → ℝ := fun j x ↦ X n j.1 x b'
    have hYc_lp (j : Fin (k n)) : MemLp (Yc j) 2 (P n) :=
      (EuclideanSpace.proj (𝕜 := ℝ) a').comp_memLp' (hLp n j.1 j.2)
    have hYc'_lp (j : Fin (k n)) : MemLp (Yc' j) 2 (P n) :=
      (EuclideanSpace.proj (𝕜 := ℝ) b').comp_memLp' (hLp n j.1 j.2)
    have hYc_mean (j : Fin (k n)) : ∫ x, Yc j x ∂(P n) = 0 := by
      change ∫ x, (EuclideanSpace.proj (𝕜 := ℝ) a') (X n j.1 x) ∂(P n) = 0
      rw [(EuclideanSpace.proj (𝕜 := ℝ) a').integral_comp_comm
          ((hLp n j.1 j.2).integrable one_le_two), hmean_X n j.1 j.2, map_zero]
    have hsum_cov : ∑ j ∈ Finset.range (k n), ∫ x, X n j x a' * X n j x b' ∂(P n) =
        ∑ j : Fin (k n), cov[Yc j, Yc' j; P n] := by
      rw [← Fin.sum_univ_eq_sum_range (f := fun j ↦ ∫ x, X n j x a' * X n j x b' ∂(P n))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [covariance_eq_sub (hYc_lp j) (hYc'_lp j), hYc_mean j, zero_mul, sub_zero]; rfl
    have hind_coord {j l : Fin (k n)} (hjl : j ≠ l) : Yc j ⟂ᵢ[P n] Yc' l :=
      (((hindep n).precomp (g := fun i : Fin (k n) ↦ (⟨i.1, Finset.mem_range.mpr i.2⟩ :
        ↥(Finset.range (k n)))) fun _ _ h ↦ Fin.ext (congrArg Subtype.val h)).indepFun hjl).comp
        (EuclideanSpace.proj (𝕜 := ℝ) a').continuous.measurable
        (EuclideanSpace.proj (𝕜 := ℝ) b').continuous.measurable
    have hsum_coord (x : Fin (k n) → ℝ) (c' : Fin 2) :
        ∑ j : Fin (k n), X n j.1 x c' = Z n x c' - μvec n c' := by
      calc ∑ j : Fin (k n), X n j.1 x c'
          = (EuclideanSpace.proj (𝕜 := ℝ) c') (∑ j : Fin (k n), X n j.1 x) :=
              (map_sum (EuclideanSpace.proj (𝕜 := ℝ) c') _ _).symm
        _ = (EuclideanSpace.proj (𝕜 := ℝ) c') (∑ j ∈ Finset.range (k n), X n j x) := by
              rw [Fin.sum_univ_eq_sum_range (fun j ↦ X n j x) (k n)]
        _ = (Z n x - μvec n) c' := by rw [hsum_eq n x]; rfl
        _ = Z n x c' - μvec n c' := rfl
    have hsum_double : (∑ j : Fin (k n), cov[Yc j, Yc' j; P n]) =
        cov[fun x ↦ Z n x a' - μvec n a', fun x ↦ Z n x b' - μvec n b'; P n] := by
      have htot : (∑ j : Fin (k n), cov[Yc j, Yc' j; P n]) =
          ∑ j : Fin (k n), ∑ l : Fin (k n), cov[Yc j, Yc' l; P n] :=
        Finset.sum_congr rfl fun j _ ↦ (Finset.sum_eq_single j
          (fun l _ hlj ↦ (hind_coord hlj.symm).covariance_eq_zero (hYc_lp j) (hYc'_lp l))
          (fun hj ↦ absurd (Finset.mem_univ j) hj)).symm
      rw [htot, ← covariance_fun_sum_fun_sum hYc_lp hYc'_lp]
      congr 1 <;> ext x <;> [exact hsum_coord x a'; exact hsum_coord x b']
    have hz_lp (c' : Fin 2) : MemLp (fun x ↦ Z n x c') 2 (P n) := by
      have hcont : Continuous (fun x ↦ Z n x c') :=
        (EuclideanSpace.proj (𝕜 := ℝ) c').continuous.comp (continuous_toEuclideanTwo.comp (by
          simp_rw [weightedFourierSumPos_def]; fun_prop))
      have hbd : ∀ x, |Z n x c'| ≤ (r n)⁻¹ * ∑ j : Fin (k n), ‖α n j‖ := fun x ↦ by
        have hle : |Z n x c'| ≤ ‖Z n x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z n x) c'
        refine hle.trans ?_
        dsimp [Z]; rw [norm_toEuclideanTwo, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), weightedFourierSumPos_def]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ ↦ ?_)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
        rw [norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * (ω n : ℂ) * (x j : ℂ) =
            ((2 * Real.pi * ω n * x j : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      exact memLp_of_bounded (.of_forall fun x ↦ abs_le.mp (hbd x)) hcont.aestronglyMeasurable 2
    rw [hsum_cov, hsum_double,
      covariance_sub_const_left ((hz_lp a').integrable one_le_two),
      covariance_sub_const_right ((hz_lp b').integrable one_le_two)]
    have hZa : (fun x ↦ Z n x a') = fun x ↦ (r n)⁻¹ *
        (if a' = 0 then (weightedFourierSumPos (k n) x (α n) (ω n)).re
          else (weightedFourierSumPos (k n) x (α n) (ω n)).im) := by
      ext x; fin_cases a' <;> simp [Z, toEuclideanTwo_def]
    have hZb : (fun x ↦ Z n x b') = fun x ↦ (r n)⁻¹ *
        (if b' = 0 then (weightedFourierSumPos (k n) x (α n) (ω n)).re
          else (weightedFourierSumPos (k n) x (α n) (ω n)).im) := by
      ext x; fin_cases b' <;> simp [Z, toEuclideanTwo_def]
    rw [hZa, hZb, covariance_const_mul_left, covariance_const_mul_right,
      ← mul_assoc, ← mul_inv, ← sq, show r n ^ 2 = s2 n from Real.sq_sqrt (hnorm_pos n).le]
    obtain ⟨_, _, h00, h01, h11⟩ := lemma_dist_moments (k n) (fun j (x : Fin (k n) → ℝ) ↦ x j)
      (α n) p a (ω n) hp (iIndepFun_pi fun _ ↦ aemeasurable_id) fun j ↦
        ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    rcases hfin2 a' with rfl | rfl <;> rcases hfin2 b' with rfl | rfl
    · simp only [↓reduceIte]; rw [h00]
    · simp only [h10, ↓reduceIte]; rw [h01]
    · simp only [h10, ↓reduceIte]; rw [covariance_comm, h01]; simp [distCovMatrix_apply]
    · simp only [h10, ↓reduceIte]; rw [h11]
  have hcov_coord : ∀ a' b' : Fin 2, Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n),
      ∫ x, X n j x a' * X n j x b' ∂(P n)) atTop (𝓝 (S₀ a' b')) := by
    intro a' b'
    simp_rw [hcov_mat]
    exact hcov_entry a' b'
  exact (tendstoInDistribution_sum_multivariateGaussian_of_lindeberg hS hLp hindep
    hmean_X hlind hcov_coord (HasLaw.id (μ := multivariateGaussian 0 S₀))).congr
    (fun n ↦ .of_forall fun x ↦ (hsum_eq n x).trans (hZc_eq n x).symm) (.of_forall fun _ ↦ rfl)

/-- Fixed-frequency centered bivariate CLT for `weightedFourierSumPos`:
under symmetric i.i.d. sampling `p` (`IsSymmetricSamplingPDF p a`), positive $\ell^2$ weight energy,
Lyapunov regularity, and convergence of the normalized covariance matrix
`‖α_n‖₂⁻² distCovMatrix` to `S₀`, the standardized centered sum converges in distribution to
`multivariateGaussian 0 S₀`. -/
theorem lemma_dist_clt_fixed {p : ℝ → ℝ} {a : ℝ} (hp : IsSymmetricSamplingPDF p a)
    {k : ℕ → ℕ} {α : (n : ℕ) → Fin (k n) → ℂ} (ω : ℝ) {S₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hnorm_pos : ∀ n, 0 < ∑ j : Fin (k n), ‖α n j‖ ^ 2)
    (hlyap : Tendsto (fun n ↦ (∑ j : Fin (k n), ‖α n j‖ ^ 2) ^ (-(3 / 2 : ℝ)) *
      ∑ j : Fin (k n), ‖α n j‖ ^ 3) atTop (𝓝 0))
    (hcov : Tendsto (fun n ↦ (∑ j : Fin (k n), ‖α n j‖ ^ 2)⁻¹ •
      distCovMatrix (k n) (α n) p ω) atTop (𝓝 S₀)) :
    @TendstoInDistribution _ _ _ _ _ _ _ _ _
      (fun n (x : Fin (k n) → ℝ) ↦
        toEuclideanTwo ((√(∑ j : Fin (k n), ‖α n j‖ ^ 2) : ℂ)⁻¹ *
          (weightedFourierSumPos (k n) x (α n) ω -
            (∑ j : Fin (k n), α n j) * (samplingCharFun p ω : ℂ))))
      atTop id
      (fun n ↦ Measure.pi fun _ : Fin (k n) ↦
        volume.withDensity fun x ↦ ENNReal.ofReal (p x))
      (fun _ ↦ @Measure.pi.instIsProbabilityMeasure _ _ _ _
        (fun _ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p x))
        (fun _ ↦ isProbabilityMeasure_samplingPDF hp))
      (multivariateGaussian 0 S₀)
      inferInstance :=
  tendstoInDistribution_centered_weightedFourierSumPos hp hnorm_pos hlyap hcov

/-- Real-weight fixed-frequency centered bivariate CLT corollary: when the
weights `α n` are real-valued, the normalized covariance matrix `‖α_n‖₂⁻² distCovMatrix` is
independent of `n` and equals the diagonal matrix
`diag((1 + φ(2ω))/2 - φ(ω)^2, (1 - φ(2ω))/2)`, so convergence in distribution holds without an
extra covariance-convergence hypothesis. -/
theorem lemma_dist_clt_fixed_real {p : ℝ → ℝ} {a : ℝ} (hp : IsSymmetricSamplingPDF p a)
    {k : ℕ → ℕ} {α : (n : ℕ) → Fin (k n) → ℝ} (ω : ℝ)
    (hnorm_pos : ∀ n, 0 < ∑ j : Fin (k n), α n j ^ 2)
    (hlyap : Tendsto (fun n ↦ (∑ j : Fin (k n), α n j ^ 2) ^ (-(3 / 2 : ℝ)) *
      ∑ j : Fin (k n), |α n j| ^ 3) atTop (𝓝 0)) :
    @TendstoInDistribution _ _ _ _ _ _ _ _ _
      (fun n (x : Fin (k n) → ℝ) ↦
        toEuclideanTwo ((√(∑ j : Fin (k n), α n j ^ 2) : ℂ)⁻¹ *
          (weightedFourierSumPos (k n) x (fun j ↦ (α n j : ℂ)) ω -
            (∑ j : Fin (k n), (α n j : ℂ)) * (samplingCharFun p ω : ℂ))))
      atTop id
      (fun n ↦ Measure.pi fun _ : Fin (k n) ↦
        volume.withDensity fun x ↦ ENNReal.ofReal (p x))
      (fun _ ↦ @Measure.pi.instIsProbabilityMeasure _ _ _ _
        (fun _ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p x))
        (fun _ ↦ isProbabilityMeasure_samplingPDF hp))
      (multivariateGaussian 0 (Matrix.of
        ![![(1 + samplingCharFun p (2 * ω)) / 2 - samplingCharFun p ω ^ 2, 0],
          ![0, (1 - samplingCharFun p (2 * ω)) / 2]]))
      inferInstance := by
  let αc : (n : ℕ) → Fin (k n) → ℂ := fun n j ↦ (α n j : ℂ)
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of
    ![![(1 + samplingCharFun p (2 * ω)) / 2 - samplingCharFun p ω ^ 2, 0],
      ![0, (1 - samplingCharFun p (2 * ω)) / 2]]
  have hnorm_eq (n : ℕ) : (∑ j : Fin (k n), ‖αc n j‖ ^ 2) = ∑ j : Fin (k n), α n j ^ 2 := by
    simp [αc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hcube_eq (n : ℕ) : (∑ j : Fin (k n), ‖αc n j‖ ^ 3) = ∑ j : Fin (k n), |α n j| ^ 3 := by
    simp [αc, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_pos' : ∀ n, 0 < ∑ j : Fin (k n), ‖αc n j‖ ^ 2 := fun n ↦ by
    rw [hnorm_eq]; exact hnorm_pos n
  have hlyap' : Tendsto (fun n ↦ (∑ j : Fin (k n), ‖αc n j‖ ^ 2) ^ (-(3 / 2 : ℝ)) *
      ∑ j : Fin (k n), ‖αc n j‖ ^ 3) atTop (𝓝 0) := by
    simpa [hnorm_eq, hcube_eq] using hlyap
  have hcov : Tendsto (fun n ↦ (∑ j : Fin (k n), ‖αc n j‖ ^ 2)⁻¹ •
      distCovMatrix (k n) (αc n) p ω) atTop (𝓝 S₀) := by
    refine tendsto_const_nhds.congr' (.of_forall fun n ↦ ?_)
    have hs2_ne : (∑ j : Fin (k n), α n j ^ 2) ≠ 0 := (hnorm_pos n).ne'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S₀, distCovMatrix_apply, αc, hs2_ne]
  simpa [αc, hnorm_eq] using lemma_dist_clt_fixed hp ω hnorm_pos' hlyap' hcov

/-- Repaired standardized multivariate CLT for `weightedFourierSumPos`: under symmetric sampling
`p` (`IsSymmetricSamplingPDF p a`), positive $\ell^2$ weight energy, Lyapunov condition,
`‖α_n‖₂⁻¹ ‖α_n‖₁ |φ(ω_n)| → 0`, and `|ω_n| → ∞`, the normalized sum
`‖α_n‖₂⁻¹ H_{α_n}(ω_n)` converges in distribution to $\mathcal{N}(0, \frac{1}{2} I_2)$. -/
theorem lemma_dist_clt {p : ℝ → ℝ} {a : ℝ} (hp : IsSymmetricSamplingPDF p a)
    {k : ℕ → ℕ} {α : (n : ℕ) → Fin (k n) → ℂ} {ω : ℕ → ℝ}
    (hnorm_pos : ∀ n, 0 < ∑ j : Fin (k n), ‖α n j‖ ^ 2)
    (hlyap : Tendsto (fun n ↦ (∑ j : Fin (k n), ‖α n j‖ ^ 2) ^ (-(3 / 2 : ℝ)) *
      ∑ j : Fin (k n), ‖α n j‖ ^ 3) atTop (𝓝 0))
    (hω : Tendsto (fun n ↦ |ω n|) atTop atTop)
    (hmean : Tendsto (fun n ↦ (√(∑ j : Fin (k n), ‖α n j‖ ^ 2))⁻¹ *
      (∑ j : Fin (k n), ‖α n j‖) * |samplingCharFun p (ω n)|) atTop (𝓝 0)) :
    @TendstoInDistribution _ _ _ _ _ _ _ _ _
      (fun n (x : Fin (k n) → ℝ) ↦
        toEuclideanTwo ((√(∑ j : Fin (k n), ‖α n j‖ ^ 2) : ℂ)⁻¹ *
          weightedFourierSumPos (k n) x (α n) (ω n)))
      atTop id
      (fun n ↦ Measure.pi fun _ : Fin (k n) ↦
        volume.withDensity fun x ↦ ENNReal.ofReal (p x))
      (fun _ ↦ @Measure.pi.instIsProbabilityMeasure _ _ _ _
        (fun _ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p x))
        (fun _ ↦ isProbabilityMeasure_samplingPDF hp))
      (multivariateGaussian 0 ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
      inferInstance := by
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) :=
    isProbabilityMeasure_samplingPDF hp
  let P : (n : ℕ) → Measure (Fin (k n) → ℝ) := fun n ↦
    Measure.pi fun _ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  let s2 : ℕ → ℝ := fun n ↦ ∑ j : Fin (k n), ‖α n j‖ ^ 2
  let r : ℕ → ℝ := fun n ↦ √(s2 n)
  let Z : (n : ℕ) → (Fin (k n) → ℝ) → EuclideanSpace ℝ (Fin 2) := fun n x ↦
    toEuclideanTwo ((r n : ℂ)⁻¹ * weightedFourierSumPos (k n) x (α n) (ω n))
  let μvec : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
    toEuclideanTwo ((r n : ℂ)⁻¹ * (∑ j : Fin (k n), α n j) * (samplingCharFun p (ω n) : ℂ))
  have hcov : Tendsto (fun n ↦ (s2 n)⁻¹ • distCovMatrix (k n) (α n) p (ω n))
      atTop (𝓝 ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
    refine tendsto_pi_nhds.mpr fun a' ↦ tendsto_pi_nhds.mpr fun b' ↦ ?_
    have hφ1 : Tendsto (fun n ↦ samplingCharFun p (ω n)) atTop (𝓝 0) :=
      (tendsto_samplingCharFun_cocompact hp).comp (tendsto_cocompact_of_abs_atTop hω)
    have hφ2 : Tendsto (fun n ↦ samplingCharFun p (2 * ω n)) atTop (𝓝 0) :=
      (tendsto_samplingCharFun_cocompact hp).comp (tendsto_cocompact_of_abs_atTop <| by
        simpa [abs_mul] using hω.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have herr : Tendsto (fun n ↦ |samplingCharFun p (2 * ω n)| + |samplingCharFun p (ω n)| ^ 2)
        atTop (𝓝 0) := by simpa using hφ2.abs.add (hφ1.abs.pow 2)
    have hdiff_le (n : ℕ) : |(s2 n)⁻¹ * distCovMatrix (k n) (α n) p (ω n) a' b' -
        ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a' b'| ≤
        |samplingCharFun p (2 * ω n)| + |samplingCharFun p (ω n)| ^ 2 := by
      let a2 := ∑ j : Fin (k n), (α n j).re ^ 2
      let b2 := ∑ j : Fin (k n), (α n j).im ^ 2
      let ab := ∑ j : Fin (k n), (α n j).re * (α n j).im
      have hs2_sum : a2 + b2 = s2 n := by
        dsimp [a2, b2, s2]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have ha2_nn : 0 ≤ a2 / s2 n := div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (hnorm_pos n).le
      have hb2_nn : 0 ≤ b2 / s2 n := div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (hnorm_pos n).le
      have ha2_le : a2 / s2 n ≤ 1 := (div_le_one (hnorm_pos n)).mpr
        (by linarith [show 0 ≤ b2 from Finset.sum_nonneg fun _ _ ↦ sq_nonneg _])
      have hb2_le : b2 / s2 n ≤ 1 := (div_le_one (hnorm_pos n)).mpr
        (by linarith [show 0 ≤ a2 from Finset.sum_nonneg fun _ _ ↦ sq_nonneg _])
      have hab_le : |ab| / s2 n ≤ 1 := (div_le_one (hnorm_pos n)).mpr <|
        (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum (g := fun j ↦ (α n j).re ^ 2 + (α n j).im ^ 2) fun j _ ↦ by
            rw [abs_mul]; nlinarith [sq_abs (α n j).re, sq_abs (α n j).im,
              sq_nonneg (|(α n j).re| - |(α n j).im|)]).trans_eq <|
          by rw [Finset.sum_add_distrib]; exact hs2_sum
      have hdiag_bd {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
          |u * (samplingCharFun p (2 * ω n) / 2 - samplingCharFun p (ω n) ^ 2) -
            v * (samplingCharFun p (2 * ω n) / 2)| ≤
            |samplingCharFun p (2 * ω n)| + |samplingCharFun p (ω n)| ^ 2 := by
        have h1 : |u * (samplingCharFun p (2 * ω n) / 2 - samplingCharFun p (ω n) ^ 2)| ≤
            |samplingCharFun p (2 * ω n)| / 2 + |samplingCharFun p (ω n)| ^ 2 := by
          rw [abs_mul, abs_of_nonneg hu0]
          calc u * |samplingCharFun p (2 * ω n) / 2 - samplingCharFun p (ω n) ^ 2|
              ≤ 1 * _ := mul_le_mul_of_nonneg_right hu1 (abs_nonneg _)
            _ ≤ |samplingCharFun p (2 * ω n) / 2| + |samplingCharFun p (ω n) ^ 2| := by
                rw [one_mul]; exact abs_sub_le _ 0 _ |>.trans (by simp)
            _ = _ := by rw [abs_div, abs_two, abs_pow]
        have h2 : |v * (samplingCharFun p (2 * ω n) / 2)| ≤
            |samplingCharFun p (2 * ω n)| / 2 := by
          rw [abs_mul, abs_of_nonneg hv0, abs_div, abs_two]
          exact mul_le_of_le_one_left (by positivity) hv1
        have htri : |u * (samplingCharFun p (2 * ω n) / 2 - samplingCharFun p (ω n) ^ 2) -
            v * (samplingCharFun p (2 * ω n) / 2)| ≤
            |u * (samplingCharFun p (2 * ω n) / 2 - samplingCharFun p (ω n) ^ 2)| +
            |v * (samplingCharFun p (2 * ω n) / 2)| := abs_sub _ _
        linarith
      have hoff_bd : |(ab / s2 n) * (samplingCharFun p (2 * ω n) - samplingCharFun p (ω n) ^ 2)| ≤
          |samplingCharFun p (2 * ω n)| + |samplingCharFun p (ω n)| ^ 2 := by
        rw [abs_mul, abs_div, abs_of_pos (hnorm_pos n)]
        calc (|ab| / s2 n) * |samplingCharFun p (2 * ω n) - samplingCharFun p (ω n) ^ 2|
            ≤ 1 * _ := mul_le_mul_of_nonneg_right hab_le (abs_nonneg _)
          _ ≤ |samplingCharFun p (2 * ω n)| + |samplingCharFun p (ω n) ^ 2| := by
              rw [one_mul]; exact abs_sub_le _ 0 _ |>.trans (by simp)
          _ = _ := by rw [abs_pow]
      have hs2_ne : s2 n ≠ 0 := (hnorm_pos n).ne'
      have hcov_diff : ∀ {a b : Fin 2},
          ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b =
            if a = b then (1 / 2 : ℝ) else 0 := fun {a b} ↦ by
        fin_cases a <;> fin_cases b <;> simp
      have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
      rcases hfin2 a' with rfl | rfl <;> rcases hfin2 b' with rfl | rfl
      · rw [distCovMatrix_apply, hcov_diff, ite_eq_left rfl]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show (s2 n)⁻¹ * (a2 * ((1 + samplingCharFun p (2 * ω n)) / 2 -
            samplingCharFun p (ω n) ^ 2) + b2 * ((1 - samplingCharFun p (2 * ω n)) / 2)) -
            1 / 2 =
            (a2 / s2 n) * (samplingCharFun p (2 * ω n) / 2 - samplingCharFun p (ω n) ^ 2) -
              (b2 / s2 n) * (samplingCharFun p (2 * ω n) / 2) by
            rw [← hs2_sum] at hs2_ne ⊢; field_simp [hs2_ne]; ring]
        exact hdiag_bd ha2_nn ha2_le hb2_nn hb2_le
      · rw [distCovMatrix_apply, hcov_diff, ite_eq_right (by decide : (0 : Fin 2) ≠ 1), sub_zero]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rwa [show (s2 n)⁻¹ * (ab * (samplingCharFun p (2 * ω n) - samplingCharFun p (ω n) ^ 2)) =
            (ab / s2 n) * (samplingCharFun p (2 * ω n) - samplingCharFun p (ω n) ^ 2) by ring]
      · rw [distCovMatrix_apply, hcov_diff, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), sub_zero]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rwa [show (s2 n)⁻¹ * (ab * (samplingCharFun p (2 * ω n) - samplingCharFun p (ω n) ^ 2)) =
            (ab / s2 n) * (samplingCharFun p (2 * ω n) - samplingCharFun p (ω n) ^ 2) by ring]
      · rw [distCovMatrix_apply, hcov_diff, ite_eq_left rfl]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show (s2 n)⁻¹ * (a2 * ((1 - samplingCharFun p (2 * ω n)) / 2) +
            b2 * ((1 + samplingCharFun p (2 * ω n)) / 2 - samplingCharFun p (ω n) ^ 2)) -
            1 / 2 =
            (b2 / s2 n) * (samplingCharFun p (2 * ω n) / 2 - samplingCharFun p (ω n) ^ 2) -
              (a2 / s2 n) * (samplingCharFun p (2 * ω n) / 2) by
            rw [← hs2_sum] at hs2_ne ⊢; field_simp [hs2_ne]; ring]
        exact hdiag_bd hb2_nn hb2_le ha2_nn ha2_le
    exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (Real.norm_eq_abs _).trans_le (hdiff_le n))
        herr
  have hclt_centered :=
    (tendstoInDistribution_centered_weightedFourierSumPos hp hnorm_pos hlyap hcov).congr
      (fun n ↦ .of_forall fun x ↦ show _ = Z n x - μvec n by
        dsimp [Z, μvec]; rw [← toEuclideanTwo_sub]; congr 1; ring)
      (.of_forall fun _ ↦ rfl)
  have hZ_aem (n : ℕ) : AEMeasurable (Z n) (P n) :=
    (continuous_toEuclideanTwo.comp (by simp_rw [weightedFourierSumPos_def]; fun_prop)).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt_centered hZ_aem fun ε hε ↦ ?_
  have hμ_zero : Tendsto (fun n ↦ ‖μvec n‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
      dsimp [μvec]
      rw [norm_toEuclideanTwo, norm_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
        (inv_nonneg.mpr (Real.sqrt_nonneg _))) (abs_nonneg _)) hmean
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hμ_zero.eventually (gt_mem_nhds hε)] with n hn
  symm
  rw [Set.eq_empty_of_forall_notMem (s := {x : Fin (k n) → ℝ | ε ≤ dist (Z n x) (Z n x - μvec n)})
    fun x hx ↦ by simp only [Set.mem_ofPred_eq, dist_eq_norm, sub_sub_cancel] at hx; linarith,
    measureReal_empty]

end Papers.arxiv_2503_00492
