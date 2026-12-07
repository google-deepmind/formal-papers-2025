module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Zhang, James C. Spall,
   "Autocovariance and Optimal Design for Random Walk Metropolis-Hastings Algorithm",
   arXiv:2511.10967 (v2), https://arxiv.org/abs/2511.10967v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10967.HighDimGaussianRW
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Exact Standard-Gaussian High-Dimensional Acceptance, Limit, and Non-Vacuity

This module proves the exact high-dimensional acceptance and diagonal covariance asymptotics for
the $d$-dimensional standard Gaussian product target $\pi_{\mathrm{std}} =
\mathcal{N}(0, 1)^{\otimes d}$ under the isotropic Gaussian random-walk proposal
$\mathcal{N}(0, (\ell^2/d)\,\boldsymbol{I}_d)$, and establishes non-vacuity and positive
verification of Theorem 4.3 (`\label{0.23}`, `root.tex:489-519`) on this target:

1. **Exact inner acceptance integral** (`integral_mhProductAccept_gaussianStd`):
   $\int_{\mathbb{R}^d} \alpha_d(\boldsymbol{x}, \boldsymbol{x} + \boldsymbol{z})\,
   \pi_{\mathrm{std}}(\boldsymbol{x})\,\mathrm{d}\boldsymbol{x}
   = 2\,\Phi(-\|\boldsymbol{z}\|_2 / 2)$.
2. **Coordinate-symmetry representation and quantitative $O(d^{-1/2})$ convergence**
   (`mul_acceptedIncrementMatrix_gaussianStd_eq_integral`,
   `abs_mul_acceptedIncrementMatrix_gaussianStd_sub_le`,
   `tendsto_mul_acceptedIncrementMatrix_gaussianStd`).
3. **Non-vacuity and positive verification of Theorem 4.3**
   (`theorem43_hypotheses_nonvacuous`, `gaussian_satisfies_theorem43`):
   the i.i.d. standard Gaussian sequence $p_i = \mathcal{N}(0, 1)$, $\ell = 2$, $\bar m = 1$
   satisfies every standing and local hypothesis of Theorem 4.3, every off-diagonal entry of
   $\mathrm{Cov}(\boldsymbol{X}_t, \boldsymbol{X}_{t+1})$ vanishes identically, and
   $d\,(R_d)_{00} \to 0$.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory Complex
open scoped Topology ENNReal NNReal Matrix

namespace Papers.arxiv_2511_10967

/-! ### Exact standard-Gaussian acceptance integral and diagonal covariance limit -/

private lemma hasLaw_linear_stdGaussian {d : ℕ} (z : Fin d → ℝ)
    (hz : Real.sqrt (∑ i : Fin d, (z i) ^ 2) ≠ 0) :
    HasLaw (fun x : Fin d → ℝ ↦ -(∑ i : Fin d, z i * x i) / Real.sqrt (∑ i : Fin d, (z i) ^ 2))
      (gaussianReal 0 1) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  set a : ℝ := Real.sqrt (∑ i : Fin d, (z i) ^ 2)
  set μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  set Z : (Fin d → ℝ) → ℝ := fun x ↦ -(∑ i : Fin d, z i * x i) / a
  have hZ_meas : Measurable Z := by
    dsimp only [Z]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (measurable_pi_apply i)).neg.div_const a
  refine ⟨hZ_meas.aemeasurable, ?_⟩
  have : IsProbabilityMeasure (μ.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply_real, integral_map hZ_meas.aemeasurable (by fun_prop)]
  have hprod : (fun x : Fin d → ℝ ↦ cexp (↑t * ↑(Z x) * I)) =
      fun x : Fin d → ℝ ↦ ∏ i : Fin d, cexp (↑((-(z i) / a) * t) * ↑(x i) * I) := by
    ext x
    rw [← Complex.exp_sum]
    congr 1
    dsimp only [Z]
    have hsum_eq : t * (-(∑ i : Fin d, z i * x i) / a) =
        ∑ i : Fin d, (-(z i) / a * t) * x i := by
      rw [neg_div, mul_neg, Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    calc
      (t : ℂ) * ↑(-(∑ i : Fin d, z i * x i) / a) * I
        = ↑(t * (-(∑ i : Fin d, z i * x i) / a)) * I := by push_cast; ring
      _ = ↑(∑ i : Fin d, (-(z i) / a * t) * x i) * I := by rw [hsum_eq]
      _ = (∑ i : Fin d, (↑((-(z i) / a) * t) * ↑(x i) : ℂ)) * I := by push_cast; rfl
      _ = ∑ i : Fin d, ↑((-(z i) / a) * t) * ↑(x i) * I := by rw [Finset.sum_mul]
  rw [hprod]
  have hpi_int := MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin d ↦ gaussianReal 0 1)
    (f := fun i u ↦ cexp (↑((-(z i) / a) * t) * ↑u * I))
  rw [hpi_int]
  have hterm : ∀ i : Fin d,
      (∫ u : ℝ, cexp (↑((-(z i) / a) * t) * ↑u * I) ∂gaussianReal 0 1) =
        cexp (-((-(z i) / a * t) ^ 2 : ℂ) / 2) := fun i ↦ by
    rw [← charFun_apply_real, charFun_gaussianReal]
    simp only [ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, ofReal_one, one_mul, zero_sub]
    congr 1
    push_cast
    ring
  simp_rw [hterm, ← Complex.exp_sum, charFun_gaussianReal]
  simp only [ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, ofReal_one, one_mul, zero_sub]
  congr 1
  have ha2 : a ^ 2 = ∑ i : Fin d, (z i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (z i))
  have hreal : ∑ i : Fin d, -((-(z i) / a * t) ^ 2) / 2 = -(t ^ 2 / 2) := by
    have hsum : ∑ i : Fin d, -((-(z i) / a * t) ^ 2) / 2 =
        -((∑ i : Fin d, (z i) ^ 2) / a ^ 2) * (t ^ 2 / 2) := by
      rw [neg_mul, Finset.sum_div, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum, ← ha2, div_self (pow_ne_zero 2 hz), neg_one_mul]
  have hcast := congr_arg (fun r : ℝ ↦ (r : ℂ)) hreal
  push_cast at hcast
  simpa using hcast

/-- **Exact standard-Gaussian high-dimensional acceptance integral**: for any dimension $d$ and
fixed increment $\boldsymbol{z} \in \mathbb{R}^d$,
$$\int_{\mathbb{R}^d} \alpha_d(\boldsymbol{x}, \boldsymbol{x} + \boldsymbol{z})\,
  \pi_{\mathrm{std}}(\boldsymbol{x})\,\mathrm{d}\boldsymbol{x}
  = 2\,\Phi\!\Bigl(-\frac{\|\boldsymbol{z}\|_2}{2}\Bigr).$$ -/
theorem integral_mhProductAccept_gaussianStd (d : ℕ) (z : Fin d → ℝ) :
    (∫ x : Fin d → ℝ,
      mhProductAccept (fun _ : Fin d ↦ gaussianTarget 0) x (x + z) *
        productTargetDensity (fun _ : Fin d ↦ gaussianTarget 0) x) =
    2 * cdf (gaussianReal 0 1) (-Real.sqrt (∑ i : Fin d, (z i) ^ 2) / 2) := by
  have hπ_eq : ∀ x : Fin d → ℝ,
      productTargetDensity (fun _ : Fin d ↦ gaussianTarget 0) x =
        ∏ i : Fin d, gaussianPDFReal 0 1 (x i) := fun x ↦ by
    simp only [productTargetDensity_apply, gaussianTarget_eq_gaussianPDFReal]
  have hα_eq : ∀ x : Fin d → ℝ,
      mhProductAccept (fun _ : Fin d ↦ gaussianTarget 0) x (x + z) =
        mhLogAccept (-(∑ i : Fin d, z i * x i) - (∑ i : Fin d, (z i) ^ 2) / 2) := fun x ↦ by
    have hpos : 0 < productTargetDensity (fun _ : Fin d ↦ gaussianTarget 0) x := by
      rw [hπ_eq x]
      exact Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos 0 1 (x i) one_ne_zero
    rw [mhProductAccept_apply, ite_eq_right hpos.ne', mhLogAccept_apply]
    congr 1
    rw [hπ_eq (x + z), hπ_eq x, TauCeti.Probability.prod_gaussianPDFReal_zero_one,
      TauCeti.Probability.prod_gaussianPDFReal_zero_one]
    have hfac : (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ hfac, ← Real.exp_sub]
    congr 1
    have hexp : ∑ i : Fin d, (x i + z i) ^ 2 =
        (∑ i : Fin d, (x i) ^ 2) + 2 * (∑ i : Fin d, z i * x i) + ∑ i : Fin d, (z i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp only [Pi.add_apply]
    rw [hexp]
    ring
  have hbridge :
      (∫ x : Fin d → ℝ,
        mhProductAccept (fun _ : Fin d ↦ gaussianTarget 0) x (x + z) *
          productTargetDensity (fun _ : Fin d ↦ gaussianTarget 0) x) =
      ∫ x : Fin d → ℝ,
        mhLogAccept (-(∑ i : Fin d, z i * x i) - (∑ i : Fin d, (z i) ^ 2) / 2)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
    have hmeas_prod : Measurable (fun x : Fin d → ℝ ↦
        ENNReal.ofReal (∏ i : Fin d, gaussianPDFReal 0 1 (x i))) :=
      ENNReal.measurable_ofReal.comp
        (Finset.measurable_prod Finset.univ fun i _ ↦
          (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i))
    have hpi_wd : (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
        (volume : Measure (Fin d → ℝ)).withDensity
          (fun x ↦ ENNReal.ofReal (∏ i : Fin d, gaussianPDFReal 0 1 (x i))) := by
      have h1 : (fun _ : Fin d ↦ gaussianReal 0 1) =
          fun _ : Fin d ↦ (volume : Measure ℝ).withDensity
            (fun t ↦ ENNReal.ofReal (gaussianPDFReal 0 1 t)) := by
        funext _
        rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
        rfl
      rw [h1]
      have hpi := TauCeti.pi_withDensity (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
        (f := fun _ t ↦ ENNReal.ofReal (gaussianPDFReal 0 1 t))
        (fun _ ↦ ENNReal.measurable_ofReal.comp (measurable_gaussianPDFReal 0 1))
      rw [hpi]
      have hvol : Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) =
          (volume : Measure (Fin d → ℝ)) := rfl
      rw [hvol]
      congr 1
      funext x
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ gaussianPDFReal_nonneg 0 1 (x i))]
    rw [hpi_wd]
    have hwd := integral_withDensity_eq_integral_toReal_smul
      (μ := (volume : Measure (Fin d → ℝ)))
      (f := fun x ↦ ENNReal.ofReal (∏ i : Fin d, gaussianPDFReal 0 1 (x i)))
      hmeas_prod (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
      (fun x ↦ mhLogAccept (-(∑ i : Fin d, z i * x i) - (∑ i : Fin d, (z i) ^ 2) / 2))
    rw [hwd]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg 0 1 (x i)),
      smul_eq_mul, mul_comm, hπ_eq x, hα_eq x]
  rw [hbridge]
  set a : ℝ := Real.sqrt (∑ i : Fin d, (z i) ^ 2)
  by_cases ha : a = 0
  · have hsum0 : ∑ i : Fin d, (z i) ^ 2 = 0 := by
      have h := congr_arg (fun r : ℝ ↦ r ^ 2) ha
      simpa [a, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (z i))] using h
    have hz0 : ∀ i : Fin d, z i = 0 := fun i ↦ by
      have hle : (z i) ^ 2 ≤ ∑ j : Fin d, (z j) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j)) (Finset.mem_univ i)
      have hsq0 : (z i) ^ 2 = 0 := le_antisymm (hle.trans hsum0.le) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have hint1 : (fun x : Fin d → ℝ ↦
        mhLogAccept (-(∑ i : Fin d, z i * x i) - (∑ i : Fin d, (z i) ^ 2) / 2)) = fun _ ↦ 1 := by
      ext x
      simp [hz0]
    rw [hint1, ha, neg_zero, zero_div, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    simp
  · have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
    have hlaw := hasLaw_linear_stdGaussian z ha
    have ha2 : a ^ 2 = ∑ i : Fin d, (z i) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (z i))
    have hfun : (fun x : Fin d → ℝ ↦
        mhLogAccept (-(∑ i : Fin d, z i * x i) - (∑ i : Fin d, (z i) ^ 2) / 2)) =
        fun x : Fin d → ℝ ↦
          mhLogAccept (a * (-(∑ i : Fin d, z i * x i) / a) - a ^ 2 / 2) := by
      ext x
      rw [mul_div_cancel₀ _ ha, ha2]
    rw [hfun, hlaw.integral_mhLogAccept a, abs_of_nonneg ha_nonneg]

/-- Coordinate-symmetry identity for the diagonal accepted increment of the $d$-dimensional
standard Gaussian target under the isotropic Gaussian random-walk proposal. -/
theorem mul_acceptedIncrementMatrix_gaussianStd_eq_integral {d : ℕ} {ℓ : ℝ}
    (hd : 0 < d) (hℓ : 0 < ℓ) :
    (d : ℝ) * acceptedIncrementMatrix (fun _ : Fin d ↦ gaussianTarget 0)
        (gaussianRWProposalDensity d ℓ) ⟨0, hd⟩ ⟨0, hd⟩ =
      ∫ z : Fin d → ℝ,
        (2 * cdf (gaussianReal 0 1) (-Real.sqrt (∑ i : Fin d, (z i) ^ 2) / 2)) *
          (∑ i : Fin d, (z i) ^ 2) ∂(Measure.pi fun _ : Fin d ↦
            gaussianReal 0 (Real.toNNReal (ℓ ^ 2 / (d : ℝ)))) := by
  set pStd : Fin d → ℝ → ℝ := fun _ ↦ gaussianTarget 0
  set μ : Measure (Fin d → ℝ) :=
    Measure.pi fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal (ℓ ^ 2 / (d : ℝ)))
  have hdiag : ∀ i : Fin d,
      acceptedIncrementMatrix pStd (gaussianRWProposalDensity d ℓ) i i =
        ∫ z : Fin d → ℝ,
          (2 * cdf (gaussianReal 0 1) (-Real.sqrt (∑ j : Fin d, (z j) ^ 2) / 2)) *
            (z i) ^ 2 ∂μ := fun i ↦ by
    rw [acceptedIncrementMatrix_apply,
      integral_integral_swap (integrable_acceptedIncrement_prod hd hℓ
        (fun _ ↦ isTargetDensity_gaussianTarget 0) i i),
      integral_pi_gaussianRW hd hℓ]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hinner :
        (∫ x : Fin d → ℝ,
          mhProductAccept pStd x (x + z) * z i * z i * gaussianRWProposalDensity d ℓ z *
            productTargetDensity pStd x) =
        ((z i) ^ 2 * gaussianRWProposalDensity d ℓ z) *
          ∫ x : Fin d → ℝ, mhProductAccept pStd x (x + z) * productTargetDensity pStd x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      ring
    dsimp only
    rw [hinner, integral_mhProductAccept_gaussianStd d z]
    ring
  have hsymm : ∀ i : Fin d,
      acceptedIncrementMatrix pStd (gaussianRWProposalDensity d ℓ) i i =
        acceptedIncrementMatrix pStd (gaussianRWProposalDensity d ℓ) ⟨0, hd⟩ ⟨0, hd⟩ := fun i ↦ by
    rw [hdiag i, hdiag ⟨0, hd⟩]
    let σ : Fin d ≃ Fin d := Equiv.swap ⟨0, hd⟩ i
    have hmp := MeasureTheory.measurePreserving_piCongrLeft (α := fun _ : Fin d ↦ ℝ)
      (μ := fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal (ℓ ^ 2 / (d : ℝ)))) σ
    rw [← hmp.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    have hsum : ∑ j : Fin d, ((MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) σ z) j) ^ 2 =
        ∑ j : Fin d, (z j) ^ 2 := by
      refine Fintype.sum_equiv σ.symm _ _ fun j ↦ ?_
      have h1 : (MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) σ z) (σ (σ.symm j)) =
          z (σ.symm j) :=
        MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin d ↦ ℝ) σ z (σ.symm j)
      simpa using congr_arg (fun r : ℝ ↦ r ^ 2) h1
    have heval : (MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) σ z) i = z ⟨0, hd⟩ := by
      have h1 := MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : Fin d ↦ ℝ) σ z ⟨0, hd⟩
      simpa [σ] using h1
    rw [hsum, heval]
  have hcdf_meas : Measurable (cdf (gaussianReal 0 1)) :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone.measurable
  have hint_i : ∀ i : Fin d,
      Integrable (fun z : Fin d → ℝ ↦
        (2 * cdf (gaussianReal 0 1) (-Real.sqrt (∑ j : Fin d, (z j) ^ 2) / 2)) * (z i) ^ 2) μ :=
    fun i ↦ by
      have hsq_int : Integrable (fun z : Fin d → ℝ ↦ (z i) ^ 2) μ :=
        (MeasureTheory.measurePreserving_eval
          (μ := fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal (ℓ ^ 2 / (d : ℝ)))) i)
          |>.integrable_comp_of_integrable (TauCeti.integrable_pow_gaussianReal 0 _ 2)
      have hmeas : AEStronglyMeasurable (fun z : Fin d → ℝ ↦
          (2 * cdf (gaussianReal 0 1) (-Real.sqrt (∑ j : Fin d, (z j) ^ 2) / 2)) * (z i) ^ 2) μ :=
        (((measurable_const.mul (hcdf_meas.comp
          ((Real.continuous_sqrt.measurable.comp
            (Finset.measurable_sum Finset.univ fun j _ ↦
              (measurable_pi_apply j).pow_const 2)).neg.div_const 2))).mul
          ((measurable_pi_apply i).pow_const 2))).aestronglyMeasurable
      refine hsq_int.mono' hmeas (ae_of_all _ fun z ↦ ?_)
      have hc0 : 0 ≤ 2 * cdf (gaussianReal 0 1) (-Real.sqrt (∑ j : Fin d, (z j) ^ 2) / 2) := by
        have := (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero
          (-Real.sqrt (∑ j : Fin d, (z j) ^ 2) / 2)).le
        linarith
      have hc1 : 2 * cdf (gaussianReal 0 1) (-Real.sqrt (∑ j : Fin d, (z j) ^ 2) / 2) ≤ 1 := by
        have hle : -Real.sqrt (∑ j : Fin d, (z j) ^ 2) / 2 ≤ 0 := by
          have := Real.sqrt_nonneg (∑ j : Fin d, (z j) ^ 2)
          linarith
        have hmono := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hle
        rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hmono
        linarith
      rw [Real.norm_of_nonneg (mul_nonneg hc0 (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) hc1
  calc
    (d : ℝ) * acceptedIncrementMatrix pStd (gaussianRWProposalDensity d ℓ) ⟨0, hd⟩ ⟨0, hd⟩
      = ∑ i : Fin d, acceptedIncrementMatrix pStd (gaussianRWProposalDensity d ℓ) i i := by
        simp_rw [hsymm]
        simp
    _ = ∑ i : Fin d, ∫ z : Fin d → ℝ,
          (2 * cdf (gaussianReal 0 1) (-Real.sqrt (∑ j : Fin d, (z j) ^ 2) / 2)) *
            (z i) ^ 2 ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦ hdiag i
    _ = ∫ z : Fin d → ℝ,
          ∑ i : Fin d,
            (2 * cdf (gaussianReal 0 1) (-Real.sqrt (∑ j : Fin d, (z j) ^ 2) / 2)) *
              (z i) ^ 2 ∂μ := (integral_finsetSum Finset.univ fun i _ ↦ hint_i i).symm
    _ = ∫ z : Fin d → ℝ,
          (2 * cdf (gaussianReal 0 1) (-Real.sqrt (∑ j : Fin d, (z j) ^ 2) / 2)) *
            (∑ i : Fin d, (z i) ^ 2) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [Finset.mul_sum]

private lemma abs_cdf_gaussianReal_sub_le_abs (a b : ℝ) :
    |cdf (gaussianReal 0 1) a - cdf (gaussianReal 0 1) b| ≤ |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := cdf (gaussianReal 0 1))
    (f' := gaussianPDFReal 0 1) (s := univ)
    (fun x _ ↦ (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).hasDerivWithinAt)
    (fun x _ ↦ by
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 x), gaussianPDFReal]
      simp only [sub_zero, NNReal.coe_one, mul_one]
      have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
      have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have := Real.pi_gt_three
        linarith
      have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt
      calc
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
          ≤ 1 * 1 := mul_le_mul hinv hexp (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1)
    convex_univ (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs, one_mul] using h

private lemma integral_sq_sub_norm_sq_gaussianRW {d : ℕ} {ℓ : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ) :
    (∫ z : Fin d → ℝ, ((∑ i : Fin d, (z i) ^ 2) - ℓ ^ 2) ^ 2
      ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal (ℓ ^ 2 / (d : ℝ))))) =
    2 * ℓ ^ 4 / (d : ℝ) := by
  set v : ℝ≥0 := Real.toNNReal (ℓ ^ 2 / (d : ℝ))
  set μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 v
  have hv_coe : (v : ℝ) = ℓ ^ 2 / (d : ℝ) :=
    Real.coe_toNNReal _ (div_nonneg (sq_nonneg ℓ) (Nat.cast_nonneg d))
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hint_sq : ∀ i : Fin d, Integrable (fun z : Fin d → ℝ ↦ (z i) ^ 2) μ := fun i ↦
    (MeasureTheory.measurePreserving_eval
      (μ := fun _ : Fin d ↦ gaussianReal 0 v) i).integrable_comp_of_integrable
      (TauCeti.integrable_pow_gaussianReal 0 v 2)
  have hint_four : ∀ i : Fin d, Integrable (fun z : Fin d → ℝ ↦ (z i) ^ 4) μ := fun i ↦
    (MeasureTheory.measurePreserving_eval
      (μ := fun _ : Fin d ↦ gaussianReal 0 v) i).integrable_comp_of_integrable
      (TauCeti.integrable_pow_gaussianReal 0 v 4)
  have hint_prod_sq : ∀ i j : Fin d,
      Integrable (fun z : Fin d → ℝ ↦ (z i) ^ 2 * (z j) ^ 2) μ := fun i j ↦ by
    have hdom := (hint_four i).add (hint_four j)
    have hmeas : AEStronglyMeasurable (fun z : Fin d → ℝ ↦ (z i) ^ 2 * (z j) ^ 2) μ :=
      (((measurable_pi_apply i).pow_const 2).mul
        ((measurable_pi_apply j).pow_const 2)).aestronglyMeasurable
    refine hdom.mono' hmeas (ae_of_all _ fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    nlinarith [sq_nonneg ((z i) ^ 2 - (z j) ^ 2)]
  have hE2 : ∀ i : Fin d, (∫ z : Fin d → ℝ, (z i) ^ 2 ∂μ) = (v : ℝ) := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval
      (μ := fun _ : Fin d ↦ gaussianReal 0 v) i
    have hE : (∫ z : Fin d → ℝ, (z i) ^ 2 ∂μ) = ∫ u : ℝ, u ^ 2 ∂gaussianReal 0 v := by
      symm
      rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
    rw [hE, TauCeti.Probability.integral_sq_gaussianReal]
    simp
  have hE4 : ∀ i : Fin d, (∫ z : Fin d → ℝ, (z i) ^ 4 ∂μ) = 3 * (v : ℝ) ^ 2 := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval
      (μ := fun _ : Fin d ↦ gaussianReal 0 v) i
    have hE : (∫ z : Fin d → ℝ, (z i) ^ 4 ∂μ) = ∫ u : ℝ, u ^ 4 ∂gaussianReal 0 v := by
      symm
      rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
    have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
    simp only [sub_zero] at h4
    rw [hE, h4]
  have hEij : ∀ i j : Fin d, i ≠ j →
      (∫ z : Fin d → ℝ, (z i) ^ 2 * (z j) ^ 2 ∂μ) = (v : ℝ) ^ 2 := fun i j hij ↦ by
    have hmp := TauCeti.measurePreserving_eval_pair
      (μ := fun _ : Fin d ↦ gaussianReal 0 v) hij
    have hcomp : (∫ z : Fin d → ℝ, (z i) ^ 2 * (z j) ^ 2 ∂μ) =
        ∫ p : ℝ × ℝ, p.1 ^ 2 * p.2 ^ 2 ∂((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
      symm
      rw [← hmp.map_eq,
        integral_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
          (by fun_prop)]
    have hprod_int := integral_prod_mul (μ := gaussianReal 0 v) (ν := gaussianReal 0 v)
      (fun u : ℝ ↦ u ^ 2) (fun u : ℝ ↦ u ^ 2)
    rw [TauCeti.Probability.integral_sq_gaussianReal] at hprod_int
    simpa [sq] using hcomp.trans hprod_int
  have hR_int : Integrable (fun z : Fin d → ℝ ↦ ∑ i : Fin d, (z i) ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_sq i
  have hR2_int : Integrable (fun z : Fin d → ℝ ↦ (∑ i : Fin d, (z i) ^ 2) ^ 2) μ := by
    have heq : (fun z : Fin d → ℝ ↦ (∑ i : Fin d, (z i) ^ 2) ^ 2) =
        fun z : Fin d → ℝ ↦ ∑ i : Fin d, ∑ j : Fin d, (z i) ^ 2 * (z j) ^ 2 := by
      ext z
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    rw [heq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_prod_sq i j
  have hER : (∫ z : Fin d → ℝ, ∑ i : Fin d, (z i) ^ 2 ∂μ) = ℓ ^ 2 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_sq i]
    simp_rw [hE2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hv_coe]
    field_simp [hd_ne]
  have hER2 : (∫ z : Fin d → ℝ, (∑ i : Fin d, (z i) ^ 2) ^ 2 ∂μ) =
      ℓ ^ 4 + 2 * ℓ ^ 4 / (d : ℝ) := by
    have heq : (fun z : Fin d → ℝ ↦ (∑ i : Fin d, (z i) ^ 2) ^ 2) =
        fun z : Fin d → ℝ ↦ ∑ i : Fin d, ∑ j : Fin d, (z i) ^ 2 * (z j) ^ 2 := by
      ext z
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    rw [heq, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_prod_sq i j]
    have hinner : ∀ i : Fin d,
        (∫ z : Fin d → ℝ, ∑ j : Fin d, (z i) ^ 2 * (z j) ^ 2 ∂μ) =
          ((d : ℝ) + 2) * (v : ℝ) ^ 2 := fun i ↦ by
      rw [integral_finsetSum Finset.univ fun j _ ↦ hint_prod_sq i j]
      classical
      have hterm : ∀ j : Fin d,
          (∫ z : Fin d → ℝ, (z i) ^ 2 * (z j) ^ 2 ∂μ) =
            (v : ℝ) ^ 2 + if j = i then 2 * (v : ℝ) ^ 2 else 0 := fun j ↦ by
        split_ifs with hji
        · rw [hji]
          have hpow : (fun z : Fin d → ℝ ↦ (z i) ^ 2 * (z i) ^ 2) =
              fun z : Fin d → ℝ ↦ (z i) ^ 4 := by ext z; ring
          rw [hpow, hE4 i]; ring
        · rw [hEij i j (Ne.symm hji), add_zero]
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hv_coe]
    field_simp [hd_ne]
  have hexp : (fun z : Fin d → ℝ ↦ ((∑ i : Fin d, (z i) ^ 2) - ℓ ^ 2) ^ 2) =
      fun z : Fin d → ℝ ↦
        ((∑ i : Fin d, (z i) ^ 2) ^ 2 - 2 * ℓ ^ 2 * (∑ i : Fin d, (z i) ^ 2)) + ℓ ^ 4 := by
    ext z; ring
  have hsub_int : Integrable (fun z : Fin d → ℝ ↦
      (∑ i : Fin d, (z i) ^ 2) ^ 2 - 2 * ℓ ^ 2 * (∑ i : Fin d, (z i) ^ 2)) μ :=
    hR2_int.sub (hR_int.const_mul (2 * ℓ ^ 2))
  rw [hexp, integral_add hsub_int (integrable_const (ℓ ^ 4)),
    integral_sub hR2_int (hR_int.const_mul (2 * ℓ ^ 2)), integral_const_mul, integral_const,
    hER2, hER]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  ring

/-- **Quantitative $O(d^{-1/2})$ convergence bound for the standard-Gaussian diagonal accepted
increment**: for $d > 0$ and $\ell > 0$,
$$\Bigl|d\,(\mathrm{acceptedIncrementMatrix}(\pi_{\mathrm{std}}, \Phi_d))_{00} -
  \ell^2 \cdot 2\,\Phi\Bigl(-\frac{\ell}{2}\Bigr)\Bigr|
  \le \frac{(1 + \ell)\,\sqrt{2}\,\ell^2}{\sqrt{d}}.$$ -/
theorem abs_mul_acceptedIncrementMatrix_gaussianStd_sub_le {d : ℕ} {ℓ : ℝ}
    (hd : 0 < d) (hℓ : 0 < ℓ) :
    |(d : ℝ) * acceptedIncrementMatrix (fun _ : Fin d ↦ gaussianTarget 0)
        (gaussianRWProposalDensity d ℓ) ⟨0, hd⟩ ⟨0, hd⟩ -
      ℓ ^ 2 * (2 * cdf (gaussianReal 0 1) (-ℓ / 2))| ≤
    (1 + ℓ) * Real.sqrt 2 * ℓ ^ 2 / Real.sqrt (d : ℝ) := by
  set v : ℝ≥0 := Real.toNNReal (ℓ ^ 2 / (d : ℝ))
  set μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 v
  have hcdf_meas : Measurable (cdf (gaussianReal 0 1)) :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone.measurable
  rw [mul_acceptedIncrementMatrix_gaussianStd_eq_integral hd hℓ]
  have hconst : ℓ ^ 2 * (2 * cdf (gaussianReal 0 1) (-ℓ / 2)) =
      ∫ _z : Fin d → ℝ, ℓ ^ 2 * (2 * cdf (gaussianReal 0 1) (-ℓ / 2)) ∂μ := by
    rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hconst]
  have hint_lhs : Integrable (fun z : Fin d → ℝ ↦
      (2 * cdf (gaussianReal 0 1) (-Real.sqrt (∑ i : Fin d, (z i) ^ 2) / 2)) *
        (∑ i : Fin d, (z i) ^ 2)) μ := by
    have hsum_int : Integrable (fun z : Fin d → ℝ ↦ ∑ i : Fin d, (z i) ^ 2) μ :=
      integrable_finsetSum Finset.univ fun i _ ↦
        (MeasureTheory.measurePreserving_eval
          (μ := fun _ : Fin d ↦ gaussianReal 0 v) i).integrable_comp_of_integrable
          (TauCeti.integrable_pow_gaussianReal 0 v 2)
    have hmeas : AEStronglyMeasurable (fun z : Fin d → ℝ ↦
        (2 * cdf (gaussianReal 0 1) (-Real.sqrt (∑ i : Fin d, (z i) ^ 2) / 2)) *
          (∑ i : Fin d, (z i) ^ 2)) μ :=
      ((measurable_const.mul (hcdf_meas.comp
        ((Real.continuous_sqrt.measurable.comp
          (Finset.measurable_sum Finset.univ fun j _ ↦
            (measurable_pi_apply j).pow_const 2)).neg.div_const 2))).mul
        (Finset.measurable_sum Finset.univ fun j _ ↦
          (measurable_pi_apply j).pow_const 2)).aestronglyMeasurable
    refine hsum_int.mono' hmeas (ae_of_all _ fun z ↦ ?_)
    have hS0 : 0 ≤ ∑ i : Fin d, (z i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (z i)
    have hc0 : 0 ≤ 2 * cdf (gaussianReal 0 1) (-Real.sqrt (∑ i : Fin d, (z i) ^ 2) / 2) := by
      have hc := (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero
        (-Real.sqrt (∑ i : Fin d, (z i) ^ 2) / 2)).le
      linarith
    have hc1 : 2 * cdf (gaussianReal 0 1) (-Real.sqrt (∑ i : Fin d, (z i) ^ 2) / 2) ≤ 1 := by
      have hmono := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
        (show -Real.sqrt (∑ i : Fin d, (z i) ^ 2) / 2 ≤ 0 by
          linarith [Real.sqrt_nonneg (∑ i : Fin d, (z i) ^ 2)])
      rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hmono
      linarith
    rw [Real.norm_of_nonneg (mul_nonneg hc0 hS0)]
    exact mul_le_of_le_one_left hS0 hc1
  rw [← integral_sub hint_lhs (integrable_const _)]
  have hLip : ∀ z : Fin d → ℝ,
      |(2 * cdf (gaussianReal 0 1) (-Real.sqrt (∑ i : Fin d, (z i) ^ 2) / 2)) *
          (∑ i : Fin d, (z i) ^ 2) -
        ℓ ^ 2 * (2 * cdf (gaussianReal 0 1) (-ℓ / 2))| ≤
      (1 + ℓ) * |(∑ i : Fin d, (z i) ^ 2) - ℓ ^ 2| := fun z ↦ by
    set u : ℝ := ∑ i : Fin d, (z i) ^ 2
    have hu : 0 ≤ u := Finset.sum_nonneg fun i _ ↦ sq_nonneg (z i)
    set h1 : ℝ := 2 * cdf (gaussianReal 0 1) (-Real.sqrt u / 2)
    set h2 : ℝ := 2 * cdf (gaussianReal 0 1) (-ℓ / 2)
    have hh1_nn : 0 ≤ h1 := by
      have hc := (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-Real.sqrt u / 2)).le
      linarith
    have hh1_le : h1 ≤ 1 := by
      have hmono := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
        (show -Real.sqrt u / 2 ≤ 0 by linarith [Real.sqrt_nonneg u])
      rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hmono
      linarith
    have hdiff_h : |h1 - h2| ≤ |u - ℓ ^ 2| / ℓ := by
      have hc := abs_cdf_gaussianReal_sub_le_abs (-Real.sqrt u / 2) (-ℓ / 2)
      have h12 : |h1 - h2| ≤ |Real.sqrt u - ℓ| := by
        have heq1 : h1 - h2 = 2 * (cdf (gaussianReal 0 1) (-Real.sqrt u / 2) -
            cdf (gaussianReal 0 1) (-ℓ / 2)) := by dsimp only [h1, h2]; ring
        have heq2 : |-Real.sqrt u / 2 - -ℓ / 2| = |Real.sqrt u - ℓ| / 2 := by
          have : -Real.sqrt u / 2 - -ℓ / 2 = -(Real.sqrt u - ℓ) / 2 := by ring
          rw [this, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [heq1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [heq2] at hc
        linarith
      have hsqrt_le : |Real.sqrt u - ℓ| ≤ |u - ℓ ^ 2| / ℓ := by
        have hpos : 0 < Real.sqrt u + ℓ := by linarith [Real.sqrt_nonneg u]
        have hprod : (Real.sqrt u - ℓ) * (Real.sqrt u + ℓ) = u - ℓ ^ 2 := by
          nlinarith [Real.sq_sqrt hu]
        rw [le_div_iff₀ hℓ]
        have h1' : |Real.sqrt u - ℓ| * ℓ ≤ |Real.sqrt u - ℓ| * (Real.sqrt u + ℓ) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg u]) (abs_nonneg _)
        have h2' : |Real.sqrt u - ℓ| * (Real.sqrt u + ℓ) = |u - ℓ ^ 2| := by
          rw [← abs_of_pos hpos, ← abs_mul, hprod]
        linarith
      exact h12.trans hsqrt_le
    calc
      |h1 * u - ℓ ^ 2 * h2|
        = |h1 * (u - ℓ ^ 2) + (h1 - h2) * ℓ ^ 2| := by congr 1; ring
      _ ≤ |h1 * (u - ℓ ^ 2)| + |(h1 - h2) * ℓ ^ 2| := abs_add_le _ _
      _ = h1 * |u - ℓ ^ 2| + |h1 - h2| * ℓ ^ 2 := by
          rw [abs_mul h1, abs_mul (h1 - h2), abs_of_nonneg hh1_nn, abs_of_nonneg (sq_nonneg ℓ)]
      _ ≤ 1 * |u - ℓ ^ 2| + (|u - ℓ ^ 2| / ℓ) * ℓ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hh1_le (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hdiff_h (sq_nonneg ℓ))
      _ = (1 + ℓ) * |u - ℓ ^ 2| := by field_simp [hℓ.ne']
  have hint_abs : Integrable (fun z : Fin d → ℝ ↦ |(∑ i : Fin d, (z i) ^ 2) - ℓ ^ 2|) μ := by
    have hsum_int : Integrable (fun z : Fin d → ℝ ↦ ∑ i : Fin d, (z i) ^ 2) μ :=
      integrable_finsetSum Finset.univ fun i _ ↦
        (MeasureTheory.measurePreserving_eval
          (μ := fun _ : Fin d ↦ gaussianReal 0 v) i).integrable_comp_of_integrable
          (TauCeti.integrable_pow_gaussianReal 0 v 2)
    exact (hsum_int.sub (integrable_const (ℓ ^ 2))).norm
  have h1 : |∫ z : Fin d → ℝ,
        ((2 * cdf (gaussianReal 0 1) (-Real.sqrt (∑ i : Fin d, (z i) ^ 2) / 2)) *
            (∑ i : Fin d, (z i) ^ 2) -
          ℓ ^ 2 * (2 * cdf (gaussianReal 0 1) (-ℓ / 2))) ∂μ| ≤
      (1 + ℓ) * ∫ z : Fin d → ℝ, |(∑ i : Fin d, (z i) ^ 2) - ℓ ^ 2| ∂μ := by
    calc
      |∫ z : Fin d → ℝ,
          ((2 * cdf (gaussianReal 0 1) (-Real.sqrt (∑ i : Fin d, (z i) ^ 2) / 2)) *
              (∑ i : Fin d, (z i) ^ 2) -
            ℓ ^ 2 * (2 * cdf (gaussianReal 0 1) (-ℓ / 2))) ∂μ|
        ≤ ∫ z : Fin d → ℝ,
            |(2 * cdf (gaussianReal 0 1) (-Real.sqrt (∑ i : Fin d, (z i) ^ 2) / 2)) *
                (∑ i : Fin d, (z i) ^ 2) -
              ℓ ^ 2 * (2 * cdf (gaussianReal 0 1) (-ℓ / 2))| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z : Fin d → ℝ, (1 + ℓ) * |(∑ i : Fin d, (z i) ^ 2) - ℓ ^ 2| ∂μ :=
          integral_mono (hint_lhs.sub (integrable_const _)).norm (hint_abs.const_mul _) hLip
      _ = (1 + ℓ) * ∫ z : Fin d → ℝ, |(∑ i : Fin d, (z i) ^ 2) - ℓ ^ 2| ∂μ :=
          integral_const_mul _ _
  set t : ℝ := Real.sqrt 2 * ℓ ^ 2 / Real.sqrt (d : ℝ)
  have ht_pos : 0 < t := by positivity
  have hint_sq_diff :
      Integrable (fun z : Fin d → ℝ ↦ ((∑ i : Fin d, (z i) ^ 2) - ℓ ^ 2) ^ 2) μ := by
    have hR_int : Integrable (fun z : Fin d → ℝ ↦ ∑ i : Fin d, (z i) ^ 2) μ :=
      integrable_finsetSum Finset.univ fun i _ ↦
        (MeasureTheory.measurePreserving_eval
          (μ := fun _ : Fin d ↦ gaussianReal 0 v) i).integrable_comp_of_integrable
          (TauCeti.integrable_pow_gaussianReal 0 v 2)
    have hR2_int : Integrable (fun z : Fin d → ℝ ↦ (∑ i : Fin d, (z i) ^ 2) ^ 2) μ := by
      have heq : (fun z : Fin d → ℝ ↦ (∑ i : Fin d, (z i) ^ 2) ^ 2) =
          fun z : Fin d → ℝ ↦ ∑ i : Fin d, ∑ j : Fin d, (z i) ^ 2 * (z j) ^ 2 := by
        ext z
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      rw [heq]
      refine integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ ?_
      have hi4 : Integrable (fun z : Fin d → ℝ ↦ (z i) ^ 4) μ :=
        (MeasureTheory.measurePreserving_eval
          (μ := fun _ : Fin d ↦ gaussianReal 0 v) i).integrable_comp_of_integrable
          (TauCeti.integrable_pow_gaussianReal 0 v 4)
      have hj4 : Integrable (fun z : Fin d → ℝ ↦ (z j) ^ 4) μ :=
        (MeasureTheory.measurePreserving_eval
          (μ := fun _ : Fin d ↦ gaussianReal 0 v) j).integrable_comp_of_integrable
          (TauCeti.integrable_pow_gaussianReal 0 v 4)
      refine (hi4.add hj4).mono' ((((measurable_pi_apply i).pow_const 2).mul
        ((measurable_pi_apply j).pow_const 2)).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      nlinarith [sq_nonneg ((z i) ^ 2 - (z j) ^ 2)]
    have hexp : (fun z : Fin d → ℝ ↦ ((∑ i : Fin d, (z i) ^ 2) - ℓ ^ 2) ^ 2) =
        fun z : Fin d → ℝ ↦
          ((∑ i : Fin d, (z i) ^ 2) ^ 2 - 2 * ℓ ^ 2 * (∑ i : Fin d, (z i) ^ 2)) + ℓ ^ 4 := by
      ext z; ring
    rw [hexp]
    exact (hR2_int.sub (hR_int.const_mul _)).add (integrable_const _)
  have hamgm : (∫ z : Fin d → ℝ, |(∑ i : Fin d, (z i) ^ 2) - ℓ ^ 2| ∂μ) ≤ t := by
    have hpt : ∀ z : Fin d → ℝ,
        |(∑ i : Fin d, (z i) ^ 2) - ℓ ^ 2| ≤
          t / 2 + ((∑ i : Fin d, (z i) ^ 2) - ℓ ^ 2) ^ 2 / (2 * t) := fun z ↦ by
      have hsq : 0 ≤ (|(∑ i : Fin d, (z i) ^ 2) - ℓ ^ 2| - t) ^ 2 := sq_nonneg _
      have h2t : 0 < 2 * t := mul_pos two_pos ht_pos
      rw [← mul_le_mul_iff_left₀ h2t]
      have hsq_abs : |(∑ i : Fin d, (z i) ^ 2) - ℓ ^ 2| ^ 2 =
          ((∑ i : Fin d, (z i) ^ 2) - ℓ ^ 2) ^ 2 := sq_abs _
      field_simp [h2t.ne']
      nlinarith
    calc
      (∫ z : Fin d → ℝ, |(∑ i : Fin d, (z i) ^ 2) - ℓ ^ 2| ∂μ)
        ≤ ∫ z : Fin d → ℝ, (t / 2 + ((∑ i : Fin d, (z i) ^ 2) - ℓ ^ 2) ^ 2 / (2 * t)) ∂μ :=
          integral_mono hint_abs ((integrable_const _).add (hint_sq_diff.div_const _)) hpt
      _ = t / 2 + (∫ z : Fin d → ℝ, ((∑ i : Fin d, (z i) ^ 2) - ℓ ^ 2) ^ 2 ∂μ) / (2 * t) := by
          rw [integral_add (integrable_const _) (hint_sq_diff.div_const _), integral_const,
            integral_div]
          simp [Measure.real]
      _ = t / 2 + (2 * ℓ ^ 4 / (d : ℝ)) / (2 * t) := by
          rw [integral_sq_sub_norm_sq_gaussianRW hd hℓ]
      _ = t := by
          have hsd : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
          have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hsd_ne : Real.sqrt (d : ℝ) ≠ 0 := by positivity
          have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
          have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
          dsimp only [t]
          field_simp [hsd_ne, hs2_ne, hd_ne, hℓ.ne']
          nlinarith [hsd, hs2]
  calc
    |∫ z : Fin d → ℝ,
        ((2 * cdf (gaussianReal 0 1) (-Real.sqrt (∑ i : Fin d, (z i) ^ 2) / 2)) *
            (∑ i : Fin d, (z i) ^ 2) -
          ℓ ^ 2 * (2 * cdf (gaussianReal 0 1) (-ℓ / 2))) ∂μ|
      ≤ (1 + ℓ) * ∫ z : Fin d → ℝ, |(∑ i : Fin d, (z i) ^ 2) - ℓ ^ 2| ∂μ := h1
    _ ≤ (1 + ℓ) * t := mul_le_mul_of_nonneg_left hamgm (by linarith)
    _ = (1 + ℓ) * Real.sqrt 2 * ℓ ^ 2 / Real.sqrt (d : ℝ) := by dsimp only [t]; ring

/-- **Exact high-dimensional limit of the standard-Gaussian diagonal accepted increment**:
for every $\ell > 0$,
$$\lim_{d \to \infty} d\,(\mathrm{acceptedIncrementMatrix}(\pi_{\mathrm{std}}, \Phi_d))_{00}
  = \ell^2 \cdot 2\,\Phi\Bigl(-\frac{\ell}{2}\Bigr).$$ -/
theorem tendsto_mul_acceptedIncrementMatrix_gaussianStd {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Tendsto
      (fun d : ℕ ↦
        if hd : 0 < d then
          (d : ℝ) * acceptedIncrementMatrix (fun _ : Fin d ↦ gaussianTarget 0)
            (gaussianRWProposalDensity d ℓ) ⟨0, hd⟩ ⟨0, hd⟩
        else 0)
      atTop (𝓝 (ℓ ^ 2 * (2 * cdf (gaussianReal 0 1) (-ℓ / 2)))) := by
  have hbound_tendsto :
      Tendsto (fun d : ℕ ↦ (1 + ℓ) * Real.sqrt 2 * ℓ ^ 2 / Real.sqrt (d : ℝ)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun d : ℕ ↦ Real.sqrt (d : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsqrt)
  rw [Metric.tendsto_atTop] at hbound_tendsto ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hbound_tendsto ε hε
  refine ⟨max N 1, fun d hd ↦ ?_⟩
  have hd_pos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hd)
  simp only [hd_pos, ↓reduceDIte, Real.dist_eq]
  have h1 := abs_mul_acceptedIncrementMatrix_gaussianStd_sub_le hd_pos hℓ
  have h2 := hN d ((le_max_left N 1).trans hd)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  exact h1.trans_lt h2

/-! ### Non-vacuity witness and positive Theorem 4.3 verification on the standard Gaussian -/

private lemma deriv_log_gaussianTarget_zero (x : ℝ) :
    deriv (fun t : ℝ ↦ Real.log (gaussianTarget 0 t)) x = -x := by
  have hlog : (fun t : ℝ ↦ Real.log (gaussianTarget 0 t)) =
      fun t : ℝ ↦ -Real.log (Real.sqrt (2 * Real.pi)) - t ^ 2 / 2 := by
    ext t
    rw [gaussianTarget_apply, sub_zero, Real.log_mul (by positivity) (Real.exp_ne_zero _),
      Real.log_inv, Real.log_exp]
    ring
  rw [hlog]
  have hd : HasDerivAt (fun t : ℝ ↦ -Real.log (Real.sqrt (2 * Real.pi)) - t ^ 2 / 2) (-x) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x :=
      (((hasDerivAt_id x).pow 2).div_const 2).congr_deriv (by simp)
    exact ((hasDerivAt_const x _).sub h1).congr_deriv (by ring)
  exact hd.deriv

private lemma acceptedIncrementMatrix_gaussianStd_offDiag {d : ℕ} {ℓ : ℝ}
    {i j : Fin d} (hij : i ≠ j) :
    acceptedIncrementMatrix (fun _ : Fin d ↦ gaussianTarget 0)
      (gaussianRWProposalDensity d ℓ) i j = 0 := by
  classical
  set pStd : Fin d → ℝ → ℝ := fun _ ↦ gaussianTarget 0
  let flipEquiv : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
    MeasurableEquiv.piCongrRight fun k ↦
      if k = i then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ
  have hflip_apply : ∀ (x : Fin d → ℝ) (k : Fin d),
      flipEquiv x k = if k = i then -(x k) else x k := fun x k ↦ by
    dsimp only [flipEquiv]
    change (if k = i then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ) (x k) = _
    split_ifs <;> rfl
  have hflip_mp : MeasurePreserving flipEquiv volume volume := by
    refine MeasureTheory.measurePreserving_pi _ _ fun k ↦ ?_
    by_cases hki : k = i
    · simp only [hki, ↓reduceIte]
      exact Measure.measurePreserving_neg volume
    · simp only [hki, ↓reduceIte]
      exact MeasurePreserving.id volume
  have hflip_add : ∀ x z : Fin d → ℝ, flipEquiv (x + z) = flipEquiv x + flipEquiv z :=
    fun x z ↦ by
      ext k
      simp only [Pi.add_apply, hflip_apply]
      split_ifs <;> ring
  have hflip_π : ∀ x : Fin d → ℝ,
      productTargetDensity pStd (flipEquiv x) = productTargetDensity pStd x := fun x ↦ by
    simp only [productTargetDensity_apply, pStd]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [hflip_apply]
    split_ifs
    · simp [gaussianTarget_apply]
    · rfl
  have hflip_Φ : ∀ z : Fin d → ℝ,
      gaussianRWProposalDensity d ℓ (flipEquiv z) = gaussianRWProposalDensity d ℓ z := fun z ↦ by
    simp only [gaussianRWProposalDensity_apply]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [hflip_apply]
    split_ifs
    · simp [gaussianPDFReal]
    · rfl
  have hflip_α : ∀ x z : Fin d → ℝ,
      mhProductAccept pStd (flipEquiv x) (flipEquiv x + flipEquiv z) =
        mhProductAccept pStd x (x + z) := fun x z ↦ by
    rw [← hflip_add, mhProductAccept_apply, mhProductAccept_apply, hflip_π, hflip_π]
  rw [acceptedIncrementMatrix_apply]
  have hneg :
      (∫ x : Fin d → ℝ, ∫ z : Fin d → ℝ,
        mhProductAccept pStd x (x + z) * z i * z j * gaussianRWProposalDensity d ℓ z *
          productTargetDensity pStd x) =
      -(∫ x : Fin d → ℝ, ∫ z : Fin d → ℝ,
        mhProductAccept pStd x (x + z) * z i * z j * gaussianRWProposalDensity d ℓ z *
          productTargetDensity pStd x) := by
    have h1 := hflip_mp.integral_comp' (g := fun x : Fin d → ℝ ↦
      ∫ z : Fin d → ℝ,
        mhProductAccept pStd x (x + z) * z i * z j * gaussianRWProposalDensity d ℓ z *
          productTargetDensity pStd x)
    conv_lhs => rw [← h1]
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have h2 := hflip_mp.integral_comp' (g := fun z : Fin d → ℝ ↦
      mhProductAccept pStd (flipEquiv x) (flipEquiv x + z) * z i * z j *
        gaussianRWProposalDensity d ℓ z * productTargetDensity pStd (flipEquiv x))
    conv_lhs => rw [← h2]
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [hflip_α, hflip_Φ, hflip_π]
    have hzi : flipEquiv z i = -(z i) := by rw [hflip_apply]; simp
    have hzj : flipEquiv z j = z j := by rw [hflip_apply]; simp [hij.symm]
    rw [hzi, hzj]
    ring
  linarith

/-- **Non-vacuity witness for the hypotheses of Theorem 4.3 (`root.tex:489-505`)**:
the i.i.d. standard Gaussian sequence $p_i = \mathcal{N}(0, 1)$, $\ell = 2$, $\bar m = 1$
satisfies every standing and local hypothesis of Theorem 4.3. -/
theorem theorem43_hypotheses_nonvacuous :
    ∃ (p : ℕ → ℝ → ℝ) (ℓ mBar : ℝ),
      (∀ i, IsTargetDensity (p i)) ∧
      (∀ i, IsSymmetric0 (p i)) ∧
      (∀ i x, 0 < p i x) ∧
      (∀ i, ContDiff ℝ 2 (p i)) ∧
      (∀ i, 0 < targetVar (p i)) ∧
      (∀ i, 0 < fisherInfo (p i)) ∧
      (∀ i, Integrable (fun x : ℝ ↦ (deriv (fun t ↦ Real.log (p i t)) x) ^ 2 * p i x) volume) ∧
      (∀ i, Integrable (fun x : ℝ ↦ |deriv (fun t ↦ Real.log (p i t)) x| ^ 3 * p i x) volume) ∧
      (∀ i, Integrable (fun x : ℝ ↦ |deriv (deriv (fun t ↦ Real.log (p i t))) x| * p i x)
        volume) ∧
      0 < ℓ ∧ 0 < mBar ∧
      Tendsto (fun d : ℕ ↦ avgFisherInfo (fun i : Fin d ↦ p i.val)) atTop (𝓝 mBar) := by
  refine ⟨fun _ ↦ gaussianTarget 0, 2, 1,
    fun _ ↦ isTargetDensity_gaussianTarget 0,
    fun _ ↦ isSymmetric0_iff.mpr fun x ↦ by simp [gaussianTarget_apply],
    fun _ x ↦ gaussianTarget_pos 0 x,
    fun _ ↦ ?_,
    fun _ ↦ by simp [targetVar_gaussianTarget],
    fun _ ↦ by simp [fisherInfo_gaussianTarget],
    fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_,
    by norm_num, by norm_num, ?_⟩
  · rw [gaussianTarget_def]
    fun_prop
  · simp_rw [deriv_log_gaussianTarget_zero, neg_sq]
    exact (isTargetDensity_gaussianTarget 0).integrable_mul_sq
  · simp_rw [deriv_log_gaussianTarget_zero, abs_neg]
    have h4 : Integrable (fun x : ℝ ↦ x ^ 4 * gaussianTarget 0 x) volume := by
      refine (integrable_mul_gaussianPDFReal_pow one_ne_zero 4).congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [gaussianTarget_eq_gaussianPDFReal]
    have hdom := (isProbDensity_gaussianTarget 0).integrable.add h4
    refine hdom.mono' (((continuous_abs.measurable.pow_const 3).mul
      (isProbDensity_gaussianTarget 0).measurable).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    have hπ := (gaussianTarget_pos 0 x).le
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) 3) hπ)]
    have hab3 : |x| ^ 3 ≤ 1 + x ^ 4 := by
      have h1 : 0 ≤ (|x| - 1) ^ 2 * (|x| ^ 2 + |x| + 1) := by positivity
      have h2 : |x| ^ 4 = x ^ 4 := by
        calc
          |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
          _ = (x ^ 2) ^ 2 := by rw [sq_abs]
          _ = x ^ 4 := by ring
      nlinarith [abs_nonneg x, h1, h2]
    dsimp only [Pi.add_apply]
    calc
      |x| ^ 3 * gaussianTarget 0 x ≤ (1 + x ^ 4) * gaussianTarget 0 x :=
        mul_le_mul_of_nonneg_right hab3 hπ
      _ = gaussianTarget 0 x + x ^ 4 * gaussianTarget 0 x := by ring
  · have hd2 : ∀ x : ℝ, deriv (deriv (fun t : ℝ ↦ Real.log (gaussianTarget 0 t))) x = -1 := by
      intro x
      have heq : deriv (fun t : ℝ ↦ Real.log (gaussianTarget 0 t)) = fun t : ℝ ↦ -t :=
        funext deriv_log_gaussianTarget_zero
      rw [heq]
      exact (hasDerivAt_id x).neg.deriv
    simp_rw [hd2, abs_neg, abs_one, one_mul]
    exact (isProbDensity_gaussianTarget 0).integrable
  · have hev : ∀ᶠ d : ℕ in atTop,
        avgFisherInfo (fun _ : Fin d ↦ gaussianTarget 0) = (1 : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with d hd
      rw [avgFisherInfo_def]
      simp [fisherInfo_gaussianTarget, Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- **Positive verification of Theorem 4.3 on the standard Gaussian product target**:
for $p_i = \mathcal{N}(0, 1)$, $\ell = 2$, and $\bar m = 1$, every off-diagonal entry of the
unit-lag covariance matrix vanishes identically and the scaled diagonal remainder satisfies
$d\,\bigl(\mathrm{Cov}(\boldsymbol{X}_t, \boldsymbol{X}_{t+1})_{00} -
(\boldsymbol{A}_d)_{00}\bigr) \to 0$ as $d \to \infty$. -/
theorem gaussian_satisfies_theorem43 :
    (∀ (d : ℕ) (_ : 0 < d) (i j : Fin d), i ≠ j →
      mhProductUnitLagCovMatrix (fun _ : Fin d ↦ gaussianTarget 0)
        (gaussianRWProposalDensity d 2) i j = 0) ∧
    Tendsto
      (fun d : ℕ ↦
        if hd : 0 < d then
          (d : ℝ) *
            (mhProductUnitLagCovMatrix (fun _ : Fin d ↦ gaussianTarget 0)
              (gaussianRWProposalDensity d 2) ⟨0, hd⟩ ⟨0, hd⟩ -
            leadingCovMatrix (fun _ : Fin d ↦ targetVar (gaussianTarget 0)) 2 1 ⟨0, hd⟩ ⟨0, hd⟩)
        else 0)
      atTop (𝓝 0) := by
  constructor
  · intro d hd i j hij
    rw [mhProductUnitLagCovMatrix_gaussianRW_eq hd (by norm_num)
      (fun _ ↦ isTargetDensity_gaussianTarget 0) i j,
      acceptedIncrementMatrix_gaussianStd_offDiag hij, targetCovMatrix_def,
      Matrix.diagonal_apply_ne _ hij]
    ring
  · have hlim := tendsto_mul_acceptedIncrementMatrix_gaussianStd (by norm_num : (0 : ℝ) < 2)
    have hsub : Tendsto
        (fun d : ℕ ↦
          -(1 / 2 : ℝ) *
            ((if hd : 0 < d then
                (d : ℝ) * acceptedIncrementMatrix (fun _ : Fin d ↦ gaussianTarget 0)
                  (gaussianRWProposalDensity d 2) ⟨0, hd⟩ ⟨0, hd⟩
              else 0) -
              (2 : ℝ) ^ 2 * (2 * cdf (gaussianReal 0 1) (-(2 : ℝ) / 2))))
        atTop (𝓝 0) := by
      have h0 : Tendsto
          (fun d : ℕ ↦
            (if hd : 0 < d then
              (d : ℝ) * acceptedIncrementMatrix (fun _ : Fin d ↦ gaussianTarget 0)
                (gaussianRWProposalDensity d 2) ⟨0, hd⟩ ⟨0, hd⟩
            else 0) -
              (2 : ℝ) ^ 2 * (2 * cdf (gaussianReal 0 1) (-(2 : ℝ) / 2)))
          atTop (𝓝 0) := by
        have h00 := hlim.sub
          (tendsto_const_nhds (x := (2 : ℝ) ^ 2 * (2 * cdf (gaussianReal 0 1) (-(2 : ℝ) / 2))))
        rwa [sub_self] at h00
      simpa using (tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul h0
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_pos : 0 < d := hd
    have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd_pos).ne'
    simp only [hd_pos, ↓reduceDIte]
    rw [mhProductUnitLagCovMatrix_gaussianRW_eq hd_pos (by norm_num)
      (fun _ ↦ isTargetDensity_gaussianTarget 0) ⟨0, hd_pos⟩ ⟨0, hd_pos⟩,
      targetCovMatrix_def, Matrix.diagonal_apply_eq, leadingCovMatrix_apply_self,
      Real.sqrt_one, mul_one]
    have harg : -((2 : ℝ) / 2) = -(2 : ℝ) / 2 := by ring
    rw [harg]
    field_simp [hd_ne]
    ring

end Papers.arxiv_2511_10967

end
