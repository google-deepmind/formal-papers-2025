module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Ridge Kernel Averaging and
   Uniform Approximation", arXiv:2508.17410, https://arxiv.org/abs/2508.17410. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17410.RidgeKernels

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

/-!
# Random-Kernel Networks: Architecture, $L^2$ Error, and Continuous Coefficient Density

This module formalizes the random-kernel network architecture, $L^2(\mu)$ mean-square and
Chebyshev tail bounds, and uniform density of bounded continuous coefficients in $H_\rho$,
under standard Lean axioms.

1. **Architecture and mean kernel**: Given a random kernel $k : \Omega \times \mathbb{R} \times
   \mathbb{R} \to \mathbb{R}$ on a probability space $(\Omega, P)$ with $|k(\omega, s, t)| \le 1$
   and mean kernel $K(s, t) = \mathbb{E}_\omega[k(\omega, s, t)]$, a width-$N$ random-kernel
   network with i.i.d. parameters $(z_i)_{i=1}^N \sim \rho^{\otimes N}$ and independent random
   features $(\omega_i)_{i=1}^N \sim P^{\otimes N}$ is given by
   $$F_N(x) = \frac{1}{N} \sum_{i=1}^N c(z_i)\, k(\omega_i, \langle a_i, x \rangle + b_i, t_i).$$
2. **$L^2(\mu)$ and Chebyshev tail bounds**: For any probability measure $\mu$ on $\mathbb{R}^d$
   and $c \in L^2(\rho)$ with $\|c\|_{L^2(\rho)} \le C$,
   $$\mathbb{E}\big[\|F_N - f\|_{L^2(\mu)}^2\big] \le \frac{C^2}{N}
   \quad\text{and}\quad
   \mathbb{P}\big[\|F_N - f\|_{L^2(\mu)} > \varepsilon\big] \le \frac{C^2}{N \varepsilon^2}.$$
3. **Uniform density of continuous coefficients**: On the parameter space, functions in $H_\rho$
   with bounded continuous coefficients are uniformly dense in $H_\rho$.

## Main declarations

* `Papers.arxiv_2508_17410.meanKernel`, `Papers.arxiv_2508_17410.abs_meanKernel_le_one`,
  `Papers.arxiv_2508_17410.continuous_meanKernel`: expected kernel
  $K(s, t) = \mathbb{E}[k]$.
* `Papers.arxiv_2508_17410.randomNetwork`, `Papers.arxiv_2508_17410.jointSampleMeasure`:
  width-$N$ random-kernel network and i.i.d. product measure
  $\rho^{\otimes N} \otimes P^{\otimes N}$.
* `Papers.arxiv_2508_17410.randomNetwork_mse_le`,
  `Papers.arxiv_2508_17410.randomNetwork_prob_l2_sq_gt_le`,
  `Papers.arxiv_2508_17410.randomNetwork_prob_l2_gt_le`: $L^2(\mu)$ MSE and Chebyshev bounds.
* `Papers.arxiv_2508_17410.exists_continuous_approx_integralFun`: uniform density of bounded
  continuous coefficients in $H_\rho$.

## Source correspondence

* `random-nn.tex` (Section 3, `arXiv:2508.17410v1`):
  - Architecture & mean kernel: `meanKernel`, `randomNetwork`, `jointSampleMeasure`.
  - Theorem 9: `randomNetwork_mse_le`, `randomNetwork_prob_l2_sq_gt_le`,
    `randomNetwork_prob_l2_gt_le`.
  - Lemma 10: `exists_continuous_approx_integralFun`.
-/

namespace Papers.arxiv_2508_17410

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Random Kernel Architecture and Mean Kernel -/

section Architecture

/-- Expected kernel $K(s, t) = \int_\Omega k(\omega, s, t) \, dP(\omega)$. -/
@[expose, nolint defsWithUnderscore]
def meanKernel {Ω : Type*} [MeasurableSpace Ω] (k : Ω → ℝ → ℝ → ℝ) (P : Measure Ω)
    (s t : ℝ) : ℝ :=
  ∫ ω, k ω s t ∂P

/-- Definitional unfolding of `meanKernel`. -/
theorem meanKernel_def {Ω : Type*} [MeasurableSpace Ω] (k : Ω → ℝ → ℝ → ℝ)
    (P : Measure Ω) :
    meanKernel k P = fun s t ↦ ∫ ω, k ω s t ∂P :=
  rfl

/-- Pointwise evaluation of `meanKernel`. -/
@[simp]
theorem meanKernel_apply {Ω : Type*} [MeasurableSpace Ω] (k : Ω → ℝ → ℝ → ℝ)
    (P : Measure Ω) (s t : ℝ) :
    meanKernel k P s t = ∫ ω, k ω s t ∂P :=
  rfl

/-- If `k` is jointly measurable and `|k ω s t| ≤ 1` `P`-almost surely on a probability space,
then `|meanKernel k P s t| ≤ 1` for all `s, t : ℝ`. -/
theorem abs_meanKernel_le_one {Ω : Type*} [MeasurableSpace Ω] {k : Ω → ℝ → ℝ → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hk_meas : Measurable (fun q : Ω × ℝ × ℝ ↦ k q.1 q.2.1 q.2.2))
    (hk_bdd : ∀ᵐ ω ∂P, ∀ s t : ℝ, |k ω s t| ≤ 1) (s t : ℝ) :
    |meanKernel k P s t| ≤ 1 := by
  rw [meanKernel_apply]
  have hmeas : Measurable (fun ω : Ω ↦ k ω s t) :=
    hk_meas.comp (measurable_id.prodMk (measurable_const (a := (s, t))))
  have hi : Integrable (fun ω ↦ k ω s t) P := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    filter_upwards [hk_bdd] with ω hω
    rw [Real.norm_eq_abs]
    exact hω s t
  refine abs_integral_le_integral_abs.trans ?_
  calc ∫ ω, |k ω s t| ∂P
      ≤ ∫ _ : Ω, (1 : ℝ) ∂P := by
        refine integral_mono_ae hi.abs (integrable_const 1) ?_
        filter_upwards [hk_bdd] with ω hω
        exact hω s t
    _ = 1 := by simp

/-- Joint continuity of `meanKernel k P` when `k` is jointly measurable, `k ω` is jointly
continuous, and `|k ω| ≤ 1` a.s. -/
theorem continuous_meanKernel {Ω : Type*} [MeasurableSpace Ω] {k : Ω → ℝ → ℝ → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hk_meas : Measurable (fun q : Ω × ℝ × ℝ ↦ k q.1 q.2.1 q.2.2))
    (hk_cont : ∀ ω : Ω, Continuous (fun p : ℝ × ℝ ↦ k ω p.1 p.2))
    (hk_bdd : ∀ᵐ ω ∂P, ∀ s t : ℝ, |k ω s t| ≤ 1) :
    Continuous (Function.uncurry (meanKernel k P)) := by
  refine continuous_of_dominated (bound := fun _ : Ω ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro p
    exact (hk_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · intro p
    filter_upwards [hk_bdd] with ω hω
    rw [Real.norm_eq_abs]
    exact hω p.1 p.2
  · filter_upwards with ω
    exact hk_cont ω

/-- Width-$N$ random-kernel network
$F_N(x) = \frac{1}{N} \sum_{i=1}^N c(z_i) k(\omega_i, \langle a_i, x \rangle + b_i, t_i)$. -/
@[expose, nolint defsWithUnderscore]
def randomNetwork {d : ℕ} {Ω : Type*} (N : ℕ) (k : Ω → ℝ → ℝ → ℝ)
    (c : ParamSpace d → ℝ) (z : Fin N → ParamSpace d) (ω : Fin N → Ω)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, c (z i) * k (ω i) (⟪(z i).1, x⟫_ℝ + (z i).2.1) (z i).2.2

/-- Definitional unfolding of `randomNetwork`. -/
theorem randomNetwork_def {d : ℕ} {Ω : Type*} (N : ℕ) (k : Ω → ℝ → ℝ → ℝ)
    (c : ParamSpace d → ℝ) (z : Fin N → ParamSpace d) (ω : Fin N → Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    randomNetwork N k c z ω x =
      (N : ℝ)⁻¹ * ∑ i : Fin N, c (z i) * k (ω i) (⟪(z i).1, x⟫_ℝ + (z i).2.1) (z i).2.2 :=
  rfl

/-- Pointwise evaluation of `randomNetwork`. -/
@[simp]
theorem randomNetwork_apply {d : ℕ} {Ω : Type*} (N : ℕ) (k : Ω → ℝ → ℝ → ℝ)
    (c : ParamSpace d → ℝ) (z : Fin N → ParamSpace d) (ω : Fin N → Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    randomNetwork N k c z ω x =
      (N : ℝ)⁻¹ * ∑ i : Fin N, c (z i) * k (ω i) (⟪(z i).1, x⟫_ℝ + (z i).2.1) (z i).2.2 :=
  rfl

/-- Joint product probability measure $\rho^{\otimes N} \otimes P^{\otimes N}$ on
`(Fin N → ParamSpace d) × (Fin N → Ω)`. -/
@[nolint defsWithUnderscore]
abbrev jointSampleMeasure {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (N : ℕ)
    (ρ : Measure (ParamSpace d)) (P : Measure Ω) :
    Measure ((Fin N → ParamSpace d) × (Fin N → Ω)) :=
  (Measure.pi fun _ : Fin N ↦ ρ).prod (Measure.pi fun _ : Fin N ↦ P)

end Architecture

/-! ### 2. $L^2(\mu)$ Mean-Square and Chebyshev Tail Bounds -/

section L2Bounds

private lemma measurable_inner_add {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun z : ParamSpace d ↦ ⟪z.1, x⟫_ℝ + z.2.1) :=
  ((continuous_fst.inner continuous_const).measurable).add measurable_snd.fst

private lemma measurable_meanKernel {Ω : Type*} [MeasurableSpace Ω]
    {k : Ω → ℝ → ℝ → ℝ} (hk_meas : Measurable (fun q : Ω × ℝ × ℝ ↦ k q.1 q.2.1 q.2.2))
    (P : Measure Ω) [SFinite P] :
    Measurable (fun p : ℝ × ℝ ↦ meanKernel k P p.1 p.2) := by
  have hmeas' : Measurable (Function.uncurry fun (p : ℝ × ℝ) (ω : Ω) ↦ k ω p.1 p.2) :=
    hk_meas.comp (measurable_snd.prodMk (measurable_fst.fst.prodMk measurable_fst.snd))
  exact hmeas'.stronglyMeasurable.integral_prod_right.measurable

private lemma integrable_of_nonneg_lintegral_ne_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hmeas : AEStronglyMeasurable f μ)
    (hnn : ∀ a, 0 ≤ f a) (hlt : ∫⁻ a, ENNReal.ofReal (f a) ∂μ ≠ ⊤) :
    Integrable f μ := by
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)]
  exact lt_top_iff_ne_top.mpr hlt

private lemma integral_sq_le_of_eLpNorm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : α → ℝ} (hc : MemLp c 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hc_norm : (eLpNorm c 2 μ).toReal ≤ C) :
    ∫ a, c a ^ 2 ∂μ ≤ C ^ 2 := by
  have hsq : ∫ a, c a ^ 2 ∂μ = (eLpNorm c 2 μ).toReal ^ 2 := by
    have hrpow := MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hc
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hnn : 0 ≤ ∫ a, ‖c a‖ ^ (2 : ℝ) ∂μ :=
      integral_nonneg fun a ↦ Real.rpow_nonneg (norm_nonneg (c a)) 2
    rw [hrpow, h2, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast,
      ← Real.rpow_mul hnn]
    simp
  rw [hsq]
  exact sq_le_sq' (by linarith [ENNReal.toReal_nonneg (a := eLpNorm c 2 μ)]) hc_norm

private lemma pointwise_mse_integrable_and_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {k : Ω → ℝ → ℝ → ℝ} (hk_meas : Measurable (fun q : Ω × ℝ × ℝ ↦ k q.1 q.2.1 q.2.2))
    (hk_bdd : ∀ᵐ ω ∂P, ∀ s t : ℝ, |k ω s t| ≤ 1)
    {ρ : Measure (ParamSpace d)} [IsProbabilityMeasure ρ]
    {c : ParamSpace d → ℝ} (hc : MemLp c 2 ρ)
    {C : ℝ} (hC : 0 ≤ C) (hc_norm : (eLpNorm c 2 ρ).toReal ≤ C)
    (hN : 0 < N) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun p ↦ (randomNetwork N k c p.1 p.2 x - integralFun (meanKernel k P) ρ c x) ^ 2)
      (jointSampleMeasure N ρ P) ∧
    ∫ p, (randomNetwork N k c p.1 p.2 x - integralFun (meanKernel k P) ρ c x) ^ 2
      ∂(jointSampleMeasure N ρ P) ≤ C ^ 2 / N := by
  let K := meanKernel k P
  let f := integralFun K ρ c
  let ν : Measure (ParamSpace d × Ω) := ρ.prod P
  let Y : ParamSpace d × Ω → ℝ := fun q ↦ c q.1 * k q.2 (⟪q.1.1, x⟫_ℝ + q.1.2.1) q.1.2.2
  let g : ParamSpace d × Ω → ℝ := fun q ↦ Y q - f x
  have hk_atom_meas : Measurable (fun q : ParamSpace d × Ω ↦
      k q.2 (⟪q.1.1, x⟫_ℝ + q.1.2.1) q.1.2.2) := by
    have harg : Measurable (fun q : ParamSpace d × Ω ↦
        (q.2, ⟪q.1.1, x⟫_ℝ + q.1.2.1, q.1.2.2)) :=
      measurable_snd.prodMk (((measurable_inner_add x).comp measurable_fst).prodMk
        measurable_fst.snd.snd)
    exact hk_meas.comp harg
  have hc_fst_meas : AEStronglyMeasurable (fun q : ParamSpace d × Ω ↦ c q.1) ν :=
    hc.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hY_meas : AEStronglyMeasurable Y ν :=
    hc_fst_meas.mul hk_atom_meas.aestronglyMeasurable
  have hk_ae_ν : ∀ᵐ q ∂ν, |k q.2 (⟪q.1.1, x⟫_ℝ + q.1.2.1) q.1.2.2| ≤ 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hk_bdd] with q hq
    exact hq _ _
  have hY_dom : ∀ᵐ q ∂ν, ‖Y q‖ ≤ ‖c q.1‖ := by
    filter_upwards [hk_ae_ν] with q hq
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg (c q.1)) hq
  have hc_fst_memLp : MemLp (fun q : ParamSpace d × Ω ↦ c q.1) 2 ν :=
    hc.comp_measurePreserving measurePreserving_fst
  have hY_memLp : MemLp Y 2 ν := hc_fst_memLp.mono hY_meas hY_dom
  have hg_memLp : MemLp g 2 ν := hY_memLp.sub (memLp_const (f x))
  have hY_int : Integrable Y ν := hY_memLp.integrable one_le_two
  have hY_exp : ∫ q, Y q ∂ν = f x := by
    rw [integral_prod Y hY_int]
    simp only [Y, f, integralFun_apply, K]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    exact integral_const_mul (c z) (fun ω ↦ k ω (⟪z.1, x⟫_ℝ + z.2.1) z.2.2)
  have hg_exp : ∫ q, g q ∂ν = 0 := by
    rw [integral_sub hY_int (integrable_const (f x)), hY_exp, integral_const]
    simp [measureReal_def]
  have hY_sq_le : ∫ q, Y q ^ 2 ∂ν ≤ C ^ 2 := by
    have hY_sq_int : Integrable (fun q ↦ Y q ^ 2) ν := hY_memLp.integrable_sq
    have hc_sq_int : Integrable (fun q : ParamSpace d × Ω ↦ c q.1 ^ 2) ν :=
      hc_fst_memLp.integrable_sq
    calc ∫ q, Y q ^ 2 ∂ν
        ≤ ∫ q : ParamSpace d × Ω, c q.1 ^ 2 ∂ν := by
          refine integral_mono_ae hY_sq_int hc_sq_int ?_
          filter_upwards [hk_ae_ν] with q hq
          have h1 : k q.2 (⟪q.1.1, x⟫_ℝ + q.1.2.1) q.1.2.2 ^ 2 ≤ 1 := by
            nlinarith [abs_nonneg (k q.2 (⟪q.1.1, x⟫_ℝ + q.1.2.1) q.1.2.2),
              sq_abs (k q.2 (⟪q.1.1, x⟫_ℝ + q.1.2.1) q.1.2.2)]
          calc Y q ^ 2 = c q.1 ^ 2 * k q.2 (⟪q.1.1, x⟫_ℝ + q.1.2.1) q.1.2.2 ^ 2 := by ring
            _ ≤ c q.1 ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (c q.1))
            _ = c q.1 ^ 2 := mul_one _
      _ = ∫ z, c z ^ 2 ∂ρ := by
          have hmap := (measurePreserving_fst (μ := ρ) (ν := P)).map_eq
          exact (integral_map measurable_fst.aemeasurable
            (hmap ▸ hc.integrable_sq.aestronglyMeasurable)).symm.trans (by rw [hmap])
      _ ≤ C ^ 2 := integral_sq_le_of_eLpNorm_le hc hC hc_norm
  have hg_var_le : variance g ν ≤ C ^ 2 := by
    have hvar_sub : variance g ν = variance Y ν := variance_sub_const hY_meas (f x)
    rw [hvar_sub, variance_eq_sub hY_memLp]
    exact (sub_le_self _ (sq_nonneg _)).trans hY_sq_le
  let μPi : Measure (Fin N → ParamSpace d × Ω) := Measure.pi (fun _ : Fin N ↦ ν)
  have hsum_var : variance (∑ i : Fin N, fun u : Fin N → ParamSpace d × Ω ↦ g (u i)) μPi ≤
      (N : ℝ) * C ^ 2 := by
    rw [variance_sum_pi (fun _ : Fin N ↦ hg_memLp)]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hg_var_le (Nat.cast_nonneg N)
  have hsum_exp : ∫ u, (∑ i : Fin N, fun u : Fin N → ParamSpace d × Ω ↦ g (u i)) u ∂μPi = 0 := by
    have hint_i : ∀ i : Fin N, Integrable (fun u : Fin N → ParamSpace d × Ω ↦ g (u i)) μPi :=
      fun i ↦ (hg_memLp.comp_measurePreserving (measurePreserving_eval _ i)).integrable
        one_le_two
    have hsum_int : ∀ s : Finset (Fin N),
        ∫ u, (∑ i ∈ s, g (u i)) ∂μPi = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s his ih =>
        simp_rw [Finset.sum_insert his]
        have hs_int : Integrable (fun u : Fin N → ParamSpace d × Ω ↦ ∑ j ∈ s, g (u j)) μPi := by
          have heq : (fun u : Fin N → ParamSpace d × Ω ↦ ∑ j ∈ s, g (u j)) =
              ∑ j ∈ s, fun u ↦ g (u j) := by
            ext u
            simp
          rw [heq]
          exact Finset.sum_induction _ (fun F ↦ Integrable F μPi) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
            (integrable_zero _ _ _) fun j _ ↦ hint_i j
        have hmap := (measurePreserving_eval (fun _ : Fin N ↦ ν) i).map_eq
        have hi_eq : ∫ u, g (u i) ∂μPi = 0 := by
          rw [← integral_map (measurable_pi_apply i).aemeasurable
            (hmap ▸ hg_memLp.aestronglyMeasurable), hmap, hg_exp]
        rw [integral_add (hint_i i) hs_int, hi_eq, zero_add, ih]
    simpa [Finset.sum_apply] using hsum_int Finset.univ
  have hsum_memLp : MemLp (∑ i : Fin N, fun u : Fin N → ParamSpace d × Ω ↦ g (u i)) 2 μPi := by
    have h0 : MemLp (0 : (Fin N → ParamSpace d × Ω) → ℝ) 2 μPi := memLp_const (0 : ℝ)
    exact Finset.sum_induction _ (fun F ↦ MemLp F 2 μPi) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      h0 fun i _ ↦ hg_memLp.comp_measurePreserving (measurePreserving_eval _ i)
  have hsum_sq_le : ∫ u, (∑ i : Fin N, g (u i)) ^ 2 ∂μPi ≤ (N : ℝ) * C ^ 2 := by
    have hvar_eq : variance (∑ i : Fin N, fun u : Fin N → ParamSpace d × Ω ↦ g (u i)) μPi =
        ∫ u, (∑ i : Fin N, g (u i)) ^ 2 ∂μPi := by
      rw [variance_eq_sub hsum_memLp, hsum_exp]
      simp [Finset.sum_apply]
    exact hvar_eq ▸ hsum_var
  let e : (Fin N → ParamSpace d × Ω) ≃ᵐ (Fin N → ParamSpace d) × (Fin N → Ω) :=
    MeasurableEquiv.arrowProdEquivProdArrow (ParamSpace d) Ω (Fin N)
  have he : MeasurePreserving e μPi (jointSampleMeasure N ρ P) :=
    measurePreserving_arrowProdEquivProdArrow (ParamSpace d) Ω (Fin N) (fun _ ↦ ρ) (fun _ ↦ P)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcomp_eq : ∀ u : Fin N → ParamSpace d × Ω,
      (randomNetwork N k c (e u).1 (e u).2 x - f x) ^ 2 =
        ((N : ℝ)⁻¹) ^ 2 * (∑ i : Fin N, g (u i)) ^ 2 := by
    intro u
    have heq : randomNetwork N k c (e u).1 (e u).2 x - f x =
        (N : ℝ)⁻¹ * ∑ i : Fin N, g (u i) := by
      simp only [randomNetwork_apply, e, MeasurableEquiv.arrowProdEquivProdArrow,
        MeasurableEquiv.coe_mk, Equiv.arrowProdEquivProdArrow_apply, g, Y]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_sub, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
    rw [heq, mul_pow]
  have h_int_pi : Integrable (fun u ↦ (randomNetwork N k c (e u).1 (e u).2 x - f x) ^ 2) μPi := by
    have hsq1 : Integrable (fun u ↦ ((N : ℝ)⁻¹) ^ 2 * (∑ i : Fin N, g (u i)) ^ 2) μPi := by
      have hsq' : Integrable (fun u ↦ (∑ i : Fin N, g (u i)) ^ 2) μPi :=
        hsum_memLp.integrable_sq.congr (ae_of_all _ fun u ↦ by simp [Finset.sum_apply])
      exact hsq'.const_mul (((N : ℝ)⁻¹) ^ 2)
    exact hsq1.congr (ae_of_all _ fun u ↦ (hcomp_eq u).symm)
  have h_int_Q : Integrable (fun p ↦ (randomNetwork N k c p.1 p.2 x - f x) ^ 2)
      (jointSampleMeasure N ρ P) :=
    (he.integrable_comp_emb e.measurableEmbedding
      (g := fun p ↦ (randomNetwork N k c p.1 p.2 x - f x) ^ 2)).mp h_int_pi
  refine ⟨h_int_Q, ?_⟩
  rw [← he.integral_comp' (fun p ↦ (randomNetwork N k c p.1 p.2 x - f x) ^ 2)]
  simp_rw [hcomp_eq, integral_const_mul]
  calc ((N : ℝ)⁻¹) ^ 2 * ∫ u, (∑ i : Fin N, g (u i)) ^ 2 ∂μPi
      ≤ ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * C ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_sq_le (sq_nonneg _)
    _ = C ^ 2 / N := by
        field_simp [hN_ne]

private lemma l2_mse_integrable_and_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {k : Ω → ℝ → ℝ → ℝ} (hk_meas : Measurable (fun q : Ω × ℝ × ℝ ↦ k q.1 q.2.1 q.2.2))
    (hk_bdd : ∀ᵐ ω ∂P, ∀ s t : ℝ, |k ω s t| ≤ 1)
    {ρ : Measure (ParamSpace d)} [IsProbabilityMeasure ρ]
    {c : ParamSpace d → ℝ} (hc : MemLp c 2 ρ)
    {C : ℝ} (hC : 0 ≤ C) (hc_norm : (eLpNorm c 2 ρ).toReal ≤ C)
    (hN : 0 < N)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    Integrable
      (fun p ↦ ∫ x, (randomNetwork N k c p.1 p.2 x - integralFun (meanKernel k P) ρ c x) ^ 2 ∂μ)
      (jointSampleMeasure N ρ P) ∧
    ∫ p, (∫ x, (randomNetwork N k c p.1 p.2 x - integralFun (meanKernel k P) ρ c x) ^ 2 ∂μ)
      ∂(jointSampleMeasure N ρ P) ≤ C ^ 2 / N := by
  let K := meanKernel k P
  let f := integralFun K ρ c
  let Q := jointSampleMeasure N ρ P
  let H : ((Fin N → ParamSpace d) × (Fin N → Ω)) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ (randomNetwork N k c q.1.1 q.1.2 q.2 - f q.2) ^ 2
  have hK_meas : Measurable (fun p : ℝ × ℝ ↦ K p.1 p.2) :=
    measurable_meanKernel hk_meas P
  have hf_meas : StronglyMeasurable f := by
    let c' : ParamSpace d → ℝ := hc.aestronglyMeasurable.mk c
    let Φ : EuclideanSpace ℝ (Fin d) → ParamSpace d → ℝ :=
      fun x z ↦ c' z * K (⟪z.1, x⟫_ℝ + z.2.1) z.2.2
    have hc'_meas : StronglyMeasurable (fun q : EuclideanSpace ℝ (Fin d) × ParamSpace d ↦ c' q.2) :=
      hc.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_snd
    have hK_arg : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ParamSpace d ↦
        (⟪q.2.1, q.1⟫_ℝ + q.2.2.1, q.2.2.2)) :=
      ((continuous_snd.fst.inner continuous_fst).measurable.add measurable_snd.snd.fst).prodMk
        measurable_snd.snd.snd
    have hK_comp : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ParamSpace d ↦
        K (⟪q.2.1, q.1⟫_ℝ + q.2.2.1) q.2.2.2) :=
      hK_meas.comp hK_arg
    have hΦ_meas : StronglyMeasurable (Function.uncurry Φ) :=
      hc'_meas.mul hK_comp.stronglyMeasurable
    have hsm := StronglyMeasurable.integral_prod_right (ν := ρ) hΦ_meas
    have heq : (fun x ↦ ∫ z, Φ x z ∂ρ) = f := by
      ext x
      simp only [Φ, f, integralFun_apply]
      refine integral_congr_ae ?_
      filter_upwards [hc.aestronglyMeasurable.ae_eq_mk] with z hz
      rw [hz, ridgeAtom_apply]
    exact heq ▸ hsm
  have hH_meas : AEStronglyMeasurable H (Q.prod μ) := by
    have hnet_meas : AEStronglyMeasurable
        (fun q : ((Fin N → ParamSpace d) × (Fin N → Ω)) × EuclideanSpace ℝ (Fin d) ↦
          randomNetwork N k c q.1.1 q.1.2 q.2) (Q.prod μ) := by
      refine AEStronglyMeasurable.const_mul ?_ (N : ℝ)⁻¹
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
      have hc_i : AEStronglyMeasurable
          (fun q : ((Fin N → ParamSpace d) × (Fin N → Ω)) × EuclideanSpace ℝ (Fin d) ↦
            c (q.1.1 i)) (Q.prod μ) := by
        refine hc.aestronglyMeasurable.comp_quasiMeasurePreserving ?_
        exact (measurePreserving_eval (fun _ : Fin N ↦ ρ) i).quasiMeasurePreserving.comp
          (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst)
      have hk_arg : Measurable
          (fun q : ((Fin N → ParamSpace d) × (Fin N → Ω)) × EuclideanSpace ℝ (Fin d) ↦
            (q.1.2 i, ⟪(q.1.1 i).1, q.2⟫_ℝ + (q.1.1 i).2.1, (q.1.1 i).2.2)) := by
        have hω : Measurable (fun q : ((Fin N → ParamSpace d) × (Fin N → Ω)) ×
            EuclideanSpace ℝ (Fin d) ↦ q.1.2 i) :=
          (measurable_pi_apply i).comp measurable_fst.snd
        have hz : Measurable (fun q : ((Fin N → ParamSpace d) × (Fin N → Ω)) ×
            EuclideanSpace ℝ (Fin d) ↦ q.1.1 i) :=
          (measurable_pi_apply i).comp measurable_fst.fst
        have hs : Measurable (fun q : ((Fin N → ParamSpace d) × (Fin N → Ω)) ×
            EuclideanSpace ℝ (Fin d) ↦ ⟪(q.1.1 i).1, q.2⟫_ℝ + (q.1.1 i).2.1) :=
          ((continuous_fst.inner continuous_snd).measurable.comp (hz.fst.prodMk measurable_snd)).add
            hz.snd.fst
        exact hω.prodMk (hs.prodMk hz.snd.snd)
      have hk_i : Measurable
          (fun q : ((Fin N → ParamSpace d) × (Fin N → Ω)) × EuclideanSpace ℝ (Fin d) ↦
            k (q.1.2 i) (⟪(q.1.1 i).1, q.2⟫_ℝ + (q.1.1 i).2.1) (q.1.1 i).2.2) :=
        hk_meas.comp hk_arg
      exact hc_i.mul hk_i.aestronglyMeasurable
    exact (hnet_meas.sub (hf_meas.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd)).pow 2
  have hle_pt : ∀ x, ∫⁻ p, ENNReal.ofReal (H (p, x)) ∂Q ≤ ENNReal.ofReal (C ^ 2 / N) := by
    intro x
    obtain ⟨hx_int, hx_mse⟩ :=
      pointwise_mse_integrable_and_le hk_meas hk_bdd hc hC hc_norm hN x
    have hx_lint : ∫⁻ p, ENNReal.ofReal (H (p, x)) ∂Q = ENNReal.ofReal (∫ p, H (p, x) ∂Q) :=
      (ofReal_integral_eq_lintegral_ofReal hx_int (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
    exact hx_lint ▸ ENNReal.ofReal_le_ofReal hx_mse
  have hH_ae : AEMeasurable (fun q ↦ ENNReal.ofReal (H q)) (Q.prod μ) :=
    hH_meas.aemeasurable.ennreal_ofReal
  have h_lint_le : ∫⁻ p, ∫⁻ x, ENNReal.ofReal (H (p, x)) ∂μ ∂Q ≤ ENNReal.ofReal (C ^ 2 / N) := by
    rw [← lintegral_prod _ hH_ae, lintegral_prod_symm _ hH_ae]
    calc ∫⁻ x, ∫⁻ p, ENNReal.ofReal (H (p, x)) ∂Q ∂μ
        ≤ ∫⁻ _ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (C ^ 2 / N) ∂μ :=
          lintegral_mono hle_pt
      _ = ENNReal.ofReal (C ^ 2 / N) := by simp
  have h_lint_ne_top : ∫⁻ p, ∫⁻ x, ENNReal.ofReal (H (p, x)) ∂μ ∂Q ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_lint_le
  have hH_uncurry : AEStronglyMeasurable (Function.uncurry fun p x ↦ H (p, x)) (Q.prod μ) :=
    hH_meas.congr (ae_of_all _ fun _ ↦ rfl)
  have hG_meas : AEStronglyMeasurable (fun p ↦ ∫ x, H (p, x) ∂μ) Q :=
    hH_uncurry.integral_prod_right'
  have hH_p : ∀ p, AEStronglyMeasurable (fun x ↦ H (p, x)) μ := by
    intro p
    have hnet_p : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        randomNetwork N k c p.1 p.2 x) := by
      refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) _
      have harg_i : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
          (p.2 i, ⟪(p.1 i).1, x⟫_ℝ + (p.1 i).2.1, (p.1 i).2.2)) :=
        measurable_const.prodMk
          ((((continuous_const.inner continuous_id).measurable.add measurable_const)).prodMk
            measurable_const)
      exact measurable_const.mul (hk_meas.comp harg_i)
    exact (hnet_p.aestronglyMeasurable.sub hf_meas.aestronglyMeasurable).pow 2
  have hG_eq : ∀ p, ∫ x, H (p, x) ∂μ = (∫⁻ x, ENNReal.ofReal (H (p, x)) ∂μ).toReal := fun p ↦
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) (hH_p p)
  have hG_lint_ae_lt : ∀ᵐ p ∂Q, ∫⁻ x, ENNReal.ofReal (H (p, x)) ∂μ < ⊤ :=
    ae_lt_top' hH_ae.lintegral_prod_right' h_lint_ne_top
  have hG_lint_eq : ∫⁻ p, ENNReal.ofReal (∫ x, H (p, x) ∂μ) ∂Q =
      ∫⁻ p, ∫⁻ x, ENNReal.ofReal (H (p, x)) ∂μ ∂Q := by
    refine lintegral_congr_ae ?_
    filter_upwards [hG_lint_ae_lt] with p hp
    rw [hG_eq p, ENNReal.ofReal_toReal hp.ne]
  have hG_int : Integrable (fun p ↦ ∫ x, H (p, x) ∂μ) Q := by
    refine integrable_of_nonneg_lintegral_ne_top hG_meas
      (fun p ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
    rw [hG_lint_eq]
    exact h_lint_ne_top
  refine ⟨hG_int, ?_⟩
  calc ∫ p, ∫ x, H (p, x) ∂μ ∂Q
      = ∫ p, (∫⁻ x, ENNReal.ofReal (H (p, x)) ∂μ).toReal ∂Q := by
        simp_rw [hG_eq]
    _ = (∫⁻ p, ∫⁻ x, ENNReal.ofReal (H (p, x)) ∂μ ∂Q).toReal :=
        integral_toReal hH_ae.lintegral_prod_right' hG_lint_ae_lt
    _ ≤ (ENNReal.ofReal (C ^ 2 / N)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h_lint_le
    _ = C ^ 2 / N :=
        ENNReal.toReal_ofReal (by positivity)

/-- **Mean-square $L^2(\mu)$ approximation bound**: for a width-$N$ random-kernel network
with $\|c\|_{L^2(\rho)} \le C$ and $|k| \le 1$ $P$-a.s.,
$\mathbb{E}[\|F_N - f\|_{L^2(\mu)}^2] \le C^2 / N$. -/
theorem randomNetwork_mse_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {k : Ω → ℝ → ℝ → ℝ} (hk_meas : Measurable (fun q : Ω × ℝ × ℝ ↦ k q.1 q.2.1 q.2.2))
    (hk_bdd : ∀ᵐ ω ∂P, ∀ s t : ℝ, |k ω s t| ≤ 1)
    {ρ : Measure (ParamSpace d)} [IsProbabilityMeasure ρ]
    {c : ParamSpace d → ℝ} (hc : MemLp c 2 ρ)
    {C : ℝ} (hC : 0 ≤ C) (hc_norm : (eLpNorm c 2 ρ).toReal ≤ C)
    (hN : 0 < N)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∫ p, (∫ x, (randomNetwork N k c p.1 p.2 x - integralFun (meanKernel k P) ρ c x) ^ 2 ∂μ)
      ∂(jointSampleMeasure N ρ P) ≤ C ^ 2 / N :=
  (l2_mse_integrable_and_le P hk_meas hk_bdd hc hC hc_norm hN μ).2

/-- **Chebyshev tail bound for squared $L^2(\mu)$ error**: for $\varepsilon > 0$,
$\mathbb{P}[\|F_N - f\|_{L^2(\mu)}^2 > \varepsilon^2] \le C^2 / (N \varepsilon^2)$. -/
theorem randomNetwork_prob_l2_sq_gt_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {k : Ω → ℝ → ℝ → ℝ} (hk_meas : Measurable (fun q : Ω × ℝ × ℝ ↦ k q.1 q.2.1 q.2.2))
    (hk_bdd : ∀ᵐ ω ∂P, ∀ s t : ℝ, |k ω s t| ≤ 1)
    {ρ : Measure (ParamSpace d)} [IsProbabilityMeasure ρ]
    {c : ParamSpace d → ℝ} (hc : MemLp c 2 ρ)
    {C : ℝ} (hC : 0 ≤ C) (hc_norm : (eLpNorm c 2 ρ).toReal ≤ C)
    (hN : 0 < N)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 < ε) :
    (jointSampleMeasure N ρ P).real
      {p | ε ^ 2 < ∫ x, (randomNetwork N k c p.1 p.2 x - integralFun (meanKernel k P) ρ c x) ^ 2
        ∂μ} ≤ C ^ 2 / (N * ε ^ 2) := by
  let Q := jointSampleMeasure N ρ P
  let G : (Fin N → ParamSpace d) × (Fin N → Ω) → ℝ :=
    fun p ↦ ∫ x, (randomNetwork N k c p.1 p.2 x - integralFun (meanKernel k P) ρ c x) ^ 2 ∂μ
  obtain ⟨hG_int, hmse⟩ := l2_mse_integrable_and_le P hk_meas hk_bdd hc hC hc_norm hN μ
  have hG_nonneg : 0 ≤ᵐ[Q] G := ae_of_all _ fun p ↦ integral_nonneg fun x ↦ sq_nonneg _
  have hmarkov : ε ^ 2 * Q.real {p | ε ^ 2 ≤ G p} ≤ ∫ p, G p ∂Q :=
    mul_meas_ge_le_integral_of_nonneg hG_nonneg hG_int (ε ^ 2)
  have hsub : {p | ε ^ 2 < G p} ⊆ {p | ε ^ 2 ≤ G p} := fun _ (hp : ε ^ 2 < G _) ↦ hp.le
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  calc Q.real {p | ε ^ 2 < G p}
      ≤ Q.real {p | ε ^ 2 ≤ G p} := measureReal_mono hsub
    _ ≤ (∫ p, G p ∂Q) / ε ^ 2 := (le_div_iff₀' hε2).mpr hmarkov
    _ ≤ (C ^ 2 / N) / ε ^ 2 := div_le_div_of_nonneg_right hmse hε2.le
    _ = C ^ 2 / (N * ε ^ 2) := by rw [div_div]

/-- **Chebyshev tail bound for $L^2(\mu)$ norm error**: for $\varepsilon > 0$,
$\mathbb{P}[\|F_N - f\|_{L^2(\mu)} > \varepsilon] \le C^2 / (N \varepsilon^2)$. -/
theorem randomNetwork_prob_l2_gt_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {k : Ω → ℝ → ℝ → ℝ} (hk_meas : Measurable (fun q : Ω × ℝ × ℝ ↦ k q.1 q.2.1 q.2.2))
    (hk_bdd : ∀ᵐ ω ∂P, ∀ s t : ℝ, |k ω s t| ≤ 1)
    {ρ : Measure (ParamSpace d)} [IsProbabilityMeasure ρ]
    {c : ParamSpace d → ℝ} (hc : MemLp c 2 ρ)
    {C : ℝ} (hC : 0 ≤ C) (hc_norm : (eLpNorm c 2 ρ).toReal ≤ C)
    (hN : 0 < N)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 < ε) :
    (jointSampleMeasure N ρ P).real
      {p | ε < Real.sqrt
        (∫ x, (randomNetwork N k c p.1 p.2 x - integralFun (meanKernel k P) ρ c x) ^ 2 ∂μ)} ≤
      C ^ 2 / (N * ε ^ 2) := by
  have hsub : {p : (Fin N → ParamSpace d) × (Fin N → Ω) | ε < Real.sqrt
      (∫ x, (randomNetwork N k c p.1 p.2 x - integralFun (meanKernel k P) ρ c x) ^ 2 ∂μ)} ⊆
      {p | ε ^ 2 < ∫ x, (randomNetwork N k c p.1 p.2 x - integralFun (meanKernel k P) ρ c x) ^ 2
        ∂μ} := by
    intro p hp
    rw [Set.mem_ofPred_eq] at hp ⊢
    have hnn : 0 ≤ ∫ x, (randomNetwork N k c p.1 p.2 x -
        integralFun (meanKernel k P) ρ c x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg
      (∫ x, (randomNetwork N k c p.1 p.2 x - integralFun (meanKernel k P) ρ c x) ^ 2 ∂μ)]
  exact (measureReal_mono hsub).trans
    (randomNetwork_prob_l2_sq_gt_le P hk_meas hk_bdd hc hC hc_norm hN μ hε)

end L2Bounds

/-! ### 3. Uniform Density of Bounded Continuous Coefficients in $H_\rho$ -/

section ContinuousApproximation

/-- **Uniform density of bounded continuous coefficients**: for any $c \in L^2(\rho)$ and
$\varepsilon > 0$, there exists a bounded continuous coefficient function
$c_0 \in C_b(\mathbb{R}^d \times \mathbb{R} \times \mathbb{R})$ such that
$|f_{c_0}(x) - f_c(x)| < \varepsilon$ for all $x \in \mathbb{R}^d$. -/
theorem exists_continuous_approx_integralFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {k : Ω → ℝ → ℝ → ℝ} (hk_meas : Measurable (fun q : Ω × ℝ × ℝ ↦ k q.1 q.2.1 q.2.2))
    (hk_bdd : ∀ᵐ ω ∂P, ∀ s t : ℝ, |k ω s t| ≤ 1)
    {ρ : Measure (ParamSpace d)} [IsProbabilityMeasure ρ]
    {c : ParamSpace d → ℝ} (hc : MemLp c 2 ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ : BoundedContinuousFunction (ParamSpace d) ℝ,
      ∀ x : EuclideanSpace ℝ (Fin d),
        |integralFun (meanKernel k P) ρ c₀ x - integralFun (meanKernel k P) ρ c x| < ε := by
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
  obtain ⟨g, hg_eLp, hg_memLp⟩ :=
    hc.exists_boundedContinuous_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hε2.ne'
  refine ⟨g, fun x ↦ ?_⟩
  let K := meanKernel k P
  have hK_meas : Measurable (fun p : ℝ × ℝ ↦ K p.1 p.2) := measurable_meanKernel hk_meas P
  have hatom_meas : Measurable (fun z : ParamSpace d ↦ ridgeAtom K z x) :=
    hK_meas.comp ((measurable_inner_add x).prodMk measurable_snd.snd)
  have hint_g : Integrable (fun z ↦ g z * ridgeAtom K z x) ρ :=
    (hg_memLp.integrable one_le_two).mul_bdd hatom_meas.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact abs_meanKernel_le_one hk_meas hk_bdd _ _)
  have hint_c : Integrable (fun z ↦ c z * ridgeAtom K z x) ρ :=
    (hc.integrable one_le_two).mul_bdd hatom_meas.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact abs_meanKernel_le_one hk_meas hk_bdd _ _)
  have hdiff_int : Integrable (fun z ↦ |c z - g z|) ρ :=
    (hc.sub hg_memLp).integrable one_le_two |>.abs
  have h1 : eLpNorm (c - ⇑g) 1 ρ ≤ ENNReal.ofReal (ε / 2) := by
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
      (hc.aestronglyMeasurable.sub hg_memLp.aestronglyMeasurable)
    rw [measure_univ, ENNReal.one_rpow, mul_one] at hle
    exact hle.trans hg_eLp
  have h_int_le : ∫ z, |c z - g z| ∂ρ ≤ ε / 2 := by
    have h_l1 : ∫ z, |c z - g z| ∂ρ = (eLpNorm (c - ⇑g) 1 ρ).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm
          (hc.aestronglyMeasurable.sub hg_memLp.aestronglyMeasurable),
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
          hdiff_int.aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun z ↦ ?_
      simp [Real.eNorm_eq_ofReal_abs]
    rw [h_l1]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)
  calc |integralFun K ρ g x - integralFun K ρ c x|
      = |∫ z, (g z * ridgeAtom K z x - c z * ridgeAtom K z x) ∂ρ| := by
        simp only [integralFun_apply]
        rw [integral_sub hint_g hint_c]
    _ ≤ ∫ z, |g z * ridgeAtom K z x - c z * ridgeAtom K z x| ∂ρ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z, |c z - g z| ∂ρ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hdiff_int
          (ae_of_all _ fun z ↦ ?_)
        dsimp only
        have heq : g z * ridgeAtom K z x - c z * ridgeAtom K z x =
            (g z - c z) * ridgeAtom K z x := by ring
        rw [heq, abs_mul, abs_sub_comm (g z) (c z)]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_meanKernel_le_one hk_meas hk_bdd _ _)
    _ ≤ ε / 2 := h_int_le
    _ < ε := half_lt_self hε

end ContinuousApproximation

end

end

end Papers.arxiv_2508_17410
