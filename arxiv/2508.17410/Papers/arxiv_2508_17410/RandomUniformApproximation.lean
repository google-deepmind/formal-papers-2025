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

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_2508_17410.RandomNetworks

import PaperLib.Analysis.Approximation.SoftplusNetwork.Covering
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# High-Probability Uniform Approximation and Volumetric Covering Bounds

This module formalizes high-probability uniform approximation bounds and volumetric covering-number
rates for single hidden-layer random-kernel networks on compact subsets $X \subseteq \mathbb{R}^d$,
under standard Lean axioms.

1. **Hoeffding–Lipschitz uniform concentration**: When $\rho$ is supported on
   $\overline{B}_{\mathbb{R}^d}(0, 1) \times [-1, 1]^2$, $|c| \le C$, and
   $s \mapsto k(\omega, s, t)$ is $L_k$-Lipschitz, for any compact $X \subseteq \mathbb{R}^d$ with
   $\varepsilon$-covering number $M = \mathcal{N}(\varepsilon, X)$, with probability at least
   $1 - \delta$,
   $$\sup_{x \in X} |F_N(x) - f(x)| \le
     C \sqrt{\frac{2 \ln(2 M) + 2 \ln(1 / \delta)}{N}} + 2 C L_k \varepsilon.$$
2. **Volumetric covering and explicit uniform rates on Euclidean balls**: For
   $X \subseteq \overline{B}_{\mathbb{R}^d}(x_0, D)$,
   $\mathcal{N}(\varepsilon, X) \le (3 D / \varepsilon)^d$,
   yielding an $\varepsilon$-dependent rate as well as explicit $\varepsilon$-free rates at both
   $\varepsilon = D / \sqrt{N}$ and the truncated heuristic scale
   $\varepsilon^* = \min\big(D,\, \frac{1}{L_k}\sqrt{\frac{d}{N \ln N}}\big)$.
3. **High-probability uniform approximation in $H_\rho$**: Combining continuous-coefficient density
   with uniform concentration yields arbitrary-accuracy high-probability uniform approximation for
   every $f \in H_\rho$.

## Main declarations

* `Papers.arxiv_2508_17410.paramProductBall`,
  `Papers.arxiv_2508_17410.mem_paramProductBall_iff`: unit product ball in `ParamSpace d`.
* `Papers.arxiv_2508_17410.randomNetwork_uniform_prob_ge`: Hoeffding–Lipschitz uniform
  concentration on compact sets.
* `Papers.arxiv_2508_17410.coveringNumber_euclidean_closedBall_le`,
  `Papers.arxiv_2508_17410.randomNetwork_uniform_prob_ge_of_subset_closedBall`,
  `Papers.arxiv_2508_17410.randomNetwork_uniform_rate_of_subset_closedBall`,
  `Papers.arxiv_2508_17410.randomNetwork_uniform_rate_heuristic_of_subset_closedBall`:
  volumetric covering bound and explicit uniform rates on Euclidean balls.
* `Papers.arxiv_2508_17410.randomNetwork_uniform_approx_mem_integralClass`,
  `Papers.arxiv_2508_17410.randomNetwork_uniform_approx_mem_integralClass_le`: high-probability
  uniform approximation on compact sets for general $f \in H_\rho$.

## Source correspondence

* `random-nn.tex` (Section 3, `arXiv:2508.17410v1`):
  - Theorem 11: `paramProductBall`, `randomNetwork_uniform_prob_ge`.
  - Corollary 12, Equation (3.8): `coveringNumber_euclidean_closedBall_le`,
    `randomNetwork_uniform_prob_ge_of_subset_closedBall`,
    `randomNetwork_uniform_rate_of_subset_closedBall`,
    `randomNetwork_uniform_rate_heuristic_of_subset_closedBall`.
  - Corollary 13: `randomNetwork_uniform_approx_mem_integralClass`,
    `randomNetwork_uniform_approx_mem_integralClass_le`.
-/

namespace Papers.arxiv_2508_17410

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 4. High-Probability Uniform Approximation and Volumetric Covering Bounds -/

section UniformApproximation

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


/-- Unit product ball $\overline{B}_{\mathbb{R}^d}(0, 1) \times [-1, 1] \times [-1, 1]$ in
`ParamSpace d`. -/
@[expose, nolint defsWithUnderscore]
def paramProductBall (d : ℕ) : Set (ParamSpace d) :=
  {z : ParamSpace d | ‖z.1‖ ≤ 1 ∧ |z.2.1| ≤ 1 ∧ |z.2.2| ≤ 1}

/-- Membership characterization of `paramProductBall`. -/
theorem mem_paramProductBall_iff {d : ℕ} (z : ParamSpace d) :
    z ∈ paramProductBall d ↔ ‖z.1‖ ≤ 1 ∧ |z.2.1| ≤ 1 ∧ |z.2.2| ≤ 1 :=
  Iff.rfl

private lemma measurableSet_paramProductBall (d : ℕ) : MeasurableSet (paramProductBall d) := by
  have h1 : MeasurableSet {z : ParamSpace d | ‖z.1‖ ≤ 1} :=
    measurableSet_le continuous_fst.norm.measurable measurable_const
  have h2 : MeasurableSet {z : ParamSpace d | |z.2.1| ≤ 1} :=
    measurableSet_le continuous_snd.fst.abs.measurable measurable_const
  have h3 : MeasurableSet {z : ParamSpace d | |z.2.2| ≤ 1} :=
    measurableSet_le continuous_snd.snd.abs.measurable measurable_const
  have heq : paramProductBall d =
      {z : ParamSpace d | ‖z.1‖ ≤ 1} ∩ ({z : ParamSpace d | |z.2.1| ≤ 1} ∩
        {z : ParamSpace d | |z.2.2| ≤ 1}) := by
    ext z
    simp only [paramProductBall, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [heq]
  exact h1.inter (h2.inter h3)

private lemma hasSubgaussianMGF_comp_measurePreserving {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {e : α → β} (he : MeasurePreserving e μ ν) {Z : β → ℝ} {c₀ : ℝ≥0}
    (hZ : HasSubgaussianMGF Z c₀ ν) :
    HasSubgaussianMGF (fun a ↦ Z (e a)) c₀ μ where
  integrable_exp_mul t := he.integrable_comp_of_integrable (hZ.integrable_exp_mul t)
  mgf_le t := by
    simp only [mgf]
    have hmap := he.map_eq
    have hint : ∫ a, Real.exp (t * Z (e a)) ∂μ = ∫ b, Real.exp (t * Z b) ∂ν := by
      rw [← integral_map (f := fun b ↦ Real.exp (t * Z b)) he.measurable.aemeasurable
        (hmap ▸ (hZ.integrable_exp_mul t).aestronglyMeasurable), hmap]
    rw [hint]
    exact hZ.mgf_le t

private lemma hoeffding_two_sided_pointwise {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {k : Ω → ℝ → ℝ → ℝ} (hk_meas : Measurable (fun q : Ω × ℝ × ℝ ↦ k q.1 q.2.1 q.2.2))
    (hk_bdd : ∀ᵐ ω ∂P, ∀ s t : ℝ, |k ω s t| ≤ 1)
    {ρ : Measure (ParamSpace d)} [IsProbabilityMeasure ρ]
    (hρ_supp : ρ (paramProductBall d)ᶜ = 0)
    {c : C(ParamSpace d, ℝ)} {C : ℝ} (hC : 0 < C)
    (hc_bdd : ∀ z ∈ paramProductBall d, |c z| ≤ C)
    (hN : 0 < N) {M : ℕ} (hM : 1 ≤ M) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let θ := C * Real.sqrt ((2 * Real.log (2 * (M : ℝ)) + 2 * Real.log (1 / δ)) / N)
    (jointSampleMeasure N ρ P).real
      {p | θ < |randomNetwork N k c p.1 p.2 x₀ - integralFun (meanKernel k P) ρ c x₀|} ≤
      δ / M := by
  intro θ
  let K := meanKernel k P
  let f := integralFun K ρ c
  let ν : Measure (ParamSpace d × Ω) := ρ.prod P
  let Y : ParamSpace d × Ω → ℝ := fun q ↦ c q.1 * k q.2 (⟪q.1.1, x₀⟫_ℝ + q.1.2.1) q.1.2.2
  have hY_meas : Measurable Y := by
    have hc_m : Measurable (fun q : ParamSpace d × Ω ↦ c q.1) :=
      c.continuous.measurable.comp measurable_fst
    have hk_m : Measurable (fun q : ParamSpace d × Ω ↦
        k q.2 (⟪q.1.1, x₀⟫_ℝ + q.1.2.1) q.1.2.2) :=
      hk_meas.comp (measurable_snd.prodMk
        (((measurable_inner_add x₀).comp measurable_fst).prodMk measurable_fst.snd.snd))
    exact hc_m.mul hk_m
  have hY_Icc : ∀ᵐ q ∂ν, Y q ∈ Set.Icc (-C) C := by
    have h1 : ∀ᵐ q ∂ν, q.1 ∈ paramProductBall d := by
      rw [ae_iff]
      have heq : {q : ParamSpace d × Ω | ¬ q.1 ∈ paramProductBall d} =
          (paramProductBall d)ᶜ ×ˢ Set.univ := by
        ext q
        simp
      rw [heq, Measure.prod_prod, hρ_supp, zero_mul]
    have h2 : ∀ᵐ q ∂ν, ∀ s t : ℝ, |k q.2 s t| ≤ 1 :=
      Measure.quasiMeasurePreserving_snd.ae hk_bdd
    filter_upwards [h1, h2] with q hq1 hq2
    rw [Set.mem_Icc, ← abs_le, abs_mul]
    calc |c q.1| * |k q.2 (⟪q.1.1, x₀⟫_ℝ + q.1.2.1) q.1.2.2|
        ≤ C * 1 := mul_le_mul (hc_bdd q.1 hq1) (hq2 _ _) (abs_nonneg _) hC.le
      _ = C := mul_one C
  have hY_int : Integrable Y ν := Integrable.of_mem_Icc (-C) C hY_meas.aemeasurable hY_Icc
  have hY_exp : ∫ q, Y q ∂ν = f x₀ := by
    rw [integral_prod Y hY_int]
    simp only [Y, f, integralFun_apply, K]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    exact integral_const_mul (c z) (fun ω ↦ k ω (⟪z.1, x₀⟫_ℝ + z.2.1) z.2.2)
  let c₀ : ℝ≥0 := ⟨C ^ 2, sq_nonneg C⟩
  have hc₀_eq : (‖C - (-C)‖₊ / 2) ^ 2 = c₀ := by
    ext
    simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat]
    have habs : |C - -C| = 2 * C := by
      rw [sub_neg_eq_add, ← two_mul, abs_of_pos (mul_pos zero_lt_two hC)]
    rw [habs]
    change (2 * C / 2) ^ 2 = C ^ 2
    ring
  have hsubG_pos : HasSubgaussianMGF (fun q ↦ Y q - f x₀) c₀ ν := by
    have h := hasSubgaussianMGF_of_mem_Icc hY_meas.aemeasurable hY_Icc
    rwa [hY_exp, hc₀_eq] at h
  have hnegY_Icc : ∀ᵐ q ∂ν, -Y q ∈ Set.Icc (-C) C := by
    filter_upwards [hY_Icc] with q ⟨hl, hr⟩
    exact ⟨neg_le_neg hr, by simpa using neg_le_neg hl⟩
  have hsubG_neg : HasSubgaussianMGF (fun q ↦ -(Y q - f x₀)) c₀ ν := by
    have h := hasSubgaussianMGF_of_mem_Icc hY_meas.neg.aemeasurable hnegY_Icc
    have hexp : ∫ q, -Y q ∂ν = -f x₀ := by rw [integral_neg, hY_exp]
    have hfn : (fun ω ↦ (-Y) ω - ∫ x, (-Y) x ∂ν) = fun q ↦ -(Y q - f x₀) := by
      ext q
      dsimp only [Pi.neg_apply]
      rw [hexp]
      ring
    rw [hfn, hc₀_eq] at h
    exact h
  let μPi : Measure (Fin N → ParamSpace d × Ω) := Measure.pi (fun _ : Fin N ↦ ν)
  have hθ_nn : 0 ≤ θ := mul_nonneg hC.le (Real.sqrt_nonneg _)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNθ_nn : 0 ≤ (N : ℝ) * θ := mul_nonneg hN_pos.le hθ_nn
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hM)
  have hM2_pos : (0 : ℝ) < 2 * (M : ℝ) := mul_pos zero_lt_two hM_pos
  have hlog_nn : 0 ≤ 2 * Real.log (2 * (M : ℝ)) + 2 * Real.log (1 / δ) := by
    have hM2 : (1 : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * M)
    have hlogM : 0 ≤ Real.log (2 * (M : ℝ)) := Real.log_nonneg hM2
    have hlogδ : 0 ≤ Real.log (1 / δ) := (Real.log_pos (one_lt_one_div hδ0 hδ1)).le
    linarith
  have hexp_eq : Real.exp (-((N : ℝ) * θ) ^ 2 / (2 * ((∑ _ : Fin N, c₀ : ℝ≥0) : ℝ))) =
      δ / (2 * (M : ℝ)) := by
    have hsq : ((N : ℝ) * θ) ^ 2 =
        (N : ℝ) * C ^ 2 * (2 * Real.log (2 * (M : ℝ)) + 2 * Real.log (1 / δ)) := by
      dsimp only [θ]
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hlog_nn hN_pos.le)]
      field_simp [hN_pos.ne']
    have hsum_c : 2 * ((∑ _ : Fin N, c₀ : ℝ≥0) : ℝ) = 2 * (N : ℝ) * C ^ 2 := by
      rw [NNReal.coe_sum]
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      change 2 * ((N : ℝ) * C ^ 2) = 2 * (N : ℝ) * C ^ 2
      ring
    have harg : -((N : ℝ) * θ) ^ 2 / (2 * ((∑ _ : Fin N, c₀ : ℝ≥0) : ℝ)) =
        -(Real.log (2 * (M : ℝ)) + Real.log (1 / δ)) := by
      rw [hsq, hsum_c]
      field_simp [hN_pos.ne', hC.ne']
    rw [harg, Real.exp_neg, Real.exp_add, Real.exp_log hM2_pos, Real.exp_log (one_div_pos.mpr hδ0)]
    field_simp [hM2_pos.ne', hδ0.ne']
  let Zpos : ParamSpace d × Ω → ℝ := fun q ↦ Y q - f x₀
  let Zneg : ParamSpace d × Ω → ℝ := fun q ↦ -(Y q - f x₀)
  have h_indep_pos : iIndepFun (fun (i : Fin N) (u : Fin N → ParamSpace d × Ω) ↦ Zpos (u i))
      μPi := iIndepFun_pi (fun _ ↦ (hY_meas.sub_const _).aemeasurable)
  have h_indep_neg : iIndepFun (fun (i : Fin N) (u : Fin N → ParamSpace d × Ω) ↦ Zneg (u i))
      μPi := iIndepFun_pi (fun _ ↦ (hY_meas.sub_const _).neg.aemeasurable)
  have h_subG_pos_i : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasSubgaussianMGF (fun u : Fin N → ParamSpace d × Ω ↦ Zpos (u i)) c₀ μPi := fun i _ ↦
    hasSubgaussianMGF_comp_measurePreserving (measurePreserving_eval (fun _ : Fin N ↦ ν) i)
      hsubG_pos
  have h_subG_neg_i : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasSubgaussianMGF (fun u : Fin N → ParamSpace d × Ω ↦ Zneg (u i)) c₀ μPi := fun i _ ↦
    hasSubgaussianMGF_comp_measurePreserving (measurePreserving_eval (fun _ : Fin N ↦ ν) i)
      hsubG_neg
  have h_tail_pos : μPi.real {u | (N : ℝ) * θ ≤ ∑ i : Fin N, Zpos (u i)} ≤
      δ / (2 * (M : ℝ)) :=
    (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h_indep_pos h_subG_pos_i hNθ_nn).trans_eq
      hexp_eq
  have h_tail_neg : μPi.real {u | (N : ℝ) * θ ≤ ∑ i : Fin N, Zneg (u i)} ≤
      δ / (2 * (M : ℝ)) :=
    (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h_indep_neg h_subG_neg_i hNθ_nn).trans_eq
      hexp_eq
  let e : (Fin N → ParamSpace d × Ω) ≃ᵐ (Fin N → ParamSpace d) × (Fin N → Ω) :=
    MeasurableEquiv.arrowProdEquivProdArrow (ParamSpace d) Ω (Fin N)
  have he : MeasurePreserving e μPi (jointSampleMeasure N ρ P) :=
    measurePreserving_arrowProdEquivProdArrow (ParamSpace d) Ω (Fin N) (fun _ ↦ ρ) (fun _ ↦ P)
  let S_Q : Set ((Fin N → ParamSpace d) × (Fin N → Ω)) :=
    {p | θ < |randomNetwork N k c p.1 p.2 x₀ - f x₀|}
  have hS_meas : MeasurableSet S_Q := by
    have hnet : Measurable (fun p : (Fin N → ParamSpace d) × (Fin N → Ω) ↦
        randomNetwork N k c p.1 p.2 x₀) := by
      refine Measurable.const_mul ?_ (N : ℝ)⁻¹
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      have hc_i : Measurable (fun p : (Fin N → ParamSpace d) × (Fin N → Ω) ↦ c (p.1 i)) :=
        c.continuous.measurable.comp ((measurable_pi_apply i).comp measurable_fst)
      have harg_i : Measurable (fun p : (Fin N → ParamSpace d) × (Fin N → Ω) ↦
          (p.2 i, ⟪(p.1 i).1, x₀⟫_ℝ + (p.1 i).2.1, (p.1 i).2.2)) :=
        ((measurable_pi_apply i).comp measurable_snd).prodMk
          (((measurable_inner_add x₀).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
            ((measurable_pi_apply i).comp measurable_fst).snd.snd)
      exact hc_i.mul (hk_meas.comp harg_i)
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (hnet.sub_const (f x₀)))
  have hpre_sub : e ⁻¹' S_Q ⊆
      {u | (N : ℝ) * θ ≤ ∑ i : Fin N, Zpos (u i)} ∪
      {u | (N : ℝ) * θ ≤ ∑ i : Fin N, Zneg (u i)} := by
    intro u hu
    rw [Set.mem_preimage, Set.mem_ofPred_eq] at hu
    have hdiff : randomNetwork N k c (e u).1 (e u).2 x₀ - f x₀ =
        (N : ℝ)⁻¹ * ∑ i : Fin N, Zpos (u i) := by
      simp only [randomNetwork_apply, e, MeasurableEquiv.arrowProdEquivProdArrow,
        MeasurableEquiv.coe_mk, Equiv.arrowProdEquivProdArrow_apply, Zpos, Y]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_sub, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
    rw [hdiff] at hu
    rcases lt_abs.mp hu with hpos | hneg
    · left
      rw [Set.mem_ofPred_eq]
      exact (le_inv_mul_iff₀ hN_pos).mp hpos.le
    · right
      rw [Set.mem_ofPred_eq]
      have hneg_sum : ∑ i : Fin N, Zneg (u i) = -∑ i : Fin N, Zpos (u i) := by
        simp only [Zneg, Finset.sum_neg_distrib]
        rfl
      rw [hneg_sum]
      exact (le_inv_mul_iff₀ hN_pos).mp (by linarith)
  calc (jointSampleMeasure N ρ P).real S_Q
      = μPi.real (e ⁻¹' S_Q) := (he.measureReal_preimage hS_meas.nullMeasurableSet).symm
    _ ≤ μPi.real ({u | (N : ℝ) * θ ≤ ∑ i : Fin N, Zpos (u i)} ∪
          {u | (N : ℝ) * θ ≤ ∑ i : Fin N, Zneg (u i)}) := measureReal_mono hpre_sub
    _ ≤ μPi.real {u | (N : ℝ) * θ ≤ ∑ i : Fin N, Zpos (u i)} +
          μPi.real {u | (N : ℝ) * θ ≤ ∑ i : Fin N, Zneg (u i)} := measureReal_union_le _ _
    _ ≤ δ / (2 * (M : ℝ)) + δ / (2 * (M : ℝ)) := add_le_add h_tail_pos h_tail_neg
    _ = δ / (M : ℝ) := by ring

private lemma coveringNumber_lt_top_of_isCompact {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsCompact X) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε X < ⊤ := by
  obtain ⟨R, hR⟩ := hX.isBounded.subset_closedBall 0
  let R' : ℝ := max R 0
  have hX' : X ⊆ Metric.closedBall 0 R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  exact (SoftplusNetwork.coveringNumber_le_of_subset_closedBall (le_max_right R 0) hX' hε).trans_lt
    (WithTop.coe_lt_top _)

/-- **High-probability uniform approximation on compact sets**: when $\rho$ is
supported on `paramProductBall d`, $|c| \le C$ on `paramProductBall d`, and
$s \mapsto k(\omega, s, t)$ is $L_k$-Lipschitz $P$-almost surely, for any compact
$X \subseteq \mathbb{R}^d$, $N \ge 1$, $\varepsilon > 0$, and $\delta \in (0, 1)$, with
$\rho^{\otimes N} \otimes P^{\otimes N}$-probability at least $1 - \delta$,
$$\sup_{x \in X} |F_N(x) - f(x)| \le
  C \sqrt{\frac{2 \ln(2 M) + 2 \ln(1 / \delta)}{N}} + 2 C L_k \varepsilon,$$
where $M = \mathcal{N}(\varepsilon, X)$ is the internal $\varepsilon$-covering number of $X$. -/
theorem randomNetwork_uniform_prob_ge {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsCompact X)
    {k : Ω → ℝ → ℝ → ℝ} (hk_meas : Measurable (fun q : Ω × ℝ × ℝ ↦ k q.1 q.2.1 q.2.2))
    {Lk : ℝ≥0} (hk_lip : ∀ᵐ ω ∂P, ∀ t : ℝ, LipschitzWith Lk (fun s ↦ k ω s t))
    (hk_bdd : ∀ᵐ ω ∂P, ∀ s t : ℝ, |k ω s t| ≤ 1)
    {ρ : Measure (ParamSpace d)} [IsProbabilityMeasure ρ]
    (hρ_supp : ρ (paramProductBall d)ᶜ = 0)
    {c : C(ParamSpace d, ℝ)} {C : ℝ} (hC : 0 ≤ C)
    (hc_bdd : ∀ z ∈ paramProductBall d, |c z| ≤ C)
    (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    let K := meanKernel k P
    let f := integralFun K ρ c
    let εNN : ℝ≥0 := ⟨ε, hε.le⟩
    let M : ℕ := (Metric.coveringNumber εNN X).toNat
    1 - δ ≤ (jointSampleMeasure N ρ P).real
      {p | ∀ x ∈ X, |randomNetwork N k c p.1 p.2 x - f x| ≤
        C * Real.sqrt ((2 * Real.log (2 * (M : ℝ)) + 2 * Real.log (1 / δ)) / N) +
          2 * C * (Lk : ℝ) * ε} := by
  intro K f εNN M
  let Q := jointSampleMeasure N ρ P
  let θ := C * Real.sqrt ((2 * Real.log (2 * (M : ℝ)) + 2 * Real.log (1 / δ)) / N)
  let target : Set ((Fin N → ParamSpace d) × (Fin N → Ω)) :=
    {p | ∀ x ∈ X, |randomNetwork N k c p.1 p.2 x - f x| ≤ θ + 2 * C * (Lk : ℝ) * ε}
  by_cases hX_empty : X = ∅
  · subst hX_empty
    have h_univ : target = Set.univ := by
      ext p
      simp [target]
    change 1 - δ ≤ Q.real target
    rw [h_univ]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
    linarith
  have hX_ne : X.Nonempty := Set.nonempty_iff_ne_empty.mpr hX_empty
  obtain ⟨N_lip, hN_lip_sub, hN_lip_meas, hN_lip_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hk_lip)
  have hball_meas : MeasurableSet (paramProductBall d) := measurableSet_paramProductBall d
  let E_bad : Set ((Fin N → ParamSpace d) × (Fin N → Ω)) :=
    (⋃ i : Fin N, {p | p.1 i ∉ paramProductBall d}) ∪
    (⋃ i : Fin N, {p | p.2 i ∈ N_lip})
  have hE_bad_meas : MeasurableSet E_bad := by
    refine MeasurableSet.union ?_ ?_
    · exact MeasurableSet.iUnion fun i ↦
        hball_meas.compl.preimage ((measurable_pi_apply i).comp measurable_fst)
    · exact MeasurableSet.iUnion fun i ↦
        hN_lip_meas.preimage ((measurable_pi_apply i).comp measurable_snd)
  have hE_bad_null : Q E_bad = 0 := by
    refine measure_union_null ?_ ?_
    · refine measure_iUnion_null fun i ↦ ?_
      have heq : {p : (Fin N → ParamSpace d) × (Fin N → Ω) | p.1 i ∉ paramProductBall d} =
          ((fun z : Fin N → ParamSpace d ↦ z i) ⁻¹' (paramProductBall d)ᶜ) ×ˢ Set.univ := by
        ext p
        simp
      rw [heq, Measure.prod_prod,
        (measurePreserving_eval (fun _ : Fin N ↦ ρ) i).measure_preimage
          hball_meas.compl.nullMeasurableSet,
        hρ_supp, zero_mul]
    · refine measure_iUnion_null fun i ↦ ?_
      have heq : {p : (Fin N → ParamSpace d) × (Fin N → Ω) | p.2 i ∈ N_lip} =
          Set.univ ×ˢ ((fun ω : Fin N → Ω ↦ ω i) ⁻¹' N_lip) := by
        ext p
        simp
      rw [heq, Measure.prod_prod,
        (measurePreserving_eval (fun _ : Fin N ↦ P) i).measure_preimage
          hN_lip_meas.nullMeasurableSet,
        hN_lip_null, mul_zero]
  have hQ_univ : Q.real Set.univ = 1 := by simp [measureReal_def]
  by_cases hC_zero : C = 0
  · subst hC_zero
    have hc_zero : ∀ z ∈ paramProductBall d, c z = 0 := fun z hz ↦
      abs_nonpos_iff.mp (hc_bdd z hz)
    have hf_zero : ∀ x, f x = 0 := by
      intro x
      simp only [f, integralFun_apply]
      refine integral_eq_zero_of_ae ?_
      have hae : ∀ᵐ z ∂ρ, z ∈ paramProductBall d := ae_iff.mpr hρ_supp
      filter_upwards [hae] with z hz
      simp [hc_zero z hz]
    have hsub_compl : E_badᶜ ⊆ target := by
      intro p hp
      rw [Set.mem_compl_iff] at hp
      have hp_ball : ∀ i : Fin N, p.1 i ∈ paramProductBall d := fun i ↦ by
        by_contra hnot
        exact hp (Or.inl (Set.mem_iUnion.mpr ⟨i, hnot⟩))
      intro x _
      have hnet0 : randomNetwork N k c p.1 p.2 x = 0 := by
        simp only [randomNetwork_apply]
        have hsum0 : ∑ i : Fin N, c (p.1 i) * k (p.2 i) (⟪(p.1 i).1, x⟫_ℝ + (p.1 i).2.1)
            (p.1 i).2.2 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [hc_zero (p.1 i) (hp_ball i)]
        rw [hsum0, mul_zero]
      rw [hnet0, hf_zero x, sub_self, abs_zero]
      simp [θ]
    have hQ_compl : Q.real E_badᶜ = 1 := by
      rw [measureReal_compl hE_bad_meas, hQ_univ, measureReal_def, hE_bad_null,
        ENNReal.toReal_zero, sub_zero]
    change 1 - δ ≤ Q.real target
    calc 1 - δ
        ≤ 1 := by linarith
      _ = Q.real E_badᶜ := hQ_compl.symm
      _ ≤ Q.real target := measureReal_mono hsub_compl
  have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC_zero)
  have hεNN : 0 < εNN := hε
  have hcov_pos : 0 < Metric.coveringNumber εNN X := Metric.coveringNumber_pos_iff.mpr hX_ne
  have hcov_lt : Metric.coveringNumber εNN X < ⊤ := coveringNumber_lt_top_of_isCompact hX hεNN
  have hM_pos : 1 ≤ M := by
    have hcov_ne0 : Metric.coveringNumber εNN X ≠ 0 := hcov_pos.ne'
    have hcov_eq : (M : ℕ∞) = Metric.coveringNumber εNN X := ENat.natCast_toNat hcov_lt.ne
    by_contra hlt
    have hM0 : M = 0 := by omega
    rw [hM0, Nat.cast_zero] at hcov_eq
    exact hcov_ne0 hcov_eq.symm
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.minimalCover εNN X
  have hS_fin : S.Finite := Metric.finite_minimalCover
  let Sfin : Finset (EuclideanSpace ℝ (Fin d)) := hS_fin.toFinset
  have hSfin_card : Sfin.card = M := by
    have henc : (Sfin.card : ℕ∞) = Metric.coveringNumber εNN X := by
      rw [← hS_fin.encard_eq_coe_toFinset_card]
      exact Metric.encard_minimalCover hcov_lt.ne
    have hM_eq : (M : ℕ∞) = Metric.coveringNumber εNN X := ENat.natCast_toNat hcov_lt.ne
    exact Nat.cast_injective (henc.trans hM_eq.symm)
  have hSfin_cover : ∀ x ∈ X, ∃ x₀ ∈ Sfin, dist x x₀ ≤ ε := by
    intro x hx
    obtain ⟨x₀, hx₀S, hdist⟩ := Metric.isCover_minimalCover hcov_lt.ne hx
    refine ⟨x₀, hS_fin.mem_toFinset.mpr hx₀S, ?_⟩
    change edist x x₀ ≤ εNN at hdist
    rw [edist_dist] at hdist
    exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp hdist
  let B : EuclideanSpace ℝ (Fin d) → Set ((Fin N → ParamSpace d) × (Fin N → Ω)) :=
    fun x₀ ↦ {p | θ < |randomNetwork N k c p.1 p.2 x₀ - f x₀|}
  have hB_meas : ∀ x₀, MeasurableSet (B x₀) := by
    intro x₀
    have hnet : Measurable (fun p : (Fin N → ParamSpace d) × (Fin N → Ω) ↦
        randomNetwork N k c p.1 p.2 x₀) := by
      refine Measurable.const_mul ?_ (N : ℝ)⁻¹
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      have hc_i : Measurable (fun p : (Fin N → ParamSpace d) × (Fin N → Ω) ↦ c (p.1 i)) :=
        c.continuous.measurable.comp ((measurable_pi_apply i).comp measurable_fst)
      have harg_i : Measurable (fun p : (Fin N → ParamSpace d) × (Fin N → Ω) ↦
          (p.2 i, ⟪(p.1 i).1, x₀⟫_ℝ + (p.1 i).2.1, (p.1 i).2.2)) :=
        ((measurable_pi_apply i).comp measurable_snd).prodMk
          (((measurable_inner_add x₀).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
            ((measurable_pi_apply i).comp measurable_fst).snd.snd)
      exact hc_i.mul (hk_meas.comp harg_i)
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (hnet.sub_const (f x₀)))
  let U_bad : Set ((Fin N → ParamSpace d) × (Fin N → Ω)) := ⋃ x₀ ∈ Sfin, B x₀
  have hU_bad_meas : MeasurableSet U_bad :=
    Finset.measurableSet_biUnion Sfin fun x₀ _ ↦ hB_meas x₀
  have hU_bad_le : Q.real U_bad ≤ δ := by
    calc Q.real U_bad
        ≤ ∑ x₀ ∈ Sfin, Q.real (B x₀) := measureReal_biUnion_finset_le Sfin B
      _ ≤ ∑ _x₀ ∈ Sfin, (δ / (M : ℝ)) := by
          refine Finset.sum_le_sum fun x₀ _ ↦ ?_
          exact hoeffding_two_sided_pointwise P hk_meas hk_bdd hρ_supp hC_pos hc_bdd hN hM_pos
            hδ0 hδ1 x₀
      _ = (Sfin.card : ℝ) * (δ / (M : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = δ := by
          rw [hSfin_card]
          have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hM_ne]
  let A : Set ((Fin N → ParamSpace d) × (Fin N → Ω)) := U_badᶜ
  have hA_ge : 1 - δ ≤ Q.real A := by
    rw [measureReal_compl hU_bad_meas, hQ_univ]
    linarith
  have hA_diff_eq : Q.real (A \ E_bad) = Q.real A := by
    rw [measureReal_def, measureReal_def, measure_sdiff_null hE_bad_null]
  have h_lip_net : ∀ p ∉ E_bad, ∀ x x₀ : EuclideanSpace ℝ (Fin d), dist x x₀ ≤ ε →
      |randomNetwork N k c p.1 p.2 x - randomNetwork N k c p.1 p.2 x₀| ≤
        C * (Lk : ℝ) * ε := by
    intro p hp x x₀ hdist
    have hp_ball : ∀ i : Fin N, p.1 i ∈ paramProductBall d := fun i ↦ by
      by_contra hnot
      exact hp (Or.inl (Set.mem_iUnion.mpr ⟨i, hnot⟩))
    have hp_lip : ∀ i : Fin N, ∀ t : ℝ, LipschitzWith Lk (fun s ↦ k (p.2 i) s t) := by
      intro i
      have hnot : p.2 i ∉ N_lip := fun hin ↦ hp (Or.inr (Set.mem_iUnion.mpr ⟨i, hin⟩))
      by_contra hnot_lip
      exact hnot (hN_lip_sub hnot_lip)
    simp only [randomNetwork_apply, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [abs_of_pos (inv_pos.mpr hN_pos)]
    calc (N : ℝ)⁻¹ * |∑ i : Fin N, c (p.1 i) *
          (k (p.2 i) (⟪(p.1 i).1, x⟫_ℝ + (p.1 i).2.1) (p.1 i).2.2 -
           k (p.2 i) (⟪(p.1 i).1, x₀⟫_ℝ + (p.1 i).2.1) (p.1 i).2.2)|
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |c (p.1 i) *
          (k (p.2 i) (⟪(p.1 i).1, x⟫_ℝ + (p.1 i).2.1) (p.1 i).2.2 -
           k (p.2 i) (⟪(p.1 i).1, x₀⟫_ℝ + (p.1 i).2.1) (p.1 i).2.2)| := by
          refine mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hN_pos).le
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (C * (Lk : ℝ) * ε) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_pos.mpr hN_pos).le
          rw [abs_mul]
          have hci : |c (p.1 i)| ≤ C := hc_bdd (p.1 i) (hp_ball i)
          have hki : |k (p.2 i) (⟪(p.1 i).1, x⟫_ℝ + (p.1 i).2.1) (p.1 i).2.2 -
              k (p.2 i) (⟪(p.1 i).1, x₀⟫_ℝ + (p.1 i).2.1) (p.1 i).2.2| ≤
              (Lk : ℝ) * ε := by
            have hL := (hp_lip i (p.1 i).2.2).dist_le_mul
              (⟪(p.1 i).1, x⟫_ℝ + (p.1 i).2.1) (⟪(p.1 i).1, x₀⟫_ℝ + (p.1 i).2.1)
            rw [Real.dist_eq, Real.dist_eq] at hL
            have hs_dist : |(⟪(p.1 i).1, x⟫_ℝ + (p.1 i).2.1) -
                (⟪(p.1 i).1, x₀⟫_ℝ + (p.1 i).2.1)| ≤ ε := by
              have heq : (⟪(p.1 i).1, x⟫_ℝ + (p.1 i).2.1) -
                  (⟪(p.1 i).1, x₀⟫_ℝ + (p.1 i).2.1) = ⟪(p.1 i).1, x - x₀⟫_ℝ := by
                rw [inner_sub_right]
                ring
              rw [heq]
              calc |⟪(p.1 i).1, x - x₀⟫_ℝ|
                  ≤ ‖(p.1 i).1‖ * ‖x - x₀‖ := abs_real_inner_le_norm _ _
                _ ≤ 1 * ε := mul_le_mul (hp_ball i).1 (dist_eq_norm x x₀ ▸ hdist)
                    (norm_nonneg _) zero_le_one
                _ = ε := one_mul ε
            exact hL.trans (mul_le_mul_of_nonneg_left hs_dist Lk.coe_nonneg)
          calc |c (p.1 i)| * |k (p.2 i) (⟪(p.1 i).1, x⟫_ℝ + (p.1 i).2.1) (p.1 i).2.2 -
                k (p.2 i) (⟪(p.1 i).1, x₀⟫_ℝ + (p.1 i).2.1) (p.1 i).2.2|
              ≤ C * ((Lk : ℝ) * ε) :=
                mul_le_mul hci hki (abs_nonneg _) hC
            _ = C * (Lk : ℝ) * ε := by ring
      _ = C * (Lk : ℝ) * ε := by
          simp [Finset.sum_const, nsmul_eq_mul]
          field_simp [hN_pos.ne']
  have h_lip_f : ∀ x x₀ : EuclideanSpace ℝ (Fin d), dist x x₀ ≤ ε →
      |f x - f x₀| ≤ C * (Lk : ℝ) * ε := by
    intro x x₀ hdist
    have hK_meas : Measurable (fun p : ℝ × ℝ ↦ K p.1 p.2) := measurable_meanKernel hk_meas P
    have hatom_x : Measurable (fun z : ParamSpace d ↦ ridgeAtom K z x) :=
      hK_meas.comp ((measurable_inner_add x).prodMk measurable_snd.snd)
    have hatom_x₀ : Measurable (fun z : ParamSpace d ↦ ridgeAtom K z x₀) :=
      hK_meas.comp ((measurable_inner_add x₀).prodMk measurable_snd.snd)
    have hae_ball : ∀ᵐ z ∂ρ, z ∈ paramProductBall d := ae_iff.mpr hρ_supp
    have hc_memLp : MemLp c 2 ρ := by
      refine MemLp.of_bound c.continuous.aestronglyMeasurable C ?_
      filter_upwards [hae_ball] with z hz
      rw [Real.norm_eq_abs]
      exact hc_bdd z hz
    have hint_x : Integrable (fun z ↦ c z * ridgeAtom K z x) ρ :=
      (hc_memLp.integrable one_le_two).mul_bdd hatom_x.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs]; exact abs_meanKernel_le_one hk_meas hk_bdd _ _)
    have hint_x₀ : Integrable (fun z ↦ c z * ridgeAtom K z x₀) ρ :=
      (hc_memLp.integrable one_le_two).mul_bdd hatom_x₀.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs]; exact abs_meanKernel_le_one hk_meas hk_bdd _ _)
    have hK_lip : ∀ z ∈ paramProductBall d,
        |ridgeAtom K z x - ridgeAtom K z x₀| ≤ (Lk : ℝ) * ε := by
      intro z hz
      have h_arg1 : Measurable (fun ω : Ω ↦ (ω, ⟪z.1, x⟫_ℝ + z.2.1, z.2.2)) :=
        measurable_id.prodMk (measurable_const.prodMk measurable_const)
      have h_int1 : Integrable (fun ω ↦ k ω (⟪z.1, x⟫_ℝ + z.2.1) z.2.2) P := by
        refine Integrable.of_bound (hk_meas.comp h_arg1).aestronglyMeasurable 1 ?_
        filter_upwards [hk_bdd] with ω hω
        rw [Real.norm_eq_abs]
        exact hω _ _
      have h_arg2 : Measurable (fun ω : Ω ↦ (ω, ⟪z.1, x₀⟫_ℝ + z.2.1, z.2.2)) :=
        measurable_id.prodMk (measurable_const.prodMk measurable_const)
      have h_int2 : Integrable (fun ω ↦ k ω (⟪z.1, x₀⟫_ℝ + z.2.1) z.2.2) P := by
        refine Integrable.of_bound (hk_meas.comp h_arg2).aestronglyMeasurable 1 ?_
        filter_upwards [hk_bdd] with ω hω
        rw [Real.norm_eq_abs]
        exact hω _ _
      change |meanKernel k P (⟪z.1, x⟫_ℝ + z.2.1) z.2.2 -
          meanKernel k P (⟪z.1, x₀⟫_ℝ + z.2.1) z.2.2| ≤ (Lk : ℝ) * ε
      rw [meanKernel_apply, meanKernel_apply, ← integral_sub h_int1 h_int2]
      refine abs_integral_le_integral_abs.trans ?_
      calc ∫ ω, |k ω (⟪z.1, x⟫_ℝ + z.2.1) z.2.2 - k ω (⟪z.1, x₀⟫_ℝ + z.2.1) z.2.2| ∂P
          ≤ ∫ _ : Ω, (Lk : ℝ) * ε ∂P := by
            refine integral_mono_ae (h_int1.sub h_int2).abs (integrable_const _) ?_
            filter_upwards [hk_lip] with ω hω
            have hL := (hω z.2.2).dist_le_mul (⟪z.1, x⟫_ℝ + z.2.1) (⟪z.1, x₀⟫_ℝ + z.2.1)
            rw [Real.dist_eq, Real.dist_eq] at hL
            have hs_dist : |(⟪z.1, x⟫_ℝ + z.2.1) - (⟪z.1, x₀⟫_ℝ + z.2.1)| ≤ ε := by
              have heq : (⟪z.1, x⟫_ℝ + z.2.1) - (⟪z.1, x₀⟫_ℝ + z.2.1) = ⟪z.1, x - x₀⟫_ℝ := by
                rw [inner_sub_right]
                ring
              rw [heq]
              calc |⟪z.1, x - x₀⟫_ℝ|
                  ≤ ‖z.1‖ * ‖x - x₀‖ := abs_real_inner_le_norm _ _
                _ ≤ 1 * ε := mul_le_mul hz.1 (dist_eq_norm x x₀ ▸ hdist)
                    (norm_nonneg _) zero_le_one
                _ = ε := one_mul ε
            exact hL.trans (mul_le_mul_of_nonneg_left hs_dist Lk.coe_nonneg)
        _ = (Lk : ℝ) * ε := by simp
    simp only [f, integralFun_apply]
    rw [← integral_sub hint_x hint_x₀]
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ z, |c z * ridgeAtom K z x - c z * ridgeAtom K z x₀| ∂ρ
        ≤ ∫ _ : ParamSpace d, C * (Lk : ℝ) * ε ∂ρ := by
          refine integral_mono_ae (hint_x.sub hint_x₀).abs (integrable_const _) ?_
          filter_upwards [hae_ball] with z hz
          rw [← mul_sub, abs_mul]
          calc |c z| * |ridgeAtom K z x - ridgeAtom K z x₀|
              ≤ C * ((Lk : ℝ) * ε) :=
                mul_le_mul (hc_bdd z hz) (hK_lip z hz) (abs_nonneg _) hC
            _ = C * (Lk : ℝ) * ε := by ring
      _ = C * (Lk : ℝ) * ε := by simp
  have hsub_target : A \ E_bad ⊆ target := by
    rintro p ⟨hpA, hp_not_bad⟩
    intro x hx
    obtain ⟨x₀, hx₀, hdist⟩ := hSfin_cover x hx
    have hx₀_le : |randomNetwork N k c p.1 p.2 x₀ - f x₀| ≤ θ := by
      by_contra hgt
      push Not at hgt
      exact hpA (Set.mem_biUnion hx₀ hgt)
    have h1 := h_lip_net p hp_not_bad x x₀ hdist
    have h2 := h_lip_f x x₀ hdist
    have htri1 := abs_add_le (randomNetwork N k c p.1 p.2 x - randomNetwork N k c p.1 p.2 x₀)
      ((randomNetwork N k c p.1 p.2 x₀ - f x₀) + (f x₀ - f x))
    have htri2 := abs_add_le (randomNetwork N k c p.1 p.2 x₀ - f x₀) (f x₀ - f x)
    have h_id : randomNetwork N k c p.1 p.2 x - f x =
        (randomNetwork N k c p.1 p.2 x - randomNetwork N k c p.1 p.2 x₀) +
          ((randomNetwork N k c p.1 p.2 x₀ - f x₀) + (f x₀ - f x)) := by ring
    rw [h_id]
    linarith [abs_sub_comm (f x₀) (f x)]
  change 1 - δ ≤ Q.real target
  calc 1 - δ
      ≤ Q.real A := hA_ge
    _ = Q.real (A \ E_bad) := hA_diff_eq.symm
    _ ≤ Q.real target := measureReal_mono hsub_target

/-- **Volumetric covering bound on Euclidean balls**: for $D > 0$, $0 < \varepsilon \le D$, and
$X \subseteq \overline{B}_{\mathbb{R}^d}(x_0, D)$, the internal $\varepsilon$-covering number
satisfies $\mathcal{N}(\varepsilon, X) \le (3 D / \varepsilon)^d$. -/
theorem coveringNumber_euclidean_closedBall_le {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)} {D : ℝ} (hD : 0 < D)
    (hX : X ⊆ Metric.closedBall x₀ D) {ε : ℝ} (hε : 0 < ε) (hεD : ε ≤ D) :
    ((Metric.coveringNumber ⟨ε, hε.le⟩ X).toNat : ℝ) ≤ (3 * D / ε) ^ d := by
  let εNN : ℝ≥0 := ⟨ε, hε.le⟩
  let Y : Set (EuclideanSpace ℝ (Fin d)) := (fun x ↦ x - x₀) '' X
  have hY : Y ⊆ Metric.closedBall 0 D := by
    rintro _ ⟨x, hx, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hX hx
  have hX_img : (fun y : EuclideanSpace ℝ (Fin d) ↦ y + x₀) '' Y = X := by
    ext x
    simp only [Y, Set.mem_image, exists_exists_and_eq_and, sub_add_cancel]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have h_iso : Isometry (fun y : EuclideanSpace ℝ (Fin d) ↦ y + x₀) :=
    Isometry.of_dist_eq fun y y' ↦ by simp [dist_eq_norm]
  have hcov_shift : Metric.coveringNumber εNN X ≤ Metric.coveringNumber εNN Y := by
    rw [← hX_img]
    simpa using SoftplusNetwork.coveringNumber_image_le_of_lipschitzOnWith
      (h_iso.lipschitzWith.lipschitzOnWith (s := Y)) εNN
  have hcov_Y := SoftplusNetwork.coveringNumber_le_of_subset_closedBall hD.le hY
    (show (0 : ℝ≥0) < εNN from hε)
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d :=
    finrank_euclideanSpace_fin
  rw [hfinrank] at hcov_Y
  have hcov : Metric.coveringNumber εNN X ≤ (Nat.floor ((2 * D / ε + 1) ^ d) : ℕ∞) :=
    hcov_shift.trans hcov_Y
  have hlt : Metric.coveringNumber εNN X < ⊤ := hcov.trans_lt (WithTop.coe_lt_top _)
  have htoNat : (Metric.coveringNumber εNN X).toNat ≤ Nat.floor ((2 * D / ε + 1) ^ d) := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hlt.ne]
    exact hcov
  have h1 : (1 : ℝ) ≤ D / ε := (one_le_div hε).mpr hεD
  have hbase : 2 * D / ε + 1 ≤ 3 * D / ε := by
    have hsplit : 2 * D / ε + D / ε = 3 * D / ε := by ring
    linarith
  have hpow : (2 * D / ε + 1) ^ d ≤ (3 * D / ε) ^ d :=
    pow_le_pow_left₀ (by positivity) hbase d
  calc ((Metric.coveringNumber εNN X).toNat : ℝ)
      ≤ (Nat.floor ((2 * D / ε + 1) ^ d) : ℝ) := Nat.cast_le.mpr htoNat
    _ ≤ (2 * D / ε + 1) ^ d := Nat.floor_le (by positivity)
    _ ≤ (3 * D / ε) ^ d := hpow

/-- **Explicit non-asymptotic uniform rate on Euclidean balls**: when $X \subseteq
\mathbb{R}^d$ is compact and contained in $\overline{B}_{\mathbb{R}^d}(x_0, D)$ with $D > 0$ and
$0 < \varepsilon \le D$, with $\rho^{\otimes N} \otimes P^{\otimes N}$-probability at least
$1 - \delta$,
$$\sup_{x \in X} |F_N(x) - f(x)| \le
  C \sqrt{\frac{2 d \ln(3 D / \varepsilon) + 2 \ln(2 / \delta)}{N}} + 2 C L_k \varepsilon.$$ -/
theorem randomNetwork_uniform_prob_ge_of_subset_closedBall {d N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsCompact X)
    {x₀ : EuclideanSpace ℝ (Fin d)} {D : ℝ} (hD : 0 < D)
    (hXD : X ⊆ Metric.closedBall x₀ D)
    {k : Ω → ℝ → ℝ → ℝ} (hk_meas : Measurable (fun q : Ω × ℝ × ℝ ↦ k q.1 q.2.1 q.2.2))
    {Lk : ℝ≥0} (hk_lip : ∀ᵐ ω ∂P, ∀ t : ℝ, LipschitzWith Lk (fun s ↦ k ω s t))
    (hk_bdd : ∀ᵐ ω ∂P, ∀ s t : ℝ, |k ω s t| ≤ 1)
    {ρ : Measure (ParamSpace d)} [IsProbabilityMeasure ρ]
    (hρ_supp : ρ (paramProductBall d)ᶜ = 0)
    {c : C(ParamSpace d, ℝ)} {C : ℝ} (hC : 0 ≤ C)
    (hc_bdd : ∀ z ∈ paramProductBall d, |c z| ≤ C)
    (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ε : ℝ} (hε : 0 < ε) (hεD : ε ≤ D) :
    1 - δ ≤ (jointSampleMeasure N ρ P).real
      {p | ∀ x ∈ X, |randomNetwork N k c p.1 p.2 x - integralFun (meanKernel k P) ρ c x| ≤
        C * Real.sqrt ((2 * d * Real.log (3 * D / ε) + 2 * Real.log (2 / δ)) / N) +
          2 * C * (Lk : ℝ) * ε} := by
  let εNN : ℝ≥0 := ⟨ε, hε.le⟩
  let M : ℕ := (Metric.coveringNumber εNN X).toNat
  have hprob := randomNetwork_uniform_prob_ge P hX hk_meas hk_lip hk_bdd hρ_supp hC hc_bdd
    hN hδ0 hδ1 hε
  by_cases hX_empty : X = ∅
  · subst hX_empty
    have h_univ : {p : (Fin N → ParamSpace d) × (Fin N → Ω) | ∀ x ∈ (∅ : Set _),
        |randomNetwork N k c p.1 p.2 x - integralFun (meanKernel k P) ρ c x| ≤
          C * Real.sqrt ((2 * d * Real.log (3 * D / ε) + 2 * Real.log (2 / δ)) / N) +
            2 * C * (Lk : ℝ) * ε} = Set.univ := by
      ext p
      simp
    change 1 - δ ≤ (jointSampleMeasure N ρ P).real _
    rw [h_univ]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
    linarith
  have hX_ne : X.Nonempty := Set.nonempty_iff_ne_empty.mpr hX_empty
  have hcov_pos : 0 < Metric.coveringNumber εNN X := Metric.coveringNumber_pos_iff.mpr hX_ne
  have hcov_lt : Metric.coveringNumber εNN X < ⊤ :=
    coveringNumber_lt_top_of_isCompact hX (show (0 : ℝ≥0) < εNN from hε)
  have hM_pos : 1 ≤ M := by
    have hcov_ne0 : Metric.coveringNumber εNN X ≠ 0 := hcov_pos.ne'
    have hcov_eq : (M : ℕ∞) = Metric.coveringNumber εNN X := ENat.natCast_toNat hcov_lt.ne
    by_contra hlt
    have hM0 : M = 0 := by omega
    rw [hM0, Nat.cast_zero] at hcov_eq
    exact hcov_ne0 hcov_eq.symm
  have hM_le : (M : ℝ) ≤ (3 * D / ε) ^ d :=
    coveringNumber_euclidean_closedBall_le hD hXD hε hεD
  have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  have hlogM : Real.log (2 * (M : ℝ)) ≤ Real.log (2 * (3 * D / ε) ^ d) :=
    Real.log_le_log h2M_pos (by linarith)
  have hlog_expand : Real.log (2 * (3 * D / ε) ^ d) = Real.log 2 + d * Real.log (3 * D / ε) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hlog_delta : Real.log 2 + Real.log (1 / δ) = Real.log (2 / δ) := by
    rw [← Real.log_mul (by norm_num) (one_div_pos.mpr hδ0).ne']
    ring_nf
  have hnum_le : 2 * Real.log (2 * (M : ℝ)) + 2 * Real.log (1 / δ) ≤
      2 * d * Real.log (3 * D / ε) + 2 * Real.log (2 / δ) := by
    linarith
  have hsqrt_le : Real.sqrt ((2 * Real.log (2 * (M : ℝ)) + 2 * Real.log (1 / δ)) / N) ≤
      Real.sqrt ((2 * d * Real.log (3 * D / ε) + 2 * Real.log (2 / δ)) / N) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hnum_le (Nat.cast_nonneg N))
  have hsub :
      {p : (Fin N → ParamSpace d) × (Fin N → Ω) | ∀ x ∈ X,
        |randomNetwork N k c p.1 p.2 x - integralFun (meanKernel k P) ρ c x| ≤
          C * Real.sqrt ((2 * Real.log (2 * (M : ℝ)) + 2 * Real.log (1 / δ)) / N) +
            2 * C * (Lk : ℝ) * ε} ⊆
      {p : (Fin N → ParamSpace d) × (Fin N → Ω) | ∀ x ∈ X,
        |randomNetwork N k c p.1 p.2 x - integralFun (meanKernel k P) ρ c x| ≤
          C * Real.sqrt ((2 * d * Real.log (3 * D / ε) + 2 * Real.log (2 / δ)) / N) +
            2 * C * (Lk : ℝ) * ε} := by
    intro p hp x hx
    exact (hp x hx).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hsqrt_le hC) (2 * C * (Lk : ℝ) * ε))
  exact hprob.trans (measureReal_mono hsub)

/-- **Epsilon-free non-asymptotic uniform rate on Euclidean balls**: setting
$\varepsilon = D / \sqrt{N}$ yields an explicit
$\tilde{\mathcal{O}}(C \sqrt{(d \ln N + \ln(1/\delta)) / N})$ high-probability bound without a
free net scale $\varepsilon$, holding for all $d \ge 0$, $N \ge 1$, and $L_k \ge 0$. -/
theorem randomNetwork_uniform_rate_of_subset_closedBall {d N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsCompact X)
    {x₀ : EuclideanSpace ℝ (Fin d)} {D : ℝ} (hD : 0 < D)
    (hXD : X ⊆ Metric.closedBall x₀ D)
    {k : Ω → ℝ → ℝ → ℝ} (hk_meas : Measurable (fun q : Ω × ℝ × ℝ ↦ k q.1 q.2.1 q.2.2))
    {Lk : ℝ≥0} (hk_lip : ∀ᵐ ω ∂P, ∀ t : ℝ, LipschitzWith Lk (fun s ↦ k ω s t))
    (hk_bdd : ∀ᵐ ω ∂P, ∀ s t : ℝ, |k ω s t| ≤ 1)
    {ρ : Measure (ParamSpace d)} [IsProbabilityMeasure ρ]
    (hρ_supp : ρ (paramProductBall d)ᶜ = 0)
    {c : C(ParamSpace d, ℝ)} {C : ℝ} (hC : 0 ≤ C)
    (hc_bdd : ∀ z ∈ paramProductBall d, |c z| ≤ C)
    (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (jointSampleMeasure N ρ P).real
      {p | ∀ x ∈ X, |randomNetwork N k c p.1 p.2 x - integralFun (meanKernel k P) ρ c x| ≤
        C * Real.sqrt ((d * Real.log (9 * N) + 2 * Real.log (2 / δ)) / N) +
          2 * C * (Lk : ℝ) * D / Real.sqrt N} := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hε_pos : 0 < D / Real.sqrt N := div_pos hD hsqrt_pos
  have hε_le : D / Real.sqrt N ≤ D :=
    div_le_self hD.le (Real.one_le_sqrt.mpr (by exact_mod_cast hN))
  have hprob := randomNetwork_uniform_prob_ge_of_subset_closedBall P hX hD hXD hk_meas hk_lip hk_bdd
    hρ_supp hC hc_bdd hN hδ0 hδ1 hε_pos hε_le
  have hdiv : 3 * D / (D / Real.sqrt N) = 3 * Real.sqrt N := by
    field_simp [hD.ne', hsqrt_pos.ne']
  have hlog : (2 : ℝ) * d * Real.log (3 * Real.sqrt N) = d * Real.log (9 * N) := by
    rw [Real.log_mul (by norm_num) hsqrt_pos.ne', Real.log_sqrt hN_pos.le,
      Real.log_mul (by norm_num) hN_pos.ne']
    have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [h9]
    ring
  simpa [hdiv, hlog, mul_div_assoc] using hprob

/-- **Heuristic-scale non-asymptotic uniform rate on Euclidean balls**: for $d \ge 1$,
$N \ge 2$, and $L_k > 0$, choosing the truncated paper net scale
$\varepsilon^* = \min\big(D,\, \frac{1}{L_k} \sqrt{\frac{d}{N \ln N}}\big)$ yields a
high-probability bound whose discretization term $2 C \sqrt{d / (N \ln N)}$ is independent of
$L_k$ and $D$. -/
theorem randomNetwork_uniform_rate_heuristic_of_subset_closedBall {d N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsCompact X)
    {x₀ : EuclideanSpace ℝ (Fin d)} {D : ℝ} (hD : 0 < D)
    (hXD : X ⊆ Metric.closedBall x₀ D)
    {k : Ω → ℝ → ℝ → ℝ} (hk_meas : Measurable (fun q : Ω × ℝ × ℝ ↦ k q.1 q.2.1 q.2.2))
    {Lk : ℝ≥0} (hLk : 0 < Lk)
    (hk_lip : ∀ᵐ ω ∂P, ∀ t : ℝ, LipschitzWith Lk (fun s ↦ k ω s t))
    (hk_bdd : ∀ᵐ ω ∂P, ∀ s t : ℝ, |k ω s t| ≤ 1)
    {ρ : Measure (ParamSpace d)} [IsProbabilityMeasure ρ]
    (hρ_supp : ρ (paramProductBall d)ᶜ = 0)
    {c : C(ParamSpace d, ℝ)} {C : ℝ} (hC : 0 ≤ C)
    (hc_bdd : ∀ z ∈ paramProductBall d, |c z| ≤ C)
    (hd : 1 ≤ d) (hN : 2 ≤ N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let ε := min D ((Lk : ℝ)⁻¹ * Real.sqrt ((d : ℝ) / ((N : ℝ) * Real.log N)))
    1 - δ ≤ (jointSampleMeasure N ρ P).real
      {p | ∀ x ∈ X, |randomNetwork N k c p.1 p.2 x - integralFun (meanKernel k P) ρ c x| ≤
        C * Real.sqrt ((2 * d * Real.log (3 * D / ε) + 2 * Real.log (2 / δ)) / N) +
          2 * C * Real.sqrt ((d : ℝ) / ((N : ℝ) * Real.log N))} := by
  intro ε
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  have hLk_pos : (0 : ℝ) < (Lk : ℝ) := NNReal.coe_pos.mpr hLk
  have hsqrt_pos : 0 < Real.sqrt ((d : ℝ) / ((N : ℝ) * Real.log N)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hε_pos : 0 < ε := lt_min hD (mul_pos (inv_pos.mpr hLk_pos) hsqrt_pos)
  have hε_le : ε ≤ D := min_le_left _ _
  have hprob := randomNetwork_uniform_prob_ge_of_subset_closedBall P hX hD hXD hk_meas hk_lip hk_bdd
    hρ_supp hC hc_bdd (Nat.lt_of_lt_of_le Nat.zero_lt_two hN) hδ0 hδ1 hε_pos hε_le
  have hLk_eps : (Lk : ℝ) * ε ≤ Real.sqrt ((d : ℝ) / ((N : ℝ) * Real.log N)) := by
    calc (Lk : ℝ) * ε
        ≤ (Lk : ℝ) * ((Lk : ℝ)⁻¹ * Real.sqrt ((d : ℝ) / ((N : ℝ) * Real.log N))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hLk_pos.le
      _ = Real.sqrt ((d : ℝ) / ((N : ℝ) * Real.log N)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hLk_pos.ne', one_mul]
  have hsub :
      {p : (Fin N → ParamSpace d) × (Fin N → Ω) | ∀ x ∈ X,
        |randomNetwork N k c p.1 p.2 x - integralFun (meanKernel k P) ρ c x| ≤
          C * Real.sqrt ((2 * d * Real.log (3 * D / ε) + 2 * Real.log (2 / δ)) / N) +
            2 * C * (Lk : ℝ) * ε} ⊆
      {p : (Fin N → ParamSpace d) × (Fin N → Ω) | ∀ x ∈ X,
        |randomNetwork N k c p.1 p.2 x - integralFun (meanKernel k P) ρ c x| ≤
          C * Real.sqrt ((2 * d * Real.log (3 * D / ε) + 2 * Real.log (2 / δ)) / N) +
            2 * C * Real.sqrt ((d : ℝ) / ((N : ℝ) * Real.log N))} := by
    intro p hp x hx
    refine (hp x hx).trans (add_le_add_right ?_ _)
    rw [mul_assoc (2 * C)]
    exact mul_le_mul_of_nonneg_left hLk_eps (by linarith)
  exact hprob.trans (measureReal_mono hsub)

/-- **High-probability uniform approximation for general $f \in H_\rho$**:
if $\rho$ is supported on `paramProductBall d`, $s \mapsto k(\omega, s, t)$ is $L_k$-Lipschitz
$P$-almost surely with $|k| \le 1$, then for any $c \in L^2(\rho)$, any compact
$X \subseteq \mathbb{R}^d$, any accuracy $\eta > 0$, and any confidence $1 - \delta$
($0 < \delta < 1$), there exist a continuous coefficient function $c_0$ and width $N \ge 1$ such
that with $\rho^{\otimes N} \otimes P^{\otimes N}$-probability at least $1 - \delta$,
$$\sup_{x \in X} |F_{N, c_0}(x) - f_c(x)| < \eta.$$ -/
theorem randomNetwork_uniform_approx_mem_integralClass {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsCompact X)
    {k : Ω → ℝ → ℝ → ℝ} (hk_meas : Measurable (fun q : Ω × ℝ × ℝ ↦ k q.1 q.2.1 q.2.2))
    {Lk : ℝ≥0} (hk_lip : ∀ᵐ ω ∂P, ∀ t : ℝ, LipschitzWith Lk (fun s ↦ k ω s t))
    (hk_bdd : ∀ᵐ ω ∂P, ∀ s t : ℝ, |k ω s t| ≤ 1)
    {ρ : Measure (ParamSpace d)} [IsProbabilityMeasure ρ]
    (hρ_supp : ρ (paramProductBall d)ᶜ = 0)
    {c : ParamSpace d → ℝ} (hc : MemLp c 2 ρ)
    {η : ℝ} (hη : 0 < η) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (c₀ : C(ParamSpace d, ℝ)) (N : ℕ), 0 < N ∧
      1 - δ ≤ (jointSampleMeasure N ρ P).real
        {p | ∀ x ∈ X, |randomNetwork N k c₀ p.1 p.2 x - integralFun (meanKernel k P) ρ c x| <
          η} := by
  obtain ⟨g, hg⟩ := exists_continuous_approx_integralFun P hk_meas hk_bdd hc (half_pos hη)
  let C : ℝ := max ‖g‖ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right ‖g‖ 1)
  have hg_bdd : ∀ z ∈ paramProductBall d, |g z| ≤ C := fun z _ ↦
    (g.norm_coe_le_norm z).trans (le_max_left ‖g‖ 1)
  let ε : ℝ := (η / 8) / (C * ((Lk : ℝ) + 1))
  have hden_pos : 0 < C * ((Lk : ℝ) + 1) := mul_pos hC_pos (by positivity)
  have hε_pos : 0 < ε := div_pos (by positivity) hden_pos
  let εNN : ℝ≥0 := ⟨ε, hε_pos.le⟩
  let M : ℕ := (Metric.coveringNumber εNN X).toNat
  let B : ℝ := max 0 (2 * Real.log (2 * (M : ℝ)) + 2 * Real.log (1 / δ))
  have hB_nn : 0 ≤ B := le_max_left 0 _
  let N : ℕ := Nat.floor (16 * C ^ 2 * B / η ^ 2) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  refine ⟨g.toContinuousMap, N, hN_pos, ?_⟩
  have hprob := randomNetwork_uniform_prob_ge P hX hk_meas hk_lip hk_bdd hρ_supp hC_pos.le hg_bdd
    hN_pos hδ0 hδ1 hε_pos
  have h_lip_term : 2 * C * (Lk : ℝ) * ε ≤ η / 4 := by
    have hLk_lt : (Lk : ℝ) ≤ (Lk : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    calc 2 * C * (Lk : ℝ) * ε
        ≤ 2 * C * ((Lk : ℝ) + 1) * ε := by
          refine mul_le_mul_of_nonneg_right ?_ hε_pos.le
          exact mul_le_mul_of_nonneg_left hLk_lt (by positivity)
      _ = η / 4 := by
          dsimp only [ε]
          field_simp [hden_pos.ne']
          ring
  have h_sqrt_term :
      C * Real.sqrt ((2 * Real.log (2 * (M : ℝ)) + 2 * Real.log (1 / δ)) / N) ≤ η / 4 := by
    have h_arg_le : (2 * Real.log (2 * (M : ℝ)) + 2 * Real.log (1 / δ)) / N ≤ B / N :=
      div_le_div_of_nonneg_right (le_max_right 0 _) (Nat.cast_nonneg N)
    have hN_gt : 16 * C ^ 2 * B / η ^ 2 < (N : ℝ) := by
      dsimp only [N]
      push_cast
      exact Nat.lt_floor_add_one _
    have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have h_sq_le : C ^ 2 * (B / N) ≤ (η / 4) ^ 2 := by
      by_cases hB0 : B = 0
      · rw [hB0, zero_div, mul_zero]
        positivity
      · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        have h1 : 16 * C ^ 2 * B ≤ (N : ℝ) * η ^ 2 :=
          ((div_lt_iff₀ (sq_pos_of_pos hη)).mp hN_gt).le
        have h_inv : (N : ℝ)⁻¹ ≤ η ^ 2 / (16 * C ^ 2 * B) :=
          (le_div_iff₀ (by positivity)).mpr ((inv_mul_le_iff₀ hN_real_pos).mpr h1)
        calc C ^ 2 * (B / N)
            = C ^ 2 * B * (N : ℝ)⁻¹ := by ring
          _ ≤ C ^ 2 * B * (η ^ 2 / (16 * C ^ 2 * B)) :=
              mul_le_mul_of_nonneg_left h_inv (by positivity)
          _ = (η / 4) ^ 2 := by
              field_simp [hC_pos.ne', hB_pos.ne']
              ring
    calc C * Real.sqrt ((2 * Real.log (2 * (M : ℝ)) + 2 * Real.log (1 / δ)) / N)
        ≤ C * Real.sqrt (B / N) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h_arg_le) hC_pos.le
      _ = Real.sqrt (C ^ 2 * (B / N)) := by
          rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC_pos.le]
      _ ≤ Real.sqrt ((η / 4) ^ 2) := Real.sqrt_le_sqrt h_sq_le
      _ = η / 4 := Real.sqrt_sq (by positivity)
  have hsub :
      {p : (Fin N → ParamSpace d) × (Fin N → Ω) | ∀ x ∈ X,
        |randomNetwork N k g.toContinuousMap p.1 p.2 x -
          integralFun (meanKernel k P) ρ g.toContinuousMap x| ≤
            C * Real.sqrt ((2 * Real.log (2 * (M : ℝ)) + 2 * Real.log (1 / δ)) / N) +
              2 * C * (Lk : ℝ) * ε} ⊆
      {p : (Fin N → ParamSpace d) × (Fin N → Ω) | ∀ x ∈ X,
        |randomNetwork N k g.toContinuousMap p.1 p.2 x -
          integralFun (meanKernel k P) ρ c x| < η} := by
    intro p hp x hx
    have h1 := hp x hx
    have h2 : |integralFun (meanKernel k P) ρ g.toContinuousMap x -
        integralFun (meanKernel k P) ρ c x| < η / 2 := by
      simpa [BoundedContinuousFunction.coe_toContinuousMap] using hg x
    have htri := abs_add_le
      (randomNetwork N k g.toContinuousMap p.1 p.2 x -
        integralFun (meanKernel k P) ρ g.toContinuousMap x)
      (integralFun (meanKernel k P) ρ g.toContinuousMap x -
        integralFun (meanKernel k P) ρ c x)
    have h_id : randomNetwork N k g.toContinuousMap p.1 p.2 x -
          integralFun (meanKernel k P) ρ c x =
        (randomNetwork N k g.toContinuousMap p.1 p.2 x -
          integralFun (meanKernel k P) ρ g.toContinuousMap x) +
        (integralFun (meanKernel k P) ρ g.toContinuousMap x -
          integralFun (meanKernel k P) ρ c x) := by ring
    rw [h_id]
    linarith
  dsimp only at hprob
  exact hprob.trans (measureReal_mono hsub)

/-- Non-strict variant of `randomNetwork_uniform_approx_mem_integralClass` with `≤ η`. -/
theorem randomNetwork_uniform_approx_mem_integralClass_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsCompact X)
    {k : Ω → ℝ → ℝ → ℝ} (hk_meas : Measurable (fun q : Ω × ℝ × ℝ ↦ k q.1 q.2.1 q.2.2))
    {Lk : ℝ≥0} (hk_lip : ∀ᵐ ω ∂P, ∀ t : ℝ, LipschitzWith Lk (fun s ↦ k ω s t))
    (hk_bdd : ∀ᵐ ω ∂P, ∀ s t : ℝ, |k ω s t| ≤ 1)
    {ρ : Measure (ParamSpace d)} [IsProbabilityMeasure ρ]
    (hρ_supp : ρ (paramProductBall d)ᶜ = 0)
    {c : ParamSpace d → ℝ} (hc : MemLp c 2 ρ)
    {η : ℝ} (hη : 0 < η) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (c₀ : C(ParamSpace d, ℝ)) (N : ℕ), 0 < N ∧
      1 - δ ≤ (jointSampleMeasure N ρ P).real
        {p | ∀ x ∈ X, |randomNetwork N k c₀ p.1 p.2 x - integralFun (meanKernel k P) ρ c x| ≤
          η} := by
  obtain ⟨c₀, N, hN, hprob⟩ :=
    randomNetwork_uniform_approx_mem_integralClass P hX hk_meas hk_lip hk_bdd hρ_supp hc hη hδ0 hδ1
  exact ⟨c₀, N, hN, hprob.trans (measureReal_mono fun p hp x hx ↦ (hp x hx).le)⟩

end UniformApproximation

end

end

end Papers.arxiv_2508_17410
