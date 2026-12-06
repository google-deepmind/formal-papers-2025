module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos García Meixide, "Covariance as a
   commutator", arXiv:2508.09102, https://arxiv.org/abs/2508.09102. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09102.DominatedModel

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# General $L^2(P)$ and $L^4(P)$ EIC Calculus on the Dominated Model

This module establishes pathwise differentiability and explicit canonical gradients (efficient
influence curves, EICs) on `dominatedBoundedModel P` for arbitrary $L^2(P)$ and $L^4(P)$
observables:

- Unconditional mean-zero property `expFunctional_scalarCanonicalGradient` ($P \circ T = 0$).
- Pathwise differentiability of $Q \mapsto \mathbb{E}_Q[f]$ for arbitrary $f \in L^2(P)$
  (`tendsto_mean_diff_quot_dominated`).
- Canonical gradients for population mean (`scalarCanonicalGradient_mean_dominated`), squared mean
  (`scalarCanonicalGradient_mean_sq_dominated`), second moment
  (`scalarCanonicalGradient_sq_mean_dominated`), variance (Example 1,
  `scalarCanonicalGradient_var_dominated`), product of means
  (`scalarCanonicalGradient_mul_mean_dominated`), and covariance
  (Corollary 2, `scalarCanonicalGradient_cov_dominated`) for arbitrary $X, Y \in L^4(P)$.

## Main declarations

- `Papers.arxiv_2508_09102.scalarCanonicalGradient_mem_semiparametricTangentSpace`
- `Papers.arxiv_2508_09102.scalarCanonicalGradient_mem_zeroMeanL2`
- `Papers.arxiv_2508_09102.expFunctional_scalarCanonicalGradient`
- `Papers.arxiv_2508_09102.memLp_two_of_dominatedBoundedModel`
- `Papers.arxiv_2508_09102.tendsto_mean_diff_quot_dominated`
- `Papers.arxiv_2508_09102.scalarCanonicalGradient_var_dominated`
- `Papers.arxiv_2508_09102.scalarCanonicalGradient_cov_dominated`

## Source correspondence

Source: `arxiv.tex` (`arXiv:2508.09102`).

- Section 2 EIC & $PT = 0$ (`L81–L86`, `L173`):
  `scalarCanonicalGradient_mem_semiparametricTangentSpace`,
  `scalarCanonicalGradient_mem_zeroMeanL2`, `expFunctional_scalarCanonicalGradient`,
  `tendsto_mean_diff_quot_dominated`.
- Example 1 ("Variance", `L133–L151`) for general $L^4(P)$ observables:
  `scalarCanonicalGradient_sq_mean_dominated`, `scalarCanonicalGradient_mean_sq_dominated`,
  `scalarCanonicalGradient_var_dominated`.
- Leibniz rule (`L223–L224`) & Corollary 2 (`L228–L236`) for general $L^4(P)$
  observables:
  `scalarCanonicalGradient_mul_mean_dominated`, `scalarCanonicalGradient_cov_dominated`.

Pointwise closure of products in $L^2(P)$ requires $L^4(P)$ integrability, and pathwise EIC
differentiation is separated from the literal Hilbert centering operator acting on constants; see
`Papers/arxiv_2508_09102/Errata.lean` and `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory Topology

namespace Papers.arxiv_2508_09102

section DominatedDiffQuot

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma holderTriple_two_two_one : ENNReal.HolderTriple 2 2 1 :=
  ⟨by rw [inv_one, ENNReal.inv_two_add_inv_two]⟩

private lemma dom_pointwise_bound {f s q d t δ C_rem : ℝ} {N : ℕ}
    (ht0 : t ≠ 0) (hδ : 0 < δ) (hd_nn : 0 ≤ d) (hd_le : d ≤ 4) (hq_def : q = √d)
    (hC_def : C_rem = 9 / (4 * δ)) :
    let r := q - 1 - (t / 2) * s
    let φ := |f * s|
    ‖t⁻¹ * (d * f - f) - f * s‖ ≤
      δ * f ^ 2 + C_rem * (t⁻¹ ^ 2 * r ^ 2) +
        (1 / 2) * ((N : ℝ) * |q - 1| + (φ - min φ (N : ℝ))) := by
  intro r φ
  rw [Real.norm_eq_abs]
  have hq_sq : d = q ^ 2 := by rw [hq_def]; exact (Real.sq_sqrt hd_nn).symm
  have hq_nn : 0 ≤ q := by rw [hq_def]; exact Real.sqrt_nonneg _
  have hq_le : q ≤ 2 := by
    rw [hq_def]
    calc √d ≤ √(2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hq_add_le : |q + 1| ≤ 3 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hq1_le : |q - 1| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have h_alg : t⁻¹ * (d * f - f) - f * s =
      (f * (t⁻¹ * r)) * (q + 1) + (1 / 2) * (f * s) * (q - 1) := by
    rw [hq_sq]
    dsimp [r]
    field_simp [ht0]
    ring
  have h_tri : |t⁻¹ * (d * f - f) - f * s| ≤
      3 * (|f| * |t⁻¹ * r|) + (1 / 2) * (φ * |q - 1|) := by
    rw [h_alg]
    calc |(f * (t⁻¹ * r)) * (q + 1) + (1 / 2) * (f * s) * (q - 1)|
        ≤ |(f * (t⁻¹ * r)) * (q + 1)| + |(1 / 2) * (f * s) * (q - 1)| :=
          abs_add_le _ _
      _ = (|f| * |t⁻¹ * r|) * |q + 1| + (1 / 2) * (φ * |q - 1|) := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), φ]
          ring
      _ ≤ (|f| * |t⁻¹ * r|) * 3 + (1 / 2) * (φ * |q - 1|) := by gcongr
      _ = 3 * (|f| * |t⁻¹ * r|) + (1 / 2) * (φ * |q - 1|) := by ring
  have h_amgm : 3 * (|f| * |t⁻¹ * r|) ≤ δ * f ^ 2 + C_rem * (t⁻¹ ^ 2 * r ^ 2) := by
    have hsq : 0 ≤ (δ * |f| - (3 / 2) * |t⁻¹ * r|) ^ 2 := sq_nonneg _
    have h0 : 3 * δ * (|f| * |t⁻¹ * r|) ≤ δ ^ 2 * f ^ 2 + (9 / 4) * (t⁻¹ ^ 2 * r ^ 2) := by
      have hf_sq : |f| ^ 2 = f ^ 2 := sq_abs _
      have hr_sq : |t⁻¹ * r| ^ 2 = t⁻¹ ^ 2 * r ^ 2 := by rw [sq_abs]; ring
      nlinarith [hsq, hf_sq, hr_sq]
    have hdiv := div_le_div_of_nonneg_right h0 hδ.le
    calc 3 * (|f| * |t⁻¹ * r|)
        = (3 * δ * (|f| * |t⁻¹ * r|)) / δ := by field_simp [hδ.ne']
      _ ≤ (δ ^ 2 * f ^ 2 + (9 / 4) * (t⁻¹ ^ 2 * r ^ 2)) / δ := hdiv
      _ = δ * f ^ 2 + C_rem * (t⁻¹ ^ 2 * r ^ 2) := by rw [hC_def]; field_simp [hδ.ne']
  have h_trunc : φ * |q - 1| ≤ (N : ℝ) * |q - 1| + (φ - min φ (N : ℝ)) := by
    by_cases hφN : φ ≤ (N : ℝ)
    · have hmin : min φ (N : ℝ) = φ := min_eq_left hφN
      rw [hmin, sub_self, add_zero]
      exact mul_le_mul_of_nonneg_right hφN (abs_nonneg _)
    · push Not at hφN
      have hmin : min φ (N : ℝ) = (N : ℝ) := min_eq_right hφN.le
      rw [hmin]
      have h_diff_nn : 0 ≤ φ - (N : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hq1_le h_diff_nn
      linarith
  linarith

/-- Every `scalarCanonicalGradient` lies unconditionally in `semiparametricTangentSpace M P`. -/
theorem scalarCanonicalGradient_mem_semiparametricTangentSpace (M : Set (Measure 𝒳))
    (ψ : Measure 𝒳 → ℝ) (P : Measure 𝒳) [IsProbabilityMeasure P] :
    scalarCanonicalGradient M ψ P ∈ semiparametricTangentSpace M P := by
  classical
  rw [scalarCanonicalGradient_def, canonicalGradient_def]
  split_ifs with h
  · exact h.existsUnique_isCanonicalGradientAt.choose_spec.1.1 0
  · exact Submodule.zero_mem _

/-- Every `scalarCanonicalGradient` lies unconditionally in `zeroMeanL2 P`. -/
theorem scalarCanonicalGradient_mem_zeroMeanL2 (M : Set (Measure 𝒳)) (ψ : Measure 𝒳 → ℝ)
    (P : Measure 𝒳) [IsProbabilityMeasure P] :
    scalarCanonicalGradient M ψ P ∈ zeroMeanL2 P :=
  semiparametricTangentSpace_le_zeroMeanL2 M P
    (scalarCanonicalGradient_mem_semiparametricTangentSpace M ψ P)

/-- Unconditional mean-zero property $P(T(\psi)) = 0$ for every model $M$ and functional $\psi$. -/
theorem expFunctional_scalarCanonicalGradient (M : Set (Measure 𝒳)) (ψ : Measure 𝒳 → ℝ)
    (P : Measure 𝒳) [IsProbabilityMeasure P] :
    expFunctional P (scalarCanonicalGradient M ψ P) = 0 := by
  rw [expFunctional_apply]
  exact mem_zeroMeanL2_iff.mp (scalarCanonicalGradient_mem_zeroMeanL2 M ψ P)

/-- Any member $Q \in \mathrm{dominatedBoundedModel}\,P$ preserves $L^2$-integrability of $L^2(P)$
functions. -/
theorem memLp_two_of_dominatedBoundedModel {P Q : Measure 𝒳} [IsProbabilityMeasure P]
    {X : 𝒳 → ℝ} (hX : MemLp X 2 P) (hQ : Q ∈ dominatedBoundedModel P) :
    MemLp X 2 Q := by
  obtain ⟨hQ_prob, hQP, hQ_bdd⟩ := mem_dominatedBoundedModel_iff.mp hQ
  have : IsProbabilityMeasure Q := hQ_prob
  have hmeas : AEStronglyMeasurable X Q := hX.aestronglyMeasurable.mono_ac hQP
  rw [memLp_two_iff_integrable_sq hmeas, ← integrable_toReal_rnDeriv_mul_iff hQP]
  refine (hX.integrable_sq.const_mul 4).mono'
    (((Measure.measurable_rnDeriv Q P).ennreal_toReal.aestronglyMeasurable).mul
      (hX.aestronglyMeasurable.pow 2)) ?_
  filter_upwards [hQ_bdd] with x hx
  have hd_nn : 0 ≤ (Q.rnDeriv P x).toReal := ENNReal.toReal_nonneg
  calc ‖(Q.rnDeriv P x).toReal * X x ^ 2‖
      = (Q.rnDeriv P x).toReal * X x ^ 2 :=
        Real.norm_of_nonneg (mul_nonneg hd_nn (sq_nonneg _))
    _ ≤ 4 * X x ^ 2 := mul_le_mul_of_nonneg_right hx (sq_nonneg _)

/-- Along any DQM path in `dominatedBoundedModel P`, the scalar expectation functional
$Q \mapsto \int f\,\mathrm{d}Q$ for arbitrary $f \in L^2(P)$ has pathwise derivative
$\langle T_H f, s \rangle_{L^2(P)}$. -/
theorem tendsto_mean_diff_quot_dominated {P : Measure 𝒳} [IsProbabilityMeasure P]
    {f : 𝒳 → ℝ} (hf : MemLp f 2 P) {P_path : ℝ → Measure 𝒳} {s : Lp ℝ 2 P}
    (hs : HasModelDQMScoreAt (dominatedBoundedModel P) P_path P s) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ((∫ x, f x ∂(P_path t)) - ∫ x, f x ∂P))
      (𝓝[≠] 0) (𝓝 ⟪centerOp P (hf.toLp f), s⟫_ℝ) := by
  have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
  have hs0 : s ∈ zeroMeanL2 P := hs.2.mem_zeroMeanL2
  have h_orth : ⟪hf.toLp f - centerOp P (hf.toLp f), s⟫_ℝ = 0 := by
    rw [centerOp_apply, sub_sub_cancel]
    exact Submodule.inner_left_of_mem_orthogonal hs0
      (range_eta_eq_orthogonal_zeroMeanL2 P ▸ ⟨expFunctional P (hf.toLp f), rfl⟩)
  have h_proj_inner : ⟪centerOp P (hf.toLp f), s⟫_ℝ = ⟪hf.toLp f, s⟫_ℝ :=
    (sub_eq_zero.mp (by rwa [inner_sub_left] at h_orth)).symm
  have h_inner_eq : ⟪centerOp P (hf.toLp f), s⟫_ℝ = ∫ x, f x * s x ∂P := by
    rw [h_proj_inner, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  rw [h_inner_eq]
  have hf_int : Integrable f P := hf.integrable one_le_two
  have hf2_int : Integrable (fun x ↦ f x ^ 2) P := hf.integrable_sq
  have hfs_int : Integrable (fun x ↦ f x * s x) P := hf.integrable_mul (Lp.memLp s)
  let φ : 𝒳 → ℝ := fun x ↦ |f x * s x|
  have hφ_int : Integrable φ P := hfs_int.abs
  have hs1_int : Integrable (fun x ↦ |s x|) P := ((Lp.memLp s).integrable one_le_two).abs
  have h_tail_lim : Tendsto (fun n : ℕ ↦ ∫ x, (φ x - min (φ x) (n : ℝ)) ∂P) atTop (𝓝 0) := by
    have h_zero : (0 : ℝ) = ∫ _ : 𝒳, (0 : ℝ) ∂P := (integral_zero _ ℝ).symm
    rw [h_zero]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ φ x) ?_ hφ_int ?_ ?_
    · exact fun n ↦ (hφ_int.aestronglyMeasurable.sub
        (hφ_int.aestronglyMeasurable.inf aestronglyMeasurable_const))
    · intro n
      filter_upwards with x
      have hφ_nn : 0 ≤ φ x := abs_nonneg _
      have hmin_nn : 0 ≤ min (φ x) (n : ℝ) := le_min hφ_nn (Nat.cast_nonneg n)
      have hmin_le : min (φ x) (n : ℝ) ≤ φ x := min_le_left _ _
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hmin_le)]
      linarith
    · filter_upwards with x
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (φ x)
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hle : φ x ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      rw [min_eq_left hle, sub_self]
  let rem := fun t ↦ t⁻¹ ^ 2 * dqmRemainderSq P (P_path t) t s
  have hrem_lim : Tendsto rem (𝓝[≠] 0) (𝓝 0) := hs.2.2.2
  have h_abs_t : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN_lt⟩ : ∃ N : ℕ, ∫ x, (φ x - min (φ x) (N : ℝ)) ∂P < ε / 2 := by
    have hev := h_tail_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact ⟨N, hN N le_rfl⟩
  let F2 : ℝ := ∫ x, f x ^ 2 ∂P
  have hF2_nn : 0 ≤ F2 := integral_nonneg fun _ ↦ sq_nonneg _
  let δ : ℝ := ε / (8 * (F2 + 1))
  have hδ : 0 < δ := by positivity
  have hδF2 : δ * F2 < ε / 4 := by
    calc δ * F2 = (ε / 8) * (F2 / (F2 + 1)) := by dsimp [δ]; field_simp
      _ ≤ (ε / 8) * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ < ε / 4 := by linarith
  let C_rem : ℝ := 9 / (4 * δ)
  have hC_rem_nn : 0 ≤ C_rem := by positivity
  let S1 : ℝ := ∫ x, |s x| ∂P
  have hS1_nn : 0 ≤ S1 := integral_nonneg fun _ ↦ abs_nonneg _
  have h_err_lim : Tendsto
      (fun t : ℝ ↦ C_rem * rem t + ((N : ℝ) / 2) * |t| * (1 + rem t + (1 / 2) * S1))
      (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ C_rem * rem t) (𝓝[≠] 0) (𝓝 0) := by
      simpa using hrem_lim.const_mul C_rem
    have h2 : Tendsto (fun t ↦ ((N : ℝ) / 2) * |t| * (1 + rem t + (1 / 2) * S1))
        (𝓝[≠] 0) (𝓝 0) := by
      have h2a : Tendsto (fun t ↦ ((N : ℝ) / 2) * |t|) (𝓝[≠] 0) (𝓝 0) := by
        simpa using h_abs_t.const_mul ((N : ℝ) / 2)
      have h2b : Tendsto (fun t ↦ 1 + rem t + (1 / 2) * S1) (𝓝[≠] 0)
          (𝓝 (1 + 0 + (1 / 2) * S1)) :=
        ((tendsto_const_nhds.add hrem_lim).add tendsto_const_nhds)
      simpa using h2a.mul h2b
    simpa using h1.add h2
  have h_err_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      C_rem * rem t + ((N : ℝ) / 2) * |t| * (1 + rem t + (1 / 2) * S1) < ε / 4 :=
    h_err_lim.eventually (gt_mem_nhds (by positivity))
  filter_upwards [nhdsWithin_le_nhds hs.1, self_mem_nhdsWithin, h_err_ev]
    with t ht_mem ht_ne ht_err
  obtain ⟨hQ_prob, hQP, hQ_bdd⟩ := mem_dominatedBoundedModel_iff.mp ht_mem
  have : IsProbabilityMeasure (P_path t) := hQ_prob
  let Q := P_path t
  let d : 𝒳 → ℝ := fun x ↦ (Q.rnDeriv P x).toReal
  let q : 𝒳 → ℝ := fun x ↦ √(d x)
  let r : 𝒳 → ℝ := fun x ↦ q x - 1 - (t / 2) * s x
  have hd_meas : Measurable d := (Measure.measurable_rnDeriv Q P).ennreal_toReal
  have hq_meas : Measurable q := Real.continuous_sqrt.measurable.comp hd_meas
  have hr_aesm : AEStronglyMeasurable r P :=
    ((hq_meas.aestronglyMeasurable.sub aestronglyMeasurable_const).sub
      ((Lp.memLp s).aestronglyMeasurable.const_mul (t / 2)))
  have hfd_int : Integrable (fun x ↦ d x * f x) P := by
    refine (hf_int.norm.const_mul 4).mono'
      (hd_meas.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards [hQ_bdd] with x hx
    have hd_nn : 0 ≤ d x := ENNReal.toReal_nonneg
    calc ‖d x * f x‖
        = d x * |f x| := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd_nn]
      _ ≤ 4 * ‖f x‖ := by
          rw [Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hf_int_Q : Integrable f Q := (integrable_toReal_rnDeriv_mul_iff hQP).mp hfd_int
  have h_lhs_eq : t⁻¹ * ((∫ x, f x ∂Q) - ∫ x, f x ∂P) - ∫ x, f x * s x ∂P =
      ∫ x, (t⁻¹ * (d x * f x - f x) - f x * s x) ∂P := by
    calc t⁻¹ * ((∫ x, f x ∂Q) - ∫ x, f x ∂P) - ∫ x, f x * s x ∂P
        = t⁻¹ * ((∫ x, d x * f x ∂P) - ∫ x, f x ∂P) - ∫ x, f x * s x ∂P := by
            rw [← integral_toReal_rnDeriv_mul hQP]
      _ = (∫ x, t⁻¹ * (d x * f x - f x) ∂P) - ∫ x, f x * s x ∂P := by
            rw [← integral_sub hfd_int hf_int, ← integral_const_mul]
      _ = ∫ x, (t⁻¹ * (d x * f x - f x) - f x * s x) ∂P :=
            (integral_sub ((hfd_int.sub hf_int).const_mul t⁻¹) hfs_int).symm
  have hr2_int : Integrable (fun x ↦ r x ^ 2) P := by
    have hdom_int : Integrable (fun x ↦ (18 : ℝ) + 2 * (t / 2) ^ 2 * s x ^ 2) P :=
      (integrable_const 18).add ((Lp.memLp s).integrable_sq.const_mul (2 * (t / 2) ^ 2))
    refine hdom_int.mono' (hr_aesm.pow 2) ?_
    filter_upwards [hQ_bdd] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hd_nn : 0 ≤ d x := ENNReal.toReal_nonneg
    have hq_nn : 0 ≤ q x := Real.sqrt_nonneg _
    have hq_le : q x ≤ 2 := by
      calc q x ≤ √(2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := Real.sqrt_sq (by norm_num)
    have hq1_le : |q x - 1| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hr_abs : |r x| ≤ 1 + (|t| / 2) * |s x| := by
      calc |r x| = |(q x - 1) - (t / 2) * s x| := rfl
        _ ≤ |q x - 1| + |(t / 2) * s x| := abs_sub _ _
        _ ≤ 1 + (|t| / 2) * |s x| := by
            gcongr
            rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hr_sq : r x ^ 2 ≤ (1 + (|t| / 2) * |s x|) ^ 2 := by
      rw [← sq_abs (r x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hr_abs 2
    have hsq_bound : (1 + (|t| / 2) * |s x|) ^ 2 ≤ 18 + 2 * (t / 2) ^ 2 * s x ^ 2 := by
      have h1 : (1 - (|t| / 2) * |s x|) ^ 2 ≥ 0 := sq_nonneg _
      have hs_sq : |s x| ^ 2 = s x ^ 2 := sq_abs _
      have ht_sq : |t| ^ 2 = t ^ 2 := sq_abs _
      nlinarith [hs_sq, ht_sq]
    exact hr_sq.trans hsq_bound
  have hr_int : Integrable (fun x ↦ |r x|) P := by
    have hdom_int : Integrable (fun x ↦ |t| * (1 + t⁻¹ ^ 2 * r x ^ 2)) P :=
      ((integrable_const 1).add (hr2_int.const_mul (t⁻¹ ^ 2))).const_mul |t|
    refine hdom_int.mono' hr_aesm.norm ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have h1 : |t⁻¹ * r x| ≤ 1 + (t⁻¹ * r x) ^ 2 := by
      nlinarith [sq_nonneg (|t⁻¹ * r x| - 1), sq_abs (t⁻¹ * r x)]
    calc |r x| = |t| * |t⁻¹ * r x| := by
          rw [← abs_mul, mul_inv_cancel_left₀ ht_ne]
      _ ≤ |t| * (1 + (t⁻¹ * r x) ^ 2) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |t| * (1 + t⁻¹ ^ 2 * r x ^ 2) := by ring
  have hq1_int : Integrable (fun x ↦ |q x - 1|) P := by
    have hdom_int : Integrable (fun x ↦ |r x| + (|t| / 2) * |s x|) P :=
      hr_int.add (hs1_int.const_mul (|t| / 2))
    refine hdom_int.mono' (hq_meas.aestronglyMeasurable.sub aestronglyMeasurable_const).norm ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    calc |q x - 1| = |r x + (t / 2) * s x| := by dsimp [r]; ring_nf
      _ ≤ |r x| + |(t / 2) * s x| := abs_add_le _ _
      _ = |r x| + (|t| / 2) * |s x| := by
          rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hrem_eq : rem t = ∫ x, t⁻¹ ^ 2 * r x ^ 2 ∂P := by
    dsimp [rem]
    rw [dqmRemainderSq_eq_integral_of_ac Measure.AbsolutelyContinuous.rfl hQP t s,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_self P] with x hxP
    change P.rnDeriv P x = 1 at hxP
    rw [hxP, ENNReal.toReal_one, Real.sqrt_one, mul_one]
  let D : 𝒳 → ℝ := fun x ↦
    δ * f x ^ 2 + C_rem * (t⁻¹ ^ 2 * r x ^ 2) +
      (1 / 2) * ((N : ℝ) * |q x - 1| + (φ x - min (φ x) (N : ℝ)))
  have hmin_int : Integrable (fun x ↦ min (φ x) (N : ℝ)) P := by
    refine hφ_int.mono'
      (hφ_int.aestronglyMeasurable.inf (aestronglyMeasurable_const (b := (N : ℝ)))) ?_
    filter_upwards with x
    have hmin_nn : 0 ≤ min (φ x) (N : ℝ) := le_min (abs_nonneg _) (Nat.cast_nonneg N)
    rw [Real.norm_of_nonneg hmin_nn]
    exact min_le_left _ _
  have hD_int : Integrable D P := by
    have h1 := hf2_int.const_mul δ
    have h2 := (hr2_int.const_mul (t⁻¹ ^ 2)).const_mul C_rem
    have h3 := hq1_int.const_mul (N : ℝ)
    have h4 := hφ_int.sub hmin_int
    exact (h1.add h2).add ((h3.add h4).const_mul (1 / 2))
  have ht0 : t ≠ 0 := ht_ne
  have h_pt_bound : ∀ᵐ x ∂P, ‖t⁻¹ * (d x * f x - f x) - f x * s x‖ ≤ D x := by
    filter_upwards [hQ_bdd] with x hx
    exact dom_pointwise_bound ht0 hδ ENNReal.toReal_nonneg hx rfl rfl
  have h_int_bound : |t⁻¹ * ((∫ x, f x ∂Q) - ∫ x, f x ∂P) - ∫ x, f x * s x ∂P| ≤
      ∫ x, D x ∂P := by
    rw [← Real.norm_eq_abs, h_lhs_eq]
    calc ‖∫ x, (t⁻¹ * (d x * f x - f x) - f x * s x) ∂P‖
        ≤ ∫ x, ‖t⁻¹ * (d x * f x - f x) - f x * s x‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ x, D x ∂P :=
          integral_mono_ae (((hfd_int.sub hf_int).const_mul t⁻¹).sub hfs_int).norm hD_int
            h_pt_bound
  have h_q1_int_le : ∫ x, |q x - 1| ∂P ≤ |t| * (1 + rem t + (1 / 2) * S1) := by
    have hr_int_le : ∫ x, |r x| ∂P ≤ |t| * (1 + rem t) := by
      have hdom_int : Integrable (fun x ↦ |t| * (1 + t⁻¹ ^ 2 * r x ^ 2)) P :=
        ((integrable_const 1).add (hr2_int.const_mul (t⁻¹ ^ 2))).const_mul |t|
      calc ∫ x, |r x| ∂P
          ≤ ∫ x, |t| * (1 + t⁻¹ ^ 2 * r x ^ 2) ∂P := by
              refine integral_mono hr_int hdom_int fun x ↦ ?_
              have h1 : |t⁻¹ * r x| ≤ 1 + (t⁻¹ * r x) ^ 2 := by
                nlinarith [sq_nonneg (|t⁻¹ * r x| - 1), sq_abs (t⁻¹ * r x)]
              calc |r x| = |t| * |t⁻¹ * r x| := by
                    rw [← abs_mul, mul_inv_cancel_left₀ ht0]
                _ ≤ |t| * (1 + (t⁻¹ * r x) ^ 2) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
                _ = |t| * (1 + t⁻¹ ^ 2 * r x ^ 2) := by ring
        _ = |t| * (1 + rem t) := by
            rw [integral_const_mul, integral_add (integrable_const 1) (hr2_int.const_mul _),
              integral_const, probReal_univ, smul_eq_mul, mul_one, ← hrem_eq]
    have h_tri_int : ∫ x, |q x - 1| ∂P ≤ ∫ x, (|r x| + (|t| / 2) * |s x|) ∂P := by
      refine integral_mono hq1_int (hr_int.add (hs1_int.const_mul (|t| / 2))) fun x ↦ ?_
      calc |q x - 1| = |r x + (t / 2) * s x| := by dsimp [r]; ring_nf
        _ ≤ |r x| + |(t / 2) * s x| := abs_add_le _ _
        _ = |r x| + (|t| / 2) * |s x| := by
            rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [integral_add hr_int (hs1_int.const_mul (|t| / 2)), integral_const_mul] at h_tri_int
    dsimp [S1] at h_tri_int ⊢
    linarith
  have hD_eval : ∫ x, D x ∂P =
      δ * F2 + C_rem * rem t +
        (1 / 2) * ((N : ℝ) * (∫ x, |q x - 1| ∂P) + ∫ x, (φ x - min (φ x) (N : ℝ)) ∂P) := by
    have h1 : Integrable (fun x ↦ δ * f x ^ 2) P := hf2_int.const_mul δ
    have h2 : Integrable (fun x ↦ C_rem * (t⁻¹ ^ 2 * r x ^ 2)) P :=
      (hr2_int.const_mul (t⁻¹ ^ 2)).const_mul C_rem
    have h3 : Integrable (fun x ↦ (N : ℝ) * |q x - 1|) P := hq1_int.const_mul (N : ℝ)
    have h4 : Integrable (fun x ↦ φ x - min (φ x) (N : ℝ)) P := hφ_int.sub hmin_int
    have h12 : Integrable (fun x ↦ δ * f x ^ 2 + C_rem * (t⁻¹ ^ 2 * r x ^ 2)) P := h1.add h2
    have h34 : Integrable (fun x ↦ (N : ℝ) * |q x - 1| + (φ x - min (φ x) (N : ℝ))) P :=
      h3.add h4
    have h34c : Integrable
        (fun x ↦ (1 / 2 : ℝ) * ((N : ℝ) * |q x - 1| + (φ x - min (φ x) (N : ℝ)))) P :=
      h34.const_mul (1 / 2)
    calc ∫ x, D x ∂P
        = (∫ x, (δ * f x ^ 2 + C_rem * (t⁻¹ ^ 2 * r x ^ 2)) ∂P) +
            ∫ x, (1 / 2 : ℝ) * ((N : ℝ) * |q x - 1| + (φ x - min (φ x) (N : ℝ))) ∂P :=
          integral_add h12 h34c
      _ = (δ * ∫ x, f x ^ 2 ∂P + C_rem * ∫ x, t⁻¹ ^ 2 * r x ^ 2 ∂P) +
            (1 / 2 : ℝ) * ((N : ℝ) * ∫ x, |q x - 1| ∂P +
              ∫ x, (φ x - min (φ x) (N : ℝ)) ∂P) := by
          congr 1
          · rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
          · rw [integral_const_mul, integral_add h3 h4, integral_const_mul]
      _ = δ * F2 + C_rem * rem t +
            (1 / 2) * ((N : ℝ) * (∫ x, |q x - 1| ∂P) + ∫ x, (φ x - min (φ x) (N : ℝ)) ∂P) := by
          rw [← hrem_eq]
  rw [Real.dist_eq]
  calc |t⁻¹ * ((∫ x, f x ∂Q) - ∫ x, f x ∂P) - ∫ x, f x * s x ∂P|
      ≤ ∫ x, D x ∂P := h_int_bound
    _ ≤ δ * F2 + C_rem * rem t +
        (1 / 2) * ((N : ℝ) * (|t| * (1 + rem t + (1 / 2) * S1)) +
          ∫ x, (φ x - min (φ x) (N : ℝ)) ∂P) := by
        rw [hD_eval]
        gcongr
    _ = δ * F2 + (C_rem * rem t + ((N : ℝ) / 2) * |t| * (1 + rem t + (1 / 2) * S1)) +
        (1 / 2) * ∫ x, (φ x - min (φ x) (N : ℝ)) ∂P := by ring
    _ < ε / 4 + ε / 4 + (1 / 2) * (ε / 2) := by
        gcongr
    _ < ε := by linarith

end DominatedDiffQuot

section DominatedEICs

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Canonical gradient on `dominatedBoundedModel P` of the mean functional
$Q \mapsto \mathbb{E}_Q[X]$ for any $X \in L^2(P)$. -/
theorem scalarCanonicalGradient_mean_dominated {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X : 𝒳 → ℝ} (hX : MemLp X 2 P) :
    scalarCanonicalGradient (dominatedBoundedModel P) (fun Q ↦ ∫ x, X x ∂Q) P =
      centerOp P (hX.toLp X) := by
  refine scalarCanonicalGradient_eq_of_tendsto ?_ ?_
  · rw [semiparametricTangentSpace_dominatedBoundedModel]
    exact centerOp_mem_zeroMeanL2 P _
  · intro P_path s hs
    exact tendsto_mean_diff_quot_dominated hX hs

/-- Canonical gradient on `dominatedBoundedModel P` of the squared mean
$Q \mapsto (\mathbb{E}_Q[X])^2$ for any $X \in L^2(P)$: $T(\mu_X^2) = 2 \mu_X (X - \mu_X)$. -/
theorem scalarCanonicalGradient_mean_sq_dominated {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X : 𝒳 → ℝ} (hX : MemLp X 2 P) :
    scalarCanonicalGradient (dominatedBoundedModel P) (fun Q ↦ (∫ x, X x ∂Q) ^ 2) P =
      (2 * ∫ x, X x ∂P) • centerOp P (hX.toLp X) := by
  refine scalarCanonicalGradient_eq_of_tendsto ?_ ?_
  · rw [semiparametricTangentSpace_dominatedBoundedModel]
    exact Submodule.smul_mem _ _ (centerOp_mem_zeroMeanL2 P _)
  · intro P_path s hs
    exact tendsto_diff_quot_sq (ψ := fun Q ↦ ∫ x, X x ∂Q)
      (tendsto_mean_diff_quot_dominated hX hs)

/-- Canonical gradient on `dominatedBoundedModel P` of the second moment
$Q \mapsto \mathbb{E}_Q[X^2]$ for any $X \in L^4(P)$: $T(P(X^2)) = X^2 - P(X^2)$. -/
theorem scalarCanonicalGradient_sq_mean_dominated {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X : 𝒳 → ℝ} (hX4 : MemLp X 4 P) :
    scalarCanonicalGradient (dominatedBoundedModel P) (fun Q ↦ ∫ x, X x ^ 2 ∂Q) P =
      centerOp P
        (((memLp_mul_two_of_four hX4 hX4).ae_eq
          (Eventually.of_forall fun x ↦ (sq (X x)).symm)).toLp (fun x ↦ X x ^ 2)) :=
  scalarCanonicalGradient_mean_dominated
    ((memLp_mul_two_of_four hX4 hX4).ae_eq (Eventually.of_forall fun x ↦ (sq (X x)).symm))

/-- Example ("Variance", `arxiv.tex:133-151`) on `dominatedBoundedModel P` for any $X \in L^4(P)$:
the canonical gradient of $Q \mapsto \mathrm{Var}_Q(X)$ equals
$(X^2 - P(X^2)) - 2\mu_X(X - \mu_X) = (X - \mu_X)^2 - \mathrm{Var}_P(X)$ a.e. -/
theorem scalarCanonicalGradient_var_dominated {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X : 𝒳 → ℝ} (hX4 : MemLp X 4 P) :
    scalarCanonicalGradient (dominatedBoundedModel P) (fun Q ↦ Var[X; Q]) P =
      centerOp P
        (((memLp_mul_two_of_four hX4 hX4).ae_eq
          (Eventually.of_forall fun x ↦ (sq (X x)).symm)).toLp (fun x ↦ X x ^ 2)) -
        (2 * ∫ x, X x ∂P) • centerOp P ((hX4.mono_exponent (by norm_num)).toLp X) ∧
    (scalarCanonicalGradient (dominatedBoundedModel P) (fun Q ↦ Var[X; Q]) P : 𝒳 → ℝ) =ᵐ[P]
      fun x ↦ (X x - ∫ y, X y ∂P) ^ 2 - Var[X; P] := by
  let hX_memLp : MemLp X 2 P := hX4.mono_exponent (by norm_num)
  let hX2_memLp : MemLp (fun x ↦ X x ^ 2) 2 P :=
    (memLp_mul_two_of_four hX4 hX4).ae_eq (Eventually.of_forall fun x ↦ (sq (X x)).symm)
  let g := centerOp P (hX2_memLp.toLp (fun x ↦ X x ^ 2)) -
    (2 * ∫ x, X x ∂P) • centerOp P (hX_memLp.toLp X)
  have hg_tan : g ∈ semiparametricTangentSpace (dominatedBoundedModel P) P := by
    rw [semiparametricTangentSpace_dominatedBoundedModel]
    exact (zeroMeanL2 P).sub_mem (centerOp_mem_zeroMeanL2 P _)
      ((zeroMeanL2 P).smul_mem _ (centerOp_mem_zeroMeanL2 P _))
  have hgrad : scalarCanonicalGradient (dominatedBoundedModel P) (fun Q ↦ Var[X; Q]) P = g := by
    refine scalarCanonicalGradient_eq_of_tendsto hg_tan fun P_path s hs ↦ ?_
    have h_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        t⁻¹ * (Var[X; P_path t] - Var[X; P]) =
          t⁻¹ * (((∫ x, X x ^ 2 ∂(P_path t)) - (∫ x, X x ∂(P_path t)) ^ 2) -
            ((∫ x, X x ^ 2 ∂P) - (∫ x, X x ∂P) ^ 2)) := by
      filter_upwards [nhdsWithin_le_nhds hs.1] with t ht_mem
      have : IsProbabilityMeasure (P_path t) := (mem_dominatedBoundedModel_iff.mp ht_mem).1
      have hXt : MemLp X 2 (P_path t) := memLp_two_of_dominatedBoundedModel hX_memLp ht_mem
      rw [variance_eq_sub hXt, variance_eq_sub hX_memLp]
      rfl
    have h_sub := tendsto_diff_quot_sub
      (ψ₁ := fun Q ↦ ∫ x, X x ^ 2 ∂Q) (ψ₂ := fun Q ↦ (∫ x, X x ∂Q) ^ 2)
      (tendsto_mean_diff_quot_dominated hX2_memLp hs)
      (tendsto_diff_quot_sq (ψ := fun Q ↦ ∫ x, X x ∂Q)
        (tendsto_mean_diff_quot_dominated hX_memLp hs))
    exact h_sub.congr' (h_ev.mono fun _ h ↦ h.symm)
  refine ⟨hgrad, ?_⟩
  rw [hgrad]
  have h1 := Lp.coeFn_sub (centerOp P (hX2_memLp.toLp (fun x ↦ X x ^ 2)))
    ((2 * ∫ x, X x ∂P) • centerOp P (hX_memLp.toLp X))
  have h2 := centerOp_ae_eq P (hX2_memLp.toLp (fun x ↦ X x ^ 2))
  have h3 := Lp.coeFn_smul (2 * ∫ x, X x ∂P) (centerOp P (hX_memLp.toLp X))
  have h4 := centerOp_ae_eq P (hX_memLp.toLp X)
  have h_int2 : expFunctional P (hX2_memLp.toLp (fun x ↦ X x ^ 2)) = ∫ y, X y ^ 2 ∂P := by
    rw [expFunctional_apply]
    exact integral_congr_ae hX2_memLp.coeFn_toLp
  have h_int1 : expFunctional P (hX_memLp.toLp X) = ∫ y, X y ∂P := by
    rw [expFunctional_apply]
    exact integral_congr_ae hX_memLp.coeFn_toLp
  have hvar : Var[X; P] = (∫ y, X y ^ 2 ∂P) - (∫ y, X y ∂P) ^ 2 := by
    rw [variance_eq_sub hX_memLp]
    rfl
  filter_upwards [h1, h2, h3, h4, hX2_memLp.coeFn_toLp, hX_memLp.coeFn_toLp]
    with x h1x h2x h3x h4x hX2x hXx
  rw [h1x, Pi.sub_apply, h2x, hX2x, h_int2, h3x, Pi.smul_apply, smul_eq_mul, h4x, hXx, h_int1,
    hvar]
  ring

/-- Canonical gradient on `dominatedBoundedModel P` of the product of expectations
$Q \mapsto \mathbb{E}_Q[X] \mathbb{E}_Q[Y]$ for any $X, Y \in L^2(P)$:
$T(PX \, PY) = (X - PX) PY + PX (Y - PY)$. -/
theorem scalarCanonicalGradient_mul_mean_dominated {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X Y : 𝒳 → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    scalarCanonicalGradient (dominatedBoundedModel P)
        (fun Q ↦ (∫ x, X x ∂Q) * (∫ x, Y x ∂Q)) P =
      (∫ x, Y x ∂P) • centerOp P (hX.toLp X) +
        (∫ x, X x ∂P) • centerOp P (hY.toLp Y) := by
  refine scalarCanonicalGradient_eq_of_tendsto ?_ ?_
  · rw [semiparametricTangentSpace_dominatedBoundedModel]
    exact (zeroMeanL2 P).add_mem
      ((zeroMeanL2 P).smul_mem _ (centerOp_mem_zeroMeanL2 P _))
      ((zeroMeanL2 P).smul_mem _ (centerOp_mem_zeroMeanL2 P _))
  · intro P_path s hs
    exact tendsto_diff_quot_mul
      (ψ₁ := fun Q ↦ ∫ x, X x ∂Q) (ψ₂ := fun Q ↦ ∫ x, Y x ∂Q)
      (tendsto_mean_diff_quot_dominated hX hs)
      (tendsto_mean_diff_quot_dominated hY hs)

/-- Corollary `cor:cov` (`arxiv.tex:228-236`) on `dominatedBoundedModel P` for any
$X, Y \in L^4(P)$: $T(\mathrm{Cov}_P(X, Y)) = (X - \mu_X)(Y - \mu_Y) - \mathrm{Cov}_P(X, Y)$. -/
theorem scalarCanonicalGradient_cov_dominated {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X Y : 𝒳 → ℝ} (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P) :
    scalarCanonicalGradient (dominatedBoundedModel P) (fun Q ↦ cov[X, Y; Q]) P =
      centerOp P ((memLp_mul_two_of_four hX4 hY4).toLp (fun x ↦ X x * Y x)) -
        ((∫ x, Y x ∂P) • centerOp P ((hX4.mono_exponent (by norm_num)).toLp X) +
          (∫ x, X x ∂P) • centerOp P ((hY4.mono_exponent (by norm_num)).toLp Y)) ∧
    (scalarCanonicalGradient (dominatedBoundedModel P) (fun Q ↦ cov[X, Y; Q]) P : 𝒳 → ℝ) =ᵐ[P]
      fun x ↦ (X x - ∫ y, X y ∂P) * (Y x - ∫ y, Y y ∂P) - cov[X, Y; P] := by
  let hX_memLp : MemLp X 2 P := hX4.mono_exponent (by norm_num)
  let hY_memLp : MemLp Y 2 P := hY4.mono_exponent (by norm_num)
  let hXY_memLp : MemLp (fun x ↦ X x * Y x) 2 P := memLp_mul_two_of_four hX4 hY4
  let g := centerOp P (hXY_memLp.toLp (fun x ↦ X x * Y x)) -
    ((∫ x, Y x ∂P) • centerOp P (hX_memLp.toLp X) +
      (∫ x, X x ∂P) • centerOp P (hY_memLp.toLp Y))
  have hg_tan : g ∈ semiparametricTangentSpace (dominatedBoundedModel P) P := by
    rw [semiparametricTangentSpace_dominatedBoundedModel]
    exact (zeroMeanL2 P).sub_mem (centerOp_mem_zeroMeanL2 P _)
      ((zeroMeanL2 P).add_mem ((zeroMeanL2 P).smul_mem _ (centerOp_mem_zeroMeanL2 P _))
        ((zeroMeanL2 P).smul_mem _ (centerOp_mem_zeroMeanL2 P _)))
  have hgrad : scalarCanonicalGradient (dominatedBoundedModel P) (fun Q ↦ cov[X, Y; Q]) P = g := by
    refine scalarCanonicalGradient_eq_of_tendsto hg_tan fun P_path s hs ↦ ?_
    have h_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        t⁻¹ * (cov[X, Y; P_path t] - cov[X, Y; P]) =
          t⁻¹ * (((∫ x, X x * Y x ∂(P_path t)) -
              (∫ x, X x ∂(P_path t)) * (∫ x, Y x ∂(P_path t))) -
            ((∫ x, X x * Y x ∂P) - (∫ x, X x ∂P) * (∫ x, Y x ∂P))) := by
      filter_upwards [nhdsWithin_le_nhds hs.1] with t ht_mem
      have : IsProbabilityMeasure (P_path t) := (mem_dominatedBoundedModel_iff.mp ht_mem).1
      have hXt : MemLp X 2 (P_path t) := memLp_two_of_dominatedBoundedModel hX_memLp ht_mem
      have hYt : MemLp Y 2 (P_path t) := memLp_two_of_dominatedBoundedModel hY_memLp ht_mem
      rw [covariance_eq_sub hXt hYt, covariance_eq_sub hX_memLp hY_memLp]
      rfl
    have h_sub := tendsto_diff_quot_sub
      (ψ₁ := fun Q ↦ ∫ x, X x * Y x ∂Q) (ψ₂ := fun Q ↦ (∫ x, X x ∂Q) * (∫ x, Y x ∂Q))
      (tendsto_mean_diff_quot_dominated hXY_memLp hs)
      (tendsto_diff_quot_mul (ψ₁ := fun Q ↦ ∫ x, X x ∂Q) (ψ₂ := fun Q ↦ ∫ x, Y x ∂Q)
        (tendsto_mean_diff_quot_dominated hX_memLp hs)
        (tendsto_mean_diff_quot_dominated hY_memLp hs))
    exact h_sub.congr' (h_ev.mono fun _ h ↦ h.symm)
  refine ⟨hgrad, ?_⟩
  rw [hgrad]
  have h1 := Lp.coeFn_sub (centerOp P (hXY_memLp.toLp (fun x ↦ X x * Y x)))
    ((∫ x, Y x ∂P) • centerOp P (hX_memLp.toLp X) +
      (∫ x, X x ∂P) • centerOp P (hY_memLp.toLp Y))
  have h2 := centerOp_ae_eq P (hXY_memLp.toLp (fun x ↦ X x * Y x))
  have h3 := Lp.coeFn_add ((∫ x, Y x ∂P) • centerOp P (hX_memLp.toLp X))
    ((∫ x, X x ∂P) • centerOp P (hY_memLp.toLp Y))
  have h4 := Lp.coeFn_smul (∫ x, Y x ∂P) (centerOp P (hX_memLp.toLp X))
  have h5 := Lp.coeFn_smul (∫ x, X x ∂P) (centerOp P (hY_memLp.toLp Y))
  have h6 := centerOp_ae_eq P (hX_memLp.toLp X)
  have h7 := centerOp_ae_eq P (hY_memLp.toLp Y)
  have h_intXY : expFunctional P (hXY_memLp.toLp (fun x ↦ X x * Y x)) = ∫ y, X y * Y y ∂P := by
    rw [expFunctional_apply]
    exact integral_congr_ae hXY_memLp.coeFn_toLp
  have h_intX : expFunctional P (hX_memLp.toLp X) = ∫ y, X y ∂P := by
    rw [expFunctional_apply]
    exact integral_congr_ae hX_memLp.coeFn_toLp
  have h_intY : expFunctional P (hY_memLp.toLp Y) = ∫ y, Y y ∂P := by
    rw [expFunctional_apply]
    exact integral_congr_ae hY_memLp.coeFn_toLp
  have hcov : cov[X, Y; P] = (∫ y, X y * Y y ∂P) - (∫ y, X y ∂P) * (∫ y, Y y ∂P) := by
    rw [covariance_eq_sub hX_memLp hY_memLp]
    rfl
  filter_upwards [h1, h2, h3, h4, h5, h6, h7, hXY_memLp.coeFn_toLp, hX_memLp.coeFn_toLp,
    hY_memLp.coeFn_toLp] with x h1x h2x h3x h4x h5x h6x h7x hXYx hXx hYx
  rw [h1x, Pi.sub_apply, h2x, hXYx, h_intXY, h3x, Pi.add_apply, h4x, h5x, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, h6x, h7x, hXx, hYx, h_intX, h_intY, hcov]
  ring

end DominatedEICs

end Papers.arxiv_2508_09102
