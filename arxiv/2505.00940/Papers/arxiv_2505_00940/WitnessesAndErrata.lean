module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Wang, Molei Liu, Jing Lei, Francis
   Bach, Zijian Guo, "StablePCA: Distributionally Robust Learning of Shared Representations from
   Multi-Source Data", arXiv:2505.00940 (v3), https://arxiv.org/abs/2505.00940. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00940.StepsizeAndEigenCounterexamples
public import Papers.arxiv_2505_00940.MirrorProxStablePCA

import PaperLib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Sub-Gaussian Counterexamples and Re-Exported Counterexample Witnesses (`arXiv:2505.00940v3`)

This module provides self-contained counterexamples on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers, proved under standard Lean axioms, for the sub-Gaussian scaling
discrepancies documented in `Papers/arxiv-2505.00940/README.md` (`## Formalization Notes`), and
re-exports `Papers/arxiv-2505.00940/StepsizeAndEigenCounterexamples.lean`:

1. **Sub-Gaussian normalization and omitted $\sigma$ scaling**:
   - `erratum_cond1_literal_scaling_counterexample` and
     `erratum_cond1_literal_scaling_psi2_counterexample` refute the existence of a universal
     constant $C > 0$ for the empirical covariance and Fantope concentration bounds when
     unit-sphere projections are normalized by $\|\Sigma^{(l)}\|_{\mathrm{op}}$ rather than
     $\|\Sigma^{(l)}\|_{\mathrm{op}}^{1/2}$ (both in sub-Gaussian MGF and Orlicz $\psi_2$ form).
   - `erratum_subgaussian_omitted_sigma_counterexample` refutes the existence of a
     $\sigma$-independent universal constant $C > 0$ in the finite-sample optimality bounds on
     genuine `SubgaussianSourceSamples` models.
2. **Step-size, von Neumann equality, and eigenvalue-collision counterexamples**: re-exported from
   `StepsizeAndEigenCounterexamples.lean` (`erratum_thm1_literal_stepsize_counterexample`,
   `erratum_vonNeumann_trace_eq_comm_counterexample`, and
   `erratum_eigenvalue_collision_differentiable_counterexample`).

## Main declarations

- `Papers.«arxiv-2505.00940».erratum_cond1_literal_scaling_counterexample`
- `Papers.«arxiv-2505.00940».erratum_cond1_literal_scaling_psi2_counterexample`
- `Papers.«arxiv-2505.00940».erratum_subgaussian_omitted_sigma_counterexample`

## Source correspondence

- `main.tex` and `Papers/arxiv-2505.00940/README.md`
  (`## Formalization Notes`):
  - Section 4.1, Condition 1 (`\label{cond: subgauss}`), Theorem 2 (`\label{thm: new conv}`),
    Section 4.2, Theorem 3 (`\label{thm: global conv rates alg}`), Appendix B.3–B.4, C.5
    (`\label{lemma: obj val diff}`, `\label{eq: element wise diff}`):
    `erratum_cond1_literal_scaling_counterexample`,
    `erratum_cond1_literal_scaling_psi2_counterexample`,
    `erratum_subgaussian_omitted_sigma_counterexample`.
-/

public section

namespace Papers.arxiv_2505_00940

open Filter Finset MeasureTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

/-! ### 1. Symmetric Three-Point Product Model and Sub-Gaussian Scaling Counterexamples -/

private def threePtVal (a : ℝ) : Fin 3 → ℝ | 0 => a | 1 => -a | 2 => 0

private def threePtWeights (p : ℝ) : Fin 3 → ℝ | 0 => p | 1 => p | 2 => 1 - 2 * p

private lemma isProbDist_threePtWeights {p : ℝ} (hp0 : 0 ≤ p) (hp1 : 2 * p ≤ 1) :
    ProbabilityTheory.IsProbDist (threePtWeights p) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun x ↦ by fin_cases x <;> dsimp [threePtWeights] <;> linarith,
    by rw [Fin.sum_univ_three]; dsimp [threePtWeights]; ring⟩

private noncomputable def threePtMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : 2 * p ≤ 1) :
    Measure (Fin 3) := (isProbDist_threePtWeights hp0 hp1).toPMF.toMeasure

private lemma threePtMeasure_real_singleton {p : ℝ} (hp0 : 0 ≤ p) (hp1 : 2 * p ≤ 1)
    (x : Fin 3) : (threePtMeasure hp0 hp1).real {x} = threePtWeights p x := by
  have hw_nn : 0 ≤ threePtWeights p x := (isProbDist_threePtWeights hp0 hp1).nonneg x
  rw [Measure.real, threePtMeasure, PMF.toMeasure_apply_singleton _ x (MeasurableSet.singleton x),
    ProbabilityTheory.IsProbDist.toPMF_apply, ENNReal.toReal_ofReal hw_nn]

private lemma integral_threePtMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : 2 * p ≤ 1) (f : Fin 3 → ℝ) :
    ∫ x, f x ∂(threePtMeasure hp0 hp1) = p * f 0 + p * f 1 + (1 - 2 * p) * f 2 := by
  let ν := threePtMeasure hp0 hp1
  have _ : IsProbabilityMeasure ν := PMF.toMeasure.isProbabilityMeasure _
  rw [MeasureTheory.integral_fintype (Integrable.of_finite), Fin.sum_univ_three]
  simp only [threePtMeasure_real_singleton hp0 hp1, threePtWeights, smul_eq_mul]

private noncomputable def threePtProdMeasure (L m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : 2 * p ≤ 1) :
    Measure ((Fin L × Fin m) → Fin 3) :=
  Measure.pi fun _ : Fin L × Fin m ↦ threePtMeasure hp0 hp1

private noncomputable def threePtSamples {L m d : ℕ} (j : Fin d) (a : ℝ)
    (l : Fin L) (i : Fin m) (ω : (Fin L × Fin m) → Fin 3) : Fin d → ℝ :=
  Pi.single j (threePtVal a (ω (l, i)))

private lemma integral_eval_threePtProdMeasure {L m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : 2 * p ≤ 1)
    (idx : Fin L × Fin m) (f : Fin 3 → ℝ) :
    ∫ ω, f (ω idx) ∂(threePtProdMeasure L m hp0 hp1) = p * f 0 + p * f 1 + (1 - 2 * p) * f 2 := by
  let ν := threePtMeasure hp0 hp1
  have _ : IsProbabilityMeasure ν := PMF.toMeasure.isProbabilityMeasure _
  have hmap := (MeasureTheory.measurePreserving_eval (fun _ : Fin L × Fin m ↦ ν) idx).map_eq
  rw [show ∫ ω, f (ω idx) ∂(threePtProdMeasure L m hp0 hp1) = ∫ z, f z ∂ν from by
    rw [threePtProdMeasure, ← hmap, integral_map (measurable_pi_apply idx).aemeasurable
      (Measurable.of_discrete).aestronglyMeasurable], integral_threePtMeasure hp0 hp1]

private lemma threePtSamples_properties {L m d : ℕ} (j : Fin d) {a p : ℝ}
    (ha : 0 ≤ a) (hp0 : 0 ≤ p) (hp1 : 2 * p ≤ 1) :
    let μ := threePtProdMeasure L m hp0 hp1
    let X : ∀ _l : Fin L, Fin m → ((Fin L × Fin m) → Fin 3) → Fin d → ℝ := threePtSamples j a
    let S : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (Pi.single j (2 * p * a ^ 2))
    IsProbabilityMeasure μ ∧ (∀ l : Fin L, ∀ i : Fin m, Measurable (X l i)) ∧
      (∀ l : Fin L, ProbabilityTheory.iIndepFun (X l) μ) ∧
      (∀ l : Fin L, ∀ i j₀ : Fin m, ProbabilityTheory.IdentDistrib (X l i) (X l j₀) μ μ) ∧
      (∀ l : Fin L, ∀ i : Fin m, ∀ r s : Fin d, ∫ ω, X l i ω r * X l i ω s ∂μ = S r s) ∧
      (∀ l : Fin L, ∀ i : Fin m, ∀ u : Fin d → ℝ, dotProduct u u = 1 →
        ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ dotProduct (X l i ω) u)
          (Real.toNNReal (a ^ 2)) μ) := by
  intro μ X S
  let ν := threePtMeasure hp0 hp1
  have _ : IsProbabilityMeasure ν := PMF.toMeasure.isProbabilityMeasure _
  have hprob : IsProbabilityMeasure μ := by dsimp [μ, threePtProdMeasure]; infer_instance
  have hmeas : ∀ l : Fin L, ∀ i : Fin m, Measurable (X l i) := fun l i ↦
    measurable_pi_iff.mpr fun r ↦ (Measurable.of_discrete
      (f := fun z : Fin 3 ↦ (Pi.single j (threePtVal a z) : Fin d → ℝ) r)).comp
      (measurable_pi_apply (l, i))
  have hindep : ∀ l : Fin L, ProbabilityTheory.iIndepFun (X l) μ := fun l ↦ by
    let g : (Fin L × Fin m) → Fin 3 → (Fin d → ℝ) := fun _ z ↦ Pi.single j (threePtVal a z)
    have hpi : ProbabilityTheory.iIndepFun (fun idx ω ↦ g idx (ω idx)) μ :=
      ProbabilityTheory.iIndepFun_pi fun _ ↦ (Measurable.of_discrete).aemeasurable
    have hinj : Function.Injective (fun i : Fin m ↦ (l, i)) := fun i₁ i₂ h ↦
      (Prod.mk.injEq l i₁ l i₂).mp h |>.2
    have hpre := ProbabilityTheory.iIndepFun.precomp hinj hpi; exact hpre
  have hident : ∀ l : Fin L, ∀ i j₀ : Fin m,
      ProbabilityTheory.IdentDistrib (X l i) (X l j₀) μ μ := fun l i j₀ ↦ by
    have hmp1 := MeasureTheory.measurePreserving_eval (fun _ : Fin L × Fin m ↦ ν) (l, i)
    have hmp2 := MeasureTheory.measurePreserving_eval (fun _ : Fin L × Fin m ↦ ν) (l, j₀)
    have heval : ProbabilityTheory.IdentDistrib (fun ω : (Fin L × Fin m) → Fin 3 ↦ ω (l, i))
        (fun ω : (Fin L × Fin m) → Fin 3 ↦ ω (l, j₀)) μ μ :=
      ⟨(measurable_pi_apply (l, i)).aemeasurable, (measurable_pi_apply (l, j₀)).aemeasurable,
        hmp1.map_eq.trans hmp2.map_eq.symm⟩
    exact heval.comp
      (Measurable.of_discrete (f := fun z : Fin 3 ↦ (Pi.single j (threePtVal a z) : Fin d → ℝ)))
  have hsec : ∀ l : Fin L, ∀ i : Fin m, ∀ r s : Fin d,
      ∫ ω, X l i ω r * X l i ω s ∂μ = S r s := fun l i r s ↦ by
    let φ : Fin 3 → ℝ := fun z ↦
      (Pi.single j (threePtVal a z) : Fin d → ℝ) r * (Pi.single j (threePtVal a z) : Fin d → ℝ) s
    change ∫ ω, φ (ω (l, i)) ∂μ = S r s
    rw [integral_eval_threePtProdMeasure hp0 hp1 (l, i) φ]
    by_cases hrj : r = j
    · subst hrj; by_cases hsj : s = r
      · subst hsj; simp only [φ, Pi.single_eq_same, threePtVal, S, Matrix.diagonal_apply_eq]; ring
      · simp [φ, Pi.single_eq_of_ne hsj, S, Matrix.diagonal_apply_ne _ (Ne.symm hsj)]
    · by_cases hrs : r = s
      · subst hrs; simp [φ, Pi.single_eq_of_ne hrj, S]
      · simp [φ, Pi.single_eq_of_ne hrj, S, Matrix.diagonal_apply_ne _ hrs]
  have hsg : ∀ l : Fin L, ∀ i : Fin m, ∀ u : Fin d → ℝ, dotProduct u u = 1 →
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ dotProduct (X l i ω) u)
        (Real.toNNReal (a ^ 2)) μ := fun l i u hu ↦ by
    have huj_sq : (u j) ^ 2 ≤ 1 := by
      calc (u j) ^ 2 = u j * u j := sq (u j)
        _ ≤ ∑ r : Fin d, u r * u r :=
          Finset.single_le_sum (fun r _ ↦ mul_self_nonneg (u r)) (Finset.mem_univ j)
        _ = dotProduct u u := rfl
        _ ≤ 1 := hu.le
    have huj_abs : |u j| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using huj_sq)
    let ψ : Fin 3 → ℝ := fun z ↦ threePtVal a z * u j
    have hdot_eq : ∀ ω, dotProduct (X l i ω) u = ψ (ω (l, i)) := fun ω ↦ by
      rw [dotProduct, Finset.sum_eq_single j]
      · simp [X, threePtSamples, ψ]
      · intro r _ hrj; simp [X, threePtSamples, Pi.single_eq_of_ne hrj]
      · simp
    have hmean0 : ∫ ω, dotProduct (X l i ω) u ∂μ = 0 := by
      simp_rw [hdot_eq]; rw [integral_eval_threePtProdMeasure hp0 hp1 (l, i) ψ]
      dsimp [ψ, threePtVal]; ring
    have hIcc : ∀ᵐ ω ∂μ, dotProduct (X l i ω) u ∈ Set.Icc (-a) a :=
      Filter.Eventually.of_forall fun ω ↦ by
        rw [hdot_eq ω, Set.mem_Icc, ← abs_le]; dsimp [ψ]; rw [abs_mul]
        have hval_le : |threePtVal a (ω (l, i))| ≤ a := by
          generalize ω (l, i) = z; fin_cases z <;> simp [threePtVal, abs_of_nonneg ha, ha]
        calc |threePtVal a (ω (l, i))| * |u j| ≤ a * 1 :=
          mul_le_mul hval_le huj_abs (abs_nonneg _) ha
          _ = a := mul_one a
    have haemeas : AEMeasurable (fun ω ↦ dotProduct (X l i ω) u) μ := by
      simp_rw [hdot_eq]
      exact ((Measurable.of_discrete (f := ψ)).comp (measurable_pi_apply (l, i))).aemeasurable
    have hhoeff := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (μ := μ) haemeas hIcc hmean0
    have hparam : ((‖a - -a‖₊ / 2) ^ 2 : ℝ≥0) = Real.toNNReal (a ^ 2) := by
      apply NNReal.eq
      rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, sub_neg_eq_add,
        ← two_mul, Real.norm_of_nonneg (by positivity), mul_div_cancel_left₀ a two_ne_zero,
        Real.coe_toNNReal _ (sq_nonneg a)]
    rwa [hparam] at hhoeff
  exact ⟨hprob, hmeas, hindep, hident, hsec, hsg⟩

private lemma hasSubgaussianMGF_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} {c₁ c₂ : ℝ≥0} (hZ : ProbabilityTheory.HasSubgaussianMGF Z c₁ μ)
    (hle : c₁ ≤ c₂) : ProbabilityTheory.HasSubgaussianMGF Z c₂ μ where
  integrable_exp_mul := hZ.integrable_exp_mul
  mgf_le t := (hZ.mgf_le t).trans <| Real.exp_le_exp.mpr <| by
    have hc : (c₁ : ℝ) ≤ (c₂ : ℝ) := hle
    gcongr

private lemma one_half_lt_one_sub_four_exp_neg_three :
    (1 / 2 : ℝ) < 1 - 2 * ((2 : ℝ) * Real.exp (-3)) := by
  have hexp1_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp3_gt : (8 : ℝ) < Real.exp 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      _ < (Real.exp 1) ^ (3 : ℕ) := pow_lt_pow_left₀ hexp1_gt (by norm_num) (by decide)
  have hexp_neg3 : Real.exp (-3) < 1 / 8 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hexp3_gt
  linarith

private lemma cond1_literal_scaling_witness {C : ℝ} (hC : 0 < C) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ∀ _l : Fin 2, Fin 9 → Ω → Fin 2 → ℝ)
      (Sigma : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (σ_lit : ℝ),
      0 ≤ σ_lit ∧
      (∀ l : Fin 2, (Sigma l).IsSymm) ∧
      (∀ l i, Measurable (X l i)) ∧
      (∀ l : Fin 2, ProbabilityTheory.iIndepFun (X l) μ) ∧
      (∀ l i j, ProbabilityTheory.IdentDistrib (X l i) (X l j) μ μ) ∧
      (∀ l i (a b : Fin 2), ∫ ω, X l i ω a * X l i ω b ∂μ = Sigma l a b) ∧
      (∀ l i (u : Fin 2 → ℝ), dotProduct u u = 1 →
        ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ dotProduct (X l i ω) u)
          (Real.toNNReal ((σ_lit * Matrix.spectralNorm (Sigma l)) ^ 2)) μ) ∧
      (∀ l i (u : Fin 2 → ℝ), dotProduct u u = 1 →
        MemSubgaussianPsi2 (fun ω ↦ dotProduct (X l i ω) u) μ ∧
        subgaussianPsi2Norm (fun ω ↦ dotProduct (X l i ω) u) μ ≤
          σ_lit * Matrix.spectralNorm (Sigma l)) ∧
      (∀ ω : Ω,
        C * σ_lit ^ 2 * maxSourceOpNorm Sigma *
            (Real.sqrt (((2 : ℝ) + 3) / (9 : ℝ)) + ((2 : ℝ) + 3) / (9 : ℝ)) <
          |Matrix.spectralNorm (empiricalSourceCov X ω 0) - Matrix.spectralNorm (Sigma 0)| ∧
        ∃ M ∈ fantope 2 1,
          C * σ_lit ^ 2 * maxSourceOpNorm Sigma * (1 : ℝ) *
              (Real.sqrt (((2 : ℝ) + 3) / (9 : ℝ)) + ((2 : ℝ) + 3) / (9 : ℝ)) <
            |traceInner (empiricalSourceCov X ω 0 - Sigma 0) M|) := by
  let rad : ℝ := Real.sqrt (((2 : ℝ) + 3) / (9 : ℝ)) + ((2 : ℝ) + 3) / (9 : ℝ)
  have hrad_pos : 0 < rad := by dsimp [rad]; positivity
  let c : ℝ := Real.sqrt (108 * C * rad + 1)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = 108 * C * rad + 1 := Real.sq_sqrt (by positivity)
  let a : ℝ := Real.sqrt 2 * c
  have ha_nn : 0 ≤ a := by dsimp [a]; positivity
  have hp0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hp1 : 2 * (1 / 4 : ℝ) ≤ 1 := by norm_num
  let Ω := (Fin 2 × Fin 9) → Fin 3
  let μ : Measure Ω := threePtProdMeasure 2 9 hp0 hp1
  let X : ∀ _l : Fin 2, Fin 9 → Ω → Fin 2 → ℝ := threePtSamples (0 : Fin 2) a
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (Pi.single (0 : Fin 2) (c ^ 2))
  let Sigma : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ S₀
  let σ_lit : ℝ := Real.sqrt 12 / c
  have hprops := threePtSamples_properties (L := 2) (m := 9) (d := 2) (0 : Fin 2) ha_nn hp0 hp1
  have h2pa2 : 2 * (1 / 4 : ℝ) * a ^ 2 = c ^ 2 := by
    dsimp [a]; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hprob : IsProbabilityMeasure μ := hprops.1
  have hop_S0 : Matrix.spectralNorm S₀ = c ^ 2 :=
    spectralNorm_diagonal_single_nonneg (0 : Fin 2) (sq_nonneg c)
  have hρ : maxSourceOpNorm Sigma = c ^ 2 := by
    rw [maxSourceOpNorm_def]; simp [Sigma, hop_S0]
  have hlit_norm : ∀ l : Fin 2, σ_lit * Matrix.spectralNorm (Sigma l) = Real.sqrt 12 * c :=
    fun _ ↦ by dsimp [Sigma, σ_lit]; rw [hop_S0]; field_simp [hc_pos.ne']
  have hpref : C * σ_lit ^ 2 * maxSourceOpNorm Sigma = 12 * C := by
    dsimp [σ_lit]; rw [hρ, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
    field_simp [hc_pos.ne']
  refine ⟨Ω, inferInstance, μ, hprob, X, Sigma, σ_lit, by dsimp [σ_lit]; positivity,
    fun _ ↦ Matrix.isSymm_diagonal _, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · intro l i r s
    have h1 := hprops.2.2.2.2.1 l i r s
    rwa [h2pa2] at h1
  · intro l i u hu
    refine hasSubgaussianMGF_mono (hprops.2.2.2.2.2 l i u hu) (Real.toNNReal_le_toNNReal ?_)
    rw [hlit_norm l]
    dsimp [a]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
    nlinarith [sq_nonneg c]
  · intro l i u hu
    have hmgf := hprops.2.2.2.2.2 l i u hu
    refine ⟨HasSubgaussianMGF.memSubgaussianPsi2 hmgf,
      (HasSubgaussianMGF.subgaussianPsi2Norm_le hmgf).trans_eq ?_⟩
    rw [hlit_norm l, Real.coe_toNNReal _ (sq_nonneg a)]
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      show 6 * (2 * c ^ 2) = 12 * c ^ 2 by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq hc_pos.le]
  · intro ω
    let m : ℕ := (Finset.univ.filter (fun i : Fin 9 ↦ ω (0, i) ≠ 2)).card
    have ha2 : a ^ 2 = 2 * c ^ 2 := by
      dsimp [a]; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq_term : ∀ i : Fin 9, (threePtVal a (ω (0, i))) ^ 2 =
        if ω (0, i) ≠ 2 then 2 * c ^ 2 else 0 := fun i ↦ by
      generalize ω (0, i) = z; fin_cases z <;> simp [threePtVal, ha2]
    have hsum_sq : ∑ i : Fin 9, (threePtVal a (ω (0, i))) ^ 2 = (m : ℝ) * (2 * c ^ 2) := by
      simp_rw [hsq_term, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
    have hemp_eq : empiricalSourceCov X ω 0 =
        Matrix.diagonal (Pi.single (0 : Fin 2) ((9 : ℝ)⁻¹ * ((m : ℝ) * (2 * c ^ 2)))) := by
      ext r s; rw [empiricalSourceCov_apply]
      by_cases hr0 : r = 0
      · subst hr0; by_cases hs0 : s = 0
        · subst hs0
          simp only [X, threePtSamples, Pi.single_eq_same, ← sq, hsum_sq, Matrix.diagonal_apply_eq]
          norm_num
        · simp [X, threePtSamples, Pi.single_eq_of_ne hs0, Matrix.diagonal_apply_ne _ (Ne.symm hs0)]
      · by_cases hrs : r = s
        · subst hrs; simp [X, threePtSamples, Pi.single_eq_of_ne hr0]
        · simp [X, threePtSamples, Pi.single_eq_of_ne hr0, Matrix.diagonal_apply_ne _ hrs]
    have hodd_gap : (1 : ℝ) ≤ |2 * (m : ℝ) - 9| := by
      by_cases hm4 : m ≤ 4
      · have hm_le : (m : ℝ) ≤ 4 := by exact_mod_cast hm4
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hm_ge : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 5 ≤ m)
        rw [abs_of_nonneg (by linarith)]; linarith
    have hdiff_ge : c ^ 2 / 9 ≤ |(9 : ℝ)⁻¹ * ((m : ℝ) * (2 * c ^ 2)) - c ^ 2| := by
      rw [show (9 : ℝ)⁻¹ * ((m : ℝ) * (2 * c ^ 2)) - c ^ 2 = (c ^ 2 / 9) * (2 * (m : ℝ) - 9) by
        ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c ^ 2 / 9)]
      exact le_mul_of_one_le_right (by positivity) hodd_gap
    have hstrict : 12 * C * rad < c ^ 2 / 9 := by linarith [hc_sq]
    have hop_emp : Matrix.spectralNorm (empiricalSourceCov X ω 0) =
        (9 : ℝ)⁻¹ * ((m : ℝ) * (2 * c ^ 2)) := by
      rw [hemp_eq]; exact spectralNorm_diagonal_single_nonneg (0 : Fin 2) (by positivity)
    have htr_diff : traceInner (empiricalSourceCov X ω 0 - Sigma 0) (topKDiag 2 1) =
        (9 : ℝ)⁻¹ * ((m : ℝ) * (2 * c ^ 2)) - c ^ 2 := by
      rw [traceInner_sub_left, hemp_eq, traceInner_diagonal_single_left]
      dsimp [Sigma, S₀]; rw [traceInner_diagonal_single_left]; simp [topKDiag_def]
    refine ⟨?_, topKDiag 2 1, topKDiag_mem_fantope (by decide), ?_⟩
    · rw [hpref, hop_emp]; dsimp [Sigma]; rw [hop_S0]; exact hstrict.trans_le hdiff_ge
    · rw [hpref, mul_one, htr_diff]; exact hstrict.trans_le hdiff_ge

/-- **Counterexample to the literal $\|\Sigma^{(l)}\|_{\mathrm{op}}$-denominator normalization**:
when unit-sphere projections $\langle X_i^{(l)}, u \rangle$ are normalized by
$\|\Sigma^{(l)}\|_{\mathrm{op}}$ rather than $\|\Sigma^{(l)}\|_{\mathrm{op}}^{1/2}$ (so the
unit-projection sub-Gaussian variance proxy is $(\sigma_{\mathrm{lit}}
\|\Sigma^{(l)}\|_{\mathrm{op}})^2$), no universal constant $C > 0$ satisfies either the empirical
operator-norm concentration bound or the Fantope uniform concentration bound across i.i.d.
mean-zero source feature distributions. -/
theorem erratum_cond1_literal_scaling_counterexample :
    (¬ ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (L d : ℕ) (n : Fin L → ℕ) (n_min : ℕ)
        (X : ∀ l : Fin L, Fin (n l) → Ω → Fin d → ℝ)
        (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (σ_lit : ℝ),
        0 ≤ σ_lit → (∀ l : Fin L, (Sigma l).IsSymm) → (∀ l i, Measurable (X l i)) →
        (∀ l : Fin L, ProbabilityTheory.iIndepFun (X l) μ) →
        (∀ l i j, ProbabilityTheory.IdentDistrib (X l i) (X l j) μ μ) →
        (∀ l i (a b : Fin d), ∫ ω, X l i ω a * X l i ω b ∂μ = Sigma l a b) →
        (∀ l i (u : Fin d → ℝ), dotProduct u u = 1 →
          ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ dotProduct (X l i ω) u)
            (Real.toNNReal ((σ_lit * Matrix.spectralNorm (Sigma l)) ^ 2)) μ) →
        1 < L → d ≤ n_min → (∀ l : Fin L, n_min ≤ n l) →
        ∀ (t : ℝ), t ∈ Set.Icc 0 ((n_min : ℝ) - (d : ℝ)) →
          1 - 2 * (L : ℝ) * Real.exp (-t) ≤
            μ.real {ω | ∀ l : Fin L,
              |Matrix.spectralNorm (empiricalSourceCov X ω l) - Matrix.spectralNorm (Sigma l)| ≤
                C * σ_lit ^ 2 * maxSourceOpNorm Sigma *
                  (Real.sqrt (((d : ℝ) + t) / (n_min : ℝ)) + ((d : ℝ) + t) / (n_min : ℝ))}) ∧
    (¬ ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (L d k : ℕ) (n : Fin L → ℕ) (n_min : ℕ)
        (X : ∀ l : Fin L, Fin (n l) → Ω → Fin d → ℝ)
        (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (σ_lit : ℝ),
        0 ≤ σ_lit → (∀ l : Fin L, (Sigma l).IsSymm) → (∀ l i, Measurable (X l i)) →
        (∀ l : Fin L, ProbabilityTheory.iIndepFun (X l) μ) →
        (∀ l i j, ProbabilityTheory.IdentDistrib (X l i) (X l j) μ μ) →
        (∀ l i (a b : Fin d), ∫ ω, X l i ω a * X l i ω b ∂μ = Sigma l a b) →
        (∀ l i (u : Fin d → ℝ), dotProduct u u = 1 →
          ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ dotProduct (X l i ω) u)
            (Real.toNNReal ((σ_lit * Matrix.spectralNorm (Sigma l)) ^ 2)) μ) →
        1 < L → 0 < k → k < d → d ≤ n_min → (∀ l : Fin L, n_min ≤ n l) →
        ∀ (t : ℝ), t ∈ Set.Icc 0 ((n_min : ℝ) - (d : ℝ)) →
          1 - 2 * (L : ℝ) * Real.exp (-t) ≤
            μ.real {ω | ∀ l : Fin L, ∀ M ∈ fantope d k,
              |traceInner (empiricalSourceCov X ω l - Sigma l) M| ≤
                C * σ_lit ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) *
                  (Real.sqrt (((d : ℝ) + t) / (n_min : ℝ)) + ((d : ℝ) + t) / (n_min : ℝ))}) := by
  have hprob_pos : 0 < 1 - 2 * (2 : ℝ) * Real.exp (-3) := by
    linarith [one_half_lt_one_sub_four_exp_neg_three]
  constructor
  · rintro ⟨C, hC, hall⟩
    obtain ⟨Ω, _, μ, _, X, Sigma, σ_lit, hσ, hsymm, hmeas, hindep, hident, hsec, hsg, _, hbad⟩ :=
      cond1_literal_scaling_witness hC
    have hle := hall Ω μ 2 2 (fun _ ↦ 9) 9 X Sigma σ_lit hσ hsymm hmeas hindep hident hsec hsg
      (by decide) (by decide) (fun _ ↦ le_rfl) 3 (by norm_num)
    push_cast at hle
    have hle0 : 1 - 2 * (2 : ℝ) * Real.exp (-3) ≤ 0 := calc
      1 - 2 * (2 : ℝ) * Real.exp (-3) ≤ _ := hle
      _ ≤ μ.real (∅ : Set Ω) := measureReal_mono fun ω h ↦ by exfalso; linarith [(hbad ω).1, h 0]
      _ = 0 := measureReal_empty
    linarith
  · rintro ⟨C, hC, hall⟩
    obtain ⟨Ω, _, μ, _, X, Sigma, σ_lit, hσ, hsymm, hmeas, hindep, hident, hsec, hsg, _, hbad⟩ :=
      cond1_literal_scaling_witness hC
    have hle := hall Ω μ 2 2 1 (fun _ ↦ 9) 9 X Sigma σ_lit hσ hsymm hmeas hindep hident hsec hsg
      (by decide) (by decide) (by decide) (by decide) (fun _ ↦ le_rfl) 3 (by norm_num)
    push_cast at hle
    have hle0 : 1 - 2 * (2 : ℝ) * Real.exp (-3) ≤ 0 := calc
      1 - 2 * (2 : ℝ) * Real.exp (-3) ≤ _ := hle
      _ ≤ μ.real (∅ : Set Ω) := measureReal_mono fun ω h ↦ by
        exfalso; obtain ⟨M, hM, hgt⟩ := (hbad ω).2; linarith [h 0 M hM, hgt]
      _ = 0 := measureReal_empty
    linarith

/-- **Orlicz $\psi_2$ form of the literal $\|\Sigma^{(l)}\|_{\mathrm{op}}$-denominator
counterexample**: when the sub-Gaussian projection normalization (`\label{cond: subgauss}`) is
stated directly with `MemSubgaussianPsi2` and
`subgaussianPsi2Norm (·) μ ≤ σ_lit * Matrix.spectralNorm (Sigma l)`, no universal constant
$C > 0$ satisfies either the empirical operator-norm concentration bound or the Fantope uniform
concentration bound. -/
theorem erratum_cond1_literal_scaling_psi2_counterexample :
    (¬ ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (L d : ℕ) (n : Fin L → ℕ) (n_min : ℕ)
        (X : ∀ l : Fin L, Fin (n l) → Ω → Fin d → ℝ)
        (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (σ_lit : ℝ),
        0 ≤ σ_lit → (∀ l : Fin L, (Sigma l).IsSymm) → (∀ l i, Measurable (X l i)) →
        (∀ l : Fin L, ProbabilityTheory.iIndepFun (X l) μ) →
        (∀ l i j, ProbabilityTheory.IdentDistrib (X l i) (X l j) μ μ) →
        (∀ l i (a b : Fin d), ∫ ω, X l i ω a * X l i ω b ∂μ = Sigma l a b) →
        (∀ l i (u : Fin d → ℝ), dotProduct u u = 1 →
          MemSubgaussianPsi2 (fun ω ↦ dotProduct (X l i ω) u) μ ∧
          subgaussianPsi2Norm (fun ω ↦ dotProduct (X l i ω) u) μ ≤
            σ_lit * Matrix.spectralNorm (Sigma l)) →
        1 < L → d ≤ n_min → (∀ l : Fin L, n_min ≤ n l) →
        ∀ (t : ℝ), t ∈ Set.Icc 0 ((n_min : ℝ) - (d : ℝ)) →
          1 - 2 * (L : ℝ) * Real.exp (-t) ≤
            μ.real {ω | ∀ l : Fin L,
              |Matrix.spectralNorm (empiricalSourceCov X ω l) - Matrix.spectralNorm (Sigma l)| ≤
                C * σ_lit ^ 2 * maxSourceOpNorm Sigma *
                  (Real.sqrt (((d : ℝ) + t) / (n_min : ℝ)) + ((d : ℝ) + t) / (n_min : ℝ))}) ∧
    (¬ ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (L d k : ℕ) (n : Fin L → ℕ) (n_min : ℕ)
        (X : ∀ l : Fin L, Fin (n l) → Ω → Fin d → ℝ)
        (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (σ_lit : ℝ),
        0 ≤ σ_lit → (∀ l : Fin L, (Sigma l).IsSymm) → (∀ l i, Measurable (X l i)) →
        (∀ l : Fin L, ProbabilityTheory.iIndepFun (X l) μ) →
        (∀ l i j, ProbabilityTheory.IdentDistrib (X l i) (X l j) μ μ) →
        (∀ l i (a b : Fin d), ∫ ω, X l i ω a * X l i ω b ∂μ = Sigma l a b) →
        (∀ l i (u : Fin d → ℝ), dotProduct u u = 1 →
          MemSubgaussianPsi2 (fun ω ↦ dotProduct (X l i ω) u) μ ∧
          subgaussianPsi2Norm (fun ω ↦ dotProduct (X l i ω) u) μ ≤
            σ_lit * Matrix.spectralNorm (Sigma l)) →
        1 < L → 0 < k → k < d → d ≤ n_min → (∀ l : Fin L, n_min ≤ n l) →
        ∀ (t : ℝ), t ∈ Set.Icc 0 ((n_min : ℝ) - (d : ℝ)) →
          1 - 2 * (L : ℝ) * Real.exp (-t) ≤
            μ.real {ω | ∀ l : Fin L, ∀ M ∈ fantope d k,
              |traceInner (empiricalSourceCov X ω l - Sigma l) M| ≤
                C * σ_lit ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) *
                  (Real.sqrt (((d : ℝ) + t) / (n_min : ℝ)) + ((d : ℝ) + t) / (n_min : ℝ))}) := by
  have hprob_pos : 0 < 1 - 2 * (2 : ℝ) * Real.exp (-3) := by
    linarith [one_half_lt_one_sub_four_exp_neg_three]
  constructor
  · rintro ⟨C, hC, hall⟩
    obtain ⟨Ω, _, μ, _, X, Sigma, σ_lit, hσ, hsymm, hmeas, hindep, hident, hsec, _, hpsi, hbad⟩ :=
      cond1_literal_scaling_witness hC
    have hle := hall Ω μ 2 2 (fun _ ↦ 9) 9 X Sigma σ_lit hσ hsymm hmeas hindep hident hsec hpsi
      (by decide) (by decide) (fun _ ↦ le_rfl) 3 (by norm_num)
    push_cast at hle
    have hle0 : 1 - 2 * (2 : ℝ) * Real.exp (-3) ≤ 0 := calc
      1 - 2 * (2 : ℝ) * Real.exp (-3) ≤ _ := hle
      _ ≤ μ.real (∅ : Set Ω) := measureReal_mono fun ω h ↦ by exfalso; linarith [(hbad ω).1, h 0]
      _ = 0 := measureReal_empty
    linarith
  · rintro ⟨C, hC, hall⟩
    obtain ⟨Ω, _, μ, _, X, Sigma, σ_lit, hσ, hsymm, hmeas, hindep, hident, hsec, _, hpsi, hbad⟩ :=
      cond1_literal_scaling_witness hC
    have hle := hall Ω μ 2 2 1 (fun _ ↦ 9) 9 X Sigma σ_lit hσ hsymm hmeas hindep hident hsec hpsi
      (by decide) (by decide) (by decide) (by decide) (fun _ ↦ le_rfl) 3 (by norm_num)
    push_cast at hle
    have hle0 : 1 - 2 * (2 : ℝ) * Real.exp (-3) ≤ 0 := calc
      1 - 2 * (2 : ℝ) * Real.exp (-3) ≤ _ := hle
      _ ≤ μ.real (∅ : Set Ω) := measureReal_mono fun ω h ↦ by
        exfalso; obtain ⟨M, hM, hgt⟩ := (hbad ω).2; linarith [h 0 M hM, hgt]
      _ = 0 := measureReal_empty
    linarith

private lemma one_sub_mul_le_pow_le_one {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)
    have hprod : 0 ≤ (m : ℝ) * x ^ 2 := by positivity
    rw [pow_succ]; push_cast; nlinarith

private def radSign : Bool → ℝ
  | true => 1
  | false => -1

private noncomputable def uniformBoolMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

private lemma isProbabilityMeasure_uniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure := by
  refine ⟨?_⟩
  simp only [uniformBoolMeasure, smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integral_uniformBoolMeasure (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂uniformBoolMeasure = (1 / 2 : ℝ) * (f true + f false) := by
  have _ : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  have hreal : ∀ b : Bool, uniformBoolMeasure.real {b} = 1 / 2 := fun b ↦ by
    cases b <;>
      simp [Measure.real, uniformBoolMeasure, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [MeasureTheory.integral_fintype (Integrable.of_finite), Fintype.sum_bool]
  simp only [hreal, smul_eq_mul]
  ring

private noncomputable def twoCoordUnitMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : 2 * p ≤ 1) :
    Measure (Fin 3 × Bool) :=
  (threePtMeasure hp0 hp1).prod uniformBoolMeasure

private lemma isProbabilityMeasure_twoCoordUnitMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : 2 * p ≤ 1) :
    IsProbabilityMeasure (twoCoordUnitMeasure hp0 hp1) := by
  have _ : IsProbabilityMeasure (threePtMeasure hp0 hp1) := PMF.toMeasure.isProbabilityMeasure _
  have _ : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  dsimp [twoCoordUnitMeasure]
  infer_instance

private noncomputable def twoCoordProdMeasure (L m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : 2 * p ≤ 1) :
    Measure ((Fin L × Fin m) → (Fin 3 × Bool)) :=
  Measure.pi fun _ : Fin L × Fin m ↦ twoCoordUnitMeasure hp0 hp1

private noncomputable def twoCoordSamples {L m : ℕ} (a : ℝ)
    (l : Fin L) (i : Fin m) (ω : (Fin L × Fin m) → (Fin 3 × Bool)) : Fin 2 → ℝ :=
  ![threePtVal a (ω (l, i)).1, radSign (ω (l, i)).2]

private lemma integral_eval_twoCoordProdMeasure {L m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : 2 * p ≤ 1)
    (idx : Fin L × Fin m) (f : Fin 3 × Bool → ℝ) :
    ∫ ω, f (ω idx) ∂(twoCoordProdMeasure L m hp0 hp1) =
      ∫ z, f z ∂(twoCoordUnitMeasure hp0 hp1) := by
  let ν := twoCoordUnitMeasure hp0 hp1
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_twoCoordUnitMeasure hp0 hp1
  have hmap : Measure.map (Function.eval idx) (twoCoordProdMeasure L m hp0 hp1) =
      twoCoordUnitMeasure hp0 hp1 :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin L × Fin m ↦ ν) idx).map_eq
  rw [← hmap, integral_map (measurable_pi_apply idx).aemeasurable
    (Measurable.of_discrete).aestronglyMeasurable]

private lemma twoCoordSamples_properties {L m : ℕ} {a p : ℝ}
    (ha : 0 ≤ a) (ha1 : 1 ≤ a ^ 2) (hp0 : 0 ≤ p) (hp1 : 2 * p ≤ 1)
    (h2pa2 : 2 * p * a ^ 2 = 2) :
    let μ := twoCoordProdMeasure L m hp0 hp1
    let X : ∀ _l : Fin L, Fin m → ((Fin L × Fin m) → (Fin 3 × Bool)) → Fin 2 → ℝ :=
      twoCoordSamples a
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    IsProbabilityMeasure μ ∧ (∀ l : Fin L, ∀ i : Fin m, Measurable (X l i)) ∧
      (∀ l : Fin L, ProbabilityTheory.iIndepFun (X l) μ) ∧
      (∀ l : Fin L, ∀ i j₀ : Fin m, ProbabilityTheory.IdentDistrib (X l i) (X l j₀) μ μ) ∧
      (∀ l : Fin L, ∀ i : Fin m, ∀ r s : Fin 2, ∫ ω, X l i ω r * X l i ω s ∂μ = S r s) ∧
      (∀ l : Fin L, ∀ i : Fin m, ∀ u : Fin 2 → ℝ, dotProduct u u = 1 →
        ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ dotProduct (X l i ω) u)
          (Real.toNNReal (a ^ 2)) μ) := by
  intro μ X S
  let ν₁ := threePtMeasure hp0 hp1
  let ν₂ := uniformBoolMeasure
  let ν := twoCoordUnitMeasure hp0 hp1
  have _ : IsProbabilityMeasure ν₁ := PMF.toMeasure.isProbabilityMeasure _
  have _ : IsProbabilityMeasure ν₂ := isProbabilityMeasure_uniformBoolMeasure
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_twoCoordUnitMeasure hp0 hp1
  have hprob : IsProbabilityMeasure μ := by dsimp [μ, twoCoordProdMeasure]; infer_instance
  have hmeas : ∀ l : Fin L, ∀ i : Fin m, Measurable (X l i) := fun l i ↦
    measurable_pi_iff.mpr fun r ↦ (Measurable.of_discrete
      (f := fun z : Fin 3 × Bool ↦ (![threePtVal a z.1, radSign z.2] : Fin 2 → ℝ) r)).comp
      (measurable_pi_apply (l, i))
  have hindep : ∀ l : Fin L, ProbabilityTheory.iIndepFun (X l) μ := fun l ↦ by
    let g : (Fin L × Fin m) → (Fin 3 × Bool) → (Fin 2 → ℝ) :=
      fun _ z ↦ ![threePtVal a z.1, radSign z.2]
    have hpi : ProbabilityTheory.iIndepFun (fun idx ω ↦ g idx (ω idx)) μ :=
      ProbabilityTheory.iIndepFun_pi fun _ ↦ (Measurable.of_discrete).aemeasurable
    have hinj : Function.Injective (fun i : Fin m ↦ (l, i)) := fun i₁ i₂ h ↦
      (Prod.mk.injEq l i₁ l i₂).mp h |>.2
    have hpre := ProbabilityTheory.iIndepFun.precomp hinj hpi
    exact hpre
  have hident : ∀ l : Fin L, ∀ i j₀ : Fin m,
      ProbabilityTheory.IdentDistrib (X l i) (X l j₀) μ μ := fun l i j₀ ↦ by
    have hmp1 := MeasureTheory.measurePreserving_eval (fun _ : Fin L × Fin m ↦ ν) (l, i)
    have hmp2 := MeasureTheory.measurePreserving_eval (fun _ : Fin L × Fin m ↦ ν) (l, j₀)
    have heval : ProbabilityTheory.IdentDistrib
        (fun ω : (Fin L × Fin m) → (Fin 3 × Bool) ↦ ω (l, i))
        (fun ω : (Fin L × Fin m) → (Fin 3 × Bool) ↦ ω (l, j₀)) μ μ :=
      ⟨(measurable_pi_apply (l, i)).aemeasurable, (measurable_pi_apply (l, j₀)).aemeasurable,
        hmp1.map_eq.trans hmp2.map_eq.symm⟩
    exact heval.comp
      (Measurable.of_discrete (f := fun z : Fin 3 × Bool ↦ ![threePtVal a z.1, radSign z.2]))
  have hsec : ∀ l : Fin L, ∀ i : Fin m, ∀ r s : Fin 2,
      ∫ ω, X l i ω r * X l i ω s ∂μ = S r s := fun l i r s ↦ by
    let φ : Fin 3 × Bool → ℝ := fun z ↦
      (![threePtVal a z.1, radSign z.2] : Fin 2 → ℝ) r *
        (![threePtVal a z.1, radSign z.2] : Fin 2 → ℝ) s
    change ∫ ω, φ (ω (l, i)) ∂μ = S r s
    rw [integral_eval_twoCoordProdMeasure hp0 hp1 (l, i) φ]
    fin_cases r <;> fin_cases s
    · have hprod := MeasureTheory.integral_prod_mul (μ := ν₁) (ν := ν₂)
        (fun z₁ : Fin 3 ↦ (threePtVal a z₁) ^ 2) (fun _ : Bool ↦ (1 : ℝ))
      have heq : ∫ z : Fin 3 × Bool, φ z ∂ν =
          (∫ z₁ : Fin 3, (threePtVal a z₁) ^ 2 ∂ν₁) * ∫ _ : Bool, (1 : ℝ) ∂ν₂ := by
        dsimp [ν, twoCoordUnitMeasure]
        simpa [φ, sq] using hprod
      rw [heq, integral_const, probReal_univ, smul_eq_mul, mul_one, mul_one,
        integral_threePtMeasure hp0 hp1]
      simp [threePtVal, S]
      linarith
    · have hprod := MeasureTheory.integral_prod_mul (μ := ν₁) (ν := ν₂)
        (threePtVal a) radSign
      have heq : ∫ z : Fin 3 × Bool, φ z ∂ν =
          (∫ z₁ : Fin 3, threePtVal a z₁ ∂ν₁) * ∫ z₂ : Bool, radSign z₂ ∂ν₂ := by
        dsimp [ν, twoCoordUnitMeasure]
        simpa [φ] using hprod
      rw [heq, integral_threePtMeasure hp0 hp1, integral_uniformBoolMeasure]
      simp [threePtVal, radSign, S]
    · have hprod := MeasureTheory.integral_prod_mul (μ := ν₁) (ν := ν₂)
        (threePtVal a) radSign
      have heq : ∫ z : Fin 3 × Bool, φ z ∂ν =
          (∫ z₁ : Fin 3, threePtVal a z₁ ∂ν₁) * ∫ z₂ : Bool, radSign z₂ ∂ν₂ := by
        dsimp [ν, twoCoordUnitMeasure]
        simpa [φ, mul_comm] using hprod
      rw [heq, integral_threePtMeasure hp0 hp1, integral_uniformBoolMeasure]
      simp [threePtVal, radSign, S]
    · have hconst : (fun z : Fin 3 × Bool ↦ φ z) = fun _ ↦ (1 : ℝ) := by
        ext z
        dsimp [φ]
        cases z.2 <;> norm_num [radSign]
      rw [hconst, integral_const, probReal_univ, smul_eq_mul, mul_one]
      simp [S]
  have hsg : ∀ l : Fin L, ∀ i : Fin m, ∀ u : Fin 2 → ℝ, dotProduct u u = 1 →
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ dotProduct (X l i ω) u)
        (Real.toNNReal (a ^ 2)) μ := fun l i u hu ↦ by
    have hmean1 : ∫ z₁ : Fin 3, threePtVal a z₁ ∂ν₁ = 0 := by
      rw [integral_threePtMeasure hp0 hp1]
      dsimp [threePtVal]
      ring
    have hIcc1 : ∀ᵐ z₁ ∂ν₁, threePtVal a z₁ ∈ Set.Icc (-a) a :=
      Filter.Eventually.of_forall fun z₁ ↦ by
        fin_cases z₁ <;> simp [threePtVal, ha]
    have hmgf1_raw := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (μ := ν₁) (Measurable.of_discrete).aemeasurable hIcc1 hmean1
    have hparam1 : ((‖a - -a‖₊ / 2) ^ 2 : ℝ≥0) = Real.toNNReal (a ^ 2) := by
      apply NNReal.eq
      rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, sub_neg_eq_add,
        ← two_mul, Real.norm_of_nonneg (by positivity), mul_div_cancel_left₀ a two_ne_zero,
        Real.coe_toNNReal _ (sq_nonneg a)]
    have hmgf1 : ProbabilityTheory.HasSubgaussianMGF (threePtVal a) (Real.toNNReal (a ^ 2)) ν₁ :=
      hparam1 ▸ hmgf1_raw
    have hmean2 : ∫ z₂ : Bool, radSign z₂ ∂ν₂ = 0 := by
      rw [integral_uniformBoolMeasure]
      simp [radSign]
    have hIcc2 : ∀ᵐ z₂ ∂ν₂, radSign z₂ ∈ Set.Icc (-1 : ℝ) 1 :=
      Filter.Eventually.of_forall fun z₂ ↦ by cases z₂ <;> norm_num [radSign]
    have hmgf2_raw := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (μ := ν₂) (Measurable.of_discrete).aemeasurable hIcc2 hmean2
    have hparam2 : ((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by
      apply NNReal.eq
      norm_num [sub_neg_eq_add]
    have hmgf2 : ProbabilityTheory.HasSubgaussianMGF radSign 1 ν₂ := hparam2 ▸ hmgf2_raw
    have hmp1 := MeasureTheory.measurePreserving_fst (μ := ν₁) (ν := ν₂)
    have hmp2 := MeasureTheory.measurePreserving_snd (μ := ν₁) (ν := ν₂)
    have h1_prod : ProbabilityTheory.HasSubgaussianMGF
        (fun z : Fin 3 × Bool ↦ threePtVal a z.1) (Real.toNNReal (a ^ 2)) ν := by
      have hmap := ProbabilityTheory.HasSubgaussianMGF.of_map
        (μ := ν) measurable_fst.aemeasurable (hmp1.map_eq.symm ▸ hmgf1)
      simpa [Function.comp_def] using hmap
    have h2_prod : ProbabilityTheory.HasSubgaussianMGF
        (fun z : Fin 3 × Bool ↦ radSign z.2) 1 ν := by
      have hmap := ProbabilityTheory.HasSubgaussianMGF.of_map
        (μ := ν) measurable_snd.aemeasurable (hmp2.map_eq.symm ▸ hmgf2)
      simpa [Function.comp_def] using hmap
    have hs1 := h1_prod.const_mul (u 0)
    have hs2 := h2_prod.const_mul (u 1)
    have hindep12 : ProbabilityTheory.IndepFun
        (fun z : Fin 3 × Bool ↦ u 0 * threePtVal a z.1)
        (fun z : Fin 3 × Bool ↦ u 1 * radSign z.2) ν :=
      ProbabilityTheory.indepFun_prod
        ((Measurable.of_discrete (f := threePtVal a)).const_mul (u 0))
        ((Measurable.of_discrete (f := radSign)).const_mul (u 1))
    have hsum := hs1.add_of_indepFun hs2 hindep12
    have hle_param : ⟨(u 0) ^ 2, sq_nonneg _⟩ * Real.toNNReal (a ^ 2) +
        ⟨(u 1) ^ 2, sq_nonneg _⟩ * (1 : ℝ≥0) ≤ Real.toNNReal (a ^ 2) := by
      have hdot_u : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_two, sq] using hu
      have h1 : (1 : ℝ≥0) ≤ Real.toNNReal (a ^ 2) :=
        Real.toNNReal_one ▸ Real.toNNReal_le_toNNReal ha1
      calc ⟨(u 0) ^ 2, sq_nonneg _⟩ * Real.toNNReal (a ^ 2) +
            ⟨(u 1) ^ 2, sq_nonneg _⟩ * (1 : ℝ≥0)
        _ ≤ ⟨(u 0) ^ 2, sq_nonneg _⟩ * Real.toNNReal (a ^ 2) +
            ⟨(u 1) ^ 2, sq_nonneg _⟩ * Real.toNNReal (a ^ 2) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 zero_le)
        _ = (⟨(u 0) ^ 2, sq_nonneg _⟩ + ⟨(u 1) ^ 2, sq_nonneg _⟩) * Real.toNNReal (a ^ 2) :=
            (add_mul _ _ _).symm
        _ = (1 : ℝ≥0) * Real.toNNReal (a ^ 2) := by
            congr 1; exact NNReal.eq hdot_u
        _ = Real.toNNReal (a ^ 2) := one_mul _
    have hprod_mgf := hasSubgaussianMGF_mono hsum hle_param
    have hmpeval := MeasureTheory.measurePreserving_eval (fun _ : Fin L × Fin m ↦ ν) (l, i)
    have hcomp := ProbabilityTheory.HasSubgaussianMGF.of_map (μ := μ)
      (measurable_pi_apply (l, i)).aemeasurable (hmpeval.map_eq.symm ▸ hprod_mgf)
    have hfun_eq : (fun ω ↦ dotProduct (X l i ω) u) =
        (fun z : Fin 3 × Bool ↦ u 0 * threePtVal a z.1 + u 1 * radSign z.2) ∘
          (fun ω ↦ ω (l, i)) := by
      ext ω
      simp [X, twoCoordSamples, dotProduct, Fin.sum_univ_two]
      ring
    rwa [hfun_eq]
  exact ⟨hprob, hmeas, hindep, hident, hsec, hsg⟩

private lemma spectralNorm_diagonal_two_one :
    Matrix.spectralNorm (Matrix.diagonal ![2, 1]) = 2 := by
  refine le_antisymm ?_ ?_
  · refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg x))).mp ?_
    have hnorm_sq : ‖(Matrix.diagonal ![2, 1]).toEuclideanLin x‖ ^ 2 =
        (2 * x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : ((Matrix.diagonal ![2, 1]).toEuclideanLin x).ofLp 0 = 2 * x.ofLp 0 := by
        change (Matrix.diagonal ![2, 1] *ᵥ x.ofLp) 0 = 2 * x.ofLp 0
        simp [Matrix.mulVec_diagonal]
      have h1 : ((Matrix.diagonal ![2, 1]).toEuclideanLin x).ofLp 1 = x.ofLp 1 := by
        change (Matrix.diagonal ![2, 1] *ᵥ x.ofLp) 1 = x.ofLp 1
        simp [Matrix.mulVec_diagonal]
      rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have hnorm_x : ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
    rw [hnorm_sq, mul_pow (2 : ℝ) ‖x‖ 2, hnorm_x]
    nlinarith [sq_nonneg (x.ofLp 1)]
  · let e : Fin 2 → ℝ := Pi.single 0 1
    have hv : dotProduct e e ≤ 1 := by simp [e, dotProduct, Pi.single_apply]
    have hle := abs_dotProduct_mulVec_le_spectralNorm (Matrix.diagonal ![2, 1]) hv
    have hquad : dotProduct e (Matrix.diagonal ![2, 1] *ᵥ e) = 2 := by
      simp [e, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
    rwa [hquad, abs_of_nonneg (by norm_num)] at hle

private lemma cfc_diagonal_real {d : ℕ} (v : Fin d → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal v) = Matrix.diagonal (fun j ↦ f (v j)) := by
  have hD : (Matrix.diagonal v).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    exact Matrix.isSymm_diagonal v
  ext i j
  let e : Fin d → ℝ := Pi.single j 1
  let ej : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 e
  have hej : (Matrix.diagonal v).toEuclideanLin ej = v j • ej := by
    ext r
    change (Matrix.diagonal v *ᵥ e) r = v j * e r
    rw [Matrix.mulVec_diagonal]
    by_cases hrj : r = j
    · subst hrj; simp [e]
    · simp [e, Pi.single_eq_of_ne hrj]
  have hcfc := hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f hej
  have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) hcfc
  change (cfc f (Matrix.diagonal v) *ᵥ e) i = f (v j) * e i at hcoord
  have hlhs : (cfc f (Matrix.diagonal v) *ᵥ e) i = cfc f (Matrix.diagonal v) i j := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · simp [e]
    · intro r _ hrj; simp [e, Pi.single_eq_of_ne hrj]
    · simp
  rw [hlhs] at hcoord
  by_cases hij : i = j
  · subst hij; simpa [e] using hcoord
  · simpa [e, Pi.single_eq_of_ne hij, Matrix.diagonal_apply_ne _ hij] using hcoord

private noncomputable def diagExp2Coord1 (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun j : Fin 2 ↦
    if j = 0 then 1 / (1 + Real.exp s) else Real.exp s / (1 + Real.exp s)

private lemma diagExp2Coord1_zero : diagExp2Coord1 0 = initFantopeMatrix 2 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagExp2Coord1, initFantopeMatrix_def] <;> norm_num

private lemma fantopeMirrorFromDual_diagExp2Coord1 {s η : ℝ} (hs : 0 ≤ s) (hη : 0 ≤ η) :
    fantopeMirrorFromDual 1
        (cfc Real.log (diagExp2Coord1 s) + η • Matrix.diagonal (Pi.single (1 : Fin 2) (1 : ℝ))) =
      diagExp2Coord1 (s + η) := by
  let den0 : ℝ := 1 + Real.exp s
  let den1 : ℝ := 1 + Real.exp (s + η)
  have hden0 : 0 < den0 := by dsimp [den0]; positivity
  have hden1 : 0 < den1 := by dsimp [den1]; positivity
  let lam : Fin 2 → ℝ := ![(s + η) - Real.log den0, -Real.log den0]
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r s ↦ if r = s then 0 else 1
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext r s
    fin_cases r <;> fin_cases s <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hanti : Antitone lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
    linarith
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    cfc Real.log (diagExp2Coord1 s) + η • Matrix.diagonal (Pi.single (1 : Fin 2) (1 : ℝ))
  have hA_eq : A = U * Matrix.diagonal lam * Uᵀ := by
    dsimp [A, diagExp2Coord1]
    rw [cfc_diagonal_real]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
        smul_eq_mul, U, Matrix.mul_apply, Fin.sum_univ_two]
      simp [Fin.ext_iff, lam, den0]
    · simp [U, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [U, Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
        smul_eq_mul, U, Matrix.mul_apply, Fin.sum_univ_two]
      simp [Fin.ext_iff, lam, den0, Real.log_div (Real.exp_pos s).ne' hden0.ne', Real.log_exp]
      ring
  have heig : Matrix.IsSortedEigenDecomp A lam U := ⟨hU_orth, hanti, hA_eq⟩
  let ν : ℝ := Real.log den0 - Real.log den1
  have hexp0 : Real.exp (lam 0 + ν) = Real.exp (s + η) / den1 := by
    have hrew : lam 0 + ν = (s + η) - Real.log den1 := by dsimp [lam, ν]; ring
    rw [hrew, Real.exp_sub, Real.exp_log hden1]
  have hexp1 : Real.exp (lam 1 + ν) = 1 / den1 := by
    have hrew : lam 1 + ν = -Real.log den1 := by dsimp [lam, ν]; ring
    rw [hrew, Real.exp_neg, Real.exp_log hden1, one_div]
  have hmin0 : min (Real.exp (lam 0 + ν)) 1 = Real.exp (s + η) / den1 := by
    rw [hexp0, min_eq_left]
    exact (div_le_one hden1).mpr (by dsimp [den1]; linarith)
  have hmin1 : min (Real.exp (lam 1 + ν)) 1 = 1 / den1 := by
    rw [hexp1, min_eq_left]
    exact (div_le_one hden1).mpr (by dsimp [den1]; linarith [Real.exp_pos (s + η)])
  have hclip : fantopeClippedSum lam ν = ((1 : ℕ) : ℝ) := by
    rw [fantopeClippedSum_def, Nat.cast_one, Fin.sum_univ_two, hmin0, hmin1]
    dsimp [den1]
    field_simp [hden1.ne']
    ring
  have hspec := fantopeMirrorFromDual_eq_sortedEigenDecomp Nat.zero_lt_one (by decide : 1 ≤ 2)
    heig
  have hν_eq : fantopeMirrorThreshold 1 A = ν := by
    rw [hspec.2.2 (by decide : 1 < 2)]
    exact (fantopeThresholdNu_eq_of_eq Nat.zero_lt_one (by decide : 1 < 2) lam hclip).symm
  rw [hspec.1, hν_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U, Matrix.mul_apply, Fin.sum_univ_two, diagExp2Coord1, den1, hmin0, hmin1]

private lemma weightedCov_const_of_mem_probSimplex {L d : ℕ} (M₀ : Matrix (Fin d) (Fin d) ℝ)
    {ω : Fin L → ℝ} (hω : ω ∈ probSimplex L) :
    weightedCov (fun _ : Fin L ↦ M₀) ω = M₀ := by
  have hsum : ∑ l : Fin L, ω l = 1 := (mem_probSimplex_iff_coords.mp hω).2
  ext i j
  simp [← Finset.sum_mul, hsum]

private lemma stablePcaZSeq_and_WSeq_const_coord1 {ηM : ℝ} (hηM : 0 ≤ ηM) (ηω : ℝ) :
    let S' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (Pi.single (1 : Fin 2) (1 : ℝ))
    ∀ t : ℕ,
      (stablePcaZSeq (fun _ : Fin 2 ↦ S') 1 ηM ηω t).1 = diagExp2Coord1 ((t : ℝ) * ηM) ∧
        (stablePcaWSeq (fun _ : Fin 2 ↦ S') 1 ηM ηω t).1 =
          diagExp2Coord1 (((t : ℝ) + 1) * ηM) := by
  intro S'
  let SigmaHat : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ S'
  have hZ : ∀ t : ℕ, (stablePcaZSeq SigmaHat 1 ηM ηω t).1 = diagExp2Coord1 ((t : ℝ) * ηM) := by
    intro t
    induction t with
    | zero => simp [stablePcaZSeq_zero, diagExp2Coord1_zero]
    | succ t ih =>
      have hωw : (stablePcaWSeq SigmaHat 1 ηM ηω t).2 ∈ probSimplex 2 :=
        posProbSimplex_subset_probSimplex 2
          (stablePcaWSeq_snd_mem_posProbSimplex (by decide) SigmaHat 1 ηM ηω t)
      rw [stablePcaZSeq_succ_fst_eq, ih, weightedCov_const_of_mem_probSimplex _ hωw,
        fantopeMirrorFromDual_diagExp2Coord1 (mul_nonneg (Nat.cast_nonneg t) hηM) hηM]
      push_cast
      ring_nf
  intro t
  refine ⟨hZ t, ?_⟩
  have hωz : (stablePcaZSeq SigmaHat 1 ηM ηω t).2 ∈ probSimplex 2 :=
    posProbSimplex_subset_probSimplex 2
      (stablePcaZSeq_snd_mem_posProbSimplex (by decide) SigmaHat 1 ηM ηω t)
  rw [stablePcaWSeq_fst_eq, hZ t, weightedCov_const_of_mem_probSimplex _ hωz,
    fantopeMirrorFromDual_diagExp2Coord1 (mul_nonneg (Nat.cast_nonneg t) hηM) hηM]
  ring_nf

private lemma diagonal_single_mem_rankKProjectors_fin2 (j : Fin 2) :
    Matrix.diagonal (Pi.single j (1 : ℝ)) ∈ rankKProjectors 2 1 := by
  fin_cases j
  · have h := topKProjector_mem_rankKProjectors (by decide : 1 ≤ 2)
      (Submonoid.one_mem (Matrix.orthogonalGroup (Fin 2) ℝ))
    convert h using 1
    ext r s; fin_cases r <;> fin_cases s <;> simp [topKProjector_def, topKDiag_def]
  · let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r s ↦ if r = s then 0 else 1
    have hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]; ext r s
      fin_cases r <;> fin_cases s <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
    have h := topKProjector_mem_rankKProjectors (by decide : 1 ≤ 2) hQ
    convert h using 1
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [Q, topKProjector_def, topKDiag_def, Matrix.mul_apply, Fin.sum_univ_two]

open scoped Matrix.Norms.Frobenius in
private lemma stablePca_coord1_avg_proj_cert {T : ℕ} (hT : 0 < T) {ηM : ℝ} (hηM : 0 < ηM)
    (ηω : ℝ) :
    let S' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (Pi.single (1 : Fin 2) (1 : ℝ))
    let SigmaHat : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ S'
    let Mhat := stablePcaAvgM SigmaHat 1 ηM ηω T
    let Phat := stablePcaProjM SigmaHat 1 ηM ηω T
    let τ := stablePcaCert SigmaHat 1 ηM ηω T
    ∃ a0 a1 : ℝ,
      Mhat = Matrix.diagonal ![a0, a1] ∧
      0 < a0 ∧ a0 < 1 / 2 ∧ a0 + a1 = 1 ∧
      Phat 0 0 = 0 ∧ Phat 1 1 = 1 ∧ τ = -a0 := by
  intro S' SigmaHat Mhat Phat τ
  let a0 : ℝ :=
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, 1 / (1 + Real.exp (((t : ℝ) + 1) * ηM))
  let a1 : ℝ :=
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      Real.exp (((t : ℝ) + 1) * ηM) / (1 + Real.exp (((t : ℝ) + 1) * ηM))
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hrange_ne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr hT.ne'
  have hW_eq : ∀ t : ℕ, (stablePcaWSeq SigmaHat 1 ηM ηω t).1 =
      diagExp2Coord1 (((t : ℝ) + 1) * ηM) :=
    fun t ↦ (stablePcaZSeq_and_WSeq_const_coord1 hηM.le ηω t).2
  have hMhat_diag : Mhat = Matrix.diagonal ![a0, a1] := by
    ext i j
    dsimp [Mhat]
    rw [stablePcaAvgM_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    simp_rw [hW_eq, diagExp2Coord1]
    fin_cases i <;> fin_cases j <;> simp [a0, a1]
  have ha0_pos : 0 < a0 := by
    refine mul_pos (inv_pos.mpr hT_pos) (Finset.sum_pos (fun t _ ↦ ?_) hrange_ne)
    positivity
  have ha0_lt : a0 < 1 / 2 := by
    have hterm_lt : ∀ t ∈ Finset.range T,
        1 / (1 + Real.exp (((t : ℝ) + 1) * ηM)) < (1 / 2 : ℝ) := fun t _ ↦ by
      have hexp1 : 1 < Real.exp (((t : ℝ) + 1) * ηM) :=
        Real.one_lt_exp_iff.mpr (mul_pos (by positivity) hηM)
      have hden_pos : 0 < 1 + Real.exp (((t : ℝ) + 1) * ηM) := by positivity
      rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hsum_lt : (∑ t ∈ Finset.range T, 1 / (1 + Real.exp (((t : ℝ) + 1) * ηM))) <
        (T : ℝ) * (1 / 2 : ℝ) := by
      calc (∑ t ∈ Finset.range T, 1 / (1 + Real.exp (((t : ℝ) + 1) * ηM)))
        _ < ∑ _t ∈ Finset.range T, (1 / 2 : ℝ) := Finset.sum_lt_sum_of_nonempty hrange_ne hterm_lt
        _ = (T : ℝ) * (1 / 2 : ℝ) := by simp
    calc a0 = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, 1 / (1 + Real.exp (((t : ℝ) + 1) * ηM)) := rfl
      _ < (T : ℝ)⁻¹ * ((T : ℝ) * (1 / 2 : ℝ)) :=
        mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hT_pos)
      _ = 1 / 2 := by field_simp [hT_ne]
  have ha01_sum : a0 + a1 = 1 := by
    dsimp [a0, a1]
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hterm : ∀ t : ℕ,
        1 / (1 + Real.exp (((t : ℝ) + 1) * ηM)) +
          Real.exp (((t : ℝ) + 1) * ηM) / (1 + Real.exp (((t : ℝ) + 1) * ηM)) = 1 := fun t ↦ by
      have hden : 0 < 1 + Real.exp (((t : ℝ) + 1) * ηM) := by positivity
      field_simp [hden.ne']
    simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hT_ne]
  have hMhat_herm : Mhat.IsHermitian := stablePcaAvgM_isHermitian SigmaHat 1 ηM ηω T
  have hPhat_rk : Phat ∈ rankKProjectors 2 1 :=
    stablePcaProjM_mem_rankKProjectors (by decide : 1 ≤ 2) SigmaHat ηM ηω T
  have hS'_rk : S' ∈ rankKProjectors 2 1 := diagonal_single_mem_rankKProjectors_fin2 1
  have htr_le : traceInner Mhat S' ≤ traceInner Mhat Phat := by
    have hfrob := symmTopKProjector_frobeniusNormSq_le (by decide : 1 ≤ 2) hMhat_herm hS'_rk
    change ‖Phat - Mhat‖ ^ 2 ≤ ‖S' - Mhat‖ ^ 2 at hfrob
    rw [frobeniusNormSq_sub_eq_of_mem_rankKProjectors hPhat_rk,
      frobeniusNormSq_sub_eq_of_mem_rankKProjectors hS'_rk] at hfrob
    linarith
  have htr_S' : traceInner Mhat S' = a1 := by
    rw [traceInner_comm, traceInner_diagonal_single_left, one_mul, hMhat_diag]
    simp
  have htr_Phat_sum : traceInner Mhat Phat = a0 * Phat 0 0 + a1 * Phat 1 1 := by
    rw [traceInner_apply, hMhat_diag, Fin.sum_univ_two]
    simp [Fin.sum_univ_two]
  have hPhat_tr : Phat 0 0 + Phat 1 1 = 1 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using trace_of_mem_rankKProjectors hPhat_rk
  have hPhat00_le : Phat 0 0 ≤ 0 := by
    have hprod_le : (a1 - a0) * Phat 0 0 ≤ 0 := by
      have hdiff : (a1 - a0) * Phat 0 0 = traceInner Mhat S' - traceInner Mhat Phat := by
        rw [htr_S', htr_Phat_sum, show Phat 1 1 = 1 - Phat 0 0 by linarith]
        ring
      linarith
    exact nonpos_of_mul_nonpos_right hprod_le (by linarith)
  have hPhat00_nn : 0 ≤ Phat 0 0 := by
    have hquad := (posSemidef_of_mem_rankKProjectors hPhat_rk).dotProduct_mulVec_nonneg
      (Pi.single (0 : Fin 2) (1 : ℝ))
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hquad
  have hPhat00 : Phat 0 0 = 0 := le_antisymm hPhat00_le hPhat00_nn
  have hPhat11 : Phat 1 1 = 1 := by linarith
  have hwc_S' : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, worstCaseExplainedVar SigmaHat M = M 1 1 :=
    fun M ↦ by
      rw [worstCaseExplainedVar_def]
      have hconst : (fun l : Fin 2 ↦ traceInner (SigmaHat l) M) = fun _ ↦ M 1 1 := by
        ext l; dsimp [SigmaHat, S']; rw [traceInner_diagonal_single_left, one_mul]
      rw [hconst, ciInf_const]
  have hτ_eq : τ = -a0 := by
    dsimp [τ]
    rw [stablePcaCert_def, projCertificate_def, hwc_S' Mhat, hwc_S' Phat, hMhat_diag]
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  exact ⟨a0, a1, hMhat_diag, ha0_pos, ha0_lt, ha01_sum, hPhat00, hPhat11, hτ_eq⟩

/-- **Counterexample to omitting the $\sigma^2$ factor in finite-sample optimality bounds**:
even under the scale-consistent `SubgaussianSourceSamples` hypothesis, there is no universal
constant $C > 0$ independent of $\sigma$ that bounds either the Fantope optimality gap of
$\widehat{M}_T$ or the certificate-adjusted rank-$k$ projection gap of $\widehat{P}_T$ with
probability at least $1 - 2 L \exp(-t)$. -/
theorem erratum_subgaussian_omitted_sigma_counterexample :
    (¬ ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (L d k T : ℕ) (n : Fin L → ℕ) (n_min : ℕ)
        (X : ∀ l : Fin L, Fin (n l) → Ω → Fin d → ℝ)
        (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (σ : ℝ),
        SubgaussianSourceSamples μ n X Sigma σ →
        1 < L → 0 < k → k < d → 0 < T → d ≤ n_min → (∀ l : Fin L, n_min ≤ n l) →
        ∀ (t : ℝ), t ∈ Set.Icc 0 ((n_min : ℝ) - (d : ℝ)) →
          let Mhat : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦
            let SigmaHat := empiricalSourceCov X ω
            stablePcaAvgM SigmaHat k (stablePcaStepM SigmaHat k)
              (stablePcaStepOmega SigmaHat k) T
          1 - 2 * (L : ℝ) * Real.exp (-t) ≤
            μ.real {ω |
              (⨆ M : fantope d k, worstCaseExplainedVar Sigma M.1) -
                  worstCaseExplainedVar Sigma (Mhat ω) ≤
                C * maxSourceOpNorm Sigma * (k : ℝ) *
                  (Real.sqrt (((d : ℝ) + t) / (n_min : ℝ)) +
                    Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) /
                      (T : ℝ))}) ∧
    (¬ ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (L d k T : ℕ) (n : Fin L → ℕ) (n_min : ℕ)
        (X : ∀ l : Fin L, Fin (n l) → Ω → Fin d → ℝ)
        (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (σ : ℝ),
        SubgaussianSourceSamples μ n X Sigma σ →
        1 < L → 0 < k → k < d → 0 < T → d ≤ n_min → (∀ l : Fin L, n_min ≤ n l) →
        ∀ (t : ℝ), t ∈ Set.Icc 0 ((n_min : ℝ) - (d : ℝ)) →
          let Phat : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦
            let SigmaHat := empiricalSourceCov X ω
            stablePcaProjM SigmaHat k (stablePcaStepM SigmaHat k)
              (stablePcaStepOmega SigmaHat k) T
          let τ : Ω → ℝ := fun ω ↦
            let SigmaHat := empiricalSourceCov X ω
            stablePcaCert SigmaHat k (stablePcaStepM SigmaHat k)
              (stablePcaStepOmega SigmaHat k) T
          1 - 2 * (L : ℝ) * Real.exp (-t) ≤
            μ.real {ω |
              (⨆ P : rankKProjectors d k, worstCaseExplainedVar Sigma P.1) -
                  worstCaseExplainedVar Sigma (Phat ω) ≤
                C * maxSourceOpNorm Sigma * (k : ℝ) *
                  (Real.sqrt (((d : ℝ) + t) / (n_min : ℝ)) +
                    Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) /
                      (T : ℝ)) + τ ω}) := by
  have hrefute : ∀ C : ℝ, 0 < C →
      ∃ (n_min T : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (_ : IsProbabilityMeasure μ)
        (X : ∀ _l : Fin 2, Fin n_min → Ω → Fin 2 → ℝ)
        (Sigma : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ) (E₀ : Set Ω),
        0 < T ∧ 5 ≤ n_min ∧
        SubgaussianSourceSamples μ (fun _ ↦ n_min) X Sigma σ ∧
        MeasurableSet E₀ ∧ (3 / 4 : ℝ) ≤ μ.real E₀ ∧
        ∀ ω ∈ E₀,
          let SigmaHat := empiricalSourceCov X ω
          let ηM := stablePcaStepM SigmaHat 1
          let ηω := stablePcaStepOmega SigmaHat 1
          let rhs := C * maxSourceOpNorm Sigma * (1 : ℝ) *
            (Real.sqrt (((2 : ℝ) + 3) / (n_min : ℝ)) +
              Real.sqrt ((1 : ℝ) * Real.log ((2 : ℝ) / (1 : ℝ)) * Real.log (2 : ℝ)) / (T : ℝ))
          rhs < (⨆ M : fantope 2 1, worstCaseExplainedVar Sigma M.1) -
              worstCaseExplainedVar Sigma (stablePcaAvgM SigmaHat 1 ηM ηω T) ∧
            rhs + stablePcaCert SigmaHat 1 ηM ηω T <
              (⨆ P : rankKProjectors 2 1, worstCaseExplainedVar Sigma P.1) -
                worstCaseExplainedVar Sigma (stablePcaProjM SigmaHat 1 ηM ηω T) := by
    intro C hC
    let n_min : ℕ := max 5 (Nat.ceil (1280 * C ^ 2) + 1)
    let T : ℕ := Nat.ceil (16 * C) + 1
    have hn5 : 5 ≤ n_min := le_max_left _ _
    have hn_pos : 0 < n_min := by omega
    have hn_gt : 1280 * C ^ 2 < (n_min : ℝ) := (Nat.le_ceil _).trans_lt <| by
      exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    have hT_pos : 0 < T := Nat.succ_pos _
    have hT_gt : 16 * C < (T : ℝ) :=
      (Nat.le_ceil _).trans_lt (by dsimp [T]; exact_mod_cast Nat.lt_succ_self _)
    let σ : ℝ := max 4 (Real.sqrt (96 * (n_min : ℝ)))
    have hσ_ge4 : 4 ≤ σ := le_max_left _ _
    have hσ_pos : 0 < σ := by linarith
    have hσ_sq_ge : 96 * (n_min : ℝ) ≤ σ ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)
    have hσ_sq_ge16 : (16 : ℝ) ≤ σ ^ 2 := by nlinarith [hσ_ge4]
    let a : ℝ := σ / Real.sqrt 6
    have ha_nn : 0 ≤ a := by dsimp [a]; positivity
    have ha_sq : a ^ 2 = σ ^ 2 / 6 := by
      dsimp [a]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    have ha1 : 1 ≤ a ^ 2 := by rw [ha_sq]; linarith
    let p : ℝ := 6 / σ ^ 2
    have hp0 : 0 ≤ p := by dsimp [p]; positivity
    have hp1 : 2 * p ≤ 1 := by
      rw [show 2 * p = 12 / σ ^ 2 by dsimp [p]; ring, div_le_one (by positivity)]; linarith
    have h2pa2 : 2 * p * a ^ 2 = 2 := by
      dsimp [p]; rw [ha_sq]; field_simp [hσ_pos.ne']
    let Ω := (Fin 2 × Fin n_min) → (Fin 3 × Bool)
    let μ : Measure Ω := twoCoordProdMeasure 2 n_min hp0 hp1
    let X : ∀ _l : Fin 2, Fin n_min → Ω → Fin 2 → ℝ := twoCoordSamples a
    let S₂₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let Sigma : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ S₂₁
    have hprops := twoCoordSamples_properties (L := 2) (m := n_min) ha_nn ha1 hp0 hp1 h2pa2
    have hprob_inst : IsProbabilityMeasure μ := hprops.1
    have hop_S21 : Matrix.spectralNorm S₂₁ = 2 := spectralNorm_diagonal_two_one
    have hρ : maxSourceOpNorm Sigma = 2 := by rw [maxSourceOpNorm_def]; simp [Sigma, hop_S21]
    have hsqrt2_ge1 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hsub : SubgaussianSourceSamples μ (fun _ ↦ n_min) X Sigma σ :=
      { sigma_nonneg := hσ_pos.le
        sigma_symm := fun _ ↦ Matrix.isSymm_diagonal _
        measurable_samples := hprops.2.1
        indep_samples := hprops.2.2.1
        identDistrib_samples := hprops.2.2.2.1
        second_moment := hprops.2.2.2.2.1
        subgaussian_proj := fun l i u hu ↦ by
          have hmgf := hprops.2.2.2.2.2 l i u hu
          refine ⟨HasSubgaussianMGF.memSubgaussianPsi2 hmgf,
            (HasSubgaussianMGF.subgaussianPsi2Norm_le hmgf).trans ?_⟩
          rw [Real.coe_toNNReal _ (sq_nonneg a), ha_sq, show 6 * (σ ^ 2 / 6) = σ ^ 2 by ring,
            Real.sqrt_sq hσ_pos.le]
          dsimp [Sigma]
          rw [hop_S21]
          exact le_mul_of_one_le_right hσ_pos.le hsqrt2_ge1 }
    let E₀ : Set Ω := Set.univ.pi fun _ : Fin 2 × Fin n_min ↦ ({2} : Set (Fin 3)) ×ˢ Set.univ
    have hE0_meas : MeasurableSet E₀ :=
      MeasurableSet.univ_pi fun _ ↦ (MeasurableSet.singleton 2).prod MeasurableSet.univ
    have hE0_prob : (3 / 4 : ℝ) ≤ μ.real E₀ := by
      let ν₁ := threePtMeasure hp0 hp1
      let ν₂ := uniformBoolMeasure
      have _ : IsProbabilityMeasure ν₁ := PMF.toMeasure.isProbabilityMeasure _
      have _ : IsProbabilityMeasure ν₂ := isProbabilityMeasure_uniformBoolMeasure
      have _ : IsProbabilityMeasure (twoCoordUnitMeasure hp0 hp1) :=
        isProbabilityMeasure_twoCoordUnitMeasure hp0 hp1
      have hν2 : ν₁ {2} = ENNReal.ofReal (1 - 2 * p) := by
        dsimp [ν₁]
        rw [threePtMeasure, PMF.toMeasure_apply_singleton _ 2 (MeasurableSet.singleton 2),
          ProbabilityTheory.IsProbDist.toPMF_apply]
        rfl
      have hfac : twoCoordUnitMeasure hp0 hp1 (({2} : Set (Fin 3)) ×ˢ Set.univ) =
          ENNReal.ofReal (1 - 2 * p) := by
        dsimp [twoCoordUnitMeasure]
        rw [Measure.prod_prod, hν2, measure_univ, mul_one]
      have hμ_real : μ.real E₀ = (1 - 2 * p) ^ (2 * n_min) := by
        have hpi_eq : μ E₀ = ENNReal.ofReal ((1 - 2 * p) ^ (2 * n_min)) := by
          dsimp [μ, twoCoordProdMeasure, E₀]; rw [Measure.pi_pi]
          simp only [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, ENNReal.ofReal_pow (sub_nonneg.mpr hp1)]
        rw [Measure.real, hpi_eq, ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hp1) _)]
      have hbern := one_sub_mul_le_pow_le_one hp1 (2 * n_min)
      have hprod_le : ((2 * n_min : ℕ) : ℝ) * (2 * p) ≤ 1 / 4 := by
        rw [show 2 * p = 12 / σ ^ 2 by dsimp [p]; ring, Nat.cast_mul, Nat.cast_ofNat,
          mul_div_assoc', div_le_div_iff₀ (pow_pos hσ_pos 2) (by norm_num : (0 : ℝ) < 4)]
        linarith
      rw [hμ_real]; linarith
    have hrhs_lt : C * maxSourceOpNorm Sigma * (1 : ℝ) *
        (Real.sqrt (((2 : ℝ) + 3) / (n_min : ℝ)) +
          Real.sqrt ((1 : ℝ) * Real.log ((2 : ℝ) / (1 : ℝ)) * Real.log (2 : ℝ)) / (T : ℝ)) <
        1 / 4 := by
      have hterm1 : 2 * C * Real.sqrt (5 / (n_min : ℝ)) < 1 / 8 := by
        have hsq_lt : (2 * C * Real.sqrt (5 / (n_min : ℝ))) ^ 2 < (1 / 8 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity),
            show (2 * C) ^ 2 * (5 / (n_min : ℝ)) = 20 * C ^ 2 / (n_min : ℝ) by ring,
            div_lt_iff₀ (by positivity : (0 : ℝ) < (n_min : ℝ))]
          linarith
        nlinarith [show 0 ≤ 2 * C * Real.sqrt (5 / (n_min : ℝ)) by positivity]
      have hlog2_nn : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
      have hlog2_lt1 : Real.log (2 : ℝ) < 1 := by linarith [Real.log_two_lt_d9]
      have hsqrt_log : Real.sqrt ((1 : ℝ) * Real.log ((2 : ℝ) / (1 : ℝ)) * Real.log (2 : ℝ)) =
          Real.log (2 : ℝ) := by rw [div_one, one_mul, ← sq, Real.sqrt_sq hlog2_nn]
      have hterm2 : 2 * C * (Real.log (2 : ℝ) / (T : ℝ)) < 1 / 8 := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < (T : ℝ))]; nlinarith
      rw [hρ, mul_one, show (2 : ℝ) + 3 = 5 by norm_num, hsqrt_log, mul_add]
      linarith
    have hwc_S21 : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
        worstCaseExplainedVar Sigma M = 2 * M 0 0 + M 1 1 := fun M ↦ by
      rw [worstCaseExplainedVar_def]
      have hconst : (fun l : Fin 2 ↦ traceInner (Sigma l) M) = fun _ ↦ 2 * M 0 0 + M 1 1 := by
        ext l; dsimp [Sigma, S₂₁]; rw [traceInner_apply, Fin.sum_univ_two]; simp
      rw [hconst, ciInf_const]
    have hE0_rk : Matrix.diagonal (Pi.single (0 : Fin 2) (1 : ℝ)) ∈ rankKProjectors 2 1 :=
      diagonal_single_mem_rankKProjectors_fin2 0
    have hE0_fan : Matrix.diagonal (Pi.single (0 : Fin 2) (1 : ℝ)) ∈ fantope 2 1 :=
      rankKProjectors_subset_fantope 2 1 hE0_rk
    have hwc_E0 : worstCaseExplainedVar Sigma
        (Matrix.diagonal (Pi.single (0 : Fin 2) (1 : ℝ))) = 2 := by
      rw [hwc_S21]; simp
    have hwc_le2 : ∀ M ∈ fantope 2 1, worstCaseExplainedVar Sigma M ≤ 2 := fun M hM ↦ by
      rw [hwc_S21]
      have htr : M 0 0 + M 1 1 = 1 := by
        simpa [Matrix.trace, Fin.sum_univ_two] using hM.2.2
      have h00_le : M 0 0 ≤ 1 := diag_le_one_of_mem_fantope hM 0
      linarith
    have hsup_fan : (⨆ M : fantope 2 1, worstCaseExplainedVar Sigma M.1) = 2 := by
      have : Nonempty (fantope 2 1) := ⟨⟨_, hE0_fan⟩⟩
      refine le_antisymm (ciSup_le fun M ↦ hwc_le2 M.1 M.2) ?_
      have hbdd : BddAbove (Set.range fun M : fantope 2 1 ↦ worstCaseExplainedVar Sigma M.1) :=
        ⟨2, by rintro _ ⟨M, rfl⟩; exact hwc_le2 M.1 M.2⟩
      exact hwc_E0 ▸ le_ciSup hbdd ⟨_, hE0_fan⟩
    have hsup_rk : (⨆ P : rankKProjectors 2 1, worstCaseExplainedVar Sigma P.1) = 2 := by
      have : Nonempty (rankKProjectors 2 1) := ⟨⟨_, hE0_rk⟩⟩
      refine le_antisymm
        (ciSup_le fun P ↦ hwc_le2 P.1 (rankKProjectors_subset_fantope 2 1 P.2)) ?_
      have hbdd : BddAbove
          (Set.range fun P : rankKProjectors 2 1 ↦ worstCaseExplainedVar Sigma P.1) :=
        ⟨2, by rintro _ ⟨P, rfl⟩; exact hwc_le2 P.1 (rankKProjectors_subset_fantope 2 1 P.2)⟩
      exact hwc_E0 ▸ le_ciSup hbdd ⟨_, hE0_rk⟩
    refine ⟨n_min, T, Ω, inferInstance, μ, hprob_inst, X, Sigma, σ, E₀, hT_pos, hn5, hsub,
      hE0_meas, hE0_prob, fun ω hω ↦ ?_⟩
    let S' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (Pi.single (1 : Fin 2) (1 : ℝ))
    have hemp_eq : empiricalSourceCov X ω = fun _ : Fin 2 ↦ S' := by
      ext l r s
      have hω1 : ∀ i : Fin n_min, (ω (l, i)).1 = 2 := fun i ↦ (hω (l, i) trivial).1
      have hrad_sq : ∀ i : Fin n_min, radSign (ω (l, i)).2 * radSign (ω (l, i)).2 = 1 :=
        fun i ↦ by cases (ω (l, i)).2 <;> norm_num [radSign]
      rw [empiricalSourceCov_apply]
      fin_cases r <;> fin_cases s
      · simp [X, twoCoordSamples, hω1, threePtVal, S']
      · simp [X, twoCoordSamples, hω1, threePtVal, S']
      · simp [X, twoCoordSamples, hω1, threePtVal, S']
      · have hn_ne : (n_min : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        simp [X, twoCoordSamples, hrad_sq, S', hn_ne]
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hS'_norm : Matrix.spectralNorm S' = 1 :=
      spectralNorm_diagonal_single_nonneg (1 : Fin 2) zero_le_one
    have hρ_hat : maxSourceOpNorm (fun _ : Fin 2 ↦ S') = 1 := by
      rw [maxSourceOpNorm_def, hS'_norm, ciSup_const]
    have hηM_eq : stablePcaStepM (fun _ : Fin 2 ↦ S') 1 = 1 / 4 := by
      rw [stablePcaStepM_def, stablePcaStepEta_def, hρ_hat]
      push_cast
      have hsqrt_log : Real.sqrt ((1 : ℝ) * Real.log ((2 : ℝ) / (1 : ℝ)) * Real.log (2 : ℝ)) =
          Real.log (2 : ℝ) := by rw [div_one, one_mul, ← sq, Real.sqrt_sq hlog2_pos.le]
      rw [hsqrt_log]
      field_simp [hlog2_pos.ne']
    obtain ⟨a0, a1, hMhat_diag, ha0_pos, ha0_lt, ha01_sum, hPhat00, hPhat11, hτ_eq⟩ :=
      stablePca_coord1_avg_proj_cert hT_pos (by norm_num : (0 : ℝ) < 1 / 4)
        (stablePcaStepOmega (fun _ : Fin 2 ↦ S') 1)
    dsimp only
    rw [hemp_eq, hηM_eq]
    have hwc_Mhat : worstCaseExplainedVar Sigma
        (stablePcaAvgM (fun _ : Fin 2 ↦ S') 1 (1 / 4)
          (stablePcaStepOmega (fun _ : Fin 2 ↦ S') 1) T) = 1 + a0 := by
      rw [hwc_S21, hMhat_diag]
      simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linarith
    have hwc_Phat : worstCaseExplainedVar Sigma
        (stablePcaProjM (fun _ : Fin 2 ↦ S') 1 (1 / 4)
          (stablePcaStepOmega (fun _ : Fin 2 ↦ S') 1) T) = 1 := by
      rw [hwc_S21, hPhat00, hPhat11]; norm_num
    rw [hsup_fan, hsup_rk, hwc_Mhat, hwc_Phat, hτ_eq]
    exact ⟨by linarith, by linarith⟩
  have hprob_gt : (1 / 2 : ℝ) < 1 - 2 * (2 : ℝ) * Real.exp (-3) := by
    linarith [one_half_lt_one_sub_four_exp_neg_three]
  constructor
  · rintro ⟨C, hC, hall⟩
    obtain ⟨n_min, T, Ω, _, μ, _, X, Sigma, σ, E₀, hT, hn5, hsub, hE0_m, hE0_p, hbad⟩ :=
      hrefute C hC
    have ht_mem : (3 : ℝ) ∈ Set.Icc 0 ((n_min : ℝ) - (2 : ℝ)) :=
      ⟨by norm_num, by linarith [show (5 : ℝ) ≤ (n_min : ℝ) from by exact_mod_cast hn5]⟩
    have hle := hall Ω μ 2 2 1 T (fun _ ↦ n_min) n_min X Sigma σ hsub (by decide) (by decide)
      (by decide) hT (by omega) (fun _ ↦ le_rfl) 3 ht_mem
    dsimp only at hle; push_cast at hle
    have hle0 : 1 - 2 * (2 : ℝ) * Real.exp (-3) ≤ 1 - μ.real E₀ := by
      calc 1 - 2 * (2 : ℝ) * Real.exp (-3) ≤ _ := hle
        _ ≤ μ.real E₀ᶜ := measureReal_mono fun ω h hE ↦ not_lt_of_ge h (hbad ω hE).1
        _ = 1 - μ.real E₀ := by simp [measureReal_compl hE0_m]
    linarith
  · rintro ⟨C, hC, hall⟩
    obtain ⟨n_min, T, Ω, _, μ, _, X, Sigma, σ, E₀, hT, hn5, hsub, hE0_m, hE0_p, hbad⟩ :=
      hrefute C hC
    have ht_mem : (3 : ℝ) ∈ Set.Icc 0 ((n_min : ℝ) - (2 : ℝ)) :=
      ⟨by norm_num, by linarith [show (5 : ℝ) ≤ (n_min : ℝ) from by exact_mod_cast hn5]⟩
    have hle := hall Ω μ 2 2 1 T (fun _ ↦ n_min) n_min X Sigma σ hsub (by decide) (by decide)
      (by decide) hT (by omega) (fun _ ↦ le_rfl) 3 ht_mem
    dsimp only at hle; push_cast at hle
    have hle0 : 1 - 2 * (2 : ℝ) * Real.exp (-3) ≤ 1 - μ.real E₀ := by
      calc 1 - 2 * (2 : ℝ) * Real.exp (-3) ≤ _ := hle
        _ ≤ μ.real E₀ᶜ := measureReal_mono fun ω h hE ↦ not_lt_of_ge h (hbad ω hE).2
        _ = 1 - μ.real E₀ := by simp [measureReal_compl hE0_m]
    linarith

end Papers.arxiv_2505_00940
