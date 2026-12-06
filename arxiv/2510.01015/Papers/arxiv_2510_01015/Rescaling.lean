module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Lager, Gilles Mordant, Amit Moscovich,
   "Quantifying the noise sensitivity of the Wasserstein metric for images", arXiv:2510.01015
   (v3), https://arxiv.org/abs/2510.01015. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01015.Defs
public import Papers.arxiv_2510_01015.TorusGrid
public import Papers.arxiv_2510_01015.WassersteinDecomp
public import Papers.arxiv_2510_01015.GaussianGridNoise

import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Rescaling Mass-Imbalance Impact (Theorem 3.1)

Formalizes Section 3.1 Theorem 3.1 of Lager, Mordant, and Moscovich
(`arXiv:2510.01015v3`, `ICML_camera_ready_for_arxiv.tex`), establishing the uniform-in-`\sigma`
`O_p(1 / n)` rescaling Kantorovich–Rubinstein identity for equal-sum images perturbed by
independent i.i.d. Gaussian grid noise, the companion `O_p(\sigma n)` split-mass imbalance bound,
uniqueness of the balancing factor, and non-vacuity and sharpness witnesses.

## Main declarations

- **Gaussian rescaling impact (Theorem 3.1)**:
  `Papers.arxiv_2510_01015.thm_noiseImpact`,
  `Papers.arxiv_2510_01015.thm_noiseImpact_mass_imbalance`,
  `Papers.arxiv_2510_01015.rescaling_unbalanced_sup_unbounded`.
- **Witnesses**:
  `Papers.arxiv_2510_01015.rescaling_torusGrid_two_witness`,
  `Papers.arxiv_2510_01015.rescaling_small_signal_sharpness`.

## Source correspondence

- `ICML_camera_ready_for_arxiv.tex` (`arXiv:2510.01015v3`):
  - Section 3.1 and Appendix A (Theorem 3.1, `ICML_camera_ready_for_arxiv.tex:266-286,769-845`):
    `Papers.arxiv_2510_01015.thm_noiseImpact`,
    `Papers.arxiv_2510_01015.thm_noiseImpact_mass_imbalance`, and
    `Papers.arxiv_2510_01015.rescaling_unbalanced_sup_unbounded`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_01015

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. Uniform Gaussian rescaling mass-imbalance impact (Theorem 3.1) -/

section GaussianNoiseImpact

private lemma le_integral_abs_add_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ) (hZ : HasLaw Z (gaussianReal 0 (σ ^ 2).toNNReal) P)
    (a : ℝ) :
    √(2 / Real.pi) * σ ≤ ∫ ω, |a + Z ω| ∂P := by
  have hcomp : ∫ ω, |a + Z ω| ∂P = ∫ x : ℝ, |a + x| ∂gaussianReal 0 (σ ^ 2).toNNReal :=
    hZ.integral_comp (f := fun x : ℝ ↦ |a + x|) (by fun_prop)
  have hneg_eq : ∫ x : ℝ, |a + x| ∂gaussianReal 0 (σ ^ 2).toNNReal =
      ∫ x : ℝ, |a - x| ∂gaussianReal 0 (σ ^ 2).toNNReal := by
    conv_lhs => rw [← neg_zero, ← gaussianReal_map_neg]
    rw [integral_map (by fun_prop) (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [sub_eq_add_neg])
  have hid1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 (σ ^ 2).toNNReal) :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have hint_pos : Integrable (fun x : ℝ ↦ |a + x|) (gaussianReal 0 (σ ^ 2).toNNReal) :=
    ((integrable_const a).add hid1).abs
  have hint_neg : Integrable (fun x : ℝ ↦ |a - x|) (gaussianReal 0 (σ ^ 2).toNNReal) :=
    ((integrable_const a).sub hid1).abs
  have hint_abs : Integrable (fun x : ℝ ↦ 2 * |x|) (gaussianReal 0 (σ ^ 2).toNNReal) :=
    (TauCeti.Probability.integrable_abs_gaussianReal 0 (σ ^ 2).toNNReal).const_mul 2
  have hmono : ∫ x : ℝ, (2 * |x|) ∂gaussianReal 0 (σ ^ 2).toNNReal ≤
      ∫ x : ℝ, (|a + x| + |a - x|) ∂gaussianReal 0 (σ ^ 2).toNNReal := by
    refine integral_mono hint_abs (hint_pos.add hint_neg) fun x ↦ ?_
    calc 2 * |x| = |(a + x) - (a - x)| := by
          rw [show (a + x) - (a - x) = 2 * x by ring, abs_mul]; norm_num
      _ ≤ |a + x| + |a - x| := abs_sub _ _
  rw [integral_add hint_pos hint_neg, ← hneg_eq, ← two_mul, integral_const_mul,
    TauCeti.Probability.integral_abs_gaussianReal, Real.coe_toNNReal _ (sq_nonneg σ),
    show 2 * σ ^ 2 / Real.pi = (2 / Real.pi) * σ ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hσ] at hmono
  linarith [hcomp]

private lemma imbalance_bad_prob_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ δ : ℝ} (hσ : 0 ≤ σ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hn : 0 < n)
    {D : Ω → ℝ} (hD : HasLaw D (gaussianReal 0 (2 * σ ^ 2 * (n : ℝ) ^ 2).toNNReal) P) :
    P.real {ω | (2 / δ) * σ * (n : ℝ) < |D ω|} ≤ δ / 2 := by
  have _ : IsProbabilityMeasure P := hD.isProbabilityMeasure
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hD0 : HasLaw D (Measure.dirac 0) P := by
      simpa only [zero_pow two_ne_zero, mul_zero, zero_mul, Real.toNNReal_zero,
        gaussianReal_zero_var] using hD
    have hzero : P {ω | (2 / δ) * 0 * (n : ℝ) < |D ω|} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hD0.ae_eq_of_dirac)
      intro h0
      simp only [mem_ofPred_eq, mul_zero, zero_mul] at hω
      simp [h0] at hω
    rw [Measure.real_def, hzero, ENNReal.toReal_zero]
    positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hc_pos : 0 < (2 / δ) * σ * (n : ℝ) := by positivity
    have hD2 : MemLp D 2 P := hD.memLp (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)
    have hmean : ∫ ω, D ω ∂P = 0 := by rw [hD.integral_eq, integral_id_gaussianReal]
    have hvar : Var[D; P] = 2 * σ ^ 2 * (n : ℝ) ^ 2 := by
      rw [hD.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (by positivity)]
    have hcheb := meas_ge_le_variance_div_sq hD2 hc_pos
    simp only [hmean, sub_zero] at hcheb
    have hreal : P.real {ω | (2 / δ) * σ * (n : ℝ) < |D ω|} ≤
        Var[D; P] / ((2 / δ) * σ * (n : ℝ)) ^ 2 := by
      calc P.real {ω | (2 / δ) * σ * (n : ℝ) < |D ω|}
          ≤ P.real {ω | (2 / δ) * σ * (n : ℝ) ≤ |D ω|} :=
            measureReal_mono fun _ h ↦ le_of_lt (by simpa using h)
        _ ≤ (ENNReal.ofReal (Var[D; P] / ((2 / δ) * σ * (n : ℝ)) ^ 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
        _ = Var[D; P] / ((2 / δ) * σ * (n : ℝ)) ^ 2 :=
            ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
    have hval : Var[D; P] / ((2 / δ) * σ * (n : ℝ)) ^ 2 = δ ^ 2 / 2 := by
      rw [hvar]
      field_simp [hσ_pos.ne', hn_pos.ne', hδ0.ne']
    have hδsq : δ ^ 2 ≤ δ := by nlinarith
    linarith

private lemma prob_compl_union_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E1 E2 G : Set Ω} {δ : ℝ}
    (hE1 : P.real E1 ≤ δ / 2) (hE2 : P.real E2 ≤ δ / 2) (hsub : (E1 ∪ E2)ᶜ ⊆ G) :
    1 - δ ≤ P.real G := by
  have huniv : 1 ≤ P.real (E1 ∪ E2) + P.real (E1 ∪ E2)ᶜ := by
    calc (1 : ℝ) = P.real Set.univ := by simp [measureReal_def]
      _ = P.real ((E1 ∪ E2) ∪ (E1 ∪ E2)ᶜ) := by rw [Set.union_compl_self]
      _ ≤ P.real (E1 ∪ E2) + P.real (E1 ∪ E2)ᶜ := measureReal_union_le _ _
  have hunion : P.real (E1 ∪ E2) ≤ δ := (measureReal_union_le E1 E2).trans (by linarith)
  exact (by linarith : 1 - δ ≤ P.real (E1 ∪ E2)ᶜ).trans (measureReal_mono hsub)

private lemma noiseImpact_event_conclusion {n : ℕ} {μ_ε ν_ε : TorusGrid n → ℝ}
    (hS : 0 < splitPosMass μ_ε ν_ε) (hT : 0 < splitNegMass μ_ε ν_ε)
    {M r : ℝ}
    (hbound : |(splitPosMass μ_ε ν_ε - splitNegMass μ_ε ν_ε) / splitNegMass μ_ε ν_ε| ≤ M * r) :
    let Δ : ℝ := (splitPosMass μ_ε ν_ε - splitNegMass μ_ε ν_ε) / splitNegMass μ_ε ν_ε
    0 < splitPosMass μ_ε ν_ε ∧ 0 < splitNegMass μ_ε ν_ε ∧ |Δ| ≤ M * r ∧
      (TauCeti.wassersteinEDist 1 (rescaledSplitPosMeasure μ_ε ν_ε)
          (rescaledSplitNegMeasure μ_ε ν_ε)).toReal =
        (splitPosMass μ_ε ν_ε)⁻¹ *
          ⨆ f : {f : TorusGrid n → ℝ // LipschitzWith 1 f},
            (∫ x, f.1 x ∂splitPosPartMeasure μ_ε ν_ε -
              (1 + Δ) * ∫ x, f.1 x ∂splitNegPartMeasure μ_ε ν_ε) := by
  refine ⟨hS, hT, hbound, ?_⟩
  simpa only [splitPosMass_sub_splitNegMass] using thm_noiseImpact_deterministic hS hT

/-- Uniform-in-`\sigma` Gaussian rescaling mass-imbalance impact theorem: for every `δ ∈ (0, 1)`,
there exist explicit constants `N₀ > 0` and `M > 0` depending only on `δ` such that for all
`n ≥ N₀`, all noise scales `σ > 0`, and all equal-sum images `μ, ν : TorusGrid n → ℝ` perturbed by
independent i.i.d. `N(0, σ²)` pixel noises, with probability at least `1 - δ` both noisy split
masses are strictly positive, the relative mass imbalance `Δ = (C_S - C_T) / C_T` satisfies
`|Δ| ≤ M * (1 / n)`, and the rescaled `W_1` Kantorovich–Rubinstein identity holds. -/
theorem thm_noiseImpact {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (N₀ : ℕ) (M : ℝ), 0 < N₀ ∧ 0 < M ∧
      ∀ {n : ℕ} {σ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {μ ν : TorusGrid n → ℝ} {ε_μ ε_ν : Ω → EuclideanSpace ℝ (TorusGrid n)},
        N₀ ≤ n → 0 < σ →
        ∑ x : TorusGrid n, μ x = ∑ x : TorusGrid n, ν x →
        IndepFun ε_μ ε_ν P →
        HasLaw ε_μ (iidGaussianGrid n σ) P →
        HasLaw ε_ν (iidGaussianGrid n σ) P →
        1 - δ ≤ P.real {ω |
          let μ_ε : TorusGrid n → ℝ := fun x ↦ μ x + ε_μ ω x
          let ν_ε : TorusGrid n → ℝ := fun x ↦ ν x + ε_ν ω x
          let Δ : ℝ := (splitPosMass μ_ε ν_ε - splitNegMass μ_ε ν_ε) / splitNegMass μ_ε ν_ε
          0 < splitPosMass μ_ε ν_ε ∧ 0 < splitNegMass μ_ε ν_ε ∧ |Δ| ≤ M * (1 / (n : ℝ)) ∧
            (TauCeti.wassersteinEDist 1 (rescaledSplitPosMeasure μ_ε ν_ε)
                (rescaledSplitNegMeasure μ_ε ν_ε)).toReal =
              (splitPosMass μ_ε ν_ε)⁻¹ *
                ⨆ f : {f : TorusGrid n → ℝ // LipschitzWith 1 f},
                  (∫ x, f.1 x ∂splitPosPartMeasure μ_ε ν_ε -
                    (1 + Δ) * ∫ x, f.1 x ∂splitNegPartMeasure μ_ε ν_ε)} := by
  let cpi : ℝ := √(2 / Real.pi)
  have hcpi_pos : 0 < cpi := Real.sqrt_pos.2 (by positivity)
  let N₀ : ℕ := Nat.ceil (4 / (δ * cpi)) + 1
  let M : ℝ := 4 / (δ * cpi)
  refine ⟨N₀, M, Nat.succ_pos _, by positivity, ?_⟩
  intro n σ Ω _ P μ ν ε_μ ε_ν hn_ge hσ hsum hindep hεμ hεν
  have _ : IsProbabilityMeasure P := hεμ.isProbabilityMeasure
  have hn_gt : 4 / (δ * cpi) < (n : ℝ) := by
    have h1 : 4 / (δ * cpi) ≤ (Nat.ceil (4 / (δ * cpi)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 / (δ * cpi)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_ge
    linarith
  have hn : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  let S : Ω → ℝ := fun ω ↦ splitPosMass (fun x ↦ μ x + ε_μ ω x) (fun x ↦ ν x + ε_ν ω x)
  let T : Ω → ℝ := fun ω ↦ splitNegMass (fun x ↦ μ x + ε_μ ω x) (fun x ↦ ν x + ε_ν ω x)
  let D : Ω → ℝ := fun ω ↦ S ω - T ω
  obtain ⟨hT_mem, _, hvar_T⟩ := splitNegMass_sum_stats μ ν hindep hεμ hεν
  have hD_law := hasLaw_total_mass_imbalance_iidGaussianGrid hsum hindep hεμ hεν
  have hD_mem : MemLp D 2 P := hD_law.memLp (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)
  have hS_mem : MemLp S 2 P := (show S = D + T from by funext ω; simp [D]) ▸ hD_mem.add hT_mem
  have hmean_eq : ∫ ω, S ω ∂P = ∫ ω, T ω ∂P := by
    have h0 : ∫ ω, D ω ∂P = 0 := by rw [hD_law.integral_eq, integral_id_gaussianReal]
    have h1 := integral_sub (hS_mem.integrable (by norm_num)) (hT_mem.integrable (by norm_num))
    change ∫ ω, D ω ∂P = ∫ ω, S ω ∂P - ∫ ω, T ω ∂P at h1
    linarith
  have hint_T : (n : ℝ) ^ 2 * cpi * σ ≤ ∫ ω, T ω ∂P := by
    have hsum_ST : (fun ω ↦ S ω + T ω) = fun ω ↦
        ∑ x : TorusGrid n, (|μ x + ε_μ ω x| + |ν x + ε_ν ω x|) := by
      funext ω; exact splitPosMass_add_splitNegMass _ _
    have hint_x (x : TorusGrid n) :
        Integrable (fun ω ↦ |μ x + ε_μ ω x| + |ν x + ε_ν ω x|) P :=
      ((integrable_const (μ x)).add (((HasLaw.eval_iidGaussianGrid hεμ x).memLp
        (memLp_id_gaussianReal' 1 (by simp))).integrable le_rfl)).abs.add
        ((integrable_const (ν x)).add (((HasLaw.eval_iidGaussianGrid hεν x).memLp
          (memLp_id_gaussianReal' 1 (by simp))).integrable le_rfl)).abs
    have hpt (x : TorusGrid n) : 2 * cpi * σ ≤ ∫ ω, (|μ x + ε_μ ω x| + |ν x + ε_ν ω x|) ∂P := by
      have h1 : Integrable (fun ω ↦ |μ x + ε_μ ω x|) P :=
        ((integrable_const (μ x)).add (((HasLaw.eval_iidGaussianGrid hεμ x).memLp
          (memLp_id_gaussianReal' 1 (by simp))).integrable le_rfl)).abs
      have h2 : Integrable (fun ω ↦ |ν x + ε_ν ω x|) P :=
        ((integrable_const (ν x)).add (((HasLaw.eval_iidGaussianGrid hεν x).memLp
          (memLp_id_gaussianReal' 1 (by simp))).integrable le_rfl)).abs
      rw [integral_add h1 h2]
      linarith [le_integral_abs_add_gaussian hσ.le (HasLaw.eval_iidGaussianGrid hεμ x) (μ x),
        le_integral_abs_add_gaussian hσ.le (HasLaw.eval_iidGaussianGrid hεν x) (ν x)]
    have hmean_add : 2 * (n : ℝ) ^ 2 * cpi * σ ≤ ∫ ω, (S ω + T ω) ∂P := by
      rw [hsum_ST, integral_finsetSum Finset.univ fun x _ ↦ hint_x x]
      calc 2 * (n : ℝ) ^ 2 * cpi * σ = ∑ _x : TorusGrid n, (2 * cpi * σ) := by
            simp [fintype_card_torusGrid]; ring
        _ ≤ ∑ x : TorusGrid n, ∫ ω, (|μ x + ε_μ ω x| + |ν x + ε_ν ω x|) ∂P :=
            Finset.sum_le_sum fun x _ ↦ hpt x
    rw [integral_add (hS_mem.integrable (by norm_num)) (hT_mem.integrable (by norm_num)),
      hmean_eq] at hmean_add
    linarith
  let E1 : Set Ω := {ω | (cpi / 2) * (n : ℝ) ^ 2 * σ ≤ |T ω - ∫ x, T x ∂P|}
  let E2 : Set Ω := {ω | (2 / δ) * σ * (n : ℝ) < |D ω|}
  have hE1 : P.real E1 ≤ δ / 2 := by
    have hcheb := meas_ge_le_variance_div_sq hT_mem
      (by positivity : 0 < (cpi / 2) * (n : ℝ) ^ 2 * σ)
    have hle : P.real E1 ≤ Var[T; P] / ((cpi / 2) * (n : ℝ) ^ 2 * σ) ^ 2 := by
      calc P.real E1
          ≤ (ENNReal.ofReal (Var[T; P] / ((cpi / 2) * (n : ℝ) ^ 2 * σ) ^ 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
        _ = Var[T; P] / ((cpi / 2) * (n : ℝ) ^ 2 * σ) ^ 2 :=
            ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
    have hdiv : Var[T; P] / ((cpi / 2) * (n : ℝ) ^ 2 * σ) ^ 2 ≤ (8 / cpi ^ 2) / (n : ℝ) ^ 2 := by
      calc Var[T; P] / ((cpi / 2) * (n : ℝ) ^ 2 * σ) ^ 2
          ≤ (2 * (n : ℝ) ^ 2 * σ ^ 2) / ((cpi / 2) * (n : ℝ) ^ 2 * σ) ^ 2 :=
            div_le_div_of_nonneg_right hvar_T (sq_nonneg _)
        _ = (8 / cpi ^ 2) / (n : ℝ) ^ 2 := by
            field_simp [hcpi_pos.ne', hn_pos.ne', hσ.ne']; ring
    have hn_sq : 16 / (δ ^ 2 * cpi ^ 2) < (n : ℝ) ^ 2 := by
      have hpw := pow_lt_pow_left₀ hn_gt (by positivity) two_ne_zero
      have heq : (4 / (δ * cpi)) ^ 2 = 16 / (δ ^ 2 * cpi ^ 2) := by ring
      linarith
    have hbound : (8 / cpi ^ 2) / (n : ℝ) ^ 2 ≤ δ ^ 2 / 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
      have h2 := mul_lt_mul_of_pos_left hn_sq (by positivity : 0 < δ ^ 2 / 2)
      have h3 : (δ ^ 2 / 2) * (16 / (δ ^ 2 * cpi ^ 2)) = 8 / cpi ^ 2 := by
        field_simp [hδ0.ne', hcpi_pos.ne']; ring
      linarith
    have hδsq : δ ^ 2 / 2 ≤ δ / 2 := by nlinarith
    exact hle.trans (hdiv.trans (hbound.trans hδsq))
  refine prob_compl_union_ge hE1 (imbalance_bad_prob_le hσ.le hδ0 hδ1 hn hD_law) fun ω hω ↦ ?_
  have h1 : |T ω - ∫ x, T x ∂P| < (cpi / 2) * (n : ℝ) ^ 2 * σ :=
    lt_of_not_ge fun h ↦ hω (Or.inl h)
  have hD_le : |D ω| ≤ (2 / δ) * σ * (n : ℝ) := le_of_not_gt fun h ↦ hω (Or.inr h)
  have hT_low : (cpi / 2) * (n : ℝ) ^ 2 * σ < T ω := by
    have := (abs_lt.1 h1).1
    linarith
  have hT_pos : 0 < T ω := lt_trans (by positivity) hT_low
  have hgap : (2 / δ) * σ * (n : ℝ) < (cpi / 2) * (n : ℝ) ^ 2 * σ := by
    have hmul : 2 / δ < (cpi / 2) * (n : ℝ) := by
      have h := mul_lt_mul_of_pos_left hn_gt (by positivity : 0 < cpi / 2)
      have heq : (cpi / 2) * (4 / (δ * cpi)) = 2 / δ := by
        field_simp [hδ0.ne', hcpi_pos.ne']; ring
      linarith
    calc (2 / δ) * σ * (n : ℝ) = (2 / δ) * (σ * (n : ℝ)) := by ring
      _ < ((cpi / 2) * (n : ℝ)) * (σ * (n : ℝ)) := mul_lt_mul_of_pos_right hmul (by positivity)
      _ = (cpi / 2) * (n : ℝ) ^ 2 * σ := by ring
  have hS_pos : 0 < S ω := by
    have hS_eq : S ω = T ω + D ω := by dsimp only [D]; ring
    linarith [(abs_le.1 hD_le).1]
  have hΔ_le : |D ω / T ω| ≤ M * (1 / (n : ℝ)) := by
    rw [abs_div, abs_of_pos hT_pos]
    calc |D ω| / T ω
        ≤ ((2 / δ) * σ * (n : ℝ)) / ((cpi / 2) * (n : ℝ) ^ 2 * σ) :=
          div_le_div₀ (by positivity) hD_le (by positivity) hT_low.le
      _ = M * (1 / (n : ℝ)) := by
          dsimp only [M]; field_simp [hδ0.ne', hcpi_pos.ne', hσ.ne', hn_pos.ne']; ring
  exact noiseImpact_event_conclusion hS_pos hT_pos hΔ_le

/-- Companion `O_p(\sigma n)` bound on the total noisy split-mass imbalance
`∑_x (S_{\mu_\varepsilon, \nu_\varepsilon}(x) - T_{\mu_\varepsilon, \nu_\varepsilon}(x))` for
equal-sum images perturbed by independent i.i.d. `N(0, σ²)` pixel noises. -/
theorem thm_noiseImpact_mass_imbalance {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ M > 0,
      ∀ {n : ℕ} {σ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {μ ν : TorusGrid n → ℝ} {ε_μ ε_ν : Ω → EuclideanSpace ℝ (TorusGrid n)},
        0 < n → 0 ≤ σ →
        ∑ x : TorusGrid n, μ x = ∑ x : TorusGrid n, ν x →
        IndepFun ε_μ ε_ν P →
        HasLaw ε_μ (iidGaussianGrid n σ) P →
        HasLaw ε_ν (iidGaussianGrid n σ) P →
        1 - δ ≤ P.real {ω |
          let μ_ε : TorusGrid n → ℝ := fun x ↦ μ x + ε_μ ω x
          let ν_ε : TorusGrid n → ℝ := fun x ↦ ν x + ε_ν ω x
          |splitPosMass μ_ε ν_ε - splitNegMass μ_ε ν_ε| ≤ M * (σ * (n : ℝ))} := by
  refine ⟨2 / δ, by positivity, ?_⟩
  intro n σ Ω _ P μ ν ε_μ ε_ν hn hσ hsum hindep hεμ hεν
  have _ : IsProbabilityMeasure P := hεμ.isProbabilityMeasure
  let D : Ω → ℝ := fun ω ↦
    splitPosMass (fun x ↦ μ x + ε_μ ω x) (fun x ↦ ν x + ε_ν ω x) -
      splitNegMass (fun x ↦ μ x + ε_μ ω x) (fun x ↦ ν x + ε_ν ω x)
  have hD_law : HasLaw D (gaussianReal 0 (2 * σ ^ 2 * (n : ℝ) ^ 2).toNNReal) P :=
    hasLaw_total_mass_imbalance_iidGaussianGrid hsum hindep hεμ hεν
  have hbad : P.real {ω | (2 / δ) * σ * (n : ℝ) < |D ω|} ≤ δ / 2 :=
    imbalance_bad_prob_le hσ hδ0 hδ1 hn hD_law
  refine prob_compl_union_ge hbad hbad fun ω hω ↦ ?_
  have hle : |D ω| ≤ (2 / δ) * σ * (n : ℝ) := le_of_not_gt fun h ↦ hω (Or.inl h)
  exact hle.trans_eq (mul_assoc _ _ _)

/-- Uniqueness of the relative mass-imbalance factor `r = (C_S - C_T) / C_T` in the rescaling
Kantorovich–Rubinstein identity (`Papers.arxiv_2510_01015.thm_noiseImpact_deterministic` and
`Papers.arxiv_2510_01015.thm_noiseImpact`): whenever `0 < splitPosMass μ_ε ν_ε` and
`0 < splitNegMass μ_ε ν_ε`, testing constant `1`-Lipschitz functions `x ↦ c` shows that for any
`r ≠ (C_S - C_T) / C_T`, the `1`-Lipschitz functional `f ↦ ∫ f dS - (1 + r) ∫ f dT` is unbounded
above. -/
theorem rescaling_unbalanced_sup_unbounded {n : ℕ}
    {μ_ε ν_ε : TorusGrid n → ℝ}
    (hS : 0 < splitPosMass μ_ε ν_ε) (hT : 0 < splitNegMass μ_ε ν_ε)
    {r : ℝ} (hr : r ≠ (splitPosMass μ_ε ν_ε - splitNegMass μ_ε ν_ε) / splitNegMass μ_ε ν_ε) :
    ¬ BddAbove (Set.range fun f : {f : TorusGrid n → ℝ // LipschitzWith 1 f} ↦
      ∫ x, f.1 x ∂splitPosPartMeasure μ_ε ν_ε -
        (1 + r) * ∫ x, f.1 x ∂splitNegPartMeasure μ_ε ν_ε) := by
  let δ : ℝ := splitPosMass μ_ε ν_ε - (1 + r) * splitNegMass μ_ε ν_ε
  have hδ : δ ≠ 0 := by
    intro h0
    apply hr
    dsimp only [δ] at h0
    field_simp [hT.ne']
    linarith
  have hS_int (c : ℝ) : ∫ _x : TorusGrid n, c ∂splitPosPartMeasure μ_ε ν_ε =
      c * splitPosMass μ_ε ν_ε := by
    rw [integral_const, measureReal_def, splitPosPartMeasure_univ,
      ENNReal.toReal_ofReal hS.le, smul_eq_mul, mul_comm]
  have hT_int (c : ℝ) : ∫ _x : TorusGrid n, c ∂splitNegPartMeasure μ_ε ν_ε =
      c * splitNegMass μ_ε ν_ε := by
    rw [integral_const, measureReal_def, splitNegPartMeasure_univ,
      ENNReal.toReal_ofReal hT.le, smul_eq_mul, mul_comm]
  rintro ⟨B, hB⟩
  let c : ℝ := (B + 1) / δ
  let f_c : {f : TorusGrid n → ℝ // LipschitzWith 1 f} :=
    ⟨fun _ ↦ c, (LipschitzWith.const c).weaken zero_le_one⟩
  have hle : ∫ x, f_c.1 x ∂splitPosPartMeasure μ_ε ν_ε -
      (1 + r) * ∫ x, f_c.1 x ∂splitNegPartMeasure μ_ε ν_ε ≤ B := hB ⟨f_c, rfl⟩
  have hval : ∫ x, f_c.1 x ∂splitPosPartMeasure μ_ε ν_ε -
      (1 + r) * ∫ x, f_c.1 x ∂splitNegPartMeasure μ_ε ν_ε = B + 1 := by
    dsimp only [f_c]
    rw [hS_int c, hT_int c]
    calc c * splitPosMass μ_ε ν_ε - (1 + r) * (c * splitNegMass μ_ε ν_ε)
        = c * δ := by dsimp only [δ]; ring
      _ = B + 1 := div_mul_cancel₀ (B + 1) hδ
  linarith

end GaussianNoiseImpact

/-! ### 2. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma exists_distinct_dirac_images {n : ℕ} (hn : 2 ≤ n) :
    ∃ μ ν : TorusGrid n → ℝ,
      μ ≠ ν ∧
      (∀ x : TorusGrid n, 0 ≤ μ x) ∧ (∀ x : TorusGrid n, 0 ≤ ν x) ∧
      ∑ x : TorusGrid n, μ x = 1 ∧ ∑ x : TorusGrid n, ν x = 1 := by
  let x0 : TorusGrid n := torusGridEquiv n (⟨0, by omega⟩, ⟨0, by omega⟩)
  let x1 : TorusGrid n := torusGridEquiv n (⟨1, by omega⟩, ⟨0, by omega⟩)
  have hx01 : x0 ≠ x1 := fun h ↦
    Nat.zero_ne_one (congrArg (fun p : Fin n × Fin n ↦ p.1.1) ((torusGridEquiv n).injective h))
  let μ : TorusGrid n → ℝ := fun x ↦ if x = x0 then 1 else 0
  let ν : TorusGrid n → ℝ := fun x ↦ if x = x1 then 1 else 0
  have hμν : μ ≠ ν := by
    intro h
    have hval : μ x0 = ν x0 := congrFun h x0
    have hμ0 : μ x0 = 1 := ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc
    have hν0 : ν x0 = 0 := ite_eq_right_iff.mpr fun hc ↦ absurd hc hx01
    linarith
  refine ⟨μ, ν, hμν, fun x ↦ by dsimp only [μ]; split_ifs <;> norm_num,
    fun x ↦ by dsimp only [ν]; split_ifs <;> norm_num,
    Fintype.sum_ite_eq' x0 (fun _ ↦ (1 : ℝ)), Fintype.sum_ite_eq' x1 (fun _ ↦ (1 : ℝ))⟩

/-- End-to-end non-vacuity witness for `Papers.arxiv_2510_01015.thm_noiseImpact`:
1. On `Papers.arxiv_2510_01015.TorusGrid 2`, two distinct Dirac probability images `μ ≠ ν`
   satisfy `∑ x, μ x = 1 = ∑ x, ν x`, `splitPosMass μ ν = 1`, `splitNegMass μ ν = 1`, and
   probability normalization of both rescaled split measures.
2. Instantiating `Papers.arxiv_2510_01015.thm_noiseImpact` at `δ = 1 / 2` and `σ = 1` produces
   `n > 0`, `M > 0`, and distinct equal-sum probability images `μ ≠ ν` on `TorusGrid n` such that
   on the canonical product space `(iidGaussianGrid n 1).prod (iidGaussianGrid n 1)`, the
   rescaled `W_1` dual identity with `|Δ| ≤ M * (1 / n)` holds with probability at least `1 / 2`.
-/
theorem rescaling_torusGrid_two_witness :
    (∃ μ ν : TorusGrid 2 → ℝ,
      μ ≠ ν ∧
      (∀ x : TorusGrid 2, 0 ≤ μ x) ∧ (∀ x : TorusGrid 2, 0 ≤ ν x) ∧
      ∑ x : TorusGrid 2, μ x = 1 ∧ ∑ x : TorusGrid 2, ν x = 1 ∧
      splitPosMass μ ν = 1 ∧ splitNegMass μ ν = 1 ∧
      IsProbabilityMeasure (rescaledSplitPosMeasure μ ν) ∧
      IsProbabilityMeasure (rescaledSplitNegMeasure μ ν)) ∧
    (∃ (n : ℕ) (M : ℝ) (μ ν : TorusGrid n → ℝ),
      0 < n ∧ 0 < M ∧ μ ≠ ν ∧
      (∀ x : TorusGrid n, 0 ≤ μ x) ∧ (∀ x : TorusGrid n, 0 ≤ ν x) ∧
      ∑ x : TorusGrid n, μ x = 1 ∧ ∑ x : TorusGrid n, ν x = 1 ∧
      let Q := iidGaussianGrid n 1
      let P := Q.prod Q
      (1 / 2 : ℝ) ≤ P.real {ω |
        let μ_ε : TorusGrid n → ℝ := fun x ↦ μ x + ω.1 x
        let ν_ε : TorusGrid n → ℝ := fun x ↦ ν x + ω.2 x
        let Δ : ℝ := (splitPosMass μ_ε ν_ε - splitNegMass μ_ε ν_ε) / splitNegMass μ_ε ν_ε
        0 < splitPosMass μ_ε ν_ε ∧ 0 < splitNegMass μ_ε ν_ε ∧ |Δ| ≤ M * (1 / (n : ℝ)) ∧
          (TauCeti.wassersteinEDist 1 (rescaledSplitPosMeasure μ_ε ν_ε)
              (rescaledSplitNegMeasure μ_ε ν_ε)).toReal =
            (splitPosMass μ_ε ν_ε)⁻¹ *
              ⨆ f : {f : TorusGrid n → ℝ // LipschitzWith 1 f},
                (∫ x, f.1 x ∂splitPosPartMeasure μ_ε ν_ε -
                  (1 + Δ) * ∫ x, f.1 x ∂splitNegPartMeasure μ_ε ν_ε)}) := by
  constructor
  · obtain ⟨μ, ν, hμν, hμ_nn, hν_nn, hμ_sum, hν_sum⟩ :=
      exists_distinct_dirac_images (n := 2) le_rfl
    have hS : splitPosMass μ ν = 1 := by
      rw [splitPosMass_def]
      have hterm (x : TorusGrid 2) : max (μ x) 0 + max (-ν x) 0 = μ x := by
        rw [max_eq_left (hμ_nn x), max_eq_right (neg_nonpos.2 (hν_nn x)), add_zero]
      simp only [hterm, hμ_sum]
    have hT : splitNegMass μ ν = 1 := by
      rw [splitNegMass_def]
      have hterm (x : TorusGrid 2) : max (ν x) 0 + max (-μ x) 0 = ν x := by
        rw [max_eq_left (hν_nn x), max_eq_right (neg_nonpos.2 (hμ_nn x)), add_zero]
      simp only [hterm, hν_sum]
    exact ⟨μ, ν, hμν, hμ_nn, hν_nn, hμ_sum, hν_sum, hS, hT,
      isProbabilityMeasure_rescaledSplitPosMeasure (by linarith),
      isProbabilityMeasure_rescaledSplitNegMeasure (by linarith)⟩
  · obtain ⟨N₀, M, _, hM, hthm⟩ := thm_noiseImpact (δ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    let n : ℕ := max N₀ 2
    have hn2 : 2 ≤ n := le_max_right N₀ 2
    obtain ⟨μ, ν, hμν, hμ_nn, hν_nn, hμ_sum, hν_sum⟩ := exists_distinct_dirac_images hn2
    let E := EuclideanSpace ℝ (TorusGrid n)
    let Q := iidGaussianGrid n 1
    let P := Q.prod Q
    have hind : IndepFun (Prod.fst : E × E → E) Prod.snd P :=
      indepFun_prod measurable_id measurable_id
    have hlaw1 : HasLaw (Prod.fst : E × E → E) Q P :=
      (measurePreserving_fst (μ := Q) (ν := Q)).hasLaw
    have hlaw2 : HasLaw (Prod.snd : E × E → E) Q P :=
      (measurePreserving_snd (μ := Q) (ν := Q)).hasLaw
    have hprob := hthm (n := n) (σ := 1) (P := P) (μ := μ) (ν := ν)
      (ε_μ := Prod.fst) (ε_ν := Prod.snd)
      (le_max_left N₀ 2) zero_lt_one (hμ_sum.trans hν_sum.symm) hind hlaw1 hlaw2
    rw [show (1 : ℝ) - (1 / 2 : ℝ) = (1 / 2 : ℝ) by norm_num] at hprob
    exact ⟨n, M, μ, ν, by omega, hM, hμν, hμ_nn, hν_nn, hμ_sum, hν_sum, hprob⟩

/-- Sharpness witness for `Papers.arxiv_2510_01015.thm_noiseImpact` on
`Papers.arxiv_2510_01015.TorusGrid 2`: at zero noise (`σ = 0`) with zero clean images, both
`splitPosMass` and `splitNegMass` vanish so `rescaledSplitPosMeasure` is not a probability measure,
showing the strict noise positivity assumption `0 < σ` cannot be dropped; moreover, for every
`ε > 0`, the constant images `μ = ν = fun _ ↦ ε` have all pixels nonzero yet clean split mass
`4 * ε → 0`. -/
theorem rescaling_small_signal_sharpness :
    (∀ ε : ℝ, 0 < ε →
      let μ : TorusGrid 2 → ℝ := fun _ ↦ ε
      (∀ x : TorusGrid 2, μ x ≠ 0) ∧ splitNegMass μ μ = 4 * ε) ∧
    (splitPosMass (0 : TorusGrid 2 → ℝ) 0 = 0 ∧
      splitNegMass (0 : TorusGrid 2 → ℝ) 0 = 0 ∧
      ¬ IsProbabilityMeasure (rescaledSplitPosMeasure (0 : TorusGrid 2 → ℝ) 0)) := by
  constructor
  · intro ε hε μ
    refine ⟨fun _ ↦ hε.ne', ?_⟩
    rw [splitNegMass_def]
    have hterm (x : TorusGrid 2) : max (μ x) 0 + max (-μ x) 0 = ε := by
      simp [μ, hε.le, neg_nonpos.2 hε.le]
    simp only [hterm, Finset.sum_const, Finset.card_univ, fintype_card_torusGrid, nsmul_eq_mul]
    norm_num
  · have hS0 : splitPosMass (0 : TorusGrid 2 → ℝ) 0 = 0 := by simp [splitPosMass_def]
    have hT0 : splitNegMass (0 : TorusGrid 2 → ℝ) 0 = 0 := by simp [splitNegMass_def]
    refine ⟨hS0, hT0, fun hprob ↦ ?_⟩
    have huniv := hprob.measure_univ
    rw [rescaledSplitPosMeasure_apply, splitPosPartMeasure_univ, hS0, ENNReal.ofReal_zero] at huniv
    simp at huniv

end Witnesses

end Papers.arxiv_2510_01015
