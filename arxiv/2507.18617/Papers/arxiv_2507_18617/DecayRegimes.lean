module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nachiket Karve, Nathan Rose, David
   Campbell, "Diffusion as a Signature of Chaos", arXiv:2507.18617 (v2),
   https://arxiv.org/abs/2507.18617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18617.HarmonicDecay
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Decay Regimes and Diffusion Exponent Classification

This module formalizes the decay-rate consequences of Appendix C.2 (`\label{app_weakMixing}`,
`main.tex:806–810`) and the diffusion-exponent regime classification of Section 3
(`\label{tab_class}`) of Karve, Rose, and Campbell:

1. **Weak-chaos and strong-chaos scaling regimes** (`main.tex:806–810`):
   - `Papers.arxiv_2507_18617.strongChaos_linear_asymptotics_of_poly_decay`:
     linear asymptotic scaling of $\langle \sigma_N^2 \rangle$ with slope $C_0(O, O) / 6$ when
     $|\bar{C}_r(O, O)| \le K / r^\alpha$ ($\alpha > 1$).
   - `Papers.arxiv_2507_18617.weakChaos_linear_bound_of_averaged_decay_one` and
     `Papers.arxiv_2507_18617.weakChaos_superlinear_bound_of_poly_decay`:
     $\mathcal{O}(N)$ and $\mathcal{O}(N^{2-\alpha})$ upper bounds for $\alpha = 1$ and
     $\alpha < 1$.
   - `Papers.arxiv_2507_18617.strongChaos_linear_asymptotics_of_autocorr_poly_decay`:
     linear scaling with slope $\frac{1}{6}(C_0 + 2 \sum_{r=1}^\infty C_r)$ when
     $|C_r(O, O)| \le K / r^\alpha$ ($\alpha > 1$).
   - `Papers.arxiv_2507_18617.weakChaos_log_bound_of_autocorr_decay_one` and
     `Papers.arxiv_2507_18617.weakChaos_superlinear_bound_of_autocorr_poly_decay`:
     $\mathcal{O}(N \ln N)$ and $\mathcal{O}(N^{2-\alpha})$ bounds under pointwise autocorrelation
     decay $|C_r(O, O)| \le K / r^\alpha$ ($\alpha = 1$ and $\alpha < 1$).
   - `Papers.arxiv_2507_18617.exponential_decay_linear_asymptotics`:
     linear scaling $\langle \sigma_N^2 \rangle / N \to \frac{K}{6} \coth(\lambda/2)$ under
     exponential correlation decay $C_r(O, O) = K e^{-\lambda |r|}$.
2. **Diffusion exponent regime limits** (Section 3, Table 1):
   - `Papers.arxiv_2507_18617.tendsto_diffusionExponent_neg_one_of_bounds`
     (dissipative $\gamma = -1$)
   - `Papers.arxiv_2507_18617.tendsto_diffusionExponent_zero_of_tendsto_pos`
     (regular $\gamma = 0$)
   - `Papers.arxiv_2507_18617.tendsto_diffusionExponent_one_of_linear` (strong chaos $\gamma = 1$)
   - `Papers.arxiv_2507_18617.strongChaos_diffusionExponent_of_poly_decay`,
     `Papers.arxiv_2507_18617.strongChaos_diffusionExponent_of_exp_decay`, and
     `Papers.arxiv_2507_18617.weakChaos_diffusionExponent_eventually_le`.

## Source correspondence

- `main.tex`, Section 3 (`\label{tab_class}`, `main.tex:253–264`) and
  Appendix C.2 (`\label{app_weakMixing}`, `main.tex:806–810`).
-/

open Asymptotics Filter MeasureTheory Topology

namespace Papers.arxiv_2507_18617

public section

private lemma sum_Icc_int_split_local (g : ℤ → ℝ) (N : ℕ) :
    ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g r =
      g 0 + ∑ r ∈ Finset.Icc 1 N, (g (r : ℤ) + g (-(r : ℤ))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hset :
        Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert (-((N + 1 : ℕ) : ℤ))
            (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1 : (-((N + 1 : ℕ) : ℤ)) ∉
        insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have h2 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert h1, Finset.sum_insert h2, ih, Finset.sum_Icc_succ_top (by omega)]
    ring

private lemma sum_Icc_int_even_local (g : ℤ → ℝ) (hg : ∀ r : ℤ, g (-r) = g r) (N : ℕ) :
    ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g r =
      g 0 + 2 * ∑ r ∈ Finset.Icc 1 N, g (r : ℤ) := by
  rw [sum_Icc_int_split_local]
  simp only [hg, ← two_mul, Finset.mul_sum]

/-- **Strong chaos linear scaling**: when $|\bar{C}_r(O, O)| \le K / r^\alpha$ with $\alpha > 1$,
the mean drift variance grows asymptotically linearly with slope $C_0(O, O) / 6$. -/
theorem strongChaos_linear_asymptotics_of_poly_decay {M : Type*} [MeasurableSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ] {f : M → M} (hf : Ergodic f μ)
    {O : M → ℝ} (hO : MemLp O 2 μ) {K α : ℝ} (hK : 0 ≤ K) (hα : 1 < α)
    (hdecay : ∀ r : ℕ, 1 ≤ r → |averagedAutocorrelation μ f O r| ≤ K / ((r : ℝ) ^ α)) :
    Tendsto (fun N : ℕ ↦ meanDriftVar μ f O N / (N : ℝ)) atTop
      (𝓝 (observableAutocorrelation μ f O O 0 / 6)) := by
  have hdecomp :
      (fun N : ℕ ↦ meanDriftVar μ f O N / (N : ℝ)) =
        fun N : ℕ ↦
          (((N : ℝ) * ((N : ℝ) + 2)) / (6 * ((N : ℝ) + 1)) *
              observableAutocorrelation μ f O O 0) / (N : ℝ) +
            (∑ r ∈ Finset.Icc 1 N,
              ((r : ℝ) * ((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) /
                (((N : ℝ) + 1) ^ 2) * averagedAutocorrelation μ f O r) / (N : ℝ) := by
    ext N
    rw [fluctuation_dissipation_relation hf hO N]
    simp_rw [← fdrWeight_def]
    rw [fdr_eq_averagedAutocorrelation μ f O N, add_div]
  have h0 : observableAutocorrelation μ f O O 0 / 6 + 0 =
      observableAutocorrelation μ f O O 0 / 6 := add_zero _
  rw [hdecomp, ← h0]
  refine Tendsto.add ?_ ?_
  · have hlim1 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 2) / ((N : ℝ) + 1)) atTop (𝓝 1) := by
      have heq : ∀ᶠ N : ℕ in atTop,
          ((N : ℝ) + 2) / ((N : ℝ) + 1) = 1 + 1 / ((N : ℝ) + 1) := by
        filter_upwards [eventually_ge_atTop 1] with N _
        have : (N : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      have hc : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      rw [tendsto_congr' heq]
      simpa only [add_zero] using hc.add tendsto_one_div_add_atTop_nhds_zero_nat
    have heq2 : ∀ᶠ N : ℕ in atTop,
        (((N : ℝ) * ((N : ℝ) + 2)) / (6 * ((N : ℝ) + 1)) *
            observableAutocorrelation μ f O O 0) / (N : ℝ) =
          (((N : ℝ) + 2) / ((N : ℝ) + 1)) * (observableAutocorrelation μ f O O 0 / 6) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [tendsto_congr' heq2]
    simpa using hlim1.mul_const (observableAutocorrelation μ f O O 0 / 6)
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero'
      (g := fun N : ℕ ↦
        K * (Harmonic.genHarmonic N (α - 1) +
          1 / (((N : ℝ) + 1) ^ 2) * Harmonic.genHarmonic N (α - 3)) / (N : ℝ))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hNpos]
      refine div_le_div_of_nonneg_right ?_ hNpos.le
      refine (weaklyMixing_poly_decay_bound μ f O N (fun r hr ↦
        hdecay r (Finset.mem_Icc.mp hr).1)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hK
      have h1 : (N : ℝ) / ((N : ℝ) + 1) * Harmonic.genHarmonic N (α - 1) ≤
          Harmonic.genHarmonic N (α - 1) :=
        mul_le_of_le_one_left (Harmonic.genHarmonic_nonneg N _)
          (by rw [div_le_one (by positivity)]; linarith)
      have h2 : 0 ≤ (2 * (N : ℝ) + 1) / (((N : ℝ) + 1) ^ 2) *
          Harmonic.genHarmonic N (α - 2) :=
        mul_nonneg (by positivity) (Harmonic.genHarmonic_nonneg N _)
      linarith
    · have hterm1 : Tendsto (fun N : ℕ ↦ Harmonic.genHarmonic N (α - 1) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_genHarmonic_div_self_of_pos (by linarith)
      have hterm2 : Tendsto
          (fun N : ℕ ↦ (1 / (((N : ℝ) + 1) ^ 2) * Harmonic.genHarmonic N (α - 3)) / (N : ℝ))
          atTop (𝓝 0) := by
        by_cases hα3 : 3 ≤ α
        · refine squeeze_zero' (g := fun N : ℕ ↦ 1 / (((N : ℝ) + 1) ^ 2))
            (Eventually.of_forall fun N ↦ by
              have := Harmonic.genHarmonic_nonneg N (α - 3); positivity) ?_ ?_
          · filter_upwards [eventually_ge_atTop 1] with N hN
            have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
            calc
              (1 / (((N : ℝ) + 1) ^ 2) * Harmonic.genHarmonic N (α - 3)) / (N : ℝ)
                ≤ (1 / (((N : ℝ) + 1) ^ 2) * (N : ℝ)) / (N : ℝ) := by
                  gcongr; exact genHarmonic_le_self_of_nonneg (by linarith) N
              _ = 1 / (((N : ℝ) + 1) ^ 2) := by field_simp
          · have hbase : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)) atTop atTop :=
              tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
            have hbase' : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
              hbase.congr fun N ↦ by push_cast; rfl
            have hsq : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) ^ 2) atTop atTop :=
              (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hbase'
            exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsq
        · push Not at hα3
          refine squeeze_zero' (g := fun N : ℕ ↦ (N : ℝ) ^ (1 - α))
            (Eventually.of_forall fun N ↦ by
              have := Harmonic.genHarmonic_nonneg N (α - 3); positivity) ?_ ?_
          · filter_upwards [eventually_ge_atTop 1] with N hN
            have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
            have hN1 : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
            have hgh := genHarmonic_le_of_nonpos (by linarith : α - 3 ≤ 0) N
            have hnn := Harmonic.genHarmonic_nonneg N (α - 3)
            calc
              (1 / (((N : ℝ) + 1) ^ 2) * Harmonic.genHarmonic N (α - 3)) / (N : ℝ)
                ≤ (1 / ((N : ℝ) ^ 2) * ((N : ℝ) ^ (1 - (α - 3)))) / (N : ℝ) := by gcongr
              _ = (N : ℝ) ^ (-2 : ℝ) * (N : ℝ) ^ (1 - (α - 3)) * (N : ℝ) ^ (-1 : ℝ) := by
                  have hm2 : (N : ℝ) ^ (-2 : ℝ) = 1 / ((N : ℝ) ^ 2) := by
                    rw [Real.rpow_neg hNpos.le, one_div]; norm_cast
                  have hm1 : (N : ℝ) ^ (-1 : ℝ) = ((N : ℝ))⁻¹ := by
                    rw [Real.rpow_neg hNpos.le, Real.rpow_one]
                  rw [hm2, hm1, div_eq_mul_inv]
              _ = (N : ℝ) ^ (1 - α) := by
                  rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
                  congr 1; ring
          · have hlim := (tendsto_rpow_neg_atTop (by linarith : 0 < α - 1)).comp
              tendsto_natCast_atTop_atTop
            refine hlim.congr fun N ↦ ?_
            simp [neg_sub]
      have heq :
          (fun N : ℕ ↦
            K * (Harmonic.genHarmonic N (α - 1) +
              1 / (((N : ℝ) + 1) ^ 2) * Harmonic.genHarmonic N (α - 3)) / (N : ℝ)) =
            fun N : ℕ ↦ K * (Harmonic.genHarmonic N (α - 1) / (N : ℝ) +
              (1 / (((N : ℝ) + 1) ^ 2) * Harmonic.genHarmonic N (α - 3)) / (N : ℝ)) := by
        ext N; ring
      rw [heq]
      simpa only [add_zero, mul_zero] using (hterm1.add hterm2).const_mul K

/-- **Weak-chaos boundary linear upper bound**: when $|\bar{C}_r(O, O)| \le K / r$, the mean drift
variance satisfies $\langle \sigma_N^2 \rangle = \mathcal{O}(N)$. -/
theorem weakChaos_linear_bound_of_averaged_decay_one {M : Type*} [MeasurableSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ] {f : M → M} (hf : Ergodic f μ)
    {O : M → ℝ} (hO : MemLp O 2 μ) {K : ℝ} (hK : 0 ≤ K)
    (hdecay : ∀ r : ℕ, 1 ≤ r → |averagedAutocorrelation μ f O r| ≤ K / (r : ℝ)) :
    (fun N : ℕ ↦ meanDriftVar μ f O N) =O[atTop] (fun N : ℕ ↦ (N : ℝ)) := by
  refine IsBigO.of_bound (|observableAutocorrelation μ f O O 0| + 2 * K) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [fluctuation_dissipation_relation hf hO N]
  simp_rw [← fdrWeight_def]
  rw [fdr_eq_averagedAutocorrelation μ f O N, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hNpos]
  have hlead :
      |((N : ℝ) * ((N : ℝ) + 2)) / (6 * ((N : ℝ) + 1)) * observableAutocorrelation μ f O O 0| ≤
        |observableAutocorrelation μ f O O 0| * (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hcoeff : ((N : ℝ) * ((N : ℝ) + 2)) / (6 * ((N : ℝ) + 1)) ≤ (N : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith [mul_le_mul_of_nonneg_right hcoeff (abs_nonneg (observableAutocorrelation μ f O O 0)),
      mul_comm ((N : ℝ) * ((N : ℝ) + 2) / (6 * ((N : ℝ) + 1)))
        |observableAutocorrelation μ f O O 0|]
  have hrem :
      |∑ r ∈ Finset.Icc 1 N,
          ((r : ℝ) * ((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) *
            averagedAutocorrelation μ f O r| ≤ 2 * K * (N : ℝ) := by
    have hdec' :
        ∀ r ∈ Finset.Icc 1 N, |averagedAutocorrelation μ f O r| ≤ K / ((r : ℝ) ^ (1 : ℝ)) :=
      fun r hr ↦ by simpa using hdecay r (Finset.mem_Icc.mp hr).1
    refine (weaklyMixing_poly_decay_bound μ f O N hdec').trans ?_
    have h1 : (N : ℝ) / ((N : ℝ) + 1) * Harmonic.genHarmonic N (1 - 1) ≤ (N : ℝ) := by
      have hle1 : (N : ℝ) / ((N : ℝ) + 1) * Harmonic.genHarmonic N (1 - 1) ≤
          Harmonic.genHarmonic N 0 := by
        simpa using mul_le_of_le_one_left (Harmonic.genHarmonic_nonneg N 0)
          (by rw [div_le_one (by positivity)]; linarith)
      have hle2 : Harmonic.genHarmonic N 0 ≤ (N : ℝ) :=
        genHarmonic_le_self_of_nonneg le_rfl N
      exact hle1.trans hle2
    have h2 : 0 ≤ (2 * (N : ℝ) + 1) / (((N : ℝ) + 1) ^ 2) *
        Harmonic.genHarmonic N (1 - 2) :=
      mul_nonneg (by positivity) (Harmonic.genHarmonic_nonneg N _)
    have h3 : 1 / (((N : ℝ) + 1) ^ 2) * Harmonic.genHarmonic N (1 - 3) ≤ (N : ℝ) := by
      have hgh := genHarmonic_le_of_nonpos (by norm_num : (1 - 3 : ℝ) ≤ 0) N
      have hexp : (N : ℝ) ^ (1 - (1 - 3 : ℝ)) = (N : ℝ) ^ 3 := by norm_num
      rw [hexp] at hgh
      have hinv : 1 / (((N : ℝ) + 1) ^ 2) ≤ ((N : ℝ) ^ 2)⁻¹ := by
        rw [one_div]; gcongr; linarith
      calc
        1 / (((N : ℝ) + 1) ^ 2) * Harmonic.genHarmonic N (1 - 3)
          ≤ ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ 3 :=
            mul_le_mul hinv hgh (Harmonic.genHarmonic_nonneg N _) (by positivity)
        _ = (N : ℝ) := by have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'; field_simp
    calc
      K * ((N : ℝ) / ((N : ℝ) + 1) * Harmonic.genHarmonic N (1 - 1) -
          (2 * (N : ℝ) + 1) / (((N : ℝ) + 1) ^ 2) * Harmonic.genHarmonic N (1 - 2) +
          1 / (((N : ℝ) + 1) ^ 2) * Harmonic.genHarmonic N (1 - 3))
        ≤ K * ((N : ℝ) - 0 + (N : ℝ)) := by gcongr
      _ = 2 * K * (N : ℝ) := by ring
  calc
    |((N : ℝ) * ((N : ℝ) + 2)) / (6 * ((N : ℝ) + 1)) * observableAutocorrelation μ f O O 0 +
        ∑ r ∈ Finset.Icc 1 N,
          ((r : ℝ) * ((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) *
            averagedAutocorrelation μ f O r|
      ≤ |((N : ℝ) * ((N : ℝ) + 2)) / (6 * ((N : ℝ) + 1)) * observableAutocorrelation μ f O O 0| +
          |∑ r ∈ Finset.Icc 1 N,
            ((r : ℝ) * ((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) *
              averagedAutocorrelation μ f O r| := abs_add_le _ _
    _ ≤ |observableAutocorrelation μ f O O 0| * (N : ℝ) + 2 * K * (N : ℝ) := add_le_add hlead hrem
    _ = (|observableAutocorrelation μ f O O 0| + 2 * K) * (N : ℝ) := by ring

/-- **Weak chaos superlinear upper bound**: when $|\bar{C}_r(O, O)| \le K / r^\alpha$ with
$\alpha < 1$, $\langle \sigma_N^2 \rangle = \mathcal{O}(N^{2-\alpha})$. -/
theorem weakChaos_superlinear_bound_of_poly_decay {M : Type*} [MeasurableSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ] {f : M → M} (hf : Ergodic f μ)
    {O : M → ℝ} (hO : MemLp O 2 μ) {K α : ℝ} (hK : 0 ≤ K) (hα : α < 1)
    (hdecay : ∀ r : ℕ, 1 ≤ r → |averagedAutocorrelation μ f O r| ≤ K / ((r : ℝ) ^ α)) :
    (fun N : ℕ ↦ meanDriftVar μ f O N) =O[atTop] (fun N : ℕ ↦ (N : ℝ) ^ (2 - α)) := by
  refine IsBigO.of_bound (|observableAutocorrelation μ f O O 0| + 2 * K) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  rw [fluctuation_dissipation_relation hf hO N]
  simp_rw [← fdrWeight_def]
  rw [fdr_eq_averagedAutocorrelation μ f O N, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hNpos _)]
  have hlead :
      |((N : ℝ) * ((N : ℝ) + 2)) / (6 * ((N : ℝ) + 1)) * observableAutocorrelation μ f O O 0| ≤
        |observableAutocorrelation μ f O O 0| * (N : ℝ) ^ (2 - α) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hcoeff : ((N : ℝ) * ((N : ℝ) + 2)) / (6 * ((N : ℝ) + 1)) ≤ (N : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hpow : (N : ℝ) ≤ (N : ℝ) ^ (2 - α) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : (1 : ℝ) ≤ 2 - α)
    calc
      ((N : ℝ) * ((N : ℝ) + 2)) / (6 * ((N : ℝ) + 1)) * |observableAutocorrelation μ f O O 0|
        ≤ (N : ℝ) ^ (2 - α) * |observableAutocorrelation μ f O O 0| :=
          mul_le_mul_of_nonneg_right (hcoeff.trans hpow) (abs_nonneg _)
      _ = |observableAutocorrelation μ f O O 0| * (N : ℝ) ^ (2 - α) := mul_comm _ _
  have hrem :
      |∑ r ∈ Finset.Icc 1 N,
          ((r : ℝ) * ((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) *
            averagedAutocorrelation μ f O r| ≤
        2 * K * (N : ℝ) ^ (2 - α) := by
    refine (weaklyMixing_poly_decay_bound μ f O N (fun r hr ↦
      hdecay r (Finset.mem_Icc.mp hr).1)).trans ?_
    have h1 : (N : ℝ) / ((N : ℝ) + 1) * Harmonic.genHarmonic N (α - 1) ≤
        (N : ℝ) ^ (2 - α) := by
      have hle1 : (N : ℝ) / ((N : ℝ) + 1) * Harmonic.genHarmonic N (α - 1) ≤
          Harmonic.genHarmonic N (α - 1) :=
        mul_le_of_le_one_left (Harmonic.genHarmonic_nonneg N _)
          (by rw [div_le_one (by positivity)]; linarith)
      have hle2 := genHarmonic_le_of_nonpos (by linarith : α - 1 ≤ 0) N
      have hexp : 1 - (α - 1) = 2 - α := by ring
      rw [hexp] at hle2
      exact hle1.trans hle2
    have h2 : 0 ≤ (2 * (N : ℝ) + 1) / (((N : ℝ) + 1) ^ 2) *
        Harmonic.genHarmonic N (α - 2) :=
      mul_nonneg (by positivity) (Harmonic.genHarmonic_nonneg N _)
    have h3 : 1 / (((N : ℝ) + 1) ^ 2) * Harmonic.genHarmonic N (α - 3) ≤
        (N : ℝ) ^ (2 - α) := by
      have hle3 := genHarmonic_le_of_nonpos (by linarith : α - 3 ≤ 0) N
      have hinv : 1 / (((N : ℝ) + 1) ^ 2) ≤ (N : ℝ) ^ (-2 : ℝ) := by
        have h2' : (N : ℝ) ^ (-2 : ℝ) = ((N : ℝ) ^ 2)⁻¹ := by
          rw [Real.rpow_neg hNpos.le]; norm_cast
        rw [one_div, h2']; gcongr; linarith
      calc
        1 / (((N : ℝ) + 1) ^ 2) * Harmonic.genHarmonic N (α - 3)
          ≤ (N : ℝ) ^ (-2 : ℝ) * (N : ℝ) ^ (1 - (α - 3)) :=
            mul_le_mul hinv hle3 (Harmonic.genHarmonic_nonneg N _) (by positivity)
        _ = (N : ℝ) ^ (-2 + (1 - (α - 3))) := (Real.rpow_add hNpos _ _).symm
        _ = (N : ℝ) ^ (2 - α) := by congr 1; ring
    calc
      K * ((N : ℝ) / ((N : ℝ) + 1) * Harmonic.genHarmonic N (α - 1) -
          (2 * (N : ℝ) + 1) / (((N : ℝ) + 1) ^ 2) * Harmonic.genHarmonic N (α - 2) +
          1 / (((N : ℝ) + 1) ^ 2) * Harmonic.genHarmonic N (α - 3))
        ≤ K * ((N : ℝ) ^ (2 - α) - 0 + (N : ℝ) ^ (2 - α)) := by gcongr
      _ = 2 * K * (N : ℝ) ^ (2 - α) := by ring
  calc
    |((N : ℝ) * ((N : ℝ) + 2)) / (6 * ((N : ℝ) + 1)) * observableAutocorrelation μ f O O 0 +
        ∑ r ∈ Finset.Icc 1 N,
          ((r : ℝ) * ((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) *
            averagedAutocorrelation μ f O r|
      ≤ |((N : ℝ) * ((N : ℝ) + 2)) / (6 * ((N : ℝ) + 1)) * observableAutocorrelation μ f O O 0| +
          |∑ r ∈ Finset.Icc 1 N,
            ((r : ℝ) * ((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) *
              averagedAutocorrelation μ f O r| := abs_add_le _ _
    _ ≤ |observableAutocorrelation μ f O O 0| * (N : ℝ) ^ (2 - α) +
          2 * K * (N : ℝ) ^ (2 - α) := add_le_add hlead hrem
    _ = (|observableAutocorrelation μ f O O 0| + 2 * K) * (N : ℝ) ^ (2 - α) := by ring

/-- **Strong chaos under summable autocorrelation decay**: when $|C_r(O, O)| \le K / r^\alpha$
with $\alpha > 1$, the autocorrelations are summable and the mean drift variance grows linearly as
$\frac{1}{6}(C_0 + 2 \sum_{r=1}^\infty C_r)$. -/
theorem strongChaos_linear_asymptotics_of_autocorr_poly_decay {M : Type*} [MeasurableSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ] {f : M → M} (hf : Ergodic f μ)
    {O : M → ℝ} (hO : MemLp O 2 μ) {K α : ℝ} (hK : 0 ≤ K) (hα : 1 < α)
    (hdecay : ∀ r : ℕ, 1 ≤ r → |observableAutocorrelation μ f O O (r : ℤ)| ≤ K / ((r : ℝ) ^ α)) :
    Summable (fun k : ℕ ↦ observableAutocorrelation μ f O O ((k + 1 : ℕ) : ℤ)) ∧
      Tendsto (fun N : ℕ ↦ meanDriftVar μ f O N / (N : ℝ)) atTop
        (𝓝 ((observableAutocorrelation μ f O O 0 +
          2 * ∑' k : ℕ, observableAutocorrelation μ f O O ((k + 1 : ℕ) : ℤ)) / 6)) := by
  have hsum_dom : Summable (fun k : ℕ ↦ K * (((k + 1 : ℕ) : ℝ) ^ α)⁻¹) :=
    (genHarmonic_tendsto_tsum_of_one_lt hα).1.mul_left K
  have hsum_C : Summable (fun k : ℕ ↦ observableAutocorrelation μ f O O ((k + 1 : ℕ) : ℤ)) :=
    Summable.of_norm_bounded hsum_dom fun k ↦ by
      simpa [Real.norm_eq_abs, div_eq_mul_inv] using hdecay (k + 1) (Nat.succ_pos k)
  refine ⟨hsum_C, ?_⟩
  let g : ℕ → ℕ → ℝ := fun N k ↦
    if k + 1 ≤ N then (2 * fdrWeight N ((k + 1 : ℕ) : ℤ) / (N : ℝ)) *
      observableAutocorrelation μ f O O ((k + 1 : ℕ) : ℤ) else 0
  have hg_sum : ∀ N : ℕ, 1 ≤ N →
      meanDriftVar μ f O N / (N : ℝ) =
        fdrWeight N 0 / (N : ℝ) * observableAutocorrelation μ f O O 0 + ∑' k : ℕ, g N k := by
    intro N hN
    rw [fluctuation_dissipation_relation hf hO N]
    simp_rw [← fdrWeight_def]
    rw [sum_Icc_int_even_local _ (fun r ↦ by simp [observableAutocorrelation_neg]) N, add_div]
    have hsplit_eq :
        (fdrWeight N 0 * observableAutocorrelation μ f O O 0) / (N : ℝ) +
            (2 * ∑ r ∈ Finset.Icc 1 N,
              fdrWeight N (r : ℤ) * observableAutocorrelation μ f O O (r : ℤ)) / (N : ℝ) =
          fdrWeight N 0 / (N : ℝ) * observableAutocorrelation μ f O O 0 +
            ∑ k ∈ Finset.range N, g N k := by
      congr 1
      · ring
      · rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_bij (fun r _ ↦ r - 1) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_)
          (fun k hk ↦ ?_) (fun r hr ↦ ?_)
        · simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
        · simp only [Finset.mem_Icc] at hr₁ hr₂; omega
        · simp only [Finset.mem_range] at hk
          exact ⟨k + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · simp only [Finset.mem_Icc] at hr
          have hle : r - 1 + 1 ≤ N := by omega
          have heq : (r : ℤ) = ((r - 1 : ℕ) : ℤ) + 1 := by omega
          dsimp [g]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), ← heq]
          ring
    rw [hsplit_eq, tsum_eq_sum (s := Finset.range N)]
    intro k hk
    simp only [Finset.mem_range] at hk
    dsimp [g]
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))
  have hlim0 :
      Tendsto (fun N : ℕ ↦ fdrWeight N 0 / (N : ℝ) * observableAutocorrelation μ f O O 0)
        atTop (𝓝 (observableAutocorrelation μ f O O 0 / 6)) := by
    have hlim_w : Tendsto (fun N : ℕ ↦ fdrWeight N 0 / (N : ℝ)) atTop (𝓝 (1 / 6)) := by
      have heq : ∀ᶠ N : ℕ in atTop,
          fdrWeight N 0 / (N : ℝ) = 1 / 6 + 1 / (6 * ((N : ℝ) + 1)) := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        rw [fdrWeight_zero]
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [tendsto_congr' heq]
      have h0 : Tendsto (fun N : ℕ ↦ 1 / (6 * ((N : ℝ) + 1))) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 6 : ℝ)
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 / 6 : ℝ))).add h0
    simpa [div_eq_mul_inv, mul_comm] using hlim_w.mul_const (observableAutocorrelation μ f O O 0)
  have hbound_dom : ∀ N k : ℕ, 1 ≤ N → ‖g N k‖ ≤ K * (((k + 1 : ℕ) : ℝ) ^ α)⁻¹ := by
    intro N k hN
    dsimp [g]
    split_ifs with hk
    · have hw_nn : 0 ≤ 2 * fdrWeight N ((k + 1 : ℕ) : ℤ) / (N : ℝ) := by
        rw [fdrWeight_def]
        have h1 : |(((k + 1 : ℕ) : ℤ) : ℝ)| = ((k + 1 : ℕ) : ℝ) := by
          rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
        have hle : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
        have h2 : 0 ≤ (N : ℝ) - ((k + 1 : ℕ) : ℝ) := by linarith
        have h3 : 0 ≤ (N : ℝ) + 1 - ((k + 1 : ℕ) : ℝ) := by linarith
        have h4 : 0 ≤ (N : ℝ) + 2 - ((k + 1 : ℕ) : ℝ) := by linarith
        rw [h1]; positivity
      have hw_le : 2 * fdrWeight N ((k + 1 : ℕ) : ℤ) / (N : ℝ) ≤ 1 := by
        rw [fdrWeight_def]
        have h1 : |(((k + 1 : ℕ) : ℤ) : ℝ)| = ((k + 1 : ℕ) : ℝ) := by
          rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
        rw [h1]
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hle : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
        have hfac1 : (N : ℝ) - ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
        have hfac2 : (N : ℝ) + 1 - ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
          linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
        have hfac3 : (N : ℝ) + 2 - ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
          have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          linarith
        have h23 :
            ((N : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) * ((N : ℝ) + 2 - ((k + 1 : ℕ) : ℝ)) ≤
              ((N : ℝ) + 1) ^ 2 := by
          nlinarith [show (0 : ℝ) ≤ (N : ℝ) + 1 - ((k + 1 : ℕ) : ℝ) by linarith]
        have hnum_le :
            ((N : ℝ) - ((k + 1 : ℕ) : ℝ)) * ((N : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) *
                ((N : ℝ) + 2 - ((k + 1 : ℕ) : ℝ)) ≤
              (N : ℝ) * ((N : ℝ) + 1) ^ 2 := by
          calc
            ((N : ℝ) - ((k + 1 : ℕ) : ℝ)) * ((N : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) *
                ((N : ℝ) + 2 - ((k + 1 : ℕ) : ℝ))
              = ((N : ℝ) - ((k + 1 : ℕ) : ℝ)) *
                  (((N : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) * ((N : ℝ) + 2 - ((k + 1 : ℕ) : ℝ))) := by
                ring
            _ ≤ (N : ℝ) * ((N : ℝ) + 1) ^ 2 :=
                mul_le_mul hfac1 h23 (by nlinarith) hNpos.le
        rw [div_le_one hNpos]
        have hdiv :
            2 * (((N : ℝ) - ((k + 1 : ℕ) : ℝ)) * ((N : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) *
                ((N : ℝ) + 2 - ((k + 1 : ℕ) : ℝ)) / (6 * ((N : ℝ) + 1) ^ 2)) =
              (((N : ℝ) - ((k + 1 : ℕ) : ℝ)) * ((N : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) *
                ((N : ℝ) + 2 - ((k + 1 : ℕ) : ℝ))) / (3 * ((N : ℝ) + 1) ^ 2) := by
          field_simp; ring
        rw [hdiv]
        calc
          (((N : ℝ) - ((k + 1 : ℕ) : ℝ)) * ((N : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) *
              ((N : ℝ) + 2 - ((k + 1 : ℕ) : ℝ))) / (3 * ((N : ℝ) + 1) ^ 2)
            ≤ ((N : ℝ) * ((N : ℝ) + 1) ^ 2) / (3 * ((N : ℝ) + 1) ^ 2) :=
              div_le_div_of_nonneg_right hnum_le (by positivity)
          _ ≤ (N : ℝ) := by
              rw [div_le_iff₀ (by positivity)]
              nlinarith [sq_nonneg ((N : ℝ) + 1)]
      rw [abs_mul]
      have hw_eq : 2 * fdrWeight N ((k : ℤ) + 1) / (N : ℝ) =
          2 * fdrWeight N ((k + 1 : ℕ) : ℤ) / (N : ℝ) := by push_cast; rfl
      rw [hw_eq, abs_of_nonneg hw_nn]
      calc
        2 * fdrWeight N ((k + 1 : ℕ) : ℤ) / (N : ℝ) *
            |observableAutocorrelation μ f O O ((k : ℤ) + 1)|
          ≤ 1 * |observableAutocorrelation μ f O O ((k + 1 : ℕ) : ℤ)| := by
            have hc : observableAutocorrelation μ f O O ((k : ℤ) + 1) =
                observableAutocorrelation μ f O O ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
            rw [hc]
            exact mul_le_mul_of_nonneg_right hw_le (abs_nonneg _)
        _ ≤ K * (((k + 1 : ℕ) : ℝ) ^ α)⁻¹ := by
            simpa [one_mul, div_eq_mul_inv] using hdecay (k + 1) (Nat.succ_pos k)
    · rw [abs_zero]; positivity
  have hlim_g : ∀ k : ℕ, Tendsto (fun N : ℕ ↦ g N k) atTop
      (𝓝 ((1 / 3 : ℝ) * observableAutocorrelation μ f O O ((k + 1 : ℕ) : ℤ))) := by
    intro k
    have hlim_w :
        Tendsto (fun N : ℕ ↦ 2 * fdrWeight N ((k + 1 : ℕ) : ℤ) / (N : ℝ)) atTop (𝓝 (1 / 3)) := by
      have heq : ∀ᶠ N : ℕ in atTop,
          2 * fdrWeight N ((k + 1 : ℕ) : ℤ) / (N : ℝ) =
            (1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) *
              (1 - ((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) *
              (1 + (1 - ((k + 1 : ℕ) : ℝ)) / ((N : ℝ) + 1)) / 3 := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        rw [fdrWeight_def]
        have h1 : |(((k + 1 : ℕ) : ℤ) : ℝ)| = ((k + 1 : ℕ) : ℝ) := by
          rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
        rw [h1]
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [tendsto_congr' heq]
      have hbase : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
        hbase.congr fun N ↦ by push_cast; rfl
      have h1 : Tendsto (fun N : ℕ ↦ 1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      have h2 : Tendsto (fun N : ℕ ↦ 1 - ((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop hinv)
      have h3 :
          Tendsto (fun N : ℕ ↦ 1 + (1 - ((k + 1 : ℕ) : ℝ)) / ((N : ℝ) + 1)) atTop (𝓝 1) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds.div_atTop hinv)
      simpa using (((h1.mul h2).mul h3).div_const 3)
    have hcongr : ∀ᶠ N : ℕ in atTop,
        g N k = (2 * fdrWeight N ((k + 1 : ℕ) : ℤ) / (N : ℝ)) *
          observableAutocorrelation μ f O O ((k + 1 : ℕ) : ℤ) := by
      filter_upwards [eventually_ge_atTop (k + 1)] with N hN
      dsimp [g]
      exact ite_eq_left_iff.mpr (fun h ↦ absurd hN h)
    rw [tendsto_congr' hcongr]
    exact hlim_w.mul_const _
  have hlim_tsum :
      Tendsto (fun N : ℕ ↦ ∑' k : ℕ, g N k) atTop
        (𝓝 (∑' k : ℕ, (1 / 3 : ℝ) * observableAutocorrelation μ f O O ((k + 1 : ℕ) : ℤ))) :=
    tendsto_tsum_of_dominated_convergence hsum_dom hlim_g
      (eventually_ge_atTop 1 |>.mono fun N hN k ↦ hbound_dom N k hN)
  have htarget :
      observableAutocorrelation μ f O O 0 / 6 +
          ∑' k : ℕ, (1 / 3 : ℝ) * observableAutocorrelation μ f O O ((k + 1 : ℕ) : ℤ) =
        (observableAutocorrelation μ f O O 0 +
          2 * ∑' k : ℕ, observableAutocorrelation μ f O O ((k + 1 : ℕ) : ℤ)) / 6 := by
    rw [tsum_mul_left]; ring
  rw [← htarget]
  exact (hlim0.add hlim_tsum).congr'
    (eventually_ge_atTop 1 |>.mono fun N hN ↦ (hg_sum N hN).symm)

private lemma fdrWeight_le_self {N : ℕ} (hN : 1 ≤ N) (r : ℕ) (hr : r ≤ N) :
    0 ≤ fdrWeight N (r : ℤ) ∧ fdrWeight N (r : ℤ) ≤ (N : ℝ) := by
  rw [fdrWeight_def]
  have habs : |((r : ℤ) : ℝ)| = (r : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg r)]
  rw [habs]
  have hrN : (r : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hr
  have h01 : 0 ≤ (N : ℝ) - (r : ℝ) := by linarith
  have h02 : 0 ≤ (N : ℝ) + 1 - (r : ℝ) := by linarith
  have h03 : 0 ≤ (N : ℝ) + 2 - (r : ℝ) := by linarith
  refine ⟨by positivity, ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hnum :
      ((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ)) * ((N : ℝ) + 2 - (r : ℝ)) ≤
        (N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) := by
    have h1 : (N : ℝ) - (r : ℝ) ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
    have h2 : (N : ℝ) + 1 - (r : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
    have h3 : (N : ℝ) + 2 - (r : ℝ) ≤ (N : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) r]
    have h12 : ((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ)) ≤ (N : ℝ) * ((N : ℝ) + 1) :=
      mul_le_mul h1 h2 h02 (by positivity)
    exact mul_le_mul h12 h3 h03 (by positivity)
  rw [div_le_iff₀ (by positivity)]
  calc
    ((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ)) * ((N : ℝ) + 2 - (r : ℝ))
      ≤ (N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) := hnum
    _ ≤ (N : ℝ) * (6 * ((N : ℝ) + 1) ^ 2) := by nlinarith [sq_nonneg ((N : ℝ) + 1)]

/-- **Weak-chaos logarithmic bound ($\alpha = 1$)**: when $|C_r(O, O)| \le K / r$,
$\langle \sigma_N^2 \rangle = \mathcal{O}(N \ln N)$. -/
theorem weakChaos_log_bound_of_autocorr_decay_one {M : Type*} [MeasurableSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ] {f : M → M} (hf : Ergodic f μ)
    {O : M → ℝ} (hO : MemLp O 2 μ) {K : ℝ} (hK : 0 ≤ K)
    (hdecay : ∀ r : ℕ, 1 ≤ r → |observableAutocorrelation μ f O O (r : ℤ)| ≤ K / (r : ℝ)) :
    (fun N : ℕ ↦ meanDriftVar μ f O N) =O[atTop] (fun N : ℕ ↦ (N : ℝ) * Real.log (N : ℝ)) := by
  have hharm : ∀ᶠ N : ℕ in atTop, Harmonic.genHarmonic N 1 ≤ 2 * Real.log (N : ℝ) := by
    have hgt : ∀ᶠ N : ℕ in atTop, Harmonic.genHarmonic N 1 / Real.log (N : ℝ) < 2 :=
      (tendsto_order.mp genHarmonic_one_div_log_tendsto_one).2 2 one_lt_two
    filter_upwards [hgt, eventually_ge_atTop 2] with N hlt hN
    have hlog_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    exact (div_lt_iff₀ hlog_pos).mp hlt |>.le
  refine IsBigO.of_bound (|observableAutocorrelation μ f O O 0| + 4 * K) ?_
  filter_upwards [hharm, eventually_ge_atTop 3] with N hharmN hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_ge : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact (Real.le_log_iff_exp_le hNpos).mpr (Real.exp_one_lt_three.le.trans h3)
  rw [fluctuation_dissipation_relation hf hO N]
  simp_rw [← fdrWeight_def]
  rw [sum_Icc_int_even_local _ (fun r ↦ by simp [observableAutocorrelation_neg]) N,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hNpos.le (by linarith))]
  have hw0 : 0 ≤ fdrWeight N 0 ∧ fdrWeight N 0 ≤ (N : ℝ) := by
    simpa using fdrWeight_le_self (by omega) 0 (Nat.zero_le N)
  have h0 : |fdrWeight N 0 * observableAutocorrelation μ f O O 0| ≤
      |observableAutocorrelation μ f O O 0| * ((N : ℝ) * Real.log (N : ℝ)) := by
    rw [abs_mul, abs_of_nonneg hw0.1]
    calc
      fdrWeight N 0 * |observableAutocorrelation μ f O O 0|
        ≤ (N : ℝ) * |observableAutocorrelation μ f O O 0| :=
          mul_le_mul_of_nonneg_right hw0.2 (abs_nonneg _)
      _ ≤ ((N : ℝ) * Real.log (N : ℝ)) * |observableAutocorrelation μ f O O 0| := by
          gcongr; exact le_mul_of_one_le_right hNpos.le hlog_ge
      _ = |observableAutocorrelation μ f O O 0| * ((N : ℝ) * Real.log (N : ℝ)) := mul_comm _ _
  have hsum :
      |2 * ∑ r ∈ Finset.Icc 1 N, fdrWeight N (r : ℤ) * observableAutocorrelation μ f O O (r : ℤ)| ≤
        4 * K * ((N : ℝ) * Real.log (N : ℝ)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hterm :
        |∑ r ∈ Finset.Icc 1 N, fdrWeight N (r : ℤ) * observableAutocorrelation μ f O O (r : ℤ)| ≤
          2 * K * ((N : ℝ) * Real.log (N : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ r ∈ Finset.Icc 1 N, |fdrWeight N (r : ℤ) * observableAutocorrelation μ f O O (r : ℤ)|
          ≤ ∑ r ∈ Finset.Icc 1 N, (N : ℝ) * (K / (r : ℝ)) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hr' := Finset.mem_Icc.mp hr
            have hwr := fdrWeight_le_self (by omega) r hr'.2
            rw [abs_mul, abs_of_nonneg hwr.1]
            exact mul_le_mul hwr.2 (hdecay r hr'.1) (abs_nonneg _) hNpos.le
        _ = (N : ℝ) * K * Harmonic.genHarmonic N 1 := by
            rw [Harmonic.genHarmonic_def, ← Finset.mul_sum, mul_assoc]
            congr 1
            simp_rw [div_eq_mul_inv, Real.rpow_neg_one, ← Finset.mul_sum]
        _ ≤ (N : ℝ) * K * (2 * Real.log (N : ℝ)) := by gcongr
        _ = 2 * K * ((N : ℝ) * Real.log (N : ℝ)) := by ring
    linarith
  calc
    |fdrWeight N 0 * observableAutocorrelation μ f O O 0 +
        2 * ∑ r ∈ Finset.Icc 1 N, fdrWeight N (r : ℤ) * observableAutocorrelation μ f O O (r : ℤ)|
      ≤ |fdrWeight N 0 * observableAutocorrelation μ f O O 0| +
          |2 * ∑ r ∈ Finset.Icc 1 N,
            fdrWeight N (r : ℤ) * observableAutocorrelation μ f O O (r : ℤ)| := abs_add_le _ _
    _ ≤ |observableAutocorrelation μ f O O 0| * ((N : ℝ) * Real.log (N : ℝ)) +
          4 * K * ((N : ℝ) * Real.log (N : ℝ)) := add_le_add h0 hsum
    _ = (|observableAutocorrelation μ f O O 0| + 4 * K) * ((N : ℝ) * Real.log (N : ℝ)) := by ring

/-- **Weak-chaos superlinear bound ($\alpha < 1$)**: when $|C_r(O, O)| \le K / r^\alpha$ with
$\alpha < 1$, $\langle \sigma_N^2 \rangle = \mathcal{O}(N^{2-\alpha})$. -/
theorem weakChaos_superlinear_bound_of_autocorr_poly_decay {M : Type*} [MeasurableSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ] {f : M → M} (hf : Ergodic f μ)
    {O : M → ℝ} (hO : MemLp O 2 μ) {K α : ℝ} (hK : 0 ≤ K) (hα : α < 1)
    (hdecay : ∀ r : ℕ, 1 ≤ r → |observableAutocorrelation μ f O O (r : ℤ)| ≤ K / ((r : ℝ) ^ α)) :
    (fun N : ℕ ↦ meanDriftVar μ f O N) =O[atTop] (fun N : ℕ ↦ (N : ℝ) ^ (2 - α)) := by
  have hp : 0 < 1 - α := sub_pos.mpr hα
  let C : ℝ := 2 / (1 - α)
  have hharm : ∀ᶠ N : ℕ in atTop, Harmonic.genHarmonic N α ≤ C * (N : ℝ) ^ (1 - α) := by
    have hgt : ∀ᶠ N : ℕ in atTop,
        Harmonic.genHarmonic N α / ((N : ℝ) ^ (1 - α) / (1 - α)) < 2 :=
      (tendsto_order.mp (genHarmonic_tendsto_rpow_of_lt_one hα)).2 2 one_lt_two
    filter_upwards [hgt, eventually_ge_atTop 1] with N hlt hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden : 0 < (N : ℝ) ^ (1 - α) / (1 - α) := div_pos (Real.rpow_pos_of_pos hNpos _) hp
    have h1 := (div_lt_iff₀ hden).mp hlt
    dsimp [C]
    linarith [show 2 * ((N : ℝ) ^ (1 - α) / (1 - α)) = (2 / (1 - α)) * (N : ℝ) ^ (1 - α) by ring]
  refine IsBigO.of_bound (|observableAutocorrelation μ f O O 0| + 2 * K * C) ?_
  filter_upwards [hharm, eventually_ge_atTop 1] with N hharmN hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  rw [fluctuation_dissipation_relation hf hO N]
  simp_rw [← fdrWeight_def]
  rw [sum_Icc_int_even_local _ (fun r ↦ by simp [observableAutocorrelation_neg]) N,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hNpos _)]
  have hw0 : 0 ≤ fdrWeight N 0 ∧ fdrWeight N 0 ≤ (N : ℝ) := by
    simpa using fdrWeight_le_self hN 0 (Nat.zero_le N)
  have hpow_ge : (N : ℝ) ≤ (N : ℝ) ^ (2 - α) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : (1 : ℝ) ≤ 2 - α)
  have h0 : |fdrWeight N 0 * observableAutocorrelation μ f O O 0| ≤
      |observableAutocorrelation μ f O O 0| * (N : ℝ) ^ (2 - α) := by
    rw [abs_mul, abs_of_nonneg hw0.1]
    calc
      fdrWeight N 0 * |observableAutocorrelation μ f O O 0|
        ≤ (N : ℝ) * |observableAutocorrelation μ f O O 0| :=
          mul_le_mul_of_nonneg_right hw0.2 (abs_nonneg _)
      _ ≤ (N : ℝ) ^ (2 - α) * |observableAutocorrelation μ f O O 0| :=
          mul_le_mul_of_nonneg_right hpow_ge (abs_nonneg _)
      _ = |observableAutocorrelation μ f O O 0| * (N : ℝ) ^ (2 - α) := mul_comm _ _
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hsum :
      |2 * ∑ r ∈ Finset.Icc 1 N, fdrWeight N (r : ℤ) * observableAutocorrelation μ f O O (r : ℤ)| ≤
        2 * K * C * (N : ℝ) ^ (2 - α) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hterm :
        |∑ r ∈ Finset.Icc 1 N, fdrWeight N (r : ℤ) * observableAutocorrelation μ f O O (r : ℤ)| ≤
          K * C * (N : ℝ) ^ (2 - α) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ r ∈ Finset.Icc 1 N, |fdrWeight N (r : ℤ) * observableAutocorrelation μ f O O (r : ℤ)|
          ≤ ∑ r ∈ Finset.Icc 1 N, (N : ℝ) * (K / ((r : ℝ) ^ α)) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hr' := Finset.mem_Icc.mp hr
            have hwr := fdrWeight_le_self hN r hr'.2
            rw [abs_mul, abs_of_nonneg hwr.1]
            exact mul_le_mul hwr.2 (hdecay r hr'.1) (abs_nonneg _) hNpos.le
        _ = (N : ℝ) * K * Harmonic.genHarmonic N α := by
            rw [Harmonic.genHarmonic_def, ← Finset.mul_sum, mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg r)]
        _ ≤ (N : ℝ) * K * (C * (N : ℝ) ^ (1 - α)) := by gcongr
        _ = K * C * ((N : ℝ) * (N : ℝ) ^ (1 - α)) := by ring
        _ = K * C * (N : ℝ) ^ (2 - α) := by
            congr 1
            have hexp : (2 - α : ℝ) = 1 + (1 - α) := by ring
            rw [hexp, Real.rpow_add hNpos, Real.rpow_one]
    linarith
  calc
    |fdrWeight N 0 * observableAutocorrelation μ f O O 0 +
        2 * ∑ r ∈ Finset.Icc 1 N, fdrWeight N (r : ℤ) * observableAutocorrelation μ f O O (r : ℤ)|
      ≤ |fdrWeight N 0 * observableAutocorrelation μ f O O 0| +
          |2 * ∑ r ∈ Finset.Icc 1 N,
            fdrWeight N (r : ℤ) * observableAutocorrelation μ f O O (r : ℤ)| := abs_add_le _ _
    _ ≤ |observableAutocorrelation μ f O O 0| * (N : ℝ) ^ (2 - α) +
          2 * K * C * (N : ℝ) ^ (2 - α) := add_le_add h0 hsum
    _ = (|observableAutocorrelation μ f O O 0| + 2 * K * C) * (N : ℝ) ^ (2 - α) := by ring

private lemma geom_sum_Icc_one (q : ℝ) (hq : q ≠ 1) (r : ℕ) :
    ∑ s ∈ Finset.Icc 1 r, q ^ s = (q - q ^ (r + 1)) / (1 - q) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]; field_simp; ring

private lemma one_add_exp_neg_div_one_sub_exp_neg (lam : ℝ) (hlam : 0 < lam) :
    (1 + Real.exp (-lam)) / (1 - Real.exp (-lam)) = (Real.tanh (lam / 2))⁻¹ := by
  have hq_lt : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1q : 1 - Real.exp (-lam) ≠ 0 := by linarith
  have hlt : Real.exp (-(lam / 2)) < Real.exp (lam / 2) := Real.exp_lt_exp.mpr (by linarith)
  have hsub : Real.exp (lam / 2) - Real.exp (-(lam / 2)) ≠ 0 := by linarith
  have hexp_mul : Real.exp (lam / 2) * Real.exp (-(lam / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp_sq : Real.exp (-lam) = Real.exp (-(lam / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [Real.tanh_eq, inv_div, div_eq_div_iff h1q hsub, hexp_sq]
  linear_combination 2 * Real.exp (-(lam / 2)) * hexp_mul

/-- **Exponential decay asymptotics**: when $C_r(O, O) = K e^{-\lambda |r|}$ with $\lambda > 0$,
the mean drift variance scales linearly with asymptotic slope
$\frac{K}{6} \coth\left(\frac{\lambda}{2}\right)$. -/
theorem exponential_decay_linear_asymptotics {M : Type*} [MeasurableSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ] {f : M → M} (hf : Ergodic f μ)
    {O : M → ℝ} (hO : MemLp O 2 μ) {K lam : ℝ} (hlam : 0 < lam)
    (hexp : ∀ r : ℤ, observableAutocorrelation μ f O O r = K * Real.exp (-lam * |(r : ℝ)|)) :
    Tendsto (fun N : ℕ ↦ meanDriftVar μ f O N / (N : ℝ)) atTop
      (𝓝 ((K / 6) * (Real.tanh (lam / 2))⁻¹)) := by
  let q := Real.exp (-lam)
  have hq_pos : 0 < q := Real.exp_pos (-lam)
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq_ne : q ≠ 1 := hq_lt.ne
  have h1q : 1 - q ≠ 0 := by linarith
  have hC0 : observableAutocorrelation μ f O O 0 = K := by simp [hexp 0]
  have hCs : ∀ s : ℕ, observableAutocorrelation μ f O O (s : ℤ) = K * q ^ s := by
    intro s
    rw [hexp (s : ℤ), Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg s), ← Real.exp_nat_mul]
    congr 2; ring
  have hformula : ∀ N : ℕ, 1 ≤ N →
      meanDriftVar μ f O N / (N : ℝ) =
        K * ((((N : ℝ) + 2) / (6 * ((N : ℝ) + 1))) +
          (q / (1 - q)) * (((N : ℝ) - 1) / (3 * ((N : ℝ) + 1))) -
          (1 / (1 - q)) * ((∑ r ∈ Finset.Icc 1 N,
            (((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) *
              q ^ (r + 1)) / (N : ℝ))) := by
    intro N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    rw [fluctuation_dissipation_relation hf hO N]
    simp_rw [← fdrWeight_def]
    rw [fdr_eq_averagedAutocorrelation μ f O N, hC0]
    have hrem :
        ∑ r ∈ Finset.Icc 1 N,
            ((r : ℝ) * ((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) *
              averagedAutocorrelation μ f O r =
          K * ((q / (1 - q)) * (((N : ℝ) - 1) * (N : ℝ) / (3 * ((N : ℝ) + 1))) -
            (1 / (1 - q)) * ∑ r ∈ Finset.Icc 1 N,
              (((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) *
                q ^ (r + 1)) := by
      have hterm : ∀ r ∈ Finset.Icc 1 N,
          ((r : ℝ) * ((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) *
            averagedAutocorrelation μ f O r =
          K * ((q / (1 - q)) *
              ((((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2)) -
            (1 / (1 - q)) *
              ((((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) *
                q ^ (r + 1))) := by
        intro r hr
        simp only [Finset.mem_Icc] at hr
        have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp_rw [averagedAutocorrelation_def, hCs, ← Finset.mul_sum, geom_sum_Icc_one q hq_ne]
        field_simp
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.sum_div, sum_Icc_sub_mul_succ hN]
      simp only [Nat.cast_one]
      have hdiv :
          ((((N : ℝ) - 1) * ((N : ℝ) + 1 - 1) * ((N : ℝ) + 2 - 1)) / 3) / (((N : ℝ) + 1) ^ 2) =
            ((N : ℝ) - 1) * (N : ℝ) / (3 * ((N : ℝ) + 1)) := by
        field_simp; ring
      rw [hdiv]
    rw [hrem]; field_simp; ring
  have hlim1 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 2) / (6 * ((N : ℝ) + 1))) atTop (𝓝 (1 / 6)) := by
    have heq : ∀ᶠ N : ℕ in atTop,
        ((N : ℝ) + 2) / (6 * ((N : ℝ) + 1)) = 1 / 6 + 1 / (6 * ((N : ℝ) + 1)) := by
      filter_upwards [eventually_ge_atTop 1] with N _
      have : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    have hc : Tendsto (fun _ : ℕ ↦ (1 / 6 : ℝ)) atTop (𝓝 (1 / 6)) := tendsto_const_nhds
    have hlim0 : Tendsto (fun N : ℕ ↦ 1 / (6 * ((N : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 6 : ℝ)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1
    rw [tendsto_congr' heq]
    simpa only [add_zero] using hc.add hlim0
  have hlim2 : Tendsto (fun N : ℕ ↦ ((N : ℝ) - 1) / (3 * ((N : ℝ) + 1))) atTop (𝓝 (1 / 3)) := by
    have heq : ∀ᶠ N : ℕ in atTop,
        ((N : ℝ) - 1) / (3 * ((N : ℝ) + 1)) = 1 / 3 - 2 / (3 * ((N : ℝ) + 1)) := by
      filter_upwards [eventually_ge_atTop 1] with N _
      have : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    have hc : Tendsto (fun _ : ℕ ↦ (1 / 3 : ℝ)) atTop (𝓝 (1 / 3)) := tendsto_const_nhds
    have hlim0 : Tendsto (fun N : ℕ ↦ 2 / (3 * ((N : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 / 3 : ℝ)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1
    rw [tendsto_congr' heq]
    simpa only [sub_zero] using hc.sub hlim0
  have hlim3 :
      Tendsto (fun N : ℕ ↦
        (∑ r ∈ Finset.Icc 1 N,
          (((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) *
            q ^ (r + 1)) / (N : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun N : ℕ ↦ (q ^ 2 / (1 - q)) / (N : ℝ))
      (Eventually.of_forall fun N ↦ ?_) ?_ ?_
    · refine div_nonneg (Finset.sum_nonneg fun r hr ↦ ?_) (Nat.cast_nonneg N)
      simp only [Finset.mem_Icc] at hr
      have hle : (r : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hr.2
      have h1 : 0 ≤ (N : ℝ) - (r : ℝ) := by linarith
      have h2 : 0 ≤ (N : ℝ) + 1 - (r : ℝ) := by linarith
      positivity
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsum_le :
          ∑ r ∈ Finset.Icc 1 N,
              (((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) *
                q ^ (r + 1) ≤ q ^ 2 / (1 - q) := by
        calc
          ∑ r ∈ Finset.Icc 1 N,
              (((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) *
                q ^ (r + 1)
            ≤ ∑ r ∈ Finset.Icc 1 N, q ^ (r + 1) := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              simp only [Finset.mem_Icc] at hr
              have hleN : (r : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hr.2
              have hw1 :
                  (((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) ≤ 1 := by
                rw [div_le_one (by positivity)]; nlinarith
              exact mul_le_of_le_one_left (by positivity) hw1
          _ = q * ∑ r ∈ Finset.Icc 1 N, q ^ r := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
          _ = q * ((q - q ^ (N + 1)) / (1 - q)) := by rw [geom_sum_Icc_one q hq_ne]
          _ ≤ q ^ 2 / (1 - q) := by
              have : q * (q - q ^ (N + 1)) ≤ q ^ 2 := by nlinarith [pow_pos hq_pos (N + 1)]
              calc
                q * ((q - q ^ (N + 1)) / (1 - q)) = (q * (q - q ^ (N + 1))) / (1 - q) := by ring
                _ ≤ q ^ 2 / (1 - q) := div_le_div_of_nonneg_right this (by linarith)
      exact div_le_div_of_nonneg_right hsum_le hNpos.le
    · simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hmain :=
    ((hlim1.add (hlim2.const_mul (q / (1 - q)))).sub (hlim3.const_mul (1 / (1 - q)))).const_mul K
  have htarget :
      K * (1 / 6 + q / (1 - q) * (1 / 3) - 1 / (1 - q) * 0) =
        (K / 6) * (Real.tanh (lam / 2))⁻¹ := by
    rw [← one_add_exp_neg_div_one_sub_exp_neg lam hlam]
    change K * (1 / 6 + q / (1 - q) * (1 / 3) - 1 / (1 - q) * 0) = (K / 6) * ((1 + q) / (1 - q))
    field_simp; ring
  rw [htarget] at hmain
  exact hmain.congr'
    (by filter_upwards [eventually_ge_atTop 1] with N hN using (hformula N hN).symm)

/-! ### Section 3 Diffusion Exponent Regime Classification (Table 1) -/

/-- **Dissipative regime ($\gamma = -1$)**: if the mean drift variance satisfies
$c / (N + 1) \le \langle \sigma_N^2 \rangle \le K / (N + 1)$ for $c > 0$, then
$\gamma(N) \to -1$. -/
theorem tendsto_diffusionExponent_neg_one_of_bounds {M : Type*} [MeasurableSpace M]
    (ρ₀ : Measure M) (f : M → M) (O : M → ℝ) {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hbounds : ∀ᶠ N : ℕ in atTop,
      c / ((N + 1 : ℕ) : ℝ) ≤ meanDriftVar ρ₀ f O N ∧
        meanDriftVar ρ₀ f O N ≤ K / ((N + 1 : ℕ) : ℝ)) :
    Tendsto (fun N : ℕ ↦ diffusionExponent ρ₀ f O N) atTop (𝓝 (-1)) := by
  have hlogN : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrat :
      Tendsto (fun N : ℕ ↦ Real.log ((N + 1 : ℕ) : ℝ) / Real.log (N : ℝ)) atTop (𝓝 1) := by
    have heq : ∀ᶠ N : ℕ in atTop,
        Real.log ((N + 1 : ℕ) : ℝ) / Real.log (N : ℝ) =
          1 + Real.log (1 + ((N : ℝ))⁻¹) / Real.log (N : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_ne : Real.log (N : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
      have hprod : ((N + 1 : ℕ) : ℝ) = (N : ℝ) * (1 + ((N : ℝ))⁻¹) := by
        push_cast; field_simp
      rw [hprod, Real.log_mul hNpos.ne' (by positivity), add_div, div_self hlog_ne]
    have hlog1 : Tendsto (fun N : ℕ ↦ Real.log (1 + ((N : ℝ))⁻¹)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ 1 + ((N : ℝ))⁻¹) atTop (𝓝 1) := by
        have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
      have hcomp : Tendsto (fun N : ℕ ↦ Real.log (1 + ((N : ℝ))⁻¹)) atTop (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      simpa [Real.log_one] using hcomp
    rw [tendsto_congr' heq]
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add (hlog1.div_atTop hlogN)
  have hlo :
      Tendsto (fun N : ℕ ↦
        (Real.log c - Real.log ((N + 1 : ℕ) : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 (-1)) := by
    simpa [sub_div, zero_sub] using (tendsto_const_nhds.div_atTop hlogN).sub hrat
  have hhi :
      Tendsto (fun N : ℕ ↦
        (Real.log K - Real.log ((N + 1 : ℕ) : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 (-1)) := by
    simpa [sub_div, zero_sub] using (tendsto_const_nhds.div_atTop hlogN).sub hrat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hbounds, eventually_ge_atTop 2] with N hNb hN
    have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hc_pos : 0 < c / ((N + 1 : ℕ) : ℝ) := div_pos hc hN1pos
    rw [diffusionExponent_def]
    refine div_le_div_of_nonneg_right ?_ hlog_pos.le
    rw [← Real.log_div hc.ne' hN1pos.ne']
    exact Real.log_le_log hc_pos hNb.1
  · filter_upwards [hbounds, eventually_ge_atTop 2] with N hNb hN
    have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hv_pos : 0 < meanDriftVar ρ₀ f O N := lt_of_lt_of_le (div_pos hc hN1pos) hNb.1
    rw [diffusionExponent_def]
    refine div_le_div_of_nonneg_right ?_ hlog_pos.le
    rw [← Real.log_div hK.ne' hN1pos.ne']
    exact Real.log_le_log hv_pos hNb.2

/-- **Regular regime ($\gamma = 0$)**: if $\langle \sigma_N^2 \rangle \to L > 0$, then
$\gamma(N) \to 0$. -/
theorem tendsto_diffusionExponent_zero_of_tendsto_pos {M : Type*} [MeasurableSpace M]
    (ρ₀ : Measure M) (f : M → M) (O : M → ℝ) {L : ℝ} (hL : 0 < L)
    (ht : Tendsto (fun N : ℕ ↦ meanDriftVar ρ₀ f O N) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ diffusionExponent ρ₀ f O N) atTop (𝓝 0) := by
  have hlog_v := (Real.continuousAt_log hL.ne').tendsto.comp ht
  have hlogN : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  simpa [diffusionExponent_def] using hlog_v.div_atTop hlogN

/-- **Strong chaos regime ($\gamma = 1$)**: if $\langle \sigma_N^2 \rangle / N \to L > 0$, then
$\gamma(N) \to 1$. -/
theorem tendsto_diffusionExponent_one_of_linear {M : Type*} [MeasurableSpace M]
    (ρ₀ : Measure M) (f : M → M) (O : M → ℝ) {L : ℝ} (hL : 0 < L)
    (ht : Tendsto (fun N : ℕ ↦ meanDriftVar ρ₀ f O N / (N : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ diffusionExponent ρ₀ f O N) atTop (𝓝 1) := by
  have hlog_q : Tendsto (fun N : ℕ ↦ Real.log (meanDriftVar ρ₀ f O N / (N : ℝ))) atTop
      (𝓝 (Real.log L)) :=
    (Real.continuousAt_log hL.ne').tendsto.comp ht
  have hlogN : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hq_pos : ∀ᶠ N : ℕ in atTop, 0 < meanDriftVar ρ₀ f O N / (N : ℝ) :=
    (tendsto_order.mp ht).1 0 hL
  have heq : ∀ᶠ N : ℕ in atTop,
      diffusionExponent ρ₀ f O N =
        Real.log (meanDriftVar ρ₀ f O N / (N : ℝ)) / Real.log (N : ℝ) + 1 := by
    filter_upwards [hq_pos, eventually_ge_atTop 2] with N hq hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_ne : Real.log (N : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
    have hvar_eq : meanDriftVar ρ₀ f O N = (meanDriftVar ρ₀ f O N / (N : ℝ)) * (N : ℝ) := by
      field_simp
    conv_lhs =>
      rw [diffusionExponent_def, hvar_eq, Real.log_mul hq.ne' hNpos.ne', add_div, div_self hlog_ne]
  rw [tendsto_congr' heq]
  simpa only [zero_add] using (hlog_q.div_atTop hlogN).add tendsto_const_nhds

/-- Under fast averaged-autocorrelation decay $|\bar{C}_r(O, O)| \le K / r^\alpha$ ($\alpha > 1$)
with $C_0(O, O) > 0$, the diffusion exponent converges to $1$. -/
theorem strongChaos_diffusionExponent_of_poly_decay {M : Type*} [MeasurableSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ] {f : M → M} (hf : Ergodic f μ)
    {O : M → ℝ} (hO : MemLp O 2 μ) {K α : ℝ} (hK : 0 ≤ K) (hα : 1 < α)
    (hC0 : 0 < observableAutocorrelation μ f O O 0)
    (hdecay : ∀ r : ℕ, 1 ≤ r → |averagedAutocorrelation μ f O r| ≤ K / ((r : ℝ) ^ α)) :
    Tendsto (fun N : ℕ ↦ diffusionExponent μ f O N) atTop (𝓝 1) :=
  tendsto_diffusionExponent_one_of_linear μ f O (by positivity)
    (strongChaos_linear_asymptotics_of_poly_decay hf hO hK hα hdecay)

/-- Under exponential autocorrelation decay $C_r(O, O) = K e^{-\lambda |r|}$ with $K > 0$ and
$\lambda > 0$, the diffusion exponent converges to $1$. -/
theorem strongChaos_diffusionExponent_of_exp_decay {M : Type*} [MeasurableSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ] {f : M → M} (hf : Ergodic f μ)
    {O : M → ℝ} (hO : MemLp O 2 μ) {K lam : ℝ} (hK : 0 < K) (hlam : 0 < lam)
    (hexp : ∀ r : ℤ, observableAutocorrelation μ f O O r = K * Real.exp (-lam * |(r : ℝ)|)) :
    Tendsto (fun N : ℕ ↦ diffusionExponent μ f O N) atTop (𝓝 1) := by
  have htanh : 0 < Real.tanh (lam / 2) := by
    have h1 : Real.exp (-(lam / 2)) < Real.exp (lam / 2) := Real.exp_lt_exp.mpr (by linarith)
    have h2 : 0 < Real.exp (lam / 2) + Real.exp (-(lam / 2)) := by positivity
    rw [Real.tanh_eq]
    exact div_pos (sub_pos.mpr h1) h2
  exact tendsto_diffusionExponent_one_of_linear μ f O (by positivity)
    (exponential_decay_linear_asymptotics hf hO hlam hexp)

/-- **Weak-chaos asymptotic exponent bound**: if $\langle \sigma_N^2 \rangle = \mathcal{O}(N^\beta)$
and $\langle \sigma_N^2 \rangle > 0$ eventually, then $\gamma(N) \le \beta + \varepsilon$
eventually for every $\varepsilon > 0$. -/
theorem weakChaos_diffusionExponent_eventually_le {M : Type*} [MeasurableSpace M]
    (ρ₀ : Measure M) (f : M → M) (O : M → ℝ) {β : ℝ}
    (hO : (fun N : ℕ ↦ meanDriftVar ρ₀ f O N) =O[atTop] (fun N : ℕ ↦ (N : ℝ) ^ β))
    (hpos : ∀ᶠ N : ℕ in atTop, 0 < meanDriftVar ρ₀ f O N) :
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, diffusionExponent ρ₀ f O N ≤ β + ε := by
  intro ε hε
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  let C' : ℝ := max C 1
  have hC'pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hlim : Tendsto (fun N : ℕ ↦ Real.log C' / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlt : ∀ᶠ N : ℕ in atTop, Real.log C' / Real.log (N : ℝ) < ε :=
    (tendsto_order.mp hlim).2 ε hε
  filter_upwards [hC, hpos, hlt, eventually_ge_atTop 2] with N hCN hNp hloglt hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hbound : meanDriftVar ρ₀ f O N ≤ C' * (N : ℝ) ^ β := by
    rw [Real.norm_eq_abs, abs_of_pos hNp, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hNpos _)] at hCN
    exact hCN.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
  have hlog_le :
      Real.log (meanDriftVar ρ₀ f O N) ≤ Real.log C' + β * Real.log (N : ℝ) := by
    calc
      Real.log (meanDriftVar ρ₀ f O N) ≤ Real.log (C' * (N : ℝ) ^ β) :=
        Real.log_le_log hNp hbound
      _ = Real.log C' + Real.log ((N : ℝ) ^ β) :=
        Real.log_mul hC'pos.ne' (Real.rpow_pos_of_pos hNpos _).ne'
      _ = Real.log C' + β * Real.log (N : ℝ) := by rw [Real.log_rpow hNpos]
  rw [diffusionExponent_def]
  have hdiv :
      Real.log (meanDriftVar ρ₀ f O N) / Real.log (N : ℝ) ≤
        Real.log C' / Real.log (N : ℝ) + β := by
    have h1 := div_le_div_of_nonneg_right hlog_le hlog_pos.le
    have h2 : (Real.log C' + β * Real.log (N : ℝ)) / Real.log (N : ℝ) =
        Real.log C' / Real.log (N : ℝ) + β := by
      have hne : Real.log (N : ℝ) ≠ 0 := hlog_pos.ne'
      field_simp
    linarith
  linarith

end

end Papers.arxiv_2507_18617
