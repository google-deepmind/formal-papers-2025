module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qingyu Song, Wei Lin, and Hong Xu, "Learning Provably Improves the Convergence of Gradient
Descent", arXiv:2501.18092 (v6), https://arxiv.org/abs/2501.18092v6. Original paper copyright (c)
2025 Qingyu Song, Wei Lin, and Hong Xu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2501_18092.ErrataBounds
public import Papers.arxiv_2501_18092.InitScaling

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexamples to Section 5 Initialization Scaling and Blowup Errata

Provides explicit counterexamples on genuine `IsBetaSmooth`, `HasFullRowRank`, overparameterized
($d > b$) instances for the Section 5 and Appendix B initialization-scaling errata in Qingyu Song,
Wei Lin, and Hong Xu, *"Learning Provably Improves the Convergence of Gradient Descent"*
(`arXiv:2501.18092v6`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2501_18092.erratum_init_state_and_delta7`: disproof of `eq:init_lb1_eq0`
  (`sec/appendix.tex`, lines 2533–2538) and $\delta_7$ (`sec/appendix.tex`, lines 2475–2476).
* `Papers.arxiv_2501_18092.erratum_init_lb3_denom_zero`,
  `Papers.arxiv_2501_18092.erratum_init_lb3_innerOutput_scaling`,
  `Papers.arxiv_2501_18092.erratum_unitC_superexp_blowup`,
  `Papers.arxiv_2501_18092.erratum_coro_lr_ub_e`: disproofs of the `lemma:init_lb3`
  exponent (`sec/5_method_init.tex`, line 35), `eq:singular_min_e_for_init3` (`sec/appendix.tex`,
  line 2722), the Section 5 choice $C_\ell = 1$ for large $e$, and the four
  `eq:learning_rate_upper_bound2` branches of `coro:lr_ub_e` (`sec/appendix.tex`,
  lines 3264–3386).
* `Papers.arxiv_2501_18092.errataInitM`, `Papers.arxiv_2501_18092.errataInitY`,
  `Papers.arxiv_2501_18092.errataInitW₀`, `Papers.arxiv_2501_18092.witness_errata_init`:
  concrete $2 \times 3$ overparameterized rational non-vacuity witness jointly satisfying all
  standing and local hypotheses of the initialization refutations.
-/

public section

open scoped BigOperators Matrix
namespace Papers.arxiv_2501_18092

/-! ### Section 1: Disproof of `eq:init_lb1_eq0` and `δ₇` Exponent (`T - t` vs `T - 1 - t`) -/

/-- Disproof of the `T - t` exponent in `eq:init_lb1_eq0` (`sec/appendix.tex`, lines 2533–2538)
and $\delta_7$ (`sec/appendix.tex`, lines 2475–2476) at $T = 2, \beta = 4$. -/
theorem erratum_init_state_and_delta7 :
    let Y₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    IsBetaSmooth errataM1 4 ∧
    HasFullRowRank errataM1 2 ∧
    (1 / 4 : ℝ) • sourceInitState errataM1 Y₁ 4 2 ≠
      mathL2OIterate errataM1 Y₁ 4 errataW2 0 (2 - 1) ∧
    sourceDelta7 errataM1 4 2 ≠ delta7 errataM1 4 2 := by
  dsimp only
  set Y₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hβ4 : IsBetaSmooth errataM1 4 := ⟨by norm_num, errataM1_isBetaSmooth.2.trans (by norm_num)⟩
  refine ⟨hβ4, errataM1_hasFullRowRank, ?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun v ↦ v.ofLp 0) heq
    have hsrc : ((1 / 4 : ℝ) • sourceInitState errataM1 Y₁ 4 2).ofLp 0 = 1 / 8 := by
      rw [sourceInitState_def]
      simp [errataM1_apply, Matrix.transpose_apply, Y₁, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Matrix.mul_apply]
      norm_num
    have htru : (mathL2OIterate errataM1 Y₁ 4 errataW2 0 (2 - 1)).ofLp 0 = 1 / 4 := by
      change (mathL2OIterate errataM1 Y₁ 4 errataW2 0 (0 + 1)).ofLp 0 = 1 / 4
      rw [mathL2OIterate_succ, mathL2OIterate_zero, mathL2OStep_def]
      have hW0 : errataW2.output = 0 := rfl
      simp [errataM1_apply, Matrix.transpose_apply, Y₁, leastSquaresGrad_def,
        nnStepSizeVec_ofLp_apply, hW0, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hsrc, htru] at h0
    norm_num at h0
  · intro heq
    have hsrc_mat : (∑ t ∈ Finset.Icc 1 (2 - 1),
        (1 - (1 / 4 : ℝ) • (errataM1.transpose * errataM1)) ^ (2 - t)) =
        (1 / 4 : ℝ) • Matrix.of ![![3, -1], ![-1, 3]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [errataM1_apply, Matrix.transpose_apply, Matrix.mul_apply] <;> norm_num
    have hsrc_le : sourceDelta7 errataM1 4 2 ≤ 1 / 2 := by
      rw [sourceDelta7_def, hsrc_mat]
      let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
      have hu_norm : ‖u‖ = Real.sqrt 2 := by
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [u]; norm_num
      have hApp : Matrix.toEuclideanLin
          ((1 / 4 : ℝ) • (Matrix.of ![![3, -1], ![-1, 3]] : Matrix (Fin 2) (Fin 2) ℝ)) u =
          (1 / 2 : ℝ) • u := by
        ext i; fin_cases i <;>
          simp [u, Matrix.toLpLin_apply] <;> norm_num
      have hle := Matrix.minSingularValue_mul_norm_le
        ((1 / 4 : ℝ) • (Matrix.of ![![3, -1], ![-1, 3]] : Matrix (Fin 2) (Fin 2) ℝ)) u
      rw [hApp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hu_norm] at hle
      exact le_of_mul_le_mul_right hle (Real.sqrt_pos.mpr (by norm_num))
    have htru_mat : initResidualCoeffSum errataM1 4 2 = 1 := by
      simp [initResidualCoeffSum_def]
    have htru_eq : delta7 errataM1 4 2 = 1 := by
      rw [delta7_def, htru_mat]
      simpa using minSingularValue_smul_one_fin2 (c := 1) zero_le_one
    linarith

/-! ### Section 2: Disproof of `lemma:init_lb3` Exponent and Section 5 `C_ℓ = 1` Blowup -/

/-- The `lemma:init_lb3` exponent denominator $T L - T - 4 L + 6$ (`sec/5_method_init.tex`,
line 35) vanishes at $L = 2, T = 2$ and is negative at $L = 2, T = 1$. -/
theorem erratum_init_lb3_denom_zero :
    (((2 : ℝ) * (2 : ℝ) - (2 : ℝ) - 4 * (2 : ℝ) + 6) = 0) ∧
    (((1 : ℝ) * (2 : ℝ) - (1 : ℝ) - 4 * (2 : ℝ) + 6) < 0) := by
  norm_num

/-- Disproof of `eq:singular_min_e_for_init3` (`sec/appendix.tex`, line 2722): for every $L \ge 2$
and $T \ge 3$ with $W_0.\mathrm{output} = 0$, $\sigma_{\min}(G_{L-1,T}(e W_0))$ grows as
$e^{L-1}$, so $\sigma_{\min}(G_{L-1,T}(e W_0)) / e^{(T-1)(L-1)} \to 0$ as $e \to \infty$. -/
theorem erratum_init_lb3_innerOutput_scaling {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hL : 2 ≤ L) (hT : 3 ≤ T) (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    (β : ℝ) (W₀ : MathL2OWeights hiddenWidth L) (hW₀ : W₀.output = 0)
    (X₀ : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 < c) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ e : ℝ, E ≤ e →
      (mathL2OInnerOutput M Y β (scaleHiddenWeights e W₀) X₀ (L - 1) T).minSingularValue <
        c * e ^ ((T - 1) * (L - 1)) := by
  set α₀ := (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) T).minSingularValue
  have hα_nn : 0 ≤ α₀ := Matrix.minSingularValue_nonneg _
  refine ⟨max 2 ((α₀ + 1) / c), by linarith [le_max_left (2 : ℝ) ((α₀ + 1) / c)], fun e he ↦ ?_⟩
  have he2 : 2 ≤ e := (le_max_left 2 ((α₀ + 1) / c)).trans he
  have he_pos : 0 < e := by linarith
  have he_ac : (α₀ + 1) / c ≤ e := (le_max_right 2 ((α₀ + 1) / c)).trans he
  have hα_lt : α₀ < c * e := by
    rw [div_le_iff₀ hc] at he_ac
    linarith
  have hsv := minSingularValue_mathL2OInnerOutput_scaleHiddenWeights M Y β W₀ X₀ T hW₀ he_pos.le
  have hexp : L - 1 + 1 ≤ (T - 1) * (L - 1) := by
    have hT2 : 2 ≤ T - 1 := by omega
    have hm := Nat.mul_le_mul_right (L - 1) hT2
    omega
  have he_pow : e ^ (L - 1) * e ≤ e ^ ((T - 1) * (L - 1)) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by linarith) hexp
  have h1 : e ^ (L - 1) * α₀ < e ^ (L - 1) * (c * e) :=
    mul_lt_mul_of_pos_left hα_lt (pow_pos he_pos _)
  have h2 : e ^ (L - 1) * (c * e) ≤ c * e ^ ((T - 1) * (L - 1)) := by
    calc e ^ (L - 1) * (c * e) = c * (e ^ (L - 1) * e) := by ring
      _ ≤ c * e ^ ((T - 1) * (L - 1)) := mul_le_mul_of_nonneg_left he_pow hc.le
  linarith

private theorem one_sub_sigmoid_ge_inv_two_exp (u : ℝ) :
    Real.sigmoid u * (1 - Real.sigmoid u) ≤ Real.exp (-u) := by
  have hs_le1 : Real.sigmoid u ≤ 1 := (Real.sigmoid_lt_one u).le
  have h1ms : 1 - Real.sigmoid u = Real.exp (-u) / (1 + Real.exp (-u)) := by
    rw [Real.sigmoid_def]; field_simp; ring
  have hden : 1 ≤ 1 + Real.exp (-u) := by linarith [Real.exp_pos (-u)]
  have h1ms_le : 1 - Real.sigmoid u ≤ Real.exp (-u) := by
    rw [h1ms]
    exact div_le_self (Real.exp_pos (-u)).le hden
  have h0 : 0 ≤ Real.sigmoid u := (Real.sigmoid_pos u).le
  exact (mul_le_mul hs_le1 h1ms_le (sub_nonneg.mpr hs_le1) zero_le_one).trans_eq (one_mul _)

private theorem prod_ge_one_of_ge_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  calc (1 : ℝ) = ∏ _i ∈ s, (1 : ℝ) := (Finset.prod_const_one).symm
    _ ≤ ∏ i ∈ s, f i := Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) hf

private theorem unitLambdaBar_thetaProd_ge {hiddenWidth : ℕ → ℕ} {L m₀ : ℕ}
    (hm₀ : m₀ < L - 1) (W₀ : MathL2OWeights hiddenWidth L) {e : ℝ} (he : 0 ≤ e) :
    1 ≤ thetaProd (unitLambdaBar W₀ e) L ∧
      e * spectralNorm (W₀.hidden m₀) ≤ thetaProd (unitLambdaBar W₀ e) L := by
  have h1 : 1 ≤ thetaProd (unitLambdaBar W₀ e) L := by
    rw [thetaProd_def]
    exact prod_ge_one_of_ge_one _ _ (fun ℓ _ ↦ unitLambdaBar_ge_one W₀ he ℓ)
  refine ⟨h1, ?_⟩
  rw [thetaProd_def]
  have hmem : m₀ + 1 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hrest : 1 ≤ ∏ ℓ ∈ (Finset.Icc 1 L).erase (m₀ + 1), unitLambdaBar W₀ e ℓ :=
    prod_ge_one_of_ge_one _ _ (fun ℓ _ ↦ unitLambdaBar_ge_one W₀ he ℓ)
  have hsing : unitLambdaBar W₀ e (m₀ + 1) ≤ ∏ ℓ ∈ Finset.Icc 1 L, unitLambdaBar W₀ e ℓ := by
    rw [← Finset.mul_prod_erase (Finset.Icc 1 L) (unitLambdaBar W₀ e) hmem]
    exact le_mul_of_one_le_right (unitLambdaBar_pos W₀ he (m₀ + 1)).le hrest
  have hl : e * spectralNorm (W₀.hidden m₀) ≤ unitLambdaBar W₀ e (m₀ + 1) := by
    rw [unitLambdaBar_of_lt W₀ e (by omega : m₀ + 1 < L), Nat.add_sub_cancel]
    linarith
  exact hl.trans hsing

private theorem unitC_delta4_inv_sq_ge {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T m₀ : ℕ}
    (hm₀ : m₀ < L - 1) (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    {β : ℝ} (hδ₃_nn : 0 ≤ delta3 M Y β 0 T) (W₀ : MathL2OWeights hiddenWidth L)
    {e : ℝ} (he : 0 < e) :
    Real.exp (2 * (delta3 M Y β 0 T * spectralNorm (W₀.hidden m₀)) * e) ≤
      (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ ^ 2 := by
  set a : ℝ := delta3 M Y β 0 T * spectralNorm (W₀.hidden m₀)
  have hΘ_ge_e := (unitLambdaBar_thetaProd_ge hm₀ W₀ he.le).2
  have hδ₄_le : delta4 M Y β 0 (unitLambdaBar W₀ e) L T ≤ Real.exp (-(a * e)) := by
    rw [delta4_def]
    have hau : a * e ≤ delta3 M Y β 0 T * thetaProd (unitLambdaBar W₀ e) L := by
      calc a * e = delta3 M Y β 0 T * (e * spectralNorm (W₀.hidden m₀)) := by
            dsimp only [a]; ring
        _ ≤ delta3 M Y β 0 T * thetaProd (unitLambdaBar W₀ e) L :=
            mul_le_mul_of_nonneg_left hΘ_ge_e hδ₃_nn
    exact (one_sub_sigmoid_ge_inv_two_exp _).trans (Real.exp_le_exp.mpr (by linarith))
  have hd_pos := delta4_pos M Y β 0 (unitLambdaBar W₀ e) L T
  have h1 : (Real.exp (-(a * e)))⁻¹ ≤ (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ :=
    inv_anti₀ hd_pos hδ₄_le
  rw [Real.exp_neg, inv_inv] at h1
  have hsq := pow_le_pow_left₀ (Real.exp_pos (a * e)).le h1 2
  refine le_trans ?_ hsq
  rw [sq, ← Real.exp_add]
  exact le_of_eq (by congr 1; ring)

private theorem unitC_pow_lt_mul_exp {a α₀ Kmin e : ℝ} {L : ℕ}
    (ha_pos : 0 < a) (hKmin_pos : 0 < Kmin) (he_pos : 0 < e)
    (heB : (α₀ + 1) ^ 3 * ((3 * (L - 1) + 1).factorial : ℝ) /
      (Kmin * (2 * a) ^ (3 * (L - 1) + 1)) ≤ e) :
    (α₀ + 1) ^ 3 * e ^ (3 * (L - 1)) < Kmin * Real.exp (2 * a * e) := by
  set N : ℕ := 3 * (L - 1) + 1
  set fac : ℝ := (N.factorial : ℝ)
  have hfac_pos : 0 < fac := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have h2ae_nn : 0 ≤ 2 * a * e := by positivity
  have hN_eq : e ^ N = e ^ (3 * (L - 1)) * e := by
    rw [show N = 3 * (L - 1) + 1 from rfl, pow_succ]
  have h2 : (α₀ + 1) ^ 3 ≤ Kmin * ((2 * a) ^ N * e / fac) := by
    have hden_pos : 0 < Kmin * (2 * a) ^ N := by positivity
    rw [div_le_iff₀ hden_pos] at heB
    calc (α₀ + 1) ^ 3
        = ((α₀ + 1) ^ 3 * fac) / fac := (mul_div_cancel_right₀ _ hfac_pos.ne').symm
      _ ≤ (e * (Kmin * (2 * a) ^ N)) / fac := div_le_div_of_nonneg_right heB hfac_pos.le
      _ = Kmin * ((2 * a) ^ N * e / fac) := by ring
  have he_pow_pos : 0 < e ^ (3 * (L - 1)) := pow_pos he_pos _
  have h3 : (α₀ + 1) ^ 3 * e ^ (3 * (L - 1)) ≤
      Kmin * (((2 * a) ^ N * e ^ (3 * (L - 1)) * e) / fac) := by
    calc (α₀ + 1) ^ 3 * e ^ (3 * (L - 1))
        ≤ (Kmin * ((2 * a) ^ N * e / fac)) * e ^ (3 * (L - 1)) :=
          mul_le_mul_of_nonneg_right h2 he_pow_pos.le
      _ = Kmin * (((2 * a) ^ N * e ^ (3 * (L - 1)) * e) / fac) := by ring
  have hpf_strict : (2 * a * e) ^ N / fac < Real.exp (2 * a * e) := by
    have hstep : (2 * a * e) ^ N / fac < (2 * a * e) ^ N / fac +
        (2 * a * e) ^ (N + 1) / ((N + 1).factorial : ℝ) := by
      have : 0 < (2 * a * e) ^ (N + 1) / ((N + 1).factorial : ℝ) := by positivity
      linarith
    have hsum_le := Real.sum_le_exp_of_nonneg h2ae_nn (N + 2)
    have hsplit : ∑ i ∈ Finset.range (N + 2), (2 * a * e) ^ i / (i.factorial : ℝ) =
        (∑ i ∈ Finset.range (N + 1), (2 * a * e) ^ i / (i.factorial : ℝ)) +
          (2 * a * e) ^ (N + 1) / ((N + 1).factorial : ℝ) := Finset.sum_range_succ _ _
    have hsingle : (2 * a * e) ^ N / fac ≤
        ∑ i ∈ Finset.range (N + 1), (2 * a * e) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ ↦ (2 * a * e) ^ i / (i.factorial : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self N))
    linarith
  calc (α₀ + 1) ^ 3 * e ^ (3 * (L - 1))
      ≤ Kmin * (((2 * a) ^ N * e ^ (3 * (L - 1)) * e) / fac) := h3
    _ = Kmin * ((2 * a * e) ^ N / fac) := by
        rw [mul_pow (2 * a) e N, hN_eq]; ring
    _ < Kmin * Real.exp (2 * a * e) := mul_lt_mul_of_pos_left hpf_strict hKmin_pos

private theorem unitC_lb3_bracket_ge {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    {β : ℝ} (hβ : 0 < β) (W₀ : MathL2OWeights hiddenWidth L) {e : ℝ}
    (hΘ_ge_1 : 1 ≤ thetaProd (unitLambdaBar W₀ e) L)
    (hΘ_pred_eq : thetaProd (unitLambdaBar W₀ e) (L - 1) = thetaProd (unitLambdaBar W₀ e) L)
    (hS_lam_ge : 1 ≤ sumInvLambdaSq (unitLambdaBar W₀ e) L)
    (hΛ_nn : 0 ≤ lambdaStep M Y β 0 T) (hS_nn : 0 ≤ sumLambda M Y β 0 T) :
    (1 / 2 : ℝ) * lambdaStep M Y β 0 T * sumLambda M Y β 0 T ≤
      -(1 / 2 : ℝ) * thetaProd (unitLambdaBar W₀ e) (L - 1) ^ 2 * lambdaStep M Y β 0 T *
          sumLambda M Y β 0 (T - 1) +
        thetaProd (unitLambdaBar W₀ e) L ^ 2 *
          (lambdaStep M Y β 0 T + delta2 M Y β 0 (unitLambdaBar W₀ e) L T) *
          sumInvLambdaSq (unitLambdaBar W₀ e) L * sumLambda M Y β 0 T := by
  have hδ₂_nn : 0 ≤ delta2 M Y β 0 (unitLambdaBar W₀ e) L T := by
    rw [delta2_def]
    refine Finset.sum_nonneg (fun s hs ↦ mul_nonneg (Finset.prod_nonneg (fun j hj ↦ ?_))
      (lambdaStep_nonneg M Y hβ 0 (Finset.mem_Icc.mp hs).1))
    have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
    have hphi_nn : 0 ≤ phiStep M Y β 0 j := by
      rw [phiStep_def, norm_zero, zero_add]
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      exact mul_nonneg (div_nonneg (by linarith) hβ.le) (norm_nonneg _)
    have hbp : 0 ≤ 1 + β := by linarith
    have hθ_nn : 0 ≤ thetaProd (unitLambdaBar W₀ e) L := by linarith
    positivity
  have hS_pred_le : sumLambda M Y β 0 (T - 1) ≤ sumLambda M Y β 0 T := by
    rw [sumLambda_def, sumLambda_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.sub_le T 1))
      (fun i hi _ ↦ lambdaStep_nonneg M Y hβ 0 (Finset.mem_Icc.mp hi).1)
  have hΘ_sq : 1 ≤ thetaProd (unitLambdaBar W₀ e) L ^ 2 := by nlinarith
  have ha : thetaProd (unitLambdaBar W₀ e) L ^ 2 * lambdaStep M Y β 0 T ≤
      thetaProd (unitLambdaBar W₀ e) L ^ 2 *
        (lambdaStep M Y β 0 T + delta2 M Y β 0 (unitLambdaBar W₀ e) L T) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ₂_nn) (sq_nonneg _)
  have hb : thetaProd (unitLambdaBar W₀ e) L ^ 2 * lambdaStep M Y β 0 T ≤
      thetaProd (unitLambdaBar W₀ e) L ^ 2 *
        (lambdaStep M Y β 0 T + delta2 M Y β 0 (unitLambdaBar W₀ e) L T) *
        sumInvLambdaSq (unitLambdaBar W₀ e) L :=
    ha.trans (le_mul_of_one_le_right
      (mul_nonneg (sq_nonneg _) (add_nonneg hΛ_nn hδ₂_nn)) hS_lam_ge)
  have h1 : thetaProd (unitLambdaBar W₀ e) L ^ 2 * lambdaStep M Y β 0 T *
      sumLambda M Y β 0 T ≤
      thetaProd (unitLambdaBar W₀ e) L ^ 2 *
        (lambdaStep M Y β 0 T + delta2 M Y β 0 (unitLambdaBar W₀ e) L T) *
        sumInvLambdaSq (unitLambdaBar W₀ e) L * sumLambda M Y β 0 T :=
    mul_le_mul_of_nonneg_right hb hS_nn
  have h2 : (1 / 2 : ℝ) * thetaProd (unitLambdaBar W₀ e) L ^ 2 * lambdaStep M Y β 0 T *
      sumLambda M Y β 0 (T - 1) ≤
      (1 / 2 : ℝ) * thetaProd (unitLambdaBar W₀ e) L ^ 2 * lambdaStep M Y β 0 T *
        sumLambda M Y β 0 T :=
    mul_le_mul_of_nonneg_left hS_pred_le (by positivity)
  have h3 : (1 / 2 : ℝ) * lambdaStep M Y β 0 T * sumLambda M Y β 0 T ≤
      (1 / 2 : ℝ) * thetaProd (unitLambdaBar W₀ e) L ^ 2 * lambdaStep M Y β 0 T *
        sumLambda M Y β 0 T := by
    have h4 : (1 / 2 : ℝ) * (lambdaStep M Y β 0 T * sumLambda M Y β 0 T) ≤
        (1 / 2 : ℝ) * (thetaProd (unitLambdaBar W₀ e) L ^ 2 *
          (lambdaStep M Y β 0 T * sumLambda M Y β 0 T)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (mul_nonneg hΛ_nn hS_nn) hΘ_sq)
        (by norm_num)
    linarith
  rw [hΘ_pred_eq]
  linarith

/-- Under Section 5's literal `C_ℓ = 1` schedule (`unitLambdaBar`), for any $L \ge 2, T \ge 1$,
$\mathbf{M}^\top Y \ne 0$, $X_0 = 0$, $W_0.\mathrm{output} = 0$, and at least one nonzero hidden
layer, $\delta_4^{-2}$ grows exponentially in $e$ while $\alpha_0(e)$ grows only as $e^{L-1}$,
so `eq:lb1_singular_value` and `eq:lb3_singular_value` fail for all sufficiently large $e$ (and
`eq:lb2_singular_value` also fails whenever $T \ge 2$). -/
theorem erratum_unitC_superexp_blowup {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hL : 2 ≤ L) (hT : 1 ≤ T) (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    (hMY : Matrix.toEuclideanLin M.transpose Y ≠ 0) {β β₀ : ℝ} (hβ : 0 < β) (hβ₀ : 0 < β₀)
    (W₀ : MathL2OWeights hiddenWidth L) (hW₀ : W₀.output = 0)
    (hm₀ : ∃ m < L - 1, W₀.hidden m ≠ 0) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ e : ℝ, E ≤ e →
      let W_e := scaleHiddenWeights e W₀
      let lb := unitLambdaBar W₀ e
      let α_e := (mathL2OInnerOutput M Y β W_e 0 (L - 1) T).minSingularValue
      let Θ_L := thetaProd lb L
      let Θ_pred := thetaProd lb (L - 1)
      let S_lam := sumInvLambdaSq lb L
      let S_Lam := sumLambda M Y β 0 T
      let S_Lam_pred := sumLambda M Y β 0 (T - 1)
      let Λ_T := lambdaStep M Y β 0 T
      let δ₂ := delta2 M Y β 0 lb L T
      let δ₄ := delta4 M Y β 0 lb L T
      let ζ₁ := zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T
      let ζ₂ := zeta2 M Y β 0 T
      ¬ (∀ ℓ ∈ Finset.Icc 1 L, (Θ_L / (1 * lb ℓ)) *
          (β ^ 2 * Real.sqrt β / (8 * β₀ ^ 2)) * δ₄⁻¹ ^ 2 * ζ₁ * S_Lam ≤ α_e ^ 2) ∧
      ¬ ((β ^ 3 / (4 * β₀ ^ 2)) * δ₄⁻¹ ^ 2 *
          (-(1 / 2 : ℝ) * Θ_pred ^ 2 * Λ_T * S_Lam_pred +
            Θ_L ^ 2 * (Λ_T + δ₂) * S_lam * S_Lam) ≤ α_e ^ 2) ∧
      (2 ≤ T → ¬ (((1 + β) * β ^ 2 * Real.sqrt β / (2 * β₀ ^ 2)) * δ₄⁻¹ ^ 2 *
          Θ_L * Θ_pred * ζ₁ * ζ₂ * S_lam * S_Lam ≤ α_e ^ 3)) := by
  obtain ⟨m₀, hm₀_lt, hm₀_ne⟩ := hm₀
  have hsp_pos : 0 < spectralNorm (W₀.hidden m₀) := by
    by_contra hle
    have h0 : spectralNorm (W₀.hidden m₀) = 0 :=
      le_antisymm (not_lt.mp hle) (spectralNorm_nonneg _)
    have heq : W₀.hidden m₀ = 0 := by
      ext i j
      let ej : EuclideanSpace ℝ (Fin (layerWidth hiddenWidth m₀)) :=
        WithLp.toLp 2 (fun k ↦ if k = j then (1 : ℝ) else 0)
      have hej : ‖ej‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
        simp [ej]
      have hle_ej := norm_toEuclideanLin_le (W₀.hidden m₀) ej
      rw [h0, hej, mul_one] at hle_ej
      have hzero : Matrix.toEuclideanLin (W₀.hidden m₀) ej = 0 := norm_le_zero_iff.mp hle_ej
      have hi := congrArg (fun v ↦ v.ofLp i) hzero
      simpa [ej, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hi
    exact hm₀_ne heq
  have hMY_pos : 0 < ‖Matrix.toEuclideanLin M.transpose Y‖ := norm_pos_iff.mpr hMY
  have hY_pos : 0 < ‖Y‖ := norm_pos_iff.mpr (fun hY ↦ hMY (by simp [hY]))
  have hδ₃_pos : 0 < delta3 M Y β 0 T := by
    rw [delta3_def, norm_zero, mul_zero, zero_add]
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hcoeff : 0 < 2 * (T : ℝ) - 1 + (2 * (T : ℝ) - 2) / β := by
      have h2 : 0 ≤ (2 * (T : ℝ) - 2) / β := div_nonneg (by linarith) hβ.le
      linarith
    exact mul_pos hcoeff hMY_pos
  set a : ℝ := delta3 M Y β 0 T * spectralNorm (W₀.hidden m₀)
  have ha_pos : 0 < a := mul_pos hδ₃_pos hsp_pos
  set α₀ := (mathL2OInnerOutput M Y β W₀ 0 (L - 1) T).minSingularValue
  have hα_nn : 0 ≤ α₀ := Matrix.minSingularValue_nonneg _
  have hΛ_pos : 0 < lambdaStep M Y β 0 T := by
    rw [lambdaStep_eq_phiStep_mul M Y hβ.ne' 0 T, phiStep_def, norm_zero, zero_add]
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have h1 : 0 < (2 * (T : ℝ) - 1) / β := div_pos (by linarith) hβ
    have h2 : 0 < 2 * (T : ℝ) - 1 + (2 * (T : ℝ) - 2) / β := by
      have := div_nonneg (show 0 ≤ 2 * (T : ℝ) - 2 by linarith) hβ.le
      linarith
    exact mul_pos (mul_pos h1 hMY_pos) (by positivity)
  have hS_pos : 0 < sumLambda M Y β 0 T :=
    lt_of_lt_of_le hΛ_pos (lambdaStep_le_sumLambda M Y hβ 0 hT)
  have hζ₁_pos : 0 < zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T := by
    rw [zeta1_def, norm_zero, mul_zero, zero_add]
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have h2T : 0 < 2 * (T : ℝ) + 1 := by linarith
    exact mul_pos h2T hY_pos
  set K₁ : ℝ := (β ^ 2 * Real.sqrt β / (8 * β₀ ^ 2)) *
    zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * sumLambda M Y β 0 T
  set K₃ : ℝ := (β ^ 3 / (4 * β₀ ^ 2)) * ((1 / 2 : ℝ) * lambdaStep M Y β 0 T * sumLambda M Y β 0 T)
  set K₂ : ℝ := ((1 + β) * β ^ 2 * Real.sqrt β / (2 * β₀ ^ 2)) *
    zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * ((1 / β) * ‖Matrix.toEuclideanLin M.transpose Y‖) *
    sumLambda M Y β 0 T
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₃_pos : 0 < K₃ := by positivity
  have hK₂_pos : 0 < K₂ := by positivity
  let Kmin := min K₁ (min K₃ K₂)
  have hKmin_pos : 0 < Kmin := lt_min hK₁_pos (lt_min hK₃_pos hK₂_pos)
  let B := ((α₀ + 1) ^ 3 * ((3 * (L - 1) + 1).factorial : ℝ) /
    (Kmin * (2 * a) ^ (3 * (L - 1) + 1)))
  refine ⟨max 1 B, le_max_left _ _, fun e he ↦ ?_⟩
  have he1 : 1 ≤ e := (le_max_left 1 B).trans he
  have heB : B ≤ e := (le_max_right 1 B).trans he
  have he_pos : 0 < e := by linarith
  have hsv := minSingularValue_mathL2OInnerOutput_scaleHiddenWeights M Y β W₀ 0 T hW₀ he_pos.le
  have hΘ_ge_1 : 1 ≤ thetaProd (unitLambdaBar W₀ e) L :=
    (unitLambdaBar_thetaProd_ge hm₀_lt W₀ he_pos.le).1
  have hδ₄_inv : Real.exp (2 * a * e) ≤ (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ ^ 2 :=
    unitC_delta4_inv_sq_ge hm₀_lt M Y hδ₃_pos.le W₀ he_pos
  have hpow_exp : (α₀ + 1) ^ 3 * e ^ (3 * (L - 1)) < Kmin * Real.exp (2 * a * e) :=
    unitC_pow_lt_mul_exp ha_pos hKmin_pos he_pos heB
  have hα_sq_bd : (e ^ (L - 1) * α₀) ^ 2 < (α₀ + 1) ^ 3 * e ^ (3 * (L - 1)) := by
    have he_pow_le : (e ^ (L - 1)) ^ 2 ≤ e ^ (3 * (L - 1)) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ he1 (by omega)
    have hα_lt : α₀ ^ 2 < (α₀ + 1) ^ 3 := by nlinarith
    calc (e ^ (L - 1) * α₀) ^ 2 = α₀ ^ 2 * (e ^ (L - 1)) ^ 2 := by ring
      _ < (α₀ + 1) ^ 3 * (e ^ (L - 1)) ^ 2 :=
          mul_lt_mul_of_pos_right hα_lt (pow_pos (pow_pos he_pos _) 2)
      _ ≤ (α₀ + 1) ^ 3 * e ^ (3 * (L - 1)) := mul_le_mul_of_nonneg_left he_pow_le (by positivity)
  have hα_cb_bd : (e ^ (L - 1) * α₀) ^ 3 < (α₀ + 1) ^ 3 * e ^ (3 * (L - 1)) := by
    have hα_lt : α₀ ^ 3 < (α₀ + 1) ^ 3 := pow_lt_pow_left₀ (by linarith) hα_nn (by decide)
    calc (e ^ (L - 1) * α₀) ^ 3 = α₀ ^ 3 * e ^ (3 * (L - 1)) := by
          rw [mul_pow, ← pow_mul, mul_comm (L - 1) 3]; ring
      _ < (α₀ + 1) ^ 3 * e ^ (3 * (L - 1)) :=
          mul_lt_mul_of_pos_right hα_lt (pow_pos he_pos _)
  have hS_lam_ge : 1 ≤ sumInvLambdaSq (unitLambdaBar W₀ e) L := by
    rw [sumInvLambdaSq_eq_add (by omega : 1 ≤ L), unitLambdaBar_self, inv_one, one_pow]
    linarith [sumInvLambdaSqPred_nonneg (unitLambdaBar W₀ e) L]
  have hΘ_pred_eq : thetaProd (unitLambdaBar W₀ e) (L - 1) = thetaProd (unitLambdaBar W₀ e) L :=
    thetaProd_unitLambdaBar_pred_eq (by omega) W₀ e
  refine ⟨?_, ?_, ?_⟩
  · intro hforall
    have hL_inst := hforall L (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [hsv, unitLambdaBar_self, one_mul, div_one] at hL_inst
    have hK₁_ge : Kmin ≤ K₁ := min_le_left _ _
    have h1 : Kmin * Real.exp (2 * a * e) ≤
        K₁ * (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ ^ 2 :=
      mul_le_mul hK₁_ge hδ₄_inv (Real.exp_pos _).le hK₁_pos.le
    have h2 : K₁ * (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ ^ 2 ≤
        thetaProd (unitLambdaBar W₀ e) L * K₁ *
          (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hK₁_pos.le hΘ_ge_1) (sq_nonneg _)
    have hRHS_ge : Kmin * Real.exp (2 * a * e) ≤
        thetaProd (unitLambdaBar W₀ e) L * (β ^ 2 * Real.sqrt β / (8 * β₀ ^ 2)) *
          (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ ^ 2 *
          zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * sumLambda M Y β 0 T :=
      h1.trans (h2.trans_eq (by dsimp only [K₁]; ring))
    exact absurd (hRHS_ge.trans hL_inst) (not_le_of_gt (hα_sq_bd.trans hpow_exp))
  · intro hlb3
    rw [hsv] at hlb3
    have hbrack_ge := unitC_lb3_bracket_ge M Y hβ W₀ hΘ_ge_1 hΘ_pred_eq hS_lam_ge
      hΛ_pos.le hS_pos.le
    have hK₃_ge : Kmin ≤ K₃ := (min_le_right _ _).trans (min_le_left _ _)
    have h1 : Kmin * Real.exp (2 * a * e) ≤
        K₃ * (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ ^ 2 :=
      mul_le_mul hK₃_ge hδ₄_inv (Real.exp_pos _).le hK₃_pos.le
    have h2 : K₃ * (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ ^ 2 ≤
        (β ^ 3 / (4 * β₀ ^ 2)) * (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ ^ 2 *
          (-(1 / 2 : ℝ) * thetaProd (unitLambdaBar W₀ e) (L - 1) ^ 2 * lambdaStep M Y β 0 T *
              sumLambda M Y β 0 (T - 1) +
            thetaProd (unitLambdaBar W₀ e) L ^ 2 *
              (lambdaStep M Y β 0 T + delta2 M Y β 0 (unitLambdaBar W₀ e) L T) *
              sumInvLambdaSq (unitLambdaBar W₀ e) L * sumLambda M Y β 0 T) := by
      calc K₃ * (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ ^ 2
          = (β ^ 3 / (4 * β₀ ^ 2)) * (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ ^ 2 *
              ((1 / 2 : ℝ) * lambdaStep M Y β 0 T * sumLambda M Y β 0 T) := by
            dsimp only [K₃]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hbrack_ge (by positivity)
    exact absurd ((h1.trans h2).trans hlb3) (not_le_of_gt (hα_sq_bd.trans hpow_exp))
  · intro hT2 hlb2
    rw [hsv, hΘ_pred_eq] at hlb2
    have hζ₂_ge : (1 / β) * ‖Matrix.toEuclideanLin M.transpose Y‖ ≤ zeta2 M Y β 0 T := by
      rw [zeta2_def, norm_zero, zero_add]
      have hTr : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) hβ.le) (norm_nonneg _)
    have hK₂_ge : Kmin ≤ K₂ := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : Kmin * Real.exp (2 * a * e) ≤
        K₂ * (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ ^ 2 :=
      mul_le_mul hK₂_ge hδ₄_inv (Real.exp_pos _).le hK₂_pos.le
    have hΘ_nn : 0 ≤ thetaProd (unitLambdaBar W₀ e) L := by linarith
    have hth_sq : 1 ≤ thetaProd (unitLambdaBar W₀ e) L * thetaProd (unitLambdaBar W₀ e) L := by
      nlinarith
    have hbp : 0 ≤ 1 + β := by linarith
    have hc_nn : 0 ≤ ((1 + β) * β ^ 2 * Real.sqrt β / (2 * β₀ ^ 2)) *
        (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ ^ 2 := by positivity
    have hcΘ_nn : 0 ≤ ((1 + β) * β ^ 2 * Real.sqrt β / (2 * β₀ ^ 2)) *
        (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ ^ 2 *
        (thetaProd (unitLambdaBar W₀ e) L * thetaProd (unitLambdaBar W₀ e) L) :=
      mul_nonneg hc_nn (mul_nonneg hΘ_nn hΘ_nn)
    have hζ₂_nn : 0 ≤ (1 / β) * ‖Matrix.toEuclideanLin M.transpose Y‖ :=
      mul_nonneg (div_nonneg zero_le_one hβ.le) (norm_nonneg _)
    have hstep1 := mul_le_mul_of_nonneg_left hth_sq hc_nn
    have hstep2 := mul_le_mul_of_nonneg_right hstep1 hζ₁_pos.le
    have hstep3 := mul_le_mul hstep2 hζ₂_ge hζ₂_nn (mul_nonneg hcΘ_nn hζ₁_pos.le)
    have hstep4 := mul_le_mul hstep3 hS_lam_ge zero_le_one
      (mul_nonneg (mul_nonneg hcΘ_nn hζ₁_pos.le) (hζ₂_nn.trans hζ₂_ge))
    have hstep5 := mul_le_mul_of_nonneg_right hstep4 hS_pos.le
    have h2 : K₂ * (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ ^ 2 ≤
        ((1 + β) * β ^ 2 * Real.sqrt β / (2 * β₀ ^ 2)) *
          (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ ^ 2 *
          thetaProd (unitLambdaBar W₀ e) L * thetaProd (unitLambdaBar W₀ e) L *
          zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * zeta2 M Y β 0 T *
          sumInvLambdaSq (unitLambdaBar W₀ e) L * sumLambda M Y β 0 T := by
      calc K₂ * (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ ^ 2
          = ((1 + β) * β ^ 2 * Real.sqrt β / (2 * β₀ ^ 2)) *
              (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ ^ 2 * 1 *
              zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T *
              ((1 / β) * ‖Matrix.toEuclideanLin M.transpose Y‖) * 1 *
              sumLambda M Y β 0 T := by dsimp only [K₂]; ring
        _ ≤ _ := hstep5
        _ = _ := by ring
    exact absurd ((h1.trans h2).trans hlb2) (not_le_of_gt (hα_cb_bd.trans hpow_exp))

private theorem spectralNorm_pos_of_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    0 < spectralNorm A := by
  by_contra hle
  have h0 : spectralNorm A = 0 := le_antisymm (not_lt.mp hle) (spectralNorm_nonneg _)
  apply hA
  ext i j
  let ej : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k ↦ if k = j then (1 : ℝ) else 0)
  have hej : ‖ej‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]; simp [ej]
  have hle_ej := norm_toEuclideanLin_le A ej
  rw [h0, hej, mul_one] at hle_ej
  have hzero : Matrix.toEuclideanLin A ej = 0 := norm_le_zero_iff.mp hle_ej
  have hi := congrArg (fun v ↦ v.ofLp i) hzero
  simpa [ej, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hi

/-- Disproof of the four `eq:learning_rate_upper_bound2` scaling claims in `coro:lr_ub_e` under
the literal unit-perturbation schedule $C_\ell = 1$ (`unitLambdaBar`) and all standing and local
hypotheses: $\delta_4^{-2}$ grows exponentially in $e$ while $\alpha_0(e)$ scales as $e^{L-1}$,
so the right-hand side $\frac{1}{4}\frac{\beta^2}{\beta_0^2}\delta_4^{-2}\alpha_0(e)^{-2}$
exceeds every claimed polynomial upper bound in $(e, T)$ for all sufficiently large $e$. -/
theorem erratum_coro_lr_ub_e {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hL : 2 ≤ L) (hT : 1 ≤ T)
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    (hMY : Matrix.toEuclideanLin M.transpose Y ≠ 0)
    {β β₀ : ℝ} (hβ : IsBetaSmooth M β) (hRank : HasFullRowRank M β₀)
    (W₀ : MathL2OWeights hiddenWidth L) (hW₀ : W₀.output = 0)
    (hm₀ : ∃ m < L - 1, W₀.hidden m ≠ 0)
    (hα₀ : 0 < (mathL2OInnerOutput M Y β W₀ 0 (L - 1) T).minSingularValue)
    {C : ℝ} (hC : 0 < C) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ e : ℝ, E ≤ e →
      let W_e := scaleHiddenWeights e W₀
      let lb := unitLambdaBar W₀ e
      let α_e := (mathL2OInnerOutput M Y β W_e 0 (L - 1) T).minSingularValue
      let δ₄ := delta4 M Y β 0 lb L T
      let lr2 := (1 / 4 : ℝ) * (β ^ 2 / β₀ ^ 2) * δ₄⁻¹ ^ 2 * α_e⁻¹ ^ 2
      C * e ^ ((1 : ℝ) - (L : ℝ)) * (T : ℝ) ^ (-4 : ℝ) < lr2 ∧
      C * e ^ ((4 / 3 : ℝ) * (1 - (L : ℝ))) * (T : ℝ) ^ (-(10 / 3 : ℝ)) < lr2 ∧
      C * e ^ (-((T : ℝ) * (L : ℝ)) - 2 * (L : ℝ) + (T : ℝ) + 4) *
        (T : ℝ) ^ (-3 * (T : ℝ) - 6) < lr2 ∧
      C * (T : ℝ) ^ (-2 : ℝ) < lr2 := by
  obtain ⟨m₀, hm₀_lt, hm₀_ne⟩ := hm₀
  have hβ_pos : 0 < β := hβ.beta_pos
  have hβ₀_pos : 0 < β₀ := hRank.beta0_pos
  have hsp_pos : 0 < spectralNorm (W₀.hidden m₀) := spectralNorm_pos_of_ne_zero hm₀_ne
  have hMY_pos : 0 < ‖Matrix.toEuclideanLin M.transpose Y‖ := norm_pos_iff.mpr hMY
  have hTr : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hLr : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hδ₃_pos : 0 < delta3 M Y β 0 T := by
    rw [delta3_def, norm_zero, mul_zero, zero_add]
    have hcoeff : 0 < 2 * (T : ℝ) - 1 + (2 * (T : ℝ) - 2) / β := by
      have h2 : 0 ≤ (2 * (T : ℝ) - 2) / β := div_nonneg (by linarith) hβ_pos.le
      linarith
    exact mul_pos hcoeff hMY_pos
  set a : ℝ := delta3 M Y β 0 T * spectralNorm (W₀.hidden m₀)
  have ha_pos : 0 < a := mul_pos hδ₃_pos hsp_pos
  set α₀ := (mathL2OInnerOutput M Y β W₀ 0 (L - 1) T).minSingularValue
  set K : ℝ := (1 / 4 : ℝ) * (β ^ 2 / β₀ ^ 2) * α₀⁻¹ ^ 2
  have hK_pos : 0 < K := by positivity
  let B := (C + 1) ^ 3 * ((3 * (L - 1) + 1).factorial : ℝ) /
    (K * (2 * a) ^ (3 * (L - 1) + 1))
  refine ⟨max 1 B, le_max_left _ _, fun e he ↦ ?_⟩
  dsimp only
  have he1 : 1 ≤ e := (le_max_left 1 B).trans he
  have heB : B ≤ e := (le_max_right 1 B).trans he
  have he_pos : 0 < e := by linarith
  have hsv := minSingularValue_mathL2OInnerOutput_scaleHiddenWeights M Y β W₀ 0 T hW₀ he_pos.le
  have hδ₄_inv : Real.exp (2 * a * e) ≤ (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ ^ 2 :=
    unitC_delta4_inv_sq_ge hm₀_lt M Y hδ₃_pos.le W₀ he_pos
  have hpow_exp : (C + 1) ^ 3 * e ^ (3 * (L - 1)) < K * Real.exp (2 * a * e) :=
    unitC_pow_lt_mul_exp ha_pos hK_pos he_pos heB
  have he_pow_pos : 0 < (e ^ (L - 1)) ^ 2 := pow_pos (pow_pos he_pos _) 2
  have hC_mul_lt : C * (e ^ (L - 1)) ^ 2 < K * Real.exp (2 * a * e) := by
    have hC_lt : C < (C + 1) ^ 3 := by
      have h1 : 0 < C ^ 3 + 3 * C ^ 2 + 2 * C + 1 := by positivity
      linarith [show (C + 1) ^ 3 = C ^ 3 + 3 * C ^ 2 + 3 * C + 1 by ring]
    have he_le : (e ^ (L - 1)) ^ 2 ≤ e ^ (3 * (L - 1)) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ he1 (by omega)
    calc C * (e ^ (L - 1)) ^ 2
        < (C + 1) ^ 3 * (e ^ (L - 1)) ^ 2 := mul_lt_mul_of_pos_right hC_lt he_pow_pos
      _ ≤ (C + 1) ^ 3 * e ^ (3 * (L - 1)) := mul_le_mul_of_nonneg_left he_le (by positivity)
      _ < K * Real.exp (2 * a * e) := hpow_exp
  have hC_lt_lr2 : C < (1 / 4 : ℝ) * (β ^ 2 / β₀ ^ 2) *
      (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ ^ 2 *
      ((mathL2OInnerOutput M Y β (scaleHiddenWeights e W₀) 0 (L - 1) T).minSingularValue)⁻¹ ^
        2 := by
    rw [hsv, mul_inv, mul_pow]
    have h1 : C < K * Real.exp (2 * a * e) * ((e ^ (L - 1)) ^ 2)⁻¹ := by
      have hinv := mul_lt_mul_of_pos_right hC_mul_lt (inv_pos.mpr he_pow_pos)
      rwa [mul_assoc, mul_inv_cancel₀ he_pow_pos.ne', mul_one] at hinv
    have h2 : K * Real.exp (2 * a * e) * ((e ^ (L - 1)) ^ 2)⁻¹ ≤
        K * (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ ^ 2 * ((e ^ (L - 1)) ^ 2)⁻¹ := by
      gcongr
    refine h1.trans_le (h2.trans_eq ?_)
    dsimp only [K]
    rw [inv_pow]
    ring
  have hle_C : ∀ {p q : ℝ}, p ≤ 0 → q ≤ 0 → C * e ^ p * (T : ℝ) ^ q ≤ C := fun {p q} hp hq ↦ by
    have hep : e ^ p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos he1 hp
    have hTq : (T : ℝ) ^ q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hTr hq
    have hep_nn : 0 ≤ e ^ p := Real.rpow_nonneg he_pos.le p
    have hTq_nn : 0 ≤ (T : ℝ) ^ q := Real.rpow_nonneg (by linarith) q
    calc C * e ^ p * (T : ℝ) ^ q ≤ C * 1 * 1 := by gcongr
      _ = C := by ring
  refine ⟨(hle_C (by linarith) (by norm_num)).trans_lt hC_lt_lr2,
    (hle_C (by linarith) (by norm_num)).trans_lt hC_lt_lr2,
    (hle_C (by nlinarith) (by linarith)).trans_lt hC_lt_lr2, ?_⟩
  have hT2 : (T : ℝ) ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hTr (by norm_num)
  exact ((mul_le_mul_of_nonneg_left hT2 hC.le).trans_eq (mul_one C)).trans_lt hC_lt_lr2

/-! ### Section 3: Concrete $2 \times 3$ Non-Vacuity Witness -/

/-- Concrete $2 \times 3$ overparameterized witness matrix
$\mathbf{M} = \begin{bmatrix} 1 & 1 & 0 \\ 0 & 1 & 1 \end{bmatrix}$ ($b = 2 < d = 3$). -/
@[expose] def errataInitM : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![1, 1, 0], ![0, 1, 1]]

theorem errataInitM_def : errataInitM = Matrix.of ![![1, 1, 0], ![0, 1, 1]] := by rfl

/-- Concrete witness target vector $Y = [1, 0]^\top \in \mathbb{R}^2$. -/
@[expose] noncomputable def errataInitY : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

theorem errataInitY_def : errataInitY = WithLp.toLp 2 ![1, 0] := by rfl

/-- Concrete two-layer ($L = 2$, hidden width $3$) witness weights with $W_2^0 = 0$ and
$W_1^0 = \begin{bmatrix} 0 & 4 \\ 4 & 2 \\ 4 & 0 \end{bmatrix}$. -/
@[expose] def errataInitW₀ : MathL2OWeights (fun _ ↦ 3) 2 where
  hidden
    | 0 => Matrix.of ![![0, 4], ![4, 2], ![4, 0]]
    | _ + 1 => 0
  output := 0

private theorem errataInitM_isBetaSmooth : IsBetaSmooth errataInitM 4 := by
  refine ⟨by norm_num, (spectralNorm_le_frobeniusNorm _).trans ?_⟩
  rw [frobeniusNorm_def]
  have hsum : (∑ i : Fin 3, ∑ j : Fin 3,
      ((errataInitM.transpose * errataInitM) i j) ^ 2) = 10 := by
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, errataInitM, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    norm_num
  rw [hsum, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  exact Real.sqrt_le_sqrt (by norm_num)

private theorem errataInitM_hasFullRowRank : HasFullRowRank errataInitM 1 := by
  refine ⟨by norm_num, fun u ↦ ?_⟩
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
  simp [errataInitM, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  nlinarith [sq_nonneg (u.ofLp 0 + u.ofLp 1)]

private theorem errataInitM_transpose_Y_ne_zero :
    Matrix.toEuclideanLin errataInitM.transpose errataInitY ≠ 0 := by
  intro h
  have h0 := congrArg (fun v ↦ v.ofLp 0) h
  simp [errataInitM, errataInitY, Matrix.toLpLin_apply] at h0

private theorem errataInitW₀_output : errataInitW₀.output = 0 := by rfl

private theorem errataInitW₀_hidden_ne : ∃ m < 2 - 1, errataInitW₀.hidden m ≠ 0 := by
  refine ⟨0, by omega, fun h ↦ ?_⟩
  have h01 := congrArg (fun A ↦ A ⟨0, by simp⟩ ⟨1, by simp⟩) h
  change (4 : ℝ) = 0 at h01
  norm_num at h01

private theorem errataInit_layerWidth_pred : layerWidth (fun _ ↦ 3) (2 - 1) = 3 := by
  change layerWidth (fun _ ↦ 3) (0 + 1) = 3
  rw [layerWidth_succ]

private theorem errataInit_iterates :
    leastSquaresGrad errataInitM errataInitY 0 = WithLp.toLp 2 ![-1, -1, 0] ∧
    mathL2OIterate errataInitM errataInitY 4 errataInitW₀ 0 1 =
      WithLp.toLp 2 ![1 / 4, 1 / 4, 0] ∧
    leastSquaresGrad errataInitM errataInitY (WithLp.toLp 2 ![1 / 4, 1 / 4, 0]) =
      WithLp.toLp 2 ![-(1 / 2), -(1 / 4), 1 / 4] ∧
    mathL2OIterate errataInitM errataInitY 4 errataInitW₀ 0 2 =
      WithLp.toLp 2 ![3 / 8, 5 / 16, -(1 / 16)] ∧
    Matrix.toEuclideanLin errataInitM (WithLp.toLp 2 ![3 / 8, 5 / 16, -(1 / 16)]) - errataInitY =
      WithLp.toLp 2 ![-(5 / 16), 1 / 4] ∧
    leastSquaresGrad errataInitM errataInitY (WithLp.toLp 2 ![3 / 8, 5 / 16, -(1 / 16)]) =
      WithLp.toLp 2 ![-(5 / 16), -(1 / 16), 1 / 4] ∧
    mathL2OIterate errataInitM errataInitY 4 errataInitW₀ 0 3 =
      WithLp.toLp 2 ![29 / 64, 21 / 64, -(1 / 8)] ∧
    Matrix.toEuclideanLin errataInitM (WithLp.toLp 2 ![29 / 64, 21 / 64, -(1 / 8)]) - errataInitY =
      WithLp.toLp 2 ![-(7 / 32), 13 / 64] := by
  have hg0 : leastSquaresGrad errataInitM errataInitY 0 = WithLp.toLp 2 ![-1, -1, 0] := by
    ext i; fin_cases i <;>
      simp [leastSquaresGrad_def, errataInitM, errataInitY, Matrix.toLpLin_apply]
  have hX1 : mathL2OIterate errataInitM errataInitY 4 errataInitW₀ 0 1 =
      WithLp.toLp 2 ![1 / 4, 1 / 4, 0] := by
    change mathL2OIterate errataInitM errataInitY 4 errataInitW₀ 0 (0 + 1) = _
    rw [mathL2OIterate_succ, mathL2OIterate_zero, mathL2OStep_def, hg0]
    ext i; fin_cases i <;> simp [nnStepSizeVec_ofLp_apply, errataInitW₀_output]
  have hr1 : Matrix.toEuclideanLin errataInitM (WithLp.toLp 2 ![1 / 4, 1 / 4, 0]) - errataInitY =
      WithLp.toLp 2 ![-(1 / 2), 1 / 4] := by
    ext i; fin_cases i <;>
      simp [errataInitM, errataInitY, Matrix.toLpLin_apply]; norm_num
  have hg1 : leastSquaresGrad errataInitM errataInitY (WithLp.toLp 2 ![1 / 4, 1 / 4, 0]) =
      WithLp.toLp 2 ![-(1 / 2), -(1 / 4), 1 / 4] := by
    rw [leastSquaresGrad_def, hr1]
    ext i; fin_cases i <;>
      simp [errataInitM, Matrix.toLpLin_apply];
      norm_num
  have hX2 : mathL2OIterate errataInitM errataInitY 4 errataInitW₀ 0 2 =
      WithLp.toLp 2 ![3 / 8, 5 / 16, -(1 / 16)] := by
    change mathL2OIterate errataInitM errataInitY 4 errataInitW₀ 0 (1 + 1) = _
    rw [mathL2OIterate_succ, mathL2OStep_def, hX1, hg1]
    ext i; fin_cases i <;> simp [nnStepSizeVec_ofLp_apply, errataInitW₀_output] <;> norm_num
  have hr2 : Matrix.toEuclideanLin errataInitM (WithLp.toLp 2 ![3 / 8, 5 / 16, -(1 / 16)]) -
      errataInitY = WithLp.toLp 2 ![-(5 / 16), 1 / 4] := by
    ext i; fin_cases i <;>
      simp [errataInitM, errataInitY, Matrix.toLpLin_apply] <;> norm_num
  have hg2 : leastSquaresGrad errataInitM errataInitY (WithLp.toLp 2 ![3 / 8, 5 / 16, -(1 / 16)]) =
      WithLp.toLp 2 ![-(5 / 16), -(1 / 16), 1 / 4] := by
    rw [leastSquaresGrad_def, hr2]
    ext i; fin_cases i <;>
      simp [errataInitM, Matrix.toLpLin_apply];
      norm_num
  have hX3 : mathL2OIterate errataInitM errataInitY 4 errataInitW₀ 0 3 =
      WithLp.toLp 2 ![29 / 64, 21 / 64, -(1 / 8)] := by
    change mathL2OIterate errataInitM errataInitY 4 errataInitW₀ 0 (2 + 1) = _
    rw [mathL2OIterate_succ, mathL2OStep_def, hX2, hg2]
    ext i; fin_cases i <;> simp [nnStepSizeVec_ofLp_apply, errataInitW₀_output] <;> norm_num
  have hr3 : Matrix.toEuclideanLin errataInitM (WithLp.toLp 2 ![29 / 64, 21 / 64, -(1 / 8)]) -
      errataInitY = WithLp.toLp 2 ![-(7 / 32), 13 / 64] := by
    ext i; fin_cases i <;>
      simp [errataInitM, errataInitY, Matrix.toLpLin_apply] <;> norm_num
  exact ⟨hg0, hX1, hg1, hX2, hr2, hg2, hX3, hr3⟩

private theorem errataInit_minSV_pos_of_eq {m : ℕ} (hm : m = 3)
    (A : Matrix (Fin m) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : ∀ r j : Fin 3, A ⟨r.val, by omega⟩ j = B r j)
    (hB : Function.Injective B.toEuclideanLin) :
    0 < A.minSingularValue := by
  subst hm
  have hAB : A = B := by ext r j; exact hA r j
  rw [hAB, Matrix.minSingularValue_pos_iff]
  exact ⟨⟨0⟩, hB⟩

private theorem errataInit_alpha_and_loss_pos :
    0 < (mathL2OInnerOutput errataInitM errataInitY 4 errataInitW₀ 0 (2 - 1) 2).minSingularValue ∧
    0 < mathL2OTrainingLoss errataInitM errataInitY 4 2 0 errataInitW₀ ∧
    0 < (mathL2OInnerOutput errataInitM errataInitY 4 errataInitW₀ 0 (2 - 1) 3).minSingularValue ∧
    0 < mathL2OTrainingLoss errataInitM errataInitY 4 3 0 errataInitW₀ := by
  obtain ⟨_, hX1, hg1, hX2, hr2, hg2, hX3, hr3⟩ := errataInit_iterates
  have hG2_entry : ∀ r j : Fin 3,
      mathL2OInnerOutput errataInitM errataInitY 4 errataInitW₀ 0 (2 - 1) 2
        ⟨r.val, by rw [errataInit_layerWidth_pred]; exact r.isLt⟩ j =
      (Matrix.of ![![0, 0, 1], ![0, 1 / 2, 1 / 2], ![1, 1, 0]] : Matrix (Fin 3) (Fin 3) ℝ) r j := by
    intro r j
    change (mathL2OInnerOutput errataInitM errataInitY 4 errataInitW₀ 0 (0 + 1) (1 + 1))
      ⟨r.val, by rw [layerWidth_succ]; exact r.isLt⟩ j = _
    rw [mathL2OInnerOutput_succ, hiddenLayerOutput_succ, hiddenLayerOutput_zero, hX1, hg1]
    let Wh : Matrix (Fin 3) (Fin 2) ℝ := errataInitW₀.hidden 0
    have hWh : Wh = Matrix.of ![![0, 4], ![4, 2], ![4, 0]] := rfl
    change NeuralNetwork.relu
      ((Wh * featureMatrix (WithLp.toLp 2 ![1 / 4, 1 / 4, 0])
        (WithLp.toLp 2 ![-(1 / 2), -(1 / 4), 1 / 4])) r j) = _
    rw [hWh, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases j <;>
      simp [featureMatrix_apply, NeuralNetwork.relu_def] <;> norm_num
  have hG2_pos : 0 < (mathL2OInnerOutput errataInitM errataInitY 4 errataInitW₀ 0
      (2 - 1) 2).minSingularValue := by
    refine errataInit_minSV_pos_of_eq errataInit_layerWidth_pred _ _ hG2_entry (fun u v huv ↦ ?_)
    have h0 : u.ofLp 2 = v.ofLp 2 := by
      have := congrArg (fun x ↦ x.ofLp 0) huv
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
    have h1 : (1 / 2 : ℝ) * u.ofLp 1 + (1 / 2 : ℝ) * u.ofLp 2 =
        (1 / 2 : ℝ) * v.ofLp 1 + (1 / 2 : ℝ) * v.ofLp 2 := by
      have := congrArg (fun x ↦ x.ofLp 1) huv
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
    have h2 : u.ofLp 0 + u.ofLp 1 = v.ofLp 0 + v.ofLp 1 := by
      have := congrArg (fun x ↦ x.ofLp 2) huv
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
    have hu1 : u.ofLp 1 = v.ofLp 1 := by linarith
    have hu0 : u.ofLp 0 = v.ofLp 0 := by linarith
    ext i
    fin_cases i
    · exact hu0
    · exact hu1
    · exact h0
  have hloss2 : 0 < mathL2OTrainingLoss errataInitM errataInitY 4 2 0 errataInitW₀ := by
    rw [mathL2OTrainingLoss_def, leastSquaresObj_def, hX2, hr2, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    norm_num
  have hG3_entry : ∀ r j : Fin 3,
      mathL2OInnerOutput errataInitM errataInitY 4 errataInitW₀ 0 (2 - 1) 3
        ⟨r.val, by rw [errataInit_layerWidth_pred]; exact r.isLt⟩ j =
      (Matrix.of ![![0, 0, 1], ![7 / 8, 9 / 8, 1 / 4], ![3 / 2, 5 / 4, 0]] :
        Matrix (Fin 3) (Fin 3) ℝ) r j := by
    intro r j
    change (mathL2OInnerOutput errataInitM errataInitY 4 errataInitW₀ 0 (0 + 1) (2 + 1))
      ⟨r.val, by rw [layerWidth_succ]; exact r.isLt⟩ j = _
    rw [mathL2OInnerOutput_succ, hiddenLayerOutput_succ, hiddenLayerOutput_zero, hX2, hg2]
    let Wh : Matrix (Fin 3) (Fin 2) ℝ := errataInitW₀.hidden 0
    have hWh : Wh = Matrix.of ![![0, 4], ![4, 2], ![4, 0]] := rfl
    change NeuralNetwork.relu
      ((Wh * featureMatrix (WithLp.toLp 2 ![3 / 8, 5 / 16, -(1 / 16)])
        (WithLp.toLp 2 ![-(5 / 16), -(1 / 16), 1 / 4])) r j) = _
    rw [hWh, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases j <;>
      simp [featureMatrix_apply, NeuralNetwork.relu_def] <;> norm_num
  have hG3_pos : 0 < (mathL2OInnerOutput errataInitM errataInitY 4 errataInitW₀ 0
      (2 - 1) 3).minSingularValue := by
    refine errataInit_minSV_pos_of_eq errataInit_layerWidth_pred _ _ hG3_entry (fun u v huv ↦ ?_)
    have h0 : u.ofLp 2 = v.ofLp 2 := by
      have := congrArg (fun x ↦ x.ofLp 0) huv
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
    have h1 : (7 / 8 : ℝ) * u.ofLp 0 + (9 / 8 : ℝ) * u.ofLp 1 + (1 / 4 : ℝ) * u.ofLp 2 =
        (7 / 8 : ℝ) * v.ofLp 0 + (9 / 8 : ℝ) * v.ofLp 1 + (1 / 4 : ℝ) * v.ofLp 2 := by
      have := congrArg (fun x ↦ x.ofLp 1) huv
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
    have h2 : (3 / 2 : ℝ) * u.ofLp 0 + (5 / 4 : ℝ) * u.ofLp 1 =
        (3 / 2 : ℝ) * v.ofLp 0 + (5 / 4 : ℝ) * v.ofLp 1 := by
      have := congrArg (fun x ↦ x.ofLp 2) huv
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
    have hu1 : u.ofLp 1 = v.ofLp 1 := by linarith
    have hu0 : u.ofLp 0 = v.ofLp 0 := by linarith
    ext i
    fin_cases i
    · exact hu0
    · exact hu1
    · exact h0
  have hloss3 : 0 < mathL2OTrainingLoss errataInitM errataInitY 4 3 0 errataInitW₀ := by
    rw [mathL2OTrainingLoss_def, leastSquaresObj_def, hX3, hr3, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    norm_num
  exact ⟨hG2_pos, hloss2, hG3_pos, hloss3⟩

/-- Concrete $2 \times 3$ overparameterized ($b = 2 < d = 3$) rational non-vacuity witness
jointly satisfying every standing and local hypothesis of `erratum_unitC_superexp_blowup`,
`erratum_coro_lr_ub_e`, and `erratum_init_lb3_innerOutput_scaling`, with strictly positive
minimum singular value and initial training loss at both $T = 2$ and $T = 3$, together with
direct instantiations of all three refutation theorems. -/
theorem witness_errata_init :
    (2 : ℕ) < 3 ∧
    IsBetaSmooth errataInitM 4 ∧
    HasFullRowRank errataInitM 1 ∧
    Matrix.toEuclideanLin errataInitM.transpose errataInitY ≠ 0 ∧
    errataInitW₀.output = 0 ∧
    (∃ m < 2 - 1, errataInitW₀.hidden m ≠ 0) ∧
    0 < (mathL2OInnerOutput errataInitM errataInitY 4 errataInitW₀ 0
      (2 - 1) 2).minSingularValue ∧
    0 < mathL2OTrainingLoss errataInitM errataInitY 4 2 0 errataInitW₀ ∧
    0 < (mathL2OInnerOutput errataInitM errataInitY 4 errataInitW₀ 0
      (2 - 1) 3).minSingularValue ∧
    0 < mathL2OTrainingLoss errataInitM errataInitY 4 3 0 errataInitW₀ ∧
    (∀ {c : ℝ}, 0 < c →
      ∃ E : ℝ, 1 ≤ E ∧ ∀ e : ℝ, E ≤ e →
        (mathL2OInnerOutput errataInitM errataInitY 4 (scaleHiddenWeights e errataInitW₀) 0
          (2 - 1) 3).minSingularValue < c * e ^ ((3 - 1) * (2 - 1))) ∧
    (∀ {C : ℝ}, 0 < C →
      ∃ E : ℝ, 1 ≤ E ∧ ∀ e : ℝ, E ≤ e →
        let W_e := scaleHiddenWeights e errataInitW₀
        let lb := unitLambdaBar errataInitW₀ e
        let α_e := (mathL2OInnerOutput errataInitM errataInitY 4 W_e 0 (2 - 1) 2).minSingularValue
        let δ₄ := delta4 errataInitM errataInitY 4 0 lb 2 2
        let lr2 := (1 / 4 : ℝ) * ((4 : ℝ) ^ 2 / (1 : ℝ) ^ 2) * δ₄⁻¹ ^ 2 * α_e⁻¹ ^ 2
        C * e ^ ((1 : ℝ) - (2 : ℝ)) * (2 : ℝ) ^ (-4 : ℝ) < lr2 ∧
        C * e ^ ((4 / 3 : ℝ) * (1 - (2 : ℝ))) * (2 : ℝ) ^ (-(10 / 3 : ℝ)) < lr2 ∧
        C * e ^ (-((2 : ℝ) * (2 : ℝ)) - 2 * (2 : ℝ) + (2 : ℝ) + 4) *
          (2 : ℝ) ^ (-3 * (2 : ℝ) - 6) < lr2 ∧
        C * (2 : ℝ) ^ (-2 : ℝ) < lr2) ∧
    (∃ E : ℝ, 1 ≤ E ∧ ∀ e : ℝ, E ≤ e →
      let W_e := scaleHiddenWeights e errataInitW₀
      let lb := unitLambdaBar errataInitW₀ e
      let α_e := (mathL2OInnerOutput errataInitM errataInitY 4 W_e 0 (2 - 1) 2).minSingularValue
      let Θ_L := thetaProd lb 2
      let Θ_pred := thetaProd lb (2 - 1)
      let S_lam := sumInvLambdaSq lb 2
      let S_Lam := sumLambda errataInitM errataInitY 4 0 2
      let S_Lam_pred := sumLambda errataInitM errataInitY 4 0 (2 - 1)
      let Λ_T := lambdaStep errataInitM errataInitY 4 0 2
      let δ₂ := delta2 errataInitM errataInitY 4 0 lb 2 2
      let δ₄ := delta4 errataInitM errataInitY 4 0 lb 2 2
      let ζ₁ := zeta1 errataInitY 4 (0 : EuclideanSpace ℝ (Fin 3)) 2
      let ζ₂ := zeta2 errataInitM errataInitY 4 0 2
      ¬ (∀ ℓ ∈ Finset.Icc 1 2, (Θ_L / (1 * lb ℓ)) *
          ((4 : ℝ) ^ 2 * Real.sqrt 4 / (8 * (1 : ℝ) ^ 2)) * δ₄⁻¹ ^ 2 * ζ₁ * S_Lam ≤ α_e ^ 2) ∧
      ¬ (((4 : ℝ) ^ 3 / (4 * (1 : ℝ) ^ 2)) * δ₄⁻¹ ^ 2 *
          (-(1 / 2 : ℝ) * Θ_pred ^ 2 * Λ_T * S_Lam_pred +
            Θ_L ^ 2 * (Λ_T + δ₂) * S_lam * S_Lam) ≤ α_e ^ 2) ∧
      ¬ (((1 + (4 : ℝ)) * (4 : ℝ) ^ 2 * Real.sqrt 4 / (2 * (1 : ℝ) ^ 2)) * δ₄⁻¹ ^ 2 *
          Θ_L * Θ_pred * ζ₁ * ζ₂ * S_lam * S_Lam ≤ α_e ^ 3)) := by
  obtain ⟨hG2_pos, hloss2, hG3_pos, hloss3⟩ := errataInit_alpha_and_loss_pos
  refine ⟨by decide, errataInitM_isBetaSmooth, errataInitM_hasFullRowRank,
    errataInitM_transpose_Y_ne_zero, errataInitW₀_output, errataInitW₀_hidden_ne,
    hG2_pos, hloss2, hG3_pos, hloss3, ?_, ?_, ?_⟩
  · intro c hc
    exact erratum_init_lb3_innerOutput_scaling (le_refl 2) (le_refl 3) errataInitM errataInitY 4
      errataInitW₀ errataInitW₀_output 0 hc
  · intro C hC
    simpa only [Nat.cast_ofNat] using erratum_coro_lr_ub_e (le_refl 2) (by omega : 1 ≤ 2)
      errataInitM errataInitY errataInitM_transpose_Y_ne_zero
      errataInitM_isBetaSmooth errataInitM_hasFullRowRank errataInitW₀ errataInitW₀_output
      errataInitW₀_hidden_ne hG2_pos hC
  · obtain ⟨E, hE1, hE⟩ := erratum_unitC_superexp_blowup (le_refl 2) (by omega : 1 ≤ 2)
      errataInitM errataInitY errataInitM_transpose_Y_ne_zero (by norm_num : (0 : ℝ) < 4)
      (by norm_num : (0 : ℝ) < 1) errataInitW₀ errataInitW₀_output errataInitW₀_hidden_ne
    refine ⟨E, hE1, fun e he ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hE e he
    exact ⟨h1, h2, h3 (le_refl 2)⟩

end Papers.arxiv_2501_18092
