module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabia Bayer, Remco I. Leine, "Explicit
   error bounds and guaranteed convergence of the Koopman-Hill projection stability method for
   linear time-periodic dynamics", arXiv:2503.21318v2, https://arxiv.org/abs/2503.21318, DOI:
   https://doi.org/10.1007/s00332-026-10287-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21318.Subharmonic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Scalar LTP Example and Optimal Decay Parameterization

Formalizes Section 6.1 (`\label{sec:examples}`) of `arXiv:2503.21318v2`:

* Closed-form fundamental solution matrix `scalarFundMat` of the scalar linear time-periodic ODE
  $\dot{y} = (\beta + 2\gamma \cos t) y$ (`\label{eq:example:scalar:dynamics}`,
  `\label{eq:example:scalar:phi}`),
* Exponential decay parameterization `(scalarDecayA, scalarDecayB)` in $\varepsilon \in (0, 1)$,
* Direct and subharmonic Koopman-Hill error bounds (`\label{eq:example:bound}`),
* Piecewise optimal decay bound `scalarOptBound` (`\label{eq:example:scalar:E*}`) and branch
  parameter validity lemmas (`scalarDecayA_opt_branch_one`, `scalarDecayA_opt_branch_two`),
* Global minimization lemmas `pow_mul_exp_div_min` ($\varepsilon^* = c / N$) and
  `scalar_bound_min_of_le_beta` ($\varepsilon^{**} = 2\gamma / \beta$).

## Main declarations

* **Scalar ODE & propagator**: `scalarSys`, `scalarSys_def`, `scalarSys_apply`,
  `continuous_scalarSys`, `periodic_scalarSys`, `scalarFourierCoeff`, `scalarFourierCoeff_def`,
  `scalarFourierCoeff_zero`, `scalarFourierCoeff_one`, `scalarFourierCoeff_neg_one`,
  `scalarFourierCoeff_eq_zero_of_two_le`, `hasSum_scalarFourierCoeff`, `scalarFundMat`,
  `scalarFundMat_def`, `scalarFundMat_zero`, `hasDerivAt_scalarFundMat`,
  `dysonSeriesLeft_scalarSys_eq`.
* **Exponential decay parameterization**: `scalarDecayA`, `scalarDecayA_def`, `scalarDecayB`,
  `scalarDecayB_def`, `log_two_lt_scalarDecayB`, `two_mul_exp_neg_scalarDecayB`,
  `scalar_decay_le`, `scalarDecayA_opt_branch_one`, `scalarDecayA_opt_branch_two`.
* **Error bounds & optimal bound $E^*$**: `norm_lpOp_dysonSeriesLeft_sub_direct_scalar_le`,
  `norm_lpOp_dysonSeriesLeft_sub_subh_scalar_le`, `scalarOptBound`, `scalarOptBound_def`,
  `norm_lpOp_dysonSeriesLeft_sub_direct_scalar_opt_le`,
  `norm_lpOp_dysonSeriesLeft_sub_subh_scalar_opt_le`, `pow_mul_exp_div_min`,
  `scalar_bound_min_of_le_beta`.

## Source correspondence

* `main.tex` (`arXiv:2503.21318v2`): Section 6.1 (L1093--L1176).

-/

@[expose] public section

namespace Papers.arxiv_2503_21318

open Filter
open scoped Matrix ENNReal

section ScalarExample

open scoped Matrix.Norms.Operator

private lemma norm_lpOp_smul_one_fin_one (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℂ) :
    ‖lpOp p (c • (1 : Matrix (Fin 1) (Fin 1) ℂ))‖ = ‖c‖ := by
  let e₀ : WithLp p (Fin 1 → ℂ) := PiLp.single p 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hdecomp (x : WithLp p (Fin 1 → ℂ)) : x = (x.ofLp 0) • e₀ := by
    ext i; fin_cases i; simp [e₀]
  have hnorm_eq (x : WithLp p (Fin 1 → ℂ)) : ‖x‖ = ‖x.ofLp 0‖ := by
    calc ‖x‖ = ‖(x.ofLp 0) • e₀‖ := congrArg norm (hdecomp x)
      _ = ‖x.ofLp 0‖ * ‖e₀‖ := norm_smul _ _
      _ = ‖x.ofLp 0‖ := by rw [he₀, mul_one]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun x ↦ ?_
    have hy : (lpOp p (c • (1 : Matrix (Fin 1) (Fin 1) ℂ)) x).ofLp 0 = c * x.ofLp 0 := by
      simp
    rw [hnorm_eq, hy, hnorm_eq, norm_mul]
  · calc ‖c‖ = ‖c * (1 : ℂ)‖ := by rw [mul_one]
      _ = ‖lpOp p (c • (1 : Matrix (Fin 1) (Fin 1) ℂ)) e₀‖ := by
        rw [hnorm_eq]; simp [e₀]
      _ ≤ ‖lpOp p (c • (1 : Matrix (Fin 1) (Fin 1) ℂ))‖ * ‖e₀‖ :=
        (lpOp p _).le_opNorm e₀
      _ = ‖lpOp p (c • (1 : Matrix (Fin 1) (Fin 1) ℂ))‖ := by rw [he₀, mul_one]

private lemma fourierProd_zero_of_pos {n m : ℕ} (hm : 0 < m) (q : Fin m → ℤ) :
    fourierProd (0 : ℤ → Matrix (Fin n) (Fin n) ℂ) q = 0 := by
  rw [fourierProd_def]
  refine List.prod_eq_zero (List.mem_ofFn.2 ⟨⟨0, hm⟩, rfl⟩)

/-- Scalar linear time-periodic matrix `J(t) = (β + 2 γ cos t) • 1`. -/
noncomputable def scalarSys (β γ t : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  ((β + 2 * γ * Real.cos t : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)

/-- Definitional unfolding of `scalarSys`. -/
theorem scalarSys_def (β γ t : ℝ) :
    scalarSys β γ t = ((β + 2 * γ * Real.cos t : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := rfl

/-- Entry evaluation of `scalarSys`. -/
@[simp, grind =] theorem scalarSys_apply (β γ t : ℝ) (i j : Fin 1) :
    scalarSys β γ t i j = ((β + 2 * γ * Real.cos t : ℝ) : ℂ) := by
  fin_cases i; fin_cases j; simp [scalarSys_def]

/-- Continuity of `t ↦ scalarSys β γ t`. -/
theorem continuous_scalarSys (β γ : ℝ) : Continuous (scalarSys β γ) := by
  rw [show scalarSys β γ = fun t ↦ ((β + 2 * γ * Real.cos t : ℝ) : ℂ) • 1 from
    funext (scalarSys_def β γ)]
  fun_prop

/-- `2π`-periodicity of `t ↦ scalarSys β γ t`. -/
theorem periodic_scalarSys (β γ : ℝ) : Function.Periodic (scalarSys β γ) (2 * Real.pi) :=
  fun t ↦ by simp [scalarSys_def, Real.cos_add_two_pi]

/-- Fourier coefficients of the scalar system `scalarSys β γ`. -/
def scalarFourierCoeff (β γ : ℝ) (k : ℤ) : Matrix (Fin 1) (Fin 1) ℂ :=
  if k = 0 then (β : ℂ) • 1 else if k = 1 ∨ k = -1 then (γ : ℂ) • 1 else 0

/-- Definitional unfolding of `scalarFourierCoeff`. -/
theorem scalarFourierCoeff_def (β γ : ℝ) (k : ℤ) :
    scalarFourierCoeff β γ k =
      if k = 0 then (β : ℂ) • 1 else if k = 1 ∨ k = -1 then (γ : ℂ) • 1 else 0 := rfl

@[simp, grind =] theorem scalarFourierCoeff_zero (β γ : ℝ) :
    scalarFourierCoeff β γ 0 = (β : ℂ) • 1 := rfl

@[simp, grind =] theorem scalarFourierCoeff_one (β γ : ℝ) :
    scalarFourierCoeff β γ 1 = (γ : ℂ) • 1 := by simp [scalarFourierCoeff_def]

@[simp, grind =] theorem scalarFourierCoeff_neg_one (β γ : ℝ) :
    scalarFourierCoeff β γ (-1) = (γ : ℂ) • 1 := by simp [scalarFourierCoeff_def]

/-- Vanishing of higher harmonics (`2 ≤ |k|`) for `scalarFourierCoeff`. -/
theorem scalarFourierCoeff_eq_zero_of_two_le {β γ : ℝ} {k : ℤ} (hk : 2 ≤ |k|) :
    scalarFourierCoeff β γ k = 0 := by
  rw [scalarFourierCoeff_def]
  split_ifs with h0 h1
  · subst h0; simp at hk
  · rcases h1 with rfl | rfl <;> simp at hk
  · rfl

/-- Finite-support Fourier series convergence for `scalarSys β γ` at frequency `ω = 1`. -/
theorem hasSum_scalarFourierCoeff (β γ t : ℝ) :
    HasSum (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (1 : ℂ) * (t : ℂ)) •
      scalarFourierCoeff β γ k) (scalarSys β γ t) := by
  let f : ℤ → Matrix (Fin 1) (Fin 1) ℂ := fun k ↦
    Complex.exp (Complex.I * (k : ℂ) * (1 : ℂ) * (t : ℂ)) • scalarFourierCoeff β γ k
  let S : Finset ℤ := {-1, 0, 1}
  have hsum : ∑ k ∈ S, f k = scalarSys β γ t := by
    simp only [S, f, Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, mul_neg, mul_one, mul_zero, zero_mul,
      Complex.exp_zero, one_smul, scalarFourierCoeff_neg_one, scalarFourierCoeff_zero,
      scalarFourierCoeff_one, scalarSys_def]
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
    have hcos : 2 * Complex.cos (t : ℂ) =
        Complex.exp ((t : ℂ) * Complex.I) + Complex.exp (-(t : ℂ) * Complex.I) :=
      Complex.two_cos (t : ℂ)
    have h1 : Complex.I * (t : ℂ) = (t : ℂ) * Complex.I := by ring
    have h2 : -Complex.I * (t : ℂ) = -(t : ℂ) * Complex.I := by ring
    rw [h1, h2]
    linear_combination -(γ : ℂ) * hcos
  rw [← hsum]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  have hk2 : 2 ≤ |k| := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    by_cases hkpos : 0 ≤ k
    · rw [abs_of_nonneg hkpos]; omega
    · rw [abs_of_neg (not_le.1 hkpos)]; omega
  simp [scalarFourierCoeff_eq_zero_of_two_le hk2]

/-- Closed-form fundamental solution $\phi(t, \beta, \gamma) = \exp(\beta t + 2 \gamma \sin t) I_1$
of the scalar system `scalarSys β γ`. -/
noncomputable def scalarFundMat (β γ t : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  ((Real.exp (β * t + 2 * γ * Real.sin t) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)

/-- Definitional unfolding of `scalarFundMat`. -/
theorem scalarFundMat_def (β γ t : ℝ) :
    scalarFundMat β γ t =
      ((Real.exp (β * t + 2 * γ * Real.sin t) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := rfl

/-- Initial condition `scalarFundMat β γ 0 = 1`. -/
@[simp, grind =] theorem scalarFundMat_zero (β γ : ℝ) : scalarFundMat β γ 0 = 1 := by
  simp [scalarFundMat_def]

/-- Differential equation satisfied by `scalarFundMat`. -/
theorem hasDerivAt_scalarFundMat (β γ t : ℝ) :
    HasDerivAt (scalarFundMat β γ) (scalarSys β γ t * scalarFundMat β γ t) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ β * s + 2 * γ * Real.sin s) (β + 2 * γ * Real.cos t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ β * s) β t := by simpa using (hasDerivAt_id t).const_mul β
    exact h1.add ((Real.hasDerivAt_sin t).const_mul (2 * γ))
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (β * s + 2 * γ * Real.sin s))
      (Real.exp (β * t + 2 * γ * Real.sin t) * (β + 2 * γ * Real.cos t)) t :=
    (Real.hasDerivAt_exp _).comp t harg
  have hC : HasDerivAt (fun s : ℝ ↦ ((Real.exp (β * s + 2 * γ * Real.sin s) : ℝ) : ℂ))
      (((Real.exp (β * t + 2 * γ * Real.sin t) * (β + 2 * γ * Real.cos t) : ℝ) : ℂ)) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hexp
  refine (hC.smul_const (1 : Matrix (Fin 1) (Fin 1) ℂ)).congr_deriv ?_
  ext i j; fin_cases i; fin_cases j
  simp [scalarSys_def, scalarFundMat_def, Matrix.mul_apply]
  ring

/-- The propagator `TauCeti.dysonSeriesLeft (scalarSys β γ) t` equals `scalarFundMat β γ t`. -/
theorem dysonSeriesLeft_scalarSys_eq (β γ t : ℝ) :
    TauCeti.dysonSeriesLeft (scalarSys β γ) t = scalarFundMat β γ t :=
  (fundMat_unique (continuous_scalarSys β γ) (scalarFundMat_zero β γ)
    (hasDerivAt_scalarFundMat β γ) t).symm

/-- Amplitude parameter $a(\varepsilon) = \max\{|\beta|, 2|\gamma|/\varepsilon\}$. -/
noncomputable def scalarDecayA (β γ ε : ℝ) : ℝ := max |β| (2 * |γ| / ε)

/-- Definitional unfolding of `scalarDecayA`. -/
theorem scalarDecayA_def (β γ ε : ℝ) : scalarDecayA β γ ε = max |β| (2 * |γ| / ε) := rfl

/-- Decay-rate parameterization $b(\varepsilon) = \ln 2 - \ln \varepsilon$. -/
noncomputable def scalarDecayB (ε : ℝ) : ℝ := Real.log 2 - Real.log ε

/-- Definitional unfolding of `scalarDecayB`. -/
theorem scalarDecayB_def (ε : ℝ) : scalarDecayB ε = Real.log 2 - Real.log ε := rfl

/-- On `0 < ε < 1`, `Real.log 2 < scalarDecayB ε`. -/
theorem log_two_lt_scalarDecayB {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Real.log 2 < scalarDecayB ε := by
  rw [scalarDecayB_def]; linarith [Real.log_neg hε0 hε1]

/-- Base simplification identity $2 e^{-b(\varepsilon)} = \varepsilon$ for `0 < ε`. -/
@[simp, grind =] theorem two_mul_exp_neg_scalarDecayB {ε : ℝ} (hε : 0 < ε) :
    2 * Real.exp (-scalarDecayB ε) = ε := by
  rw [scalarDecayB_def, neg_sub, Real.exp_sub, Real.exp_log hε, Real.exp_log two_pos]
  ring

/-- Exponential decay estimate for `scalarFourierCoeff β γ` under `(scalarDecayA, scalarDecayB)`
for every `0 < ε` and `1 ≤ p ≤ ⊤`. -/
theorem scalar_decay_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {β γ ε : ℝ} (hε0 : 0 < ε) (k : ℤ) :
    ‖lpOp p (scalarFourierCoeff β γ k)‖ ≤
      scalarDecayA β γ ε * Real.exp (-scalarDecayB ε * |(k : ℝ)|) := by
  have ha0 : 0 ≤ scalarDecayA β γ ε := le_trans (abs_nonneg β) (le_max_left _ _)
  by_cases hk0 : k = 0
  · subst hk0
    rw [scalarFourierCoeff_zero, norm_lpOp_smul_one_fin_one]
    simp [scalarDecayA_def]
  · by_cases hk1 : k = 1 ∨ k = -1
    · have hnorm : ‖lpOp p (scalarFourierCoeff β γ k)‖ = |γ| := by
        rcases hk1 with rfl | rfl
        · rw [scalarFourierCoeff_one, norm_lpOp_smul_one_fin_one, Complex.norm_real,
            Real.norm_eq_abs]
        · rw [scalarFourierCoeff_neg_one, norm_lpOp_smul_one_fin_one, Complex.norm_real,
            Real.norm_eq_abs]
      have hk_abs : |(k : ℝ)| = 1 := by rcases hk1 with rfl | rfl <;> norm_num
      have hexp : ε / 2 = Real.exp (-scalarDecayB ε) := by
        linarith [two_mul_exp_neg_scalarDecayB hε0]
      rw [hnorm, hk_abs, mul_one]
      calc |γ| = (2 * |γ| / ε) * (ε / 2) := by field_simp [hε0.ne']
        _ = (2 * |γ| / ε) * Real.exp (-scalarDecayB ε) := by rw [hexp]
        _ ≤ scalarDecayA β γ ε * Real.exp (-scalarDecayB ε) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    · have hk2 : 2 ≤ |k| := by
        by_cases hkpos : 0 ≤ k
        · rw [abs_of_nonneg hkpos]; omega
        · rw [abs_of_neg (not_le.1 hkpos)]; omega
      rw [scalarFourierCoeff_eq_zero_of_two_le hk2, lpOp_zero, norm_zero]
      exact mul_nonneg ha0 (Real.exp_pos _).le

/-- Direct Koopman-Hill error bound for the scalar LTP system `scalarSys β γ`. -/
theorem norm_lpOp_dysonSeriesLeft_sub_direct_scalar_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ)
    {β γ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (t : ℝ) :
    ‖lpOp p (TauCeti.dysonSeriesLeft (scalarSys β γ) t -
        directKoopmanHill N 1 (scalarFourierCoeff β γ) t)‖ ≤
      ε ^ N * (Real.exp |4 * scalarDecayA β γ ε * t| - 1) := by
  by_cases h0 : β = 0 ∧ γ = 0
  · rcases h0 with ⟨rfl, rfl⟩
    have hsys : scalarSys 0 0 = 0 := by ext s i j; simp
    have hcoeff : scalarFourierCoeff 0 0 = 0 := by
      funext k; rw [scalarFourierCoeff_def]; split_ifs <;> simp
    have hdh : directKoopmanHill N 1 (0 : ℤ → Matrix (Fin 1) (Fin 1) ℂ) t = 1 := by
      rw [directKoopmanHill_eq_tsum]
      simp [fourierProd_zero_of_pos]
    have hzero : TauCeti.dysonSeriesLeft (0 : ℝ → Matrix (Fin 1) (Fin 1) ℂ) t = 1 := by
      change TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℂ)) t = 1
      rw [TauCeti.dysonSeriesLeft_const, smul_zero, NormedSpace.exp_zero]
    rw [hsys, hzero, hcoeff, hdh, sub_self, lpOp_zero, norm_zero]
    exact mul_nonneg (pow_nonneg hε0.le _) (sub_nonneg.2 (Real.one_le_exp (abs_nonneg _)))
  · have ha : 0 < scalarDecayA β γ ε := by
      rw [scalarDecayA_def, lt_max_iff]
      by_cases hβ : β = 0
      · exact Or.inr (div_pos (mul_pos two_pos (abs_pos.2 (fun hγ ↦ h0 ⟨hβ, hγ⟩))) hε0)
      · exact Or.inl (abs_pos.2 hβ)
    simpa only [two_mul_exp_neg_scalarDecayB hε0] using
      norm_lpOp_dysonSeriesLeft_sub_directKoopmanHill_le p ha (log_two_lt_scalarDecayB hε0 hε1)
        (scalar_decay_le p hε0) (hasSum_scalarFourierCoeff β γ) N t

/-- Subharmonic Koopman-Hill error bound for the scalar LTP system `scalarSys β γ`. -/
theorem norm_lpOp_dysonSeriesLeft_sub_subh_scalar_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ)
    {β γ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (t : ℝ) :
    ‖lpOp p (TauCeti.dysonSeriesLeft (scalarSys β γ) t -
        subharmonicKoopmanHill N 1 (scalarFourierCoeff β γ) t)‖ ≤
      ε ^ (2 * N) * (Real.exp |4 * scalarDecayA β γ ε * t| - 1) := by
  by_cases h0 : β = 0 ∧ γ = 0
  · rcases h0 with ⟨rfl, rfl⟩
    have hsys : scalarSys 0 0 = 0 := by ext s i j; simp
    have hcoeff : scalarFourierCoeff 0 0 = 0 := by
      funext k; rw [scalarFourierCoeff_def]; split_ifs <;> simp
    have hsh : subharmonicKoopmanHill N 1 (0 : ℤ → Matrix (Fin 1) (Fin 1) ℂ) t = 1 := by
      rw [subharmonicKoopmanHill_eq_tsum]
      simp [fourierProd_zero_of_pos]
    have hzero : TauCeti.dysonSeriesLeft (0 : ℝ → Matrix (Fin 1) (Fin 1) ℂ) t = 1 := by
      change TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℂ)) t = 1
      rw [TauCeti.dysonSeriesLeft_const, smul_zero, NormedSpace.exp_zero]
    rw [hsys, hzero, hcoeff, hsh, sub_self, lpOp_zero, norm_zero]
    exact mul_nonneg (pow_nonneg hε0.le _) (sub_nonneg.2 (Real.one_le_exp (abs_nonneg _)))
  · have ha : 0 < scalarDecayA β γ ε := by
      rw [scalarDecayA_def, lt_max_iff]
      by_cases hβ : β = 0
      · exact Or.inr (div_pos (mul_pos two_pos (abs_pos.2 (fun hγ ↦ h0 ⟨hβ, hγ⟩))) hε0)
      · exact Or.inl (abs_pos.2 hβ)
    simpa only [two_mul_exp_neg_scalarDecayB hε0] using
      norm_lpOp_dysonSeriesLeft_sub_subh_le p ha (log_two_lt_scalarDecayB hε0 hε1)
        (scalar_decay_le p hε0) (hasSum_scalarFourierCoeff β γ) N t

/-- Piecewise optimal error bound $E^*$ over $\varepsilon \in (0, 1)$ for systems with zeroth-mode
norm $\beta$ and first-harmonic norm $\gamma$. -/
noncomputable def scalarOptBound (β γ t : ℝ) (N : ℕ) : ℝ :=
  if β < (N : ℝ) / (4 * t) then (8 * γ * t / (N : ℝ)) ^ N * (Real.exp (N : ℝ) - 1)
  else (2 * γ / β) ^ N * (Real.exp (4 * β * t) - 1)

/-- Definitional unfolding of `scalarOptBound`. -/
theorem scalarOptBound_def (β γ t : ℝ) (N : ℕ) :
    scalarOptBound β γ t N =
      if β < (N : ℝ) / (4 * t) then (8 * γ * t / (N : ℝ)) ^ N * (Real.exp (N : ℝ) - 1)
      else (2 * γ / β) ^ N * (Real.exp (4 * β * t) - 1) := rfl

/-- First-regime parameter validation (`β < N / (4 * t)`): `ε* = 8 * γ * t / N` lies in `(0, 1)`
and satisfies `4 * scalarDecayA β γ ε* * t = N`. -/
theorem scalarDecayA_opt_branch_one {β γ t : ℝ} {N : ℕ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (ht : 0 < t) (hN : 8 * γ * t < (N : ℝ)) (hreg : β < (N : ℝ) / (4 * t)) :
    let ε := 8 * γ * t / (N : ℝ)
    0 < ε ∧ ε < 1 ∧ 4 * scalarDecayA β γ ε * t = (N : ℝ) := by
  intro ε
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := (div_lt_one hN_pos).2 hN
  have h2γ : 2 * |γ| / ε = (N : ℝ) / (4 * t) := by
    rw [abs_of_pos hγ]; dsimp [ε]; field_simp [hγ.ne', ht.ne', hN_pos.ne']; ring
  have ha : scalarDecayA β γ ε = (N : ℝ) / (4 * t) := by
    rw [scalarDecayA_def, h2γ, abs_of_nonneg hβ, max_eq_right hreg.le]
  refine ⟨hε0, hε1, ?_⟩
  rw [ha]; field_simp [ht.ne']

/-- Second-regime parameter validation (`2 * γ < β`): `ε** = 2 * γ / β` lies in `(0, 1)` and
satisfies `4 * scalarDecayA β γ ε** * t = 4 * β * t`. -/
theorem scalarDecayA_opt_branch_two {β γ t : ℝ} (hγ : 0 < γ) (h2γβ : 2 * γ < β) :
    let ε := 2 * γ / β
    0 < ε ∧ ε < 1 ∧ 4 * scalarDecayA β γ ε * t = 4 * β * t := by
  intro ε
  have hβ_pos : 0 < β := lt_trans (by positivity) h2γβ
  have hε0 : 0 < ε := div_pos (by positivity) hβ_pos
  have hε1 : ε < 1 := (div_lt_one hβ_pos).2 h2γβ
  have h2γ : 2 * |γ| / ε = β := by
    rw [abs_of_pos hγ]; dsimp [ε]; field_simp [hγ.ne', hβ_pos.ne']
  have ha : scalarDecayA β γ ε = β := by
    rw [scalarDecayA_def, h2γ, abs_of_pos hβ_pos, max_self]
  exact ⟨hε0, hε1, by rw [ha]⟩

/-- Optimal direct Koopman-Hill error bound achieving `scalarOptBound β γ t N` for `scalarSys β γ`
under the regime validity condition placing `ε*` or `ε**` in `(0, 1)`. -/
theorem norm_lpOp_dysonSeriesLeft_sub_direct_scalar_opt_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ)
    {β γ t : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) (ht : 0 < t)
    (hopt : if β < (N : ℝ) / (4 * t) then 8 * γ * t < (N : ℝ) else 2 * γ < β) :
    ‖lpOp p (TauCeti.dysonSeriesLeft (scalarSys β γ) t -
        directKoopmanHill N 1 (scalarFourierCoeff β γ) t)‖ ≤
      scalarOptBound β γ t N := by
  rw [scalarOptBound_def]
  split_ifs at hopt ⊢ with hreg
  · obtain ⟨hε0, hε1, ha4⟩ := scalarDecayA_opt_branch_one hβ hγ ht hopt hreg
    have hb := norm_lpOp_dysonSeriesLeft_sub_direct_scalar_le p N (β := β) (γ := γ) hε0 hε1 t
    rw [ha4, abs_of_nonneg (Nat.cast_nonneg N)] at hb
    exact hb
  · obtain ⟨hε0, hε1, ha4⟩ := scalarDecayA_opt_branch_two hγ hopt
    have hb := norm_lpOp_dysonSeriesLeft_sub_direct_scalar_le p N (β := β) (γ := γ) hε0 hε1 t
    have h4βt : 0 ≤ 4 * β * t := by
      have hβ_pos : 0 < β := lt_trans (by positivity) hopt
      positivity
    rw [ha4, abs_of_nonneg h4βt] at hb
    exact hb

/-- Optimal subharmonic Koopman-Hill error bound achieving `scalarOptBound β γ t (2 * N)` for
`scalarSys β γ` under the regime validity condition placing `ε*` or `ε**` in `(0, 1)`. -/
theorem norm_lpOp_dysonSeriesLeft_sub_subh_scalar_opt_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ)
    {β γ t : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) (ht : 0 < t)
    (hopt : if β < ((2 * N : ℕ) : ℝ) / (4 * t) then 8 * γ * t < ((2 * N : ℕ) : ℝ)
      else 2 * γ < β) :
    ‖lpOp p (TauCeti.dysonSeriesLeft (scalarSys β γ) t -
        subharmonicKoopmanHill N 1 (scalarFourierCoeff β γ) t)‖ ≤
      scalarOptBound β γ t (2 * N) := by
  rw [scalarOptBound_def]
  split_ifs at hopt ⊢ with hreg
  · obtain ⟨hε0, hε1, ha4⟩ := scalarDecayA_opt_branch_one hβ hγ ht hopt hreg
    have hb := norm_lpOp_dysonSeriesLeft_sub_subh_scalar_le p N (β := β) (γ := γ) hε0 hε1 t
    rw [ha4, abs_of_nonneg (Nat.cast_nonneg (2 * N))] at hb
    exact hb
  · obtain ⟨hε0, hε1, ha4⟩ := scalarDecayA_opt_branch_two hγ hopt
    have hb := norm_lpOp_dysonSeriesLeft_sub_subh_scalar_le p N (β := β) (γ := γ) hε0 hε1 t
    have h4βt : 0 ≤ 4 * β * t := by
      have hβ_pos : 0 < β := lt_trans (by positivity) hopt
      positivity
    rw [ha4, abs_of_nonneg h4βt] at hb
    exact hb

/-- Exact global minimization of $\varepsilon^N \exp(c / \varepsilon)$ on $(0, \infty)$ at
$\varepsilon^* = c / N$. -/
theorem pow_mul_exp_div_min {N : ℕ} (hN : 1 ≤ N) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    (c / (N : ℝ)) ^ N * Real.exp (N : ℝ) ≤ ε ^ N * Real.exp (c / ε) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  let y : ℝ := c / ((N : ℝ) * ε)
  have hy_pos : 0 < y := by positivity
  have hineq : y ≤ Real.exp (y - 1) := by linarith [Real.add_one_le_exp (y - 1)]
  have hpow : y ^ N ≤ (Real.exp (y - 1)) ^ N := pow_le_pow_left₀ hy_pos.le hineq N
  have hexp_pow : (Real.exp (y - 1)) ^ N = Real.exp ((N : ℝ) * (y - 1)) := by
    rw [← Real.exp_nat_mul]
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hpow.trans_eq hexp_pow) (pow_nonneg hε.le N))
    (Real.exp_pos (N : ℝ)).le
  have hlhs : (c / (N : ℝ)) ^ N * Real.exp (N : ℝ) =
      ε ^ N * y ^ N * Real.exp (N : ℝ) := by
    have hεy : ε * y = c / (N : ℝ) := by dsimp [y]; field_simp [hN0.ne', hε.ne']
    rw [← hεy, mul_pow]
  have hrhs : ε ^ N * Real.exp (c / ε) = ε ^ N * Real.exp ((N : ℝ) * (y - 1) + (N : ℝ)) := by
    have hNy : (N : ℝ) * (y - 1) + (N : ℝ) = c / ε := by
      dsimp [y]; field_simp [hN0.ne', hε.ne']; ring
    rw [hNy]
  rw [← hlhs, mul_assoc, ← Real.exp_add, ← hrhs] at hmul
  exact hmul

/-- Exact global minimization of the scalar bound in the second regime (`N / (4 * t) ≤ β`):
$\varepsilon^{**} = 2\gamma / \beta$ globally minimizes
$\varepsilon \mapsto \varepsilon^N (\exp(4 a(\varepsilon) t) - 1)$ on $(0, \infty)$. -/
theorem scalar_bound_min_of_le_beta {N : ℕ} (hN : 1 ≤ N) {β γ t ε : ℝ}
    (hγ : 0 < γ) (ht : 0 < t) (hreg : (N : ℝ) / (4 * t) ≤ β) (hε : 0 < ε) :
    (2 * γ / β) ^ N * (Real.exp (4 * β * t) - 1) ≤
      ε ^ N * (Real.exp |4 * scalarDecayA β γ ε * t| - 1) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hreg
  let εstar : ℝ := 2 * γ / β
  have hεstar_pos : 0 < εstar := by positivity
  have ha_nonneg (x : ℝ) : 0 ≤ 4 * scalarDecayA β γ x * t := by
    have : 0 ≤ scalarDecayA β γ x := le_trans (abs_nonneg β) (le_max_left _ _)
    positivity
  rw [abs_of_nonneg (ha_nonneg ε)]
  rcases le_or_gt εstar ε with hle | hlt
  · have h2γ : 2 * |γ| / ε ≤ β := by
      rw [abs_of_pos hγ, div_le_iff₀ hε]
      calc 2 * γ = εstar * β := by dsimp [εstar]; field_simp [hβ_pos.ne']
        _ ≤ ε * β := mul_le_mul_of_nonneg_right hle hβ_pos.le
        _ = β * ε := mul_comm _ _
    have ha_eq : scalarDecayA β γ ε = β := by
      rw [scalarDecayA_def, abs_of_pos hβ_pos, max_eq_left h2γ]
    rw [ha_eq]
    have hexp : 0 ≤ Real.exp (4 * β * t) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hεstar_pos.le hle N) hexp
  · let c : ℝ := 8 * γ * t
    have hc : 0 < c := by positivity
    let f : ℝ → ℝ := fun x ↦ x ^ N * (Real.exp (c / x) - 1)
    have hf_val {x : ℝ} (hx0 : 0 < x) (hxle : x ≤ εstar) :
        x ^ N * (Real.exp (4 * scalarDecayA β γ x * t) - 1) = f x := by
      have h2γ : β ≤ 2 * |γ| / x := by
        rw [abs_of_pos hγ, le_div_iff₀ hx0]
        calc β * x ≤ β * εstar := mul_le_mul_of_nonneg_left hxle hβ_pos.le
          _ = 2 * γ := by dsimp [εstar]; field_simp [hβ_pos.ne']
      have ha_eq : scalarDecayA β γ x = 2 * |γ| / x := by
        rw [scalarDecayA_def, abs_of_pos hβ_pos, max_eq_right h2γ]
      rw [ha_eq, abs_of_pos hγ]
      have h4 : 4 * (2 * γ / x) * t = c / x := by dsimp [c]; ring
      rw [h4]
    have hf_star : f εstar = (2 * γ / β) ^ N * (Real.exp (4 * β * t) - 1) := by
      rw [← hf_val hεstar_pos le_rfl]
      have ha_eq : scalarDecayA β γ εstar = β := by
        rw [scalarDecayA_def, abs_of_pos hγ, abs_of_pos hβ_pos]
        have : 2 * γ / εstar = β := by dsimp [εstar]; field_simp [hγ.ne', hβ_pos.ne']
        rw [this, max_self]
      rw [ha_eq]
    have hεstar_le : εstar ≤ c / (N : ℝ) := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
      dsimp [εstar, c]
      rw [div_le_div_iff₀ hβ_pos hN_pos]
      have h1 := mul_le_mul_of_nonneg_left hreg (by positivity : 0 ≤ 8 * γ * t)
      have h2 : 8 * γ * t * ((N : ℝ) / (4 * t)) = 2 * γ * (N : ℝ) := by
        field_simp [ht.ne']; ring
      linarith
    have hcont : ContinuousOn f (Set.Icc ε εstar) := by
      refine ContinuousOn.mul (continuous_pow N).continuousOn ?_
      refine ContinuousOn.sub ?_ continuousOn_const
      refine Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div continuousOn_id fun x hx ↦ (lt_of_lt_of_le hε hx.1).ne')
    have hderiv : ∀ x ∈ interior (Set.Icc ε εstar), deriv f x < 0 := by
      intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := lt_trans hε hx.1
      have hxcN : x < c / (N : ℝ) := lt_of_lt_of_le hx.2 hεstar_le
      have hxN : (N : ℝ) < c / x := (lt_div_iff₀ hx0).2 <| by
        have := (lt_div_iff₀ (Nat.cast_pos.2 hN : (0 : ℝ) < N)).1 hxcN
        linarith
      let dval : ℝ :=
        (N : ℝ) * x ^ (N - 1) * (Real.exp (c / x) - 1) +
          x ^ N * (Real.exp (c / x) * (-c / x ^ 2))
      have hd_pow : HasDerivAt (fun y : ℝ ↦ y ^ N) ((N : ℝ) * x ^ (N - 1)) x :=
        hasDerivAt_pow N x
      have hd_div : HasDerivAt (fun y : ℝ ↦ c / y) (-c / x ^ 2) x :=
        ((hasDerivAt_const x c).div (hasDerivAt_id' x) hx0.ne').congr_deriv (by ring)
      have hd_exp : HasDerivAt (fun y : ℝ ↦ Real.exp (c / y) - 1)
          (Real.exp (c / x) * (-c / x ^ 2)) x :=
        ((Real.hasDerivAt_exp (c / x)).comp x hd_div).sub_const 1
      have hd : HasDerivAt f dval x := hd_pow.mul hd_exp
      rw [hd.deriv]
      have hfac : dval = x ^ (N - 1) * (((N : ℝ) - c / x) * Real.exp (c / x) - (N : ℝ)) := by
        dsimp [dval]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
        subst hk
        simp only [Nat.succ_sub_one, pow_succ]
        field_simp [hx0.ne']
        ring
      rw [hfac]
      have hneg : ((N : ℝ) - c / x) * Real.exp (c / x) - (N : ℝ) < 0 := by
        have h1 : ((N : ℝ) - c / x) * Real.exp (c / x) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
        linarith [show (0 : ℝ) < (N : ℝ) from Nat.cast_pos.2 hN]
      exact mul_neg_of_pos_of_neg (pow_pos hx0 _) hneg
    have hanti := strictAntiOn_of_deriv_neg (convex_Icc ε εstar) hcont hderiv
    rw [← hf_star, hf_val hε hlt.le]
    exact (hanti (Set.left_mem_Icc.2 hlt.le) (Set.right_mem_Icc.2 hlt.le) hlt).le

end ScalarExample

end Papers.arxiv_2503_21318
