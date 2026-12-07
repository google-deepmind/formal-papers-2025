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

public import PaperLib.Analysis.ODE.Floquet
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Papers.arxiv_2503_21318.ScalarExample

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Examples: Mathieu Equation, Pseudospectra, and Forced Duffing Oscillator

Formalizes Sections 6.2--6.3 (`\label{sec:exanple:mathieu}`, `\label{sec:example:duffing}`) of
`arXiv:2503.21318v2`:

* **Section 6.2 (Mathieu equation and pseudospectrum stability certification)**: canonical companion
  realization `mathieuRealSys` via `Matrix.hillCompanionMatrix`, exact `lpOp p` Fourier norm
  identities for all `1 ≤ p ≤ ⊤`, direct and subharmonic error bounds and `scalarOptBound` ($E^*$)
  carry-over (`norm_lpOp_dysonSeriesLeft_sub_direct_mathieu_le`,
  `norm_lpOp_dysonSeriesLeft_sub_subh_mathieu_le`,
  `norm_lpOp_dysonSeriesLeft_sub_direct_mathieu_opt_le`,
  `norm_lpOp_dysonSeriesLeft_sub_subh_mathieu_opt_le`, and the Fig. 8 instantiation
  `mathieu_fig8_subh_opt_bound`), a `2 × 2` non-commuting joint non-vacuity witness for the direct
  and subharmonic series and error bounds, $E$-pseudospectrum containment
  (`eigenvalue_mem_pseudospectrum`, `floquetMultiplier_mem_pseudospectrum_direct`,
  `floquetMultiplier_mem_pseudospectrum_subh`) via `PaperLib.Analysis.Matrix.Perturbation` and
  `PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning`, and certified global boundedness or
  exponential instability from pseudospectrum disjointness via `PaperLib.Analysis.ODE.Floquet`.
* **Section 6.3 (Forced Duffing oscillator)**: vector field `duffingField`, Fréchet Jacobian
  `duffingJacobian`, linear regime (`β = 0`), general linearized Duffing Koopman-Hill bounds
  (`norm_lpOp_dysonSeriesLeft_sub_duffing_le`), Table 1 Configuration 1 (parameterized over an
  unrounded amplitude `a > 0`) and Configuration 2 bounds (`duffing_table1_config1_bound`,
  `duffing_table1_config2_bound`), and concrete non-constant periodic joint witnesses across all
  `1 ≤ p ≤ ⊤` (`duffing_config1_joint_witness`, `duffing_config2_joint_witness`).

## Main declarations

* **Mathieu & optimal bound carry-over**: `mathieuRealSys`, `mathieuSys`, `mathieuFourierCoeff`,
  `hasSum_mathieuFourierCoeff`, `dysonSeriesLeft_mathieuSys_eq`,
  `norm_lpOp_mathieuFourierCoeff_zero`, `norm_lpOp_mathieuFourierCoeff_one`,
  `norm_lpOp_mathieuFourierCoeff_neg_one`, `mathieu_decay_le`,
  `norm_lpOp_dysonSeriesLeft_sub_direct_mathieu_le`,
  `norm_lpOp_dysonSeriesLeft_sub_subh_mathieu_le`,
  `norm_lpOp_dysonSeriesLeft_sub_direct_mathieu_opt_le`,
  `norm_lpOp_dysonSeriesLeft_sub_subh_mathieu_opt_le`,
  `mathieu_fig8_subh_opt_bound`, `mathieu_noncomm_joint_witness`.
* **Pseudospectrum & certified stability**: `pseudospectrum`, `eigenvalue_mem_pseudospectrum`,
  `floquetMultiplier_mem_pseudospectrum_direct`, `floquetMultiplier_mem_pseudospectrum_subh`,
  `mathieu_floquetMultiplier_mem_unitCircle_or_real`,
  `mathieu_stable_of_pseudospectrum_disjoint_real`,
  `mathieu_unstable_of_pseudospectrum_disjoint_unitCircle`.
* **Duffing oscillator**: `duffingField`, `duffingJacobian`, `hasFDerivAt_duffingField`,
  `duffingLinSys`, `duffingLinSys_beta_zero`, `hasSum_duffingLinSys_beta_zero`,
  `norm_lpOp_dysonSeriesLeft_sub_duffing_le`, `duffing_table1_config1_bound`,
  `duffing_table1_config2_bound`, `duffing_config1_joint_witness`,
  `duffing_config2_joint_witness`.

## Source correspondence

* `main.tex` (`arXiv:2503.21318v2`): Section 6.2 (L1177--L1251,
  Figs. 7--9) and Section 6.3 with Table 1 (L1252--L1352).

-/

@[expose] public section

namespace Papers.arxiv_2503_21318

open Filter
open scoped Matrix ENNReal

/-! ### Auxiliary complexification helper -/

section Helpers

open scoped Matrix.Norms.Operator

private lemma dysonSeriesLeft_map_ofReal {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) (t : ℝ) :
    TauCeti.dysonSeriesLeft (fun s ↦ (A s).map Complex.ofReal) t =
      (TauCeti.dysonSeriesLeft A t).map Complex.ofReal := by
  let L₀ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun M ↦ M.map Complex.ofReal
      map_add' := fun M N ↦ by ext i j; simp
      map_smul' := fun r M ↦ by ext i j; simp [Complex.real_smul] }
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℂ := L₀.toContinuousLinearMap
  have hcont : Continuous fun s ↦ (A s).map Complex.ofReal := L.continuous.comp hA
  have hΦ0 : L (TauCeti.dysonSeriesLeft A 0) = 1 := by
    rw [TauCeti.dysonSeriesLeft_zero]
    ext i j; by_cases hij : i = j <;> simp [L, L₀, Matrix.one_apply, hij]
  have hΦd (s : ℝ) : HasDerivAt (fun u ↦ L (TauCeti.dysonSeriesLeft A u))
      ((A s).map Complex.ofReal * L (TauCeti.dysonSeriesLeft A s)) s := by
    refine (L.hasFDerivAt.comp_hasDerivAt s (TauCeti.hasDerivAt_dysonSeriesLeft hA s)).congr_deriv
      ?_
    change (A s * TauCeti.dysonSeriesLeft A s).map Complex.ofReal =
      (A s).map Complex.ofReal * (TauCeti.dysonSeriesLeft A s).map Complex.ofReal
    exact Matrix.map_mul (f := Complex.ofRealHom)
  exact (fundMat_unique hcont hΦ0 hΦd t).symm

end Helpers

/-! ### Section 6.2: Mathieu equation and optimal error bound carry-over -/

section MathieuExample

open scoped Matrix.Norms.Operator

/-- Real first-order companion matrix of the Mathieu equation
$\ddot{x} + (\delta + \varepsilon \cos(\omega t)) x = 0$, built from
`Matrix.hillCompanionMatrix`. -/
noncomputable def mathieuRealSys (δ ε ω t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.hillCompanionMatrix (fun s ↦ δ + ε * Real.cos (ω * s)) t

/-- Definitional unfolding of `mathieuRealSys`. -/
theorem mathieuRealSys_def (δ ε ω t : ℝ) :
    mathieuRealSys δ ε ω t =
      Matrix.hillCompanionMatrix (fun s ↦ δ + ε * Real.cos (ω * s)) t := rfl

/-- Complexified first-order Mathieu system matrix. -/
noncomputable def mathieuSys (δ ε ω t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (mathieuRealSys δ ε ω t).map Complex.ofReal

/-- Definitional unfolding of `mathieuSys`. -/
theorem mathieuSys_def (δ ε ω t : ℝ) :
    mathieuSys δ ε ω t = (mathieuRealSys δ ε ω t).map Complex.ofReal := rfl

/-- Continuity of `t ↦ mathieuRealSys δ ε ω t`. -/
theorem continuous_mathieuRealSys (δ ε ω : ℝ) : Continuous (mathieuRealSys δ ε ω) :=
  Matrix.continuous_hillCompanionMatrix (by fun_prop)

/-- Continuity of `t ↦ mathieuSys δ ε ω t`. -/
theorem continuous_mathieuSys (δ ε ω : ℝ) : Continuous (mathieuSys δ ε ω) := by
  refine continuous_matrix fun i j ↦ ?_
  exact Complex.continuous_ofReal.comp
    ((continuous_apply_apply i j).comp (continuous_mathieuRealSys δ ε ω))

/-- Periodicity of `t ↦ mathieuRealSys δ ε ω t` for `ω ≠ 0` with period `2 * π / ω`. -/
theorem periodic_mathieuRealSys (δ ε : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    Function.Periodic (mathieuRealSys δ ε ω) (2 * Real.pi / ω) :=
  Matrix.periodic_hillCompanionMatrix fun t ↦ by
    have hmul : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by
      field_simp [hω]
    rw [hmul, Real.cos_add_two_pi]

/-- Trace of `mathieuRealSys δ ε ω t` is identically zero. -/
@[simp, grind =] theorem trace_mathieuRealSys (δ ε ω t : ℝ) :
    (mathieuRealSys δ ε ω t).trace = 0 :=
  Matrix.trace_hillCompanionMatrix _ t

/-- The complex fundamental matrix of `mathieuSys` equals the complexification of the real
fundamental matrix of `mathieuRealSys`. -/
theorem dysonSeriesLeft_mathieuSys_eq (δ ε ω t : ℝ) :
    TauCeti.dysonSeriesLeft (mathieuSys δ ε ω) t =
      (TauCeti.dysonSeriesLeft (mathieuRealSys δ ε ω) t).map Complex.ofReal :=
  dysonSeriesLeft_map_ofReal (continuous_mathieuRealSys δ ε ω) t

/-- Fourier coefficients of the Mathieu system matrix `mathieuSys`. -/
noncomputable def mathieuFourierCoeff (δ ε : ℝ) (k : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if k = 0 then Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -(δ : ℂ) else 0)
  else if k = 1 ∨ k = -1 then Matrix.of fun i j ↦
    if i = 1 ∧ j = 0 then -((ε / 2 : ℝ) : ℂ) else 0
  else 0

/-- Definitional unfolding of `mathieuFourierCoeff`. -/
theorem mathieuFourierCoeff_def (δ ε : ℝ) (k : ℤ) :
    mathieuFourierCoeff δ ε k =
      if k = 0 then Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -(δ : ℂ) else 0)
      else if k = 1 ∨ k = -1 then Matrix.of fun i j ↦
        if i = 1 ∧ j = 0 then -((ε / 2 : ℝ) : ℂ) else 0
      else 0 := rfl

@[simp, grind =] theorem mathieuFourierCoeff_zero (δ ε : ℝ) :
    mathieuFourierCoeff δ ε 0 = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -(δ : ℂ) else 0) := rfl

@[simp, grind =] theorem mathieuFourierCoeff_one (δ ε : ℝ) :
    mathieuFourierCoeff δ ε 1 =
      Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then -((ε / 2 : ℝ) : ℂ) else 0 := by
  simp [mathieuFourierCoeff_def]

@[simp, grind =] theorem mathieuFourierCoeff_neg_one (δ ε : ℝ) :
    mathieuFourierCoeff δ ε (-1) =
      Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then -((ε / 2 : ℝ) : ℂ) else 0 := by
  simp [mathieuFourierCoeff_def]

/-- Vanishing of higher harmonics (`2 ≤ |k|`) for `mathieuFourierCoeff`. -/
theorem mathieuFourierCoeff_eq_zero_of_two_le {δ ε : ℝ} {k : ℤ} (hk : 2 ≤ |k|) :
    mathieuFourierCoeff δ ε k = 0 := by
  rw [mathieuFourierCoeff_def]
  split_ifs with h0 h1
  · subst h0; simp at hk
  · rcases h1 with rfl | rfl <;> simp at hk
  · rfl

/-- Finite-support Fourier series convergence for `mathieuSys δ ε ω` at frequency `ω`. -/
theorem hasSum_mathieuFourierCoeff (δ ε ω t : ℝ) :
    HasSum (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) •
      mathieuFourierCoeff δ ε k) (mathieuSys δ ε ω t) := by
  let f : ℤ → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦
    Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • mathieuFourierCoeff δ ε k
  let S : Finset ℤ := {-1, 0, 1}
  have hsum : ∑ k ∈ S, f k = mathieuSys δ ε ω t := by
    simp only [S, f, Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, mul_neg, mul_one, mul_zero, zero_mul,
      Complex.exp_zero, one_smul, mathieuFourierCoeff_neg_one, mathieuFourierCoeff_zero,
      mathieuFourierCoeff_one, mathieuSys_def, mathieuRealSys_def, Matrix.hillCompanionMatrix_def]
    ext i j; fin_cases i
    · fin_cases j <;> simp
    · fin_cases j
      · have h01 : (-(Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ))) * ((ε : ℂ) / 2)) +
            (-(δ : ℂ) + -(Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
              ((ε : ℂ) / 2)))) =
            -((δ : ℂ) + (ε : ℂ) * Complex.cos ((ω : ℂ) * (t : ℂ))) := by
          have hcos : 2 * Complex.cos ((ω : ℂ) * (t : ℂ)) =
              Complex.exp (((ω : ℂ) * (t : ℂ)) * Complex.I) +
                Complex.exp (-((ω : ℂ) * (t : ℂ)) * Complex.I) :=
            Complex.two_cos ((ω : ℂ) * (t : ℂ))
          have h1 : Complex.I * (ω : ℂ) * (t : ℂ) = ((ω : ℂ) * (t : ℂ)) * Complex.I := by ring
          have h2 : -(((ω : ℂ) * (t : ℂ)) * Complex.I) = -((ω : ℂ) * (t : ℂ)) * Complex.I := by
            ring
          rw [h1, h2]
          linear_combination ((ε : ℂ) / 2) * hcos
        simpa using h01
      · simp
  rw [← hsum]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  have hk2 : 2 ≤ |k| := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    by_cases hkpos : 0 ≤ k
    · rw [abs_of_nonneg hkpos]; omega
    · rw [abs_of_neg (not_le.1 hkpos)]; omega
  simp [mathieuFourierCoeff_eq_zero_of_two_le hk2]

/-- Exact induced $\ell^p$ operator norm of `mathieuFourierCoeff δ ε 0` for all `1 ≤ p ≤ ⊤`. -/
theorem norm_lpOp_mathieuFourierCoeff_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ ε : ℝ) :
    ‖lpOp p (mathieuFourierCoeff δ ε 0)‖ = max 1 |δ| := by
  let J₀ := mathieuFourierCoeff δ ε 0
  have hle : ‖lpOp p J₀‖ ≤ max 1 |δ| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one (le_max_left _ _)) fun x ↦ ?_
    have hy0 : (lpOp p J₀ x).ofLp 0 = x.ofLp 1 := by
      simp [J₀, lpOp_apply, Matrix.mulVec, dotProduct]
    have hy1 : (lpOp p J₀ x).ofLp 1 = -(δ : ℂ) * x.ofLp 0 := by
      simp [J₀, lpOp_apply, Matrix.mulVec, dotProduct]
    have hmax1 : 1 ≤ max 1 |δ| := le_max_left _ _
    have hmaxδ : |δ| ≤ max 1 |δ| := le_max_right _ _
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
      refine ciSup_le fun i ↦ ?_
      fin_cases i <;> dsimp only
      · change ‖(lpOp ∞ J₀ x).ofLp 0‖ ≤ _
        rw [hy0]
        calc ‖x.ofLp 1‖ ≤ max 1 |δ| * ‖x.ofLp 1‖ := le_mul_of_one_le_left (norm_nonneg _) hmax1
          _ ≤ max 1 |δ| * ⨆ j : Fin 2, ‖x.ofLp j‖ :=
            mul_le_mul_of_nonneg_left
              (le_ciSup (f := fun j : Fin 2 ↦ ‖x.ofLp j‖) (Finite.bddAbove_range _) 1)
              (by positivity)
      · change ‖(lpOp ∞ J₀ x).ofLp 1‖ ≤ _
        rw [hy1, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        calc |δ| * ‖x.ofLp 0‖ ≤ max 1 |δ| * ‖x.ofLp 0‖ :=
            mul_le_mul_of_nonneg_right hmaxδ (norm_nonneg _)
          _ ≤ max 1 |δ| * ⨆ j : Fin 2, ‖x.ofLp j‖ :=
            mul_le_mul_of_nonneg_left
              (le_ciSup (f := fun j : Fin 2 ↦ ‖x.ofLp j‖) (Finite.bddAbove_range _) 0)
              (by positivity)
    · have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
      have hp1_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
      have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1_real
      rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos, Fin.sum_univ_two, Fin.sum_univ_two,
        hy0, hy1, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have hterm0 :
          ‖x.ofLp 1‖ ^ p.toReal ≤ (max 1 |δ|) ^ p.toReal * ‖x.ofLp 1‖ ^ p.toReal :=
        le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.one_le_rpow hmax1 hp_pos.le)
      have hterm1 : (|δ| * ‖x.ofLp 0‖) ^ p.toReal ≤
          (max 1 |δ|) ^ p.toReal * ‖x.ofLp 0‖ ^ p.toReal := by
        rw [Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hmaxδ hp_pos.le)
          (Real.rpow_nonneg (norm_nonneg _) _)
      have hsum : ‖x.ofLp 1‖ ^ p.toReal + (|δ| * ‖x.ofLp 0‖) ^ p.toReal ≤
          (max 1 |δ|) ^ p.toReal * (‖x.ofLp 0‖ ^ p.toReal + ‖x.ofLp 1‖ ^ p.toReal) := by
        linarith
      calc (‖x.ofLp 1‖ ^ p.toReal + (|δ| * ‖x.ofLp 0‖) ^ p.toReal) ^ (1 / p.toReal)
          ≤ ((max 1 |δ|) ^ p.toReal *
              (‖x.ofLp 0‖ ^ p.toReal + ‖x.ofLp 1‖ ^ p.toReal)) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow (by positivity) hsum (by positivity)
        _ = ((max 1 |δ|) ^ p.toReal) ^ (1 / p.toReal) *
              (‖x.ofLp 0‖ ^ p.toReal + ‖x.ofLp 1‖ ^ p.toReal) ^ (1 / p.toReal) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = max 1 |δ| * (‖x.ofLp 0‖ ^ p.toReal + ‖x.ofLp 1‖ ^ p.toReal) ^ (1 / p.toReal) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  refine le_antisymm hle (max_le ?_ ?_)
  · let e₁ : WithLp p (Fin 2 → ℂ) := PiLp.single p 1 1
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have hy : lpOp p J₀ e₁ = PiLp.single p 0 1 := by
      ext i; fin_cases i <;> simp [J₀, e₁, Function.swap]
    calc 1 = ‖(PiLp.single p (0 : Fin 2) (1 : ℂ) : WithLp p (Fin 2 → ℂ))‖ := by simp
      _ = ‖lpOp p J₀ e₁‖ := by rw [hy]
      _ ≤ ‖lpOp p J₀‖ * ‖e₁‖ := (lpOp p J₀).le_opNorm e₁
      _ = ‖lpOp p J₀‖ := by rw [he₁, mul_one]
  · let e₀ : WithLp p (Fin 2 → ℂ) := PiLp.single p 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hy : lpOp p J₀ e₀ = PiLp.single p 1 (-(δ : ℂ)) := by
      ext i; fin_cases i <;> simp [J₀, e₀, Function.swap]
    calc |δ| = ‖(PiLp.single p (1 : Fin 2) (-(δ : ℂ)) : WithLp p (Fin 2 → ℂ))‖ := by
          simp [Complex.norm_real]
      _ = ‖lpOp p J₀ e₀‖ := by rw [hy]
      _ ≤ ‖lpOp p J₀‖ * ‖e₀‖ := (lpOp p J₀).le_opNorm e₀
      _ = ‖lpOp p J₀‖ := by rw [he₀, mul_one]

/-- Exact induced $\ell^p$ operator norm of `mathieuFourierCoeff δ ε 1` for all `1 ≤ p ≤ ⊤`. -/
theorem norm_lpOp_mathieuFourierCoeff_one (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ ε : ℝ) :
    ‖lpOp p (mathieuFourierCoeff δ ε 1)‖ = |ε| / 2 := by
  let J₁ := mathieuFourierCoeff δ ε 1
  have hle : ‖lpOp p J₁‖ ≤ |ε| / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hy : lpOp p J₁ x = PiLp.single p 1 (-((ε / 2 : ℝ) : ℂ) * x.ofLp 0) := by
      ext i; fin_cases i <;> simp [J₁, Matrix.mulVec, dotProduct]
    rw [hy, PiLp.norm_single, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x 0) (by positivity)
  refine le_antisymm hle ?_
  let e₀ : WithLp p (Fin 2 → ℂ) := PiLp.single p 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hy : lpOp p J₁ e₀ = PiLp.single p 1 (-((ε / 2 : ℝ) : ℂ)) := by
    ext i; fin_cases i <;> simp [J₁, e₀, Function.swap]
  calc |ε| / 2 = ‖(PiLp.single p (1 : Fin 2) (-((ε / 2 : ℝ) : ℂ)) : WithLp p (Fin 2 → ℂ))‖ := by
        simp [Complex.norm_real]
    _ = ‖lpOp p J₁ e₀‖ := by rw [hy]
    _ ≤ ‖lpOp p J₁‖ * ‖e₀‖ := (lpOp p J₁).le_opNorm e₀
    _ = ‖lpOp p J₁‖ := by rw [he₀, mul_one]

/-- Exact induced $\ell^p$ operator norm of `mathieuFourierCoeff δ ε (-1)` for all `1 ≤ p ≤ ⊤`. -/
theorem norm_lpOp_mathieuFourierCoeff_neg_one (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ ε : ℝ) :
    ‖lpOp p (mathieuFourierCoeff δ ε (-1))‖ = |ε| / 2 := by
  have heq : mathieuFourierCoeff δ ε (-1) = mathieuFourierCoeff δ ε 1 := by
    rw [mathieuFourierCoeff_neg_one, mathieuFourierCoeff_one]
  rw [heq]
  exact norm_lpOp_mathieuFourierCoeff_one p δ ε

/-- Exponential decay estimate for the Mathieu Fourier coefficients under
`(scalarDecayA (max 1 |δ|) (|ε| / 2) ε', scalarDecayB ε')` for every `0 < ε'`. -/
theorem mathieu_decay_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ ε : ℝ) {ε' : ℝ} (hε0 : 0 < ε')
    (k : ℤ) :
    ‖lpOp p (mathieuFourierCoeff δ ε k)‖ ≤
      scalarDecayA (max 1 |δ|) (|ε| / 2) ε' * Real.exp (-scalarDecayB ε' * |(k : ℝ)|) := by
  have ha0 : 0 ≤ scalarDecayA (max 1 |δ|) (|ε| / 2) ε' :=
    le_trans (abs_nonneg _) (le_max_left _ _)
  by_cases hk0 : k = 0
  · subst hk0
    rw [norm_lpOp_mathieuFourierCoeff_zero]
    simp only [Int.cast_zero, abs_zero, mul_zero, Real.exp_zero, mul_one, scalarDecayA_def]
    exact (le_abs_self _).trans (le_max_left _ _)
  · by_cases hk1 : k = 1 ∨ k = -1
    · have hnorm : ‖lpOp p (mathieuFourierCoeff δ ε k)‖ = |ε| / 2 := by
        rcases hk1 with rfl | rfl
        · exact norm_lpOp_mathieuFourierCoeff_one p δ ε
        · exact norm_lpOp_mathieuFourierCoeff_neg_one p δ ε
      have hk_abs : |(k : ℝ)| = 1 := by rcases hk1 with rfl | rfl <;> norm_num
      have hexp : ε' / 2 = Real.exp (-scalarDecayB ε') := by
        linarith [two_mul_exp_neg_scalarDecayB hε0]
      rw [hnorm, hk_abs, mul_one]
      calc |ε| / 2 = (2 * |(|ε| / 2)| / ε') * (ε' / 2) := by
            rw [abs_of_nonneg (by positivity : 0 ≤ |ε| / 2)]; field_simp [hε0.ne']
        _ = (2 * |(|ε| / 2)| / ε') * Real.exp (-scalarDecayB ε') := by rw [hexp]
        _ ≤ scalarDecayA (max 1 |δ|) (|ε| / 2) ε' * Real.exp (-scalarDecayB ε') :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    · have hk2 : 2 ≤ |k| := by
        by_cases hkpos : 0 ≤ k
        · rw [abs_of_nonneg hkpos]; omega
        · rw [abs_of_neg (not_le.1 hkpos)]; omega
      rw [mathieuFourierCoeff_eq_zero_of_two_le hk2, lpOp_zero, norm_zero]
      exact mul_nonneg ha0 (Real.exp_pos _).le

/-- Direct Koopman-Hill error bound for the Mathieu system `mathieuSys δ ε ω` parameterized by
`ε' ∈ (0, 1)`. -/
theorem norm_lpOp_dysonSeriesLeft_sub_direct_mathieu_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ)
    (δ ε ω : ℝ) {ε' : ℝ} (hε0 : 0 < ε') (hε1 : ε' < 1) (t : ℝ) :
    ‖lpOp p (TauCeti.dysonSeriesLeft (mathieuSys δ ε ω) t -
        directKoopmanHill N ω (mathieuFourierCoeff δ ε) t)‖ ≤
      ε' ^ N * (Real.exp |4 * scalarDecayA (max 1 |δ|) (|ε| / 2) ε' * t| - 1) := by
  have ha : 0 < scalarDecayA (max 1 |δ|) (|ε| / 2) ε' := by
    rw [scalarDecayA_def]
    exact lt_of_lt_of_le one_pos ((le_max_left _ _).trans ((le_abs_self _).trans (le_max_left _ _)))
  simpa only [two_mul_exp_neg_scalarDecayB hε0] using
    norm_lpOp_dysonSeriesLeft_sub_directKoopmanHill_le p ha (log_two_lt_scalarDecayB hε0 hε1)
      (mathieu_decay_le p δ ε hε0) (hasSum_mathieuFourierCoeff δ ε ω) N t

/-- Subharmonic Koopman-Hill error bound for the Mathieu system `mathieuSys δ ε ω` parameterized
by `ε' ∈ (0, 1)`. -/
theorem norm_lpOp_dysonSeriesLeft_sub_subh_mathieu_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ)
    (δ ε ω : ℝ) {ε' : ℝ} (hε0 : 0 < ε') (hε1 : ε' < 1) (t : ℝ) :
    ‖lpOp p (TauCeti.dysonSeriesLeft (mathieuSys δ ε ω) t -
        subharmonicKoopmanHill N ω (mathieuFourierCoeff δ ε) t)‖ ≤
      ε' ^ (2 * N) * (Real.exp |4 * scalarDecayA (max 1 |δ|) (|ε| / 2) ε' * t| - 1) := by
  have ha : 0 < scalarDecayA (max 1 |δ|) (|ε| / 2) ε' := by
    rw [scalarDecayA_def]
    exact lt_of_lt_of_le one_pos ((le_max_left _ _).trans ((le_abs_self _).trans (le_max_left _ _)))
  simpa only [two_mul_exp_neg_scalarDecayB hε0] using
    norm_lpOp_dysonSeriesLeft_sub_subh_le p ha (log_two_lt_scalarDecayB hε0 hε1)
      (mathieu_decay_le p δ ε hε0) (hasSum_mathieuFourierCoeff δ ε ω) N t

/-- Optimal direct Koopman-Hill error bound achieving `scalarOptBound (max 1 |δ|) (|ε| / 2) t N`
for the Mathieu system under the regime validity condition placing `ε*` or `ε**` in `(0, 1)`. -/
theorem norm_lpOp_dysonSeriesLeft_sub_direct_mathieu_opt_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ)
    (δ : ℝ) {ε : ℝ} (hε : ε ≠ 0) (ω : ℝ) {t : ℝ} (ht : 0 < t)
    (hopt : if max 1 |δ| < (N : ℝ) / (4 * t) then 8 * (|ε| / 2) * t < (N : ℝ)
      else 2 * (|ε| / 2) < max 1 |δ|) :
    ‖lpOp p (TauCeti.dysonSeriesLeft (mathieuSys δ ε ω) t -
        directKoopmanHill N ω (mathieuFourierCoeff δ ε) t)‖ ≤
      scalarOptBound (max 1 |δ|) (|ε| / 2) t N := by
  have hβ : 0 ≤ max 1 |δ| := le_trans zero_le_one (le_max_left _ _)
  have hγ : 0 < |ε| / 2 := div_pos (abs_pos.2 hε) two_pos
  rw [scalarOptBound_def]
  split_ifs at hopt ⊢ with hreg
  · obtain ⟨hε0, hε1, ha4⟩ := scalarDecayA_opt_branch_one hβ hγ ht hopt hreg
    have hb := norm_lpOp_dysonSeriesLeft_sub_direct_mathieu_le p N δ ε ω hε0 hε1 t
    rw [ha4, show |(N : ℝ)| = (N : ℝ) from abs_of_nonneg (Nat.cast_nonneg N)] at hb
    exact hb
  · obtain ⟨hε0, hε1, ha4⟩ := scalarDecayA_opt_branch_two hγ hopt
    have hb := norm_lpOp_dysonSeriesLeft_sub_direct_mathieu_le p N δ ε ω hε0 hε1 t
    have h4βt : 0 ≤ 4 * max 1 |δ| * t := by positivity
    rw [ha4, abs_of_nonneg h4βt] at hb
    exact hb

/-- Optimal subharmonic Koopman-Hill error bound achieving
`scalarOptBound (max 1 |δ|) (|ε| / 2) t (2 * N)` for the Mathieu system under the regime validity
condition placing `ε*` or `ε**` in `(0, 1)`. -/
theorem norm_lpOp_dysonSeriesLeft_sub_subh_mathieu_opt_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ)
    (δ : ℝ) {ε : ℝ} (hε : ε ≠ 0) (ω : ℝ) {t : ℝ} (ht : 0 < t)
    (hopt : if max 1 |δ| < ((2 * N : ℕ) : ℝ) / (4 * t) then 8 * (|ε| / 2) * t < ((2 * N : ℕ) : ℝ)
      else 2 * (|ε| / 2) < max 1 |δ|) :
    ‖lpOp p (TauCeti.dysonSeriesLeft (mathieuSys δ ε ω) t -
        subharmonicKoopmanHill N ω (mathieuFourierCoeff δ ε) t)‖ ≤
      scalarOptBound (max 1 |δ|) (|ε| / 2) t (2 * N) := by
  have hβ : 0 ≤ max 1 |δ| := le_trans zero_le_one (le_max_left _ _)
  have hγ : 0 < |ε| / 2 := div_pos (abs_pos.2 hε) two_pos
  rw [scalarOptBound_def]
  split_ifs at hopt ⊢ with hreg
  · obtain ⟨hε0, hε1, ha4⟩ := scalarDecayA_opt_branch_one hβ hγ ht hopt hreg
    have hb := norm_lpOp_dysonSeriesLeft_sub_subh_mathieu_le p N δ ε ω hε0 hε1 t
    rw [ha4, show |((2 * N : ℕ) : ℝ)| = ((2 * N : ℕ) : ℝ) from
      abs_of_nonneg (Nat.cast_nonneg (2 * N))] at hb
    exact hb
  · obtain ⟨hε0, hε1, ha4⟩ := scalarDecayA_opt_branch_two hγ hopt
    have hb := norm_lpOp_dysonSeriesLeft_sub_subh_mathieu_le p N δ ε ω hε0 hε1 t
    have h4βt : 0 ≤ 4 * max 1 |δ| * t := by positivity
    rw [ha4, abs_of_nonneg h4βt] at hb
    exact hb

/-- Concrete instantiation of the optimal subharmonic Koopman-Hill bound on the Mathieu system
with `δ = -0.3549`, `ε = 2.4`, `ω = 2`, period `T = π`, and truncation order `N = 46`. -/
theorem mathieu_fig8_subh_opt_bound (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖lpOp p (TauCeti.dysonSeriesLeft (mathieuSys (-0.3549) 2.4 2) Real.pi -
        subharmonicKoopmanHill 46 2 (mathieuFourierCoeff (-0.3549) 2.4) Real.pi)‖ ≤
      scalarOptBound (max 1 |(-0.3549 : ℝ)|) (|(2.4 : ℝ)| / 2) Real.pi (2 * 46) := by
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hreg : max 1 |(-0.3549 : ℝ)| < ((2 * 46 : ℕ) : ℝ) / (4 * Real.pi) := by
    rw [show max 1 |(-0.3549 : ℝ)| = 1 by norm_num]
    rw [lt_div_iff₀ (by positivity)]
    norm_num
    linarith
  have hbranch : 8 * (|(2.4 : ℝ)| / 2) * Real.pi < ((2 * 46 : ℕ) : ℝ) := by
    rw [show |(2.4 : ℝ)| = 2.4 by norm_num]
    norm_num
    linarith
  exact norm_lpOp_dysonSeriesLeft_sub_subh_mathieu_opt_le p 46 (-0.3549) (by norm_num) 2
    Real.pi_pos (by simp only [hreg, ↓reduceIte, hbranch])

/-- Explicit non-commuting `2 × 2` joint witness showing that the standing hypotheses of the
direct and subharmonic series expansions and exponential error bounds are simultaneously satisfied
on a nontrivial Mathieu instance (`δ = -0.3549`, `ε = 2.4`, `ω = 2`, `ε' = 1 / 2`). -/
theorem mathieu_noncomm_joint_witness (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ) (t : ℝ) :
    let δ : ℝ := -0.3549
    let ε : ℝ := 2.4
    let ω : ℝ := 2
    let a := scalarDecayA (max 1 |δ|) (|ε| / 2) (1 / 2)
    let b := scalarDecayB (1 / 2)
    let J := mathieuSys δ ε ω
    let Jc := mathieuFourierCoeff δ ε
    0 < a ∧ Real.log 2 < b ∧
      Jc 0 * Jc 1 ≠ Jc 1 * Jc 0 ∧
      (∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|)) ∧
      (∀ s : ℝ, HasSum (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (s : ℂ)) •
        Jc k) (J s)) ∧
      TauCeti.dysonSeriesLeft J t =
        1 + ∑' m : ℕ+, ∑' q : Fin m → ℤ, scalarFactor m ω t q • fourierProd Jc q ∧
      ‖lpOp p (TauCeti.dysonSeriesLeft J t - directKoopmanHill N ω Jc t)‖ ≤
        (2 * Real.exp (-b)) ^ N * (Real.exp |4 * a * t| - 1) ∧
      ‖lpOp p (TauCeti.dysonSeriesLeft J t - subharmonicKoopmanHill N ω Jc t)‖ ≤
        (2 * Real.exp (-b)) ^ (2 * N) * (Real.exp |4 * a * t| - 1) := by
  intro δ ε ω a b J Jc
  have ha : 0 < a := by
    dsimp [a]; rw [scalarDecayA_def]
    exact lt_of_lt_of_le one_pos ((le_max_left _ _).trans ((le_abs_self _).trans (le_max_left _ _)))
  have hb : Real.log 2 < b := log_two_lt_scalarDecayB (by norm_num) (by norm_num)
  have hdec := fun k ↦ mathieu_decay_le p δ ε (by norm_num : (0 : ℝ) < 1 / 2) k
  have hJ := hasSum_mathieuFourierCoeff δ ε ω
  have hnc : Jc 0 * Jc 1 ≠ Jc 1 * Jc 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    have heq : (-(ε / 2 : ℝ) : ℂ) = 0 := by
      simpa [Jc, Matrix.mul_apply, Fin.sum_univ_two, mathieuFourierCoeff_zero,
        mathieuFourierCoeff_one] using h00
    have hre : -(2.4 : ℝ) / 2 = 0 := by simpa [ε] using congrArg Complex.re heq
    norm_num at hre
  exact ⟨ha, hb, hnc, hdec, hJ,
    dysonSeriesLeft_eq_tsum_scalarFactor p ha ((Real.log_pos (by norm_num)).trans hb) hdec hJ t,
    norm_lpOp_dysonSeriesLeft_sub_directKoopmanHill_le p ha hb hdec hJ N t,
    norm_lpOp_dysonSeriesLeft_sub_subh_le p ha hb hdec hJ N t⟩

end MathieuExample

/-! #### Pseudospectrum enclosure and certified stability for Mathieu -/

/-- The $E$-pseudospectrum $\Lambda_E(A) = \{ z \in \mathbb{C} : \sigma_{\min}(z I - A) \le E \}$
of a complex matrix `A : Matrix (Fin n) (Fin n) ℂ`. -/
noncomputable def pseudospectrum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (E : ℝ) : Set ℂ :=
  { z : ℂ |
    (Matrix.toEuclideanLin (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)).singularValues (n - 1) ≤ E }

/-- Definitional unfolding of `pseudospectrum`. -/
theorem pseudospectrum_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (E : ℝ) :
    pseudospectrum A E = { z : ℂ |
      (Matrix.toEuclideanLin (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)).singularValues (n - 1) ≤
        E } := rfl

/-- Membership characterization for `pseudospectrum`. -/
@[simp, grind =] theorem mem_pseudospectrum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {E : ℝ}
    {z : ℂ} :
    z ∈ pseudospectrum A E ↔
      (Matrix.toEuclideanLin (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)).singularValues (n - 1) ≤
        E :=
  Iff.rfl

section PseudospectrumBridge

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_eq_norm_lpOp_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ‖A‖ = ‖lpOp 2 A‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine congrArg norm ?_
  ext x i
  simp [Matrix.ofLp_toEuclideanCLM, lpOp_apply]

/-- Pseudospectrum eigenvalue inclusion: if `‖lpOp 2 (Φ - Φ_approx)‖ ≤ E`, then every eigenvalue
`z` of `Φ` lies in `pseudospectrum Φ_approx E`. -/
theorem eigenvalue_mem_pseudospectrum {n : ℕ} [NeZero n]
    {Φ Φ_approx : Matrix (Fin n) (Fin n) ℂ} {E : ℝ} (hE : ‖lpOp 2 (Φ - Φ_approx)‖ ≤ E)
    {z : ℂ} (hz : Module.End.HasEigenvalue (Matrix.toLin' Φ) z) :
    z ∈ pseudospectrum Φ_approx E := by
  rw [mem_pseudospectrum]
  by_cases hunit : IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Φ_approx)
  · have hinv_eq := Matrix.l2_opNorm_inv_eq_inv_singularValues_pred hunit
    have hinv : ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - Φ_approx)⁻¹‖⁻¹ =
        (Matrix.toEuclideanLin (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Φ_approx)).singularValues
          (n - 1) := by
      rw [hinv_eq, inv_inv]
    have hdet : ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - Φ_approx) + -(Φ - Φ_approx)).det = 0 := by
      have heq : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Φ_approx) + -(Φ - Φ_approx) =
          -(Φ - z • (1 : Matrix (Fin n) (Fin n) ℂ)) := by abel
      rw [heq, Matrix.det_neg]
      obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
      have hv_ne : v ≠ 0 := hv.2
      have hv_smul : Matrix.toLin' Φ v = z • v := hv.apply_eq_smul
      have hmul : (Φ - z • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v = 0 := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
        simpa [Matrix.toLin'_apply] using hv_smul
      have hdet0 : (Φ - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv_ne, hmul⟩
      simp [hdet0]
    have hgk := Matrix.inv_l2_opNorm_inv_le_of_det_add_eq_zero hunit hdet
    rw [hinv, norm_neg, l2_opNorm_eq_norm_lpOp_two] at hgk
    exact hgk.trans hE
  · have hnot_inj : ¬ Function.Injective
        (Matrix.toEuclideanLin (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Φ_approx)) := by
      intro hinj
      have hdet_ne : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Φ_approx).det ≠ 0 := by
        intro hdet0
        obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
        have hv_lp : WithLp.toLp 2 v ≠ 0 := fun h0 ↦ hv_ne (congrArg WithLp.ofLp h0)
        have hmap : Matrix.toEuclideanLin (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Φ_approx)
            (WithLp.toLp 2 v) = 0 := by
          change WithLp.toLp 2 ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - Φ_approx) *ᵥ v) = 0
          rw [hv]; rfl
        exact hv_lp (hinj (hmap.trans (map_zero _).symm))
      exact hunit ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet_ne))
    have hker : LinearMap.ker
        (Matrix.toEuclideanLin (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Φ_approx)) ≠ ⊥ :=
      fun h ↦ hnot_inj (LinearMap.ker_eq_bot.1 h)
    have hlt : Module.finrank ℂ (LinearMap.range
        (Matrix.toEuclideanLin (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Φ_approx))) < n := by
      have hnt : Nontrivial (LinearMap.ker
          (Matrix.toEuclideanLin (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Φ_approx))) :=
        Submodule.nontrivial_iff_ne_bot.2 hker
      have hfin : 0 < Module.finrank ℂ (LinearMap.ker
          (Matrix.toEuclideanLin (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Φ_approx))) :=
        Module.finrank_pos_iff.2 hnt
      have hrk := LinearMap.finrank_range_add_finrank_ker
        (Matrix.toEuclideanLin (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Φ_approx))
      have hdom : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp
      omega
    have hzero : (Matrix.toEuclideanLin
        (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Φ_approx)).singularValues (n - 1) = 0 :=
      (LinearMap.singularValues_eq_zero_iff_le_finrank_range _).2 (Nat.le_sub_one_of_lt hlt)
    rw [hzero]
    exact (norm_nonneg _).trans hE

end PseudospectrumBridge

section MathieuStability

open scoped Matrix.Norms.Operator

/-- Floquet multipliers of any exponential-decay LTP system are enclosed in the direct
Koopman-Hill $E$-pseudospectrum. -/
theorem floquetMultiplier_mem_pseudospectrum_direct {n : ℕ} [NeZero n] {ω a b T : ℝ}
    (ha : 0 < a) (hb : Real.log 2 < b) {J : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp 2 (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    (hJ : ∀ t : ℝ, HasSum (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) •
      Jc k) (J t))
    (N : ℕ) {z : ℂ}
    (hz : Module.End.HasEigenvalue (Matrix.toLin' (TauCeti.dysonSeriesLeft J T)) z) :
    z ∈ pseudospectrum (directKoopmanHill N ω Jc T)
      ((2 * Real.exp (-b)) ^ N * (Real.exp |4 * a * T| - 1)) :=
  eigenvalue_mem_pseudospectrum
    (norm_lpOp_dysonSeriesLeft_sub_directKoopmanHill_le 2 ha hb hdecay hJ N T) hz

/-- Floquet multipliers of any exponential-decay LTP system are enclosed in the subharmonic
Koopman-Hill $E$-pseudospectrum. -/
theorem floquetMultiplier_mem_pseudospectrum_subh {n : ℕ} [NeZero n] {ω a b T : ℝ}
    (ha : 0 < a) (hb : Real.log 2 < b) {J : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp 2 (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    (hJ : ∀ t : ℝ, HasSum (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) •
      Jc k) (J t))
    (N : ℕ) {z : ℂ}
    (hz : Module.End.HasEigenvalue (Matrix.toLin' (TauCeti.dysonSeriesLeft J T)) z) :
    z ∈ pseudospectrum (subharmonicKoopmanHill N ω Jc T)
      ((2 * Real.exp (-b)) ^ (2 * N) * (Real.exp |4 * a * T| - 1)) :=
  eigenvalue_mem_pseudospectrum
    (norm_lpOp_dysonSeriesLeft_sub_subh_le 2 ha hb hdecay hJ N T) hz

private lemma det_sub_smul_one_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ) :
    (A - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = μ ^ 2 - A.trace * μ + A.det := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.zero_ne_one,
    Fin.zero_ne_one.symm, ↓reduceIte, Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

private lemma eigenvalue_mathieu_quadratic {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (M.map Complex.ofReal)) μ) :
    μ ^ 2 - (M.trace : ℂ) * μ + 1 = 0 := by
  let MC : Matrix (Fin 2) (Fin 2) ℂ := M.map Complex.ofReal
  have htrC : MC.trace = (M.trace : ℂ) := by simp [MC, Matrix.trace_fin_two]
  have hdetC : MC.det = 1 := by
    rw [← Complex.ofReal_one, ← hdet, Matrix.det_fin_two, Matrix.det_fin_two]; simp [MC]
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_ne : v ≠ 0 := hv.2
  have hv_smul : Matrix.toLin' MC v = μ • v := hv.apply_eq_smul
  have hmul : (MC - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
    simpa [Matrix.toLin'_apply] using hv_smul
  have hdet0 : (MC - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv_ne, hmul⟩
  rw [det_sub_smul_one_fin_two, htrC, hdetC] at hdet0
  exact hdet0

private lemma exists_eigenvalue_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) :
    ∃ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (M.map Complex.ofReal)) μ := by
  let MC : Matrix (Fin 2) (Fin 2) ℂ := M.map Complex.ofReal
  let Δ : ℝ := M.trace
  have hquad_root : ∃ μ : ℂ, μ ^ 2 - (Δ : ℂ) * μ + 1 = 0 := by
    by_cases hlt : |Δ| < 2
    · have h1 : 0 ≤ 1 - (Δ / 2) ^ 2 := by
        have hsq : Δ ^ 2 < 4 := by nlinarith [abs_lt.1 hlt]
        nlinarith
      refine ⟨⟨Δ / 2, Real.sqrt (1 - (Δ / 2) ^ 2)⟩, ?_⟩
      have hsq : Real.sqrt (1 - (Δ / 2) ^ 2) * Real.sqrt (1 - (Δ / 2) ^ 2) = 1 - (Δ / 2) ^ 2 :=
        Real.mul_self_sqrt h1
      rw [sq] at hsq
      apply Complex.ext
      · simp only [sq, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_re, Complex.zero_re]
        nlinarith [hsq]
      · simp only [sq, Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_im, add_zero, Complex.zero_im]
        ring
    · have hge : 4 ≤ Δ ^ 2 := by nlinarith [not_lt.1 hlt, abs_nonneg Δ, sq_abs Δ]
      have hsq : Real.sqrt (Δ ^ 2 - 4) ^ 2 = Δ ^ 2 - 4 := Real.sq_sqrt (by linarith)
      refine ⟨(((Δ + Real.sqrt (Δ ^ 2 - 4)) / 2 : ℝ) : ℂ), ?_⟩
      exact_mod_cast (by nlinarith [hsq] :
        ((Δ + Real.sqrt (Δ ^ 2 - 4)) / 2) ^ 2 - Δ * ((Δ + Real.sqrt (Δ ^ 2 - 4)) / 2) + 1 = 0)
  obtain ⟨μ, hμ⟩ := hquad_root
  have htrC : MC.trace = (Δ : ℂ) := by simp [MC, Δ, Matrix.trace_fin_two]
  have hdetC : MC.det = 1 := by
    rw [← Complex.ofReal_one, ← hdet, Matrix.det_fin_two, Matrix.det_fin_two]; simp [MC]
  have hdet0 : (MC - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    rw [det_sub_smul_one_fin_two, htrC, hdetC, hμ]
  obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
  refine ⟨μ, Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv_ne⟩⟩
  rw [Module.End.mem_eigenspace_iff]; simpa [Matrix.toLin'_apply] using hv

/-- Every Floquet multiplier of the Mathieu equation lies either on the complex unit circle
(`‖z‖ = 1`) or on the real axis (`z.im = 0`). -/
theorem mathieu_floquetMultiplier_mem_unitCircle_or_real (δ ε ω T : ℝ) {z : ℂ}
    (hz : Module.End.HasEigenvalue
      (Matrix.toLin' (TauCeti.dysonSeriesLeft (mathieuSys δ ε ω) T)) z) :
    ‖z‖ = 1 ∨ z.im = 0 := by
  have hdet : (TauCeti.dysonSeriesLeft (mathieuRealSys δ ε ω) T).det = 1 :=
    TauCeti.det_dysonSeriesLeft_eq_one_of_integral_trace_eq_zero (continuous_mathieuRealSys δ ε ω)
      (by simp)
  rw [dysonSeriesLeft_mathieuSys_eq] at hz
  have hquad := eigenvalue_mathieu_quadratic hdet hz
  by_cases him : z.im = 0
  · exact Or.inr him
  · refine Or.inl ?_
    let Δ := (TauCeti.dysonSeriesLeft (mathieuRealSys δ ε ω) T).trace
    have him0 := congrArg Complex.im hquad
    simp only [sq, Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_im, Complex.zero_im] at him0
    have hre_eq : z.re = Δ / 2 := by
      have : z.im * (2 * z.re - Δ) = 0 := by linear_combination him0
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h him
      · linarith
    have hre0 := congrArg Complex.re hquad
    simp only [sq, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.zero_re] at hre0
    have hnsq : Complex.normSq z = 1 := by
      rw [Complex.normSq_apply]
      dsimp [Δ] at hre_eq
      linear_combination -hre0 + 2 * z.re * hre_eq
    rw [Complex.norm_def, hnsq, Real.sqrt_one]

/-- Pseudospectrum stability certificate for the Mathieu equation: if an approximation `Φ_approx`
within `‖lpOp 2 (Φ_T - Φ_approx)‖ ≤ E` has $E$-pseudospectrum disjoint from the real axis, then
every solution of the Mathieu ODE is globally bounded (`∃ C > 0, ∀ x t, ‖x t‖ ≤ C * ‖x 0‖`). -/
theorem mathieu_stable_of_pseudospectrum_disjoint_real (δ ε : ℝ) {ω : ℝ} (hω : 0 < ω)
    {Φ_approx : Matrix (Fin 2) (Fin 2) ℂ} {E : ℝ}
    (hE : ‖lpOp 2 (TauCeti.dysonSeriesLeft (mathieuSys δ ε ω) (2 * Real.pi / ω) -
      Φ_approx)‖ ≤ E)
    (hdisj : Disjoint (pseudospectrum Φ_approx E) {z : ℂ | z.im = 0}) :
    ∃ C > 0, ∀ x : ℝ → Fin 2 → ℝ,
      (∀ t, HasDerivAt x (mathieuRealSys δ ε ω t *ᵥ x t) t) → ∀ t : ℝ, ‖x t‖ ≤ C * ‖x 0‖ := by
  let T := 2 * Real.pi / ω
  have hT : 0 < T := div_pos (by positivity) hω
  have hA := continuous_mathieuRealSys δ ε ω
  have hper := periodic_mathieuRealSys δ ε hω.ne'
  have htr : ∫ s in 0..T, (mathieuRealSys δ ε ω s).trace = 0 := by simp
  have hdet := TauCeti.det_dysonSeriesLeft_eq_one_of_integral_trace_eq_zero hA htr
  obtain ⟨z, hz⟩ := exists_eigenvalue_of_det_eq_one hdet
  have hz_ps : z ∈ pseudospectrum Φ_approx E := by
    rw [← dysonSeriesLeft_mathieuSys_eq] at hz
    exact eigenvalue_mem_pseudospectrum hE hz
  have hzim : z.im ≠ 0 := Set.disjoint_left.1 hdisj hz_ps
  have hquad := eigenvalue_mathieu_quadratic hdet hz
  let Δ := TauCeti.hillDiscriminant (mathieuRealSys δ ε ω) T
  have hΔ_eq : Δ = (TauCeti.dysonSeriesLeft (mathieuRealSys δ ε ω) T).trace :=
    TauCeti.hillDiscriminant_def _ _
  have him0 := congrArg Complex.im hquad
  simp only [sq, Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_im, Complex.zero_im] at him0
  rw [← hΔ_eq] at him0
  have hre_eq : z.re = Δ / 2 := by
    have : z.im * (2 * z.re - Δ) = 0 := by linear_combination him0
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hzim
    · linarith
  have hre0 := congrArg Complex.re hquad
  simp only [sq, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.zero_re] at hre0
  rw [← hΔ_eq] at hre0
  have hΔ_lt : |Δ| < 2 := by
    have hzim_pos : 0 < z.im ^ 2 := sq_pos_of_ne_zero hzim
    have hsq : Δ ^ 2 < 4 := by
      have hid : z.re * z.re - z.im * z.im - Δ * z.re + 1 = 0 := by linear_combination hre0
      nlinarith [hre_eq, hzim_pos, hid, show z.im ^ 2 = z.im * z.im from sq z.im]
    exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
  exact TauCeti.exists_pos_forall_norm_le_of_abs_hillDiscriminant_lt_two hA hT hper htr hΔ_lt

/-- Pseudospectrum instability certificate for the Mathieu equation: if an approximation `Φ_approx`
within `‖lpOp 2 (Φ_T - Φ_approx)‖ ≤ E` has $E$-pseudospectrum disjoint from the unit circle, then
the Mathieu ODE admits an exponentially growing, unbounded solution. -/
theorem mathieu_unstable_of_pseudospectrum_disjoint_unitCircle (δ ε : ℝ) {ω : ℝ} (hω : 0 < ω)
    {Φ_approx : Matrix (Fin 2) (Fin 2) ℂ} {E : ℝ}
    (hE : ‖lpOp 2 (TauCeti.dysonSeriesLeft (mathieuSys δ ε ω) (2 * Real.pi / ω) -
      Φ_approx)‖ ≤ E)
    (hdisj : Disjoint (pseudospectrum Φ_approx E) {z : ℂ | ‖z‖ = 1}) :
    ∃ x : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt x (mathieuRealSys δ ε ω t *ᵥ x t) t) ∧
      (∃ lam > 0, ∃ c > 0, ∀ k : ℕ, c * Real.exp (lam * (k * (2 * Real.pi / ω))) ≤
        ‖x (k * (2 * Real.pi / ω))‖) ∧
      ∀ B : ℝ, ∃ t ≥ 0, B < ‖x t‖ := by
  let T := 2 * Real.pi / ω
  have hT : 0 < T := div_pos (by positivity) hω
  have hA := continuous_mathieuRealSys δ ε ω
  have hper := periodic_mathieuRealSys δ ε hω.ne'
  have htr : ∫ s in 0..T, (mathieuRealSys δ ε ω s).trace = 0 := by simp
  have hdet := TauCeti.det_dysonSeriesLeft_eq_one_of_integral_trace_eq_zero hA htr
  obtain ⟨z, hz⟩ := exists_eigenvalue_of_det_eq_one hdet
  have hz_ps : z ∈ pseudospectrum Φ_approx E := by
    rw [← dysonSeriesLeft_mathieuSys_eq] at hz
    exact eigenvalue_mem_pseudospectrum hE hz
  have hz_ne_one : ‖z‖ ≠ 1 := Set.disjoint_left.1 hdisj hz_ps
  have htri : ‖z‖ = 1 ∨ z.im = 0 := by
    rw [← dysonSeriesLeft_mathieuSys_eq] at hz
    exact mathieu_floquetMultiplier_mem_unitCircle_or_real δ ε ω T hz
  have hzim : z.im = 0 := htri.resolve_left hz_ne_one
  have hquad := eigenvalue_mathieu_quadratic hdet hz
  have hre0 := congrArg Complex.re hquad
  simp only [sq, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, mul_zero, sub_zero, Complex.zero_re, hzim] at hre0
  have hzre_ne : |z.re| ≠ 1 := by
    intro habs
    have hn : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply, hzim, mul_zero, add_zero, ← sq,
        Real.sqrt_sq_eq_abs, habs]
    exact hz_ne_one hn
  let Δ := TauCeti.hillDiscriminant (mathieuRealSys δ ε ω) T
  have hΔ_eq : Δ = (TauCeti.dysonSeriesLeft (mathieuRealSys δ ε ω) T).trace :=
    TauCeti.hillDiscriminant_def _ _
  rw [← hΔ_eq] at hre0
  have hΔ_sq : 4 < Δ ^ 2 := by
    have hmul : (z.re ^ 2 - 1) ^ 2 = z.re ^ 2 * (Δ ^ 2 - 4) := by
      have : z.re * Δ = z.re ^ 2 + 1 := by linear_combination -hre0
      nlinarith
    have hpos_lhs : 0 < (z.re ^ 2 - 1) ^ 2 := sq_pos_of_ne_zero (by
      intro h0
      have hsq1 : z.re ^ 2 = 1 := sub_eq_zero.1 h0
      exact hzre_ne (by rw [← sq_abs] at hsq1; nlinarith [abs_nonneg z.re]))
    have hzre_pos : 0 < z.re ^ 2 := by
      by_contra hle
      have : z.re = 0 := by nlinarith [sq_nonneg z.re]
      nlinarith [hre0]
    nlinarith
  have hΔ_gt : 2 < |Δ| := by
    by_contra hle
    have hle' := not_lt.1 hle
    have : Δ ^ 2 ≤ 4 := by nlinarith [abs_le.1 hle']
    linarith
  exact TauCeti.exists_exp_growth_of_two_lt_abs_hillDiscriminant hA hT hper htr hΔ_gt

end MathieuStability

/-! ### Section 6.3: Forced Duffing oscillator -/

section DuffingExample

open scoped Matrix.Norms.Operator

/-- First-order vector field $\mathbf{f}(t, \mathbf{x})$ of the forced Duffing oscillator. -/
noncomputable def duffingField (α β δ F ω t : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 1, -α * x 0 - β * x 0 ^ 3 - δ * x 1 + F * Real.cos (ω * t)]

/-- Definitional unfolding of `duffingField`. -/
theorem duffingField_def (α β δ F ω t : ℝ) (x : Fin 2 → ℝ) :
    duffingField α β δ F ω t x = ![x 1, -α * x 0 - β * x 0 ^ 3 - δ * x 1 + F * Real.cos (ω * t)] :=
  rfl

/-- Evaluation of `duffingField` at coordinates `0` and `1`. -/
@[simp, grind =] theorem duffingField_apply (α β δ F ω t : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    duffingField α β δ F ω t x i =
      if i = 0 then x 1 else -α * x 0 - β * x 0 ^ 3 - δ * x 1 + F * Real.cos (ω * t) := by
  fin_cases i <;> rfl

/-- Jacobian matrix $\partial \mathbf{f} / \partial \mathbf{x}$ of the forced Duffing oscillator
evaluated at first coordinate `x₁`. -/
def duffingJacobian (α β δ x₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1)
    else (if j = 0 then -α - 3 * β * x₁ ^ 2 else -δ)

/-- Definitional unfolding of `duffingJacobian`. -/
theorem duffingJacobian_def (α β δ x₁ : ℝ) :
    duffingJacobian α β δ x₁ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else 1)
      else (if j = 0 then -α - 3 * β * x₁ ^ 2 else -δ) := rfl

/-- Entrywise evaluation of `duffingJacobian`. -/
@[simp, grind =] theorem duffingJacobian_apply (α β δ x₁ : ℝ) (i j : Fin 2) :
    duffingJacobian α β δ x₁ i j =
      if i = 0 then (if j = 0 then 0 else 1)
      else (if j = 0 then -α - 3 * β * x₁ ^ 2 else -δ) := rfl

/-- Exact Fréchet derivative verification that `duffingJacobian α β δ (x 0)` is the Jacobian of
`duffingField α β δ F ω t` at `x : Fin 2 → ℝ`. -/
theorem hasFDerivAt_duffingField (α β δ F ω t : ℝ) (x : Fin 2 → ℝ) :
    HasFDerivAt (duffingField α β δ F ω t)
      (Matrix.toLin' (duffingJacobian α β δ (x 0))).toContinuousLinearMap x := by
  have hproj0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have hproj1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have hcomp0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ duffingField α β δ F ω t y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x := hproj1
  have hcubic := hproj0.pow 3
  have hcomp1_raw := (((hproj0.const_mul (-α)).sub (hcubic.const_mul β)).sub
    (hproj1.const_mul δ)).add_const (F * Real.cos (ω * t))
  have hcomp1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ duffingField α β δ F ω t y 1)
      ((-α • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
        β • (((3 : ℕ) • x 0 ^ 2) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)) -
        δ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x :=
    hcomp1_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      dsimp only [Pi.sub_apply]; rw [duffingField_apply]; split_ifs with h
      · exact absurd h (by decide)
      · ring)
  let L : Fin 2 → ((Fin 2 → ℝ) →L[ℝ] ℝ) := ![
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1,
    ((-α • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
      β • (((3 : ℕ) • x 0 ^ 2) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)) -
      δ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)]
  have hpi : HasFDerivAt (duffingField α β δ F ω t) (ContinuousLinearMap.pi L) x :=
    hasFDerivAt_pi.2 fun i ↦ by fin_cases i <;> assumption
  refine hpi.congr_fderiv ?_
  ext y i
  fin_cases i
  · simp [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · suffices (-α * y 0 - β * ((3 : ℝ) * x 0 ^ 2 * y 0)) - δ * y 1 =
        (-α - 3 * β * x 0 ^ 2) * y 0 + -δ * y 1 by
      simpa [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, nsmul_eq_mul]
    ring

/-- Complexified system matrix of the linearized Duffing oscillator around a trajectory `x₁`. -/
def duffingLinSys (α β δ : ℝ) (x₁ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (duffingJacobian α β δ (x₁ t)).map Complex.ofReal

/-- Definitional unfolding of `duffingLinSys`. -/
theorem duffingLinSys_def (α β δ : ℝ) (x₁ : ℝ → ℝ) (t : ℝ) :
    duffingLinSys α β δ x₁ t = (duffingJacobian α β δ (x₁ t)).map Complex.ofReal := rfl

/-- In the linear regime (`β = 0`), the Duffing Jacobian reduces to a time-independent matrix
independent of the trajectory `x₁`. -/
theorem duffingLinSys_beta_zero (α δ : ℝ) (x₁ : ℝ → ℝ) (t : ℝ) :
    duffingLinSys α 0 δ x₁ t = (duffingJacobian α 0 δ 0).map Complex.ofReal := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [duffingLinSys_def]

/-- Fourier expansion of the linearized Duffing matrix in the constant-coefficient regime
`β = 0`. -/
theorem hasSum_duffingLinSys_beta_zero (α δ ω : ℝ) (x₁ : ℝ → ℝ) (t : ℝ) :
    HasSum (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) •
      if k = 0 then (duffingJacobian α 0 δ 0).map Complex.ofReal else 0)
      (duffingLinSys α 0 δ x₁ t) := by
  have hsum : ∑ k ∈ ({0} : Finset ℤ),
      Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) •
        (if k = 0 then (duffingJacobian α 0 δ 0).map Complex.ofReal else 0) =
      duffingLinSys α 0 δ x₁ t := by
    simp [duffingLinSys_beta_zero]
  rw [← hsum]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by simpa using hk
  simp [hk0]

/-- General direct and subharmonic Koopman-Hill error bounds for any linearized Duffing system
whose Fourier coefficients satisfy exponential decay with `0 < a` and `Real.log 2 < b`. -/
theorem norm_lpOp_dysonSeriesLeft_sub_duffing_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (α β δ ω : ℝ) {a b : ℝ} (ha : 0 < a) (hb : Real.log 2 < b) (x₁ : ℝ → ℝ)
    {Jc : ℤ → Matrix (Fin 2) (Fin 2) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    (hJ : ∀ t : ℝ, HasSum (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) •
      Jc k) (duffingLinSys α β δ x₁ t)) (N : ℕ) (t : ℝ) :
    ‖lpOp p (TauCeti.dysonSeriesLeft (duffingLinSys α β δ x₁) t -
        directKoopmanHill N ω Jc t)‖ ≤
          (2 * Real.exp (-b)) ^ N * (Real.exp |4 * a * t| - 1) ∧
      ‖lpOp p (TauCeti.dysonSeriesLeft (duffingLinSys α β δ x₁) t -
        subharmonicKoopmanHill N ω Jc t)‖ ≤
          (2 * Real.exp (-b)) ^ (2 * N) * (Real.exp |4 * a * t| - 1) :=
  ⟨norm_lpOp_dysonSeriesLeft_sub_directKoopmanHill_le p ha hb hdecay hJ N t,
    norm_lpOp_dysonSeriesLeft_sub_subh_le p ha hb hdecay hJ N t⟩

/-- Direct and subharmonic Koopman-Hill bounds for the linearized Duffing parameters
`α = 5`, `β = 0.1`, `δ = 0.02`, `ω = 5`, and decay rate `b = 7.40 > Real.log 2` with explicit
amplitude bound `a > 0`. -/
theorem duffing_table1_config1_bound (p : ℝ≥0∞) [Fact (1 ≤ p)] {a : ℝ} (ha : 0 < a)
    (x₁ : ℝ → ℝ) {Jc : ℤ → Matrix (Fin 2) (Fin 2) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-(7.40 : ℝ) * |(k : ℝ)|))
    (hJ : ∀ t : ℝ, HasSum (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (5 : ℂ) * (t : ℂ)) •
      Jc k) (duffingLinSys 5 0.1 0.02 x₁ t)) (N : ℕ) (t : ℝ) :
    Real.log 2 < (7.40 : ℝ) ∧
      ‖lpOp p (TauCeti.dysonSeriesLeft (duffingLinSys 5 0.1 0.02 x₁) t -
        directKoopmanHill N 5 Jc t)‖ ≤
          (2 * Real.exp (-(7.40 : ℝ))) ^ N * (Real.exp |4 * a * t| - 1) ∧
      ‖lpOp p (TauCeti.dysonSeriesLeft (duffingLinSys 5 0.1 0.02 x₁) t -
        subharmonicKoopmanHill N 5 Jc t)‖ ≤
          (2 * Real.exp (-(7.40 : ℝ))) ^ (2 * N) * (Real.exp |4 * a * t| - 1) := by
  have hb : Real.log 2 < (7.40 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  exact ⟨hb, norm_lpOp_dysonSeriesLeft_sub_duffing_le p 5 0.1 0.02 5 ha hb x₁ hdecay hJ N t⟩

/-- Direct and subharmonic Koopman-Hill bounds for the linearized Duffing parameters
`α = 0.5`, `β = 3`, `δ = 0.05`, `ω = 0.3`, `a = 6.74`, and `b = 1.12 > Real.log 2`. -/
theorem duffing_table1_config2_bound (p : ℝ≥0∞) [Fact (1 ≤ p)] (x₁ : ℝ → ℝ)
    {Jc : ℤ → Matrix (Fin 2) (Fin 2) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ (6.74 : ℝ) * Real.exp (-(1.12 : ℝ) * |(k : ℝ)|))
    (hJ : ∀ t : ℝ, HasSum
      (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (0.3 : ℂ) * (t : ℂ)) • Jc k)
      (duffingLinSys 0.5 3 0.05 x₁ t)) (N : ℕ) (t : ℝ) :
    Real.log 2 < (1.12 : ℝ) ∧
      ‖lpOp p (TauCeti.dysonSeriesLeft (duffingLinSys 0.5 3 0.05 x₁) t -
        directKoopmanHill N 0.3 Jc t)‖ ≤
          (2 * Real.exp (-(1.12 : ℝ))) ^ N * (Real.exp |4 * (6.74 : ℝ) * t| - 1) ∧
      ‖lpOp p (TauCeti.dysonSeriesLeft (duffingLinSys 0.5 3 0.05 x₁) t -
        subharmonicKoopmanHill N 0.3 Jc t)‖ ≤
          (2 * Real.exp (-(1.12 : ℝ))) ^ (2 * N) * (Real.exp |4 * (6.74 : ℝ) * t| - 1) := by
  have hb : Real.log 2 < (1.12 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  exact ⟨hb,
    norm_lpOp_dysonSeriesLeft_sub_duffing_le p 0.5 3 0.05 0.3 (by norm_num) hb x₁ hdecay hJ N t⟩

private lemma norm_lpOp_single_entry (p : ℝ≥0∞) [Fact (1 ≤ p)] (r s : Fin 2) (c : ℂ) :
    ‖lpOp p (Matrix.of fun i j : Fin 2 ↦ if i = r ∧ j = s then c else 0)‖ ≤ ‖c‖ := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = r ∧ j = s then c else 0
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun x ↦ ?_
  have hy : lpOp p M x = PiLp.single p r (c * x.ofLp s) := by
    ext i
    simp only [lpOp_apply, Matrix.mulVec, dotProduct, PiLp.toLp_apply, PiLp.single_apply, M,
      Matrix.of_apply]
    by_cases hir : i = r
    · subst hir
      simp only [true_and, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
    · simp [hir]
  rw [hy, PiLp.norm_single, norm_mul]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x s) (norm_nonneg c)

private lemma norm_lpOp_duffing_cos_mode_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (c δ : ℝ) :
    ‖lpOp p (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 0 else 1)
      else (if j = 0 then -(c : ℂ) else -(δ : ℂ)))‖ ≤ max 1 |c| + |δ| := by
  let M₁ : Matrix (Fin 2) (Fin 2) ℂ := mathieuFourierCoeff c 0 0
  let M₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -(δ : ℂ) else 0
  have hsplit : (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 0 else 1)
      else (if j = 0 then -(c : ℂ) else -(δ : ℂ))) = M₁ + M₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M₁, M₂]
  rw [hsplit, lpOp_add]
  calc ‖lpOp p M₁ + lpOp p M₂‖ ≤ ‖lpOp p M₁‖ + ‖lpOp p M₂‖ := norm_add_le _ _
    _ ≤ max 1 |c| + |δ| := by
      rw [norm_lpOp_mathieuFourierCoeff_zero]
      have h2 := norm_lpOp_single_entry p 1 1 (-(δ : ℂ))
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs] at h2
      linarith

private lemma hasSum_duffingLinSys_cos (α β δ ω A t : ℝ) :
    let c₀ : ℝ := α + 3 * β * A ^ 2 / 2
    let c₂ : ℝ := 3 * β * A ^ 2 / 4
    let Jc : ℤ → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦
      if k = 0 then Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 0 else 1)
        else (if j = 0 then -(c₀ : ℂ) else -(δ : ℂ))
      else if k = 2 ∨ k = -2 then Matrix.of fun i j ↦
        if i = 1 ∧ j = 0 then -(c₂ : ℂ) else 0
      else 0
    HasSum (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k)
      (duffingLinSys α β δ (fun s ↦ A * Real.cos (ω * s)) t) := by
  intro c₀ c₂ Jc
  let S : Finset ℤ := {-2, 0, 2}
  have hsum : ∑ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k =
      duffingLinSys α β δ (fun s ↦ A * Real.cos (ω * s)) t := by
    simp only [S, Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({0, 2} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({2} : Finset ℤ)), Finset.sum_singleton]
    have hJc0 : Jc 0 = Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 0 else 1)
        else (if j = 0 then -(c₀ : ℂ) else -(δ : ℂ)) := rfl
    have hJc2 : Jc 2 = Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then -(c₂ : ℂ) else 0 := by
      simp [Jc]
    have hJcn2 : Jc (-2) = Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then -(c₂ : ℂ) else 0 := by
      simp [Jc]
    rw [hJc0, hJc2, hJcn2]
    ext i j; fin_cases i
    · fin_cases j <;> simp [duffingLinSys_def, duffingJacobian_def]
    · fin_cases j
      · have h01 :
            Complex.exp (Complex.I * (-2 : ℂ) * (ω : ℂ) * (t : ℂ)) * -(c₂ : ℂ) +
              (-(c₀ : ℂ) + Complex.exp (Complex.I * (2 : ℂ) * (ω : ℂ) * (t : ℂ)) * -(c₂ : ℂ)) =
            ((-α - 3 * β * (A * Real.cos (ω * t)) ^ 2 : ℝ) : ℂ) := by
          have hcos2 : 2 * Complex.cos ((2 * (ω * t) : ℝ) : ℂ) =
              Complex.exp (Complex.I * (-2 : ℂ) * (ω : ℂ) * (t : ℂ)) +
                Complex.exp (Complex.I * (2 : ℂ) * (ω : ℂ) * (t : ℂ)) := by
            have h := Complex.two_cos (2 * (ω : ℂ) * (t : ℂ))
            have h1 : (2 * (ω : ℂ) * (t : ℂ)) * Complex.I =
                Complex.I * (2 : ℂ) * (ω : ℂ) * (t : ℂ) := by ring
            have h2 : -(2 * (ω : ℂ) * (t : ℂ)) * Complex.I =
                Complex.I * (-2 : ℂ) * (ω : ℂ) * (t : ℂ) := by ring
            have h3 : ((2 * (ω * t) : ℝ) : ℂ) = 2 * (ω : ℂ) * (t : ℂ) := by push_cast; ring
            rw [h1, h2] at h
            rw [h3]
            linear_combination h
          have hsq : Real.cos (ω * t) ^ 2 = (1 + Real.cos (2 * (ω * t))) / 2 := by
            linarith [Real.cos_two_mul (ω * t)]
          have hsqC : Complex.cos ((2 * (ω * t) : ℝ) : ℂ) =
              ((2 * Real.cos (ω * t) ^ 2 - 1 : ℝ) : ℂ) := by
            rw [← Complex.ofReal_cos]; exact congrArg Complex.ofReal (by linarith)
          have hexp_sum : Complex.exp (Complex.I * (-2 : ℂ) * (ω : ℂ) * (t : ℂ)) +
              Complex.exp (Complex.I * (2 : ℂ) * (ω : ℂ) * (t : ℂ)) =
              ((4 * Real.cos (ω * t) ^ 2 - 2 : ℝ) : ℂ) := by
            rw [← hcos2, hsqC]; push_cast; ring
          calc
            Complex.exp (Complex.I * (-2 : ℂ) * (ω : ℂ) * (t : ℂ)) * -(c₂ : ℂ) +
                (-(c₀ : ℂ) + Complex.exp (Complex.I * (2 : ℂ) * (ω : ℂ) * (t : ℂ)) * -(c₂ : ℂ))
              = -(c₀ : ℂ) - (c₂ : ℂ) *
                  (Complex.exp (Complex.I * (-2 : ℂ) * (ω : ℂ) * (t : ℂ)) +
                    Complex.exp (Complex.I * (2 : ℂ) * (ω : ℂ) * (t : ℂ))) := by ring
            _ = -(c₀ : ℂ) - (c₂ : ℂ) * ((4 * Real.cos (ω * t) ^ 2 - 2 : ℝ) : ℂ) := by
                  rw [hexp_sum]
            _ = ((-α - 3 * β * (A * Real.cos (ω * t)) ^ 2 : ℝ) : ℂ) := by
                  dsimp only [c₀, c₂]; push_cast; ring
        simpa [duffingLinSys_def, duffingJacobian_def] using h01
      · simp [duffingLinSys_def, duffingJacobian_def]
  rw [← hsum]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have hzero : Jc k = 0 := by
    dsimp only [Jc]
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h hk.2.1),
      ite_eq_right_iff.2 (fun h ↦ absurd h (by tauto))]
  simp [hzero]

/-- Concrete non-constant periodic joint witness for `duffingLinSys 5 0.1 0.02` (`ω = 5`,
`b = 7.40`, amplitude `a = 5.03`), satisfying `hdecay`, `hJ`, and the direct and subharmonic error
bounds simultaneously for all `1 ≤ p ≤ ⊤`. -/
theorem duffing_config1_joint_witness (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ) (t : ℝ) :
    let x₁ : ℝ → ℝ := fun s ↦ -0.002 * Real.cos (5 * s)
    ∃ Jc : ℤ → Matrix (Fin 2) (Fin 2) ℂ,
      (x₁ 0 ≠ x₁ (Real.pi / 5)) ∧
      (∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ (5.03 : ℝ) * Real.exp (-(7.40 : ℝ) * |(k : ℝ)|)) ∧
      (∀ s : ℝ, HasSum (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (5 : ℂ) * (s : ℂ)) •
        Jc k) (duffingLinSys 5 0.1 0.02 x₁ s)) ∧
      ‖lpOp p (TauCeti.dysonSeriesLeft (duffingLinSys 5 0.1 0.02 x₁) t -
        directKoopmanHill N 5 Jc t)‖ ≤
          (2 * Real.exp (-(7.40 : ℝ))) ^ N * (Real.exp |4 * (5.03 : ℝ) * t| - 1) ∧
      ‖lpOp p (TauCeti.dysonSeriesLeft (duffingLinSys 5 0.1 0.02 x₁) t -
        subharmonicKoopmanHill N 5 Jc t)‖ ≤
          (2 * Real.exp (-(7.40 : ℝ))) ^ (2 * N) * (Real.exp |4 * (5.03 : ℝ) * t| - 1) := by
  intro x₁
  let c₀ : ℝ := 5 + 3 * 0.1 * (-0.002) ^ 2 / 2
  let c₂ : ℝ := 3 * 0.1 * (-0.002) ^ 2 / 4
  let Jc : ℤ → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦
    if k = 0 then Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else 1)
      else (if j = 0 then -(c₀ : ℂ) else -((0.02 : ℝ) : ℂ))
    else if k = 2 ∨ k = -2 then Matrix.of fun i j ↦
      if i = 1 ∧ j = 0 then -(c₂ : ℂ) else 0
    else 0
  have hnc : x₁ 0 ≠ x₁ (Real.pi / 5) := by
    dsimp only [x₁]
    rw [mul_zero, Real.cos_zero, show (5 : ℝ) * (Real.pi / 5) = Real.pi by ring, Real.cos_pi]
    norm_num
  have hJ : ∀ s : ℝ, HasSum
      (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (5 : ℂ) * (s : ℂ)) • Jc k)
      (duffingLinSys 5 0.1 0.02 x₁ s) :=
    fun s ↦ hasSum_duffingLinSys_cos 5 0.1 0.02 5 (-0.002) s
  have hdec : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ (5.03 : ℝ) * Real.exp (-(7.40 : ℝ) * |(k : ℝ)|) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Jc, ↓reduceIte, Int.cast_zero, abs_zero, mul_zero, Real.exp_zero, mul_one]
      refine (norm_lpOp_duffing_cos_mode_zero p c₀ 0.02).trans ?_
      dsimp only [c₀]; norm_num
    · by_cases hk2 : k = 2 ∨ k = -2
      · have hJk : Jc k = Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then -(c₂ : ℂ) else 0 := by
          dsimp only [Jc]
          rw [ite_eq_right_iff.2 (fun h ↦ absurd h hk0), ite_eq_left_iff.2 (fun h ↦ absurd hk2 h)]
        have hkabs : |(k : ℝ)| = 2 := by rcases hk2 with rfl | rfl <;> norm_num
        rw [hJk, hkabs]
        have h1 : ‖lpOp p (Matrix.of fun i j : Fin 2 ↦
            if i = 1 ∧ j = 0 then -(c₂ : ℂ) else 0)‖ ≤ 3 * (10 : ℝ) ^ (-7 : ℤ) := by
          refine (norm_lpOp_single_entry p 1 0 (-(c₂ : ℂ))).trans ?_
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; dsimp only [c₂]; norm_num
        have hexp_ge : (1 : ℝ) / 15000000 ≤ Real.exp (-(7.40 : ℝ) * 2) := by
          have he28 : Real.exp 1 ≤ (2.72 : ℝ) := le_trans (Real.exp_one_lt_d9.le) (by norm_num)
          have h15 : Real.exp (15 : ℝ) ≤ (2.72 : ℝ) ^ 15 := by
            calc Real.exp (15 : ℝ) = Real.exp ((15 : ℕ) * (1 : ℝ)) := by norm_num
              _ = (Real.exp 1) ^ 15 := Real.exp_nat_mul 1 15
              _ ≤ (2.72 : ℝ) ^ 15 := pow_le_pow_left₀ (Real.exp_pos 1).le he28 15
          have h148 : Real.exp ((7.40 : ℝ) * 2) ≤ Real.exp (15 : ℝ) :=
            Real.exp_le_exp.2 (by norm_num)
          have hinv : (1 : ℝ) / (2.72 : ℝ) ^ 15 ≤ Real.exp (-(7.40 : ℝ) * 2) := by
            rw [show -(7.40 : ℝ) * 2 = -((7.40 : ℝ) * 2) by ring, Real.exp_neg, one_div]
            exact inv_anti₀ (Real.exp_pos _) (h148.trans h15)
          exact le_trans (by norm_num) hinv
        have hmul : 3 * (10 : ℝ) ^ (-7 : ℤ) ≤ (5.03 : ℝ) * ((1 : ℝ) / 15000000) := by norm_num
        exact h1.trans (hmul.trans (mul_le_mul_of_nonneg_left hexp_ge (by norm_num)))
      · have hJk : Jc k = 0 := by
          dsimp only [Jc]
          rw [ite_eq_right_iff.2 (fun h ↦ absurd h hk0), ite_eq_right_iff.2 (fun h ↦ absurd h hk2)]
        rw [hJk, lpOp_zero, norm_zero]; positivity
  obtain ⟨_, hdir, hsubh⟩ := duffing_table1_config1_bound p (by norm_num) x₁ hdec hJ N t
  exact ⟨Jc, hnc, hdec, hJ, hdir, hsubh⟩

/-- Concrete non-constant periodic joint witness for `duffingLinSys 0.5 3 0.05` (`ω = 0.3`,
`a = 6.74`, `b = 1.12`), satisfying `hdecay`, `hJ`, and the direct and subharmonic error bounds
simultaneously for all `1 ≤ p ≤ ⊤`. -/
theorem duffing_config2_joint_witness (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ) (t : ℝ) :
    let x₁ : ℝ → ℝ := fun s ↦ 0.5 * Real.cos (0.3 * s)
    ∃ Jc : ℤ → Matrix (Fin 2) (Fin 2) ℂ,
      (x₁ 0 ≠ x₁ (Real.pi / 0.3)) ∧
      (∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ (6.74 : ℝ) * Real.exp (-(1.12 : ℝ) * |(k : ℝ)|)) ∧
      (∀ s : ℝ, HasSum (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (0.3 : ℂ) * (s : ℂ)) •
        Jc k) (duffingLinSys 0.5 3 0.05 x₁ s)) ∧
      ‖lpOp p (TauCeti.dysonSeriesLeft (duffingLinSys 0.5 3 0.05 x₁) t -
        directKoopmanHill N 0.3 Jc t)‖ ≤
          (2 * Real.exp (-(1.12 : ℝ))) ^ N * (Real.exp |4 * (6.74 : ℝ) * t| - 1) ∧
      ‖lpOp p (TauCeti.dysonSeriesLeft (duffingLinSys 0.5 3 0.05 x₁) t -
        subharmonicKoopmanHill N 0.3 Jc t)‖ ≤
          (2 * Real.exp (-(1.12 : ℝ))) ^ (2 * N) * (Real.exp |4 * (6.74 : ℝ) * t| - 1) := by
  intro x₁
  let c₀ : ℝ := 0.5 + 3 * 3 * (0.5 : ℝ) ^ 2 / 2
  let c₂ : ℝ := 3 * 3 * (0.5 : ℝ) ^ 2 / 4
  let Jc : ℤ → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦
    if k = 0 then Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else 1)
      else (if j = 0 then -(c₀ : ℂ) else -((0.05 : ℝ) : ℂ))
    else if k = 2 ∨ k = -2 then Matrix.of fun i j ↦
      if i = 1 ∧ j = 0 then -(c₂ : ℂ) else 0
    else 0
  have hnc : x₁ 0 ≠ x₁ (Real.pi / 0.3) := by
    dsimp only [x₁]
    rw [mul_zero, Real.cos_zero, show (0.3 : ℝ) * (Real.pi / 0.3) = Real.pi by ring, Real.cos_pi]
    norm_num
  have hJ : ∀ s : ℝ, HasSum
      (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (0.3 : ℂ) * (s : ℂ)) • Jc k)
      (duffingLinSys 0.5 3 0.05 x₁ s) :=
    fun s ↦ hasSum_duffingLinSys_cos 0.5 3 0.05 0.3 0.5 s
  have hdec : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ (6.74 : ℝ) * Real.exp (-(1.12 : ℝ) * |(k : ℝ)|) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Jc, ↓reduceIte, Int.cast_zero, abs_zero, mul_zero, Real.exp_zero, mul_one]
      refine (norm_lpOp_duffing_cos_mode_zero p c₀ 0.05).trans ?_
      dsimp only [c₀]; norm_num
    · by_cases hk2 : k = 2 ∨ k = -2
      · have hJk : Jc k = Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then -(c₂ : ℂ) else 0 := by
          dsimp only [Jc]
          rw [ite_eq_right_iff.2 (fun h ↦ absurd h hk0), ite_eq_left_iff.2 (fun h ↦ absurd hk2 h)]
        have hkabs : |(k : ℝ)| = 2 := by rcases hk2 with rfl | rfl <;> norm_num
        rw [hJk, hkabs]
        have h1 : ‖lpOp p (Matrix.of fun i j : Fin 2 ↦
            if i = 1 ∧ j = 0 then -(c₂ : ℂ) else 0)‖ ≤ (0.5625 : ℝ) := by
          refine (norm_lpOp_single_entry p 1 0 (-(c₂ : ℂ))).trans ?_
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; dsimp only [c₂]; norm_num
        have hexp_ge : (1 : ℝ) / 10 ≤ Real.exp (-(1.12 : ℝ) * 2) := by
          have he28 : Real.exp 1 ≤ (2.72 : ℝ) := le_trans (Real.exp_one_lt_d9.le) (by norm_num)
          have h10 : Real.exp ((1.12 : ℝ) * 2) ≤ 10 := by
            have he2 : Real.exp (2.24 : ℝ) ≤ Real.exp ((9 : ℝ) / 4) :=
              Real.exp_le_exp.2 (by norm_num)
            have hpow : (Real.exp ((9 : ℝ) / 4)) ^ 4 = Real.exp 9 := by
              rw [← Real.exp_nat_mul]; norm_num
            have h9 : Real.exp 9 ≤ (2.72 : ℝ) ^ 9 := by
              calc Real.exp 9 = Real.exp ((9 : ℕ) * (1 : ℝ)) := by norm_num
                _ = (Real.exp 1) ^ 9 := Real.exp_nat_mul 1 9
                _ ≤ (2.72 : ℝ) ^ 9 := pow_le_pow_left₀ (Real.exp_pos 1).le he28 9
            have hlt : (Real.exp ((9 : ℝ) / 4)) ^ 4 ≤ (10 : ℝ) ^ 4 := by
              rw [hpow]; exact h9.trans (by norm_num)
            have hle10 : Real.exp ((9 : ℝ) / 4) ≤ 10 := by
              by_contra hgt
              have hgt' := not_le.1 hgt
              have h4 : (10 : ℝ) ^ 4 < (Real.exp ((9 : ℝ) / 4)) ^ 4 :=
                pow_lt_pow_left₀ hgt' (by norm_num) (by decide)
              linarith
            calc Real.exp ((1.12 : ℝ) * 2) = Real.exp (2.24 : ℝ) := by norm_num
              _ ≤ Real.exp ((9 : ℝ) / 4) := he2
              _ ≤ 10 := hle10
          rw [show -(1.12 : ℝ) * 2 = -((1.12 : ℝ) * 2) by ring, Real.exp_neg, one_div]
          exact inv_anti₀ (Real.exp_pos _) h10
        exact h1.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left hexp_ge (by norm_num)))
      · have hJk : Jc k = 0 := by
          dsimp only [Jc]
          rw [ite_eq_right_iff.2 (fun h ↦ absurd h hk0), ite_eq_right_iff.2 (fun h ↦ absurd h hk2)]
        rw [hJk, lpOp_zero, norm_zero]; positivity
  obtain ⟨_, hdir, hsubh⟩ := duffing_table1_config2_bound p x₁ hdec hJ N t
  exact ⟨Jc, hnc, hdec, hJ, hdir, hsubh⟩

end DuffingExample

end Papers.arxiv_2503_21318
