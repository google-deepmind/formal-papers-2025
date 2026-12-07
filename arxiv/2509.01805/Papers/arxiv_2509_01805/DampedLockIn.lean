module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen E. Read, Giada Risso, Adel Djellouli,
   Katia Bertoldi, Arnaud Lazarus, "Wave-number lock-in in buckled elastic structures: an
   analogue to parametric instabilities", arXiv:2509.01805, https://arxiv.org/abs/2509.01805,
   DOI: https://doi.org/10.1103/56q8-bjw2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01805.Pendulum

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Wronskian
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Liouville Damping Transformation, Conjugation, and Subharmonic Lock-In

Formalization under standard Lean axioms of the Liouville damping-removal transformation for
`InvertedPendulum`, scalar/vector equivalence with `pendulumJ`, Floquet multiplier scaling,
conjugate invariance of `ODE.floquetMode`, the underdamped non-lock-in decay and instability
lock-in dichotomy, and the counterexamples in Appendix Section C.1 of `arXiv:2509.01805`.

## Main declarations

* `liouvilleCoeff`, `liouvilleJ`, `continuous_liouvilleJ`, `periodic_liouvilleJ`,
  `trace_liouvilleJ`, `det_monodromy_liouville`: undamped Mathieu-type Liouville system.
* `isNondimPendulumSol_iff_liouville`, `hasDerivAt_pendulumJ_of_liouvilleJ`,
  `hasDerivAt_liouvilleJ_of_pendulumJ`, `exists_ne_zero_pendulumJ_multiplier_iff`,
  `exists_eigenvector_pendulumJ_iff_liouvilleJ`: Liouville conjugation and multiplier scaling.
* `floquetMode_pendulum_conj_sol`, `source_erratum_damped_ansatz_double_damping`,
  `source_erratum_damped_ansatz_conj_ne`, `source_erratum_damped_ansatz_undamped_conj_ne`:
  conjugation symmetry and damped Fourier ansatz erratum witnesses.
* `floquetMode_pendulum_re_eq_neg_cBar_div_two`,
  `floquetMode_pendulum_re_eq_neg_cBar_div_two_of_Ioo`,
  `floquetMode_pendulum_decay_of_nonLockIn`, `floquetMode_pendulum_decay_of_Ioo`,
  `floquetMode_pendulum_im_div_half_int_of_re_ne`, `floquetMode_pendulum_lockIn_of_re_pos`,
  `paperDampedPendulum_underdamped_witness`: non-lock-in damping rate `Re(s) = -C̄ / 2` and
  exponential decay, instability lock-in necessity (`Im(s) / Ω̄ ∈ {0, 1 / 2}`), and damped witness.
* `liouvilleFundVec`, `liouvilleU1`, `liouvilleU1Deriv`, `liouvilleU2`, `liouvilleU2Deriv`,
  `liouvilleU1_pi_eq_u2Deriv_pi`, `liouville_wronskian_pi`, `liouvilleU1_pi_sq`,
  `abs_liouvilleU1_le_of_mem_Icc`, `abs_liouvilleU2_le_of_mem_Icc`, `abs_liouvilleU1_sub_cos_le`,
  `abs_liouvilleU2_sub_sin_le`, `liouvilleU1_pi_lt_zero`, `liouvilleU1Deriv_pi_bounds`,
  `liouvilleU2_pi_bounds`, `liouvilleMonodromyRatio`, `liouvilleMonodromyRatio_bounds`,
  `dysonSeriesLeft_liouvilleJ_pi`, `liouvilleMonodromy_charpoly_eq`,
  `liouvilleMonodromy_eigenvalues`, `liouvilleFloquetGrowth_bounds`,
  `source_erratum_damped_lockIn_threshold`: Gronwall/Duhamel monodromy analysis of
  `lockInCounterexamplePendulum` (`C̄ = 1/80`, `Ā = 1/20`, `Ω̄ = 2`).

## Source correspondence

- `mainPRL.tex` (`arXiv:2509.01805`), Appendix C.1 (ll. 660–672)
  and Appendix C.2 (l. 748).

## Formalization Notes

1. `mainPRL.tex` Eq. (53) (ll. 664–666): `i h Ω̄ ± s - C̄ / 2` gives double damping when
   `s` is the damped exponent (`source_erratum_damped_ansatz_double_damping`) and disagrees with
   `star`.
2. `mainPRL.tex` l. 671: *"when we have frequency lock-in, max(Re(s) - C̄) is positive"* fails
   for `lockInCounterexamplePendulum` (`source_erratum_damped_lockIn_threshold`).
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate Matrix Matrix.Norms.Operator Real Topology

namespace Papers.arxiv_2509_01805

/-! ### 1. Liouville Damping Transformation and Conjugation -/

/-- Scalar second-order ODE coefficient vector `![τ ↦ 1 - C̄² / 4 + Ā cos (Ω̄ τ), _ ↦ 0]`. -/
@[expose]
noncomputable def liouvilleCoeff (p : InvertedPendulum) : Fin 2 → ℝ → ℝ :=
  ![fun τ ↦ 1 - p.cBar ^ 2 / 4 + p.aBar * Real.cos (p.omegaBar * τ), fun _ ↦ 0]

/-- Unfolded vector formula for `liouvilleCoeff`. -/
theorem liouvilleCoeff_def (p : InvertedPendulum) : liouvilleCoeff p =
    ![fun τ ↦ 1 - p.cBar ^ 2 / 4 + p.aBar * Real.cos (p.omegaBar * τ), fun _ ↦ 0] := rfl

/-- Entrywise evaluation of `liouvilleCoeff`. -/
@[simp, grind =] theorem liouvilleCoeff_apply (p : InvertedPendulum) (j : Fin 2) (τ : ℝ) :
    liouvilleCoeff p j τ =
      if j = 0 then 1 - p.cBar ^ 2 / 4 + p.aBar * Real.cos (p.omegaBar * τ) else 0 := by
  fin_cases j <;> rfl

/-- Trace-free `2 × 2` companion matrix `ODE.realCompanionMatrix 2 (liouvilleCoeff p) τ`. -/
@[expose]
noncomputable def liouvilleJ (p : InvertedPendulum) (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ODE.realCompanionMatrix 2 (liouvilleCoeff p) τ

/-- Unfolded companion-matrix definition of `liouvilleJ`. -/
theorem liouvilleJ_def (p : InvertedPendulum) (τ : ℝ) :
    liouvilleJ p τ = ODE.realCompanionMatrix 2 (liouvilleCoeff p) τ := rfl

/-- Explicit `2 × 2` matrix formula for `liouvilleJ p τ`. -/
theorem liouvilleJ_eq (p : InvertedPendulum) (τ : ℝ) : liouvilleJ p τ =
    !![0, 1; -(1 - p.cBar ^ 2 / 4 + p.aBar * Real.cos (p.omegaBar * τ)), 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [liouvilleJ_def, ODE.realCompanionMatrix_apply, liouvilleCoeff_apply]

/-- Entrywise evaluation of `liouvilleJ p τ`. -/
@[simp, grind =] theorem liouvilleJ_apply (p : InvertedPendulum) (τ : ℝ) (i j : Fin 2) :
    liouvilleJ p τ i j = if i = 0 then (if j = 0 then 0 else 1)
      else (if j = 0 then -(1 - p.cBar ^ 2 / 4 + p.aBar * Real.cos (p.omegaBar * τ)) else 0) := by
  fin_cases i <;> fin_cases j <;>
    simp [liouvilleJ_def, ODE.realCompanionMatrix_apply, liouvilleCoeff_apply]

/-- Continuity of `τ ↦ liouvilleJ p τ`. -/
theorem continuous_liouvilleJ (p : InvertedPendulum) : Continuous (liouvilleJ p) := by
  rw [show liouvilleJ p = ODE.realCompanionMatrix 2 (liouvilleCoeff p) from rfl]
  refine ODE.continuous_realCompanionMatrix fun j ↦ ?_; fin_cases j
  · change Continuous fun τ ↦ 1 - p.cBar ^ 2 / 4 + p.aBar * Real.cos (p.omegaBar * τ); fun_prop
  · change Continuous fun _ : ℝ ↦ (0 : ℝ); exact continuous_const

/-- Periodicity of `liouvilleJ p` with period `T̄ = 2π / Ω̄` whenever `Ω̄ ≠ 0`. -/
theorem periodic_liouvilleJ (p : InvertedPendulum) (hω : p.omegaBar ≠ 0) :
    Function.Periodic (liouvilleJ p) p.drivingPeriod := by
  rw [show liouvilleJ p = ODE.realCompanionMatrix 2 (liouvilleCoeff p) from rfl]
  refine ODE.periodic_realCompanionMatrix fun j τ ↦ ?_; fin_cases j
  · simp only [liouvilleCoeff_apply, Fin.isValue, InvertedPendulum.drivingPeriod_def]
    rw [mul_add, mul_div_cancel₀ _ hω, Real.cos_add_two_pi]
  · simp [liouvilleCoeff_apply]

/-- Zero trace `(liouvilleJ p τ).trace = 0`. -/
@[simp, grind =] theorem trace_liouvilleJ (p : InvertedPendulum) (τ : ℝ) :
    (liouvilleJ p τ).trace = 0 := by
  rw [liouvilleJ_def, ODE.trace_realCompanionMatrix (by decide : 1 ≤ 2) (liouvilleCoeff p) τ]
  simp [liouvilleCoeff_apply]

/-- Unit monodromy determinant `(TauCeti.monodromyOp (liouvilleJ p) T t₀).det = 1`. -/
theorem det_monodromy_liouville (p : InvertedPendulum) (T t₀ : ℝ) :
    (TauCeti.monodromyOp (liouvilleJ p) T t₀).det = 1 := by
  rw [TauCeti.monodromyOp_def, TauCeti.det_linearPropagator_matrix (continuous_liouvilleJ p)]
  simp [trace_liouvilleJ]

private theorem hasDerivAt_exp_mul_const_real (k τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (k * t)) (k * Real.exp (k * τ)) τ := by
  simpa [mul_comm] using (by simpa using (hasDerivAt_id τ).const_mul k :
    HasDerivAt (fun t : ℝ ↦ k * t) k τ).exp

private theorem hasDerivAt_cexp_mul (k : ℂ) (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (k * (t : ℂ))) (k * Complex.exp (k * (τ : ℂ))) τ := by
  simpa [mul_comm] using (by simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul k :
    HasDerivAt (fun t : ℝ ↦ k * (t : ℂ)) k τ).cexp

private theorem iteratedDeriv_two_exp_mul (k : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (τ : ℝ) :
    iteratedDeriv 2 (fun t ↦ Real.exp (k * t) * f t) τ =
      Real.exp (k * τ) * (iteratedDeriv 2 f τ + 2 * k * deriv f τ + k ^ 2 * f τ) ∧
      deriv (fun t ↦ Real.exp (k * t) * f t) τ = Real.exp (k * τ) * (deriv f τ + k * f τ) := by
  have hf' := (contDiff_succ_iff_deriv (n := 1)).mp hf
  have hdf (t : ℝ) : HasDerivAt f (deriv f t) t := (hf'.1 t).hasDerivAt
  have hd1 (t : ℝ) : HasDerivAt (fun s ↦ Real.exp (k * s) * f s)
      (Real.exp (k * t) * (deriv f t + k * f t)) t :=
    ((hasDerivAt_exp_mul_const_real k t).mul (hdf t)).congr_deriv (by ring)
  refine ⟨?_, (hd1 τ).deriv⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun t ↦ Real.exp (k * t) * f t) =
    fun t ↦ Real.exp (k * t) * (deriv f t + k * f t) from funext fun t ↦ (hd1 t).deriv]
  have hdf' : HasDerivAt (deriv f) (iteratedDeriv 2 f τ) τ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hf'.2.2.differentiable one_ne_zero τ).hasDerivAt
  exact (((hasDerivAt_exp_mul_const_real k τ).mul (hdf'.add ((hdf τ).const_mul k))).congr_deriv
    (by dsimp only [Pi.add_apply]; ring)).deriv

/-- **Scalar Liouville damping-removal equivalence.** `ϑ` solves `IsNondimPendulumSol p ϑ` iff
`u(τ) = exp (C̄ τ / 2) ϑ(τ)` is `C²` and solves `u'' + (1 - C̄² / 4 + Ā cos (Ω̄ τ)) u = 0`. -/
theorem isNondimPendulumSol_iff_liouville (p : InvertedPendulum) (ϑ : ℝ → ℝ) :
    IsNondimPendulumSol p ϑ ↔ ContDiff ℝ 2 (fun τ ↦ Real.exp (p.cBar * τ / 2) * ϑ τ) ∧
      ∀ τ : ℝ, iteratedDeriv 2 (fun s ↦ Real.exp (p.cBar * s / 2) * ϑ s) τ +
        (1 - p.cBar ^ 2 / 4 + p.aBar * Real.cos (p.omegaBar * τ)) *
          (Real.exp (p.cBar * τ / 2) * ϑ τ) = 0 := by
  let u : ℝ → ℝ := fun τ ↦ Real.exp (p.cBar * τ / 2) * ϑ τ
  have hmul (k : ℝ) : ContDiff ℝ 2 (fun τ : ℝ ↦ Real.exp (k * τ)) :=
    (contDiff_const.mul contDiff_id).exp
  have huc : (fun τ ↦ Real.exp (p.cBar / 2 * τ) * ϑ τ) = u :=
    funext fun τ ↦ by dsimp [u]; rw [show p.cBar / 2 * τ = p.cBar * τ / 2 by ring]
  have hϑc : (fun τ ↦ Real.exp (-(p.cBar / 2) * τ) * u τ) = ϑ := funext fun τ ↦ by
    dsimp [u]; rw [← mul_assoc, ← Real.exp_add,
      show -(p.cBar / 2) * τ + p.cBar * τ / 2 = 0 by ring, Real.exp_zero, one_mul]
  constructor
  · rintro ⟨hϑ, heq⟩; have hu : ContDiff ℝ 2 u := huc ▸ ((hmul (p.cBar / 2)).mul hϑ)
    refine ⟨hu, fun τ ↦ ?_⟩
    have hid := (iteratedDeriv_two_exp_mul (p.cBar / 2) hϑ τ).1; rw [huc] at hid; rw [hid]
    have hme : Real.exp (p.cBar * τ / 2) = Real.exp (p.cBar / 2 * τ) := congrArg Real.exp (by ring)
    rw [show Real.exp (p.cBar / 2 * τ) *
          (iteratedDeriv 2 ϑ τ + 2 * (p.cBar / 2) * deriv ϑ τ + (p.cBar / 2) ^ 2 * ϑ τ) +
        (1 - p.cBar ^ 2 / 4 + p.aBar * Real.cos (p.omegaBar * τ)) * u τ =
        Real.exp (p.cBar / 2 * τ) * (iteratedDeriv 2 ϑ τ + p.cBar * deriv ϑ τ +
          (1 + p.aBar * Real.cos (p.omegaBar * τ)) * ϑ τ) by dsimp [u]; rw [hme]; ring,
      heq τ, mul_zero]
  · rintro ⟨hu, heq⟩; refine ⟨hϑc ▸ (hmul (-(p.cBar / 2))).mul hu, fun τ ↦ ?_⟩
    obtain ⟨hid, hder⟩ := iteratedDeriv_two_exp_mul (-(p.cBar / 2)) hu τ; rw [hϑc] at hid hder
    have hinv : Real.exp (-(p.cBar / 2) * τ) * Real.exp (p.cBar * τ / 2) = 1 := by
      rw [← Real.exp_add, show -(p.cBar / 2) * τ + p.cBar * τ / 2 = 0 by ring, Real.exp_zero]
    rw [show iteratedDeriv 2 ϑ τ + p.cBar * deriv ϑ τ +
          (1 + p.aBar * Real.cos (p.omegaBar * τ)) * ϑ τ = Real.exp (-(p.cBar / 2) * τ) *
        (iteratedDeriv 2 u τ + (1 - p.cBar ^ 2 / 4 + p.aBar * Real.cos (p.omegaBar * τ)) * u τ)
      by rw [hid, hder]; dsimp [u]
         linear_combination -(1 + p.aBar * Real.cos (p.omegaBar * τ)) * ϑ τ * hinv,
      heq τ, mul_zero]

private theorem liouvilleShift_ne_zero {α : ℂ} {X : ℝ → Fin 2 → ℂ}
    (h0 : (fun τ : ℝ ↦ Complex.exp (α * (τ : ℂ)) • ![X τ 0, X τ 1 + α * X τ 0]) = 0) :
    X = 0 := funext fun τ ↦ funext fun i ↦ by
  have a := congrFun (congrFun h0 τ) 0; have b := congrFun (congrFun h0 τ) 1
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_eq_zero, Complex.exp_ne_zero, false_or] at a b
  fin_cases i
  · exact a
  · change X τ 1 = 0; linear_combination b - α * a

private theorem liouvilleShift_mul {α μ : ℂ} {T : ℝ} {X : ℝ → Fin 2 → ℂ}
    (hX : ∀ τ, X (τ + T) = μ • X τ) (τ : ℝ) :
    (fun t : ℝ ↦ Complex.exp (α * (t : ℂ)) • ![X t 0, X t 1 + α * X t 0]) (τ + T) =
      (Complex.exp (α * (T : ℂ)) * μ) •
        (Complex.exp (α * (τ : ℂ)) • ![X τ 0, X τ 1 + α * X τ 0]) := by
  ext i; have hT0 := congrFun (hX τ) 0; have hT1 := congrFun (hX τ) 1
  have hexp : Complex.exp (α * ((τ : ℂ) + (T : ℂ))) =
      Complex.exp (α * (T : ℂ)) * Complex.exp (α * (τ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  revert i; refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_add, hT0, hT1, Matrix.cons_val_zero, Matrix.cons_val_one, hexp] <;> ring

/-- Forward vector-level Liouville transformation from `liouvilleJ p` to `pendulumJ p`. -/
theorem hasDerivAt_pendulumJ_of_liouvilleJ (p : InvertedPendulum) {U : ℝ → Fin 2 → ℂ}
    (hU : ∀ τ, HasDerivAt U ((liouvilleJ p τ).map Complex.ofReal *ᵥ U τ) τ) :
    let Y : ℝ → Fin 2 → ℂ := fun τ ↦ Complex.exp (-(p.cBar : ℂ) * (τ : ℂ) / 2) •
      ![U τ 0, U τ 1 - ((p.cBar : ℂ) / 2) * U τ 0]
    ∀ τ, HasDerivAt Y ((pendulumJ p τ).map Complex.ofReal *ᵥ Y τ) τ := by
  intro Y τ
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(p.cBar : ℂ) * (t : ℂ) / 2))
      ((-(p.cBar : ℂ) / 2) * Complex.exp (-(p.cBar : ℂ) * (τ : ℂ) / 2)) τ := by
    simpa only [neg_div, div_mul_eq_mul_div, neg_mul] using
      hasDerivAt_cexp_mul (-(p.cBar : ℂ) / 2) τ
  have hU0 : HasDerivAt (fun t ↦ U t 0) (U τ 1) τ := by
    simpa [Matrix.mulVec, dotProduct, liouvilleJ_apply] using (hasDerivAt_pi.mp (hU τ)) 0
  have hU1 : HasDerivAt (fun t ↦ U t 1)
      (-((1 - (p.cBar : ℂ) ^ 2 / 4 + (p.aBar : ℂ) * (Real.cos (p.omegaBar * τ) : ℂ)) * U τ 0))
      τ := ((hasDerivAt_pi.mp (hU τ)) 1).congr_deriv (by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, liouvilleJ_apply,
      one_ne_zero, ↓reduceIte]; push_cast; ring)
  rw [hasDerivAt_pi]; refine Fin.forall_fin_two.2 ⟨(hexp.mul hU0).congr_deriv (by
    simp only [Y, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, pendulumJ_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero,
      ↓reduceIte, Complex.ofReal_zero, Complex.ofReal_one]; ring),
    (hexp.mul (hU1.sub (hU0.const_mul ((p.cBar : ℂ) / 2)))).congr_deriv (by
      simp only [Y, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, pendulumJ_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero,
        ↓reduceIte, Pi.sub_apply]; push_cast; ring)⟩

/-- Inverse vector-level Liouville transformation from `pendulumJ p` to `liouvilleJ p`. -/
theorem hasDerivAt_liouvilleJ_of_pendulumJ (p : InvertedPendulum) {Y : ℝ → Fin 2 → ℂ}
    (hY : ∀ τ, HasDerivAt Y ((pendulumJ p τ).map Complex.ofReal *ᵥ Y τ) τ) :
    let U : ℝ → Fin 2 → ℂ := fun τ ↦ Complex.exp ((p.cBar : ℂ) * (τ : ℂ) / 2) •
      ![Y τ 0, Y τ 1 + ((p.cBar : ℂ) / 2) * Y τ 0]
    ∀ τ, HasDerivAt U ((liouvilleJ p τ).map Complex.ofReal *ᵥ U τ) τ := by
  intro U τ
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((p.cBar : ℂ) * (t : ℂ) / 2))
      (((p.cBar : ℂ) / 2) * Complex.exp ((p.cBar : ℂ) * (τ : ℂ) / 2)) τ := by
    simpa only [div_mul_eq_mul_div] using hasDerivAt_cexp_mul ((p.cBar : ℂ) / 2) τ
  have hY0 : HasDerivAt (fun t ↦ Y t 0) (Y τ 1) τ := by
    simpa [Matrix.mulVec, dotProduct, pendulumJ_apply] using (hasDerivAt_pi.mp (hY τ)) 0
  have hY1 : HasDerivAt (fun t ↦ Y t 1)
      ((-1 - (p.aBar : ℂ) * (Real.cos (p.omegaBar * τ) : ℂ)) * Y τ 0 - (p.cBar : ℂ) * Y τ 1)
      τ := ((hasDerivAt_pi.mp (hY τ)) 1).congr_deriv (by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, pendulumJ_apply,
      one_ne_zero, ↓reduceIte]; push_cast; ring)
  rw [hasDerivAt_pi]; refine Fin.forall_fin_two.2 ⟨(hexp.mul hY0).congr_deriv (by
    simp only [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, liouvilleJ_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero,
      ↓reduceIte, Complex.ofReal_zero, Complex.ofReal_one]; ring),
    (hexp.mul (hY1.add (hY0.const_mul ((p.cBar : ℂ) / 2)))).congr_deriv (by
      simp only [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, liouvilleJ_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero,
        ↓reduceIte, Pi.add_apply]; push_cast; ring)⟩

/-- **Floquet multiplier shift under the Liouville damping transformation (solution level).**
`μ` is a Floquet multiplier of `pendulumJ p` over `T` iff `exp (C̄ T / 2) * μ` is one of
`liouvilleJ p`. -/
theorem exists_ne_zero_pendulumJ_multiplier_iff (p : InvertedPendulum) (T : ℝ) (μ : ℂ) :
    (∃ Y : ℝ → Fin 2 → ℂ, Y ≠ 0 ∧
        (∀ τ, HasDerivAt Y ((pendulumJ p τ).map Complex.ofReal *ᵥ Y τ) τ) ∧
        ∀ τ, Y (τ + T) = μ • Y τ) ↔
      (∃ U : ℝ → Fin 2 → ℂ, U ≠ 0 ∧
        (∀ τ, HasDerivAt U ((liouvilleJ p τ).map Complex.ofReal *ᵥ U τ) τ) ∧
        ∀ τ, U (τ + T) = (Complex.exp ((p.cBar : ℂ) * (T : ℂ) / 2) * μ) • U τ) := by
  constructor
  · rintro ⟨Y, hY_ne, hY_ode, hY_tw⟩
    let U : ℝ → Fin 2 → ℂ := fun τ ↦ Complex.exp ((p.cBar : ℂ) * (τ : ℂ) / 2) •
      ![Y τ 0, Y τ 1 + ((p.cBar : ℂ) / 2) * Y τ 0]
    refine ⟨U, fun h ↦ hY_ne (liouvilleShift_ne_zero (α := (p.cBar : ℂ) / 2) (by
      simpa only [U, div_mul_eq_mul_div] using h)),
      hasDerivAt_liouvilleJ_of_pendulumJ p hY_ode, fun τ ↦ ?_⟩
    simpa only [U, div_mul_eq_mul_div] using liouvilleShift_mul (α := (p.cBar : ℂ) / 2) hY_tw τ
  · rintro ⟨U, hU_ne, hU_ode, hU_tw⟩
    let Y : ℝ → Fin 2 → ℂ := fun τ ↦ Complex.exp (-(p.cBar : ℂ) * (τ : ℂ) / 2) •
      ![U τ 0, U τ 1 - ((p.cBar : ℂ) / 2) * U τ 0]
    refine ⟨Y, fun h ↦ hU_ne (liouvilleShift_ne_zero (α := -(p.cBar : ℂ) / 2) (by
      simpa only [Y, sub_eq_add_neg, neg_mul, neg_div, div_mul_eq_mul_div] using h)),
      hasDerivAt_pendulumJ_of_liouvilleJ p hU_ode, fun τ ↦ ?_⟩
    have h := liouvilleShift_mul (α := -(p.cBar : ℂ) / 2) hU_tw τ
    simpa only [Y, sub_eq_add_neg, neg_mul, neg_div, div_mul_eq_mul_div, ← mul_assoc,
      ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul] using h

private theorem continuous_map_ofReal {n : Type*} {A : ℝ → Matrix n n ℝ} (hA : Continuous A) :
    Continuous (fun τ ↦ (A τ).map Complex.ofReal) := continuous_matrix fun i j ↦
  Complex.continuous_ofReal.comp ((continuous_apply j).comp ((continuous_apply i).comp hA))

private theorem dysonSeriesLeft_map_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (T : ℝ) :
    (TauCeti.dysonSeriesLeft A T).map Complex.ofReal =
      TauCeti.dysonSeriesLeft (fun τ ↦ (A τ).map Complex.ofReal) T := by
  let L : Matrix n n ℝ →L[ℝ] Matrix n n ℂ :=
    { toFun := fun M ↦ M.map Complex.ofReal, map_add' := fun _ _ ↦ by ext i j; simp
      map_smul' := fun _ _ ↦ by ext i j; simp
      cont := continuous_matrix fun i j ↦
        Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i)) }
  have hX (t : ℝ) : HasDerivAt (fun s ↦ L (TauCeti.dysonSeriesLeft A s))
      ((A t).map Complex.ofReal * L (TauCeti.dysonSeriesLeft A t)) t := by
    refine (L.hasFDerivAt.comp_hasDerivAt t (TauCeti.hasDerivAt_dysonSeriesLeft hA t)).congr_deriv
      (by ext i j; change ((A t * TauCeti.dysonSeriesLeft A t).map Complex.ofReal) i j = _
          simp [L, Matrix.mul_apply])
  have h0 : L (TauCeti.dysonSeriesLeft A 0) = 1 := by
    ext i j; simp [L, Matrix.one_apply]; split_ifs <;> simp
  simpa [L, h0] using (TauCeti.eq_dysonSeriesLeft_mul (continuous_map_ofReal hA) hX T)

private theorem periodic_liouvilleJ_of_pendulumJ (p : InvertedPendulum) {T : ℝ}
    (hper : Function.Periodic (pendulumJ p) T) : Function.Periodic (liouvilleJ p) T := by
  intro τ; have h10 := congrFun (congrFun (hper τ) 1) 0
  simp only [pendulumJ_apply, one_ne_zero, ↓reduceIte] at h10
  ext i j; fin_cases i <;> fin_cases j <;> simp [liouvilleJ_apply, show
    p.aBar * Real.cos (p.omegaBar * (τ + T)) = p.aBar * Real.cos (p.omegaBar * τ) by linarith]

/-- **Floquet multiplier shift on monodromy eigenvectors.** Under `T`-periodicity of
`pendulumJ p`, `μ : ℂ` is an eigenvalue of `pendulumJ p`'s monodromy over `T` iff
`exp (C̄ T / 2) * μ` is an eigenvalue of `liouvilleJ p`'s monodromy over `T`. -/
theorem exists_eigenvector_pendulumJ_iff_liouvilleJ (p : InvertedPendulum) {T : ℝ}
    (hper : Function.Periodic (pendulumJ p) T) (μ : ℂ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        (TauCeti.dysonSeriesLeft (pendulumJ p) T).map Complex.ofReal *ᵥ v = μ • v) ↔
      (∃ w : Fin 2 → ℂ, w ≠ 0 ∧
        (TauCeti.dysonSeriesLeft (liouvilleJ p) T).map Complex.ofReal *ᵥ w =
          (Complex.exp ((p.cBar : ℂ) * (T : ℂ) / 2) * μ) • w) := by
  rw [dysonSeriesLeft_map_ofReal (continuous_pendulumJ p) T,
    dysonSeriesLeft_map_ofReal (continuous_liouvilleJ p) T,
    ← TauCeti.exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff_complex
      (continuous_map_ofReal (continuous_pendulumJ p)) (fun τ ↦ by simp [hper τ]) μ,
    ← TauCeti.exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff_complex
      (continuous_map_ofReal (continuous_liouvilleJ p))
      (fun τ ↦ by simp [periodic_liouvilleJ_of_pendulumJ p hper τ])
      (Complex.exp ((p.cBar : ℂ) * (T : ℂ) / 2) * μ)]
  exact exists_ne_zero_pendulumJ_multiplier_iff p T μ

/-- **Complex conjugation invariance of pendulum Floquet modes.** -/
theorem floquetMode_pendulum_conj_sol (p : InvertedPendulum) (s : ℂ) (r : ℝ → Fin 2 → ℂ)
    (hsol : ∀ τ, HasDerivAt (ODE.floquetMode s r)
      ((pendulumJ p τ).map Complex.ofReal *ᵥ ODE.floquetMode s r τ) τ) :
    ∀ τ, HasDerivAt (ODE.floquetMode (star s) (fun t ↦ star (r t)))
      ((pendulumJ p τ).map Complex.ofReal *ᵥ
        ODE.floquetMode (star s) (fun t ↦ star (r t)) τ) τ := fun τ ↦ by
  have heq : (fun t ↦ star (ODE.floquetMode s r t)) =
      ODE.floquetMode (star s) (fun t ↦ star (r t)) := funext fun t ↦ ODE.floquetMode_conj s r t
  simpa only [heq] using (ODE.hasDerivAt_star_realMatrix (hsol τ)).congr_deriv
    (by rw [ODE.floquetMode_conj s r τ])

/-- **Double-damping erratum witness for the damped Floquet ansatz.** For
`p = paperDampedPendulum 0` (`Ā = 0`, `C̄ = 0.001`), `s = -C̄ / 2 + i √(1 - C̄² / 4)` yields an
exact solution `τ ↦ (exp (s τ)).re`, whereas `s - C̄ / 2` fails `IsNondimPendulumSol p`. -/
theorem source_erratum_damped_ansatz_double_damping :
    let p := paperDampedPendulum 0
    let s : ℂ := -(p.cBar : ℂ) / 2 + Complex.I * (Real.sqrt (1 - p.cBar ^ 2 / 4) : ℂ)
    IsNondimPendulumSol p (fun τ ↦ (Complex.exp (s * (τ : ℂ))).re) ∧
      ¬ IsNondimPendulumSol p
        (fun τ ↦ (Complex.exp ((s - (p.cBar : ℂ) / 2) * (τ : ℂ))).re) := by
  intro p s; have hc_pos : 0 ≤ 1 - p.cBar ^ 2 / 4 := by norm_num [p]
  have hid2 (z : ℂ) (τ : ℝ) : ContDiff ℝ 2 (fun t : ℝ ↦ (Complex.exp (z * (t : ℂ))).re) ∧
      deriv (fun t : ℝ ↦ (Complex.exp (z * (t : ℂ))).re) τ = (z * Complex.exp (z * (τ : ℂ))).re ∧
      iteratedDeriv 2 (fun t : ℝ ↦ (Complex.exp (z * (t : ℂ))).re) τ =
        (z ^ 2 * Complex.exp (z * (τ : ℂ))).re := by
    have hd1 (t : ℝ) : HasDerivAt (fun x : ℝ ↦ (Complex.exp (z * (x : ℂ))).re)
        ((z * Complex.exp (z * (t : ℂ))).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_cexp_mul z t)
    refine ⟨Complex.reCLM.contDiff.comp (Complex.contDiff_exp.comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff)), (hd1 τ).deriv, ?_⟩
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun t : ℝ ↦ (Complex.exp (z * (t : ℂ))).re) =
        fun t : ℝ ↦ (z * Complex.exp (z * (t : ℂ))).re from funext fun t ↦ (hd1 t).deriv]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (((hasDerivAt_const τ z).mul
      (hasDerivAt_cexp_mul z τ)).congr_deriv (by ring))).deriv
  refine ⟨⟨(hid2 s 0).1, fun τ ↦ ?_⟩, fun ⟨_, heq⟩ ↦ ?_⟩
  · have hq : s ^ 2 + (p.cBar : ℂ) * s + 1 = 0 := by
      have hsq : (Real.sqrt (1 - p.cBar ^ 2 / 4) : ℂ) ^ 2 = (1 - p.cBar ^ 2 / 4 : ℂ) := by
        exact_mod_cast Real.sq_sqrt hc_pos
      rw [show s ^ 2 + (p.cBar : ℂ) * s + 1 =
        (Complex.I * (Real.sqrt (1 - p.cBar ^ 2 / 4) : ℂ)) ^ 2 +
        (1 - (p.cBar : ℂ) ^ 2 / 4) by dsimp [s]; ring, mul_pow, Complex.I_sq, hsq]; ring
    rw [(hid2 s τ).2.1, (hid2 s τ).2.2, paperDampedPendulum_aBar, zero_mul, add_zero, one_mul,
      show (s ^ 2 * Complex.exp (s * (τ : ℂ))).re +
          p.cBar * (s * Complex.exp (s * (τ : ℂ))).re + (Complex.exp (s * (τ : ℂ))).re =
          ((s ^ 2 + (p.cBar : ℂ) * s + 1) * Complex.exp (s * (τ : ℂ))).re by
        simp only [add_mul, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero, one_mul]; ring,
      hq, zero_mul, Complex.zero_re]
  · have h0 := heq 0; let z : ℂ := s - (p.cBar : ℂ) / 2
    rw [(hid2 z 0).2.1, (hid2 z 0).2.2, paperDampedPendulum_aBar, zero_mul, add_zero, one_mul] at h0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.one_re] at h0
    have hz_re : z.re = -p.cBar := by simp only [z, s]; norm_num; ring
    have hz_im : z.im = Real.sqrt (1 - p.cBar ^ 2 / 4) := by simp [z, s]
    rw [show (z ^ 2).re = p.cBar ^ 2 - (1 - p.cBar ^ 2 / 4) by
      rw [sq, Complex.mul_re, hz_re, hz_im, ← sq, ← sq, Real.sq_sqrt hc_pos]; ring, hz_re] at h0
    norm_num [p] at h0

/-- **Conjugate-exponent erratum for the damped Floquet ansatz.** `-s - C̄ / 2 ≠ star s` when
`s.re ≠ -C̄ / 4`. -/
theorem source_erratum_damped_ansatz_conj_ne (cBar : ℝ) (s : ℂ) (hs : s.re ≠ -cBar / 4) :
    -s - (cBar : ℂ) / 2 ≠ star s := fun h ↦ hs (by
  have hre := congrArg Complex.re h; simp only [Complex.sub_re, Complex.neg_re,
    Complex.div_ofNat_re, Complex.ofReal_re, Complex.star_def, Complex.conj_re] at hre; linarith)

/-- **Conjugate-exponent erratum for the shifted undamped Floquet ansatz.**
`-s - C̄ / 2 ≠ star (s - C̄ / 2)` when `s.re ≠ 0`. -/
theorem source_erratum_damped_ansatz_undamped_conj_ne (cBar : ℝ) (s : ℂ) (hs : s.re ≠ 0) :
    -s - (cBar : ℂ) / 2 ≠ star (s - (cBar : ℂ) / 2) := fun h ↦ hs (by
  have hre := congrArg Complex.re h; simp only [Complex.sub_re, Complex.neg_re,
    Complex.div_ofNat_re, Complex.ofReal_re, Complex.star_def, Complex.conj_re] at hre; linarith)

/-! ### 2. Underdamped Non-Lock-In Decay and Instability Lock-In -/

private theorem continuous_of_hasDerivAt_floquetMode {p : InvertedPendulum} {s : ℂ}
    {r : ℝ → Fin 2 → ℂ}
    (hode : ∀ τ, HasDerivAt (ODE.floquetMode s r)
      ((pendulumJ p τ).map Complex.ofReal *ᵥ ODE.floquetMode s r τ) τ) :
    Continuous r := by
  have hfl : Continuous (ODE.floquetMode s r) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hode τ).continuousAt
  have hr_eq : r = fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) • ODE.floquetMode s r τ := by
    ext τ i
    simp only [ODE.floquetMode_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    rw [show -s * (τ : ℂ) + s * (τ : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
  exact hr_eq ▸ (Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).smul hfl

private theorem pendulum_dysonSeriesLeft_det (p : InvertedPendulum) (T : ℝ) :
    (TauCeti.dysonSeriesLeft (pendulumJ p) T).det = Real.exp (-p.cBar * T) := by
  rw [TauCeti.det_dysonSeriesLeft_matrix (continuous_pendulumJ p)]
  simp_rw [trace_pendulumJ]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

private theorem complex_exp_mul_drivingPeriod_im_eq_zero_iff (p : InvertedPendulum)
    (hω : 0 < p.omegaBar) (s : ℂ) :
    (Complex.exp (s * (p.drivingPeriod : ℂ))).im = 0 ↔
      ∃ k : ℤ, s.im / p.omegaBar = (k : ℝ) / 2 := by
  rw [Complex.exp_im, mul_eq_zero, or_iff_right (Real.exp_ne_zero _),
    show (s * (p.drivingPeriod : ℂ)).im = s.im * (2 * Real.pi / p.omegaBar) by
      simp [InvertedPendulum.drivingPeriod_def],
    Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hmul : (k : ℝ) * Real.pi = (s.im / p.omegaBar * 2) * Real.pi := by
      rw [hk]; field_simp [hω.ne']
    have h2 := mul_right_cancel₀ Real.pi_ne_zero hmul
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2 : (k : ℝ) = s.im / p.omegaBar * 2 := by linarith
    rw [h2]
    field_simp [hω.ne']

private theorem real_fin_two_eigenvalue_norm_sq_eq_det {M : Matrix (Fin 2) (Fin 2) ℝ}
    {μ : ℂ} {v : Fin 2 → ℂ} (hv : v ≠ 0) (heig : M.map Complex.ofReal *ᵥ v = μ • v)
    (him : μ.im ≠ 0) :
    μ.re ^ 2 + μ.im ^ 2 = M.det := by
  let Mℂ : Matrix (Fin 2) (Fin 2) ℂ := M.map Complex.ofReal
  have hdet0 : ((1 : ℂ) • Mℂ - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    rw [one_smul]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]
  rw [TauCeti.Matrix.det_smul_sub_smul_one_fin_two, one_pow, mul_one, one_mul] at hdet0
  have hdet_eq : Mℂ.det = (M.det : ℂ) := by
    simp [Mℂ, Matrix.det_fin_two]
  have htr_eq : Mℂ.trace = (M.trace : ℂ) := by
    simp [Mℂ, Matrix.trace_fin_two]
  rw [hdet_eq, htr_eq] at hdet0
  have hre := congrArg Complex.re hdet0
  have him0 := congrArg Complex.im hdet0
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re, Complex.add_im, Complex.sub_im,
    Complex.mul_im, add_zero, Complex.zero_im, sq] at hre him0
  have htr : M.trace = 2 * μ.re := by
    have hfac : (2 * μ.re - M.trace) * μ.im = 0 := by linarith
    linarith [(mul_eq_zero.mp hfac).resolve_right him]
  rw [htr] at hre
  linarith

/-- **Non-lock-in damping rate for the inverted pendulum.** Whenever a nontrivial
`p.drivingPeriod`-periodic Floquet mode `(s, r)` of `pendulumJ p` (`0 < p.omegaBar`) satisfies
`s.im / p.omegaBar ∉ (1 / 2) • ℤ`, its monodromy multiplier is non-real, so real `2 × 2`
conjugate pairing and Liouville's determinant force `s.re = -p.cBar / 2`. -/
theorem floquetMode_pendulum_re_eq_neg_cBar_div_two (p : InvertedPendulum)
    (hω : 0 < p.omegaBar) {s : ℂ} {r : ℝ → Fin 2 → ℂ} (hr_ne : r ≠ 0)
    (hper : Function.Periodic r p.drivingPeriod)
    (hode : ∀ τ, HasDerivAt (ODE.floquetMode s r)
      ((pendulumJ p τ).map Complex.ofReal *ᵥ ODE.floquetMode s r τ) τ)
    (hnl : ∀ k : ℤ, s.im / p.omegaBar ≠ (k : ℝ) / 2) :
    s.re = -p.cBar / 2 := by
  have hT : 0 < p.drivingPeriod := by
    rw [InvertedPendulum.drivingPeriod_def]; exact div_pos Real.two_pi_pos hω
  have him : (Complex.exp (s * (p.drivingPeriod : ℂ))).im ≠ 0 :=
    mt (complex_exp_mul_drivingPeriod_im_eq_zero_iff p hω s).mp (by push Not; exact hnl)
  have hperC : Function.Periodic (fun τ ↦ (pendulumJ p τ).map Complex.ofReal) p.drivingPeriod :=
    fun τ ↦ by simp [periodic_pendulumJ p hω.ne' τ]
  obtain ⟨v, hv_ne, hv_eig⟩ :=
    (ODE.exists_floquetMode_iff_eigenvalue_dysonSeriesLeft
      (continuous_map_ofReal (continuous_pendulumJ p)) hperC s).mp ⟨r, hr_ne, hper, hode⟩
  rw [← dysonSeriesLeft_map_ofReal (continuous_pendulumJ p) p.drivingPeriod] at hv_eig
  have hnorm_sq := real_fin_two_eigenvalue_norm_sq_eq_det hv_ne hv_eig him
  rw [pendulum_dysonSeriesLeft_det p p.drivingPeriod] at hnorm_sq
  have hnsq_eq : (Complex.exp (s * (p.drivingPeriod : ℂ))).re ^ 2 +
      (Complex.exp (s * (p.drivingPeriod : ℂ))).im ^ 2 =
      Real.exp (2 * s.re * p.drivingPeriod) := by
    have h1 : (Complex.exp (s * (p.drivingPeriod : ℂ))).re ^ 2 +
        (Complex.exp (s * (p.drivingPeriod : ℂ))).im ^ 2 =
        ‖Complex.exp (s * (p.drivingPeriod : ℂ))‖ ^ 2 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    have h2 : ‖Complex.exp (s * (p.drivingPeriod : ℂ))‖ =
        Real.exp (s.re * p.drivingPeriod) := by
      rw [Complex.norm_exp]; simp
    have h3 : Real.exp (s.re * p.drivingPeriod) ^ 2 = Real.exp (2 * s.re * p.drivingPeriod) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [h1, h2, h3]
  have hexp_eq : Real.exp (2 * s.re * p.drivingPeriod) = Real.exp (-p.cBar * p.drivingPeriod) :=
    hnsq_eq.symm.trans hnorm_sq
  have hlin := mul_right_cancel₀ hT.ne' (Real.exp_injective hexp_eq)
  linarith

/-- Specialization of `floquetMode_pendulum_re_eq_neg_cBar_div_two` to the open Brillouin-interior
non-lock-in strip `s.im / p.omegaBar ∈ (0, 1 / 2)` (`mainPRL.tex` l. 672). -/
theorem floquetMode_pendulum_re_eq_neg_cBar_div_two_of_Ioo (p : InvertedPendulum)
    (hω : 0 < p.omegaBar) {s : ℂ} {r : ℝ → Fin 2 → ℂ} (hr_ne : r ≠ 0)
    (hper : Function.Periodic r p.drivingPeriod)
    (hode : ∀ τ, HasDerivAt (ODE.floquetMode s r)
      ((pendulumJ p τ).map Complex.ofReal *ᵥ ODE.floquetMode s r τ) τ)
    (hIoo : s.im / p.omegaBar ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    s.re = -p.cBar / 2 := by
  refine floquetMode_pendulum_re_eq_neg_cBar_div_two p hω hr_ne hper hode fun k hk ↦ ?_
  rw [hk] at hIoo
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (by linarith [hIoo.1] : (0 : ℝ) < k)
  have hk1 : k < 1 := by exact_mod_cast (by linarith [hIoo.2] : (k : ℝ) < 1)
  omega

/-- **Underdamped decay of non-lock-in Floquet modes under positive damping.** For `0 < p.cBar`
and `0 < p.omegaBar`, every nontrivial `p.drivingPeriod`-periodic Floquet mode outside the
half-integer lock-in lines has `s.re = -p.cBar / 2 < 0`, decays exponentially at rate `-p.cBar / 2`,
and tends to `0` as `τ → +∞`. -/
theorem floquetMode_pendulum_decay_of_nonLockIn (p : InvertedPendulum)
    (hω : 0 < p.omegaBar) (hc : 0 < p.cBar) {s : ℂ} {r : ℝ → Fin 2 → ℂ} (hr_ne : r ≠ 0)
    (hper : Function.Periodic r p.drivingPeriod)
    (hode : ∀ τ, HasDerivAt (ODE.floquetMode s r)
      ((pendulumJ p τ).map Complex.ofReal *ᵥ ODE.floquetMode s r τ) τ)
    (hnl : ∀ k : ℤ, s.im / p.omegaBar ≠ (k : ℝ) / 2) :
    s.re = -p.cBar / 2 ∧
      (∃ C ≥ 0, (∀ τ ≥ 0, ‖ODE.floquetMode s r τ‖ ≤ C * Real.exp ((-p.cBar / 2) * τ)) ∧
        Filter.Tendsto (ODE.floquetMode s r) Filter.atTop (𝓝 0)) := by
  have hT : 0 < p.drivingPeriod := by
    rw [InvertedPendulum.drivingPeriod_def]; exact div_pos Real.two_pi_pos hω
  have hre := floquetMode_pendulum_re_eq_neg_cBar_div_two p hω hr_ne hper hode hnl
  have hdec := ODE.exists_exp_decay_of_floquetMode_re_neg hT (show s.re < 0 by linarith)
    (continuous_of_hasDerivAt_floquetMode hode) hper
  simpa [hre] using And.intro hre hdec

/-- Open Brillouin-interior specialization `s.im / p.omegaBar ∈ (0, 1 / 2)` of
`floquetMode_pendulum_decay_of_nonLockIn`. -/
theorem floquetMode_pendulum_decay_of_Ioo (p : InvertedPendulum)
    (hω : 0 < p.omegaBar) (hc : 0 < p.cBar) {s : ℂ} {r : ℝ → Fin 2 → ℂ} (hr_ne : r ≠ 0)
    (hper : Function.Periodic r p.drivingPeriod)
    (hode : ∀ τ, HasDerivAt (ODE.floquetMode s r)
      ((pendulumJ p τ).map Complex.ofReal *ᵥ ODE.floquetMode s r τ) τ)
    (hIoo : s.im / p.omegaBar ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    s.re = -p.cBar / 2 ∧
      (∃ C ≥ 0, (∀ τ ≥ 0, ‖ODE.floquetMode s r τ‖ ≤ C * Real.exp ((-p.cBar / 2) * τ)) ∧
        Filter.Tendsto (ODE.floquetMode s r) Filter.atTop (𝓝 0)) :=
  floquetMode_pendulum_decay_of_nonLockIn p hω hc hr_ne hper hode fun k hk ↦ by
    rw [hk] at hIoo
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (by linarith [hIoo.1] : (0 : ℝ) < k)
    have hk1 : k < 1 := by exact_mod_cast (by linarith [hIoo.2] : (k : ℝ) < 1)
    omega

/-- **Lock-in necessity whenever `Re(s) ≠ -C̄ / 2`.** Any nontrivial `p.drivingPeriod`-periodic
Floquet mode of `pendulumJ p` (`0 < p.omegaBar`) with `s.re ≠ -p.cBar / 2` must have
`s.im / p.omegaBar = k / 2` for some `k : ℤ`. -/
theorem floquetMode_pendulum_im_div_half_int_of_re_ne (p : InvertedPendulum)
    (hω : 0 < p.omegaBar) {s : ℂ} {r : ℝ → Fin 2 → ℂ} (hr_ne : r ≠ 0)
    (hper : Function.Periodic r p.drivingPeriod)
    (hode : ∀ τ, HasDerivAt (ODE.floquetMode s r)
      ((pendulumJ p τ).map Complex.ofReal *ᵥ ODE.floquetMode s r τ) τ)
    (hre : s.re ≠ -p.cBar / 2) :
    ∃ k : ℤ, s.im / p.omegaBar = (k : ℝ) / 2 := by
  by_contra hnl
  push Not at hnl
  exact hre (floquetMode_pendulum_re_eq_neg_cBar_div_two p hω hr_ne hper hode hnl)

/-- **Instability forces frequency lock-in (`mainPRL.tex` l. 660).** For any `p : InvertedPendulum`
with `0 < p.omegaBar` and `0 ≤ p.cBar`, every unstable Floquet mode (`0 < s.re`) satisfies
`s.im / p.omegaBar ∈ (1 / 2) • ℤ`; its first-Brillouin-zone representative `(s₀, r₀)` locks to
`|s₀.im| / p.omegaBar ∈ {0, 1 / 2}`, and conjugation yields an equivalent-growth mode `(s₁, r₁)`
with `s₁.re = s.re` and `s₁.im / p.omegaBar ∈ {0, 1 / 2}`. -/
theorem floquetMode_pendulum_lockIn_of_re_pos (p : InvertedPendulum)
    (hω : 0 < p.omegaBar) (hc : 0 ≤ p.cBar) {s : ℂ} {r : ℝ → Fin 2 → ℂ} (hr_ne : r ≠ 0)
    (hper : Function.Periodic r p.drivingPeriod)
    (hode : ∀ τ, HasDerivAt (ODE.floquetMode s r)
      ((pendulumJ p τ).map Complex.ofReal *ᵥ ODE.floquetMode s r τ) τ)
    (hs : 0 < s.re) :
    (∃ k : ℤ, s.im / p.omegaBar = (k : ℝ) / 2) ∧
      (∃ (s₀ : ℂ) (r₀ : ℝ → Fin 2 → ℂ),
        s₀.re = s.re ∧ s₀.im ∈ Set.Ico (-p.omegaBar / 2) (p.omegaBar / 2) ∧
        (|s₀.im| / p.omegaBar = 0 ∨ |s₀.im| / p.omegaBar = 1 / 2) ∧
        Continuous r₀ ∧ Function.Periodic r₀ p.drivingPeriod ∧ r₀ ≠ 0 ∧
        ODE.floquetMode s₀ r₀ = ODE.floquetMode s r) ∧
      (∃ (s₁ : ℂ) (r₁ : ℝ → Fin 2 → ℂ),
        s₁.re = s.re ∧ (s₁.im / p.omegaBar = 0 ∨ s₁.im / p.omegaBar = 1 / 2) ∧
        Continuous r₁ ∧ Function.Periodic r₁ p.drivingPeriod ∧ r₁ ≠ 0 ∧
        ∀ τ, HasDerivAt (ODE.floquetMode s₁ r₁)
          ((pendulumJ p τ).map Complex.ofReal *ᵥ ODE.floquetMode s₁ r₁ τ) τ) := by
  have hT : 0 < p.drivingPeriod := by
    rw [InvertedPendulum.drivingPeriod_def]; exact div_pos Real.two_pi_pos hω
  have hΩ_eq : p.omegaBar = 2 * Real.pi / p.drivingPeriod := by
    rw [InvertedPendulum.drivingPeriod_def]; field_simp [hω.ne']
  have hre : s.re ≠ -p.cBar / 2 := by linarith
  have hk := floquetMode_pendulum_im_div_half_int_of_re_ne p hω hr_ne hper hode hre
  obtain ⟨s₀, r₀, hs₀_re, hs₀_im, hr₀_cont, hr₀_per, hr₀_eq⟩ :=
    ODE.exists_floquetMode_firstBrillouin hT hΩ_eq s
      (continuous_of_hasDerivAt_floquetMode hode) hper
  have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ hr_ne (funext fun τ ↦ funext fun i ↦ by
    have hfl := congrFun (congrFun hr₀_eq τ) i
    simp only [h0, ODE.floquetMode_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
      mul_zero] at hfl
    exact (mul_eq_zero.mp hfl.symm).resolve_left (Complex.exp_ne_zero _))
  have hode₀ : ∀ τ, HasDerivAt (ODE.floquetMode s₀ r₀)
      ((pendulumJ p τ).map Complex.ofReal *ᵥ ODE.floquetMode s₀ r₀ τ) τ := by
    rw [hr₀_eq]; exact hode
  obtain ⟨k₀, hk₀⟩ := floquetMode_pendulum_im_div_half_int_of_re_ne p hω hr₀_ne hr₀_per hode₀
    (by linarith)
  have hk₀_lo : (-1 : ℤ) ≤ k₀ := by
    have h1 : -p.omegaBar / 2 ≤ s₀.im := hs₀_im.1
    have h2 : (-1 : ℝ) / 2 ≤ s₀.im / p.omegaBar := (le_div_iff₀ hω).mpr (by linarith)
    rw [hk₀] at h2
    exact_mod_cast (by linarith : (-1 : ℝ) ≤ k₀)
  have hk₀_hi : k₀ < 1 := by
    have h1 : s₀.im < p.omegaBar / 2 := hs₀_im.2
    have h2 : s₀.im / p.omegaBar < 1 / 2 := (div_lt_iff₀ hω).mpr (by linarith)
    rw [hk₀] at h2
    exact_mod_cast (by linarith : (k₀ : ℝ) < 1)
  have hk₀_cases : k₀ = 0 ∨ k₀ = -1 := by omega
  have habs : |s₀.im| / p.omegaBar = 0 ∨ |s₀.im| / p.omegaBar = 1 / 2 := by
    rcases hk₀_cases with rfl | rfl
    · left
      have hs0 : s₀.im = 0 := by rw [div_eq_iff hω.ne'] at hk₀; simpa using hk₀
      simp [hs0]
    · right
      have hs0 : s₀.im = -p.omegaBar / 2 := by rw [div_eq_iff hω.ne'] at hk₀; linarith
      rw [hs0, abs_of_nonpos (by linarith), neg_div]
      field_simp [hω.ne']
  refine ⟨hk, ⟨s₀, r₀, hs₀_re, hs₀_im, habs, hr₀_cont, hr₀_per, hr₀_ne, hr₀_eq⟩, ?_⟩
  rcases hk₀_cases with rfl | rfl
  · refine ⟨s₀, r₀, hs₀_re, Or.inl (by simpa using hk₀), hr₀_cont, hr₀_per, hr₀_ne, hode₀⟩
  · refine ⟨star s₀, fun t ↦ star (r₀ t), by simpa using hs₀_re, Or.inr ?_,
      continuous_star.comp hr₀_cont, fun t ↦ congrArg star (hr₀_per t), ?_,
      floquetMode_pendulum_conj_sol p s₀ r₀ hode₀⟩
    · have hs0 : s₀.im = -p.omegaBar / 2 := by rw [div_eq_iff hω.ne'] at hk₀; linarith
      simp only [Complex.star_def, Complex.conj_im, hs0]
      field_simp [hω.ne']
    · intro h0
      exact hr₀_ne (funext fun t ↦ by simpa using congrArg star (congrFun h0 t))

/-- **Intended-domain non-vacuity witness for underdamped non-lock-in decay.** For
`p = paperDampedPendulum 0` (`Ā = 0`, `C̄ = 0.001`, `Ω̄ = 2`), the underdamped Floquet mode
`s = -C̄ / 2 + i √(1 - C̄² / 4)` with constant factor `r _ = ![1, s]` lies in the open interior
`(0, 1 / 2)`, satisfies `s.re = -C̄ / 2 < 0`, solves `IsNondimPendulumSol p`, and decays to `0`. -/
theorem paperDampedPendulum_underdamped_witness :
    let p := paperDampedPendulum 0
    let s : ℂ := -(p.cBar : ℂ) / 2 + Complex.I * (Real.sqrt (1 - p.cBar ^ 2 / 4) : ℂ)
    let r : ℝ → Fin 2 → ℂ := fun _ ↦ ![1, s]
    p.IsPhysical ∧ 0 < p.cBar ∧ s.im / p.omegaBar ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      s.re = -p.cBar / 2 ∧ s.re < 0 ∧
      Continuous r ∧ Function.Periodic r p.drivingPeriod ∧ r ≠ 0 ∧
      (∀ τ, HasDerivAt (ODE.floquetMode s r)
        ((pendulumJ p τ).map Complex.ofReal *ᵥ ODE.floquetMode s r τ) τ) ∧
      IsNondimPendulumSol p (fun τ ↦ (ODE.floquetMode s r τ 0).re) ∧
      Filter.Tendsto (ODE.floquetMode s r) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun τ ↦ (ODE.floquetMode s r τ 0).re) Filter.atTop (𝓝 0) := by
  intro p s r
  have hc_pos : 0 < 1 - p.cBar ^ 2 / 4 := by norm_num [p]
  have hc_lt_one : 1 - p.cBar ^ 2 / 4 < 1 := by norm_num [p]
  have hsqrt_pos : 0 < Real.sqrt (1 - p.cBar ^ 2 / 4) := Real.sqrt_pos.mpr hc_pos
  have hsqrt_lt : Real.sqrt (1 - p.cBar ^ 2 / 4) < 1 := by
    simpa using Real.sqrt_lt_sqrt hc_pos.le hc_lt_one
  have hs_im : s.im = Real.sqrt (1 - p.cBar ^ 2 / 4) := by simp [s]
  have hIoo : s.im / p.omegaBar ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    rw [hs_im, paperDampedPendulum_omegaBar]
    exact ⟨by linarith, by linarith⟩
  have hr_cont : Continuous r := continuous_const
  have hr_per : Function.Periodic r p.drivingPeriod := fun _ ↦ rfl
  have hr_ne : r ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp [r] at h0
  have hq : s ^ 2 + (p.cBar : ℂ) * s + 1 = 0 := by
    have hsq : (Real.sqrt (1 - p.cBar ^ 2 / 4) : ℂ) ^ 2 = (1 - p.cBar ^ 2 / 4 : ℂ) := by
      exact_mod_cast Real.sq_sqrt hc_pos.le
    rw [show s ^ 2 + (p.cBar : ℂ) * s + 1 =
      (Complex.I * (Real.sqrt (1 - p.cBar ^ 2 / 4) : ℂ)) ^ 2 + (1 - (p.cBar : ℂ) ^ 2 / 4) by
        dsimp [s]; ring, mul_pow, Complex.I_sq, hsq]
    ring
  have hode : ∀ τ, HasDerivAt (ODE.floquetMode s r)
      ((pendulumJ p τ).map Complex.ofReal *ᵥ ODE.floquetMode s r τ) τ := fun τ ↦ by
    have hr0 : HasDerivAt r 0 τ := hasDerivAt_const τ ![1, s]
    refine (ODE.hasDerivAt_floquetMode s hr0).congr_deriv ?_
    rw [ODE.floquetMode_apply]
    ext i
    fin_cases i
    · simp [r, Matrix.mulVec, dotProduct, pendulumJ_apply]
    · have ha0 : p.aBar = 0 := by dsimp [p]; exact paperDampedPendulum_aBar 0
      simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, add_zero, r,
        Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply, pendulumJ_apply, one_ne_zero, ↓reduceIte, ha0, Complex.ofReal_neg]
      simp only [zero_mul, sub_zero, Complex.ofReal_neg, Complex.ofReal_one]
      linear_combination Complex.exp (s * (τ : ℂ)) * hq
  have hdec := floquetMode_pendulum_decay_of_Ioo p
    (by simp [p]) (by simp [p]) hr_ne hr_per hode hIoo
  obtain ⟨hdec_re, _, _, _, hdec_tend⟩ := hdec
  have hsol : IsNondimPendulumSol p (fun τ ↦ (ODE.floquetMode s r τ 0).re) := by
    have hre : (fun τ : ℝ ↦ (ODE.floquetMode s r τ 0).re) =
        fun τ : ℝ ↦ (Complex.exp (s * (τ : ℂ))).re := funext fun τ ↦ by simp [r]
    rw [hre]
    exact source_erratum_damped_ansatz_double_damping.1
  have htend0 : Filter.Tendsto (fun τ ↦ (ODE.floquetMode s r τ 0).re) Filter.atTop (𝓝 0) :=
    ((show Continuous fun v : Fin 2 → ℂ ↦ (v 0).re from
      Complex.continuous_re.comp (continuous_apply 0)).tendsto' 0 0 (by simp)).comp hdec_tend
  exact ⟨isPhysical_paperDampedPendulum 0, by simp [p], hIoo, hdec_re,
    by rw [hdec_re]; norm_num [p], hr_cont, hr_per, hr_ne, hode, hsol, hdec_tend, htend0⟩

/-! ### 3. Rigorous Lock-In Counterexample (`C̄ = 1/80`, `Ā = 1/20`, `Ω̄ = 2`) -/

private noncomputable def counterCoeff (τ : ℝ) : ℝ :=
  1 - 1 / 25600 + (1 / 20 : ℝ) * Real.cos (2 * τ)
private noncomputable def counterForce (u : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (1 / 25600 - (1 / 20 : ℝ) * Real.cos (2 * τ)) * u τ

/-- Fundamental vector trajectory of the Liouville-transformed `lockInCounterexamplePendulum`. -/
@[expose]
noncomputable def liouvilleFundVec (τ : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  TauCeti.dysonSeriesLeft (liouvilleJ lockInCounterexamplePendulum) τ *ᵥ v
/-- Unfolded propagator formula for `liouvilleFundVec`. -/
theorem liouvilleFundVec_def (τ : ℝ) (v : Fin 2 → ℝ) : liouvilleFundVec τ v =
    TauCeti.dysonSeriesLeft (liouvilleJ lockInCounterexamplePendulum) τ *ᵥ v := rfl
/-- First fundamental scalar solution `u₁` (`u₁(0) = 1`, `u₁'(0) = 0`) for the counterexample. -/
noncomputable def liouvilleU1 (τ : ℝ) : ℝ := liouvilleFundVec τ ![1, 0] 0
/-- First derivative `u₁'` of `liouvilleU1`. -/
noncomputable def liouvilleU1Deriv (τ : ℝ) : ℝ := liouvilleFundVec τ ![1, 0] 1
/-- Second fundamental scalar solution `u₂` (`u₂(0) = 0`, `u₂'(0) = 1`) for the counterexample. -/
noncomputable def liouvilleU2 (τ : ℝ) : ℝ := liouvilleFundVec τ ![0, 1] 0
/-- First derivative `u₂'` of `liouvilleU2`. -/
noncomputable def liouvilleU2Deriv (τ : ℝ) : ℝ := liouvilleFundVec τ ![0, 1] 1

private theorem hasDerivAt_liouvilleFundVec_pos (v : Fin 2 → ℝ) (τ : ℝ) :
    HasDerivAt (fun t ↦ liouvilleFundVec t v 0) (liouvilleFundVec τ v 1) τ := by
  simpa [liouvilleFundVec, Matrix.mulVec, dotProduct, liouvilleJ_apply] using
    (hasDerivAt_pi.mp (TauCeti.hasDerivAt_dysonSeriesLeft_mulVec
      (continuous_liouvilleJ lockInCounterexamplePendulum) v τ)) 0
private theorem hasDerivAt_liouvilleFundVec_vel (v : Fin 2 → ℝ) (τ : ℝ) :
    HasDerivAt (fun t ↦ liouvilleFundVec t v 1) (-counterCoeff τ * liouvilleFundVec τ v 0) τ := by
  refine ((hasDerivAt_pi.mp (TauCeti.hasDerivAt_dysonSeriesLeft_mulVec
    (continuous_liouvilleJ lockInCounterexamplePendulum) v τ)) 1).congr_deriv ?_
  simp only [liouvilleFundVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, liouvilleJ_apply,
    one_ne_zero, ↓reduceIte, neg_mul]
  rw [lockInCounterexamplePendulum_cBar, lockInCounterexamplePendulum_aBar,
    lockInCounterexamplePendulum_omegaBar]; simp only [counterCoeff]; ring
private theorem liouvilleU1_zero : liouvilleU1 0 = 1 := by simp [liouvilleU1, liouvilleFundVec]
private theorem liouvilleU1Deriv_zero : liouvilleU1Deriv 0 = 0 := by
  simp [liouvilleU1Deriv, liouvilleFundVec]
private theorem liouvilleU2_zero : liouvilleU2 0 = 0 := by simp [liouvilleU2, liouvilleFundVec]
private theorem liouvilleU2Deriv_zero : liouvilleU2Deriv 0 = 1 := by
  simp [liouvilleU2Deriv, liouvilleFundVec]
private theorem hasDerivAt_liouvilleU1 (τ : ℝ) : HasDerivAt liouvilleU1 (liouvilleU1Deriv τ) τ :=
  hasDerivAt_liouvilleFundVec_pos ![1, 0] τ
private theorem hasDerivAt_liouvilleU1Deriv (τ : ℝ) :
    HasDerivAt liouvilleU1Deriv (-counterCoeff τ * liouvilleU1 τ) τ :=
  hasDerivAt_liouvilleFundVec_vel ![1, 0] τ
private theorem hasDerivAt_liouvilleU2 (τ : ℝ) : HasDerivAt liouvilleU2 (liouvilleU2Deriv τ) τ :=
  hasDerivAt_liouvilleFundVec_pos ![0, 1] τ
private theorem hasDerivAt_liouvilleU2Deriv (τ : ℝ) :
    HasDerivAt liouvilleU2Deriv (-counterCoeff τ * liouvilleU2 τ) τ :=
  hasDerivAt_liouvilleFundVec_vel ![0, 1] τ

/-- **Time-reversal Wronskian symmetry** for `lockInCounterexamplePendulum`: `u₁(π) = u₂'(π)`. -/
theorem liouvilleU1_pi_eq_u2Deriv_pi : liouvilleU1 Real.pi = liouvilleU2Deriv Real.pi := by
  have hw (t : ℝ) : HasDerivAt (fun r ↦ liouvilleU1 (Real.pi - r))
      (-liouvilleU1Deriv (Real.pi - t)) t := by
    simpa [Function.comp_def] using
      (hasDerivAt_liouvilleU1 (Real.pi - t)).comp t ((hasDerivAt_id t).const_sub Real.pi)
  have hw' (t : ℝ) : HasDerivAt (fun r ↦ -liouvilleU1Deriv (Real.pi - r))
      (-counterCoeff t * liouvilleU1 (Real.pi - t)) t := by
    refine (((hasDerivAt_liouvilleU1Deriv (Real.pi - t)).comp t
      ((hasDerivAt_id t).const_sub Real.pi)).neg).congr_deriv ?_
    have hcos : Real.cos (2 * (Real.pi - t)) = Real.cos (2 * t) := by
      rw [show 2 * (Real.pi - t) = 2 * Real.pi - 2 * t by ring, Real.cos_two_pi_sub]
    simp only [counterCoeff, hcos]; ring
  have hwr := TauCeti.wronskian_eq_of_hasDerivAt hw hw'
    hasDerivAt_liouvilleU2 hasDerivAt_liouvilleU2Deriv Real.pi 0
  simp only [sub_self, sub_zero, liouvilleU1_zero, liouvilleU1Deriv_zero,
    liouvilleU2_zero, liouvilleU2Deriv_zero] at hwr; linarith

/-- **Unit Wronskian identity at `π`**: `u₁(π) u₂'(π) - u₁'(π) u₂(π) = 1`. -/
theorem liouville_wronskian_pi : liouvilleU1 Real.pi * liouvilleU2Deriv Real.pi -
    liouvilleU1Deriv Real.pi * liouvilleU2 Real.pi = 1 := by
  linarith [TauCeti.wronskian_eq_one_of_hasDerivAt hasDerivAt_liouvilleU2
    hasDerivAt_liouvilleU2Deriv hasDerivAt_liouvilleU1 hasDerivAt_liouvilleU1Deriv
    liouvilleU2_zero liouvilleU2Deriv_zero liouvilleU1_zero Real.pi]

/-- **Time-reversed quadratic Wronskian identity**: `u₁(π)² = 1 + u₁'(π) u₂(π)`. -/
theorem liouvilleU1_pi_sq :
    liouvilleU1 Real.pi ^ 2 = 1 + liouvilleU1Deriv Real.pi * liouvilleU2 Real.pi := by
  have h := liouville_wronskian_pi; rw [← liouvilleU1_pi_eq_u2Deriv_pi] at h; linarith

private theorem counterCoeff_sub_one_abs_le (τ : ℝ) :
    |1 / 25600 - (1 / 20 : ℝ) * Real.cos (2 * τ)| ≤ 1281 / 25600 := by
  have h1 := Real.abs_cos_le_one (2 * τ)
  have h2 : |(1 / 20 : ℝ) * Real.cos (2 * τ)| = 1 / 20 * |Real.cos (2 * τ)| := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
  have h3 : |(1 / 25600 : ℝ)| = 1 / 25600 := by norm_num
  linarith [abs_sub (1 / 25600 : ℝ) ((1 / 20 : ℝ) * Real.cos (2 * τ))]

private theorem energy_bound_Icc {u v : ℝ → ℝ} (hu : ∀ τ, HasDerivAt u (v τ) τ)
    (hv : ∀ τ, HasDerivAt v (-counterCoeff τ * u τ) τ) {t : ℝ} (ht : t ∈ Set.Icc 0 Real.pi) :
    u t ^ 2 + v t ^ 2 ≤ (u 0 ^ 2 + v 0 ^ 2) * 1.18 := by
  let κ : ℝ := 1281 / 25600; let E : ℝ → ℝ := fun τ ↦ u τ ^ 2 + v τ ^ 2
  have hg_deriv (τ : ℝ) : HasDerivAt (fun r ↦ E r * Real.exp (-κ * r))
      ((2 * u τ * v τ * (1 - counterCoeff τ) - κ * E τ) * Real.exp (-κ * τ)) τ :=
    ((((hu τ).pow 2).add ((hv τ).pow 2)).mul (hasDerivAt_exp_mul_const_real (-κ) τ)).congr_deriv
      (by dsimp only [E, Pi.add_apply, Pi.pow_apply]; ring)
  have hnonpos (τ : ℝ) : deriv (fun r ↦ E r * Real.exp (-κ * r)) τ ≤ 0 := by
    rw [(hg_deriv τ).deriv]; refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    have hcoeff : |1 - counterCoeff τ| ≤ κ := by
      rw [show 1 - counterCoeff τ = 1 / 25600 - (1 / 20 : ℝ) * Real.cos (2 * τ) by
        dsimp [counterCoeff]; ring]; exact counterCoeff_sub_one_abs_le τ
    have h2uv : |2 * u τ * v τ| ≤ E τ := by
      rw [abs_le]; constructor <;> dsimp [E] <;>
        nlinarith [sq_nonneg (u τ - v τ), sq_nonneg (u τ + v τ)]
    linarith [((le_abs_self _).trans_eq (abs_mul (2 * u τ * v τ) (1 - counterCoeff τ))).trans
      (mul_le_mul h2uv hcoeff (abs_nonneg _) (by dsimp [E]; positivity))]
  have hgt := (antitone_of_deriv_nonpos (fun τ ↦ (hg_deriv τ).differentiableAt) hnonpos) ht.1
  simp only [mul_zero, Real.exp_zero, mul_one] at hgt
  have hE_exp : E t ≤ E 0 * Real.exp (κ * t) := by
    have := mul_le_mul_of_nonneg_right hgt (Real.exp_pos (κ * t)).le
    rwa [mul_assoc, ← Real.exp_add, show -κ * t + κ * t = 0 by ring, Real.exp_zero, mul_one] at this
  have hκt_u : 1281 / 25600 * t ≤ 0.16 := by nlinarith [ht.2.trans Real.pi_lt_d2.le]
  have hexp_le : Real.exp (κ * t) ≤ 1.18 := by
    have hb := Real.exp_bound' (mul_nonneg (by norm_num) ht.1) (hκt_u.trans (by norm_num))
      (n := 2) zero_lt_two
    rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one] at hb
    norm_num [Nat.factorial] at hb
    change Real.exp (1281 / 25600 * t) ≤ 1.18; nlinarith [ht.1]
  exact hE_exp.trans (mul_le_mul_of_nonneg_left hexp_le (by dsimp [E]; positivity))

/-- **Energy Gronwall bound on `[0, π]` for `u₁`**: `|liouvilleU1 t| ≤ 1.09` for `t ∈ [0, π]`. -/
theorem abs_liouvilleU1_le_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc 0 Real.pi) :
    |liouvilleU1 t| ≤ 1.09 := by
  have hb := energy_bound_Icc hasDerivAt_liouvilleU1 hasDerivAt_liouvilleU1Deriv ht
  rw [liouvilleU1_zero, liouvilleU1Deriv_zero] at hb
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (liouvilleU1Deriv t)])
    (by norm_num))

/-- **Energy Gronwall bound on `[0, π]` for `u₂`**: `|liouvilleU2 t| ≤ 1.09` for `t ∈ [0, π]`. -/
theorem abs_liouvilleU2_le_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc 0 Real.pi) :
    |liouvilleU2 t| ≤ 1.09 := by
  have hb := energy_bound_Icc hasDerivAt_liouvilleU2 hasDerivAt_liouvilleU2Deriv ht
  rw [liouvilleU2_zero, liouvilleU2Deriv_zero] at hb
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (liouvilleU2Deriv t)])
    (by norm_num))

private theorem hasDerivAt_cos_sub (T t : ℝ) :
    HasDerivAt (fun r ↦ Real.cos (T - r)) (Real.sin (T - t)) t := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_cos (T - t)).comp t ((hasDerivAt_id t).const_sub T)
private theorem hasDerivAt_sin_sub (T t : ℝ) :
    HasDerivAt (fun r ↦ Real.sin (T - r)) (-Real.cos (T - t)) t := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_sin (T - t)).comp t ((hasDerivAt_id t).const_sub T)

private theorem duhamel_pos {u v f : ℝ → ℝ} (hu : ∀ τ, HasDerivAt u (v τ) τ)
    (hv : ∀ τ, HasDerivAt v (-u τ + f τ) τ) (hf : Continuous f) (T : ℝ) :
    u T = u 0 * Real.cos T + v 0 * Real.sin T + ∫ t in (0 : ℝ)..T, f t * Real.sin (T - t) := by
  have hd (t : ℝ) : HasDerivAt (fun r ↦ u r * Real.cos (T - r) + v r * Real.sin (T - r))
      (f t * Real.sin (T - t)) t :=
    (((hu t).mul (hasDerivAt_cos_sub T t)).add
      ((hv t).mul (hasDerivAt_sin_sub T t))).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((hf.mul (by fun_prop)).intervalIntegrable 0 T)
  simp only [sub_self, Real.cos_zero, mul_one, Real.sin_zero, mul_zero, add_zero, sub_zero] at hftc
  linarith

private theorem duhamel_vel {u v f : ℝ → ℝ} (hu : ∀ τ, HasDerivAt u (v τ) τ)
    (hv : ∀ τ, HasDerivAt v (-u τ + f τ) τ) (hf : Continuous f) (T : ℝ) :
    v T = -u 0 * Real.sin T + v 0 * Real.cos T + ∫ t in (0 : ℝ)..T, f t * Real.cos (T - t) := by
  have hd (t : ℝ) : HasDerivAt (fun r ↦ -u r * Real.sin (T - r) + v r * Real.cos (T - r))
      (f t * Real.cos (T - t)) t := by
    have hnu : HasDerivAt (fun r ↦ -u r) (-v t) t :=
      ((hasDerivAt_neg (u t)).comp t (hu t)).congr_deriv (by ring)
    exact ((hnu.mul (hasDerivAt_sin_sub T t)).add
      ((hv t).mul (hasDerivAt_cos_sub T t))).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((hf.mul (by fun_prop)).intervalIntegrable 0 T)
  simp only [sub_self, Real.sin_zero, mul_zero, Real.cos_zero, mul_one, zero_add, sub_zero] at hftc
  linarith

private theorem continuous_counterForce {u : ℝ → ℝ} (hu : Continuous u) :
    Continuous (counterForce u) := by
  change Continuous fun τ ↦ (1 / 25600 - (1 / 20 : ℝ) * Real.cos (2 * τ)) * u τ; fun_prop

private theorem abs_counter_pos_sub_le {u v : ℝ → ℝ} (hu : ∀ τ, HasDerivAt u (v τ) τ)
    (hv : ∀ τ, HasDerivAt v (-counterCoeff τ * u τ) τ)
    (hu_bd : ∀ s ∈ Set.Icc 0 Real.pi, |u s| ≤ 1.09) {t : ℝ} (ht : t ∈ Set.Icc 0 Real.pi) :
    |u t - (u 0 * Real.cos t + v 0 * Real.sin t)| ≤ 0.055 * t := by
  have hu_cont : Continuous u := continuous_iff_continuousAt.2 fun τ ↦ (hu τ).continuousAt
  have hv' (τ : ℝ) : HasDerivAt v (-u τ + counterForce u τ) τ :=
    (hv τ).congr_deriv (by simp only [counterCoeff, counterForce]; ring)
  have hduh := duhamel_pos hu hv' (continuous_counterForce hu_cont) t
  rw [show u t - (u 0 * Real.cos t + v 0 * Real.sin t) =
      ∫ s in (0 : ℝ)..t, counterForce u s * Real.sin (t - s) by linarith]
  refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
    ((intervalIntegral.integral_mono_on ht.1
      ((((continuous_counterForce hu_cont).mul (by fun_prop)).abs).intervalIntegrable 0 t)
      (intervalIntegrable_const (c := (0.055 : ℝ))) fun s hs ↦ ?_).trans_eq (by simp [mul_comm]))
  dsimp only [Pi.mul_apply]; rw [abs_mul]; have hcf : |counterForce u s| ≤ 0.055 := by
    dsimp only [counterForce]; rw [abs_mul]
    calc |1 / 25600 - (1 / 20 : ℝ) * Real.cos (2 * s)| * |u s|
        ≤ (1281 / 25600 : ℝ) * 1.09 := mul_le_mul (counterCoeff_sub_one_abs_le s)
            (hu_bd s ⟨hs.1, hs.2.trans ht.2⟩) (abs_nonneg _) (by norm_num)
      _ ≤ 0.055 := by norm_num
  exact (mul_le_mul hcf (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)

/-- **Duhamel error bound for `u₁`** on `[0, π]`: `|liouvilleU1 t - cos t| ≤ 0.055 * t`. -/
theorem abs_liouvilleU1_sub_cos_le {t : ℝ} (ht : t ∈ Set.Icc 0 Real.pi) :
    |liouvilleU1 t - Real.cos t| ≤ 0.055 * t := by
  simpa [liouvilleU1_zero, liouvilleU1Deriv_zero] using abs_counter_pos_sub_le
    hasDerivAt_liouvilleU1 hasDerivAt_liouvilleU1Deriv (fun _ ↦ abs_liouvilleU1_le_of_mem_Icc) ht

/-- **Duhamel error bound for `u₂`** on `[0, π]`: `|liouvilleU2 t - sin t| ≤ 0.055 * t`. -/
theorem abs_liouvilleU2_sub_sin_le {t : ℝ} (ht : t ∈ Set.Icc 0 Real.pi) :
    |liouvilleU2 t - Real.sin t| ≤ 0.055 * t := by
  simpa [liouvilleU2_zero, liouvilleU2Deriv_zero] using abs_counter_pos_sub_le
    hasDerivAt_liouvilleU2 hasDerivAt_liouvilleU2Deriv (fun _ ↦ abs_liouvilleU2_le_of_mem_Icc) ht

/-- Negative monodromy trace half-value `u₁(π) < 0` for `lockInCounterexamplePendulum`. -/
theorem liouvilleU1_pi_lt_zero : liouvilleU1 Real.pi < 0 := by
  have hb := abs_liouvilleU1_sub_cos_le ⟨Real.pi_pos.le, le_rfl⟩; rw [Real.cos_pi] at hb
  linarith [(abs_le.mp hb).2, Real.pi_lt_d2]

private theorem hasDerivAt_sin_mul_const (k t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (k * s)) (k * Real.cos (k * t)) t := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sin (k * t)).comp t (by simpa using (hasDerivAt_id t).const_mul k)

private theorem integral_cos_sq_pi : ∫ t in (0 : ℝ)..Real.pi, Real.cos t ^ 2 = Real.pi / 2 := by
  simp [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
    (((hasDerivAt_id t).div_const 2).add ((hasDerivAt_sin_mul_const 2 t).div_const 4)).congr_deriv
      (by rw [Real.cos_two_mul]; ring) :
    ∀ t ∈ Set.uIcc 0 Real.pi, HasDerivAt (fun r ↦ r / 2 + Real.sin (2 * r) / 4)
      (Real.cos t ^ 2) t) ((by fun_prop : Continuous fun t ↦ Real.cos t ^ 2).intervalIntegrable
        0 Real.pi)]

private theorem integral_sin_sq_pi : ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ 2 = Real.pi / 2 := by
  have hs : (fun t ↦ Real.sin t ^ 2) = fun t ↦ (1 : ℝ) - Real.cos t ^ 2 :=
    funext fun t ↦ by linarith [Real.sin_sq_add_cos_sq t]
  rw [hs, intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous fun t ↦ Real.cos t ^ 2).intervalIntegrable 0 Real.pi),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, integral_cos_sq_pi]; ring

private theorem integral_cos_two_mul_cos_sq_pi :
    ∫ t in (0 : ℝ)..Real.pi, Real.cos (2 * t) * Real.cos t ^ 2 = Real.pi / 4 := by
  have hd (t : ℝ) : HasDerivAt (fun r ↦ r / 4 + Real.sin (2 * r) / 4 + Real.sin (4 * r) / 16)
      (Real.cos (2 * t) * Real.cos t ^ 2) t := by
    refine ((((hasDerivAt_id t).div_const 4).add ((hasDerivAt_sin_mul_const 2 t).div_const 4)).add
      ((hasDerivAt_sin_mul_const 4 t).div_const 16)).congr_deriv ?_
    have h4 : Real.cos (4 * t) = 2 * Real.cos (2 * t) ^ 2 - 1 := by
      simpa [show (4 : ℝ) * t = 2 * (2 * t) by ring] using Real.cos_two_mul (2 * t)
    linarith [h4, show Real.cos (2 * t) * Real.cos t ^ 2 =
      Real.cos (2 * t) / 2 + Real.cos (2 * t) ^ 2 / 2 by rw [Real.cos_two_mul]; ring]
  simpa [show Real.sin (4 * Real.pi) = 0 by
    simpa [show (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) by ring] using Real.sin_nat_mul_pi 4] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      ((by fun_prop : Continuous fun t ↦ Real.cos (2 * t) * Real.cos t ^ 2).intervalIntegrable
        0 Real.pi)

private theorem integral_cos_two_mul_sin_sq_pi :
    ∫ t in (0 : ℝ)..Real.pi, Real.cos (2 * t) * Real.sin t ^ 2 = -Real.pi / 4 := by
  have hs : (fun t ↦ Real.cos (2 * t) * Real.sin t ^ 2) =
      fun t ↦ Real.cos (2 * t) - Real.cos (2 * t) * Real.cos t ^ 2 := funext fun t ↦ by
    rw [show Real.sin t ^ 2 = 1 - Real.cos t ^ 2 by linarith [Real.sin_sq_add_cos_sq t]]; ring
  have hc2 : ∫ t in (0 : ℝ)..Real.pi, Real.cos (2 * t) = 0 := by
    simp [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
      ((hasDerivAt_sin_mul_const 2 t).div_const 2).congr_deriv (by ring) :
      ∀ t ∈ Set.uIcc 0 Real.pi, HasDerivAt (fun r ↦ Real.sin (2 * r) / 2)
        (Real.cos (2 * t)) t)
      ((by fun_prop : Continuous fun t ↦ Real.cos (2 * t)).intervalIntegrable 0 Real.pi)]
  rw [hs, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun t ↦ Real.cos (2 * t)).intervalIntegrable 0 Real.pi)
    ((by fun_prop : Continuous fun t ↦ Real.cos (2 * t) * Real.cos t ^ 2).intervalIntegrable
      0 Real.pi), hc2, integral_cos_two_mul_cos_sq_pi]; ring

private theorem duhamel_pi_split_bounds {val c : ℝ} {u ref w : ℝ → ℝ}
    (hu_cont : Continuous u) (href_cont : Continuous ref) (hw_cont : Continuous w)
    (hduh : val = ∫ t in (0 : ℝ)..Real.pi, counterForce u t * w t)
    (hmain_val : ∫ t in (0 : ℝ)..Real.pi,
      (1 / 25600 - (1 / 20 : ℝ) * Real.cos (2 * t)) * (ref t * w t) = c * Real.pi)
    (hδ : ∀ t ∈ Set.Icc 0 Real.pi, |u t - ref t| ≤ 0.055 * t) (hw : ∀ t, |w t| ≤ 1)
    (hc_lo : 0.025 ≤ c * 3.14 - (1281 / 25600 : ℝ) * 0.055 * (3.15 ^ 2 / 2))
    (hc_hi : c * 3.15 + (1281 / 25600 : ℝ) * 0.055 * (3.15 ^ 2 / 2) ≤ 0.0531) :
    0.025 ≤ val ∧ val ≤ 0.0531 := by
  let main : ℝ → ℝ := fun t ↦ (1 / 25600 - (1 / 20 : ℝ) * Real.cos (2 * t)) * (ref t * w t)
  let err : ℝ → ℝ := fun t ↦
    (1 / 25600 - (1 / 20 : ℝ) * Real.cos (2 * t)) * (u t - ref t) * w t
  have hsplit : val = (∫ t in (0 : ℝ)..Real.pi, main t) + (∫ t in (0 : ℝ)..Real.pi, err t) := by
    rw [hduh]; refine (intervalIntegral.integral_congr fun t _ ↦ by
      simp only [counterForce, main, err]; ring).trans
      (intervalIntegral.integral_add ((by fun_prop : Continuous main).intervalIntegrable 0 Real.pi)
        ((by fun_prop : Continuous err).intervalIntegrable 0 Real.pi))
  have herr_abs : |∫ t in (0 : ℝ)..Real.pi, err t| ≤
      (1281 / 25600 : ℝ) * 0.055 * (Real.pi ^ 2 / 2) := by
    refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans
      ((intervalIntegral.integral_mono_on Real.pi_pos.le
        (((by fun_prop : Continuous err).abs).intervalIntegrable 0 Real.pi)
        ((by fun_prop : Continuous fun t : ℝ ↦ (1281 / 25600 : ℝ) * 0.055 * t).intervalIntegrable
          0 Real.pi) fun t ht ↦ ?_).trans_eq
        (by rw [intervalIntegral.integral_const_mul, integral_id]; ring))
    simp only [err, abs_mul]
    exact mul_le_mul (mul_le_mul (counterCoeff_sub_one_abs_le t) (hδ t ht) (abs_nonneg _)
      (by norm_num)) (hw t) (abs_nonneg _) (mul_nonneg (by norm_num)
        (mul_nonneg (by norm_num) ht.1)) |>.trans_eq (by ring)
  have hpi_l := Real.pi_gt_d2; have hpi_u := Real.pi_lt_d2
  rcases abs_le.mp (herr_abs.trans (by gcongr : (1281 / 25600 : ℝ) * 0.055 * (Real.pi ^ 2 / 2) ≤
      (1281 / 25600 : ℝ) * 0.055 * (3.15 ^ 2 / 2))) with ⟨hel, heu⟩
  constructor <;> nlinarith

/-- **Quantitative bounds on `u₁'(π)`**: `0.025 ≤ liouvilleU1Deriv Real.pi ≤ 0.0531`. -/
theorem liouvilleU1Deriv_pi_bounds :
    0.025 ≤ liouvilleU1Deriv Real.pi ∧ liouvilleU1Deriv Real.pi ≤ 0.0531 := by
  have hu1_cont : Continuous liouvilleU1 :=
    continuous_iff_continuousAt.2 fun τ ↦ (hasDerivAt_liouvilleU1 τ).continuousAt
  have hv (τ : ℝ) : HasDerivAt liouvilleU1Deriv (-liouvilleU1 τ + counterForce liouvilleU1 τ) τ :=
    (hasDerivAt_liouvilleU1Deriv τ).congr_deriv (by simp only [counterCoeff, counterForce]; ring)
  have hduh := duhamel_vel hasDerivAt_liouvilleU1 hv (continuous_counterForce hu1_cont) Real.pi
  simp only [liouvilleU1_zero, liouvilleU1Deriv_zero, Real.sin_pi, Real.cos_pi, mul_zero,
    zero_mul, add_zero, zero_add] at hduh
  refine duhamel_pi_split_bounds (c := 639 / 51200) hu1_cont Real.continuous_cos
    (by fun_prop : Continuous fun t ↦ -Real.cos t)
    (hduh.trans (intervalIntegral.integral_congr fun t _ ↦ by simp [Real.cos_pi_sub])) ?_
    (fun _ ↦ abs_liouvilleU1_sub_cos_le)
    (fun t ↦ by simpa [abs_neg] using Real.abs_cos_le_one t) (by norm_num) (by norm_num)
  rw [show (fun t ↦ (1 / 25600 - (1 / 20 : ℝ) * Real.cos (2 * t)) * (Real.cos t * -Real.cos t)) =
      fun t ↦ (-1 / 25600 : ℝ) * Real.cos t ^ 2 +
        (1 / 20 : ℝ) * (Real.cos (2 * t) * Real.cos t ^ 2) from funext fun t ↦ by ring,
    intervalIntegral.integral_add ((by fun_prop : Continuous fun t ↦
      (-1 / 25600 : ℝ) * Real.cos t ^ 2).intervalIntegrable 0 Real.pi) ((by fun_prop : Continuous
      fun t ↦ (1 / 20 : ℝ) * (Real.cos (2 * t) * Real.cos t ^ 2)).intervalIntegrable 0 Real.pi),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos_sq_pi,
    integral_cos_two_mul_cos_sq_pi]; ring

/-- **Quantitative bounds on `u₂(π)`**: `0.025 ≤ liouvilleU2 Real.pi ≤ 0.0531`. -/
theorem liouvilleU2_pi_bounds :
    0.025 ≤ liouvilleU2 Real.pi ∧ liouvilleU2 Real.pi ≤ 0.0531 := by
  have hu2_cont : Continuous liouvilleU2 :=
    continuous_iff_continuousAt.2 fun τ ↦ (hasDerivAt_liouvilleU2 τ).continuousAt
  have hv (τ : ℝ) : HasDerivAt liouvilleU2Deriv (-liouvilleU2 τ + counterForce liouvilleU2 τ) τ :=
    (hasDerivAt_liouvilleU2Deriv τ).congr_deriv (by simp only [counterCoeff, counterForce]; ring)
  have hduh := duhamel_pos hasDerivAt_liouvilleU2 hv (continuous_counterForce hu2_cont) Real.pi
  simp only [liouvilleU2_zero, liouvilleU2Deriv_zero, Real.sin_pi, mul_zero, zero_mul,
    add_zero, zero_add] at hduh
  refine duhamel_pi_split_bounds (c := 641 / 51200) hu2_cont Real.continuous_sin Real.continuous_sin
    (hduh.trans (intervalIntegral.integral_congr fun t _ ↦ by simp [Real.sin_pi_sub])) ?_
    (fun _ ↦ abs_liouvilleU2_sub_sin_le) Real.abs_sin_le_one (by norm_num) (by norm_num)
  rw [show (fun t ↦ (1 / 25600 - (1 / 20 : ℝ) * Real.cos (2 * t)) * (Real.sin t * Real.sin t)) =
      fun t ↦ (1 / 25600 : ℝ) * Real.sin t ^ 2 -
        (1 / 20 : ℝ) * (Real.cos (2 * t) * Real.sin t ^ 2) from funext fun t ↦ by ring,
    intervalIntegral.integral_sub ((by fun_prop : Continuous fun t ↦
      (1 / 25600 : ℝ) * Real.sin t ^ 2).intervalIntegrable 0 Real.pi) ((by fun_prop : Continuous
      fun t ↦ (1 / 20 : ℝ) * (Real.cos (2 * t) * Real.sin t ^ 2)).intervalIntegrable 0 Real.pi),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin_sq_pi,
    integral_cos_two_mul_sin_sq_pi]; ring

/-- Dominant monodromy multiplier magnitude `r = √(1 + b c) + √(b c)`
(`b = u₂(π)`, `c = u₁'(π)`). -/
noncomputable def liouvilleMonodromyRatio : ℝ :=
  Real.sqrt (1 + liouvilleU2 Real.pi * liouvilleU1Deriv Real.pi) +
    Real.sqrt (liouvilleU2 Real.pi * liouvilleU1Deriv Real.pi)

/-- Quantitative bounds `1.025 < liouvilleMonodromyRatio ≤ 1.0546`. -/
theorem liouvilleMonodromyRatio_bounds :
    1.025 < liouvilleMonodromyRatio ∧ liouvilleMonodromyRatio ≤ 1.0546 := by
  have hb := liouvilleU2_pi_bounds; have hc := liouvilleU1Deriv_pi_bounds
  have hbc_l : (0.025 : ℝ) ^ 2 ≤ liouvilleU2 Real.pi * liouvilleU1Deriv Real.pi := by nlinarith
  have hbc_u : liouvilleU2 Real.pi * liouvilleU1Deriv Real.pi ≤ (0.0531 : ℝ) ^ 2 := by nlinarith
  have hs1_gt : 1 < Real.sqrt (1 + liouvilleU2 Real.pi * liouvilleU1Deriv Real.pi) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  have hsbc_ge : 0.025 ≤ Real.sqrt (liouvilleU2 Real.pi * liouvilleU1Deriv Real.pi) := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.025)] using Real.sqrt_le_sqrt hbc_l
  have hs1_le : Real.sqrt (1 + liouvilleU2 Real.pi * liouvilleU1Deriv Real.pi) ≤ 1.0015 := by
    have h1bc : 1 + liouvilleU2 Real.pi * liouvilleU1Deriv Real.pi ≤ 1.0015 ^ 2 := by linarith
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.0015)] using Real.sqrt_le_sqrt h1bc
  have hsbc_le : Real.sqrt (liouvilleU2 Real.pi * liouvilleU1Deriv Real.pi) ≤ 0.0531 := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.0531)] using Real.sqrt_le_sqrt hbc_u
  exact ⟨by dsimp [liouvilleMonodromyRatio]; linarith, by dsimp [liouvilleMonodromyRatio]; linarith⟩

/-- Explicit entry formula for the `π`-monodromy matrix of `liouvilleJ` at
`lockInCounterexamplePendulum`. -/
theorem dysonSeriesLeft_liouvilleJ_pi :
    TauCeti.dysonSeriesLeft (liouvilleJ lockInCounterexamplePendulum) Real.pi =
      !![liouvilleU1 Real.pi, liouvilleU2 Real.pi;
        liouvilleU1Deriv Real.pi, liouvilleU1 Real.pi] := by
  ext i j; fin_cases i <;> fin_cases j
  · simp [liouvilleU1, liouvilleFundVec, Matrix.mulVec, dotProduct]
  · simp [liouvilleU2, liouvilleFundVec, Matrix.mulVec, dotProduct]
  · simp [liouvilleU1Deriv, liouvilleFundVec, Matrix.mulVec, dotProduct]
  · simp [liouvilleU1_pi_eq_u2Deriv_pi, liouvilleU2Deriv, liouvilleFundVec,
      Matrix.mulVec, dotProduct]

private theorem liouvilleMonodromyRatio_add_inv :
    liouvilleMonodromyRatio + liouvilleMonodromyRatio⁻¹ = -2 * liouvilleU1 Real.pi := by
  have hb := liouvilleU2_pi_bounds; have hc := liouvilleU1Deriv_pi_bounds
  have hinv : liouvilleMonodromyRatio⁻¹ =
      Real.sqrt (1 + liouvilleU2 Real.pi * liouvilleU1Deriv Real.pi) -
        Real.sqrt (liouvilleU2 Real.pi * liouvilleU1Deriv Real.pi) := inv_eq_of_mul_eq_one_right
    (by dsimp [liouvilleMonodromyRatio]; linarith [Real.sq_sqrt (by nlinarith :
      0 ≤ 1 + liouvilleU2 Real.pi * liouvilleU1Deriv Real.pi),
      Real.sq_sqrt (by nlinarith : 0 ≤ liouvilleU2 Real.pi * liouvilleU1Deriv Real.pi)])
  have ha_eq : Real.sqrt (1 + liouvilleU2 Real.pi * liouvilleU1Deriv Real.pi) =
      -liouvilleU1 Real.pi := by
    rw [mul_comm, ← liouvilleU1_pi_sq]
    exact (Real.sqrt_sq_eq_abs _).trans (abs_of_neg liouvilleU1_pi_lt_zero)
  rw [hinv]; dsimp [liouvilleMonodromyRatio]; linarith

/-- Characteristic polynomial factorization `μ² - 2 u₁(π) μ + 1 = (μ + r)(μ + r⁻¹)`. -/
theorem liouvilleMonodromy_charpoly_eq :
    (TauCeti.dysonSeriesLeft (liouvilleJ lockInCounterexamplePendulum) Real.pi).charpoly =
      (Polynomial.X + Polynomial.C liouvilleMonodromyRatio) *
        (Polynomial.X + Polynomial.C liouvilleMonodromyRatio⁻¹) := by
  let M := TauCeti.dysonSeriesLeft (liouvilleJ lockInCounterexamplePendulum) Real.pi
  have hdet : M.det = 1 := by
    rw [TauCeti.det_dysonSeriesLeft_matrix (continuous_liouvilleJ lockInCounterexamplePendulum)]
    simp [trace_liouvilleJ]
  have htr : M.trace = 2 * liouvilleU1 Real.pi := by
    dsimp [M]; rw [dysonSeriesLeft_liouvilleJ_pi]; simp [Matrix.trace_fin_two]; ring
  have hr_pos : 0 < liouvilleMonodromyRatio := by linarith [liouvilleMonodromyRatio_bounds.1]
  have hC : Polynomial.C (2 * liouvilleU1 Real.pi) =
      -Polynomial.C (liouvilleMonodromyRatio + liouvilleMonodromyRatio⁻¹) := by
    rw [← map_neg]; exact congrArg Polynomial.C (by linarith [liouvilleMonodromyRatio_add_inv])
  change M.charpoly = _; rw [Matrix.charpoly_fin_two, htr, hdet, hC,
    (mul_inv_cancel₀ hr_pos.ne').symm, map_add, map_mul]; ring

private theorem fin2_of_mulVec (a b c d x y : ℝ) :
    !![a, b; c, d] *ᵥ ![x, y] = ![a * x + b * y, c * x + d * y] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- **Exact eigenvalues `-r` and `-r⁻¹`** of the Liouville monodromy matrix at `π`. -/
theorem liouvilleMonodromy_eigenvalues :
    (∃ v₁ : Fin 2 → ℝ, v₁ ≠ 0 ∧
      TauCeti.dysonSeriesLeft (liouvilleJ lockInCounterexamplePendulum) Real.pi *ᵥ v₁ =
        (-liouvilleMonodromyRatio) • v₁) ∧
    (∃ v₂ : Fin 2 → ℝ, v₂ ≠ 0 ∧
      TauCeti.dysonSeriesLeft (liouvilleJ lockInCounterexamplePendulum) Real.pi *ᵥ v₂ =
        (-liouvilleMonodromyRatio⁻¹) • v₂) ∧
    (∀ (lam : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
      (TauCeti.dysonSeriesLeft (liouvilleJ lockInCounterexamplePendulum) Real.pi).map
        Complex.ofReal *ᵥ v = lam • v →
      lam = -(liouvilleMonodromyRatio : ℂ) ∨ lam = -(liouvilleMonodromyRatio⁻¹ : ℂ)) := by
  have hb := liouvilleU2_pi_bounds; have hc := liouvilleU1Deriv_pi_bounds
  have hb_pos : 0 < liouvilleU2 Real.pi := by linarith
  have hc_pos : 0 < liouvilleU1Deriv Real.pi := by linarith
  have hr_pos : 0 < liouvilleMonodromyRatio := by linarith [liouvilleMonodromyRatio_bounds.1]
  have ha_eq : liouvilleU1 Real.pi =
      -Real.sqrt (1 + liouvilleU2 Real.pi * liouvilleU1Deriv Real.pi) := by
    have h := Real.sqrt_sq_eq_abs (liouvilleU1 Real.pi)
    rw [abs_of_neg liouvilleU1_pi_lt_zero, liouvilleU1_pi_sq, mul_comm] at h; linarith
  have hinv_eq : liouvilleMonodromyRatio⁻¹ =
      Real.sqrt (1 + liouvilleU2 Real.pi * liouvilleU1Deriv Real.pi) -
        Real.sqrt (liouvilleU2 Real.pi * liouvilleU1Deriv Real.pi) := by
    have hsum := liouvilleMonodromyRatio_add_inv
    dsimp [liouvilleMonodromyRatio] at hsum ⊢; linarith
  have hb_mul : liouvilleU2 Real.pi * Real.sqrt (liouvilleU1Deriv Real.pi) =
      Real.sqrt (liouvilleU2 Real.pi) *
        Real.sqrt (liouvilleU2 Real.pi * liouvilleU1Deriv Real.pi) := by
    rw [Real.sqrt_mul hb_pos.le, ← mul_assoc, Real.mul_self_sqrt hb_pos.le]
  have hc_mul : liouvilleU1Deriv Real.pi * Real.sqrt (liouvilleU2 Real.pi) =
      Real.sqrt (liouvilleU1Deriv Real.pi) *
        Real.sqrt (liouvilleU2 Real.pi * liouvilleU1Deriv Real.pi) := by
    symm; rw [Real.sqrt_mul hb_pos.le, mul_left_comm, Real.mul_self_sqrt hc_pos.le, mul_comm]
  let v₁ : Fin 2 → ℝ := ![Real.sqrt (liouvilleU2 Real.pi), -Real.sqrt (liouvilleU1Deriv Real.pi)]
  let v₂ : Fin 2 → ℝ := ![Real.sqrt (liouvilleU2 Real.pi), Real.sqrt (liouvilleU1Deriv Real.pi)]
  have hv_ne (x : ℝ) : ![Real.sqrt (liouvilleU2 Real.pi), x] ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0
    linarith [Real.sqrt_pos.mpr hb_pos]
  refine ⟨⟨v₁, hv_ne _, ?_⟩, ⟨v₂, hv_ne _, ?_⟩, fun lam v hv_ne heig ↦ ?_⟩
  · rw [dysonSeriesLeft_liouvilleJ_pi]; dsimp only [v₁]; rw [fin2_of_mulVec]; ext i; revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, ha_eq, liouvilleMonodromyRatio]
    · rw [mul_neg, hb_mul]; ring
    · rw [hc_mul]; ring
  · rw [dysonSeriesLeft_liouvilleJ_pi]; dsimp only [v₂]; rw [fin2_of_mulVec]; ext i; revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, ha_eq, hinv_eq]
    · rw [hb_mul]; ring
    · rw [hc_mul]; ring
  · let Mℂ : Matrix (Fin 2) (Fin 2) ℂ :=
      (TauCeti.dysonSeriesLeft (liouvilleJ lockInCounterexamplePendulum) Real.pi).map Complex.ofReal
    have hdet0 : ((1 : ℂ) • Mℂ - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
      rw [one_smul]; refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, ?_⟩
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]
    rw [TauCeti.Matrix.det_smul_sub_smul_one_fin_two, show Mℂ.det = 1 by
      have hdetR :
          (TauCeti.dysonSeriesLeft (liouvilleJ lockInCounterexamplePendulum) Real.pi).det = 1 := by
        rw [TauCeti.det_dysonSeriesLeft_matrix (continuous_liouvilleJ lockInCounterexamplePendulum)]
        simp [trace_liouvilleJ]
      rw [show Mℂ.det = ((TauCeti.dysonSeriesLeft (liouvilleJ lockInCounterexamplePendulum)
        Real.pi).det : ℂ) by simp [Mℂ, Matrix.det_fin_two], hdetR, Complex.ofReal_one],
      show Mℂ.trace = 2 * (liouvilleU1 Real.pi : ℂ) by
        simp only [Mℂ, dysonSeriesLeft_liouvilleJ_pi, Matrix.trace_fin_two, Matrix.map_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring,
      one_pow, mul_one, one_mul] at hdet0
    have hsum : (liouvilleMonodromyRatio : ℂ) + (liouvilleMonodromyRatio⁻¹ : ℂ) =
        -2 * (liouvilleU1 Real.pi : ℂ) := by exact_mod_cast liouvilleMonodromyRatio_add_inv
    have hprod : (liouvilleMonodromyRatio : ℂ) * (liouvilleMonodromyRatio⁻¹ : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ hr_pos.ne'
    exact (mul_eq_zero.mp (by linear_combination hdet0 + lam * hsum + hprod :
      (lam + (liouvilleMonodromyRatio : ℂ)) * (lam + (liouvilleMonodromyRatio⁻¹ : ℂ)) = 0)).imp
      eq_neg_of_add_eq_zero_left eq_neg_of_add_eq_zero_left

/-- Quantitative bounds `0.0077 < s_u < 0.0175` on `s_u = log r / π`. -/
theorem liouvilleFloquetGrowth_bounds :
    0.0077 < Real.log liouvilleMonodromyRatio / Real.pi ∧
      Real.log liouvilleMonodromyRatio / Real.pi < 0.0175 := by
  have hr := liouvilleMonodromyRatio_bounds
  have hr_pos : 0 < liouvilleMonodromyRatio := by linarith
  have hlog_u : Real.log liouvilleMonodromyRatio ≤ 0.0546 :=
    (Real.log_le_sub_one_of_pos hr_pos).trans (by linarith)
  have hlog_l : (1 : ℝ) / 41 < Real.log liouvilleMonodromyRatio := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hr_pos); rw [Real.log_inv] at hinv
    linarith [show liouvilleMonodromyRatio⁻¹ < 1 / 1.025 by
      rw [inv_eq_one_div, one_div_lt_one_div hr_pos (by norm_num)]; exact hr.1]
  have hpi_l := Real.pi_gt_d2; have hpi_u := Real.pi_lt_d2; constructor
  · exact lt_trans (by norm_num : (0.0077 : ℝ) < (1 / 41 : ℝ) / 3.15)
      ((div_lt_div_of_pos_left (by norm_num) Real.pi_pos hpi_u).trans
        (div_lt_div_of_pos_right hlog_l Real.pi_pos))
  · exact (div_le_div_of_nonneg_right hlog_u Real.pi_pos.le).trans_lt
      ((div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_l).trans (by norm_num))

/-- **Physical counterexample refuting the damped lock-in threshold claim.** For
`p = lockInCounterexamplePendulum` (`C̄ = 1/80`, `Ā = 1/20`, `Ω̄ = 2`):
1. `p.IsPhysical` holds;
2. there exists a period-doubling lock-in Floquet mode `(s, r)` with `r ≠ 0`, `Continuous r`,
   `Function.Periodic r p.drivingPeriod`, `s.im / p.omegaBar = 1 / 2` (inside
   `ODE.IsInFirstBrillouinWindow p.omegaBar tol` for all `tol > 0`), `0 < s.re`, and
   `fun τ ↦ (ODE.floquetMode s r τ 0).re` an unbounded solution of `IsNondimPendulumSol p`;
3. yet for every Floquet pair `(s', r')` of `pendulumJ p` with `r' ≠ 0` and
   `Function.Periodic r' p.drivingPeriod`, `s'.re - p.cBar < 0`. -/
theorem source_erratum_damped_lockIn_threshold :
    let p := lockInCounterexamplePendulum
    p.IsPhysical ∧
    (∃ (s : ℂ) (r : ℝ → Fin 2 → ℂ),
      Continuous r ∧ Function.Periodic r p.drivingPeriod ∧ r ≠ 0 ∧
      (∀ τ, HasDerivAt (ODE.floquetMode s r)
        ((pendulumJ p τ).map Complex.ofReal *ᵥ ODE.floquetMode s r τ) τ) ∧
      s.im / p.omegaBar = 1 / 2 ∧
      (∀ tol : ℝ, 0 < tol → ODE.IsInFirstBrillouinWindow p.omegaBar tol s) ∧
      0 < s.re ∧
      IsNondimPendulumSol p (fun τ ↦ (ODE.floquetMode s r τ 0).re) ∧
      (∀ B : ℝ, ∃ τ ≥ 0, B < |(ODE.floquetMode s r τ 0).re|)) ∧
    (∀ (s' : ℂ) (r' : ℝ → Fin 2 → ℂ),
      r' ≠ 0 → Function.Periodic r' p.drivingPeriod →
      (∀ τ, HasDerivAt (ODE.floquetMode s' r')
        ((pendulumJ p τ).map Complex.ofReal *ᵥ ODE.floquetMode s' r' τ) τ) →
      s'.re - p.cBar < 0) := by
  intro p; let s_u : ℝ := Real.log liouvilleMonodromyRatio / Real.pi
  have hs_u := liouvilleFloquetGrowth_bounds
  have hr_pos : 0 < liouvilleMonodromyRatio := by linarith [liouvilleMonodromyRatio_bounds.1]
  let s : ℂ := ⟨s_u - p.cBar / 2, p.omegaBar / 2⟩; let s_uℂ : ℂ := ⟨s_u, p.omegaBar / 2⟩
  obtain ⟨v₁, hv₁_ne, hv₁_eig⟩ := liouvilleMonodromy_eigenvalues.1
  let w : Fin 2 → ℂ := fun i ↦ (v₁ i : ℂ)
  let U : ℝ → Fin 2 → ℂ := fun τ ↦
    TauCeti.dysonSeriesLeft (fun t ↦ (liouvilleJ p t).map Complex.ofReal) τ *ᵥ w
  have hU_cont : Continuous U := continuous_pi fun i ↦ by
    have hc := TauCeti.continuous_dysonSeriesLeft (continuous_map_ofReal (continuous_liouvilleJ p))
    simp only [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact (((continuous_apply 0).comp ((continuous_apply i).comp hc)).mul continuous_const).add
      (((continuous_apply 1).comp ((continuous_apply i).comp hc)).mul continuous_const)
  have hU_ode (τ : ℝ) : HasDerivAt U ((liouvilleJ p τ).map Complex.ofReal *ᵥ U τ) τ :=
    TauCeti.hasDerivAt_dysonSeriesLeft_mulVec_complex
      (continuous_map_ofReal (continuous_liouvilleJ p)) w τ
  have hperL : Function.Periodic (fun t ↦ (liouvilleJ p t).map Complex.ofReal) Real.pi := fun t ↦ by
    have hpL := periodic_liouvilleJ p (by simp [p])
    rw [lockInCounterexamplePendulum_drivingPeriod] at hpL; simp [hpL t]
  have hw_eig : TauCeti.dysonSeriesLeft (fun t ↦ (liouvilleJ p t).map Complex.ofReal) Real.pi *ᵥ w =
      (-liouvilleMonodromyRatio : ℂ) • w := by
    rw [← dysonSeriesLeft_map_ofReal (continuous_liouvilleJ p) Real.pi]; ext i
    simpa [Matrix.mulVec, dotProduct, w] using congrArg Complex.ofReal (congrFun hv₁_eig i)
  let r_u : ℝ → Fin 2 → ℂ := fun τ ↦ Complex.exp (-s_uℂ * (τ : ℂ)) • U τ
  have hsu_exp : Complex.exp (s_uℂ * (Real.pi : ℂ)) = (-liouvilleMonodromyRatio : ℂ) := by
    rw [show s_uℂ * (Real.pi : ℂ) =
        (Real.log liouvilleMonodromyRatio : ℂ) + (Real.pi : ℂ) * Complex.I from Complex.ext
      (by simp only [s_uℂ, s_u, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.add_re, Complex.I_re, Complex.I_im, mul_one]
          field_simp [Real.pi_ne_zero]; ring)
      (by simp only [s_uℂ, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        Complex.add_im, Complex.I_im, mul_one, zero_add]
          rw [lockInCounterexamplePendulum_omegaBar]; norm_num),
      Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log hr_pos]; ring
  have hr_u_per : Function.Periodic r_u Real.pi := fun τ ↦ by
    dsimp only [r_u]; rw [show U (τ + Real.pi) = (-liouvilleMonodromyRatio : ℂ) • U τ by
      dsimp only [U]; rw [TauCeti.dysonSeriesLeft_add_of_periodic
        (continuous_map_ofReal (continuous_liouvilleJ p)) hperL τ,
        ← Matrix.mulVec_mulVec, hw_eig, Matrix.mulVec_smul],
      Complex.ofReal_add, mul_add, Complex.exp_add, smul_smul,
      show Complex.exp (-s_uℂ * (Real.pi : ℂ)) = (-liouvilleMonodromyRatio : ℂ)⁻¹ by
        rw [neg_mul, Complex.exp_neg, hsu_exp],
      mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (neg_ne_zero.mpr hr_pos.ne')), mul_one]
  let r : ℝ → Fin 2 → ℂ := fun τ ↦ ![r_u τ 0, r_u τ 1 - ((p.cBar : ℂ) / 2) * r_u τ 0]
  have hr_cont : Continuous r := by
    have hru : Continuous r_u :=
      (Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).smul hU_cont
    refine continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · change Continuous fun τ ↦ r_u τ 0; exact (continuous_apply 0).comp hru
    · change Continuous fun τ ↦ r_u τ 1 - ((p.cBar : ℂ) / 2) * r_u τ 0
      exact ((continuous_apply 1).comp hru).sub
        (continuous_const.mul ((continuous_apply 0).comp hru))
  have hr_per : Function.Periodic r p.drivingPeriod := fun τ ↦ by
    rw [show p.drivingPeriod = Real.pi from lockInCounterexamplePendulum_drivingPeriod]
    simp only [r, hr_u_per τ]
  have hY_ode : ∀ τ, HasDerivAt (ODE.floquetMode s r)
      ((pendulumJ p τ).map Complex.ofReal *ᵥ ODE.floquetMode s r τ) τ := by
    rw [show ODE.floquetMode s r = fun τ : ℝ ↦ Complex.exp (-(p.cBar : ℂ) * (τ : ℂ) / 2) •
        ![U τ 0, U τ 1 - ((p.cBar : ℂ) / 2) * U τ 0] by
      ext τ i; have hexp : Complex.exp (s * (τ : ℂ)) * Complex.exp (-s_uℂ * (τ : ℂ)) =
          Complex.exp (-(p.cBar : ℂ) * (τ : ℂ) / 2) := by
        rw [← Complex.exp_add, show s * (τ : ℂ) + -s_uℂ * (τ : ℂ) = -(p.cBar : ℂ) * (τ : ℂ) / 2
          by rw [show s = s_uℂ - (p.cBar : ℂ) / 2 from Complex.ext (by simp [s, s_uℂ])
            (by simp [s, s_uℂ])]; ring]
      revert i; refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp only [ODE.floquetMode_apply, r, r_u,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      · rw [← mul_assoc, hexp]
      · linear_combination (U τ 1 - (p.cBar : ℂ) / 2 * U τ 0) * hexp]
    exact hasDerivAt_pendulumJ_of_liouvilleJ p hU_ode
  have hs_re_pos : 0 < s.re := by
    dsimp [s]; rw [lockInCounterexamplePendulum_cBar]; linarith [hs_u.1]
  refine ⟨isPhysical_lockInCounterexamplePendulum, ⟨s, r, hr_cont, hr_per, ?_, hY_ode,
      by dsimp [s]; rw [lockInCounterexamplePendulum_omegaBar]; norm_num, fun tol htol ↦ by
        rw [ODE.isInFirstBrillouinWindow_iff, abs_lt]
        dsimp [s]; rw [lockInCounterexamplePendulum_omegaBar]; constructor <;> linarith,
      hs_re_pos, by rw [isNondimPendulumSol_iff_hasDerivAt_jet]; exact
        ⟨fun τ i ↦ (ODE.floquetMode s r τ i).re, fun _ ↦ rfl,
          fun τ ↦ ODE.hasDerivAt_re_realMatrix (hY_ode τ)⟩, ?_⟩, ?_⟩
  · intro hr0; refine hv₁_ne (funext fun i ↦ ?_)
    have h00 := congrFun (congrFun hr0 0) 0; have h01 := congrFun (congrFun hr0 0) 1
    simp only [r, r_u, U, TauCeti.dysonSeriesLeft_zero, Matrix.one_mulVec, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, one_smul, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, w] at h00 h01
    revert i; refine Fin.forall_fin_two.2 ⟨by exact_mod_cast h00, ?_⟩
    have h01' : (v₁ 1 : ℂ) - (p.cBar : ℂ) / 2 * (v₁ 0 : ℂ) = 0 := h01
    rw [h00, mul_zero, sub_zero] at h01'; exact_mod_cast h01'
  · have hv₁0_ne : v₁ 0 ≠ 0 := fun hv0 ↦ by
      have h00 := congrFun hv₁_eig 0
      rw [dysonSeriesLeft_liouvilleJ_pi, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv0] at h00
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, zero_add, Pi.smul_apply, smul_eq_mul] at h00
      rw [hv0, mul_zero] at h00
      have hv1 := (mul_eq_zero.mp h00).resolve_left (by linarith [liouvilleU2_pi_bounds.1])
      exact hv₁_ne (funext fun i ↦ by fin_cases i <;> assumption)
    intro B; have hv_pos : 0 < |v₁ 0| := abs_pos.mpr hv₁0_ne
    obtain ⟨k, hk⟩ := exists_nat_gt ((max B 0 / |v₁ 0|) / (2 * s.re * Real.pi))
    refine ⟨(2 * k : ℕ) * Real.pi, by positivity, ?_⟩
    have hk_val : (ODE.floquetMode s r ((2 * k : ℕ) * Real.pi) 0).re =
        Real.exp (s.re * ((2 * k : ℕ) * Real.pi)) * v₁ 0 := by
      have hpk := hr_per.nat_mul (2 * k) 0
      rw [zero_add, lockInCounterexamplePendulum_drivingPeriod] at hpk
      rw [ODE.floquetMode_apply, Pi.smul_apply, smul_eq_mul, hpk, show r 0 0 = (v₁ 0 : ℂ) by
        simp [r, r_u, U, w], show s * (((2 * k : ℕ) * Real.pi : ℝ) : ℂ) =
          ((s.re * ((2 * k : ℕ) * Real.pi) : ℝ) : ℂ) +
            (k : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) from Complex.ext (by simp) (by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero,
          Complex.add_im, Complex.intCast_im, Complex.mul_re, Complex.I_re, Complex.I_im,
          mul_one, zero_mul, sub_zero, Complex.intCast_re]
        dsimp [s]; rw [lockInCounterexamplePendulum_omegaBar]; push_cast; ring),
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, ← Complex.ofReal_exp,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hk_val, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hmul_k : max B 0 / |v₁ 0| < s.re * ((2 * k : ℕ) * Real.pi) := by
      have hm := (div_lt_iff₀ (mul_pos (mul_pos two_pos hs_re_pos) Real.pi_pos)).mp hk
      push_cast; linarith
    have hlt_exp : max B 0 / |v₁ 0| < Real.exp (s.re * ((2 * k : ℕ) * Real.pi)) :=
      hmul_k.trans_le (by linarith [Real.add_one_le_exp (s.re * ((2 * k : ℕ) * Real.pi))])
    exact (le_max_left B 0).trans_lt (by
      calc max B 0 = (max B 0 / |v₁ 0|) * |v₁ 0| := by field_simp [hv_pos.ne']
        _ < Real.exp (s.re * ((2 * k : ℕ) * Real.pi)) * |v₁ 0| := by gcongr)
  · intro s' r' hr'_ne hr'_per hY'_ode
    have hY'_ne : ODE.floquetMode s' r' ≠ 0 := fun h0 ↦ hr'_ne (funext fun τ ↦ funext fun i ↦ by
      have hi := congrFun (congrFun h0 τ) i; simp only [ODE.floquetMode_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply, mul_eq_zero, Complex.exp_ne_zero, false_or] at hi; exact hi)
    have hperP : Function.Periodic (pendulumJ p) Real.pi := by
      rw [← lockInCounterexamplePendulum_drivingPeriod]; exact periodic_pendulumJ p (by simp [p])
    have heig_p : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        (TauCeti.dysonSeriesLeft (pendulumJ p) Real.pi).map Complex.ofReal *ᵥ v =
          Complex.exp (s' * (Real.pi : ℂ)) • v := by
      rw [dysonSeriesLeft_map_ofReal (continuous_pendulumJ p) Real.pi,
        ← TauCeti.exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff_complex
          (continuous_map_ofReal (continuous_pendulumJ p)) (fun t ↦ by simp [hperP t])
          (Complex.exp (s' * (Real.pi : ℂ)))]
      exact ⟨ODE.floquetMode s' r', hY'_ne, hY'_ode, fun τ ↦ by
        rw [← lockInCounterexamplePendulum_drivingPeriod]
        exact ODE.floquetMode_add_period s' hr'_per τ⟩
    obtain ⟨w', hw'_ne, hw'_eig⟩ :=
      (exists_eigenvector_pendulumJ_iff_liouvilleJ p hperP (Complex.exp (s' * (Real.pi : ℂ)))).mp
        heig_p
    let lam' : ℂ :=
      Complex.exp ((p.cBar : ℂ) * (Real.pi : ℂ) / 2) * Complex.exp (s' * (Real.pi : ℂ))
    have hle_r : Real.exp ((p.cBar / 2 + s'.re) * Real.pi) ≤ liouvilleMonodromyRatio := by
      rw [show Real.exp ((p.cBar / 2 + s'.re) * Real.pi) = ‖lam'‖ by
        dsimp only [lam']; rw [← Complex.exp_add, Complex.norm_exp]; congr 1
        simp only [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]; ring]
      rcases liouvilleMonodromy_eigenvalues.2.2 lam' w' hw'_ne hw'_eig with h | h
      · rw [h, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
      · rw [h, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
        exact (inv_le_one_of_one_le₀ (by linarith [liouvilleMonodromyRatio_bounds.1])).trans
          (by linarith [liouvilleMonodromyRatio_bounds.1])
    have hre_bound : p.cBar / 2 + s'.re ≤ s_u := (le_div_iff₀ Real.pi_pos).mpr
      (by have := Real.log_le_log (Real.exp_pos _) hle_r; rwa [Real.log_exp] at this)
    rw [lockInCounterexamplePendulum_cBar] at hre_bound ⊢; linarith [hs_u.2]

end Papers.arxiv_2509_01805
