module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Darche, Raphaël Assier, Sébastien
   Guenneau, Bruno Lombard, Marie Touboul, "Scattering of transient waves by an interface with
   time-modulated jump conditions", arXiv:2503.23129 (v2), https://arxiv.org/abs/2503.23129.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2503_23129.FirstOrderESIM
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2503_23129.PointSource

/-!
# Bounded Amplification for Sinusoidally Modulated Interfaces

Boundedness of interface traces and scattered 1D wave fields for sinusoidally modulated compliance
or inertia interfaces (`arXiv:2503.23129v2`, Section 2.3 and Appendix C) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_23129.periodicMean`, `Papers.arxiv_2503_23129.duhamelSolution`,
  `Papers.arxiv_2503_23129.duhamel_linear_ode_Ici`,
  `Papers.arxiv_2503_23129.duhamel_linear_ode_Ici_of_continuousOn`,
  `Papers.arxiv_2503_23129.duhamel_linear_ode`,
  `Papers.arxiv_2503_23129.lemmaDuhamel_bounded_of_neg_mean`,
  `Papers.arxiv_2503_23129.lemmaDuhamel_bounded_of_neg_mean_of_continuousOn`,
  `Papers.arxiv_2503_23129.lemmaDuhamel_homogeneous_bounded_of_nonpos_mean`,
  `Papers.arxiv_2503_23129.lemmaDuhamel_zero_mean_counterexample`: Duhamel ODE representation,
  negative-mean boundedness, homogeneous nonpositive-mean boundedness, and zero-mean counterexample.
- `Papers.arxiv_2503_23129.auxFuncG`, `Papers.arxiv_2503_23129.auxFuncHCap`,
  `Papers.arxiv_2503_23129.auxFuncG_pos`: positivity of the auxiliary modulation function `𝔤`.
- `Papers.arxiv_2503_23129.modulationAuxF`, `Papers.arxiv_2503_23129.complianceOdeCoeffA`,
  `Papers.arxiv_2503_23129.periodicMean_modulationAuxF`,
  `Papers.arxiv_2503_23129.periodicMean_complianceOdeCoeffA_neg`,
  `Papers.arxiv_2503_23129.sinusoidal_compliance_ode_bounded`: Poisson-integral periodic mean,
  strictly negative mean damping rate `ā < 0`, and forward-time ODE boundedness.
- `Papers.arxiv_2503_23129.sinusoidal_compliance_scattered_fields_bounded`,
  `Papers.arxiv_2503_23129.sinusoidal_inertia_scattered_fields_bounded`,
  `Papers.arxiv_2503_23129.sinusoidal_compliance_pointSource_uniqueness_and_bounded`,
  `Papers.arxiv_2503_23129.sinusoidal_inertia_pointSource_uniqueness_and_bounded`,
  `Papers.arxiv_2503_23129.plexiglass_modulated_scattering_nondegenerate`,
  `Papers.arxiv_2503_23129.plexiglass_pointSource_uniqueness_nondegenerate`: constructive and
  universal distributional point-source uniqueness/boundedness theorems and Plexiglass witnesses.

## Source correspondence

- `crmeca-V2_clean.tex`, Section 2.3 (lines 361–370, `Proposition 2`) and Appendix C
  (`Eq. (C.2)`–`Eq. (C.3)`, lines 1267–1392).

## Formalization Notes

- Appendix C, `Lemma 1` (lines 1283–1300): for inhomogeneous bounded forcing `β`, boundedness
  on `[0, +∞)` requires strict negativity `ᾱ < 0` (`ᾱ = 0` allows unbounded growth,
  witnessed by `lemmaDuhamel_zero_mean_counterexample`), while `ᾱ ≤ 0` holds for `β = 0`.
- Appendix C (lines 1383–1392): the trigonometric evaluation of `f̄` yields `𝔤(ε_{Q_C}, ε_C)`
  rather than the transposed `𝔤(ε_C, ε_{Q_C})` (witnessed by
  `modulationAuxF_swapped_args_discrepancy`); since `𝔤 > 0` on `𝒟` in either argument order,
  `ā < 0` and `Proposition 2` hold unconditionally.
-/
public section
namespace Papers.arxiv_2503_23129
open Filter Topology MeasureTheory Set
/-- Mean value `(1 / T) ∫_0^T w(t) dt` of `w` over period `T`. -/
noncomputable def periodicMean (T : ℝ) (w : ℝ → ℝ) : ℝ := (1 / T) * ∫ t in (0 : ℝ)..T, w t
/-- Explicit integral formula for `periodicMean`. -/
theorem periodicMean_def (T : ℝ) (w : ℝ → ℝ) :
    periodicMean T w = (1 / T) * ∫ t in (0 : ℝ)..T, w t := by rfl
private theorem periodicMean_comp_mul_left {T Ω : ℝ} (hT : T ≠ 0) (hΩ : 0 < Ω) (g : ℝ → ℝ) :
    periodicMean (T / Ω) (fun t ↦ g (Ω * t)) = periodicMean T g := by
  rw [periodicMean, periodicMean, intervalIntegral.integral_comp_mul_left (f := g) hΩ.ne',
    mul_zero, mul_div_cancel₀ T hΩ.ne', smul_eq_mul, ← mul_assoc]; congr 1; field_simp [hT, hΩ.ne']
/-- Duhamel solution `e^{A(t)} (y₀ + ∫_0^t e^{-A(s)} β(s) ds)` (`A = ∫_0^t α`) of `y' = α y + β`. -/
noncomputable def duhamelSolution (α β : ℝ → ℝ) (y₀ t : ℝ) : ℝ :=
  Real.exp (∫ s in (0 : ℝ)..t, α s) *
    (y₀ + ∫ s in (0 : ℝ)..t, Real.exp (-(∫ r in (0 : ℝ)..s, α r)) * β s)
/-- Initial value `duhamelSolution α β y₀ 0 = y₀`. -/
@[simp] theorem duhamelSolution_zero (α β : ℝ → ℝ) (y₀ : ℝ) : duhamelSolution α β y₀ 0 = y₀ := by
  simp [duhamelSolution]
/-- For continuous `α` and `β`, `duhamelSolution α β y₀` solves `y' = α y + β` on `ℝ`. -/
theorem hasDerivAt_duhamelSolution {α β : ℝ → ℝ} (hα : Continuous α) (hβ : Continuous β)
    (y₀ t : ℝ) : HasDerivAt (duhamelSolution α β y₀) (α t * duhamelSolution α β y₀ t + β t) t := by
  let A : ℝ → ℝ := fun u ↦ ∫ r in (0 : ℝ)..u, α r
  have hA : ∀ s, HasDerivAt A (α s) s := fun s ↦ (hα.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hg : Continuous fun s ↦ Real.exp (-A s) * β s := (Real.continuous_exp.comp
    (Differentiable.continuous fun s ↦ (hA s).differentiableAt).neg).mul hβ
  have hint : HasDerivAt (fun s ↦ y₀ + ∫ r in (0 : ℝ)..s, Real.exp (-A r) * β r)
      (Real.exp (-A t) * β t) t := by simpa using ((hg.integral_hasStrictDerivAt 0 t).hasDerivAt
        |>.const_add y₀)
  refine (((hA t).exp).mul hint).congr_deriv ?_; have hexp : Real.exp (A t) * Real.exp (-A t) = 1 :=
    by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  dsimp only [duhamelSolution, A]; linear_combination β t * hexp
private theorem hasDerivAt_integrating_factor {α β y : ℝ → ℝ} (hα : Continuous α) {s : ℝ}
    (hy : HasDerivAt y (α s * y s + β s) s) : HasDerivAt (fun u ↦ Real.exp
      (-(∫ r in (0 : ℝ)..u, α r)) * y u) (Real.exp (-(∫ r in (0 : ℝ)..s, α r)) * β s) s :=
  ((((hα.integral_hasStrictDerivAt 0 s).hasDerivAt).neg.exp).mul hy).congr_deriv (by dsimp; ring)
/-- Duhamel integrating-factor representation on `[0, +∞)` for `y'(t) = α(t) y(t) + β(t)`. -/
theorem duhamel_linear_ode_Ici {α β y : ℝ → ℝ} (hα : Continuous α) (hβ : Continuous β)
    (hy : ∀ t ≥ 0, HasDerivWithinAt y (α t * y t + β t) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    y t = duhamelSolution α β (y 0) t := by
  rcases eq_or_lt_of_le ht with rfl | _; · simp
  have hA : Continuous fun s ↦ ∫ r in (0 : ℝ)..s, α r := Differentiable.continuous fun s ↦
    ((hα.integral_hasStrictDerivAt 0 s).hasDerivAt).differentiableAt
  have hF : ContinuousOn (fun s ↦ Real.exp (-(∫ r in (0 : ℝ)..s, α r)) * y s) (Icc 0 t) :=
    (Real.continuous_exp.comp hA.neg).continuousOn.mul fun s hs ↦
      (hy s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  rw [duhamelSolution, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF
    (fun s hs ↦ hasDerivAt_integrating_factor hα ((hy s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)))
    (((Real.continuous_exp.comp hA.neg).mul hβ).intervalIntegrable 0 t),
    intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul, add_sub_cancel, ← mul_assoc,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
/-- Global Duhamel integrating-factor representation on `ℝ` for `y'(t) = α(t) y(t) + β(t)`. -/
theorem duhamel_linear_ode {α β y : ℝ → ℝ} (hα : Continuous α) (hβ : Continuous β)
    (hy : ∀ t : ℝ, HasDerivAt y (α t * y t + β t) t) (t : ℝ) :
    y t = duhamelSolution α β (y 0) t := by
  have hA : Continuous fun s ↦ ∫ r in (0 : ℝ)..s, α r := Differentiable.continuous fun s ↦
    ((hα.integral_hasStrictDerivAt 0 s).hasDerivAt).differentiableAt
  rw [duhamelSolution, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦
    hasDerivAt_integrating_factor hα (hy s)) (((Real.continuous_exp.comp hA.neg).mul
      hβ).intervalIntegrable 0 t), intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul,
    add_sub_cancel, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
private theorem periodic_primitive_decomp {T : ℝ} (hT : 0 < T) {α : ℝ → ℝ} (hα : Continuous α)
    (hper : Function.Periodic α T) : ∃ P : ℝ → ℝ, ∃ C : ℝ, (∀ t : ℝ, |P t| ≤ C) ∧
      ∀ t : ℝ, (∫ s in (0 : ℝ)..t, α s) = P t + periodicMean T α * t := by
  let m := periodicMean T α; let q : ℝ → ℝ := fun s ↦ α s - m
  have hq_cont : Continuous q := hα.sub continuous_const
  have hq_per : Function.Periodic q T := fun s ↦ by dsimp only [q]; rw [hper s]
  have hq_int0 : ∫ s in (0 : ℝ)..T, q s = 0 := by
    rw [intervalIntegral.integral_sub (hα.intervalIntegrable 0 T)
      (continuous_const.intervalIntegrable 0 T), intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]; dsimp only [m, periodicMean]; field_simp [hT.ne']; ring
  let P := fun t ↦ ∫ s in (0 : ℝ)..t, q s; have hP_per : Function.Periodic P T := fun t ↦ by
    dsimp only [P]; rw [← intervalIntegral.integral_add_adjacent_intervals
      (hq_cont.intervalIntegrable 0 t) (hq_cont.intervalIntegrable t (t + T)),
      hq_per.intervalIntegral_add_eq t 0, zero_add, hq_int0, add_zero]
  have hP_cont : Continuous P := Differentiable.continuous fun s ↦
    ((hq_cont.integral_hasStrictDerivAt 0 s).hasDerivAt).differentiableAt
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
    (continuous_abs.comp hP_cont).continuousOn; refine ⟨P, |P t₀|, fun t ↦ ?_, fun t ↦ ?_⟩
  · let τ := Int.fract (t / T) * T; have ht_eq := Int.fract_div_mul_self_add_zsmul_eq T t hT.ne'
    exact (show P t = P τ by rw [← ht_eq, (hP_per.zsmul ⌊t / T⌋) τ]) ▸
      ht₀ (Ico_subset_Icc_self (Int.fract_div_mul_self_mem_Ico T t hT))
  · rw [intervalIntegral.integral_congr fun s _ ↦ (sub_add_cancel (α s) m).symm,
      intervalIntegral.integral_add (hq_cont.intervalIntegrable 0 t)
        (continuous_const.intervalIntegrable 0 t), intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_comm t m]
/-- Forward-time boundedness for `y' = α y + β` when `periodicMean T α < 0` and `β` is bounded. -/
theorem lemmaDuhamel_bounded_of_neg_mean {T : ℝ} (hT : 0 < T) {α β y : ℝ → ℝ}
    (hα : Continuous α) (hper : Function.Periodic α T) (hmean : periodicMean T α < 0)
    (hβ : Continuous β) (hβB : ∃ B : ℝ, ∀ t ≥ 0, |β t| ≤ B)
    (hy : ∀ t ≥ 0, HasDerivWithinAt y (α t * y t + β t) (Ici 0) t) : ∃ M, ∀ t ≥ 0, |y t| ≤ M := by
  obtain ⟨B₀, hB₀⟩ := hβB; let B := max B₀ 0; let μ := -periodicMean T α
  obtain ⟨P, C, hPC, hAdecomp⟩ := periodic_primitive_decomp hT hα hper
  have hμ : 0 < μ := neg_pos.mpr hmean; refine ⟨Real.exp C * |y 0| + B * Real.exp (2 * C) / μ, ?_⟩
  intro t ht; rw [duhamel_linear_ode_Ici hα hβ hy ht, duhamelSolution, mul_add,
    ← intervalIntegral.integral_const_mul]
  have hAt_le : (∫ s in (0 : ℝ)..t, α s) ≤ C := by
    rw [hAdecomp t]; linarith [mul_nonpos_of_nonpos_of_nonneg hmean.le ht, (abs_le.mp (hPC t)).2]
  have hterm1 : |Real.exp (∫ s in (0 : ℝ)..t, α s) * y 0| ≤ Real.exp C * |y 0| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr hAt_le) (abs_nonneg _)
  have hker : ∀ s ∈ Ioc 0 t, ‖Real.exp (∫ r in (0 : ℝ)..t, α r) *
      (Real.exp (-(∫ r in (0 : ℝ)..s, α r)) * β s)‖ ≤
      B * Real.exp (2 * C) * Real.exp (-μ * (t - s)) := fun s hs ↦ by
    rw [← mul_assoc, ← Real.exp_add, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : (∫ r in (0 : ℝ)..t, α r) + -(∫ r in (0 : ℝ)..s, α r) ≤ 2 * C + -μ * (t - s) := by
      rw [hAdecomp t, hAdecomp s]; linarith [(abs_le.mp (hPC t)).2, (abs_le.mp (hPC s)).1]
    exact (mul_le_mul (Real.exp_le_exp.mpr hexp_le) ((hB₀ s hs.1.le).trans (le_max_left _ _))
      (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by rw [Real.exp_add]; ring)
  have hexp_cont : Continuous fun s ↦ Real.exp (-μ * (t - s)) := by fun_prop
  have hexp_int : ∫ s in (0 : ℝ)..t, Real.exp (-μ * (t - s)) = (1 - Real.exp (-μ * t)) / μ := by
    have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun u ↦ Real.exp (-μ * (t - u)) / μ)
        (Real.exp (-μ * (t - s))) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun u ↦ -μ * (t - u)) μ s := by
        simpa using (((hasDerivAt_id s).const_sub t).const_mul (-μ))
      exact ((hlin.exp).div_const μ).congr_deriv (by field_simp [hμ.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hexp_cont.intervalIntegrable 0 t)]
    simp [sub_div]
  have hnorm := (intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht
    (Eventually.of_forall hker) ((hexp_cont.const_mul (B * Real.exp (2 * C))).intervalIntegrable
      0 t)).trans_eq (by rw [intervalIntegral.integral_const_mul, hexp_int])
  rw [Real.norm_eq_abs] at hnorm; have hle1 : (1 - Real.exp (-μ * t)) / μ ≤ 1 / μ :=
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-μ * t)]) hμ.le
  exact (abs_add_le _ _).trans (add_le_add hterm1 (hnorm.trans ((mul_le_mul_of_nonneg_left hle1
    (mul_nonneg (le_max_right B₀ 0) (Real.exp_pos _).le)).trans_eq (by ring))))
/-- Duhamel formula on `[0, b]` for `ContinuousOn` `y, β` solving `y' = α y + β` on `(0, b)`. -/
theorem duhamel_linear_ode_Icc_of_continuousOn {α β y : ℝ → ℝ} {b : ℝ}
    (hα : Continuous α) (hβ : ContinuousOn β (Icc 0 b)) (hyc : ContinuousOn y (Icc 0 b))
    (hy : ∀ t ∈ Ioo 0 b, HasDerivAt y (α t * y t + β t) t) {t : ℝ} (ht : t ∈ Icc 0 b) :
    y t = duhamelSolution α β (y 0) t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0; · simp
  have hA : Continuous fun s ↦ ∫ r in (0 : ℝ)..s, α r := Differentiable.continuous fun s ↦
    ((hα.integral_hasStrictDerivAt 0 s).hasDerivAt).differentiableAt
  have hsub : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2
  have hF : ContinuousOn (fun s ↦ Real.exp (-(∫ r in (0 : ℝ)..s, α r)) * y s) (Icc 0 t) :=
    (Real.continuous_exp.comp hA.neg).continuousOn.mul (hyc.mono hsub)
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-(∫ r in (0 : ℝ)..s, α r)) * β s)
      volume 0 t :=
    ((Real.continuous_exp.comp hA.neg).continuousOn.mul (hβ.mono hsub)).intervalIntegrable_of_Icc
      ht0.le
  rw [duhamelSolution, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0.le hF
    (fun s hs ↦ hasDerivAt_integrating_factor hα (hy s ⟨hs.1, hs.2.trans_le ht.2⟩)) hint,
    intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul, add_sub_cancel, ← mul_assoc,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
/-- Duhamel formula on `[0, +∞)` for `ContinuousOn` `y, β` solving `y' = α y + β` on `(0, +∞)`. -/
theorem duhamel_linear_ode_Ici_of_continuousOn {α β y : ℝ → ℝ} (hα : Continuous α)
    (hβ : ContinuousOn β (Ici 0)) (hyc : ContinuousOn y (Ici 0))
    (hy : ∀ t ∈ Ioi 0, HasDerivAt y (α t * y t + β t) t) {t : ℝ} (ht : 0 ≤ t) :
    y t = duhamelSolution α β (y 0) t :=
  duhamel_linear_ode_Icc_of_continuousOn hα (hβ.mono Icc_subset_Ici_self)
    (hyc.mono Icc_subset_Ici_self) (fun s hs ↦ hy s hs.1) ⟨ht, le_rfl⟩
/-- Forward-time boundedness for `ContinuousOn` forcing `β` and `ContinuousOn` solution `y`. -/
theorem lemmaDuhamel_bounded_of_neg_mean_of_continuousOn {T : ℝ} (hT : 0 < T) {α β y : ℝ → ℝ}
    (hα : Continuous α) (hper : Function.Periodic α T) (hmean : periodicMean T α < 0)
    (hβ : ContinuousOn β (Ici 0)) (hβB : ∃ B : ℝ, ∀ t ≥ 0, |β t| ≤ B)
    (hyc : ContinuousOn y (Ici 0)) (hy : ∀ t ∈ Ioi 0, HasDerivAt y (α t * y t + β t) t) :
    ∃ M, ∀ t ≥ 0, |y t| ≤ M := by
  obtain ⟨B₀, hB₀⟩ := hβB; let B := max B₀ 0; let μ := -periodicMean T α
  obtain ⟨P, C, hPC, hAdecomp⟩ := periodic_primitive_decomp hT hα hper
  have hμ : 0 < μ := neg_pos.mpr hmean; refine ⟨Real.exp C * |y 0| + B * Real.exp (2 * C) / μ, ?_⟩
  intro t ht; rw [duhamel_linear_ode_Ici_of_continuousOn hα hβ hyc hy ht, duhamelSolution, mul_add,
    ← intervalIntegral.integral_const_mul]
  have hAt_le : (∫ s in (0 : ℝ)..t, α s) ≤ C := by
    rw [hAdecomp t]; linarith [mul_nonpos_of_nonpos_of_nonneg hmean.le ht, (abs_le.mp (hPC t)).2]
  have hterm1 : |Real.exp (∫ s in (0 : ℝ)..t, α s) * y 0| ≤ Real.exp C * |y 0| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr hAt_le) (abs_nonneg _)
  have hker : ∀ s ∈ Ioc 0 t, ‖Real.exp (∫ r in (0 : ℝ)..t, α r) *
      (Real.exp (-(∫ r in (0 : ℝ)..s, α r)) * β s)‖ ≤
      B * Real.exp (2 * C) * Real.exp (-μ * (t - s)) := fun s hs ↦ by
    rw [← mul_assoc, ← Real.exp_add, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : (∫ r in (0 : ℝ)..t, α r) + -(∫ r in (0 : ℝ)..s, α r) ≤ 2 * C + -μ * (t - s) := by
      rw [hAdecomp t, hAdecomp s]; linarith [(abs_le.mp (hPC t)).2, (abs_le.mp (hPC s)).1]
    exact (mul_le_mul (Real.exp_le_exp.mpr hexp_le) ((hB₀ s hs.1.le).trans (le_max_left _ _))
      (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by rw [Real.exp_add]; ring)
  have hexp_cont : Continuous fun s ↦ Real.exp (-μ * (t - s)) := by fun_prop
  have hexp_int : ∫ s in (0 : ℝ)..t, Real.exp (-μ * (t - s)) = (1 - Real.exp (-μ * t)) / μ := by
    have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun u ↦ Real.exp (-μ * (t - u)) / μ)
        (Real.exp (-μ * (t - s))) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun u ↦ -μ * (t - u)) μ s := by
        simpa using (((hasDerivAt_id s).const_sub t).const_mul (-μ))
      exact ((hlin.exp).div_const μ).congr_deriv (by field_simp [hμ.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hexp_cont.intervalIntegrable 0 t)]
    simp [sub_div]
  have hnorm := (intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht
    (Eventually.of_forall hker) ((hexp_cont.const_mul (B * Real.exp (2 * C))).intervalIntegrable
      0 t)).trans_eq (by rw [intervalIntegral.integral_const_mul, hexp_int])
  rw [Real.norm_eq_abs] at hnorm; have hle1 : (1 - Real.exp (-μ * t)) / μ ≤ 1 / μ :=
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-μ * t)]) hμ.le
  exact (abs_add_le _ _).trans (add_le_add hterm1 (hnorm.trans ((mul_le_mul_of_nonneg_left hle1
    (mul_nonneg (le_max_right B₀ 0) (Real.exp_pos _).le)).trans_eq (by ring))))
private theorem periodicMean_shift {T : ℝ} {α : ℝ → ℝ} (_hα : Continuous α)
    (hper : Function.Periodic α T) (τ₀ : ℝ) :
    periodicMean T (fun u ↦ α (τ₀ + u)) = periodicMean T α := by
  simp only [periodicMean, intervalIntegral.integral_comp_add_left α τ₀]
  rw [add_zero, hper.intervalIntegral_add_eq τ₀ 0, zero_add]
private theorem duhamelSolution_eq_zero_of_le_zero {α β : ℝ → ℝ} (hβ0 : ∀ t ≤ 0, β t = 0)
    {t : ℝ} (ht : t ≤ 0) : duhamelSolution α β 0 t = 0 := by
  have hint0 : ∫ s in (0 : ℝ)..t, Real.exp (-(∫ r in (0 : ℝ)..s, α r)) * β s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]; · simp
    intro s hs; dsimp only; rw [uIcc_of_ge ht] at hs; rw [hβ0 s hs.2, mul_zero]
  rw [duhamelSolution, zero_add, hint0, mul_zero]
/-- Global boundedness on `ℝ` for causal `β` (`β = 0` on `(-∞, 0]`), `y 0 = 0`, and mean `< 0`. -/
theorem lemmaDuhamel_bounded_real_of_causal {T : ℝ} (hT : 0 < T) {α β y : ℝ → ℝ}
    (hα : Continuous α) (hper : Function.Periodic α T) (hmean : periodicMean T α < 0)
    (hβ : Continuous β) (hβB : ∃ B : ℝ, ∀ t ≥ 0, |β t| ≤ B) (hβ0 : ∀ t ≤ 0, β t = 0)
    (hy : ∀ t : ℝ, HasDerivAt y (α t * y t + β t) t) (hy0 : y 0 = 0) : ∃ M : ℝ, ∀ t, |y t| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := lemmaDuhamel_bounded_of_neg_mean hT hα hper hmean hβ hβB
    fun t _ ↦ (hy t).hasDerivWithinAt
  refine ⟨max M₀ 0, fun t ↦ if ht : 0 ≤ t then (hM₀ t ht).trans (le_max_left _ _) else ?_⟩
  rw [duhamel_linear_ode hα hβ hy t, hy0, duhamelSolution_eq_zero_of_le_zero hβ0 (le_of_not_ge ht),
    abs_zero]; exact le_max_right _ _
/-- Homogeneous boundedness on `[0, +∞)`: `periodicMean T α ≤ 0` keeps `y' = α y` bounded. -/
theorem lemmaDuhamel_homogeneous_bounded_of_nonpos_mean {T : ℝ} (hT : 0 < T) {α y : ℝ → ℝ}
    (hα : Continuous α) (hper : Function.Periodic α T) (hmean : periodicMean T α ≤ 0)
    (hy : ∀ t ≥ 0, HasDerivWithinAt y (α t * y t) (Ici 0) t) : ∃ M : ℝ, ∀ t ≥ 0, |y t| ≤ M := by
  obtain ⟨P, C, hPC, hAdecomp⟩ := periodic_primitive_decomp hT hα hper
  refine ⟨Real.exp C * |y 0|, fun t ht ↦ ?_⟩; rw [duhamel_linear_ode_Ici hα continuous_const
    (fun s hs ↦ by simpa using hy s hs :
      ∀ s ≥ 0, HasDerivWithinAt y (α s * y s + (fun _ ↦ (0 : ℝ)) s) (Ici 0) s) ht]
  simp only [duhamelSolution, mul_zero, intervalIntegral.integral_zero, add_zero, abs_mul,
    abs_of_pos (Real.exp_pos _)]; refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (abs_nonneg _); rw [hAdecomp t]
  linarith [mul_nonpos_of_nonpos_of_nonneg hmean ht, (abs_le.mp (hPC t)).2]
/-- Zero-mean counterexample: `α(t) = cos(2π t / T)` and `β = 1` yield unbounded `y` on `[0, ∞)`. -/
theorem lemmaDuhamel_zero_mean_counterexample {T : ℝ} (hT : 0 < T) :
    let α : ℝ → ℝ := fun t ↦ Real.cos (2 * Real.pi * t / T); let β : ℝ → ℝ := fun _ ↦ 1
    ContDiff ℝ ⊤ α ∧ Function.Periodic α T ∧ α (T / 2) ≠ α 0 ∧ periodicMean T α = 0 ∧
      (∀ t : ℝ, |β t| ≤ 1) ∧ ∃ y : ℝ → ℝ, y 0 = 0 ∧ (∀ t : ℝ, HasDerivAt y (α t * y t + β t) t) ∧
        (¬ ∃ M : ℝ, ∀ t ≥ 0, |y t| ≤ M) ∧ ¬ Bornology.IsBounded (Set.range y) := by
  intro α β; let ω := 2 * Real.pi / T; have hω : 0 < ω := div_pos (mul_pos two_pos Real.pi_pos) hT
  have hα_smooth : ContDiff ℝ ⊤ α := Real.contDiff_cos.comp
    ((contDiff_const.mul contDiff_id).div_const T)
  have hα_per : Function.Periodic α T := fun t ↦ by
    dsimp only [α]; rw [show 2 * Real.pi * (t + T) / T = 2 * Real.pi * t / T + 2 * Real.pi by
      field_simp [hT.ne'], Real.cos_add_two_pi]
  have hα_nonconst : α (T / 2) ≠ α 0 := by dsimp only [α]; rw [show 2 * Real.pi * (T / 2) / T =
    Real.pi by field_simp [hT.ne'], mul_zero, zero_div, Real.cos_pi, Real.cos_zero]; norm_num
  have hA_eval : ∀ t : ℝ, (∫ s in (0 : ℝ)..t, α s) = Real.sin (ω * t) / ω := fun t ↦ by
    have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun u ↦ Real.sin (ω * u) / ω) (α s) s := fun s _ ↦ by
      rw [show α s = Real.cos (ω * s) by dsimp [α, ω]; ring_nf]
      exact (((((hasDerivAt_id' s).const_mul ω).congr_deriv (mul_one ω)).sin).div_const
        ω).congr_deriv (by field_simp [hω.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hα_smooth.continuous.intervalIntegrable 0 t)]; simp
  have hα_mean : periodicMean T α = 0 := by rw [periodicMean, hA_eval T,
    show ω * T = 2 * Real.pi by dsimp [ω]; field_simp [hT.ne'], Real.sin_two_pi, zero_div, mul_zero]
  let y := duhamelSolution α β 0; have hy_grow : ∀ t ≥ 0, t * Real.exp (-(2 / ω)) ≤ y t := by
    intro t ht; dsimp only [y, duhamelSolution, β]; rw [zero_add]
    have h1 : Real.exp (-(1 / ω)) ≤ Real.exp (∫ s in (0 : ℝ)..t, α s) := by
      rw [hA_eval t, ← neg_div]; exact Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (Real.neg_one_le_sin (ω * t)) hω.le)
    have hcont : Continuous fun s ↦ Real.exp (-(∫ r in (0 : ℝ)..s, α r)) * 1 := by
      simp_rw [hA_eval, mul_one]; fun_prop
    have h2 : t * Real.exp (-(1 / ω)) ≤
        ∫ s in (0 : ℝ)..t, Real.exp (-(∫ r in (0 : ℝ)..s, α r)) * 1 := by
      rw [show t * Real.exp (-(1 / ω)) = ∫ _ in (0 : ℝ)..t, Real.exp (-(1 / ω)) by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]]
      exact intervalIntegral.integral_mono_on ht (continuous_const.intervalIntegrable 0 t)
        (hcont.intervalIntegrable 0 t) fun s _ ↦ by
          rw [hA_eval s, mul_one]; exact Real.exp_le_exp.mpr
            (neg_le_neg (div_le_div_of_nonneg_right (Real.sin_le_one _) hω.le))
    exact (by rw [mul_left_comm, ← Real.exp_add]; ring_nf :
      t * Real.exp (-(2 / ω)) = Real.exp (-(1 / ω)) * (t * Real.exp (-(1 / ω)))).trans_le
        (mul_le_mul h1 h2 (mul_nonneg ht (Real.exp_pos _).le) (Real.exp_pos _).le)
  have hunbdd : ¬ ∃ M : ℝ, ∀ t ≥ 0, |y t| ≤ M := fun ⟨M, hM⟩ ↦ by
    let c₀ := Real.exp (-(2 / ω)); have hc₀ : 0 < c₀ := Real.exp_pos _
    let t₁ := (max M 0 + 1) / c₀; have ht₁ : 0 ≤ t₁ := div_nonneg (by positivity) hc₀.le
    have hlow := hy_grow t₁ ht₁; dsimp only [t₁] at hlow; rw [div_mul_cancel₀ _ hc₀.ne'] at hlow
    linarith [(le_abs_self (y t₁)).trans ((hM t₁ ht₁).trans (le_max_left M 0))]
  have hrange : ¬ Bornology.IsBounded (Set.range y) := fun hbd ↦
    let ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hbd
    hunbdd ⟨R, fun t _ ↦ by simpa [Real.dist_eq] using hR (mem_range_self t)⟩
  exact ⟨hα_smooth, hα_per, hα_nonconst, hα_mean, fun _ ↦ by simp [β], y, duhamelSolution_zero
    α β 0, hasDerivAt_duhamelSolution hα_smooth.continuous continuous_const 0, hunbdd, hrange⟩
private theorem one_sub_sq_pos {x : ℝ} (h : |x| < 1) : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp h]
/-- Auxiliary two-variable function `𝔤(a, b) = 1 + (a / b) (√(1 - b²) - 1)`. -/
noncomputable def auxFuncG (a b : ℝ) : ℝ := 1 + (a / b) * (√(1 - b ^ 2) - 1)
/-- Signed perturbation `𝔥(a, b) = -(a / b) (1 - √(1 - b²))` satisfying `𝔤(a, b) = 1 + 𝔥(a, b)`. -/
noncomputable def auxFuncHSmall (a b : ℝ) : ℝ := -(a / b) * (1 - √(1 - b ^ 2))
/-- Even majorant `H(b) = (1 - √(1 - b²)) / |b|` bounding `|𝔥(a, b)|` for `|a| < 1`. -/
noncomputable def auxFuncHCap (b : ℝ) : ℝ := (1 - √(1 - b ^ 2)) / |b|
/-- Even symmetry `H(-b) = H(b)` of `auxFuncHCap`. -/
theorem auxFuncHCap_even (b : ℝ) : auxFuncHCap (-b) = auxFuncHCap b := by simp [auxFuncHCap]
/-- Exact derivative `H'(b) = (1 - √(1 - b²)) / (b² √(1 - b²))` for `0 < b < 1`. -/
theorem deriv_auxFuncHCap {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    deriv auxFuncHCap b = (1 - √(1 - b ^ 2)) / (b ^ 2 * √(1 - b ^ 2)) := by
  have h1mb2 := one_sub_sq_pos (abs_lt.mpr ⟨by linarith, hb1⟩); have hs := Real.sqrt_pos.mpr h1mb2
  have hpoly : HasDerivAt (fun x ↦ 1 - x ^ 2) (-(2 * b)) b := by
    simpa using (hasDerivAt_pow 2 b).const_sub 1
  have hev : auxFuncHCap =ᶠ[𝓝 b] fun x ↦ (1 - √(1 - x ^ 2)) / x := by
    filter_upwards [Ioi_mem_nhds hb0] with x hx; simp [auxFuncHCap, abs_of_pos hx]
  have hnum : HasDerivAt (fun x ↦ 1 - √(1 - x ^ 2)) (b / √(1 - b ^ 2)) b :=
    ((hpoly.sqrt h1mb2.ne').const_sub 1).congr_deriv (by field_simp [hs.ne'])
  refine (((hnum.div (hasDerivAt_id b) hb0.ne').congr_deriv ?_).congr_of_eventuallyEq hev).deriv
  dsimp only [id]; rw [div_eq_div_iff (sq_pos_of_pos hb0).ne' (mul_pos (sq_pos_of_pos hb0) hs).ne']
  field_simp [hs.ne']; nlinarith [Real.sq_sqrt h1mb2.le]
/-- Strict positivity `0 < H'(b)` of the derivative of `auxFuncHCap` on `(0, 1)`. -/
theorem deriv_auxFuncHCap_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : 0 < deriv auxFuncHCap b := by
  rw [deriv_auxFuncHCap hb0 hb1]; have h1mb2 := one_sub_sq_pos (abs_lt.mpr ⟨by linarith, hb1⟩)
  have hlt1 : √(1 - b ^ 2) < 1 := (Real.sqrt_lt_sqrt h1mb2.le (by nlinarith)).trans_eq Real.sqrt_one
  exact div_pos (sub_pos.mpr hlt1) (mul_pos (sq_pos_of_pos hb0) (Real.sqrt_pos.mpr h1mb2))
/-- Sharp two-sided bound `0 < H(b) < 1` for all `b ∈ (-1, 1) \ {0}`. -/
theorem auxFuncHCap_pos_and_lt_one {b : ℝ} (hb1 : |b| < 1) (hb0 : b ≠ 0) :
    0 < auxFuncHCap b ∧ auxFuncHCap b < 1 := by
  have habs := abs_pos.mpr hb0; have h1mb2 := one_sub_sq_pos hb1; have hs := Real.sqrt_pos.mpr h1mb2
  have hid : auxFuncHCap b = |b| / (1 + √(1 - b ^ 2)) := by
    rw [auxFuncHCap, div_eq_div_iff habs.ne' (by linarith)]; nlinarith [Real.sq_sqrt h1mb2.le,
      sq_abs b]
  rw [hid]; exact ⟨div_pos habs (by linarith), (div_lt_self habs (by linarith)).trans hb1⟩
/-- Strict positivity `0 < 𝔤(a, b)` for all `|a| < 1`, `|b| < 1`, and `b ≠ 0`. -/
theorem auxFuncG_pos {a b : ℝ} (ha : |a| < 1) (hb1 : |b| < 1) (hb0 : b ≠ 0) : 0 < auxFuncG a b := by
  obtain ⟨hH0, hH1⟩ := auxFuncHCap_pos_and_lt_one hb1 hb0
  have hlt1 : √(1 - b ^ 2) < 1 := (Real.sqrt_lt_sqrt (one_sub_sq_pos hb1).le
    (by nlinarith [sq_pos_of_ne_zero hb0])).trans_eq Real.sqrt_one
  have habs : |auxFuncHSmall a b| < 1 := by
    rw [auxFuncHSmall, abs_mul, abs_neg, abs_div, abs_of_pos (sub_pos.mpr hlt1),
      div_mul_eq_mul_div, mul_div_assoc, ← auxFuncHCap]
    exact (mul_lt_mul'' ha hH1 (abs_nonneg a) hH0.le).trans_eq (one_mul 1)
  have hdecomp : auxFuncG a b = 1 + auxFuncHSmall a b := by dsimp [auxFuncG, auxFuncHSmall]; ring
  linarith [hdecomp, (abs_lt.mp habs).1]
/-- Exact period integral `∫_0^{2π} (1 + ε sin s)⁻¹ ds = 2π / √(1 - ε²)` for `|ε| < 1`. -/
theorem integral_inv_one_add_mul_sin {ε : ℝ} (hε : |ε| < 1) :
    (∫ s in (0 : ℝ)..(2 * Real.pi), (1 + ε * Real.sin s)⁻¹) = 2 * Real.pi / √(1 - ε ^ 2) := by
  have h1me2 := one_sub_sq_pos hε; let q := √(1 - ε ^ 2)
  have hq := Real.sqrt_pos.mpr h1me2; have hq_sq := Real.sq_sqrt h1me2.le; let r := -ε / (1 + q)
  have hr_abs : |r| < 1 := by
    dsimp only [r]; rw [abs_div, abs_neg, abs_of_pos (by linarith : 0 < 1 + q)]
    exact (div_le_self (abs_nonneg ε) (by linarith)).trans_lt hε
  let w : ℂ := (r : ℂ) * Complex.I; have hw : w ∈ Metric.ball (0 : ℂ) 1 := by simpa [w] using hr_abs
  have hpoisson := (diffContOnCl_const (c := (1 : ℂ))).circleAverage_poissonKernel_smul hw
  have hkern : ∀ θ : ℝ, poissonKernel 0 w (circleMap 0 1 θ) = q * (1 + ε * Real.sin θ)⁻¹ := by
    intro θ; rw [poissonKernel_def, sub_zero, sub_zero, norm_circleMap_zero, abs_one, one_pow]
    have hznorm : ‖circleMap 0 1 θ - w‖ ^ 2 = 1 + r ^ 2 - 2 * r * Real.sin θ := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [circleMap, zero_add, one_mul, w, Complex.exp_ofReal_mul_I, Complex.sub_re,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.sub_im,
        Complex.add_im, Complex.mul_im, zero_add]; linear_combination Real.cos_sq_add_sin_sq θ
    have hpos_sin := one_add_mul_sin_pos hε θ; have h1pq : 1 + q ≠ 0 := by linarith
    have hnum : 1 - r ^ 2 = 2 * q / (1 + q) := by
      dsimp only [r]; field_simp [h1pq]; linear_combination -hq_sq
    have hden : 1 + r ^ 2 - 2 * r * Real.sin θ = (2 / (1 + q)) * (1 + ε * Real.sin θ) := by
      dsimp only [r]; field_simp [h1pq]; linear_combination hq_sq
    rw [show ‖w‖ ^ 2 = r ^ 2 by simp [w, sq_abs], hznorm, hnum, hden]
    field_simp [h1pq, hpos_sin.ne']
  have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (poissonKernel 0 w • fun _ : ℂ ↦ (1 : ℂ)) (circleMap 0 1 θ)) =
      ((q * ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 + ε * Real.sin θ)⁻¹ : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun θ _ ↦ by simp [hkern θ]
  rw [Real.circleAverage_def, hint_eq, Complex.real_smul, ← Complex.ofReal_mul] at hpoisson
  have hre : (2 * Real.pi)⁻¹ * (q * ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 + ε * Real.sin θ)⁻¹) = 1 :=
    by simpa using congrArg Complex.re hpoisson
  field_simp [mul_ne_zero two_ne_zero Real.pi_ne_zero, hq.ne'] at hre ⊢; linarith
/-- Exact period integral `∫_0^{2π} cos s / (1 + ε sin s) ds = 0` for `|ε| < 1`. -/
theorem integral_cos_div_one_add_mul_sin {ε : ℝ} (hε : |ε| < 1) :
    (∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos s / (1 + ε * Real.sin s)) = 0 := by
  rcases eq_or_ne ε 0 with rfl | hε0
  · simp only [zero_mul, add_zero, div_one]; rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ Real.hasDerivAt_sin s) (Real.continuous_cos.intervalIntegrable _ _)]; simp
  · have hd : ∀ s ∈ uIcc 0 (2 * Real.pi), HasDerivAt (fun u ↦ Real.log (1 + ε * Real.sin u) / ε)
        (Real.cos s / (1 + ε * Real.sin s)) s := fun s _ ↦ by
      have hpos := (one_add_mul_sin_pos hε s).ne'
      have hinner : HasDerivAt (fun u ↦ 1 + ε * Real.sin u) (ε * Real.cos s) s := by
        simpa using ((Real.hasDerivAt_sin s).const_mul ε).const_add 1
      exact ((hinner.log hpos).div_const ε).congr_deriv (by field_simp [hε0, hpos])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.div (continuous_const.add (continuous_const.mul Real.continuous_sin))
        fun s ↦ (one_add_mul_sin_pos hε s).ne').intervalIntegrable 0 (2 * Real.pi))]; simp
/-- Exact period integral `∫_0^{2π} sin s / (1 + ε sin s) ds` for `|ε| < 1` and `ε ≠ 0`. -/
theorem integral_sin_div_one_add_mul_sin {ε : ℝ} (hε : |ε| < 1) (hε0 : ε ≠ 0) :
    (∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin s / (1 + ε * Real.sin s)) =
      (2 * Real.pi / ε) * (1 - 1 / √(1 - ε ^ 2)) := by
  have hcongr : (fun s ↦ Real.sin s / (1 + ε * Real.sin s)) =
      fun s ↦ ε⁻¹ * (1 - (1 + ε * Real.sin s)⁻¹) := funext fun s ↦ by
    have hpos := (one_add_mul_sin_pos hε s).ne'
    rw [div_eq_iff hpos, mul_assoc, sub_mul, one_mul, inv_mul_cancel₀ hpos]; field_simp [hε0]; ring
  have hint_inv : IntervalIntegrable (fun s ↦ (1 + ε * Real.sin s)⁻¹) volume 0 (2 * Real.pi) :=
    ((continuous_const.add (continuous_const.mul Real.continuous_sin)).inv₀
      fun s ↦ (one_add_mul_sin_pos hε s).ne').intervalIntegrable _ _
  rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _) hint_inv, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_one, integral_inv_one_add_mul_sin hε]; ring
/-- Dimensionless periodic factor `f(t)` for sinusoidal compliance and dissipation modulation. -/
noncomputable def modulationAuxF (Z C₀ QC₀ εC εQC Ω t : ℝ) : ℝ :=
  (2 + Z * QC₀ + Z * C₀ * εC * Ω * Real.cos (Ω * t) + Z * QC₀ * εQC * Real.sin (Ω * t)) /
    (1 + εC * Real.sin (Ω * t))
/-- Homogeneous ODE coefficient `a(t) = -(1 / (Z 𝒞₀)) f(t)` for compliance modulation. -/
noncomputable def complianceOdeCoeffA (Z C₀ QC₀ εC εQC Ω t : ℝ) : ℝ :=
  -(1 / (Z * C₀)) * modulationAuxF Z C₀ QC₀ εC εQC Ω t
/-- Equivalence between `complianceOdeCoeffA` and `-(1 / Z) (2 + Z (𝒞'(t) + 𝒬_C(t))) / 𝒞(t)`. -/
theorem complianceOdeCoeffA_eq_deriv_form {Z C₀ : ℝ} (hZ : Z ≠ 0) (hC₀ : C₀ ≠ 0)
    (QC₀ εC εQC Ω t : ℝ) : complianceOdeCoeffA Z C₀ QC₀ εC εQC Ω t = -(1 / Z) *
      ((2 + Z * (deriv (sinusoidalProfile C₀ εC Ω) t + sinusoidalProfile QC₀ εQC Ω t)) /
        sinusoidalProfile C₀ εC Ω t) := by
  have hd : HasDerivAt (sinusoidalProfile C₀ εC Ω) (C₀ * εC * Ω * Real.cos (Ω * t)) t := by
    rw [funext (sinusoidalProfile_apply C₀ εC Ω)]
    have hlin : HasDerivAt (fun s : ℝ ↦ Ω * s) Ω t := by simpa using (hasDerivAt_id t).const_mul Ω
    exact ((((hlin.sin).const_mul εC).const_add 1).const_mul C₀).congr_deriv (by ring)
  rw [hd.deriv, sinusoidalProfile_apply, sinusoidalProfile_apply, complianceOdeCoeffA,
    modulationAuxF]; by_cases hden : 1 + εC * Real.sin (Ω * t) = 0; · simp [hden]
  field_simp [hZ, hC₀, hden]; ring
private theorem continuous_complianceOdeCoeffA (Z C₀ QC₀ : ℝ) {εC : ℝ} (hεC : |εC| < 1)
    (εQC Ω : ℝ) : Continuous (complianceOdeCoeffA Z C₀ QC₀ εC εQC Ω) := by
  unfold complianceOdeCoeffA modulationAuxF; exact continuous_const.mul (Continuous.div
    (by fun_prop) (by fun_prop) fun t ↦ (one_add_mul_sin_pos hεC (Ω * t)).ne')
private theorem periodic_complianceOdeCoeffA (Z C₀ QC₀ εC εQC : ℝ) {Ω : ℝ} (hΩ : Ω ≠ 0) :
    Function.Periodic (complianceOdeCoeffA Z C₀ QC₀ εC εQC Ω) (2 * Real.pi / Ω) := fun t ↦ by
  unfold complianceOdeCoeffA modulationAuxF; rw [show Ω * (t + 2 * Real.pi / Ω) =
    Ω * t + 2 * Real.pi by field_simp [hΩ], Real.sin_add_two_pi, Real.cos_add_two_pi]
/-- Exact periodic mean `periodicMean (2π / Ω) f = 2 + Z QC₀` when `εC = 0`. -/
theorem periodicMean_modulationAuxF_zero (Z C₀ QC₀ εQC : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    periodicMean (2 * Real.pi / Ω) (modulationAuxF Z C₀ QC₀ 0 εQC Ω) = 2 + Z * QC₀ := by
  have hpi := mul_ne_zero (two_ne_zero (α := ℝ)) Real.pi_ne_zero
  let g : ℝ → ℝ := fun s ↦ 2 + Z * QC₀ + Z * QC₀ * εQC * Real.sin s
  rw [show modulationAuxF Z C₀ QC₀ 0 εQC Ω = fun t ↦ g (Ω * t) by ext t; simp [modulationAuxF, g],
    periodicMean_comp_mul_left (g := g) hpi hΩ, periodicMean]
  have hd : ∀ s ∈ uIcc 0 (2 * Real.pi),
      HasDerivAt (fun u ↦ (2 + Z * QC₀) * u - Z * QC₀ * εQC * Real.cos u) (g s) s := fun s _ ↦
    (((hasDerivAt_id' s).const_mul (2 + Z * QC₀)).sub
      ((Real.hasDerivAt_cos s).const_mul (Z * QC₀ * εQC))).congr_deriv (by dsimp [g]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous g)
    |>.intervalIntegrable _ _)]; simp only [Real.cos_two_pi, Real.cos_zero]; field_simp [hpi]; ring
/-- Exact periodic mean `(2 + Z QC₀ 𝔤(εQC, εC)) / √(1 - εC²)` for `|εC| < 1, εC ≠ 0, Ω > 0`. -/
theorem periodicMean_modulationAuxF (Z C₀ QC₀ : ℝ) {εC : ℝ} (hεC : |εC| < 1) (hεC0 : εC ≠ 0)
    (εQC : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) : periodicMean (2 * Real.pi / Ω)
      (modulationAuxF Z C₀ QC₀ εC εQC Ω) = (2 + Z * QC₀ * auxFuncG εQC εC) / √(1 - εC ^ 2) := by
  let π2 := 2 * Real.pi; have hpi : π2 ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  let g : ℝ → ℝ := fun s ↦ (2 + Z * QC₀) * (1 + εC * Real.sin s)⁻¹ +
    (Z * C₀ * εC * Ω) * (Real.cos s / (1 + εC * Real.sin s)) +
    (Z * QC₀ * εQC) * (Real.sin s / (1 + εC * Real.sin s))
  rw [show modulationAuxF Z C₀ QC₀ εC εQC Ω = fun t ↦ g (Ω * t) by
      ext t; dsimp only [modulationAuxF, g]; ring,
    periodicMean_comp_mul_left (g := g) hpi hΩ, periodicMean]
  have hden : Continuous fun s ↦ 1 + εC * Real.sin s := by fun_prop
  have hne : ∀ s, 1 + εC * Real.sin s ≠ 0 := fun s ↦ (one_add_mul_sin_pos hεC s).ne'
  have hi1 : IntervalIntegrable (fun s ↦ (2 + Z * QC₀) * (1 + εC * Real.sin s)⁻¹) volume 0 π2 :=
    ((hden.inv₀ hne).const_mul _).intervalIntegrable 0 π2
  have hi2 : IntervalIntegrable (fun s ↦ Z * C₀ * εC * Ω * (Real.cos s / (1 + εC * Real.sin s)))
      volume 0 π2 := ((Real.continuous_cos.div hden hne).const_mul _).intervalIntegrable 0 π2
  have hi3 : IntervalIntegrable (fun s ↦ Z * QC₀ * εQC * (Real.sin s / (1 + εC * Real.sin s)))
      volume 0 π2 := ((Real.continuous_sin.div hden hne).const_mul _).intervalIntegrable 0 π2
  dsimp only [g, π2] at hi1 hi2 hi3 ⊢; rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_inv_one_add_mul_sin hεC, integral_cos_div_one_add_mul_sin hεC,
    integral_sin_div_one_add_mul_sin hεC hεC0, auxFuncG]
  field_simp [hpi, hεC0, (Real.sqrt_pos.mpr (one_sub_sq_pos hεC)).ne']; ring
/-- Discrepancy at `Z = 1, QC₀ = 1, εC = 3/5, εQC = 1/2`: mean is `85 / 24`, not transposed `𝔤`. -/
theorem modulationAuxF_swapped_args_discrepancy (C₀ : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    periodicMean (2 * Real.pi / Ω) (modulationAuxF 1 C₀ 1 (3 / 5) (1 / 2) Ω) = 85 / 24 ∧
      periodicMean (2 * Real.pi / Ω) (modulationAuxF 1 C₀ 1 (3 / 5) (1 / 2) Ω) ≠
        (2 + auxFuncG (3 / 5) (1 / 2)) / √(1 - (3 / 5 : ℝ) ^ 2) := by
  have hsqrt45 : √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hval : periodicMean (2 * Real.pi / Ω) (modulationAuxF 1 C₀ 1 (3 / 5) (1 / 2) Ω) = 85 / 24 :=
    (periodicMean_modulationAuxF 1 C₀ 1 (by norm_num) (by norm_num) (1 / 2) hΩ).trans
      (by rw [auxFuncG, hsqrt45]; norm_num)
  refine ⟨hval, fun heq ↦ ?_⟩; rw [hval, hsqrt45, auxFuncG,
    show (1 - (1 / 2 : ℝ) ^ 2) = 3 / (2 : ℝ) ^ 2 by norm_num, Real.sqrt_div (by norm_num),
    Real.sqrt_sq (by norm_num)] at heq
  have hsq : (18 * √3) ^ 2 = (31 : ℝ) ^ 2 := congrArg (· ^ 2) (by linarith : 18 * √3 = 31)
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
/-- Strict negativity `periodicMean (2π / Ω) a < 0` for `Z, C₀, Ω > 0`, `QC₀ ≥ 0`, `|ε| < 1`. -/
theorem periodicMean_complianceOdeCoeffA_neg {Z C₀ QC₀ εC εQC Ω : ℝ} (hZ : 0 < Z) (hC₀ : 0 < C₀)
    (hQC₀ : 0 ≤ QC₀) (hεC : |εC| < 1) (hεQC : |εQC| < 1) (hΩ : 0 < Ω) :
    periodicMean (2 * Real.pi / Ω) (complianceOdeCoeffA Z C₀ QC₀ εC εQC Ω) < 0 := by
  rw [show periodicMean (2 * Real.pi / Ω) (complianceOdeCoeffA Z C₀ QC₀ εC εQC Ω) =
      -(1 / (Z * C₀)) * periodicMean (2 * Real.pi / Ω) (modulationAuxF Z C₀ QC₀ εC εQC Ω) by
    unfold complianceOdeCoeffA; rw [periodicMean, periodicMean, intervalIntegral.integral_const_mul]
    ring]; refine mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos one_pos (mul_pos hZ hC₀))) ?_
  rcases eq_or_ne εC 0 with rfl | hεC0
  · rw [periodicMean_modulationAuxF_zero Z C₀ QC₀ εQC hΩ]; linarith [mul_nonneg hZ.le hQC₀]
  · rw [periodicMean_modulationAuxF Z C₀ QC₀ hεC hεC0 εQC hΩ]; have hg := auxFuncG_pos hεQC hεC hεC0
    exact div_pos (by linarith [mul_nonneg (mul_nonneg hZ.le hQC₀) hg.le])
      (Real.sqrt_pos.mpr (one_sub_sq_pos hεC))
/-- Free-space incident velocity field radiated by `F(x, t) = δ(x - x_s) S(t)` in `(ρ, c)`. -/
noncomputable def incidentPointSourceVel (ρ c x_s : ℝ) (S : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if x < x_s then S (t - (x_s - x) / c) / (2 * (ρ * c)) else S (t - (x - x_s) / c) / (2 * (ρ * c))
/-- Free-space incident stress field radiated by `F(x, t) = δ(x - x_s) S(t)` in `(ρ, c)`. -/
noncomputable def incidentPointSourceStress (c x_s : ℝ) (S : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if x < x_s then S (t - (x_s - x) / c) / 2 else -S (t - (x - x_s) / c) / 2
/-- Scattered velocity field on `(ℝ \ {x₀}) × ℝ` for compliance interface `x₀` (`ℳ = 𝒬_M = 0`). -/
noncomputable def scatteredPointSourceVel (ρ c x₀ x_s : ℝ) (S vPlus : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if x < x₀ then -(vPlus (t - (x₀ - x) / c) - S (t - (x₀ - x) / c - (x₀ - x_s) / c) / (2 * (ρ * c)))
  else vPlus (t - (x - x₀) / c) - S (t - (x - x₀) / c - (x₀ - x_s) / c) / (2 * (ρ * c))
/-- Scattered stress field on `(ℝ \ {x₀}) × ℝ` for compliance interface `x₀` (`ℳ = 𝒬_M = 0`). -/
noncomputable def scatteredPointSourceStress (ρ c x₀ x_s : ℝ) (S vPlus : ℝ → ℝ) (x t : ℝ) : ℝ :=
  -(ρ * c) * if x < x₀ then
    vPlus (t - (x₀ - x) / c) - S (t - (x₀ - x) / c - (x₀ - x_s) / c) / (2 * (ρ * c))
  else vPlus (t - (x - x₀) / c) - S (t - (x - x₀) / c - (x₀ - x_s) / c) / (2 * (ρ * c))
private theorem incidentVel_eq_outWave (ρ c x_s : ℝ) (S : ℝ → ℝ) : incidentPointSourceVel ρ c x_s
    S = outWave c x_s (fun τ ↦ S τ / (2 * (ρ * c))) (fun τ ↦ S τ / (2 * (ρ * c))) := by
  ext x t; simp only [incidentPointSourceVel, outWave_apply]
private theorem incidentStress_eq_outWave (c x_s : ℝ) (S : ℝ → ℝ) : incidentPointSourceStress c x_s
    S = outWave c x_s (fun τ ↦ S τ / 2) (fun τ ↦ -S τ / 2) := by
  ext x t; simp only [incidentPointSourceStress, outWave_apply]
private theorem sinusoidalProfile_lower_bound {X₀ ε : ℝ} (hX₀ : 0 < X₀) (Ω t : ℝ) :
    X₀ * (1 - |ε|) ≤ sinusoidalProfile X₀ ε Ω t := by
  rw [sinusoidalProfile_apply]; have h1 : |ε * Real.sin (Ω * t)| ≤ |ε| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg ε) (Real.abs_sin_le_one _)
  exact mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (ε * Real.sin (Ω * t))]) hX₀.le
private theorem differentiable_sinusoidalProfile (X₀ ε Ω : ℝ) :
    Differentiable ℝ (sinusoidalProfile X₀ ε Ω) := by
  rw [funext (sinusoidalProfile_apply X₀ ε Ω)]; fun_prop
private theorem continuous_sinusoidalProfile (X₀ ε Ω : ℝ) :
    Continuous (sinusoidalProfile X₀ ε Ω) := (differentiable_sinusoidalProfile X₀ ε Ω).continuous
/-- Forward-time boundedness for `y'(t) = a(t) y(t) - S(t) / (Z 𝒞(t))` on `[0, +∞)`. -/
theorem sinusoidal_compliance_ode_bounded {Z C₀ QC₀ εC εQC Ω : ℝ}
    (hZ : 0 < Z) (hC₀ : 0 < C₀) (hQC₀ : 0 ≤ QC₀) (hεC : |εC| < 1) (hεQC : |εQC| < 1)
    (hΩ : 0 < Ω) {S y : ℝ → ℝ} (hS : Continuous S) (hSB : ∃ B : ℝ, ∀ t ≥ 0, |S t| ≤ B)
    (hy : ∀ t ≥ 0, HasDerivWithinAt y (complianceOdeCoeffA Z C₀ QC₀ εC εQC Ω t * y t -
      (1 / Z) * (S t / sinusoidalProfile C₀ εC Ω t)) (Ici 0) t) : ∃ M : ℝ, ∀ t ≥ 0, |y t| ≤ M := by
  obtain ⟨B₀, hB₀⟩ := hSB; let B := max B₀ 0
  let β := fun t ↦ -(S t / (Z * sinusoidalProfile C₀ εC Ω t))
  have hβ_cont : Continuous β := Continuous.neg (hS.div
    (continuous_const.mul (continuous_sinusoidalProfile C₀ εC Ω))
    fun t ↦ mul_ne_zero hZ.ne' (sinusoidalProfile_pos hC₀ hεC Ω t).ne')
  have hβ_bdd : ∃ K : ℝ, ∀ t ≥ 0, |β t| ≤ K := ⟨B / (Z * (C₀ * (1 - |εC|))), fun t ht ↦ by
    have hCp := sinusoidalProfile_pos hC₀ hεC Ω t; dsimp only [β]
    rw [abs_neg, abs_div, abs_of_pos (mul_pos hZ hCp)]
    exact div_le_div₀ (le_max_right B₀ 0) ((hB₀ t ht).trans (le_max_left B₀ 0))
      (mul_pos hZ (mul_pos hC₀ (sub_pos.mpr hεC)))
      (mul_le_mul_of_nonneg_left (sinusoidalProfile_lower_bound hC₀ Ω t) hZ.le)⟩
  exact lemmaDuhamel_bounded_of_neg_mean (div_pos (mul_pos two_pos Real.pi_pos) hΩ)
    (continuous_complianceOdeCoeffA Z C₀ QC₀ hεC εQC Ω)
    (periodic_complianceOdeCoeffA Z C₀ QC₀ εC εQC hΩ.ne')
    (periodicMean_complianceOdeCoeffA_neg hZ hC₀ hQC₀ hεC hεQC hΩ) hβ_cont hβ_bdd
    fun t ht ↦ (hy t ht).congr_deriv (by dsimp only [β]; ring)
private theorem causal_sinusoidal_ode_solution {Zeff X₀ QX₀ εX εQX Ω τ₀ κ : ℝ} (hZ : 0 < Zeff)
    (hX₀ : 0 < X₀) (hQX₀ : 0 ≤ QX₀) (hεX : |εX| < 1) (hεQX : |εQX| < 1) (hΩ : 0 < Ω) (hτ₀ : 0 < τ₀)
    (hκ : κ ≠ 0) {S : ℝ → ℝ} (hS : Continuous S) (hS0 : ∀ t ≤ 0, S t = 0)
    (hSB : ∃ B : ℝ, ∀ t ≥ 0, |S t| ≤ B) :
    let α := complianceOdeCoeffA Zeff X₀ QX₀ εX εQX Ω
    let β := fun t ↦ S (t - τ₀) / (κ * sinusoidalProfile X₀ εX Ω t)
    ∃ y : ℝ → ℝ, y 0 = 0 ∧ (∀ t : ℝ, HasDerivAt y (α t * y t + β t) t) ∧
      (∀ t ≤ 0, y t = 0) ∧ (∃ M : ℝ, ∀ t : ℝ, |y t| ≤ M) ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |S t| ≤ B := by
  intro α β; obtain ⟨B₀, hB₀⟩ := hSB; let B := max B₀ 0
  have hS_all : ∀ t : ℝ, |S t| ≤ B := fun t ↦ if ht : t ≤ 0 then by
      rw [hS0 t ht, abs_zero]; exact le_max_right _ _
    else (hB₀ t (le_of_not_ge ht)).trans (le_max_left _ _)
  have hβ_cont : Continuous β := (hS.comp (continuous_id.sub continuous_const)).div
    (continuous_const.mul (continuous_sinusoidalProfile X₀ εX Ω))
    fun t ↦ mul_ne_zero hκ (sinusoidalProfile_pos hX₀ hεX Ω t).ne'
  have hy_ode := hasDerivAt_duhamelSolution
    (continuous_complianceOdeCoeffA Zeff X₀ QX₀ hεX εQX Ω) hβ_cont 0
  have hy0_le := fun t (ht : t ≤ 0) ↦ duhamelSolution_eq_zero_of_le_zero (α := α) (β := β)
    (fun s hs ↦ by dsimp only [β]; rw [hS0 _ (by linarith), zero_div]) ht
  obtain ⟨M₀, hM₀⟩ := sinusoidal_compliance_ode_bounded hZ hX₀ hQX₀ hεX hεQX hΩ
    (S := fun t ↦ -(Zeff / κ) * S (t - τ₀)) (by fun_prop) ⟨|-(Zeff / κ)| * B, fun t _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hS_all _) (abs_nonneg _)⟩ fun t _ ↦
    ((hy_ode t).congr_deriv (by dsimp [α, β]; field_simp [hZ.ne', hκ]; ring)).hasDerivWithinAt
  exact ⟨duhamelSolution α β 0, duhamelSolution_zero α β 0, hy_ode, hy0_le,
    ⟨max M₀ 0, fun t ↦ if ht : 0 ≤ t then (hM₀ t ht).trans (le_max_left _ _)
      else by rw [hy0_le t (le_of_not_ge ht), abs_zero]; exact le_max_right _ _⟩,
    B, le_max_right B₀ 0, hS_all⟩
/-- Spatial-temporal boundedness for point-source scattering by sinusoidal compliance interface. -/
theorem sinusoidal_compliance_scattered_fields_bounded {ρ c x₀ x_s C₀ QC₀ εC εQC Ω : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hxs : x_s < x₀) (hC₀ : 0 < C₀) (hQC₀ : 0 ≤ QC₀)
    (hεC : |εC| < 1) (hεQC : |εQC| < 1) (hΩ : 0 < Ω) {S : ℝ → ℝ}
    (hS : Differentiable ℝ S) (hS0 : ∀ t ≤ 0, S t = 0) (hSB : ∃ B : ℝ, ∀ t ≥ 0, |S t| ≤ B) :
    let I := sinusoidalInterfaceModulation C₀ 0 QC₀ 0 εC 0 εQC 0 Ω
      hC₀.le le_rfl hQC₀ le_rfl hεC (by norm_num) hεQC (by norm_num)
    ∃ vPlus : ℝ → ℝ, vPlus 0 = 0 ∧ (∃ M : ℝ, ∀ t : ℝ, |vPlus t| ≤ M) ∧
      (∀ t : ℝ, HasDerivAt vPlus (complianceOdeCoeffA (ρ * c) C₀ QC₀ εC εQC Ω t * vPlus t +
        S (t - (x₀ - x_s) / c) / ((ρ * c) ^ 2 * sinusoidalProfile C₀ εC Ω t)) t) ∧
      (∀ x : ℝ, scatteredPointSourceVel ρ c x₀ x_s S vPlus x 0 = 0 ∧
        scatteredPointSourceStress ρ c x₀ x_s S vPlus x 0 = 0) ∧
      IsWaveFieldOffOn (homogeneousMedium ρ c hρ hc) x₀ (Ioi 0) (fun _ _ ↦ 0)
        (scatteredPointSourceVel ρ c x₀ x_s S vPlus) (scatteredPointSourceStress ρ c x₀ x_s S vPlus)
      ∧ (∀ t ∈ Ioi (0 : ℝ), HasModulatedJumpAt I x₀
          (fun x s ↦ incidentPointSourceVel ρ c x_s S x s +
            scatteredPointSourceVel ρ c x₀ x_s S vPlus x s)
          (fun x s ↦ incidentPointSourceStress c x_s S x s +
            scatteredPointSourceStress ρ c x₀ x_s S vPlus x s) t ∧
        rightLimit (fun x ↦ incidentPointSourceVel ρ c x_s S x t +
          scatteredPointSourceVel ρ c x₀ x_s S vPlus x t) x₀ = vPlus t) ∧
      (∃ Mv Mσ : ℝ, ∀ x ≠ x₀, ∀ t ≥ 0, |scatteredPointSourceVel ρ c x₀ x_s S vPlus x t| ≤ Mv ∧
        |scatteredPointSourceStress ρ c x₀ x_s S vPlus x t| ≤ Mσ) := by
  intro I; have hZ : 0 < ρ * c := mul_pos hρ hc
  obtain ⟨vPlus, hv0, hv_ode, hv_le0, ⟨Mv0, hMv0⟩, B, _, hS_all⟩ :=
    causal_sinusoidal_ode_solution (κ := (ρ * c) ^ 2) hZ hC₀ hQC₀ hεC hεQC hΩ
      (div_pos (sub_pos.mpr hxs) hc) (sq_pos_of_pos hZ).ne' hS.continuous hS0 hSB
  let w := fun τ ↦ vPlus τ - S (τ - (x₀ - x_s) / c) / (2 * (ρ * c))
  have hw_diff : Differentiable ℝ w := Differentiable.sub (fun t ↦ (hv_ode t).differentiableAt)
    ((hS.comp (differentiable_id.sub_const _)).div_const _)
  have hw_le0 : ∀ τ ≤ 0, w τ = 0 := fun τ hτ ↦ by
    dsimp only [w]; rw [hv_le0 τ hτ, hS0 _ (by linarith [div_pos (sub_pos.mpr hxs) hc])]; simp
  let Mw := Mv0 + B / (2 * (ρ * c)); have hwb : ∀ τ, |w τ| ≤ Mw := fun τ ↦
    (abs_sub _ _).trans (add_le_add (hMv0 τ) (by
      rw [abs_div, abs_of_pos (mul_pos two_pos hZ)]
      exact div_le_div_of_nonneg_right (hS_all _) (mul_pos two_pos hZ).le))
  obtain ⟨h0, hpde, hbdd⟩ := outgoing_pair_props (x₀ := x₀) (wL := fun τ ↦ -w τ) hρ hc hw_diff.neg
    hw_diff (fun τ hτ ↦ by rw [hw_le0 τ hτ, neg_zero]) hw_le0
    (fun τ ↦ by rw [abs_neg]; exact hwb τ) hwb
  have hsc_v : scatteredPointSourceVel ρ c x₀ x_s S vPlus = outWave c x₀ (fun τ ↦ -w τ) w := by
    ext x t; simp only [scatteredPointSourceVel, outWave_apply, w]
  have hsc_σ : scatteredPointSourceStress ρ c x₀ x_s S vPlus =
      outWave c x₀ (fun τ ↦ (ρ * c) * (-w τ)) (fun τ ↦ -(ρ * c) * w τ) := by
    ext x t; simp only [scatteredPointSourceStress, outWave_apply, w]; split_ifs <;> ring
  refine ⟨vPlus, hv0, ⟨Mv0, hMv0⟩, hv_ode, hsc_v ▸ hsc_σ ▸ h0, hsc_v ▸ hsc_σ ▸ hpde, fun t _ ↦ ?_,
    Mw, (ρ * c) * Mw, hsc_v ▸ hsc_σ ▸ hbdd⟩
  rw [incidentVel_eq_outWave, incidentStress_eq_outWave, hsc_v, hsc_σ]
  let uV := fun τ ↦ S τ / (2 * (ρ * c)); let σT := fun x s ↦
    outWave c x_s (fun τ ↦ S τ / 2) (fun τ ↦ -S τ / 2) x s +
      outWave c x₀ (fun τ ↦ (ρ * c) * (-w τ)) (fun τ ↦ -(ρ * c) * w τ) x s
  have hv_lim := outWave_sum_limits (c := c) hxs uV uV (fun τ ↦ -w τ) w
    (hS.continuous.div_const _) hw_diff.neg.continuous hw_diff.continuous
  have hσ_lim := outWave_sum_limits (c := c) hxs (fun τ ↦ S τ / 2) (fun τ ↦ -S τ / 2)
    (fun τ ↦ (ρ * c) * (-w τ)) (fun τ ↦ -(ρ * c) * w τ) (hS.continuous.neg.div_const 2)
    (continuous_const.mul hw_diff.neg.continuous) (continuous_const.mul hw_diff.continuous)
  have hCf : I.compliance = sinusoidalProfile C₀ εC Ω := funext fun s ↦ by simp [I]
  have hIM : I.inertia = 0 := funext fun s ↦ by simp [I]
  have hcap_deriv := (differentiable_sinusoidalProfile C₀ εC Ω t).hasDerivAt.fun_mul
    ((hv_ode t).const_mul (-(ρ * c)))
  rw [← hCf, show (fun s ↦ I.compliance s * (-(ρ * c) * vPlus s)) =
      fun s ↦ I.compliance s * meanAt (fun x ↦ σT x s) x₀ by
    ext s; rw [(hσ_lim s).2.2.2]; dsimp only [w]; field_simp [hZ.ne']; ring] at hcap_deriv
  refine ⟨?_, (hv_lim t).2.1.trans (by dsimp only [uV, w]; ring)⟩; rw [hasModulatedJumpAt_def]
  refine ⟨(hv_lim t).1, (hσ_lim t).1, hcap_deriv.differentiableAt,
    by simp only [hIM, Pi.zero_apply, zero_mul]; exact differentiableAt_const 0, ?_, ?_⟩
  · rw [(hv_lim t).2.2.1, hcap_deriv.deriv, (hσ_lim t).2.2.2, hCf,
      show I.complianceDissip t = sinusoidalProfile QC₀ εQC Ω t by simp [I],
      complianceOdeCoeffA_eq_deriv_form hZ.ne' hC₀.ne' QC₀ εC εQC Ω t]
    have hp := (sinusoidalProfile_pos hC₀ hεC Ω t).ne'; dsimp only [w]; field_simp [hZ.ne', hp]
    ring
  · simp only [hIM, Pi.zero_apply, zero_mul, deriv_const, zero_add,
      show I.inertiaDissip t = 0 by simp [I], (hσ_lim t).2.2.1]; ring
/-- Spatial-temporal boundedness for point-source scattering by a sinusoidal inertia interface. -/
theorem sinusoidal_inertia_scattered_fields_bounded {ρ c x₀ x_s M₀ QM₀ εM εQM Ω : ℝ} (hρ : 0 < ρ)
    (hc : 0 < c) (hxs : x_s < x₀) (hM₀ : 0 < M₀) (hQM₀ : 0 ≤ QM₀) (hεM : |εM| < 1)
    (hεQM : |εQM| < 1) (hΩ : 0 < Ω) {S : ℝ → ℝ} (hS : Differentiable ℝ S) (hS0 : ∀ t ≤ 0, S t = 0)
    (hSB : ∃ B : ℝ, ∀ t ≥ 0, |S t| ≤ B) :
    let I := sinusoidalInterfaceModulation 0 M₀ 0 QM₀ 0 εM 0 εQM Ω
      le_rfl hM₀.le le_rfl hQM₀ (by norm_num) hεM (by norm_num) hεQM
    ∃ vSc σSc : ℝ → ℝ → ℝ, (∀ x : ℝ, vSc x 0 = 0 ∧ σSc x 0 = 0) ∧
      IsWaveFieldOffOn (homogeneousMedium ρ c hρ hc) x₀ (Ioi 0) (fun _ _ ↦ 0) vSc σSc ∧
      (∀ t ∈ Ioi (0 : ℝ), HasModulatedJumpAt I x₀ (fun x s ↦ incidentPointSourceVel ρ c x_s S x s +
        vSc x s) (fun x s ↦ incidentPointSourceStress c x_s S x s + σSc x s) t) ∧
      (∃ Mv Mσ : ℝ, ∀ x ≠ x₀, ∀ t ≥ 0, |vSc x t| ≤ Mv ∧ |σSc x t| ≤ Mσ) := by
  intro I; have hZ : 0 < ρ * c := mul_pos hρ hc
  obtain ⟨σPlus, _, hσ_ode, hσ_le0, ⟨Mσ0, hMσ0⟩, B, _, hS_all⟩ :=
    causal_sinusoidal_ode_solution (κ := -(ρ * c)⁻¹) (inv_pos.mpr hZ) hM₀ hQM₀ hεM hεQM hΩ
      (div_pos (sub_pos.mpr hxs) hc) (neg_ne_zero.mpr (inv_ne_zero hZ.ne')) hS.continuous hS0 hSB
  let wv := fun τ ↦ -((σPlus τ + S (τ - (x₀ - x_s) / c) / 2) / (ρ * c))
  have hwv_diff : Differentiable ℝ wv := ((Differentiable.add (fun t ↦ (hσ_ode t).differentiableAt)
    ((hS.comp (differentiable_id.sub_const _)).div_const 2)).div_const _).neg
  have hwv_le0 : ∀ τ ≤ 0, wv τ = 0 := fun τ hτ ↦ by
    dsimp only [wv]; rw [hσ_le0 τ hτ, hS0 _ (by linarith [div_pos (sub_pos.mpr hxs) hc])]; simp
  let Mv := (Mσ0 + B / 2) / (ρ * c); have hwvb : ∀ τ, |wv τ| ≤ Mv := fun τ ↦ by
    dsimp only [wv, Mv]; rw [abs_neg, abs_div, abs_of_pos hZ]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (hMσ0 τ) ?_)) hZ.le
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    exact div_le_div_of_nonneg_right (hS_all _) two_pos.le
  obtain ⟨h0, hpde, hbdd⟩ := outgoing_pair_props hρ hc hwv_diff hwv_diff hwv_le0 hwv_le0 hwvb hwvb
  refine ⟨outWave c x₀ wv wv, outWave c x₀ (fun τ ↦ (ρ * c) * wv τ) (fun τ ↦ -(ρ * c) * wv τ),
    h0, hpde, fun t _ ↦ ?_, Mv, (ρ * c) * Mv, hbdd⟩
  rw [incidentVel_eq_outWave, incidentStress_eq_outWave]; let uV := fun τ ↦ S τ / (2 * (ρ * c))
  let vT := fun x s ↦ outWave c x_s uV uV x s + outWave c x₀ wv wv x s
  have hv_lim := outWave_sum_limits (c := c) hxs uV uV wv wv (hS.continuous.div_const _)
    hwv_diff.continuous hwv_diff.continuous
  have hσ_lim := outWave_sum_limits (c := c) hxs (fun τ ↦ S τ / 2) (fun τ ↦ -S τ / 2)
    (fun τ ↦ (ρ * c) * wv τ) (fun τ ↦ -(ρ * c) * wv τ) (hS.continuous.neg.div_const 2)
    (continuous_const.mul hwv_diff.continuous) (continuous_const.mul hwv_diff.continuous)
  have hMf : I.inertia = sinusoidalProfile M₀ εM Ω := funext fun s ↦ by simp [I]
  have hIC : I.compliance = 0 := funext fun s ↦ by simp [I]
  have hinert_deriv := (differentiable_sinusoidalProfile M₀ εM Ω t).hasDerivAt.fun_mul
    (((hσ_ode t).div_const (ρ * c)).fun_neg)
  rw [← hMf, show (fun s ↦ I.inertia s * -(σPlus s / (ρ * c))) =
      fun s ↦ I.inertia s * meanAt (fun x ↦ vT x s) x₀ by
    ext s; rw [(hv_lim s).2.2.2]; dsimp only [uV, wv]; field_simp [hZ.ne']; ring] at hinert_deriv
  rw [hasModulatedJumpAt_def]; refine ⟨(hv_lim t).1, (hσ_lim t).1,
    by simp only [hIC, Pi.zero_apply, zero_mul]; exact differentiableAt_const 0,
    hinert_deriv.differentiableAt, ?_, ?_⟩
  · simp only [hIC, Pi.zero_apply, zero_mul, deriv_const, zero_add,
      show I.complianceDissip t = 0 by simp [I]]; rw [(hv_lim t).2.2.1, sub_self]
  · rw [(hσ_lim t).2.2.1, hinert_deriv.deriv, (hv_lim t).2.2.2, hMf,
      show I.inertiaDissip t = sinusoidalProfile QM₀ εQM Ω t by simp [I],
      complianceOdeCoeffA_eq_deriv_form (inv_ne_zero hZ.ne') hM₀.ne' QM₀ εM εQM Ω t]
    have hp := (sinusoidalProfile_pos hM₀ hεM Ω t).ne'; dsimp only [uV, wv]
    field_simp [hZ.ne', hp]; ring
/-- Joint nondegenerate instantiation on `plexiglassMedium` and `truncatedSinusoidPulse 45`. -/
theorem plexiglass_modulated_scattering_nondegenerate (x₀ x_s : ℝ) (hxs : x_s < x₀) :
    let C₀ : ℝ := (2450000000 : ℝ)⁻¹; let QC₀ : ℝ := 2e-7; let S := truncatedSinusoidPulse 45
    let εC : ℝ := 3 / 4; let εQC : ℝ := 1 / 2; let Ω : ℝ := 200 * Real.pi
    let I := sinusoidalInterfaceModulation C₀ 0 QC₀ 0 εC 0 εQC 0 Ω (by norm_num) le_rfl
      (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ContDiff ℝ 6 S ∧ ∃ vPlus : ℝ → ℝ, vPlus 0 = 0 ∧
      IsWaveFieldOffOn plexiglassMedium x₀ (Ioi 0) (fun _ _ ↦ 0)
        (scatteredPointSourceVel 1200 2800 x₀ x_s S vPlus)
        (scatteredPointSourceStress 1200 2800 x₀ x_s S vPlus) ∧
      (∀ t ∈ Ioi (0 : ℝ), HasModulatedJumpAt I x₀ (fun x s ↦ incidentPointSourceVel 1200 2800 x_s S
          x s + scatteredPointSourceVel 1200 2800 x₀ x_s S vPlus x s)
        (fun x s ↦ incidentPointSourceStress 2800 x_s S x s +
          scatteredPointSourceStress 1200 2800 x₀ x_s S vPlus x s) t) ∧
      (∃ x ≠ x₀, ∃ t > 0, scatteredPointSourceVel 1200 2800 x₀ x_s S vPlus x t ≠ 0) ∧
      (∃ Mv Mσ : ℝ, ∀ x ≠ x₀, ∀ t ≥ 0, |scatteredPointSourceVel 1200 2800 x₀ x_s S vPlus x t| ≤ Mv ∧
        |scatteredPointSourceStress 1200 2800 x₀ x_s S vPlus x t| ≤ Mσ) := by
  intro C₀ QC₀ S εC εQC Ω I; have hfc : (0 : ℝ) < 45 := by norm_num
  have hS6 : ContDiff ℝ 6 S := contDiff_six_truncatedSinusoidPulse hfc
  have hM : plexiglassMedium = homogeneousMedium 1200 2800 (by norm_num) (by norm_num) := by
    ext x <;> simp
  obtain ⟨vPlus, hv0, _, hvode, _, hpde, hjump, hbdd⟩ :=
    sinusoidal_compliance_scattered_fields_bounded (ρ := 1200) (c := 2800) (by norm_num)
      (by norm_num) hxs (C₀ := C₀) (QC₀ := QC₀) (εC := εC) (εQC := εQC) (Ω := Ω) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (mul_pos (by norm_num) Real.pi_pos)
      (hS6.differentiable (by decide)) (fun _ ↦ truncatedSinusoidPulse_eq_zero_of_le_zero)
      ⟨2, fun t _ ↦ truncatedSinusoidPulse_bounded 45 t⟩
  refine ⟨hS6, vPlus, hv0, hM ▸ hpde, fun t ht ↦ (hjump t ht).1, ?_, hbdd⟩
  by_contra hzero; push Not at hzero
  let τ₀ := (x₀ - x_s) / 2800; have hτ₀ : 0 < τ₀ := div_pos (sub_pos.mpr hxs) (by norm_num)
  have htrace : ∀ s > 0, vPlus s = S (s - τ₀) / (2 * (1200 * 2800)) := fun s hs ↦ by
    have hval := hzero (x₀ + 2800) (by linarith) (s + 1) (by linarith)
    simp only [scatteredPointSourceVel, show ¬ (x₀ + 2800 < x₀) by linarith, ↓reduceIte,
      show s + 1 - (x₀ + 2800 - x₀) / 2800 = s by ring] at hval; dsimp only [τ₀]; linarith
  let h := fun u ↦ sinusoidalProfile C₀ εC Ω (τ₀ + u) * vPlus (τ₀ + u)
  let α := fun u ↦ -sinusoidalProfile QC₀ εQC Ω (τ₀ + u) / sinusoidalProfile C₀ εC Ω (τ₀ + u)
  have hα : Continuous α :=
    ((continuous_sinusoidalProfile QC₀ εQC Ω).comp (continuous_const.add continuous_id)).neg.div
      ((continuous_sinusoidalProfile C₀ εC Ω).comp (continuous_const.add continuous_id))
      fun u ↦ (sinusoidalProfile_pos (by norm_num) (by norm_num) Ω (τ₀ + u)).ne'
  have hh_ode : ∀ u ≥ 0, HasDerivWithinAt h (α u * h u + (fun _ ↦ (0 : ℝ)) u) (Ici 0) u := by
    intro u hu; have hd1 := (differentiable_sinusoidalProfile C₀ εC Ω (τ₀ + u)).hasDerivAt.fun_mul
      (hvode (τ₀ + u))
    have hS_eq : S (τ₀ + u - (x₀ - x_s) / 2800) = 2 * (1200 * 2800) * vPlus (τ₀ + u) := by
      have ht := htrace (τ₀ + u) (by linarith); dsimp only [τ₀] at ht; linarith
    have hp := (sinusoidalProfile_pos (X₀ := C₀) (ε := εC) (by norm_num) (by norm_num) Ω
      (τ₀ + u)).ne'
    refine ((hd1.comp u ((hasDerivAt_id' u).const_add τ₀)).congr_deriv ?_).hasDerivWithinAt
    dsimp only [α, h]; rw [complianceOdeCoeffA_eq_deriv_form (by norm_num) (by dsimp [C₀]; norm_num)
      QC₀ εC εQC Ω (τ₀ + u), hS_eq]; field_simp [hp]; ring
  have hh0 : h 0 = 0 := by dsimp only [h]; rw [add_zero, htrace τ₀ hτ₀, sub_self,
    show S 0 = 0 from truncatedSinusoidPulse_eq_zero_of_le_zero le_rfl, zero_div, mul_zero]
  have hpeak0 : h (1 / (4 * 45)) = 0 := by
    rw [duhamel_linear_ode_Ici hα continuous_const hh_ode (by norm_num), hh0, duhamelSolution]; simp
  dsimp only [h] at hpeak0; rw [htrace _ (by linarith), add_sub_cancel_left,
    show S (1 / (4 * 45)) = 1 from truncatedSinusoidPulse_quarter_inv hfc] at hpeak0
  linarith [mul_pos (sinusoidalProfile_pos (X₀ := C₀) (ε := εC) (by norm_num) (by norm_num) Ω
    (τ₀ + 1 / (4 * 45))) (by norm_num : (0 : ℝ) < 1 / (2 * (1200 * 2800)))]

/-! ### Distributional uniqueness and boundedness for Proposition 2 -/

private theorem sinusoidal_alpha_eff_periodicMean {Zeff X₀ QX₀ εX εQX Ω : ℝ}
    (hZ : 0 < Zeff) (hX₀ : 0 < X₀) (hQX₀ : 0 ≤ QX₀) (hεX : |εX| < 1) (hεQX : |εQX| < 1)
    (hΩ : 0 < Ω) :
    let T := 2 * Real.pi / Ω
    let α_eff : ℝ → ℝ := fun t ↦
      -((2 / Zeff + sinusoidalProfile QX₀ εQX Ω t) / sinusoidalProfile X₀ εX Ω t)
    Continuous α_eff ∧ Function.Periodic α_eff T ∧
      periodicMean T α_eff = periodicMean T (complianceOdeCoeffA Zeff X₀ QX₀ εX εQX Ω) ∧
      periodicMean T α_eff < 0 := by
  intro T α_eff
  have hX_cont : Continuous (sinusoidalProfile X₀ εX Ω) := continuous_sinusoidalProfile X₀ εX Ω
  have hQX_cont : Continuous (sinusoidalProfile QX₀ εQX Ω) := continuous_sinusoidalProfile QX₀ εQX Ω
  have hX_pos (t : ℝ) : sinusoidalProfile X₀ εX Ω t ≠ 0 := (sinusoidalProfile_pos hX₀ hεX Ω t).ne'
  have hα_cont : Continuous α_eff :=
    ((continuous_const.add hQX_cont).div hX_cont hX_pos).neg
  have hα_per : Function.Periodic α_eff T := fun t ↦ by
    dsimp only [α_eff, T]; simp only [sinusoidalProfile_apply]
    rw [show Ω * (t + 2 * Real.pi / Ω) = Ω * t + 2 * Real.pi by field_simp [hΩ.ne'],
      Real.sin_add_two_pi]
  have hdiff_eq : (fun t ↦ α_eff t - complianceOdeCoeffA Zeff X₀ QX₀ εX εQX Ω t) =
      fun t ↦ (εX * Ω) * (Real.cos (Ω * t) / (1 + εX * Real.sin (Ω * t))) := funext fun t ↦ by
    dsimp only [α_eff, complianceOdeCoeffA, modulationAuxF]; simp only [sinusoidalProfile_apply]
    have hden := (one_add_mul_sin_pos hεX (Ω * t)).ne'
    field_simp [hZ.ne', hX₀.ne', hden]; ring
  have hdiff_int : ∫ t in (0 : ℝ)..T,
      (α_eff t - complianceOdeCoeffA Zeff X₀ QX₀ εX εQX Ω t) = 0 := by
    rw [hdiff_eq, intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun s ↦ Real.cos s / (1 + εX * Real.sin s)) hΩ.ne' (a := (0 : ℝ)) (b := T)
    rw [mul_zero, show Ω * T = 2 * Real.pi by dsimp [T]; field_simp [hΩ.ne']] at hcomp
    rw [hcomp, smul_eq_mul, integral_cos_div_one_add_mul_sin hεX, mul_zero, mul_zero]
  have hmean_eq :
      periodicMean T α_eff = periodicMean T (complianceOdeCoeffA Zeff X₀ QX₀ εX εQX Ω) := by
    have h1 := intervalIntegral.integral_sub (μ := volume) (hα_cont.intervalIntegrable 0 T)
      ((continuous_complianceOdeCoeffA Zeff X₀ QX₀ hεX εQX Ω).intervalIntegrable 0 T)
    rw [hdiff_int, eq_comm, sub_eq_zero] at h1
    simp only [periodicMean, h1]
  exact ⟨hα_cont, hα_per, hmean_eq,
    hmean_eq ▸ periodicMean_complianceOdeCoeffA_neg hZ hX₀ hQX₀ hεX hεQX hΩ⟩

private theorem sinusoidal_interface_ode_uniqueness_and_bounded
    {Zeff X₀ QX₀ εX εQX Ω τ₀ cForce : ℝ}
    (hZ : 0 < Zeff) (hX₀ : 0 < X₀) (hQX₀ : 0 ≤ QX₀) (hεX : |εX| < 1) (hεQX : |εQX| < 1)
    (hΩ : 0 < Ω) (hτ₀ : 0 < τ₀) {S w : ℝ → ℝ}
    (hS : ContinuousOn S (Ici 0)) (hSB : ∃ B : ℝ, ∀ t ≥ 0, |S t| ≤ B)
    (hwc : ContinuousOn w (Ici 0)) (hw0 : w 0 = 0)
    (hy_ode1 : ∀ t ∈ Ioo 0 τ₀, HasDerivAt (fun s ↦ sinusoidalProfile X₀ εX Ω s * w s)
      (-(2 / Zeff + sinusoidalProfile QX₀ εQX Ω t) * w t) t)
    (hy_ode2 : ∀ t ∈ Ioi τ₀, HasDerivAt (fun s ↦ sinusoidalProfile X₀ εX Ω s * w s)
      (-(2 / Zeff + sinusoidalProfile QX₀ εQX Ω t) * w t + cForce * S (t - τ₀)) t) :
    let α_eff : ℝ → ℝ := fun t ↦
      -((2 / Zeff + sinusoidalProfile QX₀ εQX Ω t) / sinusoidalProfile X₀ εX Ω t)
    let w_canon : ℝ → ℝ := fun t ↦ if t ≤ τ₀ then 0 else
      duhamelSolution (fun u ↦ α_eff (τ₀ + u)) (fun u ↦ cForce * S u) 0 (t - τ₀) /
        sinusoidalProfile X₀ εX Ω t
    (∀ t ≥ 0, w t = w_canon t) ∧ (∃ Mw : ℝ, ∀ t ≥ 0, |w t| ≤ Mw) := by
  intro α_eff w_canon
  let T := 2 * Real.pi / Ω
  have hT : 0 < T := div_pos Real.two_pi_pos hΩ
  obtain ⟨hα_cont, hα_per, _, hα_mean⟩ :=
    sinusoidal_alpha_eff_periodicMean hZ hX₀ hQX₀ hεX hεQX hΩ
  let y : ℝ → ℝ := fun s ↦ sinusoidalProfile X₀ εX Ω s * w s
  have hyc : ContinuousOn y (Ici 0) := (continuous_sinusoidalProfile X₀ εX Ω).continuousOn.mul hwc
  have hy0 : y 0 = 0 := by simp [y, hw0]
  have hy_init : ∀ t ∈ Icc 0 τ₀, y t = 0 ∧ w t = 0 := fun t ht ↦ by
    have hsol := duhamel_linear_ode_Icc_of_continuousOn hα_cont (β := fun _ ↦ (0 : ℝ))
      continuousOn_const (hyc.mono fun s hs ↦ hs.1) (fun s hs ↦ by
        refine (hy_ode1 s hs).congr_deriv ?_
        have hpos := (sinusoidalProfile_pos hX₀ hεX Ω s).ne'
        dsimp [α_eff, y]; field_simp [hpos]; ring) ht
    rw [hy0, duhamelSolution] at hsol
    simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at hsol
    exact ⟨hsol, (mul_eq_zero.mp hsol).resolve_left (sinusoidalProfile_pos hX₀ hεX Ω t).ne'⟩
  let yS : ℝ → ℝ := fun u ↦ y (τ₀ + u)
  let αS : ℝ → ℝ := fun u ↦ α_eff (τ₀ + u)
  let βS : ℝ → ℝ := fun u ↦ cForce * S u
  have hySc : ContinuousOn yS (Ici 0) :=
    hyc.comp (continuous_const.add continuous_id).continuousOn
      fun u hu ↦ by change 0 ≤ τ₀ + u; linarith [show 0 ≤ u from hu, hτ₀]
  have hβSc : ContinuousOn βS (Ici 0) := continuousOn_const.mul hS
  have hyS0 : yS 0 = 0 := by simpa [yS] using (hy_init τ₀ ⟨hτ₀.le, le_rfl⟩).1
  have hyS_ode : ∀ u ∈ Ioi 0, HasDerivAt yS (αS u * yS u + βS u) u := fun u hu ↦ by
    have hd := (hy_ode2 (τ₀ + u) (by change τ₀ < τ₀ + u; linarith [show 0 < u from hu])).comp
      u ((hasDerivAt_id' u).const_add τ₀)
    refine hd.congr_deriv ?_
    have hpos := (sinusoidalProfile_pos hX₀ hεX Ω (τ₀ + u)).ne'
    dsimp [αS, α_eff, yS, y, βS]; simp only [mul_one, add_sub_cancel_left]
    field_simp [hpos]
  have hw_eq : ∀ t ≥ 0, w t = w_canon t := fun t ht ↦ by
    dsimp only [w_canon]
    by_cases hle : t ≤ τ₀
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]; exact (hy_init t ⟨ht, hle⟩).2
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
      have hu0 : 0 ≤ t - τ₀ := by linarith
      have hαS : Continuous αS := hα_cont.comp (continuous_const.add continuous_id)
      have hsol := duhamel_linear_ode_Ici_of_continuousOn hαS hβSc hySc hyS_ode hu0
      rw [hyS0] at hsol; dsimp only [yS, y, αS, βS] at hsol; rw [add_sub_cancel] at hsol
      exact eq_div_of_mul_eq (sinusoidalProfile_pos hX₀ hεX Ω t).ne'
        ((mul_comm (w t) (sinusoidalProfile X₀ εX Ω t)).trans hsol)
  obtain ⟨B₀, hB₀⟩ := hSB
  obtain ⟨My, hMy⟩ := lemmaDuhamel_bounded_of_neg_mean_of_continuousOn hT
    (hα_cont.comp (continuous_const.add continuous_id)) (fun u ↦ by
      dsimp [αS]; rw [show τ₀ + (u + T) = (τ₀ + u) + T by ring]; exact hα_per _)
    ((periodicMean_shift hα_cont hα_per τ₀).trans_lt hα_mean)
    hβSc ⟨|cForce| * max B₀ 0, fun u hu ↦ by
      dsimp [βS]; rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hB₀ u hu).trans (le_max_left _ _)) (abs_nonneg _)⟩
    hySc hyS_ode
  have hc_low : 0 < X₀ * (1 - |εX|) := mul_pos hX₀ (sub_pos.mpr hεX)
  refine ⟨hw_eq, max (My / (X₀ * (1 - |εX|))) 0, fun t ht ↦ ?_⟩
  by_cases hle : t ≤ τ₀
  · rw [(hy_init t ⟨ht, hle⟩).2, abs_zero]; exact le_max_right _ _
  · have hu0 : 0 ≤ t - τ₀ := by linarith
    have hy_le : |y t| ≤ My := by simpa [yS] using hMy (t - τ₀) hu0
    have hXp : 0 < sinusoidalProfile X₀ εX Ω t := sinusoidalProfile_pos hX₀ hεX Ω t
    have hw_abs : |w t| = |y t| / sinusoidalProfile X₀ εX Ω t := by
      dsimp only [y]; rw [abs_mul, abs_of_pos hXp, mul_div_cancel_left₀ _ hXp.ne']
    calc |w t| = |y t| / sinusoidalProfile X₀ εX Ω t := hw_abs
      _ ≤ My / sinusoidalProfile X₀ εX Ω t := div_le_div_of_nonneg_right hy_le hXp.le
      _ ≤ My / (X₀ * (1 - |εX|)) := div_le_div_of_nonneg_left ((abs_nonneg (y t)).trans hy_le)
          hc_low (sinusoidalProfile_lower_bound hX₀ Ω t)
      _ ≤ max (My / (X₀ * (1 - |εX|))) 0 := le_max_left _ _


/-- Universal Proposition 2 (compliance modulation): ANY causal 3-strip piecewise-smooth solution
with `ℳ = 𝒬_M = 0` driven distributionally by `δ(x - x_s) S(t)` for bounded `ContinuousOn S (Ici 0)`
coincides off `{x_s, x₀}` with the unique analytical solution and remains uniformly bounded. -/
theorem sinusoidal_compliance_pointSource_uniqueness_and_bounded
    {ρ c x₀ x_s C₀ QC₀ εC εQC Ω : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hxs : x_s < x₀) (hC₀ : 0 < C₀) (hQC₀ : 0 ≤ QC₀)
    (hεC : |εC| < 1) (hεQC : |εQC| < 1) (hΩ : 0 < Ω) {S : ℝ → ℝ}
    (hS : ContinuousOn S (Ici 0)) (hSB : ∃ B : ℝ, ∀ t ≥ 0, |S t| ≤ B)
    {v σ : ℝ → ℝ → ℝ}
    (hpde : ∀ x, x ≠ x_s → x ≠ x₀ → ∀ t > 0,
      DifferentiableAt ℝ (Function.uncurry v) (x, t) ∧
      DifferentiableAt ℝ (Function.uncurry σ) (x, t) ∧
      ρ * deriv (fun s ↦ v x s) t = deriv (fun y ↦ σ y t) x ∧
      deriv (fun s ↦ σ x s) t = ρ * c ^ 2 * deriv (fun y ↦ v y t) x)
    (h1v : ContinuousOn (fun p : ℝ × ℝ ↦
      if p.1 < x_s then v p.1 p.2 else leftLimit (fun y ↦ v y p.2) x_s) (Iic x_s ×ˢ Ici 0))
    (h1σ : ContinuousOn (fun p : ℝ × ℝ ↦
      if p.1 < x_s then σ p.1 p.2 else leftLimit (fun y ↦ σ y p.2) x_s) (Iic x_s ×ˢ Ici 0))
    (h2v : ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 ≤ x_s then rightLimit (fun y ↦ v y p.2) x_s else
      if p.1 < x₀ then v p.1 p.2 else leftLimit (fun y ↦ v y p.2) x₀) (Icc x_s x₀ ×ˢ Ici 0))
    (h2σ : ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 ≤ x_s then rightLimit (fun y ↦ σ y p.2) x_s else
      if p.1 < x₀ then σ p.1 p.2 else leftLimit (fun y ↦ σ y p.2) x₀) (Icc x_s x₀ ×ˢ Ici 0))
    (h3v : ContinuousOn (fun p : ℝ × ℝ ↦
      if x₀ < p.1 then v p.1 p.2 else rightLimit (fun y ↦ v y p.2) x₀) (Ici x₀ ×ˢ Ici 0))
    (h3σ : ContinuousOn (fun p : ℝ × ℝ ↦
      if x₀ < p.1 then σ p.1 p.2 else rightLimit (fun y ↦ σ y p.2) x₀) (Ici x₀ ×ˢ Ici 0))
    (hinit : ∀ x, x ≠ x_s → x ≠ x₀ → v x 0 = 0 ∧ σ x 0 = 0)
    (hvt_int : ∀ t > 0, ∀ a b : ℝ, a < x_s → x_s < b → b < x₀ →
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ v x s) t) volume a x_s ∧
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ v x s) t) volume x_s b)
    (hσt_int : ∀ t > 0, ∀ a b : ℝ, a < x_s → x_s < b → b < x₀ →
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ σ x s) t) volume a x_s ∧
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ σ x s) t) volume x_s b)
    (hdist : ∀ t > 0, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Iio x₀ →
      (∫ x : ℝ, (ρ * deriv (fun s ↦ v x s) t * φ x + σ x t * deriv φ x)) = S t * φ x_s ∧
      (∫ x : ℝ, (deriv (fun s ↦ σ x s) t * φ x + ρ * c ^ 2 * v x t * deriv φ x)) = 0)
    (hjump : ∀ t > 0, HasModulatedJumpAt
      (sinusoidalInterfaceModulation C₀ 0 QC₀ 0 εC 0 εQC 0 Ω
        hC₀.le le_rfl hQC₀ le_rfl hεC (by norm_num) hεQC (by norm_num)) x₀ v σ t) :
    let S_pos : ℝ → ℝ := fun τ ↦ if 0 < τ then S τ else 0
    let τ₀ : ℝ := (x₀ - x_s) / c
    let α_eff : ℝ → ℝ := fun t ↦
      -((2 / (ρ * c) + sinusoidalProfile QC₀ εQC Ω t) / sinusoidalProfile C₀ εC Ω t)
    let vPlus_canon : ℝ → ℝ := fun t ↦ if t ≤ τ₀ then 0 else
      duhamelSolution (fun u ↦ α_eff (τ₀ + u)) (fun u ↦ S u / (ρ * c) ^ 2) 0 (t - τ₀) /
        sinusoidalProfile C₀ εC Ω t
    (∀ t ≥ 0, rightLimit (fun y ↦ v y t) x₀ = vPlus_canon t) ∧
    (∀ x, x ≠ x_s → x ≠ x₀ → ∀ t ≥ 0,
      v x t = incidentPointSourceVel ρ c x_s S_pos x t +
        scatteredPointSourceVel ρ c x₀ x_s S_pos vPlus_canon x t ∧
      σ x t = incidentPointSourceStress c x_s S_pos x t +
        scatteredPointSourceStress ρ c x₀ x_s S_pos vPlus_canon x t) ∧
    (∃ Mv Mσ MtV Mtσ : ℝ, ∀ x, x ≠ x_s → x ≠ x₀ → ∀ t ≥ 0,
      |v x t - incidentPointSourceVel ρ c x_s S_pos x t| ≤ Mv ∧
      |σ x t - incidentPointSourceStress c x_s S_pos x t| ≤ Mσ ∧
      |v x t| ≤ MtV ∧ |σ x t| ≤ Mtσ) := by
  intro S_pos τ₀ α_eff vPlus_canon
  have hZ : 0 < ρ * c := mul_pos hρ hc
  have hτ₀ : 0 < τ₀ := div_pos (sub_pos.mpr hxs) hc
  have hjs := pointSource_strips_hasPointSourceJump hρ hc hxs hpde h1v h1σ h2v h2σ hvt_int hσt_int
    hdist
  obtain ⟨hJR1, hJR2, hJR2_tr, hJL2, hJL1, hJL3, hJL3_tr, hJR3, ⟨hv3_0, _⟩, ⟨hv20_0, hσ20_0⟩⟩ :=
    three_strip_char_transport hρ hc hxs hpde h1v h1σ h2v h2σ h3v h3σ hinit hjs
  let vPlus : ℝ → ℝ := fun t ↦ rightLimit (fun y ↦ v y t) x₀
  have hvPlus_c : ContinuousOn vPlus (Ici 0) := continuousOn_rightLimit_of_strip3 h3v
  have hj_deriv : ∀ t > 0, HasDerivAt (fun s ↦ sinusoidalProfile C₀ εC Ω s * vPlus s)
      (-(2 / (ρ * c) + sinusoidalProfile QC₀ εQC Ω t) * vPlus t +
        S_pos (t - τ₀) / (ρ * c) ^ 2) t := fun t ht ↦ by
    let IM := sinusoidalInterfaceModulation C₀ 0 QC₀ 0 εC 0 εQC 0 Ω
      hC₀.le le_rfl hQC₀ le_rfl hεC (by norm_num) hεQC (by norm_num)
    have hmean_eq : ∀ s > 0, IM.compliance s * meanAt (fun x ↦ σ x s) x₀ =
        -(ρ * c) * (sinusoidalProfile C₀ εC Ω s * vPlus s) := fun s hs ↦ by
      obtain ⟨_, _, _, _, _, heq_σ⟩ := (hasModulatedJumpAt_def _ _ _ _ _).mp (hjump s hs)
      have h0 : jumpAt (fun x ↦ σ x s) x₀ = 0 := by
        simpa only [IM, sinusoidalInterfaceModulation_inertia,
          sinusoidalInterfaceModulation_inertiaDissip, Pi.zero_apply, zero_mul, deriv_const,
          add_zero] using heq_σ
      have hσ_eq : leftLimit (fun x ↦ σ x s) x₀ = rightLimit (fun x ↦ σ x s) x₀ :=
        (sub_eq_zero.mp (by rwa [jumpAt_def] at h0)).symm
      have hm : meanAt (fun x ↦ σ x s) x₀ = -(ρ * c) * vPlus s := by
        rw [meanAt_real_eq, hσ_eq, hJL3_tr s hs.le]; dsimp [vPlus]; ring
      rw [hm]; simp only [IM, sinusoidalInterfaceModulation_compliance, sinusoidalProfile_apply]
      ring
    obtain ⟨_, _, hd_cap, _, heq_v, heq_σ⟩ := (hasModulatedJumpAt_def _ _ _ _ _).mp (hjump t ht)
    have h0 : jumpAt (fun x ↦ σ x t) x₀ = 0 := by
      simpa only [IM, sinusoidalInterfaceModulation_inertia,
        sinusoidalInterfaceModulation_inertiaDissip, Pi.zero_apply, zero_mul, deriv_const,
        add_zero] using heq_σ
    have hσ_eq : leftLimit (fun x ↦ σ x t) x₀ = rightLimit (fun x ↦ σ x t) x₀ :=
      (sub_eq_zero.mp (by rwa [jumpAt_def] at h0)).symm
    have hσL : leftLimit (fun x ↦ σ x t) x₀ = -(ρ * c) * vPlus t := by
      rw [hσ_eq, hJL3_tr t ht.le]
    have hvL : leftLimit (fun x ↦ v x t) x₀ = S_pos (t - τ₀) / (ρ * c) - vPlus t := by
      have h2 := hJR2_tr t ht.le; rw [hσL] at h2
      dsimp only [S_pos, τ₀]; field_simp [hZ.ne'] at h2 ⊢; linarith
    have hjv : jumpAt (fun x ↦ v x t) x₀ = 2 * vPlus t - S_pos (t - τ₀) / (ρ * c) := by
      rw [jumpAt_def, hvL]; dsimp [vPlus]; ring
    have hev : (fun s ↦ -(ρ * c) * (sinusoidalProfile C₀ εC Ω s * vPlus s)) =ᶠ[𝓝 t]
        fun s ↦ IM.compliance s * meanAt (fun x ↦ σ x s) x₀ := by
      filter_upwards [Ioi_mem_nhds ht] with s hs; exact (hmean_eq s hs).symm
    have hd0 := (hd_cap.hasDerivAt.congr_of_eventuallyEq hev).const_mul (-(ρ * c)⁻¹)
    refine (hd0.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      field_simp [hZ.ne'])).congr_deriv ?_
    have hm : meanAt (fun x ↦ σ x t) x₀ = -(ρ * c) * vPlus t := by
      rw [meanAt_real_eq, hσL, hJL3_tr t ht.le]; dsimp [vPlus]; ring
    have hdv_t : deriv (fun s ↦ IM.compliance s * meanAt (fun x ↦ σ x s) x₀) t =
        jumpAt (fun x ↦ v x t) x₀ - sinusoidalProfile QC₀ εQC Ω t * meanAt (fun x ↦ σ x t) x₀ := by
      simp only [sinusoidalInterfaceModulation_complianceDissip] at heq_v
      dsimp only [IM] at *; rw [sinusoidalProfile_apply] at *; linarith [heq_v]
    rw [hdv_t, hjv, hm]; field_simp [hZ.ne']; ring
  have hy_ode1 : ∀ t ∈ Ioo 0 τ₀, HasDerivAt (fun s ↦ sinusoidalProfile C₀ εC Ω s * vPlus s)
      (-(2 / (ρ * c) + sinusoidalProfile QC₀ εQC Ω t) * vPlus t) t := fun t ht ↦ by
    have hS0 : S_pos (t - τ₀) = 0 := by
      dsimp only [S_pos]; rw [ite_eq_right_iff]; intro h; linarith [ht.2]
    simpa [hS0] using hj_deriv t ht.1
  have hy_ode2 : ∀ t ∈ Ioi τ₀, HasDerivAt (fun s ↦ sinusoidalProfile C₀ εC Ω s * vPlus s)
      (-(2 / (ρ * c) + sinusoidalProfile QC₀ εQC Ω t) * vPlus t +
        (1 / (ρ * c) ^ 2) * S (t - τ₀)) t := fun t ht ↦ by
    have hSp : S_pos (t - τ₀) = S (t - τ₀) := by
      dsimp only [S_pos]; rw [ite_eq_left_iff]; intro h; exact absurd (sub_pos.mpr ht.out) h
    have hd := hj_deriv t (hτ₀.trans ht); rw [hSp] at hd; exact hd.congr_deriv (by ring)
  obtain ⟨hv_canon, ⟨Mw, hMw⟩⟩ := sinusoidal_interface_ode_uniqueness_and_bounded
    hZ hC₀ hQC₀ hεC hεQC hΩ hτ₀ hS hSB hvPlus_c hv3_0 hy_ode1 hy_ode2
  have hcForce : (fun u ↦ (1 / (ρ * c) ^ 2) * S u) = fun u ↦ S u / (ρ * c) ^ 2 :=
    funext fun u ↦ by ring
  have hv_eq : ∀ t ≥ 0, vPlus t = vPlus_canon t := fun t ht ↦ by
    simpa only [hcForce] using hv_canon t ht
  have hv_canon_neg : ∀ τ ≤ 0, vPlus_canon τ = 0 := fun τ hτ ↦ by
    dsimp only [vPlus_canon]; rw [ite_eq_left_iff]; intro h; linarith
  have hS_pos_neg : ∀ τ ≤ 0, S_pos τ = 0 := fun τ hτ ↦ by
    dsimp only [S_pos]; rw [ite_eq_right_iff]; intro h; linarith
  have hv_canon_bdd : ∀ τ : ℝ, |vPlus_canon τ| ≤ Mw := fun τ ↦ by
    by_cases hτ : 0 ≤ τ
    · rw [← hv_eq τ hτ]; exact hMw τ hτ
    · rw [hv_canon_neg τ (le_of_not_ge hτ), abs_zero]
      exact (abs_nonneg (vPlus 0)).trans (hMw 0 le_rfl)
  have hjL0 : ∀ s ≥ 0, (1 / 2 : ℝ) *
      (leftLimit (fun y ↦ v y s) x₀ + leftLimit (fun y ↦ σ y s) x₀ / (ρ * c)) =
      -(vPlus_canon s - S_pos (s - τ₀) / (2 * (ρ * c))) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hs0
    · rw [hv20_0, hσ20_0, hv_canon_neg 0 le_rfl, hS_pos_neg (0 - τ₀) (by linarith)]; ring
    · obtain ⟨_, _, _, _, _, heq_σ⟩ := (hasModulatedJumpAt_def _ _ _ _ _).mp (hjump s hs0)
      have h0 : jumpAt (fun x ↦ σ x s) x₀ = 0 := by
        simpa only [sinusoidalInterfaceModulation_inertia,
          sinusoidalInterfaceModulation_inertiaDissip, Pi.zero_apply, zero_mul, deriv_const,
          add_zero] using heq_σ
      have hσ_lim : leftLimit (fun x ↦ σ x s) x₀ = rightLimit (fun x ↦ σ x s) x₀ :=
        (sub_eq_zero.mp (by rwa [jumpAt_def] at h0)).symm
      have hσL : leftLimit (fun x ↦ σ x s) x₀ = -(ρ * c) * vPlus_canon s := by
        rw [hσ_lim, hJL3_tr s hs0.le]; change -(ρ * c) * vPlus s = _; rw [hv_eq s hs0.le]
      have h2 := hJR2_tr s hs0.le; rw [hσL] at h2
      dsimp only [S_pos, τ₀] at h2 ⊢
      generalize (if 0 < s - (x₀ - x_s) / c then S (s - (x₀ - x_s) / c) else 0) = a at h2 ⊢
      field_simp [hZ.ne'] at h2 ⊢; linarith
  let wL : ℝ → ℝ := fun τ ↦ -(vPlus_canon τ - S_pos (τ - τ₀) / (2 * (ρ * c)))
  let wR : ℝ → ℝ := fun τ ↦ vPlus_canon τ - S_pos (τ - τ₀) / (2 * (ρ * c))
  obtain ⟨B, hB⟩ := hSB
  let B₀ := max B 0
  have hS_pos_all : ∀ τ : ℝ, |S_pos τ| ≤ B₀ := fun τ ↦ by
    dsimp only [S_pos, B₀]; split_ifs with hτ
    · exact (hB τ hτ.le).trans (le_max_left B 0)
    · rw [abs_zero]; exact le_max_right B 0
  let Mw_tot := Mw + B₀ / (2 * (ρ * c))
  have hwR_b : ∀ τ : ℝ, |wR τ| ≤ Mw_tot := fun τ ↦ by
    dsimp only [wR, Mw_tot]
    refine (abs_sub _ _).trans (add_le_add (hv_canon_bdd τ) ?_)
    rw [abs_div, abs_of_pos (mul_pos two_pos hZ)]
    exact div_le_div_of_nonneg_right (hS_pos_all _) (mul_pos two_pos hZ).le
  have hwL_neg : ∀ τ ≤ 0, wL τ = 0 := fun τ hτ ↦ by
    dsimp only [wL]
    rw [hv_canon_neg τ hτ, hS_pos_neg _ (by linarith), zero_div, sub_zero, neg_zero]
  have hwR_neg : ∀ τ ≤ 0, wR τ = 0 := fun τ hτ ↦ by
    dsimp only [wR]; rw [hv_canon_neg τ hτ, hS_pos_neg _ (by linarith), zero_div, sub_zero]
  have hvR_eq : ∀ s ≥ 0, rightLimit (fun y ↦ v y s) x₀ =
      (if 0 < s - (x₀ - x_s) / c then S_pos (s - (x₀ - x_s) / c) else 0) / (2 * (ρ * c)) +
        wR s := fun s hs ↦ by
    change vPlus s = _; rw [hv_eq s hs]; dsimp only [wR, S_pos, τ₀]; split_ifs <;> ring
  have hjs_pos : ∀ t > 0, HasPointSourceJumpAt x_s S_pos v σ t := fun t ht ↦ by
    rw [hasPointSourceJumpAt_def]
    simpa only [S_pos, ite_eq_left_iff.mpr fun h ↦ absurd ht h] using
      (hasPointSourceJumpAt_def x_s S v σ t).mp (hjs t ht)
  obtain ⟨hrecon_out, Mv, Mσ, MtV, Mtσ, hbdd_out⟩ :=
    three_strip_pointSource_recon_and_bounds hρ hc hxs (fun t ht ↦ hS_pos_all t) hwL_neg hwR_neg
    (fun τ ↦ by dsimp only [wL]; rw [abs_neg]; exact hwR_b τ) hwR_b
    hpde h1v h1σ h2v h2σ h3v h3σ hinit hjs_pos hjL0 hvR_eq
  have hS_pos_pos : (fun τ ↦ if 0 < τ then S_pos τ else 0) = S_pos := funext fun τ ↦ by
    dsimp only [S_pos]; split_ifs <;> rfl
  have hsc_v_eq : outWave c x₀ wL wR = scatteredPointSourceVel ρ c x₀ x_s S_pos vPlus_canon := by
    ext x t; simp only [outWave_apply, scatteredPointSourceVel, wL, wR, τ₀]
  have hsc_σ_eq : outWave c x₀ (fun τ ↦ (ρ * c) * wL τ) (fun τ ↦ -(ρ * c) * wR τ) =
      scatteredPointSourceStress ρ c x₀ x_s S_pos vPlus_canon := by
    ext x t; simp only [outWave_apply, scatteredPointSourceStress, wL, wR, τ₀]; split_ifs <;> ring
  have hrecon : ∀ x, x ≠ x_s → x ≠ x₀ → ∀ t ≥ 0,
      v x t = incidentPointSourceVel ρ c x_s S_pos x t +
        scatteredPointSourceVel ρ c x₀ x_s S_pos vPlus_canon x t ∧
      σ x t = incidentPointSourceStress c x_s S_pos x t +
        scatteredPointSourceStress ρ c x₀ x_s S_pos vPlus_canon x t := fun x hx1 hx2 t ht ↦ by
    have hxy := hrecon_out x hx1 hx2 t ht
    simpa only [hS_pos_pos, ← incidentVel_eq_outWave, ← incidentStress_eq_outWave,
      hsc_v_eq, hsc_σ_eq] using hxy
  refine ⟨hv_eq, hrecon, Mv, Mσ, MtV, Mtσ, fun x hx1 hx2 t ht ↦ ?_⟩
  simpa only [hS_pos_pos, ← incidentVel_eq_outWave, ← incidentStress_eq_outWave] using
    hbdd_out x hx1 hx2 t ht

/-- Universal Proposition 2 (inertia modulation): ANY causal 3-strip piecewise-smooth solution
with `𝒞 = 𝒬_C = 0` driven distributionally by `δ(x - x_s) S(t)` for bounded `ContinuousOn S (Ici 0)`
coincides off `{x_s, x₀}` with the unique analytical solution and remains uniformly bounded. -/
theorem sinusoidal_inertia_pointSource_uniqueness_and_bounded
    {ρ c x₀ x_s M₀ QM₀ εM εQM Ω : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hxs : x_s < x₀) (hM₀ : 0 < M₀) (hQM₀ : 0 ≤ QM₀)
    (hεM : |εM| < 1) (hεQM : |εQM| < 1) (hΩ : 0 < Ω) {S : ℝ → ℝ}
    (hS : ContinuousOn S (Ici 0)) (hSB : ∃ B : ℝ, ∀ t ≥ 0, |S t| ≤ B)
    {v σ : ℝ → ℝ → ℝ}
    (hpde : ∀ x, x ≠ x_s → x ≠ x₀ → ∀ t > 0,
      DifferentiableAt ℝ (Function.uncurry v) (x, t) ∧
      DifferentiableAt ℝ (Function.uncurry σ) (x, t) ∧
      ρ * deriv (fun s ↦ v x s) t = deriv (fun y ↦ σ y t) x ∧
      deriv (fun s ↦ σ x s) t = ρ * c ^ 2 * deriv (fun y ↦ v y t) x)
    (h1v : ContinuousOn (fun p : ℝ × ℝ ↦
      if p.1 < x_s then v p.1 p.2 else leftLimit (fun y ↦ v y p.2) x_s) (Iic x_s ×ˢ Ici 0))
    (h1σ : ContinuousOn (fun p : ℝ × ℝ ↦
      if p.1 < x_s then σ p.1 p.2 else leftLimit (fun y ↦ σ y p.2) x_s) (Iic x_s ×ˢ Ici 0))
    (h2v : ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 ≤ x_s then rightLimit (fun y ↦ v y p.2) x_s else
      if p.1 < x₀ then v p.1 p.2 else leftLimit (fun y ↦ v y p.2) x₀) (Icc x_s x₀ ×ˢ Ici 0))
    (h2σ : ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 ≤ x_s then rightLimit (fun y ↦ σ y p.2) x_s else
      if p.1 < x₀ then σ p.1 p.2 else leftLimit (fun y ↦ σ y p.2) x₀) (Icc x_s x₀ ×ˢ Ici 0))
    (h3v : ContinuousOn (fun p : ℝ × ℝ ↦
      if x₀ < p.1 then v p.1 p.2 else rightLimit (fun y ↦ v y p.2) x₀) (Ici x₀ ×ˢ Ici 0))
    (h3σ : ContinuousOn (fun p : ℝ × ℝ ↦
      if x₀ < p.1 then σ p.1 p.2 else rightLimit (fun y ↦ σ y p.2) x₀) (Ici x₀ ×ˢ Ici 0))
    (hinit : ∀ x, x ≠ x_s → x ≠ x₀ → v x 0 = 0 ∧ σ x 0 = 0)
    (hvt_int : ∀ t > 0, ∀ a b : ℝ, a < x_s → x_s < b → b < x₀ →
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ v x s) t) volume a x_s ∧
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ v x s) t) volume x_s b)
    (hσt_int : ∀ t > 0, ∀ a b : ℝ, a < x_s → x_s < b → b < x₀ →
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ σ x s) t) volume a x_s ∧
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ σ x s) t) volume x_s b)
    (hdist : ∀ t > 0, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Iio x₀ →
      (∫ x : ℝ, (ρ * deriv (fun s ↦ v x s) t * φ x + σ x t * deriv φ x)) = S t * φ x_s ∧
      (∫ x : ℝ, (deriv (fun s ↦ σ x s) t * φ x + ρ * c ^ 2 * v x t * deriv φ x)) = 0)
    (hjump : ∀ t > 0, HasModulatedJumpAt
      (sinusoidalInterfaceModulation 0 M₀ 0 QM₀ 0 εM 0 εQM Ω
        le_rfl hM₀.le le_rfl hQM₀ (by norm_num) hεM (by norm_num) hεQM) x₀ v σ t) :
    let S_pos : ℝ → ℝ := fun τ ↦ if 0 < τ then S τ else 0
    let τ₀ : ℝ := (x₀ - x_s) / c
    let α_eff : ℝ → ℝ := fun t ↦
      -((2 * (ρ * c) + sinusoidalProfile QM₀ εQM Ω t) / sinusoidalProfile M₀ εM Ω t)
    let σPlus_canon : ℝ → ℝ := fun t ↦ if t ≤ τ₀ then 0 else
      -((ρ * c) * duhamelSolution (fun u ↦ α_eff (τ₀ + u)) S 0 (t - τ₀) /
        sinusoidalProfile M₀ εM Ω t)
    let wv_canon : ℝ → ℝ := fun τ ↦ -((σPlus_canon τ + S_pos (τ - τ₀) / 2) / (ρ * c))
    (∀ t ≥ 0, rightLimit (fun y ↦ σ y t) x₀ = σPlus_canon t) ∧
    (∀ x, x ≠ x_s → x ≠ x₀ → ∀ t ≥ 0,
      v x t = incidentPointSourceVel ρ c x_s S_pos x t +
        (if x < x₀ then wv_canon (t - (x₀ - x) / c) else wv_canon (t - (x - x₀) / c)) ∧
      σ x t = incidentPointSourceStress c x_s S_pos x t +
        (if x < x₀ then (ρ * c) * wv_canon (t - (x₀ - x) / c) else
          -(ρ * c) * wv_canon (t - (x - x₀) / c))) ∧
    (∃ Mv Mσ MtV Mtσ : ℝ, ∀ x, x ≠ x_s → x ≠ x₀ → ∀ t ≥ 0,
      |v x t - incidentPointSourceVel ρ c x_s S_pos x t| ≤ Mv ∧
      |σ x t - incidentPointSourceStress c x_s S_pos x t| ≤ Mσ ∧
      |v x t| ≤ MtV ∧ |σ x t| ≤ Mtσ) := by
  intro S_pos τ₀ α_eff σPlus_canon wv_canon
  have hZ : 0 < ρ * c := mul_pos hρ hc
  have hZinv : 0 < (ρ * c)⁻¹ := inv_pos.mpr hZ
  have hτ₀ : 0 < τ₀ := div_pos (sub_pos.mpr hxs) hc
  have hjs := pointSource_strips_hasPointSourceJump hρ hc hxs hpde h1v h1σ h2v h2σ hvt_int hσt_int
    hdist
  obtain ⟨hJR1, hJR2, hJR2_tr, hJL2, hJL1, hJL3, hJL3_tr, hJR3, ⟨hv3_0, hσ3_0⟩,
    ⟨hv20_0, hσ20_0⟩⟩ :=
    three_strip_char_transport hρ hc hxs hpde h1v h1σ h2v h2σ h3v h3σ hinit hjs
  let σPlus : ℝ → ℝ := fun t ↦ rightLimit (fun y ↦ σ y t) x₀
  let w : ℝ → ℝ := fun t ↦ -(σPlus t / (ρ * c))
  have hwc : ContinuousOn w (Ici 0) :=
    ((continuousOn_rightLimit_of_strip3 h3σ).div_const (ρ * c)).neg
  have hw0 : w 0 = 0 := by simp [w, σPlus, hσ3_0]
  have hw_deriv : ∀ t > 0, HasDerivAt (fun s ↦ sinusoidalProfile M₀ εM Ω s * w s)
      (-(2 * (ρ * c) + sinusoidalProfile QM₀ εQM Ω t) * w t + S_pos (t - τ₀)) t := fun t ht ↦ by
    have hmean_eq : ∀ s > 0,
        (sinusoidalInterfaceModulation 0 M₀ 0 QM₀ 0 εM 0 εQM Ω
          le_rfl hM₀.le le_rfl hQM₀ (by norm_num) hεM (by norm_num) hεQM).inertia s *
          meanAt (fun x ↦ v x s) x₀ = sinusoidalProfile M₀ εM Ω s * w s := fun s hs ↦ by
      obtain ⟨_, _, _, _, heq_v, _⟩ := (hasModulatedJumpAt_def _ _ _ _ _).mp (hjump s hs)
      have h0 : jumpAt (fun x ↦ v x s) x₀ = 0 := by
        simpa only [sinusoidalInterfaceModulation_compliance,
          sinusoidalInterfaceModulation_complianceDissip, Pi.zero_apply, zero_mul, deriv_const,
          add_zero] using heq_v
      have hvL : leftLimit (fun x ↦ v x s) x₀ = rightLimit (fun x ↦ v x s) x₀ :=
        (sub_eq_zero.mp (by rwa [jumpAt_def] at h0)).symm
      have hvR : rightLimit (fun x ↦ v x s) x₀ = w s := by
        dsimp [w, σPlus]; rw [hJL3_tr s hs.le]; field_simp [hZ.ne']
      have hm : meanAt (fun x ↦ v x s) x₀ = w s := by rw [meanAt_real_eq, hvL, hvR]; ring
      rw [hm]; simp only [sinusoidalInterfaceModulation_inertia, sinusoidalProfile_apply]
    obtain ⟨_, _, _, hd_inert, heq_v, heq_σ⟩ := (hasModulatedJumpAt_def _ _ _ _ _).mp (hjump t ht)
    have h0 : jumpAt (fun x ↦ v x t) x₀ = 0 := by
      simpa only [sinusoidalInterfaceModulation_compliance,
        sinusoidalInterfaceModulation_complianceDissip, Pi.zero_apply, zero_mul, deriv_const,
        add_zero] using heq_v
    have hvR : rightLimit (fun x ↦ v x t) x₀ = w t := by
      dsimp [w, σPlus]; rw [hJL3_tr t ht.le]; field_simp [hZ.ne']
    have hv_lim : leftLimit (fun x ↦ v x t) x₀ = rightLimit (fun x ↦ v x t) x₀ :=
      (sub_eq_zero.mp (by rwa [jumpAt_def] at h0)).symm
    have hvL : leftLimit (fun x ↦ v x t) x₀ = w t := hv_lim.trans hvR
    have hσL : leftLimit (fun x ↦ σ x t) x₀ = -σPlus t - S_pos (t - τ₀) := by
      have h2 := hJR2_tr t ht.le; rw [hvL] at h2
      dsimp [w, σPlus, S_pos, τ₀] at h2 ⊢; field_simp [hZ.ne'] at h2 ⊢; linarith
    have hjσ : jumpAt (fun x ↦ σ x t) x₀ = -2 * (ρ * c) * w t + S_pos (t - τ₀) := by
      rw [jumpAt_def, hσL]; dsimp [w, σPlus]; field_simp [hZ.ne']; ring
    have hev : (fun s ↦ sinusoidalProfile M₀ εM Ω s * w s) =ᶠ[𝓝 t]
        fun s ↦ (sinusoidalInterfaceModulation 0 M₀ 0 QM₀ 0 εM 0 εQM Ω
          le_rfl hM₀.le le_rfl hQM₀ (by norm_num) hεM (by norm_num) hεQM).inertia s *
          meanAt (fun x ↦ v x s) x₀ := by
      filter_upwards [Ioi_mem_nhds ht] with s hs; exact (hmean_eq s hs).symm
    refine (hd_inert.hasDerivAt.congr_of_eventuallyEq hev).congr_deriv ?_
    have hm : meanAt (fun x ↦ v x t) x₀ = w t := by rw [meanAt_real_eq, hvL, hvR]; ring
    have hd_m : deriv (fun s ↦ (sinusoidalInterfaceModulation 0 M₀ 0 QM₀ 0 εM 0 εQM Ω
          le_rfl hM₀.le le_rfl hQM₀ (by norm_num) hεM (by norm_num) hεQM).inertia s *
        meanAt (fun x ↦ v x s) x₀) t =
        jumpAt (fun x ↦ σ x t) x₀ - sinusoidalProfile QM₀ εQM Ω t * meanAt (fun x ↦ v x t) x₀ := by
      simp only [sinusoidalInterfaceModulation_inertiaDissip] at heq_σ
      rw [sinusoidalProfile_apply]; linarith [heq_σ]
    rw [hd_m, hjσ, hm]; ring
  have hy_ode1 : ∀ t ∈ Ioo 0 τ₀, HasDerivAt (fun s ↦ sinusoidalProfile M₀ εM Ω s * w s)
      (-(2 / (ρ * c)⁻¹ + sinusoidalProfile QM₀ εQM Ω t) * w t) t := fun t ht ↦ by
    have hS0 : S_pos (t - τ₀) = 0 := by
      dsimp only [S_pos]; rw [ite_eq_right_iff]; intro h; linarith [ht.2]
    have hd := hw_deriv t ht.1; rw [hS0, add_zero] at hd
    exact hd.congr_deriv (by rw [div_inv_eq_mul])
  have hy_ode2 : ∀ t ∈ Ioi τ₀, HasDerivAt (fun s ↦ sinusoidalProfile M₀ εM Ω s * w s)
      (-(2 / (ρ * c)⁻¹ + sinusoidalProfile QM₀ εQM Ω t) * w t + 1 * S (t - τ₀)) t := fun t ht ↦ by
    have hSp : S_pos (t - τ₀) = S (t - τ₀) := by
      dsimp only [S_pos]; rw [ite_eq_left_iff]; intro h; exact absurd (sub_pos.mpr ht.out) h
    have hd := hw_deriv t (hτ₀.trans ht); rw [hSp] at hd
    exact hd.congr_deriv (by rw [div_inv_eq_mul, one_mul])
  obtain ⟨hw_canon, ⟨Mw, hMw⟩⟩ := sinusoidal_interface_ode_uniqueness_and_bounded
    hZinv hM₀ hQM₀ hεM hεQM hΩ hτ₀ hS hSB hwc hw0 hy_ode1 hy_ode2
  have hα_pt : ∀ u, -((2 / (ρ * c)⁻¹ + sinusoidalProfile QM₀ εQM Ω (τ₀ + u)) /
      sinusoidalProfile M₀ εM Ω (τ₀ + u)) = α_eff (τ₀ + u) := fun u ↦ by
    simp only [α_eff, div_inv_eq_mul]
  have hσ_eq : ∀ t ≥ 0, rightLimit (fun y ↦ σ y t) x₀ = σPlus_canon t := fun t ht ↦ by
    have hwt := hw_canon t ht
    have hsig : rightLimit (fun y ↦ σ y t) x₀ = -(ρ * c) * w t := by
      dsimp [w, σPlus]; field_simp [hZ.ne']
    rw [hsig, hwt]; dsimp only [σPlus_canon]
    rw [show (fun u ↦ -((2 / (ρ * c)⁻¹ + sinusoidalProfile QM₀ εQM Ω (τ₀ + u)) /
      sinusoidalProfile M₀ εM Ω (τ₀ + u))) = fun u ↦ α_eff (τ₀ + u) from funext hα_pt,
      show (fun u : ℝ ↦ (1 : ℝ) * S u) = S from funext fun u ↦ one_mul _]
    split_ifs <;> ring
  have hS_pos_neg : ∀ τ ≤ 0, S_pos τ = 0 := fun τ hτ ↦ by
    dsimp only [S_pos]; rw [ite_eq_right_iff]; intro h; linarith
  have hσ_canon_neg : ∀ τ ≤ 0, σPlus_canon τ = 0 := fun τ hτ ↦ by
    dsimp only [σPlus_canon]; rw [ite_eq_left_iff]; intro h; linarith
  have hwv_canon_neg : ∀ τ ≤ 0, wv_canon τ = 0 := fun τ hτ ↦ by
    dsimp only [wv_canon]; rw [hσ_canon_neg τ hτ, hS_pos_neg (τ - τ₀) (by linarith)]; ring
  have hσ_canon_bdd : ∀ τ : ℝ, |σPlus_canon τ| ≤ (ρ * c) * Mw := fun τ ↦ by
    by_cases hτ : 0 ≤ τ
    · have heq : σPlus_canon τ = -(ρ * c) * w τ := by
        rw [← hσ_eq τ hτ]; dsimp [w, σPlus]; field_simp [hZ.ne']
      rw [heq, abs_mul, abs_neg, abs_of_pos hZ]; exact mul_le_mul_of_nonneg_left (hMw τ hτ) hZ.le
    · rw [hσ_canon_neg τ (le_of_not_ge hτ), abs_zero]
      exact mul_nonneg hZ.le ((abs_nonneg (w 0)).trans (hMw 0 le_rfl))
  have hjL0 : ∀ s ≥ 0, (1 / 2 : ℝ) *
      (leftLimit (fun y ↦ v y s) x₀ + leftLimit (fun y ↦ σ y s) x₀ / (ρ * c)) =
      wv_canon s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hs0
    · rw [hv20_0, hσ20_0]; dsimp only [wv_canon]
      rw [hσ_canon_neg 0 le_rfl, hS_pos_neg (0 - τ₀) (by linarith)]; ring
    · obtain ⟨_, _, _, _, heq_v, _⟩ := (hasModulatedJumpAt_def _ _ _ _ _).mp (hjump s hs0)
      have h0 : jumpAt (fun x ↦ v x s) x₀ = 0 := by
        simpa only [sinusoidalInterfaceModulation_compliance,
          sinusoidalInterfaceModulation_complianceDissip, Pi.zero_apply, zero_mul, deriv_const,
          add_zero] using heq_v
      have hvR : rightLimit (fun x ↦ v x s) x₀ = -(σPlus_canon s / (ρ * c)) := by
        have htr := hJL3_tr s hs0.le; rw [hσ_eq s hs0.le] at htr
        field_simp [hZ.ne'] at htr ⊢; linarith
      have hv_lim : leftLimit (fun x ↦ v x s) x₀ = rightLimit (fun x ↦ v x s) x₀ :=
        (sub_eq_zero.mp (by rwa [jumpAt_def] at h0)).symm
      have hvL : leftLimit (fun x ↦ v x s) x₀ = -(σPlus_canon s / (ρ * c)) := hv_lim.trans hvR
      have h2 := hJR2_tr s hs0.le; rw [hvL] at h2 ⊢
      dsimp only [wv_canon, S_pos, τ₀] at h2 ⊢
      generalize (if 0 < s - (x₀ - x_s) / c then S (s - (x₀ - x_s) / c) else 0) = a at h2 ⊢
      field_simp [hZ.ne'] at h2 ⊢; linarith
  obtain ⟨B, hB⟩ := hSB
  let B₀ := max B 0
  have hS_pos_all : ∀ τ : ℝ, |S_pos τ| ≤ B₀ := fun τ ↦ by
    dsimp only [S_pos, B₀]; split_ifs with hτ
    · exact (hB τ hτ.le).trans (le_max_left B 0)
    · rw [abs_zero]; exact le_max_right B 0
  let Mv := Mw + B₀ / (2 * (ρ * c))
  have hwv_b : ∀ τ : ℝ, |wv_canon τ| ≤ Mv := fun τ ↦ by
    calc |wv_canon τ| = |σPlus_canon τ + S_pos (τ - τ₀) / 2| / (ρ * c) := by
          dsimp only [wv_canon]; rw [abs_neg, abs_div, abs_of_pos hZ]
      _ ≤ (|σPlus_canon τ| + |S_pos (τ - τ₀)| / 2) / (ρ * c) := by
          refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hZ.le
          rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      _ ≤ ((ρ * c) * Mw + B₀ / 2) / (ρ * c) :=
          div_le_div_of_nonneg_right (add_le_add (hσ_canon_bdd τ)
            (div_le_div_of_nonneg_right (hS_pos_all _) two_pos.le)) hZ.le
      _ = Mv := by dsimp only [Mv]; field_simp [hZ.ne']
  have hvR_eq : ∀ s ≥ 0, rightLimit (fun y ↦ v y s) x₀ =
      (if 0 < s - (x₀ - x_s) / c then S_pos (s - (x₀ - x_s) / c) else 0) / (2 * (ρ * c)) +
        wv_canon s := fun s hs ↦ by
    have htr := hJL3_tr s hs; rw [hσ_eq s hs] at htr
    have hvR : rightLimit (fun y ↦ v y s) x₀ = -(σPlus_canon s / (ρ * c)) := by
      field_simp [hZ.ne'] at htr ⊢; linarith
    rw [hvR]; dsimp only [wv_canon, S_pos, τ₀]; split_ifs <;> field_simp [hZ.ne'] <;> ring
  have hjs_pos : ∀ t > 0, HasPointSourceJumpAt x_s S_pos v σ t := fun t ht ↦ by
    rw [hasPointSourceJumpAt_def]
    simpa only [S_pos, ite_eq_left_iff.mpr fun h ↦ absurd ht h] using
      (hasPointSourceJumpAt_def x_s S v σ t).mp (hjs t ht)
  obtain ⟨hrecon_out, Mv', Mσ', MtV', Mtσ', hbdd_out⟩ := three_strip_pointSource_recon_and_bounds
    hρ hc hxs (fun t ht ↦ hS_pos_all t) hwv_canon_neg hwv_canon_neg hwv_b hwv_b
    hpde h1v h1σ h2v h2σ h3v h3σ hinit hjs_pos hjL0 hvR_eq
  have hS_pos_pos : (fun τ ↦ if 0 < τ then S_pos τ else 0) = S_pos := funext fun τ ↦ by
    dsimp only [S_pos]; split_ifs <;> rfl
  refine ⟨hσ_eq, fun x hx1 hx2 t ht ↦ ?_, Mv', Mσ', MtV', Mtσ', fun x hx1 hx2 t ht ↦ ?_⟩
  · have hxy := hrecon_out x hx1 hx2 t ht
    rw [hS_pos_pos, ← incidentVel_eq_outWave, ← incidentStress_eq_outWave] at hxy
    simpa only [outWave_apply] using hxy
  · simpa only [hS_pos_pos, ← incidentVel_eq_outWave, ← incidentStress_eq_outWave] using
      hbdd_out x hx1 hx2 t ht

/-- Joint nondegenerate witness verifying all hypotheses and conclusions of
`sinusoidal_compliance_pointSource_uniqueness_and_bounded` on `plexiglassMedium` and
`truncatedSinusoidPulse 45`. -/
theorem plexiglass_pointSource_uniqueness_nondegenerate (x₀ x_s : ℝ) (hxs : x_s < x₀) :
    let C₀ : ℝ := (2450000000 : ℝ)⁻¹; let QC₀ : ℝ := 2e-7; let S := truncatedSinusoidPulse 45
    let εC : ℝ := 3 / 4; let εQC : ℝ := 1 / 2; let Ω : ℝ := 200 * Real.pi
    let I := sinusoidalInterfaceModulation C₀ 0 QC₀ 0 εC 0 εQC 0 Ω
      (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    let τ₀ : ℝ := (x₀ - x_s) / 2800
    let α_eff : ℝ → ℝ := fun t ↦
      -((2 / (1200 * 2800) + sinusoidalProfile QC₀ εQC Ω t) / sinusoidalProfile C₀ εC Ω t)
    let vPlus_canon : ℝ → ℝ := fun t ↦ if t ≤ τ₀ then 0 else
      duhamelSolution (fun u ↦ α_eff (τ₀ + u)) (fun u ↦ S u / (1200 * 2800) ^ 2) 0 (t - τ₀) /
        sinusoidalProfile C₀ εC Ω t
    ∃ v σ : ℝ → ℝ → ℝ,
      (∀ t ≥ 0, rightLimit (fun y ↦ v y t) x₀ = vPlus_canon t) ∧
      (∀ t > 0, HasModulatedJumpAt I x₀ v σ t) ∧
      (∀ t > 0, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Iio x₀ →
        (∫ x : ℝ, (1200 * deriv (fun s ↦ v x s) t * φ x + σ x t * deriv φ x)) = S t * φ x_s ∧
        (∫ x : ℝ, (deriv (fun s ↦ σ x s) t * φ x + 1200 * 2800 ^ 2 * v x t * deriv φ x)) = 0) ∧
      (∃ x, x ≠ x_s ∧ x ≠ x₀ ∧ ∃ t > 0, v x t ≠ 0) ∧
      (∃ Mv Mσ MtV Mtσ : ℝ, ∀ x, x ≠ x_s → x ≠ x₀ → ∀ t ≥ 0,
        |v x t - incidentPointSourceVel 1200 2800 x_s (fun τ ↦ if 0 < τ then S τ else 0) x t| ≤ Mv ∧
        |σ x t - incidentPointSourceStress 2800 x_s (fun τ ↦ if 0 < τ then S τ else 0) x t| ≤ Mσ ∧
        |v x t| ≤ MtV ∧ |σ x t| ≤ Mtσ) := by
  intro C₀ QC₀ S εC εQC Ω I τ₀ α_eff vPlus_canon
  have hfc : (0 : ℝ) < 45 := by norm_num
  have hS6 : ContDiff ℝ 6 S := contDiff_six_truncatedSinusoidPulse hfc
  have hS1 : ContDiff ℝ 1 S := hS6.of_le (by decide)
  have hS_diff : Differentiable ℝ S := hS1.differentiable (by decide)
  have hdS_cont : Continuous (deriv S) := hS1.continuous_deriv le_rfl
  have hS_neg : ∀ τ ≤ 0, S τ = 0 := fun _ hτ ↦ truncatedSinusoidPulse_eq_zero_of_le_zero hτ
  obtain ⟨hρ, hc, hZ⟩ : (0 : ℝ) < 1200 ∧ (0 : ℝ) < 2800 ∧ (0 : ℝ) < 1200 * 2800 := by norm_num
  obtain ⟨vPlus, hv0, _, hvode, hsc0, _, hsc_jump, _⟩ :=
    sinusoidal_compliance_scattered_fields_bounded (ρ := 1200) (c := 2800) hρ hc hxs
      (C₀ := C₀) (QC₀ := QC₀) (εC := εC) (εQC := εQC) (Ω := Ω) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (mul_pos (by norm_num) Real.pi_pos) hS_diff hS_neg
      ⟨2, fun t _ ↦ truncatedSinusoidPulse_bounded 45 t⟩
  have hvPlus_le0 : ∀ τ ≤ 0, vPlus τ = 0 := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ with rfl | hlt
    · exact hv0
    · have h0 := (hsc0 (x₀ - 2800 * τ)).1
      simp only [scatteredPointSourceVel, show ¬ (x₀ - 2800 * τ < x₀) by linarith, ↓reduceIte,
        show 0 - (x₀ - 2800 * τ - x₀) / 2800 = τ by ring] at h0
      rw [hS_neg (τ - (x₀ - x_s) / 2800) (by linarith [div_pos (sub_pos.mpr hxs) hc]), zero_div,
        sub_zero] at h0; exact h0
  let w : ℝ → ℝ := fun τ ↦ vPlus τ - S (τ - τ₀) / (2 * (1200 * 2800))
  have hvPlus_diff : Differentiable ℝ vPlus := fun s ↦ (hvode s).differentiableAt
  have hw_diff : Differentiable ℝ w :=
    hvPlus_diff.sub ((hS_diff.comp (differentiable_id.sub_const τ₀)).div_const _)
  have hdw_c : Continuous (deriv w) := by
    let αc := complianceOdeCoeffA (1200 * 2800) C₀ QC₀ εC εQC Ω
    have : deriv w = fun τ ↦ (αc τ * vPlus τ + S (τ - τ₀) / ((1200 * 2800) ^ 2 *
        sinusoidalProfile C₀ εC Ω τ)) - deriv S (τ - τ₀) / (2 * (1200 * 2800)) := by
      ext τ
      have hds : HasDerivAt (fun r ↦ S (r - τ₀) / (2 * (1200 * 2800)))
          (deriv S (τ - τ₀) / (2 * (1200 * 2800))) τ := by
        simpa using ((hS_diff (τ - τ₀)).hasDerivAt.comp τ
          ((hasDerivAt_id τ).sub_const τ₀)).div_const (2 * (1200 * 2800))
      exact ((hvode τ).sub hds).deriv
    rw [this]
    exact (((continuous_complianceOdeCoeffA (1200 * 2800) C₀ QC₀ (by norm_num) εQC Ω).mul
      hvPlus_diff.continuous).add (hS_diff.continuous.comp (continuous_id.sub continuous_const)
        |>.div (continuous_const.mul (continuous_sinusoidalProfile C₀ εC Ω)) fun τ ↦
          mul_ne_zero (pow_ne_zero 2 hZ.ne') (sinusoidalProfile_pos (by norm_num) (by norm_num)
            Ω τ).ne')).sub ((hdS_cont.comp (continuous_id.sub continuous_const)).div_const _)
  have hdneg_c : Continuous (deriv fun τ ↦ -w τ) := by
    rw [show deriv (fun τ ↦ -w τ) = fun τ ↦ -deriv w τ from funext fun τ ↦ deriv.fun_neg]
    exact hdw_c.neg
  have hτ₀ : 0 < τ₀ := div_pos (sub_pos.mpr hxs) hc
  have hw_le0 : ∀ τ ≤ 0, w τ = 0 := fun τ hτ ↦ by
    dsimp only [w]; rw [hvPlus_le0 τ hτ, hS_neg _ (by linarith), zero_div, sub_zero]
  obtain ⟨hpde, h1v, h1σ, h2v, h2σ, h3v, h3σ, hinit, hvt_int, hσt_int, hdist⟩ :=
    two_outWave_pointSource_hypotheses hρ hc hxs hS_diff hdS_cont hS_neg hw_diff.neg hdneg_c
      (fun τ hτ ↦ by change -w τ = 0; rw [hw_le0 τ hτ, neg_zero]) hw_diff hw_le0
  let uV : ℝ → ℝ := fun τ ↦ S τ / (2 * (1200 * 2800))
  let v : ℝ → ℝ → ℝ := fun x t ↦ outWave 2800 x_s uV uV x t + outWave 2800 x₀ (fun τ ↦ -w τ) w x t
  let σ : ℝ → ℝ → ℝ := fun x t ↦
    outWave 2800 x_s (fun τ ↦ S τ / 2) (fun τ ↦ -S τ / 2) x t +
    outWave 2800 x₀ (fun τ ↦ (1200 * 2800) * (-w τ)) (fun τ ↦ -(1200 * 2800) * w τ) x t
  have hv_id : v = fun x t ↦ incidentPointSourceVel 1200 2800 x_s S x t +
      scatteredPointSourceVel 1200 2800 x₀ x_s S vPlus x t := by
    ext x t
    simp only [v, incidentPointSourceVel, scatteredPointSourceVel, outWave_apply, w, uV, τ₀]
  have hσ_id : σ = fun x t ↦ incidentPointSourceStress 2800 x_s S x t +
      scatteredPointSourceStress 1200 2800 x₀ x_s S vPlus x t := by
    ext x t; simp only [σ, incidentPointSourceStress, scatteredPointSourceStress, outWave_apply,
      w, τ₀]; split_ifs <;> ring
  have hjump : ∀ t > 0, HasModulatedJumpAt I x₀ v σ t := fun t ht ↦ by
    simpa only [← hv_id, ← hσ_id] using (hsc_jump t ht).1
  obtain ⟨hv_eq, _, Mv, Mσ, MtV, Mtσ, hbdd⟩ :=
    sinusoidal_compliance_pointSource_uniqueness_and_bounded hρ hc hxs
      (C₀ := C₀) (QC₀ := QC₀) (εC := εC) (εQC := εQC) (Ω := Ω) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (mul_pos (by norm_num) Real.pi_pos)
      hS_diff.continuous.continuousOn ⟨2, fun t _ ↦ truncatedSinusoidPulse_bounded 45 t⟩
      hpde h1v h1σ h2v h2σ h3v h3σ hinit hvt_int hσt_int hdist hjump
  have hnontriv : ∃ x, x ≠ x_s ∧ x ≠ x₀ ∧ ∃ t > 0, v x t ≠ 0 := by
    by_contra hzero; push Not at hzero
    have hvPlus_pos : ∀ s > 0, vPlus s = 0 := fun s hs ↦ by
      have hval := hzero (x₀ + 2800) (by linarith) (by linarith) (s + 1) (by linarith)
      simp only [v, outWave_apply, w, uV, τ₀, show ¬ (x₀ + 2800 < x_s) by linarith,
        show ¬ (x₀ + 2800 < x₀) by linarith, ↓reduceIte] at hval
      rw [show s + 1 - (x₀ + 2800 - x_s) / 2800 = s - (x₀ - x_s) / 2800 by ring,
        show s + 1 - (x₀ + 2800 - x₀) / 2800 = s by ring] at hval
      linarith
    let t₁ := τ₀ + 1 / (4 * 45)
    have ht₁ : 0 < t₁ := add_pos hτ₀ (by norm_num)
    have hev : vPlus =ᶠ[𝓝 t₁] 0 := by
      filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds ht₁] with s hs
      exact hvPlus_pos s hs
    have h0 := ((hvode t₁).congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const t₁ 0)
    rw [hvPlus_pos t₁ ht₁, mul_zero, zero_add] at h0
    have hS14 : S (t₁ - (x₀ - x_s) / 2800) = 1 := by
      rw [show t₁ - (x₀ - x_s) / 2800 = 1 / (4 * 45) by dsimp [t₁, τ₀]; ring]
      exact truncatedSinusoidPulse_quarter_inv hfc
    rw [hS14] at h0
    have hpos := mul_pos (pow_pos hZ 2)
      (sinusoidalProfile_pos (X₀ := C₀) (ε := εC) (by norm_num) (by norm_num) Ω t₁)
    exact (div_pos one_pos hpos).ne' h0
  exact ⟨v, σ, hv_eq, hjump, hdist, hnontriv, Mv, Mσ, MtV, Mtσ, hbdd⟩

end Papers.arxiv_2503_23129
