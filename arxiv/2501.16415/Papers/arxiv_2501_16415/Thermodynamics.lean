module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicheng Tang, Pradip Kattel, J. H. Pixley,
   Natan Andrei, "Two Channel Kondo behavior in the quantum XX chain with a boundary defect",
   arXiv:2501.16415 (v1), https://arxiv.org/abs/2501.16415v1, DOI:
   https://doi.org/10.1103/t78z-pyfr. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2501_16415.BoundaryCFT
public import Papers.arxiv_2501_16415.FockSpectrum
public import Papers.arxiv_2501_16415.FreeEnergyDefs

import PaperLib.Analysis.SpecialFunctions.HyperbolicIntegrals
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Thermodynamic Free Energy, Impurity Entropy, $g$-Theorem Flow, and Partition Function Bridge

Formalizes finite-temperature free-energy convergence for arbitrary bulk chain length $N$ across all
$J > 0$ ($0 < J < \sqrt{2}$, $J = \sqrt{2}$, $J > \sqrt{2}$), Sommerfeld $\mathcal{O}(T^3)$
free-energy and $\mathcal{O}(T^2)$ impurity-entropy expansions, infrared ($\ln\sqrt{2}$) and
ultraviolet ($\ln 2$) entropy limits, $g$-theorem monotonicity dichotomy, and the exact
operator-trace / partition-function bridge on `QubitSpace (N + 1)` linking `spinHamiltonian N J`
to `discreteUncoupledFreeEnergyN`, `discreteCoupledFreeEnergyN`, and `impurityFreeEnergy`
(Eqs. (7)–(9) and `main.tex:279–290` of Tang–Kattel–Pixley–Andrei, `arXiv:2501.16415v1`).

All definitions and theorems use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2501_16415

open Asymptotics Filter MeasureTheory QuantumInformation Set
open scoped Topology

private lemma sq_lt_two_of_lt_sqrt {J : ℝ} (h0 : 0 ≤ J) (h2 : J < Real.sqrt 2) : J ^ 2 < 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
private lemma two_lt_sq_of_sqrt_lt {J : ℝ} (h2 : Real.sqrt 2 < J) : 2 < J ^ 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
private lemma sq_ne_two_of_ne_sqrt {J : ℝ} (h0 : 0 < J) (hne : J ≠ Real.sqrt 2) : J ^ 2 ≠ 2 :=
  fun h ↦ hne <| by rw [← Real.sqrt_sq h0.le, h]
private lemma phaseShiftDeriv_denom_pos_lower {J : ℝ} (h0 : 0 < J) (h2 : J ^ 2 ≠ 2) :
    ∃ m : ℝ, 0 < m ∧ ∀ k : ℝ, m ≤ (2 - J ^ 2) ^ 2 * Real.cos k ^ 2 + J ^ 4 * Real.sin k ^ 2 := by
  refine ⟨min ((2 - J ^ 2) ^ 2) (J ^ 4),
    lt_min (sq_pos_of_ne_zero (sub_ne_zero.mpr h2.symm)) (by positivity), fun k ↦ ?_⟩
  nlinarith [Real.cos_sq_add_sin_sq k, min_le_left ((2 - J ^ 2) ^ 2) (J ^ 4),
    min_le_right ((2 - J ^ 2) ^ 2) (J ^ 4), sq_nonneg (Real.cos k), sq_nonneg (Real.sin k)]
private lemma abs_phaseShiftDeriv_le {J : ℝ} (h0 : 0 < J) (h2 : J ^ 2 ≠ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, |phaseShiftDeriv J k| ≤ C := by
  obtain ⟨m, hm, hden⟩ := phaseShiftDeriv_denom_pos_lower h0 h2
  refine ⟨(|J ^ 2 * (2 - J ^ 2)| + 1) / m, by positivity, fun k ↦ ?_⟩
  rw [phaseShiftDeriv_def, abs_div, abs_of_pos (lt_of_lt_of_le hm (hden k))]
  exact div_le_div₀ (by positivity) (by linarith) hm (hden k)
private lemma continuous_phaseShiftDeriv {J : ℝ} (h0 : 0 < J) (h2 : J ^ 2 ≠ 2) :
    Continuous (phaseShiftDeriv J) := by
  obtain ⟨_, _, hden⟩ := phaseShiftDeriv_denom_pos_lower h0 h2
  exact funext (phaseShiftDeriv_def J) ▸
    continuous_const.div (by fun_prop) fun k h ↦ by linarith [hden k]
private lemma one_add_exp_ne_zero (u : ℝ) : 1 + Real.exp u ≠ 0 := by positivity
private lemma log_one_add_exp_le_exp (u : ℝ) : Real.log (1 + Real.exp u) ≤ Real.exp u :=
  (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
private lemma log_one_add_exp_le_log_two {u : ℝ} (hu : u ≤ 0) :
    Real.log (1 + Real.exp u) ≤ Real.log 2 :=
  Real.log_le_log (by positivity) (by linarith [Real.exp_le_one_iff.mpr hu])
private lemma hasDerivAt_log_one_add_exp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ Real.log (1 + Real.exp (f t))) (f' / (1 + Real.exp (-f x))) x := by
  refine ((((Real.hasDerivAt_exp _).comp x hf).const_add 1).log
    (one_add_exp_ne_zero _)).congr_deriv ?_
  rw [Function.comp_apply, div_eq_div_iff (one_add_exp_ne_zero _) (one_add_exp_ne_zero _)]
  linear_combination f' * (by simp [← Real.exp_add] : Real.exp (f x) * Real.exp (-f x) = 1)
private lemma cos_nonneg_halfPi {k : ℝ} (hk : k ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    0 ≤ 2 * Real.cos k :=
  mul_nonneg zero_le_two (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hk.1], hk.2⟩)
private lemma log_sqrt_two_eq : Real.log (Real.sqrt 2) = (1 / 2 : ℝ) * Real.log 2 := by
  rw [Real.log_sqrt (by norm_num)]; ring
private lemma tendsto_log_one_add_exp_div_atTop (c : ℝ) :
    Tendsto (fun T : ℝ ↦ Real.log (1 + Real.exp (c / T))) atTop (nhds (Real.log 2)) :=
  (Real.continuousAt_log (by norm_num)).tendsto.comp <| by
    simpa [one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((Real.continuous_exp.tendsto 0).comp ((tendsto_const_nhds (x := c)).div_atTop tendsto_id))
private lemma tendsto_log_one_add_exp_neg_div_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ ↦ Real.log (1 + Real.exp (-c / T))) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h : Tendsto (fun T : ℝ ↦ Real.log (1 + Real.exp (-(c * T⁻¹)))) (nhdsWithin 0 (Ioi 0))
      (nhds (Real.log 1)) := (Real.continuousAt_log one_ne_zero).tendsto.comp <| by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero)))
  simpa [Real.log_one, div_eq_mul_inv, neg_mul] using h
private lemma continuous_modeFreeEnergy (T : ℝ) : Continuous (modeFreeEnergy T) :=
  (funext (modeFreeEnergy_def T)) ▸ ((by fun_prop : Continuous fun k : ℝ ↦
    1 + Real.exp (-2 * Real.cos k / T)).log fun _ ↦ one_add_exp_ne_zero _)
private lemma modeFreeEnergy_le_log_two {T k : ℝ} (hT : 0 < T) (hk : k ∈ Icc 0 (Real.pi / 2)) :
    modeFreeEnergy T k ≤ Real.log 2 := (modeFreeEnergy_def T k).symm ▸ log_one_add_exp_le_log_two
  (div_nonpos_of_nonpos_of_nonneg (by linarith [cos_nonneg_halfPi hk]) hT.le)
private lemma continuous_fermiModeEntropy_two_cos (T : ℝ) :
    Continuous (fun k : ℝ ↦ fermiModeEntropy T (2 * Real.cos k)) :=
  (funext fun k ↦ fermiModeEntropy_def T (2 * Real.cos k)) ▸ (((by fun_prop : Continuous fun
    k : ℝ ↦ 1 + Real.exp (-(2 * Real.cos k) / T)).log fun _ ↦ one_add_exp_ne_zero _).add
      ((by fun_prop : Continuous fun k : ℝ ↦ 2 * Real.cos k / T).div (by fun_prop)
        fun _ ↦ one_add_exp_ne_zero _))
private lemma abs_fermiModeEntropy_two_cos_le {T k : ℝ} (hT : 0 < T)
    (hk : k ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    |fermiModeEntropy T (2 * Real.cos k)| ≤ Real.log 2 + 1 := by
  have hc := cos_nonneg_halfPi hk
  rw [abs_of_nonneg (fermiModeEntropy_nonneg hT hc), fermiModeEntropy_def]
  exact add_le_add (log_one_add_exp_le_log_two (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hc) hT.le)) ((div_le_one (by positivity)).mpr
      (by linarith [Real.add_one_le_exp (2 * Real.cos k / T)]))

/-! ### 2. Sommerfeld Integrals, Low-Temperature Asymptotics, and $g$-Theorem Flow -/
private lemma integrableOn_log_one_add_exp_neg_two :
    IntegrableOn (fun x : ℝ ↦ Real.log (1 + Real.exp (-2 * x))) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).mono'
    (Continuous.log (by fun_prop) fun _ ↦ one_add_exp_ne_zero _).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun x _ ↦ by
      rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-2 * x)]))]
      exact log_one_add_exp_le_exp _)
private lemma integrableOn_two_mul_x_div_one_add_exp_two_mul_x :
    IntegrableOn (fun x : ℝ ↦ (2 * x) / (Real.exp (2 * x) + 1)) (Ioi 0) :=
  ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul 2).mono'
    (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      refine (div_le_div₀ (by positivity) (show 2 * x ≤ 2 * Real.exp x by
        linarith [Real.add_one_le_exp x]) (Real.exp_pos _) (by linarith)).trans_eq ?_
      rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring)
/-- Fermi–Dirac moment integral
$\int_0^\infty \frac{2x}{e^{2x} + 1}\,dx = \frac{\pi^2}{24}$ (`main.tex:279–284`). -/
theorem integral_two_mul_x_div_one_add_exp_two_mul_x :
    ∫ x in Ioi (0 : ℝ), (2 * x) / (Real.exp (2 * x) + 1) = Real.pi ^ 2 / 24 := by
  have hcomp := integral_comp_mul_left_Ioi
    (fun x : ℝ ↦ (2 * x) / (Real.exp (2 * x) + 1)) 0 Real.pi_pos
  rw [mul_zero, smul_eq_mul, show ∫ t in Ioi (0 : ℝ), (2 * (Real.pi * t)) /
      (Real.exp (2 * (Real.pi * t)) + 1) = (2 * Real.pi) * (1 / 48) by
    rw [← Real.integral_t_div_exp_two_pi_add_one, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring_nf,
    eq_comm, inv_mul_eq_iff_eq_mul₀ Real.pi_ne_zero] at hcomp
  exact hcomp.trans (by ring)
/-- Sommerfeld integral $\int_0^\infty \ln(1 + e^{-2x})\,dx = \frac{\pi^2}{24}$ (Eq. (9)). -/
theorem integral_log_one_add_exp_neg_two :
    ∫ x in Ioi (0 : ℝ), Real.log (1 + Real.exp (-2 * x)) = Real.pi ^ 2 / 24 := by
  let g (x : ℝ) : ℝ := x * Real.log (1 + Real.exp (-2 * x))
  have hderiv (x : ℝ) : HasDerivAt g (Real.log (1 + Real.exp (-2 * x)) -
      (2 * x) / (Real.exp (2 * x) + 1)) x := by
    refine ((hasDerivAt_id x).mul
      (hasDerivAt_log_one_add_exp ((hasDerivAt_id x).const_mul (-2 : ℝ)))).congr_deriv ?_
    simp only [id_eq, one_mul, neg_mul, neg_neg, add_comm 1 (Real.exp (2 * x))]; ring
  have hg_lim : Tendsto g atTop (nhds 0) := squeeze_zero'
    ((eventually_gt_atTop (0 : ℝ)).mono fun x (hx : 0 < x) ↦
      mul_nonneg hx.le (Real.log_nonneg (by linarith [Real.exp_pos (-2 * x)])))
    ((eventually_gt_atTop (0 : ℝ)).mono fun x (hx : 0 < x) ↦
      mul_le_mul_of_nonneg_left (log_one_add_exp_le_exp _) hx.le)
    (by simpa only [mul_zero] using (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop two_pos)).const_mul (1 / 2 : ℝ)).congr fun x ↦ by
          simp only [Function.comp_apply, pow_one, id_eq, neg_mul]; ring)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hderiv x)
    (integrableOn_log_one_add_exp_neg_two.sub integrableOn_two_mul_x_div_one_add_exp_two_mul_x)
    hg_lim
  rw [show g 0 = 0 by simp [g], sub_zero, integral_sub integrableOn_log_one_add_exp_neg_two
    integrableOn_two_mul_x_div_one_add_exp_two_mul_x, sub_eq_zero] at hftc
  exact hftc.trans integral_two_mul_x_div_one_add_exp_two_mul_x
/-- Scaled fermionic entropy integral $\int_0^\infty s_{\mathrm{F}}(1, 2x)\,dx = \frac{\pi^2}{12}$
(`main.tex:279–284`). -/
theorem integral_fermiModeEntropy_one_two_mul :
    ∫ x in Ioi (0 : ℝ), fermiModeEntropy 1 (2 * x) = Real.pi ^ 2 / 12 := by
  have heq : (fun x : ℝ ↦ fermiModeEntropy 1 (2 * x)) = fun x ↦
      Real.log (1 + Real.exp (-2 * x)) + (2 * x) / (Real.exp (2 * x) + 1) := by
    ext x; rw [fermiModeEntropy_def]; simp only [div_one, neg_mul, add_comm 1 (Real.exp (2 * x))]
  rw [heq, integral_add integrableOn_log_one_add_exp_neg_two
      integrableOn_two_mul_x_div_one_add_exp_two_mul_x,
    integral_log_one_add_exp_neg_two, integral_two_mul_x_div_one_add_exp_two_mul_x]
  ring
private lemma x_sub_sin_le_half_sq {x : ℝ} (hx : 0 ≤ x) : x - Real.sin x ≤ x ^ 2 / 2 := by
  have hg₁ : MonotoneOn (fun t : ℝ ↦ t + Real.cos t - 1) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ s + Real.cos s - 1) (1 - Real.sin t) t :=
        (((hasDerivAt_id t).add (Real.hasDerivAt_cos t)).sub_const 1).congr_deriv (by ring)
      rw [hd.deriv]; linarith [Real.sin_le_one t]
  have hg₂ : MonotoneOn (fun t : ℝ ↦ t ^ 2 / 2 + Real.sin t - t) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ by
      rw [interior_Ici] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 + Real.sin s - s) (t + Real.cos t - 1) t :=
        ((((hasDerivAt_pow 2 t).div_const 2).add (Real.hasDerivAt_sin t)).sub
          (hasDerivAt_id t)).congr_deriv (by ring)
      rw [hd.deriv]; simpa using hg₁ (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht.le
  have h2 := hg₂ (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx; norm_num at h2; linarith
private lemma exp_neg_div_le {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    Real.exp (-(a / T)) ≤ T / a := by
  have h1 : a / T ≤ Real.exp (a / T) := by linarith [Real.add_one_le_exp (a / T)]
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) ha]
  nlinarith [div_mul_cancel₀ a hT.ne']
private lemma abs_phaseShiftDeriv_sub_pi_div_two_le {J : ℝ} (hJ0 : 0 < J) (hJ2 : J ^ 2 ≠ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ,
      |phaseShiftDeriv J (Real.pi / 2 - x) - phaseShiftDeriv J (Real.pi / 2)| ≤ K * x ^ 2 := by
  obtain ⟨m, hm, hden⟩ := phaseShiftDeriv_denom_pos_lower hJ0 hJ2
  refine ⟨|(2 - J ^ 2) * (J ^ 4 - (2 - J ^ 2) ^ 2)| / (J ^ 2 * m), by positivity, fun x ↦ ?_⟩
  let D : ℝ := (2 - J ^ 2) ^ 2 * Real.cos (Real.pi / 2 - x) ^ 2 +
    J ^ 4 * Real.sin (Real.pi / 2 - x) ^ 2
  have hD_pos : 0 < D := lt_of_lt_of_le hm (hden (Real.pi / 2 - x))
  have hdiff : phaseShiftDeriv J (Real.pi / 2 - x) - phaseShiftDeriv J (Real.pi / 2) =
      ((2 - J ^ 2) * (J ^ 4 - (2 - J ^ 2) ^ 2) * Real.sin x ^ 2) / (J ^ 2 * D) := by
    rw [phaseShiftDeriv_def, phaseShiftDeriv_pi_div_two hJ0.ne']
    change J ^ 2 * (2 - J ^ 2) / D - (2 - J ^ 2) / J ^ 2 = _
    field_simp [hD_pos.ne', hJ0.ne']; dsimp only [D]
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      show Real.cos x ^ 2 = 1 - Real.sin x ^ 2 by linarith [Real.sin_sq_add_cos_sq x]]; ring
  rw [hdiff, abs_div, abs_mul, abs_sq, abs_of_pos (mul_pos (sq_pos_of_pos hJ0) hD_pos)]
  have hsin2 : Real.sin x ^ 2 ≤ x ^ 2 := by
    simpa [abs_sq] using sq_le_sq.mpr (Real.abs_sin_le_abs (x := x))
  refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsin2 (abs_nonneg _))
    (mul_pos (sq_pos_of_pos hJ0) hm) (mul_le_mul_of_nonneg_left (hden _) (sq_nonneg J))).trans_eq
    (by ring)
private lemma abs_log_one_add_exp_neg_sub_le {y₁ y₂ : ℝ} (h12 : y₁ ≤ y₂) :
    |Real.log (1 + Real.exp (-y₁)) - Real.log (1 + Real.exp (-y₂))| ≤
      Real.exp (-y₁) * (y₂ - y₁) := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · simp
  · let φ (y : ℝ) : ℝ := Real.log (1 + Real.exp (-y))
    have hderiv (y : ℝ) : HasDerivAt φ (-1 / (1 + Real.exp y)) y := by
      simpa [φ, neg_neg] using hasDerivAt_log_one_add_exp ((hasDerivAt_id y).neg)
    obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope φ _ hlt
      (fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt) fun y _ ↦ hderiv y
    have hEq : φ y₁ - φ y₂ = (1 / (1 + Real.exp ξ)) * (y₂ - y₁) := by
      linear_combination (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hs
    have hbound : 1 / (1 + Real.exp ξ) ≤ Real.exp (-y₁) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos y₁) (by linarith [Real.exp_le_exp.mpr hξ.1.le])
    rw [abs_of_nonneg (hEq ▸ mul_nonneg (by positivity) (sub_nonneg.mpr h12)), hEq]
    exact mul_le_mul_of_nonneg_right hbound (sub_nonneg.mpr h12)
private lemma abs_fermiModeEntropy_one_sub_le {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (h12 : y₁ ≤ y₂) :
    |fermiModeEntropy 1 y₁ - fermiModeEntropy 1 y₂| ≤ y₂ * Real.exp (-y₁) * (y₂ - y₁) := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · simp
  · let ψ (y : ℝ) : ℝ := fermiModeEntropy 1 y
    have hderiv (y : ℝ) : HasDerivAt ψ (-y * Real.exp y / (1 + Real.exp y) ^ 2) y := by
      have h1 := hasDerivAt_log_one_add_exp ((hasDerivAt_id y).neg)
      have h2 := (hasDerivAt_id y).div ((Real.hasDerivAt_exp y).const_add 1)
        (one_add_exp_ne_zero y)
      refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        simp [ψ, fermiModeEntropy_def])).congr_deriv ?_
      simp only [Pi.neg_apply, id_eq, neg_neg, one_mul]; field_simp [one_add_exp_ne_zero y]; ring
    obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope ψ _ hlt
      (fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt) fun y _ ↦ hderiv y
    have hEq : ψ y₁ - ψ y₂ = (ξ * Real.exp ξ / (1 + Real.exp ξ) ^ 2) * (y₂ - y₁) := by
      linear_combination (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hs
    have hξ_pos : 0 < ξ := hy₁.trans_lt hξ.1
    have hbound : ξ * Real.exp ξ / (1 + Real.exp ξ) ^ 2 ≤ y₂ * Real.exp (-y₁) := calc
      ξ * Real.exp ξ / (1 + Real.exp ξ) ^ 2 ≤ ξ * Real.exp ξ / (Real.exp ξ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (Real.exp_pos ξ))
          (by nlinarith [Real.exp_pos ξ])
      _ = ξ * Real.exp (-ξ) := by
        rw [Real.exp_neg, sq, mul_div_mul_right _ _ (Real.exp_pos ξ).ne', div_eq_mul_inv]
      _ ≤ y₂ * Real.exp (-y₁) := mul_le_mul hξ.2.le
        (Real.exp_le_exp.mpr (by linarith [hξ.1])) (Real.exp_pos _).le (hy₁.trans h12)
    rw [abs_of_nonneg (hEq ▸ mul_nonneg (by positivity) (sub_nonneg.mpr h12)), hEq]
    exact mul_le_mul_of_nonneg_right hbound (sub_nonneg.mpr h12)
private lemma fermiModeEntropy_one_le {y : ℝ} (hy : 0 ≤ y) :
    fermiModeEntropy 1 y ≤ 3 * Real.exp (-y / 2) := by
  rw [fermiModeEntropy_def, div_one, div_one]
  have h2 : y / (1 + Real.exp y) ≤ 2 * Real.exp (-y / 2) := by
    rw [div_le_iff₀ (by positivity)]
    have hexp : Real.exp (-y / 2) * Real.exp y = Real.exp (y / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [Real.add_one_le_exp (y / 2), Real.exp_pos (-y / 2)]
  linarith [(log_one_add_exp_le_exp _).trans (Real.exp_le_exp.mpr (by linarith) :
    Real.exp (-y) ≤ Real.exp (-y / 2))]
private lemma integrableOn_pow_mul_exp_neg_mul (n : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-b * x)) (Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ)) (b := b)
    (by exact_mod_cast (by omega : (-1 : ℤ) < n)) one_pos hb).congr_fun
    (fun x (hx : 0 < x) ↦ by simp [Real.rpow_natCast, Real.rpow_one]) measurableSet_Ioi
private lemma norm_setIntegral_Ioc_le_Ioi {a : ℝ} {F G : ℝ → ℝ}
    (hG_int : IntegrableOn G (Ioi 0)) (hG_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ G u)
    (hFG : ∀ u ∈ Ioc (0 : ℝ) a, ‖F u‖ ≤ G u) :
    ‖∫ u in Ioc 0 a, F u‖ ≤ ∫ u in Ioi (0 : ℝ), G u :=
  (norm_integral_le_of_norm_le (hG_int.mono_set Ioc_subset_Ioi_self)
    ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hFG u hu)).trans
    (setIntegral_mono_set hG_int ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦
      hG_nn u hu) (Eventually.of_forall Ioc_subset_Ioi_self))
private lemma intervalIntegral_halfPi_eq_mul_Ioc (g : ℝ → ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ k in (0 : ℝ)..(Real.pi / 2), g k =
      T * ∫ u in Ioc 0 (Real.pi / (2 * T)), g (Real.pi / 2 - T * u) := by
  have hsub := intervalIntegral.integral_comp_sub_mul (f := g) (d := Real.pi / 2) hT.ne'
    (a := 0) (b := Real.pi / (2 * T))
  rw [mul_zero, sub_zero, smul_eq_mul,
    show Real.pi / 2 - T * (Real.pi / (2 * T)) = 0 by field_simp [hT.ne']; ring,
    intervalIntegral.integral_of_le (by positivity : 0 ≤ Real.pi / (2 * T))] at hsub
  rw [hsub, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
private lemma pow_three_div_six_le_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 3 / 6 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h; nlinarith [sq_nonneg u]
private lemma fermiModeEntropy_le_quadratic {T E : ℝ} (hT : 0 < T) (hTE : T < E) :
    fermiModeEntropy T E ≤ (12 / E ^ 2) * T ^ 2 := by
  let u : ℝ := E / T; have hu : 1 < u := (one_lt_div hT).mpr hTE
  have hexp := pow_three_div_six_le_exp (by positivity : 0 ≤ u)
  have h1 : Real.exp (-u) ≤ 6 / u ^ 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]; nlinarith
  have h2 : u / (1 + Real.exp u) ≤ 6 / u ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  rw [fermiModeEntropy_def, show -E / T = -u by ring]
  exact (add_le_add ((log_one_add_exp_le_exp _).trans h1) h2).trans_eq
    (by dsimp only [u]; field_simp [(hT.trans hTE).ne', hT.ne']; ring)
private lemma abs_boundModeFreeEnergy_le {J T : ℝ} (hJ2 : Real.sqrt 2 < J) (hT : 0 < T) :
    |boundModeFreeEnergy J T| ≤ (6 / boundModeEnergy J ^ 3) * T ^ 4 := by
  let E := boundModeEnergy J; have hE : 0 < E := boundModeEnergy_pos hJ2
  let u : ℝ := E / T; have hexp := pow_three_div_six_le_exp (by positivity : 0 ≤ u)
  have hle : Real.exp (-E / T) ≤ (6 / E ^ 3) * T ^ 3 := by
    rw [show -E / T = -u by ring, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos u)]
    have h6 : 1 ≤ (6 / u ^ 3) * Real.exp u := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos (div_pos hE hT) 3)]; linarith
    rwa [show (6 / E ^ 3) * T ^ 3 = 6 / u ^ 3 by dsimp only [u]; field_simp [hE.ne', hT.ne']]
  rw [boundModeFreeEnergy_def, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hT.le
    (Real.log_nonneg (by linarith [Real.exp_pos (-E / T)])))]
  exact (mul_le_mul_of_nonneg_left (log_one_add_exp_le_exp _) hT.le).trans
    ((mul_le_mul_of_nonneg_left hle hT.le).trans_eq (by ring))
private lemma sin_scaled_bounds {T u : ℝ} (hT : 0 < T) (hu : u ∈ Ioc 0 (Real.pi / (2 * T))) :
    (4 / Real.pi) * u ≤ (2 / T) * Real.sin (T * u) ∧
      (2 / T) * Real.sin (T * u) ≤ 2 * u ∧ 2 * u - (2 / T) * Real.sin (T * u) ≤ T * u ^ 2 := by
  have hTu_nn : 0 ≤ T * u := (mul_pos hT hu.1).le
  have hTu_le : T * u ≤ Real.pi / 2 := by
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * T)).mp hu.2]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left (Real.mul_le_sin hTu_nn hTu_le)
      (div_nonneg zero_le_two hT.le), show (2 / T) * ((2 / Real.pi) * (T * u)) =
        (4 / Real.pi) * u by field_simp [hT.ne']; ring]
  · nlinarith [mul_le_mul_of_nonneg_left (Real.sin_le hTu_nn) (div_nonneg zero_le_two hT.le),
      show (2 / T) * (T * u) = 2 * u by field_simp [hT.ne']]
  · nlinarith [mul_le_mul_of_nonneg_left (x_sub_sin_le_half_sq hTu_nn)
      (div_nonneg zero_le_two hT.le), show (2 / T) * (T * u - Real.sin (T * u)) =
        2 * u - (2 / T) * Real.sin (T * u) by field_simp [hT.ne'],
      show (2 / T) * ((T * u) ^ 2 / 2) = T * u ^ 2 by field_simp [hT.ne']]
private lemma lowTemp_phaseShift_integral_diff_le {J T : ℝ} (hJ0 : 0 < J) (hJsq : J ^ 2 ≠ 2)
    (hT : 0 < T) (hT1 : T < 1) {K : ℝ} (hK_nn : 0 ≤ K)
    (hK : ∀ x : ℝ, |phaseShiftDeriv J (Real.pi / 2 - x) - phaseShiftDeriv J (Real.pi / 2)| ≤
      K * x ^ 2)
    {φ g B D : ℝ → ℝ} {I_val C_tail : ℝ} (hφ : Continuous φ) (hg_int : IntegrableOn g (Ioi 0))
    (hI : ∫ u in Ioi (0 : ℝ), g u = I_val) (hB_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ B u)
    (hD_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ D u)
    (hB_int : IntegrableOn (fun u : ℝ ↦ u ^ 2 * B u) (Ioi 0)) (hD_int : IntegrableOn D (Ioi 0))
    (hφ_bd : ∀ u ∈ Ioc (0 : ℝ) (Real.pi / (2 * T)), |φ (Real.pi / 2 - T * u)| ≤ B u)
    (hφ_diff : ∀ u ∈ Ioc (0 : ℝ) (Real.pi / (2 * T)), |φ (Real.pi / 2 - T * u) - g u| ≤ T * D u)
    (hTail : ‖∫ u in Ioi (Real.pi / (2 * T)), g u‖ ≤ C_tail * T) :
    ‖(1 / Real.pi) * (∫ k in (0 : ℝ)..(Real.pi / 2), φ k * phaseShiftDeriv J k) -
        (I_val / (Real.pi * kondoTemp J)) * T‖ ≤
      ((K * (∫ u in Ioi (0 : ℝ), u ^ 2 * B u) +
        |phaseShiftDeriv J (Real.pi / 2)| * (∫ u in Ioi (0 : ℝ), D u) +
        |phaseShiftDeriv J (Real.pi / 2)| * C_tail) / Real.pi) * T ^ 2 := by
  let d₀ := phaseShiftDeriv J (Real.pi / 2); let a : ℝ := Real.pi / (2 * T)
  let F (u : ℝ) : ℝ := φ (Real.pi / 2 - T * u) * phaseShiftDeriv J (Real.pi / 2 - T * u)
  let G (u : ℝ) : ℝ := g u * d₀; let G_dom (u : ℝ) : ℝ := K * (u ^ 2 * B u) + |d₀| * D u
  have hF_int : IntegrableOn F (Ioc 0 a) := ((hφ.comp (by fun_prop)).mul
    ((continuous_phaseShiftDeriv hJ0 hJsq).comp (by fun_prop))).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self
  have hG_int : IntegrableOn G (Ioi 0) := hg_int.mul_const d₀
  have hG_dom_int : IntegrableOn G_dom (Ioi 0) := (hB_int.const_mul K).add (hD_int.const_mul |d₀|)
  have hsplit : ∫ u in Ioi (0 : ℝ), G u = (∫ u in Ioc 0 a, G u) + ∫ u in Ioi a, G u := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hG_int.mono_set Ioc_subset_Ioi_self) (hG_int.mono_set (Ioi_subset_Ioi (by positivity))),
      Ioc_union_Ioi_eq_Ioi (by positivity)]
  have hdiff : (∫ u in Ioc 0 a, F u) - I_val * d₀ =
      (∫ u in Ioc 0 a, (F u - G u)) - ∫ u in Ioi a, G u := by
    rw [← show ∫ u in Ioi (0 : ℝ), G u = I_val * d₀ by dsimp only [G]; rw [integral_mul_const, hI],
      hsplit, ← sub_sub, ← integral_sub hF_int (hG_int.mono_set Ioc_subset_Ioi_self)]
  have h1 : ‖∫ u in Ioc 0 a, (F u - G u)‖ ≤ (∫ u in Ioi (0 : ℝ), G_dom u) * T := by
    refine (norm_setIntegral_Ioc_le_Ioi (hG_dom_int.const_mul T)
      (fun u hu ↦ mul_nonneg hT.le (add_nonneg (mul_nonneg hK_nn (mul_nonneg (sq_nonneg u)
        (hB_nn u hu))) (mul_nonneg (abs_nonneg d₀) (hD_nn u hu)))) fun u hu ↦ ?_).trans_eq
      (by rw [integral_const_mul, mul_comm])
    rw [Real.norm_eq_abs, show F u - G u =
        φ (Real.pi / 2 - T * u) * (phaseShiftDeriv J (Real.pi / 2 - T * u) - d₀) +
        (φ (Real.pi / 2 - T * u) - g u) * d₀ by dsimp only [F, G]; ring]
    have hA : |φ (Real.pi / 2 - T * u) * (phaseShiftDeriv J (Real.pi / 2 - T * u) - d₀)| ≤
        T * (K * (u ^ 2 * B u)) := by
      rw [abs_mul]
      have hT2 : (T * u) ^ 2 ≤ T * u ^ 2 := (mul_pow T u 2).trans_le
        (mul_le_mul_of_nonneg_right (by nlinarith : T ^ 2 ≤ T) (sq_nonneg u))
      exact (mul_le_mul (hφ_bd u hu) ((hK (T * u)).trans (mul_le_mul_of_nonneg_left hT2 hK_nn))
        (abs_nonneg _) (hB_nn u hu.1)).trans_eq (by ring)
    have hB : |(φ (Real.pi / 2 - T * u) - g u) * d₀| ≤ T * (|d₀| * D u) := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hφ_diff u hu) (abs_nonneg d₀)).trans_eq (by ring)
    exact (abs_add_le _ _).trans ((add_le_add hA hB).trans_eq (by dsimp only [G_dom]; ring))
  have h2 : ‖∫ u in Ioi a, G u‖ ≤ (|d₀| * C_tail) * T := by
    dsimp only [G]; rw [integral_mul_const, norm_mul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hTail (abs_nonneg d₀)).trans_eq (by ring)
  have hEq : (1 / Real.pi) * (∫ k in (0 : ℝ)..(Real.pi / 2), φ k * phaseShiftDeriv J k) -
      (I_val / (Real.pi * kondoTemp J)) * T =
      (T / Real.pi) * ((∫ u in Ioc 0 a, F u) - I_val * d₀) := by
    rw [intervalIntegral_halfPi_eq_mul_Ioc _ hT]; dsimp only [F, a, d₀]
    rw [phaseShiftDeriv_pi_div_two hJ0.ne', kondoTemp_def]
    field_simp [hT.ne', hJ0.ne', sub_ne_zero.mpr hJsq, Real.pi_ne_zero]
  have hG_int_eq : ∫ u in Ioi (0 : ℝ), G_dom u = K * (∫ u in Ioi (0 : ℝ), u ^ 2 * B u) +
      |d₀| * (∫ u in Ioi (0 : ℝ), D u) := by
    dsimp only [G_dom]; rw [integral_add (hB_int.const_mul K) (hD_int.const_mul |d₀|),
      integral_const_mul, integral_const_mul]
  have h12 : ‖(∫ u in Ioc 0 a, F u - G u) - ∫ u in Ioi a, G u‖ ≤
      ((∫ u in Ioi (0 : ℝ), G_dom u) + |d₀| * C_tail) * T :=
    (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  rw [hEq, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ T / Real.pi), hdiff]
  exact (mul_le_mul_of_nonneg_left h12 (by positivity)).trans_eq (by rw [hG_int_eq]; ring)
/-- Universal $\mathcal{O}(T^3)$ low-temperature Sommerfeld expansion (Eq. (9)) for all
$J > 0$, $J \ne \sqrt{2}$:
$F_{\mathrm{imp}}(J, T) = -\frac{T}{2}\ln 2 - \frac{\pi}{24 T_K} T^2 + \mathcal{O}(T^3)$
as $T \to 0^+$. -/
theorem isBigO_impurityFreeEnergy_lowTemp {J : ℝ} (hJ0 : 0 < J) (hJne : J ≠ Real.sqrt 2) :
    (fun T : ℝ ↦ impurityFreeEnergy J T -
        (-(T / 2) * Real.log 2 - (Real.pi / (24 * kondoTemp J)) * T ^ 2))
      =O[nhdsWithin 0 (Ioi 0)] (fun T : ℝ ↦ T ^ 3) := by
  have hJsq := sq_ne_two_of_ne_sqrt hJ0 hJne
  obtain ⟨K, hK_nn, hK⟩ := abs_phaseShiftDeriv_sub_pi_div_two_le hJ0 hJsq
  let d₀ := phaseShiftDeriv J (Real.pi / 2)
  let B (u : ℝ) : ℝ := Real.exp (-(4 / Real.pi) * u)
  let D (u : ℝ) : ℝ := u ^ 2 * Real.exp (-(4 / Real.pi) * u)
  have hD_int : IntegrableOn D (Ioi 0) :=
    integrableOn_pow_mul_exp_neg_mul 2 (by positivity : 0 < 4 / Real.pi)
  let C_scatt := (K * (∫ u in Ioi (0 : ℝ), u ^ 2 * B u) + |d₀| * (∫ u in Ioi (0 : ℝ), D u) +
    |d₀| * (1 / (2 * Real.pi))) / Real.pi
  let C_bnd := if Real.sqrt 2 < J then 6 / boundModeEnergy J ^ 3 else 0
  refine IsBigO.of_bound (C_scatt + C_bnd) ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin]
    with T (hT1 : T < 1) (hT : 0 < T)
  let a : ℝ := Real.pi / (2 * T)
  have hTail : ‖∫ u in Ioi a, Real.log (1 + Real.exp (-2 * u))‖ ≤ (1 / (2 * Real.pi)) * T := by
    have h_exp : ∫ u in Ioi a, Real.exp (-2 * u) = Real.exp (-Real.pi / T) / 2 := by
      rw [integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) a, neg_div_neg_eq]
      congr 2; dsimp only [a]; field_simp [hT.ne']
    refine (norm_integral_le_of_norm_le (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) a)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u _ ↦ by
        rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-2 * u)]))]
        exact log_one_add_exp_le_exp _)).trans ?_
    rw [h_exp]
    exact (div_le_div_of_nonneg_right (by simpa [neg_div] using exp_neg_div_le Real.pi_pos hT)
      (by norm_num)).trans_eq (by ring)
  have hscatt_bd := lowTemp_phaseShift_integral_diff_le hJ0 hJsq hT hT1 hK_nn hK (B := B)
    (D := D) (continuous_modeFreeEnergy T) integrableOn_log_one_add_exp_neg_two
    integral_log_one_add_exp_neg_two (fun u _ ↦ (Real.exp_pos _).le)
    (fun u hu ↦ mul_nonneg (sq_nonneg u) (Real.exp_pos _).le) hD_int hD_int
    (fun u hu ↦ by
      obtain ⟨hy12, _, _⟩ := sin_scaled_bounds hT hu
      rw [abs_of_pos (modeFreeEnergy_pos _ _), modeFreeEnergy_def, Real.cos_pi_div_two_sub,
        show -2 * Real.sin (T * u) / T = -((2 / T) * Real.sin (T * u)) by ring]
      exact (log_one_add_exp_le_exp _).trans
        (Real.exp_le_exp.mpr ((neg_le_neg hy12).trans_eq (by ring))))
    (fun u hu ↦ by
      obtain ⟨hy12, hy_le, hy_diff⟩ := sin_scaled_bounds hT hu
      have habs : |Real.log (1 + Real.exp (-((2 / T) * Real.sin (T * u)))) -
          Real.log (1 + Real.exp (-2 * u))| ≤
          Real.exp (-((2 / T) * Real.sin (T * u))) * (2 * u - (2 / T) * Real.sin (T * u)) := by
        simpa [neg_mul] using abs_log_one_add_exp_neg_sub_le hy_le
      have hexp : Real.exp (-((2 / T) * Real.sin (T * u))) ≤ B u :=
        Real.exp_le_exp.mpr ((neg_le_neg hy12).trans_eq (by ring))
      rw [modeFreeEnergy_def, Real.cos_pi_div_two_sub,
        show -2 * Real.sin (T * u) / T = -((2 / T) * Real.sin (T * u)) by ring]
      exact (habs.trans (mul_le_mul hexp hy_diff (sub_nonneg.mpr hy_le)
        (Real.exp_pos _).le)).trans_eq (by dsimp only [B, D]; ring)) hTail
  have hscatt_bd' : ‖scatteringImpurityFreeEnergy J T -
      (-(T / 2) * Real.log 2 - (Real.pi / (24 * kondoTemp J)) * T ^ 2)‖ ≤ C_scatt * T ^ 3 := by
    rw [show scatteringImpurityFreeEnergy J T -
        (-(T / 2) * Real.log 2 - (Real.pi / (24 * kondoTemp J)) * T ^ 2) =
        -T * ((1 / Real.pi) * (∫ k in (0 : ℝ)..(Real.pi / 2),
          modeFreeEnergy T k * phaseShiftDeriv J k) -
          ((Real.pi ^ 2 / 24) / (Real.pi * kondoTemp J)) * T) by
        rw [scatteringImpurityFreeEnergy_def, ite_eq_right_iff.mpr fun h ↦ absurd h hJne]
        field_simp [Real.pi_ne_zero]; ring,
      norm_mul, norm_neg, Real.norm_of_nonneg hT.le]
    exact (mul_le_mul_of_nonneg_left hscatt_bd hT.le).trans_eq (by dsimp only [C_scatt, d₀]; ring)
  have hbnd_bd : ‖if Real.sqrt 2 < J then boundModeFreeEnergy J T else 0‖ ≤ C_bnd * T ^ 3 := by
    dsimp only [C_bnd]; split_ifs with hgt
    · have hT43 : T ^ 4 ≤ T ^ 3 := by
        rw [show T ^ 4 = T * T ^ 3 by ring]; exact mul_le_of_le_one_left (pow_nonneg hT.le 3) hT1.le
      exact (Real.norm_eq_abs _ ▸ abs_boundModeFreeEnergy_le hgt hT).trans
        (mul_le_mul_of_nonneg_left hT43
          (div_nonneg (by norm_num) (pow_nonneg (boundModeEnergy_pos hgt).le 3)))
    · simp
  rw [impurityFreeEnergy_def, add_sub_right_comm, Real.norm_of_nonneg (pow_nonneg hT.le 3)]
  exact (norm_add_le _ _).trans ((add_le_add hscatt_bd' hbnd_bd).trans_eq (by ring))
/-- Low-temperature expansion at the critical coupling $J = \sqrt{2}$ ($T_K = \infty$):
$F_{\mathrm{imp}}(\sqrt{2}, T) = -\frac{T}{2}\ln 2 + \mathcal{O}(T^3)$ as $T \to 0^+$. -/
theorem isBigO_impurityFreeEnergy_lowTemp_at_sqrt_two :
    (fun T : ℝ ↦ impurityFreeEnergy (Real.sqrt 2) T - (-(T / 2) * Real.log 2))
      =O[nhdsWithin 0 (Ioi 0)] (fun T : ℝ ↦ T ^ 3) := by
  refine IsBigO.of_bound (3 / 8 : ℝ) ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin]
    with T (hT1 : T < 1) (hT : 0 < T)
  have hexp := pow_three_div_six_le_exp (by positivity : 0 ≤ 2 / T)
  have hle : Real.exp (-2 / T) ≤ (3 / 4 : ℝ) * T ^ 3 := by
    rw [show -2 / T = -(2 / T) by ring, Real.exp_neg, inv_eq_one_div,
      div_le_iff₀ (Real.exp_pos (2 / T))]
    have h6 : 1 ≤ (6 / (2 / T) ^ 3) * Real.exp (2 / T) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos (div_pos two_pos hT) 3)]; linarith
    exact h6.trans_eq (by field_simp [hT.ne']; ring)
  rw [impurityFreeEnergy_def, scatteringImpurityFreeEnergy_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)), add_zero, sub_sub_cancel_left,
    Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-2 / T)])),
    Real.norm_of_nonneg (pow_nonneg hT.le 3)]
  have hT43 : T ^ 4 ≤ T ^ 3 := by
    rw [show T ^ 4 = T * T ^ 3 by ring]; exact mul_le_of_le_one_left (pow_nonneg hT.le 3) hT1.le
  exact (mul_le_mul_of_nonneg_left ((log_one_add_exp_le_exp _).trans hle) (by positivity)).trans
    ((by nlinarith : (T / 2) * ((3 / 4) * T ^ 3) = (3 / 8) * T ^ 4).le.trans
      (mul_le_mul_of_nonneg_left hT43 (by norm_num)))
/-- Low-temperature Sommerfeld expansion (Eq. (9), all $J > 0$, $J \ne \sqrt{2}$):
$F_{\mathrm{imp}}(J, T) = -\frac{T}{2}\ln 2 - \frac{\pi}{24 T_K} T^2 + o(T^2)$ as $T \to 0^+$. -/
theorem tendsto_impurityFreeEnergy_lowTemp {J : ℝ} (hJ0 : 0 < J) (hJne : J ≠ Real.sqrt 2) :
    Tendsto (fun T ↦ (impurityFreeEnergy J T -
        (-(T / 2) * Real.log 2 - (Real.pi / (24 * kondoTemp J)) * T ^ 2)) / T ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  obtain ⟨C, hC⟩ := (isBigO_impurityFreeEnergy_lowTemp hJ0 hJne).bound
  refine squeeze_zero_norm' (a := fun T : ℝ ↦ C * T) ?_
    (by simpa using ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul C)
  filter_upwards [hC, self_mem_nhdsWithin] with T hT_bd (hT : 0 < T)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hT), div_le_iff₀ (sq_pos_of_pos hT)]
  exact (by rwa [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hT.le 3)] at hT_bd :
    |_| ≤ C * T ^ 3).trans_eq (by ring)
/-- IR free-energy slope $\lim_{T \to 0^+} F_{\mathrm{imp}}(J, T) / T = -\ln \sqrt{2}$
for all $J > 0$, $J \ne \sqrt{2}$. -/
theorem tendsto_impurityFreeEnergy_div_T_nhdsGT_zero {J : ℝ} (hJ0 : 0 < J)
    (hJne : J ≠ Real.sqrt 2) : Tendsto (fun T ↦ impurityFreeEnergy J T / T)
      (nhdsWithin 0 (Ioi 0)) (nhds (-Real.log (Real.sqrt 2))) := by
  have hid : Tendsto (fun T : ℝ ↦ T) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim := ((hid.mul (tendsto_impurityFreeEnergy_lowTemp hJ0 hJne)).sub
    (by simpa using hid.const_mul (Real.pi / (24 * kondoTemp J)))).add_const
      (-(1 / 2 * Real.log 2))
  rw [zero_mul, sub_self, zero_add] at hlim; rw [log_sqrt_two_eq]
  refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  field_simp [hT.ne']; ring
/-- IR free-energy slope $\lim_{T \to 0^+} F_{\mathrm{imp}}(J, T) / T = -\ln \sqrt{2}$
for every $J > 0$ (including $J = \sqrt{2}$). -/
theorem tendsto_impurityFreeEnergy_div_T_nhdsGT_zero_all {J : ℝ} (hJ0 : 0 < J) :
    Tendsto (fun T ↦ impurityFreeEnergy J T / T) (nhdsWithin 0 (Ioi 0))
      (nhds (-Real.log (Real.sqrt 2))) := by
  rcases eq_or_ne J (Real.sqrt 2) with rfl | hne
  · rw [log_sqrt_two_eq]
    have hlim : Tendsto (fun T : ℝ ↦ -(1 / 2 : ℝ) * Real.log 2 -
        (1 / 2 : ℝ) * Real.log (1 + Real.exp (-2 / T))) (nhdsWithin 0 (Ioi 0))
        (nhds (-(1 / 2 * Real.log 2))) := by
      simpa [neg_mul] using (tendsto_const_nhds (x := -(1 / 2 : ℝ) * Real.log 2)).sub
        ((tendsto_log_one_add_exp_neg_div_nhdsGT_zero two_pos).const_mul (1 / 2 : ℝ))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    rw [impurityFreeEnergy_def, scatteringImpurityFreeEnergy_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)), add_zero]
    field_simp [hT.ne']
  · exact tendsto_impurityFreeEnergy_div_T_nhdsGT_zero hJ0 hne
/-- Universal low-temperature impurity entropy expansion (`main.tex:279, 283` and `S.pdf` inset)
for all $J > 0$, $J \ne \sqrt{2}$:
$S_{\mathrm{imp}}(J, T) = \frac{1}{2}\ln 2 + \frac{\pi}{12 T_K} T + \mathcal{O}(T^2)$
as $T \to 0^+$. -/
theorem isBigO_impurityEntropy_lowTemp {J : ℝ} (hJ0 : 0 < J) (hJne : J ≠ Real.sqrt 2) :
    (fun T : ℝ ↦ impurityEntropy J T -
        ((1 / 2) * Real.log 2 + (Real.pi / (12 * kondoTemp J)) * T))
      =O[nhdsWithin 0 (Ioi 0)] (fun T : ℝ ↦ T ^ 2) := by
  have hJsq := sq_ne_two_of_ne_sqrt hJ0 hJne
  obtain ⟨K, hK_nn, hK⟩ := abs_phaseShiftDeriv_sub_pi_div_two_le hJ0 hJsq
  let d₀ := phaseShiftDeriv J (Real.pi / 2)
  let B (u : ℝ) : ℝ := 3 * Real.exp (-(2 / Real.pi) * u)
  let D (u : ℝ) : ℝ := 2 * (u ^ 3 * Real.exp (-(4 / Real.pi) * u))
  have hB_int : IntegrableOn (fun u : ℝ ↦ u ^ 2 * B u) (Ioi 0) := IntegrableOn.congr_fun
    ((integrableOn_pow_mul_exp_neg_mul 2 (by positivity : 0 < 2 / Real.pi)).const_mul 3)
    (fun u _ ↦ by dsimp only [B]; ring) measurableSet_Ioi
  have hD_int : IntegrableOn D (Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_mul 3 (by positivity : 0 < 4 / Real.pi)).const_mul 2
  have hg_int : IntegrableOn (fun x : ℝ ↦ fermiModeEntropy 1 (2 * x)) (Ioi 0) :=
    IntegrableOn.congr_fun (integrableOn_log_one_add_exp_neg_two.add
      integrableOn_two_mul_x_div_one_add_exp_two_mul_x) (fun x _ ↦ by
        dsimp only [Pi.add_apply]; rw [fermiModeEntropy_def]
        simp only [div_one, neg_mul, add_comm 1 (Real.exp (2 * x))]) measurableSet_Ioi
  let C_scatt := (K * (∫ u in Ioi (0 : ℝ), u ^ 2 * B u) + |d₀| * (∫ u in Ioi (0 : ℝ), D u) +
    |d₀| * (6 / Real.pi)) / Real.pi
  let C_bnd := if Real.sqrt 2 < J then 12 / boundModeEnergy J ^ 2 else 0
  let threshold := min 1 (if Real.sqrt 2 < J then boundModeEnergy J else 1)
  have hthresh_pos : 0 < threshold := lt_min one_pos
    (by split_ifs with hgt; exacts [boundModeEnergy_pos hgt, one_pos])
  refine IsBigO.of_bound (C_scatt + C_bnd) ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hthresh_pos), self_mem_nhdsWithin]
    with T hT_lt (hT : 0 < T)
  have hT1 : T < 1 := lt_of_lt_of_le hT_lt (min_le_left _ _)
  let a : ℝ := Real.pi / (2 * T)
  have hTail : ‖∫ u in Ioi a, fermiModeEntropy 1 (2 * u)‖ ≤ (6 / Real.pi) * T := by
    have h_exp : ∫ u in Ioi a, Real.exp (-1 * u) = Real.exp (-(Real.pi / 2) / T) := by
      rw [integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) a, neg_div_neg_eq, div_one]
      congr 1; dsimp only [a]; field_simp [hT.ne']
    refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0)
      a).const_mul 3) ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : a < u) ↦ by
        have hu0 : 0 ≤ 2 * u := by linarith [(by positivity : 0 < a)]
        rw [Real.norm_of_nonneg (fermiModeEntropy_nonneg one_pos hu0)]
        exact (fermiModeEntropy_one_le hu0).trans_eq (by ring_nf))).trans ?_
    rw [integral_const_mul, h_exp]
    have hexp_bd : Real.exp (-(Real.pi / 2) / T) ≤ T / (Real.pi / 2) := by
      simpa [neg_div] using exp_neg_div_le (by positivity : 0 < Real.pi / 2) hT
    exact (mul_le_mul_of_nonneg_left hexp_bd (by norm_num)).trans_eq (by ring)
  have hf_eq (u : ℝ) : fermiModeEntropy T (2 * Real.cos (Real.pi / 2 - T * u)) =
      fermiModeEntropy 1 ((2 / T) * Real.sin (T * u)) := by
    rw [fermiModeEntropy_def, fermiModeEntropy_def, Real.cos_pi_div_two_sub, div_one, div_one,
      show -(2 * Real.sin (T * u)) / T = -((2 / T) * Real.sin (T * u)) by ring,
      show 2 * Real.sin (T * u) / T = (2 / T) * Real.sin (T * u) by ring]
  have hscatt_bd := lowTemp_phaseShift_integral_diff_le hJ0 hJsq hT hT1 hK_nn hK (B := B)
    (D := D) (continuous_fermiModeEntropy_two_cos T) hg_int integral_fermiModeEntropy_one_two_mul
    (fun u _ ↦ by dsimp only [B]; positivity) (fun u hu ↦ by dsimp only [D]; positivity [hu.le])
    hB_int hD_int
    (fun u hu ↦ by
      obtain ⟨hy12, _, _⟩ := sin_scaled_bounds hT hu
      have hy_nn : 0 ≤ (2 / T) * Real.sin (T * u) := le_trans (by positivity [hu.1.le]) hy12
      rw [hf_eq u, abs_of_nonneg (fermiModeEntropy_nonneg one_pos hy_nn)]
      exact (fermiModeEntropy_one_le hy_nn).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        ((div_le_div_of_nonneg_right (neg_le_neg hy12) (by norm_num)).trans_eq (by ring)))
        (by norm_num)))
    (fun u hu ↦ by
      obtain ⟨hy12, hy_le, hy_diff⟩ := sin_scaled_bounds hT hu
      have hy_nn : 0 ≤ (2 / T) * Real.sin (T * u) := le_trans (by positivity [hu.1.le]) hy12
      have hexp : 2 * u * Real.exp (-((2 / T) * Real.sin (T * u))) ≤
          2 * u * Real.exp (-(4 / Real.pi) * u) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((neg_le_neg hy12).trans_eq (by ring)))
          (by positivity [hu.1.le])
      rw [hf_eq u]
      exact ((abs_fermiModeEntropy_one_sub_le hy_nn hy_le).trans (mul_le_mul hexp hy_diff
        (sub_nonneg.mpr hy_le) (by positivity [hu.1.le]))).trans_eq
        (by dsimp only [D]; ring)) hTail
  have hscatt_bd' : ‖(1 / 2) * Real.log 2 + (1 / Real.pi) * (∫ k in (0 : ℝ)..(Real.pi / 2),
        fermiModeEntropy T (2 * Real.cos k) * phaseShiftDeriv J k) -
      ((1 / 2) * Real.log 2 + (Real.pi / (12 * kondoTemp J)) * T)‖ ≤ C_scatt * T ^ 2 := by
    convert hscatt_bd using 2; field_simp [Real.pi_ne_zero]; ring
  have hbnd_bd : ‖if Real.sqrt 2 < J then fermiModeEntropy T (boundModeEnergy J) else 0‖ ≤
      C_bnd * T ^ 2 := by
    dsimp only [C_bnd]; split_ifs with hgt
    · have hTE : T < boundModeEnergy J := by
        simpa [threshold, hgt] using lt_of_lt_of_le hT_lt (min_le_right _ _)
      rw [Real.norm_eq_abs, abs_of_nonneg
        (fermiModeEntropy_nonneg hT (boundModeEnergy_pos hgt).le)]
      exact fermiModeEntropy_le_quadratic hT hTE
    · simp
  rw [impurityEntropy_def, ite_eq_right_iff.mpr fun h ↦ absurd h hJne, add_sub_right_comm,
    Real.norm_of_nonneg (sq_nonneg T)]
  exact (norm_add_le _ _).trans ((add_le_add hscatt_bd' hbnd_bd).trans_eq (by ring))
/-- Low-temperature impurity entropy expansion at the critical coupling $J = \sqrt{2}$:
$S_{\mathrm{imp}}(\sqrt{2}, T) = \frac{1}{2}\ln 2 + \mathcal{O}(T^2)$ as $T \to 0^+$. -/
theorem isBigO_impurityEntropy_lowTemp_at_sqrt_two :
    (fun T : ℝ ↦ impurityEntropy (Real.sqrt 2) T - (1 / 2) * Real.log 2)
      =O[nhdsWithin 0 (Ioi 0)] (fun T : ℝ ↦ T ^ 2) := by
  refine IsBigO.of_bound (3 / 2 : ℝ) ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds two_pos), self_mem_nhdsWithin]
    with T (hT2 : T < 2) (hT : 0 < T)
  rw [impurityEntropy_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), add_sub_cancel_left,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (fermiModeEntropy_nonneg hT zero_le_two), Real.norm_of_nonneg (sq_nonneg T)]
  exact (mul_le_mul_of_nonneg_left (fermiModeEntropy_le_quadratic hT hT2)
    (by positivity)).trans_eq (by ring)
private lemma integral_phaseShiftDeriv {J : ℝ} (hJ0 : 0 < J) (hJ2 : J ^ 2 ≠ 2) :
    ∫ k in (0 : ℝ)..(Real.pi / 2), phaseShiftDeriv J k = phaseShift J (Real.pi / 2) := by
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  simpa [phaseShift_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (a := 0) (b := Real.pi / 2) (f := phaseShift J) (f' := phaseShiftDeriv J) (by positivity)
    (fun k hk ↦ hasDerivAt_phaseShift hJ0.ne' hk.1 (lt_trans hk.2 (by linarith [Real.pi_pos])))
    ((continuous_phaseShiftDeriv hJ0 hJ2).intervalIntegrable 0 _)
    ((continuousOn_phaseShift hJ2 0 ⟨le_rfl, hpi⟩).mono_left <| (nhdsWithin_le_of_mem
      (Ioo_mem_nhdsGT (by positivity))).trans (nhdsWithin_mono 0 Ioo_subset_Icc_self))
    ((continuousOn_phaseShift hJ2 (Real.pi / 2) ⟨hpi, le_rfl⟩).mono_left <|
      (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT (by positivity))).trans
        (nhdsWithin_mono (Real.pi / 2) Ioo_subset_Icc_self))
private theorem tendsto_integral_mul_phaseShiftDeriv {J : ℝ} (hJ0 : 0 < J)
    (hJne : J ≠ Real.sqrt 2) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hF_cont : ∀ᶠ i in l, Continuous (F i))
    (hF_bound : ∀ᶠ i in l, ∀ k ∈ Icc (0 : ℝ) (Real.pi / 2), |F i k| ≤ B)
    (g : ℝ → ℝ) (hpt : ∀ᵐ k : ℝ, k ∈ uIoc 0 (Real.pi / 2) →
      Tendsto (fun i ↦ F i k * phaseShiftDeriv J k) l (nhds (g k))) :
    Tendsto (fun i ↦ ∫ k in (0 : ℝ)..(Real.pi / 2), F i k * phaseShiftDeriv J k)
      l (nhds (∫ k in (0 : ℝ)..(Real.pi / 2), g k)) := by
  have hJsq := sq_ne_two_of_ne_sqrt hJ0 hJne; obtain ⟨C, _, hC⟩ := abs_phaseShiftDeriv_le hJ0 hJsq
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B * C)
    (hF_cont.mono fun _ hi ↦ (hi.mul (continuous_phaseShiftDeriv hJ0 hJsq)).aestronglyMeasurable)
    (hF_bound.mono fun _ hi ↦ Eventually.of_forall fun k hk ↦ by
      rw [uIoc_of_le (by positivity)] at hk; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hi k ⟨hk.1.le, hk.2⟩) (hC k) (abs_nonneg _) hB)
    intervalIntegrable_const hpt
private lemma tendsto_phaseShift_avg_atTop {J : ℝ} (hJ0 : 0 < J) (hJne : J ≠ Real.sqrt 2)
    {F : ℝ → ℝ → ℝ} (hF_cont : ∀ T : ℝ, Continuous (F T))
    (hF_bound : ∀ᶠ T in atTop, ∀ k ∈ Icc (0 : ℝ) (Real.pi / 2), |F T k| ≤ Real.log 2 + 1)
    (hF_lim : ∀ k : ℝ, Tendsto (fun T ↦ F T k) atTop (nhds (Real.log 2))) :
    Tendsto (fun T ↦ (1 / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2), F T k * phaseShiftDeriv J k)
      atTop (nhds (if Real.sqrt 2 < J then -(1 / 2) * Real.log 2 else (1 / 2) * Real.log 2)) := by
  have hJsq := sq_ne_two_of_ne_sqrt hJ0 hJne
  have hdct := (tendsto_integral_mul_phaseShiftDeriv hJ0 hJne
    (by positivity [Real.log_pos one_lt_two] : 0 ≤ Real.log 2 + 1)
    (Eventually.of_forall hF_cont) hF_bound (fun k ↦ Real.log 2 * phaseShiftDeriv J k)
    (Eventually.of_forall fun k _ ↦ (hF_lim k).mul_const _)).const_mul (1 / Real.pi)
  rw [intervalIntegral.integral_const_mul, integral_phaseShiftDeriv hJ0 hJsq,
    phaseShift_pi_div_two hJ0.ne'] at hdct
  convert hdct using 2; by_cases hgt : Real.sqrt 2 < J <;> simp only [hgt, ↓reduceIte]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (two_lt_sq_of_sqrt_lt hgt) h]
    field_simp [Real.pi_ne_zero]
  · have hlt := sq_lt_two_of_lt_sqrt hJ0.le (lt_of_le_of_ne (not_lt.mp hgt) hJne)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlt.le)]; field_simp [Real.pi_ne_zero]
/-- UV free-energy slope $\lim_{T \to \infty} F_{\mathrm{imp}}(J, T) / T = -\ln 2$. -/
theorem tendsto_impurityFreeEnergy_div_T_atTop {J : ℝ} (hJ0 : 0 < J) (hJne : J ≠ Real.sqrt 2) :
    Tendsto (fun T ↦ impurityFreeEnergy J T / T) atTop (nhds (-Real.log 2)) := by
  have havg := tendsto_phaseShift_avg_atTop hJ0 hJne continuous_modeFreeEnergy
    ((eventually_gt_atTop (0 : ℝ)).mono fun T (hT : 0 < T) k hk ↦
      (abs_of_pos (modeFreeEnergy_pos T k)).symm ▸ (modeFreeEnergy_le_log_two hT hk).trans
        (by linarith)) tendsto_modeFreeEnergy_atTop
  have hscatt : Tendsto (fun T ↦ scatteringImpurityFreeEnergy J T / T) atTop (nhds (-(1 / 2) *
      Real.log 2 - if Real.sqrt 2 < J then -(1 / 2) * Real.log 2 else (1 / 2) * Real.log 2)) :=
    ((tendsto_const_nhds (x := -(1 / 2 : ℝ) * Real.log 2)).sub havg).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun T (hT : 0 < T) ↦ by
        dsimp only; rw [scatteringImpurityFreeEnergy_def,
          ite_eq_right_iff.mpr fun h ↦ absurd h hJne]
        field_simp [hT.ne', Real.pi_ne_zero])
  have hbnd : Tendsto (fun T ↦ (if Real.sqrt 2 < J then boundModeFreeEnergy J T else 0) / T)
      atTop (nhds (if Real.sqrt 2 < J then -Real.log 2 else 0)) := by
    split_ifs with hgt
    · exact ((tendsto_log_one_add_exp_div_atTop (-boundModeEnergy J)).neg).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun T (hT : 0 < T) ↦ by
          dsimp only; rw [boundModeFreeEnergy_def]; field_simp [hT.ne'])
    · simp only [zero_div]; exact tendsto_const_nhds
  simpa only [show -(1 / 2 : ℝ) * Real.log 2 - (if Real.sqrt 2 < J then -(1 / 2) * Real.log 2
      else (1 / 2) * Real.log 2) + (if Real.sqrt 2 < J then -Real.log 2 else 0) = -Real.log 2 by
    split_ifs <;> ring] using (hscatt.add hbnd).congr fun T ↦ by
      rw [impurityFreeEnergy_def, add_div]
/-- UV free-energy slope $\lim_{T \to \infty} F_{\mathrm{imp}}(J, T) / T = -\ln 2$
for every $J > 0$ (including $J = \sqrt{2}$). -/
theorem tendsto_impurityFreeEnergy_div_T_atTop_all {J : ℝ} (hJ0 : 0 < J) :
    Tendsto (fun T ↦ impurityFreeEnergy J T / T) atTop (nhds (-Real.log 2)) := by
  rcases eq_or_ne J (Real.sqrt 2) with rfl | hne
  · have hlim : Tendsto (fun T : ℝ ↦ -(1 / 2 : ℝ) * Real.log 2 -
        (1 / 2 : ℝ) * Real.log (1 + Real.exp (-2 / T))) atTop (nhds (-Real.log 2)) := by
      have h := (tendsto_const_nhds (x := -(1 / 2 : ℝ) * Real.log 2)).sub
        ((tendsto_log_one_add_exp_div_atTop (-2 : ℝ)).const_mul (1 / 2 : ℝ))
      convert h using 2; ring
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T (hT : 0 < T)
    rw [impurityFreeEnergy_def, scatteringImpurityFreeEnergy_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)), add_zero]
    field_simp [hT.ne']
  · exact tendsto_impurityFreeEnergy_div_T_atTop hJ0 hne
/-- IR entropy $\lim_{T \to 0^+} S_{\mathrm{imp}}(J, T) = \ln \sqrt{2}$ (`main.tex:279–286`). -/
theorem tendsto_impurityEntropy_nhdsGT_zero {J : ℝ} (hJ0 : 0 < J) (hJne : J ≠ Real.sqrt 2) :
    Tendsto (impurityEntropy J) (nhdsWithin 0 (Ioi 0)) (nhds (Real.log (Real.sqrt 2))) := by
  have hint := (tendsto_integral_mul_phaseShiftDeriv hJ0 hJne (l := nhdsWithin 0 (Ioi 0))
    (by positivity [Real.log_pos one_lt_two] : 0 ≤ Real.log 2 + 1)
    (Eventually.of_forall continuous_fermiModeEntropy_two_cos)
    (by filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T) k hk
        exact abs_fermiModeEntropy_two_cos_le hT hk) (fun _ ↦ 0) (by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (Real.pi / 2))] with k hne hk
      rw [uIoc_of_le (by positivity)] at hk
      have hcos : 0 < 2 * Real.cos k := mul_pos zero_lt_two (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos, hk.1], lt_of_le_of_ne hk.2 (mem_compl_singleton_iff.mp hne)⟩)
      simpa using (tendsto_fermiModeEntropy_nhdsGT_zero hcos).mul_const
        (phaseShiftDeriv J k))).const_mul (1 / Real.pi)
  have hbnd : Tendsto (fun T ↦ if Real.sqrt 2 < J then fermiModeEntropy T (boundModeEnergy J)
      else 0) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    split_ifs with hgt <;> [exact tendsto_fermiModeEntropy_nhdsGT_zero (boundModeEnergy_pos hgt);
      exact tendsto_const_nhds]
  rw [intervalIntegral.integral_zero, mul_zero] at hint
  simpa [log_sqrt_two_eq] using (((tendsto_const_nhds (x := (1 / 2 : ℝ) * Real.log 2)).add
    hint).add hbnd).congr fun T ↦ by
      rw [impurityEntropy_def, ite_eq_right_iff.mpr fun h ↦ absurd h hJne]
/-- IR entropy $\lim_{T \to 0^+} S_{\mathrm{imp}}(J, T) = \ln \sqrt{2}$ for every $J > 0$
(including $J = \sqrt{2}$). -/
theorem tendsto_impurityEntropy_nhdsGT_zero_all {J : ℝ} (hJ0 : 0 < J) :
    Tendsto (impurityEntropy J) (nhdsWithin 0 (Ioi 0)) (nhds (Real.log (Real.sqrt 2))) := by
  rcases eq_or_ne J (Real.sqrt 2) with rfl | hne
  · have hlim : Tendsto (fun T : ℝ ↦ (1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * fermiModeEntropy T 2)
        (nhdsWithin 0 (Ioi 0)) (nhds (Real.log (Real.sqrt 2))) := by
      simpa [log_sqrt_two_eq] using (tendsto_const_nhds (x := (1 / 2 : ℝ) * Real.log 2)).add
        ((tendsto_fermiModeEntropy_nhdsGT_zero two_pos).const_mul (1 / 2 : ℝ))
    exact hlim.congr fun T ↦ by rw [impurityEntropy_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · exact tendsto_impurityEntropy_nhdsGT_zero hJ0 hne
/-- Boundary CFT match $\lim_{T \to 0^+} S_{\mathrm{imp}} = S_{\mathrm{imp}}^{\mathrm{bCFT}}$. -/
theorem tendsto_impurityEntropy_nhdsGT_zero_eq_isingBoundaryEntropy {J : ℝ} (hJ0 : 0 < J)
    (hJne : J ≠ Real.sqrt 2) :
    Tendsto (impurityEntropy J) (nhdsWithin 0 (Ioi 0)) (nhds isingBoundaryEntropy) := by
  rw [isingBoundaryEntropy_eq_log_sqrt_two]; exact tendsto_impurityEntropy_nhdsGT_zero hJ0 hJne
/-- Boundary CFT match $\lim_{T \to 0^+} S_{\mathrm{imp}} = S_{\mathrm{imp}}^{\mathrm{bCFT}}$
for every $J > 0$ (including $J = \sqrt{2}$). -/
theorem tendsto_impurityEntropy_nhdsGT_zero_eq_isingBoundaryEntropy_all {J : ℝ} (hJ0 : 0 < J) :
    Tendsto (impurityEntropy J) (nhdsWithin 0 (Ioi 0)) (nhds isingBoundaryEntropy) := by
  rw [isingBoundaryEntropy_eq_log_sqrt_two]; exact tendsto_impurityEntropy_nhdsGT_zero_all hJ0
/-- UV entropy $\lim_{T \to \infty} S_{\mathrm{imp}}(J, T) = \ln 2$ (`main.tex:279–286`). -/
theorem tendsto_impurityEntropy_atTop {J : ℝ} (hJ0 : 0 < J) (hJne : J ≠ Real.sqrt 2) :
    Tendsto (impurityEntropy J) atTop (nhds (Real.log 2)) := by
  have havg := tendsto_phaseShift_avg_atTop hJ0 hJne continuous_fermiModeEntropy_two_cos
    ((eventually_gt_atTop (0 : ℝ)).mono fun T (hT : 0 < T) k hk ↦
      abs_fermiModeEntropy_two_cos_le hT hk)
    fun k ↦ tendsto_fermiModeEntropy_atTop (2 * Real.cos k)
  have hbnd : Tendsto (fun T ↦ if Real.sqrt 2 < J then fermiModeEntropy T (boundModeEnergy J)
      else 0) atTop (nhds (if Real.sqrt 2 < J then Real.log 2 else 0)) := by
    split_ifs with hgt <;>
      [exact tendsto_fermiModeEntropy_atTop (boundModeEnergy J); exact tendsto_const_nhds]
  simpa only [show (1 / 2 : ℝ) * Real.log 2 + (if Real.sqrt 2 < J then -(1 / 2) * Real.log 2 else
      (1 / 2) * Real.log 2) + (if Real.sqrt 2 < J then Real.log 2 else 0) = Real.log 2 by
    split_ifs <;> ring] using (((tendsto_const_nhds (x := (1 / 2 : ℝ) * Real.log 2)).add
      havg).add hbnd).congr fun T ↦ by
        rw [impurityEntropy_def, ite_eq_right_iff.mpr fun h ↦ absurd h hJne]
/-- UV entropy $\lim_{T \to \infty} S_{\mathrm{imp}}(J, T) = \ln 2$ for every $J > 0$
(including $J = \sqrt{2}$). -/
theorem tendsto_impurityEntropy_atTop_all {J : ℝ} (hJ0 : 0 < J) :
    Tendsto (impurityEntropy J) atTop (nhds (Real.log 2)) := by
  rcases eq_or_ne J (Real.sqrt 2) with rfl | hne
  · have hlim : Tendsto (fun T : ℝ ↦ (1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * fermiModeEntropy T 2)
        atTop (nhds (Real.log 2)) := by
      have h := (tendsto_const_nhds (x := (1 / 2 : ℝ) * Real.log 2)).add
        ((tendsto_fermiModeEntropy_atTop 2).const_mul (1 / 2 : ℝ))
      convert h using 2; ring
    exact hlim.congr fun T ↦ by rw [impurityEntropy_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · exact tendsto_impurityEntropy_atTop hJ0 hne
/-- $g$-theorem monotonicity of $S_{\mathrm{imp}}(J, \cdot)$ on $(0, \infty)$ ($J < \sqrt{2}$). -/
theorem impurityEntropy_strictMonoOn_of_lt_sqrt_two {J : ℝ} (hJ0 : 0 < J)
    (hJ2 : J < Real.sqrt 2) : StrictMonoOn (impurityEntropy J) (Ioi 0) := by
  have hJsq := sq_lt_two_of_lt_sqrt hJ0.le hJ2; have hps := continuous_phaseShiftDeriv hJ0 hJsq.ne
  intro T₁ (hT₁ : 0 < T₁) T₂ (hT₂ : 0 < T₂) hT12
  simp only [impurityEntropy_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hJ2.ne),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hJ2.le)), add_zero]
  refine add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left ?_ (div_pos one_pos Real.pi_pos))
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by positivity)
    ((continuous_fermiModeEntropy_two_cos T₁).mul hps).continuousOn
    ((continuous_fermiModeEntropy_two_cos T₂).mul hps).continuousOn (fun k hk ↦
      (cos_nonneg_halfPi ⟨hk.1.le, hk.2⟩).eq_or_lt.elim (fun h0 ↦ by simp [← h0]) fun hpos ↦
        mul_le_mul_of_nonneg_right ((fermiModeEntropy_strictMonoOn_T hpos) hT₁ hT₂ hT12).le
          (phaseShiftDeriv_pos hJ0 hJsq k).le)
    ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, mul_lt_mul_of_pos_right
      ((fermiModeEntropy_strictMonoOn_T (mul_pos zero_lt_two (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩))) hT₁ hT₂ hT12)
      (phaseShiftDeriv_pos hJ0 hJsq (Real.pi / 4))⟩
/-- $g$-theorem monotonicity of $S_{\mathrm{imp}}(J, \cdot)$ on $(0, \infty)$ for all
$0 < J \le \sqrt{2}$ (including $J = \sqrt{2}$). -/
theorem impurityEntropy_strictMonoOn_of_le_sqrt_two {J : ℝ} (hJ0 : 0 < J)
    (hJ2 : J ≤ Real.sqrt 2) : StrictMonoOn (impurityEntropy J) (Ioi 0) := by
  rcases hJ2.lt_or_eq with hlt | rfl
  · exact impurityEntropy_strictMonoOn_of_lt_sqrt_two hJ0 hlt
  · intro T₁ hT₁ T₂ hT₂ hT12
    simp only [impurityEntropy_def]
    exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left
      (fermiModeEntropy_strictMonoOn_T two_pos hT₁ hT₂ hT12) (by norm_num))
/-- RG flow bounds $\ln\sqrt{2} < S_{\mathrm{imp}}(J,T) < \ln 2$ ($0 < J < \sqrt{2}$, $T > 0$). -/
theorem log_sqrt_two_lt_impurityEntropy_and_lt_log_two {J T : ℝ} (hJ0 : 0 < J)
    (hJ2 : J < Real.sqrt 2) (hT : 0 < T) :
    Real.log (Real.sqrt 2) < impurityEntropy J T ∧ impurityEntropy J T < Real.log 2 := by
  have hm := impurityEntropy_strictMonoOn_of_lt_sqrt_two hJ0 hJ2
  exact ⟨lt_of_le_of_lt (le_of_tendsto (tendsto_impurityEntropy_nhdsGT_zero hJ0 hJ2.ne)
      (eventually_nhdsWithin_iff.mpr <| (eventually_lt_nhds (half_pos hT)).mono fun t ht htp ↦
        (hm htp (half_pos hT) ht).le)) (hm (half_pos hT) hT (half_lt_self hT)),
    lt_of_lt_of_le (hm hT (add_pos hT zero_lt_one) (lt_add_one T)) (ge_of_tendsto
      (tendsto_impurityEntropy_atTop hJ0 hJ2.ne) ((eventually_gt_atTop (T + 1)).mono fun t ht ↦
        (hm (add_pos hT zero_lt_one) (lt_trans (add_pos hT zero_lt_one) ht) ht).le))⟩
/-- RG flow bounds $\ln\sqrt{2} < S_{\mathrm{imp}}(J,T) < \ln 2$ for all $0 < J \le \sqrt{2}$,
$T > 0$ (including $J = \sqrt{2}$). -/
theorem log_sqrt_two_lt_impurityEntropy_and_lt_log_two_of_le_sqrt_two {J T : ℝ} (hJ0 : 0 < J)
    (hJ2 : J ≤ Real.sqrt 2) (hT : 0 < T) :
    Real.log (Real.sqrt 2) < impurityEntropy J T ∧ impurityEntropy J T < Real.log 2 := by
  have hm := impurityEntropy_strictMonoOn_of_le_sqrt_two hJ0 hJ2
  exact ⟨lt_of_le_of_lt (le_of_tendsto (tendsto_impurityEntropy_nhdsGT_zero_all hJ0)
      (eventually_nhdsWithin_iff.mpr <| (eventually_lt_nhds (half_pos hT)).mono fun t ht htp ↦
        (hm htp (half_pos hT) ht).le)) (hm (half_pos hT) hT (half_lt_self hT)),
    lt_of_lt_of_le (hm hT (add_pos hT zero_lt_one) (lt_add_one T)) (ge_of_tendsto
      (tendsto_impurityEntropy_atTop_all hJ0) ((eventually_gt_atTop (T + 1)).mono fun t ht ↦
        (hm (add_pos hT zero_lt_one) (lt_trans (add_pos hT zero_lt_one) ht) ht).le))⟩
/-- Violation of $g$-theorem monotonicity in the bound-mode regime $J > \sqrt{2}$ (Fig. 3):
there exists $T > 0$ at which $S_{\mathrm{imp}}(J, T) < \ln \sqrt{2}$. -/
theorem exists_impurityEntropy_lt_ir_of_gt_sqrt_two {J : ℝ} (hJ2 : Real.sqrt 2 < J) :
    ∃ T : ℝ, 0 < T ∧ impurityEntropy J T < Real.log (Real.sqrt 2) := by
  have hJ0 : 0 < J := lt_trans (Real.sqrt_pos.mpr zero_lt_two) hJ2
  have hJsq := two_lt_sq_of_sqrt_lt hJ2; have hps := continuous_phaseShiftDeriv hJ0 hJsq.ne'
  obtain ⟨m, hm, hden⟩ := phaseShiftDeriv_denom_pos_lower hJ0 hJsq.ne'
  let c : ℝ := J ^ 2 * (J ^ 2 - 2) / max ((2 - J ^ 2) ^ 2) (J ^ 4)
  have hc : 0 < c := div_pos (by positivity) (lt_max_of_lt_left (sq_pos_of_ne_zero (by linarith)))
  have hps_b (k : ℝ) : c ≤ -phaseShiftDeriv J k := by
    rw [phaseShiftDeriv_def, ← neg_div, show -(J ^ 2 * (2 - J ^ 2)) = J ^ 2 * (J ^ 2 - 2) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (lt_of_lt_of_le hm (hden k)) <| by
      nlinarith [Real.cos_sq_add_sin_sq k, le_max_left ((2 - J ^ 2) ^ 2) (J ^ 4),
        le_max_right ((2 - J ^ 2) ^ 2) (J ^ 4), sq_nonneg (Real.cos k), sq_nonneg (Real.sin k)]
  let E := boundModeEnergy J; have hE : 0 < E := boundModeEnergy_pos hJ2
  let α : ℝ := Real.log (1 + Real.exp (-2)) * c / Real.pi; let β : ℝ := 12 / E ^ 2
  have hα : 0 < α := div_pos (mul_pos (Real.log_pos (by linarith [Real.exp_pos (-2)])) hc)
    Real.pi_pos
  let T : ℝ := min (Real.pi / 4) (min (E / 2) (α / (2 * β)))
  have hT : 0 < T := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hT_pi : T ≤ Real.pi / 4 := min_le_left _ _
  refine ⟨T, hT, ?_⟩
  have hi := ((continuous_fermiModeEntropy_two_cos T).mul hps.neg).intervalIntegrable (μ := volume)
  have hint_ge : α * T ≤ (1 / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2),
      fermiModeEntropy T (2 * Real.cos k) * (-phaseShiftDeriv J k) := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals (hi 0 (Real.pi / 2 - T))
      (hi (Real.pi / 2 - T) (Real.pi / 2))
    simp only [Pi.mul_apply, Pi.neg_apply] at hsp
    have hn1 : 0 ≤ ∫ k in (0 : ℝ)..(Real.pi / 2 - T),
        fermiModeEntropy T (2 * Real.cos k) * (-phaseShiftDeriv J k) :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun k hk ↦ mul_nonneg
        (fermiModeEntropy_nonneg hT (cos_nonneg_halfPi ⟨hk.1, by linarith [hk.2]⟩))
        (hc.le.trans (hps_b k))
    have hg2 : Real.log (1 + Real.exp (-2)) * c * T ≤ ∫ k in (Real.pi / 2 - T)..(Real.pi / 2),
        fermiModeEntropy T (2 * Real.cos k) * (-phaseShiftDeriv J k) := by
      refine (show Real.log (1 + Real.exp (-2)) * c * T =
          ∫ _ in (Real.pi / 2 - T)..(Real.pi / 2), Real.log (1 + Real.exp (-2)) * c by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring).trans_le
        (intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hi _ _)
          fun k hk ↦ ?_)
      have hnn := cos_nonneg_halfPi ⟨by linarith [Real.pi_pos, hk.1], hk.2⟩
      have hle : 2 * Real.cos k ≤ 2 * T := by
        rw [← Real.sin_pi_div_two_sub]
        linarith [Real.sin_le (show 0 ≤ Real.pi / 2 - k by linarith [hk.2]), hk.1]
      refine mul_le_mul (fermiModeEntropy_def T _ ▸ le_add_of_le_of_nonneg (Real.log_le_log
        (by positivity) (add_le_add_right (Real.exp_le_exp.mpr ((le_div_iff₀ hT).mpr
          (by linarith))) 1)) (by positivity)) (hps_b k) hc.le (fermiModeEntropy_nonneg hT hnn)
    rw [show α * T = (1 / Real.pi) * (Real.log (1 + Real.exp (-2)) * c * T) by
      dsimp only [α]; ring, ← hsp]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hb := fermiModeEntropy_le_quadratic hT (by
    linarith [min_le_right (Real.pi / 4) (min (E / 2) (α / (2 * β))),
      min_le_left (E / 2) (α / (2 * β))] : T < E)
  rw [impurityEntropy_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hJ2.ne'),
    ite_eq_left_iff.mpr (fun h ↦ absurd hJ2 h), log_sqrt_two_eq,
    show ∫ k in (0 : ℝ)..(Real.pi / 2), fermiModeEntropy T (2 * Real.cos k) *
      phaseShiftDeriv J k = -(∫ k in (0 : ℝ)..(Real.pi / 2), fermiModeEntropy T (2 * Real.cos k)
      * (-phaseShiftDeriv J k)) by simp_rw [mul_neg, intervalIntegral.integral_neg, neg_neg]]
  nlinarith [mul_pos (by positivity : 0 < β) (sq_pos_of_pos hT),
    (le_div_iff₀' (by positivity)).mp (le_trans (min_le_right _ _) (min_le_right _ _) :
      T ≤ α / (2 * β))]

/-! ### 3. Exact Spin-Hamiltonian Partition Function and Trace Bridge -/
/-- Quantum partition function
$Z(J, T, N) = \mathrm{Re}\mathrm{Tr}(\exp(-H_s / (2T)))$
of `spinHamiltonian N J` on `QubitSpace (N + 1)` at the Eq. (7) half-normalized temperature
scale $T$ (corresponding to physical Boltzmann weight $\exp(-H_s / T_{\mathrm{phys}})$ at
$T_{\mathrm{phys}} = 2T$). -/
noncomputable def spinPartitionFunction (J T : ℝ) (N : ℕ) : ℝ :=
  (LinearMap.trace ℂ (QubitSpace (N + 1))
    (NormedSpace.exp ((-(1 / (2 * T)) : ℂ) •
      (spinHamiltonian N J).toContinuousLinearMap)).toLinearMap).re
/-- Definitional expansion of `spinPartitionFunction`. -/
theorem spinPartitionFunction_def (J T : ℝ) (N : ℕ) : spinPartitionFunction J T N =
    (LinearMap.trace ℂ (QubitSpace (N + 1))
      (NormedSpace.exp ((-(1 / (2 * T)) : ℂ) •
        (spinHamiltonian N J).toContinuousLinearMap)).toLinearMap).re := by rfl
/-- Quantum Helmholtz free energy $F_{\mathrm{spin}}(J, T, N) = -T \ln Z(J, T, N)$ of
`spinHamiltonian N J` on `QubitSpace (N + 1)`. -/
noncomputable def spinFreeEnergy (J T : ℝ) (N : ℕ) : ℝ :=
  -T * Real.log (spinPartitionFunction J T N)
/-- Definitional expansion of `spinFreeEnergy`. -/
theorem spinFreeEnergy_def (J T : ℝ) (N : ℕ) :
    spinFreeEnergy J T N = -T * Real.log (spinPartitionFunction J T N) := by rfl
/-- Excitation-shifted partition function
$Z_{\mathrm{exc}}(J, T, N) = \mathrm{Re}\mathrm{Tr}(\exp(-(H_s - E_0(J, N)) / (2T)))$
on `QubitSpace (N + 1)`. -/
noncomputable def spinExcitationPartitionFunction (J T : ℝ) (N : ℕ) : ℝ :=
  (LinearMap.trace ℂ (QubitSpace (N + 1))
    (NormedSpace.exp ((-(1 / (2 * T)) : ℂ) •
      (spinHamiltonian N J -
        (discreteGroundStateEnergyN J N : ℂ) • LinearMap.id).toContinuousLinearMap)).toLinearMap).re
/-- Definitional expansion of `spinExcitationPartitionFunction`. -/
theorem spinExcitationPartitionFunction_def (J T : ℝ) (N : ℕ) :
    spinExcitationPartitionFunction J T N =
      (LinearMap.trace ℂ (QubitSpace (N + 1))
        (NormedSpace.exp ((-(1 / (2 * T)) : ℂ) •
          (spinHamiltonian N J - (discreteGroundStateEnergyN J N : ℂ) •
            LinearMap.id).toContinuousLinearMap)).toLinearMap).re := by
  rfl
/-- Excitation-shifted free energy
$F_{\mathrm{exc}}(J, T, N) = -T \ln Z_{\mathrm{exc}}(J, T, N)$ on `QubitSpace (N + 1)`. -/
noncomputable def spinExcitationFreeEnergy (J T : ℝ) (N : ℕ) : ℝ :=
  -T * Real.log (spinExcitationPartitionFunction J T N)
/-- Definitional expansion of `spinExcitationFreeEnergy`. -/
theorem spinExcitationFreeEnergy_def (J T : ℝ) (N : ℕ) :
    spinExcitationFreeEnergy J T N = -T * Real.log (spinExcitationPartitionFunction J T N) := by
  rfl
private lemma exp_clm_eigenvector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (B : H →L[ℂ] H) {v : H} {c : ℂ} (hv : B v = c • v) :
    NormedSpace.exp B v = Complex.exp c • v := by
  have hpow : ∀ k : ℕ, (B ^ k) v = c ^ k • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hv, map_smul, ih,
        smul_smul, mul_comm, ← pow_succ]
  have h1 : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, ((Nat.factorial k : ℂ)⁻¹ * c ^ k) • v)
      atTop (nhds (NormedSpace.exp B v)) := by
    have hsum := ((ContinuousLinearMap.apply ℂ H v).continuous.tendsto
      (NormedSpace.exp B)).comp (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).tendsto_sum_nat
    refine hsum.congr fun n ↦ ?_
    simp only [Function.comp_apply, map_sum, ContinuousLinearMap.apply_apply, FunLike.coe_smul,
      Pi.smul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hpow k, smul_smul]
  have h2 : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, ((Nat.factorial k : ℂ)⁻¹ * c ^ k) • v)
      atTop (nhds (Complex.exp c • v)) := by
    have hsum := ((continuous_id.smul continuous_const : Continuous fun z : ℂ ↦ z • v).tendsto
      (NormedSpace.exp c)).comp (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c).tendsto_sum_nat
    rw [← Complex.exp_eq_exp_ℂ] at hsum
    refine hsum.congr fun n ↦ ?_
    change (∑ k ∈ Finset.range n, ((Nat.factorial k : ℂ)⁻¹ * c ^ k)) • v = _
    rw [Finset.sum_smul]
  exact tendsto_nhds_unique h1 h2
private lemma trace_exp_eq_sum_exp {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Fintype ι] (Φ : OrthonormalBasis ι ℂ H)
    (B : H →L[ℂ] H) (E : ι → ℝ) (hEig : ∀ n : ι, B (Φ n) = (E n : ℂ) • Φ n) :
    LinearMap.trace ℂ H (NormedSpace.exp B).toLinearMap = ∑ n : ι, (Real.exp (E n) : ℂ) := by
  classical
  let b := Φ.toBasis
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hbn : b n = Φ n := congrFun Φ.coe_toBasis n
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hbn]
  have hexp : NormedSpace.exp B (Φ n) = (Real.exp (E n) : ℂ) • Φ n := by
    rw [exp_clm_eigenvector B (hEig n), Complex.ofReal_exp]
  rw [hexp, map_smul, Finsupp.smul_apply, ← hbn, b.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]
private lemma trace_exp_factor_bool {J : ℝ} {N : ℕ} (T E₀ : ℝ) (hT : T ≠ 0)
    (Φ : OrthonormalBasis (Fin (N + 1) → Bool) ℂ (QubitSpace (N + 1)))
    (w : Fin (N + 1) → ℝ)
    (hSpec : ∀ n : Fin (N + 1) → Bool, spinHamiltonian N J (Φ n) =
      ((E₀ + ∑ μ : Fin (N + 1), 2 * w μ * (if n μ then 1 else 0) : ℝ) : ℂ) • Φ n) :
    spinPartitionFunction J T N = Real.exp (-E₀ / (2 * T)) *
        ∏ μ : Fin (N + 1), (1 + Real.exp (-w μ / T)) ∧
      spinFreeEnergy J T N = E₀ / 2 - T * ∑ μ : Fin (N + 1), Real.log (1 + Real.exp (-w μ / T)) ∧
      (LinearMap.trace ℂ (QubitSpace (N + 1))
        (NormedSpace.exp ((-(1 / (2 * T)) : ℂ) •
          (spinHamiltonian N J - (E₀ : ℂ) • LinearMap.id).toContinuousLinearMap)).toLinearMap).re =
        ∏ μ : Fin (N + 1), (1 + Real.exp (-w μ / T)) := by
  let B : QubitSpace (N + 1) →L[ℂ] QubitSpace (N + 1) :=
    (-(1 / (2 * T)) : ℂ) • (spinHamiltonian N J).toContinuousLinearMap
  let B₀ : QubitSpace (N + 1) →L[ℂ] QubitSpace (N + 1) :=
    (-(1 / (2 * T)) : ℂ) •
      (spinHamiltonian N J - (E₀ : ℂ) • LinearMap.id).toContinuousLinearMap
  have hB : ∀ n, B (Φ n) =
      ((-(E₀ / (2 * T)) + ∑ μ, (-(w μ / T)) * (if n μ then 1 else 0) : ℝ) : ℂ) • Φ n := fun n ↦ by
    dsimp only [B]
    rw [FunLike.coe_smul, Pi.smul_apply, LinearMap.coe_toContinuousLinearMap',
      hSpec n, smul_smul]
    congr 1; push_cast
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun μ _ ↦ ?_; ring
  have hB₀ : ∀ n, B₀ (Φ n) =
      ((∑ μ : Fin (N + 1), (-(w μ / T)) * (if n μ then 1 else 0) : ℝ) : ℂ) • Φ n := fun n ↦ by
    dsimp only [B₀]
    rw [FunLike.coe_smul, Pi.smul_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hSpec n, ← sub_smul,
      smul_smul]
    congr 1; push_cast; rw [add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_; ring
  have hprod_sum : (∑ n : Fin (N + 1) → Bool,
      ∏ μ : Fin (N + 1), Real.exp (-(w μ / T) * (if n μ then 1 else 0))) =
      ∏ μ : Fin (N + 1), (1 + Real.exp (-w μ / T)) := by
    rw [← Fintype.prod_sum (fun μ (b : Bool) ↦ Real.exp (-(w μ / T) * (if b then 1 else 0)))]
    refine Finset.prod_congr rfl fun μ _ ↦ ?_
    rw [Fintype.sum_bool]; simp [add_comm, neg_div]
  have htr : spinPartitionFunction J T N =
      Real.exp (-E₀ / (2 * T)) * ∏ μ : Fin (N + 1), (1 + Real.exp (-w μ / T)) := by
    rw [spinPartitionFunction_def, trace_exp_eq_sum_exp Φ B _ hB, Complex.re_sum]
    simp_rw [Complex.ofReal_re, Real.exp_add, Real.exp_sum, ← Finset.mul_sum, hprod_sum, neg_div]
  have htr₀ : (LinearMap.trace ℂ (QubitSpace (N + 1)) (NormedSpace.exp B₀).toLinearMap).re =
      ∏ μ : Fin (N + 1), (1 + Real.exp (-w μ / T)) := by
    rw [trace_exp_eq_sum_exp Φ B₀ _ hB₀, Complex.re_sum]
    simp_rw [Complex.ofReal_re, Real.exp_sum, hprod_sum]
  have hfe : spinFreeEnergy J T N =
      E₀ / 2 - T * ∑ μ : Fin (N + 1), Real.log (1 + Real.exp (-w μ / T)) := by
    rw [spinFreeEnergy_def, htr, Real.log_mul (Real.exp_pos _).ne'
      (Finset.prod_pos fun _ _ ↦ by positivity).ne', Real.log_exp,
      Real.log_prod fun _ _ ↦ by positivity]
    field_simp [hT]; ring
  exact ⟨htr, hfe, htr₀⟩
private lemma split_mode_log_sum {N : ℕ} (T : ℝ) (w₁ : Fin (N / 2) → ℝ)
    (w₂ : Fin ((N + 1) / 2) → ℝ) :
    let w : Fin (N + 1) → ℝ := fun μ ↦
      if h1 : μ.1 < N / 2 then w₁ ⟨μ.1, h1⟩
      else if h2 : μ.1 < N / 2 + (N + 1) / 2 then w₂ ⟨μ.1 - N / 2, by omega⟩
      else 0
    (∀ n : Fin (N + 1) → Bool,
      (∑ μ : Fin (N + 1), 2 * w μ * (if n μ then 1 else 0)) =
        (∑ j : Fin (N / 2), 2 * w₁ j * (if n ⟨j.1, by omega⟩ then 1 else 0)) +
          ∑ j : Fin ((N + 1) / 2), 2 * w₂ j * (if n ⟨N / 2 + j.1, by omega⟩ then 1 else 0)) ∧
      (∑ μ : Fin (N + 1), Real.log (1 + Real.exp (-w μ / T))) =
        (∑ j : Fin (N / 2), Real.log (1 + Real.exp (-w₁ j / T))) +
          (∑ j : Fin ((N + 1) / 2), Real.log (1 + Real.exp (-w₂ j / T))) + Real.log 2 := by
  intro w
  have hNsplit : N / 2 + (N + 1) / 2 = N := by omega
  have hw1 (j : Fin (N / 2)) : w ⟨j.1, by omega⟩ = w₁ j := by
    dsimp only [w]; simp only [j.isLt, ↓reduceDIte]
  have hw2 (j : Fin ((N + 1) / 2)) : w ⟨N / 2 + j.1, by omega⟩ = w₂ j := by
    dsimp only [w]
    have hj : N / 2 + j.1 < N / 2 + (N + 1) / 2 := by omega
    simp only [Nat.not_lt.mpr (Nat.le_add_right _ _), hj, ↓reduceDIte, Nat.add_sub_cancel_left]
  have hwlast : w (Fin.last N) = 0 := by
    dsimp only [w]
    simp only [Fin.val_last, Nat.not_lt.mpr (Nat.div_le_self N 2), hNsplit, lt_irrefl, ↓reduceDIte]
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [Fin.sum_univ_castSucc, sum_split_add hNsplit
      (fun μ ↦ 2 * w μ.castSucc * (if n μ.castSucc then 1 else 0)), hwlast]
    simp only [zero_mul, mul_zero, add_zero]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by
        change 2 * w ⟨j.1, by omega⟩ * _ = _; rw [hw1 j]; rfl)
      (Finset.sum_congr rfl fun j _ ↦ by
        change 2 * w ⟨N / 2 + j.1, by omega⟩ * _ = _; rw [hw2 j]; rfl)
  · rw [Fin.sum_univ_castSucc, sum_split_add hNsplit
      (fun μ ↦ Real.log (1 + Real.exp (-w μ.castSucc / T))), hwlast]
    simp only [neg_zero, zero_div, Real.exp_zero, one_add_one_eq_two]
    congr 1; exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun j _ ↦ by
        change Real.log (1 + Real.exp (-w ⟨j.1, by omega⟩ / T)) = _; rw [hw1 j])
      (Finset.sum_congr rfl fun j _ ↦ by
        change Real.log (1 + Real.exp (-w ⟨N / 2 + j.1, by omega⟩ / T)) = _; rw [hw2 j])
private lemma sum_log_uncoupled (T : ℝ) (N : ℕ) :
    (∑ j : Fin (N / 2), Real.log (1 + Real.exp (-(2 * Real.cos (uncoupledMomentum N (j.1 + 1))) /
        T))) =
      ∑ j ∈ Finset.Icc 1 (N / 2), modeFreeEnergy T (uncoupledMomentum N j) := by
  rw [← sum_succ_Icc]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [modeFreeEnergy_def]; ring_nf
private lemma trace_exp_factor_split {J : ℝ} {N : ℕ} (T E₀ : ℝ) (hT : T ≠ 0)
    (Φ : OrthonormalBasis (Fin (N + 1) → Bool) ℂ (QubitSpace (N + 1)))
    (w₁ : Fin (N / 2) → ℝ) (w₂ : Fin ((N + 1) / 2) → ℝ)
    (hSpec : ∀ n : Fin (N + 1) → Bool, spinHamiltonian N J (Φ n) =
      ((E₀ + (∑ j : Fin (N / 2), 2 * w₁ j * (if n ⟨j.1, by omega⟩ then 1 else 0)) +
        ∑ j : Fin ((N + 1) / 2), 2 * w₂ j *
          (if n ⟨N / 2 + j.1, by omega⟩ then 1 else 0) : ℝ) : ℂ) • Φ n) :
    spinFreeEnergy J T N = E₀ / 2 - T *
      ((∑ j : Fin (N / 2), Real.log (1 + Real.exp (-w₁ j / T))) +
        (∑ j : Fin ((N + 1) / 2), Real.log (1 + Real.exp (-w₂ j / T))) + Real.log 2) ∧
      -T * Real.log (LinearMap.trace ℂ (QubitSpace (N + 1))
        (NormedSpace.exp ((-(1 / (2 * T)) : ℂ) •
          (spinHamiltonian N J - (E₀ : ℂ) • LinearMap.id).toContinuousLinearMap)).toLinearMap).re =
      -T * ((∑ j : Fin (N / 2), Real.log (1 + Real.exp (-w₁ j / T))) +
        (∑ j : Fin ((N + 1) / 2), Real.log (1 + Real.exp (-w₂ j / T))) + Real.log 2) := by
  obtain ⟨hw_eig, hw_log⟩ := split_mode_log_sum T w₁ w₂
  let w : Fin (N + 1) → ℝ := fun μ ↦
    if h1 : μ.1 < N / 2 then w₁ ⟨μ.1, h1⟩
    else if h2 : μ.1 < N / 2 + (N + 1) / 2 then w₂ ⟨μ.1 - N / 2, by omega⟩
    else 0
  have hSpec' (n : Fin (N + 1) → Bool) : spinHamiltonian N J (Φ n) =
      ((E₀ + ∑ μ : Fin (N + 1), 2 * w μ * (if n μ then 1 else 0) : ℝ) : ℂ) • Φ n := by
    rw [hSpec n]; congr 1; congr 1; rw [hw_eig n]; ring
  obtain ⟨_, hfe, htr₀⟩ := trace_exp_factor_bool T E₀ hT Φ w hSpec'
  refine ⟨?_, ?_⟩
  · rw [hfe, hw_log]
  · rw [htr₀, Real.log_prod fun _ _ ↦ by positivity, hw_log]
private lemma spinFreeEnergy_of_cos_bridge {J T : ℝ} (hT : T ≠ 0) (N : ℕ)
    (k₂ : ℕ → ℝ) (hE₀ : discreteGroundStateEnergyN J N =
      -(2 * ∑ j ∈ Finset.Icc 1 (N / 2), Real.cos (uncoupledMomentum N j) +
        2 * ∑ j ∈ Finset.Icc 1 ((N + 1) / 2), Real.cos (k₂ j)))
    (hcoup : discreteCoupledFreeEnergyN J T N = -T * (Real.log 2 +
      ∑ j ∈ Finset.Icc 1 ((N + 1) / 2), modeFreeEnergy T (k₂ j)))
    (hspec : ∃ Φ : OrthonormalBasis (Fin (N + 1) → Bool) ℂ (QubitSpace (N + 1)),
      ∀ n : Fin (N + 1) → Bool, spinHamiltonian N J (Φ n) =
        (((∑ j : Fin (N / 2), 4 * Real.cos (uncoupledMomentum N (j.1 + 1)) *
            (if n ⟨j.1, by omega⟩ then 1 else 0)) +
          (∑ j : Fin ((N + 1) / 2), 4 * Real.cos (k₂ (j.1 + 1)) *
            (if n ⟨N / 2 + j.1, by omega⟩ then 1 else 0)) -
          (2 * ∑ j ∈ Finset.Icc 1 (N / 2), Real.cos (uncoupledMomentum N j) +
            2 * ∑ j ∈ Finset.Icc 1 ((N + 1) / 2), Real.cos (k₂ j)) : ℝ) : ℂ) • Φ n) :
    spinFreeEnergy J T N = discreteGroundStateEnergyN J N / 2 + discreteUncoupledFreeEnergyN T N +
        discreteCoupledFreeEnergyN J T N ∧
      spinExcitationFreeEnergy J T N =
        discreteUncoupledFreeEnergyN T N + discreteCoupledFreeEnergyN J T N := by
  obtain ⟨Φ, heig⟩ := hspec
  let w₁ : Fin (N / 2) → ℝ := fun j ↦ 2 * Real.cos (uncoupledMomentum N (j.1 + 1))
  let w₂ : Fin ((N + 1) / 2) → ℝ := fun j ↦ 2 * Real.cos (k₂ (j.1 + 1))
  obtain ⟨hfe, htr₀⟩ := trace_exp_factor_split T (discreteGroundStateEnergyN J N) hT Φ w₁ w₂
    fun n ↦ by
      rw [heig n]; congr 1; congr 1; rw [hE₀]
      dsimp only [w₁, w₂]
      simp_rw [show ∀ a b : ℝ, 2 * (2 * a) * b = 4 * a * b by intros; ring]; ring
  have hs2 : ∑ j : Fin ((N + 1) / 2), Real.log (1 + Real.exp (-w₂ j / T)) =
      ∑ j ∈ Finset.Icc 1 ((N + 1) / 2), modeFreeEnergy T (k₂ j) := by
    rw [← sum_succ_Icc]; exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [w₂]; rw [modeFreeEnergy_def]; ring_nf
  have hs1 := sum_log_uncoupled T N
  dsimp only [w₁] at hfe htr₀
  refine ⟨?_, ?_⟩
  · rw [hfe, hs1, hs2, discreteUncoupledFreeEnergyN_def, hcoup]; ring
  · rw [spinExcitationFreeEnergy_def, spinExcitationPartitionFunction, htr₀, hs1, hs2,
      discreteUncoupledFreeEnergyN_def, hcoup]
    ring
private lemma add_div_two_lt_succ {N m : ℕ} (hm : m ≤ (N + 1) / 2) (j : Fin m) :
    N / 2 + j.1 < N + 1 := by
  have hj := j.isLt; omega
/-- Exact operator-trace / partition-function identity in the subcritical Kondo regime
$0 < J < \sqrt{2}$ for arbitrary $N$ and $T \ne 0$:
$F_{\mathrm{spin}}(J, T, N) = \frac{1}{2} E_0(J, N) + F_1(T, N) + F_2(J, T, N)$. -/
theorem spinFreeEnergy_subcritical_nat {J T : ℝ} (hJ0 : 0 < J) (hJ2 : J < Real.sqrt 2)
    (hT : T ≠ 0) (N : ℕ) :
    spinFreeEnergy J T N = discreteGroundStateEnergyN J N / 2 +
      discreteUncoupledFreeEnergyN T N + discreteCoupledFreeEnergyN J T N := by
  have hnot_sup : ¬(1 ≤ N ∧ 2 + 2 / (N : ℝ) < J ^ 2) := fun ⟨_, h⟩ ↦ by
    have := sq_lt_two_of_lt_sqrt hJ0.le hJ2; linarith [show (0 : ℝ) ≤ 2 / (N : ℝ) by positivity]
  exact (spinFreeEnergy_of_cos_bridge (J := J) hT N (quantizedMomentum J N)
    (by rw [discreteGroundStateEnergyN_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hJ0, hJ2⟩ h])
    (by rw [discreteCoupledFreeEnergyN_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_sup),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hJ2.ne)])
    ((spinHamiltonian_fock_spectrum_subcritical_nat N hJ0 hJ2).imp fun _ h ↦ h.1)).1
/-- Exact operator-trace / partition-function identity at the critical point $J = \sqrt{2}$ for
arbitrary $N$ and $T \ne 0$. -/
theorem spinFreeEnergy_critical_nat {T : ℝ} (hT : T ≠ 0) (N : ℕ) :
    spinFreeEnergy (Real.sqrt 2) T N = discreteGroundStateEnergyN (Real.sqrt 2) N / 2 +
      discreteUncoupledFreeEnergyN T N + discreteCoupledFreeEnergyN (Real.sqrt 2) T N := by
  have hnot_sup : ¬(1 ≤ N ∧ 2 + 2 / (N : ℝ) < (Real.sqrt 2) ^ 2) := fun ⟨_, h⟩ ↦ by
    rw [Real.sq_sqrt (by norm_num)] at h; linarith [show (0 : ℝ) ≤ 2 / (N : ℝ) by positivity]
  exact (spinFreeEnergy_of_cos_bridge (J := Real.sqrt 2) hT N (criticalMomentum N)
    (by rw [discreteGroundStateEnergyN_def, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (lt_irrefl _)),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)])
    (by rw [discreteCoupledFreeEnergyN_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_sup),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)])
    ((spinHamiltonian_fock_spectrum_critical_nat N).imp fun _ h ↦ h.1)).1
private lemma spinFreeEnergy_supercritical_nat_aux {J T : ℝ} {N : ℕ} (hN : 1 ≤ N) (hJ0 : 0 < J)
    (hJ : 2 + 2 / (N : ℝ) < J ^ 2) (hT : T ≠ 0) :
    spinFreeEnergy J T N = discreteGroundStateEnergyN J N / 2 +
        discreteUncoupledFreeEnergyN T N + discreteCoupledFreeEnergyN J T N ∧
      spinExcitationFreeEnergy J T N =
        discreteUncoupledFreeEnergyN T N + discreteCoupledFreeEnergyN J T N := by
  have hM : 1 ≤ (N + 1) / 2 := by omega
  have hJsq : 2 < J ^ 2 := by linarith [div_pos (by norm_num : (0 : ℝ) < 2) (Nat.cast_pos.mpr hN)]
  have hJ2 : Real.sqrt 2 < J := (Real.sqrt_sq hJ0.le) ▸ Real.sqrt_lt_sqrt (by norm_num) hJsq
  obtain ⟨Φ, heig, _⟩ := spinHamiltonian_fock_spectrum_supercritical_nat hN hJ
  let w₁ : Fin (N / 2) → ℝ := fun j ↦ 2 * Real.cos (uncoupledMomentum N (j.1 + 1))
  let w₂ : Fin ((N + 1) / 2) → ℝ := fun j ↦
    if j.1 < (N + 1) / 2 - 1 then 2 * Real.cos (quantizedMomentumSupercritical J N (j.1 + 1))
    else 2 * Real.cosh (boundModeDecay J N)
  have heig_split (n : Fin (N + 1) → Bool) :
      (∑ j : Fin ((N + 1) / 2),
        2 * w₂ j * (if n ⟨N / 2 + j.1, add_div_two_lt_succ le_rfl j⟩ then 1 else 0)) =
        (∑ j : Fin ((N + 1) / 2 - 1),
          4 * Real.cos (quantizedMomentumSupercritical J N (j.1 + 1)) *
            (if n ⟨N / 2 + j.1, add_div_two_lt_succ (Nat.sub_le _ 1) j⟩ then 1 else 0)) +
          4 * Real.cosh (boundModeDecay J N) *
            (if n ⟨N - 1, Nat.lt_succ_of_le (Nat.sub_le N 1)⟩ then 1 else 0) := by
    rw [sum_split_last hM (fun j : Fin ((N + 1) / 2) ↦
      2 * w₂ j * (if n ⟨N / 2 + j.1, add_div_two_lt_succ le_rfl j⟩ then 1 else 0))]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) ?_
    · dsimp only [w₂]; rw [ite_eq_left_iff.mpr fun h ↦ absurd j.isLt h]; ring
    · dsimp only [w₂]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]
      rw [show (⟨N / 2 + ((N + 1) / 2 - 1), add_div_two_lt_succ le_rfl ⟨(N + 1) / 2 - 1,
          by omega⟩⟩ : Fin (N + 1)) =
          ⟨N - 1, Nat.lt_succ_of_le (Nat.sub_le N 1)⟩ from Fin.ext (by dsimp; omega)]; ring
  have hE₀_eq : discreteGroundStateEnergyN J N =
      -(2 * ∑ j ∈ Finset.Icc 1 (N / 2), Real.cos (uncoupledMomentum N j) +
        2 * ∑ j ∈ Finset.Icc 1 ((N + 1) / 2 - 1),
          Real.cos (quantizedMomentumSupercritical J N j) +
        2 * Real.cosh (boundModeDecay J N)) := by
    rw [discreteGroundStateEnergyN_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (not_lt.mpr hJ2.le)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hJ2.ne'),
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hN, hJ0, hJ⟩ h)]
  obtain ⟨hfe, htr₀⟩ := trace_exp_factor_split T (discreteGroundStateEnergyN J N) hT Φ w₁ w₂
    fun n ↦ by
      rw [heig n]; congr 1; congr 1; rw [heig_split n, hE₀_eq]
      dsimp only [w₁]; simp_rw [show ∀ a b : ℝ, 2 * (2 * a) * b = 4 * a * b by intros; ring]; ring
  have hs2 : ∑ j : Fin ((N + 1) / 2), Real.log (1 + Real.exp (-w₂ j / T)) =
      (∑ j ∈ Finset.Icc 1 ((N + 1) / 2 - 1),
        modeFreeEnergy T (quantizedMomentumSupercritical J N j)) +
        Real.log (1 + Real.exp (-(2 * Real.cosh (boundModeDecay J N)) / T)) := by
    rw [sum_split_last hM (fun j : Fin ((N + 1) / 2) ↦ Real.log (1 + Real.exp (-w₂ j / T))),
      ← sum_succ_Icc]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) ?_
    · dsimp only [w₂]; rw [ite_eq_left_iff.mpr fun h ↦ absurd j.isLt h, modeFreeEnergy_def]
      ring_nf
    · dsimp only [w₂]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]
  have hs1 := sum_log_uncoupled T N
  dsimp only [w₁] at hfe htr₀
  refine ⟨?_, ?_⟩
  · rw [hfe, hs1, hs2, discreteUncoupledFreeEnergyN_def, discreteCoupledFreeEnergyN_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hN, hJ⟩ h)]
    ring
  · rw [spinExcitationFreeEnergy_def, spinExcitationPartitionFunction, htr₀, hs1, hs2,
      discreteUncoupledFreeEnergyN_def, discreteCoupledFreeEnergyN_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hN, hJ⟩ h)]
    ring
/-- Exact operator-trace / partition-function identity in the supercritical bound-mode regime
$N \ge 1$, $J > 0$, $J^2 > 2 + 2 / N$, and $T \ne 0$. -/
theorem spinFreeEnergy_supercritical_nat {J T : ℝ} {N : ℕ} (hN : 1 ≤ N) (hJ0 : 0 < J)
    (hJ : 2 + 2 / (N : ℝ) < J ^ 2) (hT : T ≠ 0) :
    spinFreeEnergy J T N = discreteGroundStateEnergyN J N / 2 +
      discreteUncoupledFreeEnergyN T N + discreteCoupledFreeEnergyN J T N :=
  (spinFreeEnergy_supercritical_nat_aux hN hJ0 hJ hT).1
/-- Unified excitation-shifted trace / partition-function identity on `QubitSpace (N + 1)`:
$F_{\mathrm{exc}}(J, T, N) = F_1(T, N) + F_2(J, T, N)$ across all three regimes. -/
theorem spinExcitationFreeEnergy_eq {J T : ℝ} {N : ℕ}
    (hreg : (0 < J ∧ J < Real.sqrt 2) ∨ J = Real.sqrt 2 ∨
      (1 ≤ N ∧ 0 < J ∧ 2 + 2 / (N : ℝ) < J ^ 2)) (hT : T ≠ 0) :
    spinExcitationFreeEnergy J T N =
      discreteUncoupledFreeEnergyN T N + discreteCoupledFreeEnergyN J T N := by
  rcases hreg with ⟨hJ0, hJ2⟩ | rfl | ⟨hN, hJ0, hJ⟩
  · have hnot_sup : ¬(1 ≤ N ∧ 2 + 2 / (N : ℝ) < J ^ 2) := fun ⟨_, h⟩ ↦ by
      have := sq_lt_two_of_lt_sqrt hJ0.le hJ2; linarith [show (0 : ℝ) ≤ 2 / (N : ℝ) by positivity]
    exact (spinFreeEnergy_of_cos_bridge (J := J) hT N (quantizedMomentum J N)
      (by rw [discreteGroundStateEnergyN_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hJ0, hJ2⟩ h])
      (by rw [discreteCoupledFreeEnergyN_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_sup),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hJ2.ne)])
      ((spinHamiltonian_fock_spectrum_subcritical_nat N hJ0 hJ2).imp fun _ h ↦ h.1)).2
  · have hnot_sup : ¬(1 ≤ N ∧ 2 + 2 / (N : ℝ) < (Real.sqrt 2) ^ 2) := fun ⟨_, h⟩ ↦ by
      rw [Real.sq_sqrt (by norm_num)] at h; linarith [show (0 : ℝ) ≤ 2 / (N : ℝ) by positivity]
    exact (spinFreeEnergy_of_cos_bridge (J := Real.sqrt 2) hT N (criticalMomentum N)
      (by rw [discreteGroundStateEnergyN_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (lt_irrefl _)),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)])
      (by rw [discreteCoupledFreeEnergyN_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_sup),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)])
      ((spinHamiltonian_fock_spectrum_critical_nat N).imp fun _ h ↦ h.1)).2
  · exact (spinFreeEnergy_supercritical_nat_aux hN hJ0 hJ hT).2
/-- Exact thermodynamic-limit convergence of the trace-defined impurity free energy
$F_{\mathrm{exc}}(J, T, N) - F_{\mathrm{bulk}}(T, N) \to F_{\mathrm{imp}}(J, T)$ for all $J > 0$,
$T > 0$. -/
theorem tendsto_spinExcitationFreeEnergy_sub_discreteBulkFreeEnergyN {J T : ℝ} (hJ0 : 0 < J)
    (hT : 0 < T) :
    Tendsto (fun N ↦ spinExcitationFreeEnergy J T N - discreteBulkFreeEnergyN T N)
      atTop (nhds (impurityFreeEnergy J T)) := by
  have hev : ∀ᶠ N : ℕ in atTop, spinExcitationFreeEnergy J T N - discreteBulkFreeEnergyN T N =
      discreteImpurityFreeEnergyN J T N := by
    rcases lt_trichotomy J (Real.sqrt 2) with hlt | rfl | hgt
    · exact Eventually.of_forall fun N ↦ by
        rw [spinExcitationFreeEnergy_eq (Or.inl ⟨hJ0, hlt⟩) hT.ne', discreteImpurityFreeEnergyN_def]
    · exact Eventually.of_forall fun N ↦ by
        rw [spinExcitationFreeEnergy_eq (Or.inr (Or.inl rfl)) hT.ne',
          discreteImpurityFreeEnergyN_def]
    · have hJsq := two_lt_sq_of_sqrt_lt hgt
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / (J ^ 2 - 2))
      refine eventually_atTop.mpr ⟨max N₀ 1, fun (N : ℕ) hN ↦ ?_⟩
      have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
      have hlt := (div_lt_iff₀ (sub_pos.mpr hJsq)).mp
        (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_left _ _).trans hN)))
      have hJN : 2 + 2 / (N : ℝ) < J ^ 2 := by
        rw [← lt_sub_iff_add_lt', div_lt_iff₀ (Nat.cast_pos.mpr hN1)]; linarith
      rw [spinExcitationFreeEnergy_eq (Or.inr (Or.inr ⟨hN1, hJ0, hJN⟩)) hT.ne',
        discreteImpurityFreeEnergyN_def]
  exact (tendsto_discreteImpurityFreeEnergyN hJ0 hT).congr' (hev.mono fun _ h ↦ h.symm)
/-- Exact temperature-rescaling identity linking the physical Boltzmann weight
$\exp(-H_s / T_{\mathrm{phys}})$ directly to Eq. (7)'s half-normalized scale
$T = T_{\mathrm{phys}} / 2$:
$-T_{\mathrm{phys}} \ln \mathrm{Re}\mathrm{Tr}(\exp(-H_s / T_{\mathrm{phys}})) =
2 F_{\mathrm{spin}}(J, T_{\mathrm{phys}} / 2, N)$. -/
theorem spinFreeEnergy_physTemp (J T_phys : ℝ) (N : ℕ) :
    -T_phys * Real.log (LinearMap.trace ℂ (QubitSpace (N + 1))
      (NormedSpace.exp ((-(1 / T_phys) : ℂ) •
        (spinHamiltonian N J).toContinuousLinearMap)).toLinearMap).re =
      2 * spinFreeEnergy J (T_phys / 2) N := by
  rw [spinFreeEnergy_def, spinPartitionFunction_def]
  push_cast
  rw [show (2 : ℂ) * ((T_phys : ℂ) / 2) = (T_phys : ℂ) by ring]
  ring

end Papers.arxiv_2501_16415

end
