module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicheng Tang, Pradip Kattel, J. H. Pixley,
   Natan Andrei, "Two Channel Kondo behavior in the quantum XX chain with a boundary defect",
   arXiv:2501.16415 (v2), https://arxiv.org/abs/2501.16415v2, DOI:
   https://doi.org/10.1103/t78z-pyfr. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Arcosh
public import Papers.arxiv_2501_16415.FockSpectrum

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# All-Regime Ground-State Energy $E_0$ and Discrete-to-Continuum Convergence

Formalizes the analytic ground-state energy $E_0(J, N)$ (Eq. (6) of Tang–Kattel–Pixley–Andrei,
`arXiv:2501.16415v2`) across all coupling regimes $J > 0$ ($0 < J < 1$, $J = 1$,
$1 < J < \sqrt{2}$, $J = \sqrt{2}$, and $J > \sqrt{2}$), evaluates the exact continuum phase-shift
integrals in every regime, establishes the uniform Riemann-sum shift lemma for arbitrary bulk
chain length $N$, and proves full thermodynamic convergence
`discreteGroundStateEnergyN J N - analyticGroundStateEnergy J N → 0` (and the even-$N$
specialization `discreteGroundStateEnergy J M - analyticGroundStateEnergy J (2 * M) → 0`)
as $N, M \to \infty$ for every $J > 0$.

All definitions and theorems use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2501_16415

noncomputable section

private lemma sq_lt_two_of_lt_sqrt' {J : ℝ} (hJ0 : 0 ≤ J) (hJ2 : J < Real.sqrt 2) :
    J ^ 2 < 2 := by
  have hsq := mul_self_lt_mul_self hJ0 hJ2
  rwa [Real.mul_self_sqrt (by norm_num), ← sq] at hsq

private lemma two_lt_sq_of_sqrt_lt {J : ℝ} (hJ : Real.sqrt 2 < J) : 2 < J ^ 2 := by
  have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg 2) hJ
  rwa [Real.mul_self_sqrt (by norm_num), ← sq] at hsq

private lemma phaseShiftDeriv_den_pos {J : ℝ} (hJ0 : J ≠ 0) (hJ2 : J ^ 2 ≠ 2) (k : ℝ) :
    0 < (2 - J ^ 2) ^ 2 * Real.cos k ^ 2 + J ^ 4 * Real.sin k ^ 2 := by
  have h1 : 0 ≤ (2 - J ^ 2) ^ 2 * Real.cos k ^ 2 := by positivity
  have h2 : 0 ≤ J ^ 4 * Real.sin k ^ 2 := by positivity
  refine lt_of_le_of_ne (add_nonneg h1 h2) fun h0 ↦ ?_
  have hc : (2 - J ^ 2) ^ 2 * Real.cos k ^ 2 = 0 := by linarith
  have hs : J ^ 4 * Real.sin k ^ 2 = 0 := by linarith
  have hcos0 : Real.cos k = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hc).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hJ2.symm)))
  have hsin0 : Real.sin k = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hs).resolve_left (pow_ne_zero 4 hJ0))
  have hid := Real.sin_sq_add_cos_sq k; rw [hsin0, hcos0] at hid; norm_num at hid

private lemma continuous_phaseShiftDeriv {J : ℝ} (hJ0 : J ≠ 0) (hJ2 : J ^ 2 ≠ 2) :
    Continuous (phaseShiftDeriv J) := by
  rw [show phaseShiftDeriv J = fun k ↦
      J ^ 2 * (2 - J ^ 2) / ((2 - J ^ 2) ^ 2 * Real.cos k ^ 2 + J ^ 4 * Real.sin k ^ 2) from
    funext (phaseShiftDeriv_def J)]
  exact continuous_const.div (by fun_prop) fun k ↦ (phaseShiftDeriv_den_pos hJ0 hJ2 k).ne'

private lemma abs_phaseShift_le_pi_div_two (J : ℝ) {k : ℝ} (hk : k ∈ Set.Ioo 0 (Real.pi / 2)) :
    |phaseShift J k| ≤ Real.pi / 2 := by
  have hsin : 0 < Real.sin k :=
    Real.sin_pos_of_pos_of_lt_pi hk.1 (hk.2.trans (by linarith [Real.pi_pos]))
  have hcos : 0 < Real.cos k :=
    Real.cos_pos_of_mem_Ioo ⟨hk.1.trans' (by linarith [Real.pi_pos]), hk.2⟩
  have hcot : 0 < Real.cos k / Real.sin k := div_pos hcos hsin
  simp only [phaseShift_def, hk.1.ne', ↓reduceIte]
  by_cases hJ0 : J = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hJ0 h), abs_zero]; positivity [Real.pi_pos]
  · by_cases hlt2 : J ^ 2 < 2
    · have hu : 0 < ((2 - J ^ 2) / J ^ 2) * (Real.cos k / Real.sin k) :=
        mul_pos (div_pos (sub_pos.mpr hlt2) (sq_pos_of_ne_zero hJ0)) hcot
      simp only [hJ0, hlt2, ↓reduceIte, abs_le]
      constructor <;> linarith [Real.arctan_pos.mpr hu,
        Real.arctan_lt_pi_div_two (((2 - J ^ 2) / J ^ 2) * (Real.cos k / Real.sin k))]
    · by_cases hgt2 : 2 < J ^ 2
      · have hu : ((2 - J ^ 2) / J ^ 2) * (Real.cos k / Real.sin k) < 0 :=
          mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (sub_neg.mpr hgt2) (sq_pos_of_ne_zero hJ0))
            hcot
        simp only [hJ0, hlt2, hgt2, ↓reduceIte, abs_le]
        constructor <;> linarith [Real.arctan_lt_zero.mpr hu,
          Real.neg_pi_div_two_lt_arctan (((2 - J ^ 2) / J ^ 2) * (Real.cos k / Real.sin k))]
      · simp only [hJ0, hlt2, hgt2, ↓reduceIte,
          abs_of_pos (by positivity [Real.pi_pos] : 0 < Real.pi / 2), le_rfl]

private lemma sum_Icc_one_eq_sum_range (m : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 m, f j = ∑ k ∈ Finset.range m, f (k + 1) := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih, Finset.sum_range_succ]

private lemma tendsto_const_div_two_mul_add_one (c : ℝ) :
    Filter.Tendsto (fun M : ℕ ↦ c / (2 * (M : ℝ) + 1)) Filter.atTop (nhds 0) := by
  simpa using (tendsto_const_nhds (x := c)).div_atTop
    ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds)

private lemma abs_two_mul_cos_sub_linear_le (a b : ℝ) :
    |(2 * Real.cos b - 2 * Real.cos a) - (-2 * Real.sin a) * (b - a)| ≤ 2 * |b - a| ^ 2 := by
  by_cases heq : a = b
  · subst heq; simp
  · have hmvt := fun {x y : ℝ} (hxy : x < y) ↦ exists_hasDerivAt_eq_slope (fun t ↦ 2 * Real.cos t)
      (fun t ↦ -2 * Real.sin t) hxy (by fun_prop) fun t _ ↦
        ((Real.hasDerivAt_cos t).const_mul 2).congr_deriv (by ring)
    have hslope : ∃ c : ℝ,
        |c - a| ≤ |b - a| ∧ 2 * Real.cos b - 2 * Real.cos a = (-2 * Real.sin c) * (b - a) := by
      rcases lt_or_gt_of_ne heq with h | h
      · obtain ⟨c, hc, hs⟩ := hmvt h
        refine ⟨c, ?_, (div_eq_iff (sub_ne_zero.mpr h.ne')).mp hs.symm⟩
        rw [abs_of_nonneg (sub_nonneg.mpr hc.1.le), abs_of_pos (sub_pos.mpr h)]; linarith [hc.2]
      · obtain ⟨c, hc, hs⟩ := hmvt h
        refine ⟨c, ?_, by have hs' := (div_eq_iff (sub_ne_zero.mpr h.ne')).mp hs.symm; linarith⟩
        rw [abs_of_nonpos (sub_nonpos.mpr hc.2.le), abs_of_neg (sub_neg.mpr h)]; linarith [hc.1]
    obtain ⟨c, hsc, hs⟩ := hslope
    rw [hs, ← sub_mul, abs_mul,
      show -2 * Real.sin c - -2 * Real.sin a = -2 * (Real.sin c - Real.sin a) by ring,
      abs_mul, abs_neg, abs_of_pos (by norm_num)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((Real.abs_sin_sub_sin_le c a).trans hsc) (by norm_num)) (abs_nonneg _)).trans_eq
      (by ring)

/-! ### 1. Analytic Ground-State Energy Formulas Across All $J > 0$ (Eq. (6)) -/

/-- Ground-state impurity energy contribution $E_{0,\mathrm{imp}}(J)$ (Eq. (6)) across all
$J > 0$, continuing $-\frac{2 J^2 \sec^{-1}(J)}{\pi \sqrt{J^2 - 1}}$ analytically across $J = 1$
via $\mathrm{arcosh}(1 / J) / \sqrt{1 - J^2}$ for $0 < J < 1$. -/
def groundStateImpurityEnergy (J : ℝ) : ℝ :=
  if 0 < J ∧ J < 1 then
    -(2 * J ^ 2 * Real.arcosh (1 / J) / (Real.pi * Real.sqrt (1 - J ^ 2)))
  else if J = 1 then
    -(2 / Real.pi)
  else if 1 < J then
    -(2 * J ^ 2 * Real.arccos (1 / J) / (Real.pi * Real.sqrt (J ^ 2 - 1)))
  else 0

/-- Definitional expansion of `groundStateImpurityEnergy`. -/
lemma groundStateImpurityEnergy_def (J : ℝ) :
    groundStateImpurityEnergy J =
      if 0 < J ∧ J < 1 then
        -(2 * J ^ 2 * Real.arcosh (1 / J) / (Real.pi * Real.sqrt (1 - J ^ 2)))
      else if J = 1 then -(2 / Real.pi)
      else if 1 < J then
        -(2 * J ^ 2 * Real.arccos (1 / J) / (Real.pi * Real.sqrt (J ^ 2 - 1)))
      else 0 := by rfl

/-- Evaluation of `groundStateImpurityEnergy J` in the sub-unit regime $0 < J < 1$. -/
lemma groundStateImpurityEnergy_of_lt_one {J : ℝ} (hJ0 : 0 < J) (hJ1 : J < 1) :
    groundStateImpurityEnergy J =
      -(2 * J ^ 2 * Real.arcosh (1 / J) / (Real.pi * Real.sqrt (1 - J ^ 2))) := by
  rw [groundStateImpurityEnergy_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hJ0, hJ1⟩ h]

/-- Evaluation of `groundStateImpurityEnergy` at the free-fermion point $J = 1$. -/
lemma groundStateImpurityEnergy_one : groundStateImpurityEnergy 1 = -(2 / Real.pi) := by
  rw [groundStateImpurityEnergy_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2 (lt_irrefl _),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Evaluation of `groundStateImpurityEnergy J` for $J > 1$. -/
lemma groundStateImpurityEnergy_of_one_lt {J : ℝ} (hJ1 : 1 < J) :
    groundStateImpurityEnergy J =
      -(2 * J ^ 2 * Real.arccos (1 / J) / (Real.pi * Real.sqrt (J ^ 2 - 1))) := by
  rw [groundStateImpurityEnergy_def, ite_eq_right_iff.mpr fun h ↦ by linarith,
    ite_eq_right_iff.mpr fun h ↦ absurd h hJ1.ne', ite_eq_left_iff.mpr fun h ↦ absurd hJ1 h]

/-- Critical-point ground-state impurity energy: $E_{0,\mathrm{imp}}(\sqrt{2}) = -1$. -/
theorem groundStateImpurityEnergy_at_sqrt_two :
    groundStateImpurityEnergy (Real.sqrt 2) = -1 := by
  have h1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [groundStateImpurityEnergy_of_one_lt h1, Real.sq_sqrt (by norm_num),
    show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one, mul_one,
    show 1 / Real.sqrt 2 = Real.sqrt 2 / 2 by
      rw [div_eq_div_iff (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num),
        Real.mul_self_sqrt (by norm_num)]; norm_num,
    ← Real.cos_pi_div_four, Real.arccos_cos (by positivity [Real.pi_pos])
      (by linarith [Real.pi_pos])]
  field_simp [Real.pi_ne_zero]; ring

/-- Analytic continuum ground-state energy $E_0(J, N) = E_{0,\mathrm{imp}}(J) -
\frac{4 (N + 1)}{\pi} + 2$ (Eq. (6)). -/
def analyticGroundStateEnergy (J : ℝ) (N : ℕ) : ℝ :=
  groundStateImpurityEnergy J - 4 * ((N : ℝ) + 1) / Real.pi + 2

/-- Definitional expansion of `analyticGroundStateEnergy`. -/
lemma analyticGroundStateEnergy_def (J : ℝ) (N : ℕ) :
    analyticGroundStateEnergy J N =
      groundStateImpurityEnergy J - 4 * ((N : ℝ) + 1) / Real.pi + 2 := by rfl

/-- Algebraic evaluation of the thermodynamic bound-mode energy
$2 \cosh\bigl(\frac{1}{2} \ln(J^2 - 1)\bigr) = \frac{J^2}{\sqrt{J^2 - 1}}$ for $J > \sqrt{2}$. -/
theorem two_mul_cosh_half_log_eq {J : ℝ} (hJ : Real.sqrt 2 < J) :
    2 * Real.cosh ((1 / 2) * Real.log (J ^ 2 - 1)) = J ^ 2 / Real.sqrt (J ^ 2 - 1) := by
  have hJ2 : 2 < J ^ 2 := two_lt_sq_of_sqrt_lt hJ
  have hsq_pos : 0 < Real.sqrt (J ^ 2 - 1) := Real.sqrt_pos.mpr (by linarith)
  rw [Real.cosh_eq, Real.exp_neg,
    show Real.exp ((1 / 2) * Real.log (J ^ 2 - 1)) = Real.sqrt (J ^ 2 - 1) by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]; congr 1; ring]
  field_simp [hsq_pos.ne']; rw [Real.sq_sqrt (by linarith)]; ring

/-! ### 2. Exact Continuum Phase-Shift Integrals for All Regimes -/

/-- Continuum phase-shift integral (Eq. (6)) for $0 < J < 1$:
$\frac{1}{\pi} \int_0^{\pi/2} 2 \cos(k)\, \delta_J'(k)\, dk
= \frac{2 J^2 \mathrm{arcosh}(1 / J)}{\pi \sqrt{1 - J^2}}$. -/
theorem integral_two_mul_cos_mul_phaseShiftDeriv_lt_one {J : ℝ} (hJ0 : 0 < J) (hJ1 : J < 1) :
    (1 / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2), (2 * Real.cos k) * phaseShiftDeriv J k =
      2 * J ^ 2 * Real.arcosh (1 / J) / (Real.pi * Real.sqrt (1 - J ^ 2)) := by
  have hJsq_lt1 : J ^ 2 < 1 := by nlinarith
  have hJsq_lt2 : J ^ 2 < 2 := by linarith
  have h1mJ : 0 < 1 - J ^ 2 := sub_pos.mpr hJsq_lt1
  have h2mJ : 0 < 2 - J ^ 2 := sub_pos.mpr hJsq_lt2
  have hsqrt_pos : 0 < Real.sqrt (1 - J ^ 2) := Real.sqrt_pos.mpr h1mJ
  have hden_pos := phaseShiftDeriv_den_pos hJ0.ne' hJsq_lt2.ne
  let a : ℝ := 2 * Real.sqrt (1 - J ^ 2) / (2 - J ^ 2)
  have ha_lt1 : a < 1 := by
    rw [div_lt_one h2mJ]
    have hsq : (2 * Real.sqrt (1 - J ^ 2)) ^ 2 < (2 - J ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1mJ.le]; linarith [pow_pos hJ0 4]
    nlinarith
  have h1p : ∀ k : ℝ, 0 < 1 + a * Real.sin k := fun k ↦ by
    have ha_pos : 0 < a := div_pos (mul_pos (by norm_num) hsqrt_pos) h2mJ
    nlinarith [Real.neg_one_le_sin k]
  have h1m : ∀ k : ℝ, 0 < 1 - a * Real.sin k := fun k ↦ by
    have ha_pos : 0 < a := div_pos (mul_pos (by norm_num) hsqrt_pos) h2mJ
    nlinarith [Real.sin_le_one k]
  let F : ℝ → ℝ := fun k ↦
    (J ^ 2 / (2 * Real.sqrt (1 - J ^ 2))) *
      (Real.log (1 + a * Real.sin k) - Real.log (1 - a * Real.sin k))
  have hderiv : ∀ k ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F ((2 * Real.cos k) * phaseShiftDeriv J k) k := fun k _ ↦ by
    have hdp : HasDerivAt (fun x ↦ 1 + a * Real.sin x) (a * Real.cos k) k := by
      simpa using ((Real.hasDerivAt_sin k).const_mul a).const_add 1
    have hdm : HasDerivAt (fun x ↦ 1 - a * Real.sin x) (-(a * Real.cos k)) k := by
      simpa [sub_eq_add_neg] using (((Real.hasDerivAt_sin k).const_mul a).neg.const_add 1)
    refine (((HasDerivAt.log hdp (h1p k).ne').sub (HasDerivAt.log hdm (h1m k).ne')).const_mul
      (J ^ 2 / (2 * Real.sqrt (1 - J ^ 2)))).congr_deriv ?_
    have htrig := Real.cos_sq_add_sin_sq k
    have hs2 : Real.sqrt (1 - J ^ 2) ^ 2 = 1 - J ^ 2 := Real.sq_sqrt h1mJ.le
    have ha_sq : a ^ 2 = 4 * (1 - J ^ 2) / (2 - J ^ 2) ^ 2 := by
      dsimp only [a]; rw [div_pow, mul_pow, hs2]; ring
    have h1pm : (1 + a * Real.sin k) * (1 - a * Real.sin k) =
        ((2 - J ^ 2) ^ 2 * Real.cos k ^ 2 + J ^ 4 * Real.sin k ^ 2) / (2 - J ^ 2) ^ 2 := by
      rw [show (1 + a * Real.sin k) * (1 - a * Real.sin k) = 1 - a ^ 2 * Real.sin k ^ 2 by ring,
        ha_sq]; field_simp [h2mJ.ne']
      rw [show Real.cos k ^ 2 = 1 - Real.sin k ^ 2 by linarith [htrig]]; ring
    have hdiv : a * Real.cos k / (1 + a * Real.sin k) - -(a * Real.cos k) / (1 - a * Real.sin k) =
        2 * a * Real.cos k / ((1 + a * Real.sin k) * (1 - a * Real.sin k)) := by
      field_simp [(h1p k).ne', (h1m k).ne']; ring
    rw [hdiv, h1pm, phaseShiftDeriv_def]; dsimp only [a]
    field_simp [hsqrt_pos.ne', h2mJ.ne', (hden_pos k).ne']
  have hint : IntervalIntegrable (fun k ↦ (2 * Real.cos k) * phaseShiftDeriv J k)
      MeasureTheory.volume 0 (Real.pi / 2) := Continuous.intervalIntegrable
    ((Real.continuous_cos.const_mul 2).mul (continuous_phaseShiftDeriv hJ0.ne' hJsq_lt2.ne))
    0 (Real.pi / 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1p1 : 0 < 1 + a := by simpa using h1p (Real.pi / 2)
  have h1m1 : 0 < 1 - a := sub_pos.mpr ha_lt1
  let r : ℝ := 1 / J + Real.sqrt ((1 / J) ^ 2 - 1)
  have hrat : (1 + a) / (1 - a) = r ^ 4 := by
    have hs2 : Real.sqrt (1 - J ^ 2) ^ 2 = 1 - J ^ 2 := Real.sq_sqrt h1mJ.le
    have hsqrt_inv : Real.sqrt ((1 / J) ^ 2 - 1) = Real.sqrt (1 - J ^ 2) / J := by
      rw [show (1 / J) ^ 2 - 1 = (1 - J ^ 2) / J ^ 2 by field_simp [hJ0.ne'],
        Real.sqrt_div h1mJ.le, Real.sqrt_sq hJ0.le]
    have hr_eq : r = (1 + Real.sqrt (1 - J ^ 2)) / J := by dsimp only [r]; rw [hsqrt_inv]; ring
    have h1 : (1 + Real.sqrt (1 - J ^ 2)) ^ 2 = 2 - J ^ 2 + 2 * Real.sqrt (1 - J ^ 2) := by
      linear_combination hs2
    have h2 : (2 - J ^ 2 + 2 * Real.sqrt (1 - J ^ 2)) *
        (2 - J ^ 2 - 2 * Real.sqrt (1 - J ^ 2)) = J ^ 4 := by linear_combination -4 * hs2
    rw [hr_eq, div_eq_iff h1m1.ne']; dsimp only [a]; field_simp [h2mJ.ne', hJ0.ne']
    rw [← h2, ← h1]; ring
  have hFpi : F (Real.pi / 2) = (2 * J ^ 2 * Real.arcosh (1 / J)) / Real.sqrt (1 - J ^ 2) := by
    dsimp only [F]
    rw [Real.sin_pi_div_two, mul_one, ← Real.log_div h1p1.ne' h1m1.ne', hrat, Real.log_pow,
      ← Real.arcosh_def (1 / J)]
    push_cast; field_simp [hsqrt_pos.ne']; ring
  rw [show F 0 = 0 by simp [F], sub_zero, hFpi]; field_simp [Real.pi_ne_zero, hsqrt_pos.ne']

/-- Continuum phase-shift integral (Eq. (6)) at $J = 1$:
$\frac{1}{\pi} \int_0^{\pi/2} 2 \cos(k)\, \delta_1'(k)\, dk = \frac{2}{\pi}$. -/
theorem integral_two_mul_cos_mul_phaseShiftDeriv_one :
    (1 / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2), (2 * Real.cos k) * phaseShiftDeriv 1 k =
      2 / Real.pi := by
  have hps : ∀ k : ℝ, phaseShiftDeriv 1 k = 1 := fun k ↦ by
    have hden : (2 - (1 : ℝ) ^ 2) ^ 2 * Real.cos k ^ 2 + (1 : ℝ) ^ 4 * Real.sin k ^ 2 = 1 := by
      linear_combination Real.cos_sq_add_sin_sq k
    rw [phaseShiftDeriv_def, hden, div_one]; norm_num
  simp_rw [hps, mul_one]
  have hderiv : ∀ k ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun x ↦ 2 * Real.sin x) (2 * Real.cos k) k := fun k _ ↦
    (Real.hasDerivAt_sin k).const_mul 2
  have hint : IntervalIntegrable (fun k ↦ 2 * Real.cos k) MeasureTheory.volume 0 (Real.pi / 2) :=
    Continuous.intervalIntegrable (Real.continuous_cos.const_mul 2) 0 (Real.pi / 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.sin_pi_div_two,
    Real.sin_zero]; ring

/-- Continuum phase-shift integral (Eq. (6)) for $J > \sqrt{2}$:
$\frac{1}{\pi} \int_0^{\pi/2} 2 \cos(k)\, \delta_J'(k)\, dk
= \frac{2 J^2 \arccos(1 / J)}{\pi \sqrt{J^2 - 1}} - \frac{J^2}{\sqrt{J^2 - 1}}$. -/
theorem integral_two_mul_cos_mul_phaseShiftDeriv_gt_sqrt_two {J : ℝ} (hJ : Real.sqrt 2 < J) :
    (1 / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2), (2 * Real.cos k) * phaseShiftDeriv J k =
      2 * J ^ 2 * Real.arccos (1 / J) / (Real.pi * Real.sqrt (J ^ 2 - 1)) -
        J ^ 2 / Real.sqrt (J ^ 2 - 1) := by
  have hJ0 : 0 < J := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hJ
  have hJsq_gt2 : 2 < J ^ 2 := two_lt_sq_of_sqrt_lt hJ
  have h2mJ : 2 - J ^ 2 ≠ 0 := by linarith
  have hJm1 : 0 < J ^ 2 - 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (J ^ 2 - 1) := Real.sqrt_pos.mpr hJm1
  have hden_pos := phaseShiftDeriv_den_pos hJ0.ne' hJsq_gt2.ne'
  let c : ℝ := 2 * Real.sqrt (J ^ 2 - 1) / (2 - J ^ 2)
  let F : ℝ → ℝ := fun k ↦ (J ^ 2 / Real.sqrt (J ^ 2 - 1)) * Real.arctan (c * Real.sin k)
  have hderiv : ∀ k ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F ((2 * Real.cos k) * phaseShiftDeriv J k) k := fun k _ ↦ by
    refine (((Real.hasDerivAt_arctan' _).comp k
      ((Real.hasDerivAt_sin k).const_mul c)).const_mul
        (J ^ 2 / Real.sqrt (J ^ 2 - 1))).congr_deriv ?_
    have hden1 : 1 + (c * Real.sin k) ^ 2 ≠ 0 := by positivity
    have htrig := Real.cos_sq_add_sin_sq k
    rw [phaseShiftDeriv_def]; dsimp only [c]
    field_simp [hsqrt_pos.ne', h2mJ, hden1, (hden_pos k).ne']
    rw [Real.sq_sqrt hJm1.le]; linear_combination ((2 - J ^ 2) ^ 2 * Real.cos k) * htrig
  have hint : IntervalIntegrable (fun k ↦ (2 * Real.cos k) * phaseShiftDeriv J k)
      MeasureTheory.volume 0 (Real.pi / 2) := Continuous.intervalIntegrable
    ((Real.continuous_cos.const_mul 2).mul (continuous_phaseShiftDeriv hJ0.ne' hJsq_gt2.ne'))
    0 (Real.pi / 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hFpi : F (Real.pi / 2) =
      (J ^ 2 / Real.sqrt (J ^ 2 - 1)) * (2 * Real.arccos (1 / J) - Real.pi) := by
    dsimp only [F]; rw [Real.sin_pi_div_two, mul_one]; congr 1
    let θ : ℝ := Real.arccos (1 / J)
    have hJ1 : 1 < J := by nlinarith
    have hinv_gt : -1 < 1 / J := by linarith [div_pos zero_lt_one hJ0]
    have hinv_lt : 1 / J < 1 := (div_lt_one hJ0).mpr hJ1
    have hcosθ : Real.cos θ = 1 / J := Real.cos_arccos hinv_gt.le hinv_lt.le
    have hcos2 : Real.cos (2 * θ) = (2 - J ^ 2) / J ^ 2 := by
      rw [Real.cos_two_mul, hcosθ]; field_simp [hJ0.ne']
    have hsin2 : Real.sin (2 * θ) = 2 * Real.sqrt (J ^ 2 - 1) / J ^ 2 := by
      rw [Real.sin_two_mul, Real.sin_arccos (1 / J), hcosθ,
        show 1 - (1 / J) ^ 2 = (J ^ 2 - 1) / J ^ 2 by field_simp [hJ0.ne'],
        Real.sqrt_div hJm1.le, Real.sqrt_sq hJ0.le]; ring
    have hθ_lt : θ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (div_pos zero_lt_one hJ0)
    have h2θ_gt : Real.pi / 2 < 2 * θ := by
      by_contra hle; push Not at hle
      have hcos_ge := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.arccos_pos.mpr hinv_lt, Real.pi_pos], hle⟩
      rw [hcos2] at hcos_ge
      linarith [div_neg_of_neg_of_pos (by linarith : 2 - J ^ 2 < 0) (sq_pos_of_pos hJ0)]
    have htan : Real.tan (2 * θ - Real.pi) = c := by
      rw [Real.tan_sub_pi, Real.tan_eq_sin_div_cos, hsin2, hcos2]; dsimp only [c]
      field_simp [hJ0.ne', h2mJ]
    rw [← htan, Real.arctan_tan (by linarith) (by linarith)]
  rw [show F 0 = 0 by simp [F], sub_zero, hFpi]; field_simp [Real.pi_ne_zero, hsqrt_pos.ne']

/-- Integration by parts for $J \ne 0$, $J^2 \ne 2$:
$\int_0^{\pi/2} 2 \sin(k)\, \delta_J(k)\, dk = \int_0^{\pi/2} 2 \cos(k)\, \delta_J'(k)\, dk$. -/
theorem integral_two_mul_sin_mul_phaseShift_eq {J : ℝ} (hJ0 : J ≠ 0) (hJ2 : J ^ 2 ≠ 2) :
    ∫ k in (0 : ℝ)..(Real.pi / 2), (2 * Real.sin k) * phaseShift J k =
      ∫ k in (0 : ℝ)..(Real.pi / 2), (2 * Real.cos k) * phaseShiftDeriv J k := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity [Real.pi_pos]
  have hu : ContinuousOn (fun k ↦ 2 * Real.cos k) (Set.uIcc 0 (Real.pi / 2)) := by fun_prop
  have hv : ContinuousOn (phaseShift J) (Set.uIcc 0 (Real.pi / 2)) := by
    rw [Set.uIcc_of_le hpi2]; exact continuousOn_phaseShift hJ2
  have huu' : ∀ k ∈ Set.Ioo (min 0 (Real.pi / 2)) (max 0 (Real.pi / 2)),
      HasDerivAt (fun x ↦ 2 * Real.cos x) (-(2 * Real.sin k)) k := fun k _ ↦
    ((Real.hasDerivAt_cos k).const_mul 2).congr_deriv (by ring)
  have hvv' : ∀ k ∈ Set.Ioo (min 0 (Real.pi / 2)) (max 0 (Real.pi / 2)),
      HasDerivAt (phaseShift J) (phaseShiftDeriv J k) k := fun k hk ↦ by
    rw [min_eq_left hpi2, max_eq_right hpi2] at hk
    exact hasDerivAt_phaseShift hJ0 hk.1 (hk.2.trans (by linarith [Real.pi_pos]))
  have hu' : IntervalIntegrable (fun k ↦ -(2 * Real.sin k)) MeasureTheory.volume 0
      (Real.pi / 2) := Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2)
  have hv' : IntervalIntegrable (phaseShiftDeriv J) MeasureTheory.volume 0 (Real.pi / 2) :=
    Continuous.intervalIntegrable (continuous_phaseShiftDeriv hJ0 hJ2) 0 (Real.pi / 2)
  have hibp :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu hv huu' hvv' hu' hv'
  rw [Real.cos_pi_div_two, Real.cos_zero, phaseShift_zero] at hibp
  simp only [mul_zero, zero_mul, sub_zero, neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add,
    zero_add] at hibp
  exact hibp.symm

/-- Critical phase-shift integral at $J = \sqrt{2}$:
$\frac{1}{\pi} \int_0^{\pi/2} 2 \sin(k)\, \delta_{\sqrt{2}}(k)\, dk = 1$. -/
theorem integral_two_mul_sin_mul_phaseShift_sqrt_two :
    (1 / Real.pi) *
      ∫ k in (0 : ℝ)..(Real.pi / 2), (2 * Real.sin k) * phaseShift (Real.sqrt 2) k = 1 := by
  have hJ0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hfun : (fun k : ℝ ↦ (2 * Real.sin k) * phaseShift (Real.sqrt 2) k) =
      fun k ↦ Real.pi * Real.sin k := by
    ext k; by_cases hk : k = 0
    · simp [hk]
    · simp [phaseShift_def, hJ0, hsq, hk]; ring
  have hsin : ∫ k in (0 : ℝ)..(Real.pi / 2), Real.sin k = 1 := by
    have hderiv : ∀ k ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun x ↦ -Real.cos x) (Real.sin k) k := fun k _ ↦
      (Real.hasDerivAt_cos k).neg.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable Real.continuous_sin 0 (Real.pi / 2)),
      Real.cos_pi_div_two, Real.cos_zero]; norm_num
  rw [hfun, intervalIntegral.integral_const_mul, hsin, mul_one,
    one_div_mul_cancel Real.pi_ne_zero]

/-- Unified link between `groundStateImpurityEnergy J`, the continuum phase-shift derivative
integral, and the thermodynamic bound mode for all $J > 0$ with $J \ne \sqrt{2}$. -/
theorem groundStateImpurityEnergy_eq_integral_or_boundMode {J : ℝ} (hJ0 : 0 < J)
    (hJ2 : J ≠ Real.sqrt 2) :
    groundStateImpurityEnergy J =
      -((1 / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2), (2 * Real.cos k) * phaseShiftDeriv J k) -
        if Real.sqrt 2 < J then 2 * Real.cosh ((1 / 2) * Real.log (J ^ 2 - 1)) else 0 := by
  have h1s : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rcases lt_trichotomy J 1 with hJ1 | rfl | hJ1
  · rw [groundStateImpurityEnergy_of_lt_one hJ0 hJ1,
      integral_two_mul_cos_mul_phaseShiftDeriv_lt_one hJ0 hJ1,
      ite_eq_right_iff.mpr fun h ↦ by linarith, sub_zero]
  · rw [groundStateImpurityEnergy_one, integral_two_mul_cos_mul_phaseShiftDeriv_one,
      ite_eq_right_iff.mpr fun h ↦ by linarith, sub_zero]
  · rcases lt_or_gt_of_ne hJ2 with hlt | hgt
    · rw [groundStateImpurityEnergy_of_one_lt hJ1,
        integral_two_mul_cos_mul_phaseShiftDeriv hJ1 hlt,
        ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h.le), sub_zero]
    · rw [groundStateImpurityEnergy_of_one_lt hJ1,
        integral_two_mul_cos_mul_phaseShiftDeriv_gt_sqrt_two hgt,
        ite_eq_left_iff.mpr fun h ↦ absurd hgt h, two_mul_cosh_half_log_eq hgt]; ring

/-- Unified link between `groundStateImpurityEnergy J` and the continuum $\sin(k)\,\delta_J(k)$
integral across all $J > 0$, including $J = \sqrt{2}$. -/
theorem groundStateImpurityEnergy_eq_sin_integral {J : ℝ} (hJ0 : 0 < J) :
    groundStateImpurityEnergy J =
      -((1 / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2), (2 * Real.sin k) * phaseShift J k) -
        if Real.sqrt 2 < J then 2 * Real.cosh ((1 / 2) * Real.log (J ^ 2 - 1)) else 0 := by
  by_cases hJ2 : J = Real.sqrt 2
  · subst hJ2
    rw [groundStateImpurityEnergy_at_sqrt_two, integral_two_mul_sin_mul_phaseShift_sqrt_two,
      ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _), sub_zero]
  · have hsq : J ^ 2 ≠ 2 := fun heq ↦ hJ2 (by rw [← Real.sqrt_sq hJ0.le, heq])
    rw [integral_two_mul_sin_mul_phaseShift_eq hJ0.ne' hsq]
    exact groundStateImpurityEnergy_eq_integral_or_boundMode hJ0 hJ2

/-! ### 3. Riemann-Sum Shift Lemma and All-Regime $E_0$ Convergence -/

/-- Riemann-sum convergence on the uncoupled grid $k_{j,1} = \pi j / (2M + 1)$ for any function
$g$ continuous on $[0, \pi / 2]$ and cutoff $m(M) \in \{M - 1, M\}$. -/
theorem tendsto_riemannSum_uncoupledMomentum {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 (Real.pi / 2))) {m : ℕ → ℕ}
    (hm_ge : ∀ᶠ M in Filter.atTop, M - 1 ≤ m M)
    (hm_le : ∀ᶠ M in Filter.atTop, m M ≤ M) :
    Filter.Tendsto
      (fun M : ℕ ↦ (1 / (2 * (M : ℝ) + 1)) *
        ∑ j ∈ Finset.Icc 1 (m M), g (uncoupledMomentum (2 * M) j))
      Filter.atTop (nhds ((1 / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2), g k)) := by
  let h : ℕ → ℝ := fun M ↦ Real.pi / (2 * (M : ℝ) + 1)
  have hh_pos : ∀ M : ℕ, 0 < h M := fun M ↦ div_pos Real.pi_pos (by positivity)
  have hh_tendsto : Filter.Tendsto h Filter.atTop (nhds 0) :=
    tendsto_const_div_two_mul_add_one Real.pi
  have hpi_riemann : Filter.Tendsto
      (fun M : ℕ ↦ h M * ∑ j ∈ Finset.Icc 1 (m M), g (uncoupledMomentum (2 * M) j))
      Filter.atTop (nhds (∫ k in (0 : ℝ)..(Real.pi / 2), g k)) := by
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (by positivity [Real.pi_pos])) (continuous_abs.comp_continuousOn hg)
    let B : ℝ := max |g x₀| 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hB_bound : ∀ x ∈ Set.Icc 0 (Real.pi / 2), |g x| ≤ B := fun x hx ↦
      (hx₀ hx).trans (le_max_left _ _)
    have huc := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hg)
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * Real.pi)) (div_pos hε (by positivity [Real.pi_pos]))
    have h_ev : ∀ᶠ M : ℕ in Filter.atTop,
        h M < δ ∧ 2 * B * h M < ε / 2 ∧ M - 1 ≤ m M ∧ m M ≤ M :=
      (hh_tendsto.eventually (gt_mem_nhds hδ_pos)).and
        (((hh_tendsto.const_mul (2 * B)).eventually
          (gt_mem_nhds (by linarith : 2 * B * 0 < ε / 2))).and (hm_ge.and hm_le))
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp h_ev
    refine ⟨M₀, fun M hM ↦ ?_⟩
    obtain ⟨hhδ, hhB, hm1, hm2⟩ := hM₀ M hM
    let b : ℝ := (m M : ℝ) * h M
    have hM_le : (M : ℝ) * h M ≤ Real.pi / 2 := by
      dsimp only [h]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    have hpt : ∀ r ≤ M, (r : ℝ) * h M ∈ Set.Icc 0 (Real.pi / 2) := fun r hr ↦
      ⟨mul_nonneg (Nat.cast_nonneg _) (hh_pos M).le,
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (hh_pos M).le).trans hM_le⟩
    have hb_mem := hpt (m M) hm2
    have hsub_b : Real.pi / 2 - b ≤ 2 * h M := by
      have hm_diff : (M : ℝ) - m M ≤ 1 := by
        have : (M : ℝ) ≤ (m M : ℝ) + 1 := by exact_mod_cast (by omega : M ≤ m M + 1)
        linarith
      have hM_diff : Real.pi / 2 - (M : ℝ) * h M = h M / 2 := by
        dsimp only [h]; field_simp [(by positivity : (2 * (M : ℝ) + 1) ≠ 0)]; ring
      rw [show Real.pi / 2 - b = h M / 2 + ((M : ℝ) - m M) * h M by
        dsimp only [b]; rw [← hM_diff]; ring]
      nlinarith [hh_pos M]
    have hint_sub : ∀ {x y : ℝ}, x ∈ Set.Icc 0 (Real.pi / 2) → y ∈ Set.Icc 0 (Real.pi / 2) →
        IntervalIntegrable g MeasureTheory.volume x y := fun hx hy ↦
      (hg.mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable
    have hsplit : ∫ k in (0 : ℝ)..(Real.pi / 2), g k =
        (∫ k in (0 : ℝ)..b, g k) + ∫ k in b..(Real.pi / 2), g k :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_sub ⟨le_rfl, by positivity [Real.pi_pos]⟩ hb_mem)
        (hint_sub hb_mem ⟨by positivity [Real.pi_pos], le_rfl⟩)).symm
    have hsum_int : ∫ k in (0 : ℝ)..b, g k =
        ∑ k ∈ Finset.range (m M), ∫ x in ((k : ℝ) * h M)..(((k + 1 : ℕ) : ℝ) * h M), g x := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
        (f := g) (a := fun k : ℕ ↦ (k : ℝ) * h M) (n := m M) fun k hk ↦
        hint_sub (hpt k (by omega)) (hpt (k + 1) (by omega))
      simpa [b] using h.symm
    have hum : ∀ j : ℕ, uncoupledMomentum (2 * M) j = (j : ℝ) * h M := fun j ↦ by
      rw [uncoupledMomentum_def]; dsimp only [h]; push_cast; ring
    have hsum_pts : h M * ∑ j ∈ Finset.Icc 1 (m M), g (uncoupledMomentum (2 * M) j) =
        ∑ k ∈ Finset.range (m M),
          ∫ _x in ((k : ℝ) * h M)..(((k + 1 : ℕ) : ℝ) * h M), g (((k + 1 : ℕ) : ℝ) * h M) := by
      rw [sum_Icc_one_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const, hum (k + 1), smul_eq_mul]; push_cast; ring
    have hmain_err : |h M * ∑ j ∈ Finset.Icc 1 (m M), g (uncoupledMomentum (2 * M) j) -
        ∫ k in (0 : ℝ)..b, g k| ≤ ε / 4 := by
      rw [hsum_pts, hsum_int, ← Finset.sum_sub_distrib]
      have hterm : ∀ k ∈ Finset.range (m M),
          |(∫ _x in ((k : ℝ) * h M)..(((k + 1 : ℕ) : ℝ) * h M), g (((k + 1 : ℕ) : ℝ) * h M)) -
            (∫ x in ((k : ℝ) * h M)..(((k + 1 : ℕ) : ℝ) * h M), g x)| ≤
            (ε / (2 * Real.pi)) * h M := fun k hk ↦ by
        have hk_mem := Finset.mem_range.mp hk
        rw [← intervalIntegral.integral_sub intervalIntegrable_const
          (hint_sub (hpt k (by omega)) (hpt (k + 1) (by omega)))]
        have hlen : |(((k + 1 : ℕ) : ℝ) * h M) - (k : ℝ) * h M| = h M := by
          push_cast; rw [show ((k : ℝ) + 1) * h M - (k : ℝ) * h M = h M by ring,
            abs_of_pos (hh_pos M)]
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_).trans_eq
          (by rw [hlen])
        rw [Set.uIoc_of_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : k ≤ k + 1))
          (hh_pos M).le)] at hx
        have hx_mem : x ∈ Set.Icc 0 (Real.pi / 2) :=
          ⟨le_trans (hpt k (by omega)).1 hx.1.le, hx.2.trans (hpt (k + 1) (by omega)).2⟩
        have hdist : dist (((k + 1 : ℕ) : ℝ) * h M) x < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.2])]
          have : (((k + 1 : ℕ) : ℝ) * h M) - (k : ℝ) * h M = h M := by push_cast; ring
          linarith [hx.1]
        exact (hδ _ (hpt (k + 1) (by omega)) _ hx_mem hdist).le
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        show (m M : ℝ) * (ε / (2 * Real.pi) * h M) = ε / (2 * Real.pi) * b by
          dsimp only [b]; ring]
      calc ε / (2 * Real.pi) * b ≤ ε / (2 * Real.pi) * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left hb_mem.2 (by positivity [Real.pi_pos])
        _ = ε / 4 := by field_simp [Real.pi_ne_zero]; ring
    have htail_err : |∫ k in b..(Real.pi / 2), g k| < ε / 2 := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) fun x hx ↦ ?_).trans_lt
        ?_
      · rw [Set.uIoc_of_le hb_mem.2] at hx; rw [Real.norm_eq_abs]
        exact hB_bound x ⟨hb_mem.1.trans hx.1.le, hx.2⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr hb_mem.2)]
        exact (mul_le_mul_of_nonneg_left hsub_b hB_pos.le).trans_lt (by linarith)
    rw [Real.dist_eq, hsplit,
      show h M * ∑ j ∈ Finset.Icc 1 (m M), g (uncoupledMomentum (2 * M) j) -
          ((∫ k in (0 : ℝ)..b, g k) + ∫ k in b..(Real.pi / 2), g k) =
        (h M * ∑ j ∈ Finset.Icc 1 (m M), g (uncoupledMomentum (2 * M) j) -
          ∫ k in (0 : ℝ)..b, g k) - ∫ k in b..(Real.pi / 2), g k by ring]
    linarith [abs_sub (h M * ∑ j ∈ Finset.Icc 1 (m M), g (uncoupledMomentum (2 * M) j) -
      ∫ k in (0 : ℝ)..b, g k) (∫ k in b..(Real.pi / 2), g k)]
  refine (hpi_riemann.const_mul (1 / Real.pi)).congr fun M ↦ ?_
  dsimp only [h]; field_simp [Real.pi_ne_zero, (by positivity : 2 * (M : ℝ) + 1 ≠ 0)]

/-- Riemann-sum shift lemma: for $J \ne 0$, $J^2 \ne 2$, any cutoff $m(M) \in \{M - 1, M\}$, and
quantized momenta $k_{j,2}(M) \in (0, \pi / 2)$ solving $(2M + 1) k_{j,2} + \delta_J(k_{j,2}) =
\pi j$, the cosine-shift sum $\sum_{j=1}^{m(M)} (2 \cos k_{j,2} - 2 \cos k_{j,1})$ converges to
$\frac{1}{\pi} \int_0^{\pi/2} 2 \cos(k)\, \delta_J'(k)\, dk$. -/
theorem tendsto_sum_two_mul_cos_sub {J : ℝ} (hJ0 : J ≠ 0) (hJ2 : J ^ 2 ≠ 2) {m : ℕ → ℕ}
    (hm_ge : ∀ᶠ M in Filter.atTop, M - 1 ≤ m M)
    (hm_le : ∀ᶠ M in Filter.atTop, m M ≤ M) {k₂ : ℕ → ℕ → ℝ}
    (hk_mem : ∀ᶠ M in Filter.atTop, ∀ j ∈ Finset.Icc 1 (m M), k₂ M j ∈ Set.Ioo 0 (Real.pi / 2))
    (hk_eq : ∀ᶠ M in Filter.atTop, ∀ j ∈ Finset.Icc 1 (m M),
      ((2 * (M : ℝ) + 1) * k₂ M j + phaseShift J (k₂ M j) = Real.pi * (j : ℝ))) :
    Filter.Tendsto
      (fun M : ℕ ↦ ∑ j ∈ Finset.Icc 1 (m M),
        (2 * Real.cos (k₂ M j) - 2 * Real.cos (uncoupledMomentum (2 * M) j)))
      Filter.atTop
      (nhds ((1 / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2),
        (2 * Real.cos k) * phaseShiftDeriv J k)) := by
  let g : ℝ → ℝ := fun k ↦ 2 * Real.sin k * phaseShift J k
  have hg_cont : ContinuousOn g (Set.Icc 0 (Real.pi / 2)) :=
    (Continuous.continuousOn (by fun_prop)).mul (continuousOn_phaseShift hJ2)
  have hriemann := tendsto_riemannSum_uncoupledMomentum hg_cont hm_ge hm_le
  rw [integral_two_mul_sin_mul_phaseShift_eq hJ0 hJ2] at hriemann
  have hdiff_zero : Filter.Tendsto
      (fun M : ℕ ↦ (∑ j ∈ Finset.Icc 1 (m M),
          (2 * Real.cos (k₂ M j) - 2 * Real.cos (uncoupledMomentum (2 * M) j))) -
        (1 / (2 * (M : ℝ) + 1)) *
          ∑ j ∈ Finset.Icc 1 (m M), g (uncoupledMomentum (2 * M) j))
      Filter.atTop (nhds 0) := by
    have hps_uc := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_phaseShift hJ2))
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hps_uc (ε / 4) (by linarith)
    have h_ev : ∀ᶠ M : ℕ in Filter.atTop,
        (Real.pi / 2) / (2 * (M : ℝ) + 1) < δ ∧
        (Real.pi ^ 2 / 2) / (2 * (M : ℝ) + 1) < ε / 2 ∧
        m M ≤ M ∧
        (∀ j ∈ Finset.Icc 1 (m M), k₂ M j ∈ Set.Ioo 0 (Real.pi / 2)) ∧
        (∀ j ∈ Finset.Icc 1 (m M),
          (2 * (M : ℝ) + 1) * k₂ M j + phaseShift J (k₂ M j) = Real.pi * (j : ℝ)) :=
      ((tendsto_const_div_two_mul_add_one (Real.pi / 2)).eventually (gt_mem_nhds hδ_pos)).and
        (((tendsto_const_div_two_mul_add_one (Real.pi ^ 2 / 2)).eventually
          (gt_mem_nhds (half_pos hε))).and (hm_le.and (hk_mem.and hk_eq)))
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp h_ev
    refine ⟨M₀, fun M hM ↦ ?_⟩
    obtain ⟨hstep_lt, hquad_lt, hmM, hk_m, hk_e⟩ := hM₀ M hM
    have hden_pos : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
    rw [Real.dist_eq, sub_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
    let errM : ℝ :=
      2 * ((Real.pi / 2) / (2 * (M : ℝ) + 1)) ^ 2 + (2 / (2 * (M : ℝ) + 1)) * (ε / 4)
    have hterm_err : ∀ j ∈ Finset.Icc 1 (m M),
        |(2 * Real.cos (k₂ M j) - 2 * Real.cos (uncoupledMomentum (2 * M) j)) -
          (1 / (2 * (M : ℝ) + 1)) * g (uncoupledMomentum (2 * M) j)| ≤ errM := fun j hj ↦ by
      let k₁ := uncoupledMomentum (2 * M) j
      let k := k₂ M j
      have hj_pos : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_le : j ≤ m M := (Finset.mem_Icc.mp hj).2
      have hk1_mem : k₁ ∈ Set.Icc 0 (Real.pi / 2) :=
        ⟨(uncoupledMomentum_pos (by omega)).le,
          (uncoupledMomentum_lt_pi_div_two (by omega : 2 * j ≤ 2 * M)).le⟩
      have hk2_mem : k ∈ Set.Icc 0 (Real.pi / 2) := ⟨(hk_m j hj).1.le, (hk_m j hj).2.le⟩
      have hdiff_k : k - k₁ = -(phaseShift J k) / (2 * (M : ℝ) + 1) := by
        dsimp only [k₁]; rw [uncoupledMomentum_def]; push_cast
        have := hk_e j hj; field_simp [hden_pos.ne']; linarith
      have hstep_le : |k - k₁| ≤ (Real.pi / 2) / (2 * (M : ℝ) + 1) := by
        rw [hdiff_k, abs_div, abs_neg, abs_of_pos hden_pos]
        exact div_le_div_of_nonneg_right (abs_phaseShift_le_pi_div_two J (hk_m j hj)) hden_pos.le
      have hmvt : |(2 * Real.cos k - 2 * Real.cos k₁) - (-2 * Real.sin k₁) * (k - k₁)| ≤
          2 * ((Real.pi / 2) / (2 * (M : ℝ) + 1)) ^ 2 :=
        (abs_two_mul_cos_sub_linear_le k₁ k).trans
          (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [abs_nonneg (k - k₁)]) hstep_le)
            (by norm_num))
      have hps_err : |phaseShift J k - phaseShift J k₁| ≤ ε / 4 :=
        (hδ k hk2_mem k₁ hk1_mem (lt_of_le_of_lt hstep_le hstep_lt)).le
      have hsplit_eq : (2 * Real.cos k - 2 * Real.cos k₁) - (1 / (2 * (M : ℝ) + 1)) * g k₁ =
          ((2 * Real.cos k - 2 * Real.cos k₁) - (-2 * Real.sin k₁) * (k - k₁)) +
            (2 * Real.sin k₁ / (2 * (M : ℝ) + 1)) * (phaseShift J k - phaseShift J k₁) := by
        dsimp only [g]; rw [hdiff_k]; field_simp [hden_pos.ne']; ring
      rw [show (2 * Real.cos (k₂ M j) - 2 * Real.cos (uncoupledMomentum (2 * M) j)) -
          1 / (2 * (M : ℝ) + 1) * g (uncoupledMomentum (2 * M) j) =
          (2 * Real.cos k - 2 * Real.cos k₁) - (1 / (2 * (M : ℝ) + 1)) * g k₁ from rfl,
        hsplit_eq]
      refine (abs_add_le _ _).trans (add_le_add hmvt ?_)
      rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num), abs_of_pos hden_pos]
      have hsin1 : |Real.sin k₁| ≤ 1 := Real.abs_sin_le_one k₁
      exact (mul_le_mul (div_le_div_of_nonneg_right (by linarith) hden_pos.le)
        hps_err (abs_nonneg _) (by positivity)).trans_eq rfl
    have hcard : ((Finset.Icc 1 (m M)).card : ℝ) ≤ (M : ℝ) := by
      have : (Finset.Icc 1 (m M)).card ≤ M := by simp only [Nat.card_Icc]; omega
      exact_mod_cast this
    have hM_div : (M : ℝ) / (2 * (M : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    calc ∑ j ∈ Finset.Icc 1 (m M),
          |(2 * Real.cos (k₂ M j) - 2 * Real.cos (uncoupledMomentum (2 * M) j)) -
            1 / (2 * (M : ℝ) + 1) * g (uncoupledMomentum (2 * M) j)|
      _ ≤ ∑ _j ∈ Finset.Icc 1 (m M), errM := Finset.sum_le_sum hterm_err
      _ = ((Finset.Icc 1 (m M)).card : ℝ) * errM := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * errM := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((M : ℝ) / (2 * (M : ℝ) + 1)) * ((Real.pi ^ 2 / 2) / (2 * (M : ℝ) + 1) + ε / 2) := by
          dsimp only [errM]; ring
      _ ≤ (1 / 2) * (ε / 2 + ε / 2) := by gcongr
      _ < ε := by linarith
  simpa using hdiff_zero.add hriemann

/-- Exact finite-$M$ critical cosine sum at $J = \sqrt{2}$:
$\sum_{j=1}^M \cos(\pi (j - 1 / 2) / (2M + 1)) = \frac{\cos(\pi / (2(2M + 1)))}{2 \sin(\pi /
(2(2M + 1)))}$. -/
theorem criticalSum_cos_eq (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, Real.cos (criticalMomentum (2 * M) j) =
      (1 / 2) * (Real.cos (Real.pi / (2 * (2 * (M : ℝ) + 1))) /
        Real.sin (Real.pi / (2 * (2 * (M : ℝ) + 1)))) := by
  let θ : ℝ := Real.pi / (2 * (M : ℝ) + 1)
  have htele : ∀ m : ℕ, (2 * Real.sin (θ / 2)) *
        (∑ j ∈ Finset.Icc 1 m, Real.cos (criticalMomentum (2 * M) j)) =
        Real.sin ((m : ℝ) * θ) := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), mul_add, ih, criticalMomentum_def]
      have harg : Real.pi * (((k + 1 : ℕ) : ℝ) - 1 / 2) / (((2 * M : ℕ) : ℝ) + 1) =
          ((k : ℝ) + 1 / 2) * θ := by dsimp only [θ]; push_cast; ring
      have htrig : 2 * Real.sin (θ / 2) * Real.cos (((k : ℝ) + 1 / 2) * θ) =
          Real.sin (((k + 1 : ℕ) : ℝ) * θ) - Real.sin ((k : ℝ) * θ) := by
        rw [show ((k + 1 : ℕ) : ℝ) * θ = ((k : ℝ) + 1 / 2) * θ + θ / 2 by push_cast; ring,
          show (k : ℝ) * θ = ((k : ℝ) + 1 / 2) * θ - θ / 2 by ring,
          Real.sin_add, Real.sin_sub]; ring
      rw [harg, htrig]; ring
  have hM := htele M
  have hden : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
  rw [show (M : ℝ) * θ = Real.pi / 2 - θ / 2 by dsimp only [θ]; field_simp [hden]; ring,
    Real.sin_pi_div_two_sub] at hM
  have hu_pos : 0 < θ / 2 := by dsimp only [θ]; positivity [Real.pi_pos]
  have hu_lt : θ / 2 < Real.pi := by
    dsimp only [θ]; rw [div_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin (θ / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hu_pos hu_lt).ne'
  have hθ2 : θ / 2 = Real.pi / (2 * (2 * (M : ℝ) + 1)) := by
    dsimp only [θ]; rw [div_div, mul_comm (2 * (M : ℝ) + 1) 2]
  rw [hθ2] at hM hsin_ne; field_simp [hsin_ne]; linarith

/-- Ground-state energy convergence in the subcritical Kondo regime $0 < J < \sqrt{2}$. -/
theorem tendsto_discreteGroundStateEnergy_subcritical {J : ℝ} (hJ0 : 0 < J)
    (hJ2 : J < Real.sqrt 2) :
    Filter.Tendsto
      (fun M : ℕ ↦ discreteGroundStateEnergy J M - analyticGroundStateEnergy J (2 * M))
      Filter.atTop (nhds 0) := by
  have hJsq : J ^ 2 ≠ 2 := (sq_lt_two_of_lt_sqrt' hJ0.le hJ2).ne
  have hnot_gt : ¬ Real.sqrt 2 < J := not_lt.mpr hJ2.le
  have hshift := tendsto_sum_two_mul_cos_sub hJ0.ne' hJsq (m := fun M ↦ M)
    (Filter.Eventually.of_forall fun _ ↦ Nat.sub_le _ _)
    (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    (k₂ := fun M j ↦ quantizedMomentum J (2 * M) j)
    (Filter.Eventually.of_forall fun M j hj ↦ (quantizedMomentum_spec hJ0 hJ2 (N := 2 * M)
      (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega)).1)
    (Filter.Eventually.of_forall fun M j hj ↦ by
      have heq := (quantizedMomentum_spec hJ0 hJ2 (N := 2 * M) (Finset.mem_Icc.mp hj).1
        (by have := (Finset.mem_Icc.mp hj).2; omega)).2
      push_cast at heq ⊢; exact heq)
  have hlim : Filter.Tendsto
      (fun M : ℕ ↦ -(∑ j ∈ Finset.Icc 1 M,
        (2 * Real.cos (quantizedMomentum J (2 * M) j) -
          2 * Real.cos (uncoupledMomentum (2 * M) j))) - groundStateImpurityEnergy J)
      Filter.atTop (nhds 0) := by
    have heq : groundStateImpurityEnergy J = -((1 / Real.pi) *
        ∫ k in (0 : ℝ)..(Real.pi / 2), (2 * Real.cos k) * phaseShiftDeriv J k) := by
      simpa [hnot_gt] using groundStateImpurityEnergy_eq_integral_or_boundMode hJ0 hJ2.ne
    have hadd := hshift.neg.add_const
      ((1 / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2), (2 * Real.cos k) * phaseShiftDeriv J k)
    rw [neg_add_cancel] at hadd; simp_rw [heq, sub_neg_eq_add]; exact hadd
  have hsum := bulkSum_cos_asymptotic.add hlim
  rw [add_zero] at hsum
  refine hsum.congr fun M ↦ ?_
  rw [discreteGroundStateEnergy_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hJ0, hJ2⟩ h,
    analyticGroundStateEnergy_def, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp_rw [uncoupledMomentum_def]; push_cast; ring

/-- Ground-state energy convergence at the critical point $J = \sqrt{2}$. -/
theorem tendsto_discreteGroundStateEnergy_critical :
    Filter.Tendsto
      (fun M : ℕ ↦
        discreteGroundStateEnergy (Real.sqrt 2) M -
          analyticGroundStateEnergy (Real.sqrt 2) (2 * M))
      Filter.atTop (nhds 0) := by
  let u : ℕ → ℝ := fun M ↦ Real.pi / (2 * (2 * (M : ℝ) + 1))
  have hu_pos : ∀ M : ℕ, 0 < u M := fun M ↦ by dsimp only [u]; positivity [Real.pi_pos]
  have hu_le2 : ∀ M : ℕ, u M ≤ Real.pi / 2 := fun M ↦ by
    dsimp only [u]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M; nlinarith [Real.pi_pos]
  have hsin_pos : ∀ M : ℕ, 0 < Real.sin (u M) := fun M ↦ Real.sin_pos_of_pos_of_lt_pi
    (hu_pos M) (lt_of_le_of_lt (hu_le2 M) (by linarith [Real.pi_pos]))
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds 0) := by
    simpa [u] using (tendsto_const_nhds (x := Real.pi)).div_atTop
      (((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
        tendsto_const_nhds).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hbulk : Filter.Tendsto (fun M : ℕ ↦ -2 * (1 / Real.sin (u M) - 1 / u M))
      Filter.atTop (nhds 0) := by
    refine bulkSum_cos_asymptotic.congr fun M ↦ ?_
    rw [bulkSum_cos_eq]; dsimp only [u]; field_simp [Real.pi_ne_zero]; ring
  have htan_half : Filter.Tendsto (fun M : ℕ ↦ (1 - Real.cos (u M)) / Real.sin (u M))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero
      (fun M ↦ div_nonneg (sub_nonneg.mpr (Real.cos_le_one (u M))) (hsin_pos M).le)
      (fun M ↦ ?_) hu_tendsto
    have hcos_nonneg : 0 ≤ Real.cos (u M) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hu_pos M], hu_le2 M⟩
    have hsq : (1 - Real.cos (u M)) * (1 + Real.cos (u M)) = Real.sin (u M) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq (u M)]
    rw [div_le_iff₀ (hsin_pos M)]
    calc 1 - Real.cos (u M)
      _ ≤ (1 - Real.cos (u M)) * (1 + Real.cos (u M)) :=
          le_mul_of_one_le_right (sub_nonneg.mpr (Real.cos_le_one _)) (by linarith)
      _ = Real.sin (u M) * Real.sin (u M) := by rw [hsq, sq]
      _ ≤ u M * Real.sin (u M) :=
          mul_le_mul_of_nonneg_right (Real.sin_lt (hu_pos M)).le (hsin_pos M).le
  have hsum := hbulk.add htan_half
  rw [add_zero] at hsum
  refine hsum.congr fun M ↦ ?_
  rw [discreteGroundStateEnergy_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2 (lt_irrefl _),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, analyticGroundStateEnergy_def,
    groundStateImpurityEnergy_at_sqrt_two]
  simp_rw [uncoupledMomentum_def]; push_cast
  rw [bulkSum_cos_eq, criticalSum_cos_eq]
  dsimp only [u]; field_simp [Real.pi_ne_zero, (hsin_pos M).ne']; ring

/-- Ground-state energy convergence in the supercritical bound-mode regime $J > \sqrt{2}$. -/
theorem tendsto_discreteGroundStateEnergy_supercritical {J : ℝ} (hJ : Real.sqrt 2 < J) :
    Filter.Tendsto
      (fun M : ℕ ↦ discreteGroundStateEnergy J M - analyticGroundStateEnergy J (2 * M))
      Filter.atTop (nhds 0) := by
  have hJ0 : 0 < J := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hJ
  have hJ1 : 1 < J := by have : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num); linarith
  have hJsq : 2 < J ^ 2 := two_lt_sq_of_sqrt_lt hJ
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / (J ^ 2 - 2))
  have hthresh : ∀ᶠ M in Filter.atTop, 1 ≤ M ∧ 2 + 2 / ((2 * M : ℕ) : ℝ) < J ^ 2 := by
    refine Filter.eventually_atTop.mpr ⟨max M₀ 1, fun M hM ↦ ?_⟩
    have hM1 : 1 ≤ M := (le_max_right M₀ 1).trans hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have hlt : 1 / (J ^ 2 - 2) < (M : ℝ) :=
      lt_of_lt_of_le hM₀ (Nat.cast_le.mpr ((le_max_left M₀ 1).trans hM))
    rw [div_lt_iff₀ (sub_pos.mpr hJsq)] at hlt
    refine ⟨hM1, ?_⟩; push_cast; rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]; linarith
  have hshift := tendsto_sum_two_mul_cos_sub hJ0.ne' hJsq.ne' (m := fun M ↦ M - 1)
    (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    (Filter.Eventually.of_forall fun _ ↦ Nat.sub_le _ _)
    (k₂ := fun M j ↦ quantizedMomentumSupercritical J (2 * M) j)
    (hthresh.mono fun M hM j hj ↦ (quantizedMomentumSupercritical_spec (N := 2 * M) (by omega)
      hM.2 (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega)).1)
    (hthresh.mono fun M hM j hj ↦ by
      have heq := (quantizedMomentumSupercritical_spec (N := 2 * M) (by omega) hM.2
        (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega)).2
      push_cast at heq ⊢; exact heq)
  have htail : Filter.Tendsto (fun M : ℕ ↦ 2 * Real.cos (uncoupledMomentum (2 * M) M))
      Filter.atTop (nhds 0) := by
    have hum : Filter.Tendsto (fun M : ℕ ↦ uncoupledMomentum (2 * M) M)
        Filter.atTop (nhds (Real.pi / 2)) := by
      have hdiv : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) / (2 * (M : ℝ) + 1))
          Filter.atTop (nhds (1 / 2)) := by
        have hinv : Filter.Tendsto (fun M : ℕ ↦ 2 + 1 / (M : ℝ)) Filter.atTop (nhds 2) := by
          simpa using tendsto_const_nhds.add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        refine ((tendsto_const_nhds (x := (1 : ℝ))).div hinv (by norm_num)).congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with M hM
        have hMpos : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
        simp only [Pi.div_apply]; field_simp [hMpos]
      refine ((hdiv.const_mul Real.pi).congr fun M ↦ ?_).trans_eq (congrArg nhds (by ring))
      rw [uncoupledMomentum_def]; push_cast; ring
    simpa [Real.cos_pi_div_two] using ((Real.continuous_cos.tendsto _).comp hum).const_mul (2 : ℝ)
  have hbound : Filter.Tendsto (fun M : ℕ ↦ 2 * Real.cosh (boundModeDecay J (2 * M)))
      Filter.atTop (nhds (J ^ 2 / Real.sqrt (J ^ 2 - 1))) :=
    (tendsto_two_mul_cosh_boundModeDecay hJ).comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
  have hrest : Filter.Tendsto
      (fun M : ℕ ↦ -(∑ j ∈ Finset.Icc 1 (M - 1),
          (2 * Real.cos (quantizedMomentumSupercritical J (2 * M) j) -
            2 * Real.cos (uncoupledMomentum (2 * M) j))) +
        2 * Real.cos (uncoupledMomentum (2 * M) M) -
        2 * Real.cosh (boundModeDecay J (2 * M)) - groundStateImpurityEnergy J)
      Filter.atTop (nhds 0) := by
    have hlim : -((1 / Real.pi) *
          ∫ k in (0 : ℝ)..(Real.pi / 2), (2 * Real.cos k) * phaseShiftDeriv J k) + 0 -
          J ^ 2 / Real.sqrt (J ^ 2 - 1) - groundStateImpurityEnergy J = 0 := by
      rw [integral_two_mul_cos_mul_phaseShiftDeriv_gt_sqrt_two hJ,
        groundStateImpurityEnergy_of_one_lt hJ1]; ring
    exact (((hshift.neg.add htail).sub hbound).sub_const _).trans_eq (congrArg nhds hlim)
  have hsum := bulkSum_cos_asymptotic.add hrest
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hthresh] with M hM
  have hsplit : ∑ j ∈ Finset.Icc 1 M, Real.cos (Real.pi * (j : ℝ) / (2 * (M : ℝ) + 1)) =
      (∑ j ∈ Finset.Icc 1 (M - 1), Real.cos (Real.pi * (j : ℝ) / (2 * (M : ℝ) + 1))) +
        Real.cos (Real.pi * (M : ℝ) / (2 * (M : ℝ) + 1)) := by
    rw [show Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) by ext x; simp; omega,
      Finset.sum_insert (by simp; omega), add_comm]
  rw [discreteGroundStateEnergy_def, ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
    ite_eq_right_iff.mpr fun h ↦ absurd h hJ.ne',
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hM.1, hJ0, hM.2⟩ h,
    analyticGroundStateEnergy_def, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp_rw [uncoupledMomentum_def]; push_cast; rw [hsplit]; ring

/-- Complete all-regime ground-state energy thermodynamic-limit convergence (Eq. (6)):
for every $J > 0$, `discreteGroundStateEnergy J M - analyticGroundStateEnergy J (2 * M) → 0`
as $M \to \infty$. -/
theorem tendsto_discreteGroundStateEnergy {J : ℝ} (hJ0 : 0 < J) :
    Filter.Tendsto
      (fun M : ℕ ↦ discreteGroundStateEnergy J M - analyticGroundStateEnergy J (2 * M))
      Filter.atTop (nhds 0) := by
  rcases lt_trichotomy J (Real.sqrt 2) with hlt | rfl | hgt
  · exact tendsto_discreteGroundStateEnergy_subcritical hJ0 hlt
  · exact tendsto_discreteGroundStateEnergy_critical
  · exact tendsto_discreteGroundStateEnergy_supercritical hgt

/-! ### 4. Arbitrary-$N$ Bulk Sums, Shift Lemma, and Ground-State Energy Convergence -/

private lemma tendsto_even_odd {f : ℕ → ℝ} {a : ℝ}
    (heven : Filter.Tendsto (fun M : ℕ ↦ f (2 * M)) Filter.atTop (nhds a))
    (hodd : Filter.Tendsto (fun M : ℕ ↦ f (2 * M + 1)) Filter.atTop (nhds a)) :
    Filter.Tendsto f Filter.atTop (nhds a) := by
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := heven ε hε; obtain ⟨M₂, hM₂⟩ := hodd ε hε
  refine ⟨2 * max M₁ M₂ + 1, fun N hN ↦ ?_⟩
  rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
  · exact hM₁ k (by have := le_max_left M₁ M₂; omega)
  · exact hM₂ k (by have := le_max_right M₁ M₂; omega)

private lemma tendsto_one_div_sin_sub_one_div {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n)
    (hu_le : ∀ᶠ n in Filter.atTop, u n ≤ Real.pi / 3)
    (hu_lim : Filter.Tendsto u Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ 1 / Real.sin (u n) - 1 / u n) Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm' (a := fun n ↦ 2 * u n) ?_ (by simpa using hu_lim.const_mul (2 : ℝ))
  filter_upwards [hu_le] with n hn
  have hsin_pos : 0 < Real.sin (u n) := Real.sin_pos_of_pos_of_lt_pi (hu_pos n)
    (lt_of_le_of_lt hn (by linarith [Real.pi_pos]))
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (u n) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (hu_pos n).le (by linarith [Real.pi_pos]) hn
  have hcos_pos : 0 < Real.cos (u n) := by linarith
  have htan_ge : u n ≤ Real.tan (u n) :=
    (Real.lt_tan (hu_pos n) (lt_of_le_of_lt hn (by linarith [Real.pi_pos]))).le
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos_pos] at htan_ge
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hsin_pos
    (Real.sin_lt (hu_pos n)).le)),
    show 1 / Real.sin (u n) - 1 / u n = (u n - Real.sin (u n)) / (Real.sin (u n) * u n) by
      field_simp [hsin_pos.ne', (hu_pos n).ne'], div_le_iff₀ (mul_pos hsin_pos (hu_pos n))]
  have h1 : 1 - Real.cos (u n) ≤ Real.sin (u n) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq (u n)]
  calc u n - Real.sin (u n)
    _ ≤ u n * (1 - Real.cos (u n)) := by
        linarith [show u n * (1 - Real.cos (u n)) = u n - u n * Real.cos (u n) by ring]
    _ ≤ u n * Real.sin (u n) ^ 2 := mul_le_mul_of_nonneg_left h1 (hu_pos n).le
    _ ≤ u n * (Real.sin (u n) * u n) := by
        rw [show u n * Real.sin (u n) ^ 2 = (u n * Real.sin (u n)) * Real.sin (u n) by ring,
          show u n * (Real.sin (u n) * u n) = (u n * Real.sin (u n)) * u n by ring]
        exact mul_le_mul_of_nonneg_left (Real.sin_lt (hu_pos n)).le
          (mul_nonneg (hu_pos n).le hsin_pos.le)
    _ ≤ 2 * u n * (Real.sin (u n) * u n) := by
        linarith [mul_nonneg (hu_pos n).le (mul_nonneg hsin_pos.le (hu_pos n).le)]

private lemma tendsto_one_sub_cos_div_sin {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n)
    (hu_le : ∀ n, u n ≤ Real.pi / 2)
    (hu_lim : Filter.Tendsto u Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ (1 - Real.cos (u n)) / Real.sin (u n)) Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun n ↦ div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) ?_)
    (fun n ↦ ?_) hu_lim
  · exact (Real.sin_pos_of_pos_of_lt_pi (hu_pos n)
      (lt_of_le_of_lt (hu_le n) (by linarith [Real.pi_pos]))).le
  · have hsin : 0 < Real.sin (u n) := Real.sin_pos_of_pos_of_lt_pi (hu_pos n)
      (lt_of_le_of_lt (hu_le n) (by linarith [Real.pi_pos]))
    have hcos : 0 ≤ Real.cos (u n) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, hu_pos n], hu_le n⟩
    have hsq : (1 - Real.cos (u n)) * (1 + Real.cos (u n)) = Real.sin (u n) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq (u n)]
    rw [div_le_iff₀ hsin]
    calc 1 - Real.cos (u n)
      _ ≤ (1 - Real.cos (u n)) * (1 + Real.cos (u n)) :=
          le_mul_of_one_le_right (sub_nonneg.mpr (Real.cos_le_one _)) (by linarith)
      _ = Real.sin (u n) * Real.sin (u n) := by rw [hsq, sq]
      _ ≤ u n * Real.sin (u n) := mul_le_mul_of_nonneg_right (Real.sin_lt (hu_pos n)).le hsin.le

/-- Exact odd-length bulk cosine sum $\sum_{j=1}^M \cos(\pi j / (2M + 2))$. -/
theorem bulkSum_cos_eq_odd (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, Real.cos (Real.pi * (j : ℝ) / (2 * (M : ℝ) + 2)) =
      (1 / 2) * (Real.cos (Real.pi / (2 * (2 * (M : ℝ) + 2))) /
        Real.sin (Real.pi / (2 * (2 * (M : ℝ) + 2))) - 1) := by
  let θ : ℝ := Real.pi / (2 * (M : ℝ) + 2)
  have htele : ∀ m : ℕ, (2 * Real.sin (θ / 2)) *
        (∑ j ∈ Finset.Icc 1 m, Real.cos (Real.pi * (j : ℝ) / (2 * (M : ℝ) + 2))) =
        Real.sin (((m : ℝ) + 1 / 2) * θ) - Real.sin (θ / 2) := by
    intro m; induction m with
    | zero => simp [div_eq_inv_mul]
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), mul_add, ih,
        show Real.pi * ((k + 1 : ℕ) : ℝ) / (2 * (M : ℝ) + 2) = ((k : ℝ) + 1) * θ by
          dsimp only [θ]; push_cast; ring,
        show 2 * Real.sin (θ / 2) * Real.cos (((k : ℝ) + 1) * θ) =
          Real.sin (((k + 1 : ℕ) : ℝ) * θ + θ / 2) - Real.sin (((k : ℝ) + 1 / 2) * θ) by
          rw [show ((k + 1 : ℕ) : ℝ) * θ + θ / 2 = ((k : ℝ) + 1) * θ + θ / 2 by push_cast; ring,
            show ((k : ℝ) + 1 / 2) * θ = ((k : ℝ) + 1) * θ - θ / 2 by ring,
            Real.sin_add, Real.sin_sub]; ring,
        show (((k + 1 : ℕ) : ℝ) + 1 / 2) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ / 2 by ring]
      linarith
  have hM := htele M; have hden : 2 * (M : ℝ) + 2 ≠ 0 := by positivity
  rw [show ((M : ℝ) + 1 / 2) * θ = Real.pi / 2 - θ / 2 by dsimp only [θ]; field_simp [hden]; ring,
    Real.sin_pi_div_two_sub] at hM
  have hu_pos : 0 < θ / 2 := by dsimp only [θ]; positivity [Real.pi_pos]
  have hu_lt : θ / 2 < Real.pi := by
    dsimp only [θ]; rw [div_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin (θ / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hu_pos hu_lt).ne'
  have hθ2 : θ / 2 = Real.pi / (2 * (2 * (M : ℝ) + 2)) := by
    dsimp only [θ]; rw [div_div, mul_comm (2 * (M : ℝ) + 2) 2]
  rw [hθ2] at hM hsin_ne
  rw [show (1 / 2 : ℝ) * (Real.cos (Real.pi / (2 * (2 * (M : ℝ) + 2))) /
      Real.sin (Real.pi / (2 * (2 * (M : ℝ) + 2))) - 1) =
    (Real.cos (Real.pi / (2 * (2 * (M : ℝ) + 2))) - Real.sin (Real.pi / (2 * (2 * (M : ℝ) + 2)))) /
      (2 * Real.sin (Real.pi / (2 * (2 * (M : ℝ) + 2)))) by rw [div_sub_one hsin_ne]; ring]
  exact eq_div_of_mul_eq (mul_ne_zero two_ne_zero hsin_ne) (by rw [mul_comm]; exact hM)

/-- Arbitrary-$N$ ground-state bulk energy asymptotic (Eq. (6)):
$-4 \sum_{j=1}^{\lfloor N/2 \rfloor} \cos(\pi j / (N + 1)) + 4(N + 1)/\pi - 2 \to 0$
as $N \to \infty$. -/
theorem bulkSum_cos_asymptotic_nat :
    Filter.Tendsto
      (fun N : ℕ ↦ -4 * (∑ j ∈ Finset.Icc 1 (N / 2), Real.cos (uncoupledMomentum N j)) +
        (4 * (((N : ℝ) + 1) / Real.pi) - 2))
      Filter.atTop (nhds 0) := by
  refine tendsto_even_odd ?_ ?_
  · refine bulkSum_cos_asymptotic.congr fun M ↦ ?_
    simp_rw [uncoupledMomentum_def, show (2 * M) / 2 = M by omega]
    push_cast; ring
  · let u : ℕ → ℝ := fun M ↦ Real.pi / (2 * (2 * (M : ℝ) + 2))
    have hu_pos : ∀ M, 0 < u M := fun M ↦ by dsimp only [u]; positivity [Real.pi_pos]
    have hu_le3 : ∀ᶠ M in Filter.atTop, u M ≤ Real.pi / 3 :=
      Filter.Eventually.of_forall fun M ↦ by
        dsimp only [u]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M; nlinarith [Real.pi_pos]
    have hu_le2 : ∀ M, u M ≤ Real.pi / 2 := fun M ↦ by
      dsimp only [u]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M; nlinarith [Real.pi_pos]
    have hu_lim : Filter.Tendsto u Filter.atTop (nhds 0) := by
      simpa [u] using (tendsto_const_nhds (x := Real.pi)).div_atTop
        (((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
          tendsto_const_nhds).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have hlim := ((tendsto_one_div_sin_sub_one_div hu_pos hu_le3 hu_lim).const_mul (-2 : ℝ)).add
      ((tendsto_one_sub_cos_div_sin hu_pos hu_le2 hu_lim).const_mul (2 : ℝ))
    simp only [mul_zero, zero_add] at hlim
    refine hlim.congr fun M ↦ ?_
    simp_rw [uncoupledMomentum_def, show (2 * M + 1) / 2 = M by omega]
    have hsum : ∑ j ∈ Finset.Icc 1 M, Real.cos (Real.pi * (j : ℝ) / (2 * (M : ℝ) + 1 + 1)) =
        (1 / 2) * (Real.cos (u M) / Real.sin (u M) - 1) := by
      simpa only [u, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using bulkSum_cos_eq_odd M
    have hsin_ne : Real.sin (u M) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (hu_pos M)
      (lt_of_le_of_lt (hu_le2 M) (by linarith [Real.pi_pos]))).ne'
    push_cast; rw [hsum]; dsimp only [u] at hsin_ne ⊢; field_simp [Real.pi_ne_zero, hsin_ne]; ring

/-- Exact odd-length critical cosine sum at $J = \sqrt{2}$:
$\sum_{j=1}^{M+1} \cos(\pi (j - 1/2) / (2M + 2)) =
\frac{1}{2 \sin(\pi / (2(2M + 2)))}$. -/
theorem criticalSum_cos_eq_odd (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 (M + 1), Real.cos (criticalMomentum (2 * M + 1) j) =
      1 / (2 * Real.sin (Real.pi / (2 * (2 * (M : ℝ) + 2)))) := by
  let θ : ℝ := Real.pi / (2 * (M : ℝ) + 2)
  have htele : ∀ m : ℕ, (2 * Real.sin (θ / 2)) *
        (∑ j ∈ Finset.Icc 1 m, Real.cos (criticalMomentum (2 * M + 1) j)) =
        Real.sin ((m : ℝ) * θ) := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), mul_add, ih, criticalMomentum_def]
      have harg : Real.pi * (((k + 1 : ℕ) : ℝ) - 1 / 2) / (((2 * M + 1 : ℕ) : ℝ) + 1) =
          ((k : ℝ) + 1 / 2) * θ := by dsimp only [θ]; push_cast; ring
      have htrig : 2 * Real.sin (θ / 2) * Real.cos (((k : ℝ) + 1 / 2) * θ) =
          Real.sin (((k + 1 : ℕ) : ℝ) * θ) - Real.sin ((k : ℝ) * θ) := by
        rw [show ((k + 1 : ℕ) : ℝ) * θ = ((k : ℝ) + 1 / 2) * θ + θ / 2 by push_cast; ring,
          show (k : ℝ) * θ = ((k : ℝ) + 1 / 2) * θ - θ / 2 by ring,
          Real.sin_add, Real.sin_sub]; ring
      rw [harg, htrig]; ring
  have hM := htele (M + 1); have hden : 2 * (M : ℝ) + 2 ≠ 0 := by positivity
  rw [show ((M + 1 : ℕ) : ℝ) * θ = Real.pi / 2 by
      dsimp only [θ]; push_cast; field_simp [hden],
    Real.sin_pi_div_two] at hM
  have hu_pos : 0 < θ / 2 := by dsimp only [θ]; positivity [Real.pi_pos]
  have hu_lt : θ / 2 < Real.pi := by
    dsimp only [θ]; rw [div_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin (θ / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hu_pos hu_lt).ne'
  have hθ2 : θ / 2 = Real.pi / (2 * (2 * (M : ℝ) + 2)) := by
    dsimp only [θ]; rw [div_div, mul_comm (2 * (M : ℝ) + 2) 2]
  rw [hθ2] at hM hsin_ne
  exact eq_div_of_mul_eq (mul_ne_zero two_ne_zero hsin_ne) (by rw [mul_comm]; exact hM)

/-- Arbitrary-$N$ Riemann-sum convergence on `uncoupledMomentum N j` for any $g$ continuous on
$[0, \pi/2]$ and cutoff $m(N) \in [N/2 - 1, (N + 1)/2]$. -/
theorem tendsto_riemannSum_uncoupledMomentum_nat {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 (Real.pi / 2))) {m : ℕ → ℕ}
    (hm_ge : ∀ᶠ N in Filter.atTop, N / 2 - 1 ≤ m N)
    (hm_le : ∀ᶠ N in Filter.atTop, m N ≤ (N + 1) / 2) :
    Filter.Tendsto
      (fun N : ℕ ↦ (1 / ((N : ℝ) + 1)) * ∑ j ∈ Finset.Icc 1 (m N), g (uncoupledMomentum N j))
      Filter.atTop (nhds ((1 / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2), g k)) := by
  let h : ℕ → ℝ := fun N ↦ Real.pi / ((N : ℝ) + 1)
  have hh_pos : ∀ N : ℕ, 0 < h N := fun N ↦ div_pos Real.pi_pos (by positivity)
  have hh_tendsto : Filter.Tendsto h Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := Real.pi)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hpi_riemann : Filter.Tendsto
      (fun N : ℕ ↦ h N * ∑ j ∈ Finset.Icc 1 (m N), g (uncoupledMomentum N j))
      Filter.atTop (nhds (∫ k in (0 : ℝ)..(Real.pi / 2), g k)) := by
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (by positivity [Real.pi_pos])) (continuous_abs.comp_continuousOn hg)
    let B : ℝ := max |g x₀| 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hB_bound : ∀ x ∈ Set.Icc 0 (Real.pi / 2), |g x| ≤ B := fun x hx ↦
      (hx₀ hx).trans (le_max_left _ _)
    have huc := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hg)
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * Real.pi)) (div_pos hε (by positivity [Real.pi_pos]))
    have h_ev : ∀ᶠ N : ℕ in Filter.atTop,
        h N < δ ∧ 2 * B * h N < ε / 2 ∧ N / 2 - 1 ≤ m N ∧ m N ≤ (N + 1) / 2 :=
      (hh_tendsto.eventually (gt_mem_nhds hδ_pos)).and
        (((hh_tendsto.const_mul (2 * B)).eventually
          (gt_mem_nhds (by linarith : 2 * B * 0 < ε / 2))).and (hm_ge.and hm_le))
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp h_ev
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨hhδ, hhB, hm1, hm2⟩ := hN₀ N hN
    let b : ℝ := (m N : ℝ) * h N
    have hN_le : (((N + 1) / 2 : ℕ) : ℝ) * h N ≤ Real.pi / 2 := by
      dsimp only [h]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2 : (2 : ℝ) * ((N + 1) / 2 : ℕ) ≤ (N : ℝ) + 1 := by
        exact_mod_cast Nat.mul_div_le (N + 1) 2
      nlinarith [Real.pi_pos]
    have hpt : ∀ r ≤ (N + 1) / 2, (r : ℝ) * h N ∈ Set.Icc 0 (Real.pi / 2) := fun r hr ↦
      ⟨mul_nonneg (Nat.cast_nonneg _) (hh_pos N).le,
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (hh_pos N).le).trans hN_le⟩
    have hb_mem := hpt (m N) hm2
    have hsub_b : Real.pi / 2 - b ≤ 2 * h N := by
      have hm_diff : ((N : ℝ) + 1) / 2 - (m N : ℝ) ≤ 2 := by
        have h1 : (N + 1 : ℕ) ≤ 2 * (N / 2 - 1) + 4 := by omega
        have h2 : (N / 2 - 1 : ℕ) ≤ m N := hm1
        have h1R : ((N : ℝ) + 1) ≤ 2 * ((m N : ℝ) + 2) := by
          have : (N + 1 : ℕ) ≤ 2 * m N + 4 := by omega
          exact_mod_cast this
        linarith
      have hpi_eq : Real.pi / 2 = (((N : ℝ) + 1) / 2) * h N := by
        dsimp only [h]; field_simp [(by positivity : (N : ℝ) + 1 ≠ 0)]
      rw [hpi_eq, show (((N : ℝ) + 1) / 2) * h N - b = (((N : ℝ) + 1) / 2 - m N) * h N by
        dsimp only [b]; ring]
      exact mul_le_mul_of_nonneg_right hm_diff (hh_pos N).le
    have hint_sub : ∀ {x y : ℝ}, x ∈ Set.Icc 0 (Real.pi / 2) → y ∈ Set.Icc 0 (Real.pi / 2) →
        IntervalIntegrable g MeasureTheory.volume x y := fun hx hy ↦
      (hg.mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable
    have hsplit : ∫ k in (0 : ℝ)..(Real.pi / 2), g k =
        (∫ k in (0 : ℝ)..b, g k) + ∫ k in b..(Real.pi / 2), g k :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_sub ⟨le_rfl, by positivity [Real.pi_pos]⟩ hb_mem)
        (hint_sub hb_mem ⟨by positivity [Real.pi_pos], le_rfl⟩)).symm
    have hsum_int : ∫ k in (0 : ℝ)..b, g k =
        ∑ k ∈ Finset.range (m N), ∫ x in ((k : ℝ) * h N)..(((k + 1 : ℕ) : ℝ) * h N), g x := by
      have h' := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
        (f := g) (a := fun k : ℕ ↦ (k : ℝ) * h N) (n := m N) fun k hk ↦
        hint_sub (hpt k (by omega)) (hpt (k + 1) (by omega))
      simpa [b] using h'.symm
    have hum : ∀ j : ℕ, uncoupledMomentum N j = (j : ℝ) * h N := fun j ↦ by
      rw [uncoupledMomentum_def]; dsimp only [h]; ring
    have hsum_pts : h N * ∑ j ∈ Finset.Icc 1 (m N), g (uncoupledMomentum N j) =
        ∑ k ∈ Finset.range (m N),
          ∫ _x in ((k : ℝ) * h N)..(((k + 1 : ℕ) : ℝ) * h N), g (((k + 1 : ℕ) : ℝ) * h N) := by
      rw [sum_Icc_one_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const, hum (k + 1), smul_eq_mul]; push_cast; ring
    have hmain_err : |h N * ∑ j ∈ Finset.Icc 1 (m N), g (uncoupledMomentum N j) -
        ∫ k in (0 : ℝ)..b, g k| ≤ ε / 4 := by
      rw [hsum_pts, hsum_int, ← Finset.sum_sub_distrib]
      have hterm : ∀ k ∈ Finset.range (m N),
          |(∫ _x in ((k : ℝ) * h N)..(((k + 1 : ℕ) : ℝ) * h N), g (((k + 1 : ℕ) : ℝ) * h N)) -
            (∫ x in ((k : ℝ) * h N)..(((k + 1 : ℕ) : ℝ) * h N), g x)| ≤
            (ε / (2 * Real.pi)) * h N := fun k hk ↦ by
        have hk_mem := Finset.mem_range.mp hk
        rw [← intervalIntegral.integral_sub intervalIntegrable_const
          (hint_sub (hpt k (by omega)) (hpt (k + 1) (by omega)))]
        have hlen : |(((k + 1 : ℕ) : ℝ) * h N) - (k : ℝ) * h N| = h N := by
          push_cast; rw [show ((k : ℝ) + 1) * h N - (k : ℝ) * h N = h N by ring,
            abs_of_pos (hh_pos N)]
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_).trans_eq
          (by rw [hlen])
        rw [Set.uIoc_of_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : k ≤ k + 1))
          (hh_pos N).le)] at hx
        have hx_mem : x ∈ Set.Icc 0 (Real.pi / 2) :=
          ⟨le_trans (hpt k (by omega)).1 hx.1.le, hx.2.trans (hpt (k + 1) (by omega)).2⟩
        have hdist : dist (((k + 1 : ℕ) : ℝ) * h N) x < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.2])]
          have : (((k + 1 : ℕ) : ℝ) * h N) - (k : ℝ) * h N = h N := by push_cast; ring
          linarith [hx.1]
        exact (hδ _ (hpt (k + 1) (by omega)) _ hx_mem hdist).le
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        show (m N : ℝ) * (ε / (2 * Real.pi) * h N) = ε / (2 * Real.pi) * b by dsimp only [b]; ring]
      calc ε / (2 * Real.pi) * b ≤ ε / (2 * Real.pi) * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left hb_mem.2 (by positivity [Real.pi_pos])
        _ = ε / 4 := by field_simp [Real.pi_ne_zero]; ring
    have htail_err : |∫ k in b..(Real.pi / 2), g k| < ε / 2 := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) fun x hx ↦ ?_).trans_lt
        ?_
      · rw [Set.uIoc_of_le hb_mem.2] at hx; rw [Real.norm_eq_abs]
        exact hB_bound x ⟨hb_mem.1.trans hx.1.le, hx.2⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr hb_mem.2)]
        exact (mul_le_mul_of_nonneg_left hsub_b hB_pos.le).trans_lt (by linarith)
    rw [Real.dist_eq, hsplit,
      show h N * ∑ j ∈ Finset.Icc 1 (m N), g (uncoupledMomentum N j) -
          ((∫ k in (0 : ℝ)..b, g k) + ∫ k in b..(Real.pi / 2), g k) =
        (h N * ∑ j ∈ Finset.Icc 1 (m N), g (uncoupledMomentum N j) -
          ∫ k in (0 : ℝ)..b, g k) - ∫ k in b..(Real.pi / 2), g k by ring]
    linarith [abs_sub (h N * ∑ j ∈ Finset.Icc 1 (m N), g (uncoupledMomentum N j) -
      ∫ k in (0 : ℝ)..b, g k) (∫ k in b..(Real.pi / 2), g k)]
  refine (hpi_riemann.const_mul (1 / Real.pi)).congr fun N ↦ ?_
  dsimp only [h]; field_simp [Real.pi_ne_zero, (by positivity : (N : ℝ) + 1 ≠ 0)]

/-- Arbitrary-$N$ Riemann-sum shift lemma: for $J \ne 0$, $J^2 \ne 2$, any cutoff
$m(N) \in [N/2 - 1, (N + 1)/2]$, and quantized momenta $k_{j,2}(N) \in (0, \pi/2)$ solving
$(N + 1) k_{j,2} + \delta_J(k_{j,2}) = \pi j$, the cosine-shift sum converges to
$\frac{1}{\pi} \int_0^{\pi/2} 2 \cos(k)\, \delta_J'(k)\, dk$. -/
theorem tendsto_sum_two_mul_cos_sub_nat {J : ℝ} (hJ0 : J ≠ 0) (hJ2 : J ^ 2 ≠ 2) {m : ℕ → ℕ}
    (hm_ge : ∀ᶠ N in Filter.atTop, N / 2 - 1 ≤ m N)
    (hm_le : ∀ᶠ N in Filter.atTop, m N ≤ (N + 1) / 2) {k₂ : ℕ → ℕ → ℝ}
    (hk_mem : ∀ᶠ N in Filter.atTop, ∀ j ∈ Finset.Icc 1 (m N), k₂ N j ∈ Set.Ioo 0 (Real.pi / 2))
    (hk_eq : ∀ᶠ N in Filter.atTop, ∀ j ∈ Finset.Icc 1 (m N),
      (((N : ℝ) + 1) * k₂ N j + phaseShift J (k₂ N j) = Real.pi * (j : ℝ))) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.Icc 1 (m N),
        (2 * Real.cos (k₂ N j) - 2 * Real.cos (uncoupledMomentum N j)))
      Filter.atTop
      (nhds ((1 / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2),
        (2 * Real.cos k) * phaseShiftDeriv J k)) := by
  let g : ℝ → ℝ := fun k ↦ 2 * Real.sin k * phaseShift J k
  have hg_cont : ContinuousOn g (Set.Icc 0 (Real.pi / 2)) :=
    (Continuous.continuousOn (by fun_prop)).mul (continuousOn_phaseShift hJ2)
  have hriemann := tendsto_riemannSum_uncoupledMomentum_nat hg_cont hm_ge hm_le
  rw [integral_two_mul_sin_mul_phaseShift_eq hJ0 hJ2] at hriemann
  have hten (c : ℝ) : Filter.Tendsto (fun N : ℕ ↦ c / ((N : ℝ) + 1)) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := c)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdiff_zero : Filter.Tendsto
      (fun N : ℕ ↦ (∑ j ∈ Finset.Icc 1 (m N),
          (2 * Real.cos (k₂ N j) - 2 * Real.cos (uncoupledMomentum N j))) -
        (1 / ((N : ℝ) + 1)) * ∑ j ∈ Finset.Icc 1 (m N), g (uncoupledMomentum N j))
      Filter.atTop (nhds 0) := by
    have hps_uc := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_phaseShift hJ2))
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hps_uc (ε / 4) (by linarith)
    have h_ev : ∀ᶠ N : ℕ in Filter.atTop,
        (Real.pi / 2) / ((N : ℝ) + 1) < δ ∧
        (Real.pi ^ 2 / 2) / ((N : ℝ) + 1) < ε / 2 ∧
        m N ≤ (N + 1) / 2 ∧
        (∀ j ∈ Finset.Icc 1 (m N), k₂ N j ∈ Set.Ioo 0 (Real.pi / 2)) ∧
        (∀ j ∈ Finset.Icc 1 (m N),
          ((N : ℝ) + 1) * k₂ N j + phaseShift J (k₂ N j) = Real.pi * (j : ℝ)) :=
      ((hten (Real.pi / 2)).eventually (gt_mem_nhds hδ_pos)).and
        (((hten (Real.pi ^ 2 / 2)).eventually
          (gt_mem_nhds (half_pos hε))).and (hm_le.and (hk_mem.and hk_eq)))
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp h_ev
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨hstep_lt, hquad_lt, hmN, hk_m, hk_e⟩ := hN₀ N hN
    have hden_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [Real.dist_eq, sub_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
    let errN : ℝ :=
      2 * ((Real.pi / 2) / ((N : ℝ) + 1)) ^ 2 + (2 / ((N : ℝ) + 1)) * (ε / 4)
    have hterm_err : ∀ j ∈ Finset.Icc 1 (m N),
        |(2 * Real.cos (k₂ N j) - 2 * Real.cos (uncoupledMomentum N j)) -
          (1 / ((N : ℝ) + 1)) * g (uncoupledMomentum N j)| ≤ errN := fun j hj ↦ by
      let k₁ := uncoupledMomentum N j; let k := k₂ N j
      have hj_pos : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_le : j ≤ m N := (Finset.mem_Icc.mp hj).2
      have hk1_mem : k₁ ∈ Set.Icc 0 (Real.pi / 2) := by
        refine ⟨(uncoupledMomentum_pos hj_pos).le, ?_⟩
        dsimp only [k₁]; rw [uncoupledMomentum_def, div_le_div_iff₀ hden_pos (by norm_num)]
        have h2j : (2 : ℝ) * (j : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : 2 * j ≤ N + 1)
        nlinarith [Real.pi_pos]
      have hk2_mem : k ∈ Set.Icc 0 (Real.pi / 2) := ⟨(hk_m j hj).1.le, (hk_m j hj).2.le⟩
      have hdiff_k : k - k₁ = -(phaseShift J k) / ((N : ℝ) + 1) := by
        dsimp only [k₁]; rw [uncoupledMomentum_def]
        have := hk_e j hj; field_simp [hden_pos.ne']; linarith
      have hstep_le : |k - k₁| ≤ (Real.pi / 2) / ((N : ℝ) + 1) := by
        rw [hdiff_k, abs_div, abs_neg, abs_of_pos hden_pos]
        exact div_le_div_of_nonneg_right (abs_phaseShift_le_pi_div_two J (hk_m j hj)) hden_pos.le
      have hmvt : |(2 * Real.cos k - 2 * Real.cos k₁) - (-2 * Real.sin k₁) * (k - k₁)| ≤
          2 * ((Real.pi / 2) / ((N : ℝ) + 1)) ^ 2 :=
        (abs_two_mul_cos_sub_linear_le k₁ k).trans
          (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [abs_nonneg (k - k₁)]) hstep_le)
            (by norm_num))
      have hps_err : |phaseShift J k - phaseShift J k₁| ≤ ε / 4 :=
        (hδ k hk2_mem k₁ hk1_mem (lt_of_le_of_lt hstep_le hstep_lt)).le
      have hsplit_eq : (2 * Real.cos k - 2 * Real.cos k₁) - (1 / ((N : ℝ) + 1)) * g k₁ =
          ((2 * Real.cos k - 2 * Real.cos k₁) - (-2 * Real.sin k₁) * (k - k₁)) +
            (2 * Real.sin k₁ / ((N : ℝ) + 1)) * (phaseShift J k - phaseShift J k₁) := by
        dsimp only [g]; rw [hdiff_k]; field_simp [hden_pos.ne']; ring
      rw [show (2 * Real.cos (k₂ N j) - 2 * Real.cos (uncoupledMomentum N j)) -
          1 / ((N : ℝ) + 1) * g (uncoupledMomentum N j) =
          (2 * Real.cos k - 2 * Real.cos k₁) - (1 / ((N : ℝ) + 1)) * g k₁ from rfl, hsplit_eq]
      refine (abs_add_le _ _).trans (add_le_add hmvt ?_)
      rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num), abs_of_pos hden_pos]
      have hsin1 : |Real.sin k₁| ≤ 1 := Real.abs_sin_le_one k₁
      exact (mul_le_mul (div_le_div_of_nonneg_right (by linarith) hden_pos.le)
        hps_err (abs_nonneg _) (by positivity)).trans_eq rfl
    have hcard : ((Finset.Icc 1 (m N)).card : ℝ) ≤ ((N + 1) / 2 : ℕ) := by
      have : (Finset.Icc 1 (m N)).card ≤ (N + 1) / 2 := by simp only [Nat.card_Icc]; omega
      exact_mod_cast this
    have hN_div : (((N + 1) / 2 : ℕ) : ℝ) / ((N : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]
      have : (2 : ℝ) * ((N + 1) / 2 : ℕ) ≤ (N : ℝ) + 1 := by
        exact_mod_cast Nat.mul_div_le (N + 1) 2
      linarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    calc ∑ j ∈ Finset.Icc 1 (m N),
          |(2 * Real.cos (k₂ N j) - 2 * Real.cos (uncoupledMomentum N j)) -
            1 / ((N : ℝ) + 1) * g (uncoupledMomentum N j)|
      _ ≤ ∑ _j ∈ Finset.Icc 1 (m N), errN := Finset.sum_le_sum hterm_err
      _ = ((Finset.Icc 1 (m N)).card : ℝ) * errN := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((N + 1) / 2 : ℕ) : ℝ) * errN := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((((N + 1) / 2 : ℕ) : ℝ) / ((N : ℝ) + 1)) *
            ((Real.pi ^ 2 / 2) / ((N : ℝ) + 1) + ε / 2) := by dsimp only [errN]; ring
      _ ≤ (1 / 2) * (ε / 2 + ε / 2) := by gcongr
      _ < ε := by linarith
  simpa using hdiff_zero.add hriemann

/-- Arbitrary-$N$ ground-state energy convergence in the subcritical Kondo regime
$0 < J < \sqrt{2}$. -/
theorem tendsto_discreteGroundStateEnergy_subcritical_nat {J : ℝ} (hJ0 : 0 < J)
    (hJ2 : J < Real.sqrt 2) :
    Filter.Tendsto
      (fun N : ℕ ↦ discreteGroundStateEnergyN J N - analyticGroundStateEnergy J N)
      Filter.atTop (nhds 0) := by
  have hJsq : J ^ 2 ≠ 2 := (sq_lt_two_of_lt_sqrt' hJ0.le hJ2).ne
  have hnot_gt : ¬ Real.sqrt 2 < J := not_lt.mpr hJ2.le
  have hshift := tendsto_sum_two_mul_cos_sub_nat hJ0.ne' hJsq (m := fun N ↦ (N + 1) / 2)
    (Filter.Eventually.of_forall fun _ ↦ by omega)
    (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    (k₂ := fun N j ↦ quantizedMomentum J N j)
    (Filter.Eventually.of_forall fun N j hj ↦ (quantizedMomentum_spec hJ0 hJ2 (N := N)
      (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega)).1)
    (Filter.Eventually.of_forall fun N j hj ↦ (quantizedMomentum_spec hJ0 hJ2 (N := N)
      (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega)).2)
  have heq : groundStateImpurityEnergy J = -((1 / Real.pi) *
      ∫ k in (0 : ℝ)..(Real.pi / 2), (2 * Real.cos k) * phaseShiftDeriv J k) := by
    simpa [hnot_gt] using groundStateImpurityEnergy_eq_integral_or_boundMode hJ0 hJ2.ne
  have hlim : Filter.Tendsto
      (fun N : ℕ ↦ -(∑ j ∈ Finset.Icc 1 ((N + 1) / 2),
        (2 * Real.cos (quantizedMomentum J N j) - 2 * Real.cos (uncoupledMomentum N j))) -
        groundStateImpurityEnergy J)
      Filter.atTop (nhds 0) := by
    have hadd := hshift.neg.add_const
      ((1 / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2), (2 * Real.cos k) * phaseShiftDeriv J k)
    rw [neg_add_cancel] at hadd; simp_rw [heq, sub_neg_eq_add]; exact hadd
  have hsum := bulkSum_cos_asymptotic_nat.add hlim
  rw [add_zero] at hsum
  refine hsum.congr fun N ↦ ?_
  have hcos_eq : ∑ j ∈ Finset.Icc 1 ((N + 1) / 2), Real.cos (uncoupledMomentum N j) =
      ∑ j ∈ Finset.Icc 1 (N / 2), Real.cos (uncoupledMomentum N j) := by
    rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
    · rw [show (2 * k + 1) / 2 = (2 * k) / 2 by omega]
    · rw [show (2 * k + 1 + 1) / 2 = (2 * k + 1) / 2 + 1 by omega,
        Finset.sum_Icc_succ_top (by omega), uncoupledMomentum_def,
        show Real.pi * (((2 * k + 1) / 2 + 1 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) =
          Real.pi / 2 by
          rw [show (2 * k + 1) / 2 + 1 = k + 1 by omega]
          push_cast; field_simp [(by positivity : (2 * (k : ℝ) + 2) ≠ 0)]; ring,
        Real.cos_pi_div_two, add_zero]
  rw [discreteGroundStateEnergyN_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hJ0, hJ2⟩ h,
    analyticGroundStateEnergy_def, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hcos_eq]
  ring

/-- Arbitrary-$N$ ground-state energy convergence at the critical point $J = \sqrt{2}$. -/
theorem tendsto_discreteGroundStateEnergy_critical_nat :
    Filter.Tendsto
      (fun N : ℕ ↦
        discreteGroundStateEnergyN (Real.sqrt 2) N - analyticGroundStateEnergy (Real.sqrt 2) N)
      Filter.atTop (nhds 0) := by
  refine tendsto_even_odd (tendsto_discreteGroundStateEnergy_critical.congr fun M ↦
    by rw [discreteGroundStateEnergyN_two_mul]) ?_
  let u : ℕ → ℝ := fun M ↦ Real.pi / (2 * (2 * (M : ℝ) + 2))
  have hu_pos : ∀ M, 0 < u M := fun M ↦ by dsimp only [u]; positivity [Real.pi_pos]
  have hu_le3 : ∀ᶠ M in Filter.atTop, u M ≤ Real.pi / 3 :=
    Filter.Eventually.of_forall fun M ↦ by
      dsimp only [u]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M; nlinarith [Real.pi_pos]
  have hu_le2 : ∀ M, u M ≤ Real.pi / 2 := fun M ↦ by
    dsimp only [u]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M; nlinarith [Real.pi_pos]
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds 0) := by
    simpa [u] using (tendsto_const_nhds (x := Real.pi)).div_atTop
      (((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
        tendsto_const_nhds).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hlim := ((tendsto_one_div_sin_sub_one_div hu_pos hu_le3 hu_lim).const_mul (-2 : ℝ)).add
    (tendsto_one_sub_cos_div_sin hu_pos hu_le2 hu_lim)
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr fun M ↦ ?_
  have hbulk : ∑ j ∈ Finset.Icc 1 ((2 * M + 1) / 2), Real.cos (uncoupledMomentum (2 * M + 1) j) =
      (1 / 2) * (Real.cos (u M) / Real.sin (u M) - 1) := by
    rw [show (2 * M + 1) / 2 = M by omega]; simp_rw [uncoupledMomentum_def]
    convert bulkSum_cos_eq_odd M using 2; push_cast; ring_nf
  have hcrit : ∑ j ∈ Finset.Icc 1 ((2 * M + 1 + 1) / 2),
      Real.cos (criticalMomentum (2 * M + 1) j) = 1 / (2 * Real.sin (u M)) := by
    rw [show (2 * M + 1 + 1) / 2 = M + 1 by omega]
    exact criticalSum_cos_eq_odd M
  have hsin_ne : Real.sin (u M) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (hu_pos M)
    (lt_of_le_of_lt (hu_le2 M) (by linarith [Real.pi_pos]))).ne'
  rw [discreteGroundStateEnergyN_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2 (lt_irrefl _),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, analyticGroundStateEnergy_def,
    groundStateImpurityEnergy_at_sqrt_two, hbulk, hcrit]
  dsimp only [u] at hsin_ne ⊢; push_cast; field_simp [Real.pi_ne_zero, hsin_ne]; ring

/-- Arbitrary-$N$ ground-state energy convergence in the supercritical bound-mode regime
$J > \sqrt{2}$. -/
theorem tendsto_discreteGroundStateEnergy_supercritical_nat {J : ℝ} (hJ : Real.sqrt 2 < J) :
    Filter.Tendsto
      (fun N : ℕ ↦ discreteGroundStateEnergyN J N - analyticGroundStateEnergy J N)
      Filter.atTop (nhds 0) := by
  have hJ0 : 0 < J := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hJ
  have hJ1 : 1 < J := by have : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num); linarith
  have hJsq : 2 < J ^ 2 := two_lt_sq_of_sqrt_lt hJ
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / (J ^ 2 - 2))
  have hthresh : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ N ∧ 2 + 2 / (N : ℝ) < J ^ 2 := by
    refine Filter.eventually_atTop.mpr ⟨max N₀ 1, fun (N : ℕ) hN ↦ ?_⟩
    have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hlt : 2 / (J ^ 2 - 2) < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hN))
    rw [div_lt_iff₀ (sub_pos.mpr hJsq)] at hlt
    refine ⟨hN1, ?_⟩; rw [← lt_sub_iff_add_lt', div_lt_iff₀ hNpos]; linarith
  have hshift := tendsto_sum_two_mul_cos_sub_nat hJ0.ne' hJsq.ne' (m := fun N ↦ (N + 1) / 2 - 1)
    (Filter.Eventually.of_forall fun _ ↦ by omega)
    (Filter.Eventually.of_forall fun _ ↦ Nat.sub_le _ _)
    (k₂ := fun N j ↦ quantizedMomentumSupercritical J N j)
    (hthresh.mono fun N hN j hj ↦ (quantizedMomentumSupercritical_spec hN.1 hN.2
      (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega)).1)
    (hthresh.mono fun N hN j hj ↦ (quantizedMomentumSupercritical_spec hN.1 hN.2
      (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega)).2)
  have htail : Filter.Tendsto
      (fun N : ℕ ↦ if Even N then 2 * Real.cos (uncoupledMomentum N (N / 2)) else 0)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ ↦ Real.pi / ((N : ℝ) + 1)) (fun N ↦ ?_) ?_
    · split_ifs with hEv
      · rcases hEv with ⟨M, rfl⟩
        rw [show M + M = 2 * M by ring, show (2 * M) / 2 = M by omega, Real.norm_eq_abs,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), uncoupledMomentum_def]
        have harg : Real.pi * (M : ℝ) / ((2 * M : ℕ) + 1 : ℝ) =
            Real.pi / 2 - Real.pi / (2 * ((2 * M : ℕ) + 1 : ℝ)) := by
          push_cast; field_simp [(by positivity : 2 * (M : ℝ) + 1 ≠ 0)]; ring
        rw [harg, Real.cos_pi_div_two_sub,
          abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨by positivity [Real.pi_pos],
            div_le_self Real.pi_pos.le (by
              have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M; push_cast; linarith)⟩)]
        refine (mul_le_mul_of_nonneg_left (Real.sin_le (by positivity [Real.pi_pos]))
          (by norm_num)).trans_eq ?_
        push_cast; field_simp [(by positivity : 2 * (M : ℝ) + 1 ≠ 0)]
      · rw [norm_zero]; positivity [Real.pi_pos]
    · exact (tendsto_const_nhds (x := Real.pi)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hbound : Filter.Tendsto (fun N : ℕ ↦ 2 * Real.cosh (boundModeDecay J N))
      Filter.atTop (nhds (J ^ 2 / Real.sqrt (J ^ 2 - 1))) :=
    tendsto_two_mul_cosh_boundModeDecay hJ
  have hrest : Filter.Tendsto
      (fun N : ℕ ↦ -(∑ j ∈ Finset.Icc 1 ((N + 1) / 2 - 1),
          (2 * Real.cos (quantizedMomentumSupercritical J N j) -
            2 * Real.cos (uncoupledMomentum N j))) +
        (if Even N then 2 * Real.cos (uncoupledMomentum N (N / 2)) else 0) -
        2 * Real.cosh (boundModeDecay J N) - groundStateImpurityEnergy J)
      Filter.atTop (nhds 0) := by
    have hlim : -((1 / Real.pi) *
          ∫ k in (0 : ℝ)..(Real.pi / 2), (2 * Real.cos k) * phaseShiftDeriv J k) + 0 -
          J ^ 2 / Real.sqrt (J ^ 2 - 1) - groundStateImpurityEnergy J = 0 := by
      rw [integral_two_mul_cos_mul_phaseShiftDeriv_gt_sqrt_two hJ,
        groundStateImpurityEnergy_of_one_lt hJ1]; ring
    exact (((hshift.neg.add htail).sub hbound).sub_const _).trans_eq (congrArg nhds hlim)
  have hsum := bulkSum_cos_asymptotic_nat.add hrest
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hthresh] with N hN
  have hsplit : ∑ j ∈ Finset.Icc 1 (N / 2), Real.cos (uncoupledMomentum N j) =
      (∑ j ∈ Finset.Icc 1 ((N + 1) / 2 - 1), Real.cos (uncoupledMomentum N j)) +
        if Even N then Real.cos (uncoupledMomentum N (N / 2)) else 0 := by
    rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
    · have h2k : Even (2 * k) := ⟨k, by ring⟩
      have h1 : (2 * k) / 2 = k := by omega
      have h2 : (2 * k + 1) / 2 - 1 = k - 1 := by omega
      have hk1 : 1 ≤ k := by have := hN.1; omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2k h), h1, h2, show Finset.Icc 1 k =
        insert k (Finset.Icc 1 (k - 1)) by ext x; simp; omega, Finset.sum_insert
        (by simp; omega), add_comm]
    · have hno : ¬ Even (2 * k + 1) := by intro ⟨m, hm⟩; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno), add_zero, show (2 * k + 1) / 2 = k by omega,
        show (2 * k + 1 + 1) / 2 - 1 = k by omega]
  have hnot1 : ¬(0 < J ∧ J < Real.sqrt 2) := fun h ↦ by linarith [h.2]
  have hsup : 1 ≤ N ∧ 0 < J ∧ 2 + 2 / (N : ℝ) < J ^ 2 := ⟨hN.1, hJ0, hN.2⟩
  rw [discreteGroundStateEnergyN_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hJ.ne'), ite_eq_left_iff.mpr (fun h ↦ absurd hsup h),
    analyticGroundStateEnergy_def]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsplit]
  split_ifs <;> ring

/-- Complete arbitrary-$N$, all-regime ground-state energy thermodynamic-limit convergence
(Eq. (6)): for every $J > 0$,
`discreteGroundStateEnergyN J N - analyticGroundStateEnergy J N → 0` as $N \to \infty$ (without
restricting $N$ to even integers). -/
theorem tendsto_discreteGroundStateEnergyN {J : ℝ} (hJ0 : 0 < J) :
    Filter.Tendsto
      (fun N : ℕ ↦ discreteGroundStateEnergyN J N - analyticGroundStateEnergy J N)
      Filter.atTop (nhds 0) := by
  rcases lt_trichotomy J (Real.sqrt 2) with hlt | rfl | hgt
  · exact tendsto_discreteGroundStateEnergy_subcritical_nat hJ0 hlt
  · exact tendsto_discreteGroundStateEnergy_critical_nat
  · exact tendsto_discreteGroundStateEnergy_supercritical_nat hgt

end

end Papers.arxiv_2501_16415
