module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Linde, "An improved bound for the
   ground state of a Schrödinger operator on a loop", arXiv:2504.20229 (v2),
   https://arxiv.org/abs/2504.20229. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20229.Defs

import PaperLib.Analysis.ODE.Sturm
import PaperLib.Analysis.Sobolev.Duality.Basic
import PaperLib.Analysis.Sobolev.IntervalWirtinger
import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Ground State Existence and Positivity for Periodic 1D Schrödinger Operators

This module establishes the variational characterization and existence of a strictly positive
$C^2$ $2\pi$-periodic ground state eigenfunction $\psi > 0$ for the periodic one-dimensional
Schrödinger operator $H_V = -d^2/ds^2 + V(s)$ on $[0, 2\pi)$ with a continuous, nonnegative,
$2\pi$-periodic potential $V : \mathbb{R} \to \mathbb{R}$, as used in Section 1 and Section 3.1
of Helmut Linde's paper *An improved bound for the ground state energy of a Schrödinger operator
on a loop* (`arXiv:2504.20229v2`).

The proof proceeds under standard Lean axioms by:
1. Direct minimization of the periodic $H^1(0, 2\pi)$ Rayleigh energy using reflexive weak
   sequential compactness (`TauCeti.W1p.exists_subseq_tendsto_toWeakSpace`), a $1/2$-Hölder
   equicontinuity argument yielding uniform convergence of `TauCeti.W1p.intervalRepresentativeL`,
   and Hilbert-space weak lower semicontinuity of the gradient $L^2$ norm.
2. Replacing a minimizer $u_*$ with its Sobolev modulus `TauCeti.W1p.abs` to obtain a nonnegative
   periodic $H^1$ minimizer $v \ge 0$.
3. First-variation Euler–Lagrange equations, the du Bois–Reymond lemma
   (`MeasureTheory.LocallyIntegrableOn.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero`),
   and $2\pi$-periodic gluing to bootstrap $v$ to a classical $C^2$ $2\pi$-periodic eigenfunction
   $\psi \ge 0$.
4. Strict positivity $\psi > 0$ via Fermat's theorem and two-sided Sturm–Liouville Cauchy
   uniqueness (`ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn`), and identification of the $H^1$
   infimum with `groundStateEnergy V`.

## Main declarations

* `Papers.arxiv_2504_20229.groundStateEnergy_le_energyFunctional`
* `Papers.arxiv_2504_20229.groundStateEnergy_nonneg`
* `Papers.arxiv_2504_20229.energyFunctional_eq_of_isPeriodicEigenfunction`
* `Papers.arxiv_2504_20229.groundStateEnergy_le_of_isPeriodicEigenfunction`
* `Papers.arxiv_2504_20229.exists_pos_groundState`

## Source correspondence

* `main.tex` (`arXiv:2504.20229v2`):
  * Section 1 (`eq:HGamma`) and Section 3.1: variational characterization of $\lambda_V$ and
    existence of a strictly positive $C^2$ $2\pi$-periodic ground state eigenfunction $\psi > 0$.

## Formalization Notes

None.
-/

public section

open Bornology Filter MeasureTheory Metric Real Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace Interval

namespace Papers.arxiv_2504_20229

/-! ### 1. Basic Variational Bounds and Eigenfunction Rayleigh Quotient -/

private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma isAdmissibleTest_const_one : IsAdmissibleTest (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [isAdmissibleTest_iff]
  refine ⟨contDiff_const, fun _ ↦ rfl, ?_⟩
  simp [Real.pi_pos]

private lemma energyFunctional_nonneg {V ψ : ℝ → ℝ}
    (hV_cont : Continuous V) (hV_nn : ∀ s, 0 ≤ V s) (hψ : IsAdmissibleTest ψ) :
    0 ≤ energyFunctional V ψ := by
  obtain ⟨hψ1, _, hden⟩ := isAdmissibleTest_iff.mp hψ
  have hi1 : IntervalIntegrable (fun s ↦ deriv ψ s ^ 2) volume 0 (2 * Real.pi) :=
    ((hψ1.continuous_deriv (by decide)).pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun s ↦ V s * ψ s ^ 2) volume 0 (2 * Real.pi) :=
    (hV_cont.mul (hψ1.continuous.pow 2)).intervalIntegrable _ _
  rw [energyFunctional_def, intervalIntegral.integral_add hi1 hi2]
  exact div_nonneg (add_nonneg
    (intervalIntegral.integral_nonneg two_pi_pos.le fun s _ ↦ sq_nonneg _)
    (intervalIntegral.integral_nonneg two_pi_pos.le fun s _ ↦
      mul_nonneg (hV_nn s) (sq_nonneg _))) hden.le

/-- The ground state energy `groundStateEnergy V` is bounded above by the Rayleigh quotient
`energyFunctional V ψ` of every admissible test function `ψ`. -/
theorem groundStateEnergy_le_energyFunctional {V ψ : ℝ → ℝ}
    (hV_cont : Continuous V) (hV_nn : ∀ s, 0 ≤ V s) (hψ : IsAdmissibleTest ψ) :
    groundStateEnergy V ≤ energyFunctional V ψ := by
  rw [groundStateEnergy_def]
  refine csInf_le ⟨0, ?_⟩ ⟨ψ, hψ, rfl⟩
  rintro _ ⟨φ, hφ, rfl⟩
  exact energyFunctional_nonneg hV_cont hV_nn hφ

/-- For a continuous nonnegative potential `V`, the ground state energy `groundStateEnergy V` is
nonnegative. -/
theorem groundStateEnergy_nonneg {V : ℝ → ℝ}
    (hV_cont : Continuous V) (hV_nn : ∀ s, 0 ≤ V s) :
    0 ≤ groundStateEnergy V := by
  rw [groundStateEnergy_def]
  refine le_csInf ⟨energyFunctional V (fun _ ↦ 1), ⟨fun _ ↦ 1, isAdmissibleTest_const_one, rfl⟩⟩ ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact energyFunctional_nonneg hV_cont hV_nn hφ

private lemma periodic_deriv {ψ : ℝ → ℝ} {T : ℝ}
    (hper : Function.Periodic ψ T) : Function.Periodic (deriv ψ) T := fun s ↦ by
  have heq : (fun u ↦ ψ (u + T)) = ψ := funext hper
  have h1 := deriv_comp_add_const ψ T s
  rw [heq] at h1
  exact h1.symm

private lemma mod_mem_Ico {T : ℝ} (hT : 0 < T) (s : ℝ) :
    s - (⌊s / T⌋ : ℤ) * T ∈ Ico 0 T := by
  refine ⟨?_, ?_⟩
  · have hle : ((⌊s / T⌋ : ℤ) : ℝ) * T ≤ s := (le_div_iff₀ hT).mp (Int.floor_le (s / T))
    linarith
  · have hlt : s < (((⌊s / T⌋ : ℤ) : ℝ) + 1) * T :=
      (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (s / T))
    linarith

private lemma exists_mem_Ico_eq_of_periodic {ψ : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic ψ T) (s : ℝ) :
    ∃ t ∈ Ico 0 T, ψ t = ψ s := by
  let k : ℤ := ⌊s / T⌋
  refine ⟨s - k * T, mod_mem_Ico hT s, ?_⟩
  have hsub : s = (s - k * T) + k * T := by ring
  conv_rhs => rw [hsub]
  exact (hper.int_mul k (s - k * T)).symm

private lemma isAdmissibleTest_of_isPeriodicEigenfunction {V ψ : ℝ → ℝ} {lam : ℝ}
    (heig : IsPeriodicEigenfunction V lam ψ) : IsAdmissibleTest ψ := by
  obtain ⟨hψ2, hper, ⟨s₀, hs₀⟩, _⟩ := isPeriodicEigenfunction_iff.mp heig
  have hψ1 : ContDiff ℝ 1 ψ := hψ2.of_le (by norm_num)
  obtain ⟨t, ht, hψt⟩ := exists_mem_Ico_eq_of_periodic two_pi_pos hper s₀
  refine isAdmissibleTest_iff.mpr ⟨hψ1, hper, ?_⟩
  refine intervalIntegral.integral_pos two_pi_pos (hψ1.continuous.pow 2).continuousOn
    (fun s _ ↦ sq_nonneg _) ⟨t, ⟨ht.1, ht.2.le⟩, ?_⟩
  rw [hψt]
  exact sq_pos_of_ne_zero hs₀

/-- The Rayleigh quotient of any classical $C^2$ $2\pi$-periodic eigenfunction of
$-d^2/ds^2 + V(s)$ with eigenvalue `lam` equals `lam`. -/
theorem energyFunctional_eq_of_isPeriodicEigenfunction {V ψ : ℝ → ℝ} {lam : ℝ}
    (hV : Continuous V) (heig : IsPeriodicEigenfunction V lam ψ) :
    energyFunctional V ψ = lam := by
  obtain ⟨hψ2, hper, _, hode⟩ := isPeriodicEigenfunction_iff.mp heig
  have hden_pos : 0 < ∫ s in (0 : ℝ)..(2 * Real.pi), ψ s ^ 2 :=
    (isAdmissibleTest_iff.mp (isAdmissibleTest_of_isPeriodicEigenfunction heig)).2.2
  have hψ1 : ContDiff ℝ 1 ψ := hψ2.of_le (by norm_num)
  have hdψ1 : ContDiff ℝ 1 (deriv ψ) := (contDiff_succ_iff_deriv.mp hψ2).2.2
  have hψ_diff : Differentiable ℝ ψ := hψ1.differentiable (by decide)
  have hdψ_diff : Differentiable ℝ (deriv ψ) := hdψ1.differentiable (by decide)
  have hddψ_cont : Continuous (deriv (deriv ψ)) := hdψ1.continuous_deriv (by decide)
  have hi_d2 : IntervalIntegrable (fun s ↦ deriv ψ s ^ 2) volume 0 (2 * Real.pi) :=
    (hdψ1.continuous.pow 2).intervalIntegrable _ _
  have hi_dd : IntervalIntegrable (fun s ↦ ψ s * deriv (deriv ψ) s) volume 0 (2 * Real.pi) :=
    (hψ1.continuous.mul hddψ_cont).intervalIntegrable _ _
  have hi_V2 : IntervalIntegrable (fun s ↦ V s * ψ s ^ 2) volume 0 (2 * Real.pi) :=
    (hV.mul (hψ1.continuous.pow 2)).intervalIntegrable _ _
  have hF_deriv : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun u ↦ ψ u * deriv ψ u) (deriv ψ s ^ 2 + ψ s * deriv (deriv ψ) s) s :=
    fun s _ ↦ by convert (hψ_diff s).hasDerivAt.mul (hdψ_diff s).hasDerivAt using 1; ring
  have hibp : ∫ s in (0 : ℝ)..(2 * Real.pi), deriv ψ s ^ 2 =
      -(∫ s in (0 : ℝ)..(2 * Real.pi), ψ s * deriv (deriv ψ) s) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hi_d2.add hi_dd)
    have h0 : ψ (2 * Real.pi) = ψ 0 := by simpa using hper 0
    have h1 : deriv ψ (2 * Real.pi) = deriv ψ 0 := by simpa using periodic_deriv hper 0
    rw [intervalIntegral.integral_add hi_d2 hi_dd, h0, h1, sub_self] at hftc
    linarith
  have hnum : ∫ s in (0 : ℝ)..(2 * Real.pi), (deriv ψ s ^ 2 + V s * ψ s ^ 2) =
      lam * ∫ s in (0 : ℝ)..(2 * Real.pi), ψ s ^ 2 := by
    rw [intervalIntegral.integral_add hi_d2 hi_V2, hibp, neg_add_eq_sub,
      ← intervalIntegral.integral_sub hi_V2 hi_dd, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    linear_combination ψ s * hode s
  rw [energyFunctional_def, hnum, mul_div_cancel_right₀ _ hden_pos.ne']

/-- Every periodic eigenvalue of $-d^2/ds^2 + V(s)$ is an upper bound for `groundStateEnergy V`. -/
theorem groundStateEnergy_le_of_isPeriodicEigenfunction {V ψ : ℝ → ℝ} {lam : ℝ}
    (hV_cont : Continuous V) (hV_nn : ∀ s, 0 ≤ V s)
    (heig : IsPeriodicEigenfunction V lam ψ) :
    groundStateEnergy V ≤ lam := by
  rw [← energyFunctional_eq_of_isPeriodicEigenfunction hV_cont heig]
  exact groundStateEnergy_le_energyFunctional hV_cont hV_nn
    (isAdmissibleTest_of_isPeriodicEigenfunction heig)

/-! ### 2. Periodic $H^1(0, 2\pi)$ Space and Weak-to-Uniform Compactness -/

private noncomputable abbrev I2pi : Opens ℝ := ⟨Ioo 0 (2 * Real.pi), isOpen_Ioo⟩

local instance instIsFiniteMeasureI2pi :
    IsFiniteMeasure (volume.restrict ((⟨Ioo 0 (2 * Real.pi), isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 (2 * Real.pi)

private noncomputable def rep (u : W1p volume I2pi 2) : C(Icc 0 (2 * Real.pi), ℝ) :=
  W1p.intervalRepresentativeL two_pi_pos u

private noncomputable def repExt (u : W1p volume I2pi 2) (t : ℝ) : ℝ :=
  rep u (projIcc 0 (2 * Real.pi) two_pi_pos.le t)

private lemma continuous_repExt (u : W1p volume I2pi 2) : Continuous (repExt u) :=
  (rep u).continuous.comp continuous_projIcc

private lemma rep_sub (u v : W1p volume I2pi 2) : rep (u - v) = rep u - rep v :=
  map_sub (W1p.intervalRepresentativeL two_pi_pos) u v

private lemma repExt_add (u v : W1p volume I2pi 2) (t : ℝ) :
    repExt (u + v) t = repExt u t + repExt v t := by
  simp only [repExt, rep, map_add, ContinuousMap.add_apply]

private lemma repExt_smul (c : ℝ) (u : W1p volume I2pi 2) (t : ℝ) :
    repExt (c • u) t = c * repExt u t := by
  simp only [repExt, rep, map_smul, ContinuousMap.smul_apply, smul_eq_mul]

private def IsPerH1 (u : W1p volume I2pi 2) : Prop :=
  rep u ⟨0, left_mem_Icc.mpr two_pi_pos.le⟩ =
    rep u ⟨2 * Real.pi, right_mem_Icc.mpr two_pi_pos.le⟩

private lemma isPerH1_add {u v : W1p volume I2pi 2} (hu : IsPerH1 u) (hv : IsPerH1 v) :
    IsPerH1 (u + v) := by
  simp only [IsPerH1, rep] at hu hv ⊢
  simp only [map_add, ContinuousMap.add_apply, hu, hv]

private lemma isPerH1_smul (c : ℝ) {u : W1p volume I2pi 2} (hu : IsPerH1 u) :
    IsPerH1 (c • u) := by
  simp only [IsPerH1, rep] at hu ⊢
  simp only [map_smul, ContinuousMap.smul_apply, hu]

private lemma isPerH1_const (c : ℝ) : IsPerH1 (W1p.const c) := by
  simp only [IsPerH1, rep, W1p.intervalRepresentativeL_const, ContinuousMap.const_apply]

private lemma norm_value_sq_eq_integral_repExt (u : W1p volume I2pi 2) :
    ‖W1p.value u‖ ^ 2 = ∫ s in (0 : ℝ)..(2 * Real.pi), repExt u s ^ 2 := by
  rw [← W1p.integral_value_sq_eq_norm_value_sq u,
    intervalIntegral.integral_of_le two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae <| (W1p.value_ae_eq_intervalRepresentativeL two_pi_pos u).mono
    fun _ hx ↦ by simp only [repExt, rep, hx]

private lemma norm_gradient_sq_eq_integral (u : W1p volume I2pi 2) :
    ‖W1p.gradient u‖ ^ 2 = ∫ s in (0 : ℝ)..(2 * Real.pi), W1p.gradient u s ^ 2 := by
  rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u,
    intervalIntegral.integral_of_le two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by simp only [Real.norm_eq_abs, sq_abs]

private lemma inner_gradient_eq_integral (u v : W1p volume I2pi 2) :
    ⟪W1p.gradient u, W1p.gradient v⟫_ℝ =
      ∫ s in (0 : ℝ)..(2 * Real.pi), W1p.gradient u s * W1p.gradient v s := by
  rw [L2.inner_def, intervalIntegral.integral_of_le two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma inner_value_eq_integral_repExt (u v : W1p volume I2pi 2) :
    ⟪W1p.value u, W1p.value v⟫_ℝ =
      ∫ s in (0 : ℝ)..(2 * Real.pi), repExt u s * repExt v s := by
  rw [W1p.inner_value_eq_setIntegral, intervalIntegral.integral_of_le two_pi_pos.le,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_ae_eq_intervalRepresentativeL two_pi_pos u,
    W1p.value_ae_eq_intervalRepresentativeL two_pi_pos v] with x hu hv
  simp only [repExt, rep, hu, hv]

private lemma setIntegral_norm_gradient_le (u : W1p volume I2pi 2)
    {I : Set ℝ} (hsub : I ⊆ Ioc 0 (2 * Real.pi)) :
    ∫ τ in I, ‖W1p.gradient u τ‖ ≤ Real.sqrt (volume.real I) * ‖W1p.gradient u‖ := by
  let gLp : Lp ℝ 2 (volume.restrict (Ioo 0 (2 * Real.pi))) := W1p.gradient u
  let fn : ℝ → ℝ := (gLp : ℝ → ℝ)
  have hg_I : MemLp fn 2 (volume.restrict I) := by
    have hg_Ioc : MemLp fn 2 (volume.restrict (Ioc 0 (2 * Real.pi))) := by
      rw [← restrict_Ioo_eq_restrict_Ioc]; exact Lp.memLp gLp
    exact hg_Ioc.mono_measure (Measure.restrict_mono hsub le_rfl)
  have _ : IsFiniteMeasure (volume.restrict I) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hsub).trans_lt measure_Ioc_lt_top⟩
  let g : Lp ℝ 2 (volume.restrict I) := hg_I.toLp fn
  have hg_norm : ‖g‖ ≤ ‖W1p.gradient u‖ := by
    rw [Lp.norm_toLp]
    change (eLpNorm fn 2 (volume.restrict I)).toReal ≤ ‖gLp‖
    rw [Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.memLp gLp).eLpNorm_ne_top ?_
    change eLpNorm fn 2 (volume.restrict I) ≤ eLpNorm fn 2 (volume.restrict (Ioo 0 (2 * Real.pi)))
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
  have hcs := Lp.integral_norm_le_mul_norm g
  rw [Measure.restrict_apply_univ, show 1 - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num,
    ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, ← measureReal_def] at hcs
  exact (integral_congr_ae (hg_I.coeFn_toLp.mono fun _ hτ ↦ congrArg norm hτ.symm)).trans_le
    (hcs.trans (mul_le_mul_of_nonneg_left hg_norm (Real.sqrt_nonneg _)))

private lemma abs_rep_sub_le (u : W1p volume I2pi 2) (s t : Icc 0 (2 * Real.pi)) :
    |rep u t - rep u s| ≤ Real.sqrt |t.1 - s.1| * ‖u‖ := by
  have hsub : uIoc s.1 t.1 ⊆ Ioc 0 (2 * Real.pi) := fun τ hτ ↦
    ⟨lt_of_le_of_lt (le_min s.2.1 t.2.1) hτ.1, le_trans hτ.2 (max_le s.2.2 t.2.2)⟩
  rw [rep, ← W1p.integral_gradient_eq_intervalRepresentativeL_sub two_pi_pos u s t,
    ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  have hcs := setIntegral_norm_gradient_le u hsub
  rw [measureReal_def, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _)] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le u) (Real.sqrt_nonneg _))

private lemma tendsto_rep_of_tendsto_toWeakSpace
    {u : ℕ → W1p volume I2pi 2} {u_star : W1p volume I2pi 2}
    (hu : IsBounded (range u))
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (W1p volume I2pi 2) (u k))
      atTop (𝓝 (toWeakSpace ℝ (W1p volume I2pi 2) u_star))) :
    Tendsto (fun k ↦ rep (u k)) atTop (𝓝 (rep u_star)) := by
  obtain ⟨R, hR⟩ := hu.subset_closedBall 0
  let M : ℝ := max R 0 + ‖u_star‖ + 1
  have hM_pos : 0 < M := by positivity
  have hv_norm : ∀ k, ‖u k - u_star‖ ≤ M := fun k ↦ by
    have hk : ‖u k‖ ≤ R := by simpa using hR (mem_range_self k)
    linarith [norm_sub_le (u k) u_star, le_max_left R 0]
  have hpt : ∀ s : Icc 0 (2 * Real.pi),
      Tendsto (fun k ↦ rep (u k - u_star) s) atTop (𝓝 0) := fun s ↦ by
    let ℓ : StrongDual ℝ (W1p volume I2pi 2) :=
      (ContinuousMap.evalCLM ℝ s).comp (W1p.intervalRepresentativeL two_pi_pos)
    have hℓ : Tendsto (fun k ↦ ℓ (u k)) atTop (𝓝 (ℓ u_star)) :=
      (((WeakBilin.eval_continuous
        (topDualPairing ℝ (W1p volume I2pi 2)).flip ℓ).tendsto _).comp
          hweak).congr fun _ ↦ rfl
    simpa only [ℓ, rep, map_sub, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply,
      ContinuousMap.sub_apply, sub_self] using hℓ.sub_const (ℓ u_star)
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := (ε / (2 * M)) ^ 2
  have hsqrt_δ : Real.sqrt δ * M = ε / 2 := by rw [Real.sqrt_sq (by positivity)]; field_simp
  obtain ⟨F, _, hF_cover⟩ := isCompact_univ.elim_nhds_subcover
    (fun s : Icc 0 (2 * Real.pi) ↦ Metric.ball s δ)
    (fun s _ ↦ Metric.ball_mem_nhds s (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| eventually_all.mpr fun s : F ↦
    (Metric.tendsto_nhds.mp (hpt s.1) (ε / 2) (half_pos hε)).mono fun k hk ↦ by
      simpa only [Real.dist_eq, sub_zero] using hk
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← rep_sub]
  refine (ContinuousMap.norm_lt_iff _ hε).mpr fun t ↦ ?_
  obtain ⟨s, hsF, hts⟩ := mem_iUnion₂.mp (hF_cover (mem_univ t))
  have hdist : |t.1 - s.1| < δ := by
    simpa [Subtype.dist_eq, Real.dist_eq] using mem_ball.mp hts
  rw [Real.norm_eq_abs]
  calc |rep (u k - u_star) t|
      ≤ |rep (u k - u_star) s| + |rep (u k - u_star) t - rep (u k - u_star) s| := by
        simpa [add_sub_cancel] using
          abs_add_le (rep (u k - u_star) s) (rep (u k - u_star) t - rep (u k - u_star) s)
    _ < ε / 2 + Real.sqrt |t.1 - s.1| * ‖u k - u_star‖ :=
        add_lt_add_of_lt_of_le (hN k hk ⟨s, hsF⟩) (abs_rep_sub_le (u k - u_star) s t)
    _ ≤ ε / 2 + Real.sqrt δ * M :=
        add_le_add_right (mul_le_mul (Real.sqrt_le_sqrt hdist.le) (hv_norm k)
          (norm_nonneg _) (Real.sqrt_nonneg _)) (ε / 2)
    _ = ε := by rw [hsqrt_δ]; ring

private lemma tendsto_integral_mul_repExt_sq
    {w : ℝ → ℝ} (hw : Continuous w)
    {u : ℕ → W1p volume I2pi 2} {u_star : W1p volume I2pi 2}
    (hrep : Tendsto (fun k ↦ rep (u k)) atTop (𝓝 (rep u_star))) :
    Tendsto (fun k ↦ ∫ s in (0 : ℝ)..(2 * Real.pi), w s * repExt (u k) s ^ 2)
      atTop (𝓝 (∫ s in (0 : ℝ)..(2 * Real.pi), w s * repExt u_star s ^ 2)) := by
  obtain ⟨Cw, hCw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw.continuousOn (s := Icc 0 (2 * Real.pi)))
  let C : ℝ := max Cw 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hnorm_zero : Tendsto (fun k ↦ ‖rep (u k) - rep u_star‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hrep
  have hev_le : ∀ᶠ k in atTop, ‖rep (u k)‖ ≤ ‖rep u_star‖ + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hnorm_zero 1 zero_lt_one] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk
    linarith [norm_sub_norm_le (rep (u k)) (rep u_star)]
  let K : ℝ := (2 * Real.pi) * (C * (2 * ‖rep u_star‖ + 1))
  have hlim : Tendsto (fun k ↦ K * ‖rep (u k) - rep u_star‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using hnorm_zero.const_mul K
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [hev_le] with k hk
  have h1 : IntervalIntegrable (fun s ↦ w s * repExt (u k) s ^ 2) volume 0 (2 * Real.pi) :=
    (hw.mul ((continuous_repExt (u k)).pow 2)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun s ↦ w s * repExt u_star s ^ 2) volume 0 (2 * Real.pi) :=
    (hw.mul ((continuous_repExt u_star).pow 2)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub h1 h2]
  have hbound : ∀ s ∈ uIoc (0 : ℝ) (2 * Real.pi),
      ‖w s * repExt (u k) s ^ 2 - w s * repExt u_star s ^ 2‖ ≤
        C * (2 * ‖rep u_star‖ + 1) * ‖rep (u k) - rep u_star‖ := by
    intro s hs
    rw [uIoc_of_le two_pi_pos.le] at hs
    have hsI : s ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨hs.1.le, hs.2⟩
    let p : Icc (0 : ℝ) (2 * Real.pi) := ⟨s, hsI⟩
    have hws : |w s| ≤ C := (Real.norm_eq_abs (w s) ▸ hCw s hsI).trans (le_max_left _ _)
    have hdiff : |repExt (u k) s - repExt u_star s| ≤ ‖rep (u k) - rep u_star‖ := by
      have hsub : repExt (u k) s - repExt u_star s = (rep (u k) - rep u_star) p := by
        simp only [repExt, p, projIcc_of_mem two_pi_pos.le hsI, ContinuousMap.sub_apply]
      rw [hsub, ← Real.norm_eq_abs]
      exact ContinuousMap.norm_coe_le_norm (rep (u k) - rep u_star) p
    have hsum : |repExt (u k) s + repExt u_star s| ≤ 2 * ‖rep u_star‖ + 1 := by
      have h1' : |repExt (u k) s| ≤ ‖rep (u k)‖ := by
        simp only [repExt, projIcc_of_mem two_pi_pos.le hsI, ← Real.norm_eq_abs]
        exact ContinuousMap.norm_coe_le_norm (rep (u k)) p
      have h2' : |repExt u_star s| ≤ ‖rep u_star‖ := by
        simp only [repExt, projIcc_of_mem two_pi_pos.le hsI, ← Real.norm_eq_abs]
        exact ContinuousMap.norm_coe_le_norm (rep u_star) p
      linarith [abs_add_le (repExt (u k) s) (repExt u_star s)]
    rw [Real.norm_eq_abs]
    have hfac : w s * repExt (u k) s ^ 2 - w s * repExt u_star s ^ 2 =
        w s * ((repExt (u k) s + repExt u_star s) * (repExt (u k) s - repExt u_star s)) := by ring
    rw [hfac, abs_mul, abs_mul]
    calc |w s| * (|repExt (u k) s + repExt u_star s| * |repExt (u k) s - repExt u_star s|)
        ≤ C * ((2 * ‖rep u_star‖ + 1) * ‖rep (u k) - rep u_star‖) :=
          mul_le_mul hws (mul_le_mul hsum hdiff (abs_nonneg _) (by positivity))
            (by positivity) hC_nn
      _ = C * (2 * ‖rep u_star‖ + 1) * ‖rep (u k) - rep u_star‖ := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_zero, abs_of_pos two_pi_pos] at hint
  exact hint.trans_eq (by simp only [K]; ring)

/-! ### 3. Direct Method Minimization and Nonnegative Minimizer via `W1p.abs` -/

private noncomputable def h1Pot (V : ℝ → ℝ) (u : W1p volume I2pi 2) : ℝ :=
  ∫ s in (0 : ℝ)..(2 * Real.pi), V s * repExt u s ^ 2

private noncomputable def h1Energy (V : ℝ → ℝ) (u : W1p volume I2pi 2) : ℝ :=
  ‖W1p.gradient u‖ ^ 2 + h1Pot V u

private def AdmissibleH1 : Set (W1p volume I2pi 2) :=
  {u : W1p volume I2pi 2 | IsPerH1 u ∧ ‖W1p.value u‖ = 1}

private noncomputable def lambdaH1 (V : ℝ → ℝ) : ℝ :=
  sInf (h1Energy V '' AdmissibleH1)

private lemma h1Pot_nonneg {V : ℝ → ℝ} (hV_nn : ∀ s, 0 ≤ V s) (u : W1p volume I2pi 2) :
    0 ≤ h1Pot V u :=
  intervalIntegral.integral_nonneg two_pi_pos.le fun s _ ↦ mul_nonneg (hV_nn s) (sq_nonneg _)

private lemma h1Energy_nonneg {V : ℝ → ℝ} (hV_nn : ∀ s, 0 ≤ V s) (u : W1p volume I2pi 2) :
    0 ≤ h1Energy V u :=
  add_nonneg (sq_nonneg _) (h1Pot_nonneg hV_nn u)

private lemma admissibleH1_nonempty : AdmissibleH1.Nonempty := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  refine ⟨W1p.const c, isPerH1_const c, ?_⟩
  have hsq : ‖W1p.value (W1p.const c : W1p volume I2pi 2)‖ ^ 2 = 1 := by
    rw [norm_value_sq_eq_integral_repExt]
    have hrep : ∀ s, repExt (W1p.const c) s = c := fun s ↦ by
      simp only [repExt, rep, W1p.intervalRepresentativeL_const, ContinuousMap.const_apply]
    simp_rw [hrep]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      show c ^ 2 = (2 * Real.pi)⁻¹ by simp only [c, inv_pow, Real.sq_sqrt two_pi_pos.le],
      mul_inv_cancel₀ two_pi_pos.ne']
  nlinarith [norm_nonneg (W1p.value (W1p.const c : W1p volume I2pi 2))]

private lemma h1Energy_smul (V : ℝ → ℝ) (c : ℝ) (u : W1p volume I2pi 2) :
    h1Energy V (c • u) = c ^ 2 * h1Energy V u := by
  simp only [h1Energy, h1Pot]
  have hg : ‖W1p.gradient (c • u)‖ ^ 2 = c ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
    rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have hp : ∫ s in (0 : ℝ)..(2 * Real.pi), V s * repExt (c • u) s ^ 2 =
      c ^ 2 * ∫ s in (0 : ℝ)..(2 * Real.pi), V s * repExt u s ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [repExt_smul]; ring
  rw [hg, hp, mul_add]

private lemma lambdaH1_mul_norm_value_sq_le {V : ℝ → ℝ} (hV_nn : ∀ s, 0 ≤ V s)
    {u : W1p volume I2pi 2} (hu : IsPerH1 u) :
    lambdaH1 V * ‖W1p.value u‖ ^ 2 ≤ h1Energy V u := by
  by_cases h0 : ‖W1p.value u‖ = 0
  · simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact h1Energy_nonneg hV_nn u
  · have hpos : 0 < ‖W1p.value u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    let c : ℝ := ‖W1p.value u‖⁻¹
    have hmem : c • u ∈ AdmissibleH1 := by
      refine ⟨isPerH1_smul c hu, ?_⟩
      rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hbdd : BddBelow (h1Energy V '' AdmissibleH1) :=
      ⟨0, by rintro _ ⟨w, _, rfl⟩; exact h1Energy_nonneg hV_nn w⟩
    have hle : lambdaH1 V ≤ c ^ 2 * h1Energy V u := by
      rw [← h1Energy_smul]; exact csInf_le hbdd ⟨c • u, hmem, rfl⟩
    have hc2 : c ^ 2 * ‖W1p.value u‖ ^ 2 = 1 := by
      simp only [c, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne')]
    calc lambdaH1 V * ‖W1p.value u‖ ^ 2
        ≤ c ^ 2 * h1Energy V u * ‖W1p.value u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = h1Energy V u := by linear_combination h1Energy V u * hc2

private lemma exists_nonneg_h1_minimizer {V : ℝ → ℝ}
    (hV_cont : Continuous V) (hV_nn : ∀ s, 0 ≤ V s) :
    ∃ v : W1p volume I2pi 2, v ∈ AdmissibleH1 ∧ h1Energy V v = lambdaH1 V ∧
      ∀ t : Icc 0 (2 * Real.pi), 0 ≤ rep v t := by
  have hne : (h1Energy V '' AdmissibleH1).Nonempty := admissibleH1_nonempty.image _
  have hbdd : BddBelow (h1Energy V '' AdmissibleH1) :=
    ⟨0, by rintro _ ⟨w, _, rfl⟩; exact h1Energy_nonneg hV_nn w⟩
  have hex : ∀ n : ℕ, ∃ w ∈ AdmissibleH1, h1Energy V w < lambdaH1 V + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : lambdaH1 V < lambdaH1 V + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨_, ⟨w, hw, rfl⟩, hwl⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨w, hw, hwl⟩
  choose u hu_mem hu_lt using hex
  have hu_ge : ∀ n, lambdaH1 V ≤ h1Energy V (u n) :=
    fun n ↦ csInf_le hbdd ⟨u n, hu_mem n, rfl⟩
  have hE_lim : Tendsto (fun n ↦ h1Energy V (u n)) atTop (𝓝 (lambdaH1 V)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hu_ge
      (fun n ↦ (hu_lt n).le)
    simpa only [add_zero] using
      (tendsto_const_nhds (x := lambdaH1 V)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_bdd : IsBounded (range u) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt (1 + (lambdaH1 V + 1)), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hgrad_le : ‖W1p.gradient (u n)‖ ^ 2 ≤ h1Energy V (u n) :=
      le_add_of_nonneg_right (h1Pot_nonneg hV_nn (u n))
    have h1n : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hsq : ‖u n‖ ^ 2 ≤ 1 + (lambdaH1 V + 1) := by
      rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, (hu_mem n).2, one_pow]
      linarith [hu_lt n]
    exact Real.le_sqrt_of_sq_le hsq
  obtain ⟨u_star, σ, hσ, hweak⟩ :=
    W1p.exists_subseq_tendsto_toWeakSpace (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num) hu_bdd
  have hrep : Tendsto (fun k ↦ rep (u (σ k))) atTop (𝓝 (rep u_star)) :=
    tendsto_rep_of_tendsto_toWeakSpace (hu_bdd.subset (range_comp_subset_range σ u)) hweak
  have hper_star : IsPerH1 u_star := by
    have h0 := ((ContinuousMap.evalCLM ℝ (⟨0, left_mem_Icc.mpr two_pi_pos.le⟩ :
      Icc 0 (2 * Real.pi))).continuous.tendsto _).comp hrep
    have h2 := ((ContinuousMap.evalCLM ℝ (⟨2 * Real.pi, right_mem_Icc.mpr two_pi_pos.le⟩ :
      Icc 0 (2 * Real.pi))).continuous.tendsto _).comp hrep
    exact tendsto_nhds_unique h0 (h2.congr fun k ↦ ((hu_mem (σ k)).1).symm)
  have hval_lim : Tendsto (fun k ↦ ‖W1p.value (u (σ k))‖ ^ 2)
      atTop (𝓝 (‖W1p.value u_star‖ ^ 2)) := by
    simpa only [one_mul, ← norm_value_sq_eq_integral_repExt] using
      tendsto_integral_mul_repExt_sq continuous_const (w := fun _ ↦ (1 : ℝ)) hrep
  have hval_star : ‖W1p.value u_star‖ = 1 := by
    have hsq : ‖W1p.value u_star‖ ^ 2 = 1 :=
      tendsto_nhds_unique hval_lim (tendsto_const_nhds.congr fun k ↦ by rw [(hu_mem (σ k)).2]; ring)
    nlinarith [norm_nonneg (W1p.value u_star)]
  have hpot_lim : Tendsto (fun k ↦ h1Pot V (u (σ k))) atTop (𝓝 (h1Pot V u_star)) :=
    tendsto_integral_mul_repExt_sq hV_cont hrep
  have hE_sub : Tendsto (fun k ↦ h1Energy V (u (σ k))) atTop (𝓝 (lambdaH1 V)) :=
    hE_lim.comp hσ.tendsto_atTop
  have hgrad_lim : Tendsto (fun k ↦ ‖W1p.gradient (u (σ k))‖ ^ 2)
      atTop (𝓝 (lambdaH1 V - h1Pot V u_star)) := by
    simpa only [h1Energy, add_sub_cancel_right] using hE_sub.sub hpot_lim
  let ℓg : StrongDual ℝ (W1p volume I2pi 2) :=
    (innerSL ℝ (W1p.gradient u_star)).comp W1p.gradientL
  have hinner_lim : Tendsto (fun k ↦ ⟪W1p.gradient u_star, W1p.gradient (u (σ k))⟫_ℝ)
      atTop (𝓝 (‖W1p.gradient u_star‖ ^ 2)) := by
    have hℓ : Tendsto (fun k ↦ ℓg (u (σ k))) atTop (𝓝 (ℓg u_star)) :=
      (((WeakBilin.eval_continuous
        (topDualPairing ℝ (W1p volume I2pi 2)).flip ℓg).tendsto _).comp
          hweak).congr fun _ ↦ rfl
    simpa only [ℓg, ContinuousLinearMap.comp_apply, W1p.gradientL_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq] using hℓ
  have hgrad_le : ‖W1p.gradient u_star‖ ^ 2 ≤ lambdaH1 V - h1Pot V u_star := by
    have hlhs : Tendsto (fun k ↦ 2 * ⟪W1p.gradient u_star, W1p.gradient (u (σ k))⟫_ℝ -
        ‖W1p.gradient u_star‖ ^ 2) atTop (𝓝 (‖W1p.gradient u_star‖ ^ 2)) := by
      convert (hinner_lim.const_mul 2).sub_const (‖W1p.gradient u_star‖ ^ 2) using 2; ring
    refine le_of_tendsto_of_tendsto hlhs hgrad_lim (Eventually.of_forall fun k ↦ ?_)
    have hsq := norm_sub_sq_real (W1p.gradient (u (σ k))) (W1p.gradient u_star)
    rw [real_inner_comm] at hsq
    linarith [sq_nonneg ‖W1p.gradient (u (σ k)) - W1p.gradient u_star‖]
  have hE_star : h1Energy V u_star = lambdaH1 V :=
    le_antisymm (by rw [h1Energy]; linarith) (csInf_le hbdd ⟨u_star, ⟨hper_star, hval_star⟩, rfl⟩)
  -- Replace `u_star` by `v = |u_star|` via `W1p.abs`.
  let v : W1p volume I2pi 2 := W1p.abs ENNReal.ofNat_ne_top u_star
  have hrep_v : rep v = ⟨fun t ↦ |rep u_star t|, continuous_abs.comp (rep u_star).continuous⟩ := by
    refine (W1p.intervalRepresentativeL_eq_iff two_pi_pos v _).mpr ?_
    filter_upwards [W1p.value_abs_ae ENNReal.ofNat_ne_top u_star,
      W1p.value_ae_eq_intervalRepresentativeL two_pi_pos u_star] with x hx hv
    simp only [v, rep, ContinuousMap.coe_mk, hx, hv]
  have hrep_v_apply : ∀ t, rep v t = |rep u_star t| := fun t ↦
    congrArg (fun f : C(Icc 0 (2 * Real.pi), ℝ) ↦ f t) hrep_v
  have hv_per : IsPerH1 v := by simp only [IsPerH1, hrep_v_apply]; rw [hper_star]
  have hv_val : ‖W1p.value v‖ = 1 := by
    have hsq : ‖W1p.value v‖ ^ 2 = 1 := by
      rw [norm_value_sq_eq_integral_repExt,
        intervalIntegral.integral_congr (g := fun s ↦ repExt u_star s ^ 2)
          fun s _ ↦ by simp only [repExt, hrep_v_apply, sq_abs],
        ← norm_value_sq_eq_integral_repExt, hval_star, one_pow]
    nlinarith [norm_nonneg (W1p.value v)]
  have hv_pot : h1Pot V v = h1Pot V u_star :=
    intervalIntegral.integral_congr fun s _ ↦ by simp only [repExt, hrep_v_apply, sq_abs]
  have hv_grad : ‖W1p.gradient v‖ ≤ ‖W1p.gradient u_star‖ :=
    Lp.norm_le_norm_of_ae_le <| (W1p.norm_gradient_abs_ae ENNReal.ofNat_ne_top u_star).mono
      fun _ hx ↦ hx.le
  have hv_E : h1Energy V v = lambdaH1 V := by
    refine le_antisymm ?_ (csInf_le hbdd ⟨v, ⟨hv_per, hv_val⟩, rfl⟩)
    rw [← hE_star, h1Energy, h1Energy, hv_pot]
    nlinarith [norm_nonneg (W1p.gradient v), norm_nonneg (W1p.gradient u_star)]
  exact ⟨v, ⟨hv_per, hv_val⟩, hv_E, fun t ↦ by rw [hrep_v_apply]; exact abs_nonneg _⟩

/-! ### 4. Euler–Lagrange Equation and $C^2$ Regularity Bootstrap -/

private lemma euler_lagrange_h1 {V : ℝ → ℝ}
    (hV_cont : Continuous V) (hV_nn : ∀ s, 0 ≤ V s)
    {v : W1p volume I2pi 2} (hv_mem : v ∈ AdmissibleH1) (hv_min : h1Energy V v = lambdaH1 V)
    {φ : W1p volume I2pi 2} (hφ : IsPerH1 φ) :
    (∫ s in (0 : ℝ)..(2 * Real.pi), W1p.gradient v s * W1p.gradient φ s) +
      (∫ s in (0 : ℝ)..(2 * Real.pi), (V s - lambdaH1 V) * repExt v s * repExt φ s) = 0 := by
  let lam := lambdaH1 V
  let A : ℝ := h1Energy V φ - lam * ‖W1p.value φ‖ ^ 2
  let B : ℝ := (∫ s in (0 : ℝ)..(2 * Real.pi), W1p.gradient v s * W1p.gradient φ s) +
      (∫ s in (0 : ℝ)..(2 * Real.pi), (V s - lam) * repExt v s * repExt φ s)
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t := by
    intro t
    have hge : 0 ≤ h1Energy V (v + t • φ) - lam * ‖W1p.value (v + t • φ)‖ ^ 2 :=
      sub_nonneg.mpr <|
        lambdaH1_mul_norm_value_sq_le hV_nn (isPerH1_add hv_mem.1 (isPerH1_smul t hφ))
    have hg : ‖W1p.gradient (v + t • φ)‖ ^ 2 =
        ‖W1p.gradient v‖ ^ 2 +
          2 * t * (∫ s in (0 : ℝ)..(2 * Real.pi), W1p.gradient v s * W1p.gradient φ s) +
          t ^ 2 * ‖W1p.gradient φ‖ ^ 2 := by
      rw [← W1p.gradientL_apply, map_add, map_smul, W1p.gradientL_apply, W1p.gradientL_apply,
        norm_add_sq_real, inner_smul_right, inner_gradient_eq_integral, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hval : ‖W1p.value (v + t • φ)‖ ^ 2 =
        ‖W1p.value v‖ ^ 2 +
          2 * t * (∫ s in (0 : ℝ)..(2 * Real.pi), repExt v s * repExt φ s) +
          t ^ 2 * ‖W1p.value φ‖ ^ 2 := by
      rw [← W1p.valueL_apply, map_add, map_smul, W1p.valueL_apply, W1p.valueL_apply,
        norm_add_sq_real, inner_smul_right, inner_value_eq_integral_repExt, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hi1 : IntervalIntegrable (fun s ↦ V s * repExt v s ^ 2) volume 0 (2 * Real.pi) :=
      (hV_cont.mul ((continuous_repExt v).pow 2)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun s ↦ 2 * t * (V s * repExt v s * repExt φ s))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul ((hV_cont.mul (continuous_repExt v)).mul
        (continuous_repExt φ))).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun s ↦ t ^ 2 * (V s * repExt φ s ^ 2))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (hV_cont.mul ((continuous_repExt φ).pow 2))).intervalIntegrable _ _
    have hpot : h1Pot V (v + t • φ) =
        h1Pot V v +
          2 * t * (∫ s in (0 : ℝ)..(2 * Real.pi), V s * repExt v s * repExt φ s) +
          t ^ 2 * h1Pot V φ := by
      have hcongr : h1Pot V (v + t • φ) = ∫ s in (0 : ℝ)..(2 * Real.pi),
          ((V s * repExt v s ^ 2 + 2 * t * (V s * repExt v s * repExt φ s)) +
            t ^ 2 * (V s * repExt φ s ^ 2)) :=
        intervalIntegral.integral_congr fun s _ ↦ by rw [repExt_add, repExt_smul]; ring
      rw [hcongr, intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      rfl
    have hsplit : ∫ s in (0 : ℝ)..(2 * Real.pi), (V s - lam) * repExt v s * repExt φ s =
        (∫ s in (0 : ℝ)..(2 * Real.pi), V s * repExt v s * repExt φ s) -
          lam * (∫ s in (0 : ℝ)..(2 * Real.pi), repExt v s * repExt φ s) := by
      have h1 : IntervalIntegrable (fun s ↦ V s * repExt v s * repExt φ s)
          volume 0 (2 * Real.pi) :=
        ((hV_cont.mul (continuous_repExt v)).mul (continuous_repExt φ)).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun s ↦ lam * (repExt v s * repExt φ s))
          volume 0 (2 * Real.pi) :=
        (continuous_const.mul ((continuous_repExt v).mul
          (continuous_repExt φ))).intervalIntegrable _ _
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 h2]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    have hv_zero : h1Energy V v - lam * ‖W1p.value v‖ ^ 2 = 0 := by rw [hv_min, hv_mem.2]; ring
    have hexpand : h1Energy V (v + t • φ) - lam * ‖W1p.value (v + t • φ)‖ ^ 2 =
        A * t ^ 2 + 2 * B * t := by
      simp only [A, B, h1Energy] at hv_zero ⊢
      rw [hg, hpot, hval, hsplit]
      linear_combination hv_zero
    rwa [hexpand] at hge
  by_contra hB
  let c : ℝ := |A| + 1
  have hc_pos : 0 < c := by positivity
  have h1 := hquad (-B / c)
  have hA_le : A ≤ c := (le_abs_self A).trans (by linarith)
  have hnum : A * (-B / c) ^ 2 + 2 * B * (-B / c) = (A - 2 * c) * B ^ 2 / c ^ 2 := by
    field_simp [hc_pos.ne']; ring
  rw [hnum] at h1
  have hneg : (A - 2 * c) * B ^ 2 / c ^ 2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hB))
      (sq_pos_of_pos hc_pos)
  linarith

private noncomputable def periodicExt (T : ℝ) (F₀ : ℝ → ℝ) (s : ℝ) : ℝ :=
  F₀ (s - (⌊s / T⌋ : ℤ) * T)

private lemma periodicExt_periodic {T : ℝ} (hT : 0 < T) (F₀ : ℝ → ℝ) :
    Function.Periodic (periodicExt T F₀) T := fun s ↦ by
  simp only [periodicExt]
  have hdiv : (s + T) / T = s / T + 1 := by field_simp [hT.ne']
  rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
  congr 1; ring

private lemma periodicExt_eq_of_mem_Icc {T : ℝ} (hT : 0 < T) {F₀ : ℝ → ℝ}
    (hmatch : F₀ T = F₀ 0) {s : ℝ} (hs : s ∈ Icc 0 T) :
    periodicExt T F₀ s = F₀ s := by
  simp only [periodicExt]
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · rw [div_self hT.ne', Int.floor_one, Int.cast_one, one_mul, sub_self, hmatch]
  · have hfl : ⌊s / T⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by simpa using div_nonneg hs.1 hT.le,
        by simpa using (div_lt_one hT).mpr hlt⟩
    rw [hfl, Int.cast_zero, zero_mul, sub_zero]

private lemma hasDerivAt_periodicExt {T : ℝ} (hT : 0 < T) {F₀ G₀ : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt F₀ (G₀ t) t)
    (hF : F₀ T = F₀ 0) (hG : G₀ T = G₀ 0) (s : ℝ) :
    HasDerivAt (periodicExt T F₀) (periodicExt T G₀ s) s := by
  let k : ℤ := ⌊s / T⌋
  let t : ℝ := s - (k : ℝ) * T
  have ht := mod_mem_Ico hT s
  have hfloor_on : ∀ x ∈ Ico ((k : ℝ) * T) (((k : ℝ) + 1) * T), ⌊x / T⌋ = k := fun x hx ↦
    Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hT).mpr hx.1, (div_lt_iff₀ hT).mpr hx.2⟩
  have hcomp_k : HasDerivAt (fun x ↦ F₀ (x - (k : ℝ) * T)) (G₀ t) s := by
    have h1 := (hderiv t ⟨ht.1, ht.2.le⟩).comp s ((hasDerivAt_id s).sub_const ((k : ℝ) * T))
    simpa only [Function.comp_def, id_eq, mul_one] using h1
  rcases eq_or_lt_of_le ht.1 with ht0 | ht_pos
  · have hs_eq : s = (k : ℝ) * T := by linarith
    have ht_zero : t = 0 := ht0.symm
    have harg : s - ((k : ℝ) - 1) * T = T := by rw [hs_eq]; ring
    have hright : HasDerivWithinAt (periodicExt T F₀) (G₀ 0) (Ici s) s := by
      refine (ht_zero ▸ hcomp_k.hasDerivWithinAt).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Ico_mem_nhdsGE (show s < ((k : ℝ) + 1) * T by linarith)] with x hx
        simp only [periodicExt, hfloor_on x ⟨by linarith [hx.1], hx.2⟩]
      · simp only [periodicExt, k]
    have hcomp_prev : HasDerivAt (fun x ↦ F₀ (x - ((k : ℝ) - 1) * T)) (G₀ 0) s := by
      have hdT : HasDerivAt F₀ (G₀ 0) (s - ((k : ℝ) - 1) * T) := by
        rw [harg, ← hG]; exact hderiv T ⟨hT.le, le_rfl⟩
      have h1 := hdT.comp s ((hasDerivAt_id s).sub_const (((k : ℝ) - 1) * T))
      simpa only [Function.comp_def, id_eq, mul_one] using h1
    have hleft : HasDerivWithinAt (periodicExt T F₀) (G₀ 0) (Iic s) s := by
      refine hcomp_prev.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Ioc_mem_nhdsLE (show ((k : ℝ) - 1) * T < s by linarith)] with x hx
        rcases eq_or_lt_of_le hx.2 with hxs | hxlt
        · rw [hxs]
          change F₀ t = F₀ (s - ((k : ℝ) - 1) * T)
          rw [ht_zero, harg, hF]
        · have hfl : ⌊x / T⌋ = k - 1 := Int.floor_eq_iff.mpr
            ⟨(le_div_iff₀ hT).mpr (by push_cast; linarith [hx.1]),
             (div_lt_iff₀ hT).mpr (by push_cast; linarith)⟩
          simp only [periodicExt, hfl, Int.cast_sub, Int.cast_one]
      · change F₀ t = F₀ (s - ((k : ℝ) - 1) * T)
        rw [ht_zero, harg, hF]
    have hunion := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    simpa only [periodicExt, k, ← ht_zero] using hunion
  · refine hcomp_k.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (k : ℝ) * T < s by linarith [ht_pos])
      (show s < ((k : ℝ) + 1) * T by linarith [ht.2])] with x hx
    simp only [periodicExt, hfloor_on x ⟨hx.1.le, hx.2⟩]

private lemma exists_nonneg_eigenfunction_lambdaH1 {V : ℝ → ℝ}
    (hV_cont : Continuous V) (hV_per : Function.Periodic V (2 * Real.pi))
    (hV_nn : ∀ s, 0 ≤ V s) :
    ∃ ψ : ℝ → ℝ, IsPeriodicEigenfunction V (lambdaH1 V) ψ ∧ (∀ s, 0 ≤ ψ s) := by
  obtain ⟨v, hv_mem, hv_min, hv_nn⟩ := exists_nonneg_h1_minimizer hV_cont hV_nn
  let lam := lambdaH1 V
  let f : ℝ → ℝ := fun s ↦ (V s - lam) * repExt v s
  have hf_cont : Continuous f := (hV_cont.sub continuous_const).mul (continuous_repExt v)
  let w : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, f s
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (f t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
      (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun t ↦ (hw_deriv t).continuousAt
  have hw_zero : w 0 = 0 := intervalIntegral.integral_same
  -- Constant test function `φ = 1` gives `w(2π) = 0`.
  have hw_2pi : w (2 * Real.pi) = 0 := by
    have hel := euler_lagrange_h1 hV_cont hV_nn hv_mem hv_min (isPerH1_const 1)
    have hg0 : ∫ s in (0 : ℝ)..(2 * Real.pi),
        W1p.gradient v s * W1p.gradient (W1p.const 1 : W1p volume I2pi 2) s = 0 := by
      rw [intervalIntegral.integral_of_le two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
      refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (by simp)
      rw [W1p.gradient_const]
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (I2pi : Set ℝ))] with x hx
      simp only [hx, Pi.zero_apply, mul_zero]
    rw [hg0, zero_add] at hel
    have hrep1 : ∀ s, repExt (W1p.const 1) s = 1 := fun s ↦ by
      simp only [repExt, rep, W1p.intervalRepresentativeL_const, ContinuousMap.const_apply]
    simpa only [w, f, hrep1, mul_one] using hel
  -- Du Bois–Reymond on `Ioo 0 (2π)` identifies `W1p.gradient v =ᵐ c + w`.
  have hdbr_hyp : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo 0 (2 * Real.pi) →
      ∫ x, deriv φ x • (W1p.gradient v x - w x) = 0 := by
    intro φ hφ hφs
    have hφ_out : ∀ x, x ∉ Ioo 0 (2 * Real.pi) → φ x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφs h)
    have hdφ_out : ∀ x, x ∉ Ioo 0 (2 * Real.pi) → deriv φ x = 0 := fun x hx ↦ by
      have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hφs h)
      simpa using hev.deriv_eq
    have hφ0 : φ 0 = 0 := hφ_out 0 (by simp)
    have hφ2pi : φ (2 * Real.pi) = 0 := hφ_out (2 * Real.pi) (by simp)
    obtain ⟨Φ, hΦ_val, hΦ_grad⟩ :=
      W1p.exists_of_contDiffOn_Icc two_pi_pos (hφ.of_le (by simp)).contDiffOn
    have hrep_Φ : ∀ (x : ℝ) (hx : x ∈ Icc 0 (2 * Real.pi)), rep Φ ⟨x, hx⟩ = φ x := fun x hx ↦
      W1p.intervalRepresentativeL_apply_eq_of_continuousOn two_pi_pos Φ
        hφ.continuous.continuousOn hΦ_val hx
    have hΦ_per : IsPerH1 Φ := by
      simp only [IsPerH1, hrep_Φ 0 (left_mem_Icc.mpr two_pi_pos.le),
        hrep_Φ (2 * Real.pi) (right_mem_Icc.mpr two_pi_pos.le), hφ0, hφ2pi]
    have hel := euler_lagrange_h1 hV_cont hV_nn hv_mem hv_min hΦ_per
    have hterm1 : ∫ s in (0 : ℝ)..(2 * Real.pi), W1p.gradient v s * W1p.gradient Φ s =
        ∫ s in (0 : ℝ)..(2 * Real.pi), W1p.gradient v s * deriv φ s := by
      rw [intervalIntegral.integral_of_le two_pi_pos.le,
        intervalIntegral.integral_of_le two_pi_pos.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae (hΦ_grad.mono fun x hx ↦ by dsimp only; rw [hx])
    have hterm2 : ∫ s in (0 : ℝ)..(2 * Real.pi), f s * repExt Φ s =
        ∫ s in (0 : ℝ)..(2 * Real.pi), f s * φ s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le two_pi_pos.le] at hs
        simp only [repExt, projIcc_of_mem two_pi_pos.le hs, hrep_Φ s hs]
    have hdφ_cont : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
    have hibp : ∫ s in (0 : ℝ)..(2 * Real.pi), f s * φ s =
        -(∫ s in (0 : ℝ)..(2 * Real.pi), w s * deriv φ s) := by
      have hprod : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun u ↦ w u * φ u) (f s * φ s + w s * deriv φ s) s :=
        fun s _ ↦ (hw_deriv s).mul (hφ.differentiable (by simp) s).hasDerivAt
      have hi1 : IntervalIntegrable (fun s ↦ f s * φ s) volume 0 (2 * Real.pi) :=
        (hf_cont.mul hφ.continuous).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun s ↦ w s * deriv φ s) volume 0 (2 * Real.pi) :=
        (hw_cont.mul hdφ_cont).intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hi1.add hi2)
      rw [intervalIntegral.integral_add hi1 hi2, hφ2pi, hφ0, mul_zero, mul_zero,
        sub_self] at hftc
      linarith
    have hgrad_int : IntervalIntegrable (fun s ↦ W1p.gradient v s * deriv φ s)
        volume 0 (2 * Real.pi) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le two_pi_pos.le]
      have h2 : MemLp (deriv φ) 2 (volume.restrict (Ioo 0 (2 * Real.pi))) :=
        hdφ_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
          measurableSet_Ioo Ioo_subset_Icc_self 2
      exact (Lp.memLp (W1p.gradient v)).integrable_mul h2
    have hw_int : IntervalIntegrable (fun s ↦ w s * deriv φ s) volume 0 (2 * Real.pi) :=
      (hw_cont.mul hdφ_cont).intervalIntegrable _ _
    have hinterval_zero : ∫ s in (0 : ℝ)..(2 * Real.pi),
        deriv φ s * (W1p.gradient v s - w s) = 0 := by
      rw [intervalIntegral.integral_congr
        (g := fun s ↦ W1p.gradient v s * deriv φ s - w s * deriv φ s) fun s _ ↦ by ring,
        intervalIntegral.integral_sub hgrad_int hw_int]
      have hel' : (∫ s in (0 : ℝ)..(2 * Real.pi), W1p.gradient v s * deriv φ s) +
          (∫ s in (0 : ℝ)..(2 * Real.pi), f s * φ s) = 0 := by
        simpa only [f, lam, hterm1, hterm2] using hel
      linarith
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 (2 * Real.pi))
      fun x hx ↦ by
        simp only [hdφ_out x fun h ↦ hx ⟨h.1, h.2.le⟩, zero_smul],
      ← intervalIntegral.integral_of_le two_pi_pos.le]
    simpa only [smul_eq_mul] using hinterval_zero
  have hloc : LocallyIntegrableOn (fun x ↦ W1p.gradient v x - w x) (Ioo 0 (2 * Real.pi)) :=
    (W1p.locallyIntegrableOn_gradient v).sub
      (hw_cont.continuousOn.locallyIntegrableOn measurableSet_Ioo)
  obtain ⟨c, hc_ae⟩ := hloc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero hdbr_hyp
  have hgrad_ae : (W1p.gradient v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))]
      fun s ↦ c + w s :=
    hc_ae.mono fun x hx ↦ by dsimp only at hx ⊢; linarith
  -- Construct the `C²` primitive `ψ₀` agreeing with `rep v` on `[0, 2π]`.
  let ψ₀ : ℝ → ℝ := fun t ↦ rep v ⟨0, left_mem_Icc.mpr two_pi_pos.le⟩ +
    ∫ s in (0 : ℝ)..t, (c + w s)
  have hψ₀_deriv : ∀ t : ℝ, HasDerivAt ψ₀ (c + w t) t := fun t ↦ by
    have hcw : Continuous (fun s ↦ c + w s) := continuous_const.add hw_cont
    exact (intervalIntegral.integral_hasDerivAt_right (hcw.intervalIntegrable 0 t)
      (hcw.stronglyMeasurableAtFilter _ _) hcw.continuousAt).const_add _
  have hdψ₀_deriv : ∀ t : ℝ, HasDerivAt (fun u ↦ c + w u) (f t) t :=
    fun t ↦ (hw_deriv t).const_add c
  have hψ₀_eq_rep : ∀ (t : ℝ) (ht : t ∈ Icc 0 (2 * Real.pi)), ψ₀ t = rep v ⟨t, ht⟩ := by
    intro t ht
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub two_pi_pos v
      ⟨0, left_mem_Icc.mpr two_pi_pos.le⟩ ⟨t, ht⟩
    have hint_eq : ∫ s in (0 : ℝ)..t, W1p.gradient v s = ∫ s in (0 : ℝ)..t, (c + w s) := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hgrad_ae)
    simp only [ψ₀, ← hint_eq, hftc, rep]
    ring
  have hψ₀_match : ψ₀ (2 * Real.pi) = ψ₀ 0 := by
    rw [hψ₀_eq_rep (2 * Real.pi) (right_mem_Icc.mpr two_pi_pos.le),
      hψ₀_eq_rep 0 (left_mem_Icc.mpr two_pi_pos.le), hv_mem.1]
  have hdψ₀_match : c + w (2 * Real.pi) = c + w 0 := by rw [hw_2pi, hw_zero]
  have hf_match : f (2 * Real.pi) = f 0 := by
    have hV2 : V (2 * Real.pi) = V 0 := by simpa using hV_per 0
    have hr2 : repExt v (2 * Real.pi) = repExt v 0 := by
      simp only [repExt, projIcc_of_mem two_pi_pos.le (right_mem_Icc.mpr two_pi_pos.le),
        projIcc_of_mem two_pi_pos.le (left_mem_Icc.mpr two_pi_pos.le)]
      exact hv_mem.1.symm
    simp only [f, hV2, hr2]
  -- Glue `ψ₀` by `2π`-periodicity to all of `ℝ`.
  let ψ : ℝ → ℝ := periodicExt (2 * Real.pi) ψ₀
  let ψ₁ : ℝ → ℝ := periodicExt (2 * Real.pi) (fun u ↦ c + w u)
  let ψ₂ : ℝ → ℝ := periodicExt (2 * Real.pi) f
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (ψ₁ s) s :=
    hasDerivAt_periodicExt two_pi_pos (fun t _ ↦ hψ₀_deriv t) hψ₀_match hdψ₀_match
  have hdψ_eq : deriv ψ = ψ₁ := funext fun s ↦ (hψ_deriv s).deriv
  have hψ₁_deriv : ∀ s : ℝ, HasDerivAt ψ₁ (ψ₂ s) s :=
    hasDerivAt_periodicExt two_pi_pos (fun t _ ↦ hdψ₀_deriv t) hdψ₀_match hf_match
  have hddψ_eq : deriv (deriv ψ) = ψ₂ := by rw [hdψ_eq]; exact funext fun s ↦ (hψ₁_deriv s).deriv
  have hψ_ode : ∀ s : ℝ, -deriv (deriv ψ) s + V s * ψ s = lam * ψ s := by
    intro s
    rw [hddψ_eq]
    let k : ℤ := ⌊s / (2 * Real.pi)⌋
    let r : ℝ := s - (k : ℝ) * (2 * Real.pi)
    have hr_mem : r ∈ Icc 0 (2 * Real.pi) :=
      ⟨(mod_mem_Ico two_pi_pos s).1, (mod_mem_Ico two_pi_pos s).2.le⟩
    have hVs : V r = V s := by
      have hs : s = r + k * (2 * Real.pi) := by simp only [r]; ring
      conv_rhs => rw [hs]
      exact (hV_per.int_mul k r).symm
    have hrep_r : repExt v r = ψ₀ r := by
      simp only [repExt, projIcc_of_mem two_pi_pos.le hr_mem, hψ₀_eq_rep r hr_mem]
    have hψ₂_s : ψ₂ s = (V s - lam) * ψ s := by
      change f r = (V s - lam) * ψ₀ r
      simp [f, hVs, hrep_r]
    rw [hψ₂_s]; ring
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun s ↦ (hψ_deriv s).continuousAt
  have hddψ_cont : Continuous (deriv (deriv ψ)) := by
    have heq : deriv (deriv ψ) = fun s ↦ (V s - lam) * ψ s :=
      funext fun s ↦ by linarith [hψ_ode s]
    rw [heq]
    exact (hV_cont.sub continuous_const).mul hψ_cont
  have hψ_c2 : ContDiff ℝ 2 ψ :=
    (contDiff_succ_iff_deriv (n := 1)).mpr
      ⟨fun s ↦ (hψ_deriv s).differentiableAt, by simp,
        (contDiff_succ_iff_deriv (n := 0)).mpr
          ⟨fun s ↦ hdψ_eq ▸ (hψ₁_deriv s).differentiableAt, by simp,
            contDiff_zero.mpr hddψ_cont⟩⟩
  have hψ_nn : ∀ s : ℝ, 0 ≤ ψ s := fun s ↦ by
    have hr := mod_mem_Ico two_pi_pos s
    have hr_mem : s - (⌊s / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) :=
      ⟨hr.1, hr.2.le⟩
    change 0 ≤ ψ₀ _
    rw [hψ₀_eq_rep _ hr_mem]
    exact hv_nn ⟨_, hr_mem⟩
  have hψ_norm : ∫ s in (0 : ℝ)..(2 * Real.pi), ψ s ^ 2 = 1 := by
    have hcongr : ∫ s in (0 : ℝ)..(2 * Real.pi), ψ s ^ 2 =
        ∫ s in (0 : ℝ)..(2 * Real.pi), repExt v s ^ 2 :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le two_pi_pos.le] at hs
        change periodicExt (2 * Real.pi) ψ₀ s ^ 2 = repExt v s ^ 2
        rw [periodicExt_eq_of_mem_Icc two_pi_pos hψ₀_match hs, hψ₀_eq_rep s hs]
        simp only [repExt, projIcc_of_mem two_pi_pos.le hs]
    rw [hcongr, ← norm_value_sq_eq_integral_repExt, hv_mem.2, one_pow]
  have hψ_ne_zero : ∃ s : ℝ, ψ s ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∫ s in (0 : ℝ)..(2 * Real.pi), ψ s ^ 2 = 0 := by simp [hall]
    linarith
  exact ⟨ψ, isPeriodicEigenfunction_iff.mpr
    ⟨hψ_c2, periodicExt_periodic two_pi_pos ψ₀, hψ_ne_zero, hψ_ode⟩, hψ_nn⟩

/-! ### 5. Strict Positivity and Identification of `groundStateEnergy V` -/

private lemma pos_of_nonneg_isPeriodicEigenfunction {V ψ : ℝ → ℝ} {lam : ℝ}
    (hV_cont : Continuous V) (heig : IsPeriodicEigenfunction V lam ψ) (hnn : ∀ s, 0 ≤ ψ s) :
    ∀ s : ℝ, 0 < ψ s := by
  obtain ⟨hψ2, hper, ⟨s_nz, hs_nz⟩, hode⟩ := isPeriodicEigenfunction_iff.mp heig
  have hψ_diff : Differentiable ℝ ψ := hψ2.differentiable (by decide)
  have hdψ_diff : Differentiable ℝ (deriv ψ) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hψ2).2.2.differentiable (by decide)
  intro s₀
  by_contra hle
  have hψ0 : ψ s₀ = 0 := le_antisymm (not_lt.mp hle) (hnn s₀)
  have hdψ0 : deriv ψ s₀ = 0 :=
    ((isMinOn_univ_iff.mpr fun s ↦ hψ0.symm ▸ hnn s).isLocalMin Filter.univ_mem).deriv_eq_zero
  let a : ℝ := s₀ - 2 * Real.pi
  let b : ℝ := s₀ + 2 * Real.pi
  have hsl : ODE.IsSturmLiouvilleSolOn (fun _ ↦ (1 : ℝ)) (fun s ↦ lam - V s) ψ (deriv ψ)
      (Icc a b) := by
    rw [ODE.isSturmLiouvilleSolOn_iff]
    intro t _
    refine ⟨zero_lt_one, by simpa only [div_one] using (hψ_diff t).hasDerivAt.hasDerivWithinAt, ?_⟩
    exact (show deriv (deriv ψ) t = -((lam - V t) * ψ t) by linarith [hode t]) ▸
      (hdψ_diff t).hasDerivAt.hasDerivWithinAt
  have hzero_on := ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn
    continuousOn_const (continuous_const.sub hV_cont).continuousOn hsl
    ⟨by simp only [a]; linarith [two_pi_pos], by simp only [b]; linarith [two_pi_pos]⟩ hψ0 hdψ0
  have hper_shift : Function.Periodic (fun x ↦ ψ (x + s₀)) (2 * Real.pi) := fun x ↦ by
    simpa only [add_right_comm] using hper (x + s₀)
  obtain ⟨t, ht, hψt⟩ := exists_mem_Ico_eq_of_periodic two_pi_pos hper_shift (s_nz - s₀)
  have ht_mem : t + s₀ ∈ Icc a b :=
    ⟨by simp only [a]; linarith [ht.1, two_pi_pos], by simp only [b]; linarith [ht.2]⟩
  have hts : ψ (t + s₀) = ψ s_nz := by simpa only [sub_add_cancel] using hψt
  exact hs_nz (hts ▸ (hzero_on (t + s₀) ht_mem).1)

private lemma lambdaH1_le_groundStateEnergy {V : ℝ → ℝ}
    (hV_cont : Continuous V) (hV_nn : ∀ s, 0 ≤ V s) :
    lambdaH1 V ≤ groundStateEnergy V := by
  rw [groundStateEnergy_def]
  refine le_csInf ⟨energyFunctional V (fun _ ↦ 1), ⟨fun _ ↦ 1, isAdmissibleTest_const_one, rfl⟩⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨hu1, hu_per, hu_pos⟩ := isAdmissibleTest_iff.mp hu
  obtain ⟨U, hU_val, hU_grad⟩ := W1p.exists_of_contDiffOn_Icc two_pi_pos hu1.contDiffOn
  have hrep_U : ∀ (x : ℝ) (hx : x ∈ Icc 0 (2 * Real.pi)), rep U ⟨x, hx⟩ = u x := fun x hx ↦
    W1p.intervalRepresentativeL_apply_eq_of_continuousOn two_pi_pos U
      hu1.continuous.continuousOn hU_val hx
  have hU_per : IsPerH1 U := by
    simp only [IsPerH1, hrep_U 0 (left_mem_Icc.mpr two_pi_pos.le),
      hrep_U (2 * Real.pi) (right_mem_Icc.mpr two_pi_pos.le)]
    simpa using (hu_per 0).symm
  have hU_val_sq : ‖W1p.value U‖ ^ 2 = ∫ s in (0 : ℝ)..(2 * Real.pi), u s ^ 2 := by
    rw [norm_value_sq_eq_integral_repExt]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le two_pi_pos.le] at hs
      simp only [repExt, projIcc_of_mem two_pi_pos.le hs, hrep_U s hs]
  have hU_grad_sq : ‖W1p.gradient U‖ ^ 2 = ∫ s in (0 : ℝ)..(2 * Real.pi), deriv u s ^ 2 := by
    rw [norm_gradient_sq_eq_integral, intervalIntegral.integral_of_le two_pi_pos.le,
      intervalIntegral.integral_of_le two_pi_pos.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hU_grad.mono fun _ hx ↦ congrArg (· ^ 2) hx)
  have hU_pot : h1Pot V U = ∫ s in (0 : ℝ)..(2 * Real.pi), V s * u s ^ 2 :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le two_pi_pos.le] at hs
      simp only [repExt, projIcc_of_mem two_pi_pos.le hs, hrep_U s hs]
  have hi1 : IntervalIntegrable (fun s ↦ deriv u s ^ 2) volume 0 (2 * Real.pi) :=
    ((hu1.continuous_deriv (by decide)).pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun s ↦ V s * u s ^ 2) volume 0 (2 * Real.pi) :=
    (hV_cont.mul (hu1.continuous.pow 2)).intervalIntegrable _ _
  have hU_E : h1Energy V U = ∫ s in (0 : ℝ)..(2 * Real.pi), (deriv u s ^ 2 + V s * u s ^ 2) := by
    rw [h1Energy, hU_grad_sq, hU_pot, ← intervalIntegral.integral_add hi1 hi2]
  have hle := lambdaH1_mul_norm_value_sq_le hV_nn hU_per
  rw [hU_val_sq, hU_E] at hle
  rw [energyFunctional_def, le_div_iff₀ hu_pos]
  exact hle

/-- **Existence of a strictly positive $C^2$ $2\pi$-periodic ground state.** For any continuous,
nonnegative, $2\pi$-periodic potential $V : \mathbb{R} \to \mathbb{R}$, the periodic Schrödinger
operator $-d^2/ds^2 + V(s)$ admits a strictly positive $C^2$ $2\pi$-periodic eigenfunction $\psi$
with eigenvalue `groundStateEnergy V`, which is an admissible test function attaining
`energyFunctional V ψ = groundStateEnergy V`. -/
theorem exists_pos_groundState {V : ℝ → ℝ}
    (hV_cont : Continuous V) (hV_per : Function.Periodic V (2 * Real.pi))
    (hV_nn : ∀ s, 0 ≤ V s) :
    ∃ ψ : ℝ → ℝ, IsPeriodicEigenfunction V (groundStateEnergy V) ψ ∧
      (∀ s, 0 < ψ s) ∧ IsAdmissibleTest ψ ∧ energyFunctional V ψ = groundStateEnergy V := by
  obtain ⟨ψ, heig, hnn⟩ := exists_nonneg_eigenfunction_lambdaH1 hV_cont hV_per hV_nn
  have hpos : ∀ s, 0 < ψ s := pos_of_nonneg_isPeriodicEigenfunction hV_cont heig hnn
  have hlam_eq : lambdaH1 V = groundStateEnergy V :=
    le_antisymm (lambdaH1_le_groundStateEnergy hV_cont hV_nn)
      (groundStateEnergy_le_of_isPeriodicEigenfunction hV_cont hV_nn heig)
  rw [hlam_eq] at heig
  exact ⟨ψ, heig, hpos, isAdmissibleTest_of_isPeriodicEigenfunction heig,
    energyFunctional_eq_of_isPeriodicEigenfunction hV_cont heig⟩

end Papers.arxiv_2504_20229
