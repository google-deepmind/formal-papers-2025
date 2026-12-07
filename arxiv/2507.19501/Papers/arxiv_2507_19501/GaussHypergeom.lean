module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Juan Carlos Cortés, "On the
   dual valued generalized hypergeometric function and its special cases", arXiv:2507.19501
   (v1), https://arxiv.org/abs/2507.19501. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19501.GeneralizedHypergeomODE

import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Dual-Valued Gauss Hypergeometric Function `{}_2F_1`: Series, ODEs, Derivatives, and Contiguity

Formalization of Section 7 (`Special cases`,
`{}_2F_1(\widehat{a}_1, \widehat{a}_2; \widehat{b}_1; \widehat{x})`, TeX L556, L633–665) of
Dwivedi and Cortés, *On the dual valued generalized hypergeometric function and its special cases*
(`arXiv:2507.19501v1`). Euler integrals, unit-argument summation, Pfaff and Euler transformations,
and formalization-note counterexamples continue in `GaussHypergeomIntegral` and
`GaussHypergeomTransform`.

## Main declarations

* `Papers.«arxiv-2507.19501».dualGauss`:
  `{}_2F_1(\widehat{a}_1, \widehat{a}_2; \widehat{b}_1; \widehat{x})` (Eq. (7.3)), with
  `dualGauss_def`, `dualGauss_fst`, `dualGauss_snd`, `dualGauss_zero`, `dualGauss_comm`, and
  `dualGauss_isDualPowerSeriesConvOn`.
* `Papers.«arxiv-2507.19501».dualGauss_absConv_of_lt`,
  `Papers.«arxiv-2507.19501».dualGauss_absConv_unit_circle_of_snd_eq_zero`,
  `Papers.«arxiv-2507.19501».dualGauss_absConv_unit_circle`: open-disk and unit-circle convergence.
* `Papers.«arxiv-2507.19501».dualGauss_theta_ode`, `Papers.«arxiv-2507.19501».dualGauss_ode`:
  Euler-operator and second-order Gauss dual ODEs.
* `Papers.«arxiv-2507.19501».iteratedDualDeriv_dualGauss`,
  `Papers.«arxiv-2507.19501».iteratedDualDeriv_dualPowDual_mul_dualGauss_left`,
  `Papers.«arxiv-2507.19501».iteratedDualDeriv_dualPowDual_mul_dualGauss_right`,
  `Papers.«arxiv-2507.19501».iteratedDualDeriv_dualPowDual_mul_dualGauss_bot`: all four `r`-th
  order differential formulas.
* `Papers.«arxiv-2507.19501».dualGauss_contig_one`,
  `Papers.«arxiv-2507.19501».dualGauss_contig_two`,
  `Papers.«arxiv-2507.19501».dualGauss_contig_three`,
  `Papers.«arxiv-2507.19501».dualGauss_contig_four`,
  `Papers.«arxiv-2507.19501».dualGauss_contig_five`: all five contiguous relations.

## Source correspondence

* Section 7 (`Special cases`, `arXiv:2507.19501v1`, TeX L556, L633–665): Eq. (7.3) (`dualGauss`),
  convergence (L635), ODEs (L637, L641), four differential formulas (L647–653), and five contiguous
  relations (L657–665).
-/

public section

namespace Papers.arxiv_2507_19501

open Real TrivSqZeroExt Filter Polynomial
open scoped DualNumber Nat Topology BigOperators

private lemma dualHypergeom_def {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (x : DualNumber ℝ) :
    dualHypergeom a b x =
      inl (∑' k : ℕ, (dualHypergeomCoeff a b k * x ^ k).fst) +
        inr (∑' k : ℕ, (dualHypergeomCoeff a b k * x ^ k).snd) := rfl

private lemma dualThetaShift_def (c : DualNumber ℝ) (F : DualNumber ℝ → DualNumber ℝ)
    (x : DualNumber ℝ) :
    dualThetaShift c F x = dualThetaOp F x + c * F x := rfl

private lemma dualThetaProd_nil (F : DualNumber ℝ → DualNumber ℝ) (x : DualNumber ℝ) :
    dualThetaProd [] F x = F x := rfl

private lemma dualThetaProd_cons (c : DualNumber ℝ) (cs : List (DualNumber ℝ))
    (F : DualNumber ℝ → DualNumber ℝ) (x : DualNumber ℝ) :
    dualThetaProd (c :: cs) F x = dualThetaShift c (dualThetaProd cs F) x := rfl

/-! ### 1. Definition, Symmetry, and Regions of Convergence -/

/-- Dual-valued Gauss hypergeometric function
`{}_2F_1(\widehat{a}_1, \widehat{a}_2; \widehat{b}_1; \widehat{x})` (Eq. (7.3)). -/
@[expose] noncomputable def dualGauss (a₁ a₂ b₁ x : DualNumber ℝ) : DualNumber ℝ :=
  dualHypergeom ![a₁, a₂] ![b₁] x

theorem dualGauss_def (a₁ a₂ b₁ x : DualNumber ℝ) :
    dualGauss a₁ a₂ b₁ x = dualHypergeom ![a₁, a₂] ![b₁] x := rfl

@[simp]
theorem dualGauss_fst (a₁ a₂ b₁ x : DualNumber ℝ) :
    (dualGauss a₁ a₂ b₁ x).fst = ∑' k : ℕ, (dualHypergeomCoeff ![a₁, a₂] ![b₁] k * x ^ k).fst :=
  dualHypergeom_fst ![a₁, a₂] ![b₁] x

@[simp]
theorem dualGauss_snd (a₁ a₂ b₁ x : DualNumber ℝ) :
    (dualGauss a₁ a₂ b₁ x).snd = ∑' k : ℕ, (dualHypergeomCoeff ![a₁, a₂] ![b₁] k * x ^ k).snd :=
  dualHypergeom_snd ![a₁, a₂] ![b₁] x

@[simp]
theorem dualGauss_zero (a₁ a₂ b₁ : DualNumber ℝ) : dualGauss a₁ a₂ b₁ 0 = 1 :=
  dualHypergeom_zero ![a₁, a₂] ![b₁]

/-- Symmetry in the two upper parameters:
`{}_2F_1(\widehat{a}_1, \widehat{a}_2; \widehat{b}_1; \widehat{x}) =
 {}_2F_1(\widehat{a}_2, \widehat{a}_1; \widehat{b}_1; \widehat{x})`. -/
theorem dualGauss_comm (a₁ a₂ b₁ x : DualNumber ℝ) :
    dualGauss a₁ a₂ b₁ x = dualGauss a₂ a₁ b₁ x := by
  have hcoeff : ∀ k : ℕ,
      dualHypergeomCoeff ![a₁, a₂] ![b₁] k = dualHypergeomCoeff ![a₂, a₁] ![b₁] k := fun k ↦ by
    simp only [dualHypergeomCoeff_def, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  simp only [dualGauss, dualHypergeom_def, hcoeff]

/-- Componentwise power-series convergence of `dualGauss` on `{x : dualAbs x < 1}`. -/
theorem dualGauss_isDualPowerSeriesConvOn (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) :
    IsDualPowerSeriesConvOn (dualHypergeomCoeff ![a₁, a₂] ![b₁]) 1 :=
  dualHypergeom_isDualPowerSeriesConvOn_of_eq_succ ![a₁, a₂] ![b₁]
    fun j m ↦ Fin.cases (hb m) (fun i ↦ Fin.elim0 i) j

/-- Open-disk absolute convergence of `{}_2F_1` (Section 7, L635). -/
theorem dualGauss_absConv_of_lt (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    IsDualHypergeomAbsConv ![a₁, a₂] ![b₁] x :=
  dualHypergeom_absConv_of_eq_succ_of_lt ![a₁, a₂] ![b₁]
    (fun j m ↦ Fin.cases (hb m) (fun i ↦ Fin.elim0 i) j) hx

private lemma gauss_param_sum_lt (a₁ a₂ b₁ : DualNumber ℝ) {c : ℝ}
    (hlt : a₁.fst + a₂.fst + c < b₁.fst) :
    c < (∑ j : Fin 1, (![b₁] j).fst) - ∑ i : Fin 2, (![a₁, a₂] i).fst := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero]
  linarith

/-- Unit-circle absolute convergence of `{}_2F_1` when `x.snd = 0` (Section 7, L635). -/
theorem dualGauss_absConv_unit_circle_of_snd_eq_zero (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : dualAbs x = 1)
    (hxs : x.snd = 0) (hlt : a₁.fst + a₂.fst < b₁.fst) :
    IsDualHypergeomAbsConv ![a₁, a₂] ![b₁] x :=
  dualHypergeom_absConv_unit_circle_of_snd_eq_zero ![a₁, a₂] ![b₁]
    (fun j m ↦ Fin.cases (hb m) (fun i ↦ Fin.elim0 i) j) hx hxs
    (by have := gauss_param_sum_lt a₁ a₂ b₁ (c := 0) (by linarith); linarith)

/-- Unit-circle absolute convergence of `{}_2F_1` for general dual `x` (Section 7, L635). -/
theorem dualGauss_absConv_unit_circle (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : dualAbs x = 1)
    (hlt : a₁.fst + a₂.fst + 1 < b₁.fst) :
    IsDualHypergeomAbsConv ![a₁, a₂] ![b₁] x :=
  dualHypergeom_absConv_unit_circle ![a₁, a₂] ![b₁]
    (fun j m ↦ Fin.cases (hb m) (fun i ↦ Fin.elim0 i) j) hx (gauss_param_sum_lt a₁ a₂ b₁ hlt)

/-! ### 2. Dual Gauss Differential Equations (Eqs. (7.12)–(7.13), L637 & L641) -/

/-- Euler-operator form of the dual Gauss hypergeometric differential equation (TeX L637):
`[\widehat{\theta}(\widehat{\theta} + \widehat{b}_1 - 1) -
  \widehat{x}(\widehat{\theta} + \widehat{a}_1)(\widehat{\theta} + \widehat{a}_2)]
 {}_2F_1(\widehat{a}_1, \widehat{a}_2; \widehat{b}_1; \widehat{x}) = 0`. -/
theorem dualGauss_theta_ode (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    dualThetaOp (dualThetaShift (b₁ - 1) (dualGauss a₁ a₂ b₁)) x -
      x * dualThetaShift a₁ (dualThetaShift a₂ (dualGauss a₁ a₂ b₁)) x = 0 := by
  have h := dualHypergeom_ode ![a₁, a₂] ![b₁]
    (fun j m ↦ Fin.cases (hb m) (fun i ↦ Fin.elim0 i) j)
    (dualGauss_isDualPowerSeriesConvOn a₁ a₂ b₁ hb) hx
  change dualThetaOp (dualThetaShift (b₁ - 1) (dualHypergeom ![a₁, a₂] ![b₁])) x -
    x * dualThetaShift a₁ (dualThetaShift a₂ (dualHypergeom ![a₁, a₂] ![b₁])) x = 0
  simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, dualThetaProd_cons] at h
  exact h

private lemma isDualDiffAt_dualGauss (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    IsDualDiffAt (dualGauss a₁ a₂ b₁) x :=
  isDualDiffAt_dualPowerSeries (dualGauss_isDualPowerSeriesConvOn a₁ a₂ b₁ hb) hx

private lemma isDualDiffAt_dualDeriv_dualGauss (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    IsDualDiffAt (dualDeriv (dualGauss a₁ a₂ b₁)) x := by
  have hconv := dualGauss_isDualPowerSeriesConvOn a₁ a₂ b₁ hb
  have hball : ∀ᶠ y in 𝓝 x.fst, |y| < 1 :=
    continuous_abs.continuousAt.tendsto.eventually (gt_mem_nhds (by simpa [dualAbs_def] using hx))
  exact (isDualDiffAt_congr_eventuallyEq (hball.mono fun y hy ↦
    dualDeriv_dualPowerSeries hconv (by simpa [dualAbs_def] using hy))).mpr
    (isDualDiffAt_dualPowerSeries hconv.shift_deriv hx)

private lemma dualGauss_ode_of_fst_ne_zero (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : dualAbs x < 1)
    (hx0 : x.fst ≠ 0) :
    x * (1 - x) * iteratedDualDeriv 2 (dualGauss a₁ a₂ b₁) x +
      (b₁ - (1 + a₁ + a₂) * x) * dualDeriv (dualGauss a₁ a₂ b₁) x -
      a₁ * a₂ * dualGauss a₁ a₂ b₁ x = 0 := by
  set F := dualGauss a₁ a₂ b₁
  have hshift_eq : ∀ (c y : DualNumber ℝ), dualAbs y < 1 →
      dualDeriv (dualThetaShift c F) y =
        y * iteratedDualDeriv 2 F y + (1 + c) * dualDeriv F y := fun c y hy ↦ by
    have hF := isDualDiffAt_dualGauss a₁ a₂ b₁ hb hy
    have hdF := isDualDiffAt_dualDeriv_dualGauss a₁ a₂ b₁ hb hy
    have heq : dualThetaShift c F = fun z ↦ id z * dualDeriv F z + c * F z := by
      funext z; simp [dualThetaShift_def, dualThetaOp_def]
    rw [heq, dualDeriv_add ((isDualDiffAt_id y).mul hdF) ((isDualDiffAt_const c y).mul hF),
      dualDeriv_mul (isDualDiffAt_id y) hdF, dualDeriv_id,
      dualDeriv_mul (isDualDiffAt_const c y) hF, dualDeriv_const, zero_mul, zero_add]
    simp only [id_eq]
    change 1 * dualDeriv F y + y * iteratedDualDeriv 2 F y + c * dualDeriv F y = _
    ring
  have htheta := dualGauss_theta_ode a₁ a₂ b₁ hb hx
  change dualThetaOp (dualThetaShift (b₁ - 1) F) x -
    x * dualThetaShift a₁ (dualThetaShift a₂ F) x = 0 at htheta
  rw [dualThetaOp_def, hshift_eq (b₁ - 1) x hx, dualThetaShift_def, dualThetaOp_def,
    hshift_eq a₂ x hx, dualThetaShift_def, dualThetaOp_def] at htheta
  have hmul : x * (x * (1 - x) * iteratedDualDeriv 2 F x +
      (b₁ - (1 + a₁ + a₂) * x) * dualDeriv F x - a₁ * a₂ * F x) = 0 := by
    linear_combination htheta
  have h1 := congrArg (x⁻¹ * ·) hmul
  rw [← mul_assoc, inv_mul_of_fst_ne_zero hx0, one_mul, mul_zero] at h1
  exact h1

private lemma continuousAt_dualPowerSeries_parts {d : ℕ → DualNumber ℝ} {R : ℝ}
    (hd : IsDualPowerSeriesConvOn d R) (s : ℝ) {t₀ : ℝ} (ht₀ : |t₀| < R) :
    ContinuousAt (fun t : ℝ ↦ (dualPowerSeries d (inl t + inr s)).fst) t₀ ∧
      ContinuousAt (fun t : ℝ ↦ (dualPowerSeries d (inl t + inr s)).snd) t₀ := by
  obtain ⟨u, v, hu, hu', hv, hF⟩ := isDualDiffAt_dualPowerSeries hd
    (x := inl t₀ + inr s) (by simpa [dualAbs_def] using ht₀)
  simp only [fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add]
    at hu hu' hv hF
  exact ⟨hu.self_of_nhds.continuousAt.congr (hF.mono fun t ht ↦ by
      have h := congr_arg fst ht
      simp only [fst_add, fst_inl, fst_inr, add_zero] at h
      exact h.symm),
    (hv.continuousAt.add (continuousAt_const.mul hu'.continuousAt)).congr (hF.mono fun t ht ↦ by
      have h := congr_arg snd ht
      simp only [snd_add, snd_inl, snd_inr, zero_add] at h
      exact h.symm)⟩

/-- Second-order dual Gauss hypergeometric differential equation (TeX L641):
`\widehat{x}(1 - \widehat{x}) z'' + [\widehat{b}_1 - (1 + \widehat{a}_1 + \widehat{a}_2)
 \widehat{x}] z' - \widehat{a}_1 \widehat{a}_2 z = 0` for `dualAbs x < 1`. -/
theorem dualGauss_ode (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    x * (1 - x) * iteratedDualDeriv 2 (dualGauss a₁ a₂ b₁) x +
      (b₁ - (1 + a₁ + a₂) * x) * dualDeriv (dualGauss a₁ a₂ b₁) x -
      a₁ * a₂ * dualGauss a₁ a₂ b₁ x = 0 := by
  by_cases hx0 : x.fst ≠ 0
  · exact dualGauss_ode_of_fst_ne_zero a₁ a₂ b₁ hb hx hx0
  · push Not at hx0
    set F := dualGauss a₁ a₂ b₁
    have hF_ps : F = dualPowerSeries (dualHypergeomCoeff ![a₁, a₂] ![b₁]) := rfl
    have hconv := dualGauss_isDualPowerSeriesConvOn a₁ a₂ b₁ hb
    let L : DualNumber ℝ → DualNumber ℝ := fun y ↦
      y * (1 - y) * iteratedDualDeriv 2 F y +
        (b₁ - (1 + a₁ + a₂) * y) * dualDeriv F y - a₁ * a₂ * F y
    have hball : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < 1 :=
      continuous_abs.continuousAt.tendsto.eventually (gt_mem_nhds (by simp))
    have hc0 := continuousAt_dualPowerSeries_parts hconv x.snd (t₀ := 0) (by norm_num)
    have hc1 := continuousAt_dualPowerSeries_parts hconv.shift_deriv x.snd (t₀ := 0) (by norm_num)
    have hc2 := continuousAt_dualPowerSeries_parts hconv.shift_deriv.shift_deriv x.snd
      (t₀ := 0) (by norm_num)
    have hd1_eq : ∀ᶠ t in 𝓝 (0 : ℝ),
        dualPowerSeries (fun k ↦ dualHypergeomCoeff ![a₁, a₂] ![b₁] (k + 1) *
          inl ((k + 1 : ℕ) : ℝ)) (inl t + inr x.snd) = dualDeriv F (inl t + inr x.snd) :=
      hball.mono fun t ht ↦ by
        rw [hF_ps, dualDeriv_dualPowerSeries hconv (by simpa [dualAbs_def] using ht)]
    have hd2_eq : ∀ᶠ t in 𝓝 (0 : ℝ),
        dualPowerSeries (fun k ↦ dualHypergeomCoeff ![a₁, a₂] ![b₁] (k + 1 + 1) *
          inl ((k + 1 + 1 : ℕ) : ℝ) * inl ((k + 1 : ℕ) : ℝ)) (inl t + inr x.snd) =
        iteratedDualDeriv 2 F (inl t + inr x.snd) :=
      hball.mono fun t ht ↦ by
        rw [hF_ps, iteratedDualDeriv_dualPowerSeries 2 hconv (by simpa [dualAbs_def] using ht)]
        congr 2; funext k
        rw [show k + 2 = k + 1 + 1 by omega, Nat.descFactorial_succ, Nat.descFactorial_one,
          show k + 1 + 1 - 1 = k + 1 by omega, Nat.cast_mul, inl_mul]; ring
    have hc0_fst : ContinuousAt (fun t : ℝ ↦ (F (inl t + inr x.snd)).fst) 0 := hc0.1
    have hc0_snd : ContinuousAt (fun t : ℝ ↦ (F (inl t + inr x.snd)).snd) 0 := hc0.2
    have hc1_fst := hc1.1.congr (hd1_eq.mono fun _ h ↦ congrArg fst h)
    have hc1_snd := hc1.2.congr (hd1_eq.mono fun _ h ↦ congrArg snd h)
    have hc2_fst := hc2.1.congr (hd2_eq.mono fun _ h ↦ congrArg fst h)
    have hc2_snd := hc2.2.congr (hd2_eq.mono fun _ h ↦ congrArg snd h)
    have hcont_fst : ContinuousAt (fun t : ℝ ↦ (L (inl t + inr x.snd)).fst) 0 := by
      rw [show (fun t : ℝ ↦ (L (inl t + inr x.snd)).fst) = fun t : ℝ ↦
          t * (1 - t) * (iteratedDualDeriv 2 F (inl t + inr x.snd)).fst +
            (b₁.fst - (1 + a₁.fst + a₂.fst) * t) * (dualDeriv F (inl t + inr x.snd)).fst -
            a₁.fst * a₂.fst * (F (inl t + inr x.snd)).fst by funext t; simp [L]]
      fun_prop
    have hcont_snd : ContinuousAt (fun t : ℝ ↦ (L (inl t + inr x.snd)).snd) 0 := by
      rw [show (fun t : ℝ ↦ (L (inl t + inr x.snd)).snd) = fun t : ℝ ↦
          (t * (1 - t) * (iteratedDualDeriv 2 F (inl t + inr x.snd)).snd +
            (x.snd * (1 - t) - t * x.snd) * (iteratedDualDeriv 2 F (inl t + inr x.snd)).fst) +
          ((b₁.fst - (1 + a₁.fst + a₂.fst) * t) * (dualDeriv F (inl t + inr x.snd)).snd +
            (b₁.snd - ((a₁.snd + a₂.snd) * t + (1 + a₁.fst + a₂.fst) * x.snd)) *
              (dualDeriv F (inl t + inr x.snd)).fst) -
          (a₁.fst * a₂.fst * (F (inl t + inr x.snd)).snd +
            (a₁.fst * a₂.snd + a₁.snd * a₂.fst) * (F (inl t + inr x.snd)).fst) by
          funext t; simp [L]; ring]
      fun_prop
    have hseq_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    have hseq_zero : ∀ n : ℕ, L (inl (((n : ℝ) + 2)⁻¹) + inr x.snd) = 0 := fun n ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      exact dualGauss_ode_of_fst_ne_zero a₁ a₂ b₁ hb
        (by simp [dualAbs_def, abs_of_pos (inv_pos.mpr hn_pos),
          inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (n : ℝ) + 2)])
        (by simp [hn_pos.ne'])
    have hx_eq : x = inl 0 + inr x.snd := by conv_lhs => rw [dual_eq_inl_add_inr x, hx0]
    change L x = 0; rw [hx_eq]
    apply TrivSqZeroExt.ext
    · exact tendsto_nhds_unique (hcont_fst.tendsto.comp hseq_lim)
        (tendsto_const_nhds.congr fun n ↦ congrArg fst (hseq_zero n).symm)
    · exact tendsto_nhds_unique (hcont_snd.tendsto.comp hseq_lim)
        (tendsto_const_nhds.congr fun n ↦ congrArg snd (hseq_zero n).symm)

/-! ### 3. Four Differential Formulas for `{}_2F_1` (TeX L647–653) -/

/-- First differential formula for `{}_2F_1` (TeX L647):
`\left(\frac{d}{d\widehat{x}}\right)^r
  {}_2F_1(\widehat{a}_1, \widehat{a}_2; \widehat{b}_1; \widehat{x})
 = \frac{(\widehat{a}_1)_r (\widehat{a}_2)_r}{(\widehat{b}_1)_r}
   {}_2F_1(\widehat{a}_1 + r, \widehat{a}_2 + r; \widehat{b}_1 + r; \widehat{x})`. -/
theorem iteratedDualDeriv_dualGauss (r : ℕ) (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    iteratedDualDeriv r (dualGauss a₁ a₂ b₁) x =
      ((ascPochhammer (DualNumber ℝ) r).eval a₁ *
        (ascPochhammer (DualNumber ℝ) r).eval a₂ *
        ((ascPochhammer (DualNumber ℝ) r).eval b₁)⁻¹) *
        dualGauss (a₁ + r) (a₂ + r) (b₁ + r) x := by
  have hbr : ∀ m : ℕ, (b₁ + (r : DualNumber ℝ)).fst ≠ -(m : ℝ) := fun m h ↦ by
    have := hb (m + r); simp only [dual_fst_add, fst_natCast] at h; push_cast at this
    exact this (by linarith)
  have hshift_a : (fun i : Fin 2 ↦ ![a₁, a₂] i + (r : DualNumber ℝ)) = ![a₁ + r, a₂ + r] := by
    ext i <;> fin_cases i <;> simp
  have hshift_b : (fun j : Fin 1 ↦ ![b₁] j + (r : DualNumber ℝ)) = ![b₁ + r] := by
    ext j <;> fin_cases j <;> simp
  have habs' : IsDualHypergeomAbsConv (fun i : Fin 2 ↦ ![a₁, a₂] i + (r : DualNumber ℝ))
      (fun j : Fin 1 ↦ ![b₁] j + (r : DualNumber ℝ)) x := by
    rw [hshift_a, hshift_b]; exact dualGauss_absConv_of_lt (a₁ + r) (a₂ + r) (b₁ + r) hbr hx
  have h := iteratedDualDeriv_dualHypergeom r ![a₁, a₂] ![b₁]
    (fun j m ↦ Fin.cases (hb m) (fun i ↦ Fin.elim0 i) j)
    (dualGauss_isDualPowerSeriesConvOn a₁ a₂ b₁ hb) hx habs'
  rw [hshift_a, hshift_b] at h
  change iteratedDualDeriv r (dualHypergeom ![a₁, a₂] ![b₁]) x = _
  simpa [dualGauss_def, Fin.prod_univ_two, Fin.prod_univ_one] using h

private lemma dualPowDual_eq_mul_sub_one {x : DualNumber ℝ} (hx : 0 < x.fst) (c : DualNumber ℝ) :
    dualPowDual x c = x * dualPowDual x (c - 1) := by
  have h1 : dualPowDual x 1 = x := by ext <;> simp [mul_div_cancel₀ _ hx.ne']
  rw [dualPowDual_eq_dualExp hx c, show c * dualLog x = 1 * dualLog x + (c - 1) * dualLog x by ring,
    dualExp_add, ← dualPowDual_eq_dualExp hx 1, ← dualPowDual_eq_dualExp hx (c - 1), h1]

private lemma isDualDiffAt_dualPowDual_const {x : DualNumber ℝ} (hx : 0 < x.fst)
    (c : DualNumber ℝ) : IsDualDiffAt (fun y ↦ dualPowDual y c) x := by
  have hpos : ∀ᶠ t in 𝓝 x.fst, 0 < t := Ioi_mem_nhds hx
  have hdu : deriv (fun t : ℝ ↦ t ^ c.fst) =ᶠ[𝓝 x.fst] fun t : ℝ ↦ c.fst * t ^ (c.fst - 1) :=
    hpos.mono fun t ht ↦ by
      simpa using ((hasDerivAt_id t).rpow_const (p := c.fst) (Or.inl ht.ne')).deriv
  refine ⟨fun t ↦ t ^ c.fst, fun t ↦ t ^ c.fst * (c.snd * Real.log t),
    hpos.mono fun t ht ↦ Real.differentiableAt_rpow_const_of_ne _ ht.ne',
    ((Real.differentiableAt_rpow_const_of_ne _ hx.ne').const_mul c.fst).congr_of_eventuallyEq hdu,
    (Real.differentiableAt_rpow_const_of_ne _ hx.ne').mul
      ((Real.differentiableAt_log hx.ne').const_mul c.snd),
    (hpos.and hdu).mono fun t ⟨ht, hdt⟩ ↦ ?_⟩
  ext
  · simp
  · simp only [dualPowDual_snd, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr,
      zero_add, hdt, Real.rpow_sub_one ht.ne']
    field_simp [ht.ne']; ring

private lemma dualDeriv_dualPowDual_const {x : DualNumber ℝ} (hx : 0 < x.fst)
    (c : DualNumber ℝ) : dualDeriv (fun y ↦ dualPowDual y c) x = c * dualPowDual x (c - 1) := by
  have hpos : ∀ᶠ t in 𝓝 x.fst, 0 < t := Ioi_mem_nhds hx
  have h1 : (fun t ↦ (dualPowDual (inl t + inr x.snd) c).fst) =ᶠ[𝓝 x.fst]
      fun t : ℝ ↦ t ^ c.fst := hpos.mono fun t _ ↦ by simp
  have h2 : (fun t ↦ (dualPowDual (inl t + inr x.snd) c).snd) =ᶠ[𝓝 x.fst]
      fun t : ℝ ↦ c.fst * x.snd * t ^ (c.fst - 1) + c.snd * (t ^ c.fst * Real.log t) :=
    hpos.mono fun t ht ↦ by
      simp only [dualPowDual_snd, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr,
        zero_add, Real.rpow_sub_one ht.ne']
      field_simp [ht.ne']
  have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ c.fst) (c.fst * x.fst ^ (c.fst - 1)) x.fst := by
    simpa using (hasDerivAt_id x.fst).rpow_const (p := c.fst) (Or.inl hx.ne')
  have hd2a : HasDerivAt (fun t : ℝ ↦ c.fst * x.snd * t ^ (c.fst - 1))
      (c.fst * x.snd * ((c.fst - 1) * x.fst ^ (c.fst - 2))) x.fst := by
    have h := (hasDerivAt_id x.fst).rpow_const (p := c.fst - 1) (Or.inl hx.ne')
    rw [show c.fst - 1 - 1 = c.fst - 2 by ring] at h; simpa using h.const_mul (c.fst * x.snd)
  have hd2 : HasDerivAt
      (fun t : ℝ ↦ c.fst * x.snd * t ^ (c.fst - 1) + c.snd * (t ^ c.fst * Real.log t))
      (c.fst * x.snd * ((c.fst - 1) * x.fst ^ (c.fst - 2)) +
        c.snd * (c.fst * x.fst ^ (c.fst - 1) * Real.log x.fst + x.fst ^ c.fst * x.fst⁻¹))
      x.fst := by
    convert hd2a.add ((hd1.mul (Real.hasDerivAt_log hx.ne')).const_mul c.snd) using 1
  ext
  · rw [dualDeriv_fst, h1.deriv_eq, hd1.deriv]; simp
  · rw [dualDeriv_snd, h2.deriv_eq, hd2.deriv]
    simp only [dual_snd_mul, dualPowDual_fst, dualPowDual_snd, dual_fst_sub, dual_snd_sub,
      fst_one, snd_one, sub_zero, show c.fst - 2 = (c.fst - 1) - 1 by ring,
      Real.rpow_sub_one hx.ne']
    field_simp [hx.ne']; ring

private lemma iteratedDualDeriv_succ_right (r : ℕ) (F : DualNumber ℝ → DualNumber ℝ)
    (x : DualNumber ℝ) :
    iteratedDualDeriv (r + 1) F x = iteratedDualDeriv r (dualDeriv F) x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ihr =>
    rw [iteratedDualDeriv_succ, iteratedDualDeriv_succ]; exact dualDeriv_congr (fun y ↦ ihr y) x

private lemma iteratedDualDeriv_congr_eventuallyEq (r : ℕ) {F G : DualNumber ℝ → DualNumber ℝ}
    {x : DualNumber ℝ} (h : ∀ᶠ t in 𝓝 x.fst, F (inl t + inr x.snd) = G (inl t + inr x.snd)) :
    iteratedDualDeriv r F x = iteratedDualDeriv r G x := by
  induction r generalizing x with
  | zero => have h0 := h.self_of_nhds; rwa [← dual_eq_inl_add_inr x] at h0
  | succ r ihr =>
    rw [iteratedDualDeriv_succ, iteratedDualDeriv_succ]
    refine dualDeriv_congr_eventuallyEq ?_
    filter_upwards [eventually_eventually_nhds.mpr h] with t ht
    exact ihr (x := inl t + inr x.snd) (by simpa using ht)

private lemma dualDeriv_dualPowDual_mul_dualPowerSeries (c : DualNumber ℝ) (m : ℕ)
    {d : ℕ → DualNumber ℝ} {R : ℝ} (hd : IsDualPowerSeriesConvOn d R)
    {x : DualNumber ℝ} (hx0 : 0 < x.fst) (hxR : dualAbs x < R) :
    dualDeriv (fun y ↦ dualPowDual y (c + (m : DualNumber ℝ)) * dualPowerSeries d y) x =
      dualPowDual x (c + (m : DualNumber ℝ) - 1) *
        dualPowerSeries (fun k ↦ d k * (c + ((m + k : ℕ) : DualNumber ℝ))) x := by
  have hsh := dualThetaShift_dualPowerSeries (c + (m : DualNumber ℝ)) hd hxR
  simp only [dualThetaShift_def, dualThetaOp_def] at hsh
  have hsum_eq : dualPowerSeries (fun k ↦ d k * (inl (k : ℝ) + (c + (m : DualNumber ℝ)))) x =
      dualPowerSeries (fun k ↦ d k * (c + ((m + k : ℕ) : DualNumber ℝ))) x := by
    congr 1; funext k; rw [TrivSqZeroExt.inl_natCast, Nat.cast_add]; ring
  rw [dualDeriv_mul (isDualDiffAt_dualPowDual_const hx0 (c + (m : DualNumber ℝ)))
      (isDualDiffAt_dualPowerSeries hd hxR),
    dualDeriv_dualPowDual_const hx0 (c + (m : DualNumber ℝ)),
    dualPowDual_eq_mul_sub_one hx0 (c + (m : DualNumber ℝ)), ← hsum_eq, ← hsh]
  ring

private lemma iteratedDualDeriv_dualPowDual_mul_dualPowerSeries (r : ℕ) (c : DualNumber ℝ)
    {d : ℕ → DualNumber ℝ} {R : ℝ} (hd : IsDualPowerSeriesConvOn d R)
    {x : DualNumber ℝ} (hx0 : 0 < x.fst) (hxR : dualAbs x < R) :
    iteratedDualDeriv r
        (fun y ↦ dualPowDual y (c + (r : DualNumber ℝ) - 1) * dualPowerSeries d y) x =
      dualPowDual x (c - 1) *
        dualPowerSeries (fun k ↦ d k * (ascPochhammer (DualNumber ℝ) r).eval (c + k)) x := by
  induction r generalizing d x with
  | zero => simp
  | succ r ihr =>
    have hnhds : ∀ᶠ t in 𝓝 x.fst, 0 < t ∧ |t| < R :=
      Filter.inter_mem (Ioi_mem_nhds hx0)
        (continuous_abs.continuousAt.tendsto.eventually
          (gt_mem_nhds (by simpa [dualAbs_def] using hxR)))
    have hd' : IsDualPowerSeriesConvOn
        (fun k ↦ d k * (c + ((r + k : ℕ) : DualNumber ℝ))) R := by
      convert hd.mul_linear 1 (c + (r : DualNumber ℝ)) using 2 with k
      rw [one_mul, TrivSqZeroExt.inl_natCast, Nat.cast_add]; ring
    have hcongr : ∀ᶠ t in 𝓝 x.fst,
        dualDeriv (fun y ↦ dualPowDual y (c + ((r + 1 : ℕ) : DualNumber ℝ) - 1) *
          dualPowerSeries d y) (inl t + inr x.snd) =
        (fun y ↦ dualPowDual y (c + (r : DualNumber ℝ) - 1) *
          dualPowerSeries (fun k ↦ d k * (c + ((r + k : ℕ) : DualNumber ℝ))) y)
          (inl t + inr x.snd) := by
      refine hnhds.mono fun t ⟨ht0, ht1⟩ ↦ ?_
      have hfn : (fun y ↦ dualPowDual y (c + ((r + 1 : ℕ) : DualNumber ℝ) - 1) *
            dualPowerSeries d y) =
          fun y ↦ dualPowDual y (c + (r : DualNumber ℝ)) * dualPowerSeries d y := by
        funext y; congr 2; push_cast; ring
      rw [hfn]
      exact dualDeriv_dualPowDual_mul_dualPowerSeries c r hd (by simpa using ht0)
        (by simpa [dualAbs_def] using ht1)
    rw [iteratedDualDeriv_succ_right,
      iteratedDualDeriv_congr_eventuallyEq
        (G := fun y ↦ dualPowDual y (c + (r : DualNumber ℝ) - 1) *
          dualPowerSeries (fun k ↦ d k * (c + ((r + k : ℕ) : DualNumber ℝ))) y) r hcongr,
      ihr hd' hx0 hxR]
    congr 2; funext k; rw [ascPochhammer_succ_eval]; push_cast; ring

/-- Second differential formula for `{}_2F_1` (TeX L649):
`\left(\frac{d}{d\widehat{x}}\right)^r
 [\widehat{x}^{\widehat{a}_1 + r - 1}
  {}_2F_1(\widehat{a}_1, \widehat{a}_2; \widehat{b}_1; \widehat{x})]
 = (\widehat{a}_1)_r \widehat{x}^{\widehat{a}_1 - 1}
   {}_2F_1(\widehat{a}_1 + r, \widehat{a}_2; \widehat{b}_1; \widehat{x})`. -/
theorem iteratedDualDeriv_dualPowDual_mul_dualGauss_left (r : ℕ) (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx0 : 0 < x.fst) (hx : dualAbs x < 1) :
    iteratedDualDeriv r (fun y ↦ dualPowDual y (a₁ + r - 1) * dualGauss a₁ a₂ b₁ y) x =
      (ascPochhammer (DualNumber ℝ) r).eval a₁ * dualPowDual x (a₁ - 1) *
        dualGauss (a₁ + r) a₂ b₁ x := by
  have hconv := dualGauss_isDualPowerSeriesConvOn a₁ a₂ b₁ hb
  rw [show dualGauss a₁ a₂ b₁ = dualPowerSeries (dualHypergeomCoeff ![a₁, a₂] ![b₁]) from rfl,
    iteratedDualDeriv_dualPowDual_mul_dualPowerSeries r a₁ hconv hx0 hx]
  have hcoeff : ∀ k : ℕ,
      dualHypergeomCoeff ![a₁, a₂] ![b₁] k * (ascPochhammer (DualNumber ℝ) r).eval (a₁ + k) =
      (ascPochhammer (DualNumber ℝ) r).eval a₁ *
        dualHypergeomCoeff ![a₁ + r, a₂] ![b₁] k := fun k ↦ by
    have hpoch := dualAscPochhammer_add_comm a₁ k r
    simp only [dualHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (ascPochhammer (DualNumber ℝ) k).eval a₂ *
      ((ascPochhammer (DualNumber ℝ) k).eval b₁ * inl (k ! : ℝ))⁻¹ * hpoch
  simp_rw [hcoeff]
  have habs := dualGauss_absConv_of_lt (a₁ + r) a₂ b₁ hb hx
  rw [dualPowerSeries_const_mul _ _ x habs.1.of_norm habs.2.of_norm]
  change dualPowDual x (a₁ - 1) *
    ((ascPochhammer (DualNumber ℝ) r).eval a₁ * dualGauss (a₁ + r) a₂ b₁ x) = _
  ring

/-- Third differential formula for `{}_2F_1` (TeX L651):
`\left(\frac{d}{d\widehat{x}}\right)^r
 [\widehat{x}^{\widehat{a}_2 + r - 1}
  {}_2F_1(\widehat{a}_1, \widehat{a}_2; \widehat{b}_1; \widehat{x})]
 = (\widehat{a}_2)_r \widehat{x}^{\widehat{a}_2 - 1}
   {}_2F_1(\widehat{a}_1, \widehat{a}_2 + r; \widehat{b}_1; \widehat{x})`. -/
theorem iteratedDualDeriv_dualPowDual_mul_dualGauss_right (r : ℕ) (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx0 : 0 < x.fst) (hx : dualAbs x < 1) :
    iteratedDualDeriv r (fun y ↦ dualPowDual y (a₂ + r - 1) * dualGauss a₁ a₂ b₁ y) x =
      (ascPochhammer (DualNumber ℝ) r).eval a₂ * dualPowDual x (a₂ - 1) *
        dualGauss a₁ (a₂ + r) b₁ x := by
  have hfn : (fun y ↦ dualPowDual y (a₂ + r - 1) * dualGauss a₁ a₂ b₁ y) =
      fun y ↦ dualPowDual y (a₂ + r - 1) * dualGauss a₂ a₁ b₁ y := by
    funext y; rw [dualGauss_comm]
  rw [hfn, iteratedDualDeriv_dualPowDual_mul_dualGauss_left r a₂ a₁ b₁ hb hx0 hx, dualGauss_comm]

private lemma inv_mul_eq_mul_inv_of_cross {a b c d : DualNumber ℝ}
    (ha : a.fst ≠ 0) (hd : d.fst ≠ 0) (h : c * a = b * d) :
    a⁻¹ * b = c * d⁻¹ := by
  calc
    a⁻¹ * b = a⁻¹ * (b * (d * d⁻¹)) := by rw [mul_inv_of_fst_ne_zero hd, mul_one]
    _ = (a⁻¹ * a) * c * d⁻¹ := by linear_combination -(a⁻¹ * d⁻¹) * h
    _ = c * d⁻¹ := by rw [inv_mul_of_fst_ne_zero ha, one_mul]

private lemma dualAscPochhammer_mul_fac_fst_ne_zero (c : DualNumber ℝ)
    (hc : ∀ m : ℕ, c.fst ≠ -(m : ℝ)) (k : ℕ) :
    ((ascPochhammer (DualNumber ℝ) k).eval c * inl (k ! : ℝ)).fst ≠ 0 := by
  simp only [dual_fst_mul, dualAscPochhammer_fst, fst_inl, mul_ne_zero_iff]
  refine ⟨?_, Nat.cast_ne_zero.mpr k.factorial_ne_zero⟩
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩; exact hc m (by linarith)

/-- Fourth differential formula for `{}_2F_1` (TeX L653):
`\left(\frac{d}{d\widehat{x}}\right)^r
 [\widehat{x}^{\widehat{b}_1 - 1} {}_2F_1(\widehat{a}_1, \widehat{a}_2; \widehat{b}_1; \widehat{x})]
 = (\widehat{b}_1 - r)_r \widehat{x}^{\widehat{b}_1 - r - 1}
   {}_2F_1(\widehat{a}_1, \widehat{a}_2; \widehat{b}_1 - r; \widehat{x})`. -/
theorem iteratedDualDeriv_dualPowDual_mul_dualGauss_bot (r : ℕ) (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, (b₁ - r).fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx0 : 0 < x.fst)
    (hx : dualAbs x < 1) :
    iteratedDualDeriv r (fun y ↦ dualPowDual y (b₁ - 1) * dualGauss a₁ a₂ b₁ y) x =
      (ascPochhammer (DualNumber ℝ) r).eval (b₁ - r) * dualPowDual x (b₁ - r - 1) *
        dualGauss a₁ a₂ (b₁ - r) x := by
  have hb0 : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ) := fun m h ↦ by
    have := hb (m + r); simp only [dual_fst_sub, fst_natCast] at this; push_cast at this
    exact this (by linarith)
  have hconv := dualGauss_isDualPowerSeriesConvOn a₁ a₂ b₁ hb0
  have hfn : (fun y ↦ dualPowDual y (b₁ - 1) * dualGauss a₁ a₂ b₁ y) =
      fun y ↦ dualPowDual y ((b₁ - r) + (r : DualNumber ℝ) - 1) *
        dualPowerSeries (dualHypergeomCoeff ![a₁, a₂] ![b₁]) y := by
    funext y; rw [sub_add_cancel]; rfl
  rw [hfn, iteratedDualDeriv_dualPowDual_mul_dualPowerSeries r (b₁ - r) hconv hx0 hx]
  have hcoeff : ∀ k : ℕ,
      dualHypergeomCoeff ![a₁, a₂] ![b₁] k *
        (ascPochhammer (DualNumber ℝ) r).eval (b₁ - r + k) =
      (ascPochhammer (DualNumber ℝ) r).eval (b₁ - r) *
        dualHypergeomCoeff ![a₁, a₂] ![b₁ - r] k := fun k ↦ by
    have hpoch : (ascPochhammer (DualNumber ℝ) r).eval (b₁ - r) *
        (ascPochhammer (DualNumber ℝ) k).eval b₁ =
        (ascPochhammer (DualNumber ℝ) r).eval (b₁ - r + k) *
          (ascPochhammer (DualNumber ℝ) k).eval (b₁ - r) := by
      have h := dualAscPochhammer_add_comm (b₁ - r) r k; rw [sub_add_cancel] at h
      rw [h]; ring
    have hinv_eq : ((ascPochhammer (DualNumber ℝ) k).eval b₁ * inl (k ! : ℝ))⁻¹ *
          (ascPochhammer (DualNumber ℝ) r).eval (b₁ - r + k) =
        (ascPochhammer (DualNumber ℝ) r).eval (b₁ - r) *
          ((ascPochhammer (DualNumber ℝ) k).eval (b₁ - r) * inl (k ! : ℝ))⁻¹ :=
      inv_mul_eq_mul_inv_of_cross (dualAscPochhammer_mul_fac_fst_ne_zero b₁ hb0 k)
        (dualAscPochhammer_mul_fac_fst_ne_zero (b₁ - r) hb k)
        (by linear_combination inl (k ! : ℝ) * hpoch)
    simp only [dualHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (ascPochhammer (DualNumber ℝ) k).eval a₁ *
      (ascPochhammer (DualNumber ℝ) k).eval a₂ * hinv_eq
  simp_rw [hcoeff]
  have habs := dualGauss_absConv_of_lt a₁ a₂ (b₁ - r) hb hx
  rw [dualPowerSeries_const_mul _ _ x habs.1.of_norm habs.2.of_norm]
  change dualPowDual x (b₁ - r - 1) *
    ((ascPochhammer (DualNumber ℝ) r).eval (b₁ - r) * dualGauss a₁ a₂ (b₁ - r) x) = _
  ring

/-! ### 4. All Five Contiguous Relations for `{}_2F_1` (TeX L657–665) -/

private lemma a_mul_dualHypergeomCoeff_succ_left (a₁ a₂ b₁ : DualNumber ℝ) (k : ℕ) :
    a₁ * dualHypergeomCoeff ![a₁ + 1, a₂] ![b₁] k =
      dualHypergeomCoeff ![a₁, a₂] ![b₁] k * (a₁ + (k : DualNumber ℝ)) := by
  have hpoch : (ascPochhammer (DualNumber ℝ) k).eval a₁ * (a₁ + (k : DualNumber ℝ)) =
      a₁ * (ascPochhammer (DualNumber ℝ) k).eval (a₁ + 1) := by
    rw [← ascPochhammer_succ_eval, ascPochhammer_succ_left, eval_mul, eval_comp, eval_add,
      eval_X, eval_one]
  simp only [dualHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination -(ascPochhammer (DualNumber ℝ) k).eval a₂ *
    ((ascPochhammer (DualNumber ℝ) k).eval b₁ * inl (k ! : ℝ))⁻¹ * hpoch

private lemma a_mul_dualHypergeomCoeff_succ_right (a₁ a₂ b₁ : DualNumber ℝ) (k : ℕ) :
    a₂ * dualHypergeomCoeff ![a₁, a₂ + 1] ![b₁] k =
      dualHypergeomCoeff ![a₁, a₂] ![b₁] k * (a₂ + (k : DualNumber ℝ)) := by
  have hswap : ∀ u v : DualNumber ℝ,
      dualHypergeomCoeff ![u, v] ![b₁] k = dualHypergeomCoeff ![v, u] ![b₁] k := fun u v ↦ by
    simp only [dualHypergeomCoeff_def, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  rw [hswap a₁ (a₂ + 1), hswap a₁ a₂]
  exact a_mul_dualHypergeomCoeff_succ_left a₂ a₁ b₁ k

private lemma IsDualPowerSeriesConvOn.const_mul {d : ℕ → DualNumber ℝ} {R : ℝ}
    (hd : IsDualPowerSeriesConvOn d R) (c : DualNumber ℝ) :
    IsDualPowerSeriesConvOn (fun k ↦ c * d k) R := by
  convert hd.mul_linear 0 c using 2 with k; ring

private lemma IsDualPowerSeriesConvOn.add {d₁ d₂ : ℕ → DualNumber ℝ} {R : ℝ}
    (hd₁ : IsDualPowerSeriesConvOn d₁ R) (hd₂ : IsDualPowerSeriesConvOn d₂ R) :
    IsDualPowerSeriesConvOn (fun k ↦ d₁ k + d₂ k) R := fun r hr0 hrR ↦
  ⟨Summable.of_norm_bounded ((hd₁ r hr0 hrR).1.add (hd₂ r hr0 hrR).1) fun k ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), fst_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hr0 k),
  Summable.of_norm_bounded ((hd₁ r hr0 hrR).2.add (hd₂ r hr0 hrR).2) fun k ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), snd_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hr0 k)⟩

private lemma IsDualPowerSeriesConvOn.shift_right {d : ℕ → DualNumber ℝ} {R : ℝ}
    (hd : IsDualPowerSeriesConvOn d R) :
    IsDualPowerSeriesConvOn (fun k ↦ match k with | 0 => 0 | m + 1 => d m) R := fun r hr0 hrR ↦
  ⟨(summable_nat_add_iff 1).mp (by
    convert (hd r hr0 hrR).1.mul_left r using 1; ext m; simp [pow_succ]; ring),
  (summable_nat_add_iff 1).mp (by
    convert (hd r hr0 hrR).2.mul_left r using 1; ext m; simp [pow_succ]; ring)⟩

private lemma dualPowerSeries_lin_comb {c₁ c₂ : DualNumber ℝ} {d₁ d₂ : ℕ → DualNumber ℝ}
    {R : ℝ} (hd₁ : IsDualPowerSeriesConvOn d₁ R) (hd₂ : IsDualPowerSeriesConvOn d₂ R)
    {x : DualNumber ℝ} (hx : dualAbs x < R) :
    c₁ * dualPowerSeries d₁ x + c₂ * dualPowerSeries d₂ x =
      dualPowerSeries (fun k ↦ c₁ * d₁ k + c₂ * d₂ k) x := by
  rw [← dualPowerSeries_const_mul c₁ d₁ x (hd₁.summable_terms hx).1 (hd₁.summable_terms hx).2,
    ← dualPowerSeries_const_mul c₂ d₂ x (hd₂.summable_terms hx).1 (hd₂.summable_terms hx).2,
    dualPowerSeries_add (hd₁.const_mul c₁) (hd₂.const_mul c₂) hx]

private lemma dualPowerSeries_sub_comb {c₁ c₂ : DualNumber ℝ} {d₁ d₂ : ℕ → DualNumber ℝ}
    {R : ℝ} (hd₁ : IsDualPowerSeriesConvOn d₁ R) (hd₂ : IsDualPowerSeriesConvOn d₂ R)
    {x : DualNumber ℝ} (hx : dualAbs x < R) :
    c₁ * dualPowerSeries d₁ x - c₂ * dualPowerSeries d₂ x =
      dualPowerSeries (fun k ↦ c₁ * d₁ k - c₂ * d₂ k) x := by
  rw [sub_eq_add_neg, ← neg_mul, dualPowerSeries_lin_comb hd₁ hd₂ hx]
  congr 1; funext k; ring

private lemma x_mul_dualPowerSeries {d : ℕ → DualNumber ℝ} {R : ℝ}
    (hd : IsDualPowerSeriesConvOn d R) {x : DualNumber ℝ} (hx : dualAbs x < R) :
    x * dualPowerSeries d x =
      dualPowerSeries (fun k ↦ match k with | 0 => 0 | m + 1 => d m) x := by
  have hs := hd.summable_terms hx
  have hterm : ∀ k : ℕ, x * (d k * x ^ k) = d k * x ^ (k + 1) := fun k ↦ by rw [pow_succ]; ring
  have hmatch : ∀ k : ℕ, ((match k with | 0 => (0 : DualNumber ℝ) | m + 1 => d m) * x ^ k) =
      match k with | 0 => 0 | m + 1 => d m * x ^ (m + 1) := fun k ↦ by cases k <;> simp
  have hsum_fst : Summable (fun k : ℕ ↦ (match k with
      | 0 => (0 : DualNumber ℝ) | m + 1 => d m * x ^ (m + 1)).fst) :=
    (summable_nat_add_iff 1).mp (by
      convert hs.1.mul_left x.fst using 1; ext k; dsimp only; rw [← hterm, dual_fst_mul])
  have hsum_snd : Summable (fun k : ℕ ↦ (match k with
      | 0 => (0 : DualNumber ℝ) | m + 1 => d m * x ^ (m + 1)).snd) :=
    (summable_nat_add_iff 1).mp (by
      convert (hs.2.mul_left x.fst).add (hs.1.mul_left x.snd) using 1
      ext k; dsimp only; rw [← hterm, dual_snd_mul])
  apply TrivSqZeroExt.ext
  · rw [dual_fst_mul, dualPowerSeries_fst, dualPowerSeries_fst, ← tsum_mul_left]
    simp_rw [hmatch]; rw [hsum_fst.tsum_eq_zero_add]; simp only [fst_zero, zero_add]
    exact tsum_congr fun k ↦ by rw [← dual_fst_mul, hterm]
  · rw [dual_snd_mul, dualPowerSeries_snd, dualPowerSeries_fst, dualPowerSeries_snd,
      ← tsum_mul_left, ← tsum_mul_left, ← (hs.2.mul_left x.fst).tsum_add (hs.1.mul_left x.snd)]
    simp_rw [hmatch]; rw [hsum_snd.tsum_eq_zero_add]; simp only [snd_zero, zero_add]
    exact tsum_congr fun k ↦ by rw [← dual_snd_mul, hterm]

private lemma b_inv_mul_dualHypergeomCoeff_succ_bot (a₁ a₂ b₁ : DualNumber ℝ) (m : ℕ) :
    b₁⁻¹ * dualHypergeomCoeff ![a₁, a₂] ![b₁ + 1] m =
      dualHypergeomCoeff ![a₁, a₂] ![b₁] m * (b₁ + (m : DualNumber ℝ))⁻¹ := by
  have hpoch : b₁ * (ascPochhammer (DualNumber ℝ) m).eval (b₁ + 1) =
      (ascPochhammer (DualNumber ℝ) m).eval b₁ * (b₁ + (m : DualNumber ℝ)) := by
    rw [← ascPochhammer_succ_eval, ascPochhammer_succ_left, eval_mul, eval_comp, eval_add,
      eval_X, eval_one]
  have hinv_eq : b₁⁻¹ * ((ascPochhammer (DualNumber ℝ) m).eval (b₁ + 1) * inl (m ! : ℝ))⁻¹ =
      ((ascPochhammer (DualNumber ℝ) m).eval b₁ * inl (m ! : ℝ))⁻¹ *
        (b₁ + (m : DualNumber ℝ))⁻¹ := by
    rw [← dual_mul_inv, ← dual_mul_inv]; congr 1; linear_combination inl (m ! : ℝ) * hpoch
  simp only [dualHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination (ascPochhammer (DualNumber ℝ) m).eval a₁ *
    (ascPochhammer (DualNumber ℝ) m).eval a₂ * hinv_eq

private lemma dualHypergeomCoeff_gauss_succ (a₁ a₂ b₁ : DualNumber ℝ) (m : ℕ) :
    dualHypergeomCoeff ![a₁, a₂] ![b₁] (m + 1) =
      dualHypergeomCoeff ![a₁, a₂] ![b₁] m *
        ((a₁ + (m : DualNumber ℝ)) * (a₂ + (m : DualNumber ℝ)) *
          ((b₁ + (m : DualNumber ℝ)) * inl ((m + 1 : ℕ) : ℝ))⁻¹) := by
  have hfac : (inl (((m + 1)! : ℕ) : ℝ) : DualNumber ℝ) =
      inl (m ! : ℝ) * inl ((m + 1 : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, inl_mul, mul_comm]
  simp only [dualHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, ascPochhammer_succ_eval, hfac, dual_mul_inv]
  ring

private lemma dualGauss_affine_x_eq {c₀ c₁ d₀ d₂ d₁ : DualNumber ℝ}
    {a₁ a₂ b₁ a₁' a₂' b₁' a₁'' a₂'' b₁'' : DualNumber ℝ}
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ))
    (hb' : ∀ m : ℕ, b₁'.fst ≠ -(m : ℝ))
    (hb'' : ∀ m : ℕ, b₁''.fst ≠ -(m : ℝ))
    {x : DualNumber ℝ} (hx : dualAbs x < 1)
    (h0 : c₀ * dualHypergeomCoeff ![a₁, a₂] ![b₁] 0 =
      d₀ * dualHypergeomCoeff ![a₁', a₂'] ![b₁'] 0)
    (hsucc : ∀ m : ℕ,
      c₀ * dualHypergeomCoeff ![a₁, a₂] ![b₁] (m + 1) +
        c₁ * dualHypergeomCoeff ![a₁, a₂] ![b₁] m =
      d₀ * dualHypergeomCoeff ![a₁', a₂'] ![b₁'] (m + 1) +
        d₂ * dualHypergeomCoeff ![a₁', a₂'] ![b₁'] m -
        d₁ * dualHypergeomCoeff ![a₁'', a₂''] ![b₁''] m) :
    (c₀ + c₁ * x) * dualGauss a₁ a₂ b₁ x =
      (d₀ + d₂ * x) * dualGauss a₁' a₂' b₁' x - d₁ * x * dualGauss a₁'' a₂'' b₁'' x := by
  have hc := dualGauss_isDualPowerSeriesConvOn a₁ a₂ b₁ hb
  have hc' := dualGauss_isDualPowerSeriesConvOn a₁' a₂' b₁' hb'
  have hc'' := dualGauss_isDualPowerSeriesConvOn a₁'' a₂'' b₁'' hb''
  have h1 : (c₀ + c₁ * x) * dualGauss a₁ a₂ b₁ x =
      dualPowerSeries (fun k ↦ c₀ * dualHypergeomCoeff ![a₁, a₂] ![b₁] k +
        c₁ * match k with | 0 => 0 | m + 1 => dualHypergeomCoeff ![a₁, a₂] ![b₁] m) x := by
    rw [add_mul, mul_assoc c₁ x, dualGauss_def, dualHypergeom_eq_dualPowerSeries,
      x_mul_dualPowerSeries hc hx, dualPowerSeries_lin_comb hc hc.shift_right hx]
  have hsub := dualPowerSeries_sub_comb (c₁ := 1) (c₂ := d₁)
    (hc'.const_mul d₀ |>.add (hc'.shift_right.const_mul d₂)) hc''.shift_right hx
  simp only [one_mul] at hsub
  have h2 : (d₀ + d₂ * x) * dualGauss a₁' a₂' b₁' x - d₁ * x * dualGauss a₁'' a₂'' b₁'' x =
      dualPowerSeries (fun k ↦ (d₀ * dualHypergeomCoeff ![a₁', a₂'] ![b₁'] k +
          d₂ * match k with | 0 => 0 | m + 1 => dualHypergeomCoeff ![a₁', a₂'] ![b₁'] m) -
        d₁ * match k with | 0 => 0 | m + 1 => dualHypergeomCoeff ![a₁'', a₂''] ![b₁''] m) x := by
    rw [add_mul, mul_assoc d₂ x, mul_assoc d₁ x, dualGauss_def, dualGauss_def,
      dualHypergeom_eq_dualPowerSeries, dualHypergeom_eq_dualPowerSeries,
      x_mul_dualPowerSeries hc' hx, x_mul_dualPowerSeries hc'' hx,
      dualPowerSeries_lin_comb hc' hc'.shift_right hx, hsub]
  rw [h1, h2]; congr 1; funext k
  cases k with
  | zero => simpa using h0
  | succ m => exact hsucc m

/-- First contiguous relation for `{}_2F_1` (TeX L657):
`(\widehat{a}_1 - \widehat{a}_2) F = \widehat{a}_1 F(\widehat{a}_1+) -
 \widehat{a}_2 F(\widehat{a}_2+)`. -/
theorem dualGauss_contig_one (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    (a₁ - a₂) * dualGauss a₁ a₂ b₁ x =
      a₁ * dualGauss (a₁ + 1) a₂ b₁ x - a₂ * dualGauss a₁ (a₂ + 1) b₁ x := by
  have hs := dualGauss_absConv_of_lt a₁ a₂ b₁ hb hx
  rw [dualGauss_def, dualGauss_def, dualGauss_def,
    dualHypergeom_eq_dualPowerSeries, dualHypergeom_eq_dualPowerSeries,
    dualHypergeom_eq_dualPowerSeries,
    ← dualPowerSeries_const_mul (a₁ - a₂) _ x hs.1.of_norm hs.2.of_norm,
    dualPowerSeries_sub_comb (dualGauss_isDualPowerSeriesConvOn (a₁ + 1) a₂ b₁ hb)
      (dualGauss_isDualPowerSeriesConvOn a₁ (a₂ + 1) b₁ hb) hx]
  congr 1; funext k
  rw [a_mul_dualHypergeomCoeff_succ_left, a_mul_dualHypergeomCoeff_succ_right]; ring

/-- Second contiguous relation for `{}_2F_1` (TeX L659):
`(\widehat{a}_1 - \widehat{b}_1 + 1) F = \widehat{a}_1 F(\widehat{a}_1+) -
 (\widehat{b}_1 - 1) F(\widehat{b}_1-)`. -/
theorem dualGauss_contig_two (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, (b₁ - 1).fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    (a₁ - b₁ + 1) * dualGauss a₁ a₂ b₁ x =
      a₁ * dualGauss (a₁ + 1) a₂ b₁ x - (b₁ - 1) * dualGauss a₁ a₂ (b₁ - 1) x := by
  have hb0 : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ) := fun m h ↦ by
    have := hb (m + 1); simp only [dual_fst_sub, fst_one] at this; push_cast at this
    exact this (by linarith)
  have hs := dualGauss_absConv_of_lt a₁ a₂ b₁ hb0 hx
  have hb_coeff : ∀ k : ℕ,
      (b₁ - 1) * dualHypergeomCoeff ![a₁, a₂] ![b₁ - 1] k =
        dualHypergeomCoeff ![a₁, a₂] ![b₁] k * (b₁ - 1 + (k : DualNumber ℝ)) := fun k ↦ by
    have hpoch : (b₁ - 1) * (ascPochhammer (DualNumber ℝ) k).eval b₁ =
        (b₁ - 1 + (k : DualNumber ℝ)) * (ascPochhammer (DualNumber ℝ) k).eval (b₁ - 1) := by
      have he := congrArg (Polynomial.eval (b₁ - 1)) (ascPochhammer_succ_left (DualNumber ℝ) k)
      simpa [sub_add_cancel, ascPochhammer_succ_eval, mul_comm] using he.symm
    have hinv_eq : ((ascPochhammer (DualNumber ℝ) k).eval (b₁ - 1) * inl (k ! : ℝ))⁻¹ *
          (b₁ - 1) =
        (b₁ - 1 + (k : DualNumber ℝ)) *
          ((ascPochhammer (DualNumber ℝ) k).eval b₁ * inl (k ! : ℝ))⁻¹ :=
      inv_mul_eq_mul_inv_of_cross (dualAscPochhammer_mul_fac_fst_ne_zero (b₁ - 1) hb k)
        (dualAscPochhammer_mul_fac_fst_ne_zero b₁ hb0 k)
        (by rw [← mul_assoc, ← hpoch, mul_assoc])
    simp only [dualHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (ascPochhammer (DualNumber ℝ) k).eval a₁ *
      (ascPochhammer (DualNumber ℝ) k).eval a₂ * hinv_eq
  rw [dualGauss_def, dualGauss_def, dualGauss_def,
    dualHypergeom_eq_dualPowerSeries, dualHypergeom_eq_dualPowerSeries,
    dualHypergeom_eq_dualPowerSeries,
    ← dualPowerSeries_const_mul (a₁ - b₁ + 1) _ x hs.1.of_norm hs.2.of_norm,
    dualPowerSeries_sub_comb (dualGauss_isDualPowerSeriesConvOn (a₁ + 1) a₂ b₁ hb0)
      (dualGauss_isDualPowerSeriesConvOn a₁ a₂ (b₁ - 1) hb) hx]
  congr 1; funext k; rw [a_mul_dualHypergeomCoeff_succ_left, hb_coeff]; ring

/-- Third contiguous relation for `{}_2F_1` (TeX L661):
`[\widehat{a}_1 + (\widehat{a}_2 - \widehat{b}_1)\widehat{x}] F =
 \widehat{a}_1(1 - \widehat{x}) F(\widehat{a}_1+) -
 \widehat{x} \frac{(\widehat{b}_1 - \widehat{a}_1)(\widehat{b}_1 - \widehat{a}_2)}{\widehat{b}_1}
 F(\widehat{b}_1+)`. -/
theorem dualGauss_contig_three (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    (a₁ + (a₂ - b₁) * x) * dualGauss a₁ a₂ b₁ x =
      a₁ * (1 - x) * dualGauss (a₁ + 1) a₂ b₁ x -
        x * ((b₁ - a₁) * (b₁ - a₂) * b₁⁻¹) * dualGauss a₁ a₂ (b₁ + 1) x := by
  have hb1 : ∀ m : ℕ, (b₁ + 1).fst ≠ -(m : ℝ) := fun m h ↦ by
    have := hb (m + 1); simp only [dual_fst_add, fst_one] at h; push_cast at this
    exact this (by linarith)
  rw [show a₁ * (1 - x) = a₁ + (-a₁) * x by ring,
    show x * ((b₁ - a₁) * (b₁ - a₂) * b₁⁻¹) = ((b₁ - a₁) * (b₁ - a₂) * b₁⁻¹) * x by ring]
  refine dualGauss_affine_x_eq hb hb hb1 hx (by simp) fun m ↦ ?_
  set c := dualHypergeomCoeff ![a₁, a₂] ![b₁]
  have ha1 := a_mul_dualHypergeomCoeff_succ_left a₁ a₂ b₁ (m + 1)
  have ha0 := a_mul_dualHypergeomCoeff_succ_left a₁ a₂ b₁ m
  have hb0 := b_inv_mul_dualHypergeomCoeff_succ_bot a₁ a₂ b₁ m
  have hrec := dualHypergeomCoeff_gauss_succ a₁ a₂ b₁ m
  have hbm_fst : (b₁ + (m : DualNumber ℝ)).fst ≠ 0 := by
    have := hb m; simp only [dual_fst_add, fst_natCast]; intro h; apply this; linarith
  have hm1_fst : (inl ((m + 1 : ℕ) : ℝ) : DualNumber ℝ).fst ≠ 0 := by
    rw [fst_inl]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hcast_m1 : ((m : DualNumber ℝ) + 1) = inl ((m + 1 : ℕ) : ℝ) := by ext <;> simp
  have hcancel : (inl ((m + 1 : ℕ) : ℝ) : DualNumber ℝ)⁻¹ * ((m : DualNumber ℝ) + 1) = 1 := by
    rw [hcast_m1]; exact inv_mul_of_fst_ne_zero hm1_fst
  have hstep : c (m + 1) * ((m : DualNumber ℝ) + 1) =
      c m * (a₁ + (m : DualNumber ℝ)) * (a₂ + (m : DualNumber ℝ)) *
        (b₁ + (m : DualNumber ℝ))⁻¹ := by
    change dualHypergeomCoeff ![a₁, a₂] ![b₁] (m + 1) * ((m : DualNumber ℝ) + 1) = _
    rw [hrec, dual_mul_inv]
    linear_combination c m * (a₁ + (m : DualNumber ℝ)) * (a₂ + (m : DualNumber ℝ)) *
      (b₁ + (m : DualNumber ℝ))⁻¹ * hcancel
  have ha1' : a₁ * dualHypergeomCoeff ![a₁ + 1, a₂] ![b₁] (m + 1) =
      a₁ * c (m + 1) + c (m + 1) * ((m : DualNumber ℝ) + 1) := by
    have h : a₁ * dualHypergeomCoeff ![a₁ + 1, a₂] ![b₁] (m + 1) =
        c (m + 1) * (a₁ + ((m + 1 : ℕ) : DualNumber ℝ)) := ha1
    push_cast at h; rw [h]; ring
  have hb0' : ((b₁ - a₁) * (b₁ - a₂) * b₁⁻¹) * dualHypergeomCoeff ![a₁, a₂] ![b₁ + 1] m =
      c m * ((b₁ - a₁) * (b₁ - a₂)) * (b₁ + (m : DualNumber ℝ))⁻¹ := by
    rw [mul_assoc _ b₁⁻¹, hb0]; ring
  have hbm_id : (b₁ + (m : DualNumber ℝ)) * (b₁ + (m : DualNumber ℝ))⁻¹ = 1 :=
    mul_inv_of_fst_ne_zero hbm_fst
  have ha0' : a₁ * dualHypergeomCoeff ![a₁ + 1, a₂] ![b₁] m =
      c m * ((a₁ + (m : DualNumber ℝ)) * (b₁ + (m : DualNumber ℝ))) *
        (b₁ + (m : DualNumber ℝ))⁻¹ := by
    rw [ha0]; linear_combination c m * (a₁ + (m : DualNumber ℝ)) * hbm_id.symm
  have hadj : (a₂ - b₁) * c m =
      c m * ((a₂ - b₁) * (b₁ + (m : DualNumber ℝ))) * (b₁ + (m : DualNumber ℝ))⁻¹ := by
    linear_combination (a₂ - b₁) * c m * hbm_id.symm
  rw [hadj, ha1', hstep, hb0', neg_mul, ha0']; ring

/-- Fourth contiguous relation for `{}_2F_1` (TeX L663):
`(1 - \widehat{x}) F = F(\widehat{a}_1-) -
 \frac{\widehat{b}_1 - \widehat{a}_2}{\widehat{b}_1} \widehat{x} F(\widehat{b}_1+)`. -/
theorem dualGauss_contig_four (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    (1 - x) * dualGauss a₁ a₂ b₁ x =
      dualGauss (a₁ - 1) a₂ b₁ x -
        ((b₁ - a₂) * b₁⁻¹) * x * dualGauss a₁ a₂ (b₁ + 1) x := by
  have hb1 : ∀ m : ℕ, (b₁ + 1).fst ≠ -(m : ℝ) := fun m h ↦ by
    have := hb (m + 1); simp only [dual_fst_add, fst_one] at h; push_cast at this
    exact this (by linarith)
  have haff := dualGauss_affine_x_eq (c₀ := 1) (c₁ := -1) (d₀ := 1) (d₂ := 0)
    (d₁ := (b₁ - a₂) * b₁⁻¹) (a₁ := a₁) (a₂ := a₂) (b₁ := b₁)
    (a₁' := a₁ - 1) (a₂' := a₂) (b₁' := b₁)
    (a₁'' := a₁) (a₂'' := a₂) (b₁'' := b₁ + 1) hb hb hb1 hx (by simp) fun m ↦ ?_
  · simpa [sub_eq_add_neg] using haff
  set c := dualHypergeomCoeff ![a₁, a₂] ![b₁]
  have hb0 := b_inv_mul_dualHypergeomCoeff_succ_bot a₁ a₂ b₁ m
  have hrec := dualHypergeomCoeff_gauss_succ a₁ a₂ b₁ m
  have hrec_m := dualHypergeomCoeff_gauss_succ (a₁ - 1) a₂ b₁ m
  have hcm0 : dualHypergeomCoeff ![a₁ - 1, a₂] ![b₁] m * (a₁ - 1 + (m : DualNumber ℝ)) =
      (a₁ - 1) * c m := by
    have hpoch : (ascPochhammer (DualNumber ℝ) m).eval (a₁ - 1) *
        (a₁ - 1 + (m : DualNumber ℝ)) = (a₁ - 1) * (ascPochhammer (DualNumber ℝ) m).eval a₁ := by
      have he := congrArg (Polynomial.eval (a₁ - 1)) (ascPochhammer_succ_left (DualNumber ℝ) m)
      simpa [sub_add_cancel, ascPochhammer_succ_eval] using he
    simp only [c, dualHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (ascPochhammer (DualNumber ℝ) m).eval a₂ *
      ((ascPochhammer (DualNumber ℝ) m).eval b₁ * inl (m ! : ℝ))⁻¹ * hpoch
  have hcm_succ : dualHypergeomCoeff ![a₁ - 1, a₂] ![b₁] (m + 1) =
      c m * ((a₁ - 1) * (a₂ + (m : DualNumber ℝ)) *
        ((b₁ + (m : DualNumber ℝ)) * inl ((m + 1 : ℕ) : ℝ))⁻¹) := by
    rw [hrec_m]; linear_combination ((a₂ + (m : DualNumber ℝ)) *
      ((b₁ + (m : DualNumber ℝ)) * inl ((m + 1 : ℕ) : ℝ))⁻¹) * hcm0
  have hbm_fst : (b₁ + (m : DualNumber ℝ)).fst ≠ 0 := by
    have := hb m; simp only [dual_fst_add, fst_natCast]; intro h; apply this; linarith
  have hm1_fst : (inl ((m + 1 : ℕ) : ℝ) : DualNumber ℝ).fst ≠ 0 := by
    rw [fst_inl]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hden_fst : ((b₁ + (m : DualNumber ℝ)) * inl ((m + 1 : ℕ) : ℝ)).fst ≠ 0 := by
    rw [dual_fst_mul]; exact mul_ne_zero hbm_fst hm1_fst
  have h1_m : (inl ((m + 1 : ℕ) : ℝ) : DualNumber ℝ)⁻¹ * ((m : DualNumber ℝ) + 1) = 1 := by
    rw [show ((m : DualNumber ℝ) + 1) = inl ((m + 1 : ℕ) : ℝ) by ext <;> simp]
    exact inv_mul_of_fst_ne_zero hm1_fst
  have hb0' : ((b₁ - a₂) * b₁⁻¹) * dualHypergeomCoeff ![a₁, a₂] ![b₁ + 1] m =
      c m * ((b₁ - a₂) * ((m : DualNumber ℝ) + 1)) *
        ((b₁ + (m : DualNumber ℝ)) * inl ((m + 1 : ℕ) : ℝ))⁻¹ := by
    rw [mul_assoc _ b₁⁻¹, hb0, dual_mul_inv]
    linear_combination (b₁ - a₂) * c m * (b₁ + (m : DualNumber ℝ))⁻¹ * h1_m.symm
  have hcm_one : c m =
      c m * ((b₁ + (m : DualNumber ℝ)) * ((m : DualNumber ℝ) + 1)) *
        ((b₁ + (m : DualNumber ℝ)) * inl ((m + 1 : ℕ) : ℝ))⁻¹ := by
    have h1 := mul_inv_of_fst_ne_zero hden_fst
    rw [show ((m : DualNumber ℝ) + 1) = inl ((m + 1 : ℕ) : ℝ) by ext <;> simp]
    linear_combination c m * h1.symm
  have hc_succ : c (m + 1) = dualHypergeomCoeff ![a₁, a₂] ![b₁] (m + 1) := rfl
  simp only [one_mul, zero_mul, add_zero]
  rw [hc_succ, hrec, hcm_succ, hb0']; conv_lhs => rw [hcm_one]
  dsimp only [c]; ring

/-- Fifth contiguous relation for `{}_2F_1` (TeX L665):
`(1 - \widehat{x}) F = F(\widehat{a}_2-) -
 \frac{\widehat{b}_1 - \widehat{a}_1}{\widehat{b}_1} \widehat{x} F(\widehat{b}_1+)`. -/
theorem dualGauss_contig_five (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    (1 - x) * dualGauss a₁ a₂ b₁ x =
      dualGauss a₁ (a₂ - 1) b₁ x -
        ((b₁ - a₁) * b₁⁻¹) * x * dualGauss a₁ a₂ (b₁ + 1) x := by
  rw [dualGauss_comm a₁ a₂ b₁ x, dualGauss_contig_four a₂ a₁ b₁ hb hx,
    dualGauss_comm (a₂ - 1) a₁ b₁ x, dualGauss_comm a₂ a₁ (b₁ + 1) x]


end Papers.arxiv_2507_19501
