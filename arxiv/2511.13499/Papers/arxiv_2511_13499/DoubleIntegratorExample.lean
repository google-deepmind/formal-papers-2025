module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Alan, Bart De Schutter, "Uniform
   Feasibility For Smoothed Backup Control Barrier Functions", arXiv:2511.13499,
   https://arxiv.org/abs/2511.13499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13499.BackupCBF
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section V Double-Integrator Example

Formalization of the analytical mathematical statements of Section V (`Example`,
`ECC2025.tex`, lines 936–999) of Anil Alan and Bart De Schutter, "Uniform Feasibility For
Smoothed Backup Control Barrier Functions" (`arXiv:2511.13499v2`), proved in Lean under standard
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **System, target barrier, saturated backup controller, linearization, and backup set**:
   `exDyn`, `exUset`, `exH`, `exKb`, `exFb`, `exA`, `exP`, and `exHb` (`u_max = 2`, `ρ = 0.1`,
   `T = 2`, `N = 21`).
2. **Unboundedness and non-CBF property of the target safe set**:
   `exH_unbounded` ($\mathcal{S}$ is unbounded) and `exH_not_isCBF` ($h$ is not a CBF for
   `(exDyn, exUset)` due to the input bound $|u| \le 2$, tested at `(19, -10)`).
3. **Backup controller admissibility, `C¹` regularity, global Lipschitzness, linearization,
   Lyapunov equation, and global flow**:
   `exKb_abs_lt_two`, `exKb_mem_exUset`, `exFb_contDiff`, `exFb_lipschitzWith`,
   `exLinearized_eq`, `exFb_fderiv_zero_apply`, `exLyapunov_eq`, and `exFlow_isFlowOn`.
4. **Backup set compactness, containment, regular value, and strict safety**:
   `exHb_eq_sub_dotProduct`, `exHb_le`, `exHb_isCompact`, `exHb_nonempty`,
   `exHb_subset_interior_exH`, `exHb_subset_exH`, `exHb_regularValue`, `exHb_lieDeriv_pos`,
   `exHb_lieDeriv_pos_zeroSet`, and `exHb_isStrictlySafe`.
5. **Discretized BCBF bound, backup-tube identity, nonemptiness, and Section V summary**:
   `exDiscreteBackupBarrier_le`, `exEpsTube_eq_discreteBackupSafeSet`,
   `exDiscreteBackupSafeSet_nonempty`, and `sectionV_doubleIntegrator_summary` (including
   compactness of `discreteBackupSafeSet exH exHb ϕ 2 21`).

## Main declarations

* `Papers.arxiv_2511_13499.exDyn`, `Papers.arxiv_2511_13499.exUset`,
  `Papers.arxiv_2511_13499.exH`, `Papers.arxiv_2511_13499.exKb`,
  `Papers.arxiv_2511_13499.exFb`, `Papers.arxiv_2511_13499.exA`,
  `Papers.arxiv_2511_13499.exP`, `Papers.arxiv_2511_13499.exHb`.
* `Papers.arxiv_2511_13499.exH_regularValue`, `Papers.arxiv_2511_13499.exH_unbounded`,
  `Papers.arxiv_2511_13499.exH_not_isCBF`.
* `Papers.arxiv_2511_13499.exKb_abs_lt_two`, `Papers.arxiv_2511_13499.exKb_mem_exUset`,
  `Papers.arxiv_2511_13499.exKb_linear_abs_lt_two_on_exHb`,
  `Papers.arxiv_2511_13499.exFb_contDiff`, `Papers.arxiv_2511_13499.exFb_lipschitzWith`,
  `Papers.arxiv_2511_13499.exLinearized_eq`,
  `Papers.arxiv_2511_13499.exFb_fderiv_zero_apply`,
  `Papers.arxiv_2511_13499.exLyapunov_eq`,
  `Papers.arxiv_2511_13499.exFlow_isFlowOn`.
* `Papers.arxiv_2511_13499.exHb_eq_sub_dotProduct`,
  `Papers.arxiv_2511_13499.exHb_le`, `Papers.arxiv_2511_13499.exHb_isCompact`,
  `Papers.arxiv_2511_13499.exHb_nonempty`,
  `Papers.arxiv_2511_13499.exHb_subset_interior_exH`,
  `Papers.arxiv_2511_13499.exHb_subset_exH`,
  `Papers.arxiv_2511_13499.exHb_regularValue`, `Papers.arxiv_2511_13499.exHb_lieDeriv_pos`,
  `Papers.arxiv_2511_13499.exHb_lieDeriv_pos_zeroSet`,
  `Papers.arxiv_2511_13499.exHb_isStrictlySafe`,
  `Papers.arxiv_2511_13499.exDiscreteBackupBarrier_le`,
  `Papers.arxiv_2511_13499.exEpsTube_eq_discreteBackupSafeSet`,
  `Papers.arxiv_2511_13499.exDiscreteBackupSafeSet_nonempty`,
  `Papers.arxiv_2511_13499.sectionV_doubleIntegrator_summary`.

## Source correspondence

* Source file: `ECC2025.tex` (`arXiv:2511.13499v2`),
  Section V (lines 936–999):
  - Double-integrator dynamics and input set (Eq. (56), lines 950–954):
    `exDyn`, `exUset`.
  - Target safe set (Eq. (57), lines 956–960): `exH`, `exH_regularValue`,
    `exH_unbounded`, `exH_not_isCBF`.
  - Saturated backup controller and closed-loop field (Eq. (58),
    lines 966–971): `exKb`, `exFb`, `exKb_abs_lt_two`, `exKb_mem_exUset`, `exFb_contDiff`,
    `exFb_lipschitzWith`, `exFlow_isFlowOn`.
  - Linearization around the origin and Lyapunov equation (`ECC2025.tex`, line 972):
    `exA`, `exP`, `exLinearized_eq`, `exFb_fderiv_zero_apply`, `exLyapunov_eq`.
  - Quadratic backup set (Eq. (59), lines 973–977): `exHb`,
    `exHb_eq_sub_dotProduct`, `exHb_le`, `exHb_isCompact`, `exHb_nonempty`,
    `exHb_subset_interior_exH`, `exHb_subset_exH`, `exKb_linear_abs_lt_two_on_exHb`,
    `exHb_regularValue`, `exHb_lieDeriv_pos`, `exHb_lieDeriv_pos_zeroSet`,
    `exHb_isStrictlySafe`.
  - Discretized BCBF properties, backup-tube identity, nonemptiness, and bundled Section V
    verification (lines 979–993): `exDiscreteBackupBarrier_le`,
    `exEpsTube_eq_discreteBackupSafeSet`, `exDiscreteBackupSafeSet_nonempty`,
    `sectionV_doubleIntegrator_summary`.

## Formalization Notes

Closed-form analytical properties of the Section V double integrator are proved here under standard
Lean axioms, while numerical fixed-step Runge--Kutta trajectory and sensitivity integration,
grid-sampled verification of `BackupBoundaryCondition` and numerical evaluation of $M, r, d,
\theta^*, L_{\max}$ (`ECC2025.tex`, lines 984–999, `Figures.pdf`) lie outside closed-form proof
scope. Full analytical verification of `BackupBoundaryCondition` and Corollary 1 is demonstrated on
the closed-form 2D double-integrator witnesses in `Papers.arxiv_2511_13499.BackupCBFWitness`.
-/

public section

namespace Papers.arxiv_2511_13499

open Filter InnerProductSpace Metric Set Topology
open scoped Matrix NNReal intervalIntegral

/-! ## 1. Section V System and Barrier Definitions -/

section ExampleDefs

/-- Double-integrator dynamics $\dot{x}_1 = x_2$, $\dot{x}_2 = u$ (`ECC2025.tex`, Eq. (56)). -/
@[expose] public noncomputable def exDyn (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, u]

/-- Defining equality for `exDyn`. -/
theorem exDyn_def :
    exDyn = fun (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) ↦ WithLp.toLp 2 ![x 1, u] := rfl

/-- Evaluation rule for `exDyn`. -/
@[simp] theorem exDyn_apply (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    exDyn x u = WithLp.toLp 2 ![x 1, u] := rfl

/-- Admissible input constraint set `{u : ℝ | |u| ≤ 2}` (`u_max = 2`, `ECC2025.tex`, Eq. (56)). -/
@[expose] public def exUset : Set ℝ := {u : ℝ | |u| ≤ 2}

/-- Defining equality for `exUset`. -/
theorem exUset_def : exUset = {u : ℝ | |u| ≤ 2} := rfl

/-- Membership characterization for `exUset`. -/
@[simp] theorem mem_exUset_iff {u : ℝ} : u ∈ exUset ↔ |u| ≤ 2 := Iff.rfl

/-- Target barrier function `exH x = x 0 + 2 * x 1 + 1` (`ECC2025.tex`, Eq. (57)). -/
@[expose] public noncomputable def exH (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 + 2 * x 1 + 1

/-- Defining equality for `exH`. -/
theorem exH_def : exH = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + 2 * x 1 + 1 := rfl

/-- Evaluation rule for `exH`. -/
@[simp] theorem exH_apply (x : EuclideanSpace ℝ (Fin 2)) : exH x = x 0 + 2 * x 1 + 1 := rfl

/-- Smoothly saturated backup controller `exKb x = 2 * Real.tanh ((-x 0 - 2 * x 1) / 2)`
(`ECC2025.tex`, lines 966–971). -/
@[expose] public noncomputable def exKb (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * Real.tanh ((-x 0 - 2 * x 1) / 2)

/-- Defining equality for `exKb`. -/
theorem exKb_def :
    exKb = fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.tanh ((-x 0 - 2 * x 1) / 2) := rfl

/-- Evaluation rule for `exKb`. -/
@[simp] theorem exKb_apply (x : EuclideanSpace ℝ (Fin 2)) :
    exKb x = 2 * Real.tanh ((-x 0 - 2 * x 1) / 2) := rfl

/-- Closed-loop backup vector field `exFb x = exDyn x (exKb x)` (`ECC2025.tex`, Eq. (58)). -/
@[expose] public noncomputable def exFb (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  exDyn x (exKb x)

/-- Defining equality for `exFb`. -/
theorem exFb_def : exFb = fun x : EuclideanSpace ℝ (Fin 2) ↦ exDyn x (exKb x) := rfl

/-- Evaluation rule for `exFb`. -/
theorem exFb_apply (x : EuclideanSpace ℝ (Fin 2)) : exFb x = exDyn x (exKb x) := rfl

/-- Linearization matrix of `exFb` around the origin (`ECC2025.tex`, line 972):
$\dot{x}_1 = x_2$, $\dot{x}_2 = -x_1 - 2 x_2$. -/
@[expose] public noncomputable def exA : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, -2]

/-- Defining equality for `exA`. -/
theorem exA_def : exA = !![0, 1; -1, -2] := rfl

/-- Quadratic Lyapunov matrix $P = \begin{bmatrix} 3/2 & 1/2 \\ 1/2 & 1/2 \end{bmatrix}$
solving $A^\top P + P A = -I$ (`ECC2025.tex`, line 972). -/
@[expose] public noncomputable def exP : Matrix (Fin 2) (Fin 2) ℝ :=
  !![3 / 2, 1 / 2; 1 / 2, 1 / 2]

/-- Defining equality for `exP`. -/
theorem exP_def : exP = !![3 / 2, 1 / 2; 1 / 2, 1 / 2] := rfl

/-- Quadratic Lyapunov backup barrier
`exHb x = 1 / 10 - (3 / 2 * x 0 ^ 2 + x 0 * x 1 + 1 / 2 * x 1 ^ 2)` (`ρ = 0.1`, `ECC2025.tex`,
Eq. (59), lines 973–976). -/
@[expose] public noncomputable def exHb (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / 10 - (3 / 2 * x 0 ^ 2 + x 0 * x 1 + 1 / 2 * x 1 ^ 2)

/-- Defining equality for `exHb`. -/
theorem exHb_def :
    exHb = fun x : EuclideanSpace ℝ (Fin 2) ↦
      1 / 10 - (3 / 2 * x 0 ^ 2 + x 0 * x 1 + 1 / 2 * x 1 ^ 2) := rfl

/-- Evaluation rule for `exHb`. -/
theorem exHb_apply (x : EuclideanSpace ℝ (Fin 2)) :
    exHb x = 1 / 10 - (3 / 2 * x 0 ^ 2 + x 0 * x 1 + 1 / 2 * x 1 ^ 2) := rfl

end ExampleDefs

/-! ## 2. Target Safe Set Properties: Unboundedness and Non-CBF -/

section TargetSafeSet

private lemma exH_contDiff : ContDiff ℝ 1 exH := by
  have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (hp0.add (contDiff_const.mul hp1)).add contDiff_const

private lemma exH_hasFDerivAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt exH
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have h01 := (p0.hasFDerivAt (x := x)).add ((p1.hasFDerivAt (x := x)).const_smul (2 : ℝ))
  have h := h01.add_const (1 : ℝ)
  refine h.congr_fderiv ?_
  ext w
  simp [p0, p1]

private lemma exH_lieDeriv (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    lieDeriv exH (exDyn x u) x = x 1 + 2 * u := by
  rw [lieDeriv_eq_fderiv, (exH_hasFDerivAt x).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change (exDyn x u) 0 + 2 * (exDyn x u) 1 = x 1 + 2 * u
  have hv0 : (exDyn x u) 0 = x 1 := rfl
  have hv1 : (exDyn x u) 1 = u := rfl
  rw [hv0, hv1]

/-- `0` is a regular value of `exH` (`ECC2025.tex`, Eq. (57)). -/
theorem exH_regularValue : RegularValue exH 0 := by
  intro y _ hgrad
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have h1 : lieDeriv exH e₀ y = 1 := by
    rw [lieDeriv_eq_fderiv, (exH_hasFDerivAt y).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    change e₀ 0 + 2 * e₀ 1 = 1
    have he0 : e₀ 0 = 1 := rfl
    have he1 : e₀ 1 = 0 := rfl
    rw [he0, he1]
    norm_num
  rw [lieDeriv_def, hgrad, inner_zero_left] at h1
  norm_num at h1

/-- The target safe set `safeSet exH` is unbounded (`ECC2025.tex`, line 960). -/
theorem exH_unbounded : ¬ Bornology.IsBounded (safeSet exH) := by
  intro hbdd
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![max C 0 + 1, 0]
  have hx0 : x 0 = max C 0 + 1 := rfl
  have hx1 : x 1 = 0 := rfl
  have hx_mem : x ∈ safeSet exH := by
    rw [mem_safeSet_iff, exH_apply, hx0, hx1]
    linarith [le_max_right C 0]
  have hx_ball := hC hx_mem
  rw [mem_closedBall_zero_iff] at hx_ball
  have hnorm_sq : ‖x‖ ^ 2 = (max C 0 + 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [hx0, hx1, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
  have hpos : 0 < max C 0 + 1 := by linarith [le_max_right C 0]
  have hnorm_eq : ‖x‖ = max C 0 + 1 := by nlinarith [norm_nonneg x]
  linarith [le_max_left C 0]

/-- The target barrier `exH` is not a CBF for `(exDyn, exUset)` due to the input bound
`|u| ≤ 2` (`ECC2025.tex`, line 960), witnessed at `(19, -10)` where `exH x = 0` and
`lieDeriv exH (exDyn x u) x ≤ -6 < 0`. -/
theorem exH_not_isCBF : ¬ IsCBF exDyn exUset exH := by
  rintro ⟨_, α, hα, hspec⟩
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![19, -10]
  have hx0 : x 0 = 19 := rfl
  have hx1 : x 1 = -10 := rfl
  have hx_val : exH x = 0 := by
    rw [exH_apply, hx0, hx1]
    norm_num
  have hx_mem : x ∈ safeSet exH := mem_safeSet_iff.mpr hx_val.ge
  obtain ⟨u, hu_mem, hlt⟩ := hspec x hx_mem 1 one_pos
  have hu_le : u ≤ 2 := (abs_le.mp (mem_exUset_iff.mp hu_mem)).2
  rw [Dynamics.lieDeriv_def, ← lieDeriv_eq_fderiv, exH_lieDeriv, hx1, hx_val, hα.map_zero] at hlt
  linarith

end TargetSafeSet

/-! ## 3. Hyperbolic Tangent Calculus, Regularity, Lipschitzness, and Flow -/

section ControllerAndFlow

private lemma abs_tanh_lt_one (z : ℝ) : |Real.tanh z| < 1 := by
  have hsq : Real.sinh z ^ 2 < Real.cosh z ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq z]
  have hcosh_pos : 0 < Real.cosh z := Real.cosh_pos z
  have habs : |Real.sinh z| < Real.cosh z := by
    have : |Real.sinh z| ^ 2 < Real.cosh z ^ 2 := by simpa only [sq_abs] using hsq
    nlinarith [abs_nonneg (Real.sinh z)]
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos hcosh_pos]
  exact (div_lt_one hcosh_pos).mpr habs

private lemma hasDerivAt_tanh (z : ℝ) : HasDerivAt Real.tanh ((Real.cosh z ^ 2)⁻¹) z := by
  have hdiv :
      HasDerivAt (fun t ↦ Real.sinh t / Real.cosh t)
        ((Real.cosh z * Real.cosh z - Real.sinh z * Real.sinh z) / Real.cosh z ^ 2) z :=
    (Real.hasDerivAt_sinh z).div (Real.hasDerivAt_cosh z) (Real.cosh_pos z).ne'
  have hnum : Real.cosh z * Real.cosh z - Real.sinh z * Real.sinh z = 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq z]
  have hfn : (fun t ↦ Real.sinh t / Real.cosh t) = Real.tanh :=
    (funext Real.tanh_eq_sinh_div_cosh).symm
  rw [hfn, hnum, one_div] at hdiv
  exact hdiv

private lemma one_le_cosh (z : ℝ) : 1 ≤ Real.cosh z := by
  nlinarith [Real.cosh_sq_sub_sinh_sq z, Real.cosh_pos z, sq_nonneg (Real.sinh z)]

private lemma lipschitzWith_tanh : LipschitzWith 1 Real.tanh := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun z ↦ (hasDerivAt_tanh z).differentiableAt) ?_
  intro z
  rw [(hasDerivAt_tanh z).deriv]
  have hc : 1 ≤ Real.cosh z := one_le_cosh z
  have hc2 : 1 ≤ Real.cosh z ^ 2 := by nlinarith
  have hinv_nonneg : 0 ≤ (Real.cosh z ^ 2)⁻¹ := by positivity
  have hinv_le : (Real.cosh z ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc2
  change ‖(Real.cosh z ^ 2)⁻¹‖₊ ≤ (1 : ℝ≥0)
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg hinv_nonneg]
  exact hinv_le

private lemma contDiff_tanh : ContDiff ℝ 1 Real.tanh := by
  have hfn : Real.tanh = fun z ↦ Real.sinh z / Real.cosh z :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfn]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun z ↦ (Real.cosh_pos z).ne'

/-- Strictly bounded control amplitude: `|exKb x| < 2` for every state `x` (`ECC2025.tex`,
lines 966–971). -/
theorem exKb_abs_lt_two (x : EuclideanSpace ℝ (Fin 2)) : |exKb x| < 2 := by
  rw [exKb_apply, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_tanh_lt_one ((-x 0 - 2 * x 1) / 2)]

/-- The saturated backup controller takes values in `exUset` at every state `x`. -/
theorem exKb_mem_exUset (x : EuclideanSpace ℝ (Fin 2)) : exKb x ∈ exUset :=
  mem_exUset_iff.mpr (exKb_abs_lt_two x).le

private lemma exKb_contDiff : ContDiff ℝ 1 exKb := by
  have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have harg : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (-x 0 - 2 * x 1) / 2) :=
    (hp0.neg.sub (contDiff_const.mul hp1)).div_const 2
  exact contDiff_const.mul (contDiff_tanh.comp harg)

/-- The closed-loop backup vector field `exFb` is continuously differentiable (`C¹`) on `ℝ²`
(`ECC2025.tex`, lines 966–971). -/
theorem exFb_contDiff : ContDiff ℝ 1 exFb := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hp1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have heq : exFb = fun x ↦ x 1 • e₀ + exKb x • e₁ := by
    ext x i
    fin_cases i <;> simp [exFb, exDyn, e₀, e₁]
  rw [heq]
  exact (hp1.smul contDiff_const).add (exKb_contDiff.smul contDiff_const)

/-- The closed-loop backup vector field `exFb` is globally Lipschitz on `ℝ²`. -/
theorem exFb_lipschitzWith : ∃ K : ℝ≥0, LipschitzWith K exFb := by
  refine ⟨4, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hcoord : ∀ (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), |z i| ≤ ‖z‖ := by
    intro z i
    have hsq : z i ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      fin_cases i
      · change z 0 ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2
        nlinarith [sq_nonneg (z 1)]
      · change z 1 ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2
        nlinarith [sq_nonneg (z 0)]
    have hsq' : |z i| ^ 2 ≤ ‖z‖ ^ 2 := by simpa only [sq_abs] using hsq
    nlinarith [abs_nonneg (z i), norm_nonneg z]
  have h0 : |(exFb x - exFb y) 0| ≤ ‖x - y‖ := by
    have hdiff : (exFb x - exFb y) 0 = (x - y) 1 := by
      change (exFb x) 0 - (exFb y) 0 = x 1 - y 1
      rfl
    rw [hdiff]
    exact hcoord (x - y) 1
  have h1 : |(exFb x - exFb y) 1| ≤ 3 * ‖x - y‖ := by
    have hdiff :
        (exFb x - exFb y) 1 =
          2 * (Real.tanh ((-x 0 - 2 * x 1) / 2) - Real.tanh ((-y 0 - 2 * y 1) / 2)) := by
      change (exFb x) 1 - (exFb y) 1 = _
      simp [exFb, exDyn, exKb]
      ring
    have hlip := lipschitzWith_tanh.dist_le_mul ((-x 0 - 2 * x 1) / 2) ((-y 0 - 2 * y 1) / 2)
    rw [Real.dist_eq, Real.dist_eq] at hlip
    simp only [NNReal.coe_one, one_mul] at hlip
    have hlin : |(-x 0 - 2 * x 1) / 2 - (-y 0 - 2 * y 1) / 2| =
        |(x - y) 0 + 2 * (x - y) 1| / 2 := by
      have harg : (-x 0 - 2 * x 1) / 2 - (-y 0 - 2 * y 1) / 2 =
          -(((x - y) 0 + 2 * (x - y) 1) / 2) := by
        change (-x 0 - 2 * x 1) / 2 - (-y 0 - 2 * y 1) / 2 =
          -((x 0 - y 0 + 2 * (x 1 - y 1)) / 2)
        ring
      rw [harg, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri : |(x - y) 0 + 2 * (x - y) 1| ≤ |(x - y) 0| + 2 * |(x - y) 1| := by
      calc |(x - y) 0 + 2 * (x - y) 1|
          ≤ |(x - y) 0| + |2 * (x - y) 1| := abs_add_le _ _
        _ = |(x - y) 0| + 2 * |(x - y) 1| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hcoord (x - y) 0, hcoord (x - y) 1]
  have hsq : ‖exFb x - exFb y‖ ^ 2 ≤ (4 * ‖x - y‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0sq : (exFb x - exFb y) 0 ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have : |(exFb x - exFb y) 0| ^ 2 ≤ ‖x - y‖ ^ 2 := by
        nlinarith [abs_nonneg ((exFb x - exFb y) 0), norm_nonneg (x - y)]
      simpa only [sq_abs] using this
    have h1sq : (exFb x - exFb y) 1 ^ 2 ≤ (3 * ‖x - y‖) ^ 2 := by
      have : |(exFb x - exFb y) 1| ^ 2 ≤ (3 * ‖x - y‖) ^ 2 := by
        nlinarith [abs_nonneg ((exFb x - exFb y) 1), norm_nonneg (x - y)]
      simpa only [sq_abs] using this
    nlinarith
  norm_cast
  nlinarith [norm_nonneg (exFb x - exFb y), norm_nonneg (x - y)]

/-- Matrix action of `exA` agrees with the linearized backup dynamics `(x 1, -x 0 - 2 * x 1)`
(`ECC2025.tex`, line 972). -/
theorem exLinearized_eq :
    ∀ x : EuclideanSpace ℝ (Fin 2),
      WithLp.toLp 2 (exA.mulVec x.ofLp) = WithLp.toLp 2 ![x 1, -x 0 - 2 * x 1] := by
  intro x
  have hm0 : (exA.mulVec x.ofLp) 0 = exA 0 0 * x 0 + exA 0 1 * x 1 := by
    rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two]
    rfl
  have hm1 : (exA.mulVec x.ofLp) 1 = exA 1 0 * x 0 + exA 1 1 * x 1 := by
    rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two]
    rfl
  have a00 : exA 0 0 = 0 := rfl
  have a01 : exA 0 1 = 1 := rfl
  have a10 : exA 1 0 = -1 := rfl
  have a11 : exA 1 1 = -2 := rfl
  ext i
  fin_cases i
  · change (exA.mulVec x.ofLp) 0 = x 1
    rw [hm0, a00, a01]
    ring
  · change (exA.mulVec x.ofLp) 1 = -x 0 - 2 * x 1
    rw [hm1, a10, a11]
    ring

/-- The Fréchet derivative of `exFb` at the origin equals the linear map `v ↦ exA.mulVec v`
(`ECC2025.tex`, line 972). -/
theorem exFb_fderiv_zero_apply (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ exFb 0 v = WithLp.toLp 2 (exA.mulVec v.ofLp) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have harg :
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (-x 0 - 2 * x 1) / 2)
        ((-(1 / 2 : ℝ)) • p0 + (-1 : ℝ) • p1) 0 := by
    have hfun :
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (-x 0 - 2 * x 1) / 2) =
          fun x ↦ (-(1 / 2 : ℝ)) * x 0 + (-1 : ℝ) * x 1 := by
      ext x
      ring
    rw [hfun]
    exact ((p0.hasFDerivAt (x := 0)).const_mul (-(1 / 2 : ℝ))).add
      ((p1.hasFDerivAt (x := 0)).const_mul (-1 : ℝ))
  have htanh0 : HasDerivAt Real.tanh (1 : ℝ) 0 := by
    simpa [Real.cosh_zero] using hasDerivAt_tanh 0
  have h00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
  have h01 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
  have harg0 : (-(0 : EuclideanSpace ℝ (Fin 2)) 0 - 2 * (0 : EuclideanSpace ℝ (Fin 2)) 1) / 2 =
      (0 : ℝ) := by
    rw [h00, h01]
    norm_num
  have htanh :
      HasDerivAt Real.tanh (1 : ℝ)
        ((-(0 : EuclideanSpace ℝ (Fin 2)) 0 - 2 * (0 : EuclideanSpace ℝ (Fin 2)) 1) / 2) := by
    rwa [harg0]
  have hKb :
      HasFDerivAt exKb ((2 : ℝ) • ((1 : ℝ) • ((-(1 / 2 : ℝ)) • p0 + (-1 : ℝ) • p1))) 0 := by
    have hcomp := (htanh.comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 2)) harg).const_mul (2 : ℝ)
    exact hcomp.congr_fderiv rfl
  have heq : exFb = fun x ↦ x 1 • e₀ + exKb x • e₁ := by
    ext x i
    fin_cases i
    · change (exDyn x (exKb x)) 0 = x 1 * e₀ 0 + exKb x * e₁ 0
      have hd0 : (exDyn x (exKb x)) 0 = x 1 := rfl
      have he00 : e₀ 0 = 1 := rfl
      have he10 : e₁ 0 = 0 := rfl
      rw [hd0, he00, he10]
      ring
    · change (exDyn x (exKb x)) 1 = x 1 * e₀ 1 + exKb x * e₁ 1
      have hd1 : (exDyn x (exKb x)) 1 = exKb x := rfl
      have he01 : e₀ 1 = 0 := rfl
      have he11 : e₁ 1 = 1 := rfl
      rw [hd1, he01, he11]
      ring
  have hFb :
      HasFDerivAt exFb
        (p1.smulRight e₀ +
          ((2 : ℝ) • ((1 : ℝ) • ((-(1 / 2 : ℝ)) • p0 + (-1 : ℝ) • p1))).smulRight e₁) 0 := by
    rw [heq]
    exact ((p1.hasFDerivAt (x := 0)).smul_const e₀).add (hKb.smul_const e₁)
  rw [hFb.fderiv, exLinearized_eq]
  have hv0 : p0 v = v 0 := rfl
  have hv1 : p1 v = v 1 := rfl
  have he00 : e₀ 0 = 1 := rfl
  have he01 : e₀ 1 = 0 := rfl
  have he10 : e₁ 0 = 0 := rfl
  have he11 : e₁ 1 = 1 := rfl
  ext i
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    PiLp.add_apply, PiLp.smul_apply, hv0, hv1]
  fin_cases i
  · change v 1 * e₀ 0 + (2 * (1 * (-(1 / 2) * v 0 + -1 * v 1))) * e₁ 0 = v 1
    rw [he00, he10]
    ring
  · change v 1 * e₀ 1 + (2 * (1 * (-(1 / 2) * v 0 + -1 * v 1))) * e₁ 1 = -v 0 - 2 * v 1
    rw [he01, he11]
    ring

/-- `exP` solves the continuous-time Lyapunov equation $A^\top P + P A = -I$ for the linearized
backup system `exA` with $Q = -I$ (`ECC2025.tex`, line 972). -/
theorem exLyapunov_eq : exAᵀ * exP + exP * exA = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have a00 : exA 0 0 = 0 := rfl
  have a01 : exA 0 1 = 1 := rfl
  have a10 : exA 1 0 = -1 := rfl
  have a11 : exA 1 1 = -2 := rfl
  have p00 : exP 0 0 = 3 / 2 := rfl
  have p01 : exP 0 1 = 1 / 2 := rfl
  have p10 : exP 1 0 = 1 / 2 := rfl
  have p11 : exP 1 1 = 1 / 2 := rfl
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · change exA 0 0 * exP 0 0 + exA 1 0 * exP 1 0 + (exP 0 0 * exA 0 0 + exP 0 1 * exA 1 0) =
      -(if (0 : Fin 2) = 0 then (1 : ℝ) else 0)
    rw [a00, a10, p00, p01, p10]
    norm_num
  · change exA 0 0 * exP 0 1 + exA 1 0 * exP 1 1 + (exP 0 0 * exA 0 1 + exP 0 1 * exA 1 1) =
      -(if (0 : Fin 2) = 1 then (1 : ℝ) else 0)
    rw [a00, a01, a10, a11, p00, p01, p11]
    norm_num
  · change exA 0 1 * exP 0 0 + exA 1 1 * exP 1 0 + (exP 1 0 * exA 0 0 + exP 1 1 * exA 1 0) =
      -(if (1 : Fin 2) = 0 then (1 : ℝ) else 0)
    rw [a00, a01, a10, a11, p00, p10, p11]
    norm_num
  · change exA 0 1 * exP 0 1 + exA 1 1 * exP 1 1 + (exP 1 0 * exA 0 1 + exP 1 1 * exA 1 1) =
      -(if (1 : Fin 2) = 1 then (1 : ℝ) else 0)
    rw [a01, a11, p01, p10, p11]
    norm_num

/-- Existence of a global two-sided flow `ϕ` on `[-2, 2]` (`T = 2`) for the closed-loop backup
vector field `exFb` (`ECC2025.tex`, lines 980–991). -/
theorem exFlow_isFlowOn :
    ∃ ϕ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2), IsFlowOn exFb 2 ϕ := by
  obtain ⟨K, hLip⟩ := exFb_lipschitzWith
  refine ⟨ODE.globalSolution exFb hLip, fun x ↦ ⟨ODE.globalSolution_zero exFb hLip x, ?_⟩⟩
  intro τ _
  exact (ODE.hasDerivAt_globalSolution exFb hLip x τ).hasDerivWithinAt

end ControllerAndFlow

/-! ## 4. Backup Safe Set: Compactness, Containment, Regularity, and Strict Safety -/

section BackupSafeSet

private lemma exHb_contDiff : ContDiff ℝ 1 exHb := by
  have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact contDiff_const.sub
    (((contDiff_const.mul (hp0.pow 2)).add (hp0.mul hp1)).add (contDiff_const.mul (hp1.pow 2)))

/-- Quadratic-form representation `exHb x = 1 / 10 - dotProduct x.ofLp (exP.mulVec x.ofLp)`
(`ECC2025.tex`, Eq. (59), lines 973–975). -/
theorem exHb_eq_sub_dotProduct (x : EuclideanSpace ℝ (Fin 2)) :
    exHb x = 1 / 10 - dotProduct x.ofLp (exP.mulVec x.ofLp) := by
  rw [exHb_apply, dotProduct, Fin.sum_univ_two]
  have hm0 : (exP.mulVec x.ofLp) 0 = exP 0 0 * x 0 + exP 0 1 * x 1 := by
    rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two]
    rfl
  have hm1 : (exP.mulVec x.ofLp) 1 = exP 1 0 * x 0 + exP 1 1 * x 1 := by
    rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two]
    rfl
  have p00 : exP 0 0 = 3 / 2 := rfl
  have p01 : exP 0 1 = 1 / 2 := rfl
  have p10 : exP 1 0 = 1 / 2 := rfl
  have p11 : exP 1 1 = 1 / 2 := rfl
  change 1 / 10 - (3 / 2 * x 0 ^ 2 + x 0 * x 1 + 1 / 2 * x 1 ^ 2) =
    1 / 10 - (x 0 * (exP.mulVec x.ofLp) 0 + x 1 * (exP.mulVec x.ofLp) 1)
  rw [hm0, hm1, p00, p01, p10, p11]
  ring

/-- Global upper bound `exHb y ≤ 1 / 10` for all `y ∈ ℝ²` (`ρ = 0.1`,
`ECC2025.tex`, Eq. (59), lines 973–976 and 993). -/
theorem exHb_le (y : EuclideanSpace ℝ (Fin 2)) : exHb y ≤ 1 / 10 := by
  rw [exHb_apply]
  have hpos : 0 ≤ 3 / 2 * y 0 ^ 2 + y 0 * y 1 + 1 / 2 * y 1 ^ 2 := by
    have hid : 3 / 2 * y 0 ^ 2 + y 0 * y 1 + 1 / 2 * y 1 ^ 2 =
        y 0 ^ 2 + (1 / 2) * (y 0 + y 1) ^ 2 := by ring
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 0 + y 1)]
  linarith

/-- The quadratic backup safe set `safeSet exHb` is compact
(`ECC2025.tex`, Eq. (59), line 973). -/
theorem exHb_isCompact : IsCompact (safeSet exHb) := by
  have hclosed : IsClosed (safeSet exHb) := isClosed_safeSet exHb_contDiff.continuous
  have hsub : safeSet exHb ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro x hx
    rw [mem_safeSet_iff, exHb_apply] at hx
    rw [mem_closedBall_zero_iff]
    have hquad : x 0 ^ 2 + x 1 ^ 2 ≤ 4 * (3 / 2 * x 0 ^ 2 + x 0 * x 1 + 1 / 2 * x 1 ^ 2) := by
      have hid : 4 * (3 / 2 * x 0 ^ 2 + x 0 * x 1 + 1 / 2 * x 1 ^ 2) =
          (x 0 ^ 2 + x 1 ^ 2) + (2 * x 0 + x 1) ^ 2 + x 0 ^ 2 := by ring
      nlinarith [sq_nonneg (2 * x 0 + x 1), sq_nonneg (x 0)]
    have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      linarith
    nlinarith [norm_nonneg x]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).of_isClosed_subset hclosed hsub

/-- The backup safe set `safeSet exHb` is nonempty (containing the origin). -/
theorem exHb_nonempty : (safeSet exHb).Nonempty := by
  refine ⟨0, ?_⟩
  rw [mem_safeSet_iff, exHb_apply]
  have h00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
  have h01 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
  rw [h00, h01]
  norm_num

private lemma exHb_linear_sq_le {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ safeSet exHb) :
    (x 0 + 2 * x 1) ^ 2 ≤ 9 / 10 := by
  rw [mem_safeSet_iff, exHb_apply] at hx
  have hquad : (x 0 + 2 * x 1) ^ 2 ≤ 9 * (3 / 2 * x 0 ^ 2 + x 0 * x 1 + 1 / 2 * x 1 ^ 2) := by
    have hid : 9 * (3 / 2 * x 0 ^ 2 + x 0 * x 1 + 1 / 2 * x 1 ^ 2) =
        (x 0 + 2 * x 1) ^ 2 + (1 / 2) * (5 * x 0 + x 1) ^ 2 := by ring
    nlinarith [sq_nonneg (5 * x 0 + x 1)]
  linarith

/-- On `safeSet exHb`, the unsaturated linear backup controller `-x 0 - 2 * x 1` strictly
satisfies the input bound `|-x 0 - 2 * x 1| < 2` (`ECC2025.tex`, line 976). -/
theorem exKb_linear_abs_lt_two_on_exHb (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ safeSet exHb) :
    |-x 0 - 2 * x 1| < 2 := by
  have hsq : (x 0 + 2 * x 1) ^ 2 ≤ 9 / 10 := exHb_linear_sq_le hx
  have hneg : -x 0 - 2 * x 1 = -(x 0 + 2 * x 1) := by ring
  rw [hneg, abs_neg]
  have hsq_abs : |x 0 + 2 * x 1| ^ 2 ≤ 9 / 10 := by simpa only [sq_abs] using hsq
  nlinarith [abs_nonneg (x 0 + 2 * x 1)]

/-- Inclusion $\mathcal{S}_b \subset \mathrm{Int}(\mathcal{S})$ (`ECC2025.tex`, line 976). -/
theorem exHb_subset_interior_exH : safeSet exHb ⊆ interior (safeSet exH) := by
  have hsub_pos : safeSet exHb ⊆ {x | 0 < exH x} := by
    intro x hx
    have hsq_lt : (x 0 + 2 * x 1) ^ 2 < 1 := lt_of_le_of_lt (exHb_linear_sq_le hx) (by norm_num)
    have hgt : -1 < x 0 + 2 * x 1 := by nlinarith
    change 0 < exH x
    rw [exH_apply]
    linarith
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | 0 < exH x} :=
    isOpen_lt continuous_const exH_contDiff.continuous
  exact hsub_pos.trans (interior_maximal (fun _ hx ↦ mem_safeSet_iff.mpr hx.le) hopen)

/-- Inclusion $\mathcal{S}_b \subseteq \mathcal{S}$ (`ECC2025.tex`, line 976). -/
theorem exHb_subset_exH : safeSet exHb ⊆ safeSet exH :=
  exHb_subset_interior_exH.trans interior_subset

private lemma exHb_hasFDerivAt (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt exHb
      (-((3 * y 0 + y 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (y 0 + y 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) y := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hd0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 3 / 2 * x 0 ^ 2)
      ((3 * y 0) • p0) y := by
    have h := ((p0.hasFDerivAt (x := y)).pow 2).const_mul (3 / 2 : ℝ)
    refine h.congr_fderiv ?_
    ext w
    simp [p0]
    ring
  have hd01 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * x 1)
      (y 0 • p1 + y 1 • p0) y := by
    have h := (p0.hasFDerivAt (x := y)).mul (p1.hasFDerivAt (x := y))
    refine h.congr_fderiv ?_
    ext w
    simp [p0, p1]
  have hd1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 / 2 * x 1 ^ 2)
      ((y 1) • p1) y := by
    have h := ((p1.hasFDerivAt (x := y)).pow 2).const_mul (1 / 2 : ℝ)
    refine h.congr_fderiv ?_
    ext w
    simp [p1]
    ring
  have h := (hasFDerivAt_const (1 / 10 : ℝ) y).sub ((hd0.add hd01).add hd1)
  refine h.congr_fderiv ?_
  ext w
  simp [p0, p1]
  ring

private lemma exHb_lieDeriv_eq (y : EuclideanSpace ℝ (Fin 2)) :
    lieDeriv exHb (exFb y) y =
      (y 0 ^ 2 + y 1 ^ 2) -
        2 * (y 0 + y 1) * (Real.tanh ((-y 0 - 2 * y 1) / 2) - (-y 0 - 2 * y 1) / 2) := by
  rw [lieDeriv_eq_fderiv, (exHb_hasFDerivAt y).fderiv]
  simp only [neg_apply, add_apply, smul_apply, smul_eq_mul]
  change -((3 * y 0 + y 1) * (exFb y) 0 + (y 0 + y 1) * (exFb y) 1) =
    (y 0 ^ 2 + y 1 ^ 2) -
      2 * (y 0 + y 1) * (Real.tanh ((-y 0 - 2 * y 1) / 2) - (-y 0 - 2 * y 1) / 2)
  have hv0 : (exFb y) 0 = y 1 := rfl
  have hv1 : (exFb y) 1 = 2 * Real.tanh ((-y 0 - 2 * y 1) / 2) := rfl
  rw [hv0, hv1]
  ring

private lemma abs_tanh_le_abs (s : ℝ) : |Real.tanh s| ≤ |s| := by
  have h := lipschitzWith_tanh.dist_le_mul s 0
  rw [Real.dist_eq, Real.dist_eq, Real.tanh_zero, sub_zero, sub_zero, NNReal.coe_one,
    one_mul] at h
  exact h

private lemma abs_tanh_sub_self_le_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    |Real.tanh z - z| ≤ z ^ 3 / 3 := by
  let g : ℝ → ℝ := fun s ↦ Real.tanh s - s
  have hg_deriv : ∀ s, HasDerivAt g (-(Real.tanh s ^ 2)) s := by
    intro s
    have h := (hasDerivAt_tanh s).sub (hasDerivAt_id' s)
    have hcosh : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
    have hid : (Real.cosh s ^ 2)⁻¹ - 1 = -(Real.tanh s ^ 2) := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow]
      field_simp
      linarith [Real.cosh_sq_sub_sinh_sq s]
    rwa [hid] at h
  have hcont : Continuous (fun s : ℝ ↦ -(Real.tanh s ^ 2)) := by
    have hfn : (fun s : ℝ ↦ -(Real.tanh s ^ 2)) =
        fun s ↦ -(Real.sinh s / Real.cosh s) ^ 2 := by
      ext s
      rw [Real.tanh_eq_sinh_div_cosh]
    rw [hfn]
    exact ((Real.continuous_sinh.div Real.continuous_cosh fun s ↦
      (Real.cosh_pos s).ne').pow 2).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := z)
    (fun s _ ↦ hg_deriv s) (hcont.intervalIntegrable 0 z)
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hftc
  have hbound : ‖∫ s in (0 : ℝ)..z, -(Real.tanh s ^ 2)‖ ≤ ∫ s in (0 : ℝ)..z, s ^ 2 := by
    refine intervalIntegral.norm_integral_le_of_norm_le hz ?_
      ((continuous_pow 2).intervalIntegrable 0 z)
    refine Filter.Eventually.of_forall fun s _ ↦ ?_
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _)]
    have hs_abs : |Real.tanh s| ≤ |s| := abs_tanh_le_abs s
    have : |Real.tanh s| ^ 2 ≤ |s| ^ 2 := by nlinarith [abs_nonneg (Real.tanh s)]
    simpa only [sq_abs] using this
  have hint_sq : ∫ s in (0 : ℝ)..z, s ^ 2 = z ^ 3 / 3 := by
    have hcube := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := z)
      (fun s _ ↦ by
        simpa using ((hasDerivAt_pow 3 s).div_const (3 : ℝ)))
      ((continuous_pow 2).intervalIntegrable 0 z)
    simpa using hcube
  rw [hftc, Real.norm_eq_abs] at hbound
  linarith

private lemma abs_tanh_sub_self_le (z : ℝ) : |Real.tanh z - z| ≤ |z| ^ 3 / 3 := by
  rcases le_or_gt 0 z with hz | hz
  · simpa only [abs_of_nonneg hz] using abs_tanh_sub_self_le_of_nonneg hz
  · have hneg : 0 ≤ -z := by linarith
    have hsym : Real.tanh z - z = -(Real.tanh (-z) - (-z)) := by
      rw [Real.tanh_neg]
      ring
    rw [hsym, abs_neg, ← abs_neg z]
    simpa only [abs_of_nonneg hneg] using abs_tanh_sub_self_le_of_nonneg hneg

/-- Strict positivity of `lieDeriv exHb (exFb y) y` at every nonzero point `y ∈ safeSet exHb`
(`ECC2025.tex`, line 976). -/
theorem exHb_lieDeriv_pos (y : EuclideanSpace ℝ (Fin 2)) (hy : y ≠ 0)
    (hyS : y ∈ safeSet exHb) : 0 < lieDeriv exHb (exFb y) y := by
  let z : ℝ := (-y 0 - 2 * y 1) / 2
  have hz_sq_le : z ^ 2 ≤ 1 / 4 := by
    have h910 := exHb_linear_sq_le hyS
    have hz_id : z ^ 2 = (y 0 + 2 * y 1) ^ 2 / 4 := by simp only [z]; ring
    linarith
  have hcubic := abs_tanh_sub_self_le z
  have hlin_z : |Real.tanh z - z| ≤ (1 / 12) * |z| := by
    have hsq_abs : |z| ^ 2 ≤ 1 / 4 := by simpa only [sq_abs] using hz_sq_le
    nlinarith [abs_nonneg z]
  have hz_abs : |z| = |y 0 + 2 * y 1| / 2 := by
    have hneg : z = -((y 0 + 2 * y 1) / 2) := by simp only [z]; ring
    rw [hneg, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hprod_bound :
      |2 * (y 0 + y 1) * (Real.tanh z - z)| ≤ (7 / 24) * (y 0 ^ 2 + y 1 ^ 2) := by
    have h1 : |2 * (y 0 + y 1) * (Real.tanh z - z)| =
        2 * |y 0 + y 1| * |Real.tanh z - z| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : 2 * |y 0 + y 1| * |Real.tanh z - z| ≤ (1 / 12) * (|y 0 + y 1| * |y 0 + 2 * y 1|) := by
      have hmul := mul_le_mul_of_nonneg_left hlin_z (by positivity : 0 ≤ 2 * |y 0 + y 1|)
      rw [hz_abs] at hmul
      linarith
    have h3 : 2 * (|y 0 + y 1| * |y 0 + 2 * y 1|) ≤ (y 0 + y 1) ^ 2 + (y 0 + 2 * y 1) ^ 2 := by
      have hsq_ab := sq_nonneg (|y 0 + y 1| - |y 0 + 2 * y 1|)
      have ha2 : |y 0 + y 1| ^ 2 = (y 0 + y 1) ^ 2 := sq_abs _
      have hb2 : |y 0 + 2 * y 1| ^ 2 = (y 0 + 2 * y 1) ^ 2 := sq_abs _
      nlinarith
    have h4 : (y 0 + y 1) ^ 2 + (y 0 + 2 * y 1) ^ 2 ≤ 7 * (y 0 ^ 2 + y 1 ^ 2) := by
      nlinarith [sq_nonneg (y 0 - y 1), sq_nonneg (2 * y 0 - y 1)]
    linarith
  have hnorm_pos : 0 < y 0 ^ 2 + y 1 ^ 2 := by
    have hsq : y 0 ^ 2 + y 1 ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [hsq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hy)
  rw [exHb_lieDeriv_eq]
  have hle_abs := le_abs_self (2 * (y 0 + y 1) * (Real.tanh z - z))
  change 0 < (y 0 ^ 2 + y 1 ^ 2) - 2 * (y 0 + y 1) * (Real.tanh z - z)
  linarith

/-- Strict positivity of `lieDeriv exHb (exFb y) y` on the zero level set `{y | exHb y = 0}`. -/
theorem exHb_lieDeriv_pos_zeroSet : ∀ y, exHb y = 0 → 0 < lieDeriv exHb (exFb y) y := by
  intro y hy0
  have hy_ne : y ≠ 0 := by
    rintro rfl
    rw [exHb_apply] at hy0
    have h00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    have h01 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
    rw [h00, h01] at hy0
    norm_num at hy0
  exact exHb_lieDeriv_pos y hy_ne (mem_safeSet_iff.mpr hy0.ge)

/-- `0` is a regular value of `exHb` (`ECC2025.tex`, line 988). -/
theorem exHb_regularValue : RegularValue exHb 0 :=
  regularValue_zero_of_lieDeriv_pos_zeroSet exHb_lieDeriv_pos_zeroSet

/-- The closed-loop backup system `exFb` is strictly safe with respect to `safeSet exHb`
(`ECC2025.tex`, lines 976 and 988). -/
theorem exHb_isStrictlySafe : IsStrictlySafe exFb (safeSet exHb) :=
  isStrictlySafe_of_isCompact_of_lieDeriv_pos_zeroSet exFb_contDiff.locallyLipschitz
    exHb_contDiff exHb_isCompact exHb_lieDeriv_pos_zeroSet

end BackupSafeSet

/-! ## 5. Discretized Backup Barrier Bound, Tube Identity, and Section V Summary -/

section SectionVSummary

/-- Global upper bound `discreteBackupBarrier exH exHb ϕ 2 N x ≤ 1 / 10` for every `N ≥ 1`, any
backup trajectory map `ϕ`, and every state `x ∈ ℝ²` (`ECC2025.tex`, lines 973–976 and 993). -/
theorem exDiscreteBackupBarrier_le
    {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)} {N : ℕ} [NeZero N]
    (x : EuclideanSpace ℝ (Fin 2)) :
    discreteBackupBarrier exH exHb ϕ 2 N x ≤ 1 / 10 := by
  rw [discreteBackupBarrier_apply]
  let i : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
  have hi : i.val + 1 = N := Nat.sub_add_cancel (NeZero.pos N)
  calc
    pointwiseMin (backupSubconstraint (N := N) exH exHb ϕ 2) x
        ≤ backupSubconstraint exH exHb ϕ 2 i x :=
      pointwiseMin_le (backupSubconstraint (N := N) exH exHb ϕ 2) x i
    _ = exHb (ϕ x 2) := backupSubconstraint_of_last exH exHb ϕ 2 hi x
    _ ≤ 1 / 10 := exHb_le (ϕ x 2)

/-- Backup-tube identity $T_\varepsilon = \hat{\mathcal{B}}$ for $\varepsilon = \rho = 0.1$
(`ECC2025.tex`, line 993): since `discreteBackupBarrier exH exHb ϕ 2 N x ≤ 1 / 10` everywhere on
`ℝ²`, the `(1 / 10)`-tube coincides with the entire discretized backup safe set. -/
theorem exEpsTube_eq_discreteBackupSafeSet
    {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)} {N : ℕ} [NeZero N] :
    epsTube (backupSubconstraint (N := N) exH exHb ϕ 2) (1 / 10) =
      discreteBackupSafeSet exH exHb ϕ 2 N := by
  ext x
  rw [mem_epsTube_iff, discreteBackupSafeSet_def, mem_safeSet_iff, discreteBackupBarrier_apply]
  exact and_iff_left (by
    simpa only [discreteBackupBarrier_apply] using
      exDiscreteBackupBarrier_le (ϕ := ϕ) (N := N) x)

/-- The origin `0` is an equilibrium of `exFb` and belongs to
`discreteBackupSafeSet exH exHb ϕ 2 21` for any two-sided flow `ϕ` of `exFb` on `[-2, 2]`, so the
discretized backup safe set is nonempty (`ECC2025.tex`, lines 979–991). -/
theorem exDiscreteBackupSafeSet_nonempty
    {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hϕ : IsFlowOn exFb 2 ϕ) :
    (discreteBackupSafeSet exH exHb ϕ 2 21).Nonempty := by
  have hFb0 : exFb 0 = 0 := by
    ext i
    fin_cases i <;> simp [exFb, exDyn, exKb]
  have hflow0 : EqOn (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) (ϕ 0) (Icc (-2) 2) :=
    hϕ.eq_of_hasDerivWithinAt exFb_contDiff (by norm_num) 0 rfl fun τ _ ↦ by
      simpa only [hFb0] using
        (hasDerivWithinAt_const τ (Icc (-2) 2) (0 : EuclideanSpace ℝ (Fin 2)))
  refine ⟨0, mem_discreteBackupSafeSet_iff.mpr fun i ↦ ?_⟩
  by_cases hi : i.val + 1 = 21
  · rw [backupSubconstraint_of_last exH exHb ϕ 2 hi, ← hflow0 ⟨by norm_num, le_rfl⟩, exHb_apply]
    have h00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    have h01 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
    rw [h00, h01]
    norm_num
  · rw [backupSubconstraint_of_ne exH exHb ϕ 2 hi,
      ← hflow0 (uniformTimeGrid_mem_Icc_neg (by norm_num : (0 : ℝ) ≤ 2) i), exH_apply]
    have h00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    have h01 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
    rw [h00, h01]
    norm_num

/-- **Section V double-integrator summary (`ECC2025.tex`, lines 950–991)**:
collects all analytical properties established for the Section V double integrator (`u_max = 2`,
`ρ = 0.1`, `T = 2`, `N = 21`): unboundedness and non-CBF failure of `safeSet exH`, uniform input
bound and `C¹` regularity of `exKb` and `exFb`, compactness, nonemptiness, interior inclusion
$\mathcal{S}_b \subset \mathrm{Int}(\mathcal{S})$, `RegularValue exHb 0`, strict safety
`IsStrictlySafe exFb (safeSet exHb)`, and existence of a global two-sided flow `ϕ` on `[-2, 2]`
with compact discretized backup safe set `discreteBackupSafeSet exH exHb ϕ 2 21`. -/
theorem sectionV_doubleIntegrator_summary :
    ¬ Bornology.IsBounded (safeSet exH) ∧
      ¬ IsCBF exDyn exUset exH ∧
      (∀ x, exKb x ∈ exUset) ∧
      ContDiff ℝ 1 exFb ∧
      IsCompact (safeSet exHb) ∧
      (safeSet exHb).Nonempty ∧
      safeSet exHb ⊆ interior (safeSet exH) ∧
      RegularValue exHb 0 ∧
      IsStrictlySafe exFb (safeSet exHb) ∧
      ∃ ϕ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2),
        IsFlowOn exFb 2 ϕ ∧ IsCompact (discreteBackupSafeSet exH exHb ϕ 2 21) := by
  obtain ⟨ϕ, hϕ⟩ := exFlow_isFlowOn
  have hcomp_B : IsCompact (discreteBackupSafeSet exH exHb ϕ 2 21) :=
    isCompact_discreteBackupSafeSet (by norm_num) exFb_contDiff exH_contDiff exHb_contDiff
      exHb_isCompact exHb_regularValue hϕ exHb_isStrictlySafe
  exact ⟨exH_unbounded, exH_not_isCBF, exKb_mem_exUset, exFb_contDiff, exHb_isCompact,
    exHb_nonempty, exHb_subset_interior_exH, exHb_regularValue, exHb_isStrictlySafe,
    ϕ, hϕ, hcomp_B⟩

end SectionVSummary

end Papers.arxiv_2511_13499
