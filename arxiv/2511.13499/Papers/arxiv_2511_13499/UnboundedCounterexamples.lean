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

public import Papers.arxiv_2511_13499.UnboundedSoftMin
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2511_13499.ConverseCounterexamples
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section III.C Counterexamples and 2D Joint Witness for Unbounded Soft-Min CBFs

Counterexamples and non-vacuity witness for Section III.C (`General Case`, Assumption 1 and
Theorem 4) of Anil Alan and Bart De Schutter, "Uniform Feasibility For
Smoothed Backup Control Barrier Functions" (`arXiv:2511.13499v2`), proved in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Slow tail-gap counterexample**: `counterexample_unbounded_slow_gap` (`ECC2025.tex`, lines
739–744), constructing a 2D system on `EuclideanSpace ℝ (Fin 2)`
   satisfying all standing hypotheses of Theorem 4 (`ECC2025.tex`, lines 661–769)—
   `ContDiff ℝ 1`, unbounded nonempty safe set, `SatisfiesMFCQ`, `IsStrictlySafe`,
   `StrictLieBoundaryOnZeroSet`, and `UnboundedTailAssumption` with
   $\eta(r) \asymp \log \log r$ and $p = 3 > 0$—for which every $\theta > 0$ admits a point in
   `tailTube h ε R` with $L_F \tilde{h}_\theta(x) < 0$ and fails `IsECBF` for `softMin h θ`.
2. **Explicit 2D unbounded joint witness**: `witness_unboundedSoftMin_fin2`, instantiating
   `isECBF_softMin_general_openLoop` on an unbounded half-plane safe set in
   `EuclideanSpace ℝ (Fin 2)` with bounded control `Uset = Icc (-1 : ℝ) 1`, $p = 2 > 0$,
   quadratic tail gap $\eta(r) = r^2$, and `TailExponentialDomination` via
   `tailExponentialDomination_of_superlog_gap`, while showing `¬ IsCBF` for all $\theta > \theta^*$.

## Main declarations

* `Papers.arxiv_2511_13499.counterexample_unbounded_slow_gap`
* `Papers.arxiv_2511_13499.witness_unboundedSoftMin_fin2`

## Source correspondence

* Source file: `ECC2025.tex`, Section III.C (lines 636–770).

## Formalization Notes

1. **Tail domination condition (Eq. (46), lines 739–744,
   `counterexample_unbounded_slow_gap`)**: when $p > 0$ and the tail gap grows sub-logarithmically
   ($\eta(r) \asymp \log \log r$), all standing hypotheses of Theorem 4
   together with `UnboundedTailAssumption` do not suffice to keep $L_F \tilde{h}_\theta > 0$ on
   `tailTube` or render `softMin h θ` an extended CBF for any $\theta > 0$. Adding
   `TailExponentialDomination A` repairs Theorem 4 (`isECBF_softMin_general`), and holds when
   $\eta(r) / \log(1 + r) \to \infty$.
2. **2D unbounded joint witness (`witness_unboundedSoftMin_fin2`)**: demonstrates joint
   satisfiability of `ContDiff ℝ 1`, unboundedness, `StrictLieBoundaryOnZeroSet`,
   `UnboundedTailAssumption` with $p > 0$, `TailExponentialDomination`, and the `IsECBF`
   conclusion without `IsCBF` (matching Remark 1 on unbounded sets).
-/

public section

namespace Papers.arxiv_2511_13499

open Filter InnerProductSpace Metric Set Topology

/-! ## 1. Section III.C Counterexample (Slow Tail Gap Growth, 2D) -/

section SlowGapCounterexample

private noncomputable def ceSlowGapH : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun x ↦ x 1,
    fun x ↦ x 1 + (2 + Real.sin (x 0 ^ 3)) * (3 + Real.log (1 + Real.log (1 + x 0 ^ 2))),
    fun x ↦ x 0]

private noncomputable def ceSlowGapF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![1, 1]

private lemma ceSlowGap_one_add_sq_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

private lemma ceSlowGap_log_nonneg (t : ℝ) : 0 ≤ Real.log (1 + t ^ 2) :=
  Real.log_nonneg (by linarith [sq_nonneg t])

private lemma ceSlowGap_one_add_log_pos (t : ℝ) : 0 < 1 + Real.log (1 + t ^ 2) := by
  linarith [ceSlowGap_log_nonneg t]

private lemma ceSlowGap_doubleLog_nonneg (t : ℝ) :
    0 ≤ Real.log (1 + Real.log (1 + t ^ 2)) :=
  Real.log_nonneg (by linarith [ceSlowGap_log_nonneg t])

private lemma ceSlowGap_log_one_add_sq_le (t : ℝ) :
    Real.log (1 + t ^ 2) ≤ 2 * |t| := by
  have hsqrt_le : Real.sqrt (1 + t ^ 2) ≤ 1 + |t| :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_abs t, abs_nonneg t]⟩
  have h1 : 1 + t ^ 2 = Real.sqrt (1 + t ^ 2) ^ 2 :=
    (Real.sq_sqrt (ceSlowGap_one_add_sq_pos t).le).symm
  have hsqrt_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (ceSlowGap_one_add_sq_pos t)
  calc
    Real.log (1 + t ^ 2) = Real.log (Real.sqrt (1 + t ^ 2) ^ 2) := by rw [← h1]
    _ = 2 * Real.log (Real.sqrt (1 + t ^ 2)) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * (Real.sqrt (1 + t ^ 2) - 1) := by linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    _ ≤ 2 * |t| := by linarith

private lemma ceSlowGap_doubleLog_le_two_abs (t : ℝ) :
    Real.log (1 + Real.log (1 + t ^ 2)) ≤ 2 * |t| := by
  have h := Real.log_le_sub_one_of_pos (ceSlowGap_one_add_log_pos t)
  linarith [ceSlowGap_log_one_add_sq_le t]

private lemma ceSlowGapH_contDiff (i : Fin 3) : ContDiff ℝ 1 (ceSlowGapH i) := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hq : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 + (x 0) ^ 2) :=
    contDiff_const.add (p0.contDiff.pow 2)
  fin_cases i
  · exact p1.contDiff
  · have hlog1 :
        ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 + Real.log (1 + (x 0) ^ 2)) :=
      contDiff_const.add (hq.log fun x ↦ (ceSlowGap_one_add_sq_pos (x 0)).ne')
    have hlog2 :
        ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦
          3 + Real.log (1 + Real.log (1 + (x 0) ^ 2))) :=
      contDiff_const.add (hlog1.log fun x ↦ (ceSlowGap_one_add_log_pos (x 0)).ne')
    have hsin : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 + Real.sin ((x 0) ^ 3)) :=
      contDiff_const.add (Real.contDiff_sin.comp (p0.contDiff.pow 3))
    exact p1.contDiff.add (hsin.mul hlog2)
  · exact p0.contDiff

private lemma ceSlowGapF_contDiff : ContDiff ℝ 1 ceSlowGapF := contDiff_const

private lemma ceSlowGap_norm_sq_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma ceSlowGap_h0_add_three_le_h1 (x : EuclideanSpace ℝ (Fin 2)) :
    ceSlowGapH 0 x + 3 ≤ ceSlowGapH 1 x := by
  have hsin : 1 ≤ 2 + Real.sin (x 0 ^ 3) := by linarith [Real.neg_one_le_sin (x 0 ^ 3)]
  have hlog : 3 ≤ 3 + Real.log (1 + Real.log (1 + x 0 ^ 2)) := by
    linarith [ceSlowGap_doubleLog_nonneg (x 0)]
  change x 1 + 3 ≤ x 1 + (2 + Real.sin (x 0 ^ 3)) * (3 + Real.log (1 + Real.log (1 + x 0 ^ 2)))
  nlinarith

private lemma ceSlowGap_min_eq (x : EuclideanSpace ℝ (Fin 2)) :
    pointwiseMin ceSlowGapH x = min (x 0) (x 1) := by
  refine le_antisymm ?_ ?_
  · exact le_min (pointwiseMin_le ceSlowGapH x 2) (pointwiseMin_le ceSlowGapH x 0)
  · rw [le_pointwiseMin_iff]
    have h1 : min (x 0) (x 1) ≤ ceSlowGapH 1 x :=
      (min_le_right (x 0) (x 1)).trans (by
        have h := ceSlowGap_h0_add_three_le_h1 x
        change x 1 + 3 ≤ ceSlowGapH 1 x at h
        linarith)
    intro i
    fin_cases i <;> [exact min_le_right _ _; exact h1; exact min_le_left _ _]

private lemma ceSlowGap_mem_safeSet_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ safeSet (pointwiseMin ceSlowGapH) ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [mem_safeSet_iff, ceSlowGap_min_eq, le_min_iff]

private lemma ceSlowGap_one_notMem_activeSet (x : EuclideanSpace ℝ (Fin 2)) :
    (1 : Fin 3) ∉ activeSet ceSlowGapH x := by
  rw [mem_activeSet_iff]
  have hle : pointwiseMin ceSlowGapH x ≤ ceSlowGapH 0 x := pointwiseMin_le ceSlowGapH x 0
  linarith [ceSlowGap_h0_add_three_le_h1 x]

private lemma ceSlowGap_lie0 (x : EuclideanSpace ℝ (Fin 2)) :
    lieDeriv (ceSlowGapH 0) (ceSlowGapF x) x = 1 := by
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have h0_eq : ceSlowGapH 0 = p1 := rfl
  rw [h0_eq, lieDeriv_eq_fderiv, p1.fderiv]
  rfl

private lemma ceSlowGap_lie2 (x : EuclideanSpace ℝ (Fin 2)) :
    lieDeriv (ceSlowGapH 2) (ceSlowGapF x) x = 1 := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have h2_eq : ceSlowGapH 2 = p0 := rfl
  rw [h2_eq, lieDeriv_eq_fderiv, p0.fderiv]
  rfl

private lemma ceSlowGap_lie1 (x : EuclideanSpace ℝ (Fin 2)) :
    lieDeriv (ceSlowGapH 1) (ceSlowGapF x) x =
      1 + 3 * (x 0) ^ 2 * Real.cos (x 0 ^ 3) * (3 + Real.log (1 + Real.log (1 + x 0 ^ 2))) +
        (2 + Real.sin (x 0 ^ 3)) *
          (2 * x 0 / ((1 + x 0 ^ 2) * (1 + Real.log (1 + x 0 ^ 2)))) := by
  let t : ℝ := x 0
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp0_x : p0 x = t := rfl
  let L : ℝ := 3 + Real.log (1 + Real.log (1 + t ^ 2))
  let D : ℝ := 1 + Real.log (1 + t ^ 2)
  have hd_q : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + (p0 y) ^ 2)
      ((2 * t) • p0) x := by
    have h := ((p0.hasFDerivAt (x := x)).pow 2).const_add (1 : ℝ)
    refine h.congr_fderiv ?_
    ext v
    simp [hp0_x]
  have hd_log1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + Real.log (1 + (p0 y) ^ 2))
      ((2 * t / (1 + t ^ 2)) • p0) x := by
    have h := (hd_q.log (ceSlowGap_one_add_sq_pos t).ne').const_add (1 : ℝ)
    refine h.congr_fderiv ?_
    ext v
    simp only [hp0_x, smul_apply, smul_eq_mul]
    ring
  have hd_L : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ 3 + Real.log (1 + Real.log (1 + (p0 y) ^ 2)))
      ((2 * t / ((1 + t ^ 2) * D)) • p0) x := by
    have h := (hd_log1.log (ceSlowGap_one_add_log_pos t).ne').const_add (3 : ℝ)
    refine h.congr_fderiv ?_
    ext v
    simp only [hp0_x, D, smul_apply, smul_eq_mul]
    have hq_ne : 1 + t ^ 2 ≠ 0 := (ceSlowGap_one_add_sq_pos t).ne'
    have hD_ne : 1 + Real.log (1 + t ^ 2) ≠ 0 := (ceSlowGap_one_add_log_pos t).ne'
    field_simp [hq_ne, hD_ne]
  have hd_sin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 + Real.sin ((p0 y) ^ 3))
      ((3 * t ^ 2 * Real.cos (t ^ 3)) • p0) x := by
    have h := (((p0.hasFDerivAt (x := x)).pow 3).sin).const_add (2 : ℝ)
    refine h.congr_fderiv ?_
    ext v
    simp [hp0_x]
    ring
  have hd_prod : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (2 + Real.sin ((p0 y) ^ 3)) * (3 + Real.log (1 + Real.log (1 + (p0 y) ^ 2))))
      ((3 * t ^ 2 * Real.cos (t ^ 3) * L +
        (2 + Real.sin (t ^ 3)) * (2 * t / ((1 + t ^ 2) * D))) • p0) x := by
    have h := hd_sin.mul hd_L
    refine h.congr_fderiv ?_
    ext v
    simp only [hp0_x, L, D, add_apply, smul_apply, smul_eq_mul]
    ring
  have h1_eq : ceSlowGapH 1 = fun y ↦ p1 y +
      (2 + Real.sin ((p0 y) ^ 3)) * (3 + Real.log (1 + Real.log (1 + (p0 y) ^ 2))) := rfl
  rw [h1_eq, lieDeriv_eq_fderiv, fderiv_fun_add p1.differentiableAt hd_prod.differentiableAt,
    add_apply, p1.fderiv, hd_prod.fderiv]
  have hF0 : p0 (ceSlowGapF x) = 1 := rfl
  have hF1 : p1 (ceSlowGapF x) = 1 := rfl
  simp only [smul_apply, hF0, hF1, smul_eq_mul, mul_one]
  dsimp [t, L, D]
  ring

private noncomputable def ceSlowGapAssumption :
    UnboundedTailAssumption ceSlowGapH ceSlowGapF where
  ε := 1
  R := 10
  η := fun r ↦ (1 / 4) * (3 + Real.log (1 + Real.log (1 + r ^ 2 / 2)))
  C := 20
  p := 3
  rInf := 1
  ε_pos := zero_lt_one
  R_pos := by norm_num
  η_pos := fun r _ ↦ by
    have hlog1 : 0 ≤ Real.log (1 + r ^ 2 / 2) := Real.log_nonneg (by nlinarith [sq_nonneg r])
    have hlog2 : 0 ≤ Real.log (1 + Real.log (1 + r ^ 2 / 2)) :=
      Real.log_nonneg (by linarith)
    linarith
  η_mono := by
    intro r₁ hr₁ r₂ hr₂ hle
    have hr₁_nn : 0 ≤ r₁ := by linarith [show (10 : ℝ) ≤ r₁ from hr₁]
    have hq_pos : 0 < 1 + r₁ ^ 2 / 2 := by positivity
    have hsq : 1 + r₁ ^ 2 / 2 ≤ 1 + r₂ ^ 2 / 2 := by nlinarith
    have hlog1 : 1 + Real.log (1 + r₁ ^ 2 / 2) ≤ 1 + Real.log (1 + r₂ ^ 2 / 2) := by
      linarith [Real.log_le_log hq_pos hsq]
    have hD_pos : 0 < 1 + Real.log (1 + r₁ ^ 2 / 2) := by
      linarith [Real.log_nonneg (by nlinarith [sq_nonneg r₁] : 1 ≤ 1 + r₁ ^ 2 / 2)]
    have hlog2 :
        Real.log (1 + Real.log (1 + r₁ ^ 2 / 2)) ≤ Real.log (1 + Real.log (1 + r₂ ^ 2 / 2)) :=
      Real.log_le_log hD_pos hlog1
    linarith
  η_tendsto := by
    have hsq : Tendsto (fun r : ℝ ↦ 1 + r ^ 2 / 2) atTop atTop :=
      Filter.tendsto_atTop_add_const_left atTop 1
        ((tendsto_pow_atTop (by norm_num)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have hlog1 : Tendsto (fun r : ℝ ↦ 1 + Real.log (1 + r ^ 2 / 2)) atTop atTop :=
      Filter.tendsto_atTop_add_const_left atTop 1 (Real.tendsto_log_atTop.comp hsq)
    have hlog2 : Tendsto (fun r : ℝ ↦ 3 + Real.log (1 + Real.log (1 + r ^ 2 / 2))) atTop atTop :=
      Filter.tendsto_atTop_add_const_left atTop 3 (Real.tendsto_log_atTop.comp hlog1)
    exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) hlog2
  gap_ge := by
    intro x hx j hj
    have htube := (mem_epsTube_iff ceSlowGapH 1 x).mp (mem_tailTube_iff.mp hx).1
    rw [ceSlowGap_min_eq, le_min_iff] at htube
    have hx0_nn : 0 ≤ x 0 := htube.1.1
    have hx1_nn : 0 ≤ x 1 := htube.1.2
    have hmin_le : min (x 0) (x 1) ≤ 1 := htube.2
    have hnorm_gt : 10 < ‖x‖ := (mem_tailTube_iff.mp hx).2
    have hnsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := ceSlowGap_norm_sq_eq x
    have hη_le : (1 / 4) * (3 + Real.log (1 + Real.log (1 + ‖x‖ ^ 2 / 2))) ≤
        3 / 4 + ‖x‖ / 2 := by
      have hq_pos : 0 < 1 + ‖x‖ ^ 2 / 2 := by positivity
      have hD_pos : 0 < 1 + Real.log (1 + ‖x‖ ^ 2 / 2) := by
        linarith [Real.log_nonneg (by nlinarith [sq_nonneg ‖x‖] : 1 ≤ 1 + ‖x‖ ^ 2 / 2)]
      have hsq_le : 1 + ‖x‖ ^ 2 / 2 ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
      have hlog1 : 1 + Real.log (1 + ‖x‖ ^ 2 / 2) ≤ 1 + Real.log (1 + ‖x‖ ^ 2) := by
        linarith [Real.log_le_log hq_pos hsq_le]
      have hlog2 :
          Real.log (1 + Real.log (1 + ‖x‖ ^ 2 / 2)) ≤ Real.log (1 + Real.log (1 + ‖x‖ ^ 2)) :=
        Real.log_le_log hD_pos hlog1
      have hdl := ceSlowGap_doubleLog_le_two_abs ‖x‖
      rw [abs_of_nonneg (norm_nonneg x)] at hdl
      linarith
    change (1 / 4) * (3 + Real.log (1 + Real.log (1 + ‖x‖ ^ 2 / 2))) ≤ gap ceSlowGapH j x
    rw [gap_def]
    change j ∈ inactiveSet ceSlowGapH x at hj
    rw [mem_inactiveSet_iff] at hj
    by_cases hx1_le : x 1 ≤ 1
    · have hx1_sq : x 1 ^ 2 ≤ 1 := by nlinarith
      have hx0_big : 7 / 4 + ‖x‖ / 2 ≤ x 0 := by
        have hsq : (7 / 4 + ‖x‖ / 2) ^ 2 ≤ x 0 ^ 2 := by nlinarith
        nlinarith [norm_nonneg x]
      have hmin_x : pointwiseMin ceSlowGapH x = x 1 := by
        rw [ceSlowGap_min_eq]; exact min_eq_right (by linarith)
      rw [hmin_x] at hj ⊢
      fin_cases j <;> dsimp only
      · exact absurd rfl hj
      · have hhalf : ‖x‖ ^ 2 / 2 ≤ x 0 ^ 2 := by nlinarith
        have hq_pos : 0 < 1 + ‖x‖ ^ 2 / 2 := by positivity
        have hD_pos : 0 < 1 + Real.log (1 + ‖x‖ ^ 2 / 2) := by
          linarith [Real.log_nonneg (by nlinarith [sq_nonneg ‖x‖] : 1 ≤ 1 + ‖x‖ ^ 2 / 2)]
        have hlog1 : 1 + Real.log (1 + ‖x‖ ^ 2 / 2) ≤ 1 + Real.log (1 + x 0 ^ 2) := by
          linarith [Real.log_le_log hq_pos (by linarith : 1 + ‖x‖ ^ 2 / 2 ≤ 1 + x 0 ^ 2)]
        have hlog2 :
            Real.log (1 + Real.log (1 + ‖x‖ ^ 2 / 2)) ≤ Real.log (1 + Real.log (1 + x 0 ^ 2)) :=
          Real.log_le_log hD_pos hlog1
        have hsin : 1 ≤ 2 + Real.sin (x 0 ^ 3) := by linarith [Real.neg_one_le_sin (x 0 ^ 3)]
        have hL : 0 ≤ 3 + Real.log (1 + Real.log (1 + x 0 ^ 2)) := by
          linarith [ceSlowGap_doubleLog_nonneg (x 0)]
        change _ ≤ x 1 + (2 + Real.sin (x 0 ^ 3)) *
          (3 + Real.log (1 + Real.log (1 + x 0 ^ 2))) - x 1
        nlinarith [ceSlowGap_doubleLog_nonneg (x 0)]
      · change _ ≤ x 0 - x 1; linarith
    · push Not at hx1_le
      have hx0_le : x 0 ≤ 1 := by
        rcases min_cases (x 0) (x 1) with h | h <;> linarith
      have hx0_sq : x 0 ^ 2 ≤ 1 := by nlinarith
      have hx1_big : 7 / 4 + ‖x‖ / 2 ≤ x 1 := by
        have hsq : (7 / 4 + ‖x‖ / 2) ^ 2 ≤ x 1 ^ 2 := by nlinarith
        nlinarith [norm_nonneg x]
      have hmin_x : pointwiseMin ceSlowGapH x = x 0 := by
        rw [ceSlowGap_min_eq]; exact min_eq_left (by linarith)
      rw [hmin_x] at hj ⊢
      have h1 :
          (1 / 4) * (3 + Real.log (1 + Real.log (1 + ‖x‖ ^ 2 / 2))) ≤ ceSlowGapH 1 x - x 0 := by
        have h3 := ceSlowGap_h0_add_three_le_h1 x
        change x 1 + 3 ≤ ceSlowGapH 1 x at h3
        linarith
      fin_cases j
      · change _ ≤ x 1 - x 0; linarith
      · exact h1
      · exact absurd rfl hj
  C_nonneg := by norm_num
  p_nonneg := by norm_num
  inact_lie_le := by
    intro x _ j _
    change |lieDeriv (ceSlowGapH j) (ceSlowGapF x) x| ≤ (20 : ℝ) * (1 + ‖x‖) ^ (3 : ℝ)
    rw [Real.rpow_ofNat]
    have hpow3 : 1 ≤ (1 + ‖x‖) ^ 3 := by
      have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
      exact one_le_pow₀ h1
    have h0 : |lieDeriv (ceSlowGapH 0) (ceSlowGapF x) x| ≤ 20 * (1 + ‖x‖) ^ 3 := by
      rw [ceSlowGap_lie0, abs_one]; linarith
    have h2 : |lieDeriv (ceSlowGapH 2) (ceSlowGapF x) x| ≤ 20 * (1 + ‖x‖) ^ 3 := by
      rw [ceSlowGap_lie2, abs_one]; linarith
    have h1 : |lieDeriv (ceSlowGapH 1) (ceSlowGapF x) x| ≤ 20 * (1 + ‖x‖) ^ 3 := by
      rw [ceSlowGap_lie1]
      let t : ℝ := x 0
      let L : ℝ := 3 + Real.log (1 + Real.log (1 + t ^ 2))
      let D : ℝ := 1 + Real.log (1 + t ^ 2)
      have htabs_le : |t| ≤ ‖x‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2)
      have hL_nn : 0 ≤ L := by linarith [ceSlowGap_doubleLog_nonneg t]
      have hL_le : L ≤ 3 * (1 + ‖x‖) := by
        have hdl := ceSlowGap_doubleLog_le_two_abs t
        dsimp [L]; linarith [norm_nonneg x]
      have htsq_le : t ^ 2 ≤ (1 + ‖x‖) ^ 2 := by
        have : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
        nlinarith [norm_nonneg x, abs_nonneg t]
      have hterm2 : |3 * t ^ 2 * Real.cos (t ^ 3) * L| ≤ 9 * (1 + ‖x‖) ^ 3 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
          abs_of_nonneg (sq_nonneg t), abs_of_nonneg hL_nn]
        have hcos_le : 3 * t ^ 2 * |Real.cos (t ^ 3)| * L ≤ 3 * t ^ 2 * 1 * L := by
          have h1 : |Real.cos (t ^ 3)| ≤ 1 := Real.abs_cos_le_one (t ^ 3)
          have hnn : 0 ≤ 3 * t ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hnn) hL_nn
        have hmul : 3 * t ^ 2 * L ≤ 9 * (1 + ‖x‖) ^ 3 := by
          have h := mul_le_mul htsq_le hL_le hL_nn (by positivity)
          linarith
        linarith
      have hterm3 :
          |(2 + Real.sin (t ^ 3)) * (2 * t / ((1 + t ^ 2) * D))| ≤ 3 * (1 + ‖x‖) ^ 3 := by
        have hsin_nn : 0 ≤ 2 + Real.sin (t ^ 3) := by linarith [Real.neg_one_le_sin (t ^ 3)]
        have hsin_le : 2 + Real.sin (t ^ 3) ≤ 3 := by linarith [Real.sin_le_one (t ^ 3)]
        have hD_ge : 1 ≤ D := by linarith [ceSlowGap_log_nonneg t]
        have hden_pos : 0 < (1 + t ^ 2) * D := by positivity
        have hnum_le : 2 * |t| ≤ (1 + t ^ 2) * D := by
          have h1 : 2 * |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (1 - |t|)]
          nlinarith [ceSlowGap_one_add_sq_pos t]
        have hfrac_le : |2 * t / ((1 + t ^ 2) * D)| ≤ 1 := by
          rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_pos hden_pos]
          exact (div_le_one hden_pos).mpr hnum_le
        rw [abs_mul, abs_of_nonneg hsin_nn]
        have h3 : (2 + Real.sin (t ^ 3)) * |2 * t / ((1 + t ^ 2) * D)| ≤ 3 := by nlinarith
        linarith
      have hsum :
          |1 + 3 * t ^ 2 * Real.cos (t ^ 3) * L +
            (2 + Real.sin (t ^ 3)) * (2 * t / ((1 + t ^ 2) * D))| ≤ 20 * (1 + ‖x‖) ^ 3 := by
        have h1 := abs_add_le (1 + 3 * t ^ 2 * Real.cos (t ^ 3) * L)
          ((2 + Real.sin (t ^ 3)) * (2 * t / ((1 + t ^ 2) * D)))
        have h2 := abs_add_le (1 : ℝ) (3 * t ^ 2 * Real.cos (t ^ 3) * L)
        rw [abs_one] at h2
        linarith
      simpa [t, L, D] using hsum
    fin_cases j <;> [exact h0; exact h1; exact h2]
  rInf_pos := zero_lt_one
  act_lie_ge := by
    intro x _ i hi
    change (1 : ℝ) ≤ lieDeriv (ceSlowGapH i) (ceSlowGapF x) x
    have hne1 : i ≠ 1 := fun h ↦ ceSlowGap_one_notMem_activeSet x (h ▸ hi)
    have h0 : (1 : ℝ) ≤ lieDeriv (ceSlowGapH 0) (ceSlowGapF x) x := (ceSlowGap_lie0 x).ge
    have h2 : (1 : ℝ) ≤ lieDeriv (ceSlowGapH 2) (ceSlowGapF x) x := (ceSlowGap_lie2 x).ge
    fin_cases i <;> [exact h0; exact absurd rfl hne1; exact h2]

private lemma ceSlowGap_pow_le_factorial_mul_exp {u : ℝ} (hu : 1 ≤ u) (m : ℕ) :
    u ^ m ≤ (Nat.factorial (m + 1) : ℝ) * Real.exp u := by
  have hu_nn : 0 ≤ u := by linarith
  have hterm : u ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) ≤ Real.exp u :=
    (Finset.single_le_sum (fun k _ ↦ by positivity)
      (Finset.mem_range.mpr (by omega : m + 1 < m + 2))).trans
      (Real.sum_le_exp_of_nonneg hu_nn (m + 2))
  have hfac_pos : (0 : ℝ) < Nat.factorial (m + 1) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpow_le : u ^ m ≤ u ^ (m + 1) := by
    rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hu_nn m) hu
  have h1 := (div_le_iff₀ hfac_pos).mp hterm
  linarith [mul_comm (Real.exp u) (Nat.factorial (m + 1) : ℝ)]

private lemma ceSlowGap_tail_scales {t θ : ℝ} (ht_100 : 100 < t)
    (ht_big :
      4 * (2 : ℝ) ^ (Nat.ceil (2 * θ) + 1) * (Nat.factorial (Nat.ceil (2 * θ) + 1) : ℝ) *
          Real.exp (1 + 6 * θ) < t) :
    2 < t ^ 2 * Real.exp (-2 * θ * (3 + Real.log (1 + Real.log (1 + t ^ 2)))) := by
  let m : ℕ := Nat.ceil (2 * θ)
  let u : ℝ := 1 + Real.log (1 + t ^ 2)
  let v : ℝ := u / 2
  let L : ℝ := 3 + Real.log u
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    have h0 := Real.add_one_le_exp (-(1 / 2 : ℝ))
    rw [Real.exp_neg] at h0
    have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by linarith
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2)).le
    rw [inv_mul_cancel₀ (Real.exp_pos (1 / 2)).ne'] at hmul
    linarith
  have hexp_one_le : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2)]
  have h_e_lt_tsq : Real.exp 1 < 1 + t ^ 2 := by nlinarith
  have hlog_gt_one : 1 < Real.log (1 + t ^ 2) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h_e_lt_tsq
  have hu_gt_two : 2 < u := by dsimp [u]; linarith
  have hv_ge_one : 1 ≤ v := by dsimp [v]; linarith
  have hexp_v_sq : (Real.exp v) ^ 2 = Real.exp 1 * (1 + t ^ 2) := by
    rw [sq, ← Real.exp_add, show v + v = 1 + Real.log (1 + t ^ 2) by dsimp [v, u]; ring,
      Real.exp_add, Real.exp_log (ceSlowGap_one_add_sq_pos t)]
  have h1_lt_e : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have ht_lt_expv : t < Real.exp v := by
    have htsq_lt : t ^ 2 < (Real.exp v) ^ 2 := by
      have hmul : 1 + t ^ 2 < Real.exp 1 * (1 + t ^ 2) :=
        lt_mul_of_one_lt_left (ceSlowGap_one_add_sq_pos t) h1_lt_e
      linarith
    nlinarith [Real.exp_pos v]
  have hu_rpow_le : u ^ (2 * θ) ≤ (2 : ℝ) ^ m * (Nat.factorial (m + 1) : ℝ) * Real.exp v := by
    have h1 : u ^ (2 * θ) ≤ u ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil (2 * θ))
    rw [Real.rpow_natCast] at h1
    have hu_eq : u ^ m = (2 : ℝ) ^ m * v ^ m := by
      dsimp [v]; rw [← mul_pow]; congr 1; ring
    have hv_le := ceSlowGap_pow_le_factorial_mul_exp hv_ge_one m
    have h2 : (2 : ℝ) ^ m * v ^ m ≤ (2 : ℝ) ^ m * ((Nat.factorial (m + 1) : ℝ) * Real.exp v) :=
      mul_le_mul_of_nonneg_left hv_le (by positivity)
    linarith
  have hexp_L : Real.exp (-2 * θ * L) = Real.exp (-6 * θ) * (u ^ (2 * θ))⁻¹ := by
    rw [Real.rpow_def_of_pos (by linarith) _, ← Real.exp_neg, ← Real.exp_add]
    congr 1; dsimp [L]; ring
  have h1tsq_eq : 1 + t ^ 2 = Real.exp (-1) * (Real.exp v) ^ 2 := by
    have hinv : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    calc
      1 + t ^ 2 = (Real.exp (-1) * Real.exp 1) * (1 + t ^ 2) := by rw [hinv, one_mul]
      _ = Real.exp (-1) * (Real.exp 1 * (1 + t ^ 2)) := by ring
      _ = Real.exp (-1) * (Real.exp v) ^ 2 := by rw [hexp_v_sq]
  have htsq_ge : (1 / 2) * (1 + t ^ 2) ≤ t ^ 2 := by nlinarith
  have hinv_ge :
      ((2 : ℝ) ^ m * (Nat.factorial (m + 1) : ℝ) * Real.exp v)⁻¹ ≤ (u ^ (2 * θ))⁻¹ :=
    inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) hu_rpow_le
  let c : ℝ := Real.exp (-1 - 6 * θ) / ((2 : ℝ) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ))
  have hc_pos : 0 < c := by positivity
  have hcomb : c * Real.exp v ≤ t ^ 2 * Real.exp (-2 * θ * L) := by
    have hstep1 :
        (1 / 2) * (Real.exp (-1) * (Real.exp v) ^ 2) *
            (Real.exp (-6 * θ) * ((2 : ℝ) ^ m * (Nat.factorial (m + 1) : ℝ) * Real.exp v)⁻¹) ≤
          t ^ 2 * Real.exp (-2 * θ * L) := by
      rw [← h1tsq_eq, hexp_L]
      exact mul_le_mul htsq_ge (mul_le_mul_of_nonneg_left hinv_ge (Real.exp_pos _).le)
        (by positivity) (sq_nonneg t)
    have hstep2 :
        (1 / 2) * (Real.exp (-1) * (Real.exp v) ^ 2) *
            (Real.exp (-6 * θ) * ((2 : ℝ) ^ m * (Nat.factorial (m + 1) : ℝ) * Real.exp v)⁻¹) =
          c * Real.exp v := by
      have hne_exp : Real.exp v ≠ 0 := (Real.exp_pos v).ne'
      have hne_pow2 : (2 : ℝ) ^ m ≠ 0 := by positivity
      have hne_fac : (Nat.factorial (m + 1) : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
      have hexp_comb : Real.exp (-1) * Real.exp (-6 * θ) = Real.exp (-1 - 6 * θ) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp [c]
      rw [pow_succ']
      field_simp [hne_exp, hne_pow2, hne_fac]
      rw [← hexp_comb]; ring
    linarith
  have hct_gt : 4 < c * t := by
    have hscaled := mul_lt_mul_of_pos_left ht_big hc_pos
    have hcancel :
        c * (4 * (2 : ℝ) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ) * Real.exp (1 + 6 * θ)) = 4 := by
      have hne_pow2 : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
      have hne_fac : (Nat.factorial (m + 1) : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
      have hexp_inv : Real.exp (-1 - 6 * θ) * Real.exp (1 + 6 * θ) = 1 := by
        rw [← Real.exp_add]; simp
      dsimp [c]
      calc
        (Real.exp (-1 - 6 * θ) / ((2 : ℝ) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ))) *
            (4 * (2 : ℝ) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ) * Real.exp (1 + 6 * θ))
            = 4 * (Real.exp (-1 - 6 * θ) * Real.exp (1 + 6 * θ)) := by
              field_simp [hne_pow2, hne_fac]
        _ = 4 := by rw [hexp_inv, mul_one]
    linarith
  have hct_lt_expv : c * t < c * Real.exp v := mul_lt_mul_of_pos_left ht_lt_expv hc_pos
  dsimp [L] at hcomb
  linarith

private lemma ceSlowGap_neg_at_periodic_slice {θ : ℝ} (hθ : 0 < θ) {k : ℕ}
    (hk :
      (max 100 (max (Real.log 3 / θ + 10)
        (4 * (2 : ℝ) ^ (Nat.ceil (2 * θ) + 1) * (Nat.factorial (Nat.ceil (2 * θ) + 1) : ℝ) *
          Real.exp (1 + 6 * θ)))) ^ 3 < (k : ℝ)) :
    let t : ℝ := (((2 * k + 1 : ℕ) : ℝ) * Real.pi) ^ ((1 / 3 : ℝ))
    100 < t ∧
    Real.log 3 / θ + 10 < t ∧
    ∀ s ∈ Icc (0 : ℝ) (Real.log 3 / θ + 1),
      lieDeriv (softMin ceSlowGapH θ) (ceSlowGapF (WithLp.toLp 2 ![t, s]))
        (WithLp.toLp 2 ![t, s]) < 0 := by
  intro t
  let B_hi : ℝ := max 100 (max (Real.log 3 / θ + 10)
    (4 * (2 : ℝ) ^ (Nat.ceil (2 * θ) + 1) * (Nat.factorial (Nat.ceil (2 * θ) + 1) : ℝ) *
      Real.exp (1 + 6 * θ)))
  have harg_pos : 0 < ((2 * k + 1 : ℕ) : ℝ) * Real.pi := by positivity
  have ht_pos : 0 < t := Real.rpow_pos_of_pos harg_pos _
  have ht_cube : t ^ 3 = ((2 * k + 1 : ℕ) : ℝ) * Real.pi := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul harg_pos.le]
    norm_num
  have ht_cube_gt : B_hi ^ 3 < t ^ 3 := by
    rw [ht_cube]
    have hpi_ge : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have ht_gt_B : B_hi < t := by
    by_contra hle
    exact absurd (pow_le_pow_left₀ ht_pos.le (not_lt.mp hle) 3) (not_le.mpr ht_cube_gt)
  have ht_100 : 100 < t := (le_max_left _ _).trans_lt ht_gt_B
  have ht_lin : Real.log 3 / θ + 10 < t :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt ht_gt_B
  have ht_big :
      4 * (2 : ℝ) ^ (Nat.ceil (2 * θ) + 1) * (Nat.factorial (Nat.ceil (2 * θ) + 1) : ℝ) *
        Real.exp (1 + 6 * θ) < t :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt ht_gt_B
  have hsin_t : Real.sin (t ^ 3) = 0 := by
    rw [ht_cube, show ((2 * k + 1 : ℕ) : ℝ) * Real.pi = Real.pi + (k : ℝ) * (2 * Real.pi) by
      push_cast; ring]
    rw [(Real.sin_periodic.nat_mul k) Real.pi, Real.sin_pi]
  have hcos_t : Real.cos (t ^ 3) = -1 := by
    rw [ht_cube, show ((2 * k + 1 : ℕ) : ℝ) * Real.pi = Real.pi + (k : ℝ) * (2 * Real.pi) by
      push_cast; ring]
    rw [(Real.cos_periodic.nat_mul k) Real.pi, Real.cos_pi]
  have hscale := ceSlowGap_tail_scales ht_100 ht_big
  refine ⟨ht_100, ht_lin, fun s hs ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, s]
  have hx0 : x 0 = t := rfl
  have hx1 : x 1 = s := rfl
  let L : ℝ := 3 + Real.log (1 + Real.log (1 + t ^ 2))
  let D : ℝ := 1 + Real.log (1 + t ^ 2)
  have hw_rel : ∀ i : Fin 3, softMinWeight ceSlowGapH θ i x =
      Real.exp (-θ * (ceSlowGapH i x - ceSlowGapH 0 x)) * softMinWeight ceSlowGapH θ 0 x := by
    intro i
    rw [softMinWeight_def, softMinWeight_def, mul_div_assoc', ← Real.exp_add]; congr 2; ring
  have hterm : ∀ i : Fin 3,
      softMinWeight ceSlowGapH θ i x * ⟪gradient (ceSlowGapH i) x, ceSlowGapF x⟫_ℝ =
        softMinWeight ceSlowGapH θ 0 x *
          (Real.exp (-θ * (ceSlowGapH i x - ceSlowGapH 0 x)) *
            lieDeriv (ceSlowGapH i) (ceSlowGapF x) x) := fun i ↦ by
    rw [hw_rel i, lieDeriv_def]; ring
  have hlie_total :
      lieDeriv (softMin ceSlowGapH θ) (ceSlowGapF x) x =
        softMinWeight ceSlowGapH θ 0 x *
          (lieDeriv (ceSlowGapH 0) (ceSlowGapF x) x +
            Real.exp (-θ * (ceSlowGapH 1 x - ceSlowGapH 0 x)) *
              lieDeriv (ceSlowGapH 1) (ceSlowGapF x) x +
            Real.exp (-θ * (ceSlowGapH 2 x - ceSlowGapH 0 x)) *
              lieDeriv (ceSlowGapH 2) (ceSlowGapF x) x) := by
    rw [lieDeriv_def,
      gradient_softMin hθ.ne' fun i ↦ (ceSlowGapH_contDiff i).differentiable one_ne_zero x,
      sum_inner, Fin.sum_univ_three]
    simp_rw [real_inner_smul_left, hterm]
    simp only [sub_self, mul_zero, Real.exp_zero, one_mul]
    ring
  have hgap1 : ceSlowGapH 1 x - ceSlowGapH 0 x = 2 * L := by
    change x 1 + (2 + Real.sin (x 0 ^ 3)) * (3 + Real.log (1 + Real.log (1 + x 0 ^ 2))) - x 1 =
      2 * L
    rw [hx0, hsin_t]
    dsimp [L]
    ring
  have hgap2_nn : 0 ≤ ceSlowGapH 2 x - ceSlowGapH 0 x := by
    change 0 ≤ x 0 - x 1
    rw [hx0, hx1]
    linarith [hs.2]
  have hlie0_x : lieDeriv (ceSlowGapH 0) (ceSlowGapF x) x = 1 := ceSlowGap_lie0 x
  have hlie2_x : lieDeriv (ceSlowGapH 2) (ceSlowGapF x) x = 1 := ceSlowGap_lie2 x
  have hlie1_x : lieDeriv (ceSlowGapH 1) (ceSlowGapF x) x ≤ -(t ^ 2) := by
    rw [ceSlowGap_lie1, hx0, hsin_t, hcos_t]
    have hD_ge : 1 ≤ D := by linarith [ceSlowGap_log_nonneg t]
    have hL_ge : 3 ≤ L := by linarith [ceSlowGap_doubleLog_nonneg t]
    have hden_pos : 0 < (1 + t ^ 2) * D := by positivity
    have hnum_le : 2 * t ≤ (1 + t ^ 2) * D := by
      have h1 : 2 * t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (1 - t)]
      nlinarith [ceSlowGap_one_add_sq_pos t]
    have hfrac_le : 2 * t / ((1 + t ^ 2) * D) ≤ 1 := (div_le_one hden_pos).mpr hnum_le
    dsimp [L, D] at hL_ge hfrac_le ⊢
    nlinarith
  have hexp2_le : Real.exp (-θ * (ceSlowGapH 2 x - ceSlowGapH 0 x)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have h1 :
      Real.exp (-θ * (ceSlowGapH 1 x - ceSlowGapH 0 x)) *
          lieDeriv (ceSlowGapH 1) (ceSlowGapF x) x ≤
        -(t ^ 2 * Real.exp (-2 * θ * L)) := by
    rw [hgap1, show -θ * (2 * L) = -2 * θ * L by ring]
    have hmul := mul_le_mul_of_nonneg_left hlie1_x (Real.exp_pos (-2 * θ * L)).le
    linarith [mul_comm (Real.exp (-2 * θ * L)) (t ^ 2)]
  rw [hlie_total, hlie0_x, hlie2_x, mul_one]
  dsimp [L] at h1
  exact mul_neg_of_pos_of_neg (softMinWeight_pos ceSlowGapH θ 0 x) (by linarith)

/-- **Section III.C counterexample (`ECC2025.tex`, lines 739–744)**:
on `EuclideanSpace ℝ (Fin 2)` with $N = 3$, $h_0(x) = x_1$,
$h_1(x) = x_1 + (2 + \sin(x_0^3))(3 + \log(1 + \log(1 + x_0^2)))$, $h_2(x) = x_0$, and
$F(x) = (1, 1)$, all standing hypotheses of Theorem 4 (`ECC2025.tex`, lines 661–769)
hold—`ContDiff ℝ 1`, unbounded nonempty `safeSet`, `SatisfiesMFCQ`, `IsStrictlySafe`,
`StrictLieBoundaryOnZeroSet`, and `UnboundedTailAssumption h F` (with $\varepsilon = 1$,
$R = 10$, $\eta(r) = \frac{1}{4}(3 + \log(1 + \log(1 + r^2 / 2)))$, $C = 20$, $p = 3$,
$r_\infty = 1$)—yet for every $\theta > 0$ there exists
$x \in \mathrm{tailTube}\;h\;\varepsilon\;R$ with $L_F \tilde{h}_\theta(x) < 0$, and
`softMin h θ` fails `IsECBF`. -/
theorem counterexample_unbounded_slow_gap :
    ∃ (h : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (A : UnboundedTailAssumption h F),
      ContDiff ℝ 1 F ∧
      (∀ i, ContDiff ℝ 1 (h i)) ∧
      ¬ Bornology.IsBounded (safeSet (pointwiseMin h)) ∧
      (safeSet (pointwiseMin h)).Nonempty ∧
      SatisfiesMFCQ h ∧
      IsStrictlySafe F (safeSet (pointwiseMin h)) ∧
      StrictLieBoundaryOnZeroSet h F ∧
      ∀ θ > (0 : ℝ),
        (∃ x ∈ tailTube h A.ε A.R, lieDeriv (softMin h θ) (F x) x < 0) ∧
          ¬ IsECBF (fun x (_ : Unit) ↦ F x) univ (softMin h θ) := by
  have hunb : ¬ Bornology.IsBounded (safeSet (pointwiseMin ceSlowGapH)) := by
    intro hbd
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbd
    let xR : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![max C 0 + 1, 0]
    have hxR0 : xR 0 = max C 0 + 1 := rfl
    have hxR1 : xR 1 = 0 := rfl
    have hxR : xR ∈ safeSet (pointwiseMin ceSlowGapH) := by
      rw [ceSlowGap_mem_safeSet_iff, hxR0, hxR1]
      exact ⟨by linarith [le_max_right C 0], le_rfl⟩
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ safeSet (pointwiseMin ceSlowGapH) :=
      (ceSlowGap_mem_safeSet_iff 0).mpr ⟨le_rfl, le_rfl⟩
    have hdist : dist xR 0 ≤ C := hC hxR h0
    have hle := PiLp.norm_apply_le xR (0 : Fin 2)
    rw [dist_zero_right] at hdist
    rw [Real.norm_eq_abs] at hle
    rw [hxR0, abs_of_nonneg (by linarith [le_max_right C 0])] at hle
    linarith [le_max_left C 0]
  have hne : (safeSet (pointwiseMin ceSlowGapH)).Nonempty :=
    ⟨0, (ceSlowGap_mem_safeSet_iff 0).mpr ⟨le_rfl, le_rfl⟩⟩
  have hmfcq : SatisfiesMFCQ ceSlowGapH := by
    rw [satisfiesMFCQ_def]
    intro x _
    refine ⟨ceSlowGapF x, fun i hi ↦ ?_⟩
    rw [← lieDeriv_def]
    have hne1 : i ≠ 1 := fun h ↦ ceSlowGap_one_notMem_activeSet x (h ▸ hi)
    have h0 : 0 < lieDeriv (ceSlowGapH 0) (ceSlowGapF x) x := by
      rw [ceSlowGap_lie0]; exact zero_lt_one
    have h2 : 0 < lieDeriv (ceSlowGapH 2) (ceSlowGapF x) x := by
      rw [ceSlowGap_lie2]; exact zero_lt_one
    fin_cases i <;> [exact h0; exact absurd rfl hne1; exact h2]
  have hss : IsStrictlySafe ceSlowGapF (safeSet (pointwiseMin ceSlowGapH)) := by
    have hsub_int :
        {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0 ∧ 0 < z 1} ⊆
          interior (safeSet (pointwiseMin ceSlowGapH)) := by
      have hp0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      have hp1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0 ∧ 0 < z 1} :=
        (isOpen_lt continuous_const hp0).inter (isOpen_lt continuous_const hp1)
      have hsub : {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0 ∧ 0 < z 1} ⊆
          safeSet (pointwiseMin ceSlowGapH) :=
        fun z hz ↦ (ceSlowGap_mem_safeSet_iff z).mpr ⟨hz.1.le, hz.2.le⟩
      exact interior_maximal hsub hopen
    intro x₀ hx₀
    have hx₀_S := (ceSlowGap_mem_safeSet_iff x₀).mp hx₀
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x₀ + t • v
    have hy_sol : ODE.IsGlobalForwardODESol ceSlowGapF univ x₀ y := by
      refine ⟨by simp [y], fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
      have hd : HasDerivAt y v t := by
        simpa [y] using ((hasDerivAt_id t).smul_const v).const_add x₀
      exact hd.hasDerivWithinAt
    refine ⟨⟨y, hy_sol⟩, fun z hz t ht ↦ ?_⟩
    have hz_eq : z t = y t := ODE.eqOn_Ici_of_locallyLipschitzOn
      ceSlowGapF_contDiff.locallyLipschitz.locallyLipschitzOn hz hy_sol ht.le
    rw [hz_eq]
    refine hsub_int ⟨?_, ?_⟩
    · change 0 < x₀ 0 + t * 1; linarith [hx₀_S.1]
    · change 0 < x₀ 1 + t * 1; linarith [hx₀_S.2]
  have hstrict : StrictLieBoundaryOnZeroSet ceSlowGapH ceSlowGapF := by
    rw [strictLieBoundaryOnZeroSet_iff]
    intro x _ i hi
    have hne1 : i ≠ 1 := fun h ↦ ceSlowGap_one_notMem_activeSet x (h ▸ hi)
    have h0 : 0 < lieDeriv (ceSlowGapH 0) (ceSlowGapF x) x := by
      rw [ceSlowGap_lie0]; exact zero_lt_one
    have h2 : 0 < lieDeriv (ceSlowGapH 2) (ceSlowGapF x) x := by
      rw [ceSlowGap_lie2]; exact zero_lt_one
    fin_cases i <;> [exact h0; exact absurd rfl hne1; exact h2]
  refine ⟨ceSlowGapH, ceSlowGapF, ceSlowGapAssumption,
    ceSlowGapF_contDiff, ceSlowGapH_contDiff, hunb, hne, hmfcq, hss, hstrict, fun θ hθ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt
    ((max 100 (max (Real.log 3 / θ + 10)
      (4 * (2 : ℝ) ^ (Nat.ceil (2 * θ) + 1) * (Nat.factorial (Nat.ceil (2 * θ) + 1) : ℝ) *
        Real.exp (1 + 6 * θ)))) ^ 3)
  let t : ℝ := (((2 * k + 1 : ℕ) : ℝ) * Real.pi) ^ ((1 / 3 : ℝ))
  obtain ⟨ht_100, ht_lin, hslice⟩ := ceSlowGap_neg_at_periodic_slice hθ hk
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hS_nn : 0 ≤ Real.log 3 / θ + 1 := by positivity
  refine ⟨?_, ?_⟩
  · let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 0]
    have hx_tail : x ∈ tailTube ceSlowGapH ceSlowGapAssumption.ε ceSlowGapAssumption.R := by
      rw [mem_tailTube_iff, mem_epsTube_iff, ceSlowGap_min_eq]
      have hx0 : x 0 = t := rfl
      have hx1 : x 1 = 0 := rfl
      have hmin0 : min (x 0) (x 1) = 0 := by rw [hx0, hx1]; exact min_eq_right (by linarith)
      have hnsq : ‖x‖ ^ 2 = t ^ 2 := by
        rw [ceSlowGap_norm_sq_eq, hx0, hx1]; ring
      have hnorm_gt : 10 < ‖x‖ := by
        nlinarith [norm_nonneg x]
      dsimp [ceSlowGapAssumption]
      rw [hmin0]
      exact ⟨⟨le_rfl, zero_le_one⟩, hnorm_gt⟩
    exact ⟨x, hx_tail, hslice 0 ⟨le_rfl, hS_nn⟩⟩
  · rintro ⟨_, γ, hγ, hspec⟩
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let φ : ℝ → ℝ := fun s ↦ softMin ceSlowGapH θ (WithLp.toLp 2 ![t, s])
    have hcurve_eq : (fun s : ℝ ↦ WithLp.toLp 2 ![t, s]) = fun s ↦ t • e0 + s • e1 := by
      ext s i
      fin_cases i
      · change t = t * 1 + s * (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0; simp
      · change s = t * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 + s * 1; simp
    have hφ_cont : Continuous φ := by
      have hφ_eq : φ = fun s ↦ softMin ceSlowGapH θ (t • e0 + s • e1) :=
        funext fun s ↦ congrArg (softMin ceSlowGapH θ) (congrFun hcurve_eq s)
      rw [hφ_eq]
      exact (continuous_softMin (fun i ↦ (ceSlowGapH_contDiff i).continuous) θ).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hφ0 : φ 0 ≤ 0 := by
      have hle := softMin_le_pointwiseMin hθ ceSlowGapH (WithLp.toLp 2 ![t, 0])
      rw [ceSlowGap_min_eq] at hle
      have hx0 : (WithLp.toLp 2 ![t, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 0 = t := rfl
      have hx1 : (WithLp.toLp 2 ![t, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
      rw [hx0, hx1] at hle
      have hmin0 : min t (0 : ℝ) = 0 := min_eq_right (by linarith)
      dsimp [φ]; linarith
    let sMax : ℝ := Real.log 3 / θ + 1
    have hφ_hi : 0 ≤ φ sMax := by
      have hge := pointwiseMin_sub_log_div_le_softMin hθ ceSlowGapH (WithLp.toLp 2 ![t, sMax])
      rw [ceSlowGap_min_eq] at hge
      have hx0 : (WithLp.toLp 2 ![t, sMax] : EuclideanSpace ℝ (Fin 2)) 0 = t := rfl
      have hx1 : (WithLp.toLp 2 ![t, sMax] : EuclideanSpace ℝ (Fin 2)) 1 = sMax := rfl
      rw [hx0, hx1] at hge
      have hmin_s : min t sMax = sMax := min_eq_right (by dsimp [sMax]; linarith)
      change min t sMax - Real.log ↑(3 : ℕ) / θ ≤ φ sMax at hge
      rw [hmin_s] at hge
      norm_num at hge
      dsimp [sMax] at hge
      linarith
    obtain ⟨s, hs, hφs⟩ := intermediate_value_Icc hS_nn hφ_cont.continuousOn ⟨hφ0, hφ_hi⟩
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, s]
    have hy_mem : y ∈ safeSet (softMin ceSlowGapH θ) := mem_safeSet_iff.mpr (by linarith [hφs])
    have hlie_neg : lieDeriv (softMin ceSlowGapH θ) (ceSlowGapF y) y < 0 := hslice s hs
    obtain ⟨_, _, hlt⟩ := hspec y hy_mem (-lieDeriv (softMin ceSlowGapH θ) (ceSlowGapF y) y / 2)
      (by linarith)
    have hzero : softMin ceSlowGapH θ y = 0 := hφs
    rw [hzero, hγ.map_zero_left (norm_nonneg y)] at hlt
    change -0 - -lieDeriv (softMin ceSlowGapH θ) (ceSlowGapF y) y / 2 <
      lieDeriv (softMin ceSlowGapH θ) (ceSlowGapF y) y at hlt
    linarith

end SlowGapCounterexample

/-! ## 2. Explicit 2D Unbounded Joint Non-Vacuity Witness -/

section Witness2D

private noncomputable def witH : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun x ↦ x 1, fun x ↦ x 1 + 1 + x 0 ^ 2]

private noncomputable def witF (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, 1 - (x 1 - 1) * x 0 ^ 2]

private lemma witH_contDiff (i : Fin 2) : ContDiff ℝ 1 (witH i) := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  fin_cases i
  · exact p1.contDiff
  · exact (p1.contDiff.add contDiff_const).add (p0.contDiff.pow 2)

private lemma witF_contDiff : ContDiff ℝ 1 witF := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let e0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hfun : witF = fun x ↦ p0 x • e0 + (1 - (p1 x - 1) * p0 x ^ 2) • e1 := by
    ext x i
    fin_cases i
    · change x 0 = x 0 * 1 + (1 - (x 1 - 1) * x 0 ^ 2) *
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0
      simp
    · change 1 - (x 1 - 1) * x 0 ^ 2 = x 0 *
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 + (1 - (x 1 - 1) * x 0 ^ 2) * 1
      simp
  rw [hfun]
  exact (p0.contDiff.smul contDiff_const).add
    ((contDiff_const.sub ((p1.contDiff.sub contDiff_const).mul (p0.contDiff.pow 2))).smul
      contDiff_const)

private lemma wit_min_active (x : EuclideanSpace ℝ (Fin 2)) :
    pointwiseMin witH x = x 1 ∧
      activeSet witH x = {0} ∧
      inactiveSet witH x = {1} ∧
      gap witH 1 x = 1 + x 0 ^ 2 := by
  have hlt : witH 0 x < witH 1 x := by dsimp [witH]; nlinarith [sq_nonneg (x 0)]
  have hmin : pointwiseMin witH x = x 1 := by
    refine le_antisymm (pointwiseMin_le witH x 0) ?_
    rw [le_pointwiseMin_iff]
    intro i; fin_cases i <;> [exact le_rfl; exact hlt.le]
  have hact : activeSet witH x = {0} := by
    ext i; rw [mem_activeSet_iff, Finset.mem_singleton, hmin]
    fin_cases i
    · simp [witH]
    · have hne : witH 1 x ≠ x 1 := hlt.ne'
      simp [hne]
  have hinact : inactiveSet witH x = {1} := by
    rw [inactiveSet_def, hact]; decide
  have hgap : gap witH 1 x = 1 + x 0 ^ 2 := by
    rw [gap_def, hmin]; dsimp [witH]; ring
  exact ⟨hmin, hact, hinact, hgap⟩

private lemma wit_lie (x : EuclideanSpace ℝ (Fin 2)) :
    lieDeriv (witH 0) (witF x) x = 1 - (x 1 - 1) * x 0 ^ 2 ∧
      lieDeriv (witH 1) (witF x) x = 1 - (x 1 - 1) * x 0 ^ 2 + 2 * x 0 ^ 2 := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hF0 : p0 (witF x) = x 0 := rfl
  have hF1 : p1 (witF x) = 1 - (x 1 - 1) * x 0 ^ 2 := rfl
  have h0 : lieDeriv (witH 0) (witF x) x = 1 - (x 1 - 1) * x 0 ^ 2 := by
    have h0_eq : witH 0 = p1 := rfl
    rw [h0_eq, lieDeriv_eq_fderiv, p1.fderiv, hF1]
  have h1 : lieDeriv (witH 1) (witF x) x = 1 - (x 1 - 1) * x 0 ^ 2 + 2 * x 0 ^ 2 := by
    have hd_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (p0 y) ^ 2)
        ((2 * x 0) • p0) x := by
      refine ((p0.hasFDerivAt (x := x)).pow 2).congr_fderiv ?_
      ext w; simp [p0]
    have hd1 : HasFDerivAt (witH 1) (p1 + (2 * x 0) • p0) x :=
      ((p1.hasFDerivAt (x := x)).add_const 1).add hd_sq
    rw [lieDeriv_eq_fderiv, hd1.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hF0, hF1]
    ring
  exact ⟨h0, h1⟩

private noncomputable def witAssumption : UnboundedTailAssumption witH witF where
  ε := 1 / 2
  R := 2
  η := fun r ↦ r ^ 2
  C := 3
  p := 2
  rInf := 1
  ε_pos := by norm_num
  R_pos := by norm_num
  η_pos := fun r hr ↦ by nlinarith
  η_mono := fun r₁ hr₁ r₂ _ hle ↦ by
    have hr₁_nn : 0 ≤ r₁ := by linarith [show (2 : ℝ) ≤ r₁ from hr₁]
    nlinarith
  η_tendsto := tendsto_pow_atTop (by norm_num)
  gap_ge := by
    intro x hx j hj
    obtain ⟨hmin, _, hinact, hgap⟩ := wit_min_active x
    change j ∈ inactiveSet witH x at hj
    rw [hinact, Finset.mem_singleton] at hj; subst hj
    have htube := (mem_epsTube_iff witH (1 / 2) x).mp (mem_tailTube_iff.mp hx).1
    rw [hmin] at htube
    have hnsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hx1_sq : x 1 ^ 2 ≤ 1 / 4 := by nlinarith [htube.1, htube.2]
    change _ ≤ gap witH 1 x
    rw [hgap]; linarith
  C_nonneg := by norm_num
  p_nonneg := by norm_num
  inact_lie_le := by
    intro x hx j hj
    obtain ⟨hmin, _, hinact, _⟩ := wit_min_active x
    change j ∈ inactiveSet witH x at hj
    rw [hinact, Finset.mem_singleton] at hj; subst hj
    have htube := (mem_epsTube_iff witH (1 / 2) x).mp (mem_tailTube_iff.mp hx).1
    rw [hmin] at htube
    change |lieDeriv (witH 1) (witF x) x| ≤ _
    rw [(wit_lie x).2]
    have hval_nn : 0 ≤ 1 - (x 1 - 1) * x 0 ^ 2 + 2 * x 0 ^ 2 := by
      nlinarith [htube.1, htube.2, sq_nonneg (x 0)]
    have hx0_le : x 0 ^ 2 ≤ ‖x‖ ^ 2 := by
      have h := PiLp.norm_apply_le x (0 : Fin 2)
      rw [Real.norm_eq_abs] at h
      have hsq : |x 0| ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg x)])
      simpa [sq_abs] using hsq
    rw [abs_of_nonneg hval_nn, Real.rpow_ofNat]
    nlinarith [norm_nonneg x, htube.1, htube.2, sq_nonneg (x 0)]
  rInf_pos := by norm_num
  act_lie_ge := by
    intro x hx i hi
    obtain ⟨hmin, hact, _, _⟩ := wit_min_active x
    change i ∈ activeSet witH x at hi
    rw [hact, Finset.mem_singleton] at hi; subst hi
    have htube := (mem_epsTube_iff witH (1 / 2) x).mp (mem_tailTube_iff.mp hx).1
    rw [hmin] at htube
    change _ ≤ lieDeriv (witH 0) (witF x) x
    rw [(wit_lie x).1]
    nlinarith [htube.1, htube.2, sq_nonneg (x 0)]

/-- **Non-degenerate 2D unbounded joint witness**: on `EuclideanSpace ℝ (Fin 2)` with
$h_0(x) = x_1$, $h_1(x) = x_1 + 1 + x_0^2$, bounded control input $u \in [-1, 1]$,
control-affine dynamics $f(x, u) = (x_0, 1 - (x_1 - 1) x_0^2 + u)$, and feedback $k(x) = 0$, the
safe set $\{x \mid 0 \le x_1\}$ is nonempty and unbounded, `StrictLieBoundaryOnZeroSet h (fun x ↦ f
x (k x))` holds, `UnboundedTailAssumption` holds with $p = 2 > 0$ and quadratic gap $\eta(r) =
r^2$ satisfying `TailExponentialDomination`, and for all $\theta > \theta^*$, `softMin h θ` is an
extended CBF (`IsECBF f Uset`) but not a class-$\mathcal{K}$ CBF (`¬ IsCBF f Uset`). -/
theorem witness_unboundedSoftMin_fin2 :
    let h : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      ![fun x ↦ x 1, fun x ↦ x 1 + 1 + x 0 ^ 2]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun x u ↦ WithLp.toLp 2 ![x 0, 1 - (x 1 - 1) * x 0 ^ 2 + u]
    let k : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let Uset : Set ℝ := Set.Icc (-1 : ℝ) 1
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ f x (k x)
    (∀ i : Fin 2, ContDiff ℝ 1 (h i)) ∧
    ContDiff ℝ 1 F ∧
    (∀ x ∈ safeSet (pointwiseMin h), k x ∈ Uset) ∧
    ¬ Bornology.IsBounded (safeSet (pointwiseMin h)) ∧
    (safeSet (pointwiseMin h)).Nonempty ∧
    StrictLieBoundaryOnZeroSet h F ∧
    ∃ A : UnboundedTailAssumption h F,
      0 < A.p ∧ TailExponentialDomination A ∧
      ∃ θ_star > (0 : ℝ), ∀ θ > θ_star,
        IsECBF f Uset (softMin h θ) ∧
          ¬ IsCBF f Uset (softMin h θ) := by
  dsimp only
  have hf_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![x 0, 1 - (x 1 - 1) * x 0 ^ 2 + (0 : ℝ)]) = witF := by
    ext x i
    fin_cases i <;> simp [witF]
  rw [hf_eq]
  have hunb : ¬ Bornology.IsBounded (safeSet (pointwiseMin witH)) := by
    intro hbd
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbd
    let xR : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![max C 0 + 1, 0]
    have hxR : xR ∈ safeSet (pointwiseMin witH) := by
      rw [mem_safeSet_iff, (wit_min_active xR).1]; change 0 ≤ (0 : ℝ); exact le_rfl
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ safeSet (pointwiseMin witH) := by
      rw [mem_safeSet_iff, (wit_min_active 0).1]; simp
    have hdist : dist xR 0 ≤ C := hC hxR h0
    have hle := PiLp.norm_apply_le xR (0 : Fin 2)
    rw [dist_zero_right] at hdist
    rw [Real.norm_eq_abs] at hle
    have hxR0 : xR 0 = max C 0 + 1 := rfl
    rw [hxR0, abs_of_nonneg (by linarith [le_max_right C 0])] at hle
    linarith [le_max_left C 0]
  have hne : (safeSet (pointwiseMin witH)).Nonempty :=
    ⟨0, mem_safeSet_iff.mpr (by rw [(wit_min_active 0).1]; simp)⟩
  have hpos : StrictLieBoundaryOnZeroSet witH witF := by
    intro x hx0 i hi
    obtain ⟨hmin, hact, _, _⟩ := wit_min_active x
    change i ∈ activeSet witH x at hi
    rw [hact, Finset.mem_singleton] at hi; subst hi
    change pointwiseMin witH x = 0 at hx0
    rw [hmin] at hx0
    change 0 < lieDeriv (witH 0) (witF x) x
    rw [(wit_lie x).1, hx0]
    nlinarith [sq_nonneg (x 0)]
  have hdom : TailExponentialDomination witAssumption := by
    refine tailExponentialDomination_of_superlog_gap ?_
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with r hr
    have h1r_pos : 0 < 1 + r := by linarith
    have hlog_pos : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
    have hlog_le : Real.log (1 + r) ≤ r := by
      linarith [Real.log_le_sub_one_of_pos h1r_pos]
    calc
      r = r ^ 2 / r := by field_simp [(by linarith : r ≠ 0)]
      _ ≤ r ^ 2 / Real.log (1 + r) := by gcongr
  have hk_mem : ∀ x ∈ safeSet (pointwiseMin witH), (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 :=
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun x u ↦ WithLp.toLp 2 ![x 0, 1 - (x 1 - 1) * x 0 ^ 2 + u]
  have hf0_eq : witF = fun x ↦ f x (0 : ℝ) := by
    ext x i
    fin_cases i <;> simp [witF, f]
  have ⟨θ₀, hθ₀_pos, hECBF⟩ : ∃ θ_star > (0 : ℝ), ∀ θ > θ_star,
      IsECBF f (Set.Icc (-1 : ℝ) 1) (softMin witH θ) := by
    have h_gen : ∀ (F' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        F' = (fun x ↦ f x (0 : ℝ)) → LocallyLipschitz F' → StrictLieBoundaryOnZeroSet witH F' →
        ∀ A : UnboundedTailAssumption witH F', TailExponentialDomination A →
        ∃ θ_star > (0 : ℝ), ∀ θ > θ_star,
          IsECBF f (Set.Icc (-1 : ℝ) 1) (softMin witH θ) := by
      rintro F' rfl hF' hpos' A' hdom'
      exact isECBF_softMin_general_openLoop (f := f) (Uset := Set.Icc (-1 : ℝ) 1)
        (k := fun _ ↦ (0 : ℝ)) hF' witH_contDiff hk_mem hpos' A' hdom'
    exact h_gen witF hf0_eq witF_contDiff.locallyLipschitz hpos witAssumption hdom
  refine ⟨witH_contDiff, witF_contDiff, hk_mem, hunb, hne, hpos, witAssumption,
    by norm_num [witAssumption], hdom, max θ₀ 1, lt_max_of_lt_left hθ₀_pos, fun θ hθ ↦ ?_⟩
  change IsECBF f (Set.Icc (-1 : ℝ) 1) (softMin witH θ) ∧
    ¬ IsCBF f (Set.Icc (-1 : ℝ) 1) (softMin witH θ)
  have hθ₀ : θ₀ < θ := (le_max_left _ _).trans_lt hθ
  have hθ1 : 1 < θ := (le_max_right _ _).trans_lt hθ
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ1
  refine ⟨hECBF θ hθ₀, ?_⟩
  refine not_isCBF_of_tendsto_lieDeriv_atBot_on_levelSet (c := 2) fun B ↦ ?_
  let t : ℝ := max 2 (Real.sqrt (2 * |B| + 8) + 1)
  have ht2 : 2 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := by linarith
  have hsqrt_lt : Real.sqrt (2 * |B| + 8) < t := by
    linarith [le_max_right 2 (Real.sqrt (2 * |B| + 8) + 1)]
  have htsq_gt : 2 * |B| + 8 < t ^ 2 := by
    have hsq : Real.sqrt (2 * |B| + 8) ^ 2 < t ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * |B| + 8)]) hsqrt_lt
    rwa [Real.sq_sqrt (by positivity)] at hsq
  let e0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let φ : ℝ → ℝ := fun s ↦ softMin witH θ (WithLp.toLp 2 ![t, s])
  have hcurve_eq : (fun s : ℝ ↦ WithLp.toLp 2 ![t, s]) = fun s ↦ t • e0 + s • e1 := by
    ext s i
    fin_cases i
    · change t = t * 1 + s * (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0; simp
    · change s = t * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 + s * 1; simp
  have hφ_cont : Continuous φ := by
    have hφ_eq : φ = fun s ↦ softMin witH θ (t • e0 + s • e1) :=
      funext fun s ↦ congrArg (softMin witH θ) (congrFun hcurve_eq s)
    rw [hφ_eq]
    exact (continuous_softMin (fun i ↦ (witH_contDiff i).continuous) θ).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hφ2 : φ 2 ≤ 2 := by
    have hle := softMin_le_pointwiseMin hθ_pos witH (WithLp.toLp 2 ![t, 2])
    rwa [(wit_min_active (WithLp.toLp 2 ![t, 2])).1] at hle
  have hφ3 : 2 < φ 3 := by
    have hge := pointwiseMin_sub_log_div_le_softMin hθ_pos witH (WithLp.toLp 2 ![t, 3])
    rw [(wit_min_active (WithLp.toLp 2 ![t, 3])).1] at hge
    have hlog2 : Real.log 2 < 1 := by
      have h2_lt_e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      simpa [Real.log_exp] using Real.log_lt_log zero_lt_two h2_lt_e
    have hdiv_lt : Real.log 2 / θ < 1 := (div_lt_one hθ_pos).mpr (hlog2.trans hθ1)
    change (3 : ℝ) - Real.log ↑(2 : ℕ) / θ ≤ φ 3 at hge
    norm_num at hge
    linarith
  obtain ⟨s, hs, hφs⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3)
    hφ_cont.continuousOn ⟨hφ2, hφ3.le⟩
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, s]
  have hx0 : x 0 = t := rfl
  have hx1 : x 1 = s := rfl
  refine ⟨x, mem_safeSet_iff.mpr (by linarith [hφs]), hφs, fun u hu ↦ ?_⟩
  have hfu_eq : f x u = witF x + u • e1 := by
    ext i
    fin_cases i
    · change x 0 = (witF x) 0 + u * e1 0
      have he10 : e1 0 = 0 := by
        change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0 = 0
        simp
      rw [he10, mul_zero, add_zero]; rfl
    · change 1 - (x 1 - 1) * x 0 ^ 2 + u = (witF x) 1 + u * e1 1
      have he11 : e1 1 = 1 := by
        change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1 = 1
        simp
      rw [he11, mul_one]; rfl
  have hlie_eq : lieDeriv (softMin witH θ) (f x u) x =
      softMinWeight witH θ 0 x * lieDeriv (witH 0) (f x u) x +
        softMinWeight witH θ 1 x * lieDeriv (witH 1) (f x u) x := by
    rw [lieDeriv_def,
      gradient_softMin hθ_pos.ne' fun i ↦ (witH_contDiff i).differentiable one_ne_zero x,
      sum_inner, Fin.sum_univ_two]
    simp_rw [real_inner_smul_left, ← lieDeriv_def]
  have hlie0_fu : lieDeriv (witH 0) (f x u) x = lieDeriv (witH 0) (witF x) x + u := by
    rw [hfu_eq, lieDeriv_eq_fderiv, map_add, map_smul, smul_eq_mul, ← lieDeriv_eq_fderiv]
    have hp1 : fderiv ℝ (witH 0) x e1 = 1 := by
      have hhas : HasFDerivAt (witH 0) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      rw [hhas.fderiv]
      change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1 = 1
      simp
    rw [hp1, mul_one]
  have hlie1_fu : lieDeriv (witH 1) (f x u) x = lieDeriv (witH 1) (witF x) x + u := by
    rw [hfu_eq, lieDeriv_eq_fderiv, map_add, map_smul, smul_eq_mul, ← lieDeriv_eq_fderiv]
    have hgrad1 : HasFDerivAt (witH 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) +
          (2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
      have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
      have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
      have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2)
          ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
        refine (hp0.pow 2).congr_fderiv ?_
        ext w; simp
      exact (hp1.add_const (1 : ℝ)).add hsq
    rw [hgrad1.fderiv]
    have he10 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) e1 = 0 := by
      change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0 = 0
      simp
    have he11 : EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) e1 = 1 := by
      change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1 = 1
      simp
    simp [he10, he11]
  have hw_sum : softMinWeight witH θ 0 x + softMinWeight witH θ 1 x = 1 := by
    have h := sum_softMinWeight_eq_one witH θ x
    rwa [Fin.sum_univ_two] at h
  have htsq_ge4 : 4 ≤ t ^ 2 := by nlinarith
  have hw1_le_exp : softMinWeight witH θ 1 x ≤ Real.exp (-(t ^ 2)) := by
    have h1 := softMinWeight_le_exp_neg_mul_gap θ witH 1 x
    rw [(wit_min_active x).2.2.2, hx0] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    nlinarith [sq_nonneg t]
  have hexp_le_inv : Real.exp (-(t ^ 2)) ≤ (t ^ 2)⁻¹ := by
    have hle := Real.add_one_le_exp (t ^ 2)
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith)
  have hw1_le_half : softMinWeight witH θ 1 x ≤ 1 / 2 := by
    have hinv_le : (t ^ 2)⁻¹ ≤ 1 / 4 :=
      (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
    linarith
  have hw0_ge : 1 / 2 ≤ softMinWeight witH θ 0 x := by linarith
  have hu_le : u ≤ 1 := hu.2
  have hlie0_le : lieDeriv (witH 0) (f x u) x ≤ 2 - t ^ 2 := by
    rw [hlie0_fu, (wit_lie x).1, hx0, hx1]
    nlinarith [hs.1, sq_nonneg t]
  have hlie1_le : lieDeriv (witH 1) (f x u) x ≤ 2 + t ^ 2 := by
    rw [hlie1_fu, (wit_lie x).2, hx0, hx1]
    nlinarith [hs.1, sq_nonneg t]
  have hterm0 : softMinWeight witH θ 0 x * lieDeriv (witH 0) (f x u) x ≤
      (1 / 2) * (2 - t ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hlie0_le (softMinWeight_pos witH θ 0 x).le
    have h2 : softMinWeight witH θ 0 x * (2 - t ^ 2) ≤ (1 / 2) * (2 - t ^ 2) := by
      nlinarith
    linarith
  have hterm1 : softMinWeight witH θ 1 x * lieDeriv (witH 1) (f x u) x ≤ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlie1_le (softMinWeight_pos witH θ 1 x).le
    have h2 : softMinWeight witH θ 1 x * (2 + t ^ 2) ≤ (t ^ 2)⁻¹ * (2 + t ^ 2) :=
      mul_le_mul_of_nonneg_right (hw1_le_exp.trans hexp_le_inv) (by positivity)
    have h3 : (t ^ 2)⁻¹ * (2 + t ^ 2) = 2 * (t ^ 2)⁻¹ + 1 := by
      have hne : t ^ 2 ≠ 0 := by positivity
      field_simp [hne]
    have h4 : (t ^ 2)⁻¹ ≤ 1 / 4 :=
      (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
    linarith
  have hB_lt : (1 / 2) * (2 - t ^ 2) + 2 < B := by
    linarith [neg_abs_le B]
  linarith

end Witness2D

end Papers.arxiv_2511_13499
