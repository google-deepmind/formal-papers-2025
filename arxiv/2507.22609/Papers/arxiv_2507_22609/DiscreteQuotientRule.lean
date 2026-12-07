module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Pezzella, "A Structure-Preserving
   Rational Integrator for the Replicator Dynamics on the Probability Simplex",
   arXiv:2507.22609, https://arxiv.org/abs/2507.22609, DOI:
   https://doi.org/10.1016/j.cnsns.2025.109425. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22609.ConsistencyAndConvergence

/-!
# Discrete Quotient Rule and Quadrature Estimates

Formalization of the discrete quotient rule for the normalized rational integrator on
`ODE.massSimplex (Fin N) 1`:

1. **Padé reciprocal symmetry and global log-Lipschitz bounds**:
   proves `(pade22 z)⁻¹ = pade22 (-z)` (`Papers.arxiv_2507_22609.inv_pade22`) and global
   exponential growth bounds `exp (-3 * |z|) ≤ pade22 z ≤ exp (3 * |z|)` via the logarithmic
   derivative on `ℝ`, together with compact fifth-order ratio estimates
   `|pade22 a / pade22 b - exp (a - b)| ≤ C * (|a|⁵ + |b|⁵)`.
2. **Discrete quotient rule (`thm:Discrete_Quotient_Rule`)**:
   proves uniform one-step and nonuniform-iterate quotient rule approximations along
   `Papers.arxiv_2507_22609.rationalIterate`, asymptotic `O(h²)` convergence as `h → 0⁺`,
   uniform discrete ratio upper bounds along bounded-horizon meshes, and left-point rectangular
   quadrature error bounds linking the discrete quotient rule to the continuous integral quotient
   rule.

## Main declarations

- `Papers.arxiv_2507_22609.inv_pade22`, `Papers.arxiv_2507_22609.pade22_div_pade22`: Padé
  reciprocal and ratio identities.
- `Papers.arxiv_2507_22609.abs_log_pade22_le`,
  `Papers.arxiv_2507_22609.exp_neg_three_abs_le_pade22`,
  `Papers.arxiv_2507_22609.pade22_le_exp_three_abs`: global log-Lipschitz bounds on `pade22`.
- `Papers.arxiv_2507_22609.abs_pade22_div_pade22_sub_exp_le`: compact fifth-order Padé ratio
  bound.
- `Papers.arxiv_2507_22609.discrete_quotient_rule_step`,
  `Papers.arxiv_2507_22609.discrete_quotient_rule`,
  `Papers.arxiv_2507_22609.discrete_quotient_rule_isBigO`: uniform, iterate, and asymptotic
  discrete quotient rule (`C¹` and `C²` forms).
- `Papers.arxiv_2507_22609.exists_ratio_upper_bound_rationalIterate`: uniform ratio bound along
  discrete iterates on `[0, T]`.
- `Papers.arxiv_2507_22609.integral_fitnessDiff_sub_step_mul_le`,
  `Papers.arxiv_2507_22609.integral_fitnessDiff_sub_discrete_step_mul_le`: left-point
  rectangular quadrature estimates for the continuous integral quotient rule.

## Source correspondence

- Paper: `arXiv:2507.22609v1` (Section 4.1).
- Discrete quotient rule Theorem `\label{thm:Discrete_Quotient_Rule}` and
  `\label{eq:quotient_rule_Discrete}`: `Papers.arxiv_2507_22609.discrete_quotient_rule_step`,
  `Papers.arxiv_2507_22609.discrete_quotient_rule`,
  `Papers.arxiv_2507_22609.discrete_quotient_rule_isBigO`.
- Left-point quadrature remark (Section 4.1):
  `Papers.arxiv_2507_22609.integral_fitnessDiff_sub_step_mul_le`,
  `Papers.arxiv_2507_22609.integral_fitnessDiff_sub_discrete_step_mul_le`.

## Formalization Notes

None in the declarations of this module.
-/

@[expose] public section

namespace Papers.arxiv_2507_22609

open Asymptotics Filter intervalIntegral MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff NNReal Topology

section DiscreteQuotientRule

/-- Reciprocal identity `(pade22 z)⁻¹ = pade22 (-z)` for the diagonal `[2/2]` Padé approximant. -/
theorem inv_pade22 (z : ℝ) : (pade22 z)⁻¹ = pade22 (-z) := by
  rw [pade22_def, pade22_def, inv_div]
  congr 1 <;> ring

/-- Ratio identity `pade22 a / pade22 b = pade22 a * pade22 (-b)`. -/
theorem pade22_div_pade22 (a b : ℝ) : pade22 a / pade22 b = pade22 a * pade22 (-b) := by
  rw [div_eq_mul_inv, inv_pade22]

/-- Global logarithmic bound `|Real.log (pade22 z)| ≤ 3 * |z|` for all `z : ℝ`. -/
theorem abs_log_pade22_le (z : ℝ) : |Real.log (pade22 z)| ≤ 3 * |z| := by
  have hbound : ∀ w : ℝ, ‖(12 * (12 - w ^ 2) / (w ^ 2 - 6 * w + 12) ^ 2) / pade22 w‖ ≤ 3 := by
    intro w
    have hden_pos : 0 < w ^ 2 - 6 * w + 12 := by nlinarith [sq_nonneg (w - 3)]
    have hnum_pos : 0 < w ^ 2 + 6 * w + 12 := by nlinarith [sq_nonneg (w + 3)]
    have hprod_id :
        (w ^ 2 - 6 * w + 12) * (w ^ 2 + 6 * w + 12) = w ^ 4 - 12 * w ^ 2 + 144 := by ring
    have hprod_pos : 0 < w ^ 4 - 12 * w ^ 2 + 144 := hprod_id ▸ mul_pos hden_pos hnum_pos
    have heq :
        (12 * (12 - w ^ 2) / (w ^ 2 - 6 * w + 12) ^ 2) / pade22 w =
          12 * (12 - w ^ 2) / (w ^ 4 - 12 * w ^ 2 + 144) := by
      rw [pade22_def]
      field_simp [hden_pos.ne', hnum_pos.ne']
      ring
    rw [heq, Real.norm_eq_abs, abs_div, abs_of_pos hprod_pos, div_le_iff₀ hprod_pos]
    have hnum_le : |12 * (12 - w ^ 2)| ≤ 12 * (12 + w ^ 2) := by
      rw [abs_mul, show |(12 : ℝ)| = 12 by norm_num]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc |12 - w ^ 2| ≤ |(12 : ℝ)| + |w ^ 2| := abs_sub _ _
        _ = 12 + w ^ 2 := by rw [abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg w)]
    have hpoly : 12 * (12 + w ^ 2) ≤ 3 * (w ^ 4 - 12 * w ^ 2 + 144) := by
      nlinarith [sq_nonneg (w ^ 2 - 8)]
    exact hnum_le.trans hpoly
  have hderiv : ∀ w : ℝ,
      HasDerivAt (fun t ↦ Real.log (pade22 t))
        ((12 * (12 - w ^ 2) / (w ^ 2 - 6 * w + 12) ^ 2) / pade22 w) w := fun w ↦
    (hasDerivAt_pade22 w).log (pade22_ne_zero w)
  have hmv := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ ↦ (hderiv w).hasDerivWithinAt) (fun w _ ↦ hbound w) (mem_univ 0) (mem_univ z)
  simpa only [pade22_zero, Real.log_one, sub_zero, Real.norm_eq_abs] using hmv

/-- Global exponential lower bound `Real.exp (-3 * |z|) ≤ pade22 z` for all `z : ℝ`. -/
theorem exp_neg_three_abs_le_pade22 (z : ℝ) : Real.exp (-3 * |z|) ≤ pade22 z := by
  have hlog : -3 * |z| ≤ Real.log (pade22 z) := by
    have := (abs_le.mp (abs_log_pade22_le z)).1
    linarith
  simpa [Real.exp_log (pade22_pos z)] using Real.exp_le_exp.mpr hlog

/-- Global exponential upper bound `pade22 z ≤ Real.exp (3 * |z|)` for all `z : ℝ`. -/
theorem pade22_le_exp_three_abs (z : ℝ) : pade22 z ≤ Real.exp (3 * |z|) := by
  have hlog : Real.log (pade22 z) ≤ 3 * |z| := (abs_le.mp (abs_log_pade22_le z)).2
  simpa [Real.exp_log (pade22_pos z)] using Real.exp_le_exp.mpr hlog

/-- Compact fifth-order ratio approximation `|pade22 a / pade22 b - Real.exp (a - b)|` bounded by
`C * (|a|⁵ + |b|⁵)` whenever `|a| ≤ R` and `|b| ≤ R`. -/
theorem abs_pade22_div_pade22_sub_exp_le (R : ℝ) :
    ∃ C > 0, ∀ a b : ℝ, |a| ≤ R → |b| ≤ R →
      |pade22 a / pade22 b - Real.exp (a - b)| ≤ C * (|a| ^ 5 + |b| ^ 5) := by
  obtain ⟨Cp, hCp, hp⟩ := pade22_sub_exp_bound_on_Icc R
  refine ⟨max (15 * Cp) (Real.exp R * Cp), by positivity, fun a b ha hb ↦ ?_⟩
  rw [pade22_div_pade22]
  have hexp_eq : Real.exp (a - b) = Real.exp a * Real.exp (-b) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have hid :
      pade22 a * pade22 (-b) - Real.exp a * Real.exp (-b) =
        (pade22 a - Real.exp a) * pade22 (-b) +
          Real.exp a * (pade22 (-b) - Real.exp (-b)) := by ring
  have hpb : |pade22 (-b)| ≤ 15 := by
    rw [abs_of_pos (pade22_pos _)]; exact pade22_le_15 _
  have hea : |Real.exp a| ≤ Real.exp R := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self a).trans ha)
  have hnb : |-b| ≤ R := by rwa [abs_neg]
  have hp_a : |pade22 a - Real.exp a| ≤ Cp * |a| ^ 5 := hp a ha
  have hp_b : |pade22 (-b) - Real.exp (-b)| ≤ Cp * |b| ^ 5 := by
    simpa [abs_neg] using hp (-b) hnb
  rw [hexp_eq, hid]
  have htri := abs_add_le ((pade22 a - Real.exp a) * pade22 (-b))
    (Real.exp a * (pade22 (-b) - Real.exp (-b)))
  rw [abs_mul, abs_mul] at htri
  calc |(pade22 a - Real.exp a) * pade22 (-b) + Real.exp a * (pade22 (-b) - Real.exp (-b))|
      ≤ |pade22 a - Real.exp a| * |pade22 (-b)| +
          |Real.exp a| * |pade22 (-b) - Real.exp (-b)| := htri
    _ ≤ (Cp * |a| ^ 5) * 15 + Real.exp R * (Cp * |b| ^ 5) :=
        add_le_add
          (mul_le_mul hp_a hpb (abs_nonneg _) (mul_nonneg hCp.le (pow_nonneg (abs_nonneg _) 5)))
          (mul_le_mul hea hp_b (abs_nonneg _) (Real.exp_pos R).le)
    _ ≤ max (15 * Cp) (Real.exp R * Cp) * (|a| ^ 5 + |b| ^ 5) := by
        rw [mul_add]
        refine add_le_add ?_ ?_
        · calc (Cp * |a| ^ 5) * 15 = (15 * Cp) * |a| ^ 5 := by ring
            _ ≤ max (15 * Cp) (Real.exp R * Cp) * |a| ^ 5 :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (abs_nonneg _) 5)
        · calc Real.exp R * (Cp * |b| ^ 5) = (Real.exp R * Cp) * |b| ^ 5 := by ring
            _ ≤ max (15 * Cp) (Real.exp R * Cp) * |b| ^ 5 :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (abs_nonneg _) 5)

private lemma abs_pade22_ratio_halfStage_sub_exp_le {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ) (T : ℝ) :
    ∃ C > 0, ∀ h ∈ Icc 0 T, ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ∀ i j : Fin N,
      |pade22 (h * replicatorExcess f (rationalHalfStage f h ξ) i) /
          pade22 (h * replicatorExcess f (rationalHalfStage f h ξ) j) -
          Real.exp (h * fitnessDiff f ξ i j)| ≤
        C * h ^ 2 := by
  have hf_cont : ContinuousOn f (ODE.massSimplex (Fin N) 1) := fun ξ hξ ↦
    (hf ξ hξ).continuousAt.continuousWithinAt
  obtain ⟨M, hM, hG⟩ := exists_bound_replicatorExcess_on_massSimplex hf_cont
  obtain ⟨Lf, hLf⟩ := exists_lipschitzOnWith_of_contDiffAt_massSimplex hf
  obtain ⟨Cη, hCη, hη_sub⟩ := rationalHalfStage_sub_self_norm_le hf_cont
  let R : ℝ := max T 0 * M
  obtain ⟨Crat, hCrat, hrat⟩ := abs_pade22_div_pade22_sub_exp_le R
  let C : ℝ :=
    max 1 (Crat * (2 * M ^ 5 * max T 0 ^ 3) + Real.exp (2 * R) * (2 * (Lf : ℝ) * Cη))
  refine ⟨C, by positivity, fun h hh ξ hξ i j ↦ ?_⟩
  let η := rationalHalfStage f h ξ
  have hη_mem : η ∈ ODE.massSimplex (Fin N) 1 := mem_massSimplex_rationalHalfStage f h hξ
  have ha_le : |h * replicatorExcess f η i| ≤ R := by
    rw [abs_mul, abs_of_nonneg hh.1]
    exact mul_le_mul (hh.2.trans (le_max_left _ _))
      (hG η hη_mem i) (abs_nonneg _) (le_max_right _ _)
  have hb_le : |h * replicatorExcess f η j| ≤ R := by
    rw [abs_mul, abs_of_nonneg hh.1]
    exact mul_le_mul (hh.2.trans (le_max_left _ _))
      (hG η hη_mem j) (abs_nonneg _) (le_max_right _ _)
  have hpow5 :
      |h * replicatorExcess f η i| ^ 5 + |h * replicatorExcess f η j| ^ 5 ≤
        2 * M ^ 5 * max T 0 ^ 3 * h ^ 2 := by
    have hpow_k : ∀ k : Fin N, |h * replicatorExcess f η k| ^ 5 ≤ M ^ 5 * max T 0 ^ 3 * h ^ 2 :=
      fun k ↦ by
        rw [abs_mul, abs_of_nonneg hh.1, mul_pow]
        have h3 : h ^ 3 ≤ max T 0 ^ 3 :=
          pow_le_pow_left₀ hh.1 (hh.2.trans (le_max_left _ _)) 3
        have hf5 : |replicatorExcess f η k| ^ 5 ≤ M ^ 5 :=
          pow_le_pow_left₀ (abs_nonneg _) (hG η hη_mem k) 5
        calc h ^ 5 * |replicatorExcess f η k| ^ 5
            = (|replicatorExcess f η k| ^ 5 * h ^ 3) * h ^ 2 := by ring
          _ ≤ (M ^ 5 * max T 0 ^ 3) * h ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hf5 h3 (pow_nonneg hh.1 3) (pow_nonneg hM 5)) (sq_nonneg h)
          _ = M ^ 5 * max T 0 ^ 3 * h ^ 2 := by ring
    linarith [hpow_k i, hpow_k j]
  have h1 :
      |pade22 (h * replicatorExcess f η i) / pade22 (h * replicatorExcess f η j) -
          Real.exp (h * fitnessDiff f η i j)| ≤
        Crat * (2 * M ^ 5 * max T 0 ^ 3) * h ^ 2 := by
    have hsub := hrat (h * replicatorExcess f η i) (h * replicatorExcess f η j) ha_le hb_le
    rw [← mul_sub, replicatorExcess_sub] at hsub
    calc _ ≤ Crat * (2 * M ^ 5 * max T 0 ^ 3 * h ^ 2) :=
          hsub.trans (mul_le_mul_of_nonneg_left hpow5 hCrat.le)
      _ = Crat * (2 * M ^ 5 * max T 0 ^ 3) * h ^ 2 := by ring
  have h2 : |Real.exp (h * fitnessDiff f η i j) - Real.exp (h * fitnessDiff f ξ i j)| ≤
      Real.exp (2 * R) * (2 * (Lf : ℝ) * Cη) * h ^ 2 := by
    have hfit_bd : ∀ y ∈ ODE.massSimplex (Fin N) 1, |h * fitnessDiff f y i j| ≤ 2 * R :=
      fun y hy ↦ by
        rw [← replicatorExcess_sub, abs_mul, abs_of_nonneg hh.1]
        have hf2 : |replicatorExcess f y i - replicatorExcess f y j| ≤ 2 * M := by
          calc |replicatorExcess f y i - replicatorExcess f y j|
              ≤ |replicatorExcess f y i| + |replicatorExcess f y j| := abs_sub _ _
            _ ≤ M + M := add_le_add (hG y hy i) (hG y hy j)
            _ = 2 * M := by ring
        calc h * |replicatorExcess f y i - replicatorExcess f y j|
            ≤ max T 0 * (2 * M) :=
              mul_le_mul (hh.2.trans (le_max_left _ _)) hf2 (abs_nonneg _) (le_max_right _ _)
          _ = 2 * R := by dsimp [R]; ring
    have hmv := (convex_Icc (-(2 * R)) (2 * R)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.exp) (f' := Real.exp)
      (fun w _ ↦ (Real.hasDerivAt_exp w).hasDerivWithinAt)
      (fun w hw ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos w)]
        exact Real.exp_le_exp.mpr hw.2)
      (abs_le.mp (hfit_bd ξ hξ)) (abs_le.mp (hfit_bd η hη_mem))
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hdiff_f : |fitnessDiff f η i j - fitnessDiff f ξ i j| ≤ 2 * (Lf : ℝ) * (Cη * h) := by
      have hdist := hLf.dist_le_mul η hη_mem ξ hξ
      rw [dist_eq_norm, dist_eq_norm] at hdist
      have hi : |f η i - f ξ i| ≤ (Lf : ℝ) * ‖η - ξ‖ := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (f η - f ξ) i).trans hdist
      have hj : |f η j - f ξ j| ≤ (Lf : ℝ) * ‖η - ξ‖ := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (f η - f ξ) j).trans hdist
      have hη_n : ‖η - ξ‖ ≤ Cη * h := by simpa [abs_of_nonneg hh.1] using hη_sub h ξ hξ
      calc |fitnessDiff f η i j - fitnessDiff f ξ i j|
          = |(f η i - f ξ i) - (f η j - f ξ j)| := by
              simp only [fitnessDiff_def]; congr 1; ring
        _ ≤ |f η i - f ξ i| + |f η j - f ξ j| := abs_sub _ _
        _ ≤ (Lf : ℝ) * ‖η - ξ‖ + (Lf : ℝ) * ‖η - ξ‖ := add_le_add hi hj
        _ ≤ (Lf : ℝ) * (Cη * h) + (Lf : ℝ) * (Cη * h) :=
            add_le_add (mul_le_mul_of_nonneg_left hη_n (NNReal.coe_nonneg Lf))
              (mul_le_mul_of_nonneg_left hη_n (NNReal.coe_nonneg Lf))
        _ = 2 * (Lf : ℝ) * (Cη * h) := by ring
    calc |Real.exp (h * fitnessDiff f η i j) - Real.exp (h * fitnessDiff f ξ i j)|
        ≤ Real.exp (2 * R) * |h * fitnessDiff f η i j - h * fitnessDiff f ξ i j| := hmv
      _ = Real.exp (2 * R) * (h * |fitnessDiff f η i j - fitnessDiff f ξ i j|) := by
            rw [← mul_sub, abs_mul, abs_of_nonneg hh.1]
      _ ≤ Real.exp (2 * R) * (h * (2 * (Lf : ℝ) * (Cη * h))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_f hh.1)
              (Real.exp_pos _).le
      _ = Real.exp (2 * R) * (2 * (Lf : ℝ) * Cη) * h ^ 2 := by ring
  calc |pade22 (h * replicatorExcess f η i) / pade22 (h * replicatorExcess f η j) -
          Real.exp (h * fitnessDiff f ξ i j)|
      ≤ |pade22 (h * replicatorExcess f η i) / pade22 (h * replicatorExcess f η j) -
            Real.exp (h * fitnessDiff f η i j)| +
          |Real.exp (h * fitnessDiff f η i j) - Real.exp (h * fitnessDiff f ξ i j)| :=
          abs_sub_le _ _ _
    _ ≤ Crat * (2 * M ^ 5 * max T 0 ^ 3) * h ^ 2 +
          Real.exp (2 * R) * (2 * (Lf : ℝ) * Cη) * h ^ 2 := add_le_add h1 h2
    _ = (Crat * (2 * M ^ 5 * max T 0 ^ 3) +
          Real.exp (2 * R) * (2 * (Lf : ℝ) * Cη)) * h ^ 2 := by ring
    _ ≤ C * h ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg h)

/-- **One-step discrete quotient rule** under `C¹` fitness regularity: for any `T : ℝ`, there is
`C > 0` such that for all `h ∈ [0, T]`, `ξ ∈ Δ^{N-1}`, and `i, j` with `0 < ξ j`, we have
`0 < rationalStep f h ξ j` and
`rationalStep f h ξ i / rationalStep f h ξ j = (ξ i / ξ j) * (exp(h * fitnessDiff f ξ i j) + err)`
with `|err| ≤ C * h²`. -/
theorem discrete_quotient_rule_step_of_contDiffAt_one {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ) (T : ℝ) :
    ∃ C > 0, ∀ h ∈ Icc 0 T, ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ∀ i j : Fin N,
      0 < ξ j →
      0 < rationalStep f h ξ j ∧
        ∃ err : ℝ, |err| ≤ C * h ^ 2 ∧
          rationalStep f h ξ i / rationalStep f h ξ j =
            (ξ i / ξ j) * (Real.exp (h * fitnessDiff f ξ i j) + err) := by
  obtain ⟨C, hC, hratio⟩ := abs_pade22_ratio_halfStage_sub_exp_le hf T
  refine ⟨C, hC, fun h hh ξ hξ i j hξj ↦ ?_⟩
  refine ⟨rationalStep_pos f h hξ.1 (by simp [hξ.2]) hξj, ?_⟩
  let η := rationalHalfStage f h ξ
  refine ⟨pade22 (h * replicatorExcess f η i) / pade22 (h * replicatorExcess f η j) -
      Real.exp (h * fitnessDiff f ξ i j), hratio h hh ξ hξ i j, ?_⟩
  rw [rationalStep_div_eq f h hξ.1 (by simp [hξ.2]) i j]
  dsimp [η]
  ring

/-- **One-step discrete quotient rule** (`thm:Discrete_Quotient_Rule`): `C²` form matching the
hypotheses stated in `arXiv:2507.22609v1`. -/
theorem discrete_quotient_rule_step {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 2 f ξ) (T : ℝ) :
    ∃ C > 0, ∀ h ∈ Icc 0 T, ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ∀ i j : Fin N,
      0 < ξ j →
      0 < rationalStep f h ξ j ∧
        ∃ err : ℝ, |err| ≤ C * h ^ 2 ∧
          rationalStep f h ξ i / rationalStep f h ξ j =
            (ξ i / ξ j) * (Real.exp (h * fitnessDiff f ξ i j) + err) :=
  discrete_quotient_rule_step_of_contDiffAt_one (fun ξ hξ ↦ (hf ξ hξ).of_le (by norm_num)) T

/-- **Discrete quotient rule along nonuniform iterates** (`thm:Discrete_Quotient_Rule`,
`(eq:quotient_rule_Discrete)`) under `C¹` fitness regularity: along `rationalIterate f hSeq x₀`
with `hSeq n ∈ [0, T]` and `0 < x₀ j`, every step satisfies
`x^{n+1}_i / x^{n+1}_j = (x^n_i / x^n_j) * (exp(h_n * (f_i(x^n) - f_j(x^n))) + err)` with
`|err| ≤ C * h_n²`. -/
theorem discrete_quotient_rule_of_contDiffAt_one {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ) (T : ℝ) :
    ∃ C > 0, ∀ (hSeq : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin N)),
      (∀ n : ℕ, hSeq n ∈ Icc 0 T) → x₀ ∈ ODE.massSimplex (Fin N) 1 →
      ∀ i j : Fin N, 0 < x₀ j → ∀ n : ℕ,
        0 < rationalIterate f hSeq x₀ n j ∧
          0 < rationalIterate f hSeq x₀ (n + 1) j ∧
          ∃ err : ℝ, |err| ≤ C * hSeq n ^ 2 ∧
            rationalIterate f hSeq x₀ (n + 1) i / rationalIterate f hSeq x₀ (n + 1) j =
              (rationalIterate f hSeq x₀ n i / rationalIterate f hSeq x₀ n j) *
                (Real.exp (hSeq n * fitnessDiff f (rationalIterate f hSeq x₀ n) i j) + err) := by
  obtain ⟨C, hC, hstep⟩ := discrete_quotient_rule_step_of_contDiffAt_one hf T
  refine ⟨C, hC, fun hSeq x₀ hh hx₀ i j hx₀j n ↦ ?_⟩
  have hxn_mem : rationalIterate f hSeq x₀ n ∈ ODE.massSimplex (Fin N) 1 :=
    mem_massSimplex_rationalIterate f hSeq hx₀ n
  have hxn_j : 0 < rationalIterate f hSeq x₀ n j :=
    rationalIterate_pos f hSeq hx₀ hx₀j n
  obtain ⟨hnext_j, err, herr_bd, herr_eq⟩ :=
    hstep (hSeq n) (hh n) (rationalIterate f hSeq x₀ n) hxn_mem i j hxn_j
  exact ⟨hxn_j, hnext_j, err, herr_bd, by simpa only [rationalIterate_succ] using herr_eq⟩

/-- **Discrete quotient rule** (`thm:Discrete_Quotient_Rule`, `(eq:quotient_rule_Discrete)`):
`C²` form matching the theorem statement in `arXiv:2507.22609v1`. -/
theorem discrete_quotient_rule {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 2 f ξ) (T : ℝ) :
    ∃ C > 0, ∀ (hSeq : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin N)),
      (∀ n : ℕ, hSeq n ∈ Icc 0 T) → x₀ ∈ ODE.massSimplex (Fin N) 1 →
      ∀ i j : Fin N, 0 < x₀ j → ∀ n : ℕ,
        0 < rationalIterate f hSeq x₀ n j ∧
          0 < rationalIterate f hSeq x₀ (n + 1) j ∧
          ∃ err : ℝ, |err| ≤ C * hSeq n ^ 2 ∧
            rationalIterate f hSeq x₀ (n + 1) i / rationalIterate f hSeq x₀ (n + 1) j =
              (rationalIterate f hSeq x₀ n i / rationalIterate f hSeq x₀ n j) *
                (Real.exp (hSeq n * fitnessDiff f (rationalIterate f hSeq x₀ n) i j) + err) :=
  discrete_quotient_rule_of_contDiffAt_one (fun ξ hξ ↦ (hf ξ hξ).of_le (by norm_num)) T

/-- **Asymptotic discrete quotient rule** (`thm:Discrete_Quotient_Rule`): at any `ξ ∈ Δ^{N-1}`
with `0 < ξ i` and `0 < ξ j`, the scaled ratio error vanishes as `O(h²)` for `h → 0⁺`. -/
theorem discrete_quotient_rule_isBigO {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ)
    {ξ : EuclideanSpace ℝ (Fin N)} (hξ : ξ ∈ ODE.massSimplex (Fin N) 1)
    {i j : Fin N} (hξi : 0 < ξ i) (hξj : 0 < ξ j) :
    (fun h ↦ (rationalStep f h ξ i / rationalStep f h ξ j) / (ξ i / ξ j) -
      Real.exp (h * fitnessDiff f ξ i j)) =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
  obtain ⟨C, _, hstep⟩ := discrete_quotient_rule_step_of_contDiffAt_one hf 1
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun h hh ↦ ?_⟩
  obtain ⟨_, err, herr_bd, herr_eq⟩ := hstep h ⟨hh.1.le, hh.2.le⟩ ξ hξ i j hξj
  have hq0 : ξ i / ξ j ≠ 0 := (div_pos hξi hξj).ne'
  rw [herr_eq, mul_div_cancel_left₀ _ hq0, add_sub_cancel_left, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_pow, abs_of_pos hh.1]
  exact herr_bd

/-- Uniform discrete ratio bound along `rationalIterate` over any mesh on `[0, T]`:
`(x^n_i / x^n_j) ≤ (x^0_i / x^0_j) * exp(6 M T)` when `0 < x₀ j`. -/
theorem exists_ratio_upper_bound_rationalIterate {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ContinuousOn f (ODE.massSimplex (Fin N) 1)) (T : ℝ) :
    ∃ K ≥ 0, ∀ (M : ℕ) (hSeq : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin N)),
      (∀ n < M, 0 ≤ hSeq n) → timeGrid hSeq M ≤ T →
      x₀ ∈ ODE.massSimplex (Fin N) 1 → ∀ i j : Fin N, 0 < x₀ j → ∀ n ≤ M,
        rationalIterate f hSeq x₀ n i / rationalIterate f hSeq x₀ n j ≤
          (x₀ i / x₀ j) * Real.exp (K * timeGrid hSeq n) ∧
          rationalIterate f hSeq x₀ n i / rationalIterate f hSeq x₀ n j ≤
            (x₀ i / x₀ j) * Real.exp (K * max T 0) := by
  obtain ⟨Mbd, hMbd, hG⟩ := exists_bound_replicatorExcess_on_massSimplex hf
  refine ⟨6 * Mbd, by positivity, fun M hSeq x₀ hh hT hx₀ i j hx₀j ↦ ?_⟩
  have hgrid : ∀ n ≤ M,
      rationalIterate f hSeq x₀ n i / rationalIterate f hSeq x₀ n j ≤
        (x₀ i / x₀ j) * Real.exp (6 * Mbd * timeGrid hSeq n) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hnM : n < M := Nat.lt_of_succ_le hn
      have ihn := ih hnM.le
      have hη_mem : rationalHalfIterate f hSeq x₀ n ∈ ODE.massSimplex (Fin N) 1 :=
        mem_massSimplex_rationalHalfIterate f hSeq hx₀ n
      have hstep_div := rationalIterate_div_eq f hSeq hx₀ n i j
      have hratio_le :
          pade22 (hSeq n * replicatorExcess f (rationalHalfIterate f hSeq x₀ n) i) /
              pade22 (hSeq n * replicatorExcess f (rationalHalfIterate f hSeq x₀ n) j) ≤
            Real.exp (6 * Mbd * hSeq n) := by
        rw [pade22_div_pade22]
        have ha : pade22 (hSeq n * replicatorExcess f (rationalHalfIterate f hSeq x₀ n) i) ≤
            Real.exp (3 * Mbd * hSeq n) := by
          refine (pade22_le_exp_three_abs _).trans (Real.exp_le_exp.mpr ?_)
          rw [abs_mul, abs_of_nonneg (hh n hnM)]
          calc 3 * (hSeq n * |replicatorExcess f (rationalHalfIterate f hSeq x₀ n) i|)
              ≤ 3 * (hSeq n * Mbd) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hG _ hη_mem i) (hh n hnM)) (by norm_num)
            _ = 3 * Mbd * hSeq n := by ring
        have hb : pade22 (-(hSeq n * replicatorExcess f (rationalHalfIterate f hSeq x₀ n) j)) ≤
            Real.exp (3 * Mbd * hSeq n) := by
          refine (pade22_le_exp_three_abs _).trans (Real.exp_le_exp.mpr ?_)
          rw [abs_neg, abs_mul, abs_of_nonneg (hh n hnM)]
          calc 3 * (hSeq n * |replicatorExcess f (rationalHalfIterate f hSeq x₀ n) j|)
              ≤ 3 * (hSeq n * Mbd) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hG _ hη_mem j) (hh n hnM)) (by norm_num)
            _ = 3 * Mbd * hSeq n := by ring
        calc pade22 (hSeq n * replicatorExcess f (rationalHalfIterate f hSeq x₀ n) i) *
              pade22 (-(hSeq n * replicatorExcess f (rationalHalfIterate f hSeq x₀ n) j))
            ≤ Real.exp (3 * Mbd * hSeq n) * Real.exp (3 * Mbd * hSeq n) :=
              mul_le_mul ha hb (pade22_pos _).le (Real.exp_pos _).le
          _ = Real.exp (6 * Mbd * hSeq n) := by
              rw [← Real.exp_add]; congr 1; ring
      have hden_pos :
          0 ≤ pade22 (hSeq n * replicatorExcess f (rationalHalfIterate f hSeq x₀ n) i) /
            pade22 (hSeq n * replicatorExcess f (rationalHalfIterate f hSeq x₀ n) j) :=
        div_nonneg (pade22_pos _).le (pade22_pos _).le
      calc rationalIterate f hSeq x₀ (n + 1) i / rationalIterate f hSeq x₀ (n + 1) j
          = (rationalIterate f hSeq x₀ n i / rationalIterate f hSeq x₀ n j) *
              (pade22 (hSeq n * replicatorExcess f (rationalHalfIterate f hSeq x₀ n) i) /
                pade22 (hSeq n * replicatorExcess f (rationalHalfIterate f hSeq x₀ n) j)) :=
            hstep_div
        _ ≤ ((x₀ i / x₀ j) * Real.exp (6 * Mbd * timeGrid hSeq n)) *
              Real.exp (6 * Mbd * hSeq n) :=
            mul_le_mul ihn hratio_le hden_pos
              (mul_nonneg (div_nonneg (hx₀.1 i) hx₀j.le) (Real.exp_pos _).le)
        _ = (x₀ i / x₀ j) * Real.exp (6 * Mbd * timeGrid hSeq (n + 1)) := by
            rw [mul_assoc, ← Real.exp_add, timeGrid_succ]
            congr 2; ring
  intro n hn
  have h1 := hgrid n hn
  refine ⟨h1, h1.trans ?_⟩
  have htn_T : timeGrid hSeq n ≤ max T 0 :=
    ((timeGrid_mono hh hn le_rfl).trans hT).trans (le_max_left _ _)
  gcongr
  exact div_nonneg (hx₀.1 i) hx₀j.le

/-- Left-point rectangular quadrature error for the integral quotient rule along a continuous
replicator trajectory: `|∫ τ in t..(t + h), fitnessDiff f (x τ) i j - h * fitnessDiff f (x t) i j|`
`≤ C * h²` for `h ≥ 0` under `C¹` fitness regularity. -/
theorem integral_fitnessDiff_sub_step_mul_le {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ) :
    ∃ C ≥ 0, ∀ t ≥ 0, ∀ h ≥ 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin N),
      (∀ s ∈ Ici (0 : ℝ),
        x s ∈ ODE.massSimplex (Fin N) 1 ∧ HasDerivAt x (replicatorField f (x s)) s) →
      ∀ i j : Fin N,
        |(∫ τ in t..(t + h), fitnessDiff f (x τ) i j) - h * fitnessDiff f (x t) i j| ≤
          C * h ^ 2 := by
  have hf_cont : ContinuousOn f (ODE.massSimplex (Fin N) 1) := fun ξ hξ ↦
    (hf ξ hξ).continuousAt.continuousWithinAt
  obtain ⟨M, hM, hG⟩ := exists_bound_replicatorExcess_on_massSimplex hf_cont
  obtain ⟨Lf, hLf⟩ := exists_lipschitzOnWith_of_contDiffAt_massSimplex hf
  refine ⟨2 * (Lf : ℝ) * M, by positivity, fun t ht h hh x hx i j ↦ ?_⟩
  have hv_le : ∀ s ∈ Icc t (t + h), ‖replicatorField f (x s)‖ ≤ M := fun s hs ↦ by
    have hxs : x s ∈ ODE.massSimplex (Fin N) 1 := (hx s (ht.trans hs.1)).1
    rw [← sq_le_sq₀ (norm_nonneg _) hM, EuclideanSpace.real_norm_sq_eq]
    have hcoord : ∀ k : Fin N, (replicatorField f (x s) k) ^ 2 ≤ x s k * M ^ 2 := fun k ↦ by
      rw [replicatorField_apply, mul_pow]
      have hxk_le1 : x s k ≤ 1 := by
        calc x s k ≤ ∑ m : Fin N, x s m :=
              Finset.single_le_sum (fun m _ ↦ hxs.1 m) (Finset.mem_univ k)
          _ = 1 := hxs.2
      have hsq : x s k ^ 2 ≤ x s k := by nlinarith [hxs.1 k]
      have hF : replicatorExcess f (x s) k ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hG _ hxs k) 2
      exact mul_le_mul hsq hF (sq_nonneg _) (hxs.1 k)
    calc ∑ k : Fin N, (replicatorField f (x s) k) ^ 2
        ≤ ∑ k : Fin N, x s k * M ^ 2 := Finset.sum_le_sum fun k _ ↦ hcoord k
      _ = (∑ k : Fin N, x s k) * M ^ 2 := by rw [← Finset.sum_mul]
      _ = M ^ 2 := by rw [hxs.2, one_mul]
  have hconst_int :
      h * fitnessDiff f (x t) i j = ∫ _ in t..(t + h), fitnessDiff f (x t) i j := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    congr 1; ring
  have hx_cont : ContinuousOn x (Icc t (t + h)) := fun s hs ↦
    (hx s (ht.trans hs.1)).2.continuousAt.continuousWithinAt
  have hfit_cont : ContinuousOn (fun τ ↦ fitnessDiff f (x τ) i j) (Icc t (t + h)) := by
    have hfx_cont : ContinuousOn (fun τ ↦ f (x τ)) (Icc t (t + h)) :=
      hf_cont.comp hx_cont fun s hs ↦ (hx s (ht.trans hs.1)).1
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hfx_cont).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hfx_cont)
  have hfit_int : IntervalIntegrable (fun τ ↦ fitnessDiff f (x τ) i j) volume t (t + h) :=
    hfit_cont.intervalIntegrable_of_Icc (by linarith)
  rw [hconst_int, ← intervalIntegral.integral_sub hfit_int intervalIntegrable_const,
    ← Real.norm_eq_abs]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := t) (b := t + h) (C := 2 * (Lf : ℝ) * M * h) fun τ hτ ↦ by
      rw [uIoc_of_le (by linarith)] at hτ
      have hτ_Icc : τ ∈ Icc t (t + h) := ⟨hτ.1.le, hτ.2⟩
      have hmv := (convex_Icc t (t + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := x) (f' := fun s ↦ replicatorField f (x s))
        (fun s (hs : s ∈ Icc t (t + h)) ↦ (hx s (ht.trans hs.1)).2.hasDerivWithinAt)
        hv_le ⟨le_rfl, by linarith⟩ hτ_Icc
      have hstep_norm : ‖x τ - x t‖ ≤ M * h := hmv.trans <| by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ_Icc.1)]
        exact mul_le_mul_of_nonneg_left (by linarith [hτ_Icc.2]) hM
      have hdist := hLf.dist_le_mul (x τ) (hx τ (ht.trans hτ_Icc.1)).1 (x t) (hx t ht).1
      rw [dist_eq_norm, dist_eq_norm] at hdist
      have hi : |f (x τ) i - f (x t) i| ≤ (Lf : ℝ) * ‖x τ - x t‖ := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (f (x τ) - f (x t)) i).trans hdist
      have hj : |f (x τ) j - f (x t) j| ≤ (Lf : ℝ) * ‖x τ - x t‖ := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (f (x τ) - f (x t)) j).trans hdist
      rw [Real.norm_eq_abs]
      calc |fitnessDiff f (x τ) i j - fitnessDiff f (x t) i j|
          = |(f (x τ) i - f (x t) i) - (f (x τ) j - f (x t) j)| := by
              simp only [fitnessDiff_def]; congr 1; ring
        _ ≤ |f (x τ) i - f (x t) i| + |f (x τ) j - f (x t) j| := abs_sub _ _
        _ ≤ (Lf : ℝ) * ‖x τ - x t‖ + (Lf : ℝ) * ‖x τ - x t‖ := add_le_add hi hj
        _ ≤ (Lf : ℝ) * (M * h) + (Lf : ℝ) * (M * h) :=
            add_le_add (mul_le_mul_of_nonneg_left hstep_norm (NNReal.coe_nonneg Lf))
              (mul_le_mul_of_nonneg_left hstep_norm (NNReal.coe_nonneg Lf))
        _ = 2 * (Lf : ℝ) * M * h := by ring
  calc ‖∫ τ in t..(t + h), (fitnessDiff f (x τ) i j - fitnessDiff f (x t) i j)‖
      ≤ 2 * (Lf : ℝ) * M * h * |t + h - t| := hnorm
    _ = 2 * (Lf : ℝ) * M * h ^ 2 := by
        rw [add_sub_cancel_left, abs_of_nonneg hh]; ring

/-- Quadrature error comparison at discrete iterates `x^n`:
`|∫ τ in t_n..t_{n+1}, fitnessDiff f (x τ) i j - h_n * fitnessDiff f (x^n) i j| ≤ C * h²`
when `f` is `C²` on `Δ^{N-1}` (`h = max_{k < M} h_k`). -/
theorem integral_fitnessDiff_sub_discrete_step_mul_le {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 2 f ξ) (T : ℝ) :
    ∃ C > 0, ∀ (M : ℕ) (hSeq : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin N))
      (x : ℝ → EuclideanSpace ℝ (Fin N)),
      (∀ n < M, 0 < hSeq n) → timeGrid hSeq M ≤ T →
      x₀ ∈ ODE.massSimplex (Fin N) 1 → ContinuousOn x (Icc 0 T) → x 0 = x₀ →
      (∀ t ∈ Ioo 0 T, HasDerivAt x (replicatorField f (x t)) t) →
      ∀ n < M, ∀ i j : Fin N,
        |(∫ τ in (timeGrid hSeq n)..(timeGrid hSeq (n + 1)), fitnessDiff f (x τ) i j) -
            hSeq n * fitnessDiff f (rationalIterate f hSeq x₀ n) i j| ≤
          C * maxStepsize hSeq M ^ 2 := by
  have hf1 : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ := fun ξ hξ ↦
    (hf ξ hξ).of_le (by norm_num)
  obtain ⟨C₁, hC₁, hquad⟩ := integral_fitnessDiff_sub_step_mul_le hf1
  obtain ⟨C₂, hC₂, hconv⟩ := norm_sol_sub_rationalIterate_le hf T
  obtain ⟨Lf, hLf⟩ := exists_lipschitzOnWith_of_contDiffAt_massSimplex hf1
  refine ⟨max 1 (C₁ + 2 * (Lf : ℝ) * C₂ * max T 0), by positivity,
    fun M hSeq x₀ x hh hT hx₀ hx_cont hx0 hx_deriv n hn i j ↦ ?_⟩
  obtain ⟨xCan, hxCan0, hxCan_sol, huniq⟩ := existsUnique_replicatorSol_on_Icc hf1 hx₀ (T := T)
  have heq_x : EqOn x xCan (Icc 0 T) := huniq x hx_cont hx0 hx_deriv
  have hh_nn : ∀ k < M, 0 ≤ hSeq k := fun k hk ↦ (hh k hk).le
  have htn_nn : 0 ≤ timeGrid hSeq n := timeGrid_nonneg hh_nn n hn.le
  have htn1_le : timeGrid hSeq (n + 1) ≤ T := (timeGrid_mono hh_nn hn le_rfl).trans hT
  have hhn_nn : 0 ≤ hSeq n := (hh n hn).le
  have hhn_le_T : hSeq n ≤ max T 0 := by
    rw [timeGrid_succ] at htn1_le
    exact (by linarith : hSeq n ≤ T).trans (le_max_left _ _)
  have hint_eq :
      ∫ τ in (timeGrid hSeq n)..(timeGrid hSeq (n + 1)), fitnessDiff f (x τ) i j =
        ∫ τ in (timeGrid hSeq n)..(timeGrid hSeq (n + 1)), fitnessDiff f (xCan τ) i j := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le (by rw [timeGrid_succ]; linarith)] at hτ
    have hτ_Icc : τ ∈ Icc 0 T := ⟨htn_nn.trans hτ.1, hτ.2.trans htn1_le⟩
    rw [heq_x hτ_Icc]
  have htn_Icc : timeGrid hSeq n ∈ Icc 0 T := ⟨htn_nn, (timeGrid_succ hSeq n ▸ htn1_le).trans'
    (le_add_of_nonneg_right hhn_nn)⟩
  have hxtn_eq : x (timeGrid hSeq n) = xCan (timeGrid hSeq n) := heq_x htn_Icc
  have hq1 := hquad (timeGrid hSeq n) htn_nn (hSeq n) hhn_nn xCan hxCan_sol i j
  rw [← timeGrid_succ hSeq n] at hq1
  have hc_n := hconv M hSeq x₀ x hh hT hx₀ hx_cont hx0 hx_deriv n hn.le
  have hxn_mem : rationalIterate f hSeq x₀ n ∈ ODE.massSimplex (Fin N) 1 :=
    mem_massSimplex_rationalIterate f hSeq hx₀ n
  have hfit_diff :
      |fitnessDiff f (xCan (timeGrid hSeq n)) i j -
          fitnessDiff f (rationalIterate f hSeq x₀ n) i j| ≤
        2 * (Lf : ℝ) * (C₂ * maxStepsize hSeq M ^ 2) := by
    have hdist := hLf.dist_le_mul (xCan (timeGrid hSeq n)) (hxCan_sol _ htn_nn).1
      (rationalIterate f hSeq x₀ n) hxn_mem
    rw [dist_eq_norm, dist_eq_norm, ← hxtn_eq] at hdist
    have hnorm_le : ‖f (x (timeGrid hSeq n)) - f (rationalIterate f hSeq x₀ n)‖ ≤
        (Lf : ℝ) * (C₂ * maxStepsize hSeq M ^ 2) :=
      hdist.trans (mul_le_mul_of_nonneg_left hc_n (NNReal.coe_nonneg Lf))
    have hi : |f (xCan (timeGrid hSeq n)) i - f (rationalIterate f hSeq x₀ n) i| ≤
        (Lf : ℝ) * (C₂ * maxStepsize hSeq M ^ 2) := by
      rw [← hxtn_eq]
      calc |f (x (timeGrid hSeq n)) i - f (rationalIterate f hSeq x₀ n) i|
          ≤ ‖f (x (timeGrid hSeq n)) - f (rationalIterate f hSeq x₀ n)‖ := by
              simpa [Real.norm_eq_abs] using
                PiLp.norm_apply_le
                  (f (x (timeGrid hSeq n)) - f (rationalIterate f hSeq x₀ n)) i
        _ ≤ (Lf : ℝ) * (C₂ * maxStepsize hSeq M ^ 2) := hnorm_le
    have hj : |f (xCan (timeGrid hSeq n)) j - f (rationalIterate f hSeq x₀ n) j| ≤
        (Lf : ℝ) * (C₂ * maxStepsize hSeq M ^ 2) := by
      rw [← hxtn_eq]
      calc |f (x (timeGrid hSeq n)) j - f (rationalIterate f hSeq x₀ n) j|
          ≤ ‖f (x (timeGrid hSeq n)) - f (rationalIterate f hSeq x₀ n)‖ := by
              simpa [Real.norm_eq_abs] using
                PiLp.norm_apply_le
                  (f (x (timeGrid hSeq n)) - f (rationalIterate f hSeq x₀ n)) j
        _ ≤ (Lf : ℝ) * (C₂ * maxStepsize hSeq M ^ 2) := hnorm_le
    calc |fitnessDiff f (xCan (timeGrid hSeq n)) i j -
            fitnessDiff f (rationalIterate f hSeq x₀ n) i j|
        = |(f (xCan (timeGrid hSeq n)) i - f (rationalIterate f hSeq x₀ n) i) -
            (f (xCan (timeGrid hSeq n)) j - f (rationalIterate f hSeq x₀ n) j)| := by
            simp only [fitnessDiff_def]; congr 1; ring
      _ ≤ |f (xCan (timeGrid hSeq n)) i - f (rationalIterate f hSeq x₀ n) i| +
            |f (xCan (timeGrid hSeq n)) j - f (rationalIterate f hSeq x₀ n) j| := abs_sub _ _
      _ ≤ (Lf : ℝ) * (C₂ * maxStepsize hSeq M ^ 2) +
            (Lf : ℝ) * (C₂ * maxStepsize hSeq M ^ 2) := add_le_add hi hj
      _ = 2 * (Lf : ℝ) * (C₂ * maxStepsize hSeq M ^ 2) := by ring
  have hhn_max : hSeq n ^ 2 ≤ maxStepsize hSeq M ^ 2 :=
    pow_le_pow_left₀ hhn_nn (le_maxStepsize hn) 2
  rw [hint_eq]
  calc |(∫ τ in (timeGrid hSeq n)..(timeGrid hSeq (n + 1)), fitnessDiff f (xCan τ) i j) -
          hSeq n * fitnessDiff f (rationalIterate f hSeq x₀ n) i j|
      = |((∫ τ in (timeGrid hSeq n)..(timeGrid hSeq (n + 1)), fitnessDiff f (xCan τ) i j) -
            hSeq n * fitnessDiff f (xCan (timeGrid hSeq n)) i j) +
          hSeq n * (fitnessDiff f (xCan (timeGrid hSeq n)) i j -
            fitnessDiff f (rationalIterate f hSeq x₀ n) i j)| := by congr 1; ring
    _ ≤ |(∫ τ in (timeGrid hSeq n)..(timeGrid hSeq (n + 1)), fitnessDiff f (xCan τ) i j) -
            hSeq n * fitnessDiff f (xCan (timeGrid hSeq n)) i j| +
          |hSeq n * (fitnessDiff f (xCan (timeGrid hSeq n)) i j -
            fitnessDiff f (rationalIterate f hSeq x₀ n) i j)| := abs_add_le _ _
    _ ≤ C₁ * hSeq n ^ 2 +
          hSeq n * (2 * (Lf : ℝ) * (C₂ * maxStepsize hSeq M ^ 2)) := by
        refine add_le_add hq1 ?_
        rw [abs_mul, abs_of_nonneg hhn_nn]
        exact mul_le_mul_of_nonneg_left hfit_diff hhn_nn
    _ ≤ C₁ * maxStepsize hSeq M ^ 2 +
          max T 0 * (2 * (Lf : ℝ) * (C₂ * maxStepsize hSeq M ^ 2)) := by
        gcongr
    _ = (C₁ + 2 * (Lf : ℝ) * C₂ * max T 0) * maxStepsize hSeq M ^ 2 := by ring
    _ ≤ max 1 (C₁ + 2 * (Lf : ℝ) * C₂ * max T 0) * maxStepsize hSeq M ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end DiscreteQuotientRule

end Papers.arxiv_2507_22609
