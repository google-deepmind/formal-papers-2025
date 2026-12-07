module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziye Jia, Can Cui, Chao Dong, Qihui Wu,
   Zhuang Ling, Dusit Niyato, Zhu Han, "Distributionally Robust Optimization for Aerial
   Multi-access Edge Computing via Cooperation of UAVs and HAPs", arXiv:2506.01972 (v1),
   https://arxiv.org/abs/2506.01972v1, DOI: https://doi.org/10.1109/TMC.2025.3571023. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2506_01972.CvarSocp

/-!
# First-Order Taylor Latency Approximation and MISOCP Problem P2

Formalization of the second half of Section IV-B of `arXiv:2506.01972v1`:
- First-order Taylor expansion of the total task latency $t_m^{\mathrm{total}}(\Delta_m)$ with
  respect to the CSI estimation error $\Delta_m$ at $\Delta_m = 0$,
  verified via `HasDerivAt`;
- Linearized loss parameters $\Theta_m$ and $\theta_m^0$, equivalence between the linearized
  latency bound and $\Theta_m \Delta_m + \theta_m^0 \le 0$, and the
  mixed-integer second-order cone programming (MISOCP) delay constraint and
  Problem **P2**;
- Totalization guard `pos_freq_of_isMisocpDelayFeasible` showing `0 < f m` whenever
  `0 ≤ f m` and `0 < c m * L m`, yielding both `linearizedDrcc_of_isMisocpDelayFeasible` and
  `linearizedDelayDrcc_of_isMisocpDelayFeasible`.

## Main declarations

- `Papers.arxiv_2506_01972.approxTaskDelay`,
  `Papers.arxiv_2506_01972.approxTaskDelay_zero`,
  `Papers.arxiv_2506_01972.hasDerivAt_simplifiedTaskDelay_zero`: first-order Taylor expansion of
  latency around $\Delta_m = 0$ and exact derivative verification.
- `Papers.arxiv_2506_01972.lossTheta`, `Papers.arxiv_2506_01972.lossThetaZero`,
  `Papers.arxiv_2506_01972.lossTheta_mul_add_lossThetaZero`,
  `Papers.arxiv_2506_01972.approxTaskDelay_le_iff_affine_nonpos`: linearized loss parameters and
  equivalence with the linearized latency constraint.
- `Papers.arxiv_2506_01972.IsMisocpDelayFeasible`, `Papers.arxiv_2506_01972.IsP2Feasible`,
  `Papers.arxiv_2506_01972.pos_freq_of_isMisocpDelayFeasible`,
  `Papers.arxiv_2506_01972.linearizedDrcc_of_isMisocpDelayFeasible`,
  `linearizedDelayDrcc_of_isMisocpDelayFeasible`: MISOCP constraint, Problem **P2**, and
  distributionally robust chance constraint soundness.

## Source correspondence

- `final.tex`, Section IV-B, Problem **P2**.

## Formalization Notes

None in Section IV-B2.
-/

public section

namespace Papers.arxiv_2506_01972

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

section TaylorAndMISOCP

variable {M N : ℕ}

/-- First-order Taylor approximation of the total latency `t_m^{total}` around `\Delta_m = 0`. -/
noncomputable def approxTaskDelay (B_u p_u n_0 : ℝ) (gBar_u : Fin M → ℝ)
    (lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ) (c L f : Fin M → ℝ)
    (m : Fin M) (Δ_m : ℝ) : ℝ :=
  L m / (B_u * Real.logb 2 (1 + p_u * gBar_u m / (n_0 * B_u))) +
    c m * L m / f m +
    (∑ n : Fin N, lam m n * L m / r_h n) -
    L m * Real.log 2 / B_u *
      (p_u * Δ_m / ((n_0 * B_u + p_u * gBar_u m) *
        Real.log (1 + p_u * gBar_u m / (n_0 * B_u)) ^ 2))

/-- Definitional unfolding of `approxTaskDelay`. -/
theorem approxTaskDelay_def (B_u p_u n_0 : ℝ) (gBar_u : Fin M → ℝ)
    (lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ) (c L f : Fin M → ℝ)
    (m : Fin M) (Δ_m : ℝ) :
    approxTaskDelay B_u p_u n_0 gBar_u lam r_h c L f m Δ_m =
      L m / (B_u * Real.logb 2 (1 + p_u * gBar_u m / (n_0 * B_u))) +
        c m * L m / f m +
        (∑ n : Fin N, lam m n * L m / r_h n) -
        L m * Real.log 2 / B_u *
          (p_u * Δ_m / ((n_0 * B_u + p_u * gBar_u m) *
            Real.log (1 + p_u * gBar_u m / (n_0 * B_u)) ^ 2)) := by
  rw [approxTaskDelay]

/-- At `\Delta_m = 0`, the first-order Taylor approximation `approxTaskDelay` agrees with the exact
latency `simplifiedTaskDelay`. -/
@[simp, grind =]
theorem approxTaskDelay_zero (B_u p_u n_0 : ℝ) (gBar_u : Fin M → ℝ)
    (lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ) (c L f : Fin M → ℝ) (m : Fin M) :
    approxTaskDelay B_u p_u n_0 gBar_u lam r_h c L f m 0 =
      simplifiedTaskDelay B_u p_u n_0 gBar_u lam r_h c L f m 0 := by
  rw [approxTaskDelay_def, simplifiedTaskDelay_def]
  simp
  ring

/-- Exact first-order Taylor derivative verification: the function
`\Delta_m \mapsto simplifiedTaskDelay B_u p_u n_0 gBar_u lam r_h c L f m \Delta_m` has derivative
`- (L_m \ln 2 / B_u) * (p_u / ((n_0 B_u + p_u \bar{g}_m^u) \ln^2(1 + p_u \bar{g}_m^u / (n_0 B_u))))`
at `\Delta_m = 0`, so `approxTaskDelay` is its exact first-order Taylor polynomial at `0`. -/
theorem hasDerivAt_simplifiedTaskDelay_zero {B_u p_u n_0 : ℝ}
    (hB : 0 < B_u) (hp : 0 < p_u) (hn0 : 0 < n_0)
    (gBar_u : Fin M → ℝ) (lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ)
    (c L f : Fin M → ℝ) (m : Fin M) (hg : 0 < gBar_u m) :
    HasDerivAt (simplifiedTaskDelay B_u p_u n_0 gBar_u lam r_h c L f m)
      (-(L m * Real.log 2 / B_u *
        (p_u / ((n_0 * B_u + p_u * gBar_u m) *
          Real.log (1 + p_u * gBar_u m / (n_0 * B_u)) ^ 2)))) 0 := by
  have hnB : 0 < n_0 * B_u := mul_pos hn0 hB
  have hsnr : 0 < p_u * gBar_u m / (n_0 * B_u) := div_pos (mul_pos hp hg) hnB
  have h1snr : 1 < 1 + p_u * gBar_u m / (n_0 * B_u) := by linarith
  have hlog_pos : 0 < Real.log (1 + p_u * gBar_u m / (n_0 * B_u)) := Real.log_pos h1snr
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb_pos : 0 < Real.logb 2 (1 + p_u * gBar_u m / (n_0 * B_u)) :=
    Real.logb_pos one_lt_two h1snr
  have hinner : HasDerivAt (fun Δ_m : ℝ ↦ 1 + p_u * (gBar_u m + Δ_m) / (n_0 * B_u))
      (p_u / (n_0 * B_u)) 0 := by
    have h1 : HasDerivAt (fun Δ_m : ℝ ↦ gBar_u m + Δ_m) 1 0 :=
      (hasDerivAt_id 0).const_add (gBar_u m)
    have h2 : HasDerivAt (fun Δ_m : ℝ ↦ p_u * (gBar_u m + Δ_m) / (n_0 * B_u))
        (p_u * 1 / (n_0 * B_u)) 0 := (h1.const_mul p_u).div_const (n_0 * B_u)
    simpa [mul_one] using h2.const_add 1
  have hlog : HasDerivAt (fun Δ_m : ℝ ↦ Real.log (1 + p_u * (gBar_u m + Δ_m) / (n_0 * B_u)))
      ((p_u / (n_0 * B_u)) / (1 + p_u * gBar_u m / (n_0 * B_u))) 0 := by
    simpa [add_zero] using hinner.log (by simp; linarith)
  have hdenom : HasDerivAt (fun Δ_m : ℝ ↦
      B_u * Real.logb 2 (1 + p_u * (gBar_u m + Δ_m) / (n_0 * B_u)))
      (B_u * (((p_u / (n_0 * B_u)) / (1 + p_u * gBar_u m / (n_0 * B_u))) / Real.log 2)) 0 := by
    simp only [Real.logb]
    exact (hlog.div_const (Real.log 2)).const_mul B_u
  have hDen0 : B_u * Real.logb 2 (1 + p_u * (gBar_u m + 0) / (n_0 * B_u)) ≠ 0 := by
    rw [add_zero]
    exact (mul_pos hB hlogb_pos).ne'
  have hquot : HasDerivAt (fun Δ_m : ℝ ↦
      L m / (B_u * Real.logb 2 (1 + p_u * (gBar_u m + Δ_m) / (n_0 * B_u))))
      (-(L m * Real.log 2 / B_u *
        (p_u / ((n_0 * B_u + p_u * gBar_u m) *
          Real.log (1 + p_u * gBar_u m / (n_0 * B_u)) ^ 2)))) 0 := by
    have hq := (hasDerivAt_const (0 : ℝ) (L m)).div hdenom hDen0
    convert hq using 1
    rw [add_zero, zero_mul, zero_sub, Real.logb]
    have hsum_pos : 0 < n_0 * B_u + p_u * gBar_u m :=
      add_pos hnB (mul_pos hp hg)
    field_simp [hB.ne', hn0.ne', hlog_pos.ne', hlog2_pos.ne', hsum_pos.ne']
  have hconst := hquot.add_const ((∑ n : Fin N, lam m n * L m / r_h n) + c m * L m / f m)
  convert hconst using 1
  ext Δ_m
  rw [simplifiedTaskDelay_def, add_assoc]

/-- Linearized loss slope `\Theta_m` in the reformulated DRCC. -/
noncomputable def lossTheta (B_u p_u n_0 : ℝ) (gBar_u L f : Fin M → ℝ) (m : Fin M) : ℝ :=
  -(L m * f m * Real.log 2 / B_u) *
    (p_u / ((n_0 * B_u + p_u * gBar_u m) * Real.log (1 + p_u * gBar_u m / (n_0 * B_u)) ^ 2))

/-- Definitional unfolding of `lossTheta`. -/
theorem lossTheta_def (B_u p_u n_0 : ℝ) (gBar_u L f : Fin M → ℝ) (m : Fin M) :
    lossTheta B_u p_u n_0 gBar_u L f m =
      -(L m * f m * Real.log 2 / B_u) *
        (p_u / ((n_0 * B_u + p_u * gBar_u m) *
          Real.log (1 + p_u * gBar_u m / (n_0 * B_u)) ^ 2)) := by
  rw [lossTheta]

/-- When `f m = 0`, `lossTheta` vanishes. -/
theorem lossTheta_freq_zero (B_u p_u n_0 : ℝ) (gBar_u L f : Fin M → ℝ) {m : Fin M}
    (hf : f m = 0) : lossTheta B_u p_u n_0 gBar_u L f m = 0 := by
  rw [lossTheta_def, hf]
  ring

/-- Linearized loss intercept `\theta_m^0` in the reformulated DRCC. -/
noncomputable def lossThetaZero (B_u p_u n_0 : ℝ) (gBar_u : Fin M → ℝ)
    (lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ) (c L f T_max : Fin M → ℝ) (m : Fin M) : ℝ :=
  L m * f m / (B_u * Real.logb 2 (1 + p_u * gBar_u m / (n_0 * B_u))) +
    c m * L m +
    (∑ n : Fin N, lam m n * L m * f m / r_h n) -
    T_max m * f m

/-- Definitional unfolding of `lossThetaZero`. -/
theorem lossThetaZero_def (B_u p_u n_0 : ℝ) (gBar_u : Fin M → ℝ)
    (lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ) (c L f T_max : Fin M → ℝ) (m : Fin M) :
    lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max m =
      L m * f m / (B_u * Real.logb 2 (1 + p_u * gBar_u m / (n_0 * B_u))) +
        c m * L m +
        (∑ n : Fin N, lam m n * L m * f m / r_h n) -
        T_max m * f m := by
  rw [lossThetaZero]

/-- When `f m = 0`, `lossThetaZero` reduces to `c m * L m`. -/
theorem lossThetaZero_freq_zero (B_u p_u n_0 : ℝ) (gBar_u : Fin M → ℝ)
    (lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ) (c L f T_max : Fin M → ℝ) {m : Fin M}
    (hf : f m = 0) : lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max m = c m * L m := by
  rw [lossThetaZero_def, hf]
  simp

/-- Algebraic factorization: for `f_m ≠ 0`,
`lossTheta * \Delta_m + lossThetaZero = f_m * (approxTaskDelay \Delta_m - T_m^{max})`. -/
theorem lossTheta_mul_add_lossThetaZero (B_u p_u n_0 : ℝ) (gBar_u : Fin M → ℝ)
    (lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ) (c L f T_max : Fin M → ℝ)
    (m : Fin M) (hf : f m ≠ 0) (Δ_m : ℝ) :
    lossTheta B_u p_u n_0 gBar_u L f m * Δ_m +
        lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max m =
      f m * (approxTaskDelay B_u p_u n_0 gBar_u lam r_h c L f m Δ_m - T_max m) := by
  rw [lossTheta_def, lossThetaZero_def, approxTaskDelay_def]
  have hsum : (∑ n : Fin N, lam m n * L m * f m / r_h n) =
      f m * ∑ n : Fin N, lam m n * L m / r_h n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  have hcomp : c m * L m / f m * f m = c m * L m := div_mul_cancel₀ _ hf
  rw [hsum]
  linear_combination -hcomp

/-- Equivalence between the Taylor-linearized latency threshold `approxTaskDelay ≤ T_m^{max}` and
the affine loss inequality `\Theta_m \Delta_m + \theta_m^0 ≤ 0` whenever
`0 < f_m`. -/
theorem approxTaskDelay_le_iff_affine_nonpos (B_u p_u n_0 : ℝ) (gBar_u : Fin M → ℝ)
    (lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ) (c L f T_max : Fin M → ℝ)
    (m : Fin M) (hf : 0 < f m) (Δ_m : ℝ) :
    approxTaskDelay B_u p_u n_0 gBar_u lam r_h c L f m Δ_m ≤ T_max m ↔
      lossTheta B_u p_u n_0 gBar_u L f m * Δ_m +
        lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max m ≤ 0 := by
  rw [lossTheta_mul_add_lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max m hf.ne' Δ_m,
    mul_nonpos_iff]
  constructor
  · intro h
    left
    exact ⟨hf.le, sub_nonpos.mpr h⟩
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact sub_nonpos.mp h
    · linarith

/-- MISOCP delay constraint for task `m` with auxiliary variables
`(\beta_m, e_m, q_m, z_m, s_m)`. -/
def IsMisocpDelayFeasible (B_u p_u n_0 : ℝ) (gBar_u : Fin M → ℝ)
    (lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ) (c L f T_max α μ σ : Fin M → ℝ)
    (β e q z s : Fin M → ℝ) (m : Fin M) : Prop :=
  cvarSocpObj (α m) (β m) (e m) (s m) ≤ 0 ∧
  IsCvarSocpFeasible (lossTheta B_u p_u n_0 gBar_u L f m)
    (lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max m)
    (μ m) (σ m) (β m) (e m) (q m) (z m) (s m)

/-- Definitional unfolding of `IsMisocpDelayFeasible`. -/
theorem isMisocpDelayFeasible_def (B_u p_u n_0 : ℝ) (gBar_u : Fin M → ℝ)
    (lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ) (c L f T_max α μ σ : Fin M → ℝ)
    (β e q z s : Fin M → ℝ) (m : Fin M) :
    IsMisocpDelayFeasible B_u p_u n_0 gBar_u lam r_h c L f T_max α μ σ β e q z s m ↔
      cvarSocpObj (α m) (β m) (e m) (s m) ≤ 0 ∧
      IsCvarSocpFeasible (lossTheta B_u p_u n_0 gBar_u L f m)
        (lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max m)
        (μ m) (σ m) (β m) (e m) (q m) (z m) (s m) := Iff.rfl

@[simp, grind =]
theorem isMisocpDelayFeasible_iff {B_u p_u n_0 : ℝ} {gBar_u : Fin M → ℝ}
    {lam : Fin M → Fin N → ℝ} {r_h : Fin N → ℝ} {c L f T_max α μ σ : Fin M → ℝ}
    {β e q z s : Fin M → ℝ} {m : Fin M} :
    IsMisocpDelayFeasible B_u p_u n_0 gBar_u lam r_h c L f T_max α μ σ β e q z s m ↔
      cvarSocpObj (α m) (β m) (e m) (s m) ≤ 0 ∧
      IsCvarSocpFeasible (lossTheta B_u p_u n_0 gBar_u L f m)
        (lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max m)
        (μ m) (σ m) (β m) (e m) (q m) (z m) (s m) := Iff.rfl

/-- Totalization guard for MISOCP delay feasibility: when `0 ≤ α m < 1`, `0 ≤ f m`, and
`0 < c m * L m`, `IsMisocpDelayFeasible` forces `0 < f m` (since `f m = 0` collapses `\Theta_m`
to `0` and `\theta_m^0` to `c m * L m > 0`, making `cvarSocpObj > 0`). -/
theorem pos_freq_of_isMisocpDelayFeasible {B_u p_u n_0 : ℝ} {gBar_u : Fin M → ℝ}
    {lam : Fin M → Fin N → ℝ} {r_h : Fin N → ℝ} {c L f T_max α μ σ : Fin M → ℝ}
    {β e q z s : Fin M → ℝ} {m : Fin M}
    (hα0 : 0 ≤ α m) (hα1 : α m < 1) (hf : 0 ≤ f m) (hcL : 0 < c m * L m)
    (hmisocp : IsMisocpDelayFeasible B_u p_u n_0 gBar_u lam r_h c L f T_max α μ σ β e q z s m) :
    0 < f m := by
  rcases hf.eq_or_lt with hf0 | hpos
  · exfalso
    rcases isMisocpDelayFeasible_iff.mp hmisocp with ⟨hobj, hsocp⟩
    have hlt := closedForm_lt_cvarSocpObj hα0 hα1 hsocp
    rw [lossTheta_freq_zero B_u p_u n_0 gBar_u L f hf0.symm,
      lossThetaZero_freq_zero B_u p_u n_0 gBar_u lam r_h c L f T_max hf0.symm] at hlt
    simp only [zero_mul, zero_add, abs_zero, mul_zero, add_zero] at hlt
    linarith
  · exact hpos

/-- Soundness of the MISOCP delay constraint (Eq. (36) → Eq. (33)): if task `m`
satisfies `IsMisocpDelayFeasible` (with `0 ≤ α m < 1`), then for every distribution
`P ∈ momentAmbiguitySet (μ m) (σ m)`, both the expected shortfall constraint
`rvExpectedShortfall P (α m) (fun Δ_m ↦ Θ_m * Δ_m + θ_m^0) ≤ 0` and the linearized DRCC
`\mathbf{Pr}_P\{\Theta_m \Delta_m + \theta_m^0 ≤ 0\} ≥ \alpha_m` hold. -/
theorem linearizedDrcc_of_isMisocpDelayFeasible {B_u p_u n_0 : ℝ} {gBar_u : Fin M → ℝ}
    {lam : Fin M → Fin N → ℝ} {r_h : Fin N → ℝ} {c L f T_max α μ σ : Fin M → ℝ}
    {β e q z s : Fin M → ℝ} {m : Fin M}
    (hα0 : 0 ≤ α m) (hα1 : α m < 1)
    (hmisocp : IsMisocpDelayFeasible B_u p_u n_0 gBar_u lam r_h c L f T_max α μ σ β e q z s m)
    {P : Measure ℝ} (hP : P ∈ momentAmbiguitySet (μ m) (σ m)) :
    rvExpectedShortfall P (α m) (fun Δ_m ↦ lossTheta B_u p_u n_0 gBar_u L f m * Δ_m +
        lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max m) ≤ 0 ∧
      α m ≤ P.real {Δ_m : ℝ | lossTheta B_u p_u n_0 gBar_u L f m * Δ_m +
        lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max m ≤ 0} := by
  rcases mem_momentAmbiguitySet_iff.mp hP with ⟨hP_prob, hP_Lp, _, _⟩
  rcases isMisocpDelayFeasible_iff.mp hmisocp with ⟨hobj, hsocp⟩
  have hphi_int : Integrable (fun Δ_m : ℝ ↦ lossTheta B_u p_u n_0 gBar_u L f m * Δ_m +
      lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max m) P :=
    ((hP_Lp.integrable one_le_two).const_mul _).add (integrable_const _)
  have hes : rvExpectedShortfall P (α m) (fun Δ_m ↦ lossTheta B_u p_u n_0 gBar_u L f m * Δ_m +
      lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max m) ≤ 0 :=
    (rvExpectedShortfall_le_cvarSocpObj hα0 hα1 hsocp hP).trans hobj
  have hprob := prob_le_rvExpectedShortfall_ge hphi_int hα0 hα1
  have hsub : {Δ_m : ℝ | lossTheta B_u p_u n_0 gBar_u L f m * Δ_m +
      lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max m ≤
        rvExpectedShortfall P (α m) (fun Δ_m ↦ lossTheta B_u p_u n_0 gBar_u L f m * Δ_m +
          lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max m)} ⊆
      {Δ_m : ℝ | lossTheta B_u p_u n_0 gBar_u L f m * Δ_m +
        lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max m ≤ 0} :=
    fun _ hΔ ↦ hΔ.trans hes
  exact ⟨hes, hprob.trans (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub))⟩

/-- Soundness in terms of the Taylor-linearized latency `approxTaskDelay`: under `0 ≤ α m < 1`,
`0 ≤ f m`, and `0 < c m * L m`, `IsMisocpDelayFeasible` implies the DRCC
`α m ≤ P.real {Δ_m | approxTaskDelay ... Δ_m ≤ T_max m}` for every
`P ∈ momentAmbiguitySet (μ m) (σ m)`. -/
theorem linearizedDelayDrcc_of_isMisocpDelayFeasible {B_u p_u n_0 : ℝ} {gBar_u : Fin M → ℝ}
    {lam : Fin M → Fin N → ℝ} {r_h : Fin N → ℝ} {c L f T_max α μ σ : Fin M → ℝ}
    {β e q z s : Fin M → ℝ} {m : Fin M}
    (hα0 : 0 ≤ α m) (hα1 : α m < 1) (hf : 0 ≤ f m) (hcL : 0 < c m * L m)
    (hmisocp : IsMisocpDelayFeasible B_u p_u n_0 gBar_u lam r_h c L f T_max α μ σ β e q z s m)
    {P : Measure ℝ} (hP : P ∈ momentAmbiguitySet (μ m) (σ m)) :
    α m ≤ P.real {Δ_m : ℝ | approxTaskDelay B_u p_u n_0 gBar_u lam r_h c L f m Δ_m ≤ T_max m} := by
  have hf_pos := pos_freq_of_isMisocpDelayFeasible hα0 hα1 hf hcL hmisocp
  have hdrcc := (linearizedDrcc_of_isMisocpDelayFeasible hα0 hα1 hmisocp hP).2
  have hev : {Δ_m : ℝ | lossTheta B_u p_u n_0 gBar_u L f m * Δ_m +
        lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max m ≤ 0} =
      {Δ_m : ℝ | approxTaskDelay B_u p_u n_0 gBar_u lam r_h c L f m Δ_m ≤ T_max m} := by
    ext Δ_m
    exact (approxTaskDelay_le_iff_affine_nonpos B_u p_u n_0 gBar_u lam r_h c L f T_max m
      hf_pos Δ_m).symm
  rwa [← hev]

/-- Complete feasibility predicate for the reformulated MISOCP Problem **P2** over
`(lam, f, β, e, q, z, s)`. -/
def IsP2Feasible (B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max α μ σ : Fin M → ℝ)
    (δ lam : Fin M → Fin N → ℝ) (f β e q z s : Fin M → ℝ) : Prop :=
  IsFlowConserved δ lam ∧
  (∀ n, uavProjectedEnergy p_h δ lam ε_uav r_h c L f n ≤ E_max_uav n) ∧
  hapTotalEnergy lam ε_h c L f ≤ E_max_h ∧
  IsHapCapacityFeasible lam H ∧
  IsUavFreqFeasible δ lam f F_max_uav ∧
  IsHapFreqFeasible lam f F_max_h ∧
  IsBinaryMatrix lam ∧
  (∀ m, 0 ≤ f m) ∧
  (∀ m, IsMisocpDelayFeasible B_u p_u n_0 gBar_u lam r_h c L f T_max α μ σ β e q z s m)

/-- Definitional unfolding of `IsP2Feasible`. -/
theorem isP2Feasible_def (B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max α μ σ : Fin M → ℝ)
    (δ lam : Fin M → Fin N → ℝ) (f β e q z s : Fin M → ℝ) :
    IsP2Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max α μ σ δ lam f β e q z s ↔
      IsFlowConserved δ lam ∧
      (∀ n, uavProjectedEnergy p_h δ lam ε_uav r_h c L f n ≤ E_max_uav n) ∧
      hapTotalEnergy lam ε_h c L f ≤ E_max_h ∧
      IsHapCapacityFeasible lam H ∧
      IsUavFreqFeasible δ lam f F_max_uav ∧
      IsHapFreqFeasible lam f F_max_h ∧
      IsBinaryMatrix lam ∧
      (∀ m, 0 ≤ f m) ∧
      (∀ m, IsMisocpDelayFeasible B_u p_u n_0 gBar_u lam r_h c L f T_max α μ σ β e q z s m) :=
  Iff.rfl

end TaylorAndMISOCP

end Papers.arxiv_2506_01972
