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

public import PaperLib.Optimization.NonlinearProgramming.ExteriorPenalty
public import Papers.arxiv_2506_01972.PrimalDecomp

/-!
# Penalty Reformulation P5 and Binary Whale Optimization Algorithm (BWOA, Algorithm 2)

Formalization of Section IV-D (Eqs. (43)–(54), Algorithm 2) of `arXiv:2506.01972v1`:
- Penalty step function $H(x)$, the seven constraint violation families of Problem **P5**, the
  unscaled quadratic penalty sum `bwoaPenaltySum`, and the penalized fitness function `bwoaFitness`
  bridged to `Optimization.penalizedObj` and `Optimization.penaltyFeasibleSet` from
  `PaperLib.Optimization.NonlinearProgramming.ExteriorPenalty`;
- Sharp **P4** $\leftrightarrow$ **P5** feasibility bridge
  (`mem_penaltyFeasibleSet_of_isP4Feasible`, `isP4Feasible_of_mem_penaltyFeasibleSet`) plus boundary
  separation `exists_bwoaPenaltySum_eq_zero_not_isP4Feasible` explaining the strict inequality in
  `IsCvarSocpFeasible` vs non-strict `h_{m,7} ≤ 0`, and exact penalty dominance
  `bwoaFitness_lt_of_violation`;
- Bitwise BWOA operators (`bwoaComplement`, `bwoaSigmoid`, `bwoaDecayA`, `bwoaCoeffA`, `bwoaCoeffC`,
  `bwoaDistEncircle`, `bwoaDistSpiral`, `bwoaDistSearch`, `bwoaBitUpdate`, `bwoaAgentStep`),
  population-level Algorithm 2 operators (`bwoaBestAgent`, `bwoaPopulationStep`,
  `bwoaElitistStep`), elitist fitness monotonicity, and binary matrix invariance.

## Main declarations

- `Papers.arxiv_2506_01972.penaltyStep`, `Papers.arxiv_2506_01972.violFlow`,
  `Papers.arxiv_2506_01972.violUavEnergy`, `Papers.arxiv_2506_01972.violHapEnergy`,
  `Papers.arxiv_2506_01972.violUavEnergy_eq_literal_h2`,
  `Papers.arxiv_2506_01972.violHapEnergy_eq_literal_h3`,
  `Papers.arxiv_2506_01972.violUavFreq`, `Papers.arxiv_2506_01972.violHapFreq`,
  `Papers.arxiv_2506_01972.violHapCap`, `Papers.arxiv_2506_01972.violSocpLinear`,
  `Papers.arxiv_2506_01972.bwoaPenaltySum`, `Papers.arxiv_2506_01972.bwoaFitness`,
  `Papers.arxiv_2506_01972.bwoaFitness_eq_penalizedObj`,
  `Papers.arxiv_2506_01972.bwoaPenaltySum_eq_zero_iff`,
  `Papers.arxiv_2506_01972.mem_penaltyFeasibleSet_of_isP4Feasible`,
  `Papers.arxiv_2506_01972.isP4Feasible_of_mem_penaltyFeasibleSet`,
  `Papers.arxiv_2506_01972.bwoaFitness_lt_of_violation`: Problem **P5** exterior penalty
  bridge and exact **P4** equivalence.
- `Papers.arxiv_2506_01972.bwoaComplement`, `Papers.arxiv_2506_01972.bwoaSigmoid`,
  `Papers.arxiv_2506_01972.bwoaDecayA`, `Papers.arxiv_2506_01972.bwoaCoeffA`,
  `Papers.arxiv_2506_01972.bwoaCoeffC`, `Papers.arxiv_2506_01972.bwoaDistEncircle`,
  `Papers.arxiv_2506_01972.bwoaDistSpiral`, `Papers.arxiv_2506_01972.bwoaDistSearch`,
  `Papers.arxiv_2506_01972.bwoaBitUpdate`, `Papers.arxiv_2506_01972.bwoaElementwiseAgentStep`,
  `Papers.arxiv_2506_01972.bwoaAgentStep`, `Papers.arxiv_2506_01972.bwoaBestAgent`,
  `Papers.arxiv_2506_01972.bwoaPopulationStep`, `Papers.arxiv_2506_01972.bwoaElitistStep`,
  `Papers.arxiv_2506_01972.isBinaryMatrix_bwoaPopulationStep`,
  `Papers.arxiv_2506_01972.bwoaElitistStep_fitness_le`: BWOA operators (both elementwise
  matrices and Algorithm 2 scalar specializations), population update, binary invariance, and
  elitist fitness monotonicity.

## Source correspondence

- `final.tex`, Section IV-D, Eqs. (43)–(54),
  Algorithm 2. Note that `final.tex` line 438 writes `\lambda_m^n E_m^h`
  for `\lambda_m^n E_{m,n}^h` and line 439 writes `\sum_n \sum_m \lambda_m^n E_m^{ch}`; on
  binary flow-conserved offloading matrices these agree with `violUavEnergy` and `violHapEnergy`
  (`violUavEnergy_eq_literal_h2`, `violHapEnergy_eq_literal_h3`), directly reflecting constraints
  Eqs. (24c) and (24d) of **P4**.

## Formalization Notes

None in Section IV-D (the Section III-C line 234 omission resolved by `uavProjectedEnergy` matches
`h_{n,2}` at line 438).
-/

public section

namespace Papers.arxiv_2506_01972

open MeasureTheory ProbabilityTheory Real Set PaperLib.Optimization
open scoped BigOperators ENNReal NNReal

section PenaltyAndBWOA

variable {M N : ℕ}

/-- Index step function `H(x)` in the BWOA penalty mechanism: `H(x) = 0` if `x ≤ 0`, and `H(x) = 1`
otherwise. -/
noncomputable def penaltyStep (x : ℝ) : ℝ := if x ≤ 0 then 0 else 1

/-- Definitional unfolding of `penaltyStep`. -/
theorem penaltyStep_def (x : ℝ) : penaltyStep x = if x ≤ 0 then 0 else 1 := by
  rw [penaltyStep]

/-- `penaltyStep x` is always nonnegative. -/
theorem penaltyStep_nonneg (x : ℝ) : 0 ≤ penaltyStep x := by
  rw [penaltyStep_def]
  split_ifs <;> norm_num

/-- The single-constraint penalty term `penaltyStep x * x ^ 2` is nonnegative for all `x : ℝ`. -/
theorem penaltyStep_mul_sq_nonneg (x : ℝ) : 0 ≤ penaltyStep x * x ^ 2 :=
  mul_nonneg (penaltyStep_nonneg x) (sq_nonneg x)

/-- `penaltyStep x` vanishes if and only if `x ≤ 0`. -/
@[simp, grind =]
theorem penaltyStep_eq_zero_iff {x : ℝ} : penaltyStep x = 0 ↔ x ≤ 0 := by
  rw [penaltyStep_def]
  split_ifs with h <;> simp [h]

/-- The single-constraint penalty term `penaltyStep x * x ^ 2` vanishes if and only if `x ≤ 0`. -/
@[grind =]
theorem penaltyStep_mul_sq_eq_zero_iff {x : ℝ} :
    penaltyStep x * x ^ 2 = 0 ↔ x ≤ 0 := by
  rw [penaltyStep_def]
  split_ifs with h
  · simp [h]
  · simp only [one_mul, sq_eq_zero_iff, h, iff_false]
    exact (not_le.mp h).ne'

/-- First constraint violation family `h_{mn,1}(\bm{\lambda}) = \lambda_m^n - \delta_m^n`. -/
def violFlow (δ lam : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) : ℝ := lam m n - δ m n

/-- Definitional unfolding of `violFlow`. -/
theorem violFlow_def (δ lam : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) :
    violFlow δ lam m n = lam m n - δ m n := by
  rw [violFlow]

/-- Second constraint violation family `h_{n,2}(\bm{\lambda}) = E_n^{total} - E_n^{max}`. -/
noncomputable def violUavEnergy (p_h : ℝ) (δ lam : Fin M → Fin N → ℝ)
    (ε_uav r_h E_max_uav : Fin N → ℝ) (c L f : Fin M → ℝ) (n : Fin N) : ℝ :=
  uavProjectedEnergy p_h δ lam ε_uav r_h c L f n - E_max_uav n

/-- Definitional unfolding of `violUavEnergy`. -/
theorem violUavEnergy_def (p_h : ℝ) (δ lam : Fin M → Fin N → ℝ)
    (ε_uav r_h E_max_uav : Fin N → ℝ) (c L f : Fin M → ℝ) (n : Fin N) :
    violUavEnergy p_h δ lam ε_uav r_h E_max_uav c L f n =
      uavProjectedEnergy p_h δ lam ε_uav r_h c L f n - E_max_uav n := by
  rw [violUavEnergy]

/-- Third constraint violation function `h_3(\bm{\lambda}) = E_h^{total} - E_h^{max}`. -/
noncomputable def violHapEnergy (lam : Fin M → Fin N → ℝ) (ε_h E_max_h : ℝ)
    (c L f : Fin M → ℝ) : ℝ :=
  hapTotalEnergy lam ε_h c L f - E_max_h

/-- Definitional unfolding of `violHapEnergy`. -/
theorem violHapEnergy_def (lam : Fin M → Fin N → ℝ) (ε_h E_max_h : ℝ) (c L f : Fin M → ℝ) :
    violHapEnergy lam ε_h E_max_h c L f = hapTotalEnergy lam ε_h c L f - E_max_h := by
  rw [violHapEnergy]

/-- Literal correspondence for `h_{n,2}` (`final.tex` line 438): under `IsBinaryMatrix lam`,
multiplying `E_{m,n}^h = u2hEnergy p_h lam L r_h m n` by `lam m n` leaves `violUavEnergy` unchanged.
-/
theorem violUavEnergy_eq_literal_h2 (p_h : ℝ) (δ : Fin M → Fin N → ℝ)
    {lam : Fin M → Fin N → ℝ} (hlam : IsBinaryMatrix lam)
    (ε_uav r_h E_max_uav : Fin N → ℝ) (c L f : Fin M → ℝ) (n : Fin N) :
    ((∑ m : Fin M, lam m n * u2hEnergy p_h lam L r_h m n) +
        (∑ m : Fin M, (δ m n - lam m n) * uavTaskCompEnergy δ lam ε_uav c L f m)) -
      E_max_uav n =
      violUavEnergy p_h δ lam ε_uav r_h E_max_uav c L f n := by
  rw [violUavEnergy_def, uavProjectedEnergy_def]
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [u2hEnergy_def, u2hDelay_def]
  calc
    lam m n * (p_h * (lam m n * L m / r_h n))
        = p_h * ((lam m n * lam m n) * L m / r_h n) := by ring
    _ = p_h * (lam m n * L m / r_h n) := by rw [hlam.mul_self m n]

/-- Literal correspondence for `h_3` (`final.tex` line 439): under binary `δ, lam`,
single-UAV assignment `IsSingleUavAssigned δ`, and flow conservation `IsFlowConserved δ lam`, the
double sum `∑ n, ∑ m, λ_m^n E_m^{ch}` equals `hapTotalEnergy` (hence gives `violHapEnergy`). -/
theorem violHapEnergy_eq_literal_h3 {δ lam : Fin M → Fin N → ℝ}
    (hδ : IsBinaryMatrix δ) (hlam : IsBinaryMatrix lam) (hsum : IsSingleUavAssigned δ)
    (hflow : IsFlowConserved δ lam) (ε_h E_max_h : ℝ) (c L f : Fin M → ℝ) :
    (∑ n : Fin N, ∑ m : Fin M, lam m n * hapTaskCompEnergy lam ε_h c L f m) - E_max_h =
      violHapEnergy lam ε_h E_max_h c L f := by
  rw [violHapEnergy_def, hapTotalEnergy_def, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_mul]
  by_cases hex : ∃ n₀ : Fin N, lam m n₀ = 1
  · obtain ⟨n₀, hn₀⟩ := hex
    have hδ1 : δ m n₀ = 1 := by
      have hle := isFlowConserved_iff.mp hflow m n₀
      rcases isBinaryMatrix_iff.mp hδ m n₀ with h0 | h1 <;> linarith
    have hother_δ : ∀ n : Fin N, n ≠ n₀ → δ m n = 0 := fun n hne ↦ by
      have hm := mul_eq_zero_of_ne_of_isSingleUavAssigned hδ hsum m hne
      rw [hδ1, mul_one] at hm
      exact hm
    have hother_lam : ∀ n : Fin N, n ≠ n₀ → lam m n = 0 := fun n hne ↦ by
      have hle := isFlowConserved_iff.mp hflow m n
      rw [hother_δ n hne] at hle
      exact le_antisymm hle (hlam.nonneg m n)
    have hsum1 : (∑ n : Fin N, lam m n) = 1 := by
      rw [Finset.sum_eq_single n₀ (fun n _ hne ↦ hother_lam n hne)
        (fun h ↦ (h (Finset.mem_univ n₀)).elim), hn₀]
    rw [hsum1, one_mul]
  · push Not at hex
    have hall0 : ∀ n : Fin N, lam m n = 0 := fun n ↦
      (isBinaryMatrix_iff.mp hlam m n).resolve_right (hex n)
    have hsum0 : (∑ n : Fin N, lam m n) = 0 := Finset.sum_eq_zero fun n _ ↦ hall0 n
    rw [hsum0, zero_mul, hapTaskCompEnergy_def]
    symm
    exact Finset.sum_eq_zero fun n _ ↦ by rw [hall0 n]; ring

/-- Fourth constraint violation family
`h_{n,4}(\bm{\lambda}) = \sum_{m=1}^M (\delta_m^n - \lambda_m^n) f_m - F_{max}^n`. -/
noncomputable def violUavFreq (δ lam : Fin M → Fin N → ℝ) (f : Fin M → ℝ)
    (F_max_uav : Fin N → ℝ) (n : Fin N) : ℝ :=
  (∑ m : Fin M, (δ m n - lam m n) * f m) - F_max_uav n

/-- Definitional unfolding of `violUavFreq`. -/
theorem violUavFreq_def (δ lam : Fin M → Fin N → ℝ) (f : Fin M → ℝ)
    (F_max_uav : Fin N → ℝ) (n : Fin N) :
    violUavFreq δ lam f F_max_uav n = (∑ m : Fin M, (δ m n - lam m n) * f m) - F_max_uav n := by
  rw [violUavFreq]

/-- Fifth constraint violation function
`h_5(\bm{\lambda}) = \sum_{m=1}^M \sum_{n=1}^N \lambda_m^n f_m - F_{max}^h`. -/
noncomputable def violHapFreq (lam : Fin M → Fin N → ℝ) (f : Fin M → ℝ) (F_max_h : ℝ) : ℝ :=
  (∑ m : Fin M, ∑ n : Fin N, lam m n * f m) - F_max_h

/-- Definitional unfolding of `violHapFreq`. -/
theorem violHapFreq_def (lam : Fin M → Fin N → ℝ) (f : Fin M → ℝ) (F_max_h : ℝ) :
    violHapFreq lam f F_max_h = (∑ m : Fin M, ∑ n : Fin N, lam m n * f m) - F_max_h := by
  rw [violHapFreq]

/-- Sixth constraint violation function
`h_6(\bm{\lambda}) = \sum_{m=1}^M \sum_{n=1}^N \lambda_m^n - H`. -/
noncomputable def violHapCap (lam : Fin M → Fin N → ℝ) (H : ℝ) : ℝ :=
  (∑ m : Fin M, ∑ n : Fin N, lam m n) - H

/-- Definitional unfolding of `violHapCap`. -/
theorem violHapCap_def (lam : Fin M → Fin N → ℝ) (H : ℝ) :
    violHapCap lam H = (∑ m : Fin M, ∑ n : Fin N, lam m n) - H := by
  rw [violHapCap]

/-- Seventh constraint violation family
`h_{m,7}(\bm{\lambda}) = -e_m + \theta_m^0 - \beta_m - q_m + \Theta_m \mu_m + z_m`. -/
noncomputable def violSocpLinear (B_u p_u n_0 : ℝ) (gBar_u : Fin M → ℝ)
    (lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ)
    (c L f T_max μ β e q z : Fin M → ℝ) (m : Fin M) : ℝ :=
  -e m + lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max m -
    β m - q m + lossTheta B_u p_u n_0 gBar_u L f m * μ m + z m

/-- Definitional unfolding of `violSocpLinear`. -/
theorem violSocpLinear_def (B_u p_u n_0 : ℝ) (gBar_u : Fin M → ℝ)
    (lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ)
    (c L f T_max μ β e q z : Fin M → ℝ) (m : Fin M) :
    violSocpLinear B_u p_u n_0 gBar_u lam r_h c L f T_max μ β e q z m =
      -e m + lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max m -
        β m - q m + lossTheta B_u p_u n_0 gBar_u L f m * μ m + z m := by
  rw [violSocpLinear]

/-- Unscaled sum of all seven quadratic penalty terms in the BWOA fitness function. -/
noncomputable def bwoaPenaltySum (B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max μ : Fin M → ℝ) (δ lam : Fin M → Fin N → ℝ)
    (f β e q z : Fin M → ℝ) : ℝ :=
  (∑ m : Fin M, ∑ n : Fin N, penaltyStep (violFlow δ lam m n) * violFlow δ lam m n ^ 2) +
  (∑ n : Fin N, penaltyStep (violUavEnergy p_h δ lam ε_uav r_h E_max_uav c L f n) *
    violUavEnergy p_h δ lam ε_uav r_h E_max_uav c L f n ^ 2) +
  penaltyStep (violHapEnergy lam ε_h E_max_h c L f) *
    violHapEnergy lam ε_h E_max_h c L f ^ 2 +
  (∑ n : Fin N, penaltyStep (violUavFreq δ lam f F_max_uav n) *
    violUavFreq δ lam f F_max_uav n ^ 2) +
  penaltyStep (violHapFreq lam f F_max_h) * violHapFreq lam f F_max_h ^ 2 +
  penaltyStep (violHapCap lam H) * violHapCap lam H ^ 2 +
  (∑ m : Fin M, penaltyStep (violSocpLinear B_u p_u n_0 gBar_u lam r_h c L f T_max μ β e q z m) *
    violSocpLinear B_u p_u n_0 gBar_u lam r_h c L f T_max μ β e q z m ^ 2)

/-- Definitional unfolding of `bwoaPenaltySum`. -/
theorem bwoaPenaltySum_def (B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max μ : Fin M → ℝ) (δ lam : Fin M → Fin N → ℝ)
    (f β e q z : Fin M → ℝ) :
    bwoaPenaltySum B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max μ δ lam f β e q z =
      (∑ m : Fin M, ∑ n : Fin N, penaltyStep (violFlow δ lam m n) * violFlow δ lam m n ^ 2) +
      (∑ n : Fin N, penaltyStep (violUavEnergy p_h δ lam ε_uav r_h E_max_uav c L f n) *
        violUavEnergy p_h δ lam ε_uav r_h E_max_uav c L f n ^ 2) +
      penaltyStep (violHapEnergy lam ε_h E_max_h c L f) *
        violHapEnergy lam ε_h E_max_h c L f ^ 2 +
      (∑ n : Fin N, penaltyStep (violUavFreq δ lam f F_max_uav n) *
        violUavFreq δ lam f F_max_uav n ^ 2) +
      penaltyStep (violHapFreq lam f F_max_h) * violHapFreq lam f F_max_h ^ 2 +
      penaltyStep (violHapCap lam H) * violHapCap lam H ^ 2 +
      (∑ m : Fin M,
        penaltyStep (violSocpLinear B_u p_u n_0 gBar_u lam r_h c L f T_max μ β e q z m) *
        violSocpLinear B_u p_u n_0 gBar_u lam r_h c L f T_max μ β e q z m ^ 2) := by
  rw [bwoaPenaltySum]

/-- The unscaled BWOA penalty sum `bwoaPenaltySum` is always nonnegative. -/
theorem bwoaPenaltySum_nonneg (B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max μ : Fin M → ℝ) (δ lam : Fin M → Fin N → ℝ)
    (f β e q z : Fin M → ℝ) :
    0 ≤ bwoaPenaltySum B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
      c L T_max μ δ lam f β e q z := by
  rw [bwoaPenaltySum_def]
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦ penaltyStep_mul_sq_nonneg _
  · exact Finset.sum_nonneg fun n _ ↦ penaltyStep_mul_sq_nonneg _
  · exact penaltyStep_mul_sq_nonneg _
  · exact Finset.sum_nonneg fun n _ ↦ penaltyStep_mul_sq_nonneg _
  · exact penaltyStep_mul_sq_nonneg _
  · exact penaltyStep_mul_sq_nonneg _
  · exact Finset.sum_nonneg fun m _ ↦ penaltyStep_mul_sq_nonneg _

/-- Penalized fitness function `\varGamma(\bm{\lambda})` for Problem **P5** with penalty factor
`\vartheta`. -/
noncomputable def bwoaFitness (ϑ B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max μ : Fin M → ℝ) (δ lam : Fin M → Fin N → ℝ)
    (f β e q z : Fin M → ℝ) : ℝ :=
  totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f +
    ϑ * bwoaPenaltySum B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
      c L T_max μ δ lam f β e q z

/-- Definitional unfolding of `bwoaFitness`. -/
theorem bwoaFitness_def (ϑ B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max μ : Fin M → ℝ) (δ lam : Fin M → Fin N → ℝ)
    (f β e q z : Fin M → ℝ) :
    bwoaFitness ϑ B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max μ δ lam f β e q z =
      totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f +
        ϑ * bwoaPenaltySum B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav
          E_max_uav c L T_max μ δ lam f β e q z := by
  rw [bwoaFitness]

/-- Canonical exterior-penalty bridge via
`PaperLib.Optimization.NonlinearProgramming.ExteriorPenalty`:
`bwoaFitness` equals `Optimization.penalizedObj` applied to the system energy objective and the
quadratic constraint penalty sum `bwoaPenaltySum`. -/
theorem bwoaFitness_eq_penalizedObj (ϑ B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max μ : Fin M → ℝ) (δ lam : Fin M → Fin N → ℝ)
    (f β e q z : Fin M → ℝ) :
    bwoaFitness ϑ B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max μ δ lam f β e q z =
      penalizedObj
        (fun l ↦ totalSystemEnergy p_h δ l ε_uav ε_h r_h c L f)
        (fun l ↦ bwoaPenaltySum B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav
          E_max_uav c L T_max μ δ l f β e q z)
        ϑ lam := by
  rw [bwoaFitness_def, penalizedObj_def]

/-- For nonnegative penalty factor `0 ≤ ϑ`, the BWOA fitness function `\varGamma(\bm{\lambda})`
dominates the total system energy consumption. -/
theorem totalSystemEnergy_le_bwoaFitness {ϑ : ℝ} (hϑ : 0 ≤ ϑ)
    (B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max μ : Fin M → ℝ) (δ lam : Fin M → Fin N → ℝ)
    (f β e q z : Fin M → ℝ) :
    totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f ≤
      bwoaFitness ϑ B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max μ δ lam f β e q z := by
  rw [bwoaFitness_def]
  exact le_add_of_nonneg_right
    (mul_nonneg hϑ (bwoaPenaltySum_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))

private theorem sum_penalty_eq_zero_iff {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    (∑ i : ι, penaltyStep (g i) * g i ^ 2) = 0 ↔ ∀ i, g i ≤ 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ penaltyStep_mul_sq_nonneg (g i)]
  simp only [Finset.mem_univ, penaltyStep_mul_sq_eq_zero_iff, forall_true_left]

/-- Zero-penalty characterization: `bwoaPenaltySum = 0` if and only if all seven constraint families
`h_{mn,1}(\bm{\lambda}) ≤ 0, \dots, h_{m,7}(\bm{\lambda}) ≤ 0` are satisfied. -/
theorem bwoaPenaltySum_eq_zero_iff (B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max μ : Fin M → ℝ) (δ lam : Fin M → Fin N → ℝ)
    (f β e q z : Fin M → ℝ) :
    bwoaPenaltySum B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max μ δ lam f β e q z = 0 ↔
      IsFlowConserved δ lam ∧
      (∀ n, uavProjectedEnergy p_h δ lam ε_uav r_h c L f n ≤ E_max_uav n) ∧
      hapTotalEnergy lam ε_h c L f ≤ E_max_h ∧
      IsUavFreqFeasible δ lam f F_max_uav ∧
      IsHapFreqFeasible lam f F_max_h ∧
      IsHapCapacityFeasible lam H ∧
      (∀ m, violSocpLinear B_u p_u n_0 gBar_u lam r_h c L f T_max μ β e q z m ≤ 0) := by
  rw [bwoaPenaltySum_def]
  have hs1 : 0 ≤ ∑ m : Fin M, ∑ n : Fin N,
      penaltyStep (violFlow δ lam m n) * violFlow δ lam m n ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ penaltyStep_mul_sq_nonneg _
  have hs2 : 0 ≤ ∑ n : Fin N,
      penaltyStep (violUavEnergy p_h δ lam ε_uav r_h E_max_uav c L f n) *
      violUavEnergy p_h δ lam ε_uav r_h E_max_uav c L f n ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ penaltyStep_mul_sq_nonneg _
  have hs3 := penaltyStep_mul_sq_nonneg (violHapEnergy lam ε_h E_max_h c L f)
  have hs4 : 0 ≤ ∑ n : Fin N,
      penaltyStep (violUavFreq δ lam f F_max_uav n) * violUavFreq δ lam f F_max_uav n ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ penaltyStep_mul_sq_nonneg _
  have hs5 := penaltyStep_mul_sq_nonneg (violHapFreq lam f F_max_h)
  have hs6 := penaltyStep_mul_sq_nonneg (violHapCap lam H)
  have hs7 : 0 ≤ ∑ m : Fin M,
      penaltyStep (violSocpLinear B_u p_u n_0 gBar_u lam r_h c L f T_max μ β e q z m) *
      violSocpLinear B_u p_u n_0 gBar_u lam r_h c L f T_max μ β e q z m ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ penaltyStep_mul_sq_nonneg _
  rw [add_eq_zero_iff_of_nonneg (by linarith) hs7,
    add_eq_zero_iff_of_nonneg (by linarith) hs6,
    add_eq_zero_iff_of_nonneg (by linarith) hs5,
    add_eq_zero_iff_of_nonneg (by linarith) hs4,
    add_eq_zero_iff_of_nonneg (by linarith) hs3,
    add_eq_zero_iff_of_nonneg hs1 hs2]
  simp only [sum_penalty_eq_zero_iff, penaltyStep_mul_sq_eq_zero_iff,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      penaltyStep_mul_sq_nonneg _, Finset.mem_univ, forall_true_left,
    violFlow_def, violUavEnergy_def, violHapEnergy_def, violUavFreq_def, violHapFreq_def,
    violHapCap_def, sub_nonpos, isFlowConserved_iff, isUavFreqFeasible_iff, isHapFreqFeasible_iff,
    isHapCapacityFeasible_iff, and_assoc]

/-- Every **P4**-feasible offloading matrix `lam` lies in `Optimization.penaltyFeasibleSet` of
binary matrices with zero BWOA penalty sum. -/
theorem mem_penaltyFeasibleSet_of_isP4Feasible {B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ}
    {gBar_u : Fin M → ℝ} {r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ}
    {c L T_max α μ σ : Fin M → ℝ} {δ lam : Fin M → Fin N → ℝ}
    {f β e q z s : Fin M → ℝ}
    (hP4 : IsP4Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
      c L T_max α μ σ δ lam f β e q z s) :
    lam ∈ penaltyFeasibleSet {l : Fin M → Fin N → ℝ | IsBinaryMatrix l}
      (fun l ↦ bwoaPenaltySum B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav
        E_max_uav c L T_max μ δ l f β e q z) := by
  rw [mem_penaltyFeasibleSet_iff]
  rcases (isP4Feasible_def ..).mp hP4 with
    ⟨hflow, huavE, hhapE, hbin, hhapCap, huavF, hhapF, hmisocp⟩
  refine ⟨hbin, (bwoaPenaltySum_eq_zero_iff ..).mpr
    ⟨hflow, huavE, hhapE, huavF, hhapF, hhapCap, fun m ↦ ?_⟩⟩
  have hlin := (isCvarSocpFeasible_iff.mp (isMisocpDelayFeasible_iff.mp (hmisocp m)).2).1
  rw [violSocpLinear_def]
  linarith

/-- Sharp converse from **P5** to **P4**: if `lam` lies in `Optimization.penaltyFeasibleSet` with
zero penalty, satisfies the `λ`-independent **P3**/SOCP conditions, and satisfies the strict
interior linear slack `violSocpLinear < 0` (`h_{m,7} < 0`), then `lam` is **P4**-feasible. -/
theorem isP4Feasible_of_mem_penaltyFeasibleSet {B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ}
    {gBar_u : Fin M → ℝ} {r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ}
    {c L T_max α μ σ : Fin M → ℝ} {δ lam : Fin M → Fin N → ℝ}
    {f β e q z s : Fin M → ℝ}
    (hmem : lam ∈ penaltyFeasibleSet {l : Fin M → Fin N → ℝ | IsBinaryMatrix l}
      (fun l ↦ bwoaPenaltySum B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav
        E_max_uav c L T_max μ δ l f β e q z))
    (hobj : ∀ m, cvarSocpObj (α m) (β m) (e m) (s m) ≤ 0)
    (he : ∀ m, 0 ≤ e m) (hz : ∀ m, 0 < z m)
    (hsoc : ∀ m, cvarSocVector (q m) (lossTheta B_u p_u n_0 gBar_u L f m) (σ m) (z m) (s m) ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)))
    (hstrict : ∀ m, violSocpLinear B_u p_u n_0 gBar_u lam r_h c L f T_max μ β e q z m < 0) :
    IsP4Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
      c L T_max α μ σ δ lam f β e q z s := by
  rw [mem_penaltyFeasibleSet_iff] at hmem
  rcases hmem with ⟨hbin, hpen0⟩
  rcases (bwoaPenaltySum_eq_zero_iff ..).mp hpen0 with
    ⟨hflow, huavE, hhapE, huavF, hhapF, hhapCap, _⟩
  rw [isP4Feasible_def]
  refine ⟨hflow, huavE, hhapE, hbin, hhapCap, huavF, hhapF, fun m ↦ ?_⟩
  rw [isMisocpDelayFeasible_iff, isCvarSocpFeasible_def]
  have hslack := hstrict m
  rw [violSocpLinear_def] at hslack
  exact ⟨hobj m, by linarith, he m, hz m, hsoc m⟩

/-- Sharpness witness for `violSocpLinear ≤ 0` vs `violSocpLinear < 0`: on the linear boundary
`violSocpLinear = 0`, under strictly positive physical parameters, valid `δ`, positive `f`,
and all four `λ`-independent SOCP conditions of `isP4Feasible_of_mem_penaltyFeasibleSet`,
`bwoaPenaltySum` vanishes (`h_{m,7} = 0 ≤ 0`) while `IsP4Feasible` fails due to the strict
inequality `0 < e - θ^0 + β + q - Θ μ - z` in Lemma 1. -/
theorem exists_bwoaPenaltySum_eq_zero_not_isP4Feasible :
    ∃ (B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ)
      (gBar_u : Fin 1 → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin 1 → ℝ)
      (c L T_max α μ σ : Fin 1 → ℝ) (δ lam : Fin 1 → Fin 1 → ℝ) (f β e q z s : Fin 1 → ℝ),
      0 < B_u ∧ 0 < p_u ∧ 0 < n_0 ∧ 0 < p_h ∧ 0 < ε_h ∧
      0 < F_max_h ∧ 0 < E_max_h ∧ 0 < H ∧
      (∀ m, 0 < gBar_u m) ∧ (∀ n, 0 < r_h n) ∧ (∀ n, 0 < ε_uav n) ∧
      (∀ n, 0 < F_max_uav n) ∧ (∀ n, 0 < E_max_uav n) ∧
      (∀ m, 0 < c m) ∧ (∀ m, 0 < L m) ∧ (∀ m, 0 < T_max m) ∧
      (∀ m, 0 < α m ∧ α m < 1) ∧ (∀ m, 0 < σ m) ∧
      IsBinaryMatrix δ ∧ IsSingleUavAssigned δ ∧ IsBinaryMatrix lam ∧ (∀ m, 0 < f m) ∧
      (∀ m, cvarSocpObj (α m) (β m) (e m) (s m) ≤ 0) ∧
      (∀ m, 0 ≤ e m) ∧
      (∀ m, 0 < z m) ∧
      (∀ m, cvarSocVector (q m) (lossTheta B_u p_u n_0 gBar_u L f m) (σ m) (z m) (s m) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))) ∧
      (∀ m, violSocpLinear B_u p_u n_0 gBar_u lam r_h c L f T_max μ β e q z m = 0) ∧
      bwoaPenaltySum B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max μ δ lam f β e q z = 0 ∧
      ¬ IsP4Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max α μ σ δ lam f β e q z s := by
  let δ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let lam : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let f : Fin 1 → ℝ := fun _ ↦ 1
  let e : Fin 1 → ℝ := fun _ ↦ 0
  let q : Fin 1 → ℝ := fun _ ↦ 0
  let z : Fin 1 → ℝ := fun _ ↦ 1
  let s : Fin 1 → ℝ := fun _ ↦ 1
  let gBar_u : Fin 1 → ℝ := fun _ ↦ 1
  let r_h : Fin 1 → ℝ := fun _ ↦ 1
  let ε_uav : Fin 1 → ℝ := fun _ ↦ 1
  let F_max_uav : Fin 1 → ℝ := fun _ ↦ 100
  let E_max_uav : Fin 1 → ℝ := fun _ ↦ 100
  let c : Fin 1 → ℝ := fun _ ↦ 1
  let L : Fin 1 → ℝ := fun _ ↦ 1
  let T_max : Fin 1 → ℝ := fun _ ↦ 100
  let α : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let μ : Fin 1 → ℝ := fun _ ↦ 0
  let σ : Fin 1 → ℝ := fun _ ↦ 1
  let θ0 : Fin 1 → ℝ := lossThetaZero 1 1 1 gBar_u lam r_h c L f T_max
  let β : Fin 1 → ℝ := fun m ↦ θ0 m + 1
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
    rw [Real.exp_neg] at h
    have h1 : (1 / 2 : ℝ) < (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith only [h]
    have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
      have hmul := mul_lt_mul_of_pos_left h1 (Real.exp_pos (1 / 2 : ℝ))
      rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
      linarith only [hmul]
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2
  have hθ0_val : ∀ m : Fin 1, θ0 m = -98 := fun m ↦ by
    dsimp [θ0]
    rw [lossThetaZero_def]
    have hlam0 : (∑ n : Fin 1, lam m n * L m * f m / r_h n) = 0 := by
      simp [lam]
    have hlogb : Real.logb 2 (1 + 1 * gBar_u m / (1 * 1)) = 1 := by
      have : 1 + 1 * gBar_u m / (1 * 1) = (2 : ℝ) := by dsimp [gBar_u]; norm_num
      rw [this, Real.logb_self_eq_one (by norm_num)]
    rw [hlam0, hlogb]
    dsimp [L, f, c, T_max]
    norm_num
  have hviol0 : ∀ m : Fin 1,
      violSocpLinear 1 1 1 gBar_u lam r_h c L f T_max μ β e q z m = 0 := fun m ↦ by
    rw [violSocpLinear_def]
    change -e m + θ0 m - β m - q m + lossTheta 1 1 1 gBar_u L f m * μ m + z m = 0
    dsimp [e, β, q, μ, z]
    ring
  refine ⟨1, 1, 1, 1, 1, 100, 100, 10, gBar_u, r_h, ε_uav, F_max_uav, E_max_uav,
    c, L, T_max, α, μ, σ, δ, lam, f, β, e, q, z, s,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num,
    ?_, ?_, ?_, fun _ ↦ by norm_num, ?_, fun _ ↦ le_rfl, fun _ ↦ by norm_num,
    ?_, hviol0, ?_, ?_⟩
  · rw [isBinaryMatrix_iff]; intro _ _; right; rfl
  · rw [isSingleUavAssigned_iff]; intro _; simp [δ]
  · rw [isBinaryMatrix_iff]; intro _ _; left; rfl
  · intro m
    rw [cvarSocpObj_def]
    dsimp [α, β, e, s]
    rw [hθ0_val m]
    norm_num
  · intro m
    rw [cvarSocVector_mem_secondOrderCone_iff,
      ← hyperbolic_le_iff_socp (by norm_num : (0 : ℝ) < z m)]
    have hΘ_eq : lossTheta 1 1 1 gBar_u L f m = -1 / (2 * Real.log 2) := by
      rw [lossTheta_def]
      dsimp [gBar_u, L, f]
      have harg : (1 : ℝ) + 1 * 1 / (1 * 1) = 2 := by norm_num
      have hlog_ne : Real.log 2 ≠ 0 := (by linarith : (0 : ℝ) < Real.log 2).ne'
      rw [harg]
      field_simp [hlog_ne]
      ring
    dsimp [q, σ, z, s]
    rw [hΘ_eq]
    have hden : 1 < 2 * Real.log 2 := by linarith
    have hfrac_sq : (-1 / (2 * Real.log 2)) ^ 2 ≤ 1 := by
      rw [neg_div, neg_sq, one_div_pow, div_le_one (by positivity)]
      nlinarith
    linarith
  · rw [bwoaPenaltySum_eq_zero_iff, isFlowConserved_iff, isUavFreqFeasible_iff,
      isHapFreqFeasible_iff, isHapCapacityFeasible_iff]
    refine ⟨fun _ _ ↦ by norm_num [δ, lam], fun n ↦ ?_, ?_, fun n ↦ ?_, ?_, ?_, fun m ↦ ?_⟩
    · simp [uavProjectedEnergy_def, u2hEnergy_def, u2hDelay_def, uavTaskCompEnergy_def,
        δ, lam, ε_uav, c, L, f, E_max_uav]
    · simp [hapTotalEnergy_def, hapTaskCompEnergy_def, lam]
    · simp [δ, lam, f, F_max_uav]
    · simp [lam]
    · simp [lam]
    · rw [hviol0 m]
  · intro hP4
    rw [isP4Feasible_def] at hP4
    rcases hP4 with ⟨_, _, _, _, _, _, _, hmisocp⟩
    have hlin := (isCvarSocpFeasible_iff.mp (isMisocpDelayFeasible_iff.mp (hmisocp 0)).2).1
    change 0 < e 0 - θ0 0 + β 0 + q 0 - lossTheta 1 1 1 gBar_u L f 0 * μ 0 - z 0 at hlin
    dsimp [e, β, q, μ, z] at hlin
    linarith

/-- Whenever `lam` satisfies all seven constraint families, its BWOA fitness
`\varGamma(\bm{\lambda})` equals the exact total system energy objective. -/
theorem bwoaFitness_eq_totalSystemEnergy_of_no_violation
    (ϑ B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max μ : Fin M → ℝ) (δ lam : Fin M → Fin N → ℝ)
    (f β e q z : Fin M → ℝ)
    (h0 : bwoaPenaltySum B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav
      E_max_uav c L T_max μ δ lam f β e q z = 0) :
    bwoaFitness ϑ B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max μ δ lam f β e q z =
      totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f := by
  rw [bwoaFitness_def, h0, mul_zero, add_zero]

/-- Exact penalty dominance for Problem **P5**: if `lam_feas` has zero penalty
and `lam_infeas` has positive penalty `0 < P_infeas`, then for any penalty factor
`ϑ > (E(lam_feas) - E(lam_infeas)) / P_infeas`, the feasible candidate `lam_feas` has strictly
smaller BWOA fitness `\varGamma` than the infeasible candidate `lam_infeas`. -/
theorem bwoaFitness_lt_of_violation {ϑ B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ}
    {gBar_u : Fin M → ℝ} {r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ}
    {c L T_max μ : Fin M → ℝ} {δ lam_feas lam_infeas : Fin M → Fin N → ℝ}
    {f β e q z : Fin M → ℝ}
    (hfeas : bwoaPenaltySum B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav
      E_max_uav c L T_max μ δ lam_feas f β e q z = 0)
    (hinfeas : 0 < bwoaPenaltySum B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav
      F_max_uav E_max_uav c L T_max μ δ lam_infeas f β e q z)
    (hϑ : (totalSystemEnergy p_h δ lam_feas ε_uav ε_h r_h c L f -
        totalSystemEnergy p_h δ lam_infeas ε_uav ε_h r_h c L f) /
      bwoaPenaltySum B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max μ δ lam_infeas f β e q z < ϑ) :
    bwoaFitness ϑ B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max μ δ lam_feas f β e q z <
      bwoaFitness ϑ B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max μ δ lam_infeas f β e q z := by
  rw [bwoaFitness_eq_totalSystemEnergy_of_no_violation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ hfeas, bwoaFitness_def]
  have hmul := (div_lt_iff₀ hinfeas).mp hϑ
  linarith

/-- Bitwise complement operation `\complement(x) = 1 - x` in BWOA. -/
def bwoaComplement (x : ℝ) : ℝ := 1 - x

/-- Definitional unfolding of `bwoaComplement`. -/
theorem bwoaComplement_def (x : ℝ) : bwoaComplement x = 1 - x := by rw [bwoaComplement]

/-- `bwoaComplement` is an involution: `\complement(\complement(x)) = x`. -/
@[simp, grind =]
theorem bwoaComplement_involutive (x : ℝ) : bwoaComplement (bwoaComplement x) = x := by
  rw [bwoaComplement_def, bwoaComplement_def]; ring

/-- If `x ∈ {0, 1}`, then `bwoaComplement x ∈ {0, 1}`. -/
theorem bwoaComplement_mem_zero_one {x : ℝ} (hx : x = 0 ∨ x = 1) :
    bwoaComplement x = 0 ∨ bwoaComplement x = 1 := by
  rw [bwoaComplement_def]
  rcases hx with rfl | rfl <;> [right; left] <;> ring

/-- Sigmoid transfer step-size function `\tau(u) = \frac{1}{1 + \exp(-10(u - 0.5))}` in BWOA. -/
noncomputable def bwoaSigmoid (u : ℝ) : ℝ := 1 / (1 + Real.exp (-10 * (u - 1 / 2)))

/-- Definitional unfolding of `bwoaSigmoid`. -/
theorem bwoaSigmoid_def (u : ℝ) : bwoaSigmoid u = 1 / (1 + Real.exp (-10 * (u - 1 / 2))) := by
  rw [bwoaSigmoid]

/-- The BWOA sigmoid step size `bwoaSigmoid u` is strictly positive for all `u : ℝ`. -/
theorem bwoaSigmoid_pos (u : ℝ) : 0 < bwoaSigmoid u := by
  rw [bwoaSigmoid_def]; exact div_pos one_pos (add_pos one_pos (Real.exp_pos _))

/-- The BWOA sigmoid step size `bwoaSigmoid u` is strictly less than `1` for all `u : ℝ`. -/
theorem bwoaSigmoid_lt_one (u : ℝ) : bwoaSigmoid u < 1 := by
  rw [bwoaSigmoid_def, div_lt_one (add_pos one_pos (Real.exp_pos _))]
  linarith [Real.exp_pos (-10 * (u - 1 / 2))]

/-- At `u = 1 / 2`, `bwoaSigmoid (1 / 2) = 1 / 2`. -/
theorem bwoaSigmoid_half : bwoaSigmoid (1 / 2) = 1 / 2 := by
  rw [bwoaSigmoid_def]
  norm_num

/-- `bwoaSigmoid` is strictly increasing on `ℝ`. -/
theorem strictMono_bwoaSigmoid : StrictMono bwoaSigmoid := by
  intro u₁ u₂ hu
  rw [bwoaSigmoid_def, bwoaSigmoid_def, one_div_lt_one_div
    (add_pos one_pos (Real.exp_pos _)) (add_pos one_pos (Real.exp_pos _))]
  have hexp : Real.exp (-10 * (u₂ - 1 / 2)) < Real.exp (-10 * (u₁ - 1 / 2)) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Linearly decreasing BWOA exploration parameter `a = 2 - i_2 \times \frac{2}{I_2^{max}}`. -/
noncomputable def bwoaDecayA (i₂ I₂_max : ℝ) : ℝ := 2 - i₂ * (2 / I₂_max)

/-- Definitional unfolding of `bwoaDecayA`. -/
theorem bwoaDecayA_def (i₂ I₂_max : ℝ) : bwoaDecayA i₂ I₂_max = 2 - i₂ * (2 / I₂_max) := by
  rw [bwoaDecayA]

@[simp, grind =]
theorem bwoaDecayA_zero (I₂_max : ℝ) : bwoaDecayA 0 I₂_max = 2 := by simp [bwoaDecayA_def]

@[simp, grind =]
theorem bwoaDecayA_self {I₂_max : ℝ} (hI : I₂_max ≠ 0) : bwoaDecayA I₂_max I₂_max = 0 := by
  rw [bwoaDecayA_def, mul_div_cancel₀ _ hI, sub_self]

/-- For `0 ≤ i₂ ≤ I₂_max` and `0 < I₂_max`, `bwoaDecayA i₂ I₂_max ∈ [0, 2]`. -/
theorem bwoaDecayA_mem_Icc {i₂ I₂_max : ℝ} (hi0 : 0 ≤ i₂) (hi1 : i₂ ≤ I₂_max)
    (hI : 0 < I₂_max) : 0 ≤ bwoaDecayA i₂ I₂_max ∧ bwoaDecayA i₂ I₂_max ≤ 2 := by
  rw [bwoaDecayA_def]
  have h1 : i₂ * (2 / I₂_max) ≤ 2 := by rw [mul_div_assoc', div_le_iff₀ hI]; linarith
  have h0 : 0 ≤ i₂ * (2 / I₂_max) := mul_nonneg hi0 (div_nonneg zero_le_two hI.le)
  exact ⟨by linarith, by linarith⟩

/-- BWOA coefficient factor `A = 2 a r_1 - a`. -/
def bwoaCoeffA (a r₁ : ℝ) : ℝ := 2 * a * r₁ - a

/-- Definitional unfolding of `bwoaCoeffA`. -/
theorem bwoaCoeffA_def (a r₁ : ℝ) : bwoaCoeffA a r₁ = 2 * a * r₁ - a := by rw [bwoaCoeffA]

/-- When `0 ≤ a` and `r₁ ∈ [0, 1]`, `|bwoaCoeffA a r₁| ≤ a`. -/
theorem abs_bwoaCoeffA_le {a r₁ : ℝ} (ha : 0 ≤ a) (hr0 : 0 ≤ r₁) (hr1 : r₁ ≤ 1) :
    |bwoaCoeffA a r₁| ≤ a := by
  rw [bwoaCoeffA_def, abs_le]; exact ⟨by nlinarith, by nlinarith⟩

/-- BWOA coefficient factor `C = 2 r_2`. -/
def bwoaCoeffC (r₂ : ℝ) : ℝ := 2 * r₂

/-- Definitional unfolding of `bwoaCoeffC`. -/
theorem bwoaCoeffC_def (r₂ : ℝ) : bwoaCoeffC r₂ = 2 * r₂ := by rw [bwoaCoeffC]

/-- Encircling-prey distance `D = |C \cdot X^* - X|`. -/
def bwoaDistEncircle (C xStar x : ℝ) : ℝ := |C * xStar - x|

/-- Definitional unfolding of `bwoaDistEncircle`. -/
theorem bwoaDistEncircle_def (C xStar x : ℝ) : bwoaDistEncircle C xStar x = |C * xStar - x| := by
  rw [bwoaDistEncircle]

/-- Spiral-updating distance `D' = |X^* - X|`. -/
def bwoaDistSpiral (xStar x : ℝ) : ℝ := |xStar - x|

/-- Definitional unfolding of `bwoaDistSpiral`. -/
theorem bwoaDistSpiral_def (xStar x : ℝ) : bwoaDistSpiral xStar x = |xStar - x| := by
  rw [bwoaDistSpiral]

/-- Search-for-prey distance `D'' = |C \cdot X_{rand} - X|`. -/
def bwoaDistSearch (C xRand x : ℝ) : ℝ := |C * xRand - x|

/-- Definitional unfolding of `bwoaDistSearch`. -/
theorem bwoaDistSearch_def (C xRand x : ℝ) : bwoaDistSearch C xRand x = |C * xRand - x| := by
  rw [bwoaDistSearch]

/-- Single-bit BWOA position update rule: flips `x` via `\complement(x)` if `P_{BWOA} < \tau`,
and keeps `x`
otherwise. -/
noncomputable def bwoaBitUpdate (P_bwoa τ x : ℝ) : ℝ :=
  if P_bwoa < τ then bwoaComplement x else x

/-- Definitional unfolding of `bwoaBitUpdate`. -/
theorem bwoaBitUpdate_def (P_bwoa τ x : ℝ) :
    bwoaBitUpdate P_bwoa τ x = if P_bwoa < τ then bwoaComplement x else x := by
  rw [bwoaBitUpdate]

/-- `bwoaBitUpdate` preserves `{0, 1}` binary entries. -/
theorem bwoaBitUpdate_mem_zero_one (P_bwoa τ : ℝ) {x : ℝ} (hx : x = 0 ∨ x = 1) :
    bwoaBitUpdate P_bwoa τ x = 0 ∨ bwoaBitUpdate P_bwoa τ x = 1 := by
  rw [bwoaBitUpdate_def]
  split_ifs
  · exact bwoaComplement_mem_zero_one hx
  · exact hx

/-- Elementwise Algorithm 2 (Eqs. (44)–(54)) single-agent position update using entrywise
coefficient matrices `A C : Fin M → Fin N → ℝ` and branch threshold `A_ctrl : ℝ` (`|A_ctrl| ≥ 1`,
Algorithm 2 line 9). -/
noncomputable def bwoaElementwiseAgentStep (P_rand A_ctrl : ℝ)
    (A C P_bwoa X_star X_rand X : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) : ℝ :=
  if (1 / 2 : ℝ) ≤ P_rand then
    bwoaBitUpdate (P_bwoa m n)
      (bwoaSigmoid (A m n * bwoaDistSpiral (X_star m n) (X m n))) (X m n)
  else if 1 ≤ |A_ctrl| then
    bwoaBitUpdate (P_bwoa m n)
      (bwoaSigmoid (A m n * bwoaDistSearch (C m n) (X_rand m n) (X m n))) (X m n)
  else
    bwoaBitUpdate (P_bwoa m n)
      (bwoaSigmoid (A m n * bwoaDistEncircle (C m n) (X_star m n) (X m n))) (X m n)

/-- Definitional unfolding of `bwoaElementwiseAgentStep`. -/
theorem bwoaElementwiseAgentStep_def (P_rand A_ctrl : ℝ)
    (A C P_bwoa X_star X_rand X : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) :
    bwoaElementwiseAgentStep P_rand A_ctrl A C P_bwoa X_star X_rand X m n =
      if (1 / 2 : ℝ) ≤ P_rand then
        bwoaBitUpdate (P_bwoa m n)
          (bwoaSigmoid (A m n * bwoaDistSpiral (X_star m n) (X m n))) (X m n)
      else if 1 ≤ |A_ctrl| then
        bwoaBitUpdate (P_bwoa m n)
          (bwoaSigmoid (A m n * bwoaDistSearch (C m n) (X_rand m n) (X m n))) (X m n)
      else
        bwoaBitUpdate (P_bwoa m n)
          (bwoaSigmoid (A m n * bwoaDistEncircle (C m n) (X_star m n) (X m n))) (X m n) := by
  rw [bwoaElementwiseAgentStep]

/-- Every elementwise BWOA agent update step preserves the binary constraint `\lambda_m^n ∈ {0,
1}` of Problem **P5**. -/
theorem isBinaryMatrix_bwoaElementwiseAgentStep (P_rand A_ctrl : ℝ)
    (A C P_bwoa X_star X_rand : Fin M → Fin N → ℝ) {X : Fin M → Fin N → ℝ}
    (hX : IsBinaryMatrix X) :
    IsBinaryMatrix (bwoaElementwiseAgentStep P_rand A_ctrl A C P_bwoa X_star X_rand X) := by
  rw [isBinaryMatrix_iff] at hX ⊢
  intro m n
  rw [bwoaElementwiseAgentStep_def]
  split_ifs <;> exact bwoaBitUpdate_mem_zero_one _ _ (hX m n)

/-- Full Algorithm 2 single-agent position update across all entries
`(m, n) : Fin M × Fin N`, branching on `P_rand ≥ 0.5` (spiral updating) versus `|A| ≥ 1` (search
for prey) versus `|A| < 1` (encircling prey). -/
noncomputable def bwoaAgentStep (P_rand A C : ℝ) (P_bwoa : Fin M → Fin N → ℝ)
    (X_star X_rand X : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) : ℝ :=
  if (1 / 2 : ℝ) ≤ P_rand then
    bwoaBitUpdate (P_bwoa m n) (bwoaSigmoid (A * bwoaDistSpiral (X_star m n) (X m n))) (X m n)
  else if 1 ≤ |A| then
    bwoaBitUpdate (P_bwoa m n) (bwoaSigmoid (A * bwoaDistSearch C (X_rand m n) (X m n))) (X m n)
  else
    bwoaBitUpdate (P_bwoa m n) (bwoaSigmoid (A * bwoaDistEncircle C (X_star m n) (X m n))) (X m n)

/-- Definitional unfolding of `bwoaAgentStep`. -/
theorem bwoaAgentStep_def (P_rand A C : ℝ) (P_bwoa : Fin M → Fin N → ℝ)
    (X_star X_rand X : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) :
    bwoaAgentStep P_rand A C P_bwoa X_star X_rand X m n =
      if (1 / 2 : ℝ) ≤ P_rand then
        bwoaBitUpdate (P_bwoa m n) (bwoaSigmoid (A * bwoaDistSpiral (X_star m n) (X m n))) (X m n)
      else if 1 ≤ |A| then
        bwoaBitUpdate (P_bwoa m n) (bwoaSigmoid (A * bwoaDistSearch C (X_rand m n) (X m n)))
          (X m n)
      else
        bwoaBitUpdate (P_bwoa m n) (bwoaSigmoid (A * bwoaDistEncircle C (X_star m n) (X m n)))
          (X m n) := by
  rw [bwoaAgentStep]

/-- `bwoaAgentStep` is the spatially constant specialization of `bwoaElementwiseAgentStep`. -/
theorem bwoaAgentStep_eq_elementwise (P_rand A C : ℝ) (P_bwoa : Fin M → Fin N → ℝ)
    (X_star X_rand X : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) :
    bwoaAgentStep P_rand A C P_bwoa X_star X_rand X m n =
      bwoaElementwiseAgentStep P_rand A (fun _ _ ↦ A) (fun _ _ ↦ C) P_bwoa X_star X_rand X m n := by
  rw [bwoaAgentStep_def, bwoaElementwiseAgentStep_def]

/-- Every BWOA agent update step in Algorithm 2 preserves the binary
constraint `\lambda_m^n \in \{0, 1\}` of Problem **P5**. -/
theorem isBinaryMatrix_bwoaAgentStep (P_rand A C : ℝ) (P_bwoa : Fin M → Fin N → ℝ)
    (X_star X_rand : Fin M → Fin N → ℝ) {X : Fin M → Fin N → ℝ} (hX : IsBinaryMatrix X) :
    IsBinaryMatrix (bwoaAgentStep P_rand A C P_bwoa X_star X_rand X) := by
  rw [isBinaryMatrix_iff] at hX ⊢
  intro m n
  rw [bwoaAgentStep_def]
  split_ifs <;> exact bwoaBitUpdate_mem_zero_one _ _ (hX m n)

/-- Best search agent `X^*` among the `K` agents in Algorithm 2 (lines 2 and 19), attaining
the minimum fitness over the population. -/
noncomputable def bwoaBestAgent {K : ℕ} [NeZero K] (fit : (Fin M → Fin N → ℝ) → ℝ)
    (pop : Fin K → Fin M → Fin N → ℝ) : Fin M → Fin N → ℝ := by
  classical
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ fit (pop k))
  have hne : (Finset.univ.filter fun k : Fin K ↦ fit (pop k) = m).Nonempty := by
    obtain ⟨k, _, hk⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k : Fin K ↦ fit (pop k))
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm⟩⟩
  exact pop ((Finset.univ.filter fun k : Fin K ↦ fit (pop k) = m).min' hne)

/-- The best search agent `bwoaBestAgent` achieves fitness at most every agent in the population.
-/
theorem bwoaBestAgent_le {K : ℕ} [NeZero K] (fit : (Fin M → Fin N → ℝ) → ℝ)
    (pop : Fin K → Fin M → Fin N → ℝ) (k : Fin K) :
    fit (bwoaBestAgent fit pop) ≤ fit (pop k) := by
  classical
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ fit (pop j))
  let S : Finset (Fin K) := Finset.univ.filter fun j : Fin K ↦ fit (pop j) = m
  have hS_ne : S.Nonempty := by
    obtain ⟨j, _, hj⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin K ↦ fit (pop j))
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
  have hmem : S.min' hS_ne ∈ S := Finset.min'_mem S hS_ne
  have hfit : fit (bwoaBestAgent fit pop) = m := by
    change fit (pop (S.min' _)) = m
    exact (Finset.mem_filter.mp hmem).2
  rw [hfit]
  exact Finset.inf'_le (fun j : Fin K ↦ fit (pop j)) (Finset.mem_univ k)

/-- If every agent in `pop` is a binary matrix, then `bwoaBestAgent fit pop` is also a binary
matrix. -/
theorem isBinaryMatrix_bwoaBestAgent {K : ℕ} [NeZero K] (fit : (Fin M → Fin N → ℝ) → ℝ)
    {pop : Fin K → Fin M → Fin N → ℝ} (hpop : ∀ k, IsBinaryMatrix (pop k)) :
    IsBinaryMatrix (bwoaBestAgent fit pop) := by
  classical
  change IsBinaryMatrix (pop _)
  exact hpop _

/-- Population-level Algorithm 2 (lines 4–18) update: updates every agent `k : Fin K` using
per-agent random draws `(P_rand k, A k, C k, P_bwoa k, randIdx k)` relative to incumbent
`X_star`. -/
noncomputable def bwoaPopulationStep {K : ℕ} (P_rand A C : Fin K → ℝ)
    (P_bwoa : Fin K → Fin M → Fin N → ℝ) (randIdx : Fin K → Fin K)
    (X_star : Fin M → Fin N → ℝ) (pop : Fin K → Fin M → Fin N → ℝ) :
    Fin K → Fin M → Fin N → ℝ :=
  fun k ↦ bwoaAgentStep (P_rand k) (A k) (C k) (P_bwoa k) X_star (pop (randIdx k)) (pop k)

/-- Definitional unfolding of `bwoaPopulationStep`. -/
theorem bwoaPopulationStep_def {K : ℕ} (P_rand A C : Fin K → ℝ)
    (P_bwoa : Fin K → Fin M → Fin N → ℝ) (randIdx : Fin K → Fin K)
    (X_star : Fin M → Fin N → ℝ) (pop : Fin K → Fin M → Fin N → ℝ) (k : Fin K) :
    bwoaPopulationStep P_rand A C P_bwoa randIdx X_star pop k =
      bwoaAgentStep (P_rand k) (A k) (C k) (P_bwoa k) X_star (pop (randIdx k)) (pop k) := by
  rw [bwoaPopulationStep]

/-- Population-level binary invariance: `bwoaPopulationStep` preserves `IsBinaryMatrix` for every
agent in the population. -/
theorem isBinaryMatrix_bwoaPopulationStep {K : ℕ} (P_rand A C : Fin K → ℝ)
    (P_bwoa : Fin K → Fin M → Fin N → ℝ) (randIdx : Fin K → Fin K)
    (X_star : Fin M → Fin N → ℝ) {pop : Fin K → Fin M → Fin N → ℝ}
    (hpop : ∀ k, IsBinaryMatrix (pop k)) :
    ∀ k, IsBinaryMatrix (bwoaPopulationStep P_rand A C P_bwoa randIdx X_star pop k) := by
  intro k
  rw [bwoaPopulationStep_def]
  exact isBinaryMatrix_bwoaAgentStep _ _ _ _ _ _ (hpop k)

/-- Elitist one-iteration update of `(pop, best)` in Algorithm 2: updates the
population via `bwoaPopulationStep` and updates `best` to the better of the new population's
`bwoaBestAgent` and the previous `best`. -/
noncomputable def bwoaElitistStep {K : ℕ} [NeZero K] (fit : (Fin M → Fin N → ℝ) → ℝ)
    (P_rand A C : Fin K → ℝ) (P_bwoa : Fin K → Fin M → Fin N → ℝ) (randIdx : Fin K → Fin K)
    (state : (Fin K → Fin M → Fin N → ℝ) × (Fin M → Fin N → ℝ)) :
    (Fin K → Fin M → Fin N → ℝ) × (Fin M → Fin N → ℝ) :=
  let pop' := bwoaPopulationStep P_rand A C P_bwoa randIdx state.2 state.1
  let cand := bwoaBestAgent fit pop'
  (pop', if fit cand ≤ fit state.2 then cand else state.2)

/-- Definitional unfolding of `bwoaElitistStep`. -/
theorem bwoaElitistStep_def {K : ℕ} [NeZero K] (fit : (Fin M → Fin N → ℝ) → ℝ)
    (P_rand A C : Fin K → ℝ) (P_bwoa : Fin K → Fin M → Fin N → ℝ) (randIdx : Fin K → Fin K)
    (state : (Fin K → Fin M → Fin N → ℝ) × (Fin M → Fin N → ℝ)) :
    bwoaElitistStep fit P_rand A C P_bwoa randIdx state =
      let pop' := bwoaPopulationStep P_rand A C P_bwoa randIdx state.2 state.1
      let cand := bwoaBestAgent fit pop'
      (pop', if fit cand ≤ fit state.2 then cand else state.2) := by
  rw [bwoaElitistStep]

/-- Elitist fitness monotonicity of Algorithm 2: the best-agent fitness
never increases across `bwoaElitistStep` and dominates every agent in the updated population. -/
theorem bwoaElitistStep_fitness_le {K : ℕ} [NeZero K] (fit : (Fin M → Fin N → ℝ) → ℝ)
    (P_rand A C : Fin K → ℝ) (P_bwoa : Fin K → Fin M → Fin N → ℝ) (randIdx : Fin K → Fin K)
    (state : (Fin K → Fin M → Fin N → ℝ) × (Fin M → Fin N → ℝ)) :
    fit (bwoaElitistStep fit P_rand A C P_bwoa randIdx state).2 ≤ fit state.2 ∧
      ∀ k : Fin K, fit (bwoaElitistStep fit P_rand A C P_bwoa randIdx state).2 ≤
        fit ((bwoaElitistStep fit P_rand A C P_bwoa randIdx state).1 k) := by
  rw [bwoaElitistStep_def]
  dsimp only
  split_ifs with h
  · refine ⟨h, fun k ↦ bwoaBestAgent_le fit _ k⟩
  · refine ⟨le_rfl, fun k ↦ ?_⟩
    have hlt : fit state.2 < fit (bwoaBestAgent fit _) := not_le.mp h
    exact hlt.le.trans (bwoaBestAgent_le fit _ k)

/-- Elitist binary matrix invariance: `bwoaElitistStep` preserves `IsBinaryMatrix` for every
population member and for the incumbent best solution. -/
theorem isBinaryMatrix_bwoaElitistStep {K : ℕ} [NeZero K] (fit : (Fin M → Fin N → ℝ) → ℝ)
    (P_rand A C : Fin K → ℝ) (P_bwoa : Fin K → Fin M → Fin N → ℝ) (randIdx : Fin K → Fin K)
    {state : (Fin K → Fin M → Fin N → ℝ) × (Fin M → Fin N → ℝ)}
    (hpop : ∀ k, IsBinaryMatrix (state.1 k)) (hbest : IsBinaryMatrix state.2) :
    (∀ k, IsBinaryMatrix ((bwoaElitistStep fit P_rand A C P_bwoa randIdx state).1 k)) ∧
      IsBinaryMatrix (bwoaElitistStep fit P_rand A C P_bwoa randIdx state).2 := by
  rw [bwoaElitistStep_def]
  dsimp only
  have hpop' := isBinaryMatrix_bwoaPopulationStep P_rand A C P_bwoa randIdx state.2 hpop
  refine ⟨hpop', ?_⟩
  split_ifs
  · exact isBinaryMatrix_bwoaBestAgent fit hpop'
  · exact hbest

end PenaltyAndBWOA

end Papers.arxiv_2506_01972
