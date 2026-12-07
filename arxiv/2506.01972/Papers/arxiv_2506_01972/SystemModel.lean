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

public import Papers.arxiv_2506_01972.ChannelModel

/-!
# Aerial MEC Computation Model, Energy Conservation, and Problem P0

Formalization of Sections III-C and III-D of `arXiv:2506.01972v1`:
- UAV and HAP computation delays, cubic CPU-frequency energy models, and CPU capacity bounds;
- Total task processing latency and its algebraic simplification under single-UAV assignment;
- Literal vs projected per-UAV energy formulas, exact system energy conservation, and multi-UAV
  separation demonstrating the Section III-C index-projection omission;
- Physical-validity guarded task chance constraints and the complete optimization problem **P0**.

## Main declarations

- `Papers.arxiv_2506_01972.compDelay`, `Papers.arxiv_2506_01972.uavTaskCompEnergy`,
  `Papers.arxiv_2506_01972.IsUavFreqFeasible`, `Papers.arxiv_2506_01972.hapTaskCompEnergy`,
  `Papers.arxiv_2506_01972.IsHapFreqFeasible`: UAV and HAP computation models.
- `Papers.arxiv_2506_01972.totalTaskDelay`, `Papers.arxiv_2506_01972.simplifiedTaskDelay`,
  `Papers.arxiv_2506_01972.totalTaskDelay_eq_simplifiedTaskDelay`: task latency and reduction.
- `Papers.arxiv_2506_01972.uavTotalEnergy`, `Papers.arxiv_2506_01972.uavProjectedEnergy`,
  `Papers.arxiv_2506_01972.sum_uavTotalEnergy_eq`,
  `Papers.arxiv_2506_01972.sum_uavProjectedEnergy_eq`,
  `Papers.arxiv_2506_01972.exists_uavTotalEnergy_ne_uavProjectedEnergy`: literal vs projected
  UAV energy, conservation, and multi-UAV counterexample.
- `Papers.arxiv_2506_01972.hapTotalEnergy`, `Papers.arxiv_2506_01972.totalSystemEnergy`,
  `Papers.arxiv_2506_01972.IsUavInDeployBox`, `Papers.arxiv_2506_01972.IsTaskDelayEvent`,
  `Papers.arxiv_2506_01972.IsTaskChanceFeasible`, `Papers.arxiv_2506_01972.IsP0Feasible`:
  total platform energy, deployment box, guarded chance constraint, and Problem **P0**.

## Source correspondence

- `final.tex`, Section III:
  - Section III-C, Eqs. (15)–(23):
    `compDelay`, `uavTaskCompEnergy`, `IsUavFreqFeasible`, `hapTaskCompEnergy`,
    `IsHapFreqFeasible`, `totalTaskDelay`, `uavTotalEnergy`, `uavProjectedEnergy`,
    `hapTotalEnergy`, `totalSystemEnergy`.
  - Section III-D, Eqs. (24a)–(24h):
    `IsUavInDeployBox`, `IsTaskDelayEvent`, `IsTaskChanceFeasible`, `IsP0Feasible`.

## Formalization Notes

- Section III-C (`final.tex`, line 234) omits the assignment
  factor $(\delta_m^n - \lambda_m^n)$ inside $E_n^{\mathrm{total}} = \sum_m E_{m,n}^h +
  \sum_m E_m^{cu}$ (cf. $h_{n,2}(\boldsymbol{\lambda})$ in Section IV-D, line 438). This causes
  multi-UAV overcounting (`sum_uavTotalEnergy_eq`, `exists_uavTotalEnergy_ne_uavProjectedEnergy`);
  **P0**–**P5** adopt `uavProjectedEnergy`, which satisfies `sum_uavProjectedEnergy_eq`.
-/

public section

namespace Papers.arxiv_2506_01972

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

/-! ### Section III-C & III-D: Computation Model, Total Delay/Energy, and Problem P0 -/

section ComputationAndP0

variable {M N : ℕ}

/-- Computation latency `t_m^{cu} = t_m^{ch} = c_m L_m / f_m` for processing task `m` at allocated
CPU frequency `f_m`. -/
noncomputable def compDelay (c L f : Fin M → ℝ) (m : Fin M) : ℝ :=
  c m * L m / f m

/-- Definitional unfolding of `compDelay`. -/
theorem compDelay_def (c L f : Fin M → ℝ) (m : Fin M) :
    compDelay c L f m = c m * L m / f m := by rw [compDelay]

/-- UAV computation energy consumption for task `m`:
`E_m^{cu} = ∑ n, (δ_m^n - λ_m^n) ε_n c_m L_m f_m^2`. -/
noncomputable def uavTaskCompEnergy (δ lam : Fin M → Fin N → ℝ) (ε_uav : Fin N → ℝ)
    (c L f : Fin M → ℝ) (m : Fin M) : ℝ :=
  ∑ n : Fin N, (δ m n - lam m n) * ε_uav n * c m * L m * f m ^ 2

/-- Definitional unfolding of `uavTaskCompEnergy`. -/
theorem uavTaskCompEnergy_def (δ lam : Fin M → Fin N → ℝ) (ε_uav : Fin N → ℝ)
    (c L f : Fin M → ℝ) (m : Fin M) :
    uavTaskCompEnergy δ lam ε_uav c L f m =
      ∑ n : Fin N, (δ m n - lam m n) * ε_uav n * c m * L m * f m ^ 2 := by
  rw [uavTaskCompEnergy]

/-- Under flow conservation and nonnegative parameters, `uavTaskCompEnergy` is nonnegative. -/
theorem uavTaskCompEnergy_nonneg {δ lam : Fin M → Fin N → ℝ} (hflow : IsFlowConserved δ lam)
    {ε_uav : Fin N → ℝ} (hε : ∀ n, 0 ≤ ε_uav n) {c L : Fin M → ℝ}
    (hc : ∀ m, 0 ≤ c m) (hL : ∀ m, 0 ≤ L m) (f : Fin M → ℝ) (m : Fin M) :
    0 ≤ uavTaskCompEnergy δ lam ε_uav c L f m := by
  rw [uavTaskCompEnergy_def]
  exact Finset.sum_nonneg fun n _ ↦ by
    have hsub : 0 ≤ δ m n - lam m n := sub_nonneg.mpr (isFlowConserved_iff.mp hflow m n)
    have h1 := mul_nonneg hsub (hε n)
    have h2 := mul_nonneg h1 (hc m)
    have h3 := mul_nonneg h2 (hL m)
    exact mul_nonneg h3 (sq_nonneg _)

/-- Projection identity for UAV task computation energy: under binary connection `δ`, binary
forwarding `lam`, single-UAV assignment, and flow conservation, multiplying `E_m^{cu}` by
`δ_m^n - λ_m^n` projects onto the single UAV `n`:
`(δ_m^n - λ_m^n) * E_m^{cu} = (δ_m^n - λ_m^n) ε_n c_m L_m f_m^2`. -/
theorem mul_uavTaskCompEnergy_eq {δ lam : Fin M → Fin N → ℝ}
    (hδ : IsBinaryMatrix δ) (hlam : IsBinaryMatrix lam) (hsum : IsSingleUavAssigned δ)
    (hflow : IsFlowConserved δ lam) (ε_uav : Fin N → ℝ) (c L f : Fin M → ℝ)
    (m : Fin M) (n : Fin N) :
    (δ m n - lam m n) * uavTaskCompEnergy δ lam ε_uav c L f m =
      (δ m n - lam m n) * ε_uav n * c m * L m * f m ^ 2 := by
  rw [uavTaskCompEnergy_def, Finset.mul_sum, Finset.sum_eq_single n]
  · have hmul := (hδ.sub_of_flowConserved hlam hflow).mul_self m n
    calc
      (δ m n - lam m n) * ((δ m n - lam m n) * ε_uav n * c m * L m * f m ^ 2)
          = ((δ m n - lam m n) * (δ m n - lam m n)) * ε_uav n * c m * L m * f m ^ 2 := by ring
      _ = (δ m n - lam m n) * ε_uav n * c m * L m * f m ^ 2 := by rw [hmul]
  · intro k _ hkn
    have h0 := sub_mul_sub_eq_zero_of_ne hδ hlam hsum hflow m hkn.symm
    calc
      (δ m n - lam m n) * ((δ m k - lam m k) * ε_uav k * c m * L m * f m ^ 2)
          = ((δ m n - lam m n) * (δ m k - lam m k)) * ε_uav k * c m * L m * f m ^ 2 := by ring
      _ = 0 := by rw [h0]; ring
  · intro hn; exact (hn (Finset.mem_univ n)).elim

/-- UAV CPU cycle frequency capacity constraint: `∑ m, (δ_m^n - λ_m^n) f_m ≤ F_{max}^n` for all
`n : Fin N`. -/
def IsUavFreqFeasible (δ lam : Fin M → Fin N → ℝ) (f : Fin M → ℝ) (F_max_uav : Fin N → ℝ) :
    Prop :=
  ∀ n : Fin N, ∑ m : Fin M, (δ m n - lam m n) * f m ≤ F_max_uav n

/-- Definitional unfolding of `IsUavFreqFeasible`. -/
theorem isUavFreqFeasible_def (δ lam : Fin M → Fin N → ℝ) (f : Fin M → ℝ)
    (F_max_uav : Fin N → ℝ) :
    IsUavFreqFeasible δ lam f F_max_uav ↔
      ∀ n : Fin N, ∑ m : Fin M, (δ m n - lam m n) * f m ≤ F_max_uav n := Iff.rfl

@[simp, grind =]
theorem isUavFreqFeasible_iff {δ lam : Fin M → Fin N → ℝ} {f : Fin M → ℝ}
    {F_max_uav : Fin N → ℝ} :
    IsUavFreqFeasible δ lam f F_max_uav ↔
      ∀ n : Fin N, ∑ m : Fin M, (δ m n - lam m n) * f m ≤ F_max_uav n := Iff.rfl

/-- HAP computation energy consumption for task `m`:
`E_m^{ch} = ∑ n, λ_m^n ε_h f_m^2 c_m L_m`. -/
noncomputable def hapTaskCompEnergy (lam : Fin M → Fin N → ℝ) (ε_h : ℝ)
    (c L f : Fin M → ℝ) (m : Fin M) : ℝ :=
  ∑ n : Fin N, lam m n * ε_h * f m ^ 2 * c m * L m

/-- Definitional unfolding of `hapTaskCompEnergy`. -/
theorem hapTaskCompEnergy_def (lam : Fin M → Fin N → ℝ) (ε_h : ℝ)
    (c L f : Fin M → ℝ) (m : Fin M) :
    hapTaskCompEnergy lam ε_h c L f m =
      ∑ n : Fin N, lam m n * ε_h * f m ^ 2 * c m * L m := by rw [hapTaskCompEnergy]

/-- Under nonnegative decisions and physical parameters, `hapTaskCompEnergy` is nonnegative. -/
theorem hapTaskCompEnergy_nonneg {lam : Fin M → Fin N → ℝ} (hlam : ∀ m n, 0 ≤ lam m n)
    {ε_h : ℝ} (hε : 0 ≤ ε_h) {c L : Fin M → ℝ} (hc : ∀ m, 0 ≤ c m) (hL : ∀ m, 0 ≤ L m)
    (f : Fin M → ℝ) (m : Fin M) : 0 ≤ hapTaskCompEnergy lam ε_h c L f m := by
  rw [hapTaskCompEnergy_def]
  exact Finset.sum_nonneg fun n _ ↦ by
    have h1 := mul_nonneg (hlam m n) hε
    have h2 := mul_nonneg h1 (sq_nonneg (f m))
    exact mul_nonneg (mul_nonneg h2 (hc m)) (hL m)

/-- HAP CPU cycle frequency capacity constraint: `∑ m, ∑ n, λ_m^n f_m ≤ F_{max}^h`. -/
def IsHapFreqFeasible (lam : Fin M → Fin N → ℝ) (f : Fin M → ℝ) (F_max_h : ℝ) : Prop :=
  ∑ m : Fin M, ∑ n : Fin N, lam m n * f m ≤ F_max_h

/-- Definitional unfolding of `IsHapFreqFeasible`. -/
theorem isHapFreqFeasible_def (lam : Fin M → Fin N → ℝ) (f : Fin M → ℝ) (F_max_h : ℝ) :
    IsHapFreqFeasible lam f F_max_h ↔ ∑ m : Fin M, ∑ n : Fin N, lam m n * f m ≤ F_max_h :=
  Iff.rfl

@[simp, grind =]
theorem isHapFreqFeasible_iff {lam : Fin M → Fin N → ℝ} {f : Fin M → ℝ} {F_max_h : ℝ} :
    IsHapFreqFeasible lam f F_max_h ↔ ∑ m : Fin M, ∑ n : Fin N, lam m n * f m ≤ F_max_h :=
  Iff.rfl

/-- Total delay for computing task `m` as decomposed into G2U uplink delay, UAV computation delay,
U2H relay delay, and HAP computation delay:
`t_m^{total} = t_m^u + ∑ n, (δ_m^n - λ_m^n) t_m^{cu} + ∑ n, λ_m^n t_{m,n}^h + ∑ n, λ_m^n t_m^{ch}`.
-/
noncomputable def totalTaskDelay (B_u p_u n_0 : ℝ) (gBar_u : Fin M → ℝ)
    (δ lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ) (c L f : Fin M → ℝ)
    (m : Fin M) (Δ_m : ℝ) : ℝ :=
  g2uDelay (L m) (g2uRate B_u p_u n_0 (gBar_u m + Δ_m)) +
    ∑ n : Fin N, (δ m n - lam m n) * compDelay c L f m +
    ∑ n : Fin N, lam m n * u2hDelay lam L r_h m n +
    ∑ n : Fin N, lam m n * compDelay c L f m

/-- Definitional unfolding of `totalTaskDelay`. -/
theorem totalTaskDelay_def (B_u p_u n_0 : ℝ) (gBar_u : Fin M → ℝ)
    (δ lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ) (c L f : Fin M → ℝ)
    (m : Fin M) (Δ_m : ℝ) :
    totalTaskDelay B_u p_u n_0 gBar_u δ lam r_h c L f m Δ_m =
      g2uDelay (L m) (g2uRate B_u p_u n_0 (gBar_u m + Δ_m)) +
        ∑ n : Fin N, (δ m n - lam m n) * compDelay c L f m +
        ∑ n : Fin N, lam m n * u2hDelay lam L r_h m n +
        ∑ n : Fin N, lam m n * compDelay c L f m := by rw [totalTaskDelay]

/-- Simplified expression for the total latency of task `m`:
`L_m / (B_u \log_2(1 + p_u(\bar{g}_m^u + \Delta_m)/(n_0 B_u))) + ∑ n, λ_m^n L_m / r_n^h +
c_m L_m / f_m`. -/
noncomputable def simplifiedTaskDelay (B_u p_u n_0 : ℝ) (gBar_u : Fin M → ℝ)
    (lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ) (c L f : Fin M → ℝ)
    (m : Fin M) (Δ_m : ℝ) : ℝ :=
  L m / (B_u * Real.logb 2 (1 + p_u * (gBar_u m + Δ_m) / (n_0 * B_u))) +
    (∑ n : Fin N, lam m n * L m / r_h n) +
    c m * L m / f m

/-- Definitional unfolding of `simplifiedTaskDelay`. -/
theorem simplifiedTaskDelay_def (B_u p_u n_0 : ℝ) (gBar_u : Fin M → ℝ)
    (lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ) (c L f : Fin M → ℝ)
    (m : Fin M) (Δ_m : ℝ) :
    simplifiedTaskDelay B_u p_u n_0 gBar_u lam r_h c L f m Δ_m =
      L m / (B_u * Real.logb 2 (1 + p_u * (gBar_u m + Δ_m) / (n_0 * B_u))) +
        (∑ n : Fin N, lam m n * L m / r_h n) +
        c m * L m / f m := by rw [simplifiedTaskDelay]

/-- Algebraic equivalence between the four-sum latency decomposition `totalTaskDelay` and the
three-term formula `simplifiedTaskDelay` whenever `δ` satisfies `IsSingleUavAssigned δ` and `lam`
is a binary matrix. -/
theorem totalTaskDelay_eq_simplifiedTaskDelay (B_u p_u n_0 : ℝ) (gBar_u : Fin M → ℝ)
    {δ lam : Fin M → Fin N → ℝ} (hsum : IsSingleUavAssigned δ) (hlam : IsBinaryMatrix lam)
    (r_h : Fin N → ℝ) (c L f : Fin M → ℝ) (m : Fin M) (Δ_m : ℝ) :
    totalTaskDelay B_u p_u n_0 gBar_u δ lam r_h c L f m Δ_m =
      simplifiedTaskDelay B_u p_u n_0 gBar_u lam r_h c L f m Δ_m := by
  rw [totalTaskDelay_def, simplifiedTaskDelay_def, g2uDelay_def, g2uRate_def, compDelay_def]
  have hcomp : (∑ n : Fin N, (δ m n - lam m n) * (c m * L m / f m)) +
      (∑ n : Fin N, lam m n * (c m * L m / f m)) = c m * L m / f m := by
    rw [← Finset.sum_add_distrib]
    have h1 : (∑ n : Fin N, ((δ m n - lam m n) * (c m * L m / f m) +
        lam m n * (c m * L m / f m))) = (∑ n : Fin N, δ m n) * (c m * L m / f m) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [h1, isSingleUavAssigned_iff.mp hsum m, one_mul]
  have hu2h : (∑ n : Fin N, lam m n * u2hDelay lam L r_h m n) =
      ∑ n : Fin N, lam m n * L m / r_h n := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [u2hDelay_def]
    calc
      lam m n * (lam m n * L m / r_h n) = (lam m n * lam m n) * L m / r_h n := by ring
      _ = lam m n * L m / r_h n := by rw [hlam.mul_self m n]
  linarith

/-- Total remaining energy consumption of UAV `n` in the literal sum form
`E_n^{total} = ∑ m, E_{m,n}^h + ∑ m, E_m^{cu}`. -/
noncomputable def uavTotalEnergy (p_h : ℝ) (δ lam : Fin M → Fin N → ℝ) (ε_uav : Fin N → ℝ)
    (r_h : Fin N → ℝ) (c L f : Fin M → ℝ) (n : Fin N) : ℝ :=
  (∑ m : Fin M, u2hEnergy p_h lam L r_h m n) +
    ∑ m : Fin M, uavTaskCompEnergy δ lam ε_uav c L f m

/-- Definitional unfolding of `uavTotalEnergy`. -/
theorem uavTotalEnergy_def (p_h : ℝ) (δ lam : Fin M → Fin N → ℝ) (ε_uav : Fin N → ℝ)
    (r_h : Fin N → ℝ) (c L f : Fin M → ℝ) (n : Fin N) :
    uavTotalEnergy p_h δ lam ε_uav r_h c L f n =
      (∑ m : Fin M, u2hEnergy p_h lam L r_h m n) +
        ∑ m : Fin M, uavTaskCompEnergy δ lam ε_uav c L f m := by rw [uavTotalEnergy]

/-- Summing the literal expression `uavTotalEnergy` across all `N` UAVs overcounts total UAV
computation energy by a factor of `N`. -/
theorem sum_uavTotalEnergy_eq (p_h : ℝ) (δ lam : Fin M → Fin N → ℝ) (ε_uav : Fin N → ℝ)
    (r_h : Fin N → ℝ) (c L f : Fin M → ℝ) :
    (∑ n : Fin N, uavTotalEnergy p_h δ lam ε_uav r_h c L f n) =
      (∑ n : Fin N, ∑ m : Fin M, u2hEnergy p_h lam L r_h m n) +
        (N : ℝ) * ∑ m : Fin M, uavTaskCompEnergy δ lam ε_uav c L f m := by
  simp only [uavTotalEnergy_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Per-UAV projected total energy consumption `∑ m, E_{m,n}^h + ∑ m, (δ_m^n - λ_m^n) E_m^{cu}`
matching the UAV energy constraint violation `h_{n,2}(\bm{\lambda})`. -/
noncomputable def uavProjectedEnergy (p_h : ℝ) (δ lam : Fin M → Fin N → ℝ) (ε_uav : Fin N → ℝ)
    (r_h : Fin N → ℝ) (c L f : Fin M → ℝ) (n : Fin N) : ℝ :=
  (∑ m : Fin M, u2hEnergy p_h lam L r_h m n) +
    ∑ m : Fin M, (δ m n - lam m n) * uavTaskCompEnergy δ lam ε_uav c L f m

/-- Definitional unfolding of `uavProjectedEnergy`. -/
theorem uavProjectedEnergy_def (p_h : ℝ) (δ lam : Fin M → Fin N → ℝ) (ε_uav : Fin N → ℝ)
    (r_h : Fin N → ℝ) (c L f : Fin M → ℝ) (n : Fin N) :
    uavProjectedEnergy p_h δ lam ε_uav r_h c L f n =
      (∑ m : Fin M, u2hEnergy p_h lam L r_h m n) +
        ∑ m : Fin M, (δ m n - lam m n) * uavTaskCompEnergy δ lam ε_uav c L f m := by
  rw [uavProjectedEnergy]

/-- Nonnegativity of `uavProjectedEnergy` under flow conservation and nonnegative parameters. -/
theorem uavProjectedEnergy_nonneg {p_h : ℝ} (hp : 0 ≤ p_h) {δ lam : Fin M → Fin N → ℝ}
    (hflow : IsFlowConserved δ lam) (hlam : ∀ m n, 0 ≤ lam m n)
    {ε_uav : Fin N → ℝ} (hε : ∀ n, 0 ≤ ε_uav n) {r_h : Fin N → ℝ} (hrh : ∀ n, 0 ≤ r_h n)
    {c L : Fin M → ℝ} (hc : ∀ m, 0 ≤ c m) (hL : ∀ m, 0 ≤ L m) (f : Fin M → ℝ) (n : Fin N) :
    0 ≤ uavProjectedEnergy p_h δ lam ε_uav r_h c L f n := by
  rw [uavProjectedEnergy_def]
  exact add_nonneg
    (Finset.sum_nonneg fun m _ ↦ u2hEnergy_nonneg hp hlam hL hrh m n)
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (sub_nonneg.mpr (isFlowConserved_iff.mp hflow m n))
      (uavTaskCompEnergy_nonneg hflow hε hc hL f m))

/-- Exact UAV energy conservation: under single-UAV assignment `IsSingleUavAssigned δ`, summing
the projected UAV energy `uavProjectedEnergy` over `n : Fin N` equals the exact sum of all U2H
relay energies plus the sum of local UAV computation energies `∑ m, E_m^{cu}` (counting each local
task once). -/
theorem sum_uavProjectedEnergy_eq (p_h : ℝ) {δ lam : Fin M → Fin N → ℝ}
    (hδ : IsBinaryMatrix δ) (hlam : IsBinaryMatrix lam) (hsum : IsSingleUavAssigned δ)
    (hflow : IsFlowConserved δ lam) (ε_uav : Fin N → ℝ) (r_h : Fin N → ℝ)
    (c L f : Fin M → ℝ) :
    (∑ n : Fin N, uavProjectedEnergy p_h δ lam ε_uav r_h c L f n) =
      (∑ n : Fin N, ∑ m : Fin M, u2hEnergy p_h lam L r_h m n) +
        ∑ m : Fin M, uavTaskCompEnergy δ lam ε_uav c L f m := by
  simp only [uavProjectedEnergy_def, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  calc
    (∑ n : Fin N, (δ m n - lam m n) * uavTaskCompEnergy δ lam ε_uav c L f m)
        = ∑ n : Fin N, (δ m n - lam m n) * ε_uav n * c m * L m * f m ^ 2 :=
          Finset.sum_congr rfl fun n _ ↦
            mul_uavTaskCompEnergy_eq hδ hlam hsum hflow ε_uav c L f m n
    _ = uavTaskCompEnergy δ lam ε_uav c L f m := (uavTaskCompEnergy_def ..).symm

/-- Multi-UAV discrepancy counterexample (`M = 2, N = 2`): under binary `δ, lam`, single-UAV
assignment, flow conservation, and strictly positive physical parameters, `uavTotalEnergy`
disagrees with `uavProjectedEnergy` on UAV `1` (charging UAV `1` for Task `0`'s local computation on
UAV `0`) and strictly overcounts the total UAV energy sum. -/
theorem exists_uavTotalEnergy_ne_uavProjectedEnergy :
    ∃ (p_h : ℝ) (δ lam : Fin 2 → Fin 2 → ℝ) (ε_uav r_h : Fin 2 → ℝ) (c L f : Fin 2 → ℝ),
      0 < p_h ∧ IsBinaryMatrix δ ∧ IsBinaryMatrix lam ∧ IsSingleUavAssigned δ ∧
      IsFlowConserved δ lam ∧ (∀ n, 0 < ε_uav n) ∧ (∀ n, 0 < r_h n) ∧
      (∀ m, 0 < c m) ∧ (∀ m, 0 < L m) ∧ (∀ m, 0 < f m) ∧
      uavTotalEnergy p_h δ lam ε_uav r_h c L f 1 ≠
        uavProjectedEnergy p_h δ lam ε_uav r_h c L f 1 ∧
      (∑ n : Fin 2, uavProjectedEnergy p_h δ lam ε_uav r_h c L f n) <
        ∑ n : Fin 2, uavTotalEnergy p_h δ lam ε_uav r_h c L f n := by
  let δ : Fin 2 → Fin 2 → ℝ := fun m n ↦ if m = n then 1 else 0
  let lam : Fin 2 → Fin 2 → ℝ := fun m n ↦ if m = 1 ∧ n = 1 then 1 else 0
  refine ⟨1, δ, lam, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1,
    one_pos, ?_, ?_, ?_, ?_, fun _ ↦ one_pos, fun _ ↦ one_pos,
    fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos, ?_, ?_⟩
  · rw [isBinaryMatrix_iff]; intro m n; fin_cases m <;> fin_cases n <;> simp [δ]
  · rw [isBinaryMatrix_iff]; intro m n; fin_cases m <;> fin_cases n <;> simp [lam]
  · rw [isSingleUavAssigned_iff]; intro m
    fin_cases m <;> simp [δ]
  · rw [isFlowConserved_iff]; intro m n; fin_cases m <;> fin_cases n <;> simp [δ, lam]
  · simp only [uavTotalEnergy_def, uavProjectedEnergy_def, u2hEnergy_def, u2hDelay_def,
      uavTaskCompEnergy_def, Fin.sum_univ_two, δ, lam]
    norm_num
  · simp only [uavTotalEnergy_def, uavProjectedEnergy_def, u2hEnergy_def, u2hDelay_def,
      uavTaskCompEnergy_def, Fin.sum_univ_two, δ, lam]
    norm_num

/-- Total remaining energy consumption of the HAP: `E_h^{total} = ∑ m, E_m^{ch}`. -/
noncomputable def hapTotalEnergy (lam : Fin M → Fin N → ℝ) (ε_h : ℝ)
    (c L f : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, hapTaskCompEnergy lam ε_h c L f m

/-- Definitional unfolding of `hapTotalEnergy`. -/
theorem hapTotalEnergy_def (lam : Fin M → Fin N → ℝ) (ε_h : ℝ) (c L f : Fin M → ℝ) :
    hapTotalEnergy lam ε_h c L f = ∑ m : Fin M, hapTaskCompEnergy lam ε_h c L f m := by
  rw [hapTotalEnergy]

/-- Nonnegativity of `hapTotalEnergy` under nonnegative `lam` and nonnegative parameters. -/
theorem hapTotalEnergy_nonneg {lam : Fin M → Fin N → ℝ} (hlam : ∀ m n, 0 ≤ lam m n)
    {ε_h : ℝ} (hε : 0 ≤ ε_h) {c L : Fin M → ℝ} (hc : ∀ m, 0 ≤ c m) (hL : ∀ m, 0 ≤ L m)
    (f : Fin M → ℝ) : 0 ≤ hapTotalEnergy lam ε_h c L f := by
  rw [hapTotalEnergy_def]
  exact Finset.sum_nonneg fun m _ ↦ hapTaskCompEnergy_nonneg hlam hε hc hL f m

/-- Total aerial MEC platform energy consumption `∑ n, E_n^{total} + E_h^{total}` (with per-UAV
projected energy `uavProjectedEnergy`). -/
noncomputable def totalSystemEnergy (p_h : ℝ) (δ lam : Fin M → Fin N → ℝ) (ε_uav : Fin N → ℝ)
    (ε_h : ℝ) (r_h : Fin N → ℝ) (c L f : Fin M → ℝ) : ℝ :=
  (∑ n : Fin N, uavProjectedEnergy p_h δ lam ε_uav r_h c L f n) +
    hapTotalEnergy lam ε_h c L f

/-- Definitional unfolding of `totalSystemEnergy`. -/
theorem totalSystemEnergy_def (p_h : ℝ) (δ lam : Fin M → Fin N → ℝ) (ε_uav : Fin N → ℝ)
    (ε_h : ℝ) (r_h : Fin N → ℝ) (c L f : Fin M → ℝ) :
    totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f =
      (∑ n : Fin N, uavProjectedEnergy p_h δ lam ε_uav r_h c L f n) +
        hapTotalEnergy lam ε_h c L f := by rw [totalSystemEnergy]

/-- Nonnegativity of `totalSystemEnergy` under flow conservation and nonnegative parameters. -/
theorem totalSystemEnergy_nonneg {p_h : ℝ} (hp : 0 ≤ p_h) {δ lam : Fin M → Fin N → ℝ}
    (hflow : IsFlowConserved δ lam) (hlam : ∀ m n, 0 ≤ lam m n)
    {ε_uav : Fin N → ℝ} (hε_uav : ∀ n, 0 ≤ ε_uav n) {ε_h : ℝ} (hε_h : 0 ≤ ε_h)
    {r_h : Fin N → ℝ} (hrh : ∀ n, 0 ≤ r_h n) {c L : Fin M → ℝ}
    (hc : ∀ m, 0 ≤ c m) (hL : ∀ m, 0 ≤ L m) (f : Fin M → ℝ) :
    0 ≤ totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f := by
  rw [totalSystemEnergy_def]
  exact add_nonneg
    (Finset.sum_nonneg fun n _ ↦
      uavProjectedEnergy_nonneg hp hflow hlam hε_uav hrh hc hL f n)
    (hapTotalEnergy_nonneg hlam hε_h hc hL f)

/-- UAV horizontal deployment range constraint:
`X^{min} ≤ x_n ≤ X^{max}` and `Y^{min} ≤ y_n ≤ Y^{max}` for all `n : Fin N`. -/
def IsUavInDeployBox (v : Fin N → EuclideanSpace ℝ (Fin 2))
    (X_min X_max Y_min Y_max : ℝ) : Prop :=
  ∀ n : Fin N, X_min ≤ v n 0 ∧ v n 0 ≤ X_max ∧ Y_min ≤ v n 1 ∧ v n 1 ≤ Y_max

/-- Definitional unfolding of `IsUavInDeployBox`. -/
theorem isUavInDeployBox_def (v : Fin N → EuclideanSpace ℝ (Fin 2))
    (X_min X_max Y_min Y_max : ℝ) :
    IsUavInDeployBox v X_min X_max Y_min Y_max ↔
      ∀ n : Fin N, X_min ≤ v n 0 ∧ v n 0 ≤ X_max ∧ Y_min ≤ v n 1 ∧ v n 1 ≤ Y_max := Iff.rfl

@[simp, grind =]
theorem isUavInDeployBox_iff {v : Fin N → EuclideanSpace ℝ (Fin 2)}
    {X_min X_max Y_min Y_max : ℝ} :
    IsUavInDeployBox v X_min X_max Y_min Y_max ↔
      ∀ n : Fin N, X_min ≤ v n 0 ∧ v n 0 ≤ X_max ∧ Y_min ≤ v n 1 ∧ v n 1 ≤ Y_max := Iff.rfl

/-- Physical-validity-guarded delay satisfaction event for task `m` at CSI error `Δ_m`: requires
positive log argument, positive G2U rate, positive active U2H relay rates, positive CPU frequency,
and total task delay at most `T_max m` (blocking totalized division-by-zero and negative-log
artifacts). -/
def IsTaskDelayEvent (B_u p_u n_0 : ℝ) (gBar_u : Fin M → ℝ)
    (δ lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ) (c L f T_max : Fin M → ℝ)
    (m : Fin M) (Δ_m : ℝ) : Prop :=
  0 < 1 + p_u * (gBar_u m + Δ_m) / (n_0 * B_u) ∧
  0 < g2uRate B_u p_u n_0 (gBar_u m + Δ_m) ∧
  (∀ n, lam m n ≠ 0 → 0 < r_h n) ∧
  0 < f m ∧
  totalTaskDelay B_u p_u n_0 gBar_u δ lam r_h c L f m Δ_m ≤ T_max m

/-- Definitional unfolding of `IsTaskDelayEvent`. -/
theorem isTaskDelayEvent_def (B_u p_u n_0 : ℝ) (gBar_u : Fin M → ℝ)
    (δ lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ) (c L f T_max : Fin M → ℝ)
    (m : Fin M) (Δ_m : ℝ) :
    IsTaskDelayEvent B_u p_u n_0 gBar_u δ lam r_h c L f T_max m Δ_m ↔
      0 < 1 + p_u * (gBar_u m + Δ_m) / (n_0 * B_u) ∧
      0 < g2uRate B_u p_u n_0 (gBar_u m + Δ_m) ∧
      (∀ n, lam m n ≠ 0 → 0 < r_h n) ∧
      0 < f m ∧
      totalTaskDelay B_u p_u n_0 gBar_u δ lam r_h c L f m Δ_m ≤ T_max m := Iff.rfl

@[simp, grind =]
theorem isTaskDelayEvent_iff {B_u p_u n_0 : ℝ} {gBar_u : Fin M → ℝ}
    {δ lam : Fin M → Fin N → ℝ} {r_h : Fin N → ℝ} {c L f T_max : Fin M → ℝ}
    {m : Fin M} {Δ_m : ℝ} :
    IsTaskDelayEvent B_u p_u n_0 gBar_u δ lam r_h c L f T_max m Δ_m ↔
      0 < 1 + p_u * (gBar_u m + Δ_m) / (n_0 * B_u) ∧
      0 < g2uRate B_u p_u n_0 (gBar_u m + Δ_m) ∧
      (∀ n, lam m n ≠ 0 → 0 < r_h n) ∧
      0 < f m ∧
      totalTaskDelay B_u p_u n_0 gBar_u δ lam r_h c L f m Δ_m ≤ T_max m := Iff.rfl

/-- Under positive communication parameters `B_u, p_u, n_0 > 0`, `IsTaskDelayEvent` implies
strictly positive actual G2U channel gain `0 < gBar_u m + Δ_m`. -/
theorem gBar_add_pos_of_isTaskDelayEvent {B_u p_u n_0 : ℝ}
    (hB : 0 < B_u) (hp : 0 < p_u) (hn0 : 0 < n_0) {gBar_u : Fin M → ℝ}
    {δ lam : Fin M → Fin N → ℝ} {r_h : Fin N → ℝ} {c L f T_max : Fin M → ℝ}
    {m : Fin M} {Δ_m : ℝ} (h : IsTaskDelayEvent B_u p_u n_0 gBar_u δ lam r_h c L f T_max m Δ_m) :
    0 < gBar_u m + Δ_m := by
  rcases h with ⟨harg, hrate, _⟩
  rw [g2uRate_def] at hrate
  have hlogb : 0 < Real.logb 2 (1 + p_u * (gBar_u m + Δ_m) / (n_0 * B_u)) :=
    (mul_pos_iff_of_pos_left hB).mp hrate
  have hlog : 0 < Real.log (1 + p_u * (gBar_u m + Δ_m) / (n_0 * B_u)) := by
    rw [Real.logb] at hlogb
    exact (div_pos_iff_of_pos_right (Real.log_pos one_lt_two)).mp hlogb
  have hgt1 : 1 < 1 + p_u * (gBar_u m + Δ_m) / (n_0 * B_u) :=
    (Real.log_pos_iff harg.le).mp hlog
  have hdiv : 0 < p_u * (gBar_u m + Δ_m) / (n_0 * B_u) := by linarith
  have hmul : 0 < p_u * (gBar_u m + Δ_m) := (div_pos_iff_of_pos_right (mul_pos hn0 hB)).mp hdiv
  exact (mul_pos_iff_of_pos_left hp).mp hmul

/-- Chance constraint for task `m` under probability distribution `P`:
`\mathbf{Pr}_P\{t_m^{total}(\Delta_m) ≤ T_m^{max}\} ≥ \alpha_m`, evaluated on the physical
validity domain `IsTaskDelayEvent`. -/
def IsTaskChanceFeasible (P : Measure ℝ) (B_u p_u n_0 : ℝ) (gBar_u : Fin M → ℝ)
    (δ lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ) (c L f T_max α : Fin M → ℝ)
    (m : Fin M) : Prop :=
  α m ≤ P.real {Δ_m : ℝ | IsTaskDelayEvent B_u p_u n_0 gBar_u δ lam r_h c L f T_max m Δ_m}

/-- Definitional unfolding of `IsTaskChanceFeasible`. -/
theorem isTaskChanceFeasible_def (P : Measure ℝ) (B_u p_u n_0 : ℝ) (gBar_u : Fin M → ℝ)
    (δ lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ) (c L f T_max α : Fin M → ℝ)
    (m : Fin M) :
    IsTaskChanceFeasible P B_u p_u n_0 gBar_u δ lam r_h c L f T_max α m ↔
      α m ≤ P.real {Δ_m : ℝ | IsTaskDelayEvent B_u p_u n_0 gBar_u δ lam r_h c L f T_max m Δ_m} :=
  Iff.rfl

@[simp, grind =]
theorem isTaskChanceFeasible_iff {P : Measure ℝ} {B_u p_u n_0 : ℝ} {gBar_u : Fin M → ℝ}
    {δ lam : Fin M → Fin N → ℝ} {r_h : Fin N → ℝ} {c L f T_max α : Fin M → ℝ}
    {m : Fin M} :
    IsTaskChanceFeasible P B_u p_u n_0 gBar_u δ lam r_h c L f T_max α m ↔
      α m ≤ P.real {Δ_m : ℝ | IsTaskDelayEvent B_u p_u n_0 gBar_u δ lam r_h c L f T_max m Δ_m} :=
  Iff.rfl

/-- Guard against `f_m = 0` division totalization: whenever `0 < \alpha_m` and `f_m ≤ 0`,
`IsTaskChanceFeasible` cannot hold. -/
theorem not_isTaskChanceFeasible_of_freq_nonpos (P : Measure ℝ) (B_u p_u n_0 : ℝ)
    (gBar_u : Fin M → ℝ) (δ lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ)
    (c L f T_max α : Fin M → ℝ) (m : Fin M) (hα : 0 < α m) (hf : f m ≤ 0) :
    ¬ IsTaskChanceFeasible P B_u p_u n_0 gBar_u δ lam r_h c L f T_max α m := by
  intro hfeas
  rw [isTaskChanceFeasible_iff] at hfeas
  have hempty :
      {Δ_m : ℝ | IsTaskDelayEvent B_u p_u n_0 gBar_u δ lam r_h c L f T_max m Δ_m} = ∅ := by
    ext Δ_m
    simp only [Set.mem_ofPred_eq, isTaskDelayEvent_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro _ _ _ hfpos _
    linarith
  rw [hempty, measureReal_empty] at hfeas
  linarith

/-- Complete constraint feasibility predicate for the original problem **P0** over UAV positions
`v`, GU-UAV connections `δ`, offloading decisions `lam`, and CPU frequencies `f`. -/
def IsP0Feasible (P : Fin M → Measure ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin 2)) (z : Fin N → ℝ) (ϖ_h : EuclideanSpace ℝ (Fin 3))
    (g0_u B_u p_u n_0 B_h p_h v_c f_c L_l k_B T_0 ε_h F_max_h E_max_h H : ℝ)
    (g_nh ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max α : Fin M → ℝ) (X_min X_max Y_min Y_max : ℝ)
    (v : Fin N → EuclideanSpace ℝ (Fin 2))
    (δ lam : Fin M → Fin N → ℝ) (f : Fin M → ℝ) : Prop :=
  let gBar_u := idealG2UGain w v z δ g0_u
  let r_h := fun n ↦ u2hRate B_h p_h (g_nh n) (freeSpaceLoss v_c f_c (uavHapDist v z ϖ_h n))
    L_l k_B T_0
  (∀ m, IsTaskChanceFeasible (P m) B_u p_u n_0 gBar_u δ lam r_h c L f T_max α m) ∧
  IsFlowConserved δ lam ∧
  (∀ n, uavProjectedEnergy p_h δ lam ε_uav r_h c L f n ≤ E_max_uav n) ∧
  hapTotalEnergy lam ε_h c L f ≤ E_max_h ∧
  IsUavInDeployBox v X_min X_max Y_min Y_max ∧
  IsBinaryMatrix δ ∧
  IsBinaryMatrix lam ∧
  (∀ m, 0 ≤ f m) ∧
  IsSingleUavAssigned δ ∧
  IsHapCapacityFeasible lam H ∧
  IsUavFreqFeasible δ lam f F_max_uav ∧
  IsHapFreqFeasible lam f F_max_h

/-- Definitional unfolding of `IsP0Feasible`. -/
theorem isP0Feasible_def (P : Fin M → Measure ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin 2)) (z : Fin N → ℝ) (ϖ_h : EuclideanSpace ℝ (Fin 3))
    (g0_u B_u p_u n_0 B_h p_h v_c f_c L_l k_B T_0 ε_h F_max_h E_max_h H : ℝ)
    (g_nh ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max α : Fin M → ℝ) (X_min X_max Y_min Y_max : ℝ)
    (v : Fin N → EuclideanSpace ℝ (Fin 2))
    (δ lam : Fin M → Fin N → ℝ) (f : Fin M → ℝ) :
    IsP0Feasible P w z ϖ_h g0_u B_u p_u n_0 B_h p_h v_c f_c L_l k_B T_0 ε_h F_max_h E_max_h H
        g_nh ε_uav F_max_uav E_max_uav c L T_max α X_min X_max Y_min Y_max v δ lam f ↔
      let gBar_u := idealG2UGain w v z δ g0_u
      let r_h := fun n ↦ u2hRate B_h p_h (g_nh n) (freeSpaceLoss v_c f_c (uavHapDist v z ϖ_h n))
        L_l k_B T_0
      (∀ m, IsTaskChanceFeasible (P m) B_u p_u n_0 gBar_u δ lam r_h c L f T_max α m) ∧
      IsFlowConserved δ lam ∧
      (∀ n, uavProjectedEnergy p_h δ lam ε_uav r_h c L f n ≤ E_max_uav n) ∧
      hapTotalEnergy lam ε_h c L f ≤ E_max_h ∧
      IsUavInDeployBox v X_min X_max Y_min Y_max ∧
      IsBinaryMatrix δ ∧
      IsBinaryMatrix lam ∧
      (∀ m, 0 ≤ f m) ∧
      IsSingleUavAssigned δ ∧
      IsHapCapacityFeasible lam H ∧
      IsUavFreqFeasible δ lam f F_max_uav ∧
      IsHapFreqFeasible lam f F_max_h := Iff.rfl

end ComputationAndP0

end Papers.arxiv_2506_01972
