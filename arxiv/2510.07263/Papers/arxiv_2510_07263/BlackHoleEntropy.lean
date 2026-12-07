module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Sauvik Sen,
   "Painlevé-Gullstrand coordinates for Kiselev black holes", arXiv:2510.07263,
   https://arxiv.org/abs/2510.07263. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Bijan Bagchi and Sauvik Sen, "Painlevé-Gullstrand coordinates for Kiselev black holes",
arXiv:2510.07263v2, https://arxiv.org/abs/2510.07263
(J. Theor. Exp. Appl. Phys. 2(3), 01-14, 2026).
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, theorems, and proofs translated and formalized in Lean 4;
no endorsement by or affiliation with the original authors or copyright holders is implied.
See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2510_07263.KiselevDust
public import Papers.arxiv_2510_07263.KiselevRadiation

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Black Hole Entropy of Charged Kiselev Black Holes (`arXiv:2510.07263v2`)

Formalization of the Bekenstein–Hawking horizon entropy thermodynamics in Section 3 and Section 4
of Bijan Bagchi and Sauvik Sen, *"Painlevé-Gullstrand coordinates for Kiselev black holes"*
(`arXiv:2510.07263v2`, https://arxiv.org/abs/2510.07263), covering both the radiation-dominated
($\omega = 1/3$) and dust-dominated ($\omega = 0$) charged Kiselev black hole spacetimes:

## Main declarations

- **Horizon area, Bekenstein–Hawking entropy, closed forms, and reductions**:
  - `horizonArea`, `horizonArea_def`, `bekensteinHawkingEntropy`, `bekensteinHawkingEntropy_def`,
    `bekensteinHawkingEntropy_eq`: spherical event-horizon area $A = 4\pi r_+^2$ and
    Bekenstein–Hawking entropy $S = A / 4 = \pi r_+^2$.
  - `kiselevRadEntropy`, `kiselevRadEntropy_def`, `kiselevDustEntropy`, `kiselevDustEntropy_def`,
    `kiselevRadEntropy_eq_bekensteinHawkingEntropy`,
    `kiselevDustEntropy_eq_bekensteinHawkingEntropy`,
    `kiselevRadEntropy_eq_horizonArea_div_four`, `kiselevDustEntropy_eq_horizonArea_div_four`:
    $\alpha$-corrected closed-form radiation and dust entropies and their exact agreement with
    `bekensteinHawkingEntropy` at `kiselevRadOuterHorizon` and `kiselevDustOuterHorizon`.
  - `kiselevRadEntropy_zero_alpha`, `kiselevDustEntropy_zero_alpha`,
    `kiselevDustEntropy_zero_alpha_eq_rad`, `kiselevRadEntropy_schwarzschild`,
    `kiselevDustEntropy_schwarzschild`: Reissner–Nordström ($\alpha = 0$) coincidence and
    Schwarzschild $4\pi M^2$ reductions.
  - `continuous_kiselevRadEntropy_mass`, `continuous_kiselevRadEntropy_charge`,
    `continuous_kiselevDustEntropy_mass`, `continuous_kiselevDustEntropy_charge`: continuous
    variation of radiation and dust entropies with respect to mass $M$ and charge $Q$.
- **Limiting behavior as $Q \to \sqrt{\alpha}$ and normalization discrepancy check**:
  - `kiselevRadEntropy_of_sq_eq_alpha`, `kiselevRadEntropy_sqrt_alpha`,
    `tendsto_kiselevRadEntropy_sqrt_alpha`: $\alpha$-independent limit
    $S^{\mathrm{rad}} \to 4\pi M^2$ as $Q \to \sqrt{\alpha}$ for $M \ge 0$, $\alpha \ge 0$.
  - `erratum_rad_entropy_sqrt_alpha_ne_sq`, `erratum_tendsto_rad_entropy_sqrt_alpha_not_sq`,
    `erratum_rad_entropy_sqrt_alpha_benchmark`: verification that for $M > 0$ and $\alpha \ge 0$,
    $S^{\mathrm{rad}}(M, \sqrt{\alpha}, \alpha) = 4\pi M^2 \neq M^2$ (the prose phrasing
    *"approaches the square of the mass value"* omits the prefactor $4\pi$).
  - `kiselevDustEntropy_sqrt_alpha`, `tendsto_kiselevDustEntropy_sqrt_alpha`,
    `strictMonoOn_kiselevDustEntropy_sqrt_alpha`,
    `four_pi_mul_sq_lt_kiselevDustEntropy_sqrt_alpha`,
    `kiselevRadEntropy_lt_kiselevDustEntropy_sqrt_alpha`: genuine $\alpha$-dependence and strict
    monotonicity of $S^{\mathrm{dust}}(M, \sqrt{\alpha}, \alpha)$ on $[0, \infty)$ for $M \ge 1$.
- **Monotonicity in $M$, $\alpha$, and $|Q|$, uncharged peak, residual bounds, and benchmarks**:
  - `kiselevRadEntropy_strictMono_mass`, `strictMonoOn_kiselevRadEntropy_mass`,
    `tendsto_kiselevRadEntropy_mass_atTop`, `kiselevDustEntropy_strictMono_mass`,
    `strictMonoOn_kiselevDustEntropy_mass`, `tendsto_kiselevDustEntropy_mass_atTop`: strict
    monotonic increase and unbounded growth of entropy with respect to mass $M$.
  - `kiselevRadEntropy_strictMono_alpha`, `kiselevDustEntropy_strictMono_alpha`: strict monotonic
    increase of entropy with respect to the quintessence parameter $\alpha$.
  - `kiselevRadEntropy_strictAnti_abs_charge`, `kiselevRadEntropy_lt_zero_charge`,
    `kiselevRadEntropy_le_zero_charge`, `kiselevDustEntropy_strictAnti_abs_charge`,
    `kiselevDustEntropy_zero_charge`, `kiselevDustEntropy_lt_zero_charge`,
    `kiselevDustEntropy_le_zero_charge`: strict decrease with $|Q|$ and global maximum at $Q = 0$.
  - `pi_mul_sq_le_kiselevRadEntropy`, `kiselevRadEntropy_eq_pi_mul_sq_iff`,
    `pi_mul_sub_le_kiselevRadEntropy`, `kiselevRadEntropy_eq_pi_mul_sub_iff`,
    `pi_div_four_mul_sq_le_kiselevDustEntropy`, `kiselevDustEntropy_eq_pi_div_four_mul_sq_iff`,
    `pi_mul_sq_le_kiselevDustEntropy`, `kiselevDustEntropy_eq_pi_mul_sq_iff`: extremal residual
    lower bounds and vanishing-discriminant equality characterizations.
  - Benchmark evaluations at $M = 1$, $Q = 3/4$, $\alpha \in \{0, 1/2\}$.

All declarations live strictly inside `namespace Papers.«arxiv-2510.07263»` under standard Lean
axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_07263

/-! ### 1. Horizon Area, Bekenstein–Hawking Entropy, Closed Forms, and Reductions -/

/-- Spherical event-horizon area `A = 4π r₊²` associated with outer horizon radius `rPlus`. -/
def horizonArea (rPlus : ℝ) : ℝ :=
  4 * Real.pi * rPlus ^ 2

/-- Definitional unfolding of `horizonArea`. -/
theorem horizonArea_def (rPlus : ℝ) :
    horizonArea rPlus = 4 * Real.pi * rPlus ^ 2 := rfl

/-- Nonnegativity of `horizonArea`. -/
theorem horizonArea_nonneg (rPlus : ℝ) : 0 ≤ horizonArea rPlus := by
  rw [horizonArea_def]
  positivity

/-- Strict positivity of `horizonArea` away from `rPlus = 0`. -/
theorem horizonArea_pos {rPlus : ℝ} (hr : rPlus ≠ 0) : 0 < horizonArea rPlus := by
  rw [horizonArea_def]
  positivity

/-- Bekenstein–Hawking black hole entropy `S = A / 4` associated with outer horizon radius
`rPlus`. -/
def bekensteinHawkingEntropy (rPlus : ℝ) : ℝ :=
  horizonArea rPlus / 4

/-- Definitional unfolding of `bekensteinHawkingEntropy`. -/
theorem bekensteinHawkingEntropy_def (rPlus : ℝ) :
    bekensteinHawkingEntropy rPlus = horizonArea rPlus / 4 := rfl

/-- Direct quadratic expression `S = π r₊²` for `bekensteinHawkingEntropy`. -/
@[simp, grind =]
theorem bekensteinHawkingEntropy_eq (rPlus : ℝ) :
    bekensteinHawkingEntropy rPlus = Real.pi * rPlus ^ 2 := by
  rw [bekensteinHawkingEntropy_def, horizonArea_def]
  ring

/-- Nonnegativity of `bekensteinHawkingEntropy`. -/
theorem bekensteinHawkingEntropy_nonneg (rPlus : ℝ) :
    0 ≤ bekensteinHawkingEntropy rPlus := by
  rw [bekensteinHawkingEntropy_eq]
  positivity

/-- Strict positivity of `bekensteinHawkingEntropy` away from `rPlus = 0`. -/
theorem bekensteinHawkingEntropy_pos {rPlus : ℝ} (hr : rPlus ≠ 0) :
    0 < bekensteinHawkingEntropy rPlus := by
  rw [bekensteinHawkingEntropy_eq]
  positivity

/-- Closed-form Bekenstein–Hawking entropy `S^rad = π (M + √(M² - (Q² - α)))²` of the
radiation-dominated (`ω = 1 / 3`) charged Kiselev black hole. -/
def kiselevRadEntropy (M Q α : ℝ) : ℝ :=
  Real.pi * (M + Real.sqrt (M ^ 2 - (Q ^ 2 - α))) ^ 2

/-- Definitional unfolding of `kiselevRadEntropy`. -/
theorem kiselevRadEntropy_def (M Q α : ℝ) :
    kiselevRadEntropy M Q α = Real.pi * (M + Real.sqrt (M ^ 2 - (Q ^ 2 - α))) ^ 2 := rfl

/-- Closed-form Bekenstein–Hawking entropy `S^dust = (π / 4) ((2M + α) + √((2M + α)² - 4Q²))²`
of the dust-dominated (`ω = 0`) charged Kiselev black hole. -/
def kiselevDustEntropy (M Q α : ℝ) : ℝ :=
  (Real.pi / 4) * ((2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2)) ^ 2

/-- Definitional unfolding of `kiselevDustEntropy`. -/
theorem kiselevDustEntropy_def (M Q α : ℝ) :
    kiselevDustEntropy M Q α =
      (Real.pi / 4) * ((2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2)) ^ 2 := rfl

/-- Exact agreement between `kiselevRadEntropy` and `bekensteinHawkingEntropy` evaluated at the
outer radiation horizon `kiselevRadOuterHorizon`. -/
theorem kiselevRadEntropy_eq_bekensteinHawkingEntropy (M Q α : ℝ) :
    kiselevRadEntropy M Q α = bekensteinHawkingEntropy (kiselevRadOuterHorizon M Q α) := by
  rw [kiselevRadEntropy_def, bekensteinHawkingEntropy_eq, kiselevRadOuterHorizon_def]

/-- Exact agreement between `kiselevDustEntropy` and `bekensteinHawkingEntropy` evaluated at the
outer dust horizon `kiselevDustOuterHorizon`. -/
theorem kiselevDustEntropy_eq_bekensteinHawkingEntropy (M Q α : ℝ) :
    kiselevDustEntropy M Q α = bekensteinHawkingEntropy (kiselevDustOuterHorizon M Q α) := by
  rw [kiselevDustEntropy_def, bekensteinHawkingEntropy_eq, kiselevDustOuterHorizon_def]
  ring

/-- Quarter-area law `S^rad = A(r₊^rad) / 4` for the radiation-dominated Kiselev black hole. -/
theorem kiselevRadEntropy_eq_horizonArea_div_four (M Q α : ℝ) :
    kiselevRadEntropy M Q α = horizonArea (kiselevRadOuterHorizon M Q α) / 4 := by
  rw [kiselevRadEntropy_eq_bekensteinHawkingEntropy, bekensteinHawkingEntropy_def]

/-- Quarter-area law `S^dust = A(r₊^dust) / 4` for the dust-dominated Kiselev black hole. -/
theorem kiselevDustEntropy_eq_horizonArea_div_four (M Q α : ℝ) :
    kiselevDustEntropy M Q α = horizonArea (kiselevDustOuterHorizon M Q α) / 4 := by
  rw [kiselevDustEntropy_eq_bekensteinHawkingEntropy, bekensteinHawkingEntropy_def]

/-- Nonnegativity of `kiselevRadEntropy`. -/
theorem kiselevRadEntropy_nonneg (M Q α : ℝ) : 0 ≤ kiselevRadEntropy M Q α := by
  rw [kiselevRadEntropy_eq_bekensteinHawkingEntropy]
  exact bekensteinHawkingEntropy_nonneg _

/-- Strict positivity of `kiselevRadEntropy` for positive black hole mass `0 < M`. -/
theorem kiselevRadEntropy_pos {M : ℝ} (hM : 0 < M) (Q α : ℝ) :
    0 < kiselevRadEntropy M Q α := by
  rw [kiselevRadEntropy_eq_bekensteinHawkingEntropy]
  exact bekensteinHawkingEntropy_pos (kiselevRadOuterHorizon_pos hM).ne'

/-- Nonnegativity of `kiselevDustEntropy`. -/
theorem kiselevDustEntropy_nonneg (M Q α : ℝ) : 0 ≤ kiselevDustEntropy M Q α := by
  rw [kiselevDustEntropy_eq_bekensteinHawkingEntropy]
  exact bekensteinHawkingEntropy_nonneg _

/-- Strict positivity of `kiselevDustEntropy` when `0 < 2 * M + α`. -/
theorem kiselevDustEntropy_pos {M α : ℝ} (hB : 0 < 2 * M + α) (Q : ℝ) :
    0 < kiselevDustEntropy M Q α := by
  rw [kiselevDustEntropy_def]
  have hsum : 0 < (2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2) :=
    add_pos_of_pos_of_nonneg hB (Real.sqrt_nonneg _)
  positivity

/-- Even symmetry of `kiselevRadEntropy` under charge negation `Q ↦ -Q`. -/
@[simp, grind =]
theorem kiselevRadEntropy_neg_charge (M Q α : ℝ) :
    kiselevRadEntropy M (-Q) α = kiselevRadEntropy M Q α := by
  rw [kiselevRadEntropy_def, kiselevRadEntropy_def, neg_sq]

/-- Even symmetry of `kiselevDustEntropy` under charge negation `Q ↦ -Q`. -/
@[simp, grind =]
theorem kiselevDustEntropy_neg_charge (M Q α : ℝ) :
    kiselevDustEntropy M (-Q) α = kiselevDustEntropy M Q α := by
  rw [kiselevDustEntropy_def, kiselevDustEntropy_def, neg_sq]

/-- Invariance of `kiselevRadEntropy` when replacing `Q` by `|Q|`. -/
theorem kiselevRadEntropy_abs_charge (M Q α : ℝ) :
    kiselevRadEntropy M |Q| α = kiselevRadEntropy M Q α := by
  rw [kiselevRadEntropy_def, kiselevRadEntropy_def, sq_abs]

/-- Invariance of `kiselevDustEntropy` when replacing `Q` by `|Q|`. -/
theorem kiselevDustEntropy_abs_charge (M Q α : ℝ) :
    kiselevDustEntropy M |Q| α = kiselevDustEntropy M Q α := by
  rw [kiselevDustEntropy_def, kiselevDustEntropy_def, sq_abs]

/-- At `α = 0`, `kiselevRadEntropy` reduces to the Reissner–Nordström entropy
`π (M + √(M² - Q²))²`. -/
@[simp, grind =]
theorem kiselevRadEntropy_zero_alpha (M Q : ℝ) :
    kiselevRadEntropy M Q 0 = Real.pi * (M + Real.sqrt (M ^ 2 - Q ^ 2)) ^ 2 := by
  rw [kiselevRadEntropy_def, sub_zero]

/-- At `α = 0`, `kiselevDustEntropy` reduces to the Reissner–Nordström entropy
`π (M + √(M² - Q²))²`. -/
@[simp, grind =]
theorem kiselevDustEntropy_zero_alpha (M Q : ℝ) :
    kiselevDustEntropy M Q 0 = Real.pi * (M + Real.sqrt (M ^ 2 - Q ^ 2)) ^ 2 := by
  rw [kiselevDustEntropy_eq_bekensteinHawkingEntropy, kiselevDustOuterHorizon_zero_alpha,
    bekensteinHawkingEntropy_eq]

/-- Radiation and dust entropies coincide in the Reissner–Nordström limit `α = 0`. -/
theorem kiselevDustEntropy_zero_alpha_eq_rad (M Q : ℝ) :
    kiselevDustEntropy M Q 0 = kiselevRadEntropy M Q 0 := by
  rw [kiselevDustEntropy_zero_alpha, kiselevRadEntropy_zero_alpha]

/-- Schwarzschild entropy `4π M²` of `kiselevRadEntropy` at `Q = 0`, `α = 0` for `0 ≤ M`. -/
theorem kiselevRadEntropy_schwarzschild {M : ℝ} (hM : 0 ≤ M) :
    kiselevRadEntropy M 0 0 = 4 * Real.pi * M ^ 2 := by
  rw [kiselevRadEntropy_zero_alpha]
  have hsq : M ^ 2 - (0 : ℝ) ^ 2 = M ^ 2 := by ring
  rw [hsq, Real.sqrt_sq hM]
  ring

/-- Schwarzschild entropy `4π M²` of `kiselevDustEntropy` at `Q = 0`, `α = 0` for `0 ≤ M`. -/
theorem kiselevDustEntropy_schwarzschild {M : ℝ} (hM : 0 ≤ M) :
    kiselevDustEntropy M 0 0 = 4 * Real.pi * M ^ 2 := by
  rw [kiselevDustEntropy_zero_alpha_eq_rad, kiselevRadEntropy_schwarzschild hM]

/-- Continuity of `kiselevRadEntropy` with respect to mass `M`. -/
theorem continuous_kiselevRadEntropy_mass (Q α : ℝ) :
    Continuous (fun M ↦ kiselevRadEntropy M Q α) := by
  have hrad : Continuous (fun M : ℝ ↦ M ^ 2 - (Q ^ 2 - α)) :=
    (continuous_id.pow 2).sub continuous_const
  exact continuous_const.mul ((continuous_id.add hrad.sqrt).pow 2)

/-- Continuity of `kiselevRadEntropy` with respect to charge `Q`. -/
theorem continuous_kiselevRadEntropy_charge (M α : ℝ) :
    Continuous (fun Q ↦ kiselevRadEntropy M Q α) := by
  have hrad : Continuous (fun Q : ℝ ↦ M ^ 2 - (Q ^ 2 - α)) :=
    continuous_const.sub ((continuous_id.pow 2).sub continuous_const)
  exact continuous_const.mul ((continuous_const.add hrad.sqrt).pow 2)

/-- Continuity of `kiselevDustEntropy` with respect to mass `M`. -/
theorem continuous_kiselevDustEntropy_mass (Q α : ℝ) :
    Continuous (fun M ↦ kiselevDustEntropy M Q α) := by
  have hlin : Continuous (fun M : ℝ ↦ 2 * M + α) :=
    (continuous_const.mul continuous_id).add continuous_const
  have hrad : Continuous (fun M : ℝ ↦ (2 * M + α) ^ 2 - 4 * Q ^ 2) :=
    (hlin.pow 2).sub continuous_const
  exact continuous_const.mul ((hlin.add hrad.sqrt).pow 2)

/-- Continuity of `kiselevDustEntropy` with respect to charge `Q`. -/
theorem continuous_kiselevDustEntropy_charge (M α : ℝ) :
    Continuous (fun Q ↦ kiselevDustEntropy M Q α) := by
  have hrad : Continuous (fun Q : ℝ ↦ (2 * M + α) ^ 2 - 4 * Q ^ 2) :=
    continuous_const.sub (continuous_const.mul (continuous_id.pow 2))
  exact continuous_const.mul ((continuous_const.add hrad.sqrt).pow 2)

/-! ### 2. Limiting Behavior as `Q → √α` and Normalization Discrepancy Check -/

/-- Whenever `0 ≤ M` and `Q² = α`, the charge and radiation-quintessence terms cancel and
`kiselevRadEntropy M Q α` equals the `α`-independent Schwarzschild value `4π M²`. -/
theorem kiselevRadEntropy_of_sq_eq_alpha {M Q α : ℝ} (hM : 0 ≤ M) (hQ : Q ^ 2 = α) :
    kiselevRadEntropy M Q α = 4 * Real.pi * M ^ 2 := by
  rw [kiselevRadEntropy_def, hQ, sub_self, sub_zero, Real.sqrt_sq hM]
  ring

/-- At `Q = √α` (`0 ≤ M`, `0 ≤ α`), `kiselevRadEntropy` equals `4π M²`, independent of `α`. -/
theorem kiselevRadEntropy_sqrt_alpha {M α : ℝ} (hM : 0 ≤ M) (hα : 0 ≤ α) :
    kiselevRadEntropy M (Real.sqrt α) α = 4 * Real.pi * M ^ 2 :=
  kiselevRadEntropy_of_sq_eq_alpha hM (Real.sq_sqrt hα)

/-- As `Q → √α` (`0 ≤ M`, `0 ≤ α`), `kiselevRadEntropy M Q α` converges to `4π M²`. -/
theorem tendsto_kiselevRadEntropy_sqrt_alpha {M α : ℝ} (hM : 0 ≤ M) (hα : 0 ≤ α) :
    Filter.Tendsto (fun Q ↦ kiselevRadEntropy M Q α)
      (nhds (Real.sqrt α)) (nhds (4 * Real.pi * M ^ 2)) := by
  rw [← kiselevRadEntropy_sqrt_alpha hM hα]
  exact (continuous_kiselevRadEntropy_charge M α).tendsto (Real.sqrt α)

/-- Normalization discrepancy check: for every `0 < M` and `0 ≤ α`, `kiselevRadEntropy` at
`Q = √α` equals `4π M²` rather than `M²` (the prose statement *"approaches the square of the mass
value"* omits the geometric prefactor `4π`). -/
theorem erratum_rad_entropy_sqrt_alpha_ne_sq {M α : ℝ} (hM : 0 < M) (hα : 0 ≤ α) :
    kiselevRadEntropy M (Real.sqrt α) α = 4 * Real.pi * M ^ 2 ∧
      kiselevRadEntropy M (Real.sqrt α) α ≠ M ^ 2 := by
  have heq := kiselevRadEntropy_sqrt_alpha hM.le hα
  refine ⟨heq, ?_⟩
  rw [heq]
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
  have hpi : 3 < Real.pi := Real.pi_gt_three
  nlinarith

/-- Filter-limit form of the normalization check: for `0 < M` and `0 ≤ α`,
`kiselevRadEntropy M Q α` does not converge to `M²` as `Q → √α`. -/
theorem erratum_tendsto_rad_entropy_sqrt_alpha_not_sq {M α : ℝ} (hM : 0 < M) (hα : 0 ≤ α) :
    ¬ Filter.Tendsto (fun Q ↦ kiselevRadEntropy M Q α)
        (nhds (Real.sqrt α)) (nhds (M ^ 2)) := by
  intro hlim
  have htrue := tendsto_kiselevRadEntropy_sqrt_alpha hM.le hα
  have heq : 4 * Real.pi * M ^ 2 = M ^ 2 := tendsto_nhds_unique htrue hlim
  obtain ⟨hval, hne⟩ := erratum_rad_entropy_sqrt_alpha_ne_sq hM hα
  exact hne (hval.trans heq)

/-- Benchmark normalization check at `M = 1`, `α = 1 / 2`:
`kiselevRadEntropy 1 √(1 / 2) (1 / 2) = 4π ≠ 1²`. -/
theorem erratum_rad_entropy_sqrt_alpha_benchmark :
    kiselevRadEntropy 1 (Real.sqrt (1 / 2)) (1 / 2) = 4 * Real.pi ∧
      kiselevRadEntropy 1 (Real.sqrt (1 / 2)) (1 / 2) ≠ (1 : ℝ) ^ 2 := by
  have h := erratum_rad_entropy_sqrt_alpha_ne_sq (M := 1) (α := 1 / 2) (by norm_num) (by norm_num)
  simpa using h

/-- At `Q = √α` (`0 ≤ α`), `kiselevDustEntropy` retains explicit quintessence corrections:
`S^dust(M, √α, α) = (π / 4) ((2M + α) + √((2M + α)² - 4α))²`. -/
theorem kiselevDustEntropy_sqrt_alpha {M α : ℝ} (hα : 0 ≤ α) :
    kiselevDustEntropy M (Real.sqrt α) α =
      (Real.pi / 4) * ((2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 - 4 * α)) ^ 2 := by
  rw [kiselevDustEntropy_def, Real.sq_sqrt hα]

/-- As `Q → √α` (`0 ≤ α`), `kiselevDustEntropy M Q α` converges to the `α`-dependent value
`(π / 4) ((2M + α) + √((2M + α)² - 4α))²`. -/
theorem tendsto_kiselevDustEntropy_sqrt_alpha {M α : ℝ} (hα : 0 ≤ α) :
    Filter.Tendsto (fun Q ↦ kiselevDustEntropy M Q α) (nhds (Real.sqrt α))
      (nhds ((Real.pi / 4) * ((2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 - 4 * α)) ^ 2)) := by
  rw [← kiselevDustEntropy_sqrt_alpha hα]
  exact (continuous_kiselevDustEntropy_charge M α).tendsto (Real.sqrt α)

/-- For `1 ≤ M`, `α ↦ kiselevDustEntropy M (√α) α` is strictly increasing on `[0, ∞)`, proving
that dust entropy at `Q = √α` varies genuinely with the quintessence parameter `α`. -/
theorem strictMonoOn_kiselevDustEntropy_sqrt_alpha {M : ℝ} (hM : 1 ≤ M) :
    StrictMonoOn (fun α ↦ kiselevDustEntropy M (Real.sqrt α) α) (Set.Ici 0) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  change 0 ≤ α₁ at hα₁
  change 0 ≤ α₂ at hα₂
  dsimp only
  rw [kiselevDustEntropy_sqrt_alpha hα₁, kiselevDustEntropy_sqrt_alpha hα₂]
  have hΔ₁ : 0 ≤ (2 * M + α₁) ^ 2 - 4 * α₁ := by
    have hexp : (2 * M + α₁) ^ 2 - 4 * α₁ = 4 * M ^ 2 + 4 * (M - 1) * α₁ + α₁ ^ 2 := by ring
    nlinarith
  have hΔ_lt : (2 * M + α₁) ^ 2 - 4 * α₁ < (2 * M + α₂) ^ 2 - 4 * α₂ := by
    have hdiff :
        ((2 * M + α₂) ^ 2 - 4 * α₂) - ((2 * M + α₁) ^ 2 - 4 * α₁) =
          (α₂ - α₁) * (4 * (M - 1) + α₁ + α₂) := by ring
    have hpos : 0 < (α₂ - α₁) * (4 * (M - 1) + α₁ + α₂) :=
      mul_pos (sub_pos.mpr hlt) (by linarith)
    linarith
  have hsqrt_lt :
      Real.sqrt ((2 * M + α₁) ^ 2 - 4 * α₁) < Real.sqrt ((2 * M + α₂) ^ 2 - 4 * α₂) :=
    Real.sqrt_lt_sqrt hΔ₁ hΔ_lt
  have hsum_nonneg : 0 ≤ (2 * M + α₁) + Real.sqrt ((2 * M + α₁) ^ 2 - 4 * α₁) :=
    add_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hsum_lt :
      (2 * M + α₁) + Real.sqrt ((2 * M + α₁) ^ 2 - 4 * α₁) <
        (2 * M + α₂) + Real.sqrt ((2 * M + α₂) ^ 2 - 4 * α₂) := by linarith
  have hsq_lt := pow_lt_pow_left₀ hsum_lt hsum_nonneg two_ne_zero
  exact mul_lt_mul_of_pos_left hsq_lt (div_pos Real.pi_pos (by norm_num))

/-- For `1 ≤ M` and `0 < α`, the dust entropy at `Q = √α` strictly exceeds `4π M²`. -/
theorem four_pi_mul_sq_lt_kiselevDustEntropy_sqrt_alpha {M α : ℝ} (hM : 1 ≤ M) (hα : 0 < α) :
    4 * Real.pi * M ^ 2 < kiselevDustEntropy M (Real.sqrt α) α := by
  have h0 : kiselevDustEntropy M (Real.sqrt 0) 0 = 4 * Real.pi * M ^ 2 := by
    rw [Real.sqrt_zero, kiselevDustEntropy_schwarzschild (by linarith)]
  rw [← h0]
  exact strictMonoOn_kiselevDustEntropy_sqrt_alpha hM (le_rfl : (0 : ℝ) ≤ 0) hα.le hα

/-- For `1 ≤ M` and `0 < α`, `kiselevRadEntropy M (√α) α < kiselevDustEntropy M (√α) α`. -/
theorem kiselevRadEntropy_lt_kiselevDustEntropy_sqrt_alpha {M α : ℝ} (hM : 1 ≤ M) (hα : 0 < α) :
    kiselevRadEntropy M (Real.sqrt α) α < kiselevDustEntropy M (Real.sqrt α) α := by
  rw [kiselevRadEntropy_sqrt_alpha (by linarith) hα.le]
  exact four_pi_mul_sq_lt_kiselevDustEntropy_sqrt_alpha hM hα

/-! ### 3. Monotonicity in `M`, `α`, and `|Q|`, Uncharged Peak, and Extremal Residual Bounds -/

/-- Strict monotonicity of `kiselevRadEntropy` with respect to mass `M` on the physical horizon
domain `0 ≤ M₁`, `0 ≤ M₁² - (Q² - α)`. -/
theorem kiselevRadEntropy_strictMono_mass {M₁ M₂ Q α : ℝ} (hM₁ : 0 ≤ M₁)
    (hΔ : 0 ≤ M₁ ^ 2 - (Q ^ 2 - α)) (hM : M₁ < M₂) :
    kiselevRadEntropy M₁ Q α < kiselevRadEntropy M₂ Q α := by
  rw [kiselevRadEntropy_def, kiselevRadEntropy_def]
  have hM_sq : M₁ ^ 2 < M₂ ^ 2 := pow_lt_pow_left₀ hM hM₁ two_ne_zero
  have hsqrt_lt :
      Real.sqrt (M₁ ^ 2 - (Q ^ 2 - α)) < Real.sqrt (M₂ ^ 2 - (Q ^ 2 - α)) :=
    Real.sqrt_lt_sqrt hΔ (by linarith)
  have hsum_nonneg : 0 ≤ M₁ + Real.sqrt (M₁ ^ 2 - (Q ^ 2 - α)) :=
    add_nonneg hM₁ (Real.sqrt_nonneg _)
  have hsum_lt :
      M₁ + Real.sqrt (M₁ ^ 2 - (Q ^ 2 - α)) < M₂ + Real.sqrt (M₂ ^ 2 - (Q ^ 2 - α)) := by
    linarith
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hsum_lt hsum_nonneg two_ne_zero) Real.pi_pos

/-- `StrictMonoOn` formulation of mass monotonicity for `kiselevRadEntropy` on
`{M | 0 ≤ M ∧ Q² - α ≤ M²}`. -/
theorem strictMonoOn_kiselevRadEntropy_mass (Q α : ℝ) :
    StrictMonoOn (fun M ↦ kiselevRadEntropy M Q α) {M : ℝ | 0 ≤ M ∧ Q ^ 2 - α ≤ M ^ 2} := by
  intro M₁ h₁ _ _ hlt
  exact kiselevRadEntropy_strictMono_mass h₁.1 (sub_nonneg.mpr h₁.2) hlt

/-- Unbounded quadratic growth `kiselevRadEntropy M Q α → +∞` as `M → +∞`. -/
theorem tendsto_kiselevRadEntropy_mass_atTop (Q α : ℝ) :
    Filter.Tendsto (fun M ↦ kiselevRadEntropy M Q α) Filter.atTop Filter.atTop := by
  have hquad : Filter.Tendsto (fun M : ℝ ↦ Real.pi * M ^ 2) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop Real.pi_pos
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hquad
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with M hM
  rw [kiselevRadEntropy_def]
  have hle : M ≤ M + Real.sqrt (M ^ 2 - (Q ^ 2 - α)) :=
    le_add_of_nonneg_right (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM hle 2) Real.pi_pos.le

/-- Strict monotonicity of `kiselevDustEntropy` with respect to mass `M` on the physical horizon
domain `0 ≤ 2M₁ + α`, `0 ≤ (2M₁ + α)² - 4Q²`. -/
theorem kiselevDustEntropy_strictMono_mass {M₁ M₂ Q α : ℝ} (hB₁ : 0 ≤ 2 * M₁ + α)
    (hΔ : 0 ≤ (2 * M₁ + α) ^ 2 - 4 * Q ^ 2) (hM : M₁ < M₂) :
    kiselevDustEntropy M₁ Q α < kiselevDustEntropy M₂ Q α := by
  rw [kiselevDustEntropy_def, kiselevDustEntropy_def]
  have hB_lt : 2 * M₁ + α < 2 * M₂ + α := by linarith
  have hB_sq : (2 * M₁ + α) ^ 2 < (2 * M₂ + α) ^ 2 := pow_lt_pow_left₀ hB_lt hB₁ two_ne_zero
  have hsqrt_lt :
      Real.sqrt ((2 * M₁ + α) ^ 2 - 4 * Q ^ 2) <
        Real.sqrt ((2 * M₂ + α) ^ 2 - 4 * Q ^ 2) :=
    Real.sqrt_lt_sqrt hΔ (by linarith)
  have hsum_nonneg : 0 ≤ (2 * M₁ + α) + Real.sqrt ((2 * M₁ + α) ^ 2 - 4 * Q ^ 2) :=
    add_nonneg hB₁ (Real.sqrt_nonneg _)
  have hsum_lt :
      (2 * M₁ + α) + Real.sqrt ((2 * M₁ + α) ^ 2 - 4 * Q ^ 2) <
        (2 * M₂ + α) + Real.sqrt ((2 * M₂ + α) ^ 2 - 4 * Q ^ 2) := by linarith
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hsum_lt hsum_nonneg two_ne_zero)
    (div_pos Real.pi_pos (by norm_num))

/-- `StrictMonoOn` formulation of mass monotonicity for `kiselevDustEntropy` on
`{M | 0 ≤ 2M + α ∧ 4Q² ≤ (2M + α)²}`. -/
theorem strictMonoOn_kiselevDustEntropy_mass (Q α : ℝ) :
    StrictMonoOn (fun M ↦ kiselevDustEntropy M Q α)
      {M : ℝ | 0 ≤ 2 * M + α ∧ 4 * Q ^ 2 ≤ (2 * M + α) ^ 2} := by
  intro M₁ h₁ _ _ hlt
  exact kiselevDustEntropy_strictMono_mass h₁.1 (sub_nonneg.mpr h₁.2) hlt

/-- Unbounded growth `kiselevDustEntropy M Q α → +∞` as `M → +∞`. -/
theorem tendsto_kiselevDustEntropy_mass_atTop (Q α : ℝ) :
    Filter.Tendsto (fun M ↦ kiselevDustEntropy M Q α) Filter.atTop Filter.atTop := by
  have hlin : Filter.Tendsto (fun M : ℝ ↦ 2 * M + α) Filter.atTop Filter.atTop :=
    (Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
  have hquad :
      Filter.Tendsto (fun M : ℝ ↦ (Real.pi / 4) * (2 * M + α) ^ 2) Filter.atTop Filter.atTop :=
    ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin).const_mul_atTop
      (div_pos Real.pi_pos (by norm_num))
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hquad
  filter_upwards [Filter.eventually_ge_atTop (-α / 2)] with M hM
  rw [kiselevDustEntropy_def]
  have hB : 0 ≤ 2 * M + α := by linarith
  have hle : 2 * M + α ≤ (2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2) :=
    le_add_of_nonneg_right (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB hle 2) (by positivity)

/-- Strict monotonicity of `kiselevRadEntropy` with respect to the quintessence parameter `α`
when `0 ≤ M` and `0 ≤ M² - (Q² - α₁)`. -/
theorem kiselevRadEntropy_strictMono_alpha {M Q α₁ α₂ : ℝ} (hM : 0 ≤ M)
    (hΔ : 0 ≤ M ^ 2 - (Q ^ 2 - α₁)) (hα : α₁ < α₂) :
    kiselevRadEntropy M Q α₁ < kiselevRadEntropy M Q α₂ := by
  rw [kiselevRadEntropy_def, kiselevRadEntropy_def]
  have hsqrt_lt :
      Real.sqrt (M ^ 2 - (Q ^ 2 - α₁)) < Real.sqrt (M ^ 2 - (Q ^ 2 - α₂)) :=
    Real.sqrt_lt_sqrt hΔ (by linarith)
  have hsum_nonneg : 0 ≤ M + Real.sqrt (M ^ 2 - (Q ^ 2 - α₁)) :=
    add_nonneg hM (Real.sqrt_nonneg _)
  have hsum_lt :
      M + Real.sqrt (M ^ 2 - (Q ^ 2 - α₁)) < M + Real.sqrt (M ^ 2 - (Q ^ 2 - α₂)) := by linarith
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hsum_lt hsum_nonneg two_ne_zero) Real.pi_pos

/-- Strict monotonicity of `kiselevDustEntropy` with respect to the quintessence parameter `α`
when `0 ≤ 2M + α₁` and `0 ≤ (2M + α₁)² - 4Q²`. -/
theorem kiselevDustEntropy_strictMono_alpha {M Q α₁ α₂ : ℝ} (hB₁ : 0 ≤ 2 * M + α₁)
    (hΔ : 0 ≤ (2 * M + α₁) ^ 2 - 4 * Q ^ 2) (hα : α₁ < α₂) :
    kiselevDustEntropy M Q α₁ < kiselevDustEntropy M Q α₂ := by
  rw [kiselevDustEntropy_def, kiselevDustEntropy_def]
  have hB_lt : 2 * M + α₁ < 2 * M + α₂ := by linarith
  have hB_sq : (2 * M + α₁) ^ 2 < (2 * M + α₂) ^ 2 := pow_lt_pow_left₀ hB_lt hB₁ two_ne_zero
  have hsqrt_lt :
      Real.sqrt ((2 * M + α₁) ^ 2 - 4 * Q ^ 2) <
        Real.sqrt ((2 * M + α₂) ^ 2 - 4 * Q ^ 2) :=
    Real.sqrt_lt_sqrt hΔ (by linarith)
  have hsum_nonneg : 0 ≤ (2 * M + α₁) + Real.sqrt ((2 * M + α₁) ^ 2 - 4 * Q ^ 2) :=
    add_nonneg hB₁ (Real.sqrt_nonneg _)
  have hsum_lt :
      (2 * M + α₁) + Real.sqrt ((2 * M + α₁) ^ 2 - 4 * Q ^ 2) <
        (2 * M + α₂) + Real.sqrt ((2 * M + α₂) ^ 2 - 4 * Q ^ 2) := by linarith
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hsum_lt hsum_nonneg two_ne_zero)
    (div_pos Real.pi_pos (by norm_num))

/-- Strict anti-monotonicity of `kiselevRadEntropy` in `|Q|`: for `0 ≤ M`, `|Q₁| < |Q₂|`, and
`Q₂² - α ≤ M²`, increasing charge magnitude strictly decreases radiation entropy. -/
theorem kiselevRadEntropy_strictAnti_abs_charge {M Q₁ Q₂ α : ℝ} (hM : 0 ≤ M)
    (hQ : |Q₁| < |Q₂|) (hΔ : Q₂ ^ 2 - α ≤ M ^ 2) :
    kiselevRadEntropy M Q₂ α < kiselevRadEntropy M Q₁ α := by
  rw [kiselevRadEntropy_def, kiselevRadEntropy_def]
  have hQ_sq : Q₁ ^ 2 < Q₂ ^ 2 := sq_lt_sq.mpr hQ
  have hsqrt_lt :
      Real.sqrt (M ^ 2 - (Q₂ ^ 2 - α)) < Real.sqrt (M ^ 2 - (Q₁ ^ 2 - α)) :=
    Real.sqrt_lt_sqrt (sub_nonneg.mpr hΔ) (by linarith)
  have hsum_nonneg : 0 ≤ M + Real.sqrt (M ^ 2 - (Q₂ ^ 2 - α)) :=
    add_nonneg hM (Real.sqrt_nonneg _)
  have hsum_lt :
      M + Real.sqrt (M ^ 2 - (Q₂ ^ 2 - α)) < M + Real.sqrt (M ^ 2 - (Q₁ ^ 2 - α)) := by linarith
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hsum_lt hsum_nonneg two_ne_zero) Real.pi_pos

/-- Uncharged peak of `kiselevRadEntropy` (strict): for `0 ≤ M`, `Q ≠ 0`, and `Q² - α ≤ M²`,
`kiselevRadEntropy M Q α < kiselevRadEntropy M 0 α`. -/
theorem kiselevRadEntropy_lt_zero_charge {M Q α : ℝ} (hM : 0 ≤ M) (hQ : Q ≠ 0)
    (hΔ : Q ^ 2 - α ≤ M ^ 2) :
    kiselevRadEntropy M Q α < kiselevRadEntropy M 0 α :=
  kiselevRadEntropy_strictAnti_abs_charge hM (by simpa using abs_pos.mpr hQ) hΔ

/-- Uncharged global maximum of `kiselevRadEntropy`: for `0 ≤ M` and `Q² - α ≤ M²`,
`kiselevRadEntropy M Q α ≤ kiselevRadEntropy M 0 α`. -/
theorem kiselevRadEntropy_le_zero_charge {M Q α : ℝ} (hM : 0 ≤ M)
    (hΔ : Q ^ 2 - α ≤ M ^ 2) :
    kiselevRadEntropy M Q α ≤ kiselevRadEntropy M 0 α := by
  by_cases hQ : Q = 0
  · subst hQ; exact le_rfl
  · exact (kiselevRadEntropy_lt_zero_charge hM hQ hΔ).le

/-- Strict anti-monotonicity of `kiselevDustEntropy` in `|Q|`: for `0 ≤ 2M + α`, `|Q₁| < |Q₂|`,
and `4Q₂² ≤ (2M + α)²`, increasing charge magnitude strictly decreases dust entropy. -/
theorem kiselevDustEntropy_strictAnti_abs_charge {M Q₁ Q₂ α : ℝ} (hB : 0 ≤ 2 * M + α)
    (hQ : |Q₁| < |Q₂|) (hΔ : 4 * Q₂ ^ 2 ≤ (2 * M + α) ^ 2) :
    kiselevDustEntropy M Q₂ α < kiselevDustEntropy M Q₁ α := by
  rw [kiselevDustEntropy_def, kiselevDustEntropy_def]
  have hQ_sq : Q₁ ^ 2 < Q₂ ^ 2 := sq_lt_sq.mpr hQ
  have hsqrt_lt :
      Real.sqrt ((2 * M + α) ^ 2 - 4 * Q₂ ^ 2) <
        Real.sqrt ((2 * M + α) ^ 2 - 4 * Q₁ ^ 2) :=
    Real.sqrt_lt_sqrt (sub_nonneg.mpr hΔ) (by linarith)
  have hsum_nonneg : 0 ≤ (2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 - 4 * Q₂ ^ 2) :=
    add_nonneg hB (Real.sqrt_nonneg _)
  have hsum_lt :
      (2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 - 4 * Q₂ ^ 2) <
        (2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 - 4 * Q₁ ^ 2) := by linarith
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hsum_lt hsum_nonneg two_ne_zero)
    (div_pos Real.pi_pos (by norm_num))

/-- Closed-form uncharged dust entropy `kiselevDustEntropy M 0 α = π (2M + α)²` when
`0 ≤ 2M + α`. -/
theorem kiselevDustEntropy_zero_charge {M α : ℝ} (hB : 0 ≤ 2 * M + α) :
    kiselevDustEntropy M 0 α = Real.pi * (2 * M + α) ^ 2 := by
  rw [kiselevDustEntropy_def]
  have hsq : (2 * M + α) ^ 2 - 4 * (0 : ℝ) ^ 2 = (2 * M + α) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq hB]
  ring

/-- Uncharged peak of `kiselevDustEntropy` (strict): for `0 ≤ 2M + α`, `Q ≠ 0`, and
`4Q² ≤ (2M + α)²`, `kiselevDustEntropy M Q α < kiselevDustEntropy M 0 α`. -/
theorem kiselevDustEntropy_lt_zero_charge {M Q α : ℝ} (hB : 0 ≤ 2 * M + α) (hQ : Q ≠ 0)
    (hΔ : 4 * Q ^ 2 ≤ (2 * M + α) ^ 2) :
    kiselevDustEntropy M Q α < kiselevDustEntropy M 0 α :=
  kiselevDustEntropy_strictAnti_abs_charge hB (by simpa using abs_pos.mpr hQ) hΔ

/-- Uncharged global maximum of `kiselevDustEntropy`: for `0 ≤ 2M + α` and `4Q² ≤ (2M + α)²`,
`kiselevDustEntropy M Q α ≤ kiselevDustEntropy M 0 α`. -/
theorem kiselevDustEntropy_le_zero_charge {M Q α : ℝ} (hB : 0 ≤ 2 * M + α)
    (hΔ : 4 * Q ^ 2 ≤ (2 * M + α) ^ 2) :
    kiselevDustEntropy M Q α ≤ kiselevDustEntropy M 0 α := by
  by_cases hQ : Q = 0
  · subst hQ; exact le_rfl
  · exact (kiselevDustEntropy_lt_zero_charge hB hQ hΔ).le

/-- Fixed-mass residual extremal lower bound `π M² ≤ kiselevRadEntropy M Q α` for `0 ≤ M`. -/
theorem pi_mul_sq_le_kiselevRadEntropy {M : ℝ} (hM : 0 ≤ M) (Q α : ℝ) :
    Real.pi * M ^ 2 ≤ kiselevRadEntropy M Q α := by
  rw [kiselevRadEntropy_def]
  have hle : M ≤ M + Real.sqrt (M ^ 2 - (Q ^ 2 - α)) :=
    le_add_of_nonneg_right (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM hle 2) Real.pi_pos.le

/-- On the physical horizon domain `0 ≤ M` and `Q² - α ≤ M²`, `kiselevRadEntropy M Q α` attains
its residual bound `π M²` if and only if the square-root term vanishes (`M² = Q² - α`). -/
theorem kiselevRadEntropy_eq_pi_mul_sq_iff {M Q α : ℝ} (hM : 0 ≤ M)
    (hΔ : Q ^ 2 - α ≤ M ^ 2) :
    kiselevRadEntropy M Q α = Real.pi * M ^ 2 ↔ M ^ 2 = Q ^ 2 - α := by
  rw [kiselevRadEntropy_def]
  set s : ℝ := Real.sqrt (M ^ 2 - (Q ^ 2 - α))
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  constructor
  · intro heq
    have hsq : (M + s) ^ 2 = M ^ 2 := mul_left_cancel₀ Real.pi_ne_zero heq
    have hs0 : s = 0 := by nlinarith
    exact sub_eq_zero.mp ((Real.sqrt_eq_zero (sub_nonneg.mpr hΔ)).mp hs0)
  · intro h_ext
    have hs0 : s = 0 := by simp [s, h_ext]
    rw [hs0, add_zero]

/-- Fixed-charge residual extremal lower bound `π (Q² - α) ≤ kiselevRadEntropy M Q α` when
`0 ≤ M` and `Q² - α ≤ M²`. -/
theorem pi_mul_sub_le_kiselevRadEntropy {M Q α : ℝ} (hM : 0 ≤ M) (hΔ : Q ^ 2 - α ≤ M ^ 2) :
    Real.pi * (Q ^ 2 - α) ≤ kiselevRadEntropy M Q α :=
  (mul_le_mul_of_nonneg_left hΔ Real.pi_pos.le).trans (pi_mul_sq_le_kiselevRadEntropy hM Q α)

/-- On the physical horizon domain `0 ≤ M` and `Q² - α ≤ M²`, `kiselevRadEntropy M Q α` attains
`π (Q² - α)` if and only if `M² = Q² - α`. -/
theorem kiselevRadEntropy_eq_pi_mul_sub_iff {M Q α : ℝ} (hM : 0 ≤ M)
    (hΔ : Q ^ 2 - α ≤ M ^ 2) :
    kiselevRadEntropy M Q α = Real.pi * (Q ^ 2 - α) ↔ M ^ 2 = Q ^ 2 - α := by
  constructor
  · intro heq
    have hle1 : Real.pi * (Q ^ 2 - α) ≤ Real.pi * M ^ 2 :=
      mul_le_mul_of_nonneg_left hΔ Real.pi_pos.le
    have hle2 : Real.pi * M ^ 2 ≤ kiselevRadEntropy M Q α :=
      pi_mul_sq_le_kiselevRadEntropy hM Q α
    have hpi_eq : Real.pi * M ^ 2 = Real.pi * (Q ^ 2 - α) :=
      le_antisymm (hle2.trans_eq heq) hle1
    exact mul_left_cancel₀ Real.pi_ne_zero hpi_eq
  · intro h_ext
    rw [← h_ext]
    exact (kiselevRadEntropy_eq_pi_mul_sq_iff hM hΔ).mpr h_ext

/-- Fixed-`(M, α)` residual extremal lower bound `(π / 4) (2M + α)² ≤ kiselevDustEntropy M Q α`
when `0 ≤ 2M + α`. -/
theorem pi_div_four_mul_sq_le_kiselevDustEntropy {M α : ℝ} (hB : 0 ≤ 2 * M + α) (Q : ℝ) :
    (Real.pi / 4) * (2 * M + α) ^ 2 ≤ kiselevDustEntropy M Q α := by
  rw [kiselevDustEntropy_def]
  have hle : 2 * M + α ≤ (2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2) :=
    le_add_of_nonneg_right (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB hle 2) (by positivity)

/-- On the physical horizon domain `0 ≤ 2M + α` and `4Q² ≤ (2M + α)²`, `kiselevDustEntropy M Q α`
attains `(π / 4) (2M + α)²` if and only if `(2M + α)² = 4Q²`. -/
theorem kiselevDustEntropy_eq_pi_div_four_mul_sq_iff {M Q α : ℝ} (hB : 0 ≤ 2 * M + α)
    (hΔ : 4 * Q ^ 2 ≤ (2 * M + α) ^ 2) :
    kiselevDustEntropy M Q α = (Real.pi / 4) * (2 * M + α) ^ 2 ↔
      (2 * M + α) ^ 2 = 4 * Q ^ 2 := by
  rw [kiselevDustEntropy_def]
  set s : ℝ := Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hpi4 : Real.pi / 4 ≠ 0 := div_ne_zero Real.pi_ne_zero (by norm_num)
  constructor
  · intro heq
    have hsq : ((2 * M + α) + s) ^ 2 = (2 * M + α) ^ 2 := mul_left_cancel₀ hpi4 heq
    have hs0 : s = 0 := by nlinarith
    exact sub_eq_zero.mp ((Real.sqrt_eq_zero (sub_nonneg.mpr hΔ)).mp hs0)
  · intro h_ext
    have hs0 : s = 0 := by simp [s, h_ext]
    rw [hs0, add_zero]

/-- Fixed-charge residual extremal lower bound `π Q² ≤ kiselevDustEntropy M Q α` when
`0 ≤ 2M + α` and `4Q² ≤ (2M + α)²`. -/
theorem pi_mul_sq_le_kiselevDustEntropy {M Q α : ℝ} (hB : 0 ≤ 2 * M + α)
    (hΔ : 4 * Q ^ 2 ≤ (2 * M + α) ^ 2) :
    Real.pi * Q ^ 2 ≤ kiselevDustEntropy M Q α := by
  have h1 : Real.pi * Q ^ 2 ≤ (Real.pi / 4) * (2 * M + α) ^ 2 := by
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    nlinarith
  exact h1.trans (pi_div_four_mul_sq_le_kiselevDustEntropy hB Q)

/-- On the physical horizon domain `0 ≤ 2M + α` and `4Q² ≤ (2M + α)²`, `kiselevDustEntropy M Q α`
attains `π Q²` if and only if `(2M + α)² = 4Q²`. -/
theorem kiselevDustEntropy_eq_pi_mul_sq_iff {M Q α : ℝ} (hB : 0 ≤ 2 * M + α)
    (hΔ : 4 * Q ^ 2 ≤ (2 * M + α) ^ 2) :
    kiselevDustEntropy M Q α = Real.pi * Q ^ 2 ↔ (2 * M + α) ^ 2 = 4 * Q ^ 2 := by
  constructor
  · intro heq
    have h1 : Real.pi * Q ^ 2 ≤ (Real.pi / 4) * (2 * M + α) ^ 2 := by
      have hpi : 0 ≤ Real.pi := Real.pi_pos.le
      nlinarith
    have h2 : (Real.pi / 4) * (2 * M + α) ^ 2 ≤ kiselevDustEntropy M Q α :=
      pi_div_four_mul_sq_le_kiselevDustEntropy hB Q
    have hmid : (Real.pi / 4) * (2 * M + α) ^ 2 = Real.pi * Q ^ 2 :=
      le_antisymm (h2.trans_eq heq) h1
    have h4 : (Real.pi / 4) * ((2 * M + α) ^ 2 - 4 * Q ^ 2) = 0 := by linarith
    have hpi4 : Real.pi / 4 ≠ 0 := div_ne_zero Real.pi_ne_zero (by norm_num)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left hpi4)
  · intro h_ext
    rw [(kiselevDustEntropy_eq_pi_div_four_mul_sq_iff hB hΔ).mpr h_ext, h_ext]
    ring

/-! ### 4. Benchmark Evaluations (`M = 1`, `Q = 3 / 4`, `α ∈ {0, 1 / 2}`) -/

/-- Benchmark radiation and dust Reissner–Nordström entropy at `M = 1`, `Q = 3 / 4`, `α = 0`:
`S(1, 3 / 4, 0) = π (23 + 8 √7) / 16`. -/
theorem kiselevEntropy_benchmark_zero_alpha :
    kiselevRadEntropy 1 (3 / 4) 0 = Real.pi * (23 + 8 * Real.sqrt 7) / 16 ∧
      kiselevDustEntropy 1 (3 / 4) 0 = Real.pi * (23 + 8 * Real.sqrt 7) / 16 := by
  have hrad : kiselevRadEntropy 1 (3 / 4) 0 = Real.pi * (23 + 8 * Real.sqrt 7) / 16 := by
    rw [kiselevRadEntropy_zero_alpha]
    have h7 : (1 : ℝ) ^ 2 - (3 / 4 : ℝ) ^ 2 = 7 / 4 ^ 2 := by norm_num
    have hsqrt : Real.sqrt (7 / 4 ^ 2) = Real.sqrt 7 / 4 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    rw [h7, hsqrt]
    linear_combination (Real.pi / 16) * hsq7
  exact ⟨hrad, (kiselevDustEntropy_zero_alpha_eq_rad 1 (3 / 4)).trans hrad⟩

/-- Benchmark radiation entropy at `M = 1`, `Q = 3 / 4`, `α = 1 / 2`:
`S^rad(1, 3 / 4, 1 / 2) = π (31 + 8 √15) / 16`, strictly exceeding `S^rad(1, 3 / 4, 0)`, with
extremal mass-slice threshold `S^rad(1 / 4, 3 / 4, 1 / 2) = π / 16`. -/
theorem kiselevRadEntropy_benchmark_half_alpha :
    kiselevRadEntropy 1 (3 / 4) (1 / 2) = Real.pi * (31 + 8 * Real.sqrt 15) / 16 ∧
      kiselevRadEntropy 1 (3 / 4) 0 < kiselevRadEntropy 1 (3 / 4) (1 / 2) ∧
      kiselevRadEntropy (1 / 4) (3 / 4) (1 / 2) = Real.pi / 16 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [kiselevRadEntropy_def]
    have h15 : (1 : ℝ) ^ 2 - ((3 / 4 : ℝ) ^ 2 - 1 / 2) = 15 / 4 ^ 2 := by norm_num
    have hsqrt : Real.sqrt (15 / 4 ^ 2) = Real.sqrt 15 / 4 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    have hsq15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    rw [h15, hsqrt]
    linear_combination (Real.pi / 16) * hsq15
  · exact kiselevRadEntropy_strictMono_alpha (by norm_num) (by norm_num) (by norm_num)
  · rw [kiselevRadEntropy_def]
    norm_num
    ring

/-- Benchmark dust entropy at `M = 1`, `Q = 3 / 4`, `α = 1 / 2`:
`S^dust(1, 3 / 4, 1 / 2) = 81π / 16`, strictly exceeding `S^dust(1, 3 / 4, 0)`, with extremal
mass-slice threshold `S^dust(1 / 2, 3 / 4, 1 / 2) = 9π / 16`. -/
theorem kiselevDustEntropy_benchmark_half_alpha :
    kiselevDustEntropy 1 (3 / 4) (1 / 2) = 81 * Real.pi / 16 ∧
      kiselevDustEntropy 1 (3 / 4) 0 < kiselevDustEntropy 1 (3 / 4) (1 / 2) ∧
      kiselevDustEntropy (1 / 2) (3 / 4) (1 / 2) = 9 * Real.pi / 16 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [kiselevDustEntropy_eq_bekensteinHawkingEntropy,
      kiselevDustHorizons_benchmark_half_alpha.1, bekensteinHawkingEntropy_eq]
    ring
  · exact kiselevDustEntropy_strictMono_alpha (by norm_num) (by norm_num) (by norm_num)
  · rw [kiselevDustEntropy_def]
    norm_num
    ring

/-- Benchmark dust charge-slice evaluations at `M = 1`, `α = 1 / 2`: uncharged peak `25π / 4` at
`Q = 0`, `α`-corrected value `(π / 16) (5 + √17)² > 4π` at `Q = √(1 / 2)`, and extremal residual
value `25π / 16` at `Q = 5 / 4`. -/
theorem kiselevDustEntropy_charge_slice_benchmark :
    kiselevDustEntropy 1 0 (1 / 2) = 25 * Real.pi / 4 ∧
      kiselevDustEntropy 1 (Real.sqrt (1 / 2)) (1 / 2) =
        (Real.pi / 16) * (5 + Real.sqrt 17) ^ 2 ∧
      4 * Real.pi < kiselevDustEntropy 1 (Real.sqrt (1 / 2)) (1 / 2) ∧
      kiselevDustEntropy 1 (5 / 4) (1 / 2) = 25 * Real.pi / 16 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [kiselevDustEntropy_zero_charge (by norm_num)]
    ring
  · rw [kiselevDustEntropy_sqrt_alpha (by norm_num)]
    have h17 : (2 * (1 : ℝ) + 1 / 2) ^ 2 - 4 * (1 / 2) = 17 / 2 ^ 2 := by norm_num
    have hsqrt : Real.sqrt (17 / 2 ^ 2) = Real.sqrt 17 / 2 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h17, hsqrt]
    ring
  · have h := four_pi_mul_sq_lt_kiselevDustEntropy_sqrt_alpha (M := 1) (α := 1 / 2)
      (by norm_num) (by norm_num)
    simpa using h
  · rw [kiselevDustEntropy_def]
    norm_num
    ring

end Papers.arxiv_2510_07263

end
