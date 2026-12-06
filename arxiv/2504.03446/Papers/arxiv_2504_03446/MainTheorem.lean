module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Lebowitz-Lockard, "On a theorem of
   Erdős and Loxton", arXiv:2504.03446v1, https://arxiv.org/abs/2504.03446v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.ErdosLoxton
public import PaperLib.NumberTheory.ArithmeticFunction.Kalmar.Constant
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2504_03446.BoundsAndGrowth
public import Papers.arxiv_2504_03446.PrefixSeries
public import Papers.arxiv_2504_03446.PrefixTruncation

import PaperLib.NumberTheory.ArithmeticFunction.Kalmar.Asymptotics
import Papers.arxiv_2504_03446.Bijection
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.Basic

/-!
# The Erdős–Loxton Constant, Theorem 3, Corollary 4, and Theorem 2

Formalizes the main theorems of Noah Lebowitz-Lockard, *On a theorem of Erdős and Loxton*
(`arXiv:2504.03446v1`):
- **Prefix bounds & Erdős–Loxton constant**: `lowerBound k`, `upperBound k`, `middleBound k`,
  cross-level compatibility `lowerBound k ≤ upperBound m`, and `erdosLoxtonConst` ($c > 0$);
- **Theorem 3**: `lowerBound k ≤ c ≤ upperBound k` for all $k \ge 1$ (together
  with the $k = 0$ crude Proposition 6 interval);
- **Corollary 4**: $c = \lim_{k \to \infty} \mathrm{middleBound}(k)$;
- **Theorem 2 & Section 3 instantiation**: unconditional proof (under standard Lean axioms) that
  $B(x) \sim (c / 2) x^\rho$ and $A(x) \sim c x^\rho$ (`theorem_2_asymptotic`), paired with the
  published Erdős–Loxton $\Omega$-theorem (`theorem_2_omega`) and concrete Section 3 running-maximum
  bounds (`running_max_instantiation`);
- **Section 1 & 2 $k = 1$ closed forms**: exact evaluations `lowerBound_one_eq` and
  `upperBound_one_eq`.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2504_03446

/-! ### 1. Level-`k` bounds and cross-level compatibility -/

/-- Level-`k` lower bound `-2 / (ρ ζ'(ρ)) * ∑' d : RatioTuple k, (2 + S(d)) ^ (-ρ)`. -/
noncomputable def lowerBound (k : ℕ) : ℝ :=
  (-2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
    ∑' d : RatioTuple k, (2 + prefixProdSum d) ^ (-Real.kalmarConstant)

/-- Level-`k` upper bound `-2 / (ρ ζ'(ρ)) * ∑' d : RatioTuple k, (1 + S(d)) ^ (-ρ)`. -/
noncomputable def upperBound (k : ℕ) : ℝ :=
  (-2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
    ∑' d : RatioTuple k, (1 + prefixProdSum d) ^ (-Real.kalmarConstant)

/-- Unshifted level-`k` prefix series `-2 / (ρ ζ'(ρ)) * ∑' d : RatioTuple k, S(d) ^ (-ρ)`. -/
noncomputable def middleBound (k : ℕ) : ℝ :=
  (-2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
    ∑' d : RatioTuple k, (prefixProdSum d) ^ (-Real.kalmarConstant)

/-- Unfolded equality for `lowerBound`. -/
theorem lowerBound_def (k : ℕ) :
    lowerBound k =
      (-2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
        ∑' d : RatioTuple k, (2 + prefixProdSum d) ^ (-Real.kalmarConstant) := by rfl

/-- Unfolded equality for `upperBound`. -/
theorem upperBound_def (k : ℕ) :
    upperBound k =
      (-2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
        ∑' d : RatioTuple k, (1 + prefixProdSum d) ^ (-Real.kalmarConstant) := by rfl

/-- Unfolded equality for `middleBound`. -/
theorem middleBound_def (k : ℕ) :
    middleBound k =
      (-2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
        ∑' d : RatioTuple k, (prefixProdSum d) ^ (-Real.kalmarConstant) := by rfl

private lemma neg_two_div_eq_two_mul_kalmarAsympConst :
    -2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re) =
      2 * Real.kalmarAsympConst := by
  rw [Real.kalmarAsympConst_def]
  ring

private lemma neg_two_div_pos :
    0 < -2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re) := by
  rw [neg_two_div_eq_two_mul_kalmarAsympConst]
  exact mul_pos two_pos Real.kalmarAsympConst_pos

/-- Positivity of `lowerBound k` for `k ≥ 1`. -/
theorem lowerBound_pos {k : ℕ} (hk : 1 ≤ k) : 0 < lowerBound k := by
  rw [lowerBound_def]
  exact mul_pos neg_two_div_pos
    (tsum_add_prefixProdSum_rpow_neg_pos hk (by norm_num : (0 : ℝ) ≤ 2))

/-- Strict upper bound `upperBound k < -2 / (ρ ζ'(ρ))` for `k ≥ 1`. -/
theorem upperBound_lt_neg_two_div {k : ℕ} (hk : 1 ≤ k) :
    upperBound k <
      -2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re) := by
  rw [upperBound_def]
  have h1 := tsum_add_prefixProdSum_rpow_neg_lt_one hk zero_lt_one
  nlinarith [neg_two_div_pos]

/-- Cross-level compatibility: `lowerBound k ≤ upperBound m` for all `k, m ≥ 1`. -/
theorem lowerBound_le_upperBound {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    lowerBound k ≤ upperBound m := by
  suffices h : ∀ ε > (0 : ℝ), lowerBound k / 2 - ε ≤ upperBound m / 2 + ε by
    have hle : lowerBound k / 2 ≤ upperBound m / 2 :=
      le_of_forall_pos_lt_add fun ε hε ↦ by
        have := h (ε / 3) (by positivity)
        linarith
    linarith
  intro ε hε
  have hev1 := strictDivisorChainSum_div_rpow_eventually_between hk hε
  have hev2 := strictDivisorChainSum_div_rpow_eventually_between hm hε
  rcases (hev1.and hev2).exists with ⟨w, hk_ev, hm_ev⟩
  have hlo : lowerBound k / 2 - ε ≤ Nat.strictDivisorChainSum w / w ^ Real.kalmarConstant := by
    have heq : lowerBound k / 2 =
        (-1 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
          ∑' d : RatioTuple k, (2 + prefixProdSum d) ^ (-Real.kalmarConstant) := by
      rw [lowerBound_def]; ring
    linarith [hk_ev.1]
  have hhi : Nat.strictDivisorChainSum w / w ^ Real.kalmarConstant ≤ upperBound m / 2 + ε := by
    have heq : upperBound m / 2 =
        (-1 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
          ∑' d : RatioTuple m, (1 + prefixProdSum d) ^ (-Real.kalmarConstant) := by
      rw [upperBound_def]; ring
    linarith [hm_ev.2]
  exact hlo.trans hhi

/-- Ratio inequality `upperBound k < (1 + 2 ^ (-k)) ^ ρ * lowerBound k` for `k ≥ 1`. -/
theorem upperBound_lt_mul_lowerBound {k : ℕ} (hk : 1 ≤ k) :
    upperBound k < (1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant * lowerBound k := by
  rw [upperBound_def, lowerBound_def]
  have hlt := tsum_one_add_lt_mul_tsum_two_add hk
  calc
    (-2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
        ∑' d : RatioTuple k, (1 + prefixProdSum d) ^ (-Real.kalmarConstant)
        < (-2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
          ((1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant *
            ∑' d : RatioTuple k, (2 + prefixProdSum d) ^ (-Real.kalmarConstant)) :=
          mul_lt_mul_of_pos_left hlt neg_two_div_pos
    _ = (1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant *
          ((-2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
            ∑' d : RatioTuple k, (2 + prefixProdSum d) ^ (-Real.kalmarConstant)) := by
          ring

/-- Strict monotonicity `upperBound k < middleBound k` for `k ≥ 1`. -/
theorem upperBound_lt_middleBound {k : ℕ} (hk : 1 ≤ k) : upperBound k < middleBound k := by
  rw [upperBound_def, middleBound_def]
  have hsumm1 := summable_add_prefixProdSum_rpow_neg hk zero_le_one
  have hsumm0 : Summable (fun d : RatioTuple k ↦ (prefixProdSum d) ^ (-Real.kalmarConstant)) := by
    simpa using summable_add_prefixProdSum_rpow_neg hk le_rfl
  have hρ_neg : -Real.kalmarConstant < 0 :=
    neg_neg_iff_pos.2 (zero_lt_one.trans Real.one_lt_kalmarConstant)
  have hpt :
      ∀ d : RatioTuple k,
        (1 + prefixProdSum d) ^ (-Real.kalmarConstant) <
          (prefixProdSum d) ^ (-Real.kalmarConstant) := fun d ↦
    Real.rpow_lt_rpow_of_neg (prefixProdSum_pos hk d) (by linarith) hρ_neg
  let d₀ : RatioTuple k := fun _ ↦ ⟨2, by decide⟩
  exact mul_lt_mul_of_pos_left
    (hsumm1.tsum_lt_tsum (fun d ↦ (hpt d).le) (hpt d₀) hsumm0) neg_two_div_pos

/-- Ratio inequality `middleBound k < (1 + 2 ^ (-k)) ^ ρ * upperBound k` for `k ≥ 1`. -/
theorem middleBound_lt_mul_upperBound {k : ℕ} (hk : 1 ≤ k) :
    middleBound k < (1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant * upperBound k := by
  rw [middleBound_def, upperBound_def]
  have hlt := tsum_zero_add_lt_mul_tsum_one_add hk
  calc
    (-2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
        ∑' d : RatioTuple k, (prefixProdSum d) ^ (-Real.kalmarConstant)
        < (-2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
          ((1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant *
            ∑' d : RatioTuple k, (1 + prefixProdSum d) ^ (-Real.kalmarConstant)) :=
          mul_lt_mul_of_pos_left hlt neg_two_div_pos
    _ = (1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant *
          ((-2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
            ∑' d : RatioTuple k, (1 + prefixProdSum d) ^ (-Real.kalmarConstant)) := by
          ring

/-! ### 2. The Erdős–Loxton constant and its two-sided bounds -/

/-- The Erdős–Loxton asymptotic constant `c` satisfying `A(x) ~ c * x ^ ρ`, defined as the
supremum of the convergent prefix lower bounds `lowerBound k` over `k ≥ 1`. -/
noncomputable def erdosLoxtonConst : ℝ :=
  ⨆ k : {k : ℕ // 1 ≤ k}, lowerBound k.1

/-- Unfolded equality for `erdosLoxtonConst`. -/
theorem erdosLoxtonConst_def :
    erdosLoxtonConst = ⨆ k : {k : ℕ // 1 ≤ k}, lowerBound k.1 := by rfl

private lemma bddAbove_lowerBound :
    BddAbove (Set.range fun k : {k : ℕ // 1 ≤ k} ↦ lowerBound k.1) :=
  ⟨upperBound 1, Set.forall_mem_range.2 fun k ↦ lowerBound_le_upperBound k.2 le_rfl⟩

/-- Every level-`k` lower bound (`k ≥ 1`) is at most `erdosLoxtonConst`. -/
theorem lowerBound_le_erdosLoxtonConst {k : ℕ} (hk : 1 ≤ k) :
    lowerBound k ≤ erdosLoxtonConst := by
  rw [erdosLoxtonConst_def]
  exact le_ciSup bddAbove_lowerBound ⟨k, hk⟩

/-- Every level-`k` upper bound (`k ≥ 1`) is at least `erdosLoxtonConst`. -/
theorem erdosLoxtonConst_le_upperBound {k : ℕ} (hk : 1 ≤ k) :
    erdosLoxtonConst ≤ upperBound k := by
  rw [erdosLoxtonConst_def]
  exact ciSup_le fun m ↦ lowerBound_le_upperBound m.2 hk

/-- Two-sided level-`k` bounds on `erdosLoxtonConst` for every positive integer `k`. -/
theorem theorem_3_main {k : ℕ} (hk : 1 ≤ k) :
    lowerBound k ≤ erdosLoxtonConst ∧ erdosLoxtonConst ≤ upperBound k :=
  ⟨lowerBound_le_erdosLoxtonConst hk, erdosLoxtonConst_le_upperBound hk⟩

/-- Positivity of the Erdős–Loxton constant `erdosLoxtonConst`. -/
theorem erdosLoxtonConst_pos : 0 < erdosLoxtonConst :=
  (lowerBound_pos le_rfl).trans_le (lowerBound_le_erdosLoxtonConst le_rfl)

/-- Strict upper bound `erdosLoxtonConst < -2 / (ρ ζ'(ρ))`. -/
theorem erdosLoxtonConst_lt_neg_two_div :
    erdosLoxtonConst <
      -2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re) :=
  (erdosLoxtonConst_le_upperBound le_rfl).trans_lt (upperBound_lt_neg_two_div le_rfl)

/-! ### 3. Limits in `k` and asymptotics of `B(x)` and `A(x)` -/

private lemma tendsto_ratio_factor :
    Tendsto (fun k : ℕ ↦ (1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant) atTop (𝓝 1) := by
  have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hbase : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / (2 : ℝ) ^ k) atTop (𝓝 1) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.add hpow
    rw [add_zero] at h1
    exact h1.congr fun k ↦ by simp [one_div]
  simpa using hbase.rpow_const (Or.inl one_ne_zero)

/-- Convergence `lowerBound k → erdosLoxtonConst` as `k → ∞`. -/
theorem tendsto_lowerBound : Tendsto lowerBound atTop (𝓝 erdosLoxtonConst) := by
  have hup :
      Tendsto (fun k : ℕ ↦ erdosLoxtonConst / (1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant)
        atTop (𝓝 erdosLoxtonConst) := by
    have h1 := (tendsto_const_nhds (x := erdosLoxtonConst)).div tendsto_ratio_factor one_ne_zero
    rw [div_one] at h1
    exact h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hup tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hfac_pos : 0 < (1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant :=
      Real.rpow_pos_of_pos (by positivity) _
    rw [div_le_iff₀ hfac_pos, mul_comm]
    exact (erdosLoxtonConst_le_upperBound hk).trans (upperBound_lt_mul_lowerBound hk).le
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact lowerBound_le_erdosLoxtonConst hk

/-- Convergence `upperBound k → erdosLoxtonConst` as `k → ∞`. -/
theorem tendsto_upperBound : Tendsto upperBound atTop (𝓝 erdosLoxtonConst) := by
  have hhi :
      Tendsto (fun k : ℕ ↦ (1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant * erdosLoxtonConst)
        atTop (𝓝 erdosLoxtonConst) := by
    simpa using tendsto_ratio_factor.mul tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact erdosLoxtonConst_le_upperBound hk
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hfac_nonneg : 0 ≤ (1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant :=
      Real.rpow_nonneg (by positivity) _
    exact (upperBound_lt_mul_lowerBound hk).le.trans
      (mul_le_mul_of_nonneg_left (lowerBound_le_erdosLoxtonConst hk) hfac_nonneg)

/-- Unshifted prefix limit: `middleBound k → erdosLoxtonConst` as `k → ∞`. -/
theorem corollary_4_limit : Tendsto middleBound atTop (𝓝 erdosLoxtonConst) := by
  have hhi :
      Tendsto (fun k : ℕ ↦ (1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant * upperBound k)
        atTop (𝓝 erdosLoxtonConst) := by
    simpa using tendsto_ratio_factor.mul tendsto_upperBound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_upperBound hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact (upperBound_lt_middleBound hk).le
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact (middleBound_lt_mul_upperBound hk).le

/-- Exact `limUnder` identity for `erdosLoxtonConst` from the unshifted prefix limit. -/
theorem corollary_4_eq_limUnder : erdosLoxtonConst = limUnder atTop middleBound :=
  corollary_4_limit.limUnder_eq.symm

/-- Asymptotic formula `B(x) / x ^ ρ → erdosLoxtonConst / 2` as `x → ∞`. -/
theorem tendsto_B_div_rpow_const :
    Tendsto (fun x : ℝ ↦ Nat.strictDivisorChainSum x / x ^ Real.kalmarConstant)
      atTop (𝓝 (erdosLoxtonConst / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlo_lim : Tendsto (fun k : ℕ ↦ lowerBound k / 2) atTop (𝓝 (erdosLoxtonConst / 2)) :=
    tendsto_lowerBound.div_const 2
  have hhi_lim : Tendsto (fun k : ℕ ↦ upperBound k / 2) atTop (𝓝 (erdosLoxtonConst / 2)) :=
    tendsto_upperBound.div_const 2
  have hev_k :
      ∀ᶠ k : ℕ in atTop,
        1 ≤ k ∧
          erdosLoxtonConst / 2 - ε / 2 < lowerBound k / 2 ∧
          upperBound k / 2 < erdosLoxtonConst / 2 + ε / 2 :=
    (eventually_ge_atTop 1).and
      ((hlo_lim.eventually (eventually_gt_nhds (by linarith))).and
        (hhi_lim.eventually (eventually_lt_nhds (by linarith))))
  rcases hev_k.exists with ⟨k, hk1, hk_lo, hk_hi⟩
  have hbtw := strictDivisorChainSum_div_rpow_eventually_between hk1 (half_pos hε)
  rcases eventually_atTop.1 hbtw with ⟨X₀, hX₀⟩
  refine ⟨X₀, fun x hx ↦ ?_⟩
  rcases hX₀ x hx with ⟨hbx_lo, hbx_hi⟩
  have hlo_eq :
      lowerBound k / 2 =
        (-1 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
          ∑' d : RatioTuple k, (2 + prefixProdSum d) ^ (-Real.kalmarConstant) := by
    rw [lowerBound_def]; ring
  have hhi_eq :
      upperBound k / 2 =
        (-1 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
          ∑' d : RatioTuple k, (1 + prefixProdSum d) ^ (-Real.kalmarConstant) := by
    rw [upperBound_def]; ring
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Ratio form of the strict divisor-chain asymptotic:
`B(x) / ((erdosLoxtonConst / 2) * x ^ ρ) → 1` as `x → ∞`. -/
theorem tendsto_B_div_rpow :
    Tendsto
      (fun x : ℝ ↦
        Nat.strictDivisorChainSum x / ((erdosLoxtonConst / 2) * x ^ Real.kalmarConstant))
      atTop (𝓝 1) := by
  have hc2_pos : 0 < erdosLoxtonConst / 2 := half_pos erdosLoxtonConst_pos
  have h := tendsto_B_div_rpow_const.div_const (erdosLoxtonConst / 2)
  rw [div_self hc2_pos.ne'] at h
  exact h.congr fun x ↦ by rw [div_div, mul_comm (x ^ Real.kalmarConstant) _]

/-- Asymptotic formula `A(x) / x ^ ρ → erdosLoxtonConst` as `x → ∞`. -/
theorem tendsto_A_div_rpow_const :
    Tendsto (fun x : ℝ ↦ Nat.distinctDivisorChainSum x / x ^ Real.kalmarConstant)
      atTop (𝓝 erdosLoxtonConst) := by
  have hx1_ratio : Tendsto (fun x : ℝ ↦ (x - 1) ^ Real.kalmarConstant / x ^ Real.kalmarConstant)
      atTop (𝓝 1) := by
    have hdiv : Tendsto (fun x : ℝ ↦ (x - 1) / x) atTop (𝓝 (1 : ℝ)) := by
      have h0 : Tendsto (fun x : ℝ ↦ (1 : ℝ) - 1 / x) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne']
    have hr : Tendsto (fun x : ℝ ↦ ((x - 1) / x) ^ Real.kalmarConstant) atTop
        (𝓝 ((1 : ℝ) ^ Real.kalmarConstant)) :=
      hdiv.rpow_const (Or.inl one_ne_zero)
    refine (by simpa using hr : Tendsto (fun x : ℝ ↦ ((x - 1) / x) ^ Real.kalmarConstant)
      atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    rw [Real.div_rpow (by linarith) (by linarith)]
  have hB_shift :
      Tendsto (fun x : ℝ ↦ Nat.strictDivisorChainSum (x - 1) / x ^ Real.kalmarConstant)
        atTop (𝓝 (erdosLoxtonConst / 2)) := by
    have ht_sub : Tendsto (fun x : ℝ ↦ x - 1) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨b + 1, fun _ h ↦ by linarith⟩
    have h1 := tendsto_B_div_rpow_const.comp ht_sub
    have h2 := h1.mul hx1_ratio
    rw [mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    dsimp only [Function.comp_def]
    have hxp : (x - 1) ^ Real.kalmarConstant ≠ 0 :=
      (Real.rpow_pos_of_pos (by linarith) _).ne'
    field_simp [hxp]
  have h1_term : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x ^ Real.kalmarConstant) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_rpow_atTop (zero_lt_one.trans Real.one_lt_kalmarConstant))
  have hsum := (tendsto_B_div_rpow_const.add hB_shift).add h1_term
  have hlim_eq : erdosLoxtonConst / 2 + erdosLoxtonConst / 2 + 0 = erdosLoxtonConst := by ring
  rw [hlim_eq] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Nat.distinctDivisorChainSum_eq_strict hx]
  ring

/-- Ratio form of the distinct divisor-chain asymptotic:
`A(x) / (erdosLoxtonConst * x ^ ρ) → 1` as `x → ∞`. -/
theorem tendsto_A_div_rpow :
    Tendsto
      (fun x : ℝ ↦ Nat.distinctDivisorChainSum x / (erdosLoxtonConst * x ^ Real.kalmarConstant))
      atTop (𝓝 1) := by
  have h := tendsto_A_div_rpow_const.div_const erdosLoxtonConst
  rw [div_self erdosLoxtonConst_pos.ne'] at h
  exact h.congr fun x ↦ by rw [div_div, mul_comm (x ^ Real.kalmarConstant) _]

/-- First part of Erdős–Loxton's asymptotic theorem: there exists `c > 0` such that
`A(x) ~ c * x ^ ρ` as `x → ∞`, proved under standard Lean axioms. -/
theorem theorem_2_asymptotic :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun x : ℝ ↦ Nat.distinctDivisorChainSum x / (c * x ^ Real.kalmarConstant))
        atTop (𝓝 1) :=
  ⟨erdosLoxtonConst, erdosLoxtonConst_pos, tendsto_A_div_rpow⟩

/-- Full Erdős–Loxton theorem for `A(x)`: `A(x) ~ c * x ^ ρ` for some `c > 0` and no `ε > 0`
gives `A(x) - c * x ^ ρ = O(x ^ (ρ - ε))` (via
`PaperLib.Nat.not_exists_pos_distinctDivisorChainSum_sub_isBigO`). -/
theorem theorem_2_omega :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun x : ℝ ↦ Nat.distinctDivisorChainSum x / (c * x ^ Real.kalmarConstant))
        atTop (𝓝 1) ∧
      ¬ ∃ ε : ℝ, 0 < ε ∧
        (fun x : ℝ ↦ Nat.distinctDivisorChainSum x - c * x ^ Real.kalmarConstant) =O[atTop]
          fun x : ℝ ↦ x ^ (Real.kalmarConstant - ε) :=
  ⟨erdosLoxtonConst, erdosLoxtonConst_pos, tendsto_A_div_rpow,
    PaperLib.Nat.not_exists_pos_distinctDivisorChainSum_sub_isBigO erdosLoxtonConst⟩

/-- Explicit running-maximum bounds from Section 3 instantiated at `c = erdosLoxtonConst` under
standard Lean axioms. -/
theorem running_max_instantiation :
    ∀ ε > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      (1 - ε) * (erdosLoxtonConst * x ^ (Real.kalmarConstant - 1)) ≤
        (runningMaxDistinct ⌊x⌋₊ : ℝ) ∧
      (runningMaxDistinct ⌊x⌋₊ : ℝ) ≤
        (1 + ε) * (erdosLoxtonConst * x ^ Real.kalmarConstant) ∧
      (1 - ε) * ((erdosLoxtonConst / 2) * x ^ (Real.kalmarConstant - 1)) ≤
        (runningMaxStrict ⌊x⌋₊ : ℝ) ∧
      (runningMaxStrict ⌊x⌋₊ : ℝ) ≤
        (1 + ε) * ((erdosLoxtonConst / 2) * x ^ Real.kalmarConstant) :=
  running_max_bounds_of_tendsto erdosLoxtonConst_pos tendsto_A_div_rpow tendsto_B_div_rpow

/-! ### 4. Closed forms for `k = 0` and `k = 1` -/

/-- Closed form for `lowerBound 0`: `-2 / (2 ^ ρ * ρ * ζ'(ρ))`. -/
theorem lowerBound_zero_eq :
    lowerBound 0 =
      -2 / ((2 : ℝ) ^ Real.kalmarConstant * Real.kalmarConstant *
        (deriv riemannZeta (Real.kalmarConstant : ℂ)).re) := by
  have : Unique (RatioTuple 0) :=
    { default := Fin.elim0
      uniq := fun _ ↦ funext fun i ↦ i.elim0 }
  have hsum := hasSum_fintype
    (fun d : RatioTuple 0 ↦ (2 + prefixProdSum d) ^ (-Real.kalmarConstant))
  rw [Finset.univ_unique, Finset.sum_singleton] at hsum
  rw [lowerBound_def, hsum.tsum_eq]
  simp only [prefixProdSum_def, prefixProdSumNat_zero, Nat.cast_zero, add_zero,
    Real.rpow_neg two_pos.le]
  ring

/-- Closed form for `upperBound 0`: `-2 / (ρ * ζ'(ρ))`. -/
theorem upperBound_zero_eq :
    upperBound 0 =
      -2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re) := by
  have : Unique (RatioTuple 0) :=
    { default := Fin.elim0
      uniq := fun _ ↦ funext fun i ↦ i.elim0 }
  have hsum := hasSum_fintype
    (fun d : RatioTuple 0 ↦ (1 + prefixProdSum d) ^ (-Real.kalmarConstant))
  rw [Finset.univ_unique, Finset.sum_singleton] at hsum
  rw [upperBound_def, hsum.tsum_eq]
  simp [prefixProdSum_def, prefixProdSumNat_zero]

/-- Proposition 6 crude bounds for `erdosLoxtonConst`: `lowerBound 0 ≤ c ≤ upperBound 0`. -/
theorem theorem_3_zero :
    lowerBound 0 ≤ erdosLoxtonConst ∧ erdosLoxtonConst ≤ upperBound 0 := by
  have hG_lo :
      Tendsto (fun x : ℝ ↦ Real.kalmarSum (x / 2) / x ^ Real.kalmarConstant)
        atTop (𝓝 (Real.kalmarAsympConst * (2 : ℝ) ^ (-Real.kalmarConstant))) := by
    have h1 := (Real.tendsto_rpow_inv_mul_kalmarSum.comp
      (tendsto_id.atTop_div_const two_pos)).const_mul ((2 : ℝ) ^ (-Real.kalmarConstant))
    rw [mul_comm] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_def, id_eq]
    rw [Real.div_rpow hx.le two_pos.le, Real.rpow_neg two_pos.le, inv_div]
    field_simp
  have hlo : Real.kalmarAsympConst * (2 : ℝ) ^ (-Real.kalmarConstant) ≤ erdosLoxtonConst / 2 :=
    le_of_tendsto_of_tendsto hG_lo tendsto_B_div_rpow_const (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_le_div_of_nonneg_right (proposition_6 x).1 (Real.rpow_pos_of_pos hx _).le)
  have hhi : erdosLoxtonConst / 2 ≤ Real.kalmarAsympConst :=
    le_of_tendsto_of_tendsto tendsto_B_div_rpow_const Real.tendsto_rpow_inv_mul_kalmarSum (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      refine (div_le_div_of_nonneg_right (proposition_6 x).2
        (Real.rpow_pos_of_pos hx _).le).trans_eq ?_
      rw [div_eq_mul_inv, mul_comm])
  have hlo_eq : lowerBound 0 = 2 * (Real.kalmarAsympConst * (2 : ℝ) ^ (-Real.kalmarConstant)) := by
    rw [lowerBound_zero_eq, Real.kalmarAsympConst_def, Real.rpow_neg two_pos.le]
    ring
  have hhi_eq : upperBound 0 = 2 * Real.kalmarAsympConst := by
    rw [upperBound_zero_eq, Real.kalmarAsympConst_def]
    ring
  constructor <;> linarith

private def ratioTupleOneEquiv : RatioTuple 1 ≃ ℕ where
  toFun d := (d 0).1 - 2
  invFun n := fun _ ↦ ⟨n + 2, by omega⟩
  left_inv d := by
    ext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have hd := (d 0).2
    dsimp only
    omega
  right_inv _ := by dsimp only; omega

private lemma prefixProdSum_ratioTuple_one (n : ℕ) :
    prefixProdSum (ratioTupleOneEquiv.symm n) = (n : ℝ) + 2 := by
  have hnat : prefixProdNat (ratioTupleOneEquiv.symm n) = n + 2 := by
    rw [prefixProdNat_def, Fin.prod_univ_one]
    rfl
  rw [prefixProdSum_def, prefixProdSumNat_succ, prefixProdSumNat_zero, zero_add, hnat]
  push_cast
  ring

private lemma tsum_nat_add_three_rpow_neg :
    ∑' n : ℕ, ((n + 3 : ℕ) : ℝ) ^ (-Real.kalmarConstant) =
      1 - (2 : ℝ) ^ (-Real.kalmarConstant) := by
  have hhas := Real.hasSum_nat_rpow_neg_kalmarConstant_sub_one
  have hsplit := hhas.summable.tsum_eq_zero_add
  rw [hhas.tsum_eq] at hsplit
  have h0 : (((0 + 2 : ℕ) : ℝ) ^ (-Real.kalmarConstant)) = (2 : ℝ) ^ (-Real.kalmarConstant) := by
    norm_num
  rw [h0] at hsplit
  have hshift :
      ∑' n : ℕ, (((n + 1 + 2 : ℕ) : ℝ) ^ (-Real.kalmarConstant)) =
        ∑' n : ℕ, ((n + 3 : ℕ) : ℝ) ^ (-Real.kalmarConstant) :=
    tsum_congr fun n ↦ by rw [show n + 1 + 2 = n + 3 by omega]
  linarith

/-- Closed form for `upperBound 1`: `-2 (1 - 2 ^ (-ρ)) / (ρ ζ'(ρ))`. -/
theorem upperBound_one_eq :
    upperBound 1 =
      (-2 * (1 - (2 : ℝ) ^ (-Real.kalmarConstant))) /
        (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re) := by
  rw [upperBound_def]
  have hsum :
      (∑' d : RatioTuple 1, (1 + prefixProdSum d) ^ (-Real.kalmarConstant)) =
        ∑' n : ℕ, ((n + 3 : ℕ) : ℝ) ^ (-Real.kalmarConstant) := by
    rw [← ratioTupleOneEquiv.symm.tsum_eq
      (fun d : RatioTuple 1 ↦ (1 + prefixProdSum d) ^ (-Real.kalmarConstant))]
    refine tsum_congr fun n ↦ ?_
    rw [prefixProdSum_ratioTuple_one]
    congr 1
    push_cast
    ring
  rw [hsum, tsum_nat_add_three_rpow_neg]
  ring

/-- Closed form for `lowerBound 1`: `-2 (1 - 2 ^ (-ρ) - 3 ^ (-ρ)) / (ρ ζ'(ρ))`. -/
theorem lowerBound_one_eq :
    lowerBound 1 =
      (-2 * (1 - (2 : ℝ) ^ (-Real.kalmarConstant) - (3 : ℝ) ^ (-Real.kalmarConstant))) /
        (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re) := by
  rw [lowerBound_def]
  have hsumm3 : Summable fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ) ^ (-Real.kalmarConstant) :=
    (Real.hasSum_nat_rpow_neg_kalmarConstant_sub_one.summable.comp_injective
      (add_left_injective 1)).congr fun n ↦ by
        rw [Function.comp_apply, show n + 1 + 2 = n + 3 by omega]
  have hsplit := hsumm3.tsum_eq_zero_add
  rw [tsum_nat_add_three_rpow_neg] at hsplit
  have h0 : (((0 + 3 : ℕ) : ℝ) ^ (-Real.kalmarConstant)) = (3 : ℝ) ^ (-Real.kalmarConstant) := by
    norm_num
  rw [h0] at hsplit
  have hsum :
      (∑' d : RatioTuple 1, (2 + prefixProdSum d) ^ (-Real.kalmarConstant)) =
        ∑' n : ℕ, ((n + 1 + 3 : ℕ) : ℝ) ^ (-Real.kalmarConstant) := by
    rw [← ratioTupleOneEquiv.symm.tsum_eq
      (fun d : RatioTuple 1 ↦ (2 + prefixProdSum d) ^ (-Real.kalmarConstant))]
    refine tsum_congr fun n ↦ ?_
    rw [prefixProdSum_ratioTuple_one]
    congr 1
    push_cast
    ring
  rw [hsum, show ∑' n : ℕ, ((n + 1 + 3 : ℕ) : ℝ) ^ (-Real.kalmarConstant) =
      1 - (2 : ℝ) ^ (-Real.kalmarConstant) - (3 : ℝ) ^ (-Real.kalmarConstant) by linarith]
  ring

end Papers.arxiv_2504_03446
