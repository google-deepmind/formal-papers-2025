module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhizuo Chen, Theodore T. Allen,
   "Non-stationary and Varying-discounting Markov Decision Processes for Reinforcement
   Learning", arXiv:2511.17598 (v2), https://arxiv.org/abs/2511.17598. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17598.TRPOBound

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Section 4 Non-Vacuity Witnesses (Policy Gradient and TRPO Surrogate Improvement)

This module provides unconditional, non-degenerate non-vacuity witnesses for the main results of
Section 4 (`PolicyGradient.lean` and `TRPOBound.lean`) of Zhizuo Chen and Theodore T. Allen,
*Non-stationary and Varying-discounting Markov Decision Processes for Reinforcement Learning*
(`arXiv:2511.17598v2`), in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

On a concrete two-state, two-action Bernoulli-policy regular NVMDP (`bernoulliNVMDP`,
`bernoulliPolicy`), we prove:

1. `exists_witness_policyGradient`: jointly satisfies all hypotheses of Theorem 4.1
   (`hasDerivAt_stateValue_eq_integral_advantage`) with nonzero policy derivative (`= 1`) and
   nonzero value derivative (`= 2`).
2. `exists_witness_trpo_surrogate_mono`: jointly satisfies all hypotheses of
   `hasDerivAt_policyAdvantage_self` and `expected_stateValue_mono_of_surrogate_nonneg` with
   distinct policies `π ≠ π'`, strictly positive total-variation distance
   `0 < policyMaxTVDist π π' 0`, and strictly positive TRPO surrogate improvement
   `0 < D - C * α ^ 2`.
-/

public section

namespace Papers.arxiv_2511_17598

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Two-state, two-action Bernoulli NVMDP -/

section BernoulliModel

/-- Concrete regular NVMDP on `S = Bool`, `A = Bool` with identity transitions, reward `1` for
action `true` and `0` for action `false`, and constant discount rate `1 / 2`. -/
noncomputable def bernoulliNVMDP : NVMDP Bool Bool where
  transition _ s _ := PMF.pure s
  reward _ _ a _ := if a then 1 else 0
  discount _ _ _ _ := 1 / 2

private def clamp01 (θ : ℝ) : ℝ := max 0 (min 1 θ)

private lemma clamp01_eq_self {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : clamp01 θ = θ := by
  simp only [clamp01, min_eq_right h1, max_eq_right h0]

/-- Bernoulli action distribution on `Bool` assigning probability `clamp01 θ` to `true` and
`1 - clamp01 θ` to `false`. -/
noncomputable def bernoulliPMF (θ : ℝ) : PMF Bool :=
  PMF.ofFintype (fun a : Bool ↦ ENNReal.ofReal (if a then clamp01 θ else 1 - clamp01 θ)) (by
    rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
    have h0 : 0 ≤ clamp01 θ := le_max_left 0 _
    have h1 : clamp01 θ ≤ 1 := max_le zero_le_one (min_le_left 1 θ)
    rw [← ENNReal.ofReal_add h0 (sub_nonneg.2 h1)]; norm_num)

/-- Stationary parameterized Bernoulli policy on `Bool × Bool`. -/
noncomputable def bernoulliPolicy (θ : ℝ) : Policy Bool Bool := fun _ _ ↦ bernoulliPMF θ

/-- Derivative of `bernoulliPolicy` with respect to `θ` on `(0, 1)`. -/
def bernoulliPolicyDeriv (_ : ℝ) (_ : ℕ) (_ : Bool) (a : Bool) : ℝ := if a then 1 else -1

/-- Pointwise probability mass of `bernoulliPolicy θ` for `θ ∈ [0, 1]`. -/
theorem bernoulliPolicy_toReal {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (i : ℕ) (s a : Bool) :
    (bernoulliPolicy θ i s a).toReal = if a then θ else 1 - θ := by
  simp only [bernoulliPolicy, bernoulliPMF, PMF.ofFintype_apply, clamp01_eq_self h0 h1]
  cases a <;> simp [ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (sub_nonneg.2 h1)]

/-- `bernoulliNVMDP` is a regular NVMDP. -/
theorem isRegularNVMDP_bernoulliNVMDP : IsRegularNVMDP bernoulliNVMDP :=
  isRegularNVMDP_of_discount_lt_one (M := bernoulliNVMDP) (γ := 1 / 2)
    (fun _ _ _ _ ↦ by norm_num [bernoulliNVMDP])
    ⟨1, zero_lt_one, fun _ _ a _ ↦ by cases a <;> norm_num [bernoulliNVMDP]⟩
    (by norm_num) (by norm_num) (fun _ _ _ _ ↦ le_rfl)

private lemma bernoulliNVMDP_discountProd (traj : ℕ → Bool × Bool) (t i : ℕ) :
    discountProd bernoulliNVMDP traj t (t + i) = (1 / 2 : ℝ) ^ i := by
  rw [discountProd_def]; simp [bernoulliNVMDP]

private lemma bernoulliNVMDP_maxDiscountProd (t i : ℕ) :
    maxDiscountProd bernoulliNVMDP t (t + i) = (1 / 2 : ℝ) ^ i := by
  have hmd (j : ℕ) : maxDiscount bernoulliNVMDP j = 1 / 2 := by
    have hbdd : BddAbove (Set.range fun p : Bool × Bool × Bool ↦
        bernoulliNVMDP.discount j p.1 p.2.1 p.2.2) :=
      ⟨1 / 2, by rintro _ ⟨p, rfl⟩; exact le_rfl⟩
    exact le_antisymm (maxDiscount_le_of_nonneg (by norm_num) fun _ _ _ ↦ le_rfl)
      (discount_le_maxDiscount hbdd false false false)
  rw [maxDiscountProd_def]; simp [hmd]

/-- `bernoulliNVMDP` satisfies Assumption 4.1 (`HasTRPODiscountBound`) with explicit bound
`M_bd = 3` (exact series value `∑' i, i * (1 / 2) ^ i = 2 < 3`). -/
theorem hasTRPODiscountBound_bernoulliNVMDP :
    ∀ t : ℕ, Summable (fun i : ℕ ↦ (i : ℝ) * maxDiscountProd bernoulliNVMDP t (t + i)) ∧
      ∑' i : ℕ, (i : ℝ) * maxDiscountProd bernoulliNVMDP t (t + i) < 3 := by
  intro t; simp_rw [bernoulliNVMDP_maxDiscountProd]
  have hsum : HasSum (fun i : ℕ ↦ (i : ℝ) * (1 / 2 : ℝ) ^ i)
      ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ)) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num)
  exact ⟨hsum.summable, by rw [hsum.tsum_eq]; norm_num⟩

/-- Exact closed-form state value for `bernoulliPolicy θ`: $V^{\pi(\theta)}_t(s) = 2\theta$
for all $\theta \in [0, 1]$, $t \in \mathbb{N}$, and $s \in \mathrm{Bool}$. -/
theorem stateValue_bernoulliPolicy {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (t : ℕ) (s : Bool) :
    stateValue bernoulliNVMDP (bernoulliPolicy θ) t s = 2 * θ := by
  have hreg := isRegularNVMDP_bernoulliNVMDP
  have hstep (k : ℕ) :
      stateValue bernoulliNVMDP (bernoulliPolicy θ) k s =
        θ + (1 / 2 : ℝ) * stateValue bernoulliNVMDP (bernoulliPolicy θ) (k + 1) s := by
    rw [stateValue_eq_sum_actionValue hreg.nonnegDiscount hreg.boundedRewards
      hreg.boundedDiscountSum (bernoulliPolicy θ) k s]
    have hQ (a : Bool) :
        actionValue bernoulliNVMDP (bernoulliPolicy θ) k s a =
          (if a then (1 : ℝ) else 0) +
            (1 / 2 : ℝ) * stateValue bernoulliNVMDP (bernoulliPolicy θ) (k + 1) s := by
      rw [actionValue_eq_avgReward_add_sum hreg.nonnegDiscount hreg.boundedRewards
        hreg.boundedDiscountSum (bernoulliPolicy θ) k s a, avgReward_eq_sum]
      cases s <;> cases a <;> simp [bernoulliNVMDP]
    simp_rw [hQ, bernoulliPolicy_toReal h0 h1, Fintype.sum_bool]; simp; ring
  have hdiff (n : ℕ) :
      stateValue bernoulliNVMDP (bernoulliPolicy θ) t s - 2 * θ =
        (1 / 2 : ℝ) ^ n * (stateValue bernoulliNVMDP (bernoulliPolicy θ) (t + n) s - 2 * θ) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [ih, hstep (t + m), pow_succ, show t + m + 1 = t + (m + 1) by omega]; ring
  obtain ⟨B, _, hVbnd⟩ := hreg.exists_value_bound
  have hle (n : ℕ) :
      |stateValue bernoulliNVMDP (bernoulliPolicy θ) t s - 2 * θ| ≤
        (1 / 2 : ℝ) ^ n * (B + 2 * |θ|) := by
    rw [hdiff n, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |stateValue bernoulliNVMDP (bernoulliPolicy θ) (t + n) s - 2 * θ|
      _ ≤ |stateValue bernoulliNVMDP (bernoulliPolicy θ) (t + n) s| + |2 * θ| := abs_sub _ _
      _ ≤ B + 2 * |θ| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith [hVbnd.1 (bernoulliPolicy θ) (t + n) s]
  have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (B + 2 * |θ|)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const (B + 2 * |θ|)
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' htend hle))

/-- Exact advantage function for `bernoulliPolicy θ`:
$A^{\pi(\theta)}_t(s, a) = \mathbf{1}_{a = \mathrm{true}} - \theta$. -/
theorem advantage_bernoulliPolicy {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (t : ℕ) (s a : Bool) :
    advantage bernoulliNVMDP (bernoulliPolicy θ) t s a = (if a then (1 : ℝ) else 0) - θ := by
  have hreg := isRegularNVMDP_bernoulliNVMDP
  rw [advantage_apply, actionValue_eq_avgReward_add_sum hreg.nonnegDiscount hreg.boundedRewards
    hreg.boundedDiscountSum (bernoulliPolicy θ) t s a, avgReward_eq_sum]
  simp_rw [stateValue_bernoulliPolicy h0 h1]
  cases s <;> cases a <;> simp [bernoulliNVMDP] <;> ring

/-- Exact policy advantage between `bernoulliPolicy θ` and `bernoulliPolicy θ'`:
$D^{\pi(\theta), \pi(\theta')}_t(s) = 2(\theta' - \theta)$. -/
theorem policyAdvantage_bernoulliPolicy {θ θ' : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (h0' : 0 ≤ θ') (h1' : θ' ≤ 1) (t : ℕ) (s : Bool) :
    policyAdvantage bernoulliNVMDP (bernoulliPolicy θ) (bernoulliPolicy θ') t s =
      2 * (θ' - θ) := by
  rw [policyAdvantage_def]
  have hterm (i : ℕ) :
      (∫ ω, discountProd bernoulliNVMDP ω t (t + i) *
        (∑ a' : Bool, (bernoulliPolicy θ' (t + i) (ω (t + i)).1 a').toReal *
          advantage bernoulliNVMDP (bernoulliPolicy θ) (t + i) (ω (t + i)).1 a')
        ∂(trajMeasureFromState bernoulliNVMDP (bernoulliPolicy θ) t s)) =
      (1 / 2 : ℝ) ^ i * (θ' - θ) := by
    have hfn : (fun ω : TrajSpace Bool Bool ↦ discountProd bernoulliNVMDP ω t (t + i) *
        (∑ a' : Bool, (bernoulliPolicy θ' (t + i) (ω (t + i)).1 a').toReal *
          advantage bernoulliNVMDP (bernoulliPolicy θ) (t + i) (ω (t + i)).1 a')) =
        fun _ ↦ (1 / 2 : ℝ) ^ i * (θ' - θ) := funext fun ω ↦ by
      have hd : discountProd bernoulliNVMDP ω t (t + i) = (1 / 2 : ℝ) ^ i :=
        bernoulliNVMDP_discountProd ω t i
      rw [hd]
      simp_rw [bernoulliPolicy_toReal h0' h1', advantage_bernoulliPolicy h0 h1, Fintype.sum_bool]
      simp; ring
    rw [hfn, integral_const, probReal_univ, smul_eq_mul, one_mul]
  simp_rw [hterm]; rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Exact total-variation distance between `bernoulliPolicy θ` and `bernoulliPolicy θ'`. -/
theorem policyMaxTVDist_bernoulliPolicy {θ θ' : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (h0' : 0 ≤ θ') (h1' : θ' ≤ 1) (t : ℕ) :
    policyMaxTVDist (bernoulliPolicy θ) (bernoulliPolicy θ') t = |θ - θ'| := by
  have hpmf (j : ℕ) (x : Bool) :
      pmfTVDist (bernoulliPolicy θ j x) (bernoulliPolicy θ' j x) = |θ - θ'| := by
    rw [pmfTVDist_def, Fintype.sum_bool]
    simp only [bernoulliPolicy_toReal h0 h1, bernoulliPolicy_toReal h0' h1', ↓reduceIte,
      Bool.false_eq_true]
    rw [show (1 - θ) - (1 - θ') = -(θ - θ') by ring, abs_neg]; ring
  rw [policyMaxTVDist_def]; simp_rw [hpmf, ciSup_const]

private lemma hasDerivAt_bernoulliPolicy {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (i : ℕ) (s a : Bool) :
    HasDerivAt (fun x ↦ (bernoulliPolicy x i s a).toReal) (bernoulliPolicyDeriv θ i s a) θ := by
  have hev : (fun x ↦ (bernoulliPolicy x i s a).toReal) =ᶠ[𝓝 θ]
      fun x ↦ if a then x else 1 - x := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with x hx
    exact bernoulliPolicy_toReal hx.1.le hx.2.le i s a
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  cases a with
  | true => simpa [bernoulliPolicyDeriv] using hasDerivAt_id' θ
  | false => simpa [bernoulliPolicyDeriv] using (hasDerivAt_id' θ).const_sub (1 : ℝ)

private lemma hasDerivAt_stateValue_bernoulliPolicy_half :
    HasDerivAt (fun θ ↦ stateValue bernoulliNVMDP (bernoulliPolicy θ) 0 false) 2 (1 / 2 : ℝ) := by
  have hev : (fun θ ↦ stateValue bernoulliNVMDP (bernoulliPolicy θ) 0 false) =ᶠ[𝓝 (1 / 2 : ℝ)]
      fun θ ↦ 2 * θ := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by norm_num, by norm_num⟩ :
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)] with x hx
    exact stateValue_bernoulliPolicy hx.1.le hx.2.le 0 false
  exact HasDerivAt.congr_of_eventuallyEq
    (by simpa using (hasDerivAt_id' (1 / 2 : ℝ)).const_mul (2 : ℝ)) hev

end BernoulliModel

/-! ### Non-Vacuity Witnesses for Theorem 4.1 and Section 4.2 TRPO Improvement -/

section Witnesses

/-- **Non-vacuity witness for Theorem 4.1 (`PolicyGradient.lean`)**:
exhibits a regular two-state, two-action NVMDP and smooth Bernoulli policy family on
$U = (0, 1)$ at $\theta_0 = 1/2$ jointly satisfying all hypotheses of
`hasDerivAt_stateValue_eq_integral_advantage`, with nonzero policy derivative (`= 1`) and
nonzero value derivative (`= 2`). -/
theorem exists_witness_policyGradient :
    ∃ (M : NVMDP Bool Bool) (π : ℝ → Policy Bool Bool) (dπ : ℝ → ℕ → Bool → Bool → ℝ)
      (U : Set ℝ) (θ₀ D_B : ℝ),
      IsRegularNVMDP M ∧ IsOpen U ∧ θ₀ ∈ U ∧
      (∀ θ ∈ U, ∀ i s a, HasDerivAt (fun x ↦ (π x i s a).toReal) (dπ θ i s a) θ) ∧
      0 ≤ D_B ∧ (∀ θ ∈ U, ∀ i s a, |dπ θ i s a| ≤ D_B) ∧
      dπ θ₀ 0 false true = 1 ∧ dπ θ₀ 0 false true ≠ 0 ∧
      deriv (fun θ ↦ stateValue M (π θ) 0 false) θ₀ = 2 ∧
      deriv (fun θ ↦ stateValue M (π θ) 0 false) θ₀ ≠ 0 ∧
      HasDerivAt (fun θ ↦ stateValue M (π θ) 0 false)
        (∫ ω, (∑' i : ℕ, discountProd M ω 0 (0 + i) *
          advantage M (π θ₀) (0 + i) (ω (0 + i)).1 (ω (0 + i)).2 *
          (dπ θ₀ (0 + i) (ω (0 + i)).1 (ω (0 + i)).2 /
            (π θ₀ (0 + i) (ω (0 + i)).1 (ω (0 + i)).2).toReal))
          ∂(trajMeasureFromState M (π θ₀) 0 false)) θ₀ := by
  let U : Set ℝ := Set.Ioo (0 : ℝ) 1
  have hθ₀ : (1 / 2 : ℝ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hreg := isRegularNVMDP_bernoulliNVMDP
  have hπ : ∀ θ ∈ U, ∀ i s a,
      HasDerivAt (fun x ↦ (bernoulliPolicy x i s a).toReal) (bernoulliPolicyDeriv θ i s a) θ :=
    fun θ hθ ↦ hasDerivAt_bernoulliPolicy hθ
  have hd : ∀ θ ∈ U, ∀ i s a, |bernoulliPolicyDeriv θ i s a| ≤ 1 := fun _ _ _ _ a ↦ by
    cases a <;> norm_num [bernoulliPolicyDeriv]
  have hpg := hasDerivAt_stateValue_eq_integral_advantage hreg.nonnegDiscount hreg.boundedRewards
    hreg.boundedDiscountSum hreg.vanishingDiscountProd isOpen_Ioo hθ₀ hπ zero_le_one hd 0 false
  have hVd := hasDerivAt_stateValue_bernoulliPolicy_half.deriv
  exact ⟨bernoulliNVMDP, bernoulliPolicy, bernoulliPolicyDeriv, U, 1 / 2, 1, hreg, isOpen_Ioo,
    hθ₀, hπ, zero_le_one, hd, rfl, one_ne_zero, hVd, by rw [hVd]; norm_num, hpg⟩

/-- **Non-vacuity witness for Section 4.2 (`TRPOBound.lean`)**:
on `bernoulliNVMDP` with `R_B = 1`, `Γ_B = 2`, `M_bd = 3`, initial distribution
`ρ = PMF.pure false`, and distinct policies `π = bernoulliPolicy (1 / 2)` and
`π' = bernoulliPolicy (25 / 48)`, jointly satisfies all hypotheses of
`hasDerivAt_policyAdvantage_self` and `expected_stateValue_mono_of_surrogate_nonneg`, with
`π ≠ π'`, strictly positive TV distance `policyMaxTVDist π π' 0 = 1 / 48 > 0`, and strictly
positive TRPO surrogate improvement `D - C * α ^ 2 = 1 / 48 > 0`. -/
theorem exists_witness_trpo_surrogate_mono :
    ∃ (M : NVMDP Bool Bool) (ρ : PMF Bool) (π π' : Policy Bool Bool)
      (R_B Γ_B M_bd : ℝ),
      IsRegularNVMDP M ∧ HasTRPODiscountBound M ∧
      0 < R_B ∧ (∀ t s a s', |M.reward t s a s'| ≤ R_B) ∧
      0 < Γ_B ∧
      (∀ (traj : ℕ → Bool × Bool) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i))) ∧
      (∀ (traj : ℕ → Bool × Bool) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B) ∧
      0 < M_bd ∧
      (∀ t : ℕ, Summable (fun i : ℕ ↦ (i : ℝ) * maxDiscountProd M t (t + i)) ∧
        ∑' i : ℕ, (i : ℝ) * maxDiscountProd M t (t + i) < M_bd) ∧
      π ≠ π' ∧
      0 < policyMaxTVDist π π' 0 ∧
      0 < (∑ s : Bool, (ρ s).toReal * policyAdvantage M π π' 0 s) -
        (8 * Γ_B * R_B * M_bd) * (policyMaxTVDist π π' 0) ^ 2 ∧
      (∑ s : Bool, (ρ s).toReal * stateValue M π 0 s ≤
        ∑ s : Bool, (ρ s).toReal * stateValue M π' 0 s) ∧
      deriv (fun θ ↦ policyAdvantage M (bernoulliPolicy (1 / 2)) (bernoulliPolicy θ) 0 false)
        (1 / 2) = 2 := by
  let π := bernoulliPolicy (1 / 2); let π' := bernoulliPolicy (25 / 48)
  let ρ : PMF Bool := PMF.pure false
  have hreg := isRegularNVMDP_bernoulliNVMDP
  have hM := hasTRPODiscountBound_bernoulliNVMDP
  have hΓ_sum (traj : ℕ → Bool × Bool) (t : ℕ) :
      Summable (fun i : ℕ ↦ discountProd bernoulliNVMDP traj t (t + i)) := by
    simp_rw [bernoulliNVMDP_discountProd]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hΓ_le (traj : ℕ → Bool × Bool) (t : ℕ) :
      ∑' i : ℕ, discountProd bernoulliNVMDP traj t (t + i) ≤ 2 := by
    simp_rw [bernoulliNVMDP_discountProd]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hne : π ≠ π' := by
    intro heq
    have hval := congrArg (fun p : Policy Bool Bool ↦ (p 0 false true).toReal) heq
    simp only [π, π', bernoulliPolicy_toReal (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1), bernoulliPolicy_toReal (by norm_num : (0 : ℝ) ≤ 25 / 48)
      (by norm_num : (25 / 48 : ℝ) ≤ 1), ↓reduceIte] at hval
    norm_num at hval
  have htv : policyMaxTVDist π π' 0 = 1 / 48 := by
    rw [policyMaxTVDist_bernoulliPolicy (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hD (s : Bool) : policyAdvantage bernoulliNVMDP π π' 0 s = 1 / 24 := by
    rw [policyAdvantage_bernoulliPolicy (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hsurr : 0 < (∑ s : Bool, (ρ s).toReal * policyAdvantage bernoulliNVMDP π π' 0 s) -
      (8 * 2 * 1 * 3) * (policyMaxTVDist π π' 0) ^ 2 := by
    simp only [ρ, hD, htv, Fintype.sum_bool, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
    norm_num
  have hmono := expected_stateValue_mono_of_surrogate_nonneg hreg.nonnegDiscount (R_B := 1)
    zero_lt_one (fun _ _ a _ ↦ by cases a <;> norm_num [bernoulliNVMDP]) (Γ_B := 2) (by norm_num)
    hΓ_sum hΓ_le (M_bd := 3) (by norm_num) hM ρ π π' 0 hsurr.le
  have hD_deriv :
      deriv (fun θ ↦ policyAdvantage bernoulliNVMDP (bernoulliPolicy (1 / 2))
        (bernoulliPolicy θ) 0 false) (1 / 2) = 2 := by
    rw [deriv_policyAdvantage_self_eq_deriv_stateValue hreg.nonnegDiscount hreg.boundedRewards
      hreg.boundedDiscountSum hreg.vanishingDiscountProd isOpen_Ioo
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
      (fun θ hθ ↦ hasDerivAt_bernoulliPolicy hθ) zero_le_one
      (fun _ _ _ _ a ↦ by cases a <;> norm_num [bernoulliPolicyDeriv]) 0 false]
    exact hasDerivAt_stateValue_bernoulliPolicy_half.deriv
  exact ⟨bernoulliNVMDP, ρ, π, π', 1, 2, 3, hreg, hasTRPODiscountBound_iff.2 ⟨3, by norm_num, hM⟩,
    zero_lt_one, (fun _ _ a _ ↦ by cases a <;> norm_num [bernoulliNVMDP]), by norm_num, hΓ_sum,
    hΓ_le, by norm_num, hM, hne, by rw [htv]; norm_num, hsurr, hmono, hD_deriv⟩

end Witnesses

end Papers.arxiv_2511_17598
