module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Wheeler, "Function-coherent
   gambles", arXiv:2503.01855 (v2), https://arxiv.org/abs/2503.01855. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2503_01855.Representation

/-!
# Function-Coherent Intertemporal Discounting

This module formalizes Section 6 of Gregory Wheeler, *"Function-coherent gambles"*
(`arXiv:2503.01855v2`), covering effective utility `v(x, t) = u(D(t) x)`, preservation of
monotonicity and function-coherence under positive discount factors, time-translation invariance
of exponential discounting, and the six discounting regimes with their worked preference-reversal
and business-cycle examples:

1. Hyperbolic discounting `D_H(t) = 1 / (1 + k t)` (Section 6.1, Example 6.1),
2. Quasi-hyperbolic (`β`–`δ`) discounting (Section 6.2, Example 6.2),
3. Generalized hyperbolic discounting `D_G(t) = (1 + k t) ^ (-p)` (Section 6.3, Example 6.3),
4. Scale-dependent discounting `D_S(t, x) = D(t) ^ η(x)` and its derivative monotonicity criterion
   `1 + η'(x) x log(D(t)) > 0` (Section 6.4, Example 6.4),
5. State-dependent discounting `D_W(t, s) = exp(-r(s) t)` (Section 6.5, Example 6.5), and
6. Hybrid discounting `D_hyb(t) = λ D₁(t) + (1 - λ) D₂(t)` (Section 6.6, Example 6.6, Remark 6.1).

## Main declarations

- `Papers.arxiv_2503_01855.effectiveUtility`: effective utility `v(x, t) = u(D(t) x)`.
- `Papers.arxiv_2503_01855.IsTimeTranslationInvariant`,
  `Papers.arxiv_2503_01855.exponentialDiscount`,
  `Papers.arxiv_2503_01855.isTimeTranslationInvariant_exponentialDiscount`:
  exponential discounting benchmark and stationarity.
- `Papers.arxiv_2503_01855.hyperbolicDiscount`,
  `Papers.arxiv_2503_01855.hyperbolicInstantaneousRate`,
  `Papers.arxiv_2503_01855.strictAntiOn_hyperbolicInstantaneousRate`,
  `Papers.arxiv_2503_01855.example_hyperbolic_preference_reversal`: hyperbolic discounting,
  diminishing impatience, and Example 6.1.
- `Papers.arxiv_2503_01855.quasiHyperbolicDiscount`,
  `Papers.arxiv_2503_01855.quasiHyperbolicDiscount_future_ratio`,
  `Papers.arxiv_2503_01855.quasiHyperbolicPiecewiseFunctional`,
  `Papers.arxiv_2503_01855.example_quasiHyperbolic_commitment_savings`: quasi-hyperbolic
  discounting, future-period stationarity, and Example 6.2.
- `Papers.arxiv_2503_01855.generalizedHyperbolicDiscount`,
  `Papers.arxiv_2503_01855.tendsto_generalizedHyperbolicDiscount_exponential`,
  `Papers.arxiv_2503_01855.example_generalizedHyperbolic_investment_choice`: generalized
  hyperbolic discounting, exponential limit, and Example 6.3.
- `Papers.arxiv_2503_01855.scaleDependentDiscount`,
  `Papers.arxiv_2503_01855.hasDerivAt_scaleDependentEffectiveReward`,
  `Papers.arxiv_2503_01855.strictMonoOn_scaleDependentEffectiveReward_of_deriv_pos`,
  `Papers.arxiv_2503_01855.invLogScaling`,
  `Papers.arxiv_2503_01855.example_scaleDependent_magnitude_effect`: scale-dependent discounting
  calculus criterion and Example 6.4.
- `Papers.arxiv_2503_01855.stateDependentDiscount`,
  `Papers.arxiv_2503_01855.example_stateDependent_business_cycle`: state-dependent discounting
  and Example 6.5.
- `Papers.arxiv_2503_01855.hybridDiscount`,
  `Papers.arxiv_2503_01855.example_hybrid_mixed_time_preference`,
  `Papers.arxiv_2503_01855.not_timeTranslationInvariant_hyperbolic`,
  `Papers.arxiv_2503_01855.not_timeTranslationInvariant_generalizedHyperbolic`: hybrid discounting,
  Example 6.6, and non-stationarity (Remark 6.1).

## Source correspondence

Corresponds to `wheeler28.tex` (`arXiv:2503.01855v2`), Section 6:

- General effective utility `v(x, t) = u(D(t) x)` and `D_t` (`wheeler28.tex:266-286`):
  `effectiveUtility`, `strictMono_effectiveUtility_of_pos`,
  `isFunctionCoherent_effectiveAcceptanceSet`, `exponentialDiscount`,
  `isTimeTranslationInvariant_exponentialDiscount`.
- Hyperbolic discounting & Example 6.1 (`wheeler28.tex:288-373`): `hyperbolicDiscount`,
  `strictAntiOn_hyperbolicInstantaneousRate`, `hyperbolicStreamUtility`,
  `example_hyperbolic_preference_reversal`.
- Quasi-hyperbolic discounting & Example 6.2 (`wheeler28.tex:385-456`): `quasiHyperbolicDiscount`,
  `quasiHyperbolicDiscount_future_ratio`, `quasiHyperbolicPiecewiseFunctional`,
  `quasiHyperbolicPiecewiseFunctional_nonneg_iff`, `example_quasiHyperbolic_commitment_savings`.
- Generalized hyperbolic discounting & Example 6.3 (`wheeler28.tex:462-542`):
  `generalizedHyperbolicDiscount`, `generalizedHyperbolicDiscount_one_param`,
  `tendsto_generalizedHyperbolicDiscount_exponential`,
  `example_generalizedHyperbolic_investment_choice`.
- Scale-dependent discounting & Example 6.4 (`wheeler28.tex:549-602`): `scaleDependentDiscount`,
  `hasDerivAt_scaleDependentEffectiveReward`,
  `strictMonoOn_scaleDependentEffectiveReward_of_deriv_pos`, `invLogScaling`,
  `strictMonoOn_invLogScaleDependent_of_nonneg`, `example_scaleDependent_magnitude_effect`.
- State-dependent discounting & Example 6.5 (`wheeler28.tex:618-680`): `stateDependentDiscount`,
  `stateDependent_decreasing_in_rate`, `example_stateDependent_business_cycle`.
- Hybrid discounting, Example 6.6 & Remark 6.1 (`wheeler28.tex:684-782`): `hybridDiscount`,
  `example_hybrid_mixed_time_preference`, `not_timeTranslationInvariant_hyperbolic`,
  `not_timeTranslationInvariant_generalizedHyperbolic`.
-/

public section

open Filter Set Finset
open scoped Topology

namespace Papers.arxiv_2503_01855

section EffectiveUtility

/-- Effective intertemporal utility `v(x, t) = u(D(t) * x)` combining a discount factor `D(t)`
with a utility function `u : ℝ → V`. -/
@[nolint defsWithUnderscore]
def effectiveUtility {V : Type*} (u : ℝ → V) (D : ℝ → ℝ) (x t : ℝ) : V :=
  u (D t * x)

/-- Definitional equality for `effectiveUtility`. -/
lemma effectiveUtility_def {V : Type*} (u : ℝ → V) (D : ℝ → ℝ) (x t : ℝ) :
    effectiveUtility u D x t = u (D t * x) := by rfl

/-- Pointwise evaluation of `effectiveUtility`. -/
@[simp, grind =] lemma effectiveUtility_apply {V : Type*} (u : ℝ → V) (D : ℝ → ℝ) (x t : ℝ) :
    effectiveUtility u D x t = u (D t * x) := by rfl

/-- When `D t > 0` and `u` is strictly increasing, `x ↦ effectiveUtility u D x t` is strictly
increasing for each fixed delay `t`. -/
theorem strictMono_effectiveUtility_of_pos {V : Type*} [Preorder V] {u : ℝ → V}
    (hu : StrictMono u) {D : ℝ → ℝ} {t : ℝ} (hD : 0 < D t) :
    StrictMono (fun x ↦ effectiveUtility u D x t) := by
  intro x y hxy
  exact hu (mul_lt_mul_of_pos_left hxy hD)

/-- When `u` is continuous, `x ↦ effectiveUtility u D x t` is continuous for each fixed `t`. -/
theorem continuous_effectiveUtility {V : Type*} [TopologicalSpace V] {u : ℝ → V}
    (hu : Continuous u) (D : ℝ → ℝ) (t : ℝ) :
    Continuous (fun x ↦ effectiveUtility u D x t) :=
  hu.comp (continuous_const.mul continuous_id)

/-- Normalization at zero reward: `u 0 = 0 → effectiveUtility u D 0 t = 0`. -/
theorem effectiveUtility_zero {V : Type*} [Zero V] {u : ℝ → V} (hu₀ : u 0 = 0)
    (D : ℝ → ℝ) (t : ℝ) : effectiveUtility u D 0 t = 0 := by
  simp [effectiveUtility, hu₀]

/-- For any fixed delay `t` with `D t > 0`, the time-`t` acceptance set
`D_t = {x | 0 ≤ effectiveUtility u D x t}` is function-coherent whenever `u` is strictly
increasing and normalized. -/
theorem isFunctionCoherent_effectiveAcceptanceSet {V : Type*} [AddCommMonoid V] [Module ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [PosSMulMono ℝ V] {u : ℝ → V}
    (hu : StrictMono u) (hu₀ : u 0 = 0) {D : ℝ → ℝ} {t : ℝ} (hD : 0 < D t) :
    IsFunctionCoherent (fun x ↦ effectiveUtility u D x t)
      (acceptanceSet (fun x ↦ effectiveUtility u D x t)) :=
  isFunctionCoherent_acceptanceSet (strictMono_effectiveUtility_of_pos hu hD)
    (effectiveUtility_zero hu₀ D t)

/-- Time-translation invariance (stationarity) of a discount function `D : ℝ → ℝ`:
`D(s + τ) * D(0) = D(s) * D(τ)` for all `s, τ ≥ 0`. -/
@[nolint defsWithUnderscore]
def IsTimeTranslationInvariant (D : ℝ → ℝ) : Prop :=
  ∀ s τ : ℝ, 0 ≤ s → 0 ≤ τ → D (s + τ) * D 0 = D s * D τ

/-- Equivalence characterization of `IsTimeTranslationInvariant`. -/
@[simp, grind =] lemma isTimeTranslationInvariant_iff {D : ℝ → ℝ} :
    IsTimeTranslationInvariant D ↔
      ∀ s τ : ℝ, 0 ≤ s → 0 ≤ τ → D (s + τ) * D 0 = D s * D τ := by rfl

/-- Standard exponential discount function `D_E(t) = exp(-r * t)`. -/
@[nolint defsWithUnderscore]
noncomputable def exponentialDiscount (r t : ℝ) : ℝ :=
  Real.exp (-r * t)

/-- Definitional equality for `exponentialDiscount`. -/
lemma exponentialDiscount_def (r t : ℝ) :
    exponentialDiscount r t = Real.exp (-r * t) := by rfl

/-- Exponential discounting is strictly positive for all `r, t`. -/
theorem exponentialDiscount_pos (r t : ℝ) : 0 < exponentialDiscount r t :=
  Real.exp_pos _

/-- Exponential discounting at `t = 0` equals `1`. -/
@[simp] theorem exponentialDiscount_zero (r : ℝ) : exponentialDiscount r 0 = 1 := by
  simp [exponentialDiscount]

/-- Exponential discounting satisfies the semigroup property `D_E(t + s) = D_E(t) * D_E(s)`. -/
theorem exponentialDiscount_add (r t s : ℝ) :
    exponentialDiscount r (t + s) = exponentialDiscount r t * exponentialDiscount r s := by
  simp only [exponentialDiscount, ← Real.exp_add]
  congr 1
  ring

/-- Constant-rate exponential discounting is time-translation invariant. -/
theorem isTimeTranslationInvariant_exponentialDiscount (r : ℝ) :
    IsTimeTranslationInvariant (exponentialDiscount r) := by
  intro s τ _ _
  rw [exponentialDiscount_add, exponentialDiscount_zero, mul_one]

end EffectiveUtility

section HyperbolicDiscounting

/-- Hyperbolic discount function `D_H(t) = 1 / (1 + k * t)` (Section 6.1). -/
@[nolint defsWithUnderscore]
noncomputable def hyperbolicDiscount (k t : ℝ) : ℝ :=
  1 / (1 + k * t)

/-- Definitional equality for `hyperbolicDiscount`. -/
lemma hyperbolicDiscount_def (k t : ℝ) : hyperbolicDiscount k t = 1 / (1 + k * t) := by rfl

/-- Positivity of hyperbolic discounting for `k > 0` and `t ≥ 0`. -/
theorem hyperbolicDiscount_pos {k t : ℝ} (hk : 0 < k) (ht : 0 ≤ t) :
    0 < hyperbolicDiscount k t := by
  unfold hyperbolicDiscount
  positivity

/-- Instantaneous discount rate `k / (1 + k * t)` of hyperbolic discounting. -/
@[nolint defsWithUnderscore]
noncomputable def hyperbolicInstantaneousRate (k t : ℝ) : ℝ :=
  k / (1 + k * t)

/-- Definitional equality for `hyperbolicInstantaneousRate`. -/
lemma hyperbolicInstantaneousRate_def (k t : ℝ) :
    hyperbolicInstantaneousRate k t = k / (1 + k * t) := by rfl

/-- Diminishing impatience: for `k > 0`, the hyperbolic discount rate `k / (1 + k * t)` is
strictly decreasing in `t ≥ 0`. -/
theorem strictAntiOn_hyperbolicInstantaneousRate {k : ℝ} (hk : 0 < k) :
    StrictAntiOn (hyperbolicInstantaneousRate k) (Ici (0 : ℝ)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have h1 : 0 < 1 + k * t₁ := by have := mem_Ici.mp ht₁; positivity
  have h2 : 1 + k * t₁ < 1 + k * t₂ := by linarith [mul_lt_mul_of_pos_left hlt hk]
  exact div_lt_div_of_pos_left hk h1 h2

/-- Effective hyperbolic utility `v(x, t) = u(x / (1 + k * t))` is strictly increasing in `x`
for `k > 0` and `t ≥ 0`. -/
theorem strictMono_hyperbolic_effective {V : Type*} [Preorder V] {u : ℝ → V} (hu : StrictMono u)
    {k t : ℝ} (hk : 0 < k) (ht : 0 ≤ t) :
    StrictMono (fun x ↦ effectiveUtility u (hyperbolicDiscount k) x t) :=
  strictMono_effectiveUtility_of_pos hu (hyperbolicDiscount_pos hk ht)

/-- Total effective utility `V = ∑ i, u(x_i / (1 + k * t_i))` for a finite stream of dated
payments under hyperbolic discounting (Section 6.1). -/
@[nolint defsWithUnderscore]
noncomputable def hyperbolicStreamUtility {n : ℕ} (u : ℝ → ℝ) (k : ℝ) (x t : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, effectiveUtility u (hyperbolicDiscount k) (x i) (t i)

/-- Definitional equality for `hyperbolicStreamUtility`. -/
lemma hyperbolicStreamUtility_def {n : ℕ} (u : ℝ → ℝ) (k : ℝ) (x t : Fin n → ℝ) :
    hyperbolicStreamUtility u k x t =
      ∑ i : Fin n, effectiveUtility u (hyperbolicDiscount k) (x i) (t i) := by rfl

/-- Example 6.1 (Investment Choice with Time-Driven Preference Reversal, `wheeler28.tex:304-359`):
with `k = 0.5` and `u(x) = log(1 + x)`, the agent prefers `$1000` at `t = 0` over `$1200` at
`t = 1` in Project A, but reverses preference in Project B to favor `$1200` at `t = 6` over
`$1000` at `t = 5`. -/
theorem example_hyperbolic_preference_reversal :
    let u : ℝ → ℝ := fun x ↦ Real.log (1 + x)
    let k : ℝ := 1 / 2
    effectiveUtility u (hyperbolicDiscount k) 1200 1 <
      effectiveUtility u (hyperbolicDiscount k) 1000 0 ∧
    effectiveUtility u (hyperbolicDiscount k) 1000 5 <
      effectiveUtility u (hyperbolicDiscount k) 1200 6 := by
  dsimp only [effectiveUtility, hyperbolicDiscount]
  refine ⟨Real.log_lt_log (by norm_num) (by norm_num),
    Real.log_lt_log (by norm_num) (by norm_num)⟩

end HyperbolicDiscounting

section QuasiHyperbolicDiscounting

/-- Quasi-hyperbolic (`β`–`δ`) discount function over discrete periods `t : ℕ`:
`D_Q(0) = 1` and `D_Q(t) = β * δ ^ t` for `t > 0` (`wheeler28.tex:387-395`). -/
@[nolint defsWithUnderscore]
noncomputable def quasiHyperbolicDiscount (β δ : ℝ) (t : ℕ) : ℝ :=
  if t = 0 then 1 else β * δ ^ t

/-- Definitional equality for `quasiHyperbolicDiscount`. -/
lemma quasiHyperbolicDiscount_def (β δ : ℝ) (t : ℕ) :
    quasiHyperbolicDiscount β δ t = if t = 0 then 1 else β * δ ^ t := by rfl

/-- Quasi-hyperbolic discount factor at `t = 0` equals `1`. -/
@[simp] theorem quasiHyperbolicDiscount_zero (β δ : ℝ) :
    quasiHyperbolicDiscount β δ 0 = 1 := by rfl

/-- Quasi-hyperbolic discount factor at positive period `t > 0`. -/
theorem quasiHyperbolicDiscount_of_pos (β δ : ℝ) {t : ℕ} (ht : 0 < t) :
    quasiHyperbolicDiscount β δ t = β * δ ^ t := by
  simp [quasiHyperbolicDiscount, ht.ne']

/-- Positivity of quasi-hyperbolic discounting for `β > 0` and `δ > 0`. -/
theorem quasiHyperbolicDiscount_pos {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (t : ℕ) :
    0 < quasiHyperbolicDiscount β δ t := by
  by_cases ht : t = 0
  · simp [ht]
  · simp only [quasiHyperbolicDiscount, ht, ↓reduceIte]
    positivity

/-- Future-period stationarity of quasi-hyperbolic discounting: for any `t₁ > 0` and `τ : ℕ`,
`D_Q(t₁ + τ) = D_Q(t₁) * δ ^ τ` independent of the present-bias parameter `β`. -/
theorem quasiHyperbolicDiscount_future_ratio (β δ : ℝ) {t₁ : ℕ} (ht₁ : 0 < t₁) (τ : ℕ) :
    quasiHyperbolicDiscount β δ (t₁ + τ) = quasiHyperbolicDiscount β δ t₁ * δ ^ τ := by
  have hsum : 0 < t₁ + τ := Nat.add_pos_left ht₁ τ
  rw [quasiHyperbolicDiscount_of_pos β δ hsum, quasiHyperbolicDiscount_of_pos β δ ht₁, pow_add]
  ring

/-- Effective quasi-hyperbolic utility `v(x, t) = u(D_Q(t) * x)` is strictly increasing in `x`
for `β > 0`, `δ > 0`, and `StrictMono u`. -/
theorem strictMono_quasiHyperbolic_effective {V : Type*} [Preorder V] {u : ℝ → V}
    (hu : StrictMono u) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (t : ℕ) :
    StrictMono (fun x ↦ u (quasiHyperbolicDiscount β δ t * x)) := by
  intro x y hxy
  exact hu (mul_lt_mul_of_pos_left hxy (quasiHyperbolicDiscount_pos hβ hδ t))

/-- Piecewise continuous linear functional `l_j` (`j = 1_{t > 0}`) characterizing acceptance under
quasi-hyperbolic discounting (`wheeler28.tex:451-455`). -/
@[nolint defsWithUnderscore]
def quasiHyperbolicPiecewiseFunctional {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (l₀ l₁ : V →L[ℝ] ℝ) (t : ℕ) : V →L[ℝ] ℝ :=
  if t = 0 then l₀ else l₁

/-- Definitional equality for `quasiHyperbolicPiecewiseFunctional`. -/
lemma quasiHyperbolicPiecewiseFunctional_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (l₀ l₁ : V →L[ℝ] ℝ) (t : ℕ) :
    quasiHyperbolicPiecewiseFunctional l₀ l₁ t = if t = 0 then l₀ else l₁ := by rfl

/-- Piecewise quasi-hyperbolic acceptance characterization (`wheeler28.tex:451-455`): if `l₀`
represents present (`t = 0`) acceptance and `l₁` represents future (`t > 0`) acceptance, then
`quasiHyperbolicPiecewiseFunctional l₀ l₁ t (u (D_Q(t) * x)) ≥ 0` characterizes the period-`t`
acceptance set `{x | 0 ≤ u (D_Q(t) * x)}`. -/
theorem quasiHyperbolicPiecewiseFunctional_nonneg_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [Preorder V] [Zero V] {u : ℝ → V} {β δ : ℝ}
    {l₀ l₁ : V →L[ℝ] ℝ}
    (hl₀ : ∀ x : ℝ, x ∈ acceptanceSet (fun y ↦ u (quasiHyperbolicDiscount β δ 0 * y)) ↔
      0 ≤ l₀ (u (quasiHyperbolicDiscount β δ 0 * x)))
    (hl₁ : ∀ t : ℕ, 0 < t →
      ∀ x : ℝ, x ∈ acceptanceSet (fun y ↦ u (quasiHyperbolicDiscount β δ t * y)) ↔
        0 ≤ l₁ (u (quasiHyperbolicDiscount β δ t * x)))
    (t : ℕ) (x : ℝ) :
    x ∈ acceptanceSet (fun y ↦ u (quasiHyperbolicDiscount β δ t * y)) ↔
      0 ≤ quasiHyperbolicPiecewiseFunctional l₀ l₁ t (u (quasiHyperbolicDiscount β δ t * x)) := by
  by_cases ht : t = 0
  · subst ht
    simpa [quasiHyperbolicPiecewiseFunctional] using hl₀ x
  · have htpos : 0 < t := Nat.pos_of_ne_zero ht
    simpa [quasiHyperbolicPiecewiseFunctional, ht] using hl₁ t htpos x

/-- Example 6.2 (Commitment Savings, `wheeler28.tex:403-429`): with `β = 0.7`, `δ = 0.95`, and
`u(x) = √x`, the household prefers `$100` immediately over `$120` in 1 month (Plan A), but reverses
preference when both payoffs are shifted by 12 months to favor `$120` in 13 months over `$100` in
12 months (Plan B). -/
theorem example_quasiHyperbolic_commitment_savings :
    let u : ℝ → ℝ := Real.sqrt
    let β : ℝ := 7 / 10
    let δ : ℝ := 19 / 20
    u (quasiHyperbolicDiscount β δ 1 * 120) < u (quasiHyperbolicDiscount β δ 0 * 100) ∧
    u (quasiHyperbolicDiscount β δ 12 * 100) < u (quasiHyperbolicDiscount β δ 13 * 120) := by
  dsimp only [quasiHyperbolicDiscount]
  simp only [Nat.one_ne_zero, ↓reduceIte, OfNat.ofNat_ne_zero]
  refine ⟨Real.sqrt_lt_sqrt (by norm_num) (by norm_num), Real.sqrt_lt_sqrt (by positivity) ?_⟩
  have hpow : (19 / 20 : ℝ) ^ 13 = (19 / 20 : ℝ) ^ 12 * (19 / 20 : ℝ) := pow_succ _ 12
  have hpos : (0 : ℝ) < (7 / 10 : ℝ) * (19 / 20 : ℝ) ^ 12 := by positivity
  rw [hpow]
  nlinarith

end QuasiHyperbolicDiscounting

section GeneralizedHyperbolicDiscounting

/-- Generalized hyperbolic discount function `D_G(t) = (1 + k * t) ^ (-p)` (Section 6.3). -/
@[nolint defsWithUnderscore]
noncomputable def generalizedHyperbolicDiscount (k p t : ℝ) : ℝ :=
  (1 + k * t) ^ (-p)

/-- Definitional equality for `generalizedHyperbolicDiscount`. -/
lemma generalizedHyperbolicDiscount_def (k p t : ℝ) :
    generalizedHyperbolicDiscount k p t = (1 + k * t) ^ (-p) := by rfl

/-- Positivity of generalized hyperbolic discounting for `k > 0` and `t ≥ 0`. -/
theorem generalizedHyperbolicDiscount_pos {k t : ℝ} (hk : 0 < k) (ht : 0 ≤ t) (p : ℝ) :
    0 < generalizedHyperbolicDiscount k p t := by
  unfold generalizedHyperbolicDiscount
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Setting `p = 1` in generalized hyperbolic discounting recovers standard hyperbolic
discounting `D_H(t) = 1 / (1 + k * t)`. -/
theorem generalizedHyperbolicDiscount_one_param (k t : ℝ) :
    generalizedHyperbolicDiscount k 1 t = hyperbolicDiscount k t := by
  simp [generalizedHyperbolicDiscount, hyperbolicDiscount, Real.rpow_neg_one]

/-- Exponential limit: as `p → +∞` with `k = r / p`, generalized hyperbolic discounting
`(1 + (r / p) * t) ^ (-p)` converges to exponential discounting `exp(-r * t)` (Section 6.3). -/
theorem tendsto_generalizedHyperbolicDiscount_exponential (r t : ℝ) :
    Tendsto (fun p : ℝ ↦ generalizedHyperbolicDiscount (r / p) p t) atTop
      (𝓝 (exponentialDiscount r t)) := by
  have hev : (fun p : ℝ ↦ ((1 + (r * t) / p) ^ p)⁻¹) =ᶠ[atTop]
      (fun p : ℝ ↦ generalizedHyperbolicDiscount (r / p) p t) := by
    filter_upwards [eventually_gt_atTop |r * t|] with p hp
    have hp_pos : 0 < p := lt_of_le_of_lt (abs_nonneg _) hp
    have hneg_lt : -(r * t) < p := lt_of_le_of_lt (neg_le_abs _) hp
    have hnonneg : 0 ≤ 1 + (r * t) / p := by
      have : 0 < p + r * t := by linarith
      have hdiv : 0 ≤ (p + r * t) / p := div_nonneg this.le hp_pos.le
      have heq : 1 + (r * t) / p = (p + r * t) / p := by
        field_simp
      linarith
    have harg : 1 + r / p * t = 1 + (r * t) / p := by ring
    simp only [generalizedHyperbolicDiscount, harg, Real.rpow_neg_eq_inv_rpow,
      Real.inv_rpow hnonneg]
  rw [exponentialDiscount, neg_mul, Real.exp_neg]
  exact ((Real.tendsto_one_add_div_rpow_exp (r * t)).inv₀ (Real.exp_ne_zero _)).congr' hev

/-- Effective generalized hyperbolic utility `v(x, t) = u((1 + k * t) ^ (-p) * x)` is strictly
increasing in `x` for `k > 0`, `t ≥ 0`, and `StrictMono u`. -/
theorem strictMono_generalizedHyperbolic_effective {V : Type*} [Preorder V] {u : ℝ → V}
    (hu : StrictMono u) {k t : ℝ} (hk : 0 < k) (ht : 0 ≤ t) (p : ℝ) :
    StrictMono (fun x ↦ effectiveUtility u (generalizedHyperbolicDiscount k p) x t) :=
  strictMono_effectiveUtility_of_pos hu (generalizedHyperbolicDiscount_pos hk ht p)

/-- Example 6.3 (Investment Choice, `wheeler28.tex:476-518`): with `k = 0.2` and `u(x) = x`,
patient preferences (`p = 0.5`) favor Option B (`$110K` at `t = 2`, `$150K` at `t = 4`) over
Option A (`$100K` at `t = 0`, `$120K` at `t = 5`), whereas impatient preferences (`p = 2`) favor
Option A. -/
theorem example_generalizedHyperbolic_investment_choice :
    let k : ℝ := 1 / 5
    (100 + 120 * generalizedHyperbolicDiscount k (1 / 2) 5 <
      110 * generalizedHyperbolicDiscount k (1 / 2) 2 +
        150 * generalizedHyperbolicDiscount k (1 / 2) 4) ∧
    (110 * generalizedHyperbolicDiscount k 2 2 +
      150 * generalizedHyperbolicDiscount k 2 4 <
        100 + 120 * generalizedHyperbolicDiscount k 2 5) := by
  dsimp only [generalizedHyperbolicDiscount]
  refine ⟨?_, ?_⟩
  · have h2 : (1 + (1 / 5 : ℝ) * 5) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
      have : (1 + (1 / 5 : ℝ) * 5) = 2 := by norm_num
      rw [this, Real.rpow_neg zero_le_two, Real.sqrt_eq_rpow]
    have h14 : (1 + (1 / 5 : ℝ) * 2) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (7 / 5))⁻¹ := by
      have : (1 + (1 / 5 : ℝ) * 2) = 7 / 5 := by norm_num
      rw [this, Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
    have h18 : (1 + (1 / 5 : ℝ) * 4) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (9 / 5))⁻¹ := by
      have : (1 + (1 / 5 : ℝ) * 4) = 9 / 5 := by norm_num
      rw [this, Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
    rw [h2, h14, h18]
    have hs2 : (141 / 100 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs14 : Real.sqrt (7 / 5) < (119 / 100 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 119 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs18 : Real.sqrt (9 / 5) < (135 / 100 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 135 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hinv2 : (Real.sqrt 2)⁻¹ < (100 / 141 : ℝ) := by
      rw [inv_lt_comm₀ (Real.sqrt_pos.mpr zero_lt_two) (by norm_num)]
      linarith
    have hinv14 : (100 / 119 : ℝ) < (Real.sqrt (7 / 5))⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
      linarith
    have hinv18 : (100 / 135 : ℝ) < (Real.sqrt (9 / 5))⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
      linarith
    linarith
  · have h5 : (1 + (1 / 5 : ℝ) * 5) ^ (-(2 : ℝ)) = 1 / 4 := by
      have : (1 + (1 / 5 : ℝ) * 5) = 2 := by norm_num
      rw [this, Real.rpow_neg zero_le_two]
      norm_num
    have h2 : (1 + (1 / 5 : ℝ) * 2) ^ (-(2 : ℝ)) = 25 / 49 := by
      have : (1 + (1 / 5 : ℝ) * 2) = 7 / 5 := by norm_num
      rw [this, Real.rpow_neg (by norm_num)]
      norm_num
    have h4 : (1 + (1 / 5 : ℝ) * 4) ^ (-(2 : ℝ)) = 25 / 81 := by
      have : (1 + (1 / 5 : ℝ) * 4) = 9 / 5 := by norm_num
      rw [this, Real.rpow_neg (by norm_num)]
      norm_num
    rw [h5, h2, h4]
    norm_num

end GeneralizedHyperbolicDiscounting

section ScaleDependentDiscounting

/-- Scale-dependent discount factor `D_S(t, x) = D(t) ^ η(x)`
(`wheeler28.tex:553-556`, Section 6.4). -/
@[nolint defsWithUnderscore]
noncomputable def scaleDependentDiscount (D : ℝ → ℝ) (η : ℝ → ℝ) (t x : ℝ) : ℝ :=
  D t ^ η x

/-- Definitional equality for `scaleDependentDiscount`. -/
lemma scaleDependentDiscount_def (D : ℝ → ℝ) (η : ℝ → ℝ) (t x : ℝ) :
    scaleDependentDiscount D η t x = D t ^ η x := by rfl

/-- Effective discounted reward `x ↦ D(t) ^ η(x) * x` under scale-dependent discounting. -/
@[nolint defsWithUnderscore]
noncomputable def scaleDependentEffectiveReward (D : ℝ → ℝ) (η : ℝ → ℝ) (t x : ℝ) : ℝ :=
  scaleDependentDiscount D η t x * x

/-- Definitional equality for `scaleDependentEffectiveReward`. -/
lemma scaleDependentEffectiveReward_def (D : ℝ → ℝ) (η : ℝ → ℝ) (t x : ℝ) :
    scaleDependentEffectiveReward D η t x = scaleDependentDiscount D η t x * x := by rfl

/-- Derivative formula for `x ↦ D(t) ^ η(x) * x` (`D(t) > 0`):
`d/dx [D(t) ^ η(x) * x] = D(t) ^ η(x) * (1 + η'(x) * x * log(D(t)))`. -/
theorem hasDerivAt_scaleDependentEffectiveReward {D η : ℝ → ℝ} {t x dη : ℝ}
    (hD : 0 < D t) (hη : HasDerivAt η dη x) :
    HasDerivAt (scaleDependentEffectiveReward D η t)
      (D t ^ η x * (1 + dη * x * Real.log (D t))) x := by
  have hpow : HasDerivAt (fun y ↦ D t ^ η y) (Real.log (D t) * dη * D t ^ η x) x :=
    HasDerivAt.const_rpow hD hη
  have hprod := hpow.mul (hasDerivAt_id x)
  convert hprod using 1
  · ext y
    rfl
  · dsimp only [id_eq]
    ring

/-- Monotonicity criterion for scale-dependent discounting (`wheeler28.tex:558-561`, Section 6.4):
if `D(t) > 0` and `1 + η'(x) * x * log(D(t)) > 0` for all `x > 0`, then `x ↦ D(t) ^ η(x) * x` is
strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_scaleDependentEffectiveReward_of_deriv_pos {D η η' : ℝ → ℝ} {t : ℝ}
    (hD : 0 < D t) (hη : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt η (η' x) x)
    (hcrit : ∀ x ∈ Ioi (0 : ℝ), 0 < 1 + η' x * x * Real.log (D t)) :
    StrictMonoOn (scaleDependentEffectiveReward D η t) (Ioi (0 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro x hx
    exact (hasDerivAt_scaleDependentEffectiveReward hD (hη x hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_scaleDependentEffectiveReward hD (hη x hx)).deriv]
    exact mul_pos (Real.rpow_pos_of_pos hD _) (hcrit x hx)

/-- Inverse-logarithmic scaling function `η(x) = 1 / log x` for `x > 1` (Example 6.4,
`wheeler28.tex:578`). -/
@[nolint defsWithUnderscore]
noncomputable def invLogScaling (x : ℝ) : ℝ :=
  1 / Real.log x

/-- Definitional equality for `invLogScaling`. -/
lemma invLogScaling_def (x : ℝ) : invLogScaling x = 1 / Real.log x := by rfl

/-- For exponential base discounting `D(t) = exp(-t)` (`t ≥ 0`) and `η(x) = 1 / log x`, the
derivative criterion `1 + η'(x) * x * log(D(t)) = 1 + t / (log x)^2 > 0` holds on `(1, ∞)`, so
`x ↦ exp(-t / log x) * x` is strictly increasing on `(1, ∞)`. -/
theorem strictMonoOn_invLogScaleDependent_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    StrictMonoOn
      (scaleDependentEffectiveReward (exponentialDiscount 1) invLogScaling t) (Ioi (1 : ℝ)) := by
  let D : ℝ → ℝ := exponentialDiscount 1
  have hD : 0 < D t := exponentialDiscount_pos 1 t
  have hlogD : Real.log (D t) = -t := by
    simp [D, exponentialDiscount]
  let η' : ℝ → ℝ := fun x ↦ -(1 / (x * (Real.log x) ^ 2))
  refine strictMonoOn_of_deriv_pos (convex_Ioi (1 : ℝ)) ?_ ?_
  · intro x hx
    have hx1 : 1 < x := mem_Ioi.mp hx
    have hx0 : x ≠ 0 := (zero_lt_one.trans hx1).ne'
    have hlog0 : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    have hη : HasDerivAt invLogScaling (η' x) x := by
      have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
      have h2 := h1.inv hlog0
      convert h2 using 1
      · ext y
        simp [invLogScaling]
      · simp only [η']
        field_simp
    exact (hasDerivAt_scaleDependentEffectiveReward hD hη).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx1 : 1 < x := mem_Ioi.mp hx
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hlog_pos : 0 < Real.log x := Real.log_pos hx1
    have hη : HasDerivAt invLogScaling (η' x) x := by
      have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
      have h2 := h1.inv hlog_pos.ne'
      convert h2 using 1
      · ext y
        simp [invLogScaling]
      · simp only [η']
        field_simp
    rw [(hasDerivAt_scaleDependentEffectiveReward hD hη).deriv, hlogD]
    have hcrit : 0 < 1 + η' x * x * (-t) := by
      have hsimp : η' x * x * (-t) = t / (Real.log x) ^ 2 := by
        simp only [η']
        field_simp
      rw [hsimp]
      positivity
    exact mul_pos (Real.rpow_pos_of_pos hD _) hcrit

/-- Example 6.4 (Magnitude Effect, `wheeler28.tex:564-594`): under `D_S(t, x) = exp(-t / log x)`
and linear utility `u(x) = x`, Choice B (`$1000` at `t = 0` vs `$1500` at `t = 1`) favors the larger
delayed reward `1000 < 1500 * exp(-1 / log 1500)`, small-scale Choice A' (`$3` vs `$4.50`) exhibits
the reverse preference `4.5 * exp(-1 / log 4.5) < 3`, and at `(10, 15)` the exact inequality is
`10 < 15 * exp(-1 / log 15)`. -/
theorem example_scaleDependent_magnitude_effect :
    let v : ℝ → ℝ → ℝ := fun x t ↦ x * Real.exp (-t / Real.log x)
    v 1000 0 < v 1500 1 ∧
    v (9 / 2) 1 < v 3 0 ∧
    v 10 0 < v 15 1 := by
  dsimp only
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · have hlog1500 : (3 : ℝ) < Real.log 1500 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ < 3 ^ 3 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
        _ < 1500 := by norm_num
    have hinv : (-1 : ℝ) / 3 < -1 / Real.log 1500 := by
      rw [neg_div, neg_div, neg_lt_neg_iff]
      exact one_div_lt_one_div_of_lt (by norm_num) hlog1500
    have hexp : (2 / 3 : ℝ) < Real.exp (-1 / Real.log 1500) := by
      have h1 : (2 / 3 : ℝ) ≤ (-1 : ℝ) / 3 + 1 := by norm_num
      exact h1.trans_lt ((Real.add_one_lt_exp (by norm_num)).trans (Real.exp_lt_exp.mpr hinv))
    linarith
  · have hlog45 : Real.log (9 / 2) < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (9 / 2 : ℝ) < (5 / 2 : ℝ) ^ 2 := by norm_num
        _ < (Real.exp 1) ^ 2 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have hlog_pos : 0 < Real.log (9 / 2) := Real.log_pos (by norm_num)
    have hinv : -1 / Real.log (9 / 2) < (-1 : ℝ) / 2 := by
      rw [neg_div, neg_div, neg_lt_neg_iff]
      exact one_div_lt_one_div_of_lt hlog_pos hlog45
    have hexp : Real.exp (-1 / Real.log (9 / 2)) < 2 / 3 := by
      have hlt : Real.exp (-1 / Real.log (9 / 2)) < Real.exp (-(1 / 2 : ℝ)) :=
        Real.exp_lt_exp.mpr (by linarith)
      have h2 : Real.exp (-(1 / 2 : ℝ)) < 2 / 3 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
        have he : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hsq : (3 / 2 : ℝ) ^ 2 < (Real.exp (1 / 2 : ℝ)) ^ 2 := by
          rw [← Real.exp_nat_mul]
          norm_num
          linarith
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact hlt.trans h2
    linarith
  · have hlog15 : (5 / 2 : ℝ) < Real.log 15 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have he : Real.exp 1 < (11 / 4 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
      have h5 : (Real.exp (5 / 2 : ℝ)) ^ 2 < (225 : ℝ) := by
        rw [← Real.exp_nat_mul]
        norm_num
        calc Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
          _ < (11 / 4 : ℝ) ^ 5 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
          _ < (225 : ℝ) := by norm_num
      nlinarith [Real.exp_pos (5 / 2 : ℝ)]
    have hinv : (-2 : ℝ) / 5 < -1 / Real.log 15 := by
      have h1 : (1 : ℝ) / Real.log 15 < 2 / 5 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
        linarith
      rw [neg_div, neg_div]
      linarith
    have hexp : (2 / 3 : ℝ) < Real.exp (-1 / Real.log 15) := by
      have hpos : Real.exp (2 / 5 : ℝ) < 3 / 2 := by
        have he : Real.exp 1 < (11 / 4 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
        have h5 : (Real.exp (2 / 5 : ℝ)) ^ 5 < (3 / 2 : ℝ) ^ 5 := by
          rw [← Real.exp_nat_mul]
          norm_num
          calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            _ < (11 / 4 : ℝ) ^ 2 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
            _ < (243 / 32 : ℝ) := by norm_num
        by_contra hge
        push Not at hge
        have : (3 / 2 : ℝ) ^ 5 ≤ (Real.exp (2 / 5 : ℝ)) ^ 5 :=
          pow_le_pow_left₀ (by norm_num) hge 5
        linarith
      have hinv2 : (2 / 3 : ℝ) < (Real.exp (2 / 5 : ℝ))⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
        linarith
      rw [← Real.exp_neg] at hinv2
      have hneg : -(2 / 5 : ℝ) = (-2 : ℝ) / 5 := by ring
      rw [hneg] at hinv2
      linarith [Real.exp_lt_exp.mpr hinv]
    linarith

end ScaleDependentDiscounting

section StateDependentDiscounting

/-- State-dependent discount factor `D_W(t, s) = exp(-r(s) * t)`
(`wheeler28.tex:621-625`, Section 6.5). -/
@[nolint defsWithUnderscore]
noncomputable def stateDependentDiscount {S : Type*} (r : S → ℝ) (t : ℝ) (s : S) : ℝ :=
  Real.exp (-r s * t)

/-- Definitional equality for `stateDependentDiscount`. -/
lemma stateDependentDiscount_def {S : Type*} (r : S → ℝ) (t : ℝ) (s : S) :
    stateDependentDiscount r t s = Real.exp (-r s * t) := by rfl

/-- Positivity of state-dependent discounting in every state `s`. -/
theorem stateDependentDiscount_pos {S : Type*} (r : S → ℝ) (t : ℝ) (s : S) :
    0 < stateDependentDiscount r t s :=
  Real.exp_pos _

/-- Within each fixed economic state `s`, `x ↦ u(exp(-r(s) * t) * x)` is strictly increasing. -/
theorem strictMono_stateDependent_effective {S V : Type*} [Preorder V] {u : ℝ → V}
    (hu : StrictMono u) (r : S → ℝ) (t : ℝ) (s : S) :
    StrictMono (fun x ↦ effectiveUtility u (fun τ ↦ stateDependentDiscount r τ s) x t) :=
  strictMono_effectiveUtility_of_pos hu (stateDependentDiscount_pos r t s)

/-- Higher state discount rate `r(s₁) < r(s₂)` yields strictly lower discounted value at `t > 0`,
`x > 0`. -/
theorem stateDependent_decreasing_in_rate {S : Type*} {r : S → ℝ} {s₁ s₂ : S}
    (hr : r s₁ < r s₂) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    stateDependentDiscount r t s₂ * x < stateDependentDiscount r t s₁ * x := by
  refine mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr ?_) hx
  nlinarith

/-- Example 6.5 (Business Cycle, `wheeler28.tex:633-656`): with `r(s₁) = 0.05` (expansion) and
`r(s₂) = 0.15` (recession), `$1000` maintenance payments at years `1, 3, 5` have strictly lower
present value in recession than in expansion and decay strictly over time in both regimes. -/
theorem example_stateDependent_business_cycle :
    let r : Bool → ℝ := fun s ↦ if s then 3 / 20 else 1 / 20
    (stateDependentDiscount r 1 true * 1000 < stateDependentDiscount r 1 false * 1000) ∧
    (stateDependentDiscount r 3 true * 1000 < stateDependentDiscount r 3 false * 1000) ∧
    (stateDependentDiscount r 5 true * 1000 < stateDependentDiscount r 5 false * 1000) ∧
    (stateDependentDiscount r 5 false * 1000 < stateDependentDiscount r 3 false * 1000) ∧
    (stateDependentDiscount r 3 false * 1000 < stateDependentDiscount r 1 false * 1000) := by
  dsimp only [stateDependentDiscount]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by norm_num)) (by norm_num)

end StateDependentDiscounting

section HybridDiscounting

/-- Hybrid discount function `D_hyb(t) = λ * D₁(t) + (1 - λ) * D₂(t)`
(`wheeler28.tex:687-691`, Section 6.6). -/
@[nolint defsWithUnderscore]
def hybridDiscount (D₁ D₂ : ℝ → ℝ) (lam t : ℝ) : ℝ :=
  lam * D₁ t + (1 - lam) * D₂ t

/-- Definitional equality for `hybridDiscount`. -/
lemma hybridDiscount_def (D₁ D₂ : ℝ → ℝ) (lam t : ℝ) :
    hybridDiscount D₁ D₂ lam t = lam * D₁ t + (1 - lam) * D₂ t := by rfl

/-- Convex combination of positive discount functions remains strictly positive for `λ ∈ [0, 1]`. -/
theorem hybridDiscount_pos {D₁ D₂ : ℝ → ℝ} {t lam : ℝ} (hD₁ : 0 < D₁ t) (hD₂ : 0 < D₂ t)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    0 < hybridDiscount D₁ D₂ lam t := by
  unfold hybridDiscount
  by_cases h0 : lam = 0
  · simp [h0, hD₂]
  · have hpos : 0 < lam := lt_of_le_of_ne hlam₀ (Ne.symm h0)
    have hnonneg : 0 ≤ (1 - lam) * D₂ t := mul_nonneg (sub_nonneg.mpr hlam₁) hD₂.le
    linarith [mul_pos hpos hD₁]

/-- Effective utility under hybrid discounting is strictly increasing in `x` for `λ ∈ [0, 1]`
and positive base discount functions. -/
theorem strictMono_hybrid_effective {V : Type*} [Preorder V] {u : ℝ → V} (hu : StrictMono u)
    {D₁ D₂ : ℝ → ℝ} {t lam : ℝ} (hD₁ : 0 < D₁ t) (hD₂ : 0 < D₂ t)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    StrictMono (fun x ↦ effectiveUtility u (hybridDiscount D₁ D₂ lam) x t) :=
  strictMono_effectiveUtility_of_pos hu (hybridDiscount_pos hD₁ hD₂ hlam₀ hlam₁)

/-- Example 6.6 (Mixed Time Preference, `wheeler28.tex:698-742`): mixing exponential
`D₁(t) = exp(-0.5 * t)` and hyperbolic `D₂(t) = 1 / (1 + t)` with weight `λ = 0.5` and linear
utility `u(x) = x` yields immediate preference for `$1000` at `t = 0` over `$1500` at `t = 1`
(Scenario A), but reverses preference to favor `$1500` at `t = 11` over `$1000` at `t = 10`
(Scenario B). -/
theorem example_hybrid_mixed_time_preference :
    let D₁ : ℝ → ℝ := exponentialDiscount (1 / 2)
    let D₂ : ℝ → ℝ := hyperbolicDiscount 1
    let D : ℝ → ℝ := hybridDiscount D₁ D₂ (1 / 2)
    D 1 * 1500 < D 0 * 1000 ∧
    D 10 * 1000 < D 11 * 1500 := by
  dsimp only [hybridDiscount, exponentialDiscount, hyperbolicDiscount]
  refine ⟨?_, ?_⟩
  · have hexp : Real.exp (-(1 / 2 : ℝ) * 1) < 2 / 3 := by
      have harg : -(1 / 2 : ℝ) * 1 = -(1 / 2 : ℝ) := by ring
      rw [harg, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have he : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : (3 / 2 : ℝ) ^ 2 < (Real.exp (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h0 : Real.exp (-(1 / 2 : ℝ) * 0) = 1 := by simp
    rw [h0]
    linarith
  · have hexp10 : Real.exp (-(1 / 2 : ℝ) * 10) < 1 / 50 := by
      have harg : -(1 / 2 : ℝ) * 10 = -(5 : ℝ) := by ring
      rw [harg, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have he : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h50 : (1 / 50 : ℝ)⁻¹ < (5 / 2 : ℝ) ^ 5 := by norm_num
      have h5 : (5 / 2 : ℝ) ^ 5 < Real.exp 5 := by
        calc (5 / 2 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
          _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hexp11 : 0 < Real.exp (-(1 / 2 : ℝ) * 11) := Real.exp_pos _
    linarith

/-- Remark 6.1 (Failure of Time-Translation Invariance, `wheeler28.tex:780-781`): for every
`k > 0`, hyperbolic discounting `D_H(t) = 1 / (1 + k * t)` fails time-translation invariance. -/
theorem not_timeTranslationInvariant_hyperbolic {k : ℝ} (hk : 0 < k) :
    ¬ IsTimeTranslationInvariant (hyperbolicDiscount k) := by
  intro hinv
  have h := hinv 1 1 zero_le_one zero_le_one
  simp only [hyperbolicDiscount, mul_zero, add_zero, div_one, mul_one] at h
  have h1 : 0 < 1 + k := by linarith
  have h2 : 0 < 1 + k * (1 + 1) := by linarith
  rw [div_mul_div_comm, one_mul, div_eq_div_iff h2.ne' (mul_pos h1 h1).ne'] at h
  nlinarith

/-- Remark 6.1 (Failure of Time-Translation Invariance, `wheeler28.tex:780-781`): for every
`k > 0` and `p > 0`, generalized hyperbolic discounting `D_G(t) = (1 + k * t) ^ (-p)` fails
time-translation invariance. -/
theorem not_timeTranslationInvariant_generalizedHyperbolic {k p : ℝ} (hk : 0 < k) (hp : 0 < p) :
    ¬ IsTimeTranslationInvariant (generalizedHyperbolicDiscount k p) := by
  intro hinv
  have h := hinv 1 1 zero_le_one zero_le_one
  simp only [generalizedHyperbolicDiscount, mul_zero, add_zero, Real.one_rpow, mul_one] at h
  have h1 : 0 < 1 + k := by linarith
  have h2 : 0 < 1 + k * (1 + 1) := by linarith
  rw [← Real.mul_rpow h1.le h1.le] at h
  have hinj := Real.rpow_left_injOn (neg_ne_zero.mpr hp.ne') h2.le (mul_pos h1 h1).le h
  nlinarith

end HybridDiscounting

end Papers.arxiv_2503_01855
