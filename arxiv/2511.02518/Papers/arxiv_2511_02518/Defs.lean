module

/-
Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulin Aubert, Etienne Chevalier, Vathana
   Ly Vath, "Option market making with hedging-induced market impact", arXiv:2511.02518 (v2),
   https://arxiv.org/abs/2511.02518, DOI: https://doi.org/10.1080/1350486X.2026.2671725.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02518.ExecutionCosts
public import Papers.arxiv_2511_02518.UnderlyingDynamics
public import PaperLib.Probability.ConvexOrder.CallOption

/-!
# Market State, Option Market Assumptions, Penalties, and Terminal Liquidation

Formalization of the options-market state vector, payoff and reference-price linear growth,
option arrival intensity bounds, static inventory/cash updates, quote/impulse admissibility,
quadratic-growth penalty conditions, and terminal liquidation functional from Paulin Aubert,
Etienne Chevalier, and Vathana Ly Vath, *Option market making with hedging-induced market impact*
(`main.tex`, `arXiv:2511.02518v2`, §2.2–§2.3).

## Main declarations

- **Market state & norms (§2.2)**: `MarketState`, `MarketState.IsNonneg`,
  `MarketState.IsDomainValid`, `MarketState.l1Norm`, `MarketState.sqNorm`,
  `MarketState.sqNorm_le_sq_l1Norm`, `MarketState.sq_l1Norm_le_five_mul_sqNorm`,
  `MarketState.l1Norm_le_add_sqNorm`, `MarketState.one_add_l1Norm_le_four_mul_one_add_sqNorm`,
  `marketStateProcess`.
- **Options market (§2.2)**: `IsLinearGrowthPayoff`, `mul_payoff_abs_le`, `neg_mul_payoff_le`,
  `callPayoff_le_of_nonneg`, `isLinearGrowthPayoff_callPayoff` (using canonical
  `ProbabilityTheory.callPayoff`), `IsLinearGrowthRefPrice`, `IsAdmissibleOptionIntensities`,
  `optionOrderFlowRate_eq_centered`, `optionOrderFlowRate_le`.
- **Static inventories, penalties & liquidation (§2.3)**: `optionInventoryAt`,
  `underlyingInventoryAfterTrades`, `cashAfterOptionAndUnderlying`, `IsAdmissibleQuotePair`,
  `IsAdmissibleImpulseSizes`, `IsQuadraticGrowthPenalty`, `liquidationValue`,
  `liquidationValue_ge_sub_execCostAsk`, `liquidationValue_le_cumLiquidityBid_mul_add`,
  `OptionUnderlyingStrategy`.

## Source correspondence

- `\label{ASS:market_making_ref_price_linear_growth}` (`main.tex` Assumption 2.4; generalized on
  `MarketState.IsDomainValid` to permit signed transient impact `d ∈ ℝ` per `main.tex` line 282):
  `IsLinearGrowthRefPrice`.
- `\label{ASS:market_making_option_intensities}` (`main.tex` Assumption 2.5 & Appendix A.2;
  generalized on `MarketState.IsDomainValid`): `IsAdmissibleOptionIntensities`,
  `optionOrderFlowRate_eq_centered`, `optionOrderFlowRate_le`.
- `\label{EQN:market_maker_option_inventory_dynamics}`,
  `\label{EQN:market_maker_underlying_inventory_dynamics}`,
  `\label{EQN:market_maker_cash_dynamics}` (`main.tex` §2.3.1): `optionInventoryAt`,
  `underlyingInventoryAfterTrades`, `cashAfterOptionAndUnderlying`.
- `\label{DEF:admissible_strategies}` (`main.tex` Definition 2.2):
  `IsAdmissibleQuotePair`, `IsAdmissibleImpulseSizes`, `OptionUnderlyingStrategy`.
- `\label{ASS:market_making_penalties}` (`main.tex` Assumption 2.6): `IsQuadraticGrowthPenalty`.
- `\label{EQN:liquidation_function}` (`main.tex` §2.3.3 & Appendix A.2): `liquidationValue`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2511_02518

/-! ### Underlying market state vector and norms (§2.2) -/

section MarketState

/-- State vector `e = (p, d, s, λ₀⁻, λ₀⁺)` of the underlying market (`main.tex` §2.2, line 310). -/
@[ext]
structure MarketState where
  /-- Underlying mid-price `p`. -/
  p : ℝ
  /-- Resilient component `d` of the mid-price. -/
  d : ℝ
  /-- Bid-ask spread `s`. -/
  s : ℝ
  /-- Bid-side order-arrival intensity `λ₀⁻`. -/
  lamMinus : ℝ
  /-- Ask-side order-arrival intensity `λ₀⁺`. -/
  lamPlus : ℝ

/-- Componentwise non-negativity predicate `e ∈ (ℝ⁺)⁵` for `e : MarketState`. -/
def MarketState.IsNonneg (e : MarketState) : Prop :=
  0 ≤ e.p ∧ 0 ≤ e.d ∧ 0 ≤ e.s ∧ 0 ≤ e.lamMinus ∧ 0 ≤ e.lamPlus

/-- Definitional unfolding of `MarketState.IsNonneg`. -/
theorem MarketState.isNonneg_def (e : MarketState) :
    e.IsNonneg = (0 ≤ e.p ∧ 0 ≤ e.d ∧ 0 ≤ e.s ∧ 0 ≤ e.lamMinus ∧ 0 ≤ e.lamPlus) := by rfl

/-- Characterization of `MarketState.IsNonneg`. -/
@[simp, grind =]
theorem MarketState.isNonneg_iff {e : MarketState} :
    e.IsNonneg ↔ 0 ≤ e.p ∧ 0 ≤ e.d ∧ 0 ≤ e.s ∧ 0 ≤ e.lamMinus ∧ 0 ≤ e.lamPlus :=
  Iff.rfl

/-- Domain-validity predicate `e.IsDomainValid` requiring `0 ≤ p, s, λ₀⁻, λ₀⁺` while allowing
signed transient impact `d ∈ ℝ` (`main.tex` §2.1.3 line 282). -/
def MarketState.IsDomainValid (e : MarketState) : Prop :=
  0 ≤ e.p ∧ 0 ≤ e.s ∧ 0 ≤ e.lamMinus ∧ 0 ≤ e.lamPlus

/-- Definitional unfolding of `MarketState.IsDomainValid`. -/
theorem MarketState.isDomainValid_def (e : MarketState) :
    e.IsDomainValid = (0 ≤ e.p ∧ 0 ≤ e.s ∧ 0 ≤ e.lamMinus ∧ 0 ≤ e.lamPlus) := by rfl

/-- Characterization of `MarketState.IsDomainValid`. -/
@[simp, grind =]
theorem MarketState.isDomainValid_iff {e : MarketState} :
    e.IsDomainValid ↔ 0 ≤ e.p ∧ 0 ≤ e.s ∧ 0 ≤ e.lamMinus ∧ 0 ≤ e.lamPlus :=
  Iff.rfl

/-- Every componentwise non-negative state `e ∈ (ℝ⁺)⁵` is domain-valid. -/
theorem MarketState.IsNonneg.isDomainValid {e : MarketState} (he : e.IsNonneg) :
    e.IsDomainValid := by
  rw [MarketState.isNonneg_iff] at he
  rw [MarketState.isDomainValid_iff]
  exact ⟨he.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2⟩

/-- `ℓ¹` norm `‖e‖ = |p| + |d| + |s| + |λ₀⁻| + |λ₀⁺|` (`main.tex` lines 1737–1738). -/
def MarketState.l1Norm (e : MarketState) : ℝ :=
  |e.p| + |e.d| + |e.s| + |e.lamMinus| + |e.lamPlus|

/-- Function-level unfolding of `MarketState.l1Norm`. -/
theorem MarketState.l1Norm_def :
    MarketState.l1Norm = fun e ↦ |e.p| + |e.d| + |e.s| + |e.lamMinus| + |e.lamPlus| := by rfl

/-- Pointwise evaluation of `MarketState.l1Norm`. -/
@[simp, grind =]
theorem MarketState.l1Norm_apply (e : MarketState) :
    e.l1Norm = |e.p| + |e.d| + |e.s| + |e.lamMinus| + |e.lamPlus| := by rfl

/-- The `ℓ¹` norm of any market state is non-negative. -/
theorem MarketState.l1Norm_nonneg (e : MarketState) : 0 ≤ e.l1Norm := by
  rw [MarketState.l1Norm_apply]; positivity

/-- For `e.IsNonneg`, `e.l1Norm = e.p + e.d + e.s + e.lamMinus + e.lamPlus`. -/
theorem MarketState.l1Norm_of_isNonneg {e : MarketState} (he : e.IsNonneg) :
    e.l1Norm = e.p + e.d + e.s + e.lamMinus + e.lamPlus := by
  rw [MarketState.isNonneg_iff] at he
  rcases he with ⟨hp, hd, hs, hlamm, hlamp⟩
  simp [MarketState.l1Norm_apply, abs_of_nonneg, hp, hd, hs, hlamm, hlamp]

/-- For `e.IsDomainValid`, `e.p ≤ e.l1Norm`. -/
theorem MarketState.IsDomainValid.p_le_l1Norm {e : MarketState} (he : e.IsDomainValid) :
    e.p ≤ e.l1Norm := by
  rw [MarketState.isDomainValid_iff] at he
  rw [MarketState.l1Norm_apply, abs_of_nonneg he.1]
  linarith [abs_nonneg e.d, abs_nonneg e.s, abs_nonneg e.lamMinus, abs_nonneg e.lamPlus]

/-- For `e.IsDomainValid`, `e.s ≤ e.l1Norm`. -/
theorem MarketState.IsDomainValid.s_le_l1Norm {e : MarketState} (he : e.IsDomainValid) :
    e.s ≤ e.l1Norm := by
  rw [MarketState.isDomainValid_iff] at he
  rw [MarketState.l1Norm_apply, abs_of_nonneg he.2.1]
  linarith [abs_nonneg e.p, abs_nonneg e.d, abs_nonneg e.lamMinus, abs_nonneg e.lamPlus]

/-- Squared Euclidean norm `‖e‖² = p² + d² + s² + (λ₀⁻)² + (λ₀⁺)²` (`main.tex` line 1781). -/
def MarketState.sqNorm (e : MarketState) : ℝ :=
  e.p ^ 2 + e.d ^ 2 + e.s ^ 2 + e.lamMinus ^ 2 + e.lamPlus ^ 2

/-- Function-level unfolding of `MarketState.sqNorm`. -/
theorem MarketState.sqNorm_def :
    MarketState.sqNorm = fun e ↦ e.p ^ 2 + e.d ^ 2 + e.s ^ 2 + e.lamMinus ^ 2 + e.lamPlus ^ 2 := by
  rfl

/-- Pointwise evaluation of `MarketState.sqNorm`. -/
@[simp, grind =]
theorem MarketState.sqNorm_apply (e : MarketState) :
    e.sqNorm = e.p ^ 2 + e.d ^ 2 + e.s ^ 2 + e.lamMinus ^ 2 + e.lamPlus ^ 2 := by rfl

/-- The squared Euclidean norm of any market state is non-negative. -/
theorem MarketState.sqNorm_nonneg (e : MarketState) : 0 ≤ e.sqNorm := by
  rw [MarketState.sqNorm_apply]; positivity

/-- `e.sqNorm ≤ e.l1Norm ^ 2` for every market state `e`. -/
theorem MarketState.sqNorm_le_sq_l1Norm (e : MarketState) : e.sqNorm ≤ e.l1Norm ^ 2 := by
  rw [MarketState.sqNorm_apply, MarketState.l1Norm_apply, ← sq_abs e.p, ← sq_abs e.d,
    ← sq_abs e.s, ← sq_abs e.lamMinus, ← sq_abs e.lamPlus]
  have h1 := abs_nonneg e.p; have h2 := abs_nonneg e.d; have h3 := abs_nonneg e.s
  have h4 := abs_nonneg e.lamMinus; have h5 := abs_nonneg e.lamPlus
  nlinarith [mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h1 h4, mul_nonneg h1 h5,
    mul_nonneg h2 h3, mul_nonneg h2 h4, mul_nonneg h2 h5, mul_nonneg h3 h4, mul_nonneg h3 h5,
    mul_nonneg h4 h5]

/-- Cauchy-Schwarz inequality on `ℝ⁵`: `e.l1Norm ^ 2 ≤ 5 * e.sqNorm`. -/
theorem MarketState.sq_l1Norm_le_five_mul_sqNorm (e : MarketState) :
    e.l1Norm ^ 2 ≤ 5 * e.sqNorm := by
  rw [MarketState.sqNorm_apply, MarketState.l1Norm_apply, ← sq_abs e.p, ← sq_abs e.d,
    ← sq_abs e.s, ← sq_abs e.lamMinus, ← sq_abs e.lamPlus]
  nlinarith [sq_nonneg (|e.p| - |e.d|), sq_nonneg (|e.p| - |e.s|),
    sq_nonneg (|e.p| - |e.lamMinus|), sq_nonneg (|e.p| - |e.lamPlus|),
    sq_nonneg (|e.d| - |e.s|), sq_nonneg (|e.d| - |e.lamMinus|),
    sq_nonneg (|e.d| - |e.lamPlus|), sq_nonneg (|e.s| - |e.lamMinus|),
    sq_nonneg (|e.s| - |e.lamPlus|), sq_nonneg (|e.lamMinus| - |e.lamPlus|)]

/-- Elementary quadratic upper bound: `e.l1Norm ≤ 5 / 2 + (5 / 2) * e.sqNorm`. -/
theorem MarketState.l1Norm_le_add_sqNorm (e : MarketState) :
    e.l1Norm ≤ 5 / 2 + (5 / 2) * e.sqNorm := by
  rw [MarketState.l1Norm_apply, MarketState.sqNorm_apply, ← sq_abs e.p, ← sq_abs e.d,
    ← sq_abs e.s, ← sq_abs e.lamMinus, ← sq_abs e.lamPlus]
  nlinarith [sq_nonneg (|e.p| - 1), sq_nonneg (|e.d| - 1), sq_nonneg (|e.s| - 1),
    sq_nonneg (|e.lamMinus| - 1), sq_nonneg (|e.lamPlus| - 1)]

/-- Linear-to-quadratic state norm domination: `1 + e.l1Norm ≤ 4 * (1 + e.sqNorm)`. -/
theorem MarketState.one_add_l1Norm_le_four_mul_one_add_sqNorm (e : MarketState) :
    1 + e.l1Norm ≤ 4 * (1 + e.sqNorm) := by
  linarith [e.l1Norm_le_add_sqNorm, e.sqNorm_nonneg]

/-- Assembled stochastic market state process `E_t(ω) = (P_t(ω), D_t(ω), S_t(ω), λ_t^-(ω),
λ_t^+(ω))`. -/
def marketStateProcess {Ω : Type*} (P D S lamMinus lamPlus : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    MarketState :=
  ⟨P t ω, D t ω, S t ω, lamMinus t ω, lamPlus t ω⟩

/-- Pointwise evaluation of `marketStateProcess`. -/
@[simp, grind =]
theorem marketStateProcess_apply {Ω : Type*} (P D S lamMinus lamPlus : ℝ → Ω → ℝ) (t : ℝ)
    (ω : Ω) :
    marketStateProcess P D S lamMinus lamPlus t ω =
      ⟨P t ω, D t ω, S t ω, lamMinus t ω, lamPlus t ω⟩ := by
  rfl

end MarketState

/-! ### Option payoff, reference price, and order-flow intensities (§2.2) -/

section OptionsMarket

/-- Linear-growth condition `|φ(p)| ≤ Cφ * (1 + |p|)` on option payoff `φ` (`main.tex` §2.2). -/
def IsLinearGrowthPayoff (φ : ℝ → ℝ) (Cφ : ℝ) : Prop :=
  0 < Cφ ∧ ∀ p : ℝ, |φ p| ≤ Cφ * (1 + |p|)

/-- Definitional unfolding of `IsLinearGrowthPayoff`. -/
theorem isLinearGrowthPayoff_def (φ : ℝ → ℝ) (Cφ : ℝ) :
    IsLinearGrowthPayoff φ Cφ = (0 < Cφ ∧ ∀ p : ℝ, |φ p| ≤ Cφ * (1 + |p|)) := by rfl

/-- Characterization of `IsLinearGrowthPayoff`. -/
@[simp, grind =]
theorem isLinearGrowthPayoff_iff {φ : ℝ → ℝ} {Cφ : ℝ} :
    IsLinearGrowthPayoff φ Cφ ↔ 0 < Cφ ∧ ∀ p : ℝ, |φ p| ≤ Cφ * (1 + |p|) :=
  Iff.rfl

/-- Under `IsLinearGrowthPayoff φ Cφ`, `|i * φ p| ≤ Cφ * (|i| + |i| * |p|)` (`main.tex` A.2). -/
theorem mul_payoff_abs_le {φ : ℝ → ℝ} {Cφ : ℝ} (hφ : IsLinearGrowthPayoff φ Cφ)
    (i : ℤ) (p : ℝ) : |(i : ℝ) * φ p| ≤ Cφ * (|(i : ℝ)| + |(i : ℝ)| * |p|) := by
  rw [isLinearGrowthPayoff_iff] at hφ
  rw [abs_mul]
  calc
    |(i : ℝ)| * |φ p| ≤ |(i : ℝ)| * (Cφ * (1 + |p|)) :=
      mul_le_mul_of_nonneg_left (hφ.2 p) (abs_nonneg (i : ℝ))
    _ = Cφ * (|(i : ℝ)| + |(i : ℝ)| * |p|) := by ring

/-- Lower bound `-Cφ * (|(i : ℝ)| + |(i : ℝ)| * |p|) ≤ (i : ℝ) * φ p` (`main.tex` line 1811). -/
theorem neg_mul_payoff_le {φ : ℝ → ℝ} {Cφ : ℝ} (hφ : IsLinearGrowthPayoff φ Cφ)
    (i : ℤ) (p : ℝ) : -Cφ * (|(i : ℝ)| + |(i : ℝ)| * |p|) ≤ (i : ℝ) * φ p := by
  linarith [(abs_le.mp (mul_payoff_abs_le hφ i p)).1]

/-- Upper bound `ProbabilityTheory.callPayoff K x ≤ x` when `0 ≤ K` and `0 ≤ x`. -/
theorem callPayoff_le_of_nonneg {K x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) :
    ProbabilityTheory.callPayoff K x ≤ x := by
  rw [ProbabilityTheory.callPayoff_apply]; exact max_le (by linarith) hx

/-- The European call payoff `ProbabilityTheory.callPayoff K` satisfies `IsLinearGrowthPayoff`
with `max 1 |K|`. -/
theorem isLinearGrowthPayoff_callPayoff (K : ℝ) :
    IsLinearGrowthPayoff (ProbabilityTheory.callPayoff K) (max 1 |K|) := by
  rw [isLinearGrowthPayoff_iff]
  refine ⟨lt_of_lt_of_le zero_lt_one (le_max_left 1 |K|), fun p ↦ ?_⟩
  rw [abs_of_nonneg (ProbabilityTheory.callPayoff_nonneg K p),
    ProbabilityTheory.callPayoff_apply]
  have h3 : max (p - K) 0 ≤ |p| + |K| :=
    max_le (by linarith [le_abs_self p, neg_le_abs K]) (by positivity)
  have hp : |p| ≤ max 1 |K| * |p| := by nlinarith [abs_nonneg p, le_max_left (1 : ℝ) |K|]
  linarith [le_max_right (1 : ℝ) |K|]

/-- Assumption 2.4 (`\label{ASS:market_making_ref_price_linear_growth}`, `main.tex` §2.2,
generalized to `MarketState.IsDomainValid` allowing signed `d ∈ ℝ` per `main.tex` line 282). -/
def IsLinearGrowthRefPrice (b : ℝ → MarketState → ℝ) (T Cb : ℝ) : Prop :=
  0 < Cb ∧ ∀ t ∈ Icc 0 T, ∀ e : MarketState, e.IsDomainValid →
    0 ≤ b t e ∧ b t e ≤ Cb * (1 + e.l1Norm)

/-- Definitional unfolding of `IsLinearGrowthRefPrice`. -/
theorem isLinearGrowthRefPrice_def (b : ℝ → MarketState → ℝ) (T Cb : ℝ) :
    IsLinearGrowthRefPrice b T Cb =
      (0 < Cb ∧ ∀ t ∈ Icc 0 T, ∀ e : MarketState, e.IsDomainValid →
        0 ≤ b t e ∧ b t e ≤ Cb * (1 + e.l1Norm)) := by rfl

/-- Characterization of `IsLinearGrowthRefPrice`. -/
@[simp, grind =]
theorem isLinearGrowthRefPrice_iff {b : ℝ → MarketState → ℝ} {T Cb : ℝ} :
    IsLinearGrowthRefPrice b T Cb ↔
      0 < Cb ∧ ∀ t ∈ Icc 0 T, ∀ e : MarketState, e.IsDomainValid →
        0 ≤ b t e ∧ b t e ≤ Cb * (1 + e.l1Norm) :=
  Iff.rfl

/-- Non-negativity of the option reference price under `IsLinearGrowthRefPrice`. -/
theorem IsLinearGrowthRefPrice.nonneg {b : ℝ → MarketState → ℝ} {T Cb t : ℝ}
    (hb : IsLinearGrowthRefPrice b T Cb) (ht : t ∈ Icc 0 T) {e : MarketState}
    (he : e.IsDomainValid) : 0 ≤ b t e :=
  ((isLinearGrowthRefPrice_iff.mp hb).2 t ht e he).1

/-- Linear-growth upper bound on the option reference price under `IsLinearGrowthRefPrice`. -/
theorem IsLinearGrowthRefPrice.le {b : ℝ → MarketState → ℝ} {T Cb t : ℝ}
    (hb : IsLinearGrowthRefPrice b T Cb) (ht : t ∈ Icc 0 T) {e : MarketState}
    (he : e.IsDomainValid) : b t e ≤ Cb * (1 + e.l1Norm) :=
  ((isLinearGrowthRefPrice_iff.mp hb).2 t ht e he).2

/-- Assumption 2.5 (`\label{ASS:market_making_option_intensities}`, `main.tex` lines 330–345,
generalized to `MarketState.IsDomainValid` allowing signed `d ∈ ℝ` per `main.tex` line 282). -/
def IsAdmissibleOptionIntensities (lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ)
    (b : ℝ → MarketState → ℝ) (T lamBBar lamABar Clam : ℝ) : Prop :=
  0 < lamBBar ∧ 0 < lamABar ∧ 0 < Clam ∧
    (∀ t ∈ Icc 0 T, ∀ α ≥ 0, ∀ β ≥ 0, ∀ e : MarketState, e.IsDomainValid →
      0 ≤ lamB t α β e ∧ lamB t α β e ≤ lamBBar ∧
      0 ≤ lamA t α β e ∧ lamA t α β e ≤ lamABar ∧
      lamA t α β e * (α - b t e) - lamB t α β e * (β - b t e) ≤ Clam * (1 + e.l1Norm))

/-- Definitional unfolding of `IsAdmissibleOptionIntensities`. -/
theorem isAdmissibleOptionIntensities_def (lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ)
    (b : ℝ → MarketState → ℝ) (T lamBBar lamABar Clam : ℝ) :
    IsAdmissibleOptionIntensities lamB lamA b T lamBBar lamABar Clam =
      (0 < lamBBar ∧ 0 < lamABar ∧ 0 < Clam ∧
        (∀ t ∈ Icc 0 T, ∀ α ≥ 0, ∀ β ≥ 0, ∀ e : MarketState, e.IsDomainValid →
          0 ≤ lamB t α β e ∧ lamB t α β e ≤ lamBBar ∧
          0 ≤ lamA t α β e ∧ lamA t α β e ≤ lamABar ∧
          lamA t α β e * (α - b t e) - lamB t α β e * (β - b t e) ≤ Clam * (1 + e.l1Norm))) := by
  rfl

/-- Characterization of `IsAdmissibleOptionIntensities`. -/
@[simp, grind =]
theorem isAdmissibleOptionIntensities_iff {lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ}
    {b : ℝ → MarketState → ℝ} {T lamBBar lamABar Clam : ℝ} :
    IsAdmissibleOptionIntensities lamB lamA b T lamBBar lamABar Clam ↔
      0 < lamBBar ∧ 0 < lamABar ∧ 0 < Clam ∧
        (∀ t ∈ Icc 0 T, ∀ α ≥ 0, ∀ β ≥ 0, ∀ e : MarketState, e.IsDomainValid →
          0 ≤ lamB t α β e ∧ lamB t α β e ≤ lamBBar ∧
          0 ≤ lamA t α β e ∧ lamA t α β e ≤ lamABar ∧
          lamA t α β e * (α - b t e) - lamB t α β e * (β - b t e) ≤ Clam * (1 + e.l1Norm)) :=
  Iff.rfl

/-- Centered algebraic decomposition of `α * lamA - β * lamB` (`main.tex` lines 1865–1866). -/
theorem optionOrderFlowRate_eq_centered (lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ)
    (b : ℝ → MarketState → ℝ) (t α β : ℝ) (e : MarketState) :
    α * lamA t α β e - β * lamB t α β e =
      lamA t α β e * (α - b t e) - lamB t α β e * (β - b t e) +
        b t e * (lamA t α β e - lamB t α β e) := by ring

/-- Linear-growth upper bound on option order-flow revenue rate (`main.tex` lines 1865–1869). -/
theorem optionOrderFlowRate_le {lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ}
    {b : ℝ → MarketState → ℝ} {T Cb lamBBar lamABar Clam t : ℝ}
    (hb : IsLinearGrowthRefPrice b T Cb)
    (hlam : IsAdmissibleOptionIntensities lamB lamA b T lamBBar lamABar Clam)
    (ht : t ∈ Icc 0 T) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {e : MarketState}
    (he : e.IsDomainValid) :
    α * lamA t α β e - β * lamB t α β e ≤ (Clam + (lamABar + lamBBar) * Cb) * (1 + e.l1Norm) := by
  rw [isAdmissibleOptionIntensities_iff] at hlam
  rcases hlam with ⟨_, _, _, hlam_bounds⟩
  rcases hlam_bounds t ht α hα β hβ e he with ⟨hlamb_nn, _, _, hlama_le, hspread⟩
  have hb_nn : 0 ≤ b t e := hb.nonneg ht he
  have hb_le : b t e ≤ Cb * (1 + e.l1Norm) := hb.le ht he
  have hmul1 : b t e * (lamA t α β e - lamB t α β e) ≤ b t e * (lamABar + lamBBar) :=
    mul_le_mul_of_nonneg_left (by linarith) hb_nn
  have hmul2 : b t e * (lamABar + lamBBar) ≤ Cb * (1 + e.l1Norm) * (lamABar + lamBBar) :=
    mul_le_mul_of_nonneg_right hb_le (by linarith)
  rw [optionOrderFlowRate_eq_centered lamB lamA b t α β e]; linarith

end OptionsMarket

/-! ### Static inventories, penalties, and terminal liquidation (§2.3) -/

section InventoriesAndLiquidation

/-- Option inventory `I_t = i + N_t^b - N_t^a` (`main.tex` Eq. 11). -/
def optionInventoryAt (i : ℤ) (nb na : ℝ) : ℝ := (i : ℝ) + nb - na

/-- Function-level unfolding of `optionInventoryAt`. -/
theorem optionInventoryAt_def (i : ℤ) :
    optionInventoryAt i = fun nb na ↦ (i : ℝ) + nb - na := by rfl

/-- Pointwise evaluation of `optionInventoryAt`. -/
@[simp, grind =]
theorem optionInventoryAt_apply (i : ℤ) (nb na : ℝ) :
    optionInventoryAt i nb na = (i : ℝ) + nb - na := by rfl

/-- Underlying inventory after `nSell` sells and `nBuy` buys (`main.tex` Eq. 12). -/
def underlyingInventoryAfterTrades (q : ℝ) (nSell nBuy : ℕ) (ξMinus ξPlus : ℕ → ℝ) : ℝ :=
  q - (∑ k ∈ Finset.range nSell, ξMinus k) + (∑ k ∈ Finset.range nBuy, ξPlus k)

/-- Function-level unfolding of `underlyingInventoryAfterTrades`. -/
theorem underlyingInventoryAfterTrades_def (q : ℝ) (nSell nBuy : ℕ) :
    underlyingInventoryAfterTrades q nSell nBuy =
      fun ξMinus ξPlus ↦
        q - (∑ k ∈ Finset.range nSell, ξMinus k) + (∑ k ∈ Finset.range nBuy, ξPlus k) := by rfl

/-- Pointwise evaluation of `underlyingInventoryAfterTrades`. -/
@[simp, grind =]
theorem underlyingInventoryAfterTrades_apply (q : ℝ) (nSell nBuy : ℕ) (ξMinus ξPlus : ℕ → ℝ) :
    underlyingInventoryAfterTrades q nSell nBuy ξMinus ξPlus =
      q - (∑ k ∈ Finset.range nSell, ξMinus k) + (∑ k ∈ Finset.range nBuy, ξPlus k) := by rfl

/-- With zero underlying interventions, the inventory equals the initial inventory `q`. -/
theorem underlyingInventoryAfterTrades_zero (q : ℝ) (ξMinus ξPlus : ℕ → ℝ) :
    underlyingInventoryAfterTrades q 0 0 ξMinus ξPlus = q := by
  simp only [underlyingInventoryAfterTrades_apply, Finset.range_zero, Finset.sum_empty,
    sub_zero, add_zero]

/-- Single sell-impulse update `Q_{\nu_n^+} = Q_{\nu_n} - \xi_n^-` (`main.tex` Eq. 12). -/
theorem underlyingInventoryAfterTrades_succ_sell (q : ℝ) (nSell nBuy : ℕ)
    (ξMinus ξPlus : ℕ → ℝ) :
    underlyingInventoryAfterTrades q (nSell + 1) nBuy ξMinus ξPlus =
      underlyingInventoryAfterTrades q nSell nBuy ξMinus ξPlus - ξMinus nSell := by
  simp only [underlyingInventoryAfterTrades_apply, Finset.sum_range_succ]; ring

/-- Single buy-impulse update `Q_{\tau_n^+} = Q_{\tau_n} + \xi_n^+` (`main.tex` Eq. 12). -/
theorem underlyingInventoryAfterTrades_succ_buy (q : ℝ) (nSell nBuy : ℕ)
    (ξMinus ξPlus : ℕ → ℝ) :
    underlyingInventoryAfterTrades q nSell (nBuy + 1) ξMinus ξPlus =
      underlyingInventoryAfterTrades q nSell nBuy ξMinus ξPlus + ξPlus nBuy := by
  simp only [underlyingInventoryAfterTrades_apply, Finset.sum_range_succ]; ring

/-- Cash balance `X_t` after option trades and underlying impulses (`main.tex` Eq. 13). -/
def cashAfterOptionAndUnderlying (fB fA : ℝ → ℝ) (x c optionSpreadGain : ℝ) (nSell nBuy : ℕ)
    (pSell sSell ξMinus pBuy sBuy ξPlus : ℕ → ℝ) : ℝ :=
  x + optionSpreadGain +
    (∑ k ∈ Finset.range nSell, (execRevenueBid fB (bestBid (pSell k) (sSell k)) (ξMinus k) - c)) +
    (∑ k ∈ Finset.range nBuy, (-execCostAsk fA (bestAsk (pBuy k) (sBuy k)) (ξPlus k) - c))

/-- Function-level unfolding of `cashAfterOptionAndUnderlying`. -/
theorem cashAfterOptionAndUnderlying_def (fB fA : ℝ → ℝ) (x c optionSpreadGain : ℝ)
    (nSell nBuy : ℕ) :
    cashAfterOptionAndUnderlying fB fA x c optionSpreadGain nSell nBuy =
      fun pSell sSell ξMinus pBuy sBuy ξPlus ↦
        x + optionSpreadGain +
          (∑ k ∈ Finset.range nSell,
            (execRevenueBid fB (bestBid (pSell k) (sSell k)) (ξMinus k) - c)) +
          (∑ k ∈ Finset.range nBuy,
            (-execCostAsk fA (bestAsk (pBuy k) (sBuy k)) (ξPlus k) - c)) := by rfl

/-- Pointwise evaluation of `cashAfterOptionAndUnderlying`. -/
@[simp, grind =]
theorem cashAfterOptionAndUnderlying_apply (fB fA : ℝ → ℝ) (x c optionSpreadGain : ℝ)
    (nSell nBuy : ℕ) (pSell sSell ξMinus pBuy sBuy ξPlus : ℕ → ℝ) :
    cashAfterOptionAndUnderlying fB fA x c optionSpreadGain nSell nBuy
        pSell sSell ξMinus pBuy sBuy ξPlus =
      x + optionSpreadGain +
        (∑ k ∈ Finset.range nSell,
          (execRevenueBid fB (bestBid (pSell k) (sSell k)) (ξMinus k) - c)) +
        (∑ k ∈ Finset.range nBuy,
          (-execCostAsk fA (bestAsk (pBuy k) (sBuy k)) (ξPlus k) - c)) := by rfl

/-- Additive separation of the initial cash `x` in `cashAfterOptionAndUnderlying`. -/
theorem cashAfterOptionAndUnderlying_eq_add_initial (fB fA : ℝ → ℝ) (x c optionSpreadGain : ℝ)
    (nSell nBuy : ℕ) (pSell sSell ξMinus pBuy sBuy ξPlus : ℕ → ℝ) :
    cashAfterOptionAndUnderlying fB fA x c optionSpreadGain nSell nBuy
        pSell sSell ξMinus pBuy sBuy ξPlus =
      x + cashAfterOptionAndUnderlying fB fA 0 c optionSpreadGain nSell nBuy
        pSell sSell ξMinus pBuy sBuy ξPlus := by
  simp only [cashAfterOptionAndUnderlying_apply]; ring

/-- Admissible option quote ordering `0 ≤ β ≤ α` (`\label{DEF:admissible_strategies}`). -/
def IsAdmissibleQuotePair (β α : ℝ) : Prop := 0 ≤ β ∧ β ≤ α

/-- Definitional unfolding of `IsAdmissibleQuotePair`. -/
theorem isAdmissibleQuotePair_def (β α : ℝ) :
    IsAdmissibleQuotePair β α = (0 ≤ β ∧ β ≤ α) := by rfl

/-- Characterization of `IsAdmissibleQuotePair`. -/
@[simp, grind =]
theorem isAdmissibleQuotePair_iff {β α : ℝ} :
    IsAdmissibleQuotePair β α ↔ 0 ≤ β ∧ β ≤ α :=
  Iff.rfl

/-- Under `IsAdmissibleQuotePair β α`, the ask quote `α` is also non-negative. -/
theorem IsAdmissibleQuotePair.ask_nonneg {β α : ℝ} (h : IsAdmissibleQuotePair β α) : 0 ≤ α := by
  rw [isAdmissibleQuotePair_iff] at h; exact h.1.trans h.2

/-- Admissibility conditions on impulse trade sizes (`\label{DEF:admissible_strategies}`). -/
def IsAdmissibleImpulseSizes (fB fA : ℝ → ℝ) (p s q : ℝ) (nSell nBuy : ℕ)
    (ξMinus ξPlus : ℕ → ℝ) : Prop :=
  (∀ i < nSell, 0 ≤ ξMinus i ∧ ξMinus i ≤ cumLiquidityBid fB (bestBid p s) ∧
      -totalLiquidityAsk fA < q - ξMinus i) ∧
  (∀ j < nBuy, 0 ≤ ξPlus j ∧ ξPlus j ≤ totalLiquidityAsk fA)

/-- Definitional unfolding of `IsAdmissibleImpulseSizes`. -/
theorem isAdmissibleImpulseSizes_def (fB fA : ℝ → ℝ) (p s q : ℝ) (nSell nBuy : ℕ)
    (ξMinus ξPlus : ℕ → ℝ) :
    IsAdmissibleImpulseSizes fB fA p s q nSell nBuy ξMinus ξPlus =
      ((∀ i < nSell, 0 ≤ ξMinus i ∧ ξMinus i ≤ cumLiquidityBid fB (bestBid p s) ∧
          -totalLiquidityAsk fA < q - ξMinus i) ∧
      (∀ j < nBuy, 0 ≤ ξPlus j ∧ ξPlus j ≤ totalLiquidityAsk fA)) := by rfl

/-- Characterization of `IsAdmissibleImpulseSizes`. -/
@[simp, grind =]
theorem isAdmissibleImpulseSizes_iff {fB fA : ℝ → ℝ} {p s q : ℝ} {nSell nBuy : ℕ}
    {ξMinus ξPlus : ℕ → ℝ} :
    IsAdmissibleImpulseSizes fB fA p s q nSell nBuy ξMinus ξPlus ↔
      (∀ i < nSell, 0 ≤ ξMinus i ∧ ξMinus i ≤ cumLiquidityBid fB (bestBid p s) ∧
          -totalLiquidityAsk fA < q - ξMinus i) ∧
      (∀ j < nBuy, 0 ≤ ξPlus j ∧ ξPlus j ≤ totalLiquidityAsk fA) :=
  Iff.rfl

/-- Assumption 2.6 (`\label{ASS:market_making_penalties}`, `main.tex` lines 477–485). -/
def IsQuadraticGrowthPenalty (g : ℝ → ℝ → ℤ → MarketState → ℝ) (T Cg : ℝ) : Prop :=
  0 < Cg ∧ ∀ t ∈ Icc 0 T, ∀ (q : ℝ) (i : ℤ) (e : MarketState),
    0 ≤ g t q i e ∧ g t q i e ≤ Cg * (1 + q ^ 2 + (i : ℝ) ^ 2 + e.sqNorm)

/-- Definitional unfolding of `IsQuadraticGrowthPenalty`. -/
theorem isQuadraticGrowthPenalty_def (g : ℝ → ℝ → ℤ → MarketState → ℝ) (T Cg : ℝ) :
    IsQuadraticGrowthPenalty g T Cg =
      (0 < Cg ∧ ∀ t ∈ Icc 0 T, ∀ (q : ℝ) (i : ℤ) (e : MarketState),
        0 ≤ g t q i e ∧ g t q i e ≤ Cg * (1 + q ^ 2 + (i : ℝ) ^ 2 + e.sqNorm)) := by rfl

/-- Characterization of `IsQuadraticGrowthPenalty`. -/
@[simp, grind =]
theorem isQuadraticGrowthPenalty_iff {g : ℝ → ℝ → ℤ → MarketState → ℝ} {T Cg : ℝ} :
    IsQuadraticGrowthPenalty g T Cg ↔
      0 < Cg ∧ ∀ t ∈ Icc 0 T, ∀ (q : ℝ) (i : ℤ) (e : MarketState),
        0 ≤ g t q i e ∧ g t q i e ≤ Cg * (1 + q ^ 2 + (i : ℝ) ^ 2 + e.sqNorm) :=
  Iff.rfl

/-- Sum of two quadratic-growth penalties has constant `Cg + Ch` (`main.tex` line 1809). -/
theorem IsQuadraticGrowthPenalty.add {g h : ℝ → ℝ → ℤ → MarketState → ℝ} {T Cg Ch : ℝ}
    (hg : IsQuadraticGrowthPenalty g T Cg) (hh : IsQuadraticGrowthPenalty h T Ch) :
    IsQuadraticGrowthPenalty (fun t q i e ↦ g t q i e + h t q i e) T (Cg + Ch) := by
  rw [isQuadraticGrowthPenalty_iff] at hg hh ⊢
  refine ⟨add_pos hg.1 hh.1, fun t ht q i e ↦ ?_⟩
  rcases hg.2 t ht q i e with ⟨hg_nn, hg_le⟩; rcases hh.2 t ht q i e with ⟨hh_nn, hh_le⟩
  exact ⟨add_nonneg hg_nn hh_nn, by linarith⟩

/-- Terminal liquidation function `L(T, q, i, p, s)` (`\label{EQN:liquidation_function}`). -/
def liquidationValue (fB fA φ : ℝ → ℝ) (q : ℝ) (i : ℤ) (p s : ℝ) : ℝ :=
  (if 0 ≤ q then execRevenueBid fB (bestBid p s) (min q (cumLiquidityBid fB (bestBid p s)))
    else -execCostAsk fA (bestAsk p s) (-q)) + (i : ℝ) * φ p

/-- Function-level unfolding of `liquidationValue`. -/
theorem liquidationValue_def (fB fA φ : ℝ → ℝ) : liquidationValue fB fA φ =
      fun q (i : ℤ) p s ↦
        (if 0 ≤ q then execRevenueBid fB (bestBid p s) (min q (cumLiquidityBid fB (bestBid p s)))
          else -execCostAsk fA (bestAsk p s) (-q)) + (i : ℝ) * φ p := by rfl

/-- Pointwise evaluation of `liquidationValue`. -/
@[simp, grind =]
theorem liquidationValue_apply (fB fA φ : ℝ → ℝ) (q : ℝ) (i : ℤ) (p s : ℝ) :
    liquidationValue fB fA φ q i p s =
      (if 0 ≤ q then execRevenueBid fB (bestBid p s) (min q (cumLiquidityBid fB (bestBid p s)))
        else -execCostAsk fA (bestAsk p s) (-q)) + (i : ℝ) * φ p := by rfl

/-- Evaluation of `liquidationValue` for a long or zero underlying position `0 ≤ q`. -/
theorem liquidationValue_of_nonneg (fB fA φ : ℝ → ℝ) {q : ℝ} (hq : 0 ≤ q) (i : ℤ) (p s : ℝ) :
    liquidationValue fB fA φ q i p s =
      execRevenueBid fB (bestBid p s) (min q (cumLiquidityBid fB (bestBid p s))) +
        (i : ℝ) * φ p := by
  simp [liquidationValue_apply, hq]

/-- Evaluation of `liquidationValue` for a short underlying position `q < 0`. -/
theorem liquidationValue_of_neg (fB fA φ : ℝ → ℝ) {q : ℝ} (hq : q < 0) (i : ℤ) (p s : ℝ) :
    liquidationValue fB fA φ q i p s = -execCostAsk fA (bestAsk p s) (-q) + (i : ℝ) * φ p := by
  simp [liquidationValue_apply, not_le.mpr hq]

/-- Lower bound on `liquidationValue` used in Proposition A.2 (`main.tex` line 1801). -/
theorem liquidationValue_ge_sub_execCostAsk {fB fA : ℝ → ℝ} (φ : ℝ → ℝ)
    (h : IsIntegrableOrderBook fB fA) (q : ℝ) (i : ℤ) {p s : ℝ}
    (hb : 0 ≤ bestBid p s) (hcost : 0 ≤ execCostAsk fA (bestAsk p s) |q|) :
    (i : ℝ) * φ p - execCostAsk fA (bestAsk p s) |q| ≤ liquidationValue fB fA φ q i p s := by
  rcases le_or_gt 0 q with hq | hq
  · rw [liquidationValue_of_nonneg fB fA φ hq]
    have hrev :
        0 ≤ execRevenueBid fB (bestBid p s) (min q (cumLiquidityBid fB (bestBid p s))) :=
      execRevenueBid_nonneg h hb
        ⟨le_min hq (cumLiquidityBid_nonneg h (bestBid p s)), min_le_right _ _⟩
    linarith
  · rw [liquidationValue_of_neg fB fA φ hq, abs_of_neg hq]; linarith

/-- Lower bound on `liquidationValue` under non-negative bid and ask quotes (`main.tex` A.2). -/
theorem liquidationValue_ge_sub_execCostAsk_of_nonneg_quotes {fB fA : ℝ → ℝ} (φ : ℝ → ℝ)
    (h : IsIntegrableOrderBook fB fA) (q : ℝ) (i : ℤ) {p s : ℝ}
    (hb : 0 ≤ bestBid p s) (ha : 0 ≤ bestAsk p s) :
    (i : ℝ) * φ p - execCostAsk fA (bestAsk p s) |q| ≤ liquidationValue fB fA φ q i p s :=
  liquidationValue_ge_sub_execCostAsk φ h q i hb (execCostAsk_nonneg h ha |q|)

/-- Upper bound on `liquidationValue` used in Proposition A.3 (`main.tex` lines 1878–1890). -/
theorem liquidationValue_le_cumLiquidityBid_mul_add {fB fA φ : ℝ → ℝ} {UB UA Cφ : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (hφ : IsLinearGrowthPayoff φ Cφ)
    (q : ℝ) (i : ℤ) {p s : ℝ} (hb : 0 ≤ bestBid p s)
    (hcost : q < 0 → 0 ≤ execCostAsk fA (bestAsk p s) (-q)) :
    liquidationValue fB fA φ q i p s ≤
      cumLiquidityBid fB UB * bestBid p s + Cφ * (|(i : ℝ)| + |(i : ℝ)| * |p|) := by
  have hpayoff : (i : ℝ) * φ p ≤ Cφ * (|(i : ℝ)| + |(i : ℝ)| * |p|) :=
    (le_abs_self _).trans (mul_payoff_abs_le hφ i p)
  rcases le_or_gt 0 q with hq | hq
  · rw [liquidationValue_of_nonneg fB fA φ hq]
    linarith [execRevenueBid_le_cumLiquidityBid_mul h hb hq]
  · rw [liquidationValue_of_neg fB fA φ hq]
    have hcum_nn : 0 ≤ cumLiquidityBid fB UB * bestBid p s :=
      mul_nonneg (cumLiquidityBid_nonneg h.integrable UB) hb
    linarith [hcost hq]

/-- Upper bound on `liquidationValue` under non-negative bid and ask quotes (`main.tex` A.2). -/
theorem liquidationValue_le_cumLiquidityBid_mul_add_of_nonneg_quotes
    {fB fA φ : ℝ → ℝ} {UB UA Cφ : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (hφ : IsLinearGrowthPayoff φ Cφ)
    (q : ℝ) (i : ℤ) {p s : ℝ} (hb : 0 ≤ bestBid p s) (ha : 0 ≤ bestAsk p s) :
    liquidationValue fB fA φ q i p s ≤
      cumLiquidityBid fB UB * bestBid p s + Cφ * (|(i : ℝ)| + |(i : ℝ)| * |p|) :=
  liquidationValue_le_cumLiquidityBid_mul_add h hφ q i hb
    (fun _ ↦ execCostAsk_nonneg h.integrable ha (-q))

/-- Market-maker control tuple `(α, β, (ν_i, ξ_i^-), (τ_j, ξ_j^+))` on outcome space `Ω`
(`main.tex` Definition 2.2). -/
@[ext]
structure OptionUnderlyingStrategy (Ω : Type*) where
  /-- Option ask quote process `(α_t)_{t ≥ 0}`. -/
  alpha : ℝ → Ω → ℝ
  /-- Option bid quote process `(β_t)_{t ≥ 0}`. -/
  beta : ℝ → Ω → ℝ
  /-- Underlying sell intervention stopping-time sequence `(ν_i)_{i ∈ ℕ}`. -/
  sellTimes : ℕ → Ω → WithTop ℝ
  /-- Underlying sell intervention size sequence `(ξ_i^-)_{i ∈ ℕ}`. -/
  sellSizes : ℕ → Ω → ℝ
  /-- Underlying buy intervention stopping-time sequence `(τ_j)_{j ∈ ℕ}`. -/
  buyTimes : ℕ → Ω → WithTop ℝ
  /-- Underlying buy intervention size sequence `(ξ_j^+)_{j ∈ ℕ}`. -/
  buySizes : ℕ → Ω → ℝ

end InventoriesAndLiquidation

end Papers.arxiv_2511_02518
