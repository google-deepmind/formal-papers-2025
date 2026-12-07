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

public import Papers.arxiv_2511_02518.AnalyticRegularity

/-!
# Coupled Jump-SDE Step Operator and Piecewise Rollout

Defines the single-step jump operator `coupledJumpStep`, the inter-jump ODE advance
`coupledInterJumpAdvance`, and the piecewise rollout `coupledRollFrom` solving Equations (2.6)–(2.8)
of Paulin Aubert, Etienne Chevalier, and Vathana Ly Vath, *Option market making with
hedging-induced market impact* (`main.tex`, `arXiv:2511.02518v2`,
§2.1.3).

## Main declarations

- **Single-step coupled dynamics (Eqs. 2.6–2.8)**: `CoupledJumpKind`, `CoupledRawEvent`,
  `CoupledJumpState`, `coupledInterJumpAdvance`, `coupledJumpStep`,
  `coupledJumpStep_impact_bounds`.
- **Piecewise rollout & ODE/integral specification**: `coupledRollFrom`,
  `single_interval_D_integral_eq`, `single_interval_S_integral_eq`, `coupledRollFrom_properties`.

## Source correspondence

- `\label{EQN:mid_price_dynamics}`, `\label{EQN:resilient_impact_dynamics}`,
  `\label{EQN:spread_dynamics}` (`main.tex` lines 257–297): `CoupledJumpKind`, `coupledJumpStep`,
  `coupledRollFrom`, `coupledRollFrom_properties`.

## Formalization notes

See `README.md#formalization-notes` Item 1 for Lemma 2.2.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_02518

section CoupledTrajectoryConstruction

/-- Kind of underlying market-order event contributing to the coupled Eqs. (2.6)–(2.8) dynamics:
exogenous Hawkes bid/ask arrival (`exBid`, `exAsk`) or strategy sell/buy impulse (`stratSell`,
`stratBuy`). -/
inductive CoupledJumpKind : Type
  | exBid
  | exAsk
  | stratSell
  | stratBuy
  deriving DecidableEq

/-- Tagged underlying jump event on `(0, T]` with occurrence time, event kind, and exogenous mark or
strategy order size. -/
structure CoupledRawEvent where
  /-- Occurrence time `t ∈ (0, T]`. -/
  time : ℝ
  /-- Event kind tag. -/
  kind : CoupledJumpKind
  /-- Exogenous mark `M ∈ [0, 1]` or strategy impulse size `ξ ≥ 0`. -/
  sizeOrMark : ℝ

/-- Auxiliary state `(P, D, S)` at the start of an inter-jump interval, together with the
accumulated jump-impact totals `(JPlus, JMinus, JS, JP)`. -/
structure CoupledJumpState where
  /-- Anchor time `t₀`. -/
  anchorTime : ℝ
  /-- Mid-price `P_{t₀}` right after jumps at `t₀`. -/
  p : ℝ
  /-- Transient component `D_{t₀}` right after jumps at `t₀`. -/
  d : ℝ
  /-- Spread `S_{t₀}` right after jumps at `t₀`. -/
  s : ℝ
  /-- Cumulative upward transient impact `JPlus` up to `t₀`. -/
  jPlus : ℝ
  /-- Cumulative downward transient impact `JMinus` up to `t₀`. -/
  jMinus : ℝ
  /-- Cumulative spread jump impact `JS` up to `t₀`. -/
  jS : ℝ
  /-- Cumulative permanent mid-price jump impact `JP` up to `t₀`. -/
  jP : ℝ

/-- Advance `(P, D, S)` continuously along the inter-jump ODEs from `st.anchorTime` to `t`,
leaving jump totals unchanged (`main.tex` Eqs. 2.6–2.8 & Lemma 2.2). -/
def coupledInterJumpAdvance (r ρ δ : ℝ) (st : CoupledJumpState) (t : ℝ) :
    CoupledJumpState :=
  { anchorTime := t
    p := interJumpMidPrice r st.p st.d st.anchorTime t
    d := interJumpResilient r st.d st.anchorTime t
    s := interJumpSpread ρ δ st.s st.anchorTime t
    jPlus := st.jPlus
    jMinus := st.jMinus
    jS := st.jS
    jP := st.jP }

/-- Pointwise unfolding of `coupledInterJumpAdvance`. -/
@[simp, grind =]
theorem coupledInterJumpAdvance_apply (r ρ δ : ℝ) (st : CoupledJumpState) (t : ℝ) :
    coupledInterJumpAdvance r ρ δ st t =
      { anchorTime := t
        p := interJumpMidPrice r st.p st.d st.anchorTime t
        d := interJumpResilient r st.d st.anchorTime t
        s := interJumpSpread ρ δ st.s st.anchorTime t
        jPlus := st.jPlus
        jMinus := st.jMinus
        jS := st.jS
        jP := st.jP } := by rfl

/-- Apply one tagged jump event `ev` to the state `st` at `ev.time`, consuming actual order-book
depth bounded by `Φ_B(B_{t-})` on the bid side and `Φ_A(+∞)` on the ask side
(`main.tex` Eqs. 2.6–2.8). -/
def coupledJumpStep (fB fA : ℝ → ℝ) (r ρ δ η : ℝ) (st : CoupledJumpState)
    (ev : CoupledRawEvent) : CoupledJumpState :=
  let pre := coupledInterJumpAdvance r ρ δ st ev.time
  let bPre := bestBid pre.p pre.s
  match ev.kind with
  | .exBid =>
      let qMinus := max 0 (min ev.sizeOrMark 1) * cumLiquidityBid fB bPre
      let imp := invLiquidityBid fB qMinus
      { anchorTime := ev.time
        p := jumpMidPrice fB fA pre.p qMinus 0
        d := jumpResilient fB fA η pre.d qMinus 0
        s := jumpSpread fB fA pre.s qMinus 0
        jPlus := pre.jPlus
        jMinus := pre.jMinus + ((1 - η) / 2) * imp
        jS := pre.jS + imp
        jP := pre.jP - (η / 2) * imp }
  | .stratSell =>
      let qMinus := max 0 (min ev.sizeOrMark (cumLiquidityBid fB bPre))
      let imp := invLiquidityBid fB qMinus
      { anchorTime := ev.time
        p := jumpMidPrice fB fA pre.p qMinus 0
        d := jumpResilient fB fA η pre.d qMinus 0
        s := jumpSpread fB fA pre.s qMinus 0
        jPlus := pre.jPlus
        jMinus := pre.jMinus + ((1 - η) / 2) * imp
        jS := pre.jS + imp
        jP := pre.jP - (η / 2) * imp }
  | .exAsk =>
      let qPlus := max 0 (min ev.sizeOrMark 1) * totalLiquidityAsk fA
      let imp := invLiquidityAsk fA qPlus
      { anchorTime := ev.time
        p := jumpMidPrice fB fA pre.p 0 qPlus
        d := jumpResilient fB fA η pre.d 0 qPlus
        s := jumpSpread fB fA pre.s 0 qPlus
        jPlus := pre.jPlus + ((1 - η) / 2) * imp
        jMinus := pre.jMinus
        jS := pre.jS + imp
        jP := pre.jP + (η / 2) * imp }
  | .stratBuy =>
      let qPlus := max 0 (min ev.sizeOrMark (totalLiquidityAsk fA))
      let imp := invLiquidityAsk fA qPlus
      { anchorTime := ev.time
        p := jumpMidPrice fB fA pre.p 0 qPlus
        d := jumpResilient fB fA η pre.d 0 qPlus
        s := jumpSpread fB fA pre.s 0 qPlus
        jPlus := pre.jPlus + ((1 - η) / 2) * imp
        jMinus := pre.jMinus
        jS := pre.jS + imp
        jP := pre.jP + (η / 2) * imp }

/-- Unfolding of `coupledJumpStep` on exogenous bid arrivals (`CoupledJumpKind.exBid`). -/
@[simp]
theorem coupledJumpStep_exBid (fB fA : ℝ → ℝ) (r ρ δ η : ℝ) (st : CoupledJumpState)
    (t mark : ℝ) :
    coupledJumpStep fB fA r ρ δ η st ⟨t, .exBid, mark⟩ =
      let pre := coupledInterJumpAdvance r ρ δ st t
      let bPre := bestBid pre.p pre.s
      let qMinus := max 0 (min mark 1) * cumLiquidityBid fB bPre
      let imp := invLiquidityBid fB qMinus
      { anchorTime := t
        p := jumpMidPrice fB fA pre.p qMinus 0
        d := jumpResilient fB fA η pre.d qMinus 0
        s := jumpSpread fB fA pre.s qMinus 0
        jPlus := pre.jPlus
        jMinus := pre.jMinus + ((1 - η) / 2) * imp
        jS := pre.jS + imp
        jP := pre.jP - (η / 2) * imp } := by rfl

/-- Unfolding of `coupledJumpStep` on strategy sell impulses (`CoupledJumpKind.stratSell`). -/
@[simp]
theorem coupledJumpStep_stratSell (fB fA : ℝ → ℝ) (r ρ δ η : ℝ) (st : CoupledJumpState)
    (t size : ℝ) :
    coupledJumpStep fB fA r ρ δ η st ⟨t, .stratSell, size⟩ =
      let pre := coupledInterJumpAdvance r ρ δ st t
      let bPre := bestBid pre.p pre.s
      let qMinus := max 0 (min size (cumLiquidityBid fB bPre))
      let imp := invLiquidityBid fB qMinus
      { anchorTime := t
        p := jumpMidPrice fB fA pre.p qMinus 0
        d := jumpResilient fB fA η pre.d qMinus 0
        s := jumpSpread fB fA pre.s qMinus 0
        jPlus := pre.jPlus
        jMinus := pre.jMinus + ((1 - η) / 2) * imp
        jS := pre.jS + imp
        jP := pre.jP - (η / 2) * imp } := by rfl

/-- Unfolding of `coupledJumpStep` on exogenous ask arrivals (`CoupledJumpKind.exAsk`). -/
@[simp]
theorem coupledJumpStep_exAsk (fB fA : ℝ → ℝ) (r ρ δ η : ℝ) (st : CoupledJumpState)
    (t mark : ℝ) :
    coupledJumpStep fB fA r ρ δ η st ⟨t, .exAsk, mark⟩ =
      let pre := coupledInterJumpAdvance r ρ δ st t
      let qPlus := max 0 (min mark 1) * totalLiquidityAsk fA
      let imp := invLiquidityAsk fA qPlus
      { anchorTime := t
        p := jumpMidPrice fB fA pre.p 0 qPlus
        d := jumpResilient fB fA η pre.d 0 qPlus
        s := jumpSpread fB fA pre.s 0 qPlus
        jPlus := pre.jPlus + ((1 - η) / 2) * imp
        jMinus := pre.jMinus
        jS := pre.jS + imp
        jP := pre.jP + (η / 2) * imp } := by rfl

/-- Unfolding of `coupledJumpStep` on strategy buy impulses (`CoupledJumpKind.stratBuy`). -/
@[simp]
theorem coupledJumpStep_stratBuy (fB fA : ℝ → ℝ) (r ρ δ η : ℝ) (st : CoupledJumpState)
    (t size : ℝ) :
    coupledJumpStep fB fA r ρ δ η st ⟨t, .stratBuy, size⟩ =
      let pre := coupledInterJumpAdvance r ρ δ st t
      let qPlus := max 0 (min size (totalLiquidityAsk fA))
      let imp := invLiquidityAsk fA qPlus
      { anchorTime := t
        p := jumpMidPrice fB fA pre.p 0 qPlus
        d := jumpResilient fB fA η pre.d 0 qPlus
        s := jumpSpread fB fA pre.s 0 qPlus
        jPlus := pre.jPlus + ((1 - η) / 2) * imp
        jMinus := pre.jMinus
        jS := pre.jS + imp
        jP := pre.jP + (η / 2) * imp } := by rfl

private lemma bid_step_bounds {fB fA : ℝ → ℝ} {UB UA r ρ δ η : ℝ}
    (hbook : IsAdmissibleOrderBook fB fA UB UA) (hη : η ∈ Icc 0 1)
    (st : CoupledJumpState) (t qM : ℝ)
    (hqM : qM ∈ Icc 0 (cumLiquidityBid fB (bestBid
      (interJumpMidPrice r st.p st.d st.anchorTime t)
      (interJumpSpread ρ δ st.s st.anchorTime t)))) :
    let pre := coupledInterJumpAdvance r ρ δ st t
    let imp := invLiquidityBid fB qM
    let st' : CoupledJumpState :=
      { anchorTime := t, p := jumpMidPrice fB fA pre.p qM 0,
        d := jumpResilient fB fA η pre.d qM 0, s := jumpSpread fB fA pre.s qM 0,
        jPlus := pre.jPlus, jMinus := pre.jMinus + ((1 - η) / 2) * imp,
        jS := pre.jS + imp, jP := pre.jP - (η / 2) * imp }
    st.jPlus ≤ st'.jPlus ∧ st.jMinus ≤ st'.jMinus ∧ st.jS ≤ st'.jS ∧
    (st'.jPlus - st.jPlus) + (st'.jMinus - st.jMinus) ≤ ((1 - η) / 2) * max UA UB ∧
    st'.jS - st.jS ≤ max UA UB ∧
    |st'.jP - st.jP| ≤ (η / 2) * max UA UB ∧
    st'.anchorTime = t ∧
    st'.p = (st.p - st.d + interJumpResilient r st.d st.anchorTime t) +
      ((st'.jPlus - st.jPlus) - (st'.jMinus - st.jMinus)) + (st'.jP - st.jP) ∧
    st'.d = interJumpResilient r st.d st.anchorTime t +
      ((st'.jPlus - st.jPlus) - (st'.jMinus - st.jMinus)) ∧
    st'.s = interJumpSpread ρ δ st.s st.anchorTime t + (st'.jS - st.jS) := by
  have h1η_nn : 0 ≤ (1 - η) / 2 := by linarith [hη.2]
  have hη2_nn : 0 ≤ η / 2 := by linarith [hη.1]
  have himp := invLiquidityBid_mem_Icc hbook hqM
  have himp_max : invLiquidityBid fB qM ≤ max UA UB := himp.2.trans (le_max_right _ _)
  have hinvA0 : invLiquidityAsk fA 0 = 0 := invLiquidityAsk_zero fA
  dsimp only [coupledInterJumpAdvance]
  refine ⟨le_rfl, by linarith [mul_nonneg h1η_nn himp.1], by linarith [himp.1],
    ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · simp only [sub_self, zero_add, add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left himp_max h1η_nn
  · simp only [add_sub_cancel_left]; exact himp_max
  · simp only [sub_sub_cancel_left, abs_neg]
    rw [abs_of_nonneg (mul_nonneg hη2_nn himp.1)]
    exact mul_le_mul_of_nonneg_left himp_max hη2_nn
  · simp only [jumpMidPrice_apply, interJumpMidPrice_apply, hinvA0]; ring
  · simp only [jumpResilient_apply, hinvA0]; ring
  · simp only [jumpSpread_apply, hinvA0]; ring

private lemma ask_step_bounds {fB fA : ℝ → ℝ} {UB UA r ρ δ η : ℝ}
    (hbook : IsAdmissibleOrderBook fB fA UB UA) (hη : η ∈ Icc 0 1)
    (st : CoupledJumpState) (t qP : ℝ) (hqP : qP ∈ Icc 0 (totalLiquidityAsk fA)) :
    let pre := coupledInterJumpAdvance r ρ δ st t
    let imp := invLiquidityAsk fA qP
    let st' : CoupledJumpState :=
      { anchorTime := t, p := jumpMidPrice fB fA pre.p 0 qP,
        d := jumpResilient fB fA η pre.d 0 qP, s := jumpSpread fB fA pre.s 0 qP,
        jPlus := pre.jPlus + ((1 - η) / 2) * imp, jMinus := pre.jMinus,
        jS := pre.jS + imp, jP := pre.jP + (η / 2) * imp }
    st.jPlus ≤ st'.jPlus ∧ st.jMinus ≤ st'.jMinus ∧ st.jS ≤ st'.jS ∧
    (st'.jPlus - st.jPlus) + (st'.jMinus - st.jMinus) ≤ ((1 - η) / 2) * max UA UB ∧
    st'.jS - st.jS ≤ max UA UB ∧
    |st'.jP - st.jP| ≤ (η / 2) * max UA UB ∧
    st'.anchorTime = t ∧
    st'.p = (st.p - st.d + interJumpResilient r st.d st.anchorTime t) +
      ((st'.jPlus - st.jPlus) - (st'.jMinus - st.jMinus)) + (st'.jP - st.jP) ∧
    st'.d = interJumpResilient r st.d st.anchorTime t +
      ((st'.jPlus - st.jPlus) - (st'.jMinus - st.jMinus)) ∧
    st'.s = interJumpSpread ρ δ st.s st.anchorTime t + (st'.jS - st.jS) := by
  have h1η_nn : 0 ≤ (1 - η) / 2 := by linarith [hη.2]
  have hη2_nn : 0 ≤ η / 2 := by linarith [hη.1]
  have himp := invLiquidityAsk_mem_Icc hbook hqP
  have himp_max : invLiquidityAsk fA qP ≤ max UA UB := himp.2.trans (le_max_left _ _)
  have hinvB0 : invLiquidityBid fB 0 = 0 := invLiquidityBid_zero fB
  dsimp only [coupledInterJumpAdvance]
  refine ⟨by linarith [mul_nonneg h1η_nn himp.1], le_rfl, by linarith [himp.1],
    ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · simp only [sub_self, add_zero, add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left himp_max h1η_nn
  · simp only [add_sub_cancel_left]; exact himp_max
  · simp only [add_sub_cancel_left]
    rw [abs_of_nonneg (mul_nonneg hη2_nn himp.1)]
    exact mul_le_mul_of_nonneg_left himp_max hη2_nn
  · simp only [jumpMidPrice_apply, interJumpMidPrice_apply, hinvB0]; ring
  · simp only [jumpResilient_apply, hinvB0]; ring
  · simp only [jumpSpread_apply, hinvB0]; ring

/-- Single-step order-book impact size and ODE recurrence identities for `coupledJumpStep`. -/
lemma coupledJumpStep_impact_bounds {fB fA : ℝ → ℝ} {UB UA r ρ δ η : ℝ}
    (hbook : IsAdmissibleOrderBook fB fA UB UA) (hη : η ∈ Icc 0 1)
    (st : CoupledJumpState) (ev : CoupledRawEvent) :
    let st' := coupledJumpStep fB fA r ρ δ η st ev
    st.jPlus ≤ st'.jPlus ∧ st.jMinus ≤ st'.jMinus ∧ st.jS ≤ st'.jS ∧
    (st'.jPlus - st.jPlus) + (st'.jMinus - st.jMinus) ≤ ((1 - η) / 2) * max UA UB ∧
    st'.jS - st.jS ≤ max UA UB ∧
    |st'.jP - st.jP| ≤ (η / 2) * max UA UB ∧
    st'.anchorTime = ev.time ∧
    st'.p = (st.p - st.d + interJumpResilient r st.d st.anchorTime ev.time) +
      ((st'.jPlus - st.jPlus) - (st'.jMinus - st.jMinus)) + (st'.jP - st.jP) ∧
    st'.d = interJumpResilient r st.d st.anchorTime ev.time +
      ((st'.jPlus - st.jPlus) - (st'.jMinus - st.jMinus)) ∧
    st'.s = interJumpSpread ρ δ st.s st.anchorTime ev.time + (st'.jS - st.jS) := by
  cases hk : ev.kind with
  | exBid =>
    dsimp only [coupledJumpStep]; rw [hk]; dsimp only
    have hm_le : max 0 (min ev.sizeOrMark 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    have hcum_nn := cumLiquidityBid_nonneg hbook.integrable
      (bestBid (coupledInterJumpAdvance r ρ δ st ev.time).p
        (coupledInterJumpAdvance r ρ δ st ev.time).s)
    exact bid_step_bounds hbook hη st ev.time _
      ⟨mul_nonneg (le_max_left _ _) hcum_nn, mul_le_of_le_one_left hcum_nn hm_le⟩
  | stratSell =>
    dsimp only [coupledJumpStep]; rw [hk]; dsimp only
    exact bid_step_bounds hbook hη st ev.time _
      ⟨le_max_left _ _, max_le (cumLiquidityBid_nonneg hbook.integrable _) (min_le_right _ _)⟩
  | exAsk =>
    dsimp only [coupledJumpStep]; rw [hk]; dsimp only
    have hm_le : max 0 (min ev.sizeOrMark 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    have htot_nn := totalLiquidityAsk_nonneg hbook.integrable
    exact ask_step_bounds hbook hη st ev.time _
      ⟨mul_nonneg (le_max_left _ _) htot_nn, mul_le_of_le_one_left htot_nn hm_le⟩
  | stratBuy =>
    dsimp only [coupledJumpStep]; rw [hk]; dsimp only
    exact ask_step_bounds hbook hη st ev.time _
      ⟨le_max_left _ _, max_le (totalLiquidityAsk_nonneg hbook.integrable) (min_le_right _ _)⟩

/-- Evaluate the piecewise trajectory `CoupledJumpState` at arbitrary time `u` given sorted jump
list `evs` starting from `st₀`, processing events with `ev.time ≤ u` and evolving via the
inter-jump ODE from the last active jump time up to `u`. -/
def coupledRollFrom (fB fA : ℝ → ℝ) (r ρ δ η : ℝ) (st₀ : CoupledJumpState)
    (evs : List CoupledRawEvent) (u : ℝ) : CoupledJumpState :=
  match evs with
  | [] => coupledInterJumpAdvance r ρ δ st₀ u
  | ev :: rest =>
      if ev.time ≤ u then
        coupledRollFrom fB fA r ρ δ η (coupledJumpStep fB fA r ρ δ η st₀ ev) rest u
      else
        coupledInterJumpAdvance r ρ δ st₀ u

/-- Unfolding of `coupledRollFrom` on an empty event list. -/
@[simp]
theorem coupledRollFrom_nil (fB fA : ℝ → ℝ) (r ρ δ η : ℝ) (st₀ : CoupledJumpState) (u : ℝ) :
    coupledRollFrom fB fA r ρ δ η st₀ [] u = coupledInterJumpAdvance r ρ δ st₀ u := by rfl

/-- Unfolding of `coupledRollFrom` on a cons event list. -/
@[simp]
theorem coupledRollFrom_cons (fB fA : ℝ → ℝ) (r ρ δ η : ℝ) (st₀ : CoupledJumpState)
    (ev : CoupledRawEvent) (rest : List CoupledRawEvent) (u : ℝ) :
    coupledRollFrom fB fA r ρ δ η st₀ (ev :: rest) u =
      if ev.time ≤ u then
        coupledRollFrom fB fA r ρ δ η (coupledJumpStep fB fA r ρ δ η st₀ ev) rest u
      else
        coupledInterJumpAdvance r ρ δ st₀ u := by rfl

lemma single_interval_D_integral_eq (r d0 t₀ t : ℝ) (ht : t₀ ≤ t) :
    interJumpResilient r d0 t₀ t = d0 - r * ∫ v in Ioc t₀ t, interJumpResilient r d0 t₀ v := by
  have hderiv : ∀ v ∈ uIcc t₀ t,
      HasDerivAt (interJumpResilient r d0 t₀) (-r * interJumpResilient r d0 t₀ v) v :=
    fun v _ ↦ hasDerivAt_interJumpResilient r d0 t₀ v
  have hcont : Continuous (interJumpResilient r d0 t₀) := by
    rw [interJumpResilient_def]; fun_prop
  have hint : IntervalIntegrable (fun v ↦ -r * interJumpResilient r d0 t₀ v) volume t₀ t :=
    (continuous_const.mul hcont).intervalIntegrable t₀ t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_of_le ht, interJumpResilient_self, integral_const_mul] at hftc
  linarith

lemma single_interval_S_integral_eq (ρ δ s0 t₀ t : ℝ) (ht : t₀ ≤ t) :
    interJumpSpread ρ δ s0 t₀ t =
      s0 - ρ * ∫ v in Ioc t₀ t, (interJumpSpread ρ δ s0 t₀ v - δ) := by
  have hderiv : ∀ v ∈ uIcc t₀ t,
      HasDerivAt (interJumpSpread ρ δ s0 t₀) (-ρ * (interJumpSpread ρ δ s0 t₀ v - δ)) v :=
    fun v _ ↦ hasDerivAt_interJumpSpread ρ δ s0 t₀ v
  have hcont : Continuous (interJumpSpread ρ δ s0 t₀) := by
    rw [interJumpSpread_def]; fun_prop
  have hint : IntervalIntegrable (fun v ↦ -ρ * (interJumpSpread ρ δ s0 t₀ v - δ)) volume t₀ t :=
    (continuous_const.mul (hcont.sub continuous_const)).intervalIntegrable t₀ t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_of_le ht, interJumpSpread_self, integral_const_mul] at hftc
  linarith

/-- Core inductive theorem for `coupledRollFrom`: on any time-sorted list `evs` with
`st₀.anchorTime ≤ ev.time` for all `ev ∈ evs` and `η ∈ [0, 1]`, establishes right-continuity,
left-limit existence, `(jPlus, jMinus, jS, jP)` bounds, exact ODE integral equations, and `δ ≤ S`.
-/
theorem coupledRollFrom_properties {fB fA : ℝ → ℝ} {UB UA r ρ δ η : ℝ}
    (hbook : IsAdmissibleOrderBook fB fA UB UA) (hη : η ∈ Icc 0 1) :
    ∀ (evs : List CoupledRawEvent) (st₀ : CoupledJumpState),
      List.Pairwise (fun a b ↦ a.time ≤ b.time) evs →
      (∀ ev ∈ evs, st₀.anchorTime ≤ ev.time) →
      let R := coupledRollFrom fB fA r ρ δ η st₀ evs
      (∀ u ≥ st₀.anchorTime,
        ContinuousWithinAt (fun v ↦ (R v).p) (Ici u) u ∧
        ContinuousWithinAt (fun v ↦ (R v).d) (Ici u) u ∧
        ContinuousWithinAt (fun v ↦ (R v).s) (Ici u) u) ∧
      (∀ u > st₀.anchorTime,
        (∃ y, Tendsto (fun v ↦ (R v).p) (𝓝[<] u) (𝓝 y)) ∧
        (∃ y, Tendsto (fun v ↦ (R v).s) (𝓝[<] u) (𝓝 y))) ∧
      (∀ ⦃u v⦄, st₀.anchorTime ≤ u → u ≤ v →
        (R u).jPlus ≤ (R v).jPlus ∧ (R u).jMinus ≤ (R v).jMinus ∧ (R u).jS ≤ (R v).jS) ∧
      (∀ u ≥ st₀.anchorTime,
        st₀.jPlus ≤ (R u).jPlus ∧ st₀.jMinus ≤ (R u).jMinus ∧ st₀.jS ≤ (R u).jS ∧
        ((R u).jPlus - st₀.jPlus) + ((R u).jMinus - st₀.jMinus) ≤
          ((1 - η) / 2) * max UA UB * ((evs.filter (fun ev ↦ ev.time ≤ u)).length : ℝ) ∧
        (R u).jS - st₀.jS ≤
          max UA UB * ((evs.filter (fun ev ↦ ev.time ≤ u)).length : ℝ) ∧
        |(R u).jP - st₀.jP| ≤
          (η / 2) * max UA UB * ((evs.filter (fun ev ↦ ev.time ≤ u)).length : ℝ)) ∧
      (∀ u ≥ st₀.anchorTime,
        IntegrableOn (fun v ↦ (R v).d) (Ioc st₀.anchorTime u) ∧
        IntegrableOn (fun v ↦ (R v).s) (Ioc st₀.anchorTime u) ∧
        (R u).d = st₀.d - r * (∫ v in Ioc st₀.anchorTime u, (R v).d) +
          (((R u).jPlus - st₀.jPlus) - ((R u).jMinus - st₀.jMinus)) ∧
        (R u).s = st₀.s - ρ * (∫ v in Ioc st₀.anchorTime u, ((R v).s - δ)) +
          ((R u).jS - st₀.jS) ∧
        (R u).p = (st₀.p - st₀.d) + (R u).d + ((R u).jP - st₀.jP)) ∧
      (δ ≤ st₀.s → ∀ u ≥ st₀.anchorTime, δ ≤ (R u).s) := by
  intro evs
  induction evs with
  | nil =>
    intro st₀ _ _
    dsimp only [coupledRollFrom]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u _
      have hp : Continuous (fun v ↦ interJumpMidPrice r st₀.p st₀.d st₀.anchorTime v) := by
        simp only [interJumpMidPrice_def, interJumpResilient_def]; fun_prop
      have hd : Continuous (fun v ↦ interJumpResilient r st₀.d st₀.anchorTime v) := by
        simp only [interJumpResilient_def]; fun_prop
      have hs : Continuous (fun v ↦ interJumpSpread ρ δ st₀.s st₀.anchorTime v) := by
        simp only [interJumpSpread_def]; fun_prop
      exact ⟨hp.continuousWithinAt, hd.continuousWithinAt, hs.continuousWithinAt⟩
    · intro u _
      have hp : Continuous (fun v ↦ interJumpMidPrice r st₀.p st₀.d st₀.anchorTime v) := by
        simp only [interJumpMidPrice_def, interJumpResilient_def]; fun_prop
      have hs : Continuous (fun v ↦ interJumpSpread ρ δ st₀.s st₀.anchorTime v) := by
        simp only [interJumpSpread_def]; fun_prop
      exact ⟨⟨_, hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩,
        ⟨_, hs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩⟩
    · intro u v _ _; simp [coupledInterJumpAdvance]
    · intro u _; simp [coupledInterJumpAdvance]
    · intro u hu
      have hD_cont : Continuous (fun v ↦ interJumpResilient r st₀.d st₀.anchorTime v) := by
        simp only [interJumpResilient_def]; fun_prop
      have hS_cont : Continuous (fun v ↦ interJumpSpread ρ δ st₀.s st₀.anchorTime v) := by
        simp only [interJumpSpread_def]; fun_prop
      refine ⟨hD_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self,
        hS_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self, ?_, ?_, ?_⟩
      · simpa [coupledInterJumpAdvance] using
          single_interval_D_integral_eq r st₀.d st₀.anchorTime u hu
      · simpa [coupledInterJumpAdvance] using
          single_interval_S_integral_eq ρ δ st₀.s st₀.anchorTime u hu
      · simp [coupledInterJumpAdvance, interJumpMidPrice_apply]
    · intro hδs u _; exact le_interJumpSpread st₀.s hδs
  | cons ev rest ih =>
    intro st₀ hpair hge_all
    have hst_ev : st₀.anchorTime ≤ ev.time := hge_all ev List.mem_cons_self
    have hev_le_rest : ∀ ev' ∈ rest, ev.time ≤ ev'.time := fun _ hev' ↦
      List.rel_of_pairwise_cons hpair hev'
    let st₁ := coupledJumpStep fB fA r ρ δ η st₀ ev
    have hbd_step := coupledJumpStep_impact_bounds hbook hη st₀ ev (r := r) (ρ := ρ) (δ := δ)
    have hst₁_anc : st₁.anchorTime = ev.time := hbd_step.2.2.2.2.2.2.1
    obtain ⟨hrc₁, hlim₁, hmono₁, hbd₁, hint₁, hsp₁⟩ := ih st₁ hpair.tail fun ev' hev' ↦
      hst₁_anc ▸ hev_le_rest ev' hev'
    rcases hbd_step with
      ⟨hjp_m, hjm_m, hjs_m, hjpm_le, hjs_le, hjp_le, _, hp_step, hd_step, hs_step⟩
    have hR_lt : ∀ v, v < ev.time →
        coupledRollFrom fB fA r ρ δ η st₀ (ev :: rest) v =
          coupledInterJumpAdvance r ρ δ st₀ v := fun v hv ↦ by
      simp [coupledRollFrom, hv.not_ge]
    have hR_ge : ∀ v, ev.time ≤ v →
        coupledRollFrom fB fA r ρ δ η st₀ (ev :: rest) v =
          coupledRollFrom fB fA r ρ δ η st₁ rest v := fun v hv ↦ by
      simp [coupledRollFrom, hv, st₁]
    have hD_pre_cont : Continuous (fun v ↦ interJumpResilient r st₀.d st₀.anchorTime v) := by
      simp only [interJumpResilient_def]; fun_prop
    have hS_pre_cont : Continuous (fun v ↦ interJumpSpread ρ δ st₀.s st₀.anchorTime v) := by
      simp only [interJumpSpread_def]; fun_prop
    have hP_pre_cont : Continuous (fun v ↦ interJumpMidPrice r st₀.p st₀.d st₀.anchorTime v) := by
      simp only [interJumpMidPrice_def, interJumpResilient_def]; fun_prop
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u _
      rcases lt_or_ge u ev.time with hu_lt | hu_ge
      · have hev_lt : ∀ᶠ v in 𝓝[Ici u] u, v < ev.time :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu_lt)
        exact ⟨hP_pre_cont.continuousWithinAt.congr_of_eventuallyEq
            (hev_lt.mono fun v hv ↦ by simp [hR_lt v hv, coupledInterJumpAdvance])
            (by simp [hR_lt u hu_lt, coupledInterJumpAdvance]),
          hD_pre_cont.continuousWithinAt.congr_of_eventuallyEq
            (hev_lt.mono fun v hv ↦ by simp [hR_lt v hv, coupledInterJumpAdvance])
            (by simp [hR_lt u hu_lt, coupledInterJumpAdvance]),
          hS_pre_cont.continuousWithinAt.congr_of_eventuallyEq
            (hev_lt.mono fun v hv ↦ by simp [hR_lt v hv, coupledInterJumpAdvance])
            (by simp [hR_lt u hu_lt, coupledInterJumpAdvance])⟩
      · have hev_ge : ∀ᶠ v in 𝓝[Ici u] u, ev.time ≤ v :=
          eventually_nhdsWithin_of_forall fun _ hv ↦ hu_ge.trans hv
        rcases hrc₁ u (hst₁_anc ▸ hu_ge) with ⟨hp1, hd1, hs1⟩
        exact ⟨hp1.congr_of_eventuallyEq (hev_ge.mono fun v hv ↦ congrArg CoupledJumpState.p
            (hR_ge v hv)) (congrArg CoupledJumpState.p (hR_ge u hu_ge)),
          hd1.congr_of_eventuallyEq (hev_ge.mono fun v hv ↦ congrArg CoupledJumpState.d
            (hR_ge v hv)) (congrArg CoupledJumpState.d (hR_ge u hu_ge)),
          hs1.congr_of_eventuallyEq (hev_ge.mono fun v hv ↦ congrArg CoupledJumpState.s
            (hR_ge v hv)) (congrArg CoupledJumpState.s (hR_ge u hu_ge))⟩
    · intro u _
      rcases le_or_gt u ev.time with hu_le | hu_gt
      · have hev_lt : ∀ᶠ v in 𝓝[<] u, v < ev.time :=
          eventually_nhdsWithin_of_forall fun _ hv ↦ lt_of_lt_of_le hv hu_le
        exact ⟨⟨_, (hP_pre_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
            (hev_lt.mono fun v hv ↦ by simp [hR_lt v hv, coupledInterJumpAdvance])⟩,
          ⟨_, (hS_pre_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
            (hev_lt.mono fun v hv ↦ by simp [hR_lt v hv, coupledInterJumpAdvance])⟩⟩
      · have hev_ge : ∀ᶠ v in 𝓝[<] u, ev.time ≤ v :=
          Eventually.mono (Ioo_mem_nhdsLT hu_gt) fun _ hv ↦ hv.1.le
        rcases hlim₁ u (hst₁_anc ▸ hu_gt) with ⟨⟨yp, hyp⟩, ⟨ys, hys⟩⟩
        exact ⟨⟨yp, hyp.congr' (hev_ge.mono fun v hv ↦ by simp [hR_ge v hv])⟩,
          ⟨ys, hys.congr' (hev_ge.mono fun v hv ↦ by simp [hR_ge v hv])⟩⟩
    · intro u v _ huv
      rcases lt_or_ge u ev.time with hu_lt | hu_ge
      · have hu_st : (coupledRollFrom fB fA r ρ δ η st₀ (ev :: rest) u).jPlus = st₀.jPlus ∧
            (coupledRollFrom fB fA r ρ δ η st₀ (ev :: rest) u).jMinus = st₀.jMinus ∧
            (coupledRollFrom fB fA r ρ δ η st₀ (ev :: rest) u).jS = st₀.jS := by
          simp [hR_lt u hu_lt, coupledInterJumpAdvance]
        rcases lt_or_ge v ev.time with hv_lt | hv_ge
        · have hv_st : (coupledRollFrom fB fA r ρ δ η st₀ (ev :: rest) v).jPlus = st₀.jPlus ∧
              (coupledRollFrom fB fA r ρ δ η st₀ (ev :: rest) v).jMinus = st₀.jMinus ∧
              (coupledRollFrom fB fA r ρ δ η st₀ (ev :: rest) v).jS = st₀.jS := by
            simp [hR_lt v hv_lt, coupledInterJumpAdvance]
          exact ⟨by linarith [hu_st.1, hv_st.1], by linarith [hu_st.2.1, hv_st.2.1],
            by linarith [hu_st.2.2, hv_st.2.2]⟩
        · rw [hR_ge v hv_ge]
          rcases hbd₁ v (hst₁_anc ▸ hv_ge) with ⟨hv1, hv2, hv3, _⟩
          exact ⟨by linarith [hu_st.1, hjp_m, hv1], by linarith [hu_st.2.1, hjm_m, hv2],
            by linarith [hu_st.2.2, hjs_m, hv3]⟩
      · rw [hR_ge u hu_ge, hR_ge v (hu_ge.trans huv)]
        exact hmono₁ (hst₁_anc ▸ hu_ge) huv
    · intro u _
      have hUstar_nn : 0 ≤ max UA UB :=
        le_trans (isRightTruncatedOrderBook_iff.mp hbook.rightTruncated).1.le (le_max_right _ _)
      rcases lt_or_ge u ev.time with hu_lt | hu_ge
      · simp only [hR_lt u hu_lt, coupledInterJumpAdvance]
        have h1η_nn : 0 ≤ (1 - η) / 2 := by linarith [hη.2]
        have hη2_nn : 0 ≤ η / 2 := by linarith [hη.1]
        exact ⟨le_rfl, le_rfl, le_rfl, by simp only [sub_self, add_zero]; positivity,
          by simp only [sub_self]; positivity, by simp only [sub_self, abs_zero]; positivity⟩
      · have hfilt : ((ev :: rest).filter (fun e ↦ e.time ≤ u)).length =
            1 + (rest.filter (fun e ↦ e.time ≤ u)).length := by
          simp [hu_ge, Nat.add_comm]
        rw [hR_ge u hu_ge]
        rcases hbd₁ u (hst₁_anc ▸ hu_ge) with ⟨hu1, hu2, hu3, hpm1, hs1, hp1⟩
        refine ⟨hjp_m.trans hu1, hjm_m.trans hu2, hjs_m.trans hu3, ?_, ?_, ?_⟩
        · rw [hfilt]; push_cast
          calc ((coupledRollFrom fB fA r ρ δ η st₁ rest u).jPlus - st₀.jPlus) +
                ((coupledRollFrom fB fA r ρ δ η st₁ rest u).jMinus - st₀.jMinus)
              = (((coupledRollFrom fB fA r ρ δ η st₁ rest u).jPlus - st₁.jPlus) +
                  ((coupledRollFrom fB fA r ρ δ η st₁ rest u).jMinus - st₁.jMinus)) +
                ((st₁.jPlus - st₀.jPlus) + (st₁.jMinus - st₀.jMinus)) := by ring
            _ ≤ ((1 - η) / 2) * max UA UB *
                  ((rest.filter (fun e ↦ e.time ≤ u)).length : ℝ) +
                ((1 - η) / 2) * max UA UB := add_le_add hpm1 hjpm_le
            _ = ((1 - η) / 2) * max UA UB *
                  (1 + ((rest.filter (fun e ↦ e.time ≤ u)).length : ℝ)) := by ring
        · rw [hfilt]; push_cast
          calc (coupledRollFrom fB fA r ρ δ η st₁ rest u).jS - st₀.jS
              = ((coupledRollFrom fB fA r ρ δ η st₁ rest u).jS - st₁.jS) +
                  (st₁.jS - st₀.jS) := by ring
            _ ≤ max UA UB * ((rest.filter (fun e ↦ e.time ≤ u)).length : ℝ) + max UA UB :=
              add_le_add hs1 hjs_le
            _ = max UA UB * (1 + ((rest.filter (fun e ↦ e.time ≤ u)).length : ℝ)) := by ring
        · rw [hfilt]; push_cast
          calc |(coupledRollFrom fB fA r ρ δ η st₁ rest u).jP - st₀.jP|
              = |((coupledRollFrom fB fA r ρ δ η st₁ rest u).jP - st₁.jP) +
                  (st₁.jP - st₀.jP)| := by ring_nf
            _ ≤ |(coupledRollFrom fB fA r ρ δ η st₁ rest u).jP - st₁.jP| +
                  |st₁.jP - st₀.jP| := abs_add_le _ _
            _ ≤ (η / 2) * max UA UB * ((rest.filter (fun e ↦ e.time ≤ u)).length : ℝ) +
                (η / 2) * max UA UB := add_le_add hp1 hjp_le
            _ = (η / 2) * max UA UB *
                  (1 + ((rest.filter (fun e ↦ e.time ≤ u)).length : ℝ)) := by ring
    · intro u hu
      rcases lt_or_ge u ev.time with hu_lt | hu_ge
      · have hDeqOn : EqOn (fun v ↦ (coupledRollFrom fB fA r ρ δ η st₀ (ev :: rest) v).d)
            (fun v ↦ interJumpResilient r st₀.d st₀.anchorTime v) (Ioc st₀.anchorTime u) :=
          fun v hv ↦ by simp [hR_lt v (hv.2.trans_lt hu_lt), coupledInterJumpAdvance]
        have hSeqOn : EqOn (fun v ↦ (coupledRollFrom fB fA r ρ δ η st₀ (ev :: rest) v).s - δ)
            (fun v ↦ interJumpSpread ρ δ st₀.s st₀.anchorTime v - δ)
            (Ioc st₀.anchorTime u) :=
          fun v hv ↦ by simp [hR_lt v (hv.2.trans_lt hu_lt), coupledInterJumpAdvance]
        refine ⟨(hD_pre_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
            hDeqOn.symm measurableSet_Ioc,
          (hS_pre_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
            (fun v hv ↦ by simp [hR_lt v (hv.2.trans_lt hu_lt), coupledInterJumpAdvance])
            measurableSet_Ioc, ?_, ?_, ?_⟩
        · rw [setIntegral_congr_fun measurableSet_Ioc hDeqOn]
          simpa [hR_lt u hu_lt, coupledInterJumpAdvance] using
            single_interval_D_integral_eq r st₀.d st₀.anchorTime u hu
        · rw [setIntegral_congr_fun measurableSet_Ioc hSeqOn]
          simpa [hR_lt u hu_lt, coupledInterJumpAdvance] using
            single_interval_S_integral_eq ρ δ st₀.s st₀.anchorTime u hu
        · simp [hR_lt u hu_lt, coupledInterJumpAdvance, interJumpMidPrice_apply]
      · have hno_ev : ∀ᵐ v ∂volume, v ≠ ev.time := by simp [ae_iff]
        have hDeq_ae : (fun v ↦ interJumpResilient r st₀.d st₀.anchorTime v) =ᵐ[volume.restrict
            (Ioc st₀.anchorTime ev.time)]
            fun v ↦ (coupledRollFrom fB fA r ρ δ η st₀ (ev :: rest) v).d := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hno_ev] with v hv hne
          simp [hR_lt v (lt_of_le_of_ne hv.2 hne), coupledInterJumpAdvance]
        have hSeq_ae : (fun v ↦ interJumpSpread ρ δ st₀.s st₀.anchorTime v) =ᵐ[volume.restrict
            (Ioc st₀.anchorTime ev.time)]
            fun v ↦ (coupledRollFrom fB fA r ρ δ η st₀ (ev :: rest) v).s := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hno_ev] with v hv hne
          simp [hR_lt v (lt_of_le_of_ne hv.2 hne), coupledInterJumpAdvance]
        have hD_left : IntegrableOn
            (fun v ↦ (coupledRollFrom fB fA r ρ δ η st₀ (ev :: rest) v).d)
            (Ioc st₀.anchorTime ev.time) :=
          (hD_pre_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr hDeq_ae
        have hS_left : IntegrableOn
            (fun v ↦ (coupledRollFrom fB fA r ρ δ η st₀ (ev :: rest) v).s)
            (Ioc st₀.anchorTime ev.time) :=
          (hS_pre_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr hSeq_ae
        rcases hint₁ u (hst₁_anc ▸ hu_ge) with ⟨hD1_int, hS1_int, hD1_sol, hS1_sol, hP1_sol⟩
        have hD_right : IntegrableOn
            (fun v ↦ (coupledRollFrom fB fA r ρ δ η st₀ (ev :: rest) v).d) (Ioc ev.time u) :=
          (hst₁_anc ▸ hD1_int).congr_fun (fun v hv ↦ by rw [hR_ge v hv.1.le]) measurableSet_Ioc
        have hS_right : IntegrableOn
            (fun v ↦ (coupledRollFrom fB fA r ρ δ η st₀ (ev :: rest) v).s) (Ioc ev.time u) :=
          (hst₁_anc ▸ hS1_int).congr_fun (fun v hv ↦ by rw [hR_ge v hv.1.le]) measurableSet_Ioc
        have hunion : Ioc st₀.anchorTime u = Ioc st₀.anchorTime ev.time ∪ Ioc ev.time u :=
          (Ioc_union_Ioc_eq_Ioc hst_ev hu_ge).symm
        have hdisj : Disjoint (Ioc st₀.anchorTime ev.time) (Ioc ev.time u) :=
          Ioc_disjoint_Ioc_of_le le_rfl
        have hD_split :
            ∫ v in Ioc st₀.anchorTime u,
              (coupledRollFrom fB fA r ρ δ η st₀ (ev :: rest) v).d =
            (∫ v in Ioc st₀.anchorTime ev.time, interJumpResilient r st₀.d st₀.anchorTime v) +
            (∫ v in Ioc st₁.anchorTime u, (coupledRollFrom fB fA r ρ δ η st₁ rest v).d) := by
          rw [hunion, setIntegral_union hdisj measurableSet_Ioc hD_left hD_right,
            ← integral_congr_ae hDeq_ae, hst₁_anc]
          congr 1
          exact setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ congrArg CoupledJumpState.d
            (hR_ge v hv.1.le)
        have hS_split :
            ∫ v in Ioc st₀.anchorTime u,
              ((coupledRollFrom fB fA r ρ δ η st₀ (ev :: rest) v).s - δ) =
            (∫ v in Ioc st₀.anchorTime ev.time,
              (interJumpSpread ρ δ st₀.s st₀.anchorTime v - δ)) +
            (∫ v in Ioc st₁.anchorTime u,
              ((coupledRollFrom fB fA r ρ δ η st₁ rest v).s - δ)) := by
          have hS_left_c : IntegrableOn
              (fun v ↦ (coupledRollFrom fB fA r ρ δ η st₀ (ev :: rest) v).s - δ)
              (Ioc st₀.anchorTime ev.time) :=
            hS_left.sub (integrableOn_const measure_Ioc_lt_top.ne)
          have hS_right_c : IntegrableOn
              (fun v ↦ (coupledRollFrom fB fA r ρ δ η st₀ (ev :: rest) v).s - δ)
              (Ioc ev.time u) :=
            hS_right.sub (integrableOn_const measure_Ioc_lt_top.ne)
          rw [hunion, setIntegral_union hdisj measurableSet_Ioc hS_left_c hS_right_c]
          have hL : ∫ v in Ioc st₀.anchorTime ev.time,
                ((coupledRollFrom fB fA r ρ δ η st₀ (ev :: rest) v).s - δ) =
              ∫ v in Ioc st₀.anchorTime ev.time,
                (interJumpSpread ρ δ st₀.s st₀.anchorTime v - δ) :=
            integral_congr_ae (hSeq_ae.symm.mono fun _ h ↦ by dsimp only at h ⊢; rw [h])
          have hR_side : ∫ v in Ioc ev.time u,
                ((coupledRollFrom fB fA r ρ δ η st₀ (ev :: rest) v).s - δ) =
              ∫ v in Ioc st₁.anchorTime u,
                ((coupledRollFrom fB fA r ρ δ η st₁ rest v).s - δ) := by
            rw [hst₁_anc]
            exact setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ by
              rw [hR_ge v hv.1.le]
          rw [hL, hR_side]
        refine ⟨hunion ▸ hD_left.union hD_right, hunion ▸ hS_left.union hS_right, ?_, ?_, ?_⟩
        · rw [hR_ge u hu_ge, hD1_sol, hD_split]
          linarith only [single_interval_D_integral_eq r st₀.d st₀.anchorTime ev.time hst_ev,
            hd_step]
        · rw [hR_ge u hu_ge, hS1_sol, hS_split]
          linarith only [single_interval_S_integral_eq ρ δ st₀.s st₀.anchorTime ev.time hst_ev,
            hs_step]
        · rw [hR_ge u hu_ge, hP1_sol]
          linarith only [hp_step, hd_step]
    · intro hδs u hu
      rcases lt_or_ge u ev.time with hu_lt | hu_ge
      · rw [hR_lt u hu_lt]
        exact le_interJumpSpread st₀.s hδs
      · rw [hR_ge u hu_ge]
        have hs1 : δ ≤ st₁.s := by
          have hsp_pre := le_interJumpSpread (ρ := ρ) (δ := δ) (u := st₀.anchorTime) (t := ev.time)
            st₀.s hδs
          linarith only [hs_step, hjs_m, hsp_pre]
        exact hsp₁ hs1 u (hst₁_anc ▸ hu_ge)

end CoupledTrajectoryConstruction

end Papers.arxiv_2511_02518
