module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lóránt Nagy, Miklós Rásonyi, "On the
   utility problem in a market where price impact is transient", arXiv:2511.12093 (v2),
   https://arxiv.org/abs/2511.12093v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12093.ContinuousVersionComp
public import Papers.arxiv_2511_12093.SingleStepSelection

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Terminal Liquidation Step and Base of Backward Induction

Formalizes the terminal boundary step (`\eqref{okt1}`–`\eqref{okt2}`), the action-independent
penultimate upper envelope $\hat{G}_{T-1}$, and `Claim \ref{claim}` of Section 5
in Lóránt Nagy and Miklós Rásonyi, *"On the utility problem in a market where price impact is
transient"* (`arXiv:2511.12093v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_12093.terminalValue`: terminal continuation utility
  $\tilde{G}_T(\omega, x, v) = u(x - B(\omega))$ (`\eqref{okt1}`).
* `Papers.arxiv_2511_12093.liquidateVec`: appends the terminal liquidation increment
  $h_T = -\sum_{k=1}^{T-1} h_k$ to a prefix vector $(h_1, \ldots, h_{T-1})$.
* `Papers.arxiv_2511_12093.terminalLiquidationPayoff`: penultimate continuation payoff
  $u(x + \kappa_T(\omega, (j, -\sum_{k=1}^{T-1} j_k)) - B(\omega))$ prior to conditioning on
  $\mathcal{F}_{T-1}$.
* `Papers.arxiv_2511_12093.exists_penultimate_value`: constructs jointly measurable, pathwise
  continuous conditional expectation versions $\tilde{G}_{T-1}$ and $\hat{G}_{T-1}$ satisfying
  `HasStepRegularity`, `HasStepUpperEnvelope`, `HasStepLowerBound` (`Claim \ref{claim}`), and
  expected-utility preservation for all $\mathcal{F}_{T-1}$-measurable state histories.

## Source correspondence

Corresponds to `impfin.tex` (`arXiv:2511.12093v2`), Section 5
(`\label{dyna}`, lines 1339–1422 and 1579–1607):
* `\eqref{okt1}` (lines 1339–1344): `terminalValue`, `measurable_terminalValue`,
  `continuous_terminalValue`, `monotone_terminalValue`.
* `\eqref{okt2}` and penultimate regularity (lines 1346–1378): `liquidateVec`,
  `terminalLiquidationPayoff`, `utility_terminal_eq_terminalLiquidationPayoff`.
* Lines 1380–1396: upper envelope $\hat{G}_{T-1}$ inside `exists_penultimate_value`.
* `Claim \ref{claim}` (lines 1411–1416 and 1579–1607): local cube lower bound inside
  `exists_penultimate_value`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_12093

open Bornology Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Terminal Value Function and Liquidation Increment Vector -/

section TerminalPrimitives

variable {Ω : Type*}

/-- Terminal continuation value function $\tilde{G}_T(\omega, x, v) = u(x - B(\omega))$,
independent of the action history $v \in \mathbb{R}^T$ (`\eqref{okt1}`). -/
@[expose] noncomputable def terminalValue {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) (u : ℝ → ℝ) (ω : Ω) (x : ℝ)
    (_v : Fin M.T → ℝ) : ℝ :=
  u (x - M.obligation ω)

/-- Definitional unfolding of `terminalValue`. -/
theorem terminalValue_def {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (M : TransientMarket P ℱ) (u : ℝ → ℝ) :
    terminalValue M u = fun ω x _ ↦ u (x - M.obligation ω) :=
  rfl

/-- Pointwise evaluation of `terminalValue`. -/
@[simp]
theorem terminalValue_apply {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (M : TransientMarket P ℱ) (u : ℝ → ℝ) (ω : Ω) (x : ℝ) (v : Fin M.T → ℝ) :
    terminalValue M u ω x v = u (x - M.obligation ω) :=
  rfl

/-- Joint $(\mathcal{F}_T \otimes \mathcal{B}(\mathbb{R} \times \mathbb{R}^T))$-measurability of
`terminalValue M u` when `u` is continuous. -/
theorem measurable_terminalValue {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (M : TransientMarket P ℱ) {u : ℝ → ℝ} (hu : Continuous u) :
    Measurable[(ℱ M.T).prod inferInstance]
      (fun p : Ω × ℝ × (Fin M.T → ℝ) ↦ terminalValue M u p.1 p.2.1 p.2.2) := by
  have hB : Measurable[(ℱ M.T).prod inferInstance]
      (fun p : Ω × ℝ × (Fin M.T → ℝ) ↦ M.obligation p.1) :=
    M.obligation_measurable.comp (@measurable_fst Ω (ℝ × (Fin M.T → ℝ)) (ℱ M.T) inferInstance)
  have hx : Measurable[(ℱ M.T).prod inferInstance]
      (fun p : Ω × ℝ × (Fin M.T → ℝ) ↦ p.2.1) :=
    continuous_fst.measurable.comp
      (@measurable_snd Ω (ℝ × (Fin M.T → ℝ)) (ℱ M.T) inferInstance)
  exact hu.measurable.comp (hx.sub hB)

/-- Pathwise joint continuity of `terminalValue M u ω` when `u` is continuous. -/
theorem continuous_terminalValue {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (M : TransientMarket P ℱ) {u : ℝ → ℝ} (hu : Continuous u) (ω : Ω) :
    Continuous (fun p : ℝ × (Fin M.T → ℝ) ↦ terminalValue M u ω p.1 p.2) :=
  hu.comp (continuous_fst.sub continuous_const)

/-- Pathwise monotonicity of `terminalValue M u ω · v` in the wealth variable when `u` is
monotone. -/
theorem monotone_terminalValue {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (M : TransientMarket P ℱ) {u : ℝ → ℝ} (hu : Monotone u) (ω : Ω) (v : Fin M.T → ℝ) :
    Monotone (fun x : ℝ ↦ terminalValue M u ω x v) := fun _ _ hx ↦
  hu (sub_le_sub_right hx _)

/-- Appends the liquidating terminal increment $h_{d+1} = -\sum_{k=1}^d j_k$ to a prefix action
vector $j \in \mathbb{R}^d$. -/
@[expose] def liquidateVec {d : ℕ} (j : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ) j (-∑ k : Fin d, j k)

/-- Definitional unfolding of `liquidateVec`. -/
theorem liquidateVec_def {d : ℕ} (j : Fin d → ℝ) :
    liquidateVec j = Fin.snoc (α := fun _ ↦ ℝ) j (-∑ k : Fin d, j k) :=
  rfl

/-- Prefix coordinates of `liquidateVec j` agree with `j`. -/
@[simp]
theorem liquidateVec_castSucc {d : ℕ} (j : Fin d → ℝ) (k : Fin d) :
    liquidateVec j k.castSucc = j k :=
  Fin.snoc_castSucc (α := fun _ ↦ ℝ) (-∑ r : Fin d, j r) j k

/-- Final coordinate of `liquidateVec j` equals `-∑ k, j k`. -/
@[simp]
theorem liquidateVec_last {d : ℕ} (j : Fin d → ℝ) :
    liquidateVec j (Fin.last d) = -∑ k : Fin d, j k :=
  Fin.snoc_last (α := fun _ ↦ ℝ) (-∑ r : Fin d, j r) j

/-- Continuity of `liquidateVec : (Fin d → ℝ) → (Fin (d + 1) → ℝ)`. -/
theorem continuous_liquidateVec {d : ℕ} : Continuous (@liquidateVec d) := by
  have h_sum_cont : Continuous (fun j : Fin d → ℝ ↦ ∑ k : Fin d, j k) := by
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact (continuous_apply k).add ih
  refine continuous_pi fun i ↦ ?_
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · simp only [liquidateVec_last]
    exact h_sum_cont.neg
  · simp only [liquidateVec_castSucc]
    exact continuous_apply k

/-- Measurability of `fun ω ↦ liquidateVec (J ω)` when `J` is measurable. -/
theorem measurable_liquidateVec {d : ℕ} {m : MeasurableSpace Ω} {J : Ω → Fin d → ℝ}
    (hJ : Measurable[m] J) :
    Measurable[m] (fun ω ↦ liquidateVec (J ω)) :=
  continuous_liquidateVec.measurable.comp hJ

/-- Penultimate continuation payoff
$u(x + \kappa_T(\omega, (j, -\sum_{k=1}^{T-1} j_k)) - B(\omega))$ indexed by $d = T - 2$, so
`d + 1 = T - 1` and `d + 2 = T`. -/
@[expose] noncomputable def terminalLiquidationPayoff {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) (u : ℝ → ℝ) (ω : Ω) (x : ℝ)
    (j : Fin ((M.T - 2) + 1) → ℝ) : ℝ :=
  u (x + innovation M ((M.T - 2) + 1) ω (liquidateVec j) - M.obligation ω)

/-- Definitional unfolding of `terminalLiquidationPayoff`. -/
theorem terminalLiquidationPayoff_def {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) (u : ℝ → ℝ) :
    terminalLiquidationPayoff M u =
      fun ω x j ↦ u (x + innovation M ((M.T - 2) + 1) ω (liquidateVec j) - M.obligation ω) :=
  rfl

/-- Pointwise evaluation of `terminalLiquidationPayoff`. -/
@[simp]
theorem terminalLiquidationPayoff_apply {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) (u : ℝ → ℝ) (ω : Ω) (x : ℝ)
    (j : Fin ((M.T - 2) + 1) → ℝ) :
    terminalLiquidationPayoff M u ω x j =
      u (x + innovation M ((M.T - 2) + 1) ω (liquidateVec j) - M.obligation ω) :=
  rfl

/-- For any liquidating strategy `X ∈ 𝒜₀`, terminal utility `u(z + ξ_T^X - B)` coincides with
`terminalLiquidationPayoff` evaluated at wealth `z + ξ_{T-1}^X` and prefix increments
`(H_1, ..., H_{T-1})`. -/
theorem utility_terminal_eq_terminalLiquidationPayoff {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) (u : ℝ → ℝ) (z : ℝ)
    {X : ℕ → Ω → ℝ} (hX : IsLiquidatingStrategy M X) (ω : Ω) :
    u (z + cashAccount M X M.T ω - M.obligation ω) =
      terminalLiquidationPayoff M u ω
        (z + cashAccount M X ((M.T - 2) + 1) ω)
        (fun i : Fin ((M.T - 2) + 1) ↦ strategyIncrement X ((i : ℕ) + 1) ω) := by
  have h_two : 2 ≤ M.T := M.two_le_T
  have hT_eq : ((M.T - 2) + 1) + 1 = M.T := by omega
  have h_ca : cashAccount M X M.T ω =
      cashAccount M X ((M.T - 2) + 1) ω +
        innovation M ((M.T - 2) + 1) ω
          (fun j : Fin (((M.T - 2) + 1) + 1) ↦ strategyIncrement X ((j : ℕ) + 1) ω) := by
    conv_lhs => rw [← hT_eq]
    exact cashAccount_succ_eq_add_innovation M X ((M.T - 2) + 1) ω
  have h_vec :
      (fun j : Fin (((M.T - 2) + 1) + 1) ↦ strategyIncrement X ((j : ℕ) + 1) ω) =
        liquidateVec (fun i : Fin ((M.T - 2) + 1) ↦ strategyIncrement X ((i : ℕ) + 1) ω) := by
    ext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [liquidateVec_last]
      have h_last_idx : (Fin.last ((M.T - 2) + 1) : ℕ) + 1 = M.T := by
        simp only [Fin.val_last]
        omega
      rw [h_last_idx, strategyIncrement_terminal_eq_neg_sum hX ω, neg_inj]
      have h_sum_eq :
          (∑ k ∈ Finset.Icc 1 (M.T - 1), strategyIncrement X k ω) =
            ∑ k : Fin ((M.T - 2) + 1), strategyIncrement X ((k : ℕ) + 1) ω := by
        rw [show M.T - 1 = (M.T - 2) + 1 by omega]
        have h_ico : Finset.Icc 1 ((M.T - 2) + 1) = Finset.Ico 1 (((M.T - 2) + 1) + 1) :=
          (Finset.Ico_add_one_right_eq_Icc 1 ((M.T - 2) + 1)).symm
        rw [h_ico, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, Finset.sum_range]
        refine Finset.sum_congr rfl fun (k : Fin ((M.T - 2) + 1)) _ ↦ ?_
        rw [Nat.add_comm 1 (k : ℕ)]
      exact h_sum_eq
    · simp only [Fin.val_castSucc, liquidateVec_castSucc]
  rw [terminalLiquidationPayoff_apply, h_ca, h_vec]
  ring_nf

end TerminalPrimitives

/-! ### 2. Innovation Lower Bounds on Compact Action Boxes -/

section InnovationBounds

variable {Ω : Type*}

private lemma abs_liquidateVec_last_le {d : ℕ} {j : Fin d → ℝ} {m : ℕ}
    (hj : ∀ i : Fin d, |j i| ≤ (m : ℝ)) :
    |liquidateVec j (Fin.last d)| ≤ (d : ℝ) * (m : ℝ) := by
  rw [liquidateVec_last, abs_neg]
  calc |∑ k : Fin d, j k|
      ≤ ∑ k : Fin d, |j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d, (m : ℝ) := Finset.sum_le_sum fun k _ ↦ hj k
    _ = (d : ℝ) * (m : ℝ) := by simp

private lemma innovation_ge_of_box_bound {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) {s : ℕ} (hs : s < M.T)
    {δ : ℝ} (hδ_pos : 0 < δ) (ω : Ω)
    (hδ_ω : ∀ t, 1 ≤ t → t ≤ M.T → δ ≤ M.depth t ω)
    {m : ℕ} {A : ℝ} (hA_nn : 0 ≤ A) {v : Fin (s + 1) → ℝ}
    (hv_pref : ∀ i : Fin s, |v i.castSucc| ≤ (m : ℝ))
    (hv_last : |v (Fin.last s)| ≤ A) :
    min (M.price (s + 1) ω * A) (-M.price (s + 1) ω * A) - M.initSpread * A -
        A * ((s : ℝ) * (m : ℝ) / δ + A / δ) ≤
      innovation M s ω v := by
  have hs1_le : s + 1 ≤ M.T := hs
  have hs1_ge : 1 ≤ s + 1 := Nat.le_add_left 1 s
  have h_price :
      min (M.price (s + 1) ω * A) (-M.price (s + 1) ω * A) ≤
        -M.price (s + 1) ω * v (Fin.last s) := by
    have h1 : -(|M.price (s + 1) ω| * A) ≤ -M.price (s + 1) ω * v (Fin.last s) := by
      have h_abs : |M.price (s + 1) ω * v (Fin.last s)| ≤ |M.price (s + 1) ω| * A := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hv_last (abs_nonneg _)
      have h_pos := neg_le_neg (abs_le.mp h_abs).2
      simpa only [neg_mul] using h_pos
    rcases le_total 0 (M.price (s + 1) ω) with hp | hp
    · rw [abs_of_nonneg hp] at h1
      have h2 : -M.price (s + 1) ω * A ≤ -M.price (s + 1) ω * v (Fin.last s) := by linarith
      exact (min_le_right _ _).trans h2
    · rw [abs_of_nonpos hp] at h1
      have h2 : M.price (s + 1) ω * A ≤ -M.price (s + 1) ω * v (Fin.last s) := by linarith
      exact (min_le_left _ _).trans h2
  have h_init :
      discount M 0 (s + 1) ω * M.initSpread ≤ M.initSpread := by
    simpa using mul_le_mul_of_nonneg_right (discount_le_one M hs1_le ω) M.initSpread_nonneg
  have h_sum_term :
      (∑ j : Fin (s + 1),
        (discount M ((j : ℕ) + 1) (s + 1) ω / M.depth ((j : ℕ) + 1) ω) * |v j|) ≤
        (s : ℝ) * (m : ℝ) / δ + A / δ := by
    rw [Fin.sum_univ_castSucc]
    have h_last_term :
        (discount M ((Fin.last s : ℕ) + 1) (s + 1) ω / M.depth ((Fin.last s : ℕ) + 1) ω) *
          |v (Fin.last s)| ≤ A / δ := by
      have h_idx : (Fin.last s : ℕ) + 1 = s + 1 := rfl
      rw [h_idx, discount_self, one_div]
      have hδ_s1 : δ ≤ M.depth (s + 1) ω := hδ_ω (s + 1) hs1_ge hs1_le
      calc (M.depth (s + 1) ω)⁻¹ * |v (Fin.last s)|
          ≤ δ⁻¹ * A := mul_le_mul (inv_anti₀ hδ_pos hδ_s1) hv_last (abs_nonneg _) (by positivity)
        _ = A / δ := (div_eq_inv_mul A δ).symm
    have h_pref_sum :
        (∑ i : Fin s,
          (discount M ((i.castSucc : ℕ) + 1) (s + 1) ω / M.depth ((i.castSucc : ℕ) + 1) ω) *
            |v i.castSucc|) ≤ (s : ℝ) * (m : ℝ) / δ := by
      calc (∑ i : Fin s,
            (discount M ((i.castSucc : ℕ) + 1) (s + 1) ω / M.depth ((i.castSucc : ℕ) + 1) ω) *
              |v i.castSucc|)
          ≤ ∑ _ : Fin s, (m : ℝ) / δ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi_ge : 1 ≤ (i.castSucc : ℕ) + 1 := Nat.le_add_left 1 _
            have hi_le : (i.castSucc : ℕ) + 1 ≤ M.T :=
              (Nat.succ_le_succ i.isLt.le).trans hs1_le
            have hδ_i : δ ≤ M.depth ((i.castSucc : ℕ) + 1) ω := hδ_ω _ hi_ge hi_le
            have h_div :
                discount M ((i.castSucc : ℕ) + 1) (s + 1) ω / M.depth ((i.castSucc : ℕ) + 1) ω ≤
                  1 / δ :=
              div_le_div₀ zero_le_one (discount_le_one M hs1_le ω) hδ_pos hδ_i
            calc (discount M ((i.castSucc : ℕ) + 1) (s + 1) ω /
                    M.depth ((i.castSucc : ℕ) + 1) ω) * |v i.castSucc|
                ≤ (1 / δ) * (m : ℝ) :=
                  mul_le_mul h_div (hv_pref i) (abs_nonneg _) (by positivity)
              _ = (m : ℝ) / δ := one_div_mul_eq_div δ (m : ℝ)
        _ = (s : ℝ) * (m : ℝ) / δ := by
            simp [mul_div_assoc]
    linarith
  have h_bracket :
      |v (Fin.last s)| *
        (discount M 0 (s + 1) ω * M.initSpread +
          ∑ j : Fin (s + 1),
            (discount M ((j : ℕ) + 1) (s + 1) ω / M.depth ((j : ℕ) + 1) ω) * |v j|) ≤
      A * (M.initSpread + ((s : ℝ) * (m : ℝ) / δ + A / δ)) := by
    have h_inner_nn : 0 ≤ discount M 0 (s + 1) ω * M.initSpread +
        ∑ j : Fin (s + 1),
          (discount M ((j : ℕ) + 1) (s + 1) ω / M.depth ((j : ℕ) + 1) ω) * |v j| := by
      refine add_nonneg (mul_nonneg (discount_nonneg M 0 (s + 1) ω) M.initSpread_nonneg) ?_
      refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (abs_nonneg _)
      have hj_ge : 1 ≤ (j : ℕ) + 1 := Nat.le_add_left 1 _
      have hj_le : (j : ℕ) + 1 ≤ M.T := (Nat.succ_le_of_lt j.isLt).trans hs1_le
      exact div_nonneg (discount_nonneg M _ _ ω) (M.depth_pos _ hj_ge hj_le ω).le
    exact mul_le_mul hv_last (add_le_add h_init h_sum_term) h_inner_nn hA_nn
  rw [innovation_def]
  linarith [show A * (M.initSpread + ((s : ℝ) * (m : ℝ) / δ + A / δ)) =
    M.initSpread * A + A * ((s : ℝ) * (m : ℝ) / δ + A / δ) by ring]

private noncomputable def penultimateCubeLower {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) (u : ℝ → ℝ) (δ : ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  let dT : ℝ := ((M.T - 1 : ℕ) : ℝ)
  let shift : ℝ := M.initSpread * (dT * (m : ℝ)) +
    (dT * (m : ℝ)) * (dT * (m : ℝ) / δ + dT * (m : ℝ) / δ)
  min
    (u (-(m : ℝ) + M.price M.T ω * (dT * (m : ℝ)) - shift - M.obligation ω))
    (u (-(m : ℝ) - M.price M.T ω * (dT * (m : ℝ)) - shift - M.obligation ω))

private lemma integrable_penultimateCubeLower {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {M : TransientMarket P ℱ} {u : ℝ → ℝ}
    (hu : IsAdmissibleUtility M u) (δ : ℝ) (m : ℕ) :
    Integrable (penultimateCubeLower M u δ m) P := by
  let dT : ℝ := ((M.T - 1 : ℕ) : ℝ)
  let shift : ℝ := M.initSpread * (dT * (m : ℝ)) +
    (dT * (m : ℝ)) * (dT * (m : ℝ) / δ + dT * (m : ℝ) / δ)
  have h1 : Integrable
      (fun ω ↦ u (-(m : ℝ) + M.price M.T ω * (dT * (m : ℝ)) - shift - M.obligation ω)) P := by
    have h_base := hu.integrable (t := 1) le_rfl M.one_lt_T (-(m : ℝ) - shift) 0 (dT * (m : ℝ))
    refine h_base.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    ring_nf
  have h2 : Integrable
      (fun ω ↦ u (-(m : ℝ) - M.price M.T ω * (dT * (m : ℝ)) - shift - M.obligation ω)) P := by
    have h_base := hu.integrable (t := 1) le_rfl M.one_lt_T (-(m : ℝ) - shift) 0 (-(dT * (m : ℝ)))
    refine h_base.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    ring_nf
  exact h1.inf h2

private lemma penultimateCubeLower_le_payoff {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {M : TransientMarket P ℱ} {u : ℝ → ℝ} (hu_mono : Monotone u)
    {δ : ℝ} (hδ_pos : 0 < δ) {ω : Ω}
    (hδ_ω : ∀ t, 1 ≤ t → t ≤ M.T → δ ≤ M.depth t ω) (m : ℕ)
    {x : ℝ} (hx : |x| ≤ (m : ℝ)) {j : Fin ((M.T - 2) + 1) → ℝ}
    (hj : ∀ i : Fin ((M.T - 2) + 1), |j i| ≤ (m : ℝ)) :
    penultimateCubeLower M u δ m ω ≤ terminalLiquidationPayoff M u ω x j := by
  have h_two : 2 ≤ M.T := M.two_le_T
  have hd_eq : (M.T - 2) + 1 = M.T - 1 := by omega
  have hT_eq : ((M.T - 2) + 1) + 1 = M.T := by omega
  have hA_nn : 0 ≤ ((M.T - 1 : ℕ) : ℝ) * (m : ℝ) := by positivity
  have hv_pref : ∀ i : Fin ((M.T - 2) + 1), |liquidateVec j i.castSucc| ≤ (m : ℝ) := fun i ↦ by
    simpa only [liquidateVec_castSucc] using hj i
  have hv_last : |liquidateVec j (Fin.last ((M.T - 2) + 1))| ≤ ((M.T - 1 : ℕ) : ℝ) * (m : ℝ) := by
    calc |liquidateVec j (Fin.last ((M.T - 2) + 1))|
        ≤ (((M.T - 2) + 1 : ℕ) : ℝ) * (m : ℝ) := abs_liquidateVec_last_le hj
      _ = ((M.T - 1 : ℕ) : ℝ) * (m : ℝ) := by simp [hd_eq]
  have h_inn := innovation_ge_of_box_bound M (by omega : (M.T - 2) + 1 < M.T) hδ_pos ω hδ_ω
    hA_nn hv_pref hv_last
  have h_cast_s : (((M.T - 2) + 1 : ℕ) : ℝ) = ((M.T - 1 : ℕ) : ℝ) := by exact_mod_cast hd_eq
  rw [hT_eq, h_cast_s] at h_inn
  have hx_lo : -(m : ℝ) ≤ x := (abs_le.mp hx).1
  dsimp only [penultimateCubeLower, terminalLiquidationPayoff]
  rw [← hu_mono.map_min]
  refine hu_mono ?_
  have h_min_arg :
      min
        (-(m : ℝ) + M.price M.T ω * (((M.T - 1 : ℕ) : ℝ) * (m : ℝ)) -
          (M.initSpread * (((M.T - 1 : ℕ) : ℝ) * (m : ℝ)) +
            (((M.T - 1 : ℕ) : ℝ) * (m : ℝ)) *
              (((M.T - 1 : ℕ) : ℝ) * (m : ℝ) / δ + ((M.T - 1 : ℕ) : ℝ) * (m : ℝ) / δ)) -
          M.obligation ω)
        (-(m : ℝ) - M.price M.T ω * (((M.T - 1 : ℕ) : ℝ) * (m : ℝ)) -
          (M.initSpread * (((M.T - 1 : ℕ) : ℝ) * (m : ℝ)) +
            (((M.T - 1 : ℕ) : ℝ) * (m : ℝ)) *
              (((M.T - 1 : ℕ) : ℝ) * (m : ℝ) / δ + ((M.T - 1 : ℕ) : ℝ) * (m : ℝ) / δ)) -
          M.obligation ω) =
      -(m : ℝ) +
        (min (M.price M.T ω * (((M.T - 1 : ℕ) : ℝ) * (m : ℝ)))
          (-M.price M.T ω * (((M.T - 1 : ℕ) : ℝ) * (m : ℝ))) -
          M.initSpread * (((M.T - 1 : ℕ) : ℝ) * (m : ℝ)) -
          (((M.T - 1 : ℕ) : ℝ) * (m : ℝ)) *
            (((M.T - 1 : ℕ) : ℝ) * (m : ℝ) / δ + ((M.T - 1 : ℕ) : ℝ) * (m : ℝ) / δ)) -
        M.obligation ω := by
    rcases le_total (M.price M.T ω * (((M.T - 1 : ℕ) : ℝ) * (m : ℝ)))
      (-M.price M.T ω * (((M.T - 1 : ℕ) : ℝ) * (m : ℝ))) with hp | hp
    · rw [min_eq_left (by linarith), min_eq_left hp]; ring
    · rw [min_eq_right (by linarith), min_eq_right hp]; ring
  rw [h_min_arg]
  exact sub_le_sub_right (add_le_add hx_lo h_inn) _

private noncomputable def claimStepIntegrand {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) (u : ℝ → ℝ) (δ : ℝ) (m : ℕ)
    (s : Fin ((M.T - 2) + 1)) (ω : Ω) : ℝ :=
  let dT : ℝ := ((M.T - 1 : ℕ) : ℝ)
  let Dm : ℝ := -(M.T : ℝ) * (m : ℝ) * M.initSpread -
    (M.T : ℝ) * (m : ℝ) ^ 2 / δ - dT * (2 * dT) * (m : ℝ) ^ 2 / δ
  let J1 : ℝ := u (-(m : ℝ) + Dm + (m : ℝ) * M.price ((s : ℕ) + 1) ω +
    (m : ℝ) * dT * M.price M.T ω - M.obligation ω)
  let J2 : ℝ := u (-(m : ℝ) + Dm - (m : ℝ) * M.price ((s : ℕ) + 1) ω +
    (m : ℝ) * dT * M.price M.T ω - M.obligation ω)
  let J3 : ℝ := u (-(m : ℝ) + Dm + (m : ℝ) * M.price ((s : ℕ) + 1) ω -
    (m : ℝ) * dT * M.price M.T ω - M.obligation ω)
  let J4 : ℝ := u (-(m : ℝ) + Dm - (m : ℝ) * M.price ((s : ℕ) + 1) ω -
    (m : ℝ) * dT * M.price M.T ω - M.obligation ω)
  min (min J1 J2) (min J3 J4)

private lemma integrable_claimStepIntegrand {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {M : TransientMarket P ℱ} {u : ℝ → ℝ}
    (hu : IsAdmissibleUtility M u) (δ : ℝ) (m : ℕ) (s : Fin ((M.T - 2) + 1)) :
    Integrable (claimStepIntegrand M u δ m s) P := by
  have h_two : 2 ≤ M.T := M.two_le_T
  have hs_ge : 1 ≤ (s : ℕ) + 1 := Nat.le_add_left 1 _
  have hs_lt : (s : ℕ) + 1 < M.T := by
    have := s.isLt
    omega
  let dT : ℝ := ((M.T - 1 : ℕ) : ℝ)
  let Dm : ℝ := -(M.T : ℝ) * (m : ℝ) * M.initSpread -
    (M.T : ℝ) * (m : ℝ) ^ 2 / δ - dT * (2 * dT) * (m : ℝ) ^ 2 / δ
  have h1 : Integrable (fun ω ↦ u (-(m : ℝ) + Dm + (m : ℝ) * M.price ((s : ℕ) + 1) ω +
      (m : ℝ) * dT * M.price M.T ω - M.obligation ω)) P :=
    hu.integrable hs_ge hs_lt (-(m : ℝ) + Dm) (m : ℝ) ((m : ℝ) * dT)
  have h2 : Integrable (fun ω ↦ u (-(m : ℝ) + Dm - (m : ℝ) * M.price ((s : ℕ) + 1) ω +
      (m : ℝ) * dT * M.price M.T ω - M.obligation ω)) P := by
    refine (hu.integrable hs_ge hs_lt (-(m : ℝ) + Dm) (-(m : ℝ)) ((m : ℝ) * dT)).congr
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    ring_nf
  have h3 : Integrable (fun ω ↦ u (-(m : ℝ) + Dm + (m : ℝ) * M.price ((s : ℕ) + 1) ω -
      (m : ℝ) * dT * M.price M.T ω - M.obligation ω)) P := by
    refine (hu.integrable hs_ge hs_lt (-(m : ℝ) + Dm) (m : ℝ) (-((m : ℝ) * dT))).congr
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    ring_nf
  have h4 : Integrable (fun ω ↦ u (-(m : ℝ) + Dm - (m : ℝ) * M.price ((s : ℕ) + 1) ω -
      (m : ℝ) * dT * M.price M.T ω - M.obligation ω)) P := by
    refine (hu.integrable hs_ge hs_lt (-(m : ℝ) + Dm) (-(m : ℝ)) (-((m : ℝ) * dT))).congr
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    ring_nf
  exact (h1.inf h2).inf (h3.inf h4)

private lemma claimStepIntegrand_le_payoff {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {M : TransientMarket P ℱ} {u : ℝ → ℝ} (hu_mono : Monotone u)
    {δ : ℝ} (hδ_pos : 0 < δ) {ω : Ω}
    (hδ_ω : ∀ t, 1 ≤ t → t ≤ M.T → δ ≤ M.depth t ω) (m : ℕ)
    {x : ℝ} (hx : |x| ≤ (m : ℝ)) {j : Fin ((M.T - 2) + 1) → ℝ}
    (hj : ∀ i : Fin ((M.T - 2) + 1), |j i| ≤ (m : ℝ))
    (s : Fin ((M.T - 2) + 1)) :
    claimStepIntegrand M u δ m s ω ≤
      terminalLiquidationPayoff M u ω
        (x + innovation M s.1 ω (fun k : Fin (s.1 + 1) ↦ j ⟨k.1, by omega⟩)) j := by
  have h_two : 2 ≤ M.T := M.two_le_T
  have hd_eq : (M.T - 2) + 1 = M.T - 1 := by omega
  have hT_eq : ((M.T - 2) + 1) + 1 = M.T := by omega
  have hs_lt : s.1 < M.T := by
    have := s.isLt
    omega
  let j_sub : Fin (s.1 + 1) → ℝ := fun k ↦ j ⟨k.1, by omega⟩
  have hj_sub_pref : ∀ i : Fin s.1, |j_sub i.castSucc| ≤ (m : ℝ) := fun i ↦ hj _
  have hj_sub_last : |j_sub (Fin.last s.1)| ≤ (m : ℝ) := hj _
  have h_inn_s := innovation_ge_of_box_bound M hs_lt hδ_pos ω hδ_ω
    (Nat.cast_nonneg m) hj_sub_pref hj_sub_last
  let A : ℝ := ((M.T - 1 : ℕ) : ℝ) * (m : ℝ)
  have hA_nn : 0 ≤ A := by positivity
  have hv_pref : ∀ i : Fin ((M.T - 2) + 1), |liquidateVec j i.castSucc| ≤ (m : ℝ) := fun i ↦ by
    simpa only [liquidateVec_castSucc] using hj i
  have hv_last : |liquidateVec j (Fin.last ((M.T - 2) + 1))| ≤ A := by
    calc |liquidateVec j (Fin.last ((M.T - 2) + 1))|
        ≤ (((M.T - 2) + 1 : ℕ) : ℝ) * (m : ℝ) := abs_liquidateVec_last_le hj
      _ = A := by simp [A, hd_eq]
  have h_inn_T := innovation_ge_of_box_bound M (by omega : (M.T - 2) + 1 < M.T) hδ_pos ω hδ_ω
    hA_nn hv_pref hv_last
  have h_cast_s : (((M.T - 2) + 1 : ℕ) : ℝ) = ((M.T - 1 : ℕ) : ℝ) := by exact_mod_cast hd_eq
  rw [hT_eq, h_cast_s] at h_inn_T
  let dT : ℝ := ((M.T - 1 : ℕ) : ℝ)
  let Dm : ℝ := -(M.T : ℝ) * (m : ℝ) * M.initSpread -
    (M.T : ℝ) * (m : ℝ) ^ 2 / δ - dT * (2 * dT) * (m : ℝ) ^ 2 / δ
  have hs1_le_T : ((s.1 + 1 : ℕ) : ℝ) ≤ (M.T : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hs_lt)
  have h_m_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have h_init_ge : -(M.T : ℝ) * (m : ℝ) * M.initSpread ≤
      -M.initSpread * (m : ℝ) - M.initSpread * A := by
    have h_sum_le : (1 : ℝ) + dT = (M.T : ℝ) := by
      dsimp only [dT]
      have : 1 + (M.T - 1) = M.T := by omega
      exact_mod_cast this
    have h_step : (M.initSpread * (m : ℝ)) * ((1 : ℝ) + dT) =
        (M.T : ℝ) * (m : ℝ) * M.initSpread := by
      rw [h_sum_le]
      ring
    dsimp only [A, dT] at h_step ⊢
    linarith
  have h_quad_s :
      -((M.T : ℝ) * (m : ℝ) ^ 2 / δ) ≤
        -((m : ℝ) * ((s.1 : ℝ) * (m : ℝ) / δ + (m : ℝ) / δ)) := by
    have h_eq : (m : ℝ) * ((s.1 : ℝ) * (m : ℝ) / δ + (m : ℝ) / δ) =
        ((s.1 + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 / δ := by
      push_cast
      ring
    rw [h_eq]
    have h_div : ((s.1 + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 / δ ≤ (M.T : ℝ) * (m : ℝ) ^ 2 / δ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs1_le_T (sq_nonneg _)) hδ_pos.le
    linarith
  have h_quad_T :
      -(dT * (2 * dT) * (m : ℝ) ^ 2 / δ) ≤
        -(A * (dT * (m : ℝ) / δ + dT * (m : ℝ) / δ)) := by
    have h_eq : A * (dT * (m : ℝ) / δ + dT * (m : ℝ) / δ) =
        dT * (2 * dT) * (m : ℝ) ^ 2 / δ := by
      dsimp only [A]
      ring
    rw [h_eq]
  have h_Dm_le :
      Dm ≤ -M.initSpread * (m : ℝ) - (m : ℝ) * ((s.1 : ℝ) * (m : ℝ) / δ + (m : ℝ) / δ) -
        M.initSpread * A - A * (dT * (m : ℝ) / δ + dT * (m : ℝ) / δ) := by
    dsimp only [Dm]
    linarith
  have hx_lo : -(m : ℝ) ≤ x := (abs_le.mp hx).1
  obtain ⟨p1, hp1⟩ : ∃ s₁ ∈ ({(1 : ℝ), -1} : Finset ℝ),
      s₁ * ((m : ℝ) * M.price (s.1 + 1) ω) ≤
        min (M.price (s.1 + 1) ω * (m : ℝ)) (-M.price (s.1 + 1) ω * (m : ℝ)) := by
    rcases le_total (M.price (s.1 + 1) ω * (m : ℝ)) (-M.price (s.1 + 1) ω * (m : ℝ)) with h | h
    · refine ⟨1, by simp, ?_⟩
      rw [min_eq_left h]
      linarith
    · refine ⟨-1, by simp, ?_⟩
      rw [min_eq_right h]
      linarith
  obtain ⟨p2, hp2⟩ : ∃ s₂ ∈ ({(1 : ℝ), -1} : Finset ℝ),
      s₂ * ((m : ℝ) * dT * M.price M.T ω) ≤
        min (M.price M.T ω * A) (-M.price M.T ω * A) := by
    rcases le_total (M.price M.T ω * A) (-M.price M.T ω * A) with h | h
    · refine ⟨1, by simp, ?_⟩
      rw [min_eq_left h]
      dsimp only [A]
      linarith
    · refine ⟨-1, by simp, ?_⟩
      rw [min_eq_right h]
      dsimp only [A]
      linarith
  have h_arg_bound :
      -(m : ℝ) + Dm + p1 * ((m : ℝ) * M.price (s.1 + 1) ω) +
          p2 * ((m : ℝ) * dT * M.price M.T ω) - M.obligation ω ≤
        x + innovation M s.1 ω j_sub +
          innovation M ((M.T - 2) + 1) ω (liquidateVec j) - M.obligation ω := by
    dsimp only [A, dT] at h_inn_T hp2 h_Dm_le
    linarith
  dsimp only [claimStepIntegrand, terminalLiquidationPayoff]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
  rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl
  · refine ((min_le_left _ _).trans (min_le_left _ _)).trans (hu_mono ?_)
    dsimp only [Dm, dT] at h_arg_bound ⊢
    linarith
  · refine ((min_le_right _ _).trans (min_le_left _ _)).trans (hu_mono ?_)
    dsimp only [Dm, dT] at h_arg_bound ⊢
    linarith
  · refine ((min_le_left _ _).trans (min_le_right _ _)).trans (hu_mono ?_)
    dsimp only [Dm, dT] at h_arg_bound ⊢
    linarith
  · refine ((min_le_right _ _).trans (min_le_right _ _)).trans (hu_mono ?_)
    dsimp only [Dm, dT] at h_arg_bound ⊢
    linarith

end InnovationBounds

/-! ### 3. Construction of Penultimate Value Function $\tilde{G}_{T-1}$ and Envelope $\hat{G}_{T-1}$
-/

section PenultimateConstruction

variable {Ω : Type*}

private def packPenultimate {d : ℕ} (x : ℝ) (j : Fin (d + 1) → ℝ) : Fin (d + 2) → ℝ :=
  Fin.cons (α := fun _ ↦ ℝ) x j

private def unpackPenX {d : ℕ} (z : Fin (d + 2) → ℝ) : ℝ := z 0

private def unpackPenJ {d : ℕ} (z : Fin (d + 2) → ℝ) : Fin (d + 1) → ℝ := fun i ↦ z i.succ

private lemma packPenultimate_unpack {d : ℕ} (z : Fin (d + 2) → ℝ) :
    packPenultimate (unpackPenX z) (unpackPenJ z) = z := by
  ext i
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> rfl

private lemma continuous_packPenultimate {d : ℕ} :
    Continuous (fun p : ℝ × (Fin (d + 1) → ℝ) ↦ packPenultimate p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · exact continuous_fst
  · exact (continuous_apply k).comp continuous_snd

private lemma continuous_unpackPen {d : ℕ} :
    Continuous (fun z : Fin (d + 2) → ℝ ↦ (unpackPenX z, unpackPenJ z)) :=
  (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)

private lemma tendsto_atTop_of_antitone_subseq_pen {a : ℕ → ℝ} (ha : Antitone a)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) {l : ℝ}
    (hφ_lim : Tendsto (fun k ↦ a (φ k)) atTop (𝓝 l)) :
    Tendsto a atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop] at hφ_lim ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hφ_lim ε hε
  refine ⟨φ K, fun n hn ↦ ?_⟩
  have h_le_2 : a n ≤ a (φ K) := ha hn
  have h_le_1 : a (φ (K + n)) ≤ a n :=
    ha ((Nat.le_add_left n K).trans (hφ_mono.id_le (K + n)))
  have h_K_dist := abs_lt.mp (by simpa [Real.dist_eq] using hK K le_rfl)
  have h_Kn_dist := abs_lt.mp (by simpa [Real.dist_eq] using hK (K + n) (Nat.le_add_right K n))
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Existence and regularity of the penultimate dynamic programming value function
$\tilde{G}_{T-1}$ and upper envelope $\hat{G}_{T-1}$ (`\eqref{okt2}`, lines 1380–1422, and
`Claim \ref{claim}`). With `d = M.T - 2`, `d + 1 = M.T - 1` and `d + 2 = M.T`. -/
theorem exists_penultimate_value {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ)
    [ℱ.IsComplete P] {u : ℝ → ℝ} (hu : IsAdmissibleUtility M u)
    (hδ : HasDepthLowerBound M) :
    ∃ (G_pen : Ω → ℝ → (Fin ((M.T - 2) + 1) → ℝ) → ℝ)
      (Ghat_pen : Ω → ℝ → ℝ) (C : ℝ),
      0 < C ∧
      HasStepRegularity P (M.T - 2) (ℱ (M.T - 1)) G_pen ∧
      HasStepUpperEnvelope P (M.T - 2) C G_pen Ghat_pen ∧
      HasStepLowerBound P M (M.T - 2) (ℱ (M.T - 1)) G_pen ∧
      (∀ (ω : Ω) (x : ℝ) (j : Fin ((M.T - 2) + 1) → ℝ), G_pen ω x j ≤ C) ∧
      ∀ {X : Ω → ℝ} {J : Ω → Fin ((M.T - 2) + 1) → ℝ},
        Measurable[ℱ (M.T - 1)] X → Measurable[ℱ (M.T - 1)] J →
        expectedUtility P (fun ω ↦ terminalLiquidationPayoff M u ω (X ω) (J ω)) =
          expectedUtility P (fun ω ↦ G_pen ω (X ω) (J ω)) := by
  have h_two : 2 ≤ M.T := M.two_le_T
  let d : ℕ := M.T - 2
  have hd2_eq : d + 2 = M.T := by omega
  have hd_lt : d + 1 < M.T := by omega
  let ℋ : MeasurableSpace Ω := ℱ (M.T - 1)
  have hℋm : ℋ ≤ mΩ := ℱ.le (M.T - 1)
  obtain ⟨Cu, hCu_nn, hCu_bound⟩ := hu.exists_nonneg_upper_bound
  let C : ℝ := max Cu 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right Cu 1)
  have hCu_le_C : Cu ≤ C := le_max_left Cu 1
  obtain ⟨δ, hδ_pos, hδ_ae⟩ := hδ.ae_forall
  let Z : Ω → (Fin (d + 2) → ℝ) → ℝ := fun ω z ↦
    terminalLiquidationPayoff M u ω (unpackPenX z) (unpackPenJ z)
  let mProd : MeasurableSpace (Ω × (Fin (d + 2) → ℝ)) :=
    @MeasurableSpace.prod Ω (Fin (d + 2) → ℝ) mΩ inferInstance
  have hZ_joint_meas : @Measurable (Ω × (Fin (d + 2) → ℝ)) ℝ mProd _
      (Function.uncurry Z) := by
    have h_fst_m : @Measurable (Ω × (Fin (d + 2) → ℝ)) Ω mProd mΩ Prod.fst :=
      @measurable_fst Ω (Fin (d + 2) → ℝ) mΩ inferInstance
    have h_snd_m :
        @Measurable (Ω × (Fin (d + 2) → ℝ)) (Fin (d + 2) → ℝ) mProd inferInstance Prod.snd :=
      @measurable_snd Ω (Fin (d + 2) → ℝ) mΩ inferInstance
    have h_inn_base :
        @Measurable ((Fin (d + 2) → ℝ) × Ω) ℝ
          (@MeasurableSpace.prod (Fin (d + 2) → ℝ) Ω inferInstance mΩ) _
        (fun q : (Fin (d + 2) → ℝ) × Ω ↦ innovation M (d + 1) q.2 q.1) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun ω ↦ continuous_innovation M (d + 1) ω)
        (fun v ↦ measurable_innovation_ambient M hd_lt v)
    have h_unpJ_meas : @Measurable (Fin (d + 2) → ℝ) (Fin (d + 1) → ℝ)
        inferInstance inferInstance unpackPenJ :=
      (continuous_pi fun i : Fin (d + 1) ↦ continuous_apply i.succ).measurable
    have h_vec_joint : @Measurable (Ω × (Fin (d + 2) → ℝ)) (Fin (d + 2) → ℝ)
        mProd inferInstance
        (fun p : Ω × (Fin (d + 2) → ℝ) ↦ liquidateVec (unpackPenJ p.2)) :=
      continuous_liquidateVec.measurable.comp (h_unpJ_meas.comp h_snd_m)
    have h_inn_joint : @Measurable (Ω × (Fin (d + 2) → ℝ)) ℝ mProd _
        (fun p : Ω × (Fin (d + 2) → ℝ) ↦
          innovation M (d + 1) p.1 (liquidateVec (unpackPenJ p.2))) :=
      h_inn_base.comp (h_vec_joint.prodMk h_fst_m)
    have hx_joint : @Measurable (Ω × (Fin (d + 2) → ℝ)) ℝ mProd _
        (fun p ↦ unpackPenX p.2) :=
      (continuous_apply (0 : Fin (d + 2))).measurable.comp h_snd_m
    have hB_joint : @Measurable (Ω × (Fin (d + 2) → ℝ)) ℝ mProd _
        (fun p : Ω × (Fin (d + 2) → ℝ) ↦ M.obligation p.1) :=
      M.obligation_measurable_ambient.comp h_fst_m
    exact hu.continuous.measurable.comp ((hx_joint.add h_inn_joint).sub hB_joint)
  have hZ_cont_all : ∀ ω : Ω, Continuous (Z ω) := fun ω ↦ by
    have h_inn_cont : Continuous (fun z : Fin (d + 2) → ℝ ↦
        innovation M (d + 1) ω (liquidateVec (unpackPenJ z))) :=
      (continuous_innovation M (d + 1) ω).comp
        (continuous_liquidateVec.comp (continuous_snd.comp continuous_unpackPen))
    exact hu.continuous.comp
      (((continuous_fst.comp continuous_unpackPen).add h_inn_cont).sub continuous_const)
  have hZ_cont : ∀ᵐ ω ∂P, Continuous (Z ω) := Eventually.of_forall hZ_cont_all
  have hZ_meas : ∀ z : Fin (d + 2) → ℝ, AEMeasurable (fun ω ↦ Z ω z) P := fun z ↦
    (hZ_joint_meas.comp
      ((@measurable_id Ω mΩ).prodMk (@measurable_const (Fin (d + 2) → ℝ) Ω _ mΩ z))).aemeasurable
  have hZ_low_cube : ∀ N : ℕ, ∃ L_N : Ω → ℝ, Integrable L_N P ∧
      ∀ᵐ ω ∂P, ∀ z : Fin (d + 2) → ℝ, (∀ i : Fin (d + 2), |z i| ≤ (N : ℝ)) →
        L_N ω ≤ Z ω z := by
    intro N
    refine ⟨penultimateCubeLower M u δ N, integrable_penultimateCubeLower hu δ N, ?_⟩
    filter_upwards [hδ_ae] with ω hω_δ z hz
    exact penultimateCubeLower_le_payoff hu.monotone hδ_pos hω_δ N (hz 0) (fun i ↦ hz i.succ)
  have hZ_loc : ∀ N : ℕ, ∃ B_N : Ω → ℝ, Integrable B_N P ∧
      ∀ᵐ ω ∂P, ∀ z : Fin (d + 2) → ℝ, (∀ i : Fin (d + 2), |z i| ≤ (N : ℝ)) →
        |Z ω z| ≤ B_N ω := by
    intro N
    obtain ⟨L_N, hLN_int, hLN_ae⟩ := hZ_low_cube N
    refine ⟨fun ω ↦ |L_N ω| + |C|, hLN_int.abs.add (integrable_const |C|), ?_⟩
    filter_upwards [hLN_ae] with ω hω_lo z hz
    have h1 := hω_lo z hz
    have h2 : Z ω z ≤ C := (hCu_bound _).trans hCu_le_C
    rw [abs_le]
    exact ⟨by linarith [abs_nonneg C, neg_abs_le (L_N ω)],
      h2.trans ((le_abs_self C).trans (le_add_of_nonneg_left (abs_nonneg (L_N ω))))⟩
  obtain ⟨l_pen, hl_cont, hl_meas, hl_cond⟩ :=
    exists_continuous_condExp_piReal (d + 2) (m := ℋ) (P := P) hZ_cont hZ_meas hZ_loc
  let G_raw : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ := fun ω x j ↦ l_pen ω (packPenultimate x j)
  have hG_raw_cont : ∀ ω : Ω, Continuous (fun p : ℝ × (Fin (d + 1) → ℝ) ↦ G_raw ω p.1 p.2) :=
    fun ω ↦ (hl_cont ω).comp continuous_packPenultimate
  have hG_raw_meas : Measurable[ℋ.prod inferInstance]
      (fun p : Ω × ℝ × (Fin (d + 1) → ℝ) ↦ G_raw p.1 p.2.1 p.2.2) :=
    hl_meas.comp ((@measurable_fst Ω (ℝ × (Fin (d + 1) → ℝ)) ℋ inferInstance).prodMk
      (continuous_packPenultimate.measurable.comp
        (@measurable_snd Ω (ℝ × (Fin (d + 1) → ℝ)) ℋ inferInstance)))
  have h_payoff_int : ∀ (x : ℝ) (j : Fin (d + 1) → ℝ),
      Integrable (fun ω ↦ terminalLiquidationPayoff M u ω x j) P := by
    intro x j
    obtain ⟨N, hN⟩ := exists_nat_ge (max |x| (∑ i : Fin (d + 1), |j i|))
    obtain ⟨B_N, hBN_int, hBN_ae⟩ := hZ_loc N
    change Integrable (fun ω ↦ Z ω (packPenultimate x j)) P
    refine Integrable.mono' hBN_int (hZ_meas (packPenultimate x j)).aestronglyMeasurable ?_
    filter_upwards [hBN_ae] with ω hω
    refine hω (packPenultimate x j) fun i ↦ ?_
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · exact (le_max_left _ _).trans hN
    · exact (Finset.single_le_sum (fun r _ ↦ abs_nonneg (j r)) (Finset.mem_univ k)).trans
        ((le_max_right _ _).trans hN)
  have h_raw_cond : ∀ (x : ℝ) (j : Fin (d + 1) → ℝ),
      P[fun ω ↦ terminalLiquidationPayoff M u ω x j | ℋ] =ᵐ[P] fun ω ↦ G_raw ω x j :=
    fun x j ↦ hl_cond (packPenultimate x j)
  have h_raw_mono_ae : ∀ᵐ ω ∂P, ∀ (x₁ x₂ : ℝ), x₁ ≤ x₂ →
      ∀ (j : Fin (d + 1) → ℝ), G_raw ω x₁ j ≤ G_raw ω x₂ j := by
    have h_rat : ∀ᵐ ω ∂P, ∀ (q₁ q₂ : ℚ) (qj : Fin (d + 1) → ℚ), q₁ ≤ q₂ →
        G_raw ω (q₁ : ℝ) (fun i ↦ (qj i : ℝ)) ≤ G_raw ω (q₂ : ℝ) (fun i ↦ (qj i : ℝ)) := by
      rw [ae_all_iff]; intro q₁
      rw [ae_all_iff]; intro q₂
      rw [ae_all_iff]; intro qj
      by_cases hq : q₁ ≤ q₂
      · have h_ce := condExp_mono (m := ℋ)
          (h_payoff_int (q₁ : ℝ) (fun i ↦ (qj i : ℝ)))
          (h_payoff_int (q₂ : ℝ) (fun i ↦ (qj i : ℝ)))
          (Eventually.of_forall fun ω ↦ hu.monotone (by gcongr))
        filter_upwards [h_raw_cond (q₁ : ℝ) (fun i ↦ (qj i : ℝ)),
          h_raw_cond (q₂ : ℝ) (fun i ↦ (qj i : ℝ)), h_ce] with ω h1 h2 h3 _
        simpa only [← h1, ← h2] using h3
      · exact Eventually.of_forall fun _ hbad ↦ False.elim (hq hbad)
    filter_upwards [h_rat] with ω hω x₁ x₂ hx j
    have h_approx : ∀ n : ℕ, ∃ (q₁ q₂ : ℚ) (qj : Fin (d + 1) → ℚ), q₁ ≤ q₂ ∧
        |(q₁ : ℝ) - x₁| < 1 / ((n : ℝ) + 1) ∧ |(q₂ : ℝ) - x₂| < 1 / ((n : ℝ) + 1) ∧
        ∀ i : Fin (d + 1), |(qj i : ℝ) - j i| < 1 / ((n : ℝ) + 1) := by
      intro n
      have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self x₁ hε)
      obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (lt_add_of_pos_right x₂ hε)
      have h_j : ∀ i : Fin (d + 1), ∃ r : ℚ, |(r : ℝ) - j i| < 1 / ((n : ℝ) + 1) := fun i ↦ by
        obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (sub_lt_self (j i) hε)
        exact ⟨r, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      choose qj hqj using h_j
      exact ⟨q₁, q₂, qj, Rat.cast_le.mp (hq₁_hi.le.trans (hx.trans hq₂_lo.le)),
        abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, hqj⟩
    choose q₁ q₂ qj hq₁₂ hq₁_err hq₂_err hqj_err using h_approx
    have h_lim : ∀ (x₀ : ℝ) (q : ℕ → ℚ),
        (∀ n : ℕ, |(q n : ℝ) - x₀| < 1 / ((n : ℝ) + 1)) →
        Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 x₀) := fun x₀ q hq ↦
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ by simpa [Real.norm_eq_abs] using (hq n).le)
          tendsto_one_div_add_atTop_nhds_zero_nat)
    have h_lim_j : Tendsto (fun n : ℕ ↦ (fun i : Fin (d + 1) ↦ (qj n i : ℝ))) atTop (𝓝 j) :=
      tendsto_pi_nhds.mpr fun i ↦ h_lim (j i) (fun n ↦ qj n i) (fun n ↦ hqj_err n i)
    have h_cont : ∀ (x₀ : ℝ) (qx : ℕ → ℚ),
        (∀ n : ℕ, |(qx n : ℝ) - x₀| < 1 / ((n : ℝ) + 1)) →
        Tendsto (fun n : ℕ ↦ G_raw ω (qx n : ℝ) (fun i ↦ (qj n i : ℝ)))
          atTop (𝓝 (G_raw ω x₀ j)) := by
      intro x₀ qx hqx
      have ht := (hG_raw_cont ω).tendsto (x₀, j)
      rw [nhds_prod_eq] at ht
      exact ht.comp ((h_lim x₀ qx hqx).prodMk h_lim_j)
    exact le_of_tendsto_of_tendsto (h_cont x₁ q₁ hq₁_err) (h_cont x₂ q₂ hq₂_err)
      (Eventually.of_forall fun n ↦ hω (q₁ n) (q₂ n) (qj n) (hq₁₂ n))
  have h_raw_le_C_ae : ∀ᵐ ω ∂P, ∀ (x : ℝ) (j : Fin (d + 1) → ℝ), G_raw ω x j ≤ C := by
    have h_rat : ∀ᵐ ω ∂P, ∀ (q : ℚ) (qj : Fin (d + 1) → ℚ),
        G_raw ω (q : ℝ) (fun i ↦ (qj i : ℝ)) ≤ C := by
      rw [ae_all_iff]; intro q
      rw [ae_all_iff]; intro qj
      have h_ce := condExp_mono (m := ℋ)
        (h_payoff_int (q : ℝ) (fun i ↦ (qj i : ℝ)))
        (integrable_const C)
        (Eventually.of_forall fun _ ↦ (hCu_bound _).trans hCu_le_C)
      filter_upwards [h_raw_cond (q : ℝ) (fun i ↦ (qj i : ℝ)), h_ce] with ω h1 h2
      have hC_eq : (P[fun _ : Ω ↦ C | ℋ]) ω = C := congrFun (condExp_const hℋm C) ω
      simpa only [← h1, hC_eq] using h2
    filter_upwards [h_rat] with ω hω x j
    have h_approx : ∀ n : ℕ, ∃ (qx : ℚ) (qj : Fin (d + 1) → ℚ),
        |(qx : ℝ) - x| < 1 / ((n : ℝ) + 1) ∧
        ∀ i : Fin (d + 1), |(qj i : ℝ) - j i| < 1 / ((n : ℝ) + 1) := by
      intro n
      have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨qx, hqx₁, hqx₂⟩ := exists_rat_btwn (sub_lt_self x hε)
      have h_j : ∀ i : Fin (d + 1), ∃ r : ℚ, |(r : ℝ) - j i| < 1 / ((n : ℝ) + 1) := fun i ↦ by
        obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (sub_lt_self (j i) hε)
        exact ⟨r, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      choose qj hqj using h_j
      exact ⟨qx, qj, abs_lt.mpr ⟨by linarith, by linarith⟩, hqj⟩
    choose qx qj hqx_err hqj_err using h_approx
    have h_lim : ∀ (x₀ : ℝ) (q : ℕ → ℚ),
        (∀ n : ℕ, |(q n : ℝ) - x₀| < 1 / ((n : ℝ) + 1)) →
        Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 x₀) := fun x₀ q hq ↦
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ by simpa [Real.norm_eq_abs] using (hq n).le)
          tendsto_one_div_add_atTop_nhds_zero_nat)
    have h_lim_j : Tendsto (fun n : ℕ ↦ (fun i : Fin (d + 1) ↦ (qj n i : ℝ))) atTop (𝓝 j) :=
      tendsto_pi_nhds.mpr fun i ↦ h_lim (j i) (fun n ↦ qj n i) (fun n ↦ hqj_err n i)
    have ht := (hG_raw_cont ω).tendsto (x, j)
    rw [nhds_prod_eq] at ht
    exact le_of_tendsto (ht.comp ((h_lim x qx hqx_err).prodMk h_lim_j))
      (Eventually.of_forall fun n ↦ hω (qx n) (qj n))
  let Ω_good : Set Ω :=
    {ω : Ω | (∀ (x₁ x₂ : ℝ), x₁ ≤ x₂ → ∀ (j : Fin (d + 1) → ℝ), G_raw ω x₁ j ≤ G_raw ω x₂ j) ∧
      ∀ (x : ℝ) (j : Fin (d + 1) → ℝ), G_raw ω x j ≤ C}
  have hΩ_good_ae : ∀ᵐ ω ∂P, ω ∈ Ω_good := h_raw_mono_ae.and h_raw_le_C_ae
  have hΩ_good_meas : MeasurableSet[ℋ] Ω_good := by
    have h_compl : MeasurableSet[ℋ] (Ω_goodᶜ) :=
      Filtration.IsComplete.measurableSet_of_null (ae_iff.mp hΩ_good_ae) (M.T - 1)
    simpa only [compl_compl] using h_compl.compl
  let G_pen : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ := fun ω x j ↦
    Ω_good.indicator (fun ω' ↦ G_raw ω' x j) ω
  have hG_pen_meas : Measurable[ℋ.prod inferInstance]
      (fun p : Ω × ℝ × (Fin (d + 1) → ℝ) ↦ G_pen p.1 p.2.1 p.2.2) := by
    have h_eq : (fun p : Ω × ℝ × (Fin (d + 1) → ℝ) ↦ G_pen p.1 p.2.1 p.2.2) =
        (Ω_good.prod Set.univ).indicator
          (fun p : Ω × ℝ × (Fin (d + 1) → ℝ) ↦ G_raw p.1 p.2.1 p.2.2) := by
      ext ⟨ω, x, j⟩
      by_cases hω : ω ∈ Ω_good
      · have h_mem : (ω, x, j) ∈ Ω_good.prod Set.univ := ⟨hω, trivial⟩
        simp [G_pen, Set.indicator_of_mem hω, Set.indicator_of_mem h_mem]
      · have h_nmem : (ω, x, j) ∉ Ω_good.prod Set.univ := fun h ↦ hω h.1
        simp [G_pen, Set.indicator_of_notMem hω, Set.indicator_of_notMem h_nmem]
    rw [h_eq]
    exact hG_raw_meas.indicator (hΩ_good_meas.prod MeasurableSet.univ)
  have hG_pen_cont : ∀ ω : Ω, Continuous (fun p : ℝ × (Fin (d + 1) → ℝ) ↦ G_pen ω p.1 p.2) :=
    fun ω ↦ by
      by_cases hω : ω ∈ Ω_good
      · have h_fn : (fun p : ℝ × (Fin (d + 1) → ℝ) ↦ G_pen ω p.1 p.2) =
            fun p : ℝ × (Fin (d + 1) → ℝ) ↦ G_raw ω p.1 p.2 :=
          funext fun _ ↦ Set.indicator_of_mem hω _
        rw [h_fn]
        exact hG_raw_cont ω
      · have h_fn : (fun p : ℝ × (Fin (d + 1) → ℝ) ↦ G_pen ω p.1 p.2) = 0 :=
          funext fun _ ↦ Set.indicator_of_notMem hω _
        rw [h_fn]
        exact continuous_const
  have hG_pen_mono : ∀ (ω : Ω) (j : Fin (d + 1) → ℝ), Monotone (fun x : ℝ ↦ G_pen ω x j) :=
    fun ω j x₁ x₂ hx ↦ by
      by_cases hω : ω ∈ Ω_good
      · simpa only [G_pen, Set.indicator_of_mem hω] using hω.1 x₁ x₂ hx j
      · simp [G_pen, Set.indicator_of_notMem hω]
  have hG_pen_le_C : ∀ (ω : Ω) (x : ℝ) (j : Fin (d + 1) → ℝ), G_pen ω x j ≤ C := fun ω x j ↦ by
    by_cases hω : ω ∈ Ω_good
    · simpa only [G_pen, Set.indicator_of_mem hω] using hω.2 x j
    · simp only [G_pen, Set.indicator_of_notMem hω]
      exact hC_pos.le
  have hG_pen_cond : ∀ (x : ℝ) (j : Fin (d + 1) → ℝ),
      P[fun ω ↦ terminalLiquidationPayoff M u ω x j | ℋ] =ᵐ[P] fun ω ↦ G_pen ω x j := by
    intro x j
    filter_upwards [h_raw_cond x j, hΩ_good_ae] with ω h1 h2
    rw [h1]
    simp only [G_pen, Set.indicator_of_mem h2]
  let g_vec : Ω → (Fin (d + 2) → ℝ) → ℝ := fun ω z ↦ G_pen ω (unpackPenX z) (unpackPenJ z)
  have hg_vec_meas : Measurable[ℋ.prod inferInstance] (Function.uncurry g_vec) :=
    hG_pen_meas.comp ((@measurable_fst Ω (Fin (d + 2) → ℝ) ℋ inferInstance).prodMk
      (continuous_unpackPen.measurable.comp
        (@measurable_snd Ω (Fin (d + 2) → ℝ) ℋ inferInstance)))
  have hg_vec_cont : ∀ ω : Ω, Continuous (g_vec ω) := fun ω ↦
    (hG_pen_cont ω).comp continuous_unpackPen
  have hg_vec_cond : ∀ z : Fin (d + 2) → ℝ, P[fun ω ↦ Z ω z | ℋ] =ᵐ[P] fun ω ↦ g_vec ω z :=
    fun z ↦ hG_pen_cond (unpackPenX z) (unpackPenJ z)
  have hA1_pen : HasStepRegularity P d ℋ G_pen :=
    (hasStepRegularity_iff P d ℋ G_pen).mpr
      ⟨hG_pen_meas, Eventually.of_forall fun ω ↦ ⟨hG_pen_cont ω, hG_pen_mono ω⟩⟩
  let shiftMax : Ω → ℝ := fun ω ↦ (M.price M.T ω) ^ 2 * M.depth M.T ω / 4
  have h_shift_nn : ∀ ω : Ω, 0 ≤ shiftMax ω := fun ω ↦ by
    have hδT := M.depth_pos M.T M.one_le_T le_rfl ω
    dsimp only [shiftMax]
    positivity
  have h_shift_meas : @Measurable Ω ℝ mΩ _ shiftMax :=
    (((M.price_measurable le_rfl).pow_const 2).mul
      (M.depth_measurable M.one_le_T le_rfl)).div_const 4
  let Zhat : Ω → (Fin 1 → ℝ) → ℝ := fun ω y ↦ u (y 0 + shiftMax ω - M.obligation ω)
  have hZhat_cont : ∀ᵐ ω ∂P, Continuous (Zhat ω) := Eventually.of_forall fun ω ↦
    hu.continuous.comp (((continuous_apply 0).add continuous_const).sub continuous_const)
  have hZhat_meas : ∀ y : Fin 1 → ℝ, AEMeasurable (fun ω ↦ Zhat ω y) P := fun y ↦
    (hu.continuous.measurable.comp
      (((measurable_const.add h_shift_meas).sub M.obligation_measurable_ambient))).aemeasurable
  have hZhat_loc : ∀ N : ℕ, ∃ B_N : Ω → ℝ, Integrable B_N P ∧
      ∀ᵐ ω ∂P, ∀ y : Fin 1 → ℝ, (∀ i : Fin 1, |y i| ≤ (N : ℝ)) → |Zhat ω y| ≤ B_N ω := by
    intro N
    let L_N : Ω → ℝ := fun ω ↦ u (-(N : ℝ) - M.obligation ω)
    refine ⟨fun ω ↦ |L_N ω| + |C|, (hu.integrable_const_sub (-(N : ℝ))).abs.add
      (integrable_const |C|), Eventually.of_forall fun ω y hy ↦ ?_⟩
    have h_arg : -(N : ℝ) - M.obligation ω ≤ y 0 + shiftMax ω - M.obligation ω := by
      linarith [(abs_le.mp (hy 0)).1, h_shift_nn ω]
    have h_lo : L_N ω ≤ Zhat ω y := hu.monotone h_arg
    have h_hi : Zhat ω y ≤ C := (hCu_bound _).trans hCu_le_C
    rw [abs_le]
    exact ⟨by linarith [abs_nonneg C, neg_abs_le (L_N ω)],
      h_hi.trans ((le_abs_self C).trans (le_add_of_nonneg_left (abs_nonneg (L_N ω))))⟩
  obtain ⟨l_hat, hlhat_cont, hlhat_meas, hlhat_cond⟩ :=
    exists_continuous_condExp_piReal 1 (m := ℋ) (P := P) hZhat_cont hZhat_meas hZhat_loc
  let Ghat_pen : Ω → ℝ → ℝ := fun ω x ↦ l_hat ω (fun _ ↦ x)
  have hGhat_meas : Measurable[ℋ.prod inferInstance] (Function.uncurry Ghat_pen) :=
    hlhat_meas.comp ((@measurable_fst Ω ℝ ℋ inferInstance).prodMk
      ((continuous_pi fun _ : Fin 1 ↦ continuous_id).measurable.comp
        (@measurable_snd Ω ℝ ℋ inferInstance)))
  have hGhat_cont : ∀ ω : Ω, Continuous (Ghat_pen ω) := fun ω ↦
    (hlhat_cont ω).comp (continuous_pi fun _ : Fin 1 ↦ continuous_id)
  have hZhat_int : ∀ x : ℝ, Integrable (fun ω ↦ Zhat ω (fun _ ↦ x)) P := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    obtain ⟨B_N, hBN_int, hBN_ae⟩ := hZhat_loc N
    exact Integrable.mono' hBN_int (hZhat_meas (fun _ ↦ x)).aestronglyMeasurable
      (hBN_ae.mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω (fun _ ↦ x) fun _ ↦ hN)
  have hGhat_mono : ∀ᵐ ω ∂P, Monotone (Ghat_pen ω) := by
    have h_rat : ∀ᵐ ω ∂P, ∀ (q₁ q₂ : ℚ), q₁ ≤ q₂ → Ghat_pen ω (q₁ : ℝ) ≤ Ghat_pen ω (q₂ : ℝ) := by
      rw [ae_all_iff]; intro q₁
      rw [ae_all_iff]; intro q₂
      by_cases hq : q₁ ≤ q₂
      · have h_ce := condExp_mono (m := ℋ) (hZhat_int (q₁ : ℝ)) (hZhat_int (q₂ : ℝ))
          (Eventually.of_forall fun ω ↦ hu.monotone (by
            dsimp only [Zhat]
            exact sub_le_sub_right (add_le_add (Rat.cast_le.mpr hq) le_rfl) _))
        filter_upwards [hlhat_cond (fun _ ↦ (q₁ : ℝ)), hlhat_cond (fun _ ↦ (q₂ : ℝ)), h_ce] with
          ω h1 h2 h3 _
        simpa only [Ghat_pen, ← h1, ← h2] using h3
      · exact Eventually.of_forall fun _ hbad ↦ False.elim (hq hbad)
    filter_upwards [h_rat] with ω hω x₁ x₂ hx
    have h_approx : ∀ n : ℕ, ∃ (q₁ q₂ : ℚ), q₁ ≤ q₂ ∧
        |(q₁ : ℝ) - x₁| < 1 / ((n : ℝ) + 1) ∧ |(q₂ : ℝ) - x₂| < 1 / ((n : ℝ) + 1) := by
      intro n
      have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self x₁ hε)
      obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (lt_add_of_pos_right x₂ hε)
      exact ⟨q₁, q₂, Rat.cast_le.mp (hq₁_hi.le.trans (hx.trans hq₂_lo.le)),
        abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q₁ q₂ hq₁₂ hq₁_err hq₂_err using h_approx
    have h_lim : ∀ (x₀ : ℝ) (q : ℕ → ℚ),
        (∀ n : ℕ, |(q n : ℝ) - x₀| < 1 / ((n : ℝ) + 1)) →
        Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 x₀) := fun x₀ q hq ↦
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ by simpa [Real.norm_eq_abs] using (hq n).le)
          tendsto_one_div_add_atTop_nhds_zero_nat)
    exact le_of_tendsto_of_tendsto ((hGhat_cont ω).tendsto x₁ |>.comp (h_lim x₁ q₁ hq₁_err))
      ((hGhat_cont ω).tendsto x₂ |>.comp (h_lim x₂ q₂ hq₂_err))
      (Eventually.of_forall fun n ↦ hω (q₁ n) (q₂ n) (hq₁₂ n))
  have hGhat_le_C : ∀ᵐ ω ∂P, ∀ x : ℝ, Ghat_pen ω x ≤ C := by
    have h_rat : ∀ᵐ ω ∂P, ∀ q : ℚ, Ghat_pen ω (q : ℝ) ≤ C := by
      rw [ae_all_iff]; intro q
      have h_ce := condExp_mono (m := ℋ) (hZhat_int (q : ℝ)) (integrable_const C)
        (Eventually.of_forall fun _ ↦ (hCu_bound _).trans hCu_le_C)
      filter_upwards [hlhat_cond (fun _ ↦ (q : ℝ)), h_ce] with ω h1 h2
      have hC_eq : (P[fun _ : Ω ↦ C | ℋ]) ω = C := congrFun (condExp_const hℋm C) ω
      simpa only [Ghat_pen, ← h1, hC_eq] using h2
    filter_upwards [h_rat] with ω hω x
    have h_approx : ∀ n : ℕ, ∃ q : ℚ, |(q : ℝ) - x| < 1 / ((n : ℝ) + 1) := by
      intro n
      have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_self x hε)
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq_err using h_approx
    have h_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 x) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ by simpa [Real.norm_eq_abs] using (hq_err n).le)
          tendsto_one_div_add_atTop_nhds_zero_nat)
    exact le_of_tendsto ((hGhat_cont ω).tendsto x |>.comp h_lim)
      (Eventually.of_forall fun n ↦ hω (q n))
  have hGpen_le_Ghat : ∀ᵐ ω ∂P, ∀ (x : ℝ) (j : Fin (d + 1) → ℝ), G_pen ω x j ≤ Ghat_pen ω x := by
    have h_rat : ∀ᵐ ω ∂P, ∀ (q : ℚ) (qj : Fin (d + 1) → ℚ),
        G_pen ω (q : ℝ) (fun i ↦ (qj i : ℝ)) ≤ Ghat_pen ω (q : ℝ) := by
      rw [ae_all_iff]; intro q
      rw [ae_all_iff]; intro qj
      have h_dom : (fun ω ↦ terminalLiquidationPayoff M u ω (q : ℝ) (fun i ↦ (qj i : ℝ))) ≤ᵐ[P]
          fun ω ↦ Zhat ω (fun _ ↦ (q : ℝ)) := Eventually.of_forall fun ω ↦ by
        dsimp only [terminalLiquidationPayoff, Zhat]
        refine hu.monotone (sub_le_sub_right (add_le_add_right ?_ _) _)
        have h_inn := (innovation_le_lambda M hd_lt ω (fun i ↦ (qj i : ℝ))
          (-∑ k : Fin (d + 1), (qj k : ℝ))).trans
          (lambdaBound_le_max M (Nat.le_add_left 1 _) hd_lt ω
            (-∑ k : Fin (d + 1), (qj k : ℝ)))
        simpa only [hd2_eq, shiftMax, liquidateVec_def] using h_inn
      have h_ce := condExp_mono (m := ℋ)
        (h_payoff_int (q : ℝ) (fun i ↦ (qj i : ℝ))) (hZhat_int (q : ℝ)) h_dom
      filter_upwards [hG_pen_cond (q : ℝ) (fun i ↦ (qj i : ℝ)),
        hlhat_cond (fun _ ↦ (q : ℝ)), h_ce] with ω h1 h2 h3
      simpa only [Ghat_pen, ← h1, ← h2] using h3
    filter_upwards [h_rat] with ω hω x j
    have h_approx : ∀ n : ℕ, ∃ (qx : ℚ) (qj : Fin (d + 1) → ℚ),
        |(qx : ℝ) - x| < 1 / ((n : ℝ) + 1) ∧
        ∀ i : Fin (d + 1), |(qj i : ℝ) - j i| < 1 / ((n : ℝ) + 1) := by
      intro n
      have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨qx, hqx₁, hqx₂⟩ := exists_rat_btwn (sub_lt_self x hε)
      have h_j : ∀ i : Fin (d + 1), ∃ r : ℚ, |(r : ℝ) - j i| < 1 / ((n : ℝ) + 1) := fun i ↦ by
        obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (sub_lt_self (j i) hε)
        exact ⟨r, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      choose qj hqj using h_j
      exact ⟨qx, qj, abs_lt.mpr ⟨by linarith, by linarith⟩, hqj⟩
    choose qx qj hqx_err hqj_err using h_approx
    have h_lim : ∀ (x₀ : ℝ) (q : ℕ → ℚ),
        (∀ n : ℕ, |(q n : ℝ) - x₀| < 1 / ((n : ℝ) + 1)) →
        Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 x₀) := fun x₀ q hq ↦
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ by simpa [Real.norm_eq_abs] using (hq n).le)
          tendsto_one_div_add_atTop_nhds_zero_nat)
    have h_lim_j : Tendsto (fun n : ℕ ↦ (fun i : Fin (d + 1) ↦ (qj n i : ℝ))) atTop (𝓝 j) :=
      tendsto_pi_nhds.mpr fun i ↦ h_lim (j i) (fun n ↦ qj n i) (fun n ↦ hqj_err n i)
    have ht := (hG_pen_cont ω).tendsto (x, j)
    rw [nhds_prod_eq] at ht
    exact le_of_tendsto_of_tendsto (ht.comp ((h_lim x qx hqx_err).prodMk h_lim_j))
      ((hGhat_cont ω).tendsto x |>.comp (h_lim x qx hqx_err))
      (Eventually.of_forall fun n ↦ hω (qx n) (qj n))
  have hGhat_bot : ∀ᵐ ω ∂P, Tendsto (Ghat_pen ω) atBot atBot := by
    have h_k : ∀ k : ℕ, ∀ᵐ ω ∂P, ∃ N : ℕ, Ghat_pen ω (-(N : ℝ)) ≤ -((k : ℝ) + 1) + 1 := by
      intro k
      let K₀ : ℝ := (k : ℝ) + 1
      let W_seq : ℕ → Ω → ℝ := fun n ω ↦ max (Zhat ω (fun _ ↦ -(n : ℝ))) (-K₀)
      have hW_meas : ∀ n : ℕ, @Measurable Ω ℝ mΩ _ (W_seq n) := fun n ↦
        (hu.continuous.measurable.comp
          ((measurable_const.add h_shift_meas).sub M.obligation_measurable_ambient)).max
          measurable_const
      have hW_bound : ∀ n : ℕ, ∀ᵐ ω ∂P, ‖W_seq n ω‖ ≤ max |C| K₀ := fun n ↦
        Eventually.of_forall fun ω ↦ by
          have h1 : -K₀ ≤ W_seq n ω := le_max_right _ _
          have h2 : W_seq n ω ≤ max C (-K₀) :=
            max_le_max_right (-K₀) ((hCu_bound _).trans hCu_le_C)
          have hK₀_nn : 0 ≤ K₀ := by positivity
          have hK₀_le : K₀ ≤ max |C| K₀ := le_max_right |C| K₀
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨(neg_le_neg hK₀_le).trans h1,
            h2.trans (max_le ((le_abs_self C).trans (le_max_left |C| K₀)) (by linarith))⟩
      have hW_int : ∀ n : ℕ, Integrable (W_seq n) P := fun n ↦
        Integrable.mono' (integrable_const (max |C| K₀)) (hW_meas n).aestronglyMeasurable
          (hW_bound n)
      have hW_anti : ∀ᵐ ω ∂P, Antitone (fun n ↦ W_seq n ω) :=
        Eventually.of_forall fun ω n₁ n₂ hn ↦ by
        have hn_le : -(n₂ : ℝ) ≤ -(n₁ : ℝ) := by
          have : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr hn
          linarith
        exact max_le_max_right (-K₀) (hu.monotone (by linarith))
      have hW_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ W_seq n ω) atTop (𝓝 (-K₀)) :=
        Eventually.of_forall fun ω ↦ by
          have h_arg_bot : Tendsto (fun n : ℕ ↦ -(n : ℝ) + shiftMax ω - M.obligation ω)
              atTop atBot :=
            ((Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_add
              tendsto_const_nhds).atBot_add tendsto_const_nhds
          have h_ev : ∀ᶠ n : ℕ in atTop, W_seq n ω = -K₀ := by
            filter_upwards [tendsto_atBot.mp (hu.tendsto_atBot.comp h_arg_bot) (-K₀)] with n hn
            exact max_eq_right hn
          exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)
      let Y_seq : ℕ → Ω → ℝ := fun n ↦ P[W_seq n | ℋ]
      have hY_anti : ∀ᵐ ω ∂P, Antitone (fun n ↦ Y_seq n ω) := by
        have h_step : ∀ n : ℕ, Y_seq (n + 1) ≤ᵐ[P] Y_seq n := fun n ↦
          condExp_mono (hW_int (n + 1)) (hW_int n) (hW_anti.mono fun _ hω ↦ hω (Nat.le_succ n))
        filter_upwards [ae_all_iff.mpr h_step] with ω hω
        exact antitone_nat_of_succ_le hω
      have hY_L1 : Tendsto (fun n ↦ condExpL1 hℋm P (W_seq n)) atTop
          (𝓝 (condExpL1 hℋm P (fun _ ↦ -K₀))) :=
        tendsto_condExpL1_of_dominated_convergence hℋm (fun _ ↦ max |C| K₀)
          (fun n ↦ (hW_meas n).aestronglyMeasurable) (integrable_const (max |C| K₀))
          hW_bound hW_lim
      obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hY_L1).exists_seq_tendsto_ae
      have hY_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y_seq n ω) atTop (𝓝 (-K₀)) := by
        have h_ce_eq : ∀ n : ℕ, Y_seq n =ᵐ[P] condExpL1 hℋm P (W_seq n) := fun n ↦
          condExp_ae_eq_condExpL1 hℋm (W_seq n)
        have h_lim_eq : (condExpL1 hℋm P (fun _ ↦ -K₀) : Ω → ℝ) =ᵐ[P] fun _ ↦ -K₀ :=
          (condExp_ae_eq_condExpL1 hℋm (fun _ ↦ -K₀)).symm.trans
            (EventuallyEq.of_eq (condExp_const hℋm (-K₀)))
        filter_upwards [hY_anti, ae_all_iff.mpr h_ce_eq, hφ_ae, h_lim_eq] with
          ω hω_anti hω_ce hω_φ hω_lim
        have h_sub : Tendsto (fun r ↦ Y_seq (φ r) ω) atTop (𝓝 (-K₀)) := by
          rw [← hω_lim]
          exact hω_φ.congr fun r ↦ (hω_ce (φ r)).symm
        exact tendsto_atTop_of_antitone_subseq_pen hω_anti hφ_mono h_sub
      have hGhat_le_Y : ∀ n : ℕ, (fun ω ↦ Ghat_pen ω (-(n : ℝ))) ≤ᵐ[P] Y_seq n := by
        intro n
        have h_ce := condExp_mono (m := ℋ) (hZhat_int (-(n : ℝ))) (hW_int n)
          (Eventually.of_forall fun ω ↦ le_max_left _ _)
        filter_upwards [hlhat_cond (fun _ ↦ -(n : ℝ)), h_ce] with ω h1 h2
        simpa only [Ghat_pen, ← h1] using h2
      filter_upwards [hY_lim, ae_all_iff.mpr hGhat_le_Y] with ω hω_lim hω_le
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hω_lim) 1 zero_lt_one
      have hN_dist := abs_lt.mp (by simpa [Real.dist_eq] using hN N le_rfl)
      refine ⟨N, ?_⟩
      have h_le := hω_le N
      dsimp only [K₀] at hN_dist
      linarith
    filter_upwards [hGhat_mono, ae_all_iff.mpr h_k] with ω hω_mono hω_k
    rw [tendsto_atBot]
    intro M₀
    obtain ⟨k, hk⟩ := exists_nat_gt (-M₀)
    obtain ⟨N, hN⟩ := hω_k k
    filter_upwards [eventually_le_atBot (-(N : ℝ))] with x hx
    have h1 := hω_mono hx
    linarith
  have hA2_pen : HasStepUpperEnvelope P d C G_pen Ghat_pen := by
    refine (hasStepUpperEnvelope_iff P d C G_pen Ghat_pen).mpr
      ⟨hC_pos, hGhat_meas.mono (MeasurableSpace.prod_mono hℋm le_rfl) le_rfl, ?_⟩
    filter_upwards [hGhat_bot, hGhat_mono, hGpen_le_Ghat, hGhat_le_C] with ω h1 h2 h3 h4
    exact ⟨h1, hGhat_cont ω, h2, h3, h4⟩
  have hA3_pen : HasStepLowerBound P M d ℋ G_pen := by
    refine (hasStepLowerBound_iff P M d ℋ G_pen).mpr fun m ↦ ?_
    let M_raw : Ω → ℝ := fun ω ↦ Finset.univ.inf' Finset.univ_nonempty
      (fun s : Fin (d + 1) ↦ claimStepIntegrand M u δ m s ω)
    have hM_raw_int : Integrable M_raw P := by
      have h_gen : ∀ (S : Finset (Fin (d + 1))) (hS : S.Nonempty),
          Integrable (fun ω ↦ S.inf' hS (fun s ↦ claimStepIntegrand M u δ m s ω)) P := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro hS; exact False.elim (Finset.not_nonempty_empty hS)
        | insert a S' ha ih =>
          intro _
          by_cases hS' : S'.Nonempty
          · have h_eq :
                (fun ω ↦ (insert a S').inf' (Finset.insert_nonempty a S')
                  (fun s ↦ claimStepIntegrand M u δ m s ω)) =
                fun ω ↦ min (claimStepIntegrand M u δ m a ω)
                  (S'.inf' hS' (fun s ↦ claimStepIntegrand M u δ m s ω)) :=
              funext fun ω ↦ Finset.inf'_insert hS' (f := fun s ↦ claimStepIntegrand M u δ m s ω)
            rw [h_eq]
            exact (integrable_claimStepIntegrand hu δ m a).inf (ih hS')
          · rw [Finset.not_nonempty_iff_eq_empty] at hS'
            subst hS'
            simpa using integrable_claimStepIntegrand hu δ m a
      exact h_gen Finset.univ Finset.univ_nonempty
    let M₁ : Ω → ℝ := P[M_raw | ℋ]
    refine ⟨M₁, integrable_condExp, stronglyMeasurable_condExp.measurable, ?_⟩
    have h_pt : ∀ (s : Fin (d + 1)) (qx : ℚ) (qj : Fin (d + 1) → ℚ),
        |(qx : ℝ)| ≤ (m : ℝ) → (∀ i : Fin (d + 1), |(qj i : ℝ)| ≤ (m : ℝ)) →
        ∀ᵐ ω ∂P, M₁ ω ≤
          G_pen ω ((qx : ℝ) + innovation M s.1 ω
              (fun k : Fin (s.1 + 1) ↦ (qj ⟨k.1, by omega⟩ : ℝ)))
            (fun i : Fin (d + 1) ↦ (qj i : ℝ)) := by
      intro s qx qj hqx hqj
      let X_sh : Ω → ℝ := fun ω ↦
        (qx : ℝ) + innovation M s.1 ω (fun k : Fin (s.1 + 1) ↦ (qj ⟨k.1, by omega⟩ : ℝ))
      have hs_lt : s.1 < M.T := by
        have := s.isLt
        omega
      have hX_sh_meas : Measurable[ℋ] X_sh :=
        measurable_const.add ((measurable_innovation M hs_lt _).mono
          (ℱ.mono (by omega : s.1 + 1 ≤ M.T - 1)) le_rfl)
      let W_sh : Ω → Fin (d + 2) → ℝ := fun ω ↦
        packPenultimate (X_sh ω) (fun i : Fin (d + 1) ↦ (qj i : ℝ))
      have hW_sh_meas : Measurable[ℋ] W_sh :=
        continuous_packPenultimate.measurable.comp (hX_sh_meas.prodMk measurable_const)
      have h_low_le : M_raw ≤ᵐ[P] fun ω ↦ Z ω (W_sh ω) := by
        filter_upwards [hδ_ae] with ω hω_δ
        exact (Finset.inf'_le (fun r : Fin (d + 1) ↦ claimStepIntegrand M u δ m r ω)
          (Finset.mem_univ s)).trans
          (claimStepIntegrand_le_payoff hu.monotone hδ_pos hω_δ m hqx hqj s)
      have hZw_int : Integrable (fun ω ↦ Z ω (W_sh ω)) P := by
        have h_meas : @Measurable Ω ℝ mΩ _ (fun ω ↦ Z ω (W_sh ω)) :=
          hZ_joint_meas.comp ((@measurable_id Ω mΩ).prodMk (hW_sh_meas.mono hℋm le_rfl))
        refine integrable_of_le_of_le h_meas.aestronglyMeasurable h_low_le
          (Eventually.of_forall fun _ ↦ (hCu_bound _).trans hCu_le_C)
          hM_raw_int (integrable_const C)
      have h_ce_mono := condExp_mono (m := ℋ) hM_raw_int hZw_int h_low_le
      have h_ce_eq := condExp_piReal_comp_of_integrable hℋm hZ_joint_meas hZ_cont_all
        hg_vec_meas hg_vec_cont (fun ω z ↦ (hCu_bound _).trans hCu_le_C)
        (fun ω z ↦ hG_pen_le_C ω (unpackPenX z) (unpackPenJ z))
        hZ_low_cube hg_vec_cond hW_sh_meas hZw_int
      filter_upwards [h_ce_mono, h_ce_eq] with ω h1 h2
      have h_eq' : (P[fun ω' ↦ Z ω' (W_sh ω') | ℋ]) ω = g_vec ω (W_sh ω) := h2
      exact h1.trans h_eq'.le
    have h_rat : ∀ᵐ ω ∂P, ∀ (s : Fin (d + 1)) (qx : ℚ) (qj : Fin (d + 1) → ℚ),
        |(qx : ℝ)| ≤ (m : ℝ) → (∀ i : Fin (d + 1), |(qj i : ℝ)| ≤ (m : ℝ)) →
        M₁ ω ≤
          G_pen ω ((qx : ℝ) + innovation M s.1 ω
              (fun k : Fin (s.1 + 1) ↦ (qj ⟨k.1, by omega⟩ : ℝ)))
            (fun i : Fin (d + 1) ↦ (qj i : ℝ)) := by
      rw [ae_all_iff]; intro s
      rw [ae_all_iff]; intro qx
      rw [ae_all_iff]; intro qj
      by_cases h : |(qx : ℝ)| ≤ (m : ℝ) ∧ ∀ i : Fin (d + 1), |(qj i : ℝ)| ≤ (m : ℝ)
      · exact (h_pt s qx qj h.1 h.2).mono fun _ hω _ _ ↦ hω
      · exact Eventually.of_forall fun _ h1 h2 ↦ False.elim (h ⟨h1, h2⟩)
    filter_upwards [h_rat] with ω hω x hx v hv s hs
    let sFin : Fin (d + 1) := ⟨s, Nat.lt_succ_of_le hs⟩
    let clamp : ℝ → ℝ := fun r ↦ max (-(m : ℝ)) (min (m : ℝ) r)
    have h_clamp_le : ∀ r : ℝ, |clamp r| ≤ (m : ℝ) := fun r ↦ by
      have hm : -(m : ℝ) ≤ (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      dsimp only [clamp]
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le hm (min_le_left _ _)⟩
    have h_clamp_eq : ∀ {r : ℝ}, |r| ≤ (m : ℝ) → clamp r = r := fun hr ↦ by
      obtain ⟨h1, h2⟩ := abs_le.mp hr
      dsimp only [clamp]
      rw [min_eq_right h2, max_eq_right h1]
    have h_clamp_lip : ∀ r₁ r₂ : ℝ, |clamp r₁ - clamp r₂| ≤ |r₁ - r₂| := fun r₁ r₂ ↦ by
      have h_min : |min (m : ℝ) r₁ - min (m : ℝ) r₂| ≤ |r₁ - r₂| := by
        rcases le_total r₁ (m : ℝ) with h1 | h1 <;> rcases le_total r₂ (m : ℝ) with h2 | h2
        · simp [min_eq_right h1, min_eq_right h2]
        · rw [min_eq_right h1, min_eq_left h2, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]; linarith
        · rw [min_eq_left h1, min_eq_right h2, abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]; linarith
        · simp [min_eq_left h1, min_eq_left h2]
      have h_max : |max (-(m : ℝ)) (min (m : ℝ) r₁) - max (-(m : ℝ)) (min (m : ℝ) r₂)| ≤
          |min (m : ℝ) r₁ - min (m : ℝ) r₂| := by
        rcases le_total (-(m : ℝ)) (min (m : ℝ) r₁) with h1 | h1 <;>
          rcases le_total (-(m : ℝ)) (min (m : ℝ) r₂) with h2 | h2
        · simp [max_eq_right h1, max_eq_right h2]
        · rw [max_eq_right h1, max_eq_left h2, abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]; linarith
        · rw [max_eq_left h1, max_eq_right h2, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]; linarith
        · simp [max_eq_left h1, max_eq_left h2]
      exact h_max.trans h_min
    have h_approx : ∀ k : ℕ, ∃ (qx : ℚ) (qj : Fin (d + 1) → ℚ),
        |(qx : ℝ) - x| < 1 / ((k : ℝ) + 1) ∧
        ∀ i : Fin (d + 1), |(qj i : ℝ) - v i| < 1 / ((k : ℝ) + 1) := by
      intro k
      have hε : 0 < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨qx, hqx₁, hqx₂⟩ := exists_rat_btwn (sub_lt_self x hε)
      have h_v : ∀ i : Fin (d + 1), ∃ r : ℚ, |(r : ℝ) - v i| < 1 / ((k : ℝ) + 1) := fun i ↦ by
        obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (sub_lt_self (v i) hε)
        exact ⟨r, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      choose qj hqj using h_v
      exact ⟨qx, qj, abs_lt.mpr ⟨by linarith, by linarith⟩, hqj⟩
    choose qx qj hqx_err hqj_err using h_approx
    let xk : ℕ → ℝ := fun k ↦ clamp (qx k : ℝ)
    let vk : ℕ → Fin (d + 1) → ℝ := fun k i ↦ clamp (qj k i : ℝ)
    have hxk_tendsto : Tendsto xk atTop (𝓝 x) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_
        tendsto_one_div_add_atTop_nhds_zero_nat)
      intro k
      have h1 : |xk k - x| ≤ |(qx k : ℝ) - x| := by
        simpa only [xk, h_clamp_eq hx] using h_clamp_lip (qx k : ℝ) x
      simpa [Real.norm_eq_abs] using h1.trans (hqx_err k).le
    have hvk_tendsto : Tendsto vk atTop (𝓝 v) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_
        tendsto_one_div_add_atTop_nhds_zero_nat)
      intro k
      have h1 : |vk k i - v i| ≤ |(qj k i : ℝ) - v i| := by
        simpa only [vk, h_clamp_eq (hv i)] using h_clamp_lip (qj k i : ℝ) (v i)
      simpa [Real.norm_eq_abs] using h1.trans (hqj_err k i).le
    have h_sub_cont : Continuous (fun v' : Fin (d + 1) → ℝ ↦
        innovation M s ω (fun k : Fin (s + 1) ↦ v' ⟨k.1, by omega⟩)) :=
      (continuous_innovation M s ω).comp
        (continuous_pi fun k : Fin (s + 1) ↦ continuous_apply (⟨k.1, by omega⟩ : Fin (d + 1)))
    have h_arg_tendsto : Tendsto
        (fun k : ℕ ↦ (xk k + innovation M s ω (fun r : Fin (s + 1) ↦ vk k ⟨r.1, by omega⟩), vk k))
        atTop
        (𝓝 (x + innovation M s ω (fun r : Fin (s + 1) ↦ v ⟨r.1, by omega⟩), v)) := by
      rw [nhds_prod_eq]
      exact (hxk_tendsto.add ((h_sub_cont.tendsto v).comp hvk_tendsto)).prodMk hvk_tendsto
    refine ge_of_tendsto ((hG_pen_cont ω).tendsto _ |>.comp h_arg_tendsto)
      (Eventually.of_forall fun k ↦ ?_)
    have h_app2 : ∀ n : ℕ, ∃ (rx : ℚ) (rj : Fin (d + 1) → ℚ),
        |(rx : ℝ)| ≤ (m : ℝ) ∧ (∀ i : Fin (d + 1), |(rj i : ℝ)| ≤ (m : ℝ)) ∧
        |(rx : ℝ) - xk k| < 1 / ((n : ℝ) + 1) ∧
        ∀ i : Fin (d + 1), |(rj i : ℝ) - vk k i| < 1 / ((n : ℝ) + 1) := by
      intro n
      have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have h_int : ∀ r : ℝ, |r| ≤ (m : ℝ) → ∃ q : ℚ,
          |(q : ℝ)| ≤ (m : ℝ) ∧ |(q : ℝ) - r| < 1 / ((n : ℝ) + 1) := by
        intro r hr
        obtain ⟨hlo, hhi⟩ := abs_le.mp hr
        by_cases hm0 : m = 0
        · subst hm0
          simp only [Nat.cast_zero, neg_zero] at hlo hhi
          have hr0 : r = 0 := by linarith
          refine ⟨0, by simp, ?_⟩
          simpa [hr0] using hε
        · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
          have h_lt : max (r - 1 / ((n : ℝ) + 1)) (-(m : ℝ)) <
              min (r + 1 / ((n : ℝ) + 1)) (m : ℝ) :=
            max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h_lt
          refine ⟨q, abs_le.mpr ⟨(le_max_right _ _).trans hq1.le,
            hq2.le.trans (min_le_right _ _)⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
          · linarith [(le_max_left _ _).trans_lt hq1]
          · linarith [hq2.trans_le (min_le_left _ _)]
      obtain ⟨rx, hrx_m, hrx_e⟩ := h_int (xk k) (h_clamp_le _)
      choose rj hrj_m hrj_e using fun i : Fin (d + 1) ↦ h_int (vk k i) (h_clamp_le _)
      exact ⟨rx, rj, hrx_m, hrj_m, hrx_e, hrj_e⟩
    choose rx rj hrx_m hrj_m hrx_e hrj_e using h_app2
    have h_lim_rx : Tendsto (fun n : ℕ ↦ (rx n : ℝ)) atTop (𝓝 (xk k)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ by simpa [Real.norm_eq_abs] using (hrx_e n).le)
          tendsto_one_div_add_atTop_nhds_zero_nat)
    have h_lim_rj : Tendsto (fun n : ℕ ↦ (fun i : Fin (d + 1) ↦ (rj n i : ℝ))) atTop (𝓝 (vk k)) :=
      tendsto_pi_nhds.mpr fun i ↦
        tendsto_iff_norm_sub_tendsto_zero.mpr
          (squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun n ↦ by simpa [Real.norm_eq_abs] using (hrj_e n i).le)
            tendsto_one_div_add_atTop_nhds_zero_nat)
    have h_arg2 : Tendsto
        (fun n : ℕ ↦ ((rx n : ℝ) + innovation M s ω
            (fun r : Fin (s + 1) ↦ (rj n ⟨r.1, by omega⟩ : ℝ)),
          fun i : Fin (d + 1) ↦ (rj n i : ℝ)))
        atTop
        (𝓝 (xk k + innovation M s ω (fun r : Fin (s + 1) ↦ vk k ⟨r.1, by omega⟩), vk k)) := by
      rw [nhds_prod_eq]
      exact (h_lim_rx.add ((h_sub_cont.tendsto (vk k)).comp h_lim_rj)).prodMk h_lim_rj
    exact ge_of_tendsto ((hG_pen_cont ω).tendsto _ |>.comp h_arg2)
      (Eventually.of_forall fun n ↦ hω sFin (rx n) (rj n) (hrx_m n) (hrj_m n))
  refine ⟨G_pen, Ghat_pen, C, hC_pos, hA1_pen, hA2_pen, hA3_pen, hG_pen_le_C, ?_⟩
  intro X J hX hJ
  let W : Ω → Fin (d + 2) → ℝ := fun ω ↦ packPenultimate (X ω) (J ω)
  have hW : Measurable[ℋ] W :=
    continuous_packPenultimate.measurable.comp (hX.prodMk hJ)
  exact (integrable_and_expectedUtility_piReal_eq hℋm hZ_joint_meas hZ_cont_all
    hg_vec_meas hg_vec_cont (fun ω z ↦ (hCu_bound _).trans hCu_le_C)
    (fun ω z ↦ hG_pen_le_C ω (unpackPenX z) (unpackPenJ z))
    hZ_low_cube hg_vec_cond hW).2

end PenultimateConstruction

end Papers.arxiv_2511_12093
