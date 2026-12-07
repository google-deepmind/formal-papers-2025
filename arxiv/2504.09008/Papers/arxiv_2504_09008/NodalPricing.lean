module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Romero, Felipe Verástegui, Matías
   Villagra, "A Linear and Scalable Cutting-Plane Algorithm for Electricity Pricing",
   arXiv:2504.09008, https://arxiv.org/abs/2504.09008. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2504_09008.PricingAlgorithm

/-!
# Nodal Active/Reactive Price Duality, LP Strong Duality, and Uncongested DC Uniformity

This module formalizes under standard Lean axioms the nodal active/reactive price formation
theory and non-degenerate two-bus pricing witnesses of Romero, Verástegui, and Villagra
(`arXiv:2504.09008`):

1. **Nodal active and reactive prices & weak Lagrangian duality**: `NodalPrices`,
   `marketLagrangian`, exact participant-congestion decomposition
   (`marketLagrangian_eq_participant_congestion`), and weak nodal pricing duality for both
   convex-hull (CH) relaxations and fixed-commitment integer-programming (IP) pricing.
2. **Unconditional LP strong nodal price duality**: `LinearMarketProgram` modeling finite
   polyhedral linear market clearing (including piecewise-linear concave bids and `cpLiftedRegion`
   / `dcFlowRegion` power flows), proving existence of nodal active and reactive prices
   $(\lambda^P, \lambda^Q)$ and nonnegative operational dual multipliers $\mu \ge 0$ achieving
   Lagrangian stationarity, zero duality gap, dual optimality, and complementary slackness
   (`exists_strongDual_nodalPrices_linearMarket`).
3. **DC uncongested active price uniformity & reactive price invariance**: exact reduction of
   `dcFlowRegion` congestion rent (`dcFlow_congestion_eq_sum_branch_diff`) showing that reactive
   nodal prices $\lambda^Q$ are completely arbitrary under DC-OPF, while interior uncongested
   active nodal prices $\lambda^P$ are equal along every active branch and uniform across every
   connected component (`dc_uniform_activePrice_of_connected`, Section IV.B lines 616–617, 661).
4. **Non-degenerate two-bus electricity market pricing witness**: explicit two-bus lossless
   AC/Jabr/CP market clearing witness instantiating `PowerNetwork`, `cpLiftedRegion`,
   `LinearMarketProgram`, strict Jabr-cut separation outside `jabrLiftedRegion`, and explicit
   optimal nodal active/reactive prices achieving zero duality gap.

## Main declarations

- `Papers.arxiv_2504_09008.NodalPrices`, `Papers.arxiv_2504_09008.marketLagrangian`,
  `Papers.arxiv_2504_09008.marketLagrangian_eq_participant_congestion`,
  `Papers.arxiv_2504_09008.weak_nodal_pricing_duality_relaxed`,
  `Papers.arxiv_2504_09008.weak_nodal_pricing_duality_fixedCommitment`.
- `Papers.arxiv_2504_09008.LinearMarketProgram`,
  `Papers.arxiv_2504_09008.exists_strongDual_nodalPrices_linearMarket`.
- `Papers.arxiv_2504_09008.dcFlow_congestion_eq_sum_branch_diff`,
  `Papers.arxiv_2504_09008.dc_uniform_activePrice_of_connected`.
- `Papers.arxiv_2504_09008.twoBusBenchmarkNet`,
  `Papers.arxiv_2504_09008.twoBusBenchmarkProgram`,
  `Papers.arxiv_2504_09008.twoBusBenchmark_strongDual_witness`.

## Source correspondence

Anchored to `arxiv_main.tex` (`arXiv:2504.09008`):
- Section III.A (Algorithmic Price Formation, lines 331–342) and Section III.B
  (lines 370–372): `NodalPrices`, `marketLagrangian`, participant-congestion decomposition, weak
  nodal duality, and LP strong nodal price duality (`LinearMarketProgram`).
- Section IV.B (lines 616–617, 661): DC-OPF uniform active nodal prices across uncongested
  connected components and arbitrary reactive nodal prices (`dc_uniform_activePrice_of_connected`).

## Formalization Notes

- `dc_uniform_activePrice_of_connected` includes the uniform branch-susceptance sign hypothesis
  `hsign : (∀ e, 0 ≤ (net.branch e).bFT) ∨ (∀ e, (net.branch e).bFT ≤ 0)` so opposite-sign
  parallel branches cannot cancel in the first-order perturbation condition.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2504_09008

/-! ### 1. Nodal Active/Reactive Price Pairs and Weak Lagrangian Duality -/

section NodalPriceDuality

/-- Nodal active and reactive electricity price pair $\lambda = (\lambda^P, \lambda^Q)$ on bus
type `B`. -/
abbrev NodalPrices (B : Type*) : Type _ := (B → ℝ) × (B → ℝ)

namespace NodalPrices

variable {B : Type*}

/-- Nodal active power price $\lambda_k^P$ at bus `k`. -/
@[expose] def activePrice (prices : NodalPrices B) (k : B) : ℝ := prices.1 k

/-- Nodal reactive power price $\lambda_k^Q$ at bus `k`. -/
@[expose] def reactivePrice (prices : NodalPrices B) (k : B) : ℝ := prices.2 k

/-- Evaluation formula for `activePrice`. -/
@[simp, grind =] lemma activePrice_apply (p q : B → ℝ) (k : B) :
    activePrice (p, q) k = p k := rfl

/-- Evaluation formula for `reactivePrice`. -/
@[simp, grind =] lemma reactivePrice_apply (p q : B → ℝ) (k : B) :
    reactivePrice (p, q) k = q k := rfl

end NodalPrices

private lemma sum_bus_gen_eq {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B]
    (bus : I → B) (w : B → ℝ) (val : I → ℝ) :
    (∑ k : B, w k * ∑ i : I with bus i = k, val i) = ∑ i : I, w (bus i) * val i := by
  simp only [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_ite, mul_zero]
  have heq : (∑ x : B, if bus i = x then w x * val i else 0) =
      ∑ x : B, if x = bus i then w x * val i else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by simp [eq_comm]
  rw [heq, Finset.sum_ite_eq']
  simp

section LagrangianAndWeakDuality

variable {B E G L : Type*} [Fintype B] [Fintype E] [Fintype G] [Fintype L] [DecidableEq B]

/-- Nodal-balance Lagrangian relaxing active power balance with multipliers $\lambda^P$ and
reactive power balance with multipliers $\lambda^Q$, matching participant direct utilities
$(\pi_\ell - \lambda^P p_\ell - \lambda^Q q_\ell)$ and
$(\pi_g + \lambda^P p_g + \lambda^Q q_g)$ minus nodal congestion/loss payments:
$\mathcal{L}(z, \lambda) = \mathrm{welfare}(z) -
\sum_k \lambda_k^P (\mathrm{nodalActiveFlow}_k - (\sum_{\mathcal{G}_k} p_g -
\sum_{\mathcal{L}_k} p_\ell)) -
\sum_k \lambda_k^Q (\mathrm{nodalReactiveFlow}_k - (\sum_{\mathcal{G}_k} q_g -
\sum_{\mathcal{L}_k} q_\ell))$. -/
def marketLagrangian (net : PowerNetwork B E G L)
    (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (alloc : MarketAllocation E G L) (prices : NodalPrices B) : ℝ :=
  welfareObjective πL πG alloc -
    (∑ k : B, prices.activePrice k * (net.nodalActiveFlow alloc.1 k -
      ((∑ g : G with net.genBus g = k, alloc.2.1.pGen g) -
        (∑ l : L with net.loadBus l = k, alloc.2.2.1.pLoad l)))) -
    (∑ k : B, prices.reactivePrice k * (net.nodalReactiveFlow alloc.1 k -
      ((∑ g : G with net.genBus g = k, alloc.2.1.qGen g) -
        (∑ l : L with net.loadBus l = k, alloc.2.2.1.qLoad l))))

/-- Definitional formula for `marketLagrangian`. -/
lemma marketLagrangian_def (net : PowerNetwork B E G L)
    (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (alloc : MarketAllocation E G L) (prices : NodalPrices B) :
    marketLagrangian net πL πG alloc prices =
      welfareObjective πL πG alloc -
        (∑ k : B, prices.activePrice k * (net.nodalActiveFlow alloc.1 k -
          ((∑ g : G with net.genBus g = k, alloc.2.1.pGen g) -
            (∑ l : L with net.loadBus l = k, alloc.2.2.1.pLoad l)))) -
        (∑ k : B, prices.reactivePrice k * (net.nodalReactiveFlow alloc.1 k -
          ((∑ g : G with net.genBus g = k, alloc.2.1.qGen g) -
            (∑ l : L with net.loadBus l = k, alloc.2.2.1.qLoad l)))) := by rfl

/-- **Exact participant-congestion decomposition of `marketLagrangian`**: separates the
nodal-balance Lagrangian into buyer indirect-utility terms, seller profit terms, and negative
network congestion/loss rent across buses. -/
theorem marketLagrangian_eq_participant_congestion (net : PowerNetwork B E G L)
    (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (alloc : MarketAllocation E G L) (prices : NodalPrices B) :
    marketLagrangian net πL πG alloc prices =
      (∑ l : L, (πL l (alloc.2.2.1.pLoad l) -
          prices.activePrice (net.loadBus l) * alloc.2.2.1.pLoad l -
          prices.reactivePrice (net.loadBus l) * alloc.2.2.1.qLoad l)) +
        (∑ g : G, (πG g (alloc.2.1.pGen g, alloc.2.2.2.xOn g,
            alloc.2.2.2.xSu g, alloc.2.2.2.xSd g) +
          prices.activePrice (net.genBus g) * alloc.2.1.pGen g +
          prices.reactivePrice (net.genBus g) * alloc.2.1.qGen g)) -
        (∑ k : B, (prices.activePrice k * net.nodalActiveFlow alloc.1 k +
          prices.reactivePrice k * net.nodalReactiveFlow alloc.1 k)) := by
  have hgp := sum_bus_gen_eq net.genBus prices.activePrice alloc.2.1.pGen
  have hgq := sum_bus_gen_eq net.genBus prices.reactivePrice alloc.2.1.qGen
  have hlp := sum_bus_gen_eq net.loadBus prices.activePrice alloc.2.2.1.pLoad
  have hlq := sum_bus_gen_eq net.loadBus prices.reactivePrice alloc.2.2.1.qLoad
  have h1 : (∑ k : B, prices.activePrice k * (net.nodalActiveFlow alloc.1 k -
      ((∑ g : G with net.genBus g = k, alloc.2.1.pGen g) -
        (∑ l : L with net.loadBus l = k, alloc.2.2.1.pLoad l)))) =
      ∑ k : B, prices.activePrice k * net.nodalActiveFlow alloc.1 k -
        ∑ g : G, prices.activePrice (net.genBus g) * alloc.2.1.pGen g +
        ∑ l : L, prices.activePrice (net.loadBus l) * alloc.2.2.1.pLoad l := by
    have hsplit : (∑ k : B, prices.activePrice k * (net.nodalActiveFlow alloc.1 k -
        ((∑ g : G with net.genBus g = k, alloc.2.1.pGen g) -
          (∑ l : L with net.loadBus l = k, alloc.2.2.1.pLoad l)))) =
        ∑ k : B, prices.activePrice k * net.nodalActiveFlow alloc.1 k -
          (∑ k : B, prices.activePrice k * ∑ g : G with net.genBus g = k, alloc.2.1.pGen g -
            ∑ k : B, prices.activePrice k *
              ∑ l : L with net.loadBus l = k, alloc.2.2.1.pLoad l) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, hgp, hlp]; ring
  have h2 : (∑ k : B, prices.reactivePrice k * (net.nodalReactiveFlow alloc.1 k -
      ((∑ g : G with net.genBus g = k, alloc.2.1.qGen g) -
        (∑ l : L with net.loadBus l = k, alloc.2.2.1.qLoad l)))) =
      ∑ k : B, prices.reactivePrice k * net.nodalReactiveFlow alloc.1 k -
        ∑ g : G, prices.reactivePrice (net.genBus g) * alloc.2.1.qGen g +
        ∑ l : L, prices.reactivePrice (net.loadBus l) * alloc.2.2.1.qLoad l := by
    have hsplit : (∑ k : B, prices.reactivePrice k * (net.nodalReactiveFlow alloc.1 k -
        ((∑ g : G with net.genBus g = k, alloc.2.1.qGen g) -
          (∑ l : L with net.loadBus l = k, alloc.2.2.1.qLoad l)))) =
        ∑ k : B, prices.reactivePrice k * net.nodalReactiveFlow alloc.1 k -
          (∑ k : B, prices.reactivePrice k * ∑ g : G with net.genBus g = k, alloc.2.1.qGen g -
            ∑ k : B, prices.reactivePrice k *
              ∑ l : L with net.loadBus l = k, alloc.2.2.1.qLoad l) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, hgq, hlq]; ring
  have hs1 : (∑ l : L, (πL l (alloc.2.2.1.pLoad l) -
        prices.activePrice (net.loadBus l) * alloc.2.2.1.pLoad l -
        prices.reactivePrice (net.loadBus l) * alloc.2.2.1.qLoad l)) =
      ∑ l : L, πL l (alloc.2.2.1.pLoad l) -
        ∑ l : L, prices.activePrice (net.loadBus l) * alloc.2.2.1.pLoad l -
        ∑ l : L, prices.reactivePrice (net.loadBus l) * alloc.2.2.1.qLoad l := by
    simp only [Finset.sum_sub_distrib]
  have hs2 : (∑ g : G, (πG g (alloc.2.1.pGen g, alloc.2.2.2.xOn g,
          alloc.2.2.2.xSu g, alloc.2.2.2.xSd g) +
        prices.activePrice (net.genBus g) * alloc.2.1.pGen g +
        prices.reactivePrice (net.genBus g) * alloc.2.1.qGen g)) =
      ∑ g : G, πG g (alloc.2.1.pGen g, alloc.2.2.2.xOn g,
          alloc.2.2.2.xSu g, alloc.2.2.2.xSd g) +
        ∑ g : G, prices.activePrice (net.genBus g) * alloc.2.1.pGen g +
        ∑ g : G, prices.reactivePrice (net.genBus g) * alloc.2.1.qGen g := by
    simp only [Finset.sum_add_distrib]
  have hs3 : (∑ k : B, (prices.activePrice k * net.nodalActiveFlow alloc.1 k +
        prices.reactivePrice k * net.nodalReactiveFlow alloc.1 k)) =
      ∑ k : B, prices.activePrice k * net.nodalActiveFlow alloc.1 k +
        ∑ k : B, prices.reactivePrice k * net.nodalReactiveFlow alloc.1 k := Finset.sum_add_distrib
  have hw := welfareObjective_def πL πG alloc
  rw [marketLagrangian_def]
  change (welfareObjective πL πG alloc -
      (∑ k : B, prices.activePrice k * (net.nodalActiveFlow alloc.1 k -
        ((∑ g : G with net.genBus g = k, alloc.2.1.pGen g) -
          (∑ l : L with net.loadBus l = k, alloc.2.2.1.pLoad l)))) -
      (∑ k : B, prices.reactivePrice k * (net.nodalReactiveFlow alloc.1 k -
        ((∑ g : G with net.genBus g = k, alloc.2.1.qGen g) -
          (∑ l : L with net.loadBus l = k, alloc.2.2.1.qLoad l))))) = _
  rw [hw, h1, h2, hs1, hs2, hs3]
  ring

/-- Whenever `alloc` satisfies both active and reactive nodal power balance, `marketLagrangian`
equals `welfareObjective` for every nodal price pair `prices`. -/
theorem marketLagrangian_eq_welfareObjective_of_balance {net : PowerNetwork B E G L}
    {πL : L → ℝ → ℝ} {πG : G → ℝ × ℝ × ℝ × ℝ → ℝ}
    {alloc : MarketAllocation E G L}
    (ha : IsActivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1)
    (hr : IsReactivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1)
    (prices : NodalPrices B) :
    marketLagrangian net πL πG alloc prices = welfareObjective πL πG alloc := by
  rw [marketLagrangian_def]
  have ha' := (isActivePowerBalance_iff _ _ _ _).mp ha
  have hr' := (isReactivePowerBalance_iff _ _ _ _).mp hr
  have h1 : (∑ k : B, prices.activePrice k * (net.nodalActiveFlow alloc.1 k -
      ((∑ g : G with net.genBus g = k, alloc.2.1.pGen g) -
        (∑ l : L with net.loadBus l = k, alloc.2.2.1.pLoad l)))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [ha' k, sub_self, mul_zero]
  have h2 : (∑ k : B, prices.reactivePrice k * (net.nodalReactiveFlow alloc.1 k -
      ((∑ g : G with net.genBus g = k, alloc.2.1.qGen g) -
        (∑ l : L with net.loadBus l = k, alloc.2.2.1.qLoad l)))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hr' k, sub_self, mul_zero]
  rw [h1, h2, sub_zero, sub_zero]

/-- **Weak nodal pricing duality (CH relaxation)**: for any nodal prices `prices`, the supremum of
`marketLagrangian` over operational constraints (`dL ∈ PL`, `(dG, x) ∈ PGRel`, `x ∈ [0,1]`,
`f ∈ Q`) upper-bounds the `welfareObjective` of every feasible CH allocation (and hence every
binary MIP allocation). -/
theorem weak_nodal_pricing_duality_relaxed {net : PowerNetwork B E G L}
    {Q : Set (BranchFlow E)} {PL : Set (LoadDispatch L)}
    {PGRel : Set (GenDispatch G × GenCommitment G)}
    {πL : L → ℝ → ℝ} {πG : G → ℝ × ℝ × ℝ × ℝ → ℝ}
    (prices : NodalPrices B) {alloc : MarketAllocation E G L}
    (hfeas : IsCHJointFeasible net Q PL PGRel alloc)
    (hbdd : BddAbove ((fun a ↦ marketLagrangian net πL πG a prices) ''
      {a | IsRelaxedCommitment a.2.2.2 ∧ (a.2.1, a.2.2.2) ∈ PGRel ∧
        a.2.2.1 ∈ PL ∧ a.1 ∈ Q})) :
    welfareObjective πL πG alloc ≤
      sSup ((fun a ↦ marketLagrangian net πL πG a prices) ''
        {a | IsRelaxedCommitment a.2.2.2 ∧ (a.2.1, a.2.2.2) ∈ PGRel ∧
          a.2.2.1 ∈ PL ∧ a.1 ∈ Q}) := by
  rw [← marketLagrangian_eq_welfareObjective_of_balance hfeas.1 hfeas.2.1 prices]
  exact le_csSup hbdd ⟨alloc, ⟨hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2.1, hfeas.2.2.2.2.2⟩, rfl⟩

/-- **Weak nodal pricing duality (fixed-commitment IP)**: for any nodal prices `prices` and any
fixed commitment `xStar`, the supremum of `marketLagrangian` over fixed-commitment operational
constraints upper-bounds every fixed-commitment feasible allocation's `welfareObjective`. -/
theorem weak_nodal_pricing_duality_fixedCommitment {net : PowerNetwork B E G L}
    {Q : Set (BranchFlow E)} {PL : Set (LoadDispatch L)}
    {PG : GenCommitment G → Set (GenDispatch G)} {xStar : GenCommitment G}
    {πL : L → ℝ → ℝ} {πG : G → ℝ × ℝ × ℝ × ℝ → ℝ}
    (prices : NodalPrices B) {alloc : MarketAllocation E G L}
    (hfeas : IsFixedCommitmentFeasible net Q PL PG xStar alloc)
    (hbdd : BddAbove ((fun a ↦ marketLagrangian net πL πG a prices) ''
      {a | a.2.2.2 = xStar ∧ a.2.1 ∈ PG xStar ∧ a.2.2.1 ∈ PL ∧ a.1 ∈ Q})) :
    welfareObjective πL πG alloc ≤
      sSup ((fun a ↦ marketLagrangian net πL πG a prices) ''
        {a | a.2.2.2 = xStar ∧ a.2.1 ∈ PG xStar ∧ a.2.2.1 ∈ PL ∧ a.1 ∈ Q}) := by
  rw [← marketLagrangian_eq_welfareObjective_of_balance hfeas.1 hfeas.2.1 prices]
  exact le_csSup hbdd ⟨alloc, ⟨hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2.1, hfeas.2.2.2.2.2⟩, rfl⟩

end LagrangianAndWeakDuality

/-! ### 2. Strong LP Nodal Active and Reactive Price Duality -/

section StrongLPNodalPriceDuality

/-- Finite polyhedral linear market clearing program coupling nodal active/reactive power balances
with linear operational constraints `Aop *ᵥ z ≥ bop` on a finite-dimensional real decision vector
`z : Var → ℝ`. -/
@[ext]
structure LinearMarketProgram (B E G L OpRow Var : Type*) where
  /-- Underlying physical power network. -/
  net : PowerNetwork B E G L
  /-- Linear projection mapping decision vector `z` to branch flow `f : BranchFlow E`. -/
  flowLin : (Var → ℝ) →ₗ[ℝ] BranchFlow E
  /-- Linear projection mapping decision vector `z` to generator dispatch `dG : GenDispatch G`. -/
  genLin : (Var → ℝ) →ₗ[ℝ] GenDispatch G
  /-- Linear projection mapping decision vector `z` to load dispatch `dL : LoadDispatch L`. -/
  loadLin : (Var → ℝ) →ₗ[ℝ] LoadDispatch L
  /-- Operational linear inequality matrix `Aop` (`Aop *ᵥ z ≥ bop`). -/
  Aop : Matrix OpRow Var ℝ
  /-- Operational linear inequality right-hand side `bop`. -/
  bop : OpRow → ℝ
  /-- Linear social-welfare maximization coefficient vector `obj : Var → ℝ` (`obj ⬝ᵥ z`). -/
  obj : Var → ℝ

section FeasDefs
variable {B E G L OpRow Var : Type*} [Fintype E] [Fintype G] [Fintype L]
  [Fintype Var] [DecidableEq B]

/-- Primal feasibility for `LinearMarketProgram`: nodal active and reactive power balance together
with `Aop *ᵥ z ≥ bop`. -/
@[expose] def LinearMarketProgram.IsFeasible (md : LinearMarketProgram B E G L OpRow Var)
    (z : Var → ℝ) : Prop :=
  IsActivePowerBalance md.net (md.flowLin z) (md.genLin z) (md.loadLin z) ∧
    IsReactivePowerBalance md.net (md.flowLin z) (md.genLin z) (md.loadLin z) ∧
    ∀ i : OpRow, md.bop i ≤ (md.Aop *ᵥ z) i

/-- Characterization of `LinearMarketProgram.IsFeasible`. -/
@[grind =] lemma LinearMarketProgram.isFeasible_iff
    (md : LinearMarketProgram B E G L OpRow Var) (z : Var → ℝ) :
    md.IsFeasible z ↔
      IsActivePowerBalance md.net (md.flowLin z) (md.genLin z) (md.loadLin z) ∧
        IsReactivePowerBalance md.net (md.flowLin z) (md.genLin z) (md.loadLin z) ∧
        ∀ i : OpRow, md.bop i ≤ (md.Aop *ᵥ z) i := Iff.rfl

/-- Primal optimality for `LinearMarketProgram`: `z` is feasible and maximizes `md.obj ⬝ᵥ z`. -/
@[expose] def LinearMarketProgram.IsOptimal (md : LinearMarketProgram B E G L OpRow Var)
    (z : Var → ℝ) : Prop :=
  md.IsFeasible z ∧ ∀ z', md.IsFeasible z' → md.obj ⬝ᵥ z' ≤ md.obj ⬝ᵥ z

end FeasDefs

section StrongLPProofs

variable {B E G L OpRow Var : Type*}
  [Fintype B] [Fintype E] [Fintype G] [Fintype L] [Fintype OpRow] [Fintype Var]
  [DecidableEq B]

private noncomputable def activeBalanceRow (md : LinearMarketProgram B E G L OpRow Var) (k : B) :
    (Var → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun z ↦ md.net.nodalActiveFlow (md.flowLin z) k -
      ((∑ g : G with md.net.genBus g = k, (md.genLin z).pGen g) -
        (∑ l : L with md.net.loadBus l = k, (md.loadLin z).pLoad l))
    map_add' := fun z₁ z₂ ↦ by
      have hpG (g : G) : (md.genLin z₁ + md.genLin z₂).pGen g =
          (md.genLin z₁).pGen g + (md.genLin z₂).pGen g := rfl
      have hpL (l : L) : (md.loadLin z₁ + md.loadLin z₂).pLoad l =
          (md.loadLin z₁).pLoad l + (md.loadLin z₂).pLoad l := rfl
      simp only [map_add, PowerNetwork.nodalActiveFlow_apply, BranchFlow.pFwd_add,
        BranchFlow.pRev_add, hpG, hpL, Finset.sum_add_distrib]
      ring
    map_smul' := fun c z ↦ by
      have hpG (g : G) : (c • md.genLin z).pGen g = c * (md.genLin z).pGen g := rfl
      have hpL (l : L) : (c • md.loadLin z).pLoad l = c * (md.loadLin z).pLoad l := rfl
      simp only [map_smul, PowerNetwork.nodalActiveFlow_apply, BranchFlow.pFwd_smul,
        BranchFlow.pRev_smul, hpG, hpL, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
      ring }

private noncomputable def reactiveBalanceRow (md : LinearMarketProgram B E G L OpRow Var) (k : B) :
    (Var → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun z ↦ md.net.nodalReactiveFlow (md.flowLin z) k -
      ((∑ g : G with md.net.genBus g = k, (md.genLin z).qGen g) -
        (∑ l : L with md.net.loadBus l = k, (md.loadLin z).qLoad l))
    map_add' := fun z₁ z₂ ↦ by
      have hqG (g : G) : (md.genLin z₁ + md.genLin z₂).qGen g =
          (md.genLin z₁).qGen g + (md.genLin z₂).qGen g := rfl
      have hqL (l : L) : (md.loadLin z₁ + md.loadLin z₂).qLoad l =
          (md.loadLin z₁).qLoad l + (md.loadLin z₂).qLoad l := rfl
      simp only [map_add, PowerNetwork.nodalReactiveFlow_apply, BranchFlow.qFwd_add,
        BranchFlow.qRev_add, hqG, hqL, Finset.sum_add_distrib]
      ring
    map_smul' := fun c z ↦ by
      have hqG (g : G) : (c • md.genLin z).qGen g = c * (md.genLin z).qGen g := rfl
      have hqL (l : L) : (c • md.loadLin z).qLoad l = c * (md.loadLin z).qLoad l := rfl
      simp only [map_smul, PowerNetwork.nodalReactiveFlow_apply, BranchFlow.qFwd_smul,
        BranchFlow.qRev_smul, hqG, hqL, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
      ring }

private noncomputable def unitVec {Var : Type*} (j : Var) : Var → ℝ := by
  classical
  exact fun j' ↦ if j' = j then 1 else 0

private lemma unitVec_apply {Var : Type*} [DecidableEq Var] (j j' : Var) :
    unitVec j j' = if j' = j then 1 else 0 := by
  classical
  simp [unitVec]

private noncomputable def linearMarketMatrix (md : LinearMarketProgram B E G L OpRow Var) :
    Matrix ((B ⊕ B) ⊕ (B ⊕ B) ⊕ OpRow) Var ℝ :=
  Matrix.of fun r j ↦
    match r with
    | .inl (.inl k) => activeBalanceRow md k (unitVec j)
    | .inl (.inr k) => -(activeBalanceRow md k (unitVec j))
    | .inr (.inl (.inl k)) => reactiveBalanceRow md k (unitVec j)
    | .inr (.inl (.inr k)) => -(reactiveBalanceRow md k (unitVec j))
    | .inr (.inr i) => md.Aop i j

private def linearMarketRhs (md : LinearMarketProgram B E G L OpRow Var) :
    ((B ⊕ B) ⊕ (B ⊕ B) ⊕ OpRow) → ℝ :=
  fun r ↦ match r with
    | .inl (.inl _) => 0
    | .inl (.inr _) => 0
    | .inr (.inl (.inl _)) => 0
    | .inr (.inl (.inr _)) => 0
    | .inr (.inr i) => md.bop i

omit [Fintype B] [Fintype OpRow] in
private lemma linearMarketMatrix_mulVec_eval (md : LinearMarketProgram B E G L OpRow Var)
    (z : Var → ℝ) :
    (∀ k, (linearMarketMatrix md *ᵥ z) (.inl (.inl k)) = activeBalanceRow md k z) ∧
      (∀ k, (linearMarketMatrix md *ᵥ z) (.inl (.inr k)) = -(activeBalanceRow md k z)) ∧
      (∀ k, (linearMarketMatrix md *ᵥ z) (.inr (.inl (.inl k))) = reactiveBalanceRow md k z) ∧
      (∀ k, (linearMarketMatrix md *ᵥ z) (.inr (.inl (.inr k))) = -(reactiveBalanceRow md k z)) ∧
      (∀ i, (linearMarketMatrix md *ᵥ z) (.inr (.inr i)) = (md.Aop *ᵥ z) i) := by
  classical
  have hlin_eval (φ : (Var → ℝ) →ₗ[ℝ] ℝ) : (∑ j : Var, φ (unitVec j) * z j) = φ z := by
    have hz : z = ∑ j : Var, z j • unitVec j := by
      ext j'
      simp [Finset.sum_apply, unitVec_apply]
    nth_rw 2 [hz]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun i ↦ rfl⟩
  · simpa [linearMarketMatrix, Matrix.mulVec, dotProduct] using hlin_eval (activeBalanceRow md k)
  · simpa [linearMarketMatrix, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib] using
      congrArg Neg.neg (hlin_eval (activeBalanceRow md k))
  · simpa [linearMarketMatrix, Matrix.mulVec, dotProduct] using hlin_eval (reactiveBalanceRow md k)
  · simpa [linearMarketMatrix, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib] using
      congrArg Neg.neg (hlin_eval (reactiveBalanceRow md k))

omit [Fintype B] [Fintype OpRow] in
private lemma linearMarket_primalFeasible_iff (md : LinearMarketProgram B E G L OpRow Var)
    (z : Var → ℝ) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (linearMarketMatrix md) (linearMarketRhs md) z ↔ md.IsFeasible z := by
  have hev := linearMarketMatrix_mulVec_eval md z
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, md.isFeasible_iff]
  constructor
  · intro h
    refine ⟨(isActivePowerBalance_iff _ _ _ _).mpr fun k ↦ ?_,
      (isReactivePowerBalance_iff _ _ _ _).mpr fun k ↦ ?_, fun i ↦ ?_⟩
    · have h1 := h (.inl (.inl k)); rw [hev.1 k] at h1
      have h2 := h (.inl (.inr k)); rw [hev.2.1 k] at h2
      have h0 : activeBalanceRow md k z = 0 := by
        change 0 ≤ activeBalanceRow md k z at h1
        change 0 ≤ -(activeBalanceRow md k z) at h2
        linarith
      exact sub_eq_zero.mp h0
    · have h1 := h (.inr (.inl (.inl k))); rw [hev.2.2.1 k] at h1
      have h2 := h (.inr (.inl (.inr k))); rw [hev.2.2.2.1 k] at h2
      have h0 : reactiveBalanceRow md k z = 0 := by
        change 0 ≤ reactiveBalanceRow md k z at h1
        change 0 ≤ -(reactiveBalanceRow md k z) at h2
        linarith
      exact sub_eq_zero.mp h0
    · have hi := h (.inr (.inr i)); rw [hev.2.2.2.2 i] at hi; exact hi
  · rintro ⟨ha, hr, hop⟩ r
    have ha' := (isActivePowerBalance_iff _ _ _ _).mp ha
    have hr' := (isReactivePowerBalance_iff _ _ _ _).mp hr
    rcases r with (k | k) | ((k | k) | i)
    · rw [hev.1 k]; exact (sub_eq_zero.mpr (ha' k)).ge
    · rw [hev.2.1 k]; exact (neg_eq_zero.mpr (sub_eq_zero.mpr (ha' k))).ge
    · rw [hev.2.2.1 k]; exact (sub_eq_zero.mpr (hr' k)).ge
    · rw [hev.2.2.2.1 k]; exact (neg_eq_zero.mpr (sub_eq_zero.mpr (hr' k))).ge
    · rw [hev.2.2.2.2 i]; exact hop i

/-- **Strong LP nodal active and reactive price duality**: for any finite polyhedral linear market
clearing program `md : LinearMarketProgram B E G L OpRow Var` attaining a finite optimum `zStar`,
there exist nodal active/reactive electricity prices `prices : NodalPrices B` and nonnegative
operational dual multipliers `μ ≥ 0` achieving Lagrangian stationarity, zero duality gap,
dual optimality, and operational complementary slackness. -/
theorem exists_strongDual_nodalPrices_linearMarket (md : LinearMarketProgram B E G L OpRow Var)
    {zStar : Var → ℝ} (hopt : md.IsOptimal zStar) :
    ∃ (prices : NodalPrices B) (μ : OpRow → ℝ),
      (∀ i : OpRow, 0 ≤ μ i) ∧
      (∀ z : Var → ℝ, md.obj ⬝ᵥ z -
        (∑ k : B, prices.activePrice k * (md.net.nodalActiveFlow (md.flowLin z) k -
          ((∑ g : G with md.net.genBus g = k, (md.genLin z).pGen g) -
            (∑ l : L with md.net.loadBus l = k, (md.loadLin z).pLoad l)))) -
        (∑ k : B, prices.reactivePrice k * (md.net.nodalReactiveFlow (md.flowLin z) k -
          ((∑ g : G with md.net.genBus g = k, (md.genLin z).qGen g) -
            (∑ l : L with md.net.loadBus l = k, (md.loadLin z).qLoad l)))) +
        (∑ i : OpRow, μ i * ((md.Aop *ᵥ z) i - md.bop i)) =
          -(md.bop ⬝ᵥ μ)) ∧
      (∀ z : Var → ℝ, (∀ i : OpRow, md.bop i ≤ (md.Aop *ᵥ z) i) →
        md.obj ⬝ᵥ z -
          (∑ k : B, prices.activePrice k * (md.net.nodalActiveFlow (md.flowLin z) k -
            ((∑ g : G with md.net.genBus g = k, (md.genLin z).pGen g) -
              (∑ l : L with md.net.loadBus l = k, (md.loadLin z).pLoad l)))) -
          (∑ k : B, prices.reactivePrice k * (md.net.nodalReactiveFlow (md.flowLin z) k -
            ((∑ g : G with md.net.genBus g = k, (md.genLin z).qGen g) -
              (∑ l : L with md.net.loadBus l = k, (md.loadLin z).qLoad l)))) ≤
          md.obj ⬝ᵥ zStar) ∧
      (md.obj ⬝ᵥ zStar = -(md.bop ⬝ᵥ μ)) ∧
      (∀ i : OpRow, ((md.Aop *ᵥ zStar) i - md.bop i) * μ i = 0) := by
  have hzOpt : LinearProgramming.IsUnrestrictedIneqPrimalOptimal
      (linearMarketMatrix md) (linearMarketRhs md) (-md.obj) zStar := by
    refine ⟨(linearMarket_primalFeasible_iff md zStar).mpr hopt.1, fun z' hz' ↦ ?_⟩
    rw [neg_dotProduct, neg_dotProduct, neg_le_neg_iff]
    exact hopt.2 z' ((linearMarket_primalFeasible_iff md z').mp hz')
  obtain ⟨y, hy, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualFeasible_of_isUnrestrictedIneqPrimalOptimal hzOpt
  let lamP : B → ℝ := fun k ↦ y (.inl (.inr k)) - y (.inl (.inl k))
  let lamQ : B → ℝ := fun k ↦ y (.inr (.inl (.inr k))) - y (.inr (.inl (.inl k)))
  let μ : OpRow → ℝ := fun i ↦ y (.inr (.inr i))
  have hμ0 : ∀ i : OpRow, 0 ≤ μ i := fun i ↦ hy.nonneg (.inr (.inr i))
  have hby_eq : linearMarketRhs md ⬝ᵥ y = md.bop ⬝ᵥ μ := by
    simp [dotProduct, linearMarketRhs, μ, Fintype.sum_sum_type]
  have hgap0 : (-md.obj) ⬝ᵥ zStar = md.bop ⬝ᵥ μ := hEq.symm.trans hby_eq
  have hzeroGap : md.obj ⬝ᵥ zStar = -(md.bop ⬝ᵥ μ) := by
    rw [neg_dotProduct] at hgap0; linarith
  have hstat : ∀ z : Var → ℝ, md.obj ⬝ᵥ z -
      (∑ k : B, lamP k * activeBalanceRow md k z) -
      (∑ k : B, lamQ k * reactiveBalanceRow md k z) +
      (∑ i : OpRow, μ i * ((md.Aop *ᵥ z) i - md.bop i)) = -(md.bop ⬝ᵥ μ) := by
    intro z
    have hswap : ((linearMarketMatrix md) *ᵥ z) ⬝ᵥ y = (-md.obj) ⬝ᵥ z := by
      rw [dotProduct_comm _ y, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hy.transpose_mulVec_eq]
    have hev := linearMarketMatrix_mulVec_eval md z
    have hdot_expand : ((linearMarketMatrix md) *ᵥ z) ⬝ᵥ y =
        -(∑ k : B, lamP k * activeBalanceRow md k z) -
        (∑ k : B, lamQ k * reactiveBalanceRow md k z) +
        (∑ i : OpRow, μ i * (md.Aop *ᵥ z) i) := by
      have hdot_lhs : ((linearMarketMatrix md) *ᵥ z) ⬝ᵥ y =
          (∑ x, activeBalanceRow md x z * y (.inl (.inl x)) +
            ∑ x, -(activeBalanceRow md x z * y (.inl (.inr x)))) +
          (∑ x, reactiveBalanceRow md x z * y (.inr (.inl (.inl x))) +
            ∑ x, -(reactiveBalanceRow md x z * y (.inr (.inl (.inr x))))) +
          ∑ x, (md.Aop *ᵥ z) x * y (.inr (.inr x)) := by
        simp only [dotProduct, Fintype.sum_sum_type, hev.1, hev.2.1, hev.2.2.1, hev.2.2.2.1,
          hev.2.2.2.2]
        have hneg1 : (∑ x : B, -(activeBalanceRow md x z) * y (.inl (.inr x))) =
            ∑ x : B, -(activeBalanceRow md x z * y (.inl (.inr x))) :=
          Finset.sum_congr rfl fun x _ ↦ neg_mul _ _
        have hneg2 : (∑ x : B, -(reactiveBalanceRow md x z) * y (.inr (.inl (.inr x)))) =
            ∑ x : B, -(reactiveBalanceRow md x z * y (.inr (.inl (.inr x)))) :=
          Finset.sum_congr rfl fun x _ ↦ neg_mul _ _
        rw [hneg1, hneg2]
        ring
      have hlP : (∑ x, activeBalanceRow md x z * y (.inl (.inl x))) +
            (∑ x, -(activeBalanceRow md x z * y (.inl (.inr x)))) =
          -(∑ x, lamP x * activeBalanceRow md x z) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp [lamP]; ring
      have hlQ : (∑ x, reactiveBalanceRow md x z * y (.inr (.inl (.inl x)))) +
            (∑ x, -(reactiveBalanceRow md x z * y (.inr (.inl (.inr x))))) =
          -(∑ x, lamQ x * reactiveBalanceRow md x z) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp [lamQ]; ring
      have hmu : (∑ x, (md.Aop *ᵥ z) x * y (.inr (.inr x))) = ∑ x, μ x * (md.Aop *ᵥ z) x :=
        Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
      rw [hdot_lhs, hlP, hlQ, hmu]; ring
    have hb_sum : (∑ i : OpRow, μ i * ((md.Aop *ᵥ z) i - md.bop i)) =
        (∑ i : OpRow, μ i * (md.Aop *ᵥ z) i) - md.bop ⬝ᵥ μ := by
      simp only [mul_sub, Finset.sum_sub_distrib, dotProduct]
      refine congrArg (_ - ·) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
    rw [neg_dotProduct] at hswap
    linarith [hswap, hdot_expand, hb_sum]
  have hcs : ∀ i : OpRow, ((md.Aop *ᵥ zStar) i - md.bop i) * μ i = 0 := by
    have hcsAll := (LinearProgramming.unrestrictedIneq_complementary_slackness_iff
      hzOpt.isUnrestrictedIneqPrimalFeasible hy).mp hEq.symm
    intro i
    have hi := hcsAll (.inr (.inr i))
    have hev := (linearMarketMatrix_mulVec_eval md zStar).2.2.2.2 i
    simpa [linearMarketRhs, μ, hev] using hi
  refine ⟨(lamP, lamQ), μ, hμ0, ?_, ?_, hzeroGap, hcs⟩
  · intro z'
    simpa [activeBalanceRow, reactiveBalanceRow] using hstat z'
  · intro z' hzOp
    have hsum_nonneg : 0 ≤ ∑ i : OpRow, μ i * ((md.Aop *ᵥ z') i - md.bop i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ0 i) (sub_nonneg.mpr (hzOp i))
    have hzstat := hstat z'
    have hle' : md.obj ⬝ᵥ z' - ∑ k : B, lamP k * activeBalanceRow md k z' -
        ∑ k : B, lamQ k * reactiveBalanceRow md k z' ≤ md.obj ⬝ᵥ zStar := by linarith
    simpa [activeBalanceRow, reactiveBalanceRow] using hle'

end StrongLPProofs

end StrongLPNodalPriceDuality

/-! ### 3. DC Uncongested Active Nodal Price Uniformity and Reactive Price Invariance -/

section DCUniformActivePrices

variable {B E G L : Type*} [Fintype B] [Fintype E] [DecidableEq B]

/-- Under DC-OPF flows (`Q_{km} = Q_{mk} = 0`, `P_{km} + P_{mk} = 0`), the congestion rent term
$\sum_k (\lambda_k^P \mathrm{nodalActiveFlow}_k + \lambda_k^Q \mathrm{nodalReactiveFlow}_k)$
reduces to $\sum_e (\lambda_{\mathrm{src}(e)}^P - \lambda_{\mathrm{dst}(e)}^P) P_{km}(e)$,
completely independent of reactive nodal prices $\lambda^Q$. -/
theorem dcFlow_congestion_eq_sum_branch_diff {net : PowerNetwork B E G L}
    {f : BranchFlow E} (hf : f ∈ dcFlowRegion net) (prices : NodalPrices B) :
    (∑ k : B, (prices.activePrice k * net.nodalActiveFlow f k +
        prices.reactivePrice k * net.nodalReactiveFlow f k)) =
      ∑ e : E, (prices.activePrice (net.src e) - prices.activePrice (net.dst e)) * f.pFwd e := by
  have hq0 : ∀ k : B, net.nodalReactiveFlow f k = 0 := fun k ↦ by
    simp only [PowerNetwork.nodalReactiveFlow_apply]
    have h1 : (∑ e ∈ Finset.univ.filter (fun e ↦ net.src e = k), f.qFwd e) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ (dcFlowRegion_lossless_and_zero_reactive hf e).2.1
    have h2 : (∑ e ∈ Finset.univ.filter (fun e ↦ net.dst e = k), f.qRev e) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ (dcFlowRegion_lossless_and_zero_reactive hf e).2.2
    rw [h1, h2, add_zero]
  simp_rw [hq0, mul_zero, add_zero, PowerNetwork.nodalActiveFlow_apply, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
  have hsrc : (∑ k : B, ∑ e : E, if net.src e = k then prices.activePrice k * f.pFwd e else 0) =
      ∑ e : E, prices.activePrice (net.src e) * f.pFwd e := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have heq : (∑ k : B, if net.src e = k then prices.activePrice k * f.pFwd e else 0) =
        ∑ k : B, if k = net.src e then prices.activePrice k * f.pFwd e else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by simp [eq_comm]
    rw [heq, Finset.sum_ite_eq']
    simp
  have hdst : (∑ k : B, ∑ e : E, if net.dst e = k then prices.activePrice k * f.pRev e else 0) =
      ∑ e : E, -(prices.activePrice (net.dst e) * f.pFwd e) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hloss : f.pRev e = -f.pFwd e := by
      linarith [(dcFlowRegion_lossless_and_zero_reactive hf e).1]
    have heq : (∑ k : B, if net.dst e = k then prices.activePrice k * f.pRev e else 0) =
        ∑ k : B, if k = net.dst e then prices.activePrice k * f.pRev e else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by simp [eq_comm]
    rw [heq, Finset.sum_ite_eq']
    simp [hloss]
  have hsrc' : (∑ k : B, ∑ e : E, if net.src e = k then prices.activePrice k * f.pFwd e else 0) =
      ∑ e : E, prices.activePrice (net.src e) * f.pFwd e := hsrc
  have hdst' : (∑ k : B, ∑ e : E, if net.dst e = k then prices.activePrice k * f.pRev e else 0) =
      ∑ e : E, -(prices.activePrice (net.dst e) * f.pFwd e) := hdst
  rw [hsrc', hdst', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring

/-- **DC uncongested active nodal price equality across any interior connected component** and
**arbitrary reactive price invariance**. -/
theorem dc_uniform_activePrice_of_connected {net : PowerNetwork B E G L}
    {fStar : BranchFlow E} {θStar : B → ℝ} (hθStar : IsDCWitness net θStar fStar)
    {prices : NodalPrices B}
    (hflowOpt : ∀ f ∈ dcFlowRegion net,
      (∑ k : B, (prices.activePrice k * net.nodalActiveFlow fStar k +
          prices.reactivePrice k * net.nodalReactiveFlow fStar k)) ≤
        (∑ k : B, (prices.activePrice k * net.nodalActiveFlow f k +
          prices.reactivePrice k * net.nodalReactiveFlow f k)))
    (hint : ∀ e : E, |θStar (net.src e) - θStar (net.dst e)| < (net.branch e).maxAngleDiff ∧
      fStar.pFwd e ^ 2 < (net.branch e).maxCurrentSq)
    (hsign : (∀ e : E, 0 ≤ (net.branch e).bFT) ∨ (∀ e : E, (net.branch e).bFT ≤ 0)) :
    (∀ (lamQ' : B → ℝ) (f : BranchFlow E), f ∈ dcFlowRegion net →
      (∑ k : B, (prices.activePrice k * net.nodalActiveFlow f k +
          lamQ' k * net.nodalReactiveFlow f k)) =
        (∑ k : B, (prices.activePrice k * net.nodalActiveFlow f k +
          prices.reactivePrice k * net.nodalReactiveFlow f k))) ∧
    (∀ e : E, (net.branch e).bFT ≠ 0 →
      prices.activePrice (net.src e) = prices.activePrice (net.dst e)) ∧
    ((SimpleGraph.fromRel fun u v ↦
        ∃ e : E, (net.branch e).bFT ≠ 0 ∧
          ((net.src e = u ∧ net.dst e = v) ∨ (net.src e = v ∧ net.dst e = u))).Preconnected →
      ∀ k₁ k₂ : B, prices.activePrice k₁ = prices.activePrice k₂) := by
  classical
  have hfStar : fStar ∈ dcFlowRegion net := (mem_dcFlowRegion_iff _ _).mpr ⟨θStar, hθStar⟩
  have hqInv : ∀ (lamQ' : B → ℝ) (f : BranchFlow E), f ∈ dcFlowRegion net →
      (∑ k : B, (prices.activePrice k * net.nodalActiveFlow f k +
          lamQ' k * net.nodalReactiveFlow f k)) =
        (∑ k : B, (prices.activePrice k * net.nodalActiveFlow f k +
          prices.reactivePrice k * net.nodalReactiveFlow f k)) :=
    fun lamQ' f hf ↦ (dcFlow_congestion_eq_sum_branch_diff hf (prices.1, lamQ')).trans
      (dcFlow_congestion_eq_sum_branch_diff hf prices).symm
  have hbranch : ∀ e : E, (net.branch e).bFT ≠ 0 →
      prices.activePrice (net.src e) = prices.activePrice (net.dst e) := by
    by_cases hE : IsEmpty E
    · intro e; exact hE.elim e
    · obtain ⟨e₀⟩ := not_isEmpty_iff.mp hE
      have hSlackA : ∀ e' : E,
          0 < (net.branch e').maxAngleDiff - |θStar (net.src e') - θStar (net.dst e')| :=
        fun e' ↦ sub_pos.mpr (hint e').1
      have hSlackT : ∀ e' : E,
          0 < √((net.branch e').maxCurrentSq) - |fStar.pFwd e'| := fun e' ↦ by
        have hsqrt_pos : 0 < √((net.branch e').maxCurrentSq) :=
          Real.sqrt_pos.mpr (lt_of_le_of_lt (sq_nonneg _) (hint e').2)
        rw [sub_pos, ← sq_lt_sq₀ (abs_nonneg _) hsqrt_pos.le, sq_abs,
          Real.sq_sqrt (lt_of_le_of_lt (sq_nonneg _) (hint e').2).le]
        exact (hint e').2
      let d (e' : E) : ℝ := prices.activePrice (net.src e') - prices.activePrice (net.dst e')
      let stepE (e' : E) : ℝ :=
        if d e' = 0 then 1
        else if (net.branch e').bFT = 0 then
          ((net.branch e').maxAngleDiff - |θStar (net.src e') - θStar (net.dst e')|) / |d e'|
        else min
          (((net.branch e').maxAngleDiff - |θStar (net.src e') - θStar (net.dst e')|) / |d e'|)
          ((√((net.branch e').maxCurrentSq) - |fStar.pFwd e'|) /
            (|(net.branch e').bFT| * |d e'|))
      have hstepE_pos : ∀ e' : E, 0 < stepE e' := fun e' ↦ by
        dsimp [stepE]
        split_ifs with hd0 hb0
        · exact zero_lt_one
        · exact div_pos (hSlackA e') (abs_pos.mpr hd0)
        · exact lt_min (div_pos (hSlackA e') (abs_pos.mpr hd0))
            (div_pos (hSlackT e') (mul_pos (abs_pos.mpr hb0) (abs_pos.mpr hd0)))
      let mStep : ℝ := (Finset.univ.image stepE).min'
        (Finset.image_nonempty.mpr ⟨e₀, Finset.mem_univ e₀⟩)
      have hmStep_pos : 0 < mStep := by
        obtain ⟨e₁, _, he₁⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image stepE)
          (Finset.image_nonempty.mpr ⟨e₀, Finset.mem_univ e₀⟩))
        have hpos1 : 0 < stepE e₁ := hstepE_pos e₁
        change stepE e₁ = mStep at he₁
        rw [← he₁]
        exact hpos1
      let η : ℝ := mStep / 2
      have hη_pos : 0 < η := half_pos hmStep_pos
      have hη_le : ∀ e' : E, η ≤ stepE e' := fun e' ↦ by
        have hmin : mStep ≤ stepE e' := Finset.min'_le (Finset.univ.image stepE) (stepE e')
          (Finset.mem_image_of_mem stepE (Finset.mem_univ e'))
        have hhalf : η ≤ mStep := half_le_self hmStep_pos.le
        exact hhalf.trans hmin
      have hPert_mem : ∀ s : ℝ, |s| ≤ η →
          BranchFlow.mkFlow
            (fun e' ↦ (net.branch e').bFT * ((θStar (net.src e') +
                s * prices.activePrice (net.src e')) -
              (θStar (net.dst e') + s * prices.activePrice (net.dst e'))))
            (fun e' ↦ (net.branch e').bFT * ((θStar (net.dst e') +
                s * prices.activePrice (net.dst e')) -
              (θStar (net.src e') + s * prices.activePrice (net.src e'))))
            0 0 ∈ dcFlowRegion net := by
        intro s hs
        refine (mem_dcFlowRegion_iff _ _).mpr
          ⟨fun k ↦ θStar k + s * prices.activePrice k, (isDCWitness_iff _ _ _).mpr fun e' ↦ ?_⟩
        have hηe := hη_le e'
        have hdiff_eq : (θStar (net.src e') + s * prices.activePrice (net.src e')) -
            (θStar (net.dst e') + s * prices.activePrice (net.dst e')) =
            (θStar (net.src e') - θStar (net.dst e')) + s * d e' := by dsimp [d]; ring
        have hstep_ang : |s * d e'| ≤
            (net.branch e').maxAngleDiff - |θStar (net.src e') - θStar (net.dst e')| := by
          by_cases hd0 : d e' = 0
          · simp only [hd0, mul_zero, abs_zero]; exact (hSlackA e').le
          · have h1 : η ≤ ((net.branch e').maxAngleDiff -
                |θStar (net.src e') - θStar (net.dst e')|) / |d e'| := by
              dsimp [stepE] at hηe
              split_ifs at hηe
              · exact hηe
              · exact hηe.trans (min_le_left _ _)
            have h2 := (le_div_iff₀ (abs_pos.mpr hd0)).mp (hs.trans h1)
            simpa [abs_mul] using h2
        have hang_le : |(θStar (net.src e') + s * prices.activePrice (net.src e')) -
            (θStar (net.dst e') + s * prices.activePrice (net.dst e'))| ≤
            (net.branch e').maxAngleDiff := by
          rw [hdiff_eq]
          exact (abs_add_le _ _).trans (by linarith)
        have hflow_eq : (net.branch e').bFT * ((θStar (net.src e') +
              s * prices.activePrice (net.src e')) -
            (θStar (net.dst e') + s * prices.activePrice (net.dst e'))) =
            fStar.pFwd e' + (net.branch e').bFT * (s * d e') := by
          rw [((isDCWitness_iff _ _ _).mp hθStar e').2.1]; dsimp [d]; ring
        have hstep_thm : |(net.branch e').bFT * (s * d e')| ≤
            √((net.branch e').maxCurrentSq) - |fStar.pFwd e'| := by
          by_cases hbd0 : (net.branch e').bFT * d e' = 0
          · have : (net.branch e').bFT * (s * d e') = 0 := by
              calc (net.branch e').bFT * (s * d e') = s * ((net.branch e').bFT * d e') := by ring
              _ = 0 := by rw [hbd0, mul_zero]
            rw [this, abs_zero]; exact (hSlackT e').le
          · have hd0 : d e' ≠ 0 := fun h ↦ hbd0 (by rw [h, mul_zero])
            have hb0 : (net.branch e').bFT ≠ 0 := fun h ↦ hbd0 (by rw [h, zero_mul])
            have h1 : η ≤ (√((net.branch e').maxCurrentSq) - |fStar.pFwd e'|) /
                (|(net.branch e').bFT| * |d e'|) := by
              dsimp [stepE] at hηe
              simp only [hd0, hb0, ↓reduceIte] at hηe
              exact hηe.trans (min_le_right _ _)
            have hposm : 0 < |(net.branch e').bFT| * |d e'| :=
              mul_pos (abs_pos.mpr hb0) (abs_pos.mpr hd0)
            have h2 := (le_div_iff₀ hposm).mp (hs.trans h1)
            calc |(net.branch e').bFT * (s * d e')|
                = |s| * (|(net.branch e').bFT| * |d e'|) := by
                  simp only [abs_mul]; ring
            _ ≤ √((net.branch e').maxCurrentSq) - |fStar.pFwd e'| := h2
        have hcur_le : ((net.branch e').bFT * ((θStar (net.src e') +
              s * prices.activePrice (net.src e')) -
            (θStar (net.dst e') + s * prices.activePrice (net.dst e')))) ^ 2 ≤
            (net.branch e').maxCurrentSq := by
          rw [hflow_eq]
          have habs : |fStar.pFwd e' + (net.branch e').bFT * (s * d e')| ≤
              √((net.branch e').maxCurrentSq) :=
            (abs_add_le _ _).trans (by linarith)
          have hcur0 : 0 ≤ (net.branch e').maxCurrentSq :=
            (sq_nonneg _).trans (hint e').2.le
          exact (sq_abs _).symm.trans_le
            (((sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr habs).trans_eq
              (Real.sq_sqrt hcur0))
        refine ⟨hang_le, rfl, rfl, rfl, rfl, hcur_le, ?_⟩
        change ((net.branch e').bFT * ((θStar (net.dst e') +
              s * prices.activePrice (net.dst e')) -
            (θStar (net.src e') + s * prices.activePrice (net.src e')))) ^ 2 ≤
          (net.branch e').maxCurrentSq
        have hneg : (net.branch e').bFT * ((θStar (net.dst e') +
              s * prices.activePrice (net.dst e')) -
            (θStar (net.src e') + s * prices.activePrice (net.src e'))) =
            -((net.branch e').bFT * ((θStar (net.src e') +
              s * prices.activePrice (net.src e')) -
            (θStar (net.dst e') + s * prices.activePrice (net.dst e')))) := by ring
        rw [hneg, neg_sq]
        exact hcur_le
      have hsum_zero : ∑ e' : E, (net.branch e').bFT * (d e') ^ 2 = 0 := by
        have hoptPos := hflowOpt _ (hPert_mem η (by rw [abs_of_pos hη_pos]))
        have hoptNeg := hflowOpt _ (hPert_mem (-η) (by rw [abs_neg, abs_of_pos hη_pos]))
        rw [dcFlow_congestion_eq_sum_branch_diff (hPert_mem η (by rw [abs_of_pos hη_pos])) prices,
          dcFlow_congestion_eq_sum_branch_diff hfStar prices] at hoptPos
        rw [dcFlow_congestion_eq_sum_branch_diff
            (hPert_mem (-η) (by rw [abs_neg, abs_of_pos hη_pos])) prices,
          dcFlow_congestion_eq_sum_branch_diff hfStar prices] at hoptNeg
        have hdiffPos : ∑ e' : E, d e' * ((net.branch e').bFT * ((θStar (net.src e') +
              η * prices.activePrice (net.src e')) -
            (θStar (net.dst e') + η * prices.activePrice (net.dst e')))) -
            ∑ e' : E, d e' * fStar.pFwd e' =
            η * ∑ e' : E, (net.branch e').bFT * (d e') ^ 2 := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e' _ ↦ ?_
          rw [((isDCWitness_iff _ _ _).mp hθStar e').2.1]; dsimp [d]; ring
        have hdiffNeg : ∑ e' : E, d e' * ((net.branch e').bFT * ((θStar (net.src e') +
              (-η) * prices.activePrice (net.src e')) -
            (θStar (net.dst e') + (-η) * prices.activePrice (net.dst e')))) -
            ∑ e' : E, d e' * fStar.pFwd e' =
            -(η * ∑ e' : E, (net.branch e').bFT * (d e') ^ 2) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun e' _ ↦ ?_
          rw [((isDCWitness_iff _ _ _).mp hθStar e').2.1]; dsimp [d]; ring
        change ∑ e' : E, d e' * fStar.pFwd e' ≤
            ∑ e' : E, d e' * ((net.branch e').bFT * ((θStar (net.src e') +
              η * prices.activePrice (net.src e')) -
            (θStar (net.dst e') + η * prices.activePrice (net.dst e')))) at hoptPos
        change ∑ e' : E, d e' * fStar.pFwd e' ≤
            ∑ e' : E, d e' * ((net.branch e').bFT * ((θStar (net.src e') +
              (-η) * prices.activePrice (net.src e')) -
            (θStar (net.dst e') + (-η) * prices.activePrice (net.dst e')))) at hoptNeg
        have hge0 : 0 ≤ η * ∑ e' : E, (net.branch e').bFT * (d e') ^ 2 := by linarith
        have hle0 : η * ∑ e' : E, (net.branch e').bFT * (d e') ^ 2 ≤ 0 := by linarith
        exact mul_eq_zero.mp (le_antisymm hle0 hge0) |>.resolve_left hη_pos.ne'
      intro e hb
      rcases hsign with hpos | hneg
      · have hterm := Finset.sum_eq_zero_iff_of_nonneg (fun e' _ ↦
          mul_nonneg (hpos e') (sq_nonneg (d e'))) |>.mp hsum_zero e (Finset.mem_univ e)
        have hd0 : d e = 0 := by
          rcases mul_eq_zero.mp hterm with h0 | h0
          · exact absurd h0 hb
          · exact sq_eq_zero_iff.mp h0
        exact sub_eq_zero.mp hd0
      · have hsum_neg : ∑ e' : E, (-((net.branch e').bFT)) * (d e') ^ 2 = 0 := by
          simp only [neg_mul, Finset.sum_neg_distrib, hsum_zero, neg_zero]
        have hterm := Finset.sum_eq_zero_iff_of_nonneg (fun e' _ ↦
          mul_nonneg (neg_nonneg.mpr (hneg e')) (sq_nonneg (d e'))) |>.mp hsum_neg e
          (Finset.mem_univ e)
        have hd0 : d e = 0 := by
          rcases mul_eq_zero.mp hterm with h0 | h0
          · exact absurd (neg_eq_zero.mp h0) hb
          · exact sq_eq_zero_iff.mp h0
        exact sub_eq_zero.mp hd0
  refine ⟨hqInv, hbranch, ?_⟩
  intro hconn k₁ k₂
  obtain ⟨w⟩ := hconn k₁ k₂
  induction w with
  | nil => rfl
  | @cons u v z hadj _ ih =>
    have hstep : prices.activePrice u = prices.activePrice v := by
      rcases hadj.2 with ⟨e, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨e, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hbranch e hb
      · exact (hbranch e hb).symm
      · exact (hbranch e hb).symm
      · exact hbranch e hb
    exact hstep.trans ih

end DCUniformActivePrices

end NodalPriceDuality

/-! ### 4. Non-Degenerate Two-Bus Electricity Market Witness -/

section TwoBusBenchmarkWitness

/-- Canonical lossless two-bus (`Fin 2`) single-branch (`Fin 1`) single-generator (`Fin 1`)
single-load (`Fin 1`) benchmark `PowerNetwork`:
- generator at bus `0`, load at bus `1`, branch `0 → 1` with susceptance `bFT = 1`, series
  conductance/susceptance `gFT = 0`, `bFT = 1`, `vSq ∈ [1, 1]`, `maxCurrentSq = 4`,
  `maxAngleDiff = 2`. -/
@[expose] def twoBusBenchmarkNet : PowerNetwork (Fin 2) (Fin 1) (Fin 1) (Fin 1) where
  src _ := 0
  dst _ := 1
  genBus _ := 0
  loadBus _ := 1
  vMin _ := 1
  vMax _ := 1
  vSqMin _ := 1
  vSqMax _ := 1
  branch _ :=
    { gFF := 0
      gFT := 0
      gTF := 0
      gTT := 0
      bFF := -1
      bFT := 1
      bTF := 1
      bTT := -1
      maxAngleDiff := 2
      maxCurrentSq := 4 }

/-- Concrete DC-OPF social-welfare `LinearMarketProgram` on `twoBusBenchmarkNet`:
decision vector `z = (p_G, p_L, f_{01}) ∈ ℝ³`, load benefit `10 p_L`, generation cost `2 p_G`,
bounds `0 ≤ p_G ≤ 1` and `0 ≤ p_L ≤ 1`. -/
@[expose] def twoBusBenchmarkProgram :
    LinearMarketProgram (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 4) (Fin 3) where
  net := twoBusBenchmarkNet
  flowLin :=
    { toFun := fun z ↦ BranchFlow.mkFlow (fun _ ↦ z 2) (fun _ ↦ -z 2) (fun _ ↦ 0) (fun _ ↦ 0)
      map_add' := fun z₁ z₂ ↦ by ext _ <;> simp [Pi.add_apply]; ring
      map_smul' := fun c z ↦ by ext _ <;> simp [Pi.smul_apply] }
  genLin :=
    { toFun := fun z ↦ GenDispatch.mkGen (fun _ ↦ z 0) (fun _ ↦ 0)
      map_add' := fun _ _ ↦ by funext _; exact Prod.ext rfl (add_zero 0).symm
      map_smul' := fun c _ ↦ by funext _; exact Prod.ext rfl (mul_zero c).symm }
  loadLin :=
    { toFun := fun z ↦ LoadDispatch.mkLoad (fun _ ↦ z 1) (fun _ ↦ 0)
      map_add' := fun _ _ ↦ by funext _; exact Prod.ext rfl (add_zero 0).symm
      map_smul' := fun c _ ↦ by funext _; exact Prod.ext rfl (mul_zero c).symm }
  Aop := Matrix.of ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0]]
  bop := ![0, -1, 0, -1]
  obj := ![-2, 10, 0]

/-- Non-degenerate two-bus electricity market clearing witness:
1. Exhibits a point `wViol ∈ jabrLinearRelaxRegion twoBusBenchmarkNet` that violates the Jabr
   rotated-cone inequality (`c^2 + s^2 > v_0^{(2)} v_1^{(2)}`) and is strictly separated by
   `jabrBranchCut twoBusBenchmarkNet 0 wViol 0` (so `wViol ∉ cpLiftedRegion` after one cut).
2. Proves optimality of `zStar = ![1, 1, 1]` with welfare `8` for `twoBusBenchmarkProgram` and
   exhibits strong dual nodal active prices `λ^P = (2, 2)` and nonnegative operational dual
   multipliers `μ ≥ 0` satisfying Lagrangian stationarity, dual optimality, zero duality gap,
   and operational complementary slackness. -/
theorem twoBusBenchmark_strongDual_witness :
    let wViol : JabrLiftedState (Fin 2) (Fin 1) :=
      (BranchFlow.mkFlow (fun _ ↦ 1) (fun _ ↦ -1) (fun _ ↦ 2) (fun _ ↦ 2),
        fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1)
    let md := twoBusBenchmarkProgram
    let zStar : Fin 3 → ℝ := ![1, 1, 1]
    wViol ∈ jabrLinearRelaxRegion twoBusBenchmarkNet ∧
      wViol ∉ jabrLiftedRegion twoBusBenchmarkNet ∧
      (jabrBranchCut twoBusBenchmarkNet 0 wViol 0).rhs <
        (jabrBranchCut twoBusBenchmarkNet 0 wViol 0).lhs wViol ∧
      md.net = twoBusBenchmarkNet ∧
      md.IsOptimal zStar ∧
      md.obj ⬝ᵥ zStar = 8 ∧
      (∃ (prices : NodalPrices (Fin 2)) (μ : Fin 4 → ℝ),
        (∀ i : Fin 4, 0 ≤ μ i) ∧
        (∀ z : Fin 3 → ℝ, md.obj ⬝ᵥ z -
          (∑ k : Fin 2, prices.activePrice k * (md.net.nodalActiveFlow (md.flowLin z) k -
            ((∑ g : Fin 1 with md.net.genBus g = k, (md.genLin z).pGen g) -
              (∑ l : Fin 1 with md.net.loadBus l = k, (md.loadLin z).pLoad l)))) -
          (∑ k : Fin 2, prices.reactivePrice k * (md.net.nodalReactiveFlow (md.flowLin z) k -
            ((∑ g : Fin 1 with md.net.genBus g = k, (md.genLin z).qGen g) -
              (∑ l : Fin 1 with md.net.loadBus l = k, (md.loadLin z).qLoad l)))) +
          (∑ i : Fin 4, μ i * ((md.Aop *ᵥ z) i - md.bop i)) =
            -(md.bop ⬝ᵥ μ)) ∧
        (∀ z : Fin 3 → ℝ, (∀ i : Fin 4, md.bop i ≤ (md.Aop *ᵥ z) i) →
          md.obj ⬝ᵥ z -
            (∑ k : Fin 2, prices.activePrice k * (md.net.nodalActiveFlow (md.flowLin z) k -
              ((∑ g : Fin 1 with md.net.genBus g = k, (md.genLin z).pGen g) -
                (∑ l : Fin 1 with md.net.loadBus l = k, (md.loadLin z).pLoad l)))) -
            (∑ k : Fin 2, prices.reactivePrice k * (md.net.nodalReactiveFlow (md.flowLin z) k -
              ((∑ g : Fin 1 with md.net.genBus g = k, (md.genLin z).qGen g) -
                (∑ l : Fin 1 with md.net.loadBus l = k, (md.loadLin z).qLoad l)))) ≤
            md.obj ⬝ᵥ zStar) ∧
        md.obj ⬝ᵥ zStar = -(md.bop ⬝ᵥ μ) ∧
        (∀ i : Fin 4, ((md.Aop *ᵥ zStar) i - md.bop i) * μ i = 0) ∧
        prices.activePrice = fun _ ↦ 2) := by
  let wViol : JabrLiftedState (Fin 2) (Fin 1) :=
    (BranchFlow.mkFlow (fun _ ↦ 1) (fun _ ↦ -1) (fun _ ↦ 2) (fun _ ↦ 2),
      fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1)
  have hwLin : wViol ∈ jabrLinearRelaxRegion twoBusBenchmarkNet := by
    rw [mem_jabrLinearRelaxRegion_iff, isJabrLinearWitness_iff]
    refine ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ ?_⟩
    simp only [twoBusBenchmarkNet, wViol, JabrLiftedState.flow_mk, JabrLiftedState.vSq_mk,
      JabrLiftedState.cLift_mk, JabrLiftedState.sLift_mk, BranchFlow.pFwd_mkFlow,
      BranchFlow.pRev_mkFlow, BranchFlow.qFwd_mkFlow, BranchFlow.qRev_mkFlow,
      jabrActiveFwd_apply, jabrActiveRev_apply, jabrReactiveFwd_apply, jabrReactiveRev_apply]
    norm_num
  have hwNot : wViol ∉ jabrLiftedRegion twoBusBenchmarkNet := by
    intro h
    have hc := (((isJabrWitness_iff _ _).mp ((mem_jabrLiftedRegion_iff _ _).mp h)).2.2 0).1
    simp only [twoBusBenchmarkNet, wViol, JabrLiftedState.vSq_mk, JabrLiftedState.cLift_mk,
      JabrLiftedState.sLift_mk] at hc
    norm_num at hc
  have hsep : (jabrBranchCut twoBusBenchmarkNet 0 wViol 0).rhs <
      (jabrBranchCut twoBusBenchmarkNet 0 wViol 0).lhs wViol := by
    have hv0 : 0 ≤ wViol.vSq 0 := zero_le_one
    have hv1 : 0 ≤ wViol.vSq 1 := zero_le_one
    have hlt : wViol.vSq 0 * wViol.vSq 1 < wViol.cLift 0 ^ 2 + wViol.sLift 0 ^ 2 := by
      change (1 : ℝ) * 1 < 1 ^ 2 + 1 ^ 2; norm_num
    have hpos := (rotatedCutLinearForm_pos_of_violated hv0 hv1 hlt).1
    have hrhs : (jabrBranchCut twoBusBenchmarkNet 0 wViol 0).rhs = 0 := rfl
    have hlhs : (jabrBranchCut twoBusBenchmarkNet 0 wViol 0).lhs wViol =
        rotatedCutLinearForm (wViol.cLift 0) (wViol.sLift 0) (wViol.vSq 0) (wViol.vSq 1)
          (wViol.cLift 0, wViol.sLift 0, wViol.vSq 0, wViol.vSq 1) := rfl
    rw [hrhs, hlhs]
    exact hpos
  let md := twoBusBenchmarkProgram
  let zStar : Fin 3 → ℝ := ![1, 1, 1]
  have hflow_eval (z : Fin 3 → ℝ) :
      md.net.nodalActiveFlow (md.flowLin z) 0 = z 2 ∧
        md.net.nodalActiveFlow (md.flowLin z) 1 = -z 2 ∧
        md.net.nodalReactiveFlow (md.flowLin z) 0 = 0 ∧
        md.net.nodalReactiveFlow (md.flowLin z) 1 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [md, twoBusBenchmarkProgram, twoBusBenchmarkNet, PowerNetwork.nodalActiveFlow_apply,
        PowerNetwork.nodalReactiveFlow_apply, BranchFlow.pFwd_mkFlow,
        BranchFlow.pRev_mkFlow, BranchFlow.qFwd_mkFlow, BranchFlow.qRev_mkFlow]
  have hpart_eval (z : Fin 3 → ℝ) :
      (∑ g : Fin 1 with md.net.genBus g = 0, (md.genLin z).pGen g) = z 0 ∧
        (∑ g : Fin 1 with md.net.genBus g = 1, (md.genLin z).pGen g) = 0 ∧
        (∑ l : Fin 1 with md.net.loadBus l = 0, (md.loadLin z).pLoad l) = 0 ∧
        (∑ l : Fin 1 with md.net.loadBus l = 1, (md.loadLin z).pLoad l) = z 1 ∧
        (∑ g : Fin 1 with md.net.genBus g = 0, (md.genLin z).qGen g) = 0 ∧
        (∑ g : Fin 1 with md.net.genBus g = 1, (md.genLin z).qGen g) = 0 ∧
        (∑ l : Fin 1 with md.net.loadBus l = 0, (md.loadLin z).qLoad l) = 0 ∧
        (∑ l : Fin 1 with md.net.loadBus l = 1, (md.loadLin z).qLoad l) = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [md, twoBusBenchmarkProgram, twoBusBenchmarkNet, GenDispatch.pGen_mkGen,
        GenDispatch.qGen_mkGen, LoadDispatch.pLoad_mkLoad, LoadDispatch.qLoad_mkLoad]
  have hzOpt : md.IsOptimal zStar := by
    refine ⟨⟨(isActivePowerBalance_iff _ _ _ _).mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩),
        (isReactivePowerBalance_iff _ _ _ _).mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩),
        fun i ↦ ?_⟩, fun z hz ↦ ?_⟩
    · rw [(hflow_eval zStar).1, (hpart_eval zStar).1, (hpart_eval zStar).2.2.1]; simp [zStar]
    · rw [(hflow_eval zStar).2.1, (hpart_eval zStar).2.1, (hpart_eval zStar).2.2.2.1]; simp [zStar]
    · rw [(hflow_eval zStar).2.2.1, (hpart_eval zStar).2.2.2.2.1,
        (hpart_eval zStar).2.2.2.2.2.2.1]; ring
    · rw [(hflow_eval zStar).2.2.2, (hpart_eval zStar).2.2.2.2.2.1,
        (hpart_eval zStar).2.2.2.2.2.2.2]; ring
    · fin_cases i <;>
        simp [md, twoBusBenchmarkProgram, zStar, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · have ha0 := (isActivePowerBalance_iff _ _ _ _).mp hz.1 0
      have ha1 := (isActivePowerBalance_iff _ _ _ _).mp hz.1 1
      rw [(hflow_eval z).1, (hpart_eval z).1, (hpart_eval z).2.2.1] at ha0
      rw [(hflow_eval z).2.1, (hpart_eval z).2.1, (hpart_eval z).2.2.2.1] at ha1
      have hi0 := hz.2.2 0
      have hi1 := hz.2.2 1
      have hi2 := hz.2.2 2
      have hi3 := hz.2.2 3
      simp [md, twoBusBenchmarkProgram, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] at hi0 hi1 hi2 hi3
      simp [md, twoBusBenchmarkProgram, zStar, dotProduct, Fin.sum_univ_three]
      linarith
  have hobjVal : md.obj ⬝ᵥ zStar = 8 := by
    simp [md, twoBusBenchmarkProgram, zStar, dotProduct, Fin.sum_univ_three]
    norm_num
  let prices : NodalPrices (Fin 2) := (fun _ ↦ 2, fun _ ↦ 0)
  let μ : Fin 4 → ℝ := ![0, 0, 0, 8]
  have hμ0 : ∀ i : Fin 4, 0 ≤ μ i := by
    intro i; fin_cases i <;> norm_num [μ]
  have hstat : ∀ z : Fin 3 → ℝ, md.obj ⬝ᵥ z -
      (∑ k : Fin 2, prices.activePrice k * (md.net.nodalActiveFlow (md.flowLin z) k -
        ((∑ g : Fin 1 with md.net.genBus g = k, (md.genLin z).pGen g) -
          (∑ l : Fin 1 with md.net.loadBus l = k, (md.loadLin z).pLoad l)))) -
      (∑ k : Fin 2, prices.reactivePrice k * (md.net.nodalReactiveFlow (md.flowLin z) k -
        ((∑ g : Fin 1 with md.net.genBus g = k, (md.genLin z).qGen g) -
          (∑ l : Fin 1 with md.net.loadBus l = k, (md.loadLin z).qLoad l)))) +
      (∑ i : Fin 4, μ i * ((md.Aop *ᵥ z) i - md.bop i)) = -(md.bop ⬝ᵥ μ) := by
    intro z
    have hf := hflow_eval z
    have hp := hpart_eval z
    simp only [Fin.sum_univ_two, Fin.isValue, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2,
      hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2]
    simp only [md, twoBusBenchmarkProgram, prices, μ, NodalPrices.activePrice_apply,
      NodalPrices.reactivePrice_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hdualOpt : ∀ z : Fin 3 → ℝ, (∀ i : Fin 4, md.bop i ≤ (md.Aop *ᵥ z) i) →
      md.obj ⬝ᵥ z -
        (∑ k : Fin 2, prices.activePrice k * (md.net.nodalActiveFlow (md.flowLin z) k -
          ((∑ g : Fin 1 with md.net.genBus g = k, (md.genLin z).pGen g) -
            (∑ l : Fin 1 with md.net.loadBus l = k, (md.loadLin z).pLoad l)))) -
        (∑ k : Fin 2, prices.reactivePrice k * (md.net.nodalReactiveFlow (md.flowLin z) k -
          ((∑ g : Fin 1 with md.net.genBus g = k, (md.genLin z).qGen g) -
            (∑ l : Fin 1 with md.net.loadBus l = k, (md.loadLin z).qLoad l)))) ≤
        md.obj ⬝ᵥ zStar := by
    intro z hbz
    have h3 := hbz 3
    have hf := hflow_eval z
    have hp := hpart_eval z
    simp only [Fin.sum_univ_two, Fin.isValue, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2,
      hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2]
    simp only [md, twoBusBenchmarkProgram, prices, zStar, NodalPrices.activePrice_apply,
      NodalPrices.reactivePrice_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h3 ⊢
    linarith
  have hgap : md.obj ⬝ᵥ zStar = -(md.bop ⬝ᵥ μ) := by
    rw [hobjVal]
    simp [md, twoBusBenchmarkProgram, μ, dotProduct, Fin.sum_univ_four]
  have hcs : ∀ i : Fin 4, ((md.Aop *ᵥ zStar) i - md.bop i) * μ i = 0 := by
    intro i
    fin_cases i <;>
      simp [md, twoBusBenchmarkProgram, zStar, μ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact ⟨hwLin, hwNot, hsep, rfl, hzOpt, hobjVal, prices, μ, hμ0, hstat, hdualOpt, hgap, hcs, rfl⟩

end TwoBusBenchmarkWitness

end Papers.arxiv_2504_09008
