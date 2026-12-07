module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yajing Chen, Yanrong Li, Xiao-Lin Wang,
   Zhi-Sheng Ye, "Joint Bundle Design and Pricing for Extended Warranty Providers Servicing
   Multi-Tier Products", arXiv:2501.18203v2, https://arxiv.org/abs/2501.18203v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.BigM.Sos1McCormick
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Bundle Design and Pricing Model (`JDPEW`)

Formalizes the mathematical optimization model (`JDPEW`) from Section 3 and the linear preference
weight reformulation from Section 4 of Chen, Li, Wang, and Ye (`arXiv:2501.18203v2`):

- **Model parameters & standing assumptions**: `JDPEWParams` over finite index types `𝒩`
  (contracts), `ℳ` (product groups), `𝒲` (subsystems), and `ℒ` (discount ladders), with binary
  subsystem inclusion matrix `incl`, initial prices `initPrice`, attraction values `val`, outside
  preference weights `u0`, price sensitivities `beta`, group proportions `lam`, failure
  probabilities `failProb`, failure costs `failCost`, discount ladder `disc`, and advertising cost
  `theta`.
- **Aggregated contract quantities**: gross attraction `VHat`, base price `PHat`, expected warranty
  cost `CHat`, subsystem count `subsysCount`, upper margin benchmark `RHat`, bundle discount factor
  `discountFactor`, bundle price `bundlePrice`, and linear preference weight `prefWeight`.
- **Feasibility & objective**: basic attraction choice probability `choiceProb`, design feasibility
  `IsDesignFeasible` (Eqs. (4), (5), binary `(X, y)`), pricing feasibility `IsPricingFeasible`
  (Eqs. (6), (7), (8), binary `Z`, `P ≥ 0`), joint feasibility `IsJDPEWFeasible`, expected total
  profit `jdpewObj` (Eq. (3)), and exact algebraic rewritings matching Eqs. (12)–(14).
- **Non-vacuity witness**: a concrete multi-tier, multi-subsystem instance (`sampleParams`) with
  strictly positive preference weights, nontrivial discounts, and an explicitly verified feasible
  solution.

## Main declarations

- `JDPEWParams`, `JDPEWParams.HasValidDomain`, `JDPEWParams.HasTightConicDomain`.
- `VHat`, `PHat`, `CHat`, `subsysCount`, `RHat`, `discountFactor`, `discountSqSum`,
  `bundlePrice`, `prefWeight`.
- `choiceDenom`, `choiceProb`, `jdpewObj`, `jdpewObjZ`, `jdpewConst`, `jdpewLossObj`.
- `IsDesignFeasible`, `IsPricingFeasible`, `IsJDPEWFeasible`, `IsJDPEWOptimal`.
- `jdpewObj_eq_jdpewObjZ`, `jdpewObj_eq_const_sub_loss`, `isJDPEWOptimal_iff_min_loss`.
- `sampleParams`, `sampleParams_hasTightConicDomain`, `sampleParams_feasible_and_pos_profit`.

## Source correspondence

Corresponds to `IISE-Trans.tex` (`arXiv:2501.18203v2`):
- Section 3: Table 1 (`IISE-Trans.tex:244–288`), Eq. (1) (`IISE-Trans.tex:318–320`), Eq. (2)
  (`IISE-Trans.tex:327–330`), and problem `JDPEW` (Eqs. (3)–(9), `IISE-Trans.tex:348–357`).
- Section 4: linear preference weight Eq. (10) (`IISE-Trans.tex:381–383`), choice probability
  Eq. (11) (`IISE-Trans.tex:385–390`), and objective rewritings Eq. (12)
  (`IISE-Trans.tex:394–396`) and Eq. (13) (`IISE-Trans.tex:403–405`).

## Formalization notes

None in this module; see `## Formalization Notes` in `Papers/arxiv_2501_18203/README.md` for
discrepancies in the hardness proof and reformulation hypotheses.
-/

public section

namespace Papers.arxiv_2501_18203

open Optimization

section Parameters

/-- Parameters of the joint extended-warranty bundle design and pricing model (`JDPEW`) over
arbitrary index types for contracts `𝒩`, product groups `ℳ`, subsystems `𝒲`, and discount
ladders `ℒ`. -/
@[ext]
structure JDPEWParams (𝒩 ℳ 𝒲 ℒ : Type*) where
  /-- Binary indicator `𝕀_{ik} ∈ {0, 1}` stating whether contract `i` covers subsystem `k`. -/
  incl : 𝒩 → 𝒲 → ℝ
  /-- Proportion `λ_j` of group-`j` customers. -/
  lam : ℳ → ℝ
  /-- Attraction value `v_{kj}` of subsystem `k` for group-`j` customers. -/
  val : 𝒲 → ℳ → ℝ
  /-- Outside-option preference weight `u_{0j}` for group-`j` customers. -/
  u0 : ℳ → ℝ
  /-- Initial (undiscounted) EW price `P^0_{kj}` of subsystem `k` in group `j`. -/
  initPrice : 𝒲 → ℳ → ℝ
  /-- Price sensitivity `β_j > 0` of group-`j` customers. -/
  beta : ℳ → ℝ
  /-- Failure probability `F_{kj}` of subsystem `k` in group `j`. -/
  failProb : 𝒲 → ℳ → ℝ
  /-- Average replacement cost `c_{kj}` of subsystem `k` in group `j`. -/
  failCost : 𝒲 → ℳ → ℝ
  /-- Admissible discount level `d_h` of ladder `h`. -/
  disc : ℒ → ℝ
  /-- Marginal advertising cost `θ` of placing an EW contract on the menu. -/
  theta : ℝ

/-- Gross attraction value `V̂_{ij} = ∑_{k ∈ 𝒲} 𝕀_{ik} v_{kj}` of contract `i` for group `j`. -/
def VHat {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (i : 𝒩) (j : ℳ) : ℝ :=
  ∑ k : 𝒲, M.incl i k * M.val k j

/-- Definitional unfolding of `VHat`. -/
lemma VHat_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (i : 𝒩) (j : ℳ) :
    VHat M i j = ∑ k : 𝒲, M.incl i k * M.val k j := by rfl

/-- Undiscounted base price `P̂_{ij} = ∑_{k ∈ 𝒲} 𝕀_{ik} P^0_{kj}` of contract `i` in group `j`. -/
def PHat {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (i : 𝒩) (j : ℳ) : ℝ :=
  ∑ k : 𝒲, M.incl i k * M.initPrice k j

/-- Definitional unfolding of `PHat`. -/
lemma PHat_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (i : 𝒩) (j : ℳ) :
    PHat M i j = ∑ k : 𝒲, M.incl i k * M.initPrice k j := by rfl

/-- Expected warranty servicing cost `Ĉ_{ij} = ∑_{k ∈ 𝒲} 𝕀_{ik} F_{kj} c_{kj}`. -/
def CHat {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (i : 𝒩) (j : ℳ) : ℝ :=
  ∑ k : 𝒲, M.incl i k * M.failProb k j * M.failCost k j

/-- Definitional unfolding of `CHat`. -/
lemma CHat_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (i : 𝒩) (j : ℳ) :
    CHat M i j = ∑ k : 𝒲, M.incl i k * M.failProb k j * M.failCost k j := by rfl

/-- Number of subsystems `∑_{k ∈ 𝒲} 𝕀_{ik}` included in contract `i`. -/
def subsysCount {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (i : 𝒩) : ℝ :=
  ∑ k : 𝒲, M.incl i k

/-- Definitional unfolding of `subsysCount`. -/
lemma subsysCount_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (i : 𝒩) :
    subsysCount M i = ∑ k : 𝒲, M.incl i k := by rfl

/-- Upper margin constant `R̂_j = max_{i ∈ 𝒩} {P̂_{ij} - Ĉ_{ij}}` for group `j`. -/
noncomputable def RHat {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Nonempty 𝒩] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (j : ℳ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : 𝒩 ↦ PHat M i j - CHat M i j)

/-- Definitional unfolding of `RHat`. -/
lemma RHat_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Nonempty 𝒩] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (j : ℳ) :
    RHat M j = Finset.univ.sup' Finset.univ_nonempty
      (fun i : 𝒩 ↦ PHat M i j - CHat M i j) := by rfl

/-- For every contract `i`, `P̂_{ij} - Ĉ_{ij} ≤ R̂_j`. -/
theorem sub_le_RHat {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Nonempty 𝒩] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (i : 𝒩) (j : ℳ) :
    PHat M i j - CHat M i j ≤ RHat M j :=
  Finset.le_sup' (fun i' : 𝒩 ↦ PHat M i' j - CHat M i' j) (Finset.mem_univ i)

/-- Effective discount multiplier `∑_{h ∈ ℒ} z_{ih} d_h` assigned to contract `i`. -/
def discountFactor {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (Z : 𝒩 → ℒ → ℝ) (i : 𝒩) : ℝ :=
  ∑ h : ℒ, Z i h * M.disc h

/-- Definitional unfolding of `discountFactor`. -/
lemma discountFactor_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (Z : 𝒩 → ℒ → ℝ) (i : 𝒩) :
    discountFactor M Z i = ∑ h : ℒ, Z i h * M.disc h := by rfl

/-- Effective squared discount sum `∑_{h ∈ ℒ} z_{ih} d_h^2` for contract `i`. -/
def discountSqSum {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (Z : 𝒩 → ℒ → ℝ) (i : 𝒩) : ℝ :=
  ∑ h : ℒ, Z i h * (M.disc h) ^ 2

/-- Definitional unfolding of `discountSqSum`. -/
lemma discountSqSum_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (Z : 𝒩 → ℒ → ℝ) (i : 𝒩) :
    discountSqSum M Z i = ∑ h : ℒ, Z i h * (M.disc h) ^ 2 := by rfl

/-- When `Z i` is SOS1 (`IsSos1 (Z i)`), the square of `discountFactor` equals `discountSqSum`. -/
theorem discountFactor_sq_eq_discountSqSum {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {Z : 𝒩 → ℒ → ℝ} {i : 𝒩} (hZ : IsSos1 (Z i)) :
    (discountFactor M Z i) ^ 2 = discountSqSum M Z i := by
  obtain ⟨h₀, hh₀, _⟩ := hZ.existsUnique_eq_one
  rw [discountFactor_def, discountSqSum_def, hZ.sum_mul_eq hh₀ M.disc,
    hZ.sum_mul_eq hh₀ (fun h ↦ (M.disc h) ^ 2)]

/-- Bundle selling price `p_{ij}(Z) = P̂_{ij} (∑_{h ∈ ℒ} z_{ih} d_h)` from Eq. (1) / Eq. (8). -/
def bundlePrice {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (Z : 𝒩 → ℒ → ℝ) (i : 𝒩) (j : ℳ) : ℝ :=
  PHat M i j * discountFactor M Z i

/-- Definitional unfolding of `bundlePrice`. -/
lemma bundlePrice_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (Z : 𝒩 → ℒ → ℝ) (i : 𝒩) (j : ℳ) :
    bundlePrice M Z i j = PHat M i j * discountFactor M Z i := by rfl

/-- Linear preference weight `u_{ij}(p_{ij}) = V̂_{ij} - β_j p_{ij}` from Eq. (10). -/
def prefWeight {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (p : ℝ) (i : 𝒩) (j : ℳ) : ℝ :=
  VHat M i j - M.beta j * p

/-- Definitional unfolding of `prefWeight`. -/
lemma prefWeight_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (p : ℝ) (i : 𝒩) (j : ℳ) :
    prefWeight M p i j = VHat M i j - M.beta j * p := by rfl

/-- Attraction denominator `u_{0j} + ∑_{i' ∈ 𝒩} u_{i'j}(p_{i'j}) x_{i'j}` for group `j`. -/
def choiceDenom {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (P X : 𝒩 → ℳ → ℝ) (j : ℳ) : ℝ :=
  M.u0 j + ∑ i' : 𝒩, prefWeight M (P i' j) i' j * X i' j

/-- Definitional unfolding of `choiceDenom`. -/
lemma choiceDenom_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (P X : 𝒩 → ℳ → ℝ) (j : ℳ) :
    choiceDenom M P X j = M.u0 j + ∑ i' : 𝒩, prefWeight M (P i' j) i' j * X i' j := by rfl

/-- Basic attraction choice probability `q_{ij}(p_j, x_j)` from Eq. (2) / Eq. (11). -/
noncomputable def choiceProb {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (P X : 𝒩 → ℳ → ℝ) (i : 𝒩) (j : ℳ) : ℝ :=
  prefWeight M (P i j) i j / choiceDenom M P X j * X i j

/-- Definitional unfolding of `choiceProb`. -/
lemma choiceProb_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (P X : 𝒩 → ℳ → ℝ) (i : 𝒩) (j : ℳ) :
    choiceProb M P X i j = prefWeight M (P i j) i j / choiceDenom M P X j * X i j := by rfl

/-- Expected total profit objective `g(X, y, P, Z)` of problem `JDPEW` from Eq. (3). -/
noncomputable def jdpewObj {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (P : 𝒩 → ℳ → ℝ) : ℝ :=
  ∑ j : ℳ, M.lam j * ∑ i : 𝒩, choiceProb M P X i j * (P i j - CHat M i j) -
    ∑ i : 𝒩, M.theta * y i

/-- Definitional unfolding of `jdpewObj`. -/
lemma jdpewObj_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (P : 𝒩 → ℳ → ℝ) :
    jdpewObj M X y P =
      ∑ j : ℳ, M.lam j * ∑ i : 𝒩, choiceProb M P X i j * (P i j - CHat M i j) -
        ∑ i : 𝒩, M.theta * y i := by rfl

/-- Substituted objective Eq. (12) expressed directly in terms of `(X, y, Z)`. -/
noncomputable def jdpewObjZ {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ) : ℝ :=
  ∑ j : ℳ, M.lam j *
      ((∑ i : 𝒩,
        (VHat M i j - M.beta j * PHat M i j * discountFactor M Z i) *
          (PHat M i j * discountFactor M Z i - CHat M i j) * X i j) /
      (M.u0 j + ∑ i' : 𝒩,
        (VHat M i' j - M.beta j * PHat M i' j * discountFactor M Z i') * X i' j)) -
    ∑ i : 𝒩, M.theta * y i

/-- Definitional unfolding of `jdpewObjZ`. -/
lemma jdpewObjZ_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ) :
    jdpewObjZ M X y Z =
      ∑ j : ℳ, M.lam j *
          ((∑ i : 𝒩,
            (VHat M i j - M.beta j * PHat M i j * discountFactor M Z i) *
              (PHat M i j * discountFactor M Z i - CHat M i j) * X i j) /
          (M.u0 j + ∑ i' : 𝒩,
            (VHat M i' j - M.beta j * PHat M i' j * discountFactor M Z i') * X i' j)) -
        ∑ i : 𝒩, M.theta * y i := by rfl

/-- Constant revenue upper benchmark `∑_{j ∈ ℳ} λ_j R̂_j` in Eq. (13). -/
noncomputable def jdpewConst {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) : ℝ :=
  ∑ j : ℳ, M.lam j * RHat M j

/-- Definitional unfolding of `jdpewConst`. -/
lemma jdpewConst_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) :
    jdpewConst M = ∑ j : ℳ, M.lam j * RHat M j := by rfl

/-- Minimization loss objective Eq. (14) obtained by subtracting `jdpewObjZ` from `jdpewConst`. -/
noncomputable def jdpewLossObj {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ) : ℝ :=
  ∑ j : ℳ, M.lam j *
      ((M.u0 j * RHat M j + ∑ i : 𝒩,
        (VHat M i j - M.beta j * PHat M i j * discountFactor M Z i) *
          (RHat M j - PHat M i j * discountFactor M Z i + CHat M i j) * X i j) /
      (M.u0 j + ∑ i' : 𝒩,
        (VHat M i' j - M.beta j * PHat M i' j * discountFactor M Z i') * X i' j)) +
    ∑ i : 𝒩, M.theta * y i

/-- Definitional unfolding of `jdpewLossObj`. -/
lemma jdpewLossObj_def {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ) :
    jdpewLossObj M X y Z =
      ∑ j : ℳ, M.lam j *
          ((M.u0 j * RHat M j + ∑ i : 𝒩,
            (VHat M i j - M.beta j * PHat M i j * discountFactor M Z i) *
              (RHat M j - PHat M i j * discountFactor M Z i + CHat M i j) * X i j) /
          (M.u0 j + ∑ i' : 𝒩,
            (VHat M i' j - M.beta j * PHat M i' j * discountFactor M Z i') * X i' j)) +
        ∑ i : 𝒩, M.theta * y i := by rfl

end Parameters

section Feasibility

/-- Standing domain hypotheses for `JDPEW`: binary inclusion indicators, nonnegative customer
proportions, positive outside weights and price sensitivities, nonnegative subsystem valuations,
prices, failure probabilities, failure costs, and discount factors in `[0, 1]`, and nonnegative
preference weights at every admissible discount level. -/
structure JDPEWParams.HasValidDomain {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype ℳ] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) : Prop where
  /-- Inclusion indicators are binary: `𝕀_{ik} ∈ {0, 1}`. -/
  incl_binary : ∀ i k, IsBinary (M.incl i k)
  /-- Customer group proportions are nonnegative (`λ_j ≥ 0`). -/
  lam_nonneg : ∀ j, 0 ≤ M.lam j
  /-- Customer group proportions sum to `1`. -/
  lam_sum_eq_one : ∑ j : ℳ, M.lam j = 1
  /-- Subsystem attraction values are nonnegative (`v_{kj} ≥ 0`). -/
  val_nonneg : ∀ k j, 0 ≤ M.val k j
  /-- Outside-option preference weights are strictly positive (`u_{0j} > 0`). -/
  u0_pos : ∀ j, 0 < M.u0 j
  /-- Initial subsystem prices are nonnegative (`P^0_{kj} ≥ 0`). -/
  initPrice_nonneg : ∀ k j, 0 ≤ M.initPrice k j
  /-- Price sensitivities are strictly positive (`β_j > 0`). -/
  beta_pos : ∀ j, 0 < M.beta j
  /-- Failure probabilities lie in `[0, 1]`. -/
  failProb_mem_Icc : ∀ k j, 0 ≤ M.failProb k j ∧ M.failProb k j ≤ 1
  /-- Failure replacement costs are nonnegative (`c_{kj} ≥ 0`). -/
  failCost_nonneg : ∀ k j, 0 ≤ M.failCost k j
  /-- Admissible discount multipliers lie in `[0, 1]`. -/
  disc_mem_Icc : ∀ h, 0 ≤ M.disc h ∧ M.disc h ≤ 1
  /-- Attraction weights remain nonnegative at every admissible discount level `d_h`. -/
  prefWeight_nonneg : ∀ i j h, 0 ≤ VHat M i j - M.beta j * (PHat M i j * M.disc h)

/-- Additional positivity hypothesis ensuring the rotated-cone relaxation `w_j t_j ≥ 1` is tight
at optimality in `JDPEW-MISOCP`: every group has strictly positive weight `λ_j > 0` and
strictly positive upper margin benchmark `R̂_j > 0` (so `λ_j u_{0j} R̂_j > 0` and every loss term in
`jdpewLossObj` is nonnegative). -/
structure JDPEWParams.HasTightConicDomain {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) : Prop extends M.HasValidDomain where
  /-- Every customer group has strictly positive share `λ_j > 0`. -/
  lam_pos : ∀ j, 0 < M.lam j
  /-- Every customer group has strictly positive maximum base margin `R̂_j > 0`. -/
  RHat_pos : ∀ j, 0 < RHat M j

/-- Design-block feasibility for `(X, y)`: Eqs. (4), (5), and binary conditions in Eq. (9). -/
def IsDesignFeasible {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) : Prop :=
  (∀ i j, X i j ≤ y i) ∧
  (∀ k j, 1 ≤ ∑ i : 𝒩, M.incl i k * X i j) ∧
  (∀ i, IsBinary (y i)) ∧
  (∀ i j, IsBinary (X i j))

/-- Definitional unfolding of `IsDesignFeasible`. -/
lemma isDesignFeasible_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) :
    IsDesignFeasible M X y =
      ((∀ i j, X i j ≤ y i) ∧
      (∀ k j, 1 ≤ ∑ i : 𝒩, M.incl i k * X i j) ∧
      (∀ i, IsBinary (y i)) ∧
      (∀ i j, IsBinary (X i j))) := by rfl

/-- Equivalence characterization of `IsDesignFeasible`. -/
@[simp]
lemma isDesignFeasible_iff {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} :
    IsDesignFeasible M X y ↔
      (∀ i j, X i j ≤ y i) ∧
      (∀ k j, 1 ≤ ∑ i : 𝒩, M.incl i k * X i j) ∧
      (∀ i, IsBinary (y i)) ∧
      (∀ i j, IsBinary (X i j)) := Iff.rfl

/-- Pricing-block feasibility for `(Z, P)`: Eqs. (6), (7), (8), binary `Z`, and `P ≥ 0`. -/
def IsPricingFeasible {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) : Prop :=
  (∀ i, IsSos1 (Z i)) ∧
  (∀ i i', (discountFactor M Z i - discountFactor M Z i') *
      (subsysCount M i - subsysCount M i') ≤ 0) ∧
  (∀ i j, P i j = bundlePrice M Z i j) ∧
  (∀ i j, 0 ≤ P i j)

/-- Definitional unfolding of `IsPricingFeasible`. -/
lemma isPricingFeasible_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) :
    IsPricingFeasible M Z P =
      ((∀ i, IsSos1 (Z i)) ∧
      (∀ i i', (discountFactor M Z i - discountFactor M Z i') *
          (subsysCount M i - subsysCount M i') ≤ 0) ∧
      (∀ i j, P i j = bundlePrice M Z i j) ∧
      (∀ i j, 0 ≤ P i j)) := by rfl

/-- Equivalence characterization of `IsPricingFeasible`. -/
@[simp]
lemma isPricingFeasible_iff {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} :
    IsPricingFeasible M Z P ↔
      (∀ i, IsSos1 (Z i)) ∧
      (∀ i i', (discountFactor M Z i - discountFactor M Z i') *
          (subsysCount M i - subsysCount M i') ≤ 0) ∧
      (∀ i j, P i j = bundlePrice M Z i j) ∧
      (∀ i j, 0 ≤ P i j) := Iff.rfl

/-- Joint feasibility for `(X, y, Z, P)` in problem `JDPEW` (Eqs. (4)–(9)). -/
def IsJDPEWFeasible {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ)
    (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) : Prop :=
  IsDesignFeasible M X y ∧ IsPricingFeasible M Z P

/-- Definitional unfolding of `IsJDPEWFeasible`. -/
lemma isJDPEWFeasible_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ)
    (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) :
    IsJDPEWFeasible M X y Z P = (IsDesignFeasible M X y ∧ IsPricingFeasible M Z P) := by rfl

/-- Equivalence characterization of `IsJDPEWFeasible`. -/
@[simp]
lemma isJDPEWFeasible_iff {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ}
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} :
    IsJDPEWFeasible M X y Z P ↔ IsDesignFeasible M X y ∧ IsPricingFeasible M Z P := Iff.rfl

/-- Global optimality of `(X*, y*, Z*, P*)` for problem `JDPEW`. -/
def IsJDPEWOptimal {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ)
    (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) : Prop :=
  IsJDPEWFeasible M X y Z P ∧
  ∀ X' y' Z' P', IsJDPEWFeasible M X' y' Z' P' → jdpewObj M X' y' P' ≤ jdpewObj M X y P

/-- Definitional unfolding of `IsJDPEWOptimal`. -/
lemma isJDPEWOptimal_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ)
    (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) :
    IsJDPEWOptimal M X y Z P =
      (IsJDPEWFeasible M X y Z P ∧ ∀ X' y' Z' P', IsJDPEWFeasible M X' y' Z' P' →
        jdpewObj M X' y' P' ≤ jdpewObj M X y P) := by rfl

/-- Equivalence characterization of `IsJDPEWOptimal`. -/
@[simp]
lemma isJDPEWOptimal_iff {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ}
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} :
    IsJDPEWOptimal M X y Z P ↔
      IsJDPEWFeasible M X y Z P ∧
      ∀ X' y' Z' P', IsJDPEWFeasible M X' y' Z' P' → jdpewObj M X' y' P' ≤ jdpewObj M X y P :=
  Iff.rfl

end Feasibility

section AlgebraicEquivalences

/-- Under `HasValidDomain`, `VHat M i j ≥ 0`. -/
theorem VHat_nonneg {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype ℳ] [Fintype 𝒲]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain) (i : 𝒩) (j : ℳ) :
    0 ≤ VHat M i j := by
  rw [VHat_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hM.incl_binary i k).nonneg (hM.val_nonneg k j)

/-- Under `HasValidDomain`, `PHat M i j ≥ 0`. -/
theorem PHat_nonneg {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype ℳ] [Fintype 𝒲]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain) (i : 𝒩) (j : ℳ) :
    0 ≤ PHat M i j := by
  rw [PHat_def]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hM.incl_binary i k).nonneg (hM.initPrice_nonneg k j)

/-- Under `HasValidDomain`, `CHat M i j ≥ 0`. -/
theorem CHat_nonneg {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype ℳ] [Fintype 𝒲]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain) (i : 𝒩) (j : ℳ) :
    0 ≤ CHat M i j := by
  rw [CHat_def]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (hM.incl_binary i k).nonneg (hM.failProb_mem_Icc k j).1)
      (hM.failCost_nonneg k j)

/-- Under `HasValidDomain` and `IsSos1 (Z i)`, `discountFactor M Z i ∈ [0, 1]`. -/
theorem discountFactor_mem_Icc {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain)
    {Z : 𝒩 → ℒ → ℝ} {i : 𝒩} (hZ : IsSos1 (Z i)) :
    0 ≤ discountFactor M Z i ∧ discountFactor M Z i ≤ 1 := by
  obtain ⟨h₀, hh₀, _⟩ := hZ.existsUnique_eq_one
  rw [discountFactor_def, hZ.sum_mul_eq hh₀ M.disc]
  exact hM.disc_mem_Icc h₀

/-- Under `HasValidDomain` and `IsSos1 (Z i)`, `bundlePrice M Z i j ≥ 0`. -/
theorem bundlePrice_nonneg {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain)
    {Z : 𝒩 → ℒ → ℝ} {i : 𝒩} (hZ : IsSos1 (Z i)) (j : ℳ) :
    0 ≤ bundlePrice M Z i j :=
  mul_nonneg (PHat_nonneg hM i j) (discountFactor_mem_Icc hM hZ).1

/-- Under `HasValidDomain` and `IsSos1 (Z i)`, the linear preference weight at `bundlePrice` is
nonnegative and bounded above by `VHat M i j`. -/
theorem prefWeight_bundlePrice_bounds {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain)
    {Z : 𝒩 → ℒ → ℝ} {i : 𝒩} (hZ : IsSos1 (Z i)) (j : ℳ) :
    0 ≤ prefWeight M (bundlePrice M Z i j) i j ∧
      prefWeight M (bundlePrice M Z i j) i j ≤ VHat M i j := by
  obtain ⟨h₀, hh₀, _⟩ := hZ.existsUnique_eq_one
  rw [prefWeight_def, bundlePrice_def, discountFactor_def, hZ.sum_mul_eq hh₀ M.disc]
  refine ⟨hM.prefWeight_nonneg i j h₀, ?_⟩
  have hsub : 0 ≤ M.beta j * (PHat M i j * M.disc h₀) :=
    mul_nonneg (hM.beta_pos j).le (mul_nonneg (PHat_nonneg hM i j) (hM.disc_mem_Icc h₀).1)
  linarith

/-- Under `HasValidDomain` and feasible `(X, Z, P)`, the choice denominator `w_j` satisfies
`u_{0j} ≤ choiceDenom M P X j ≤ u_{0j} + ∑_{i ∈ 𝒩} V̂_{ij}`. -/
theorem choiceDenom_bounds {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain)
    {X : 𝒩 → ℳ → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ}
    (hX : ∀ i j, IsBinary (X i j)) (hZ : ∀ i, IsSos1 (Z i))
    (hP : ∀ i j, P i j = bundlePrice M Z i j) (j : ℳ) :
    M.u0 j ≤ choiceDenom M P X j ∧
      choiceDenom M P X j ≤ M.u0 j + ∑ i : 𝒩, VHat M i j := by
  rw [choiceDenom_def]
  constructor
  · have hsum : 0 ≤ ∑ i' : 𝒩, prefWeight M (P i' j) i' j * X i' j := by
      refine Finset.sum_nonneg fun i' _ ↦ ?_
      rw [hP i' j]
      exact mul_nonneg (prefWeight_bundlePrice_bounds hM (hZ i') j).1 (hX i' j).nonneg
    linarith
  · have hsum : ∑ i' : 𝒩, prefWeight M (P i' j) i' j * X i' j ≤ ∑ i' : 𝒩, VHat M i' j := by
      refine Finset.sum_le_sum fun i' _ ↦ ?_
      rw [hP i' j]
      have hb := prefWeight_bundlePrice_bounds hM (hZ i') j
      have hX1 := (hX i' j).le_one
      calc prefWeight M (bundlePrice M Z i' j) i' j * X i' j
          ≤ prefWeight M (bundlePrice M Z i' j) i' j * 1 :=
            mul_le_mul_of_nonneg_left hX1 hb.1
        _ = prefWeight M (bundlePrice M Z i' j) i' j := mul_one _
        _ ≤ VHat M i' j := hb.2
    linarith

/-- Under `HasValidDomain` and feasible `(X, Z, P)`, `choiceDenom M P X j > 0`. -/
theorem choiceDenom_pos {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain)
    {X : 𝒩 → ℳ → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ}
    (hX : ∀ i j, IsBinary (X i j)) (hZ : ∀ i, IsSos1 (Z i))
    (hP : ∀ i j, P i j = bundlePrice M Z i j) (j : ℳ) :
    0 < choiceDenom M P X j :=
  lt_of_lt_of_le (hM.u0_pos j) (choiceDenom_bounds hM hX hZ hP j).1

/-- Substituting Eq. (8) into the `JDPEW` objective Eq. (3) yields Eq. (12). -/
theorem jdpewObj_eq_jdpewObjZ {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ)
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ}
    (hP : ∀ i j, P i j = bundlePrice M Z i j) :
    jdpewObj M X y P = jdpewObjZ M X y Z := by
  rw [jdpewObj_def, jdpewObjZ_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  simp only [choiceProb_def, choiceDenom_def, prefWeight_def, hP, bundlePrice_def]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hden :
      M.u0 j + ∑ i' : 𝒩, (VHat M i' j - M.beta j * (PHat M i' j * discountFactor M Z i')) *
        X i' j =
      M.u0 j + ∑ i' : 𝒩, (VHat M i' j - M.beta j * PHat M i' j * discountFactor M Z i') *
        X i' j := by
    congr 1
    exact Finset.sum_congr rfl fun i' _ ↦ by ring
  rw [hden]
  ring

/-- Algebraic identity Eq. (13): whenever the attraction denominator is nonzero for all `j ∈ ℳ`,
`jdpewObjZ M X y Z = jdpewConst M - jdpewLossObj M X y Z`. -/
theorem jdpewObjZ_eq_const_sub_loss {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ)
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ}
    (hdenom : ∀ j : ℳ,
      M.u0 j + ∑ i' : 𝒩,
        (VHat M i' j - M.beta j * PHat M i' j * discountFactor M Z i') * X i' j ≠ 0) :
    jdpewObjZ M X y Z = jdpewConst M - jdpewLossObj M X y Z := by
  rw [jdpewObjZ_def, jdpewConst_def, jdpewLossObj_def]
  suffices h :
      ∑ j : ℳ, M.lam j *
          ((∑ i : 𝒩,
            (VHat M i j - M.beta j * PHat M i j * discountFactor M Z i) *
              (PHat M i j * discountFactor M Z i - CHat M i j) * X i j) /
          (M.u0 j + ∑ i' : 𝒩,
            (VHat M i' j - M.beta j * PHat M i' j * discountFactor M Z i') * X i' j)) =
      ∑ j : ℳ, M.lam j * RHat M j -
      ∑ j : ℳ, M.lam j *
          ((M.u0 j * RHat M j + ∑ i : 𝒩,
            (VHat M i j - M.beta j * PHat M i j * discountFactor M Z i) *
              (RHat M j - PHat M i j * discountFactor M Z i + CHat M i j) * X i j) /
          (M.u0 j + ∑ i' : 𝒩,
            (VHat M i' j - M.beta j * PHat M i' j * discountFactor M Z i') * X i' j)) by
    linarith
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set w := M.u0 j + ∑ i' : 𝒩,
    (VHat M i' j - M.beta j * PHat M i' j * discountFactor M Z i') * X i' j
  have hw : w ≠ 0 := hdenom j
  have hnum :
      M.u0 j * RHat M j +
        ∑ i : 𝒩,
          (VHat M i j - M.beta j * PHat M i j * discountFactor M Z i) *
            (RHat M j - PHat M i j * discountFactor M Z i + CHat M i j) * X i j =
      w * RHat M j -
        ∑ i : 𝒩,
          (VHat M i j - M.beta j * PHat M i j * discountFactor M Z i) *
            (PHat M i j * discountFactor M Z i - CHat M i j) * X i j := by
    have hsplit :
        ∑ i : 𝒩,
          (VHat M i j - M.beta j * PHat M i j * discountFactor M Z i) *
            (RHat M j - PHat M i j * discountFactor M Z i + CHat M i j) * X i j =
        (∑ i : 𝒩,
          (VHat M i j - M.beta j * PHat M i j * discountFactor M Z i) * X i j) * RHat M j -
        ∑ i : 𝒩,
          (VHat M i j - M.beta j * PHat M i j * discountFactor M Z i) *
            (PHat M i j * discountFactor M Z i - CHat M i j) * X i j := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsplit]
    dsimp only [w]
    ring
  rw [hnum]
  field_simp [hw]
  ring

/-- Combined rewriting of `jdpewObj` in terms of `jdpewConst - jdpewLossObj` for any feasible
solution under `HasValidDomain`. -/
theorem jdpewObj_eq_const_sub_loss {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain)
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ}
    (hfeas : IsJDPEWFeasible M X y Z P) :
    jdpewObj M X y P = jdpewConst M - jdpewLossObj M X y Z := by
  rw [jdpewObj_eq_jdpewObjZ M hfeas.2.2.2.1]
  refine jdpewObjZ_eq_const_sub_loss M fun j ↦ ?_
  have hpos := choiceDenom_pos hM hfeas.1.2.2.2 hfeas.2.1 hfeas.2.2.2.1 j
  rw [choiceDenom_def] at hpos
  simp only [prefWeight_def, hfeas.2.2.2.1, bundlePrice_def] at hpos
  have heq :
      M.u0 j + ∑ i' : 𝒩,
        (VHat M i' j - M.beta j * PHat M i' j * discountFactor M Z i') * X i' j =
      M.u0 j + ∑ i' : 𝒩,
        (VHat M i' j - M.beta j * (PHat M i' j * discountFactor M Z i')) * X i' j := by
    congr 1
    refine Finset.sum_congr rfl fun i' _ ↦ by ring
  rw [heq]
  exact hpos.ne'

/-- Maximizing `jdpewObj` over feasible solutions is equivalent to minimizing `jdpewLossObj`. -/
theorem isJDPEWOptimal_iff_min_loss {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain)
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} :
    IsJDPEWOptimal M X y Z P ↔
      IsJDPEWFeasible M X y Z P ∧
      ∀ X' y' Z' P', IsJDPEWFeasible M X' y' Z' P' →
        jdpewLossObj M X y Z ≤ jdpewLossObj M X' y' Z' := by
  rw [isJDPEWOptimal_iff]
  constructor
  · rintro ⟨hfeas, hopt⟩
    refine ⟨hfeas, fun X' y' Z' P' hfeas' ↦ ?_⟩
    have hle := hopt X' y' Z' P' hfeas'
    rw [jdpewObj_eq_const_sub_loss hM hfeas', jdpewObj_eq_const_sub_loss hM hfeas] at hle
    linarith
  · rintro ⟨hfeas, hmin⟩
    refine ⟨hfeas, fun X' y' Z' P' hfeas' ↦ ?_⟩
    have hle := hmin X' y' Z' P' hfeas'
    rw [jdpewObj_eq_const_sub_loss hM hfeas', jdpewObj_eq_const_sub_loss hM hfeas]
    linarith

end AlgebraicEquivalences

section NonVacuityWitness

/-- Concrete non-degenerate multi-tier (`m = 2`), multi-subsystem (`w = 2`, `n = 3` nonempty
bundles `{0}`, `{1}`, `{0, 1}`), two-tier discount (`d = (1, 0.9)`) instance of `JDPEW`. -/
noncomputable def sampleParams : JDPEWParams (Fin 3) (Fin 2) (Fin 2) (Fin 2) where
  incl := fun i k ↦
    match i.1, k.1 with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 1
    | _, _ => 1
  lam := fun _ ↦ 1 / 2
  val := fun _ j ↦ if j.1 = 0 then 20 else 30
  u0 := fun j ↦ if j.1 = 0 then 100 else 50
  initPrice := fun _ j ↦ if j.1 = 0 then 100 else 200
  beta := fun j ↦ if j.1 = 0 then 1 / 20 else 1 / 50
  failProb := fun _ _ ↦ 1 / 10
  failCost := fun _ j ↦ if j.1 = 0 then 200 else 400
  disc := fun h ↦ if h.1 = 0 then 1 else 9 / 10
  theta := 5

/-- Definitional unfolding of `sampleParams`. -/
lemma sampleParams_def :
    sampleParams =
      { incl := fun i k ↦
          match i.1, k.1 with
          | 0, 0 => 1
          | 0, 1 => 0
          | 1, 0 => 0
          | 1, 1 => 1
          | _, _ => 1
        lam := fun _ ↦ 1 / 2
        val := fun _ j ↦ if j.1 = 0 then 20 else 30
        u0 := fun j ↦ if j.1 = 0 then 100 else 50
        initPrice := fun _ j ↦ if j.1 = 0 then 100 else 200
        beta := fun j ↦ if j.1 = 0 then 1 / 20 else 1 / 50
        failProb := fun _ _ ↦ 1 / 10
        failCost := fun _ j ↦ if j.1 = 0 then 200 else 400
        disc := fun h ↦ if h.1 = 0 then 1 else 9 / 10
        theta := 5 } := by rfl

/-- Concrete feasible recommendation matrix for `sampleParams`: offer the full bundle (`i = 2`)
to both customer groups. -/
def sampleX : Fin 3 → Fin 2 → ℝ := fun i _ ↦ if i.1 = 2 then 1 else 0

/-- Definitional unfolding of `sampleX`. -/
lemma sampleX_def : sampleX = fun i _ ↦ if i.1 = 2 then (1 : ℝ) else 0 := by rfl

/-- Concrete feasible advertising vector for `sampleParams`: advertise the full bundle (`i = 2`). -/
def sampleY : Fin 3 → ℝ := fun i ↦ if i.1 = 2 then 1 else 0

/-- Definitional unfolding of `sampleY`. -/
lemma sampleY_def : sampleY = fun i ↦ if i.1 = 2 then (1 : ℝ) else 0 := by rfl

/-- Concrete feasible discount matrix for `sampleParams`: single-subsystem bundles take ladder 0
(`d_0 = 1`), full bundle takes ladder 1 (`d_1 = 9/10`). -/
def sampleZ : Fin 3 → Fin 2 → ℝ := fun i h ↦
  if i.1 = 2 then (if h.1 = 1 then 1 else 0) else (if h.1 = 0 then 1 else 0)

/-- Definitional unfolding of `sampleZ`. -/
lemma sampleZ_def :
    sampleZ = fun i h ↦
      if i.1 = 2 then (if h.1 = 1 then (1 : ℝ) else 0) else (if h.1 = 0 then 1 else 0) := by
  rfl

/-- Concrete bundle price matrix induced by `sampleZ`. -/
noncomputable def sampleP : Fin 3 → Fin 2 → ℝ := bundlePrice sampleParams sampleZ

/-- Definitional unfolding of `sampleP`. -/
lemma sampleP_def : sampleP = bundlePrice sampleParams sampleZ := by rfl

/-- `sampleParams` satisfies all standing and tight-conic domain hypotheses
(`HasTightConicDomain`). -/
theorem sampleParams_hasTightConicDomain : sampleParams.HasTightConicDomain := by
  have hvalid : sampleParams.HasValidDomain :=
    { incl_binary := fun i k ↦ by
        fin_cases i <;> fin_cases k <;> simp [sampleParams, isBinary_iff]
      lam_nonneg := fun j ↦ by fin_cases j <;> norm_num [sampleParams]
      lam_sum_eq_one := by norm_num [sampleParams, Fin.sum_univ_two]
      val_nonneg := fun k j ↦ by fin_cases k <;> fin_cases j <;> norm_num [sampleParams]
      u0_pos := fun j ↦ by fin_cases j <;> norm_num [sampleParams]
      initPrice_nonneg := fun k j ↦ by fin_cases k <;> fin_cases j <;> norm_num [sampleParams]
      beta_pos := fun j ↦ by fin_cases j <;> norm_num [sampleParams]
      failProb_mem_Icc := fun k j ↦ by fin_cases k <;> fin_cases j <;> norm_num [sampleParams]
      failCost_nonneg := fun k j ↦ by fin_cases k <;> fin_cases j <;> norm_num [sampleParams]
      disc_mem_Icc := fun h ↦ by fin_cases h <;> norm_num [sampleParams]
      prefWeight_nonneg := fun i j h ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases h <;>
          norm_num [VHat_def, PHat_def, sampleParams, Fin.sum_univ_two] }
  refine ⟨hvalid, fun j ↦ by fin_cases j <;> norm_num [sampleParams], fun j ↦ ?_⟩
  fin_cases j
  · have h0 := sub_le_RHat sampleParams 0 0
    have hval : PHat sampleParams 0 0 - CHat sampleParams 0 0 = 80 := by
      norm_num [PHat_def, CHat_def, sampleParams, Fin.sum_univ_two]
    change 0 < RHat sampleParams 0
    linarith
  · have h0 := sub_le_RHat sampleParams 0 1
    have hval : PHat sampleParams 0 1 - CHat sampleParams 0 1 = 160 := by
      norm_num [PHat_def, CHat_def, sampleParams, Fin.sum_univ_two]
    change 0 < RHat sampleParams 1
    linarith

/-- `(sampleX, sampleY, sampleZ, sampleP)` is jointly feasible for `sampleParams` with strictly
positive expected total profit. -/
theorem sampleParams_feasible_and_pos_profit :
    IsJDPEWFeasible sampleParams sampleX sampleY sampleZ sampleP ∧
      0 < jdpewObj sampleParams sampleX sampleY sampleP := by
  have hfeas : IsJDPEWFeasible sampleParams sampleX sampleY sampleZ sampleP := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [sampleX, sampleY]
    · intro k j
      fin_cases k <;> fin_cases j <;>
        norm_num [sampleParams, sampleX, Fin.sum_univ_three]
    · intro i; fin_cases i <;> simp [sampleY, isBinary_iff]
    · intro i j; fin_cases i <;> fin_cases j <;> simp [sampleX, isBinary_iff]
    · intro i
      rw [isSos1_iff]
      refine ⟨fun h ↦ by fin_cases i <;> fin_cases h <;> simp [sampleZ, isBinary_iff], ?_⟩
      fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num [sampleZ]
    · intro i i'
      fin_cases i <;> fin_cases i' <;>
        norm_num [discountFactor_def, subsysCount_def, sampleParams, sampleZ, Fin.sum_univ_two]
    · intro i j; rfl
    · intro i j
      fin_cases i <;> fin_cases j <;>
        norm_num [sampleP, bundlePrice_def, PHat_def, discountFactor_def, sampleParams, sampleZ,
          Fin.sum_univ_two]
  refine ⟨hfeas, ?_⟩
  norm_num [jdpewObj_def, choiceProb_def, choiceDenom_def, prefWeight_def, VHat_def, PHat_def,
    CHat_def, sampleP, bundlePrice_def, discountFactor_def, sampleParams, sampleX, sampleY,
    sampleZ, Fin.sum_univ_two, Fin.sum_univ_three]

end NonVacuityWitness

end Papers.arxiv_2501_18203
