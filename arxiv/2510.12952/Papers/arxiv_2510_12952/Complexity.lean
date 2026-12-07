module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maneesha Papireddygari, Xintong Wang, Bo
   Waggoner, David M. Pennock, "Efficiency of Constant Log Utility Market Makers",
   arXiv:2510.12952, https://arxiv.org/abs/2510.12952. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.SharpTwoSAT
public import CslibFrontier.Computability.Complexity.Problems.TwoSAT
public import CslibFrontier.Computability.Complexity.Reduction.CountingTuring
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
public import Papers.arxiv_2510_12952.BooleanMarket
public import Papers.arxiv_2510_12952.CLUM
import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computational Complexity of Pricing in CLUM and General CUMMs (Section 2)

This module formalizes the complexity reductions and `#P`-hardness proofs of Section 2
(`sec:cpmm_complexity`, `main.tex:348-516`) of Papireddygari, Wang, Waggoner, and Pennock,
*"Efficiency of Constant Log Utility Market Makers"* (`arXiv:2510.12952`):

* **Algorithm 1 (`alg:reduction`, `main.tex:381-392`) & `#P`-hardness**: polynomial-time counting
  Turing reduction from `Cslib.Complexity.SharpTwoSAT` (and `SharpSAT`) to the CLUM indicator
  price oracle `clumIndicatorPriceApprox`, establishing `CountingTuringHard` (`#P`-hardness) via
  `Cslib.Complexity.SharpTwoSAT_countingTuringComplete` and `Cslib.Complexity.TwoSAT`.
* **Section 2.3 General Complexity Result** (`main.tex:456-515`): the same counting identity and
  `#P`-hardness for any additively separable symmetric CUMM satisfying conditions (1)–(4) (plus
  the Inada boundary condition for global cost existence), instantiated on CLUM (`φ = log`) and
  CRRA utility (`φ(x) = -x⁻¹`).

The combinatorial Boolean market definitions, `lemma:notallC`, `prop:solutions`, and the
parsimonious normalization `toBooleanMarketCNF` are in `Papers.arxiv_2510_12952.BooleanMarket`.
-/

public section

namespace Papers.arxiv_2510_12952

open Cslib.Complexity Cslib.Logic.PL Finset Filter Topology Turing.MultiTapeTM

section CLUMHardness

/-- Exact integer recovery from a `(3 * n + 1)`-bit binary approximation of a price `p ∈ (0, 1]`
when `p⁻¹` lies in `[M, M + 1 - 2⁻ⁿ)` (or `M = p⁻¹ = 2ⁿ`). -/
private theorem div_floor_two_pow_mul_eq {M n : ℕ} {p : ℝ} (hp_pos : 0 < p)
    (hM_le : (M : ℝ) ≤ p⁻¹)
    (hgap : ((M : ℝ) = (2 : ℝ) ^ n ∧ p⁻¹ = (2 : ℝ) ^ n) ∨
      (M + 1 ≤ 2 ^ n ∧ p⁻¹ < (M : ℝ) + 1 - ((2 : ℝ) ^ n)⁻¹)) :
    2 ^ (3 * n + 1) / Nat.floor ((2 : ℝ) ^ (3 * n + 1) * p) = M := by
  set m : ℕ := 3 * n + 1
  set k : ℕ := Nat.floor ((2 : ℝ) ^ m * p)
  rcases hgap with ⟨hM2, hp2⟩ | ⟨hM_lt, hp_lt⟩
  · have hp_eq : p = ((2 : ℝ) ^ n)⁻¹ := by rw [← inv_inv p, hp2]
    have hM_nat : M = 2 ^ n := by exact_mod_cast hM2
    have hpow_eq : (2 : ℝ) ^ m * p = (2 : ℝ) ^ (2 * n + 1) := by
      rw [hp_eq, show m = (2 * n + 1) + n by omega, pow_add, mul_assoc,
        mul_inv_cancel₀ (by positivity), mul_one]
    have hk_eq : k = 2 ^ (2 * n + 1) := by
      change Nat.floor ((2 : ℝ) ^ m * p) = 2 ^ (2 * n + 1)
      rw [hpow_eq]
      exact_mod_cast Nat.floor_natCast (2 ^ (2 * n + 1))
    rw [hk_eq, hM_nat, show m = n + (2 * n + 1) by omega, pow_add,
      Nat.mul_div_left _ (pow_pos (by norm_num) _)]
  · have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hM1_le : (M : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast hM_lt
    have hp_inv_lt_2n : p⁻¹ < (2 : ℝ) ^ n := by linarith [inv_pos.mpr h2n_pos]
    have h2n_inv_lt_p : ((2 : ℝ) ^ n)⁻¹ < p := by
      rw [← inv_inv p]
      exact inv_strictAnti₀ (inv_pos.mpr hp_pos) hp_inv_lt_2n
    have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ m * p := Nat.floor_le (by positivity)
    have hk_gt : (2 : ℝ) ^ m * p - 1 < (k : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ m * p)
      linarith
    have hk_pos : 0 < k := by
      have h1 : (1 : ℝ) < (2 : ℝ) ^ m * p := by
        have hpow_gt : (2 : ℝ) ^ n < (2 : ℝ) ^ m := by
          exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega)
        have h1' : 1 < (2 : ℝ) ^ n * p := by
          have := mul_lt_mul_of_pos_left h2n_inv_lt_p h2n_pos
          rwa [mul_inv_cancel₀ (ne_of_gt h2n_pos)] at this
        have h2 : (2 : ℝ) ^ n * p < (2 : ℝ) ^ m * p := mul_lt_mul_of_pos_right hpow_gt hp_pos
        linarith
      exact Nat.floor_pos.mpr (le_of_lt h1)
    have hmul_le : M * k ≤ 2 ^ m := by
      have hR : ((M * k : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
        push_cast
        have hMk : (M : ℝ) * (k : ℝ) ≤ p⁻¹ * ((2 : ℝ) ^ m * p) :=
          mul_le_mul hM_le hk_le (by positivity) (by positivity)
        have hcancel : p⁻¹ * ((2 : ℝ) ^ m * p) = (2 : ℝ) ^ m := by
          rw [mul_comm ((2 : ℝ) ^ m) p, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hp_pos), one_mul]
        linarith
      exact_mod_cast hR
    have hlt_mul : 2 ^ m < (M + 1) * k := by
      have hprod1 : 1 < ((M : ℝ) + 1 - ((2 : ℝ) ^ n)⁻¹) * p := by
        have h := mul_lt_mul_of_pos_right hp_lt hp_pos
        rwa [inv_mul_cancel₀ (ne_of_gt hp_pos)] at h
      have hp_bound : 1 + ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ < ((M : ℝ) + 1) * p := by
        have h2 : ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ < ((2 : ℝ) ^ n)⁻¹ * p :=
          mul_lt_mul_of_pos_left h2n_inv_lt_p (inv_pos.mpr h2n_pos)
        linarith
      have hpow_m : (2 : ℝ) ^ m * (((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹) = (2 : ℝ) ^ (n + 1) := by
        rw [show m = (n + 1) + n + n by omega, pow_add, pow_add]
        field_simp
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hstep1 : (2 : ℝ) ^ m + (2 : ℝ) ^ (n + 1) < (2 : ℝ) ^ m * (((M : ℝ) + 1) * p) := by
        have h := mul_lt_mul_of_pos_left hp_bound h2m_pos
        rw [mul_add, mul_one, hpow_m] at h
        exact h
      have h2n1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ, mul_comm]
      have hR : ((2 ^ m : ℕ) : ℝ) < (((M + 1) * k : ℕ) : ℝ) := by
        push_cast
        have hkm : ((M : ℝ) + 1) * ((2 : ℝ) ^ m * p - 1) < ((M : ℝ) + 1) * (k : ℝ) :=
          mul_lt_mul_of_pos_left hk_gt (by positivity)
        nlinarith
      exact_mod_cast hR
    exact Nat.le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hk_pos).mpr hlt_mul))
      ((Nat.le_div_iff_mul_le hk_pos).mpr hmul_le)

/-- Predicate characterizing valid Boolean betting market queries (`main.tex:367-390`):
every clause is a distinct-variable 2-clause, `k < 2 ^ n`, and the outcome bitstring has
length `n`. -/
def IsBooleanMarketQuery (p : (CNF ℕ × { q : ℚ // 0 ≤ q }) × (List Bool × ℕ)) : Prop :=
  (∀ c ∈ p.1.1, IsTwoClauseDistinct c) ∧
  p.1.1.length < 2 ^ p.1.1.numVars ∧
  p.2.1.length = p.1.1.numVars

/-- Encodable query subtype for the CLUM/CUMM indicator-price oracle (`main.tex:367-390`). -/
abbrev CLUMIndicatorQuery :=
  { p : (CNF ℕ × { q : ℚ // 0 ≤ q }) × (List Bool × ℕ) // IsBooleanMarketQuery p }

/-- Standard binary encoding of nonnegative rationals `{ q : ℚ // 0 ≤ q }`. -/
@[expose] def encNonnegRat : { q : ℚ // 0 ≤ q } ↪ List Bool :=
  ⟨fun q ↦ encPair encNat encNat (q.1.num.toNat, q.1.den), fun a b hab ↦ by
    have h := (encPair encNat encNat).injective hab
    rcases Prod.ext_iff.mp h with ⟨hn, hd⟩
    ext
    have ha : 0 ≤ a.1.num := Rat.num_nonneg.mpr a.2
    have hb : 0 ≤ b.1.num := Rat.num_nonneg.mpr b.2
    exact Rat.ext (by omega) hd⟩

/-- Standard binary encoding of CLUM/CUMM indicator-price queries. -/
@[expose] def encCLUMIndicatorQuery : CLUMIndicatorQuery ↪ List Bool :=
  Function.Embedding.trans ⟨Subtype.val, Subtype.val_injective⟩
    (encPair (encPair encCNF encNonnegRat) (encPair (encList encBool) encNat))

/-- Reconstruct an assignment on `φ.vars.toFinset` from a bitstring indexed by `φ.distinctVars`. -/
def assignFromBits (φ : CNF ℕ) (bits : List Bool) (v : φ.vars.toFinset) : Bool :=
  bits.getD (φ.distinctVars.idxOf v.1) false

/-- When `bits = φ.distinctVars.map σ`, `assignFromBits φ bits` recovers `σ` on `φ.vars.toFinset`.
-/
theorem assignFromBits_map (φ : CNF ℕ) (σ : ℕ → Bool) (v : φ.vars.toFinset) :
    assignFromBits φ (φ.distinctVars.map σ) v = σ v.1 := by
  unfold assignFromBits
  have hv : v.1 ∈ φ.distinctVars := CNF.mem_distinctVars.mpr (List.mem_toFinset.mp v.2)
  have hlt : φ.distinctVars.idxOf v.1 < φ.distinctVars.length := List.idxOf_lt_length_of_mem hv
  have hlen : (φ.distinctVars.map σ).length = φ.distinctVars.length := List.length_map ..
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    List.getElem_map, List.getElem_idxOf]

/-- The CLUM indicator-price dyadic-approximation oracle (`main.tex:373, 389`):
for a fixed market reserve parameter `C₀ > 0` and query `(φ, q, bits, prec)` over a valid Boolean
betting market (`IsBooleanMarketQuery`), returns `⌊2 ^ prec * p_ω⌋` where `p_ω` is the
instantaneous CLUM price of indicator security `ω = assignFromBits φ bits`. -/
noncomputable def clumIndicatorPriceApprox (C₀ : ℝ) (_hC₀ : 0 < C₀)
    (query : CLUMIndicatorQuery) : ℕ :=
  let φ := query.1.1.1
  let q : ℝ := (query.1.1.2.1 : ℝ)
  let bits := query.1.2.1
  let prec := query.1.2.2
  let ω := assignFromBits φ bits
  Nat.floor ((2 : ℝ) ^ prec * clumPrice C₀ (cnfShareVec φ q) ω)

/-- The CLUM indicator-price reciprocal-floor oracle: given a valid Boolean betting market query
`(φ, q, bits, prec)`, sets `C₀ = 1` and `q' = 2 ^ φ.numVars - 1`, computes the instantaneous CLUM
indicator price `p_ω` of outcome `ω = assignFromBits φ bits`, and returns `⌊1 / p_ω⌋`
(`main.tex:389-390`). -/
noncomputable def clumIndicatorInvPriceFloor (query : CLUMIndicatorQuery) : ℕ :=
  let φ := query.1.1.1
  let ω := assignFromBits φ query.1.2.1
  Nat.floor (clumPrice 1 (cnfShareVec φ ((2 : ℝ) ^ φ.numVars - 1)) ω)⁻¹

/-- Query constructed by Algorithm 1 (`alg:reduction`, `main.tex:385-390`) on a `2-CNF` `ψ`,
normalized to distinct-variable 2-clauses with `k < 2 ^ n`, share quantity
`q = k0 * 2 ^ (b0 * n')`, lifted assignment `ω`, and precision `3 * n' + 1`. -/
def reductionQuery (ψ : CNF ℕ) (k0 b0 : ℕ) : CLUMIndicatorQuery :=
  let φ' := toBooleanMarketCNF ψ
  let n' := φ'.numVars
  let q : { r : ℚ // 0 ≤ r } := ⟨((k0 * 2 ^ (b0 * n') : ℕ) : ℚ), Nat.cast_nonneg _⟩
  let bits := φ'.distinctVars.map (liftMarketAssign (TwoSAT.assignment ψ))
  ⟨((φ', q), (bits, 3 * n' + 1)),
    ⟨toBooleanMarketCNF_twoClauseDistinct ψ, toBooleanMarketCNF_length_lt ψ,
      by simp [φ', bits, CNF.length_distinctVars]⟩⟩

private theorem reductionQuery_sat {ψ : CNF ℕ} (hψ : ψ ∈ TwoSAT) (k0 b0 : ℕ) :
    let φ' := (reductionQuery ψ k0 b0).1.1.1
    φ'.eval (φ'.extendAssignment (assignFromBits φ' (reductionQuery ψ k0 b0).1.2.1)) = true := by
  dsimp only [reductionQuery]
  set φ' := toBooleanMarketCNF ψ
  have heq : assignFromBits φ' (φ'.distinctVars.map (liftMarketAssign (TwoSAT.assignment ψ))) =
      fun v : φ'.vars.toFinset ↦ liftMarketAssign (TwoSAT.assignment ψ) v.1 :=
    funext (assignFromBits_map φ' (liftMarketAssign (TwoSAT.assignment ψ)))
  rw [heq, CNF.eval_extendAssignment_restrict, eval_toBooleanMarketCNF_iff hψ.1]
  refine ⟨by simp [liftMarketAssign_eq], by simp [liftMarketAssign_eq],
    fun i _ ↦ liftMarketAssign_odd _ i, ?_⟩
  have hsub : (fun v ↦ liftMarketAssign (TwoSAT.assignment ψ) (2 * v + 2)) =
      TwoSAT.assignment ψ := funext (liftMarketAssign_even _)
  rw [hsub]
  exact TwoSAT.eval_assignment_of_mem hψ

private theorem size_floor_two_pow_mul_le {p : ℝ} (hp_pos : 0 ≤ p) (hp_le : p ≤ 1) (m : ℕ) :
    (Nat.floor ((2 : ℝ) ^ m * p)).size ≤ m + 1 := by
  refine Nat.size_le.mpr ?_
  have h1 : (Nat.floor ((2 : ℝ) ^ m * p) : ℝ) ≤ (2 : ℝ) ^ m * p :=
    Nat.floor_le (by positivity)
  have h2 : (2 : ℝ) ^ m * p ≤ (2 : ℝ) ^ m := by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
  have h3 : (2 : ℝ) ^ m < (2 : ℝ) ^ (m + 1) := by
    exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m)
  exact_mod_cast lt_of_le_of_lt (h1.trans h2) h3

private theorem clumIndicatorPriceApprox_helper {C₀ : ℝ} (hC₀ : 0 < C₀) (φ' : CNF ℕ)
    (q : ℝ) (hq_ge : C₀ * ((2 : ℝ) ^ φ'.numVars - 1) ≤ q)
    {ω : φ'.vars.toFinset → Bool} (hω : φ'.eval (φ'.extendAssignment ω) = true) :
    let res := Nat.floor ((2 : ℝ) ^ (3 * φ'.numVars + 1) * clumPrice C₀ (cnfShareVec φ' q) ω)
    2 ^ (3 * φ'.numVars + 1) / res = φ'.modelCount ∧ res.size ≤ 3 * φ'.numVars + 2 := by
  obtain ⟨hp_pos, hp_le, hM_le, hgap⟩ := clumPrice_inv_gap hC₀ φ' hq_ge hω
  refine ⟨div_floor_two_pow_mul_eq hp_pos hM_le hgap, ?_⟩
  simpa [show 3 * φ'.numVars + 1 + 1 = 3 * φ'.numVars + 2 by omega] using
    size_floor_two_pow_mul_le (le_of_lt hp_pos) hp_le (3 * φ'.numVars + 1)

private theorem nat_rat_real_mul_two_pow (k e : ℕ) :
    (((k * 2 ^ e : ℕ) : ℚ) : ℝ) = (k : ℝ) * (2 : ℝ) ^ e := by
  push_cast
  rfl

private theorem mul_two_pow_sub_one_le {C₀ : ℝ} {k0 m : ℕ} (hk0 : C₀ ≤ (k0 : ℝ)) (hC₀ : 0 ≤ C₀) :
    C₀ * ((2 : ℝ) ^ m - 1) ≤ (((k0 * 2 ^ (1 * m) : ℕ) : ℚ) : ℝ) := by
  rw [nat_rat_real_mul_two_pow, one_mul]
  nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]

/-- Recovery of `ψ.modelCount` and bit-length bound from `clumIndicatorPriceApprox` on
`reductionQuery ψ k0 1` when `ψ ∈ TwoSAT` and `C₀ ≤ k0`. -/
theorem clumIndicatorPriceApprox_reductionQuery {C₀ : ℝ} (hC₀ : 0 < C₀) {k0 : ℕ}
    (hk0 : C₀ ≤ (k0 : ℝ)) {ψ : CNF ℕ} (hψ : ψ ∈ TwoSAT) :
    let query := reductionQuery ψ k0 1
    let n' := query.1.1.1.numVars
    let res := clumIndicatorPriceApprox C₀ hC₀ query
    2 ^ (3 * n' + 1) / res = ψ.modelCount ∧ res.size ≤ 3 * n' + 2 := by
  have hω : (reductionQuery ψ k0 1).1.1.1.eval
      ((reductionQuery ψ k0 1).1.1.1.extendAssignment
        (assignFromBits (reductionQuery ψ k0 1).1.1.1 (reductionQuery ψ k0 1).1.2.1)) = true :=
    reductionQuery_sat hψ k0 1
  have hq_ge : C₀ * ((2 : ℝ) ^ (reductionQuery ψ k0 1).1.1.1.numVars - 1) ≤
      ((reductionQuery ψ k0 1).1.1.2.1 : ℝ) :=
    mul_two_pow_sub_one_le hk0 (le_of_lt hC₀)
  have h := clumIndicatorPriceApprox_helper hC₀ (reductionQuery ψ k0 1).1.1.1
    ((reductionQuery ψ k0 1).1.1.2.1 : ℝ) hq_ge hω
  have hmc : (reductionQuery ψ k0 1).1.1.1.modelCount = ψ.modelCount :=
    toBooleanMarketCNF_modelCount hψ.1
  rw [hmc] at h
  exact h

private theorem computableInPolyTime_of_enc_eq {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : α → β} {g : α → γ} (hg : ComputableInPolyTime g encA encC)
    (heq : ∀ a, encB (f a) = encC (g a)) :
    ComputableInPolyTime f encA encB := by
  rcases hg with ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩
  refine ⟨t, s, ht, hs, k, State, hfin, tm, fun a ↦ ?_⟩
  rw [heq a]
  exact htm a

private theorem computableInPolyTime_fixTwoClause :
    ComputableInPolyTime fixTwoClause (encClause encNat) (encClause encNat) := by
  have hl₁ : ComputableInPolyTime (fun c : Clause ℕ ↦ c.getD 0 (0, false))
      (encClause encNat) (encPair encNat encBool) :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.id' (encIn := encClause encNat))
      (ComputableInPolyTime.const 0) (0, false)
  have hl₂ : ComputableInPolyTime (fun c : Clause ℕ ↦ c.getD 1 (0, false))
      (encClause encNat) (encPair encNat encBool) :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.id' (encIn := encClause encNat))
      (ComputableInPolyTime.const 1) (0, false)
  have hlen2 : ComputableInPolyTime (fun c : Clause ℕ ↦ c.length == 2)
      (encClause encNat) encBool :=
    ComputableInPolyTime.unary_beq (ComputableInPolyTime.length_list (encPair encNat encBool))
      (ComputableInPolyTime.const 2)
  have hlen1 : ComputableInPolyTime (fun c : Clause ℕ ↦ c.length == 1)
      (encClause encNat) encBool :=
    ComputableInPolyTime.unary_beq (ComputableInPolyTime.length_list (encPair encNat encBool))
      (ComputableInPolyTime.const 1)
  have heqv : ComputableInPolyTime
      (fun c : Clause ℕ ↦ decide ((c.getD 0 (0, false)).1 = (c.getD 1 (0, false)).1))
      (encClause encNat) encBool :=
    ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.fst encNat encBool).comp hl₁)
      ((ComputableInPolyTime.fst encNat encBool).comp hl₂)
  have heqb : ComputableInPolyTime
      (fun c : Clause ℕ ↦ decide ((c.getD 0 (0, false)).2 = (c.getD 1 (0, false)).2))
      (encClause encNat) encBool :=
    ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.snd encNat encBool).comp hl₁)
      ((ComputableInPolyTime.snd encNat encBool).comp hl₂)
  have hcons0F : ComputableInPolyTime (fun c : Clause ℕ ↦ [c.getD 0 (0, false), (0, false)])
      (encClause encNat) (encClause encNat) :=
    ComputableInPolyTime.cons' hl₁ (ComputableInPolyTime.const [(0, false)])
  have hcons0T : ComputableInPolyTime (fun c : Clause ℕ ↦ [c.getD 0 (0, false), (0, true)])
      (encClause encNat) (encClause encNat) :=
    ComputableInPolyTime.cons' hl₁ (ComputableInPolyTime.const [(0, true)])
  have hcons12 :
      ComputableInPolyTime (fun c : Clause ℕ ↦ [c.getD 0 (0, false), c.getD 1 (0, false)])
        (encClause encNat) (encClause encNat) :=
    ComputableInPolyTime.cons' hl₁
      (ComputableInPolyTime.cons' hl₂ (ComputableInPolyTime.const []))
  have hmain := ComputableInPolyTime.ite' hlen2
    (ComputableInPolyTime.ite' heqv
      (ComputableInPolyTime.ite' heqb hcons0F hcons0T) hcons12)
    (ComputableInPolyTime.ite' hlen1 hcons0F (ComputableInPolyTime.const [(0, false), (1, false)]))
  rw [funext fixTwoClause_eq]
  exact hmain

private theorem computableInPolyTime_toBooleanMarketCNF :
    ComputableInPolyTime toBooleanMarketCNF encCNF encCNF := by
  have hrel : ComputableInPolyTime (CNF.relabel (fun v : ℕ ↦ 2 * v + 2)) encCNF encCNF :=
    CNF.computableInPolyTime_relabel (by fun_prop)
  have hmap :
      ComputableInPolyTime (fun ψ : CNF ℕ ↦ (ψ.relabel (fun v ↦ 2 * v + 2)).map fixTwoClause)
        encCNF encCNF :=
    (ComputableInPolyTime.map computableInPolyTime_fixTwoClause).comp hrel
  have hlen : ComputableInPolyTime (fun ψ : CNF ℕ ↦ ψ.length) encCNF encUnary :=
    SAT.computableInPolyTime_length ComputableInPolyTime.id'
  have hpad : ComputableInPolyTime (fun L : ℕ ↦ padClauses L) encUnary encCNF := by
    have hel :
        ComputableInPolyTime (fun i : ℕ ↦ ([(2 * (i + 1) + 1, true), (0, false)] : Clause ℕ))
          encUnary (encClause encNat) := by
      have hv : ComputableInPolyTime (fun i : ℕ ↦ 2 * (i + 1) + 1) encUnary encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      fun_prop
    rw [funext padClauses_eq]
    exact (ComputableInPolyTime.map hel).comp
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add.comp
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 2))))
  have hpin : ComputableInPolyTime (fun _ : CNF ℕ ↦ pin01CNF) encCNF encCNF :=
    ComputableInPolyTime.const pin01CNF
  rw [funext toBooleanMarketCNF_eq]
  exact ((ComputableInPolyTime.listAppend (encClause encNat)).comp
    (((ComputableInPolyTime.listAppend (encClause encNat)).comp (hpin.prod hmap)).prod
      (hpad.comp hlen)))

private theorem computableInPolyTime_liftMarketAssign :
    ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦ liftMarketAssign (TwoSAT.assignment p.1) p.2)
      (encPair encCNF encNat) encBool := by
  have ha := TwoSAT.computableInPolyTime_assignment
  have hw0 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ decide (p.2 = 0))
      (encPair encCNF encNat) encBool := by
    have hlt : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ decide (p.2 < 1))
        (encPair encCNF encNat) encBool :=
      ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd encCNF encNat)
        (ComputableInPolyTime.const 1)
    simpa [Nat.lt_one_iff] using hlt
  have hw1 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ decide (p.2 % 2 = 1))
      (encPair encCNF encNat) encBool := by
    have hbit : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ p.2.testBit 0)
        (encPair encCNF encNat) encBool :=
      ComputableInPolyTime.binary_testBit (ComputableInPolyTime.snd encCNF encNat)
        (ComputableInPolyTime.const 0)
    have heq : (fun p : CNF ℕ × ℕ ↦ p.2.testBit 0) =
        (fun p : CNF ℕ × ℕ ↦ decide (p.2 % 2 = 1)) := by
      ext p
      simp [Nat.testBit_zero]
    rwa [heq] at hbit
  have hdiv : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ (p.2 - 2) / 2)
      (encPair encCNF encNat) encNat := by
    have hsub : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ p.2 - 2)
        (encPair encCNF encNat) encNat :=
      ComputableInPolyTime.binary_sub' (ComputableInPolyTime.snd encCNF encNat)
        (ComputableInPolyTime.const 2)
    have hshr : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ (p.2 - 2) >>> 1)
        (encPair encCNF encNat) encNat :=
      ComputableInPolyTime.binary_shiftRight' hsub (ComputableInPolyTime.const 1)
    simpa [Nat.shiftRight_eq_div_pow] using hshr
  have hass : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦ TwoSAT.assignment p.1 ((p.2 - 2) / 2))
      (encPair encCNF encNat) encBool :=
    ha.comp ((ComputableInPolyTime.fst encCNF encNat).prod hdiv)
  have hfun : (fun p : CNF ℕ × ℕ ↦ liftMarketAssign (TwoSAT.assignment p.1) p.2) =
      fun p ↦ if decide (p.2 = 0) = true then true
        else if decide (p.2 % 2 = 1) = true then true
        else TwoSAT.assignment p.1 ((p.2 - 2) / 2) := by
    ext p
    exact liftMarketAssign_eq (TwoSAT.assignment p.1) p.2
  rw [hfun]
  exact ComputableInPolyTime.ite' hw0 (ComputableInPolyTime.const true)
    (ComputableInPolyTime.ite' hw1 (ComputableInPolyTime.const true) hass)

private theorem reductionQuery_cnf (ψ : CNF ℕ) (k0 b0 : ℕ) :
    (reductionQuery ψ k0 b0).1.1.1 = toBooleanMarketCNF ψ :=
  rfl

private theorem reductionQuery_val (ψ : CNF ℕ) (k0 b0 : ℕ) :
    (reductionQuery ψ k0 b0).1 =
      ((toBooleanMarketCNF ψ,
        (⟨((k0 * 2 ^ (b0 * (toBooleanMarketCNF ψ).numVars) : ℕ) : ℚ),
          Nat.cast_nonneg _⟩ : { r : ℚ // 0 ≤ r })),
       ((toBooleanMarketCNF ψ).distinctVars.map (liftMarketAssign (TwoSAT.assignment ψ)),
        3 * (toBooleanMarketCNF ψ).numVars + 1)) :=
  rfl

private theorem encNonnegRat_nat (m : ℕ) :
    encNonnegRat ⟨(m : ℚ), Nat.cast_nonneg _⟩ = encPair encNat encNat (m, 1) := by
  change encPair encNat encNat ((m : ℚ).num.toNat, (m : ℚ).den) = encPair encNat encNat (m, 1)
  rw [Rat.num_natCast, Rat.den_natCast]
  rfl

private theorem computableInPolyTime_reductionQuery (k0 b0 : ℕ) :
    ComputableInPolyTime (fun ψ ↦ reductionQuery ψ k0 b0) encCNF encCLUMIndicatorQuery := by
  have hφ' : ComputableInPolyTime toBooleanMarketCNF encCNF encCNF :=
    computableInPolyTime_toBooleanMarketCNF
  have hn' : ComputableInPolyTime (fun ψ ↦ (toBooleanMarketCNF ψ).numVars) encCNF encUnary :=
    SAT.computableInPolyTime_numVars.comp hφ'
  have hmul : ComputableInPolyTime (fun ψ ↦ b0 * (toBooleanMarketCNF ψ).numVars)
      encCNF encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const b0) hn'
  have hpow : ComputableInPolyTime (fun ψ ↦ 2 ^ (b0 * (toBooleanMarketCNF ψ).numVars))
      encCNF encNat :=
    ComputableInPolyTime.binary_two_pow.comp hmul
  have hq_nat : ComputableInPolyTime (fun ψ ↦ k0 * 2 ^ (b0 * (toBooleanMarketCNF ψ).numVars))
      encCNF encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const k0) hpow
  have hq_pair : ComputableInPolyTime
      (fun ψ ↦ (k0 * 2 ^ (b0 * (toBooleanMarketCNF ψ).numVars), 1))
      encCNF (encPair encNat encNat) :=
    hq_nat.prod (ComputableInPolyTime.const 1)
  have hq : ComputableInPolyTime
      (fun ψ ↦ (⟨((k0 * 2 ^ (b0 * (toBooleanMarketCNF ψ).numVars) : ℕ) : ℚ),
        Nat.cast_nonneg _⟩ : { r : ℚ // 0 ≤ r }))
      encCNF encNonnegRat :=
    computableInPolyTime_of_enc_eq hq_pair fun ψ ↦ encNonnegRat_nat _
  have hd : ComputableInPolyTime (fun ψ ↦ (toBooleanMarketCNF ψ).distinctVars)
      encCNF (encList encNat) :=
    SAT.computableInPolyTime_distinctVars.comp hφ'
  have hbits : ComputableInPolyTime
      (fun ψ ↦ (toBooleanMarketCNF ψ).distinctVars.map
        (liftMarketAssign (TwoSAT.assignment ψ)))
      encCNF (encList encBool) :=
    ComputableInPolyTime.mapWithInput hd computableInPolyTime_liftMarketAssign
  have hprec : ComputableInPolyTime (fun ψ ↦ 3 * (toBooleanMarketCNF ψ).numVars + 1)
      encCNF encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hn')
        (ComputableInPolyTime.const 1))
  have hval := (hφ'.prod hq).prod (hbits.prod hprec)
  rcases hval with ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩
  refine ⟨t, s, ht, hs, k, State, hfin, tm, fun ψ ↦ ?_⟩
  have he : encCLUMIndicatorQuery (reductionQuery ψ k0 b0) =
      (encPair (encPair encCNF encNonnegRat) (encPair (encList encBool) encNat))
        (reductionQuery ψ k0 b0).1 := rfl
  rw [he, reductionQuery_val]
  exact htm ψ

@[local fun_prop]
private theorem computableInPolyTime_zVar' {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun a ↦ zVar (f a) (g a)) enc encNat := by
  unfold zVar
  exact ComputableInPolyTime.unary_to_binary.comp (by fun_prop)

@[local fun_prop]
private theorem computableInPolyTime_uVar' {α : Type} {enc : α ↪ List Bool} {f g h : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) :
    ComputableInPolyTime (fun a ↦ uVar (f a) (g a) (h a)) enc encNat := by
  unfold uVar
  exact ComputableInPolyTime.unary_to_binary.comp (by fun_prop)

private theorem computableInPolyTime_clauseWeightTwoSAT' :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ clauseWeightTwoSAT p.1 p.2)
      (encPair encCNF encUnary) encCNF := by
  have hd : ComputableInPolyTime (CNF.distinctVars (V := ℕ)) encCNF (encList encNat) :=
    SAT.computableInPolyTime_distinctVars
  have hgadget : ComputableInPolyTime (fun p : ℕ × (Clause ℕ × ℕ) ↦ clauseWeightGadget p.1 p.2)
      (encPair encUnary (encPair (encClause encNat) encUnary)) encCNF := by
    polytime [clauseWeightGadget]
  polytime [clauseWeightTwoSAT, clauseWeightVarTauts]

private theorem computableInPolyTime_clauseWeightCombine' :
    ComputableInPolyTime clauseWeightCombine (encPair encCNF (encList encNat)) encNat := by
  polytime [clauseWeightCombine]

/-- Every `clauseWeightTwoSAT φ r` is satisfiable (in fact belongs to `TwoSAT`). -/
private theorem clauseWeightTwoSAT_mem_TwoSAT (φ : CNF ℕ) (r : ℕ) :
    clauseWeightTwoSAT φ r ∈ TwoSAT := by
  rw [mem_TwoSAT]
  refine ⟨fun c hc ↦ length_clause_clauseWeightTwoSAT_le φ r hc, ?_⟩
  rw [← CNF.modelCount_pos_iff, modelCount_clauseWeightTwoSAT]
  exact Finset.sum_pos (fun _ _ ↦ pow_pos (Nat.succ_pos r) _) Finset.univ_nonempty

private theorem length_clauseWeightGadget_le (r : ℕ) (ci : Clause ℕ × ℕ) :
    (clauseWeightGadget r ci).length ≤ ci.1.length + (r + 1) := by
  dsimp only [clauseWeightGadget]
  rw [List.length_append, List.length_map]
  split_ifs
  · simp
  · simp
  · simp; omega

private theorem length_clauseWeightTwoSAT_le (φ : CNF ℕ) (r : ℕ) :
    (clauseWeightTwoSAT φ r).length ≤ 2 * φ.vars.length + φ.length * (r + 1) := by
  have hvar : (clauseWeightVarTauts φ).length ≤ φ.vars.length := by
    dsimp only [clauseWeightVarTauts]
    rw [List.length_map, CNF.length_distinctVars]
    exact List.toFinset_card_le _
  have hflat : ∀ l : List (Clause ℕ × ℕ),
      (l.flatMap (clauseWeightGadget r)).length ≤
        (l.map fun ci ↦ ci.1.length).sum + l.length * (r + 1) := by
    intro l
    induction l with
    | nil => simp
    | cons ci rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
        List.length_cons]
      have hci := length_clauseWeightGadget_le r ci
      have hmul : (rest.length + 1) * (r + 1) = rest.length * (r + 1) + (r + 1) := by ring
      omega
  have hzip_aux : ∀ (l : List (Clause ℕ)) (k : ℕ),
      ((l.zipIdx k).map fun ci ↦ ci.1.length).sum = (l.map List.length).sum := by
    intro l
    induction l with
    | nil => intro k; rfl
    | cons c cs ih =>
      intro k
      change c.length + ((cs.zipIdx (k + 1)).map fun ci ↦ ci.1.length).sum =
        c.length + (cs.map List.length).sum
      rw [ih (k + 1)]
  have hzip_sum : (φ.zipIdx.map fun ci ↦ ci.1.length).sum = φ.vars.length := by
    rw [hzip_aux φ 0]
    simp [CNF.vars, List.length_flatten, Function.comp_def]
  dsimp only [clauseWeightTwoSAT]
  rw [List.length_append]
  have hf := hflat φ.zipIdx
  rw [hzip_sum, List.length_zipIdx] at hf
  omega

private theorem countingTuringReducible_SharpTwoSAT_of_oracle
    (oracle : CLUMIndicatorQuery → ℕ) (k0 b0 : ℕ)
    (horacle : ∀ {ψ : CNF ℕ}, ψ ∈ TwoSAT →
      let query := reductionQuery ψ k0 b0
      let n' := query.1.1.1.numVars
      2 ^ (3 * n' + 1) / oracle query = ψ.modelCount ∧ (oracle query).size ≤ 3 * n' + 2) :
    CountingTuringReducible encCNF encCLUMIndicatorQuery SharpTwoSAT oracle := by
  let queries (φ : CNF ℕ) : List CLUMIndicatorQuery :=
    if TwoSAT.solve φ then [reductionQuery φ k0 b0] else []
  let bound (φ : CNF ℕ) : ℕ := 3 * (toBooleanMarketCNF φ).numVars + 2
  let combine (p : CNF ℕ × List ℕ) : ℕ :=
    if TwoSAT.solve p.1 then
      2 ^ (3 * (toBooleanMarketCNF p.1).numVars + 1) / p.2.headD 0
    else 0
  have hqueries : ComputableInPolyTime queries encCNF (encList encCLUMIndicatorQuery) := by
    have hsolve := TwoSAT.computableInPolyTime_solve
    have hred := computableInPolyTime_reductionQuery k0 b0
    have hnil : ComputableInPolyTime (fun _ : CNF ℕ ↦ ([] : List CLUMIndicatorQuery))
        encCNF (encList encCLUMIndicatorQuery) := ComputableInPolyTime.const []
    have hsingle : ComputableInPolyTime (fun φ : CNF ℕ ↦ [reductionQuery φ k0 b0])
        encCNF (encList encCLUMIndicatorQuery) :=
      ComputableInPolyTime.cons' hred hnil
    exact ComputableInPolyTime.ite' hsolve hsingle hnil
  have hn' : ComputableInPolyTime (fun φ ↦ (toBooleanMarketCNF φ).numVars) encCNF encUnary :=
    SAT.computableInPolyTime_numVars.comp computableInPolyTime_toBooleanMarketCNF
  have hbound : ComputableInPolyTime bound encCNF encUnary := by
    change ComputableInPolyTime (fun φ ↦ 3 * (toBooleanMarketCNF φ).numVars + 2) encCNF encUnary
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hn')
      (ComputableInPolyTime.const 2)
  have hcombine : ComputableInPolyTime combine (encPair encCNF (encList encNat)) encNat := by
    have hsolve : ComputableInPolyTime (fun p : CNF ℕ × List ℕ ↦ TwoSAT.solve p.1)
        (encPair encCNF (encList encNat)) encBool :=
      TwoSAT.computableInPolyTime_solve.comp (ComputableInPolyTime.fst encCNF (encList encNat))
    have hpow : ComputableInPolyTime
        (fun p : CNF ℕ × List ℕ ↦ 2 ^ (3 * (toBooleanMarketCNF p.1).numVars + 1))
        (encPair encCNF (encList encNat)) encNat :=
      ComputableInPolyTime.binary_two_pow.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3)
            (hn'.comp (ComputableInPolyTime.fst encCNF (encList encNat))))
          (ComputableInPolyTime.const 1))
    have hhd : ComputableInPolyTime (fun p : CNF ℕ × List ℕ ↦ p.2.headD 0)
        (encPair encCNF (encList encNat)) encNat :=
      (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp
        (ComputableInPolyTime.snd encCNF (encList encNat))
    have hdiv : ComputableInPolyTime
        (fun p : CNF ℕ × List ℕ ↦ 2 ^ (3 * (toBooleanMarketCNF p.1).numVars + 1) / p.2.headD 0)
        (encPair encCNF (encList encNat)) encNat :=
      ComputableInPolyTime.binary_div.comp (hpow.prod hhd)
    exact ComputableInPolyTime.ite' hsolve hdiv (ComputableInPolyTime.const 0)
  refine PolyTimeOracleProgram.of_batchNatBits queries bound combine hqueries hbound hcombine ?_ ?_
  · intro φ q hq
    by_cases hs : TwoSAT.solve φ = true
    · simp only [queries, hs, ↓reduceIte, List.mem_singleton] at hq
      subst hq
      have hmem : φ ∈ TwoSAT := (TwoSAT.solve_eq_true_iff_mem φ).mp hs
      exact (horacle hmem).2
    · simp [queries, hs] at hq
  · intro φ
    by_cases hs : TwoSAT.solve φ = true
    · have hmem : φ ∈ TwoSAT := (TwoSAT.solve_eq_true_iff_mem φ).mp hs
      have hlen : φ.all (fun c ↦ decide (c.length ≤ 2)) = true := by
        rw [List.all_eq_true]
        intro c hc
        exact decide_eq_true (hmem.1 c hc)
      simp only [queries, hs, ↓reduceIte, List.map_cons, List.map_nil, combine, List.headD_cons,
        SharpTwoSAT, hlen]
      exact (horacle hmem).1
    · have hnot : φ ∉ TwoSAT := fun h ↦ hs ((TwoSAT.solve_eq_true_iff_mem φ).mpr h)
      simp only [queries, hs, Bool.false_eq_true, ↓reduceIte, List.map_nil, combine]
      rw [SharpTwoSAT]
      by_cases hall : φ.all (fun c ↦ decide (c.length ≤ 2)) = true
      · simp only [hall, ↓reduceIte]
        have hw : ∀ c ∈ φ, c.length ≤ 2 := fun c hc ↦
          of_decide_eq_true (List.all_eq_true.mp hall c hc)
        have hunsat : ¬ φ.Satisfiable := fun hsat ↦ hnot ((mem_TwoSAT).mpr ⟨hw, hsat⟩)
        have hzero : φ.modelCount = 0 := by
          by_contra hne
          exact hunsat (CNF.modelCount_pos_iff.mp (Nat.pos_of_ne_zero hne))
        exact hzero.symm
      · simp [hall]

private theorem countingTuringReducible_SharpSAT_of_oracle
    (oracle : CLUMIndicatorQuery → ℕ) (k0 b0 : ℕ)
    (horacle : ∀ {ψ : CNF ℕ}, ψ ∈ TwoSAT →
      let query := reductionQuery ψ k0 b0
      let n' := query.1.1.1.numVars
      2 ^ (3 * n' + 1) / oracle query = ψ.modelCount ∧ (oracle query).size ≤ 3 * n' + 2) :
    CountingTuringReducible encCNF encCLUMIndicatorQuery SharpSAT oracle := by
  let queries (φ : CNF ℕ) : List CLUMIndicatorQuery :=
    (List.range (φ.length + 1)).map fun r ↦ reductionQuery (clauseWeightTwoSAT φ r) k0 b0
  let bound (φ : CNF ℕ) : ℕ :=
    3 * (3 * φ.vars.length + 2 * φ.length * (φ.length + 1) + 4) + 2
  let decodeList (p : CNF ℕ × List ℕ) : List ℕ :=
    p.2.zipIdx.map fun kr ↦
      2 ^ (3 * (toBooleanMarketCNF (clauseWeightTwoSAT p.1 kr.2)).numVars + 1) / kr.1
  let combine (p : CNF ℕ × List ℕ) : ℕ := clauseWeightCombine (p.1, decodeList p)
  have hqueries : ComputableInPolyTime queries encCNF (encList encCLUMIndicatorQuery) := by
    have hstep : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦ reductionQuery (clauseWeightTwoSAT p.1 p.2) k0 b0)
        (encPair encCNF encUnary) encCLUMIndicatorQuery :=
      @ComputableInPolyTime.comp' (CNF ℕ × ℕ) (CNF ℕ) CLUMIndicatorQuery
        (encPair encCNF encUnary) encCNF encCLUMIndicatorQuery
        (fun ψ ↦ reductionQuery ψ k0 b0) (fun p ↦ clauseWeightTwoSAT p.1 p.2)
        (computableInPolyTime_reductionQuery k0 b0) computableInPolyTime_clauseWeightTwoSAT'
    exact ComputableInPolyTime.mapWithInput (by
      have hm := SAT.computableInPolyTime_length ComputableInPolyTime.id'
      fun_prop) hstep
  have hbound : ComputableInPolyTime bound encCNF encUnary := by
    have hv := SAT.computableInPolyTime_vars_length ComputableInPolyTime.id'
    have hm := SAT.computableInPolyTime_length ComputableInPolyTime.id'
    fun_prop
  have hcombine : ComputableInPolyTime combine (encPair encCNF (encList encNat)) encNat := by
    have hzip : ComputableInPolyTime (fun p : CNF ℕ × List ℕ ↦ p.2.zipIdx)
        (encPair encCNF (encList encNat)) (encList (encPair encNat encUnary)) :=
      (ComputableInPolyTime.zipIdx encNat).comp (ComputableInPolyTime.snd _ _)
    have hfst : ComputableInPolyTime (fun q : (CNF ℕ × List ℕ) × (ℕ × ℕ) ↦ q.1.1)
        (encPair (encPair encCNF (encList encNat)) (encPair encNat encUnary)) encCNF :=
      (ComputableInPolyTime.fst encCNF (encList encNat)).comp
        (ComputableInPolyTime.fst (encPair encCNF (encList encNat)) (encPair encNat encUnary))
    have hsnd : ComputableInPolyTime (fun q : (CNF ℕ × List ℕ) × (ℕ × ℕ) ↦ q.2.2)
        (encPair (encPair encCNF (encList encNat)) (encPair encNat encUnary)) encUnary :=
      (ComputableInPolyTime.snd encNat encUnary).comp
        (ComputableInPolyTime.snd (encPair encCNF (encList encNat)) (encPair encNat encUnary))
    have hcw : ComputableInPolyTime
        (fun q : (CNF ℕ × List ℕ) × (ℕ × ℕ) ↦ clauseWeightTwoSAT q.1.1 q.2.2)
        (encPair (encPair encCNF (encList encNat)) (encPair encNat encUnary)) encCNF :=
      @ComputableInPolyTime.comp' ((CNF ℕ × List ℕ) × (ℕ × ℕ)) (CNF ℕ × ℕ) (CNF ℕ)
        (encPair (encPair encCNF (encList encNat)) (encPair encNat encUnary))
        (encPair encCNF encUnary) encCNF
        (fun p ↦ clauseWeightTwoSAT p.1 p.2) (fun q ↦ (q.1.1, q.2.2))
        computableInPolyTime_clauseWeightTwoSAT' (hfst.prod hsnd)
    have hn' : ComputableInPolyTime
        (fun q : (CNF ℕ × List ℕ) × (ℕ × ℕ) ↦
          (toBooleanMarketCNF (clauseWeightTwoSAT q.1.1 q.2.2)).numVars)
        (encPair (encPair encCNF (encList encNat)) (encPair encNat encUnary)) encUnary :=
      @ComputableInPolyTime.comp' ((CNF ℕ × List ℕ) × (ℕ × ℕ)) (CNF ℕ) ℕ
        (encPair (encPair encCNF (encList encNat)) (encPair encNat encUnary)) encCNF encUnary
        CNF.numVars (fun q ↦ toBooleanMarketCNF (clauseWeightTwoSAT q.1.1 q.2.2))
        SAT.computableInPolyTime_numVars
        (@ComputableInPolyTime.comp' ((CNF ℕ × List ℕ) × (ℕ × ℕ)) (CNF ℕ) (CNF ℕ)
          (encPair (encPair encCNF (encList encNat)) (encPair encNat encUnary)) encCNF encCNF
          toBooleanMarketCNF (fun q ↦ clauseWeightTwoSAT q.1.1 q.2.2)
          computableInPolyTime_toBooleanMarketCNF hcw)
    have hpow : ComputableInPolyTime
        (fun q : (CNF ℕ × List ℕ) × (ℕ × ℕ) ↦
          2 ^ (3 * (toBooleanMarketCNF (clauseWeightTwoSAT q.1.1 q.2.2)).numVars + 1))
        (encPair (encPair encCNF (encList encNat)) (encPair encNat encUnary)) encNat :=
      ComputableInPolyTime.binary_two_pow.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hn')
          (ComputableInPolyTime.const 1))
    have hkr1 : ComputableInPolyTime
        (fun q : (CNF ℕ × List ℕ) × (ℕ × ℕ) ↦ q.2.1)
        (encPair (encPair encCNF (encList encNat)) (encPair encNat encUnary)) encNat :=
      (ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.snd _ _)
    have hstep : ComputableInPolyTime
        (fun q : (CNF ℕ × List ℕ) × (ℕ × ℕ) ↦
          2 ^ (3 * (toBooleanMarketCNF (clauseWeightTwoSAT q.1.1 q.2.2)).numVars + 1) / q.2.1)
        (encPair (encPair encCNF (encList encNat)) (encPair encNat encUnary)) encNat :=
      ComputableInPolyTime.binary_div.comp (hpow.prod hkr1)
    have hdec :
        ComputableInPolyTime decodeList (encPair encCNF (encList encNat)) (encList encNat) :=
      ComputableInPolyTime.mapWithInput hzip hstep
    exact computableInPolyTime_clauseWeightCombine'.comp
      ((ComputableInPolyTime.fst encCNF _).prod hdec)
  refine PolyTimeOracleProgram.of_batchNatBits queries bound combine
    hqueries hbound hcombine ?_ ?_
  · intro φ q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    rw [List.mem_range] at hr
    have hmem := clauseWeightTwoSAT_mem_TwoSAT φ r
    have hsz := (horacle hmem).2
    have hnv1 := numVars_toBooleanMarketCNF_le_of_twoCNF hmem.1
    have hnv2 := numVars_clauseWeightTwoSAT_le φ r
    have hlen := length_clauseWeightTwoSAT_le φ r
    have hmul : φ.length * (r + 1) ≤ φ.length * (φ.length + 1) :=
      Nat.mul_le_mul_left φ.length hr
    have hmul2 : 2 * (φ.length * (φ.length + 1)) = 2 * φ.length * (φ.length + 1) := by ring
    dsimp only [reductionQuery, bound] at hsz ⊢
    omega
  · intro φ
    have hmap : decodeList (φ, (queries φ).map oracle) =
        (List.range (φ.length + 1)).map fun r ↦ SharpTwoSAT (clauseWeightTwoSAT φ r) := by
      dsimp only [decodeList, queries]
      rw [List.map_map]
      have hzip : ((List.range (φ.length + 1)).map
          (oracle ∘ fun r ↦ reductionQuery (clauseWeightTwoSAT φ r) k0 b0)).zipIdx =
          (List.range (φ.length + 1)).map fun r ↦
            (oracle (reductionQuery (clauseWeightTwoSAT φ r) k0 b0), r) := by
        refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
        simp
      rw [hzip, List.map_map]
      refine List.map_congr_left fun r _ ↦ ?_
      simp only [Function.comp_apply]
      have h1 := (horacle (clauseWeightTwoSAT_mem_TwoSAT φ r)).1
      rw [reductionQuery_cnf] at h1
      rw [h1, ← SharpTwoSAT_clauseWeightTwoSAT φ r]
    change clauseWeightCombine (φ, decodeList (φ, (queries φ).map oracle)) = SharpSAT φ
    rw [hmap]
    exact clauseWeightCombine_spec φ

/-- **Algorithm 1 (`alg:reduction`, `main.tex:381-392`)**:
`#2-SAT` reduces in polynomial time via a counting Turing reduction (using at most one oracle
query) to the CLUM indicator-price oracle `clumIndicatorPriceApprox C₀ hC₀`. -/
theorem countingTuringReducible_SharpTwoSAT_clum {C₀ : ℝ} (hC₀ : 0 < C₀) :
    CountingTuringReducible encCNF encCLUMIndicatorQuery SharpTwoSAT
      (clumIndicatorPriceApprox C₀ hC₀) :=
  countingTuringReducible_SharpTwoSAT_of_oracle (clumIndicatorPriceApprox C₀ hC₀) (Nat.ceil C₀) 1
    fun hψ ↦ clumIndicatorPriceApprox_reductionQuery hC₀ (Nat.le_ceil C₀) hψ

/-- `#SAT` reduces in polynomial time via a counting Turing reduction to the CLUM indicator-price
oracle `clumIndicatorPriceApprox C₀ hC₀`. -/
theorem countingTuringReducible_SharpSAT_clum {C₀ : ℝ} (hC₀ : 0 < C₀) :
    CountingTuringReducible encCNF encCLUMIndicatorQuery SharpSAT
      (clumIndicatorPriceApprox C₀ hC₀) :=
  countingTuringReducible_SharpSAT_of_oracle (clumIndicatorPriceApprox C₀ hC₀) (Nat.ceil C₀) 1
    fun hψ ↦ clumIndicatorPriceApprox_reductionQuery hC₀ (Nat.le_ceil C₀) hψ

/-- **Section 2 Main Complexity Theorem** (`main.tex:354`, `395-397`):
For every initial reserve `C₀ > 0`, computing binary approximations of indicator prices in a
combinatorial CLUM market over distinct-variable 2-clauses (`k < 2 ^ n`) is `#P`-hard under
polynomial-time counting Turing reductions. -/
theorem clumIndicatorPriceApprox_countingTuringHard {C₀ : ℝ} (hC₀ : 0 < C₀) :
    CountingTuringHard encCLUMIndicatorQuery (clumIndicatorPriceApprox C₀ hC₀) :=
  CookLevin.SharpSAT_sharpPHard.trans_countingTuring (countingTuringReducible_SharpSAT_clum hC₀)

/-- Correctness of the CLUM reciprocal-floor oracle on `reductionQuery φ k0 b0` for any
`φ ∈ TwoSAT`. -/
theorem clumIndicatorInvPriceFloor_reductionQuery {φ : CNF ℕ} (k0 b0 : ℕ) (hφ : φ ∈ TwoSAT) :
    clumIndicatorInvPriceFloor (reductionQuery φ k0 b0) = φ.modelCount := by
  unfold clumIndicatorInvPriceFloor
  have hω : (reductionQuery φ k0 b0).1.1.1.eval
      ((reductionQuery φ k0 b0).1.1.1.extendAssignment
        (assignFromBits (reductionQuery φ k0 b0).1.1.1 (reductionQuery φ k0 b0).1.2.1)) = true :=
    reductionQuery_sat hφ k0 b0
  have hmc := modelCount_eq_floor_inv_clumPrice (C₀ := 1) one_pos
    (reductionQuery φ k0 b0).1.1.1 hω
  have hmc2 : (reductionQuery φ k0 b0).1.1.1.modelCount = φ.modelCount :=
    toBooleanMarketCNF_modelCount hφ.1
  rw [hmc2] at hmc
  simpa using hmc.symm

private theorem countingTuringReducible_SharpSAT_of_invOracle
    (oracle : CLUMIndicatorQuery → ℕ)
    (horacle : ∀ {ψ : CNF ℕ}, ψ ∈ TwoSAT →
      oracle (reductionQuery ψ 1 1) = ψ.modelCount) :
    CountingTuringReducible encCNF encCLUMIndicatorQuery SharpSAT oracle := by
  let queries (φ : CNF ℕ) : List CLUMIndicatorQuery :=
    (List.range (φ.length + 1)).map fun r ↦ reductionQuery (clauseWeightTwoSAT φ r) 1 1
  let bound (φ : CNF ℕ) : ℕ :=
    φ.vars.length + φ.length * (φ.length + 1) + 1
  have hqueries : ComputableInPolyTime queries encCNF (encList encCLUMIndicatorQuery) := by
    have hstep : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦ reductionQuery (clauseWeightTwoSAT p.1 p.2) 1 1)
        (encPair encCNF encUnary) encCLUMIndicatorQuery :=
      @ComputableInPolyTime.comp' (CNF ℕ × ℕ) (CNF ℕ) CLUMIndicatorQuery
        (encPair encCNF encUnary) encCNF encCLUMIndicatorQuery
        (fun ψ ↦ reductionQuery ψ 1 1) (fun p ↦ clauseWeightTwoSAT p.1 p.2)
        (computableInPolyTime_reductionQuery 1 1) computableInPolyTime_clauseWeightTwoSAT'
    exact ComputableInPolyTime.mapWithInput (by
      have hm := SAT.computableInPolyTime_length ComputableInPolyTime.id'
      fun_prop) hstep
  have hbound : ComputableInPolyTime bound encCNF encUnary := by
    have hv := SAT.computableInPolyTime_vars_length ComputableInPolyTime.id'
    have hm := SAT.computableInPolyTime_length ComputableInPolyTime.id'
    fun_prop
  refine PolyTimeOracleProgram.of_batchNatBits queries bound clauseWeightCombine
    hqueries hbound computableInPolyTime_clauseWeightCombine' ?_ ?_
  · intro φ q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    rw [List.mem_range] at hr
    rw [horacle (clauseWeightTwoSAT_mem_TwoSAT φ r), ← SharpTwoSAT_clauseWeightTwoSAT φ r]
    exact size_SharpTwoSAT_clauseWeightTwoSAT_le (by omega)
  · intro φ
    have hmap : (queries φ).map oracle =
        (List.range (φ.length + 1)).map fun r ↦ SharpTwoSAT (clauseWeightTwoSAT φ r) := by
      rw [List.map_map]
      refine List.map_congr_left fun r _ ↦ ?_
      simp only [Function.comp_apply, horacle (clauseWeightTwoSAT_mem_TwoSAT φ r),
        SharpTwoSAT_clauseWeightTwoSAT]
    rw [hmap]
    exact clauseWeightCombine_spec φ

/-- Computing indicator-price reciprocal floors in a combinatorial CLUM market over
distinct-variable 2-clauses (`k < 2 ^ n`) is `#P`-hard under polynomial-time counting Turing
reductions. -/
theorem clumIndicatorInvPriceFloor_countingTuringHard :
    CountingTuringHard encCLUMIndicatorQuery clumIndicatorInvPriceFloor :=
  CookLevin.SharpSAT_sharpPHard.trans_countingTuring
    (countingTuringReducible_SharpSAT_of_invOracle clumIndicatorInvPriceFloor
      fun hψ ↦ clumIndicatorInvPriceFloor_reductionQuery 1 1 hψ)

end CLUMHardness

section GeneralCUMM

/-- Multiplicativity of `(φ')⁻¹` on `(0, ∞)` implies `φ'(a / b) = φ'(a) / φ'(b)` for `a, b > 0`
(`main.tex:461`, `502`). -/
theorem cumm_deriv_div {φ' invφ' : ℝ → ℝ}
    (hφ'_pos : ∀ x, 0 < x → 0 < φ' x)
    (hleft : ∀ x, 0 < x → invφ' (φ' x) = x)
    (hright : ∀ y, 0 < y → φ' (invφ' y) = y)
    (hmul : ∀ x y, 0 < x → 0 < y → invφ' (x * y) = invφ' x * invφ' y)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    φ' (a / b) = φ' a / φ' b := by
  have hfa : 0 < φ' a := hφ'_pos a ha
  have hfb : 0 < φ' b := hφ'_pos b hb
  have hdiv_pos : 0 < φ' a / φ' b := div_pos hfa hfb
  have hprod : invφ' (φ' a / φ' b) * invφ' (φ' b) = invφ' (φ' a) := by
    rw [← hmul _ _ hdiv_pos hfb, div_mul_cancel₀ _ (ne_of_gt hfb)]
  rw [hleft a ha, hleft b hb] at hprod
  have hinv_eq : invφ' (φ' a / φ' b) = a / b := by
    rw [eq_div_iff (ne_of_gt hb)]
    exact hprod
  rw [← hinv_eq, hright _ hdiv_pos]

/-- Under conditions (2)–(3) of Section 2.3 (`main.tex:460-461`), `invφ' 1 = 1` and
`1 < invφ' ((2 : ℝ) ^ n)⁻¹` holds automatically for every `n ≥ 1`. -/
theorem cumm_one_lt_inv_deriv_inv_two_pow {φ' invφ' : ℝ → ℝ}
    (hφ'_anti : StrictAntiOn φ' (Set.Ioi 0))
    (hinv_pos : ∀ y, 0 < y → 0 < invφ' y)
    (hright : ∀ y, 0 < y → φ' (invφ' y) = y)
    (hmul : ∀ x y, 0 < x → 0 < y → invφ' (x * y) = invφ' x * invφ' y)
    {n : ℕ} (hn : 0 < n) :
    1 < invφ' ((2 : ℝ) ^ n)⁻¹ := by
  have h1_eq : invφ' 1 = 1 := by
    have h1 := hmul 1 1 one_pos one_pos
    rw [one_mul] at h1
    have hpos := hinv_pos 1 one_pos
    nlinarith
  have hinv_lt : ((2 : ℝ) ^ n)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    exact Or.inr (one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hn))
  have hpos : 0 < ((2 : ℝ) ^ n)⁻¹ := by positivity
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have := hright _ hpos
    rw [heq, ← h1_eq, hright 1 one_pos] at this
    linarith
  · have := hφ'_anti (hinv_pos _ hpos) one_pos hlt
    rw [hright _ hpos, ← h1_eq, hright 1 one_pos] at this
    linarith

private theorem continuousOn_of_hasDerivAt {φ φ' : ℝ → ℝ}
    (hderiv : ∀ x, 0 < x → HasDerivAt φ (φ' x) x) :
    ContinuousOn φ (Set.Ioi 0) :=
  fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt

private theorem strictMonoOn_of_hasDerivAt_pos {φ φ' : ℝ → ℝ}
    (hderiv : ∀ x, 0 < x → HasDerivAt φ (φ' x) x)
    (hφ'_pos : ∀ x, 0 < x → 0 < φ' x) :
    StrictMonoOn φ (Set.Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_of_hasDerivAt hderiv) fun x hx ↦ by
    have hx' : 0 < x := by simpa [interior_Ioi] using hx
    rw [(hderiv x hx').deriv]
    exact hφ'_pos x hx'

/-- Analogue of Lemma `lemma:notallC` for a general strictly increasing symmetric CUMM
(`main.tex:509`): `C - k * q < C₀` whenever `0 < q` and `φ` has a falsifying assignment. -/
theorem cummCost_sub_mul_lt {φ : ℝ → ℝ} (hmono : StrictMonoOn φ (Set.Ioi 0))
    {C₀ q C : ℝ} (hC₀ : 0 < C₀) (hq : 0 < q) (φf : CNF ℕ)
    (hC_gt : ∀ τ, cnfShareVec φf q τ < C)
    (hinv : cummUtility φ (cnfShareVec φf q) C = φ C₀)
    (hunsat : ∃ τ : φf.vars.toFinset → Bool, φf.eval (φf.extendAssignment τ) = false) :
    C - (φf.length : ℝ) * q < C₀ := by
  by_contra hge
  push Not at hge
  have hC_ge : ∀ τ, C₀ ≤ C - cnfShareVec φf q τ := fun τ ↦ by
    have := cnfShareVec_le φf (le_of_lt hq) τ
    linarith
  obtain ⟨τ₀, hτ₀⟩ := hunsat
  have hC_strict : C₀ < C - cnfShareVec φf q τ₀ := by
    have := cnfShareVec_le_pred_of_unsat (le_of_lt hq) hτ₀
    linarith
  have hN : (0 : ℝ) < Fintype.card (φf.vars.toFinset → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_gt : ∑ _τ : φf.vars.toFinset → Bool, φ C₀ <
      ∑ τ : φf.vars.toFinset → Bool, φ (C - cnfShareVec φf q τ) := by
    refine Finset.sum_lt_sum
      (fun τ _ ↦ hmono.monotoneOn hC₀ (sub_pos.mpr (hC_gt τ)) (hC_ge τ))
      ⟨τ₀, Finset.mem_univ τ₀, hmono hC₀ (sub_pos.mpr (hC_gt τ₀)) hC_strict⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_gt
  rw [cummUtility_eq] at hinv
  have hN_ne : (Fintype.card (φf.vars.toFinset → Bool) : ℝ) ≠ 0 := ne_of_gt hN
  have hsum_eq : ∑ τ : φf.vars.toFinset → Bool, φ (C - cnfShareVec φf q τ) =
      (Fintype.card (φf.vars.toFinset → Bool) : ℝ) * φ C₀ := by
    calc ∑ τ : φf.vars.toFinset → Bool, φ (C - cnfShareVec φf q τ)
        = (Fintype.card (φf.vars.toFinset → Bool) : ℝ) *
            ((Fintype.card (φf.vars.toFinset → Bool) : ℝ)⁻¹ *
              ∑ τ : φf.vars.toFinset → Bool, φ (C - cnfShareVec φf q τ)) := by
          rw [mul_inv_cancel_left₀ hN_ne]
      _ = (Fintype.card (φf.vars.toFinset → Bool) : ℝ) * φ C₀ := by rw [hinv]
  linarith

/-- Gap property for Section 2.3 (`main.tex:456-515`): for any `q ≥ C₀ * (invφ' (1 / 2^n) - 1)`,
any cost `C > max_τ q_τ` satisfying the CUMM invariant, and any satisfying assignment `ω`,
`p_ω = cummPrice φ' (cnfShareVec φf q) C ω` satisfies `0 < p_ω ≤ 1` and
`|M| ≤ 1 / p_ω < |M| + 1 - 2 ^ (-n)` (or `|M| = 1 / p_ω = 2 ^ n`). -/
theorem cummPrice_inv_gap {φ φ' invφ' : ℝ → ℝ}
    (hmono : StrictMonoOn φ (Set.Ioi 0))
    (hφ'_pos : ∀ x, 0 < x → 0 < φ' x)
    (hφ'_anti : StrictAntiOn φ' (Set.Ioi 0))
    (hinv_pos : ∀ y, 0 < y → 0 < invφ' y)
    (hleft : ∀ x, 0 < x → invφ' (φ' x) = x)
    (hright : ∀ y, 0 < y → φ' (invφ' y) = y)
    (hmul : ∀ x y, 0 < x → 0 < y → invφ' (x * y) = invφ' x * invφ' y)
    {C₀ q C : ℝ} (hC₀ : 0 < C₀) (φf : CNF ℕ)
    (hcond4 : 0 < φf.numVars → 1 < invφ' ((2 : ℝ) ^ φf.numVars)⁻¹)
    (hq_ge : C₀ * (invφ' ((2 : ℝ) ^ φf.numVars)⁻¹ - 1) ≤ q)
    (hC_gt : ∀ τ, cnfShareVec φf q τ < C)
    (hinv_eq : cummUtility φ (cnfShareVec φf q) C = φ C₀)
    {ω : φf.vars.toFinset → Bool} (hω : φf.eval (φf.extendAssignment ω) = true) :
    let p := cummPrice φ' (cnfShareVec φf q) C ω
    0 < p ∧ p ≤ 1 ∧ (φf.modelCount : ℝ) ≤ p⁻¹ ∧
      (((φf.modelCount : ℝ) = (2 : ℝ) ^ φf.numVars ∧ p⁻¹ = (2 : ℝ) ^ φf.numVars) ∨
        (φf.modelCount + 1 ≤ 2 ^ φf.numVars ∧
          p⁻¹ < (φf.modelCount : ℝ) + 1 - ((2 : ℝ) ^ φf.numVars)⁻¹)) := by
  classical
  set n : ℕ := φf.numVars
  set M : Finset (φf.vars.toFinset → Bool) :=
    Finset.univ.filter fun τ ↦ φf.eval (φf.extendAssignment τ) = true
  have hM_card : M.card = φf.modelCount := rfl
  have hcard_univ : Fintype.card (φf.vars.toFinset → Bool) = 2 ^ n := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, n, CNF.numVars]
  have hqω : cnfShareVec φf q ω = (φf.length : ℝ) * q := cnfShareVec_eq_of_sat q hω
  have hdiffω_pos : 0 < C - (φf.length : ℝ) * q := by rw [← hqω]; exact sub_pos.mpr (hC_gt ω)
  have hφ'ω_pos : 0 < φ' (C - (φf.length : ℝ) * q) := hφ'_pos _ hdiffω_pos
  have hinv : (cummPrice φ' (cnfShareVec φf q) C ω)⁻¹ =
      (M.card : ℝ) +
        ∑ τ ∈ Mᶜ, φ' (C - cnfShareVec φf q τ) / φ' (C - (φf.length : ℝ) * q) := by
    rw [inv_cummPrice_eq]
    have hsplit := (Finset.sum_add_sum_compl M
      (fun τ ↦ φ' (C - cnfShareVec φf q τ) / φ' (C - cnfShareVec φf q ω))).symm
    rw [hsplit]
    congr 1
    · calc ∑ τ ∈ M, φ' (C - cnfShareVec φf q τ) / φ' (C - cnfShareVec φf q ω)
          = ∑ _τ ∈ M, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun τ hτ ↦ ?_
            have hτ_sat : φf.eval (φf.extendAssignment τ) = true := (Finset.mem_filter.mp hτ).2
            rw [hqω, cnfShareVec_eq_of_sat q hτ_sat, div_self (ne_of_gt hφ'ω_pos)]
        _ = (M.card : ℝ) := by simp
    · refine Finset.sum_congr rfl fun τ _ ↦ by rw [hqω]
  set rem : ℝ := ∑ τ ∈ Mᶜ, φ' (C - cnfShareVec φf q τ) / φ' (C - (φf.length : ℝ) * q)
  have hrem_nonneg : 0 ≤ rem := Finset.sum_nonneg fun τ _ ↦
    div_nonneg (le_of_lt (hφ'_pos _ (sub_pos.mpr (hC_gt τ)))) (le_of_lt hφ'ω_pos)
  have hp_pos : 0 < cummPrice φ' (cnfShareVec φf q) C ω :=
    cummPrice_pos (fun τ ↦ hφ'_pos _ (sub_pos.mpr (hC_gt τ))) ω
  have hp_le_one : cummPrice φ' (cnfShareVec φf q) C ω ≤ 1 :=
    cummPrice_le_one (fun τ ↦ le_of_lt (hφ'_pos _ (sub_pos.mpr (hC_gt τ)))) ω
  refine ⟨hp_pos, hp_le_one, by rw [hinv, ← hM_card]; linarith, ?_⟩
  by_cases hMc : Mᶜ = ∅
  · left
    have hM_univ : M = Finset.univ := by
      ext τ
      refine ⟨fun _ ↦ Finset.mem_univ τ, fun _ ↦ ?_⟩
      by_contra hnot
      have hmem : τ ∈ Mᶜ := Finset.mem_compl.mpr hnot
      rw [hMc] at hmem
      exact Finset.notMem_empty τ hmem
    have hM2n : M.card = 2 ^ n := by rw [hM_univ, Finset.card_univ, hcard_univ]
    have hrem0 : rem = 0 := by simp [rem, hMc]
    rw [← hM_card, hM2n, hinv, hrem0, add_zero]
    exact ⟨by push_cast; rfl, by rw [hM2n]; push_cast; rfl⟩
  · right
    obtain ⟨τ₀, hτ₀_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hMc
    have hτ₀_unsat : φf.eval (φf.extendAssignment τ₀) = false :=
      Bool.eq_false_iff.mpr (by simpa [M, Finset.mem_filter] using Finset.mem_compl.mp hτ₀_mem)
    have hn_pos : 0 < n := by
      by_contra hn0
      push Not at hn0
      have hcard1 : Fintype.card (φf.vars.toFinset → Bool) = 1 := by
        rw [hcard_univ, Nat.le_zero.mp hn0]; simp
      have : Subsingleton (φf.vars.toFinset → Bool) :=
        Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
      have heq : τ₀ = ω := Subsingleton.elim τ₀ ω
      rw [heq] at hτ₀_unsat
      exact Bool.false_ne_true (hτ₀_unsat.symm.trans hω)
    have hgt1 : 1 < invφ' ((2 : ℝ) ^ n)⁻¹ := hcond4 hn_pos
    have hq_pos : 0 < q := lt_of_lt_of_le (mul_pos hC₀ (sub_pos.mpr hgt1)) hq_ge
    have hdiff_lt_C₀ : C - (φf.length : ℝ) * q < C₀ :=
      cummCost_sub_mul_lt hmono hC₀ hq_pos φf hC_gt hinv_eq ⟨τ₀, hτ₀_unsat⟩
    have hterm_le : ∀ τ ∈ Mᶜ,
        φ' (C - cnfShareVec φf q τ) / φ' (C - (φf.length : ℝ) * q) ≤
          φ' (C - ((φf.length : ℝ) - 1) * q) / φ' (C - (φf.length : ℝ) * q) := by
      intro τ hτ
      have hτ_unsat : φf.eval (φf.extendAssignment τ) = false :=
        Bool.eq_false_iff.mpr (by simpa [M, Finset.mem_filter] using Finset.mem_compl.mp hτ)
      have hqτ := cnfShareVec_le_pred_of_unsat (le_of_lt hq_pos) hτ_unsat
      have hle_arg : C - ((φf.length : ℝ) - 1) * q ≤ C - cnfShareVec φf q τ := by linarith
      have hpos_arg : 0 < C - ((φf.length : ℝ) - 1) * q := by linarith
      exact div_le_div_of_nonneg_right
        (hφ'_anti.antitoneOn hpos_arg (sub_pos.mpr (hC_gt τ)) hle_arg)
        (le_of_lt hφ'ω_pos)
    have harg_pos : 0 < C - ((φf.length : ℝ) - 1) * q := by linarith
    have hratio_gt : invφ' ((2 : ℝ) ^ n)⁻¹ <
        (C - ((φf.length : ℝ) - 1) * q) / (C - (φf.length : ℝ) * q) := by
      rw [lt_div_iff₀ hdiffω_pos]
      nlinarith
    have hfrac_lt : φ' (C - ((φf.length : ℝ) - 1) * q) / φ' (C - (φf.length : ℝ) * q) <
        ((2 : ℝ) ^ n)⁻¹ := by
      rw [← cumm_deriv_div hφ'_pos hleft hright hmul harg_pos hdiffω_pos]
      have h2n_inv_pos : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
      calc φ' ((C - ((φf.length : ℝ) - 1) * q) / (C - (φf.length : ℝ) * q))
          < φ' (invφ' ((2 : ℝ) ^ n)⁻¹) :=
            hφ'_anti (hinv_pos _ h2n_inv_pos) (div_pos harg_pos hdiffω_pos) hratio_gt
        _ = ((2 : ℝ) ^ n)⁻¹ := hright _ h2n_inv_pos
    have hMc_pos_nat : 0 < Mᶜ.card := (Finset.nonempty_iff_ne_empty.mpr hMc).card_pos
    have hM_plus : φf.modelCount + 1 ≤ 2 ^ n := by
      rw [← hM_card, ← hcard_univ]
      have hsum := Finset.card_add_card_compl M
      omega
    have hcard_le : (Mᶜ.card : ℝ) ≤ (2 : ℝ) ^ n - 1 := by
      have h1 : M.card + Mᶜ.card = 2 ^ n := by
        rw [← hcard_univ]; exact Finset.card_add_card_compl M
      have hM_ge : 1 ≤ M.card :=
        Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩⟩
      have hle : Mᶜ.card ≤ 2 ^ n - 1 := by omega
      have h2n_one : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
      calc (Mᶜ.card : ℝ) ≤ ((2 ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast hle
        _ = (2 : ℝ) ^ n - 1 := by rw [Nat.cast_sub h2n_one]; push_cast; rfl
    have hMc_pos : (0 : ℝ) < Mᶜ.card := Nat.cast_pos.mpr hMc_pos_nat
    have hrem_lt : rem < 1 - ((2 : ℝ) ^ n)⁻¹ := by
      calc rem ≤ ∑ _τ ∈ Mᶜ,
              φ' (C - ((φf.length : ℝ) - 1) * q) / φ' (C - (φf.length : ℝ) * q) :=
            Finset.sum_le_sum hterm_le
        _ = (Mᶜ.card : ℝ) *
              (φ' (C - ((φf.length : ℝ) - 1) * q) / φ' (C - (φf.length : ℝ) * q)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ < (Mᶜ.card : ℝ) * ((2 : ℝ) ^ n)⁻¹ := mul_lt_mul_of_pos_left hfrac_lt hMc_pos
        _ ≤ ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n)⁻¹ :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 1 - ((2 : ℝ) ^ n)⁻¹ := by
            rw [sub_mul, mul_inv_cancel₀ (by positivity), one_mul]
    refine ⟨hM_plus, ?_⟩
    rw [hinv, ← hM_card]
    linarith

/-- **Section 2.3 General Complexity Proposition (Counting Identity)** (`main.tex:456-515`):
For any additively separable symmetric CUMM whose utility `φ` and strictly decreasing positive
marginal utility `φ'` satisfy conditions (1)–(4), setting
`q = C₀ * (invφ' (1 / 2^n) - 1)`, for any cost `C > max_τ q_τ` satisfying the CUMM invariant and
any satisfying assignment `ω` of `φf`, the number of solutions `φf.modelCount` equals `⌊1 / p_ω⌋`.
-/
theorem modelCount_eq_floor_inv_cummPrice {φ φ' invφ' : ℝ → ℝ}
    (hmono : StrictMonoOn φ (Set.Ioi 0))
    (hφ'_pos : ∀ x, 0 < x → 0 < φ' x)
    (hφ'_anti : StrictAntiOn φ' (Set.Ioi 0))
    (hinv_pos : ∀ y, 0 < y → 0 < invφ' y)
    (hleft : ∀ x, 0 < x → invφ' (φ' x) = x)
    (hright : ∀ y, 0 < y → φ' (invφ' y) = y)
    (hmul : ∀ x y, 0 < x → 0 < y → invφ' (x * y) = invφ' x * invφ' y)
    {C₀ C : ℝ} (hC₀ : 0 < C₀) (φf : CNF ℕ)
    (hcond4 : 0 < φf.numVars → 1 < invφ' ((2 : ℝ) ^ φf.numVars)⁻¹)
    (hC_gt : ∀ τ, cnfShareVec φf (C₀ * (invφ' ((2 : ℝ) ^ φf.numVars)⁻¹ - 1)) τ < C)
    (hinv_eq : cummUtility φ (cnfShareVec φf (C₀ * (invφ' ((2 : ℝ) ^ φf.numVars)⁻¹ - 1))) C = φ C₀)
    {ω : φf.vars.toFinset → Bool} (hω : φf.eval (φf.extendAssignment ω) = true) :
    φf.modelCount = Nat.floor
      (cummPrice φ' (cnfShareVec φf (C₀ * (invφ' ((2 : ℝ) ^ φf.numVars)⁻¹ - 1))) C ω)⁻¹ := by
  obtain ⟨hp_pos, _, hM_le, hgap⟩ := cummPrice_inv_gap hmono hφ'_pos hφ'_anti hinv_pos hleft hright
    hmul hC₀ φf hcond4 le_rfl hC_gt hinv_eq hω
  have hlt1 : (cummPrice φ' (cnfShareVec φf
      (C₀ * (invφ' ((2 : ℝ) ^ φf.numVars)⁻¹ - 1))) C ω)⁻¹ < (φf.modelCount : ℝ) + 1 := by
    rcases hgap with ⟨hM2, hp2⟩ | ⟨_, hp_lt⟩
    · linarith
    · have : (0 : ℝ) < ((2 : ℝ) ^ φf.numVars)⁻¹ := by positivity
      linarith
  symm
  rw [Nat.floor_eq_iff (inv_nonneg.mpr (le_of_lt hp_pos))]
  exact ⟨hM_le, hlt1⟩

/-- The general CUMM indicator-price dyadic-approximation oracle (`main.tex:456-515`):
given market parameters `(C₀, φ, φ')` (where `φ'` is the derivative of `φ` on `(0, ∞)` and `φ`
satisfies the Inada condition for global cost existence) and a Boolean betting market query
`(φf, q, bits, prec)`, returns `⌊2 ^ prec * p_ω⌋`. -/
noncomputable def cummIndicatorPriceApprox (C₀ : ℝ) (hC₀ : 0 < C₀) (φ φ' : ℝ → ℝ)
    (hderiv : ∀ x, 0 < x → HasDerivAt φ (φ' x) x)
    (hinada : Tendsto φ (𝓝[>] 0) atBot)
    (hφ'_pos : ∀ x, 0 < x → 0 < φ' x)
    (query : CLUMIndicatorQuery) : ℕ :=
  let φf := query.1.1.1
  let q : ℝ := (query.1.1.2.1 : ℝ)
  let bits := query.1.2.1
  let prec := query.1.2.2
  let hmono := strictMonoOn_of_hasDerivAt_pos hderiv hφ'_pos
  let hcont := continuousOn_of_hasDerivAt hderiv
  let C := (existsUnique_cummCost hmono hcont hinada hC₀ (cnfShareVec φf q)).choose
  let ω := assignFromBits φf bits
  Nat.floor ((2 : ℝ) ^ prec * cummPrice φ' (cnfShareVec φf q) C ω)

private theorem inv_deriv_pow_le {invφ' : ℝ → ℝ}
    (hinv_pos : ∀ y, 0 < y → 0 < invφ' y)
    (hmul : ∀ x y, 0 < x → 0 < y → invφ' (x * y) = invφ' x * invφ' y)
    {b0 : ℕ} (hb0 : invφ' (2⁻¹) ≤ (2 : ℝ) ^ b0) :
    ∀ n : ℕ, invφ' ((2 : ℝ) ^ n)⁻¹ ≤ (2 : ℝ) ^ (b0 * n) := by
  intro n
  induction n with
  | zero =>
    simp only [pow_zero, inv_one, mul_zero]
    have h1 : invφ' 1 = 1 := by
      have h := hmul 1 1 one_pos one_pos
      rw [one_mul] at h
      have hp := hinv_pos 1 one_pos
      nlinarith
    linarith
  | succ n ih =>
    have hinv_eq : ((2 : ℝ) ^ (n + 1))⁻¹ = ((2 : ℝ) ^ n)⁻¹ * 2⁻¹ := by
      rw [pow_succ, mul_inv]
    rw [hinv_eq, hmul _ _ (by positivity) (by norm_num),
      show b0 * (n + 1) = b0 * n + b0 by ring, pow_add]
    exact mul_le_mul ih hb0 (le_of_lt (hinv_pos _ (by norm_num))) (by positivity)

private theorem cummIndicatorPriceApprox_helper {C₀ : ℝ} (hC₀ : 0 < C₀)
    {φ φ' invφ' : ℝ → ℝ}
    (hderiv : ∀ x, 0 < x → HasDerivAt φ (φ' x) x)
    (hinada : Tendsto φ (𝓝[>] 0) atBot)
    (hφ'_pos : ∀ x, 0 < x → 0 < φ' x)
    (hφ'_anti : StrictAntiOn φ' (Set.Ioi 0))
    (hinv_pos : ∀ y, 0 < y → 0 < invφ' y)
    (hleft : ∀ x, 0 < x → invφ' (φ' x) = x)
    (hright : ∀ y, 0 < y → φ' (invφ' y) = y)
    (hmul : ∀ x y, 0 < x → 0 < y → invφ' (x * y) = invφ' x * invφ' y)
    (φ'f : CNF ℕ) (q : ℝ)
    (hq_ge : C₀ * (invφ' ((2 : ℝ) ^ φ'f.numVars)⁻¹ - 1) ≤ q)
    {ω : φ'f.vars.toFinset → Bool} (hω : φ'f.eval (φ'f.extendAssignment ω) = true) :
    let hmono := strictMonoOn_of_hasDerivAt_pos hderiv hφ'_pos
    let hcont := continuousOn_of_hasDerivAt hderiv
    let C := (existsUnique_cummCost hmono hcont hinada hC₀ (cnfShareVec φ'f q)).choose
    let res := Nat.floor ((2 : ℝ) ^ (3 * φ'f.numVars + 1) * cummPrice φ' (cnfShareVec φ'f q) C ω)
    2 ^ (3 * φ'f.numVars + 1) / res = φ'f.modelCount ∧ res.size ≤ 3 * φ'f.numVars + 2 := by
  have hmono : StrictMonoOn φ (Set.Ioi 0) := strictMonoOn_of_hasDerivAt_pos hderiv hφ'_pos
  have hcont : ContinuousOn φ (Set.Ioi 0) := continuousOn_of_hasDerivAt hderiv
  set hex := existsUnique_cummCost hmono hcont hinada hC₀ (cnfShareVec φ'f q)
  have hC_gt : ∀ τ, cnfShareVec φ'f q τ < hex.choose :=
    fun τ ↦ (le_maxShares _ τ).trans_lt hex.choose_spec.1.1
  have hC_eq : cummUtility φ (cnfShareVec φ'f q) hex.choose = φ C₀ := hex.choose_spec.1.2
  have hcond4 : 0 < φ'f.numVars → 1 < invφ' ((2 : ℝ) ^ φ'f.numVars)⁻¹ :=
    fun hn ↦ cumm_one_lt_inv_deriv_inv_two_pow hφ'_anti hinv_pos hright hmul hn
  obtain ⟨hp_pos, hp_le, hM_le, hgap⟩ := cummPrice_inv_gap hmono hφ'_pos hφ'_anti hinv_pos
    hleft hright hmul hC₀ φ'f hcond4 hq_ge hC_gt hC_eq hω
  refine ⟨div_floor_two_pow_mul_eq hp_pos hM_le hgap, ?_⟩
  simpa [show 3 * φ'f.numVars + 1 + 1 = 3 * φ'f.numVars + 2 by omega] using
    size_floor_two_pow_mul_le (le_of_lt hp_pos) hp_le (3 * φ'f.numVars + 1)

/-- **Section 2.3 General Complexity Proposition (`#P`-hardness)** (`main.tex:456-515`):
For any `C₀ > 0` and any additively separable symmetric CUMM whose utility `φ` and true derivative
`φ'` (`∀ x > 0, HasDerivAt φ (φ' x) x`) satisfy conditions (1)–(4) and the Inada boundary
condition `Tendsto φ (𝓝[>] 0) atBot`, computing dyadic approximations of indicator prices over
distinct-variable 2-CNFs (`k < 2 ^ n`) is `#P`-hard under polynomial-time counting Turing
reductions. -/
theorem cummIndicatorPriceApprox_countingTuringHard {C₀ : ℝ} (hC₀ : 0 < C₀)
    {φ φ' invφ' : ℝ → ℝ}
    (hderiv : ∀ x, 0 < x → HasDerivAt φ (φ' x) x)
    (hinada : Tendsto φ (𝓝[>] 0) atBot)
    (hφ'_pos : ∀ x, 0 < x → 0 < φ' x)
    (hφ'_anti : StrictAntiOn φ' (Set.Ioi 0))
    (hinv_pos : ∀ y, 0 < y → 0 < invφ' y)
    (hleft : ∀ x, 0 < x → invφ' (φ' x) = x)
    (hright : ∀ y, 0 < y → φ' (invφ' y) = y)
    (hmul : ∀ x y, 0 < x → 0 < y → invφ' (x * y) = invφ' x * invφ' y) :
    CountingTuringHard encCLUMIndicatorQuery
      (cummIndicatorPriceApprox C₀ hC₀ φ φ' hderiv hinada hφ'_pos) := by
  set k0 : ℕ := Nat.ceil C₀
  set b0 : ℕ := Nat.clog 2 (Nat.ceil (invφ' (2⁻¹)))
  have hb0_le : invφ' (2⁻¹) ≤ (2 : ℝ) ^ b0 := by
    have h1 : invφ' (2⁻¹) ≤ (Nat.ceil (invφ' (2⁻¹)) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (invφ' (2⁻¹)) ≤ 2 ^ b0 := Nat.le_pow_clog (by norm_num) _
    exact h1.trans (by exact_mod_cast h2)
  have hinv_one : invφ' 1 = 1 := by
    have h := hmul 1 1 one_pos one_pos
    rw [one_mul] at h
    have hp := hinv_pos 1 one_pos
    nlinarith
  refine CookLevin.SharpSAT_sharpPHard.trans_countingTuring
    (countingTuringReducible_SharpSAT_of_oracle
      (cummIndicatorPriceApprox C₀ hC₀ φ φ' hderiv hinada hφ'_pos) k0 b0 ?_)
  intro ψ hψ
  have hω : (reductionQuery ψ k0 b0).1.1.1.eval
      ((reductionQuery ψ k0 b0).1.1.1.extendAssignment
        (assignFromBits (reductionQuery ψ k0 b0).1.1.1 (reductionQuery ψ k0 b0).1.2.1)) = true :=
    reductionQuery_sat hψ k0 b0
  have hq_ge : C₀ * (invφ' ((2 : ℝ) ^ (reductionQuery ψ k0 b0).1.1.1.numVars)⁻¹ - 1) ≤
      ((reductionQuery ψ k0 b0).1.1.2.1 : ℝ) := by
    have hk0 : C₀ ≤ (k0 : ℝ) := Nat.le_ceil C₀
    have hinv_le : invφ' ((2 : ℝ) ^ (reductionQuery ψ k0 b0).1.1.1.numVars)⁻¹ ≤
        (2 : ℝ) ^ (b0 * (reductionQuery ψ k0 b0).1.1.1.numVars) :=
      inv_deriv_pow_le hinv_pos hmul hb0_le (reductionQuery ψ k0 b0).1.1.1.numVars
    have hsub_le : invφ' ((2 : ℝ) ^ (reductionQuery ψ k0 b0).1.1.1.numVars)⁻¹ - 1 ≤
        (2 : ℝ) ^ (b0 * (reductionQuery ψ k0 b0).1.1.1.numVars) := by linarith
    have hsub_nonneg : 0 ≤ invφ' ((2 : ℝ) ^ (reductionQuery ψ k0 b0).1.1.1.numVars)⁻¹ - 1 := by
      by_cases hn0 : (reductionQuery ψ k0 b0).1.1.1.numVars = 0
      · rw [hn0, pow_zero, inv_one, hinv_one]; linarith
      · have hgt1 := cumm_one_lt_inv_deriv_inv_two_pow hφ'_anti hinv_pos hright hmul
          (Nat.pos_of_ne_zero hn0)
        linarith
    change _ ≤ (((k0 * 2 ^ (b0 * (reductionQuery ψ k0 b0).1.1.1.numVars) : ℕ) : ℚ) : ℝ)
    rw [nat_rat_real_mul_two_pow]
    exact mul_le_mul hk0 hsub_le hsub_nonneg (by positivity)
  have h := cummIndicatorPriceApprox_helper hC₀ hderiv hinada hφ'_pos hφ'_anti hinv_pos hleft
    hright hmul (reductionQuery ψ k0 b0).1.1.1 ((reductionQuery ψ k0 b0).1.1.2.1 : ℝ) hq_ge hω
  have hmc : (reductionQuery ψ k0 b0).1.1.1.modelCount = ψ.modelCount :=
    toBooleanMarketCNF_modelCount hψ.1
  rw [hmc] at h
  exact h

/-- The general CUMM indicator-price reciprocal-floor oracle (using `C₀ = 1` and the unique CUMM
cost guaranteed by the Inada boundary condition, with `φ'` linked to `φ` via `HasDerivAt`). -/
noncomputable def cummIndicatorInvPriceFloor (φ φ' invφ' : ℝ → ℝ)
    (hderiv : ∀ x, 0 < x → HasDerivAt φ (φ' x) x)
    (hinada : Tendsto φ (𝓝[>] 0) atBot)
    (hφ'_pos : ∀ x, 0 < x → 0 < φ' x)
    (query : CLUMIndicatorQuery) : ℕ :=
  let φf := query.1.1.1
  let q := invφ' ((2 : ℝ) ^ φf.numVars)⁻¹ - 1
  let hmono := strictMonoOn_of_hasDerivAt_pos hderiv hφ'_pos
  let hcont := continuousOn_of_hasDerivAt hderiv
  let C := (existsUnique_cummCost hmono hcont hinada one_pos (cnfShareVec φf q)).choose
  let ω := assignFromBits φf query.1.2.1
  Nat.floor (cummPrice φ' (cnfShareVec φf q) C ω)⁻¹

/-- Computing indicator-price reciprocal floors in an additively separable symmetric CUMM over
distinct-variable 2-clauses (`k < 2 ^ n`) is `#P`-hard under polynomial-time counting Turing
reductions. -/
theorem cummIndicatorInvPriceFloor_countingTuringHard {φ φ' invφ' : ℝ → ℝ}
    (hderiv : ∀ x, 0 < x → HasDerivAt φ (φ' x) x)
    (hinada : Tendsto φ (𝓝[>] 0) atBot)
    (hφ'_pos : ∀ x, 0 < x → 0 < φ' x)
    (hφ'_anti : StrictAntiOn φ' (Set.Ioi 0))
    (hinv_pos : ∀ y, 0 < y → 0 < invφ' y)
    (hleft : ∀ x, 0 < x → invφ' (φ' x) = x)
    (hright : ∀ y, 0 < y → φ' (invφ' y) = y)
    (hmul : ∀ x y, 0 < x → 0 < y → invφ' (x * y) = invφ' x * invφ' y) :
    CountingTuringHard encCLUMIndicatorQuery
      (cummIndicatorInvPriceFloor φ φ' invφ' hderiv hinada hφ'_pos) := by
  refine CookLevin.SharpSAT_sharpPHard.trans_countingTuring
    (countingTuringReducible_SharpSAT_of_invOracle
      (cummIndicatorInvPriceFloor φ φ' invφ' hderiv hinada hφ'_pos) ?_)
  intro ψ hψ
  unfold cummIndicatorInvPriceFloor
  set φf := (reductionQuery ψ 1 1).1.1.1
  set q := invφ' ((2 : ℝ) ^ φf.numVars)⁻¹ - 1
  have hmono : StrictMonoOn φ (Set.Ioi 0) := strictMonoOn_of_hasDerivAt_pos hderiv hφ'_pos
  have hcont := continuousOn_of_hasDerivAt hderiv
  set hex := existsUnique_cummCost hmono hcont hinada one_pos (cnfShareVec φf q)
  have hC_gt : ∀ τ, cnfShareVec φf (1 * q) τ < hex.choose := by
    simpa [one_mul] using fun τ ↦ (le_maxShares _ τ).trans_lt hex.choose_spec.1.1
  have hC_eq : cummUtility φ (cnfShareVec φf (1 * q)) hex.choose = φ 1 := by
    simpa [one_mul] using hex.choose_spec.1.2
  have hω : φf.eval
      (φf.extendAssignment (assignFromBits φf (reductionQuery ψ 1 1).1.2.1)) = true :=
    reductionQuery_sat hψ 1 1
  have hmc := modelCount_eq_floor_inv_cummPrice hmono hφ'_pos hφ'_anti hinv_pos hleft hright hmul
    one_pos φf (fun hn ↦ cumm_one_lt_inv_deriv_inv_two_pow hφ'_anti hinv_pos hright hmul hn)
    hC_gt hC_eq hω
  have hmc2 : φf.modelCount = ψ.modelCount := toBooleanMarketCNF_modelCount hψ.1
  rw [hmc2] at hmc
  simpa [one_mul, q] using hmc.symm

/-- Joint non-vacuity witness for Section 2.3: both CLUM (`φ(x) = log x`) and the isoelastic CRRA
utility `φ(x) = -x⁻¹` satisfy every hypothesis of `cummIndicatorPriceApprox_countingTuringHard`.
-/
theorem cumm_general_hypotheses_inhabited :
    ((∀ x : ℝ, 0 < x → HasDerivAt Real.log x⁻¹ x) ∧
      Tendsto Real.log (𝓝[>] 0) atBot ∧
      (∀ x : ℝ, 0 < x → 0 < x⁻¹) ∧
      StrictAntiOn (fun x : ℝ ↦ x⁻¹) (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → (x⁻¹)⁻¹ = x) ∧
      (∀ x y : ℝ, 0 < x → 0 < y → (x * y)⁻¹ = x⁻¹ * y⁻¹)) ∧
    ((∀ x : ℝ, 0 < x → HasDerivAt (fun t : ℝ ↦ -t⁻¹) (x ^ 2)⁻¹ x) ∧
      Tendsto (fun x : ℝ ↦ -x⁻¹) (𝓝[>] 0) atBot ∧
      (∀ x : ℝ, 0 < x → 0 < (x ^ 2)⁻¹) ∧
      StrictAntiOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (Set.Ioi 0) ∧
      (∀ y : ℝ, 0 < y → 0 < (Real.sqrt y)⁻¹) ∧
      (∀ x : ℝ, 0 < x → (Real.sqrt (x ^ 2)⁻¹)⁻¹ = x) ∧
      (∀ y : ℝ, 0 < y → ((Real.sqrt y)⁻¹ ^ 2)⁻¹ = y) ∧
      (∀ x y : ℝ, 0 < x → 0 < y →
        (Real.sqrt (x * y))⁻¹ = (Real.sqrt x)⁻¹ * (Real.sqrt y)⁻¹)) := by
  refine ⟨⟨fun x hx ↦ Real.hasDerivAt_log (ne_of_gt hx),
      Real.tendsto_log_nhdsGT_zero, fun _ hx ↦ inv_pos.mpr hx,
      fun _ hx _ _ hxy ↦ inv_strictAnti₀ hx hxy, fun _ _ ↦ inv_inv _, fun _ _ _ _ ↦ mul_inv _ _⟩,
    ?_, ?_, fun _ hx ↦ by positivity, ?_, fun _ hy ↦ by positivity, ?_, ?_, ?_⟩
  · intro x hx
    simpa [neg_neg] using (hasDerivAt_inv (ne_of_gt hx)).fun_neg
  · exact Filter.tendsto_neg_atBot_iff.mpr tendsto_inv_nhdsGT_zero
  · intro x hx y hy hxy
    have hx0 : 0 < x := hx
    exact inv_strictAnti₀ (pow_pos hx0 2) (sq_lt_sq' (by linarith) hxy)
  · intro x hx
    rw [Real.sqrt_inv, inv_inv, Real.sqrt_sq (le_of_lt hx)]
  · intro y hy
    rw [inv_pow, inv_inv, Real.sq_sqrt (le_of_lt hy)]
  · intro x y hx _
    rw [Real.sqrt_mul (le_of_lt hx), mul_inv]

/-- **Necessity of the Inada condition in Section 2.3 (`main.tex:456-464`)**:
`φ(x) = 2 * √x` satisfies Conditions (1)–(4) (strictly increasing, strictly concave on `(0, ∞)`
with `φ'(x) = (√x)⁻¹` and `(φ')⁻¹(y) = y⁻²` multiplicative and `> 1` at `2⁻ⁿ`), yet violates the
Inada boundary condition and admits no global CUMM cost `C > max_i q_i` for `C₀ = 1` and
`q = ![1000, 0]`. -/
theorem cumm_non_inada_no_global_cost :
    let φ : ℝ → ℝ := fun x ↦ 2 * Real.sqrt x
    let φ' : ℝ → ℝ := fun x ↦ (Real.sqrt x)⁻¹
    let invφ' : ℝ → ℝ := fun y ↦ (y ^ 2)⁻¹
    (∀ x, 0 < x → HasDerivAt φ (φ' x) x) ∧
    (∀ x, 0 < x → 0 < φ' x) ∧
    StrictAntiOn φ' (Set.Ioi 0) ∧
    (∀ x, 0 < x → invφ' (φ' x) = x) ∧
    (∀ y, 0 < y → φ' (invφ' y) = y) ∧
    (∀ x y, 0 < x → 0 < y → invφ' (x * y) = invφ' x * invφ' y) ∧
    (∀ n : ℕ, 0 < n → 1 < invφ' ((2 : ℝ) ^ n)⁻¹) ∧
    ¬ ∃ c : ℝ, maxShares (![1000, 0] : Fin 2 → ℝ) < c ∧
        cummUtility φ (![1000, 0] : Fin 2 → ℝ) c = φ 1 := by
  dsimp only
  refine ⟨?_, fun x hx ↦ by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    convert (Real.hasDerivAt_sqrt (ne_of_gt hx)).const_mul 2 using 1
    field_simp
  · intro x hx y hy hxy
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr hx) (Real.sqrt_lt_sqrt (le_of_lt hx) hxy)
  · intro x hx
    rw [inv_pow, inv_inv, Real.sq_sqrt (le_of_lt hx)]
  · intro y hy
    rw [Real.sqrt_inv, Real.sqrt_sq (le_of_lt hy), inv_inv]
  · intro x y _ _
    rw [mul_pow, mul_inv]
  · intro n hn
    have h2n : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hn)
    rw [inv_pow, inv_inv]
    exact one_lt_pow₀ h2n (by norm_num)
  · rintro ⟨c, hc_gt, heq⟩
    have hc1000 : (1000 : ℝ) < c :=
      (le_maxShares (![1000, 0] : Fin 2 → ℝ) 0).trans_lt hc_gt
    rw [cummUtility_eq, Fintype.card_fin, Fin.sum_univ_two] at heq
    have h1 : (2 : ℝ) * Real.sqrt (c - 1000) > 0 := by
      have : 0 < c - 1000 := by linarith
      positivity
    have h2 : (30 : ℝ) < Real.sqrt (c - 0) := by
      rw [sub_zero]
      have hsq : (30 : ℝ) ^ 2 < c := by linarith
      have : Real.sqrt ((30 : ℝ) ^ 2) < Real.sqrt c := Real.sqrt_lt_sqrt (by positivity) hsq
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 30)] using this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.sqrt_one, mul_one] at heq
    linarith

end GeneralCUMM

end Papers.arxiv_2510_12952
