module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dukhovny, "Relative Divergence
   and Maximum Relative Divergence Principle for Grading Functions on Partially Ordered Sets",
   arXiv:2510.04314 (v1), https://arxiv.org/abs/2510.04314. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04314.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.WithBot
public import Mathlib.Order.Zorn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Maximum Relative Divergence Principle on General Posets

Formalization of Sections 3.1 and 3.3 of Dukhovny (`arXiv:2510.04314v1`),
covering the derivation of the independent events probability formula $P(A \cap B) = P(A)P(B)$
via MRDP on the 6-element two-event poset and the structural theory of lowest-to-greatest
(`[l-g]`) posets, minimal `[l-g]` order-enclosures, block-chains, and even-sided split-chains.

## Main declarations

- `IndepPosetElem`: the 6-element poset $\{\emptyset, A \cap B, A, B, A \cup B, U\}$ ordered
  by inclusion, with `PartialOrder` and `BoundedOrder` instances.
- `indepMaxChain₁`, `indepMaxChain₂`, `indepMaxChain₁_isMaxChain`, `indepMaxChain₂_isMaxChain`,
  `indepPoset_maxChain_cases`: characterization of the two maximal chains of `IndepPosetElem`.
- `indepNullGF`, `indepTrialGF`, `indepEventsObj`, `hasDerivAt_indepEventsObj`,
  `hasDerivAt_indepEventsObj_deriv`, `indepEventsObj_second_deriv_neg`,
  `strictConcaveOn_indepEventsObj`, `prop_3_1_1_unique_max`: Proposition 3.1.1 (unique
  maximum of relative divergence at $x = p_1 p_2$).
- `exists_maxChain_mem_bot_top`, `boundedOrder_eq_sUnion_maxChains`: Proposition 3.3.1 (every
  bounded poset is the union of its `⊥`-to-`⊤` maximal chains).
- `OrderEnclosure`, `OrderEnclosure.embed`, `OrderEnclosure.lift`,
  `OrderEnclosure.isoOfMinimal`, `OrderEnclosure.extendGF`,
  `OrderEnclosure.isGradingFunction_extendGF`,
  `OrderEnclosure.isGradingFunction_extendGF_iff`: Proposition 3.3.2 (unique minimal `[l-g]`
  order-enclosure and range-preserving grading function extension).
- `IsSerialBlockChain`, `IsSerialBlockChain.emb_le_of_lt`, `blockChainRelDiv`,
  `evenSidedSplitChainRelDiv`: serial block-chain concatenation and Equations `(5)` and `(6)`
  for block-additivity on block-chains and chain-infimum on even-sided split-chains.

## Source correspondence

- Section 3.1, Proposition 3.1.1, and Equation `(4)` in `MRDP_for_GFs_on_Posets.tex`
  (lines 165--214).
- Section 3.3, Propositions 3.3.1 and 3.3.2, and Equations `(5)`--`(6)` in
  `MRDP_for_GFs_on_Posets.tex` (lines 225--271).
-/

namespace Papers.arxiv_2510_04314

open Finset Real

public section

/-! ### Section 3.1: Independent events poset and Proposition 3.1.1 -/

/-- The 6-element event poset $W = \{\emptyset, A \cap B, A, B, A \cup B, U\}$ ordered by
subset inclusion. -/
inductive IndepPosetElem : Type
  | bot
  | inter
  | left
  | right
  | union
  | top
  deriving DecidableEq, Repr

/-- Order-embedding realization of `IndepPosetElem` into `Finset (Fin 4)`. -/
@[expose] def indepToFinset : IndepPosetElem → Finset (Fin 4)
  | .bot => ∅
  | .inter => {0}
  | .left => {0, 1}
  | .right => {0, 2}
  | .union => {0, 1, 2}
  | .top => {0, 1, 2, 3}

instance : PartialOrder IndepPosetElem :=
  PartialOrder.lift indepToFinset (by
    intro a b h
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide))

instance : DecidableRel (· ≤ · : IndepPosetElem → IndepPosetElem → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (indepToFinset a ≤ indepToFinset b))

instance : DecidableRel (· < · : IndepPosetElem → IndepPosetElem → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (indepToFinset a < indepToFinset b))

instance : BoundedOrder IndepPosetElem where
  top := .top
  bot := .bot
  le_top a := by cases a <;> decide
  bot_le a := by cases a <;> decide

@[simp]
theorem indepPosetElem_bot : (⊥ : IndepPosetElem) = .bot :=
  rfl

@[simp]
theorem indepPosetElem_top : (⊤ : IndepPosetElem) = .top :=
  rfl

/-- Strict order relations along the two chains of `IndepPosetElem` and incomparability of
`left` and `right`. -/
theorem indepPoset_order_relations :
    (IndepPosetElem.bot < .inter ∧ IndepPosetElem.inter < .left ∧
      IndepPosetElem.left < .union ∧ IndepPosetElem.union < .top) ∧
    (IndepPosetElem.inter < .right ∧ IndepPosetElem.right < .union) ∧
    (¬ IndepPosetElem.left ≤ .right ∧ ¬ IndepPosetElem.right ≤ .left) := by
  decide

/-- Underlying sequence for the first maximal chain $C_1$ in `IndepPosetElem`. -/
@[expose] def indepChain₁Fn : Fin 5 → IndepPosetElem
  | 0 => .bot
  | 1 => .inter
  | 2 => .left
  | 3 => .union
  | 4 => .top

/-- Underlying sequence for the second maximal chain $C_2$ in `IndepPosetElem`. -/
@[expose] def indepChain₂Fn : Fin 5 → IndepPosetElem
  | 0 => .bot
  | 1 => .inter
  | 2 => .right
  | 3 => .union
  | 4 => .top

/-- First maximal chain $C_1 = (\emptyset, A \cap B, A, A \cup B, U)$ in `IndepPosetElem`. -/
@[expose] def indepMaxChain₁ : Fin 5 ↪o IndepPosetElem :=
  OrderEmbedding.ofStrictMono indepChain₁Fn (by decide)

/-- Second maximal chain $C_2 = (\emptyset, A \cap B, B, A \cup B, U)$ in `IndepPosetElem`. -/
@[expose] def indepMaxChain₂ : Fin 5 ↪o IndepPosetElem :=
  OrderEmbedding.ofStrictMono indepChain₂Fn (by decide)

@[simp] theorem indepMaxChain₁_zero : indepMaxChain₁ 0 = .bot := rfl
@[simp] theorem indepMaxChain₁_one : indepMaxChain₁ 1 = .inter := rfl
@[simp] theorem indepMaxChain₁_two : indepMaxChain₁ 2 = .left := rfl
@[simp] theorem indepMaxChain₁_three : indepMaxChain₁ 3 = .union := rfl
@[simp] theorem indepMaxChain₁_four : indepMaxChain₁ 4 = .top := rfl

@[simp] theorem indepMaxChain₂_zero : indepMaxChain₂ 0 = .bot := rfl
@[simp] theorem indepMaxChain₂_one : indepMaxChain₂ 1 = .inter := rfl
@[simp] theorem indepMaxChain₂_two : indepMaxChain₂ 2 = .right := rfl
@[simp] theorem indepMaxChain₂_three : indepMaxChain₂ 3 = .union := rfl
@[simp] theorem indepMaxChain₂_four : indepMaxChain₂ 4 = .top := rfl

/-- `Set.range indepMaxChain₁` is a maximal chain in `IndepPosetElem`. -/
theorem indepMaxChain₁_isMaxChain :
    IsMaxChain (· ≤ ·) (Set.range indepMaxChain₁) := by
  refine ⟨indepMaxChain₁.monotone.isChain_range, fun t ht hsub ↦ ?_⟩
  refine Set.Subset.antisymm hsub (fun x hx ↦ ?_)
  cases x with
  | bot => exact ⟨0, rfl⟩
  | inter => exact ⟨1, rfl⟩
  | left => exact ⟨2, rfl⟩
  | union => exact ⟨3, rfl⟩
  | top => exact ⟨4, rfl⟩
  | right =>
    have hleft : IndepPosetElem.left ∈ t := hsub ⟨2, rfl⟩
    rcases ht hx hleft (by decide) with h | h <;> exact absurd h (by decide)

/-- `Set.range indepMaxChain₂` is a maximal chain in `IndepPosetElem`. -/
theorem indepMaxChain₂_isMaxChain :
    IsMaxChain (· ≤ ·) (Set.range indepMaxChain₂) := by
  refine ⟨indepMaxChain₂.monotone.isChain_range, fun t ht hsub ↦ ?_⟩
  refine Set.Subset.antisymm hsub (fun x hx ↦ ?_)
  cases x with
  | bot => exact ⟨0, rfl⟩
  | inter => exact ⟨1, rfl⟩
  | right => exact ⟨2, rfl⟩
  | union => exact ⟨3, rfl⟩
  | top => exact ⟨4, rfl⟩
  | left =>
    have hright : IndepPosetElem.right ∈ t := hsub ⟨2, rfl⟩
    rcases ht hx hright (by decide) with h | h <;> exact absurd h (by decide)

/-- Every maximal chain in `IndepPosetElem` is either `Set.range indepMaxChain₁` or
`Set.range indepMaxChain₂`. -/
theorem indepPoset_maxChain_cases (C : Set IndepPosetElem)
    (hC : IsMaxChain (· ≤ ·) C) :
    C = Set.range indepMaxChain₁ ∨ C = Set.range indepMaxChain₂ := by
  by_cases hright : IndepPosetElem.right ∈ C
  · right
    have hsub : C ⊆ Set.range indepMaxChain₂ := by
      intro x hx
      cases x with
      | bot => exact ⟨0, rfl⟩
      | inter => exact ⟨1, rfl⟩
      | right => exact ⟨2, rfl⟩
      | union => exact ⟨3, rfl⟩
      | top => exact ⟨4, rfl⟩
      | left =>
        rcases hC.1 hx hright (by decide) with h | h <;> exact absurd h (by decide)
    exact hC.2 indepMaxChain₂_isMaxChain.1 hsub
  · left
    have hsub : C ⊆ Set.range indepMaxChain₁ := by
      intro x hx
      cases x with
      | bot => exact ⟨0, rfl⟩
      | inter => exact ⟨1, rfl⟩
      | left => exact ⟨2, rfl⟩
      | union => exact ⟨3, rfl⟩
      | top => exact ⟨4, rfl⟩
      | right => exact absurd hx hright
    exact hC.2 indepMaxChain₁_isMaxChain.1 hsub

/-- Null index grading function `G` on `IndepPosetElem`, taking values `0, 1, 2, 2, 3, 4`
so that every step increment along `indepMaxChain₁` and `indepMaxChain₂` equals `1`. -/
@[expose] def indepNullGF : IndepPosetElem → ℝ
  | .bot => 0
  | .inter => 1
  | .left => 2
  | .right => 2
  | .union => 3
  | .top => 4

@[simp] theorem indepNullGF_bot : indepNullGF .bot = 0 := rfl
@[simp] theorem indepNullGF_inter : indepNullGF .inter = 1 := rfl
@[simp] theorem indepNullGF_left : indepNullGF .left = 2 := rfl
@[simp] theorem indepNullGF_right : indepNullGF .right = 2 := rfl
@[simp] theorem indepNullGF_union : indepNullGF .union = 3 := rfl
@[simp] theorem indepNullGF_top : indepNullGF .top = 4 := rfl

/-- `indepNullGF` is a grading function on `IndepPosetElem`. -/
theorem isGradingFunction_indepNullGF : IsGradingFunction indepNullGF := by
  intro a b hab
  revert hab
  cases a <;> cases b <;> intro hab <;>
    first
    | exact absurd hab (by decide)
    | (simp only [indepNullGF_bot, indepNullGF_inter, indepNullGF_left,
        indepNullGF_right, indepNullGF_union, indepNullGF_top]; norm_num)

/-- Trial probability grading function `F` on `IndepPosetElem` parameterized by
`p₁ = P(A)`, `p₂ = P(B)`, and `x = P(A ∩ B)`. -/
@[expose] def indepTrialGF (p₁ p₂ x : ℝ) : IndepPosetElem → ℝ
  | .bot => 0
  | .inter => x
  | .left => p₁
  | .right => p₂
  | .union => p₁ + p₂ - x
  | .top => 1

@[simp] theorem indepTrialGF_bot (p₁ p₂ x : ℝ) : indepTrialGF p₁ p₂ x .bot = 0 := rfl
@[simp] theorem indepTrialGF_inter (p₁ p₂ x : ℝ) : indepTrialGF p₁ p₂ x .inter = x := rfl
@[simp] theorem indepTrialGF_left (p₁ p₂ x : ℝ) : indepTrialGF p₁ p₂ x .left = p₁ := rfl
@[simp] theorem indepTrialGF_right (p₁ p₂ x : ℝ) : indepTrialGF p₁ p₂ x .right = p₂ := rfl
@[simp] theorem indepTrialGF_union (p₁ p₂ x : ℝ) :
    indepTrialGF p₁ p₂ x .union = p₁ + p₂ - x := rfl
@[simp] theorem indepTrialGF_top (p₁ p₂ x : ℝ) : indepTrialGF p₁ p₂ x .top = 1 := rfl

/-- For `x ∈ (max 0 (p₁ + p₂ - 1), min p₁ p₂)`, `indepTrialGF p₁ p₂ x` is a grading function
on `IndepPosetElem`. -/
theorem isGradingFunction_indepTrialGF {p₁ p₂ x : ℝ}
    (hx : x ∈ Set.Ioo (max 0 (p₁ + p₂ - 1)) (min p₁ p₂)) :
    IsGradingFunction (indepTrialGF p₁ p₂ x) := by
  have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx.1
  have hx1 : p₁ + p₂ - 1 < x := lt_of_le_of_lt (le_max_right _ _) hx.1
  have hxp₁ : x < p₁ := lt_of_lt_of_le hx.2 (min_le_left _ _)
  have hxp₂ : x < p₂ := lt_of_lt_of_le hx.2 (min_le_right _ _)
  intro a b hab
  revert hab
  cases a <;> cases b <;> intro hab <;>
    first
    | exact absurd hab (by decide)
    | (simp only [indepTrialGF_bot, indepTrialGF_inter, indepTrialGF_left,
        indepTrialGF_right, indepTrialGF_union, indepTrialGF_top]; linarith)

/-- Common relative divergence objective $d(x)$ along both maximal chains $C_1$ and $C_2$
in Proposition 3.1.1. -/
@[expose] noncomputable def indepEventsObj (p₁ p₂ x : ℝ) : ℝ :=
  - (x * Real.log x) - ((p₁ - x) * Real.log (p₁ - x)) -
    ((p₂ - x) * Real.log (p₂ - x)) -
    ((1 - p₁ - p₂ + x) * Real.log (1 - p₁ - p₂ + x))

theorem indepEventsObj_def (p₁ p₂ x : ℝ) :
    indepEventsObj p₁ p₂ x =
      - (x * Real.log x) - ((p₁ - x) * Real.log (p₁ - x)) -
        ((p₂ - x) * Real.log (p₂ - x)) -
        ((1 - p₁ - p₂ + x) * Real.log (1 - p₁ - p₂ + x)) :=
  rfl

/-- Relative divergence of `indepTrialGF p₁ p₂ x` from `indepNullGF` along `indepMaxChain₁`
equals `indepEventsObj p₁ p₂ x`. -/
theorem chainRelDiv_indepMaxChain₁ (p₁ p₂ x : ℝ) :
    chainRelDiv (indepTrialGF p₁ p₂ x) indepNullGF indepMaxChain₁ =
      indepEventsObj p₁ p₂ x := by
  rw [chainRelDiv_def, Fin.sum_univ_four, indepEventsObj_def]
  simp only [chainIncrement_apply]
  change - ((indepTrialGF p₁ p₂ x .inter - indepTrialGF p₁ p₂ x .bot) *
      Real.log ((indepTrialGF p₁ p₂ x .inter - indepTrialGF p₁ p₂ x .bot) /
        (indepNullGF .inter - indepNullGF .bot)) +
    (indepTrialGF p₁ p₂ x .left - indepTrialGF p₁ p₂ x .inter) *
      Real.log ((indepTrialGF p₁ p₂ x .left - indepTrialGF p₁ p₂ x .inter) /
        (indepNullGF .left - indepNullGF .inter)) +
    (indepTrialGF p₁ p₂ x .union - indepTrialGF p₁ p₂ x .left) *
      Real.log ((indepTrialGF p₁ p₂ x .union - indepTrialGF p₁ p₂ x .left) /
        (indepNullGF .union - indepNullGF .left)) +
    (indepTrialGF p₁ p₂ x .top - indepTrialGF p₁ p₂ x .union) *
      Real.log ((indepTrialGF p₁ p₂ x .top - indepTrialGF p₁ p₂ x .union) /
        (indepNullGF .top - indepNullGF .union))) = _
  simp only [indepTrialGF_bot, indepTrialGF_inter, indepTrialGF_left,
    indepTrialGF_union, indepTrialGF_top,
    indepNullGF_bot, indepNullGF_inter, indepNullGF_left,
    indepNullGF_union, indepNullGF_top]
  norm_num
  have h1 : p₁ + p₂ - x - p₁ = p₂ - x := by ring
  have h2 : 1 - (p₁ + p₂ - x) = 1 - p₁ - p₂ + x := by ring
  rw [h1, h2]
  ring

/-- Relative divergence of `indepTrialGF p₁ p₂ x` from `indepNullGF` along `indepMaxChain₂`
equals `indepEventsObj p₁ p₂ x`. -/
theorem chainRelDiv_indepMaxChain₂ (p₁ p₂ x : ℝ) :
    chainRelDiv (indepTrialGF p₁ p₂ x) indepNullGF indepMaxChain₂ =
      indepEventsObj p₁ p₂ x := by
  rw [chainRelDiv_def, Fin.sum_univ_four, indepEventsObj_def]
  simp only [chainIncrement_apply]
  change - ((indepTrialGF p₁ p₂ x .inter - indepTrialGF p₁ p₂ x .bot) *
      Real.log ((indepTrialGF p₁ p₂ x .inter - indepTrialGF p₁ p₂ x .bot) /
        (indepNullGF .inter - indepNullGF .bot)) +
    (indepTrialGF p₁ p₂ x .right - indepTrialGF p₁ p₂ x .inter) *
      Real.log ((indepTrialGF p₁ p₂ x .right - indepTrialGF p₁ p₂ x .inter) /
        (indepNullGF .right - indepNullGF .inter)) +
    (indepTrialGF p₁ p₂ x .union - indepTrialGF p₁ p₂ x .right) *
      Real.log ((indepTrialGF p₁ p₂ x .union - indepTrialGF p₁ p₂ x .right) /
        (indepNullGF .union - indepNullGF .right)) +
    (indepTrialGF p₁ p₂ x .top - indepTrialGF p₁ p₂ x .union) *
      Real.log ((indepTrialGF p₁ p₂ x .top - indepTrialGF p₁ p₂ x .union) /
        (indepNullGF .top - indepNullGF .union))) = _
  simp only [indepTrialGF_bot, indepTrialGF_inter, indepTrialGF_right,
    indepTrialGF_union, indepTrialGF_top,
    indepNullGF_bot, indepNullGF_inter, indepNullGF_right,
    indepNullGF_union, indepNullGF_top]
  norm_num
  have h1 : p₁ + p₂ - x - p₂ = p₁ - x := by ring
  have h2 : 1 - (p₁ + p₂ - x) = 1 - p₁ - p₂ + x := by ring
  rw [h1, h2]
  ring

/-- The relative divergences of `indepTrialGF p₁ p₂ x` from `indepNullGF` along both maximal
chains `indepMaxChain₁` and `indepMaxChain₂` are equal. -/
theorem chainRelDiv_indepMaxChain_eq (p₁ p₂ x : ℝ) :
    chainRelDiv (indepTrialGF p₁ p₂ x) indepNullGF indepMaxChain₁ =
      chainRelDiv (indepTrialGF p₁ p₂ x) indepNullGF indepMaxChain₂ := by
  rw [chainRelDiv_indepMaxChain₁, chainRelDiv_indepMaxChain₂]

private lemma hasDerivAt_affine_mul_log {a s x : ℝ} (hne : a + s * x ≠ 0) :
    HasDerivAt (fun t ↦ (a + s * t) * Real.log (a + s * t))
      ((Real.log (a + s * x) + 1) * s) x := by
  have haff : HasDerivAt (fun t ↦ a + s * t) s x := by
    simpa using ((hasDerivAt_id x).const_mul s).const_add a
  have hlog : HasDerivAt (fun t ↦ Real.log (a + s * t)) ((a + s * x)⁻¹ * s) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log hne).comp x haff
  have hmul := haff.mul hlog
  have hval : s * Real.log (a + s * x) + (a + s * x) * ((a + s * x)⁻¹ * s) =
      (Real.log (a + s * x) + 1) * s := by
    calc
      s * Real.log (a + s * x) + (a + s * x) * ((a + s * x)⁻¹ * s)
          = s * Real.log (a + s * x) + ((a + s * x) * (a + s * x)⁻¹) * s := by ring
      _ = s * Real.log (a + s * x) + 1 * s := by rw [mul_inv_cancel₀ hne]
      _ = (Real.log (a + s * x) + 1) * s := by ring
  rwa [hval] at hmul

private lemma hasDerivAt_affine_log {a s x : ℝ} (hne : a + s * x ≠ 0) :
    HasDerivAt (fun t ↦ Real.log (a + s * t)) ((a + s * x)⁻¹ * s) x := by
  have haff : HasDerivAt (fun t ↦ a + s * t) s x := by
    simpa using ((hasDerivAt_id x).const_mul s).const_add a
  simpa [Function.comp_def] using (Real.hasDerivAt_log hne).comp x haff

private lemma indepEventsObj_pos_terms {p₁ p₂ x : ℝ}
    (hx : x ∈ Set.Ioo (max 0 (p₁ + p₂ - 1)) (min p₁ p₂)) :
    0 < x ∧ 0 < p₁ - x ∧ 0 < p₂ - x ∧ 0 < 1 - p₁ - p₂ + x := by
  have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx.1
  have hx1 : p₁ + p₂ - 1 < x := lt_of_le_of_lt (le_max_right _ _) hx.1
  have hxp₁ : x < p₁ := lt_of_lt_of_le hx.2 (min_le_left _ _)
  have hxp₂ : x < p₂ := lt_of_lt_of_le hx.2 (min_le_right _ _)
  exact ⟨hx0, sub_pos.mpr hxp₁, sub_pos.mpr hxp₂, by linarith⟩

/-- First derivative $d'(x)$ of `indepEventsObj p₁ p₂` on `(max 0 (p₁ + p₂ - 1), min p₁ p₂)`. -/
theorem hasDerivAt_indepEventsObj {p₁ p₂ x : ℝ}
    (hx : x ∈ Set.Ioo (max 0 (p₁ + p₂ - 1)) (min p₁ p₂)) :
    HasDerivAt (indepEventsObj p₁ p₂)
      (- Real.log x + Real.log (p₁ - x) + Real.log (p₂ - x) -
        Real.log (1 - p₁ - p₂ + x)) x := by
  obtain ⟨hx0, hxp₁, hxp₂, hx1⟩ := indepEventsObj_pos_terms hx
  have h1 : HasDerivAt (fun t ↦ t * Real.log t) (Real.log x + 1) x := by
    simpa using hasDerivAt_affine_mul_log (a := 0) (s := 1) (by linarith)
  have h2 : HasDerivAt (fun t ↦ (p₁ - t) * Real.log (p₁ - t))
      (-(Real.log (p₁ - x) + 1)) x := by
    simpa [sub_eq_add_neg] using
      hasDerivAt_affine_mul_log (a := p₁) (s := -1) (by linarith)
  have h3 : HasDerivAt (fun t ↦ (p₂ - t) * Real.log (p₂ - t))
      (-(Real.log (p₂ - x) + 1)) x := by
    simpa [sub_eq_add_neg] using
      hasDerivAt_affine_mul_log (a := p₂) (s := -1) (by linarith)
  have h4 : HasDerivAt (fun t ↦ (1 - p₁ - p₂ + t) * Real.log (1 - p₁ - p₂ + t))
      (Real.log (1 - p₁ - p₂ + x) + 1) x := by
    simpa using hasDerivAt_affine_mul_log (a := 1 - p₁ - p₂) (s := 1) (by linarith)
  have hall := (((h1.neg.sub h2).sub h3).sub h4)
  have hfn : ((((-fun t ↦ t * Real.log t) - fun t ↦ (p₁ - t) * Real.log (p₁ - t)) -
      fun t ↦ (p₂ - t) * Real.log (p₂ - t)) -
      fun t ↦ (1 - p₁ - p₂ + t) * Real.log (1 - p₁ - p₂ + t)) =
      indepEventsObj p₁ p₂ := rfl
  rw [hfn] at hall
  convert hall using 1
  ring

/-- Second derivative $d''(x)$ of `indepEventsObj p₁ p₂` on `(max 0 (p₁ + p₂ - 1), min p₁ p₂)`. -/
theorem hasDerivAt_indepEventsObj_deriv {p₁ p₂ x : ℝ}
    (hx : x ∈ Set.Ioo (max 0 (p₁ + p₂ - 1)) (min p₁ p₂)) :
    HasDerivAt
      (fun t ↦ - Real.log t + Real.log (p₁ - t) + Real.log (p₂ - t) -
        Real.log (1 - p₁ - p₂ + t))
      (- x⁻¹ - (p₁ - x)⁻¹ - (p₂ - x)⁻¹ - (1 - p₁ - p₂ + x)⁻¹) x := by
  obtain ⟨hx0, hxp₁, hxp₂, hx1⟩ := indepEventsObj_pos_terms hx
  have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
  have h2 : HasDerivAt (fun t ↦ Real.log (p₁ - t)) (-(p₁ - x)⁻¹) x := by
    simpa [sub_eq_add_neg] using hasDerivAt_affine_log (a := p₁) (s := -1) (by linarith)
  have h3 : HasDerivAt (fun t ↦ Real.log (p₂ - t)) (-(p₂ - x)⁻¹) x := by
    simpa [sub_eq_add_neg] using hasDerivAt_affine_log (a := p₂) (s := -1) (by linarith)
  have h4 : HasDerivAt (fun t ↦ Real.log (1 - p₁ - p₂ + t)) ((1 - p₁ - p₂ + x)⁻¹) x := by
    simpa using hasDerivAt_affine_log (a := 1 - p₁ - p₂) (s := 1) (by linarith)
  convert (((h1.neg.add h2).add h3).sub h4) using 1

/-- The second derivative of `indepEventsObj p₁ p₂` is strictly negative on
`(max 0 (p₁ + p₂ - 1), min p₁ p₂)`. -/
theorem indepEventsObj_second_deriv_neg {p₁ p₂ x : ℝ}
    (hx : x ∈ Set.Ioo (max 0 (p₁ + p₂ - 1)) (min p₁ p₂)) :
    - x⁻¹ - (p₁ - x)⁻¹ - (p₂ - x)⁻¹ - (1 - p₁ - p₂ + x)⁻¹ < 0 := by
  obtain ⟨hx0, hxp₁, hxp₂, hx1⟩ := indepEventsObj_pos_terms hx
  have h1 : 0 < x⁻¹ := inv_pos.mpr hx0
  have h2 : 0 < (p₁ - x)⁻¹ := inv_pos.mpr hxp₁
  have h3 : 0 < (p₂ - x)⁻¹ := inv_pos.mpr hxp₂
  have h4 : 0 < (1 - p₁ - p₂ + x)⁻¹ := inv_pos.mpr hx1
  linarith

/-- Strict concavity of `indepEventsObj p₁ p₂` on `(max 0 (p₁ + p₂ - 1), min p₁ p₂)`. -/
theorem strictConcaveOn_indepEventsObj (p₁ p₂ : ℝ) :
    StrictConcaveOn ℝ (Set.Ioo (max 0 (p₁ + p₂ - 1)) (min p₁ p₂))
      (indepEventsObj p₁ p₂) := by
  set I := Set.Ioo (max 0 (p₁ + p₂ - 1)) (min p₁ p₂)
  set f' : ℝ → ℝ := fun t ↦
    - Real.log t + Real.log (p₁ - t) + Real.log (p₂ - t) - Real.log (1 - p₁ - p₂ + t)
  refine strictConcaveOn_of_deriv2_neg' (convex_Ioo _ _) ?_ ?_
  · intro x hx
    exact (hasDerivAt_indepEventsObj hx).continuousAt.continuousWithinAt
  · intro x hx
    have heq : deriv (indepEventsObj p₁ p₂) =ᶠ[nhds x] f' := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (hasDerivAt_indepEventsObj hy).deriv
    have hd2 : HasDerivAt (deriv (indepEventsObj p₁ p₂))
        (- x⁻¹ - (p₁ - x)⁻¹ - (p₂ - x)⁻¹ - (1 - p₁ - p₂ + x)⁻¹) x :=
      (hasDerivAt_indepEventsObj_deriv hx).congr_of_eventuallyEq heq
    change deriv (deriv (indepEventsObj p₁ p₂)) x < 0
    rw [hd2.deriv]
    exact indepEventsObj_second_deriv_neg hx

/-- **Proposition 3.1.1**: for $p_1 = P(A) \in (0, 1)$ and $p_2 = P(B) \in (0, 1)$,
$p_1 p_2$ lies in the open admissibility interval $(\max(0, p_1 + p_2 - 1), \min(p_1, p_2))$
and is the unique maximizer of `indepEventsObj p₁ p₂` there, recovering $P(A \cap B) = P(A)P(B)$. -/
theorem prop_3_1_1_unique_max {p₁ p₂ : ℝ}
    (hp₁₀ : 0 < p₁) (hp₁₁ : p₁ < 1) (hp₂₀ : 0 < p₂) (hp₂₁ : p₂ < 1) :
    let I := Set.Ioo (max 0 (p₁ + p₂ - 1)) (min p₁ p₂)
    p₁ * p₂ ∈ I ∧
      ∀ x ∈ I, indepEventsObj p₁ p₂ x ≤ indepEventsObj p₁ p₂ (p₁ * p₂) ∧
        (indepEventsObj p₁ p₂ x = indepEventsObj p₁ p₂ (p₁ * p₂) ↔ x = p₁ * p₂) := by
  intro I
  have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr hp₁₁
  have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂₁
  have hmem : p₁ * p₂ ∈ I := by
    refine ⟨max_lt (mul_pos hp₁₀ hp₂₀) ?_, lt_min ?_ ?_⟩
    · have : p₁ * p₂ - (p₁ + p₂ - 1) = (1 - p₁) * (1 - p₂) := by ring
      have hpos : 0 < (1 - p₁) * (1 - p₂) := mul_pos h1p₁ h1p₂
      linarith
    · have : p₁ - p₁ * p₂ = p₁ * (1 - p₂) := by ring
      have hpos : 0 < p₁ * (1 - p₂) := mul_pos hp₁₀ h1p₂
      linarith
    · have : p₂ - p₁ * p₂ = (1 - p₁) * p₂ := by ring
      have hpos : 0 < (1 - p₁) * p₂ := mul_pos h1p₁ hp₂₀
      linarith
  have hd0 : HasDerivAt (indepEventsObj p₁ p₂) 0 (p₁ * p₂) := by
    have hd := hasDerivAt_indepEventsObj hmem
    have hlog_eq : - Real.log (p₁ * p₂) + Real.log (p₁ - p₁ * p₂) +
        Real.log (p₂ - p₁ * p₂) - Real.log (1 - p₁ - p₂ + p₁ * p₂) = 0 := by
      have ha : p₁ - p₁ * p₂ = p₁ * (1 - p₂) := by ring
      have hb : p₂ - p₁ * p₂ = (1 - p₁) * p₂ := by ring
      have hc : 1 - p₁ - p₂ + p₁ * p₂ = (1 - p₁) * (1 - p₂) := by ring
      rw [ha, hb, hc, Real.log_mul hp₁₀.ne' hp₂₀.ne', Real.log_mul hp₁₀.ne' h1p₂.ne',
        Real.log_mul h1p₁.ne' hp₂₀.ne', Real.log_mul h1p₁.ne' h1p₂.ne']
      ring
    rwa [hlog_eq] at hd
  have hconc := strictConcaveOn_indepEventsObj p₁ p₂
  refine ⟨hmem, fun x hx ↦ ?_⟩
  have hlt_of_ne : x ≠ p₁ * p₂ → indepEventsObj p₁ p₂ x < indepEventsObj p₁ p₂ (p₁ * p₂) := by
    intro hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsl := hconc.lt_slope_of_hasDerivAt hx hmem hlt hd0
      rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hlt)] at hsl
      linarith
    · have hsl := hconc.slope_lt_of_hasDerivAt hmem hx hgt hd0
      rw [slope_def_field, div_neg_iff] at hsl
      rcases hsl with ⟨_, hneg⟩ | ⟨hnum, _⟩
      · linarith
      · linarith
  refine ⟨?_, ⟨fun heq ↦ by_contra fun hne ↦ (hlt_of_ne hne).ne heq, fun h ↦ h ▸ rfl⟩⟩
  by_cases hne : x = p₁ * p₂
  · simp [hne]
  · exact (hlt_of_ne hne).le

/-! ### Section 3.3: Lowest-to-greatest (`[l-g]`) posets, order-enclosure, and block/split chains -/

/-- **Proposition 3.3.1 (pointwise)**: in any bounded poset `W`, every element `s : W`
belongs to a maximal chain containing both `⊥` and `⊤`. -/
theorem exists_maxChain_mem_bot_top {W : Type*} [PartialOrder W] [BoundedOrder W] (s : W) :
    ∃ C : Set W, IsMaxChain (· ≤ ·) C ∧ s ∈ C ∧ (⊥ : W) ∈ C ∧ (⊤ : W) ∈ C := by
  have hchain : IsChain (· ≤ ·) ({(⊥ : W), s, (⊤ : W)} : Set W) := by
    intro x hx y hy _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact Or.inl le_rfl
    · exact Or.inl bot_le
    · exact Or.inl bot_le
    · exact Or.inr bot_le
    · exact Or.inl le_rfl
    · exact Or.inl le_top
    · exact Or.inr bot_le
    · exact Or.inr le_top
    · exact Or.inl le_rfl
  obtain ⟨C, hC, hsub⟩ := hchain.exists_maxChain
  refine ⟨C, hC, ?_, ?_, ?_⟩
  · exact hsub (by simp)
  · exact hsub (by simp)
  · exact hsub (by simp)

/-- **Proposition 3.3.1 (covering)**: every bounded poset `W` is the union of all its
maximal chains containing `⊥` and `⊤`. -/
theorem boundedOrder_eq_sUnion_maxChains (W : Type*) [PartialOrder W] [BoundedOrder W] :
    ⋃₀ {C : Set W | IsMaxChain (· ≤ ·) C ∧ (⊥ : W) ∈ C ∧ (⊤ : W) ∈ C} = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun s ↦ ?_
  obtain ⟨C, hC, hs, hb, ht⟩ := exists_maxChain_mem_bot_top s
  exact ⟨C, ⟨hC, hb, ht⟩, hs⟩

/-- Predicate characterizing the elements of the minimal `[l-g]` order-enclosure inside
`WithTop (WithBot W)`. -/
@[expose] def InOrderEnclosure (W : Type*) [PartialOrder W] :
    WithTop (WithBot W) → Prop
  | ⊤ => ¬ ∃ t : W, ∀ w : W, w ≤ t
  | WithTop.some ⊥ => ¬ ∃ b : W, ∀ w : W, b ≤ w
  | WithTop.some (WithBot.some _) => True

/-- Minimal `[l-g]` order-enclosure $\hat{W}$ of a poset `W` (Proposition 3.3.2),
adjoining a new bottom element iff `W` has no least element and a new top element
iff `W` has no greatest element. -/
@[ext] structure OrderEnclosure (W : Type*) [PartialOrder W] : Type _ where
  /-- Underlying element in `WithTop (WithBot W)`. -/
  val : WithTop (WithBot W)
  /-- Membership condition ensuring endpoints are adjoined only when missing in `W`. -/
  property : InOrderEnclosure W val

instance {W : Type*} [PartialOrder W] : PartialOrder (OrderEnclosure W) :=
  PartialOrder.lift OrderEnclosure.val (fun _ _ h ↦ OrderEnclosure.ext h)

/-- Canonical order-embedding of `W` into its minimal `[l-g]` order-enclosure
`OrderEnclosure W`. -/
@[expose] def OrderEnclosure.embed {W : Type*} [PartialOrder W] :
    W ↪o OrderEnclosure W where
  toFun w := ⟨((w : WithBot W) : WithTop (WithBot W)), trivial⟩
  inj' a b h := by
    have h' : ((a : WithBot W) : WithTop (WithBot W)) =
        ((b : WithBot W) : WithTop (WithBot W)) :=
      congrArg OrderEnclosure.val h
    exact WithBot.coe_inj.mp (WithTop.coe_inj.mp h')
  map_rel_iff' {a b} := by
    change ((a : WithBot W) : WithTop (WithBot W)) ≤
      ((b : WithBot W) : WithTop (WithBot W)) ↔ a ≤ b
    exact WithTop.coe_le_coe.trans WithBot.coe_le_coe

/-- Bottom element of `OrderEnclosure W` (using an existing least element of `W` when present). -/
@[expose] noncomputable def OrderEnclosure.botElem (W : Type*) [PartialOrder W] :
    OrderEnclosure W :=
  @dite _ (∃ b : W, ∀ w : W, b ≤ w) (Classical.propDecidable _)
    (fun hb ↦ OrderEnclosure.embed hb.choose)
    (fun hnb ↦ ⟨WithTop.some ⊥, hnb⟩)

/-- Top element of `OrderEnclosure W` (using an existing greatest element of `W` when present). -/
@[expose] noncomputable def OrderEnclosure.topElem (W : Type*) [PartialOrder W] :
    OrderEnclosure W :=
  @dite _ (∃ t : W, ∀ w : W, w ≤ t) (Classical.propDecidable _)
    (fun ht ↦ OrderEnclosure.embed ht.choose)
    (fun hnt ↦ ⟨⊤, hnt⟩)

noncomputable instance {W : Type*} [PartialOrder W] : BoundedOrder (OrderEnclosure W) where
  bot := OrderEnclosure.botElem W
  bot_le x := by
    change (OrderEnclosure.botElem W).val ≤ x.val
    dsimp only [OrderEnclosure.botElem]
    split_ifs with hb
    · obtain ⟨val, hval⟩ := x
      cases val with
      | top => exact le_top
      | coe bval =>
        cases bval with
        | bot => exact absurd hb hval
        | coe w =>
          exact WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr (hb.choose_spec w))
    · exact bot_le
  top := OrderEnclosure.topElem W
  le_top x := by
    change x.val ≤ (OrderEnclosure.topElem W).val
    dsimp only [OrderEnclosure.topElem]
    split_ifs with ht
    · obtain ⟨val, hval⟩ := x
      cases val with
      | top => exact absurd ht hval
      | coe bval =>
        cases bval with
        | bot => exact bot_le
        | coe w =>
          exact WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr (ht.choose_spec w))
    · exact le_top

/-- Every element of `OrderEnclosure W` is `⊥`, `⊤`, or in the image of `OrderEnclosure.embed`. -/
theorem OrderEnclosure.eq_bot_or_eq_top_or_mem_range {W : Type*} [PartialOrder W]
    (x : OrderEnclosure W) :
    x = ⊥ ∨ x = ⊤ ∨ x ∈ Set.range OrderEnclosure.embed := by
  obtain ⟨val, hval⟩ := x
  cases val with
  | top =>
    right; left
    apply OrderEnclosure.ext
    change (⊤ : WithTop (WithBot W)) = (OrderEnclosure.topElem W).val
    dsimp only [OrderEnclosure.topElem]
    split_ifs with ht
    · exact absurd ht hval
    · rfl
  | coe bval =>
    cases bval with
    | bot =>
      left
      apply OrderEnclosure.ext
      change (WithTop.some (⊥ : WithBot W)) = (OrderEnclosure.botElem W).val
      dsimp only [OrderEnclosure.botElem]
      split_ifs with hb
      · exact absurd hb hval
      · rfl
    | coe w =>
      right; right
      exact ⟨w, rfl⟩

/-- When `W` already has a least element `b`, `⊥` in `OrderEnclosure W` coincides with
`OrderEnclosure.embed b`. -/
theorem OrderEnclosure.bot_eq_embed_of_isBot {W : Type*} [PartialOrder W] {b : W}
    (hb : ∀ w : W, b ≤ w) :
    (⊥ : OrderEnclosure W) = OrderEnclosure.embed b := by
  change OrderEnclosure.botElem W = OrderEnclosure.embed b
  dsimp only [OrderEnclosure.botElem]
  split_ifs with hb'
  · exact congrArg OrderEnclosure.embed (le_antisymm (hb'.choose_spec b) (hb _))
  · exact absurd ⟨b, hb⟩ hb'

/-- When `W` already has a greatest element `t`, `⊤` in `OrderEnclosure W` coincides with
`OrderEnclosure.embed t`. -/
theorem OrderEnclosure.top_eq_embed_of_isTop {W : Type*} [PartialOrder W] {t : W}
    (ht : ∀ w : W, w ≤ t) :
    (⊤ : OrderEnclosure W) = OrderEnclosure.embed t := by
  change OrderEnclosure.topElem W = OrderEnclosure.embed t
  dsimp only [OrderEnclosure.topElem]
  split_ifs with ht'
  · exact congrArg OrderEnclosure.embed (le_antisymm (ht _) (ht'.choose_spec t))
  · exact absurd ⟨t, ht⟩ ht'

/-- When `W` has no least element, the adjoined `⊥` is not in the image of
`OrderEnclosure.embed`. -/
theorem OrderEnclosure.bot_not_mem_range {W : Type*} [PartialOrder W]
    (hnb : ¬ ∃ b : W, ∀ w : W, b ≤ w) :
    (⊥ : OrderEnclosure W) ∉ Set.range OrderEnclosure.embed := by
  rintro ⟨w, hw⟩
  exact hnb ⟨w, fun v ↦ OrderEnclosure.embed.le_iff_le.mp (hw ▸ bot_le)⟩

/-- When `W` has no greatest element, the adjoined `⊤` is not in the image of
`OrderEnclosure.embed`. -/
theorem OrderEnclosure.top_not_mem_range {W : Type*} [PartialOrder W]
    (hnt : ¬ ∃ t : W, ∀ w : W, w ≤ t) :
    (⊤ : OrderEnclosure W) ∉ Set.range OrderEnclosure.embed := by
  rintro ⟨w, hw⟩
  exact hnt ⟨w, fun v ↦ OrderEnclosure.embed.le_iff_le.mp (hw ▸ le_top)⟩

/-- Underlying function extending a monotone map `f : W →o P` to `OrderEnclosure W`. -/
@[expose] noncomputable def OrderEnclosure.liftFun {W P : Type*} [PartialOrder W]
    [PartialOrder P] [BoundedOrder P] (f : W →o P) (x : OrderEnclosure W) : P :=
  @dite _ (∃ w : W, x = OrderEnclosure.embed w) (Classical.propDecidable _)
    (fun hw ↦ f hw.choose)
    (fun _ ↦ @ite _ (x = ⊥) (Classical.propDecidable _) ⊥ ⊤)

@[simp]
theorem OrderEnclosure.liftFun_embed {W P : Type*} [PartialOrder W]
    [PartialOrder P] [BoundedOrder P] (f : W →o P) (w : W) :
    OrderEnclosure.liftFun f (OrderEnclosure.embed w) = f w := by
  dsimp only [OrderEnclosure.liftFun]
  split_ifs with hex hbot
  · exact congrArg f (OrderEnclosure.embed.injective hex.choose_spec.symm)
  · exact absurd ⟨w, rfl⟩ hex
  · exact absurd ⟨w, rfl⟩ hex

theorem OrderEnclosure.liftFun_bot {W P : Type*} [PartialOrder W]
    [PartialOrder P] [BoundedOrder P] (f : W →o P)
    (hfb : ∀ b : W, (∀ w : W, b ≤ w) → f b = ⊥) :
    OrderEnclosure.liftFun f ⊥ = ⊥ := by
  by_cases hb : ∃ b : W, ∀ w : W, b ≤ w
  · obtain ⟨b, hb'⟩ := hb
    rw [OrderEnclosure.bot_eq_embed_of_isBot hb', OrderEnclosure.liftFun_embed, hfb b hb']
  · dsimp only [OrderEnclosure.liftFun]
    split_ifs with hex hbot
    · exact absurd ⟨hex.choose, hex.choose_spec.symm⟩ (OrderEnclosure.bot_not_mem_range hb)
    · rfl
    · exact absurd rfl hbot

theorem OrderEnclosure.liftFun_top {W P : Type*} [PartialOrder W]
    [PartialOrder P] [BoundedOrder P] (f : W →o P)
    (hft : ∀ t : W, (∀ w : W, w ≤ t) → f t = ⊤) :
    OrderEnclosure.liftFun f ⊤ = ⊤ := by
  by_cases ht : ∃ t : W, ∀ w : W, w ≤ t
  · obtain ⟨t, ht'⟩ := ht
    rw [OrderEnclosure.top_eq_embed_of_isTop ht', OrderEnclosure.liftFun_embed, hft t ht']
  · dsimp only [OrderEnclosure.liftFun]
    split_ifs with hex hbt
    · exact absurd ⟨hex.choose, hex.choose_spec.symm⟩ (OrderEnclosure.top_not_mem_range ht)
    · exfalso
      by_cases hne : Nonempty W
      · obtain ⟨w₀⟩ := hne
        have hbw : OrderEnclosure.embed w₀ = ⊥ :=
          (le_antisymm bot_le (hbt ▸ le_top)).symm
        exact OrderEnclosure.bot_not_mem_range (fun ⟨b, hb'⟩ ↦ ht ⟨b, fun w ↦ by
          have hw' : OrderEnclosure.embed w = OrderEnclosure.embed b :=
            le_antisymm (le_top.trans (hbt.trans (OrderEnclosure.bot_eq_embed_of_isBot hb')).le)
              (OrderEnclosure.embed.monotone (hb' w))
          exact (OrderEnclosure.embed.injective hw').le⟩) ⟨w₀, hbw⟩
      · rw [not_nonempty_iff] at hne
        have hnb : ¬ ∃ b : W, ∀ w : W, b ≤ w := fun ⟨b, _⟩ ↦ hne.elim b
        have hb_v : ((⊥ : OrderEnclosure W)).val = WithTop.some ⊥ := by
          change (OrderEnclosure.botElem W).val = WithTop.some ⊥
          dsimp only [OrderEnclosure.botElem]
          split_ifs
          rfl
        have ht_v : ((⊤ : OrderEnclosure W)).val = ⊤ := by
          change (OrderEnclosure.topElem W).val = ⊤
          dsimp only [OrderEnclosure.topElem]
          split_ifs
          rfl
        have := congrArg OrderEnclosure.val hbt
        rw [ht_v, hb_v] at this
        cases this
    · rfl

private lemma liftFun_le_top {W P : Type*} [PartialOrder W]
    [PartialOrder P] [BoundedOrder P] (f : W →o P) (w : W) :
    f w ≤ OrderEnclosure.liftFun f ⊤ := by
  by_cases ht : ∃ t : W, ∀ v : W, v ≤ t
  · obtain ⟨t, ht'⟩ := ht
    rw [OrderEnclosure.top_eq_embed_of_isTop ht', OrderEnclosure.liftFun_embed]
    exact f.monotone (ht' w)
  · rw [OrderEnclosure.liftFun_top f (fun t ht' ↦ absurd ⟨t, ht'⟩ ht)]
    exact (le_top : f w ≤ (⊤ : P))

/-- Universal extension of a monotone map `f : W →o P` into a bounded poset `P` to a
monotone map `OrderEnclosure W →o P`. -/
@[expose] noncomputable def OrderEnclosure.lift {W P : Type*} [PartialOrder W]
    [PartialOrder P] [BoundedOrder P] (f : W →o P) : OrderEnclosure W →o P where
  toFun := OrderEnclosure.liftFun f
  monotone' x y hxy := by
    rcases OrderEnclosure.eq_bot_or_eq_top_or_mem_range x with rfl | rfl | ⟨w₁, rfl⟩
    · by_cases hb : ∃ b : W, ∀ w : W, b ≤ w
      · obtain ⟨b, hb'⟩ := hb
        rw [OrderEnclosure.bot_eq_embed_of_isBot hb'] at hxy ⊢
        rcases OrderEnclosure.eq_bot_or_eq_top_or_mem_range y with rfl | rfl | ⟨w₂, rfl⟩
        · rw [OrderEnclosure.bot_eq_embed_of_isBot hb']
        · rw [OrderEnclosure.liftFun_embed]
          exact liftFun_le_top f b
        · rw [OrderEnclosure.liftFun_embed, OrderEnclosure.liftFun_embed]
          exact f.monotone (OrderEnclosure.embed.le_iff_le.mp hxy)
      · have hbot_val : OrderEnclosure.liftFun f ⊥ = ⊥ := by
          dsimp only [OrderEnclosure.liftFun]
          split_ifs with hex hbot
          · exact absurd ⟨hex.choose, hex.choose_spec.symm⟩ (OrderEnclosure.bot_not_mem_range hb)
          · rfl
          · exact absurd rfl hbot
        rw [hbot_val]
        exact bot_le
    · rcases OrderEnclosure.eq_bot_or_eq_top_or_mem_range y with rfl | rfl | ⟨w₂, rfl⟩
      · rw [le_antisymm hxy (bot_le : (⊥ : OrderEnclosure W) ≤ ⊤)]
      · exact le_rfl
      · rw [le_antisymm hxy (le_top : OrderEnclosure.embed w₂ ≤ (⊤ : OrderEnclosure W))]
    · rcases OrderEnclosure.eq_bot_or_eq_top_or_mem_range y with rfl | rfl | ⟨w₂, rfl⟩
      · have hb : ∀ w : W, w₁ ≤ w := fun w ↦
          OrderEnclosure.embed.le_iff_le.mp (hxy.trans bot_le)
        rw [OrderEnclosure.bot_eq_embed_of_isBot hb]
      · rw [OrderEnclosure.liftFun_embed]
        exact liftFun_le_top f w₁
      · rw [OrderEnclosure.liftFun_embed, OrderEnclosure.liftFun_embed]
        exact f.monotone (OrderEnclosure.embed.le_iff_le.mp hxy)

@[simp]
theorem OrderEnclosure.lift_embed {W P : Type*} [PartialOrder W]
    [PartialOrder P] [BoundedOrder P] (f : W →o P) (w : W) :
    OrderEnclosure.lift f (OrderEnclosure.embed w) = f w :=
  OrderEnclosure.liftFun_embed f w

theorem OrderEnclosure.lift_bot {W P : Type*} [PartialOrder W]
    [PartialOrder P] [BoundedOrder P] (f : W →o P)
    (hfb : ∀ b : W, (∀ w : W, b ≤ w) → f b = ⊥) :
    OrderEnclosure.lift f ⊥ = ⊥ :=
  OrderEnclosure.liftFun_bot f hfb

theorem OrderEnclosure.lift_top {W P : Type*} [PartialOrder W]
    [PartialOrder P] [BoundedOrder P] (f : W →o P)
    (hft : ∀ t : W, (∀ w : W, w ≤ t) → f t = ⊤) :
    OrderEnclosure.lift f ⊤ = ⊤ :=
  OrderEnclosure.liftFun_top f hft

/-- **Proposition 3.3.2 (uniqueness up to order-isomorphism)**: any minimal `[l-g]` poset `P`
containing `W` via an order-embedding `e : W ↪o P` (with distinct adjoined endpoints when `W`
is empty) is order-isomorphic to `OrderEnclosure W`. -/
@[expose] noncomputable def OrderEnclosure.isoOfMinimal {W P : Type*} [PartialOrder W]
    [PartialOrder P] [BoundedOrder P] (e : W ↪o P)
    (hcover : ∀ p : P, p = ⊥ ∨ p = ⊤ ∨ p ∈ Set.range e)
    (hbot : (∃ b : W, ∀ w : W, b ≤ w) → (⊥ : P) ∈ Set.range e)
    (htop : (∃ t : W, ∀ w : W, w ≤ t) → (⊤ : P) ∈ Set.range e)
    (hempty : IsEmpty W → (⊥ : P) ≠ ⊤) :
    OrderEnclosure W ≃o P where
  toFun := OrderEnclosure.lift e.toOrderHom
  invFun p :=
    @dite _ (∃ w : W, p = e w) (Classical.propDecidable _)
      (fun hw ↦ OrderEnclosure.embed hw.choose)
      (fun _ ↦ @ite _ (p = ⊥) (Classical.propDecidable _) ⊥ ⊤)
  left_inv x := by
    rcases OrderEnclosure.eq_bot_or_eq_top_or_mem_range x with rfl | rfl | ⟨w, rfl⟩
    · have hfb : ∀ b : W, (∀ w : W, b ≤ w) → e b = ⊥ := by
        intro b hb
        obtain ⟨b', hb'⟩ := hbot ⟨b, hb⟩
        exact le_antisymm (hb' ▸ e.monotone (hb b')) bot_le
      rw [OrderEnclosure.lift_bot _ hfb]
      dsimp only
      split_ifs with hex hpbot
      · obtain ⟨b, hb'⟩ : ∃ b : W, ∀ w : W, b ≤ w :=
          ⟨hex.choose, fun v ↦ e.le_iff_le.mp (hex.choose_spec ▸ bot_le)⟩
        rw [OrderEnclosure.bot_eq_embed_of_isBot hb']
        exact congrArg OrderEnclosure.embed
          (e.injective (hex.choose_spec.symm.trans (hfb b hb').symm))
      · rfl
      · exact absurd rfl hpbot
    · have hft : ∀ t : W, (∀ w : W, w ≤ t) → e t = ⊤ := by
        intro t ht
        obtain ⟨t', ht'⟩ := htop ⟨t, ht⟩
        exact le_antisymm le_top (ht' ▸ e.monotone (ht t'))
      rw [OrderEnclosure.lift_top _ hft]
      dsimp only
      split_ifs with hex hbt
      · obtain ⟨t, ht'⟩ : ∃ t : W, ∀ w : W, w ≤ t :=
          ⟨hex.choose, fun v ↦ e.le_iff_le.mp (hex.choose_spec ▸ le_top)⟩
        rw [OrderEnclosure.top_eq_embed_of_isTop ht']
        exact congrArg OrderEnclosure.embed
          (e.injective (hex.choose_spec.symm.trans (hft t ht').symm))
      · exfalso
        by_cases hne : Nonempty W
        · obtain ⟨w₀⟩ := hne
          exact hex ⟨w₀, le_antisymm (hbt ▸ (bot_le : (⊥ : P) ≤ e w₀))
            (le_top : e w₀ ≤ (⊤ : P))⟩
        · rw [not_nonempty_iff] at hne
          exact hempty hne hbt.symm
      · rfl
    · rw [OrderEnclosure.lift_embed]
      dsimp only [OrderEmbedding.toOrderHom_coe]
      split_ifs with hex hpbot
      · exact congrArg OrderEnclosure.embed (e.injective hex.choose_spec.symm)
      · exact absurd ⟨w, rfl⟩ hex
      · exact absurd ⟨w, rfl⟩ hex
  right_inv p := by
    dsimp only
    rcases hcover p with rfl | rfl | ⟨w, rfl⟩
    · split_ifs with hex hpbot
      · rw [OrderEnclosure.lift_embed]
        exact hex.choose_spec.symm
      · have hfb : ∀ b : W, (∀ w : W, b ≤ w) → e b = ⊥ := by
          intro b hb
          obtain ⟨b', hb'⟩ := hbot ⟨b, hb⟩
          exact absurd ⟨b', hb'.symm⟩ hex
        exact OrderEnclosure.lift_bot _ hfb
      · exact absurd rfl hpbot
    · split_ifs with hex hbt
      · rw [OrderEnclosure.lift_embed]
        exact hex.choose_spec.symm
      · exfalso
        by_cases hne : Nonempty W
        · obtain ⟨w₀⟩ := hne
          exact hex ⟨w₀, le_antisymm (hbt ▸ (bot_le : (⊥ : P) ≤ e w₀))
            (le_top : e w₀ ≤ (⊤ : P))⟩
        · rw [not_nonempty_iff] at hne
          exact hempty hne hbt.symm
      · have hft : ∀ t : W, (∀ w : W, w ≤ t) → e t = ⊤ := by
          intro t ht
          obtain ⟨t', ht'⟩ := htop ⟨t, ht⟩
          exact absurd ⟨t', ht'.symm⟩ hex
        exact OrderEnclosure.lift_top _ hft
    · split_ifs with hex hpbot
      · rw [OrderEnclosure.lift_embed]
        exact hex.choose_spec.symm
      · exact absurd ⟨w, rfl⟩ hex
      · exact absurd ⟨w, rfl⟩ hex
  map_rel_iff' {x y} := by
    refine ⟨fun hxy ↦ ?_, fun hxy ↦ (OrderEnclosure.lift e.toOrderHom).monotone hxy⟩
    change OrderEnclosure.lift e.toOrderHom x ≤ OrderEnclosure.lift e.toOrderHom y at hxy
    rcases OrderEnclosure.eq_bot_or_eq_top_or_mem_range x with rfl | rfl | ⟨w₁, rfl⟩
    · exact bot_le
    · rcases OrderEnclosure.eq_bot_or_eq_top_or_mem_range y with rfl | rfl | ⟨w₂, rfl⟩
      · have hfb : ∀ b : W, (∀ w : W, b ≤ w) → e b = ⊥ := by
          intro b hb
          obtain ⟨b', hb'⟩ := hbot ⟨b, hb⟩
          exact le_antisymm (hb' ▸ e.monotone (hb b')) bot_le
        have hft : ∀ t : W, (∀ w : W, w ≤ t) → e t = ⊤ := by
          intro t ht
          obtain ⟨t', ht'⟩ := htop ⟨t, ht⟩
          exact le_antisymm le_top (ht' ▸ e.monotone (ht t'))
        rw [OrderEnclosure.lift_top _ hft, OrderEnclosure.lift_bot _ hfb] at hxy
        by_cases hne : Nonempty W
        · obtain ⟨w₀⟩ := hne
          have hbot_w₀ : (⊥ : P) = e w₀ :=
            le_antisymm bot_le (le_top.trans (hxy.trans bot_le))
          have htop_w₀ : (⊤ : P) = e w₀ :=
            le_antisymm (hxy.trans bot_le) le_top
          have hb : ∀ w : W, w₀ ≤ w := fun w ↦ e.le_iff_le.mp (hbot_w₀ ▸ bot_le)
          have ht : ∀ w : W, w ≤ w₀ := fun w ↦ e.le_iff_le.mp (htop_w₀ ▸ le_top)
          rw [OrderEnclosure.top_eq_embed_of_isTop ht, OrderEnclosure.bot_eq_embed_of_isBot hb]
        · rw [not_nonempty_iff] at hne
          exact absurd (le_antisymm bot_le hxy) (hempty hne)
      · exact le_rfl
      · have hft : ∀ t : W, (∀ w : W, w ≤ t) → e t = ⊤ := by
          intro t ht
          obtain ⟨t', ht'⟩ := htop ⟨t, ht⟩
          exact le_antisymm le_top (ht' ▸ e.monotone (ht t'))
        rw [OrderEnclosure.lift_top _ hft, OrderEnclosure.lift_embed] at hxy
        have ht : ∀ w : W, w ≤ w₂ := fun w ↦
          e.le_iff_le.mp (le_top.trans hxy)
        rw [OrderEnclosure.top_eq_embed_of_isTop ht]
    · rcases OrderEnclosure.eq_bot_or_eq_top_or_mem_range y with rfl | rfl | ⟨w₂, rfl⟩
      · have hfb : ∀ b : W, (∀ w : W, b ≤ w) → e b = ⊥ := by
          intro b hb
          obtain ⟨b', hb'⟩ := hbot ⟨b, hb⟩
          exact le_antisymm (hb' ▸ e.monotone (hb b')) bot_le
        rw [OrderEnclosure.lift_embed, OrderEnclosure.lift_bot _ hfb] at hxy
        have hb : ∀ w : W, w₁ ≤ w := fun w ↦
          e.le_iff_le.mp (hxy.trans bot_le)
        rw [OrderEnclosure.bot_eq_embed_of_isBot hb]
      · exact le_top
      · rw [OrderEnclosure.lift_embed, OrderEnclosure.lift_embed] at hxy
        exact OrderEnclosure.embed.monotone (e.le_iff_le.mp hxy)

@[simp]
theorem OrderEnclosure.isoOfMinimal_embed {W P : Type*} [PartialOrder W]
    [PartialOrder P] [BoundedOrder P] (e : W ↪o P)
    (hcover : ∀ p : P, p = ⊥ ∨ p = ⊤ ∨ p ∈ Set.range e)
    (hbot : (∃ b : W, ∀ w : W, b ≤ w) → (⊥ : P) ∈ Set.range e)
    (htop : (∃ t : W, ∀ w : W, w ≤ t) → (⊤ : P) ∈ Set.range e)
    (hempty : IsEmpty W → (⊥ : P) ≠ ⊤) (w : W) :
    (OrderEnclosure.isoOfMinimal e hcover hbot htop hempty) (OrderEnclosure.embed w) = e w :=
  OrderEnclosure.lift_embed e.toOrderHom w

/-- Range-preserving extension of a function `F : W → ℝ` to the minimal `[l-g]`
order-enclosure `OrderEnclosure W`, setting `F ⊥ = sInf (Set.range F)` and
`F ⊤ = sSup (Set.range F)` when `W` lacks a least or greatest element (Proposition 3.3.2). -/
@[expose] noncomputable def OrderEnclosure.extendGF {W : Type*} [PartialOrder W]
    (F : W → ℝ) (x : OrderEnclosure W) : ℝ :=
  @dite _ (∃ w : W, x = OrderEnclosure.embed w) (Classical.propDecidable _)
    (fun hw ↦ F hw.choose)
    (fun _ ↦ @ite _ (x = ⊥) (Classical.propDecidable _)
      (sInf (Set.range F)) (sSup (Set.range F)))

@[simp]
theorem OrderEnclosure.extendGF_embed {W : Type*} [PartialOrder W] (F : W → ℝ) (w : W) :
    OrderEnclosure.extendGF F (OrderEnclosure.embed w) = F w := by
  dsimp only [OrderEnclosure.extendGF]
  split_ifs with hex hbot
  · exact congrArg F (OrderEnclosure.embed.injective hex.choose_spec.symm)
  · exact absurd ⟨w, rfl⟩ hex
  · exact absurd ⟨w, rfl⟩ hex

theorem OrderEnclosure.extendGF_bot {W : Type*} [PartialOrder W] (F : W → ℝ)
    (hnb : ¬ ∃ b : W, ∀ w : W, b ≤ w) :
    OrderEnclosure.extendGF F ⊥ = sInf (Set.range F) := by
  dsimp only [OrderEnclosure.extendGF]
  split_ifs with hex hbot
  · exact absurd ⟨hex.choose, hex.choose_spec.symm⟩ (OrderEnclosure.bot_not_mem_range hnb)
  · rfl
  · exact absurd rfl hbot

theorem OrderEnclosure.extendGF_top {W : Type*} [PartialOrder W] (F : W → ℝ)
    (hnt : ¬ ∃ t : W, ∀ w : W, w ≤ t) :
    OrderEnclosure.extendGF F ⊤ = sSup (Set.range F) := by
  dsimp only [OrderEnclosure.extendGF]
  split_ifs with hex hbt
  · exact absurd ⟨hex.choose, hex.choose_spec.symm⟩ (OrderEnclosure.top_not_mem_range hnt)
  · exfalso
    by_cases hne : Nonempty W
    · obtain ⟨w₀⟩ := hne
      have hbw : OrderEnclosure.embed w₀ = ⊥ :=
        (le_antisymm bot_le (hbt ▸ le_top)).symm
      exact OrderEnclosure.bot_not_mem_range (fun ⟨b, hb⟩ ↦ hnt ⟨b, fun w ↦ by
        have hw' : OrderEnclosure.embed w = OrderEnclosure.embed b :=
          le_antisymm (le_top.trans (hbt.trans (OrderEnclosure.bot_eq_embed_of_isBot hb)).le)
            (OrderEnclosure.embed.monotone (hb w))
        exact (OrderEnclosure.embed.injective hw').le⟩) ⟨w₀, hbw⟩
    · rw [not_nonempty_iff] at hne
      have hnb : ¬ ∃ b : W, ∀ w : W, b ≤ w := fun ⟨b, _⟩ ↦ hne.elim b
      have hb_v : ((⊥ : OrderEnclosure W)).val = WithTop.some ⊥ := by
        change (OrderEnclosure.botElem W).val = WithTop.some ⊥
        dsimp only [OrderEnclosure.botElem]
        split_ifs
        rfl
      have ht_v : ((⊤ : OrderEnclosure W)).val = ⊤ := by
        change (OrderEnclosure.topElem W).val = ⊤
        dsimp only [OrderEnclosure.topElem]
        split_ifs
        rfl
      have := congrArg OrderEnclosure.val hbt
      rw [ht_v, hb_v] at this
      cases this
  · rfl

/-- **Proposition 3.3.2 (grading function extension)**: if `F : W → ℝ` is a grading function on a
nonempty poset `W` and any missing endpoint has a finite infimum/supremum not attained on `W`,
then `OrderEnclosure.extendGF F` is a grading function on `OrderEnclosure W`. -/
theorem OrderEnclosure.isGradingFunction_extendGF {W : Type*} [PartialOrder W] [Nonempty W]
    {F : W → ℝ} (hF : IsGradingFunction F)
    (hbot : (∃ b : W, ∀ w : W, b ≤ w) ∨
      (BddBelow (Set.range F) ∧ sInf (Set.range F) ∉ Set.range F))
    (htop : (∃ t : W, ∀ w : W, w ≤ t) ∨
      (BddAbove (Set.range F) ∧ sSup (Set.range F) ∉ Set.range F)) :
    IsGradingFunction (OrderEnclosure.extendGF F) := by
  have hbot_lt : ∀ w : W, (⊥ : OrderEnclosure W) < OrderEnclosure.embed w →
      OrderEnclosure.extendGF F ⊥ < F w := by
    intro w hlt
    rcases hbot with ⟨b, hb⟩ | ⟨hbdd, hnmem⟩
    · rw [OrderEnclosure.bot_eq_embed_of_isBot hb] at hlt ⊢
      rw [OrderEnclosure.extendGF_embed]
      exact hF (OrderEnclosure.embed.lt_iff_lt.mp hlt)
    · have hnb : ¬ ∃ b : W, ∀ v : W, b ≤ v := by
        rintro ⟨b, hb⟩
        have hinf_eq : sInf (Set.range F) = F b :=
          le_antisymm (csInf_le hbdd ⟨b, rfl⟩)
            (le_csInf (Set.range_nonempty F) (by rintro _ ⟨v, rfl⟩; exact hF.monotone (hb v)))
        exact hnmem (hinf_eq ▸ ⟨b, rfl⟩)
      rw [OrderEnclosure.extendGF_bot F hnb]
      exact lt_of_le_of_ne (csInf_le hbdd ⟨w, rfl⟩) fun heq ↦ hnmem ⟨w, heq.symm⟩
  have hlt_top : ∀ w : W, OrderEnclosure.embed w < (⊤ : OrderEnclosure W) →
      F w < OrderEnclosure.extendGF F ⊤ := by
    intro w hlt
    rcases htop with ⟨t, ht⟩ | ⟨hbdd, hnmem⟩
    · rw [OrderEnclosure.top_eq_embed_of_isTop ht] at hlt ⊢
      rw [OrderEnclosure.extendGF_embed]
      exact hF (OrderEnclosure.embed.lt_iff_lt.mp hlt)
    · have hnt : ¬ ∃ t : W, ∀ v : W, v ≤ t := by
        rintro ⟨t, ht⟩
        have hsup_eq : sSup (Set.range F) = F t :=
          le_antisymm
            (csSup_le (Set.range_nonempty F) (by rintro _ ⟨v, rfl⟩; exact hF.monotone (ht v)))
            (le_csSup hbdd ⟨t, rfl⟩)
        exact hnmem (hsup_eq ▸ ⟨t, rfl⟩)
      rw [OrderEnclosure.extendGF_top F hnt]
      exact lt_of_le_of_ne (le_csSup hbdd ⟨w, rfl⟩) fun heq ↦ hnmem ⟨w, heq⟩
  have hbot_le : ∀ w : W, OrderEnclosure.extendGF F ⊥ ≤ F w := by
    intro w
    rcases eq_or_lt_of_le (bot_le : (⊥ : OrderEnclosure W) ≤ OrderEnclosure.embed w) with h | h
    · rw [h, OrderEnclosure.extendGF_embed]
    · exact (hbot_lt w h).le
  have hle_top : ∀ w : W, F w ≤ OrderEnclosure.extendGF F ⊤ := by
    intro w
    rcases eq_or_lt_of_le (le_top : OrderEnclosure.embed w ≤ (⊤ : OrderEnclosure W)) with h | h
    · rw [← h, OrderEnclosure.extendGF_embed]
    · exact (hlt_top w h).le
  intro x y hxy
  rcases OrderEnclosure.eq_bot_or_eq_top_or_mem_range x with rfl | rfl | ⟨w₁, rfl⟩
  · rcases OrderEnclosure.eq_bot_or_eq_top_or_mem_range y with rfl | rfl | ⟨w₂, rfl⟩
    · exact absurd hxy (lt_irrefl _)
    · obtain ⟨w₀⟩ := ‹Nonempty W›
      rcases eq_or_lt_of_le (bot_le : (⊥ : OrderEnclosure W) ≤ OrderEnclosure.embed w₀) with h | h
      · have htop_gt : OrderEnclosure.embed w₀ < (⊤ : OrderEnclosure W) := by
          rw [← h]; exact hxy
        calc
          OrderEnclosure.extendGF F ⊥ = F w₀ := by rw [h, OrderEnclosure.extendGF_embed]
          _ < OrderEnclosure.extendGF F ⊤ := hlt_top w₀ htop_gt
      · exact (hbot_lt w₀ h).trans_le (hle_top w₀)
    · rw [OrderEnclosure.extendGF_embed]
      exact hbot_lt w₂ hxy
  · exact absurd hxy (not_lt_of_ge le_top)
  · rcases OrderEnclosure.eq_bot_or_eq_top_or_mem_range y with rfl | rfl | ⟨w₂, rfl⟩
    · exact absurd hxy (not_lt_of_ge bot_le)
    · rw [OrderEnclosure.extendGF_embed]
      exact hlt_top w₁ hxy
    · rw [OrderEnclosure.extendGF_embed, OrderEnclosure.extendGF_embed]
      exact hF (OrderEnclosure.embed.lt_iff_lt.mp hxy)

/-- **Proposition 3.3.2 (exact necessity and sufficiency of extension conditions)**:
for any grading function `F : W → ℝ`, `OrderEnclosure.extendGF F` is a grading function
on `OrderEnclosure W` if and only if `W` is nonempty and any missing endpoint has a finite
infimum/supremum not attained on `W`. -/
theorem OrderEnclosure.isGradingFunction_extendGF_iff {W : Type*} [PartialOrder W]
    {F : W → ℝ} (hF : IsGradingFunction F) :
    IsGradingFunction (OrderEnclosure.extendGF F) ↔
      Nonempty W ∧
        ((∃ b : W, ∀ w : W, b ≤ w) ∨
          (BddBelow (Set.range F) ∧ sInf (Set.range F) ∉ Set.range F)) ∧
        ((∃ t : W, ∀ w : W, w ≤ t) ∨
          (BddAbove (Set.range F) ∧ sSup (Set.range F) ∉ Set.range F)) := by
  refine ⟨fun hExt ↦ ?_, fun ⟨hne, hbot, htop⟩ ↦
    @OrderEnclosure.isGradingFunction_extendGF W _ hne F hF hbot htop⟩
  have hne : Nonempty W := by
    by_contra hnot
    rw [not_nonempty_iff] at hnot
    have hnb : ¬ ∃ b : W, ∀ w : W, b ≤ w := fun ⟨b, _⟩ ↦ isEmptyElim b
    have hnt : ¬ ∃ t : W, ∀ w : W, w ≤ t := fun ⟨t, _⟩ ↦ isEmptyElim t
    have hlt : (⊥ : OrderEnclosure W) < (⊤ : OrderEnclosure W) := by
      refine lt_of_le_of_ne bot_le ?_
      intro heq
      have hval : (OrderEnclosure.botElem W).val = (OrderEnclosure.topElem W).val :=
        congrArg OrderEnclosure.val heq
      change (OrderEnclosure.botElem W).val = (OrderEnclosure.topElem W).val at hval
      dsimp only [OrderEnclosure.botElem, OrderEnclosure.topElem] at hval
      rw [dite_eq_right_of_eq_false (eq_false hnb),
        dite_eq_right_of_eq_false (eq_false hnt)] at hval
      cases hval
    have hlt_val := hExt hlt
    rw [OrderEnclosure.extendGF_bot F hnb, OrderEnclosure.extendGF_top F hnt] at hlt_val
    have hr : Set.range F = ∅ := Set.range_eq_empty F
    rw [hr, Real.sInf_empty, Real.sSup_empty] at hlt_val
    exact lt_irrefl 0 hlt_val
  refine ⟨hne, ?_, ?_⟩
  · by_cases hb : ∃ b : W, ∀ w : W, b ≤ w
    · exact Or.inl hb
    · refine Or.inr ⟨?_, ?_⟩
      · refine ⟨sInf (Set.range F), ?_⟩
        rintro _ ⟨w, rfl⟩
        have hlt : (⊥ : OrderEnclosure W) < OrderEnclosure.embed w :=
          lt_of_le_of_ne bot_le fun h ↦ OrderEnclosure.bot_not_mem_range hb ⟨w, h.symm⟩
        have hlt_val := hExt hlt
        rw [OrderEnclosure.extendGF_bot F hb, OrderEnclosure.extendGF_embed] at hlt_val
        exact hlt_val.le
      · rintro ⟨w, hw⟩
        have hlt : (⊥ : OrderEnclosure W) < OrderEnclosure.embed w :=
          lt_of_le_of_ne bot_le fun h ↦ OrderEnclosure.bot_not_mem_range hb ⟨w, h.symm⟩
        have hlt_val := hExt hlt
        rw [OrderEnclosure.extendGF_bot F hb, OrderEnclosure.extendGF_embed, hw] at hlt_val
        exact lt_irrefl _ hlt_val
  · by_cases ht : ∃ t : W, ∀ w : W, w ≤ t
    · exact Or.inl ht
    · refine Or.inr ⟨?_, ?_⟩
      · refine ⟨sSup (Set.range F), ?_⟩
        rintro _ ⟨w, rfl⟩
        have hlt : OrderEnclosure.embed w < (⊤ : OrderEnclosure W) :=
          lt_of_le_of_ne le_top fun h ↦ OrderEnclosure.top_not_mem_range ht ⟨w, h⟩
        have hlt_val := hExt hlt
        rw [OrderEnclosure.extendGF_top F ht, OrderEnclosure.extendGF_embed] at hlt_val
        exact hlt_val.le
      · rintro ⟨w, hw⟩
        have hlt : OrderEnclosure.embed w < (⊤ : OrderEnclosure W) :=
          lt_of_le_of_ne le_top fun h ↦ OrderEnclosure.top_not_mem_range ht ⟨w, h⟩
        have hlt_val := hExt hlt
        rw [OrderEnclosure.extendGF_top F ht, OrderEnclosure.extendGF_embed, hw] at hlt_val
        exact lt_irrefl _ hlt_val

/-- The extended grading function `OrderEnclosure.extendGF F` takes all its values inside
`[sInf (Set.range F), sSup (Set.range F)]` whenever `Set.range F` is bounded. -/
theorem OrderEnclosure.range_extendGF_subset_Icc {W : Type*} [PartialOrder W] [Nonempty W]
    {F : W → ℝ}
    (hbdd_below : BddBelow (Set.range F)) (hbdd_above : BddAbove (Set.range F)) :
    Set.range (OrderEnclosure.extendGF F) ⊆
      Set.Icc (sInf (Set.range F)) (sSup (Set.range F)) := by
  rintro _ ⟨x, rfl⟩
  rcases OrderEnclosure.eq_bot_or_eq_top_or_mem_range x with rfl | rfl | ⟨w, rfl⟩
  · by_cases hb : ∃ b : W, ∀ w : W, b ≤ w
    · obtain ⟨b, hb'⟩ := hb
      rw [OrderEnclosure.bot_eq_embed_of_isBot hb', OrderEnclosure.extendGF_embed]
      exact ⟨csInf_le hbdd_below ⟨b, rfl⟩, le_csSup hbdd_above ⟨b, rfl⟩⟩
    · rw [OrderEnclosure.extendGF_bot F hb]
      obtain ⟨w₀⟩ := ‹Nonempty W›
      exact ⟨le_rfl, (csInf_le hbdd_below ⟨w₀, rfl⟩).trans (le_csSup hbdd_above ⟨w₀, rfl⟩)⟩
  · by_cases ht : ∃ t : W, ∀ w : W, w ≤ t
    · obtain ⟨t, ht'⟩ := ht
      rw [OrderEnclosure.top_eq_embed_of_isTop ht', OrderEnclosure.extendGF_embed]
      exact ⟨csInf_le hbdd_below ⟨t, rfl⟩, le_csSup hbdd_above ⟨t, rfl⟩⟩
    · rw [OrderEnclosure.extendGF_top F ht]
      obtain ⟨w₀⟩ := ‹Nonempty W›
      exact ⟨(csInf_le hbdd_below ⟨w₀, rfl⟩).trans (le_csSup hbdd_above ⟨w₀, rfl⟩), le_rfl⟩
  · rw [OrderEnclosure.extendGF_embed]
    exact ⟨csInf_le hbdd_below ⟨w, rfl⟩, le_csSup hbdd_above ⟨w, rfl⟩⟩

/-- Serial concatenation condition for a finite sequence of `[l-g]` blocks `B 0, ..., B (K - 1)`
embedded into `W`: $g(B_k) = l(B_{k+1})$ for $k + 1 < K$. Standalone structural predicate
formalizing the serial block-chain condition of Section 3.3 (linked to
`IsSerialBlockChain.emb_le_of_lt`); `blockChainRelDiv` computes Equation `(5)` directly from
the block embeddings `emb`. -/
@[expose] def IsSerialBlockChain {W : Type*} [Preorder W] {K : ℕ}
    {B : Fin K → Type*} [∀ k, Preorder (B k)] [∀ k, BoundedOrder (B k)]
    (emb : ∀ k : Fin K, B k ↪o W) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < K),
    emb ⟨k, Nat.lt_of_succ_lt hk⟩ ⊤ = emb ⟨k + 1, hk⟩ ⊥

theorem isSerialBlockChain_def {W : Type*} [Preorder W] {K : ℕ}
    {B : Fin K → Type*} [∀ k, Preorder (B k)] [∀ k, BoundedOrder (B k)]
    (emb : ∀ k : Fin K, B k ↪o W) :
    IsSerialBlockChain emb ↔
      ∀ (k : ℕ) (hk : k + 1 < K),
        emb ⟨k, Nat.lt_of_succ_lt hk⟩ ⊤ = emb ⟨k + 1, hk⟩ ⊥ :=
  Iff.rfl

/-- In a serial block-chain, every element of an earlier block `B j` precedes every element
of a strictly later block `B k` (`j < k`) in the ambient preorder `W`. -/
theorem IsSerialBlockChain.emb_le_of_lt {W : Type*} [Preorder W] {K : ℕ}
    {B : Fin K → Type*} [∀ k, Preorder (B k)] [∀ k, BoundedOrder (B k)]
    {emb : ∀ k : Fin K, B k ↪o W} (hserial : IsSerialBlockChain emb)
    {j k : Fin K} (hjk : j < k) (x : B j) (y : B k) :
    emb j x ≤ emb k y := by
  have hprefix : ∀ m : ℕ, ∀ hm : m < K, j.val ≤ m →
      emb j ⊤ ≤ emb ⟨m, hm⟩ ⊤ := by
    intro m
    induction m with
    | zero =>
      intro hm hjm
      have hj0 : j = ⟨0, hm⟩ := Fin.ext (Nat.le_zero.mp hjm)
      exact (congrArg (fun t ↦ emb t ⊤) hj0).le
    | succ m ih =>
      intro hm1 hjm
      rcases eq_or_lt_of_le hjm with heq | hlt
      · have hjeq : j = ⟨m + 1, hm1⟩ := Fin.ext heq
        exact (congrArg (fun t ↦ emb t ⊤) hjeq).le
      · have hm : m < K := Nat.lt_of_succ_lt hm1
        have h1 : emb j ⊤ ≤ emb ⟨m, hm⟩ ⊤ := ih hm (by omega)
        have h2 : emb ⟨m, hm⟩ ⊤ = emb ⟨m + 1, hm1⟩ ⊥ := hserial m hm1
        have h3 : emb ⟨m + 1, hm1⟩ ⊥ ≤ emb ⟨m + 1, hm1⟩ ⊤ :=
          (emb ⟨m + 1, hm1⟩).monotone bot_le
        exact le_trans h1 (le_trans h2.le h3)
  have hjk' : j.val < k.val := Fin.lt_def.mp hjk
  have hk_pos : 0 < k.val := Nat.lt_of_le_of_lt (Nat.zero_le j.val) hjk'
  have hm1 : k.val - 1 + 1 < K := by
    have hk_lt : k.val < K := k.isLt
    omega
  have hm : k.val - 1 < K := Nat.lt_of_succ_lt hm1
  have hjm : j.val ≤ k.val - 1 := by omega
  have htop_le : emb j ⊤ ≤ emb ⟨k.val - 1, hm⟩ ⊤ := hprefix (k.val - 1) hm hjm
  have hbot_eq : emb ⟨k.val - 1, hm⟩ ⊤ = emb ⟨k.val - 1 + 1, hm1⟩ ⊥ :=
    hserial (k.val - 1) hm1
  have hk_mk : (⟨k.val - 1 + 1, hm1⟩ : Fin K) = k := Fin.ext (Nat.sub_add_cancel hk_pos)
  have hmid : emb j ⊤ ≤ emb k ⊥ :=
    le_trans htop_le (hbot_eq.trans (congrArg (fun t ↦ emb t ⊥) hk_mk)).le
  exact le_trans ((emb j).monotone le_top) (le_trans hmid ((emb k).monotone bot_le))

/-- Relative Divergence on a block-chain $W = W_1 \cup \cdots \cup W_K$ as the sum of block
Relative Divergences (Equation `(5)` of the source), defined directly from the block embeddings
`emb`. -/
@[expose] def blockChainRelDiv {W : Type*} [Preorder W] {K : ℕ}
    {B : Fin K → Type*} [∀ k, Preorder (B k)]
    (emb : ∀ k : Fin K, B k ↪o W)
    (blockRD : ∀ k : Fin K, (B k → ℝ) → (B k → ℝ) → ℝ)
    (F G : W → ℝ) : ℝ :=
  ∑ k : Fin K, blockRD k (F ∘ emb k) (G ∘ emb k)

theorem blockChainRelDiv_def {W : Type*} [Preorder W] {K : ℕ}
    {B : Fin K → Type*} [∀ k, Preorder (B k)]
    (emb : ∀ k : Fin K, B k ↪o W)
    (blockRD : ∀ k : Fin K, (B k → ℝ) → (B k → ℝ) → ℝ)
    (F G : W → ℝ) :
    blockChainRelDiv emb blockRD F G =
      ∑ k : Fin K, blockRD k (F ∘ emb k) (G ∘ emb k) :=
  rfl

/-- Shift invariance of `blockChainRelDiv` when every block RD is shift-invariant. -/
theorem blockChainRelDiv_add_const {W : Type*} [Preorder W] {K : ℕ}
    {B : Fin K → Type*} [∀ k, Preorder (B k)]
    (emb : ∀ k : Fin K, B k ↪o W)
    (blockRD : ∀ k : Fin K, (B k → ℝ) → (B k → ℝ) → ℝ)
    (hshift : ∀ (k : Fin K) (f g : B k → ℝ) (c d : ℝ),
      blockRD k (fun x ↦ c + f x) (fun x ↦ d + g x) = blockRD k f g)
    (F G : W → ℝ) (c d : ℝ) :
    blockChainRelDiv emb blockRD (fun w ↦ c + F w) (fun w ↦ d + G w) =
      blockChainRelDiv emb blockRD F G := by
  simp only [blockChainRelDiv_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact hshift k (F ∘ emb k) (G ∘ emb k) c d

/-- Positive homogeneity of `blockChainRelDiv` when every block RD is homogeneous. -/
theorem blockChainRelDiv_const_mul {W : Type*} [Preorder W] {K : ℕ}
    {B : Fin K → Type*} [∀ k, Preorder (B k)]
    (emb : ∀ k : Fin K, B k ↪o W)
    (blockRD : ∀ k : Fin K, (B k → ℝ) → (B k → ℝ) → ℝ)
    (hmul : ∀ (k : Fin K) (f g : B k → ℝ) {c : ℝ}, c ≠ 0 →
      blockRD k (fun x ↦ c * f x) (fun x ↦ c * g x) = c * blockRD k f g)
    (F G : W → ℝ) {c : ℝ} (hc : c ≠ 0) :
    blockChainRelDiv emb blockRD (fun w ↦ c * F w) (fun w ↦ c * G w) =
      c * blockChainRelDiv emb blockRD F G := by
  simp only [blockChainRelDiv_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact hmul k (F ∘ emb k) (G ∘ emb k) hc

/-- Relative Divergence on an even-sided split-chain as the infimum of `chainRelDiv F G (c i)`
over a family of maximal chains `c : ι → (Fin (L + 1) ↪o W)` of common length `L`
(Equation `(6)` of the source). -/
@[expose] noncomputable def evenSidedSplitChainRelDiv {W : Type*} [Preorder W]
    {ι : Type*} {L : ℕ} (F G : W → ℝ) (c : ι → (Fin (L + 1) ↪o W)) : ℝ :=
  ⨅ i : ι, chainRelDiv F G (c i)

theorem evenSidedSplitChainRelDiv_def {W : Type*} [Preorder W]
    {ι : Type*} {L : ℕ} (F G : W → ℝ) (c : ι → (Fin (L + 1) ↪o W)) :
    evenSidedSplitChainRelDiv F G c = ⨅ i : ι, chainRelDiv F G (c i) :=
  rfl

/-- Shift invariance of `evenSidedSplitChainRelDiv`. -/
theorem evenSidedSplitChainRelDiv_add_const {W : Type*} [Preorder W]
    {ι : Type*} {L : ℕ} (F G : W → ℝ) (c : ι → (Fin (L + 1) ↪o W)) (a b : ℝ) :
    evenSidedSplitChainRelDiv (fun w ↦ a + F w) (fun w ↦ b + G w) c =
      evenSidedSplitChainRelDiv F G c := by
  simp only [evenSidedSplitChainRelDiv_def, chainRelDiv_add_const]

/-- On the 6-element independent events poset, `evenSidedSplitChainRelDiv` over the two
maximal chains `indepMaxChain₁` and `indepMaxChain₂` equals `indepEventsObj p₁ p₂ x`. -/
theorem evenSidedSplitChainRelDiv_indepPoset (p₁ p₂ x : ℝ) :
    evenSidedSplitChainRelDiv (indepTrialGF p₁ p₂ x) indepNullGF
      (fun b : Bool ↦ cond b indepMaxChain₁ indepMaxChain₂) =
      indepEventsObj p₁ p₂ x := by
  simp only [evenSidedSplitChainRelDiv_def]
  have hconst : (fun b : Bool ↦
      chainRelDiv (indepTrialGF p₁ p₂ x) indepNullGF
        (cond b indepMaxChain₁ indepMaxChain₂)) =
      fun _ : Bool ↦ indepEventsObj p₁ p₂ x := by
    ext b
    cases b <;> simp [chainRelDiv_indepMaxChain₁, chainRelDiv_indepMaxChain₂]
  rw [hconst, ciInf_const]

end

end Papers.arxiv_2510_04314
