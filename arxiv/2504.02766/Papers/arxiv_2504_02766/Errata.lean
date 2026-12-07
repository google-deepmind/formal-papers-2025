module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujun Huang, Marius Furter, Gioele Zardini,
   "On Composable and Parametric Uncertainty in Systems Co-Design", arXiv:2504.02766 (v2),
   https://arxiv.org/abs/2504.02766. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.UpperLower.DesignProblem
public import PaperLib.Order.UpperLower.UpperSetSigma

import Papers.arxiv_2504_02766.Distributional

/-!
# Compiled-Source Discrepancy Counterexamples and Repairs (`arXiv:2504.02766v2`)

This module provides compiling Lean 4 counterexamples on genuine carriers satisfying every standing
and local assumption of `arXiv:2504.02766v2`, together with sharp repaired theorems, for the two
discrepancies identified in the compiled source:
1. **Query order direction (`chapters/dp_background.tex:221`, item 2)**:
   `q' : R → U(Fᵒᵈ)` is stated to be monotone into `U(Fᵒᵈ)` (ordered by reverse inclusion
   `U ≤ V ↔ V ⊆ U`). Since increasing resources enlarges the set of feasible functionalities,
   `q'` is antitone into `UpperSet Fᵒᵈ` (equivalently monotone into `(UpperSet Fᵒᵈ)ᵒᵈ`).
2. **Product-$\sigma$-algebra measurability and independent-product lifting of binary DP
   operations (`chapters/uncertain_dp.tex:47-61`, `chapters/uncertain_dp.tex:250-256`,
   `chapters/appendix.tex:11-21`)**:
   over uncountable posets such as `ℝ` and `ℝ≥0` (the carriers of Section 4), the upper-set
   $\sigma$-algebra of a product poset strictly refines the product of the marginal upper-set
   $\sigma$-algebras (`upperSet (DP₁ × DP₂) ≠ upperSet DP₁ ⊗ upperSet DP₂`), and none of the four
   binary operations (`series`, `parallel`, `⊔`, `⊓`) is measurable with respect to
   `upperSet DP₁ ⊗ upperSet DP₂`.

## Main declarations

- `Papers.arxiv_2504_02766.erratum_query_maxFunctionalities_not_monotone`
- `Papers.arxiv_2504_02766.repaired_query_maxFunctionalities_antitone`
- `Papers.arxiv_2504_02766.erratum_dp_series_not_measurable_prod`
- `Papers.arxiv_2504_02766.erratum_dp_parallel_not_measurable_prod`
- `Papers.arxiv_2504_02766.erratum_dp_union_not_measurable_prod`
- `Papers.arxiv_2504_02766.erratum_dp_inter_not_measurable_prod`
- `Papers.arxiv_2504_02766.erratum_dp_product_sigma_algebra_strict`
- `Papers.arxiv_2504_02766.erratum_rat_dp_series_not_measurable_prod`
- `Papers.arxiv_2504_02766.repaired_distributional_binary_operations`
-/

public section

namespace Papers.arxiv_2504_02766

open MeasureTheory MeasurableSpace Order OrderDual ProbabilityTheory Set

section QueryDirectionErratum

/-- Counterexample to `chapters/dp_background.tex:221` (Definition 12, item 2):
for `F = R = Bool` (`false < true`) and `dp = DesignProblem.id Bool`, `false ≤ true` holds in `R`,
yet `ofDual (dp.maxFunctionalities false) ≤ ofDual (dp.maxFunctionalities true)` fails in
`UpperSet Boolᵒᵈ` (under the paper's reverse-inclusion order `U ≤ V ↔ V ⊆ U`). -/
theorem erratum_query_maxFunctionalities_not_monotone :
    ∃ (dp : DesignProblem Bool Bool) (r₁ r₂ : Bool),
      r₁ ≤ r₂ ∧
        ¬ ((ofDual (dp.maxFunctionalities r₁) : UpperSet Boolᵒᵈ) ≤
          ofDual (dp.maxFunctionalities r₂)) := by
  refine ⟨DesignProblem.id Bool, false, true, Bool.false_le true, ?_⟩
  intro hle
  have hmem : toDual true ∈ ofDual ((DesignProblem.id Bool).maxFunctionalities true) :=
    (le_rfl : (true : Bool) ≤ true)
  have hfalse : toDual true ∈ ofDual ((DesignProblem.id Bool).maxFunctionalities false) :=
    hle hmem
  have hle_bool : (true : Bool) ≤ false := hfalse
  exact absurd hle_bool (by decide)

/-- Sharp repair of `chapters/dp_background.tex:221` (Definition 12, item 2):
for every pair of posets `F, R` and every `dp : DesignProblem F R`, the functionality query is
antitone into `UpperSet Fᵒᵈ` (equivalently monotone into `(UpperSet Fᵒᵈ)ᵒᵈ`). -/
theorem repaired_query_maxFunctionalities_antitone
    {F R : Type*} [PartialOrder F] [PartialOrder R] (dp : DesignProblem F R) :
    Antitone (fun r : R ↦ (ofDual (dp.maxFunctionalities r) : UpperSet Fᵒᵈ)) :=
  dp.maxFunctionalities_antitone

end QueryDirectionErratum

section ProductMeasurabilityErrata

private def seriesEmbedLeft (x : ℝ) : DesignProblem (ℝ × ℝ) ℝ where
  carrier := { pr | pr.1.1 ≤ x ∧ pr.1.2 ≤ pr.2 }
  upper' := fun _ _ _ _ hf hq ⟨h1, h2⟩ ↦ ⟨hf.1.trans h1, hf.2.trans (h2.trans hq)⟩

private theorem monotone_seriesEmbedLeft : Monotone seriesEmbedLeft := by
  intro x y hxy ⟨⟨r₁, r₂⟩, q⟩ (hr : r₁ ≤ x ∧ r₂ ≤ q)
  exact ⟨hr.1.trans hxy, hr.2⟩

private def seriesEmbedRight (y : ℝ) : DesignProblem ℝ Unit where
  carrier := { pr | pr.1 ≤ y }
  upper' := fun _ _ _ _ hq _ h1 ↦ hq.trans h1

private theorem monotone_seriesEmbedRight : Monotone seriesEmbedRight := by
  intro x y hxy ⟨q, u⟩ (hr : q ≤ x)
  exact hr.trans hxy

/-- Counterexample to `chapters/uncertain_dp.tex:47-61, 250-256` and `chapters/appendix.tex:11-21`
for series composition (`⨟`): over `ℝ`, `series` is not measurable from
`upperSet (DesignProblem (ℝ × ℝ) ℝ) ⊗ upperSet (DesignProblem ℝ Unit)` to
`upperSet (DesignProblem (ℝ × ℝ) Unit)`. -/
theorem erratum_dp_series_not_measurable_prod :
    ¬ @Measurable (DesignProblem (ℝ × ℝ) ℝ × DesignProblem ℝ Unit)
        (DesignProblem (ℝ × ℝ) Unit)
        (@Prod.instMeasurableSpace _ _
          (upperSet (DesignProblem (ℝ × ℝ) ℝ)) (upperSet (DesignProblem ℝ Unit)))
        (upperSet (DesignProblem (ℝ × ℝ) Unit))
        (fun p ↦ p.1.series p.2) := by
  intro hmeas
  obtain ⟨U, hU, hnot⟩ := exists_isUpperSet_not_measurable_prod_real
  let Y : Set (DesignProblem (ℝ × ℝ) Unit) :=
    { dp | ∃ r₁ r₂ : ℝ, (r₁, r₂) ∈ U ∧ ((r₁, r₂), ()) ∈ dp }
  have hY : MeasurableSet[upperSet (DesignProblem (ℝ × ℝ) Unit)] Y := by
    refine measurableSet_upperSet_of_isUpperSet ?_
    rintro dp₁ dp₂ hle ⟨r₁, r₂, hrU, hmem⟩
    exact ⟨r₁, r₂, hrU, hle hmem⟩
  let φ : ℝ × ℝ → DesignProblem (ℝ × ℝ) ℝ × DesignProblem ℝ Unit :=
    Prod.map seriesEmbedLeft seriesEmbedRight
  have hφ : @Measurable (ℝ × ℝ) (DesignProblem (ℝ × ℝ) ℝ × DesignProblem ℝ Unit)
      (@Prod.instMeasurableSpace ℝ ℝ (upperSet ℝ) (upperSet ℝ))
      (@Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem (ℝ × ℝ) ℝ)) (upperSet (DesignProblem ℝ Unit)))
      φ :=
    @Measurable.prodMap ℝ (DesignProblem (ℝ × ℝ) ℝ) ℝ (DesignProblem ℝ Unit)
      (upperSet ℝ) (upperSet _) (upperSet ℝ) (upperSet _)
      seriesEmbedLeft seriesEmbedRight
      monotone_seriesEmbedLeft.measurable_upperSet
      monotone_seriesEmbedRight.measurable_upperSet
  have hpre : φ ⁻¹' ((fun p : DesignProblem (ℝ × ℝ) ℝ × DesignProblem ℝ Unit ↦
      p.1.series p.2) ⁻¹' Y) = U := by
    ext ⟨x, y⟩
    simp only [mem_preimage, φ, Prod.map_apply, Y, mem_ofPred_eq, DesignProblem.mem_series,
      seriesEmbedLeft, seriesEmbedRight, DesignProblem.mem_mk]
    constructor
    · rintro ⟨r₁, r₂, hrU, ⟨q, ⟨hr₁x, hr₂q⟩, hqy⟩⟩
      have hx' : r₁ ≤ x := hr₁x
      have hy' : r₂ ≤ y := hr₂q.trans hqy
      exact hU (Prod.mk_le_mk.2 ⟨hx', hy'⟩) hrU
    · intro hxy
      exact ⟨x, y, hxy, ⟨y, ⟨le_rfl, le_rfl⟩, le_rfl⟩⟩
  exact hnot (hpre ▸ hφ (hmeas hY))

private def parallelEmbed (x : NNReal) : DesignProblem NNReal Unit where
  carrier := { pr | pr.1 ≤ x }
  upper' := fun _ _ _ _ hf _ hle ↦ hf.trans hle

private theorem monotone_parallelEmbed : Monotone parallelEmbed := by
  intro x y hxy ⟨r, u⟩ (hr : r ≤ x)
  exact hr.trans hxy

private theorem upperSet_iff_exists_le {α β : Type*} [PartialOrder α] [PartialOrder β]
    {V : Set (α × β)} (hV : IsUpperSet V) (x : α) (y : β) :
    (∃ r₁ r₂, (r₁, r₂) ∈ V ∧ r₁ ≤ x ∧ r₂ ≤ y) ↔ (x, y) ∈ V := by
  constructor
  · rintro ⟨r₁, r₂, hrV, hx, hy⟩
    exact hV (Prod.mk_le_mk.2 ⟨hx, hy⟩) hrV
  · intro hxy
    exact ⟨x, y, hxy, le_rfl, le_rfl⟩

/-- Counterexample to `chapters/uncertain_dp.tex:47-61` and `chapters/appendix.tex:11-21` for
parallel composition (`⊗`): over `ℝ≥0`, `parallel` is not measurable from
`upperSet (DesignProblem ℝ≥0 Unit) ⊗ upperSet (DesignProblem ℝ≥0 Unit)` to
`upperSet (DesignProblem (ℝ≥0 × ℝ≥0) (Unit × Unit))`. -/
theorem erratum_dp_parallel_not_measurable_prod :
    ¬ @Measurable (DesignProblem NNReal Unit × DesignProblem NNReal Unit)
        (DesignProblem (NNReal × NNReal) (Unit × Unit))
        (@Prod.instMeasurableSpace _ _
          (upperSet (DesignProblem NNReal Unit)) (upperSet (DesignProblem NNReal Unit)))
        (upperSet (DesignProblem (NNReal × NNReal) (Unit × Unit)))
        (fun p ↦ p.1.parallel p.2) := by
  intro hmeas
  obtain ⟨V, hV, hnot⟩ := exists_isUpperSet_not_measurable_prod_nnreal
  let Y : Set (DesignProblem (NNReal × NNReal) (Unit × Unit)) :=
    { dp | ∃ r₁ r₂ : NNReal, (r₁, r₂) ∈ V ∧ ((r₁, r₂), ((), ())) ∈ dp }
  have hY : MeasurableSet[upperSet (DesignProblem (NNReal × NNReal) (Unit × Unit))] Y := by
    refine measurableSet_upperSet_of_isUpperSet ?_
    rintro dp₁ dp₂ hle ⟨r₁, r₂, hrV, hmem⟩
    exact ⟨r₁, r₂, hrV, hle hmem⟩
  let φ : NNReal × NNReal → DesignProblem NNReal Unit × DesignProblem NNReal Unit :=
    Prod.map parallelEmbed parallelEmbed
  have hφ : @Measurable (NNReal × NNReal)
      (DesignProblem NNReal Unit × DesignProblem NNReal Unit)
      (@Prod.instMeasurableSpace NNReal NNReal (upperSet NNReal) (upperSet NNReal))
      (@Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem NNReal Unit)) (upperSet (DesignProblem NNReal Unit)))
      φ :=
    @Measurable.prodMap NNReal (DesignProblem NNReal Unit) NNReal (DesignProblem NNReal Unit)
      (upperSet NNReal) (upperSet _) (upperSet NNReal) (upperSet _)
      parallelEmbed parallelEmbed
      monotone_parallelEmbed.measurable_upperSet
      monotone_parallelEmbed.measurable_upperSet
  have hpre : φ ⁻¹' ((fun p : DesignProblem NNReal Unit × DesignProblem NNReal Unit ↦
      p.1.parallel p.2) ⁻¹' Y) = V := by
    ext ⟨x, y⟩
    simp only [mem_preimage, φ, Prod.map_apply, Y, mem_ofPred_eq, DesignProblem.mem_parallel,
      parallelEmbed]
    exact upperSet_iff_exists_le hV x y
  exact hnot (hpre ▸ hφ (hmeas hY))

private def unionEmbedLeft (x : NNReal) :
    DesignProblem (NNReal × NNReal) (Unit ⊕ Unit) where
  carrier := { pr | pr.2 = Sum.inl () ∧ pr.1.1 ≤ x }
  upper' := by
    rintro ⟨r₁, r₂⟩ ⟨r₁', r₂'⟩ (a | a) (b | b) hf hs ⟨h1, h2⟩
    · exact ⟨rfl, hf.1.trans h2⟩
    · cases hs
    · cases h1
    · cases h1

private theorem monotone_unionEmbedLeft : Monotone unionEmbedLeft := by
  intro x y hxy ⟨⟨r₁, r₂⟩, s⟩ (hr : s = Sum.inl () ∧ r₁ ≤ x)
  exact ⟨hr.1, hr.2.trans hxy⟩

private def unionEmbedRight (y : NNReal) :
    DesignProblem (NNReal × NNReal) (Unit ⊕ Unit) where
  carrier := { pr | pr.2 = Sum.inr () ∧ pr.1.2 ≤ y }
  upper' := by
    rintro ⟨r₁, r₂⟩ ⟨r₁', r₂'⟩ (a | a) (b | b) hf hs ⟨h1, h2⟩
    · cases h1
    · cases h1
    · cases hs
    · exact ⟨rfl, hf.2.trans h2⟩

private theorem monotone_unionEmbedRight : Monotone unionEmbedRight := by
  intro x y hxy ⟨⟨r₁, r₂⟩, s⟩ (hr : s = Sum.inr () ∧ r₂ ≤ x)
  exact ⟨hr.1, hr.2.trans hxy⟩

/-- Counterexample to `chapters/uncertain_dp.tex:47-61` and `chapters/appendix.tex:11-21` for
binary union (`⊔`): over `ℝ≥0`, `(⊔)` is not measurable from
`upperSet (DesignProblem (ℝ≥0 × ℝ≥0) (Unit ⊕ Unit)) ⊗`
`upperSet (DesignProblem (ℝ≥0 × ℝ≥0) (Unit ⊕ Unit))`
to `upperSet (DesignProblem (ℝ≥0 × ℝ≥0) (Unit ⊕ Unit))`. -/
theorem erratum_dp_union_not_measurable_prod :
    ¬ @Measurable
        (DesignProblem (NNReal × NNReal) (Unit ⊕ Unit) ×
          DesignProblem (NNReal × NNReal) (Unit ⊕ Unit))
        (DesignProblem (NNReal × NNReal) (Unit ⊕ Unit))
        (@Prod.instMeasurableSpace _ _
          (upperSet (DesignProblem (NNReal × NNReal) (Unit ⊕ Unit)))
          (upperSet (DesignProblem (NNReal × NNReal) (Unit ⊕ Unit))))
        (upperSet (DesignProblem (NNReal × NNReal) (Unit ⊕ Unit)))
        (fun p ↦ p.1 ⊔ p.2) := by
  intro hmeas
  obtain ⟨V, hV, hnot⟩ := exists_isUpperSet_not_measurable_prod_nnreal
  let Y : Set (DesignProblem (NNReal × NNReal) (Unit ⊕ Unit)) :=
    { dp | ∃ r₁ r₂ : NNReal,
      (r₁, r₂) ∈ V ∧ ((r₁, r₂), Sum.inl ()) ∈ dp ∧ ((r₁, r₂), Sum.inr ()) ∈ dp }
  have hY : MeasurableSet[upperSet (DesignProblem (NNReal × NNReal) (Unit ⊕ Unit))] Y := by
    refine measurableSet_upperSet_of_isUpperSet ?_
    rintro dp₁ dp₂ hle ⟨r₁, r₂, hrV, h1, h2⟩
    exact ⟨r₁, r₂, hrV, hle h1, hle h2⟩
  let φ : NNReal × NNReal →
      DesignProblem (NNReal × NNReal) (Unit ⊕ Unit) ×
        DesignProblem (NNReal × NNReal) (Unit ⊕ Unit) :=
    Prod.map unionEmbedLeft unionEmbedRight
  have hφ : @Measurable (NNReal × NNReal)
      (DesignProblem (NNReal × NNReal) (Unit ⊕ Unit) ×
        DesignProblem (NNReal × NNReal) (Unit ⊕ Unit))
      (@Prod.instMeasurableSpace NNReal NNReal (upperSet NNReal) (upperSet NNReal))
      (@Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem (NNReal × NNReal) (Unit ⊕ Unit)))
        (upperSet (DesignProblem (NNReal × NNReal) (Unit ⊕ Unit))))
      φ :=
    @Measurable.prodMap NNReal (DesignProblem (NNReal × NNReal) (Unit ⊕ Unit))
      NNReal (DesignProblem (NNReal × NNReal) (Unit ⊕ Unit))
      (upperSet NNReal) (upperSet _) (upperSet NNReal) (upperSet _)
      unionEmbedLeft unionEmbedRight
      monotone_unionEmbedLeft.measurable_upperSet
      monotone_unionEmbedRight.measurable_upperSet
  have hpre : φ ⁻¹' ((fun p :
      DesignProblem (NNReal × NNReal) (Unit ⊕ Unit) ×
        DesignProblem (NNReal × NNReal) (Unit ⊕ Unit) ↦
      p.1 ⊔ p.2) ⁻¹' Y) = V := by
    ext ⟨x, y⟩
    simp only [mem_preimage, φ, Prod.map_apply, Y, mem_ofPred_eq, DesignProblem.mem_sup,
      unionEmbedLeft, unionEmbedRight, DesignProblem.mem_mk, reduceCtorEq, false_and,
      or_false, false_or, true_and]
    exact upperSet_iff_exists_le hV x y
  exact hnot (hpre ▸ hφ (hmeas hY))

private def interEmbedLeft (x : NNReal) : DesignProblem (NNReal × NNReal) Unit where
  carrier := { pr | pr.1.1 ≤ x }
  upper' := fun _ _ _ _ hf _ hle ↦ hf.1.trans hle

private theorem monotone_interEmbedLeft : Monotone interEmbedLeft := by
  intro x y hxy ⟨⟨r₁, r₂⟩, u⟩ (hr : r₁ ≤ x)
  exact hr.trans hxy

private def interEmbedRight (y : NNReal) : DesignProblem (NNReal × NNReal) Unit where
  carrier := { pr | pr.1.2 ≤ y }
  upper' := fun _ _ _ _ hf _ hle ↦ hf.2.trans hle

private theorem monotone_interEmbedRight : Monotone interEmbedRight := by
  intro x y hxy ⟨⟨r₁, r₂⟩, u⟩ (hr : r₂ ≤ x)
  exact hr.trans hxy

/-- Counterexample to `chapters/uncertain_dp.tex:47-61` and `chapters/appendix.tex:11-21` for
binary intersection (`⊓`): over `ℝ≥0`, `(⊓)` is not measurable from
`upperSet (DesignProblem (ℝ≥0 × ℝ≥0) Unit) ⊗ upperSet (DesignProblem (ℝ≥0 × ℝ≥0) Unit)` to
`upperSet (DesignProblem (ℝ≥0 × ℝ≥0) Unit)`. -/
theorem erratum_dp_inter_not_measurable_prod :
    ¬ @Measurable
        (DesignProblem (NNReal × NNReal) Unit × DesignProblem (NNReal × NNReal) Unit)
        (DesignProblem (NNReal × NNReal) Unit)
        (@Prod.instMeasurableSpace _ _
          (upperSet (DesignProblem (NNReal × NNReal) Unit))
          (upperSet (DesignProblem (NNReal × NNReal) Unit)))
        (upperSet (DesignProblem (NNReal × NNReal) Unit))
        (fun p ↦ p.1 ⊓ p.2) := by
  intro hmeas
  obtain ⟨V, hV, hnot⟩ := exists_isUpperSet_not_measurable_prod_nnreal
  let Y : Set (DesignProblem (NNReal × NNReal) Unit) :=
    { dp | ∃ r₁ r₂ : NNReal, (r₁, r₂) ∈ V ∧ ((r₁, r₂), ()) ∈ dp }
  have hY : MeasurableSet[upperSet (DesignProblem (NNReal × NNReal) Unit)] Y := by
    refine measurableSet_upperSet_of_isUpperSet ?_
    rintro dp₁ dp₂ hle ⟨r₁, r₂, hrV, hmem⟩
    exact ⟨r₁, r₂, hrV, hle hmem⟩
  let φ : NNReal × NNReal →
      DesignProblem (NNReal × NNReal) Unit × DesignProblem (NNReal × NNReal) Unit :=
    Prod.map interEmbedLeft interEmbedRight
  have hφ : @Measurable (NNReal × NNReal)
      (DesignProblem (NNReal × NNReal) Unit × DesignProblem (NNReal × NNReal) Unit)
      (@Prod.instMeasurableSpace NNReal NNReal (upperSet NNReal) (upperSet NNReal))
      (@Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem (NNReal × NNReal) Unit))
        (upperSet (DesignProblem (NNReal × NNReal) Unit)))
      φ :=
    @Measurable.prodMap NNReal (DesignProblem (NNReal × NNReal) Unit)
      NNReal (DesignProblem (NNReal × NNReal) Unit)
      (upperSet NNReal) (upperSet _) (upperSet NNReal) (upperSet _)
      interEmbedLeft interEmbedRight
      monotone_interEmbedLeft.measurable_upperSet
      monotone_interEmbedRight.measurable_upperSet
  have hpre : φ ⁻¹' ((fun p :
      DesignProblem (NNReal × NNReal) Unit × DesignProblem (NNReal × NNReal) Unit ↦
      p.1 ⊓ p.2) ⁻¹' Y) = V := by
    ext ⟨x, y⟩
    simp only [mem_preimage, φ, Prod.map_apply, Y, mem_ofPred_eq, DesignProblem.mem_inf,
      interEmbedLeft, interEmbedRight]
    exact upperSet_iff_exists_le hV x y
  exact hnot (hpre ▸ hφ (hmeas hY))

/-- Counterexample to `chapters/appendix.tex:20` (`X = D(P₁ × P₂)`): on uncountable posets
such as `DP₁ = DesignProblem (ℝ × ℝ) ℝ` and `DP₂ = DesignProblem ℝ Unit`, the upper-set
$\sigma$-algebra of the product strictly refines the product $\sigma$-algebra, so there exists a
canonical upper-set event `E` measurable in `upperSet (DP₁ × DP₂)` that does not even belong to
the domain $\sigma$-algebra `upperSet DP₁ ⊗ upperSet DP₂` of independent product distributions. -/
theorem erratum_dp_product_sigma_algebra_strict :
    ∃ E : Set (DesignProblem (ℝ × ℝ) ℝ × DesignProblem ℝ Unit),
      MeasurableSet[upperSet (DesignProblem (ℝ × ℝ) ℝ × DesignProblem ℝ Unit)] E ∧
        ¬ MeasurableSet[@Prod.instMeasurableSpace _ _
          (upperSet (DesignProblem (ℝ × ℝ) ℝ)) (upperSet (DesignProblem ℝ Unit))] E := by
  obtain ⟨U, hU, hnot⟩ := exists_isUpperSet_not_measurable_prod_real
  let Y : Set (DesignProblem (ℝ × ℝ) Unit) :=
    { dp | ∃ r₁ r₂ : ℝ, (r₁, r₂) ∈ U ∧ ((r₁, r₂), ()) ∈ dp }
  have hY : MeasurableSet[upperSet (DesignProblem (ℝ × ℝ) Unit)] Y := by
    refine measurableSet_upperSet_of_isUpperSet ?_
    rintro dp₁ dp₂ hle ⟨r₁, r₂, hrU, hmem⟩
    exact ⟨r₁, r₂, hrU, hle hmem⟩
  refine ⟨(fun p : DesignProblem (ℝ × ℝ) ℝ × DesignProblem ℝ Unit ↦
      p.1.series p.2) ⁻¹' Y, dp_series_measurable_upperSetProd hY, fun hE ↦ ?_⟩
  let φ : ℝ × ℝ → DesignProblem (ℝ × ℝ) ℝ × DesignProblem ℝ Unit :=
    Prod.map seriesEmbedLeft seriesEmbedRight
  have hφ : @Measurable (ℝ × ℝ) (DesignProblem (ℝ × ℝ) ℝ × DesignProblem ℝ Unit)
      (@Prod.instMeasurableSpace ℝ ℝ (upperSet ℝ) (upperSet ℝ))
      (@Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem (ℝ × ℝ) ℝ)) (upperSet (DesignProblem ℝ Unit)))
      φ :=
    @Measurable.prodMap ℝ (DesignProblem (ℝ × ℝ) ℝ) ℝ (DesignProblem ℝ Unit)
      (upperSet ℝ) (upperSet _) (upperSet ℝ) (upperSet _)
      seriesEmbedLeft seriesEmbedRight
      monotone_seriesEmbedLeft.measurable_upperSet
      monotone_seriesEmbedRight.measurable_upperSet
  have hpre : φ ⁻¹' ((fun p : DesignProblem (ℝ × ℝ) ℝ × DesignProblem ℝ Unit ↦
      p.1.series p.2) ⁻¹' Y) = U := by
    ext ⟨x, y⟩
    simp only [mem_preimage, φ, Prod.map_apply, Y, mem_ofPred_eq, DesignProblem.mem_series,
      seriesEmbedLeft, seriesEmbedRight, DesignProblem.mem_mk]
    constructor
    · rintro ⟨r₁, r₂, hrU, ⟨q, ⟨hr₁x, hr₂q⟩, hqy⟩⟩
      have hx' : r₁ ≤ x := hr₁x
      have hy' : r₂ ≤ y := hr₂q.trans hqy
      exact hU (Prod.mk_le_mk.2 ⟨hx', hy'⟩) hrU
    · intro hxy
      exact ⟨x, y, hxy, ⟨y, ⟨le_rfl, le_rfl⟩, le_rfl⟩⟩
  exact hnot (hpre ▸ hφ hE)

private def seriesEmbedLeftQ (x : ℝ) : DesignProblem (ℚ × ℚ) ℚ where
  carrier := { pr | (pr.1.1 : ℝ) ≤ x ∧ pr.1.2 ≤ pr.2 }
  upper' := fun _ _ _ _ hf hq ⟨h1, h2⟩ ↦
    ⟨(Rat.cast_le.mpr hf.1).trans h1, hf.2.trans (h2.trans hq)⟩

private theorem monotone_seriesEmbedLeftQ : Monotone seriesEmbedLeftQ := by
  intro x y hxy ⟨⟨r₁, r₂⟩, q⟩ hr
  exact ⟨hr.1.trans hxy, hr.2⟩

private def seriesEmbedRightQ (y : ℝ) : DesignProblem ℚ Unit where
  carrier := { pr | (pr.1 : ℝ) ≤ y }
  upper' := by
    intro f₁ f₂ r₁ r₂ hq _ h1
    change (f₁ : ℝ) ≤ y at h1
    exact le_trans (Rat.cast_le.mpr hq) h1

private theorem monotone_seriesEmbedRightQ : Monotone seriesEmbedRightQ := by
  intro x y hxy ⟨q, u⟩ hr
  exact le_trans hr hxy

private theorem le_of_forall_rat_le {a b : ℝ} (h : ∀ q : ℚ, (q : ℝ) ≤ a → (q : ℝ) ≤ b) :
    a ≤ b := by
  by_contra hlt
  push Not at hlt
  obtain ⟨q, hbq, hqa⟩ := exists_rat_btwn hlt
  exact absurd (h q hqa.le) (not_le_of_gt hbq)

/-- Even when the underlying posets are countably infinite (`ℚ`), `DesignProblem (ℚ × ℚ) ℚ` and
`DesignProblem ℚ Unit` are uncountable and `series` fails to be measurable with respect to the
product $\sigma$-algebra `upperSet (DesignProblem (ℚ × ℚ) ℚ) ⊗ upperSet (DesignProblem ℚ Unit)`.
Thus `Countable (DesignProblem ...)` (e.g., finite underlying posets), rather than mere countability
of the underlying posets, is required for automatic product measurability. -/
theorem erratum_rat_dp_series_not_measurable_prod :
    ¬ @Measurable (DesignProblem (ℚ × ℚ) ℚ × DesignProblem ℚ Unit)
        (DesignProblem (ℚ × ℚ) Unit)
        (@Prod.instMeasurableSpace _ _
          (upperSet (DesignProblem (ℚ × ℚ) ℚ)) (upperSet (DesignProblem ℚ Unit)))
        (upperSet (DesignProblem (ℚ × ℚ) Unit))
        (fun p ↦ p.1.series p.2) := by
  intro hmeas
  obtain ⟨U, hU, hnot⟩ := exists_isUpperSet_not_measurable_prod_real
  let Y : Set (DesignProblem (ℚ × ℚ) Unit) :=
    { dp | ∃ x y : ℝ, (x, y) ∈ U ∧
      ∀ q₁ q₂ : ℚ, (q₁ : ℝ) ≤ x → (q₂ : ℝ) ≤ y → ((q₁, q₂), ()) ∈ dp }
  have hY : MeasurableSet[upperSet (DesignProblem (ℚ × ℚ) Unit)] Y := by
    refine measurableSet_upperSet_of_isUpperSet ?_
    rintro dp₁ dp₂ hle ⟨x, y, hxy, hmem⟩
    exact ⟨x, y, hxy, fun q₁ q₂ h1 h2 ↦ hle (hmem q₁ q₂ h1 h2)⟩
  let φ : ℝ × ℝ → DesignProblem (ℚ × ℚ) ℚ × DesignProblem ℚ Unit :=
    Prod.map seriesEmbedLeftQ seriesEmbedRightQ
  have hφ : @Measurable (ℝ × ℝ) (DesignProblem (ℚ × ℚ) ℚ × DesignProblem ℚ Unit)
      (@Prod.instMeasurableSpace ℝ ℝ (upperSet ℝ) (upperSet ℝ))
      (@Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem (ℚ × ℚ) ℚ)) (upperSet (DesignProblem ℚ Unit)))
      φ :=
    @Measurable.prodMap ℝ (DesignProblem (ℚ × ℚ) ℚ) ℝ (DesignProblem ℚ Unit)
      (upperSet ℝ) (upperSet _) (upperSet ℝ) (upperSet _)
      seriesEmbedLeftQ seriesEmbedRightQ
      monotone_seriesEmbedLeftQ.measurable_upperSet
      monotone_seriesEmbedRightQ.measurable_upperSet
  have hpre : φ ⁻¹' ((fun p : DesignProblem (ℚ × ℚ) ℚ × DesignProblem ℚ Unit ↦
      p.1.series p.2) ⁻¹' Y) = U := by
    ext ⟨x₀, y₀⟩
    simp only [mem_preimage, φ, Prod.map_apply, Y, mem_ofPred_eq, DesignProblem.mem_series,
      seriesEmbedLeftQ, seriesEmbedRightQ, DesignProblem.mem_mk]
    constructor
    · rintro ⟨x, y, hxy, hmem⟩
      have hx : x ≤ x₀ := le_of_forall_rat_le fun q₁ hq₁ ↦ by
        obtain ⟨q₂, hq₂⟩ := exists_rat_lt y
        obtain ⟨q, ⟨h1, _⟩, _⟩ := hmem q₁ q₂ hq₁ hq₂.le
        exact h1
      have hy : y ≤ y₀ := le_of_forall_rat_le fun q₂ hq₂ ↦ by
        obtain ⟨q₁, hq₁⟩ := exists_rat_lt x
        obtain ⟨q, ⟨_, h2⟩, hqy⟩ := hmem q₁ q₂ hq₁.le hq₂
        exact (Rat.cast_le.mpr h2).trans hqy
      exact hU (Prod.mk_le_mk.2 ⟨hx, hy⟩) hxy
    · intro hxy
      exact ⟨x₀, y₀, hxy, fun q₁ q₂ h1 h2 ↦ ⟨q₂, ⟨h1, le_rfl⟩, h2⟩⟩
  exact hnot (hpre ▸ hφ (hmeas hY))

/-- Sharp repair of `chapters/uncertain_dp.tex:47-61, 250-256` and `chapters/appendix.tex:11-21`:
1. On every poset, `trace` is unconditionally measurable on `upperSet`, and `series`, `parallel`,
   `⊔`, and `⊓` are unconditionally measurable on `upperSet (DP₁ × DP₂)` (lifting to all joint
   distributions `PosetDist (DP₁ × DP₂)`).
2. Whenever `upperSet (DP₁ × DP₂) = upperSet DP₁ ⊗ upperSet DP₂` (in particular for all countable
   or finite design-problem spaces), all four binary operations are measurable with respect to
   `upperSet DP₁ ⊗ upperSet DP₂` and lift to independent products. -/
theorem repaired_distributional_binary_operations
    {P Q R F : Type*} [PartialOrder P] [PartialOrder Q] [PartialOrder R] [PartialOrder F] :
    (@Measurable (DesignProblem P Q × DesignProblem Q R) (DesignProblem P R)
        (upperSet _) (upperSet _) (fun p ↦ p.1.series p.2) ∧
      @Measurable (DesignProblem P Q × DesignProblem F R) (DesignProblem (P × F) (Q × R))
        (upperSet _) (upperSet _) (fun p ↦ p.1.parallel p.2) ∧
      @Measurable (DesignProblem F R × DesignProblem F R) (DesignProblem F R)
        (upperSet _) (upperSet _) (fun p ↦ p.1 ⊔ p.2) ∧
      @Measurable (DesignProblem F R × DesignProblem F R) (DesignProblem F R)
        (upperSet _) (upperSet _) (fun p ↦ p.1 ⊓ p.2)) ∧
      (∀ [Countable (DesignProblem P Q)] [Countable (DesignProblem Q R)]
          [Countable (DesignProblem F R)],
        @Measurable (DesignProblem P Q × DesignProblem Q R) (DesignProblem P R)
            (@Prod.instMeasurableSpace _ _
              (upperSet (DesignProblem P Q)) (upperSet (DesignProblem Q R)))
            (upperSet (DesignProblem P R)) (fun p ↦ p.1.series p.2) ∧
          @Measurable (DesignProblem P Q × DesignProblem F R) (DesignProblem (P × F) (Q × R))
            (@Prod.instMeasurableSpace _ _
              (upperSet (DesignProblem P Q)) (upperSet (DesignProblem F R)))
            (upperSet (DesignProblem (P × F) (Q × R))) (fun p ↦ p.1.parallel p.2) ∧
          @Measurable (DesignProblem F R × DesignProblem F R) (DesignProblem F R)
            (@Prod.instMeasurableSpace _ _
              (upperSet (DesignProblem F R)) (upperSet (DesignProblem F R)))
            (upperSet (DesignProblem F R)) (fun p ↦ p.1 ⊔ p.2) ∧
          @Measurable (DesignProblem F R × DesignProblem F R) (DesignProblem F R)
            (@Prod.instMeasurableSpace _ _
              (upperSet (DesignProblem F R)) (upperSet (DesignProblem F R)))
            (upperSet (DesignProblem F R)) (fun p ↦ p.1 ⊓ p.2)) :=
  ⟨⟨dp_series_measurable_upperSetProd,
    dp_parallel_measurable_upperSetProd,
    dp_union_measurable_upperSetProd,
    dp_inter_measurable_upperSetProd⟩,
   ⟨dp_series_measurable_prod_of_countable,
    dp_parallel_measurable_prod_of_countable,
    dp_union_measurable_prod_of_countable,
    dp_inter_measurable_prod_of_countable⟩⟩

end ProductMeasurabilityErrata

end Papers.arxiv_2504_02766

end
