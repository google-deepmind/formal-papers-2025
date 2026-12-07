module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Mendoza-Smith, "Geometric Data
   Valuation via Leverage Scores", arXiv:2511.02100 (v1), https://arxiv.org/abs/2511.02100.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.CooperativeGame
public import Papers.arxiv_2511_02100.Valuation

import Mathlib.Tactic.FinCases

/-!
# Shapley Axioms for Leverage and Ridge-Leverage Data Valuations

This module formalizes Theorem 1, Proposition 2, and the accompanying axiomatic analyses from
Section 1 and
Appendix A of Rodrigo Mendoza-Smith, *Geometric Data Valuation via Leverage Scores*
(`arXiv:2511.02100v1`):

- **Cooperative Shapley axiomatization**: bridges Eqs. (1)–(5) (`main.tex:176-192`) to
  `GameTheory.shapleyValue` and its four characterizing axioms in
  `PaperLib.Optimization.GameTheory.CooperativeGame`.
- **Theorem 1**: for full column rank `X.rank = Fintype.card d`, proves:
  1. Normalized efficiency (`isNormalizedAllocation_leverageValuation` and
     `isEfficientAllocation_leverageValuation_normalizedSpan`) when `[Nonempty d]`.
  2. Dummy-player nullity (`isDummyAllocation_leverageValuation_span`) for the subspace-span
     utility `spanUtility X S = Submodule.span ℝ (X '' S)`.
  3. Norm-invariant symmetry (`leverageValuation_eq_of_spanSymmetric_of_norm_eq` and
     `isSymmetricAllocation_leverageValuation_span_of_equal_norm`): symmetric players under
     `spanUtility X` with equal row Euclidean norm receive equal leverage valuations.
  4. Exact `Fin 2 × Fin 1` counterexample
     (`not_isSymmetricAllocation_leverageValuation_span_fin_two`) showing that unrestricted
     `spanUtility` symmetry fails when collinear rows have unequal norms (e.g. `X = [1; 2]`,
     where `π_0 = 1/5 ≠ 4/5 = π_1`), plus a non-linearity separation witness
     (`leverageValuation_ne_shapleyValue_normalizedSpan_fin_two`).
- **Proposition 2**: for `lam > 0`, proves:
  1. Normalized efficiency (`isNormalizedAllocation_ridgeLeverageValuation`,
     `isEfficientAllocation_ridgeLeverageValuation_normalizedDOptimal`,
     `isEfficientAllocation_ridgeLeverageValuation_normalizedAOptimal`).
  2. Unconditional D-optimality symmetry (`isSymmetricAllocation_ridgeLeverageValuation_dOptimal`)
     for every `X` and `lam > 0`, via the leave-one-out determinant identity.
  3. Explicit `Fin 2` witnesses documenting span-symmetry failure for unequal norms and departure
     from the Dummy axiom (`ridgeLeverageValuation_pos_of_row_ne_zero`).

## Main declarations
- `Papers.arxiv_2511_02100.shapleyValue_satisfies_axioms`,
  `eq_shapleyValue_of_axioms`
- `Papers.arxiv_2511_02100.twoRowCollinearMatrix`
- `Papers.arxiv_2511_02100.isNormalizedAllocation_leverageValuation`,
  `isEfficientAllocation_leverageValuation_normalizedSpan`,
  `isDummyAllocation_leverageValuation_span`,
  `isDummyAllocation_leverageValuation_normalizedSpan`,
  `leverageValuation_eq_of_spanSymmetric_of_norm_eq`,
  `isSymmetricAllocation_leverageValuation_span_of_equal_norm`,
  `not_isSymmetricAllocation_leverageValuation_span_fin_two`,
  `not_isSymmetricAllocation_leverageValuation_normalizedSpan_fin_two`,
  `leverageValuation_ne_shapleyValue_normalizedSpan_fin_two`,
  `leverageValuation_axioms_witness_fin_three`
- `Papers.arxiv_2511_02100.isNormalizedAllocation_ridgeLeverageValuation`,
  `isNormalizedAllocation_ridgeLeverageValuation_of_rank_eq`,
  `isEfficientAllocation_ridgeLeverageValuation_normalizedDOptimal`,
  `isEfficientAllocation_ridgeLeverageValuation_normalizedAOptimal`,
  `isSymmetricAllocation_ridgeLeverageValuation_dOptimal`,
  `isSymmetricAllocation_ridgeLeverageValuation_normalizedDOptimal`,
  `not_isSymmetricAllocation_ridgeLeverageValuation_span_fin_two`,
  `ridgeLeverageValuation_pos_of_row_ne_zero`,
  `ridgeLeverageValuation_axioms_witness_fin_three`

## Source correspondence
`main.tex` (`arXiv:2511.02100v1`):
- Eqs. (1)–(5) and uniqueness (`main.tex:176-192`):
  `shapleyValue_satisfies_axioms`, `eq_shapleyValue_of_axioms`
- Theorem 1 (`main.tex:230-238`) and Appendix A (`main.tex:390-427`):
  `isNormalizedAllocation_leverageValuation`,
  `isDummyAllocation_leverageValuation_span`, `leverageValuation_eq_of_spanSymmetric_of_norm_eq`,
  `not_isSymmetricAllocation_leverageValuation_span_fin_two`,
  `not_isSymmetricAllocation_leverageValuation_normalizedSpan_fin_two`
- Proposition 2 (`main.tex:283-297`):
  `isNormalizedAllocation_ridgeLeverageValuation`,
  `isSymmetricAllocation_ridgeLeverageValuation_dOptimal`,
  `ridgeLeverageValuation_pos_of_row_ne_zero`

## Formalization notes
In Theorem 1 (`main.tex:230-238`), unrestricted symmetry for
`U(S) = span {x_i : i ∈ S}` fails when collinear datapoints have unequal norms (`X = [1; 2]`),
and holds once equal Euclidean row norms `‖x_i‖₂ = ‖x_j‖₂` are imposed; Proposition 2
(`main.tex:283-287`) holds unconditionally for the D-optimality
utility `U_D` and fails span-symmetry on `X = [1; 2]`.
See `Papers/arxiv_2511_02100/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_02100

open Matrix

/-! ### 1. Classical Shapley Axioms Bridge -/

section CooperativeShapley

/-- The classical Shapley value `GameTheory.shapleyValue` satisfies symmetry (`eq:symmetry`),
efficiency (`eq:efficiency`), dummy-player nullity (`eq:dummy`), and linearity (`eq:linearity`). -/
theorem shapleyValue_satisfies_axioms {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Finset ι → ℝ) :
    GameTheory.IsSymmetricAllocation U (GameTheory.shapleyValue U) ∧
      GameTheory.IsEfficientAllocation U (GameTheory.shapleyValue U) ∧
      GameTheory.IsDummyAllocation U (GameTheory.shapleyValue U) ∧
      GameTheory.IsLinearAllocation (GameTheory.shapleyValue (ι := ι)) :=
  ⟨GameTheory.isSymmetricAllocation_shapleyValue U,
   GameTheory.isEfficientAllocation_shapleyValue U,
   GameTheory.isDummyAllocation_shapleyValue U,
   GameTheory.isLinearAllocation_shapleyValue⟩

/-- **Uniqueness of the Shapley value (`main.tex:185`)**: `GameTheory.shapleyValue` is the unique
allocation rule satisfying symmetry, efficiency, dummy-player nullity, and linearity. -/
theorem eq_shapleyValue_of_axioms {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : (Finset ι → ℝ) → (ι → ℝ))
    (hSym : ∀ U, GameTheory.IsSymmetricAllocation U (Φ U))
    (hEff : ∀ U, GameTheory.IsEfficientAllocation U (Φ U))
    (hDum : ∀ U, GameTheory.IsDummyAllocation U (Φ U))
    (hLin : GameTheory.IsLinearAllocation Φ) (U : Finset ι → ℝ) (i : ι) :
    Φ U i = GameTheory.shapleyValue U i :=
  GameTheory.eq_shapleyValue_of_axioms Φ hSym hEff hDum hLin U i

end CooperativeShapley

/-! ### 2. Theorem 1: Shapley Axioms for Unregularized Leverage Valuation -/

section UnregularizedShapleyAxioms

private lemma spanUtility_singleton {n d : Type*} (X : Matrix n d ℝ) (i : n) :
    spanUtility X {i} = Submodule.span ℝ {X i} := by
  simp [spanUtility_def]

variable {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]

/-- **Theorem 1 (`main.tex:230-238`, Normalized Efficiency)**: when `X : Matrix n d ℝ` has full
column rank `X.rank = Fintype.card d` and `[Nonempty d]`, `leverageValuation X` distributes total
value `1` (`∑ i, π_i = 1`). -/
theorem isNormalizedAllocation_leverageValuation [Nonempty d] {X : Matrix n d ℝ}
    (hrank : X.rank = Fintype.card d) :
    GameTheory.IsNormalizedAllocation (leverageValuation X) :=
  GameTheory.isNormalizedAllocation_iff.mpr (sum_leverageValuation_eq_one hrank)

/-- **Theorem 1 (`main.tex:230-238`, Scalarized Efficiency)**: for the normalized dimension
utility `normalizedSpanUtility X`, `leverageValuation X` satisfies `IsEfficientAllocation` whenever
`X.rank = Fintype.card d` and `[Nonempty d]`. -/
theorem isEfficientAllocation_leverageValuation_normalizedSpan [Nonempty d] {X : Matrix n d ℝ}
    (hrank : X.rank = Fintype.card d) :
    GameTheory.IsEfficientAllocation (normalizedSpanUtility X) (leverageValuation X) := by
  rw [GameTheory.isEfficientAllocation_iff, sum_leverageValuation_eq_one hrank,
    normalizedSpanUtility_univ_eq_one hrank, normalizedSpanUtility_empty, sub_zero]

/-- **Theorem 1 (`main.tex:230-238`, Dummy Axiom)**: for the subspace-span utility
`spanUtility X S = span {x_k : k ∈ S}`, any dummy player `i` satisfies `leverageValuation X i = 0`.
(Evaluating the dummy condition at `S = ∅` forces `span {x_i} = ⊥`, i.e. `x_i = 0`.) -/
theorem isDummyAllocation_leverageValuation_span [DecidableEq n] (X : Matrix n d ℝ) :
    GameTheory.IsDummyAllocation (spanUtility X) (leverageValuation X) := by
  rw [GameTheory.isDummyAllocation_iff]
  intro i hi
  have hempty : spanUtility X {i} = spanUtility X ∅ := hi ∅ (Finset.notMem_empty i)
  rw [spanUtility_singleton, spanUtility_empty, Submodule.span_singleton_eq_bot] at hempty
  rw [leverageValuation_def, leverageValuationScore_def, hempty, mulVec_zero, dotProduct_zero,
    zero_div]

/-- **Theorem 1 (`main.tex:230-238`, Scalarized Dummy Axiom)**: for the normalized dimension
utility `normalizedSpanUtility X` with `[Nonempty d]`, any dummy player `i` satisfies
`leverageValuation X i = 0`. -/
theorem isDummyAllocation_leverageValuation_normalizedSpan [Nonempty d] [DecidableEq n]
    (X : Matrix n d ℝ) :
    GameTheory.IsDummyAllocation (normalizedSpanUtility X) (leverageValuation X) := by
  rw [GameTheory.isDummyAllocation_iff]
  intro i hi
  have hempty : normalizedSpanUtility X {i} = normalizedSpanUtility X ∅ :=
    hi ∅ (Finset.notMem_empty i)
  rw [normalizedSpanUtility_def, normalizedSpanUtility_empty, div_eq_zero_iff] at hempty
  have hcard : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfin : Module.finrank ℝ (spanUtility X {i}) = 0 :=
    Nat.cast_eq_zero.mp (hempty.resolve_right hcard)
  have hbot : spanUtility X {i} = ⊥ := Submodule.finrank_eq_zero.mp hfin
  rw [spanUtility_singleton, Submodule.span_singleton_eq_bot] at hbot
  rw [leverageValuation_def, leverageValuationScore_def, hbot, mulVec_zero, dotProduct_zero,
    zero_div]

omit [DecidableEq d] in
private lemma row_eq_or_neg_of_span_singleton_eq_of_norm_eq {v w : d → ℝ}
    (hspan : Submodule.span ℝ ({v} : Set (d → ℝ)) = Submodule.span ℝ ({w} : Set (d → ℝ)))
    (hnorm : v ⬝ᵥ v = w ⬝ᵥ w) :
    w = v ∨ w = -v := by
  have hw_mem : w ∈ Submodule.span ℝ ({v} : Set (d → ℝ)) := by
    rw [hspan]
    exact Submodule.subset_span (Set.mem_singleton w)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw_mem
  by_cases hv : v = 0
  · left
    rw [← hc, hv, smul_zero]
  · have hv_pos : 0 < v ⬝ᵥ v := by
      obtain ⟨k, hk⟩ : ∃ k : d, v k ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv (funext hall)
      exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
        ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
    have hnorm_c : w ⬝ᵥ w = c ^ 2 * (v ⬝ᵥ v) := by
      rw [← hc, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hc_sq : c ^ 2 = 1 := by
      have hmul : (c ^ 2 - 1) * (v ⬝ᵥ v) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | h0
      · linarith
      · exact absurd h0 hv_pos.ne'
    rcases sq_eq_one_iff.mp hc_sq with rfl | rfl
    · left
      rw [← hc, one_smul]
    · right
      rw [← hc, neg_one_smul]

/-- **Theorem 1 (`main.tex:230-238`, Norm-Invariant Symmetry)**: if players `i` and `j` are
symmetric for `spanUtility X` (`span (S ∪ {i}) = span (S ∪ {j})` for all `S` avoiding `i, j`) and
have equal Euclidean row norms `X i ⬝ᵥ X i = X j ⬝ᵥ X j`, then `leverageValuation X i =
leverageValuation X j`. -/
theorem leverageValuation_eq_of_spanSymmetric_of_norm_eq [DecidableEq n] (X : Matrix n d ℝ)
    {i j : n}
    (hsym : ∀ S : Finset n, i ∉ S → j ∉ S →
      spanUtility X (insert i S) = spanUtility X (insert j S))
    (hnorm : X i ⬝ᵥ X i = X j ⬝ᵥ X j) :
    leverageValuation X i = leverageValuation X j := by
  have hempty : spanUtility X {i} = spanUtility X {j} :=
    hsym ∅ (Finset.notMem_empty i) (Finset.notMem_empty j)
  rw [spanUtility_singleton, spanUtility_singleton] at hempty
  rcases row_eq_or_neg_of_span_singleton_eq_of_norm_eq hempty hnorm with hji | hji
  · simp only [leverageValuation_def, leverageValuationScore_def, hji]
  · simp only [leverageValuation_def, leverageValuationScore_def, hji, Matrix.mulVec_neg,
      neg_dotProduct, dotProduct_neg, neg_neg]

/-- When all rows of `X` have equal Euclidean norm (e.g. unit-normalized feature vectors),
`leverageValuation X` satisfies `GameTheory.IsSymmetricAllocation (spanUtility X)`. -/
theorem isSymmetricAllocation_leverageValuation_span_of_equal_norm [DecidableEq n]
    {X : Matrix n d ℝ} (hnorm : ∀ i j : n, X i ⬝ᵥ X i = X j ⬝ᵥ X j) :
    GameTheory.IsSymmetricAllocation (spanUtility X) (leverageValuation X) := by
  rw [GameTheory.isSymmetricAllocation_iff]
  intro i j hsym
  exact leverageValuation_eq_of_spanSymmetric_of_norm_eq X hsym (hnorm i j)

/-- Two-row collinear witness matrix `[1; 2] : Matrix (Fin 2) (Fin 1) ℝ` with full column rank
`1` and unequal row norms. -/
def twoRowCollinearMatrix : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 2

/-- Definitional unfolding of `twoRowCollinearMatrix`. -/
lemma twoRowCollinearMatrix_def :
    twoRowCollinearMatrix =
      Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 2 := by
  rfl

@[simp, grind =]
lemma twoRowCollinearMatrix_apply (i : Fin 2) (j : Fin 1) :
    twoRowCollinearMatrix i j = if i = 0 then 1 else 2 := by
  rfl

private lemma twoRowCollinearMatrix_rank :
    twoRowCollinearMatrix.rank = Fintype.card (Fin 1) := by
  rw [Fintype.card_fin]
  refine le_antisymm twoRowCollinearMatrix.rank_le_width ?_
  have hne : LinearMap.range twoRowCollinearMatrix.mulVecLin ≠ ⊥ := by
    intro hbot
    have hmem : twoRowCollinearMatrix *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) ∈
        LinearMap.range twoRowCollinearMatrix.mulVecLin :=
      ⟨fun _ ↦ 1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congrFun hmem 0
    simp [mulVec, dotProduct] at h0
  exact Nat.pos_of_ne_zero fun h0 ↦ hne (Submodule.finrank_eq_zero.mp h0)

private lemma twoRowCollinearMatrix_gram :
    twoRowCollinearMatrixᵀ * twoRowCollinearMatrix = (5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext a b
  fin_cases a
  fin_cases b
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

private lemma twoRowCollinearMatrix_gram_inv :
    (twoRowCollinearMatrixᵀ * twoRowCollinearMatrix)⁻¹ =
      (1 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [twoRowCollinearMatrix_gram]
  refine inv_eq_right_inv ?_
  ext a b
  fin_cases a
  fin_cases b
  simp

private lemma twoRowCollinearMatrix_leverageValuation :
    leverageValuation twoRowCollinearMatrix 0 = 1 / 5 ∧
      leverageValuation twoRowCollinearMatrix 1 = 4 / 5 := by
  have h0 : leverageValuationScore twoRowCollinearMatrix 0 = 1 / 5 := by
    rw [leverageValuationScore_def, twoRowCollinearMatrix_gram_inv]
    simp [dotProduct, mulVec]
  have h1 : leverageValuationScore twoRowCollinearMatrix 1 = 4 / 5 := by
    rw [leverageValuationScore_def, twoRowCollinearMatrix_gram_inv]
    simp [dotProduct, mulVec]
    norm_num
  have hsum : ∑ j : Fin 2, leverageValuationScore twoRowCollinearMatrix j = 1 := by
    rw [Fin.sum_univ_two, h0, h1]
    norm_num
  exact ⟨by rw [leverageValuation_def, h0, hsum, div_one],
         by rw [leverageValuation_def, h1, hsum, div_one]⟩

private lemma spanUtility_twoRowCollinearMatrix_singleton (i : Fin 2) :
    spanUtility twoRowCollinearMatrix {i} = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [Module.finrank_pi ℝ, Fintype.card_fin]
  refine le_antisymm
    ((Submodule.finrank_le _).trans_eq (by rw [Module.finrank_pi ℝ, Fintype.card_fin])) ?_
  have hne : twoRowCollinearMatrix i ≠ 0 := fun h0 ↦ by
    fin_cases i <;> simpa using congrFun h0 0
  rw [spanUtility_singleton, finrank_span_singleton hne]

/-- **Counterexample to unrestricted span-symmetry in Theorem 1**: for the full-column-rank
matrix `X = [1; 2] : Matrix (Fin 2) (Fin 1) ℝ` (`X.rank = 1`), players `0` and `1` are symmetric
for `spanUtility X` (`span {x_0} = span {x_1} = ⊤`), yet `leverageValuation X 0 = 1 / 5 ≠ 4 / 5 =
leverageValuation X 1`. -/
theorem not_isSymmetricAllocation_leverageValuation_span_fin_two :
    twoRowCollinearMatrix.rank = Fintype.card (Fin 1) ∧
      ¬ GameTheory.IsSymmetricAllocation (spanUtility twoRowCollinearMatrix)
        (leverageValuation twoRowCollinearMatrix) := by
  refine ⟨twoRowCollinearMatrix_rank, fun hsym ↦ ?_⟩
  rw [GameTheory.isSymmetricAllocation_iff] at hsym
  have heq := hsym 0 1 fun S h0S h1S ↦ by
    have hS : S = ∅ := by
      ext x
      fin_cases x
      · exact ⟨fun h ↦ absurd h h0S, fun h ↦ absurd h (Finset.notMem_empty _)⟩
      · exact ⟨fun h ↦ absurd h h1S, fun h ↦ absurd h (Finset.notMem_empty _)⟩
    subst hS
    change spanUtility twoRowCollinearMatrix {0} = spanUtility twoRowCollinearMatrix {1}
    rw [spanUtility_twoRowCollinearMatrix_singleton 0,
      spanUtility_twoRowCollinearMatrix_singleton 1]
  obtain ⟨h0, h1⟩ := twoRowCollinearMatrix_leverageValuation
  rw [h0, h1] at heq
  norm_num at heq

/-- **Counterexample to unrestricted normalized-span symmetry in Theorem 1**: for `X = [1; 2]`
(`X.rank = 1`), players `0` and `1` are also symmetric for `normalizedSpanUtility X`, yet
`leverageValuation X 0 = 1 / 5 ≠ 4 / 5 = leverageValuation X 1`. -/
theorem not_isSymmetricAllocation_leverageValuation_normalizedSpan_fin_two :
    twoRowCollinearMatrix.rank = Fintype.card (Fin 1) ∧
      ¬ GameTheory.IsSymmetricAllocation (normalizedSpanUtility twoRowCollinearMatrix)
        (leverageValuation twoRowCollinearMatrix) := by
  refine ⟨twoRowCollinearMatrix_rank, fun hsym ↦ ?_⟩
  rw [GameTheory.isSymmetricAllocation_iff] at hsym
  have heq := hsym 0 1 fun S h0S h1S ↦ by
    have hS : S = ∅ := by
      ext x
      fin_cases x
      · exact ⟨fun h ↦ absurd h h0S, fun h ↦ absurd h (Finset.notMem_empty _)⟩
      · exact ⟨fun h ↦ absurd h h1S, fun h ↦ absurd h (Finset.notMem_empty _)⟩
    subst hS
    change normalizedSpanUtility twoRowCollinearMatrix {0} =
      normalizedSpanUtility twoRowCollinearMatrix {1}
    rw [normalizedSpanUtility_def, normalizedSpanUtility_def,
      spanUtility_twoRowCollinearMatrix_singleton 0,
      spanUtility_twoRowCollinearMatrix_singleton 1]
  obtain ⟨h0, h1⟩ := twoRowCollinearMatrix_leverageValuation
  rw [h0, h1] at heq
  norm_num at heq

/-- **Separation between leverage valuation and exact Shapley value**: on `X = [1; 2]`, the exact
Shapley value of `normalizedSpanUtility X` assigns `1 / 2` to player `0`, whereas
`leverageValuation X 0 = 1 / 5`. -/
theorem leverageValuation_ne_shapleyValue_normalizedSpan_fin_two :
    leverageValuation twoRowCollinearMatrix 0 ≠
      GameTheory.shapleyValue (normalizedSpanUtility twoRowCollinearMatrix) 0 := by
  have hpow0 :
      (Finset.univ.erase (0 : Fin 2)).powerset = ({∅, {1}} : Finset (Finset (Fin 2))) := by
    decide
  have hU0 : normalizedSpanUtility twoRowCollinearMatrix {0} = 1 := by
    rw [normalizedSpanUtility_def, spanUtility_twoRowCollinearMatrix_singleton 0, finrank_top,
      Module.finrank_pi ℝ, Fintype.card_fin]
    norm_num
  have hU1 : normalizedSpanUtility twoRowCollinearMatrix {1} = 1 := by
    rw [normalizedSpanUtility_def, spanUtility_twoRowCollinearMatrix_singleton 1, finrank_top,
      Module.finrank_pi ℝ, Fintype.card_fin]
    norm_num
  have hU01 : normalizedSpanUtility twoRowCollinearMatrix {0, 1} = 1 := by
    have huniv : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
    rw [huniv]
    exact normalizedSpanUtility_univ_eq_one twoRowCollinearMatrix_rank
  have hshap :
      GameTheory.shapleyValue (normalizedSpanUtility twoRowCollinearMatrix) 0 = 1 / 2 := by
    rw [GameTheory.shapleyValue_def, hpow0,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hinsert0 : insert (0 : Fin 2) ∅ = ({0} : Finset (Fin 2)) := rfl
    have hinsert1 : insert (0 : Fin 2) ({1} : Finset (Fin 2)) = ({0, 1} : Finset (Fin 2)) := rfl
    rw [hinsert0, hinsert1, normalizedSpanUtility_empty, hU0, hU1, hU01]
    simp [GameTheory.shapleyWeight_def, Nat.factorial]
  rw [twoRowCollinearMatrix_leverageValuation.1, hshap]
  norm_num

end UnregularizedShapleyAxioms

/-! ### 3. Proposition 2: Shapley Axioms for Ridge Leverage Valuation -/

section RidgeShapleyAxioms

variable {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]

/-- **Proposition 2 (`main.tex:283-287`, Normalized Efficiency)**: for `X ≠ 0` and
`lam > 0`, the normalized ridge leverage valuation `ridgeLeverageValuation X lam` has total sum
`1`. -/
theorem isNormalizedAllocation_ridgeLeverageValuation (X : Matrix n d ℝ) {lam : ℝ}
    (hX : X ≠ 0) (hlam : 0 < lam) :
    GameTheory.IsNormalizedAllocation (ridgeLeverageValuation X lam) :=
  GameTheory.isNormalizedAllocation_iff.mpr (sum_ridgeLeverageValuation_eq_one X hX hlam)

/-- **Proposition 2 (`main.tex:283-287`, Full-Rank Normalized Efficiency)**: for full
column rank `X.rank = Fintype.card d`, `[Nonempty d]`, and `lam > 0`, `ridgeLeverageValuation X lam`
has total sum `1`. -/
theorem isNormalizedAllocation_ridgeLeverageValuation_of_rank_eq [Nonempty d] {X : Matrix n d ℝ}
    (hrank : X.rank = Fintype.card d) {lam : ℝ} (hlam : 0 < lam) :
    GameTheory.IsNormalizedAllocation (ridgeLeverageValuation X lam) :=
  isNormalizedAllocation_ridgeLeverageValuation X (ne_zero_of_rank_eq hrank) hlam

/-- **Proposition 2 (`main.tex:283-297`, Normalized D-Optimality Efficiency)**: for
`X ≠ 0` and `lam > 0`, `ridgeLeverageValuation X lam` satisfies
`IsEfficientAllocation (normalizedDOptimalUtility X lam)`. -/
theorem isEfficientAllocation_ridgeLeverageValuation_normalizedDOptimal (X : Matrix n d ℝ)
    {lam : ℝ} (hX : X ≠ 0) (hlam : 0 < lam) :
    GameTheory.IsEfficientAllocation (normalizedDOptimalUtility X lam)
      (ridgeLeverageValuation X lam) := by
  have hsurp : dOptimalUtility X lam Finset.univ - dOptimalUtility X lam ∅ ≠ 0 :=
    (dOptimalUtility_univ_sub_empty_pos X hX hlam).ne'
  rw [GameTheory.isEfficientAllocation_iff, sum_ridgeLeverageValuation_eq_one X hX hlam,
    normalizedDOptimalUtility_def, normalizedDOptimalUtility_def, sub_self, zero_div, sub_zero,
    div_self hsurp]

/-- **Proposition 2 (`main.tex:283-297`, Normalized A-Optimality Efficiency)**: for
`X ≠ 0` and `lam > 0`, `ridgeLeverageValuation X lam` satisfies
`IsEfficientAllocation (normalizedAOptimalUtility X lam)`. -/
theorem isEfficientAllocation_ridgeLeverageValuation_normalizedAOptimal (X : Matrix n d ℝ)
    {lam : ℝ} (hX : X ≠ 0) (hlam : 0 < lam) :
    GameTheory.IsEfficientAllocation (normalizedAOptimalUtility X lam)
      (ridgeLeverageValuation X lam) := by
  have hsurp : aOptimalUtility X lam Finset.univ - aOptimalUtility X lam ∅ ≠ 0 :=
    (aOptimalUtility_univ_sub_empty_pos X hX hlam).ne'
  rw [GameTheory.isEfficientAllocation_iff, sum_ridgeLeverageValuation_eq_one X hX hlam,
    normalizedAOptimalUtility_def, normalizedAOptimalUtility_def, sub_self, zero_div, sub_zero,
    div_self hsurp]

/-- **Proposition 2 (`main.tex:283-297`, D-Optimality Symmetry)**: for every matrix
`X : Matrix n d ℝ` and `lam > 0`, `ridgeLeverageValuation X lam` satisfies the symmetry axiom
for the D-optimality utility `dOptimalUtility X lam`. -/
theorem isSymmetricAllocation_ridgeLeverageValuation_dOptimal [DecidableEq n]
    (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam) :
    GameTheory.IsSymmetricAllocation (dOptimalUtility X lam) (ridgeLeverageValuation X lam) := by
  rw [GameTheory.isSymmetricAllocation_iff]
  intro i j hsym
  by_cases hij : i = j
  · rw [hij]
  · set S : Finset n := (Finset.univ.erase i).erase j
    have hiS : i ∉ S := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
    have hjS : j ∉ S := fun h ↦ (Finset.mem_erase.mp h).1 rfl
    have hins_i : insert i S = Finset.univ.erase j := by
      ext k
      simp only [S, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro (rfl | ⟨hkj, _⟩)
        · exact hij
        · exact hkj
      · intro hkj
        by_cases hki : k = i
        · exact Or.inl hki
        · exact Or.inr ⟨hkj, hki⟩
    have hins_j : insert j S = Finset.univ.erase i := by
      ext k
      simp only [S, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro (rfl | ⟨_, hki⟩)
        · exact Ne.symm hij
        · exact hki
      · intro hki
        by_cases hkj : k = j
        · exact Or.inl hkj
        · exact Or.inr ⟨hkj, hki⟩
    have hlog := hsym S hiS hjS
    rw [hins_i, hins_j, dOptimalUtility_def, dOptimalUtility_def,
      coalitionGram_erase, coalitionGram_erase] at hlog
    have hdet_j : 0 < (Matrix.ridgeGramExcept X lam j).det :=
      (Matrix.posDef_ridgeGramExcept X hlam j).det_pos
    have hdet_i : 0 < (Matrix.ridgeGramExcept X lam i).det :=
      (Matrix.posDef_ridgeGramExcept X hlam i).det_pos
    have hdet_eq : (Matrix.ridgeGramExcept X lam j).det = (Matrix.ridgeGramExcept X lam i).det :=
      Real.log_injOn_pos hdet_j hdet_i hlog
    have h1i := Matrix.one_sub_ridgeLeverageScore_eq_det_div X hlam i
    have h1j := Matrix.one_sub_ridgeLeverageScore_eq_det_div X hlam j
    rw [hdet_eq, ← h1i] at h1j
    have hlev : Matrix.ridgeLeverageScore X lam i = Matrix.ridgeLeverageScore X lam j := by
      linarith
    rw [ridgeLeverageValuation_def, ridgeLeverageValuation_def, hlev]

/-- **Proposition 2 (`main.tex:283-297`, Normalized D-Optimality Symmetry)**: for every
nonzero matrix `X ≠ 0` and `lam > 0`, `ridgeLeverageValuation X lam` satisfies the symmetry axiom
for the surplus-normalized D-optimality utility `normalizedDOptimalUtility X lam`. -/
theorem isSymmetricAllocation_ridgeLeverageValuation_normalizedDOptimal [DecidableEq n]
    (X : Matrix n d ℝ) {lam : ℝ} (hX : X ≠ 0) (hlam : 0 < lam) :
    GameTheory.IsSymmetricAllocation (normalizedDOptimalUtility X lam)
      (ridgeLeverageValuation X lam) := by
  have hsurp : dOptimalUtility X lam Finset.univ - dOptimalUtility X lam ∅ ≠ 0 :=
    (dOptimalUtility_univ_sub_empty_pos X hX hlam).ne'
  rw [GameTheory.isSymmetricAllocation_iff]
  intro i j hsym
  refine (GameTheory.isSymmetricAllocation_iff.mp
    (isSymmetricAllocation_ridgeLeverageValuation_dOptimal X hlam)) i j fun S hiS hjS ↦ ?_
  have hnorm := hsym S hiS hjS
  simp only [normalizedDOptimalUtility_def] at hnorm
  have hsub := div_left_inj₀ hsurp |>.mp hnorm
  linarith

/-- **Departure from Dummy axiom for ridge leverage (`main.tex:291-297`)**: for `lam > 0`,
every nonzero row `X i ≠ 0` receives strictly positive ridge leverage valuation
`0 < ridgeLeverageValuation X lam i` (even when `X i` is linearly dependent on other rows). -/
theorem ridgeLeverageValuation_pos_of_row_ne_zero (X : Matrix n d ℝ) {lam : ℝ}
    (hlam : 0 < lam) {i : n} (hXi : X i ≠ 0) :
    0 < ridgeLeverageValuation X lam i := by
  have hX : X ≠ 0 := fun h0 ↦ hXi (by rw [h0]; rfl)
  rw [ridgeLeverageValuation_def]
  exact div_pos ((Matrix.ridgeLeverageScore_pos_iff X hlam i).mpr hXi)
    ((Matrix.statDim_pos_iff X hlam).mpr hX)

/-- **Span-symmetry failure for ridge leverage (`X = [1; 2]`, `lam = 1`)**: even for full column
rank (`X.rank = 1`) and `lam = 1 > 0`, collinear rows of unequal norm yield
`ridgeLeverageValuation X 1 0 = 1 / 5 ≠ 4 / 5 = ridgeLeverageValuation X 1 1`. -/
theorem not_isSymmetricAllocation_ridgeLeverageValuation_span_fin_two :
    twoRowCollinearMatrix.rank = Fintype.card (Fin 1) ∧
      ¬ GameTheory.IsSymmetricAllocation (spanUtility twoRowCollinearMatrix)
        (ridgeLeverageValuation twoRowCollinearMatrix 1) := by
  refine ⟨twoRowCollinearMatrix_rank, fun hsym ↦ ?_⟩
  rw [GameTheory.isSymmetricAllocation_iff] at hsym
  have heq := hsym 0 1 fun S h0S h1S ↦ by
    have hS : S = ∅ := by
      ext x
      fin_cases x
      · exact ⟨fun h ↦ absurd h h0S, fun h ↦ absurd h (Finset.notMem_empty _)⟩
      · exact ⟨fun h ↦ absurd h h1S, fun h ↦ absurd h (Finset.notMem_empty _)⟩
    subst hS
    change spanUtility twoRowCollinearMatrix {0} = spanUtility twoRowCollinearMatrix {1}
    rw [spanUtility_twoRowCollinearMatrix_singleton 0,
      spanUtility_twoRowCollinearMatrix_singleton 1]
  have hgram : Matrix.ridgeGram twoRowCollinearMatrix 1 =
      (6 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [Matrix.ridgeGram_def, twoRowCollinearMatrix_gram, ← add_smul]
    norm_num
  have hinv : (Matrix.ridgeGram twoRowCollinearMatrix 1)⁻¹ =
      (1 / 6 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hgram]
    refine inv_eq_right_inv ?_
    ext a b
    fin_cases a
    fin_cases b
    simp
  have hl0 : Matrix.ridgeLeverageScore twoRowCollinearMatrix 1 0 = 1 / 6 := by
    rw [Matrix.ridgeLeverageScore_def, hinv]
    simp [dotProduct, mulVec]
  have hl1 : Matrix.ridgeLeverageScore twoRowCollinearMatrix 1 1 = 4 / 6 := by
    rw [Matrix.ridgeLeverageScore_def, hinv]
    simp [dotProduct, mulVec]
    norm_num
  have hdim : Matrix.statDim twoRowCollinearMatrix 1 = 5 / 6 := by
    rw [Matrix.statDim_def, Fin.sum_univ_two, hl0, hl1]
    norm_num
  rw [ridgeLeverageValuation_def, ridgeLeverageValuation_def, hl0, hl1, hdim] at heq
  norm_num at heq

private def threeRowRankTwoMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 2 then (if j = 1 then 1 else 0) else (if j = 0 then 1 else 0)

private lemma threeRowRankTwoMatrix_rank :
    threeRowRankTwoMatrix.rank = Fintype.card (Fin 2) := by
  rw [Fintype.card_fin]
  refine le_antisymm threeRowRankTwoMatrix.rank_le_width ?_
  have hinj : Function.Injective threeRowRankTwoMatrix.mulVecLin := by
    intro u v huv
    have h0 := congrFun huv 0
    have h2 := congrFun huv 2
    simp [threeRowRankTwoMatrix, mulVec, dotProduct] at h0 h2
    ext j
    fin_cases j <;> assumption
  have hker : LinearMap.ker threeRowRankTwoMatrix.mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinj
  have hrk := LinearMap.finrank_range_add_finrank_ker threeRowRankTwoMatrix.mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_pi ℝ, Fintype.card_fin] at hrk
  exact hrk.ge

private lemma threeRowRankTwoMatrix_row_norm (i j : Fin 3) :
    threeRowRankTwoMatrix i ⬝ᵥ threeRowRankTwoMatrix i =
      threeRowRankTwoMatrix j ⬝ᵥ threeRowRankTwoMatrix j := by
  have hrow (k : Fin 3) : threeRowRankTwoMatrix k ⬝ᵥ threeRowRankTwoMatrix k = 1 := by
    fin_cases k <;> simp [threeRowRankTwoMatrix, dotProduct]
  rw [hrow i, hrow j]

private lemma threeRowRankTwoMatrix_row_ne_zero (i : Fin 3) :
    threeRowRankTwoMatrix i ≠ 0 := by
  intro h0
  fin_cases i
  · simpa [threeRowRankTwoMatrix] using congrFun h0 0
  · simpa [threeRowRankTwoMatrix] using congrFun h0 0
  · simpa [threeRowRankTwoMatrix] using congrFun h0 1

/-- **Joint-hypothesis non-vacuity witness for Theorem 1**: on the `3 × 2`
matrix with rows `(1, 0)`, `(1, 0)`, `(0, 1)`, `X` has full column rank `2` and equal unit
Euclidean row norms, and `leverageValuation X` satisfies normalized efficiency, normalized-span
efficiency, span-dummy nullity, and span-symmetry. -/
theorem leverageValuation_axioms_witness_fin_three :
    let X : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 2 then (if j = 1 then 1 else 0) else (if j = 0 then 1 else 0)
    X.rank = Fintype.card (Fin 2) ∧
      (∀ i j : Fin 3, X i ⬝ᵥ X i = X j ⬝ᵥ X j) ∧
      GameTheory.IsNormalizedAllocation (leverageValuation X) ∧
      GameTheory.IsEfficientAllocation (normalizedSpanUtility X) (leverageValuation X) ∧
      GameTheory.IsDummyAllocation (spanUtility X) (leverageValuation X) ∧
      GameTheory.IsSymmetricAllocation (spanUtility X) (leverageValuation X) := by
  intro X
  change threeRowRankTwoMatrix.rank = Fintype.card (Fin 2) ∧
    (∀ i j : Fin 3, threeRowRankTwoMatrix i ⬝ᵥ threeRowRankTwoMatrix i =
      threeRowRankTwoMatrix j ⬝ᵥ threeRowRankTwoMatrix j) ∧
    GameTheory.IsNormalizedAllocation (leverageValuation threeRowRankTwoMatrix) ∧
    GameTheory.IsEfficientAllocation (normalizedSpanUtility threeRowRankTwoMatrix)
      (leverageValuation threeRowRankTwoMatrix) ∧
    GameTheory.IsDummyAllocation (spanUtility threeRowRankTwoMatrix)
      (leverageValuation threeRowRankTwoMatrix) ∧
    GameTheory.IsSymmetricAllocation (spanUtility threeRowRankTwoMatrix)
      (leverageValuation threeRowRankTwoMatrix)
  exact ⟨threeRowRankTwoMatrix_rank, threeRowRankTwoMatrix_row_norm,
    isNormalizedAllocation_leverageValuation threeRowRankTwoMatrix_rank,
    isEfficientAllocation_leverageValuation_normalizedSpan threeRowRankTwoMatrix_rank,
    isDummyAllocation_leverageValuation_span threeRowRankTwoMatrix,
    isSymmetricAllocation_leverageValuation_span_of_equal_norm threeRowRankTwoMatrix_row_norm⟩

/-- **Joint-hypothesis non-vacuity witness for Proposition 2**: on
the `3 × 2` matrix with rows `(1, 0)`, `(1, 0)`, `(0, 1)` and `lam = 1`, `X` has full column rank
`2` (`X ≠ 0`) and `ridgeLeverageValuation X 1` satisfies normalized efficiency, normalized D- and
A-optimality efficiency, normalized D-optimality symmetry, and strict positivity on all three
rows. -/
theorem ridgeLeverageValuation_axioms_witness_fin_three :
    let X : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 2 then (if j = 1 then 1 else 0) else (if j = 0 then 1 else 0)
    let lam : ℝ := 1
    X.rank = Fintype.card (Fin 2) ∧
      X ≠ 0 ∧
      GameTheory.IsNormalizedAllocation (ridgeLeverageValuation X lam) ∧
      GameTheory.IsEfficientAllocation (normalizedDOptimalUtility X lam)
        (ridgeLeverageValuation X lam) ∧
      GameTheory.IsEfficientAllocation (normalizedAOptimalUtility X lam)
        (ridgeLeverageValuation X lam) ∧
      GameTheory.IsSymmetricAllocation (normalizedDOptimalUtility X lam)
        (ridgeLeverageValuation X lam) ∧
      ∀ i : Fin 3, 0 < ridgeLeverageValuation X lam i := by
  intro X lam
  change threeRowRankTwoMatrix.rank = Fintype.card (Fin 2) ∧
    threeRowRankTwoMatrix ≠ 0 ∧
    GameTheory.IsNormalizedAllocation (ridgeLeverageValuation threeRowRankTwoMatrix 1) ∧
    GameTheory.IsEfficientAllocation (normalizedDOptimalUtility threeRowRankTwoMatrix 1)
      (ridgeLeverageValuation threeRowRankTwoMatrix 1) ∧
    GameTheory.IsEfficientAllocation (normalizedAOptimalUtility threeRowRankTwoMatrix 1)
      (ridgeLeverageValuation threeRowRankTwoMatrix 1) ∧
    GameTheory.IsSymmetricAllocation (normalizedDOptimalUtility threeRowRankTwoMatrix 1)
      (ridgeLeverageValuation threeRowRankTwoMatrix 1) ∧
    ∀ i : Fin 3, 0 < ridgeLeverageValuation threeRowRankTwoMatrix 1 i
  have hX : threeRowRankTwoMatrix ≠ 0 := ne_zero_of_rank_eq threeRowRankTwoMatrix_rank
  have hlam : (0 : ℝ) < 1 := one_pos
  exact ⟨threeRowRankTwoMatrix_rank, hX,
    isNormalizedAllocation_ridgeLeverageValuation threeRowRankTwoMatrix hX hlam,
    isEfficientAllocation_ridgeLeverageValuation_normalizedDOptimal threeRowRankTwoMatrix hX hlam,
    isEfficientAllocation_ridgeLeverageValuation_normalizedAOptimal threeRowRankTwoMatrix hX hlam,
    isSymmetricAllocation_ridgeLeverageValuation_normalizedDOptimal threeRowRankTwoMatrix hX hlam,
    fun i ↦ ridgeLeverageValuation_pos_of_row_ne_zero threeRowRankTwoMatrix hlam
      (threeRowRankTwoMatrix_row_ne_zero i)⟩

end RidgeShapleyAxioms

end Papers.arxiv_2511_02100
