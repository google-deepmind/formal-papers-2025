module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Villuendas, Mathieu Besançon,
   Jérôme Malick, "Knapsack with compactness: a semidefinite approach", arXiv:2504.17543,
   https://arxiv.org/abs/2504.17543. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17543.SemidefiniteTools
public import Papers.arxiv_2504_17543.Formulations
public import Papers.arxiv_2504_17543.SemidefiniteRelaxation
public import Papers.arxiv_2504_17543.ValidInequalities
public import Papers.arxiv_2504_17543.InsufficientSubsets
public import Papers.arxiv_2504_17543.SeparationProcedure

/-!
# Knapsack with Compactness: A Semidefinite Approach

Top-level umbrella module for the Lean 4 formalization (under standard Lean axioms) of

> Hubert Villuendas, Mathieu Besançon, and Jérôme Malick,
> *"Knapsack with compactness: a semidefinite approach"*,
> `arXiv:2504.17543` (`arXiv:2504.17543v2`, 2025), https://arxiv.org/abs/2504.17543.

## Scope and Mathematical Coverage

Every mathematical definition, optimization formulation, proposition, theorem, algorithm, open
conjecture (`Prop` predicate), solution-quality indicator, and counterexample in Sections 1–3 and
Appendices A–B of `arXiv:2504.17543v2` is formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Section 4 and Appendix C report empirical solver benchmarks and
random instance-generation recipes rather than formal theorems, and are outside formal theorem
scope. The two open conjectures formulated in the paper (Conjecture 1 on SDP vs. LP bounds and
Conjecture 2 on the non-ROAD family `(CE)_m`) are formalized as `Prop` predicates together with
the conditional bound chain under the ROAD property and exact rational verification of the `m = 5`
instance `(CE)_5`.

## Module Organization and Source Correspondence

- `Papers.arxiv_2504_17543.Formulations` (Sections 1.1 and 2.3):
  Classical min-knapsack `(mKP)` and its complement bijection (`Eq. (1)`) to classical
  max-knapsack; consecutive gap compactness, Figures 1–2 (`n = 7, Δ = 2`), pairwise linear and
  quadratic compactness (`Eqs. (2a)–(2b)`), strengthened compactness `(★)`, `(mKPC)`, linear
  relaxation `(mKPC)_LP`, and solution quality indicators `imp`, `comp`, and `frac`
  (`Eqs. (8)–(10)`).
- `Papers.arxiv_2504_17543.SemidefiniteTools` (Appendix A, Sections 2.1–2.2, Appendix B):
  Lifted `(1 + n) × (1 + n)` conic block matrix `sdpLiftMatrix`, Schur complement characterization
  (Lemma 1), diagonal `{0, 1}` row/column consequences, Appendix A Theorem 1 (`⇐` direction,
  standing-assumption counterexample to literal `⇒`, and the sharp `(sdpLiftMatrix X).rank = 1`
  characterization following De Meijer–Sotirov 2024), and the ROAD matrix `roadMatrix`.
- `Papers.arxiv_2504_17543.SemidefiniteRelaxation` (Sections 2.1, 2.2, and 2.3):
  Polyhedron $\mathcal{X}$ (`Eq. (3)`), rank-1 binary SDP reformulation (Proposition 1 for `0 < q`
  and unconditionally with `X.rank ≤ 1`), conic rank-1 SDP reformulation (Proposition 2:
  standing-assumption counterexample to literal `X.rank = 1` and unconditional equivalence with
  `(sdpLiftMatrix X).rank = 1`), naive SDP relaxation `(mKPC)_SDP`, the ROAD property, Conjecture 1
  (`SDPLPRelaxationBoundConjecture`), and penalized SDP `(PmKPC)` with Lagrangian comparison
  (Remark 2).
- `Papers.arxiv_2504_17543.ValidInequalities` (Section 3.1 and Appendix B):
  Sherali–Adams product inequalities (`Eqs. (11)–(13)`), Frobenius Cauchy–Schwarz knapsack
  linearization (`Eq. (14)`), strengthened SDP models `(mKPC)^+_SDP` and `(PmKPC)^+` with the LP
  lower-bound theorem `Opt((mKPC)_LP) ≤ Opt((mKPC)^+_SDP) ≤ Opt(mKPC)`, the non-ROAD family
  `(CE)_m`, Conjecture 2 (`NonROADCEMConjecture`), and exact rational `m = 5` witnesses showing
  `Opt((mKPC)_SDP) ≤ 9/2 < 14/3 = Opt((CE)_5^(LP)) < 6 = Opt((CE)_5)`.
- `Papers.arxiv_2504_17543.InsufficientSubsets` (Section 3.2, Part 1):
  Insufficient subsets, maximal insufficient subsets (Definition 1), complement bijection to
  classical minimal knapsack covers, `(MISC)` and `(MISC)_SDP` valid inequalities across all linear
  and SDP models, cut tightening under subset inclusion, and the polyhedral facet theorem
  (Proposition 3 on canonical `Convex.IsFacet`, with counterexamples when maximality or
  `2 ≤ Sᶜ.card` is omitted).
- `Papers.arxiv_2504_17543.SeparationProcedure` (Section 3.2, Part 2):
  Combinatorial `(MISC)_SDP` separation problem (`Eq. (15)`) and equivalence to max-knapsack,
  greedy maximality correction (Algorithm 1), separation correctness (Proposition 4), LP
  separation relaxation, and the cutting-plane separation procedure (Algorithm 2), bridged below to
  `IsMaximalInsufficientSubset` and `IsMISCSDPValid`.

## Formalization Notes

See `README.md#formalization-notes` for three statement discrepancies in `arXiv:2504.17543v2`
(Appendix A Theorem 1, Section 2.1 Proposition 2, and Section 3.2 Proposition 3), each accompanied
by a standing-assumption-compliant counterexample and a sharp repaired theorem.
-/

@[expose] public section

namespace Papers.arxiv_2504_17543

open PaperLib

section Section32Bridges

variable {n : ℕ}

/-- `SeparatesMISCSDP S X` holds if and only if `X` violates the `(MISC)_SDP` cut
`IsMISCSDPValid S X`. -/
theorem separatesMISCSDP_iff_not_isMISCSDPValid (S : Finset (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) :
    SeparatesMISCSDP S X ↔ ¬ IsMISCSDPValid S X := by
  rw [separatesMISCSDP_iff, isMISCSDPValid_iff, not_le]

/-- Membership in `cutModel M S` holds if and only if `X ∈ M` and `IsMISCSDPValid S X`. -/
theorem mem_cutModel_iff_isMISCSDPValid (M : Set (Matrix (Fin n) (Fin n) ℝ))
    (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ cutModel M S ↔ X ∈ M ∧ IsMISCSDPValid S X := by
  rw [mem_cutModel_iff, isMISCSDPValid_iff]

/-- `cutModel M S` equals `M ∩ {X | IsMISCSDPValid S X}`. -/
theorem cutModel_eq_inter_isMISCSDPValid (M : Set (Matrix (Fin n) (Fin n) ℝ))
    (S : Finset (Fin n)) :
    cutModel M S = M ∩ {X | IsMISCSDPValid S X} := by
  ext X
  simp only [mem_cutModel_iff_isMISCSDPValid, Set.mem_inter_iff, Set.mem_ofPred_eq]

/-- **Section 3.2, Proposition 4** expressed directly in terms of `IsMaximalInsufficientSubset`,
`IsInsufficientSubset`, and `SeparatesMISCSDP`: for an optimal solution `α` of the separation
problem under an exact binary gap `ε`, knapsack feasibility `q ≤ ∑ i, w i`, and nonnegative
diagonal `∀ i, 0 ≤ X i i`,
1. `greedyCorrect w q (supportSet α)` is a maximal insufficient subset (`Definition 1`);
2. if `sepProblemOptVal X w q ε < 1`, its `(MISC)_SDP` cut separates `X`;
3. if `1 ≤ sepProblemOptVal X w q ε`, no insufficient subset (and in particular no maximal
   insufficient subset) yields a `(MISC)_SDP` cut separating `X`. -/
theorem proposition4_maximalInsufficientSubset {X : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ}
    {q ε : ℝ} {α : Fin n → ℝ}
    (hε : ∀ β : Fin n → ℝ, UnitCommitment.IsBinaryVec β → (w ⬝ᵥ β < q ↔ w ⬝ᵥ β ≤ q - ε))
    (htot : q ≤ ∑ i : Fin n, w i) (hdiag : ∀ i : Fin n, 0 ≤ X i i)
    (hα : IsSepProblemOptimal X w q ε α) :
    IsMaximalInsufficientSubset w q (greedyCorrect w q (supportSet α)) ∧
      (sepProblemOptVal X w q ε < 1 →
        SeparatesMISCSDP (greedyCorrect w q (supportSet α)) X) ∧
      (1 ≤ sepProblemOptVal X w q ε →
        ∀ S : Finset (Fin n), IsInsufficientSubset w q S → ¬ SeparatesMISCSDP S X) := by
  obtain ⟨hmax, hii, hiii⟩ := proposition4 hε htot hdiag hα
  refine ⟨?_, hii, fun hge S hS ↦ hiii hge S ((isInsufficientSubset_iff w q S).mp hS)⟩
  rw [isMaximalInsufficientSubset_iff, isInsufficientSubset_iff]
  exact hmax

/-- Corollary of `proposition4_maximalInsufficientSubset` (iii) specialized to maximal insufficient
subsets `S`, matching the statement of Proposition 4 (iii) in Section 3.2. -/
theorem no_separating_maximalInsufficientSubset_of_one_le_sepProblemOptVal
    {X : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ} {q ε : ℝ}
    (hε : ∀ β : Fin n → ℝ, UnitCommitment.IsBinaryVec β → (w ⬝ᵥ β < q ↔ w ⬝ᵥ β ≤ q - ε))
    (hge : 1 ≤ sepProblemOptVal X w q ε) :
    ∀ S : Finset (Fin n), IsMaximalInsufficientSubset w q S → ¬ SeparatesMISCSDP S X :=
  fun S hS ↦ no_separating_misc_of_one_le_sepProblemOptVal hε hge S
    ((isInsufficientSubset_iff w q S).mp hS.isInsufficientSubset)

end Section32Bridges

end Papers.arxiv_2504_17543
