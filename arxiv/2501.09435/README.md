# Formalization of Chen–Li (`arXiv:2501.09435`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhichao Chen and Zixu Li, *"A cluster theory approach from mutation
invariants to Diophantine equations"* (`arXiv:2501.09435`, submitted 2025-01-16).

## Formalization Notes

Notes on statement discrepancies between the compiled LaTeX source
(`main.tex`, `arXiv:2501.09435`, submitted 2025-01-16) of Zhichao Chen
and Zixu Li, *"A cluster theory approach from mutation invariants to Diophantine equations"*, and
the corresponding amended statements and counterexamples formalized strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Theorem 4.5 / Introduction Theorem on `A₁ × A₁` and Step 1 Reductivity (`main.tex:320-327`, `758-760`, `783-892`)

- **Source statement**: For any finite-type rank-2 cluster algebra (`A₁ × A₁`, `A₂`, `B₂`, `G₂`),
  given non-constant polynomials `Φ ∈ ℚ_{≥ 0}[u₁, …, uₘ]` (symmetric) and
  `F ∈ ℚ_{≥ 0}[X₁, X₂]`, Section 4 (`main.tex:758-760`, `783-785`) and the Introduction
  (`main.tex:320-327`) state that the associated mutation invariant
  `T(x₁, x₂) = Φ(F(c_{1;1}, c_{2;1}), …, F(c_{1;m}, c_{2;m}))` is non-constant, reductive, and
  admits only finitely many positive integer solutions to `T(x₁, x₂) = T(a, b)` for
  `(a, b) ∈ ℕ₊²`. In the proof, Step 1 (`main.tex:787-792`) asserts that every reductive Laurent
  polynomial `L(x₁, x₂)` has finitely many positive integer solutions to `L(x₁, x₂) = L(a, b)`
  by bounding one variable (`x₁`) from a single reductive term `x₁^{u'-u} x₂^{v'-v}`.
- **Note**:
  1. **Step 1 omits two-variable dependence**: Bounding `x₁` does not make the choices of `x₂`
     finite when `L(x₁, x₂)` is independent of `x₂` (for instance `L(x₁, x₂) = x₁` or
     `2 x₁ + 4 x₁⁻¹`); then `(a, k)` satisfies `L(a, k) = L(a, b)` for every `k ∈ ℕ₊`.
  2. **Reducible type `A₁ × A₁` (`m = 4`, `main.tex:858-891`) admits constant and univariate
     counterexamples**:
     - If `Φ = u₁ u₂ u₃ u₄` and `F = X₁ X₂`, both `Φ` and `F` are non-constant with non-negative
       coefficients, yet the product over the four `A₁ × A₁` clusters collapses to the constant
       `T(x₁, x₂) = 16`, which is not reductive and equals `T(1, 1)` on all of `ℕ₊²`.
       (In `main.tex:874-879`, the proof drops the `α = 0` case when asserting non-constancy.)
     - If `Φ = u₁ + u₂ + u₃ + u₄` and `F = X₁`, then `T(x₁, x₂) = 2 x₁ + 4 x₁⁻¹` is non-constant
       and reductive, yet independent of `x₂`, admitting infinitely many solutions `(1, k)` to
       `T(x₁, x₂) = T(1, 1)`.
     - Even if `F` depends on both `X₁` and `X₂`, taking `Φ = u₁ u₂ u₃ u₄` and
       `F = (X₁ + 1) X₂` produces `T(x₁, x₂) = 4 (x₁ + 3 + 2 x₁⁻¹)²`, which is non-constant and
       reductive, yet independent of `x₂`, again giving infinitely many solutions `(1, k)` to
       `T(x₁, x₂) = T(1, 1)`.
- **Verified Lean counterexamples** (`Papers/arxiv-2501.09435/RankTwoAffineAndErrata.lean`):
  - `Papers.arxiv_2501_09435.erratum_thm45_a1a1_const`
  - `Papers.arxiv_2501_09435.erratum_thm45_a1a1_univar`
  - `Papers.arxiv_2501_09435.erratum_thm45_a1a1_bivar_F`
- **Formalized adjusted formulations** (`Papers/arxiv-2501.09435/LaurentReductivity.lean`,
  `Papers/arxiv-2501.09435/RankTwoDiophantine.lean`):
  - Step 1 (`finite_pos_solutions_of_isReductiveLaurent`): holds whenever `L` is reductive and
    depends on both variables (`DependsOnX L` and `DependsOnY L`).
  - Irreducible types `A₂`, `B₂`, `G₂` (`finite_pos_solutions_a2`, `finite_pos_solutions_b2`,
    `finite_pos_solutions_g2`): proved unconditionally under the source hypotheses because every
    symmetric non-constant non-negative `A₂`/`B₂`/`G₂` invariant is automatically reductive and
    genuinely bivariate (`dependsOnX_and_dependsOnY_of_a2_invariant`, `_b2_invariant`,
    `_g2_invariant`).
  - Reducible type `A₁ × A₁`: `isReductiveLaurent_a1a1_iff_not_isConst` proves `T` is reductive
    iff `T` is non-constant, and `finite_pos_solutions_a1a1_iff` proves `T(x₁, x₂) = T(a, b)` has
    finitely many positive integer solutions iff `DependsOnX T ∧ DependsOnY T`.

---

### 2. Corollary 4.6 over `ℚ_{≥ 0}` (`main.tex:894-896`)

- **Source statement**: For any positive integer solution `(x₁, x₂)` to `T(x₁, x₂) = T(a, b)` under
  the standing hypotheses of Theorem 4.5 (`Φ ∈ ℚ_{≥ 0}[u₁, …, uₘ]`,
  `F ∈ ℚ_{≥ 0}[X₁, X₂]`), Corollary 4.6 states `min(x₁, x₂) ≤ ⌊T(a, b)⌋ + 1`.
- **Note**: Scaling `F` by a small positive rational number shrinks `T(a, b)` below `1`
  without changing the solution set. Specifically, even in irreducible type `A₂` (`m = 10`),
  taking `F(X₁, X₂) = (1 / 100)(X₁ + X₂)` and `Φ(u₁, …, u₁₀) = ∑ᵢ uᵢ` gives
  `T(2, 3) = T(1, 1) = 9 / 25`, so `min(2, 3) = 2 > 1 = ⌊9 / 25⌋ + 1`.
- **Verified Lean counterexample** (`Papers/arxiv-2501.09435/RankTwoAffineAndErrata.lean`):
  - `Papers.arxiv_2501_09435.erratum_cor46_a2_rat`
- **Formalized adjusted formulations** (`Papers/arxiv-2501.09435/LaurentReductivity.lean`,
  `Papers/arxiv-2501.09435/RankTwoDiophantine.lean`):
  - Over `ℚ_{≥ 0}` (`min_le_floor_of_isReductiveLaurent`, `min_le_floor_of_{a2,b2,g2,a1a1}_eq`):
    there exists a reductive term `(p₁, p₂) ≠ (0, 0)` (`p₁, p₂ ≥ 0`) in `T` with coefficient
    `c = T.coeff (p₁, p₂) > 0` such that `min(x₁, x₂) ≤ ⌊T(a, b) / c⌋` (assuming `T` is
    non-constant for `A₁ × A₁`).
  - Over `ℤ_{≥ 0}`, or whenever all nonzero coefficients of `Φ` and `F` are `≥ 1`
    (`min_le_floor_of_isReductiveLaurent_of_one_le`,
    `min_le_floor_of_{a2,b2,g2,a1a1}_eq_of_one_le`): every reductive-term coefficient satisfies
    `c ≥ 1`, giving `min(x₁, x₂) ≤ ⌊T(a, b)⌋` (and hence `≤ ⌊T(a, b)⌋ + 1`).

---

### Minor Typographical Notes in the Compiled Source

The following harmless typographical slips in `main.tex` do not
affect the underlying mathematical statements or proofs and are handled cleanly in the formalization:

- **Proposition 3.1 (`main.tex:502, 530`)**: The proposition statement (`main.tex:502`) and its
  proof calculation (`main.tex:508-529`) give `μ_{σ⁻¹(k)}(σ(B)) = σ(μ_k(B))`, whereas the
  final display (`main.tex:530`) prints `μ_{σ(k)}(σ(B)) = σ(μ_k(B))`; formalized as
  `permAct_matrixMutate_symm` matching `main.tex:502`.
- **Theorem 3.5 proof Case (3)(ii) (`main.tex:695`)**: The displayed matrices duplicate Case
  (3)(i) (`main.tex:660`) rather than listing the matrices produced from
  `(d, e, b, f) ∈ {(2, 2, -2, -2), (1, 4, -1, -4), (4, 1, -4, -1)}` computed in `main.tex:662-671`;
  the final orbit classification (`main.tex:725-728`) is unaffected.
- **Theorem 4.5 Type `B₂` cluster sequence (`main.tex:823-833`)**: Line 823 prints
  `ℒ₆ = (1, 2, 6, 7, 5, 4)` (where `7` exceeds `m = 6`), while the prefix products on lines
  826–832 use `(1, 2, 6, 3, 5, 4)`, formalized as `b2ClusterSeq` (`![0, 1, 5, 2, 4, 3]`).
- **Lemma 5.6 (`main.tex:1089`) and Proposition 6.8 (`main.tex:1515, 1518`)**: Minor
  cross-reference label and subscript slips (citing the reduced Markov equation (5.1) instead of
  the reduced variant equation (5.3) on line 1089; citing the `A(1, -4)` equation label `F14` and
  `𝒜_P` instead of the Lampe equation (6.4) and `𝒜_L` on lines 1515 and 1518).
- **Theorem 5.7 (`k = 1`, `main.tex:1231`)**: Assumes `b ≥ 3, c ≥ 3` upfront before examining
  small `a`; in `LampeIntegerPoints.lean`, `lampe_k1_bounds` derives `a ≥ 7, b ≥ 3, c ≥ 3`
  directly from `b, c ≥ 2` (Lemma 5.6), including explicit modular checks for `b = 2` and `c = 2`.

## Source & Attribution

- **Title**: *A cluster theory approach from mutation invariants to Diophantine equations*
- **Author(s)**: Zhichao Chen, Zixu Li
- **Copyright**: Copyright © 2025 Zhichao Chen, Zixu Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.09435v1 (`arXiv:2501.09435v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem, lemma, proposition, and corollary in this formalization is proved
  strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
  `sorry`s and zero custom axioms or external `megatheorem`s. External cited results
  (`FZ03` Theorem 1.8 for rank-2 finite-type classification, `CL24` Theorem 3.1 / Lemmas 1.5,
  2.23, 2.26, 3.1, 3.3, 3.5, 3.6, 3.9, 3.12, `Lam16` Theorems 2.3 and 2.6, `Aig13` Proposition
  2.2, and `AM69` Example 5.0) are all proved directly inside this formalization under standard Lean
  axioms.
- **Canonical carriers**: Exchange matrices, skew-symmetrizers, matrix mutations, cluster seeds,
  Laurent subalgebras, and Markov cluster structures reuse `Matrix.IsSkewSymmetrizer`,
  `TauCeti.matrixMutation`, `TauCeti.ClusterSeed`, `TauCeti.seedLaurentSubalgebra`,
  `TauCeti.a2ExchangeMatrix`, `TauCeti.markovExchangeMatrix`, and
  `TauCeti.markovMutate₀`/`₁`/`₂`/`markovInvariant` from `PaperLib.Algebra.ClusterAlgebra.*`
  and `Mathlib`'s `FractionRing`, `MvPolynomial`, `AddMonoidAlgebra`, and `IsIntegrallyClosed`.
- **Section 4 repairs and counterexamples**: Theorem 4.5 (and its Step 1) and Corollary 4.6
  over `ℚ_{≥ 0}` have verified discrepancies in the source text for reducible type `A₁ × A₁`
  and rational scaling; explicit counterexamples and adjusted formulations are formalized under standard
  Lean axioms and documented in [Formalization Notes](#formalization-notes).
- **Closing conjecture remark (`main.tex:1520-1522`)**: The closing Remark conjectures that
  every Laurent mutation invariant of a rank-3 irreducible sign-equivalent exchange matrix is
  generated by the Markov or Lampe invariant. The formalization proves the sound
  polynomial-composition direction (`poly_comp_markov_and_lampe_isLaurentMutationInvariant`) while
  leaving the open conjecture unassumed.

## Module Architecture

| Module | Source Correspondence |
|:--- |:--- |
| [`Papers/arxiv-2501.09435.lean`](Papers/arxiv_2501_09435/) | Umbrella re-exporting all 16 leaf modules |
| [`ClusterPrelim.lean`](Papers/arxiv_2501_09435/ClusterPrelim.lean) | Sec. 2.1–2.2: sign-skew-symmetric matrices, permutation actions, reducibility, finite mutation type, sign-equivalence, rank-2 matrices |
| [`SeedEval.lean`](Papers/arxiv_2501_09435/SeedEval.lean) | Sec. 2.1 & 2.3: `RatFun n`, `initialSeed`, Def. 2.1 (`clusterAlgebra`), `IsFiniteType`, algebraic independence, `seedEval`, `IsMutationInvariant`, Rem. 2.9 (`CL24` Lem. 1.5) |
| [`RankTwoTables.lean`](Papers/arxiv_2501_09435/RankTwoTables.lean) | Sec. 2.1 Table 2 (with pairwise distinctness), Sec. 4 Thm. 4.1 (`CL24` Thm. 3.1), Sec. 2.3 & 5 affine `A(2,-2)`/`A(1,-4)` and rank-3 Markov/Lampe invariants |
| [`RankTwoFiniteType.lean`](Papers/arxiv_2501_09435/RankTwoFiniteType.lean) | Sec. 2.1 Ex. 2.3 (`FZ03` Thm. 1.8 for rank 2): `isFiniteType_rankTwo_iff` |
| [`SignEquivClassification.lean`](Papers/arxiv_2501_09435/SignEquivClassification.lean) | Sec. 3, Thm. 1.1 & Table 1: Prop. 3.1, Cor. 3.2, Rem. 3.3, Lem. 3.4, Thm. 3.5 (`isInXIse_iff`), Def. 3.6, Cor. 3.7, Rem. 3.8 |
| [`LaurentPoly.lean`](Papers/arxiv_2501_09435/LaurentPoly.lean) | Sec. 4: `LaurentPoly2`, `laurentToRatFun` (`seedLaurentSubalgebra` embedding), `mvPolyToLaurent`, `laurentEval`, `swapVars`, `IsNonnegLaurent` |
| [`LaurentReductivity.lean`](Papers/arxiv_2501_09435/LaurentReductivity.lean) | Sec. 4: Def. 4.2, Ex. 4.3, Lem. 4.4, Thm. 4.5 Step 1 (with `DependsOnX`/`DependsOnY`), sharp Cor. 4.6 floor bounds |
| [`RankTwoLaurentTables.lean`](Papers/arxiv_2501_09435/RankTwoLaurentTables.lean) | Sec. 4: `LaurentPoly2` cluster tables (with pairwise distinctness) and Section 4 cluster orderings `L₄, L₁₀, L₆, L₈` |
| [`RankTwoPrefixReductivity.lean`](Papers/arxiv_2501_09435/RankTwoPrefixReductivity.lean) | Sec. 4 Thm. 4.5 Step 2(2.1): prefix reductivity for types `A₂`, `B₂`, and `G₂` |
| [`RankTwoA1A1Reductivity.lean`](Papers/arxiv_2501_09435/RankTwoA1A1Reductivity.lean) | Sec. 4 Thm. 4.5 Step 2(2.2): pair, prefix, and multi-term reductivity for type `A₁ × A₁` |
| [`RankTwoDiophantine.lean`](Papers/arxiv_2501_09435/RankTwoDiophantine.lean) | Sec. 4: Laurent mutation invariance of `T`, Thm. 4.5 / 1.2 (`finite_pos_solutions_{a2,b2,g2}`), sharp `A₁ × A₁` classification (`finite_pos_solutions_a1a1_iff`), sharp Cor. 4.6 |
| [`RankTwoAffineAndErrata.lean`](Papers/arxiv_2501_09435/RankTwoAffineAndErrata.lean) | Sec. 4(1)–(4) concrete equations & `(1,1)` orbits (`CL24` Lem. 3.1, 3.3, 3.5, 3.6), Rem. 4.8 (`A(2,-2)` and `A(1,-4)`), and `## Formalization Notes` counterexamples |
| [`MarkovIntegerPoints.lean`](Papers/arxiv_2501_09435/MarkovIntegerPoints.lean) | Sec. 5.1: `IsClusterOrbitOf`, `CL24` Lem. 3.9, Lem. 5.1, `Lam16` Thm. 2.3, Thm. 5.2 / 1.3 (Aigner), Rem. 5.3, `Aig13` Prop. 2.2 |
| [`LampeReducedPoints.lean`](Papers/arxiv_2501_09435/LampeReducedPoints.lean) | Sec. 5.2a: Lem. 5.4, Lem. 5.5, `CL24` Lem. 3.12 (`affine14_solutions_from_one_one`), Lem. 5.6 |
| [`LampeIntegerPoints.lean`](Papers/arxiv_2501_09435/LampeIntegerPoints.lean) | Sec. 5.2b: `IsLampeClusterOrbit`, `Lam16` Thm. 2.6, Thm. 5.7 / 1.4 (`exists_lampe_sol_iff`), Rem. 5.8 |
| [`ClusterDiophantineApps.lean`](Papers/arxiv_2501_09435/ClusterDiophantineApps.lean) | Sec. 6: Lem. 6.1 (`AM69` Ex. 5.0), Prop. 6.2, Ex. 6.3, Rem. 6.4, Prop. 6.5, Lem. 6.6, Prop. 6.7 / 1.5, Prop. 6.8 / 1.6, closing Rem. |
