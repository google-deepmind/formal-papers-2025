# Myrvold's Results on Orthogonal Triples of 10 × 10 Latin Squares: A SAT Investigation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Curtis Bright, Amadou Keita, and Brett Stevens
- **Title**: *Myrvold's Results on Orthogonal Triples of 10 × 10 Latin Squares: A SAT Investigation*
- **Source**: `arXiv:2503.10504v2` (https://arxiv.org/abs/2503.10504), DOI: https://doi.org/10.37236/13960 (*The Electronic Journal of Combinatorics*)

---

## Scope

All formalized definitions, constructions, lemmas, propositions, theorems, SAT encoding equivalences, combinatorial nonexistence arguments, and explicit $10 \times 10$ witness verifications are proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, external megatheorems, or open-conjecture hypotheses:

- **Mathematical results formalized (`Sections 1–6` & `Appendix`)**:
  - Order-$4$ transversal representation pairs (Figures 1–2), Costas arrays and Costas Latin squares (Figure 4), column-Latin group composition, $(3, 2, 1)$-parastrophe bridges, Jin's orthogonality encoding, and Huang's transversal matrix (Sections 2.1, 2.4, 3.1).
  - Orthogonality–transversal representation duality: Lemmas 2–5, Propositions 1–2, order-$3$ sharpness counterexamples and sharp `iff` characterization for Theorem 3.1 (see `## Formalization Notes`), and unconditional duality on families of genuine Latin squares (Sections 3.1–3.2).
  - $4 \times 4$ subsquare block decomposition of $10 \times 10$ Latin squares, Lemma 1 ($2k - 2$ dark entries and impossibility of row form $p_0$), Diophantine classification of Myrvold's $7$ square types ($\mathrm{R}, \mathrm{S}, \mathrm{T}, \mathrm{U}, \mathrm{V}, \mathrm{W}, \mathrm{X}$) and $28$ unordered pair types (Section 2.2, Table 1).
  - Symmetry group of cardinality $(10!)^2 (6!)^2 (4!)^2$, Lemma 6 (anchored isotopy of order-$4$ Latin squares to $\Omega_1$ or $\Omega_2$), and Theorem 4.1 (normal-form and $\Omega_1/\Omega_2$ subsquare-consistency reduction, both with an explicit third square $L$ and on standalone coloured TRPs; Section 4.5).
  - Propositional CNF semantics, pairwise vs. Bailleux–Boufkhad totalizer cardinality Latin square encodings (`latinPairwiseCNF` with $3 n^2 (\binom{n}{2} + 1)$ clauses, `totalizerEqCNF`, `latinTotalizerCNF`), direct TRP ($n^4 \binom{n}{2}$ clauses), $3 n^4$ ternary composition TRP (including redundancy of the second and third $n^4$ clause families), Zhang's $\Phi$ encoding, expanded totalizer colour-cardinality circuits (`colourCardTotalizerCNF`), and master soundness and completeness of both `MyrvoldSATSpec` and the pure-CNF `myrvoldTotalizerCNF` (Sections 2.3, 4.1–4.5).
  - Common transversal row representations ($\ge n$ necessary condition for extendability to a mutual TRP triple), strength-$2$ orthogonal arrays, and isomorphism invariance of the coloured Egan–Wanless tripartite graph (Sections 4.6, 5).
  - Complete $28$-case classification: combinatorial nonexistence proofs for all $20$ unsatisfiable Myrvold pair types (plus impossibility of $(\mathrm{V}, \mathrm{X})$ with $\Omega_1$), verified normal-form Appendix witnesses and orthogonal $10 \times 10$ mates for all $8$ satisfiable pair types $(\mathrm{S},\mathrm{X}), (\mathrm{U},\mathrm{U}), (\mathrm{U},\mathrm{W}), (\mathrm{U},\mathrm{X}), (\mathrm{V},\mathrm{X}), (\mathrm{W},\mathrm{W}), (\mathrm{W},\mathrm{X}), (\mathrm{X},\mathrm{X})$ (including simultaneous $\Omega_1$ and $\Omega_2$ consistency on $(\mathrm{X},\mathrm{X})$), and $20$-case elimination for orthogonal triples containing a $4 \times 4$ subsquare (Section 5, Appendix).
- **Empirical solver statistics boundary**: Empirical Kissat 4.0.4 wall-clock runtimes and random-seed sampling counts reported in Tables 2–3 and Figure 5 are hardware- and solver-specific experimental measurements rather than mathematical theorems; every mathematical property and classification claim established in Section 5 and the Appendix is proved directly in Lean.
- **Formalization notes**: Section 3.2, Theorem 3.1 requires the non-base column-Latin squares $C_t$ ($t \ge 2$) to be Latin squares (automatic in all downstream Latin-square applications); see `## Formalization Notes` for the verified order-$3$ counterexample and sharp `iff` repair.

---

## Module Map

### Shared `PaperLib` Foundations

- `PaperLib/Combinatorics/LatinSquare/Order4.lean`: Classification of reduced and unreduced Latin squares of order $4$ up to anchored isotopy ($\Omega_1 \cong \mathbb{Z}/4\mathbb{Z}$ and $\Omega_2 \cong (\mathbb{Z}/2\mathbb{Z})^2$) and nonexistence of transversals in $\Omega_1$.
- `PaperLib/Combinatorics/LatinSquare/ColumnLatin.lean`: Group structure on column-Latin squares under columnwise composition, $(3, 2, 1)$-parastrophe inverse on Latin squares, transversal representation pairs (`IsTRP`, `AreMutualTRP`), orthogonality–TRP duality, and the order-$3$ sharpness counterexample.

### Paper Formalization (`namespace Papers.arxiv_2503_10504`)

- `Papers/arxiv_2503_10504/Defs.lean`: Core definitions (`CellColour`, `HasOrder4Subsquare`, `omega1`, `omega2`, `MyrvoldType`, `MyrvoldPairType`, `IsSatisfiablePairType`, `ColouredSquare`, `IsValidColouring`, `HasMyrvoldType`, `IsColouredTRP`, `IsSubsquareConsistent`, `IsInNormalForm`) and verified `Fin 10` reflection checkers.
- `Papers/arxiv_2503_10504/CompositionDuality.lean`: Sections 2.1, 2.4, 3.1, 3.2, 4.6, and 5 (`fig1_isTRP_and_transversals`, `fig2_isTRP_and_nonLatin`, `fig4CostasSquare_isCostasLatinSquare`, `lemma2_orthogonal_identity_iff`–`prop2_transversal_pair_result`, `thm1_counterexample_fin3_finset`, `thm1a_ortho_to_mutualTRP`, `thm1b_mutualTRP_to_ortho`, `molsEquivMutualTRP`, `card_le_commonTransversalRowSet_of_extendable`, `eganWanlessGraphIso`).
- `Papers/arxiv_2503_10504/SymmetryAndTypes.lean`: Sections 2.2 and 4.5 (`lemma1_darkcount`, `diophantine_iff_myrvoldType`, `existsUnique_hasMyrvoldType`, `SymmetryGroup`, `card_symmetryGroup`, `lemma6_order4_isotopic_fixing_zero`, `theorem2_normalForm_with_L`, `exists_colouredTRPEquiv_normalForm_subsquareConsistent`).
- `Papers/arxiv_2503_10504/SATEncoding.lean`: Sections 2.3 and 4.1–4.5 (`totalizerEqCNF`, `exists_totalizerEqCNF_iff_cardEqConstraint`, `latinPairwiseCNF`, `length_latinPairwiseCNF`, `latinTotalizerCNF`, `directTRPCNF`, `compTRPTernaryCNF`, `eval_compTRPTernaryCNF_eq_eval_primary`, `zhangOrthoCNF`, `MyrvoldSATSpec`, `colourCardTotalizerCNF`, `myrvoldTotalizerCNF`, `myrvoldSATSpec_iff_exists_myrvoldTotalizerCNF`, `exists_satisfying_myrvoldSATSpec_iff`, `satisfiable_myrvoldTotalizerCNF_iff`).
- `Papers/arxiv_2503_10504/Nonexistence.lean`: Section 5 nonexistence theorems (`not_isSquareSubsquareConsistentWith_omega1_of_rowOmegaWhiteCount_eq_four`, `two_mul_le_nonP1_typeCount_of_isColouredTRP`, `rowOmegaWhiteCount_add_rowDarkCount_le_six_of_hasMyrvoldType_X`, `not_exists_colouredTRP_of_not_satisfiablePairType`).
- `Papers/arxiv_2503_10504/AppendixWitnessesA.lean` & `Papers/arxiv_2503_10504/AppendixWitnessesB.lean`: Explicit $10 \times 10$ Appendix witnesses (`isValidWitness_appendixSX` through `isValidWitness_appendixXX` and `isSubsquareConsistent_both_appendixXX`).
- `Papers/arxiv_2503_10504/Classification.lean`: Master syntheses (`myrvold_ordered_sat_classification`, `myrvold_totalizer_sat_classification`, `myrvold_pairType_classification`, `myrvold_vx_omega_dichotomy`, `not_exists_mutualTRP_triple_of_not_satisfiablePairType`, `not_exists_orthogonal_triple_of_not_satisfiablePairType`).

---

## Formalization Notes

**Paper**: Curtis Bright, Amadou Keita, and Brett Stevens, *"Myrvold's Results on Orthogonal Triples of 10 × 10 Latin Squares: A SAT Investigation"*, `arXiv:2503.10504v2` (https://arxiv.org/abs/2503.10504, DOI: https://doi.org/10.37236/13960, *The Electronic Journal of Combinatorics*).

All verifications below hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Section 3.2, Theorem 3.1 (`main-arxiv.tex`, lines 760–777)

- **Statement in `arXiv:2503.10504v2`**: Let $\mathcal{C} = \{C_1, \dotsc, C_r\}$ be a set of $r$ column-Latin squares of order $n$.
  - **(a)** If $\mathcal{C}$ consists of mutually orthogonal column-Latin squares, then $\{Z_1, \dotsc, Z_r\}$ with $Z_1 = C_1$ and $Z_t = C_1 C_t^{-1}$ ($2 \le t \le r$) consists of mutual transversal representation pairs (TRPs).
  - **(b)** If $\mathcal{C}$ consists of mutual TRPs, then $\{Y_1, \dotsc, Y_r\}$ with $Y_1 = C_1$ and $Y_t = C_t^{-1} C_1$ ($2 \le t \le r$) consists of mutually orthogonal column-Latin squares.
- **Proof step requiring an additional hypothesis**: In line 774, the proof of (a) deduces that $(Z_1, Z_t)$ is a TRP from $Z_t C_t = C_1$ by Proposition 1 (Section 3.1, lines 654–658); however, the second clause of Proposition 1 requires the factor $C_t$ ($t \ge 2$) to be a Latin square, not merely column-Latin. Dually, in line 776, the proof of (b) deduces that $Y_1$ and $Y_t$ are orthogonal from $C_t Y_t = C_1$ by Proposition 2 (Section 3.2, lines 727–731), whose second clause likewise requires $C_t$ ($t \ge 2$) to be a Latin square.
- **Counterexample (`n = 3, r = 2`)**: On $\mathrm{Fin}\,3$, let $C_0(i, j) = i + j \pmod 3$ and $C_1(i, j) = 2i \pmod 3$. Both $C_0$ and $C_1$ are distinct column-Latin squares ($C_0$ is Latin; $C_1$ has constant rows and is not Latin), and the $2$-element set $\mathcal{C} = \{C_0, C_1\}$ is simultaneously mutually orthogonal and a TRP. Yet:
  - In (a), $Z_0 = C_0$ and $Z_1 = C_0 C_1^{-1}$ satisfy $Z_1(i, j) = 2i + j \pmod 3$; both $Z_0$ and $Z_1$ are distinct Latin squares (`{Z_0, Z_1}` has cardinality $2$), but rows $0$ of $Z_0$ and $Z_1$ agree at every column ($Z_0(0, j) = j = Z_1(0, j)$), so $(Z_0, Z_1)$ is not a TRP.
  - In (b), $Y_0 = C_0$ and $Y_1 = C_1^{-1} C_0$ satisfy $Y_1(i, j) = 2(i + j) \pmod 3 = 2 Y_0(i, j) \pmod 3$; both $Y_0$ and $Y_1$ are distinct Latin squares (`{Y_0, Y_1}` has cardinality $2$), but $(Y_0(i, j), Y_1(i, j))$ takes only the $3$ diagonal values $(0, 0), (1, 2), (2, 1)$, so $Y_0$ and $Y_1$ are not orthogonal.
  - Formalized in `Papers/arxiv_2503_10504/CompositionDuality.lean` as `Papers.arxiv_2503_10504.thm1_counterexample_fin3_indexed` and `Papers.arxiv_2503_10504.thm1_counterexample_fin3_finset` (building on `LatinSquare.ColLatinSquare.finThreeSharpnessPair_counterexample` in `PaperLib/Combinatorics/LatinSquare/ColumnLatin.lean`).
- **Adjusted formulation and impact on downstream results**:
  - For all non-base pairs $2 \le t \neq s \le r$, $(Z_t, Z_s)$ is a TRP in (a) and $(Y_t, Y_s)$ is orthogonal in (b) unconditionally, and the full family $\{Z_1, \dotsc, Z_r\}$ forms mutual TRPs (resp. $\{Y_1, \dotsc, Y_r\}$ is mutually orthogonal) **if and only if** every $C_t$ for $2 \le t \le r$ is a Latin square (`Papers.arxiv_2503_10504.thm1a_ortho_to_mutualTRP` and `Papers.arxiv_2503_10504.thm1b_mutualTRP_to_ortho`).
  - Every downstream application of Theorem 3.1 in Sections 4–5 of `arXiv:2503.10504v2` applies the correspondence to families of genuine Latin squares (`LatinSquare (Fin n)`), where all $C_t$ are Latin automatically (`Papers.arxiv_2503_10504.molsEquivMutualTRP` and `Papers.arxiv_2503_10504.thm1_latinSquare_duality`). None of the SAT encodings or $10 \times 10$ classification results in the paper are affected.

## Source & Attribution

- **Title**: *Myrvold's Results on Orthogonal Triples of 10 × 10 Latin Squares: A SAT Investigation*
- **Author(s)**: Curtis Bright, Amadou Keita, Brett Stevens
- **Copyright**: Copyright © 2026 Curtis Bright, Amadou Keita, Brett Stevens (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.10504 (`arXiv:2503.10504v2`); DOI: https://doi.org/10.37236/13960; *The Electronic Journal of Combinatorics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
