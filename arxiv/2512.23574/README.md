# Formalization of arXiv:2512.23574v3 — *Intersections of sumsets in additive number theory*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Melvyn B. Nathanson, *Intersections of sumsets in additive number theory* ([arXiv:2512.23574v3](https://arxiv.org/abs/2512.23574), *Bull. Austral. Math. Soc.* 114 (2026), 228–236)
- **Source**: `Intersections_of_sumsets.tex` (compiled lines 1–809)
- **Root umbrella**: `Papers/arxiv_2512_23574.lean` (`Papers.arxiv_2512_23574`)
- **Upstream `PaperLib` dependency**: `PaperLib.Combinatorics.Additive.SumsetIntersection`

## Source & Attribution

- **Title**: *Intersections of sumsets in additive number theory*
- **Author(s)**: Melvyn B. Nathanson
- **Copyright**: Copyright © 2026 Melvyn B. Nathanson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.23574 (`arXiv:2512.23574v3`); DOI: https://doi.org/10.1017/S0004972726101270; *Bulletin of the Australian Mathematical Society* 114 (2026), 228–236
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

All paper declarations live in `namespace Papers.arxiv_2512_23574` over the canonical `Mathlib` and `PaperLib.Combinatorics.Additive.SumsetIntersection` carriers (`Set.tupleAdd`, `Set.iterAdd`, `Set.iterAddRepSet`, `Set.iterAddRepCount`, `Set.IsSumsetBasisOfOrder`, `Set.IsSumsetBasis`, `Set.IsMaximalSumsetNonbasis`, `Filter.IsAsympStrictAnti`) and compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Setup, Decreasing Sequences, Exterior Integer Counterexamples, and Theorems 1–3 (`SemigroupIntersections.lean`)**:
   - Recalls the representation-count basis equivalence (`isSumsetBasisOfOrder_iff_forall_one_le_repCount`), the non-stabilization characterization (`isAsympStrictAnti_iff_not_eventually_const`), strict-subsequence extraction (`exists_strictAnti_subseq_of_isAsympStrictAnti`), and the forward inclusion Eq. (1) (`iterAdd_iInter_subset_seq`).
   - Formalizes the exterior integer sets `intSharpSeq q = {r : ℤ | (q : ℤ) ≤ |r|}` (Eq. (2)), proving `isSumsetBasisOfOrder_intSharpSeq` for all `h ≥ 2` and non-commutation for every finite set `A ⊆ ℤ` (`finite_subset_intSharpSeq_iterAdd_ne`, witnessed at `{0}` by `exists_asympStrictAnti_singleton_zero_iterAdd_ne`).
   - **Theorem 1 & Theorem 2**: Proves finite-representation commutation (`thm1_iterAdd_iInter_eq_of_finite_reps`, `thm1_iterAdd_iInter_eq_of_repCount_lt_top`), exact stars-and-bars formulas on `ℕ` and `Fin d → ℕ` (`ncard_iterAddRepSet_univ_nat`, `iterAddRepCount_univ_nat`, `finite_iterAddRepSet_univ_natVec`, `ncard_iterAddRepSet_univ_natVec`, `iterAddRepCount_univ_natVec`), and Theorem 2 (`thm2_iterAdd_iInter_eq_natVec`, witnessed on `{0, 1}²` by `thm2_witness_natVec_two`).
   - **Theorem 3**: Proves full-semigroup basis commutation and persistence in semigroups with an additive identity (`thm3_part1_iterAdd_iInter_eq_of_basis`, `thm3_part2_iterAdd_iInter_eq_of_basis_of_exists_zero`), the non-unital `ℕ+` example `pnat_semigroup_no_identity_basis_example`, and the proper `ℤ`-basis witness `thm3_witness_int_even_or_nonneg` on `{n : ℤ | Even n ∨ 0 ≤ n}`.
2. **Nonbases, Bounded-Below Integer Sets, and Maximal Nonbases — Theorems 4–6 (`NonbasisIntersections.lean`)**:
   - **Theorem 4 (Sharp Repair)**: Disproves the unguarded `h₀ = 1` case of Theorem 4 Part 1 (`erratum_thm4_part1_fails_at_one`), proves the sharp repaired Part 1 (`thm4_part1_iterAdd_ne_of_nonbasis` under `2 ≤ (h₀ : ℕ)`) and Part 2 (`thm4_part2_iterAdd_ne_of_nonbasis`) for subgroups `ℤ^d ≤ G ≤ ℝ^d` in `EuclideanSpace ℝ (Fin d)` with `Filter.IsAsympStrictAnti`, and witnesses them on the half-integer lattice in `ℝ²` (`thm4_witness_halfInt_plane`).
   - **Theorem 5 & Theorem 6**: Proves bounded-below integer sets are nonbases (`not_isSumsetBasis_of_bddBelow_int`), Theorem 5 (`thm5_iterAdd_iInter_eq_of_bddBelow_int`, witnessed on nonnegative even integers by `thm5_witness_even_nat`), the prime-multiples criterion `isMaximalSumsetNonbasis_multiples_iff_prime` (`h ≥ 2`), and Theorem 6 (`thm6_ambient_infinite`, `thm6_iterAdd_ne_of_isMaximalSumsetNonbasis`, witnessed at `h = 3` by `thm6_witness_three_multiples`).
3. **Locally Compact Abelian Groups and Haar Measure — Theorems 7–9 (`LocallyCompactIntersections.lean`)**:
   - **Theorem 7**: Proves `thm7_lca_iterAdd_iInter_eq` for compact decreasing sequences in Hausdorff locally compact abelian groups via ultrafilter convergence and local compactness, together with non-Hausdorff sharpness on indiscrete `(ℤ, ⊤)` (`thm7_non_hausdorff_sharpness`) and the interval witness `thm7_nonempty_witness_real` on `ℝ`.
   - **Theorem 8**: Proves `thm8_euclidean_iterAdd_iInter_eq` on `EuclideanSpace ℝ (Fin d)`, witnessed by closed disks in `ℝ²` via `thm8_euclidean_closedBall_witness`.
   - **Theorem 9**: Proves automatic measure monotonicity (`antitone_of_measure_iterAdd`, `antitone_of_measureReal_iterAdd`) and Haar measure continuity (`thm9_haar_measure_iterAdd_iInter_eq`, `thm9_haar_measureReal_iterAdd_iInter_eq`), witnessed on `(ℝ, MeasureTheory.volume)` by `thm9_haar_witness_real`.
4. **Open Problems**:
   - Problems 1–5 (lines 287–295, 565–572, 700–725) are open research classification questions rather than assertions or conjectures.

## Source-to-Lean Correspondence

| Paper Item (`Intersections_of_sumsets.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2512_23574.*`) |
|:--- |:--- |:--- |
| Sec. 1, Basis & decreasing-sequence characterizations (lines 212–243) | `SemigroupIntersections.lean` | `isSumsetBasisOfOrder_iff_forall_one_le_repCount`, `isAsympStrictAnti_iff_not_eventually_const`, `exists_strictAnti_subseq_of_isAsympStrictAnti` |
| Sec. 1, Eq. (1) (lines 250–254) | `SemigroupIntersections.lean` | `iterAdd_iInter_subset_seq` |
| Sec. 1, Eq. (2) & finite-set counterexample (lines 256–284) | `SemigroupIntersections.lean` | `intSharpSeq`, `intSharpSeq_def`, `mem_intSharpSeq_iff`, `isSumsetBasisOfOrder_intSharpSeq`, `finite_subset_intSharpSeq_iterAdd_ne`, `exists_asympStrictAnti_singleton_zero_iterAdd_ne` |
| Sec. 2, Theorem 1 (lines 306–345) | `SemigroupIntersections.lean` | `thm1_iterAdd_iInter_eq_of_finite_reps`, `thm1_iterAdd_iInter_eq_of_repCount_lt_top` |
| Sec. 2, Theorem 2 & proof formulas (lines 348–373) | `SemigroupIntersections.lean` | `ncard_iterAddRepSet_univ_nat`, `iterAddRepCount_univ_nat`, `finite_iterAddRepSet_univ_natVec`, `ncard_iterAddRepSet_univ_natVec`, `iterAddRepCount_univ_natVec`, `thm2_iterAdd_iInter_eq_natVec`, `thm2_witness_natVec_two` |
| Sec. 2, Theorem 3 & `ℕ+` remarks (lines 377–408) | `SemigroupIntersections.lean` | `thm3_part1_iterAdd_iInter_eq_of_basis`, `thm3_part2_iterAdd_iInter_eq_of_basis_of_exists_zero`, `pnat_semigroup_no_identity_basis_example`, `thm3_witness_int_even_or_nonneg` |
| Sec. 2, Theorem 4 (lines 412–483) | `NonbasisIntersections.lean` | `erratum_thm4_part1_fails_at_one`, `thm4_part1_iterAdd_ne_of_nonbasis`, `thm4_part2_iterAdd_ne_of_nonbasis`, `thm4_witness_halfInt_plane` |
| Sec. 2, Theorem 5 & line 496 remark (lines 488–528) | `NonbasisIntersections.lean` | `not_isSumsetBasis_of_bddBelow_int`, `thm5_iterAdd_iInter_eq_of_bddBelow_int`, `thm5_witness_even_nat` |
| Sec. 2, Prime-multiples criterion & Theorem 6 (lines 533–560) | `NonbasisIntersections.lean` | `isMaximalSumsetNonbasis_multiples_iff_prime`, `thm6_ambient_infinite`, `thm6_iterAdd_ne_of_isMaximalSumsetNonbasis`, `thm6_witness_three_multiples` |
| Sec. 3, Theorem 7 (lines 580–649) | `LocallyCompactIntersections.lean` | `thm7_lca_iterAdd_iInter_eq`, `thm7_non_hausdorff_sharpness`, `thm7_nonempty_witness_real` |
| Sec. 3, Theorem 8 (lines 654–665) | `LocallyCompactIntersections.lean` | `thm8_euclidean_iterAdd_iInter_eq`, `thm8_euclidean_closedBall_witness` |
| Sec. 3, Theorem 9 (lines 669–692) | `LocallyCompactIntersections.lean` | `antitone_of_measure_iterAdd`, `antitone_of_measureReal_iterAdd`, `thm9_haar_measure_iterAdd_iInter_eq`, `thm9_haar_measureReal_iterAdd_iInter_eq`, `thm9_haar_witness_real` |

## Module Breakdown

The formalization totals 1,654 LOC across four Lean 4 modules:

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv_2512_23574/SemigroupIntersections.lean` | Section 1 setup, Eqs. (1)–(2), exterior integer counterexamples, and Theorems 1–3 |
| `Papers/arxiv_2512_23574/NonbasisIntersections.lean` | Section 2 nonbases, bounded-below integer sets, prime-multiples criterion, and Theorems 4–6 |
| `Papers/arxiv_2512_23574/LocallyCompactIntersections.lean` | Section 3 locally compact abelian groups, Euclidean specialization, Haar measure, and Theorems 7–9 |
| `Papers/arxiv_2512_23574.lean` | Root umbrella module re-exporting all submodules |

## Formalization Notes

### 1. Omitted $h_0 \ge 2$ condition in Theorem 4, Part 1 (Section 2, lines 415–420 of `arXiv:2512.23574v3`)

In `Intersections_of_sumsets.tex` (`arXiv:2512.23574v3`), Part 1 of Theorem 4 states:
> *If $A$ is a nonbasis of order $h_0$ for $G$, then there exists a decreasing sequence $(A_q)_{q=1}^{\infty}$ of subsets of $G$ such that $A = \bigcap_{q=1}^{\infty} A_q$ and $h_0 A \neq \bigcap_{q=1}^{\infty} h_0 A_q$.*

When $h_0 = 1$ (which belongs to $\mathbf{N} = \{1, 2, \ldots\}$ as defined in Section 1, line 213), the $1$-fold sumset satisfies $1B = B$ for every subset $B \subseteq G$. Hence, for every decreasing sequence $(A_q)_{q=1}^{\infty}$ satisfying $\bigcap_{q=1}^{\infty} A_q = A$, one has
$$1A = A = \bigcap_{q=1}^{\infty} A_q = \bigcap_{q=1}^{\infty} 1A_q,$$
even though every proper subset $A \subsetneq G$ is a nonbasis of order $1$. For example, taking $d = 1$, $G = \mathbf{R}^1$ (`⊤ : AddSubgroup (EuclideanSpace ℝ (Fin 1))`, which contains $\mathbf{Z}^1$), and $A = \{0\} \subseteq G$, $A$ is not a basis of order $1$ for $G$ (since $1 \notin \{0\}$), yet $1A = \bigcap_{q=1}^{\infty} 1A_q$ holds for every decreasing sequence $(A_q)_{q=1}^{\infty}$ with intersection $A$. Lines 465 and 471 of the paper's proof assert $h A_{q,d}^{\sharp} = G$ *"for all $q \in \mathbf{N}$ and $h \ge 2$"*, and Part 2 (line 427) explicitly restricts to $h \ge 2$, confirming that $h_0 \ge 2$ was inadvertently omitted in Part 1.

- **Compiling Lean 4 counterexample** (`Papers/arxiv_2512_23574/NonbasisIntersections.lean`, standard Lean axioms only):
  `Papers.arxiv_2512_23574.erratum_thm4_part1_fails_at_one`
- **Sharp repaired theorem** (`Papers/arxiv_2512_23574/NonbasisIntersections.lean`):
  `Papers.arxiv_2512_23574.thm4_part1_iterAdd_ne_of_nonbasis` (adding the sharp hypothesis `hh₀ : 2 ≤ (h₀ : ℕ)` and strengthening the constructed sequence to `Filter.IsAsympStrictAnti A_q`), together with `Papers.arxiv_2512_23574.thm4_part2_iterAdd_ne_of_nonbasis` and the half-integer lattice witness `Papers.arxiv_2512_23574.thm4_witness_halfInt_plane`.

### 2. Standard Mathematical Conventions, Minor Exposition Typo, and Natural Generalizations

- **Hausdorff and Borel conventions in Section 3 (Theorems 7–9)**: Following standard harmonic-analysis conventions for locally compact abelian groups and Haar measures, `[T2Space G]` is stated explicitly alongside `[LocallyCompactSpace G]` in Theorems 7 and 9, and `[BorelSpace G]` is stated explicitly in Theorem 9. `Papers.arxiv_2512_23574.thm7_non_hausdorff_sharpness` proves that `[T2Space G]` is indispensable by exhibiting a counterexample on indiscrete `(ℤ, ⊤)`. In Theorem 7, the sequential-compactness step in the paper's proof is replaced by a fully general ultrafilter-compactness argument requiring no metrizability or first-countability assumption.
- **Theorem 3, Part 2 exposition typo (line 385)**: The manuscript writes *"If the subgroup $S$ contains an additive identity"*, where $S$ is an additive abelian semigroup throughout Theorem 3; the Lean formalization (`thm3_part2_iterAdd_iInter_eq_of_basis_of_exists_zero`) uses the intended semigroup hypothesis.
- **Omitted redundant hypotheses**: Several hypotheses that are not needed for the conclusions are omitted from the main theorem signatures so the formalized statements are strictly more general:
  - `Antitone A_q` in Theorem 3 (only `⋂ q, A_q q = A` is needed);
  - `1 ≤ d` in Theorems 2 and 8 (both hold for all `d : ℕ`);
  - `A.Infinite` in Theorem 5 (while explicitly asserting `(⋂ q, A_q q) = A`);
  - `Infinite S` in Theorem 6 (proved automatically from `Filter.IsAsympStrictAnti A_q` in `thm6_ambient_infinite`);
  - Nonemptiness of `A` and `A_q q` in Theorems 7 and 8;
  - `Antitone θq` in Theorem 9 (proved automatic from `Antitone A_q` in `antitone_of_measure_iterAdd` and `antitone_of_measureReal_iterAdd`).
