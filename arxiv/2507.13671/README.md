# Combinatorics of Palindromes (`arXiv:2507.13671`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Michael Itzhaki**, *"Combinatorics of Palindromes"* (`arXiv:2507.13671`). All definitions, observations, lemmas, theorems, corollaries, examples, and NP-hardness claims in `main.tex` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2507_13671` and exported via `Papers/arxiv_2507_13671.lean`.

## Source & Attribution

- **Title**: *Combinatorics of Palindromes*
- **Author(s)**: Michael Itzhaki
- **Copyright**: Copyright © 2025 Michael Itzhaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.13671 (`arXiv:2507.13671v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Paper Section | Contents |
| --- | --- | --- |
| `Papers.arxiv_2507_13671.Basic` | §2, §5 | Manacher arrays, palindromic equivalence, `p:pal-per`, `o:per-pal-struc`, `def:pal-dep`, `l:tomo-pal`, palindromic Zimin words `Z^P_k` |
| `Papers.arxiv_2507_13671.DuplicationTrees` | §3.1 | Rooted tandem duplication trees, duplication events, partial order `≺`, low nodes, `lem:decompose` |
| `Papers.arxiv_2507_13671.CounterArrays` | §2, §3.1 | Counter arrays (`def:counter-array`), bijection `r_{n+1} = σ_n` (`lem:dup-eq-count`), recurrence for `r_n` |
| `Papers.arxiv_2507_13671.ManacherComplexity` | §3, §3.2 | `ρ_n = Ω(3^n)`, `≤ 3n - 1`-bit compact Manacher array (`l:compact-man`), `lem:compact-is-counter`, `thm:tandem-trees` (`ρ_n ≤ r_{n+1}`), strictness `ρ_3 < r_4` |
| `Papers.arxiv_2507_13671.RestrictionGraph` | §4 | Palindromic fingerprints (`def:palf`), `G_=(F)` (`d:eqg`), `G(F)` (`d:rsg`), `ob:all-par`, `o:neqres`, `l:ctos`, `thm:graph-reconstruction`, Example `e:rsg` |
| `Papers.arxiv_2507_13671.MinimalReconstruction` | §5 | Lexicographically minimal reconstruction, `o:pal-set`, `l:expo`, `thm:minimal-reconstruction` (parts 1–3) |
| `Papers.arxiv_2507_13671.AlphabetBounds` | §5 | Tight witnesses `P_k`, `S_k` (`ap:ex:alph`), `cor:alph-size` (`α(1) = 1`, `α(k) = 2^{k-2} + 1`), `lem:open` (Open Problem (3)) |
| `Papers.arxiv_2507_13671.DependencyHardness` | Appendix A | Positive/negative dependencies, coloring equivalence, genuine `Cslib.Complexity.NPHard` for `c:colnp` and mixed dependencies |

## Correspondence with `main.tex`

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2507_13671.*`) |
| --- | --- |
| Manacher array (§2, L162–170) | `manacherArray`, `getElem_manacherArray_eq_manacher`, `SameManacher` |
| Lemma `p:pal-per` (§2, L175–177) | `palindromicSuffix_iff_isPeriod` |
| Definition `def:pal-dep` (§2, L179–181) | `IsPalindromicallyDependent`, `isPalindromicallyDependent_iff_exists_ending` |
| Palindromic Zimin words `Z^P_k` (§2, L185–193) | `IsPalindromicZimin`, `IsPalindromicZimin.length_ge`, `IsExactPalindromicZimin` |
| Lemma: recurrence for `r_n` (§2, L244–252) | `rootedDuplicationTreeCount_recurrence` |
| Lemma: `ρ_n = Ω(3^n)` (§3, L268–271) | `ternary_sameManacher_exists_perm`, `manacherCount_lower_bound`, `manacherCount_isOmega_three_pow` |
| Theorem `thm:tandem-trees`: `ρ_n ≤ r_{n+1}` (§3, L275–277) | `manacherCount_le_rootedDuplicationTreeCount` |
| Definition `def:counter-array` (§3, L281–292) | `IsCounterArray`, `CounterArray`, `counterArrayCount` |
| Lemma `lem:dup-eq-count`: `r_{n+1} = σ_n` (§3.1, L302–307) | `rootedDuplicationTreeEquivCounterArray`, `rootedDuplicationTreeCount_eq_counterArrayCount` |
| Lemma `lem:decompose` (§3.1, L329–333) | `unique_event_decomposition` |
| Lemma `l:compact-man` (§3.2, L466–468) | `CompactManacherRep`, `encodeCompactBits_length_le`, `compact_manacher_representation` |
| Lemma `lem:compact-is-counter` (§3.2, L554–556) | `compactRepEquivCounterArray` |
| Corollary: `ρ_n ≤ |CompactManacherRep n|` (§3.2, L573–575) | `manacherCount_le_compactRepCount` |
| Non-tightness of upper bound (§3.2, L463) | `exists_unrealizable_counterArray`, `manacherCount_three_lt_rootedDuplicationTreeCount_four` |
| Theorem `thm:graph-reconstruction` (§4, L590–592) | `graph_reconstruction_exists` |
| Definition `def:palf` (§4, L599–607) | `palindromicFingerprint`, `IsFingerprintReconstruction`, `isFingerprintReconstruction_iff_sameManacher` |
| Definition `d:eqg` & Observation (§4, L618–629) | `equalityGraph`, `eq_in_all_reconstructions_iff_same_component` |
| Definition `d:rsg` (§4, L632–651) | `restrictionGraph` |
| Observation `ob:all-par` (§4, L657–659) | `restrictionGraph_vertices_partition` |
| Observation `o:neqres` (§4, L661–667) | `reconstruction_ne_of_restrictionGraph_adj` |
| Lemma `l:ctos` (§4, L672–721) | `coloringToString`, `stringToColoring`, `coloringEquivReconstruction` |
| Example `e:rsg` (§4, L769–879) | `exampleRsgString`, `example_rsg_verified` |
| Theorem `thm:minimal-reconstruction` (§5, L892–904) | `IsLexMinReconstruction`, `lexMinReconstruction_isLexMin`, `minimal_reconstruction_theorem` |
| Corollary `cor:alph-size` (§5, L908–919) | `alphaBound`, `alphabet_size_min_length` |
| Example `ap:ex:alph` (§5, L925–943) | `ziminTightWord`, `tightAlphabetString`, `example_tight_alphabet_five` |
| Observation `o:pal-set` (§5, L948–950) | `exists_palindromic_suffix_for_lt` |
| Observation `o:per-pal-struc` (§5, L954–956) | `periodic_palindrome_structure` |
| Lemma `l:expo` (§5, L964–966) | `shortest_palindromic_suffix_doubling`, `longest_palindromic_suffix_isZimin` |
| Lemma `l:tomo-pal` (Nagashita et al., §5, L995–997) | `nagashita_palindrome_eq` |
| Theorem `lem:open` (Open problem (3), §5, L1011–1013) | `open_problem_three_reconstruction` |
| Definition: positive/negative dependencies (App. A, L1060–1074) | `DependencyKind`, `StringDependency`, `SatisfiesDependency`, `SatisfiesDependencies` |
| Claim `c:colnp` (App. A, L1076–1090) | `simpleGraph_colorable_iff_negDep`, `polyTimeReducible_chromaticNumber_negDep`, `negDepStringRecon_npHard` |
| Corollary: mixed dependencies NP-hard (App. A, L1092) | `polyTimeReducible_negDep_mixedDep`, `mixedDepStringRecon_npHard` |

## Upstream Reuse

This formalization builds directly on upstream `Mathlib` and `CslibFrontier` carriers:

* `Mathlib`: `List.Palindrome`, `List.Lex`, `SimpleGraph`, `SimpleGraph.ConnectedComponent`, `SimpleGraph.Coloring`, `SimpleGraph.Colorable`, `SimpleGraph.chromaticNumber`, `Asymptotics.IsBigO`.
* `CslibFrontier`: `Cslib.Algorithms.Lean.Palindrome.radius`, `Cslib.Algorithms.Lean.Palindrome.manacher`, `Cslib.Algorithms.Lean.Palindrome.min_radius_mirror`, `Cslib.Algorithms.Lean.Palindrome.palindrome_extract_iff_le_radius`, `List.Palindrome.extract_reflect`, `Cslib.Algorithms.Lean.KMP.IsPeriod`, and the multi-tape Turing-machine complexity framework (`Cslib.Complexity.ChromaticNumber`, `Cslib.Complexity.ChromaticNumber_npHard`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.NPHard`, `Cslib.Complexity.Graph.distinctVertices`, `Turing.MultiTapeTM.ComputableInPolyTime`).

## Conventions

* String positions are 0-indexed (`List.extract a b` represents half-open `[a, b)`, matching 1-indexed inclusive `[a + 1, b]`), and internal Manacher centers `1, …, 2n - 1` match `Cslib.Algorithms.Lean.Palindrome.radius`.
* In Section 5, the ordered alphabet `σ_1 < σ_2 < σ_3 < …` is represented by `0 < 1 < 2 < … : ℕ`, so `σ_i` (`i ≥ 3`) corresponds to `c = i - 1 ≥ 2` and `Z^P_{i - 2}` corresponds to `Z^P_{c - 1}`.
* In `l:compact-man`, the doubled center prefix sums `P_i = 2 c_i` satisfy `P_1 = 2` (so `b_1 = 2` and `∑ b_i ≤ 2n`, giving `≤ 3n - 1` bits), and the mirror update covers both odd and even centers `c ∈ (c_{n+1}, n + 1]`.
