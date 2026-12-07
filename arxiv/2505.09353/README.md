# Deterministic Suffix-reading Automata (`arXiv:2505.09353`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of R Keerthan, B Srivathsan, R Venkatesh, and Sagar Verma,
*"Deterministic Suffix-reading Automata"* (`arXiv:2505.09353`).

## Source & Attribution

- **Title**: *Deterministic Suffix-reading Automata*
- **Author(s)**: R Keerthan, B Srivathsan, R Venkatesh, Sagar Verma
- **Copyright**: Copyright © 2025 R Keerthan, B Srivathsan, R Venkatesh, Sagar Verma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.09353 (`arXiv:2505.09353`, submitted 2025-05-14)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all definitions, lemmas, propositions, and theorems in Sections 2–7 of
`main.tex` (`arXiv:2505.09353`) unconditionally under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with two compiled Section 6 claims
formally refuted on sound definitions and paired with a sharp repaired theorem:

- **Sections 2–3 (`Defs.lean`, `TrackingDFA.lean`, `Comparison.lean`)**: Formalizes DSAs, moves,
  runs, residual languages, total size, tracking DFAs (`DSA.trackingDFA_accepts`), regularity
  equivalence (`DSA.isRegular_iff_exists_dsa`), separation languages (`dsa_small`), and comparative
  size inequalities against complete/trim DFAs and trim DGAs (`comparing_dsa_with_dfa_dga_part1`,
  `comparing_dsa_with_dfa_dga_part2`).
- **Section 4 (`SuffixTracking.lean`, `UselessTransitions.lean`)**: Formalizes simple words,
  induced DSAs, suffix-compatible transitions, well-formed sets, suffix-tracking sets
  (`inducedDSA_language_eq`), useless bigger-suffix transitions and self-loops
  (`DSA.removeUselessBiggerSuffix_language_eq`, `DSA.removeUselessSelfLoop_language_eq`), and
  DFA-to-DSA derivation (`isDerivedFrom_language_eq`).
- **Section 5 (`Minimality.lean`, `CanonicalDFACounterexample.lean`)**: Proves non-uniqueness of
  minimal DSAs (`minimal_dsa_not_unique`), derivability of every well-formed useless-free (and
  hence every minimal) DSA from its tracking DFA (`wellFormed_noUseless_isDerivedFrom_trackingDFA`,
  `minimal_isDerivedFrom_trackingDFA`), and the counterexample showing that the canonical minimal
  DFA may fail to derive any minimal DSA (`canonical_dfa_may_not_derive_minimal_dsa`).
- **Section 6 (`StrongDSA.lean`, `StrongDSARepaired.lean`)**: Formalizes strongly deterministic
  DSAs (sDSAs), proves distinct states of minimal (s)DSAs are inequivalent
  (`DSA.minimal_dsa_no_equivalent_states`, `DSA.minimal_strong_dsa_no_equivalent_states`) and no
  DSA state is equivalent to any nonempty prefix state (`DSA.minimal_strong_dsa_no_dsa_equiv_pref`),
  formally refutes the copy-state clause of Lemma `lem:sdsa-equivalent-states` and the unguarded
  Section 6 canonical-DFA derivability theorem (see `## Formalization Notes`), and proves the sharp
  repaired theorem under the exact no-equivalent-copy-state condition
  (`minimal_strong_dsa_derivable_from_canonical_dfa_of_no_copy_equiv`) with a non-vacuity witness
  (`strongDSARepaired_nonvacuity_witness`).
- **Section 7 (`ComplexityNP.lean`, `ComplexityGadget.lean`, `ComplexityGadgetForward.lean`,
  `ComplexityReduction.lean`)**: Defines the concrete DSA Minimization decision problem
  (`DSAMinimization`, `encDSAMinInstance`), proves `DSAMinimization ∈ Cslib.Complexity.NP`
  (`DSAMinimization_mem_NP`), constructs the polynomial-time Karp reduction from
  `Cslib.Complexity.VertexCover` (`vcToDSAMin`, `computableInPolyTime_vcToDSAMin`,
  `vcToDSAMin_mem_iff`), establishes full NP-completeness (`DSAMinimization_npComplete`), and
  provides sharp concrete YES (`k = 6`) and NO (`k = 5`) instances
  (`DSAMinimization_yes_no_witness`).

## Formalization Notes

During formalization of `main.tex` (`arXiv:2505.09353`), we
recorded five mathematical clarifications, each supported by a compiling Lean witness or sharp
repair under standard Lean axioms:

1. **Tracking DFA for non-well-formed DSAs (`def:tracking-dfa`, `main.tex:765-788`;
   `lem:tracking-dfa-language-equivalent`, `main.tex:858-862`, `arXiv:2505.09353`):**
   Defining the prefix state set of $M_{\mathcal{A}}$ using all nonempty prefixes of
   $\operatorname{Out}(q)$ (including full outgoing labels, `DSA.literalTrackingDFA`) preserves
   language equivalence for every well-formed DSA (`DSA.literalTrackingDFA_accepts_of_wellFormed`),
   but can disagree with $L(\mathcal{A})$ when $\mathcal{A}$ is not well-formed because an outgoing
   label $\alpha \in \operatorname{Out}(q)$ that is a proper prefix of another outgoing label
   $\beta \in \operatorname{Out}(q)$ can be entered as a prefix state instead of firing
   (`DSA.literalTrackingDFA_not_language_equiv_general`). Restricting prefix states to *proper*
   prefixes of outgoing labels (`DSA.trackingDFA`) yields unconditional language equivalence for
   all DSAs (`DSA.trackingDFA_accepts`) and coincides identically with `DSA.literalTrackingDFA`
   whenever $\mathcal{A}$ is well-formed (`DSA.trackingDFA_eq_literalTrackingDFA_of_wellFormed`).
2. **Well-formedness hypothesis in Lemma `lem:sfx-compatibility-dfa-paths-to-words`
   (`main.tex:1356-1370`, `arXiv:2505.09353`):**
   Under suffix-compatibility alone, every minimal $S$-avoiding path from $p \in S$ to $q$ has its
   longest simple-word suffix in $\mathsf{SP}(p \rightsquigarrow q, S)$
   (`sfxCompatible_dfa_path_longest_suffix`), but an intermediate proper prefix may already end
   with a simple word into $S$ unless $S$ is also well-formed. A 5-state counterexample
   (`sfxCompatible_dfa_path_no_proper_prefix_counterexample`) demonstrates this gap, while adding
   `IsWellFormedSet M S` yields the full two-part conclusion
   (`sfxCompatible_wellFormed_dfa_path_to_words`). Theorem `thm:suffix-tracking-is-correct`
   (`main.tex:1544-1548`) explicitly assumes both suffix-compatibility and well-formedness and is
   proved verbatim (`inducedDSA_language_eq`).
3. **Minor numerical and definitional adjustments in Sections 5–6 (`arXiv:2505.09353`):**
   - In Lemma `lem:no-canonical` (`main.tex:1817-1852`), the two non-isomorphic minimal DSAs for
     $b^* a^* ab b^* a = b^* a a^* b^* ba$ (Figure `fig:no-canonical`) each have 3 states, 2
     transitions, and total label length 3, giving exact minimum total size 8
     (`noCanonicalDSA₁_totalSize`, `noCanonicalDSA₂_totalSize`, `minimal_dsa_not_unique`) rather
     than the prose figure of 7 (which inadvertently counted 2 states instead of 3).
   - In Section 5 (`fig:dfa-m-star-dsa` and `fig:m-star-star`, `main.tex:2012-2067`),
     `canonical_dfa_may_not_derive_minimal_dsa` instantiates the counterexample over $|\Sigma| = 12$
     and proves that every suffix-tracking subset of the 5-state canonical minimal DFA $M^*$ yields
     a derived DSA of total size $\ge 70$, whereas the 3-state suffix-tracking subset
     $\{q_0, q_4, p\}$ of the 6-state equivalent DFA $M^{**}$ achieves total size $\le 66 < 70$.
   - In Definition `def:str-suff-reading-aut` (`main.tex:2172-2174`), quantifying over all
     $u, v \in \operatorname{Out}(q)$ without requiring $u \neq v$ forces every transition label to
     have length 1 (`DSA.isStronglyDeterministicLiteral_iff_length_one`); the intended condition
     with $u \neq v$ is formalized as `DSA.IsStronglyDeterministic`.
4. **Copy-state equivalence in Section 6 (`lem:sdsa-equivalent-states`, `main.tex:2291-2293`;
   Section 6 Theorem, `main.tex:2303-2305`, `arXiv:2505.09353`):**
   Two compiled claims in Section 6 do not hold unconditionally on the paper's definitions and are
   formally negated under standard Lean axioms. The prefix-state half of Lemma
   `lem:sdsa-equivalent-states` holds unconditionally
   (`Papers.arxiv_2505_09353.DSA.minimal_strong_dsa_no_dsa_equiv_pref`), whereas the copy-state
   clause is refuted in `Papers.arxiv_2505_09353.sdsa_trackingDFA_dsa_equiv_copy_counterexample`:
   the 2-state minimal (and literal) sDSA `sigStarADSA` (total size 6) for $L = \Sigma^* a$ over
   $\Sigma = \{a, b\}$ has a reachable copy state `.copy true` whose residual language equals that
   of `.dsa false` (both recognize $\Sigma^* a$). This also blocks the unguarded Section 6 Theorem
   (`Papers.arxiv_2505_09353.not_every_minimal_sdsa_derivable_from_canonical_dfa`): `sigStarADSA`
   cannot be derived from *any* 2-state (canonical minimal) complete DFA $M$ for $\Sigma^* a$ using
   *any* subset $S$ of states, because any such $S$ must contain both the initial state and the
   accepting state, hence $S = Q_M$, so the derived DSA retains `1 --[b]--> 0` (total size 8),
   whereas `sigStarADSA` has total size 6. Assuming no reachable copy state in $M_{\mathcal{A}}$ is
   language-equivalent to a DSA state repairs Steps 1–3 of the Section 6 proof completely
   (`DSA.minimal_strong_dsa_no_prefix_equiv`,
   `Papers.arxiv_2505_09353.minimal_strong_dsa_derivable_from_canonical_dfa_of_no_copy_equiv`, with
   non-vacuity witness `Papers.arxiv_2505_09353.strongDSARepaired_nonvacuity_witness`). Downstream
   results not formalized (depend on the unguarded Section 6 Theorem): none (Section 7,
   `thm:np-complete`, is mathematically independent of Section 6 and is formalized in full).
5. **Exact size threshold in the Section 7 Vertex-Cover reduction (`thm:np-complete`,
   `main.tex:2368, 2498, 2508`, `arXiv:2505.09353`):**
   Because the accepting state $q^{\text{acc}}$ of $M_G$ accepts only the empty word $\{\varepsilon\}$,
   a DSA achieves residual language $\{\varepsilon\}$ at $q^{\text{acc}}$ with **zero** outgoing
   transitions (since any nonempty input produces a nonempty unmatched suffix and rejects). Hence
   the $\theta$ penalty transitions are forced only at $q^{\text{init}}$ and the $|C|$ retained
   vertex states, giving the exact threshold $k = (k' + 1) \cdot 2\theta + (2\theta - 1)$ instead
   of $(k' + 2) \cdot 2\theta + (2\theta - 1)$. In `ComplexityReduction.lean`, arbitrary
   `Cslib.Complexity.VertexCoverInstance` inputs are reduced to connected graphs of $n = |V| + 3$
   vertices by adjoining a universal apex vertex and two leaves (increasing the vertex-cover
   target by 1), ensuring $n \ge 3$ and pairwise inequivalence of all vertex states in $M_{G'}$.

## Module Index

| Module | Role |
| :--- | :--- |
| [Papers/arxiv_2505_09353.lean](Papers/arxiv_2505_09353/) | Umbrella entrypoint re-exporting all 13 modules |
| [Defs.lean](Papers/arxiv_2505_09353/Defs.lean) | Core DSA, move, run, language, size, TrimDFA, DGA, minimality defs |
| [TrackingDFA.lean](Papers/arxiv_2505_09353/TrackingDFA.lean) | Tracking DFA, language equivalence, regularity, non-well-formed counterexample |
| [Comparison.lean](Papers/arxiv_2505_09353/Comparison.lean) | Separation witnesses (`dsa_small`) and DFA/DGA/DSA size bounds |
| [SuffixTracking.lean](Papers/arxiv_2505_09353/SuffixTracking.lean) | Simple words, induced DSA, suffix-compatibility, well-formed & suffix-tracking sets |
| [UselessTransitions.lean](Papers/arxiv_2505_09353/UselessTransitions.lean) | Useless bigger-suffix & self-loop removal, `IsDerivedFrom`, minimal properties |
| [Minimality.lean](Papers/arxiv_2505_09353/Minimality.lean) | Minimal DSA non-uniqueness and derivation from tracking DFA |
| [CanonicalDFACounterexample.lean](Papers/arxiv_2505_09353/CanonicalDFACounterexample.lean) | Canonical minimal DFA failing to derive a minimal DSA |
| [StrongDSA.lean](Papers/arxiv_2505_09353/StrongDSA.lean) | sDSA defs, minimal-state inequivalence, Section 6 counterexamples & disproofs |
| [StrongDSARepaired.lean](Papers/arxiv_2505_09353/StrongDSARepaired.lean) | Sharp repaired Section 6 canonical-DFA theorem + non-vacuity witness |
| [ComplexityNP.lean](Papers/arxiv_2505_09353/ComplexityNP.lean) | `DSAMinimization`, `encDSAMinInstance`, and `NP` membership (`DSAMinimization_mem_NP`) |
| [ComplexityGadget.lean](Papers/arxiv_2505_09353/ComplexityGadget.lean) | Vertex-cover gadget DFA `M_G`, transition API, reverse soundness |
| [ComplexityGadgetForward.lean](Papers/arxiv_2505_09353/ComplexityGadgetForward.lean) | Forward cover-DSA construction and full gadget equivalence |
| [ComplexityReduction.lean](Papers/arxiv_2505_09353/ComplexityReduction.lean) | Karp reduction `vcToDSAMin`, `DSAMinimization_npComplete`, YES/NO witnesses |

## Statement Coverage (`main.tex`)

| Source item (`main.tex` line) | Lean declaration(s) in `Papers.arxiv_2505_09353` | Status |
| :--- | :--- | :--- |
| Def `def:suff-reading-aut` (L636) | `Transition`, `DSA`, `DSA.out`, `DSA.totalSize` | Faithful |
| Def `def:DSA-moves` (L712) | `IsLongestSuffixIn`, `DSA.IsMove` | Faithful |
| Def Run & Language (L735) | `DSA.RunFrom`, `DSA.existsUnique_runFrom`, `DSA.AcceptsFrom`, `DSA.language` | Faithful |
| Def `def:tracking-dfa` (L765) | `DSA.TrackingState`, `DSA.trackingDFA`, `DSA.literalTrackingDFA` | Note 1 (repaired + literal) |
| Def `def:notation` (L843) | `DSA.outPrefixes`, `DSA.outProperPrefixes`, `IsLongestSuffixIn` | Faithful |
| Lem `lem:tracking-dfa-language-equivalent` (L858) | `DSA.trackingDFA_accepts`, `DSA.literalTrackingDFA_accepts_of_wellFormed`, `DSA.literalTrackingDFA_not_language_equiv_general` | Note 1 (repaired + counterexample) |
| Regularity equiv. (Sec. 3) | `DSA.ofCompleteDFA`, `DSA.isRegular_iff_exists_dsa` | Faithful |
| Lem `lem:dsa-small` (L901) | `suffixPatternLang`, `smallDSA`, `dsa_small` | Faithful |
| Thm `thm:comparing-dsa-with-dfa-dga` (L955) | `comparing_dsa_with_dfa_dga_part1`, `comparing_dsa_with_dfa_dga_part2` | Faithful |
| Def `def:simple-words` (L1232) | `IsSimpleWord`, `simpleWords`, `simpleWordsFrom`, `outSimpleWords` | Faithful |
| Lem Simple words disjoint (L1259) | `simpleWords_disjoint` | Faithful |
| Lem `lem:spaths-property` (L1267) | `simpleWords_step_or_prefix` | Faithful |
| Def `def:induced-dsa` (L1291) | `inducedDSA` | Faithful |
| Def `def:suffix-compatibility` (L1304) | `IsSuffixCompatibleTrans`, `AllTransitionsSuffixCompatible` | Faithful |
| Lem `lem:sfx-compatibility-dfa-paths-to-words` (L1356) | `sfxCompatible_dfa_path_longest_suffix`, `sfxCompatible_wellFormed_dfa_path_to_words`, `sfxCompatible_dfa_path_no_proper_prefix_counterexample` | Note 2 (repaired + counterexample) |
| Lem `lem:sfx-compatibility-words-to-paths` (L1400) | `sfxCompatible_words_to_dfa_path` | Faithful |
| Def `def:well-formed-set` (L1454) | `IsWellFormedSet` | Faithful |
| Def `def:suffix-tracking-set` (L1533) | `IsSuffixTrackingSet` | Faithful |
| Thm `thm:suffix-tracking-is-correct` (L1544) | `inducedDSA_language_eq` | Faithful |
| Def `def:useless-transitions` (L1642) | `DSA.IsBiggerSuffixTrans`, `DSA.IsUselessBiggerSuffixTrans`, `DSA.IsUselessSelfLoop` | Faithful |
| Lem `lem:bigger-suffix-transitions-useless` (L1671) | `DSA.removeUselessBiggerSuffix_language_eq` | Faithful |
| Lem `lem:removable-self-loop-useless` (L1719) | `DSA.removeUselessSelfLoop_language_eq` | Faithful |
| Def `def:derived-dsa` (L1783) | `derivedDSA`, `IsDerivedFrom` | Faithful |
| Thm Derived DSA equivalence (L1793) | `derivedDSA_language_eq`, `isDerivedFrom_language_eq` | Faithful |
| Lem `lem:no-canonical` (L1817) | `minimal_dsa_not_unique` | Faithful (Note 3) |
| Def `def:well-formed-dsa` (L1891) | `DSA.IsWellFormed` | Faithful |
| Prop `prop:dsa-derivable-from-tracking-dfa` (L1909) | `wellFormed_noUseless_isDerivedFrom_trackingDFA`, `minimal_isDerivedFrom_trackingDFA` | Faithful |
| Sec. 5 Canonical DFA counterexample (L2012) | `canonical_dfa_may_not_derive_minimal_dsa` | Faithful (Note 3) |
| Def `def:str-suff-reading-aut` (L2172) | `DSA.IsStronglyDeterministic`, `DSA.IsStronglyDeterministicLiteral` | Faithful (Note 3) |
| Lem `lem:minimal-dsa-no-equivalent-states` (L2268) | `DSA.minimal_dsa_no_equivalent_states`, `DSA.minimal_strong_dsa_no_equivalent_states` | Faithful |
| Lem `lem:sdsa-equivalent-states` (L2291) | `DSA.minimal_strong_dsa_no_dsa_equiv_pref`, `sdsa_trackingDFA_dsa_equiv_copy_counterexample` | Prefix half proved; copy-state clause refuted |
| Thm Canonical DFA derives minimal sDSA (L2303) | `not_every_minimal_sdsa_derivable_from_canonical_dfa`, `minimal_strong_dsa_derivable_from_canonical_dfa_of_no_copy_equiv` | Refuted (sharp repair + witness proved) |
| Thm `thm:np-complete` (L2342) | `DSAMinimization`, `DSAMinimization_mem_NP`, `DSAMinimization_npHard`, `DSAMinimization_npComplete` | Faithful (Note 5) |

## Upstream Dependencies Used

- **`Mathlib`**: `DFA`, `Language`, `Language.IsRegular`, `Finset`, `Fintype`, `Polynomial`.
- **`CslibFrontier`**: `Cslib.Complexity.NP`, `Cslib.Complexity.NPHard`,
  `Cslib.Complexity.NPComplete`, `Cslib.Complexity.PolyTimeReducible`,
  `Cslib.Complexity.mem_NP_of_check`, `Cslib.Complexity.Graph`,
  `Cslib.Complexity.VertexCoverInstance`, `Cslib.Complexity.VertexCover`,
  `Cslib.Complexity.VertexCover_npComplete`, and `Turing.MultiTapeTM.ComputableInPolyTime`
  combinators and encodings.
