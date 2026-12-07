# Formalization of "Simplifier: A New Tool for Boolean Circuit Simplification" (`arXiv:2503.19103`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 (`v4.36.0`) formalization of the mathematical theory, circuit
representation formats, symmetry reductions, local transformation soundness, and illustrative
examples from *Simplifier: A New Tool for Boolean Circuit Simplification* (`arXiv:2503.19103`).

All definitions, positive theorems, sharp repairs, concrete figure verifications, and
counterexamples are formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2503_19103`, building directly on
`Cslib.Circuits`, `Cslib.Foundations.Data.BitString`, `CslibFrontier.Computability.Circuit`, and
`Mathlib`.

## Source & Attribution

- **Title**: *Simplifier: A New Tool for Boolean Circuit Simplification*
- **Author(s)**: Daniil Averkov, Gregory Emdin, Viktoriia Krivogornitsyna, Alexander S. Kulikov, Fedor Kurmazov, Alexander Smal, Vsevolod Vaskin
- **Copyright**: \Copyright{Daniil Averkov, Gregory Emdin, Viktoriia Krivogornitsyna, Alexander~S. Kulikov, Fedor Kurmazov, Alexander Smal, Vsevolod Vaskin}
- **Source**: https://arxiv.org/abs/2503.19103 (`arXiv:2503.19103v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

The formalization reuses `Cslib.BitString`, `Cslib.BooleanFunction`, `Cslib.Circuits.{Signature,
Interpretation, Wire, Line, Program, Circuit}`, and `CslibFrontier.Computability.Circuit.{Program,
Pebbling}` (`Program.dag`, `Program.wellFounded_dag`, `Program.ncard_dag_adj_le`,
`Program.wire_induction`), and is organized into six modules re-exported by
`Papers/arxiv_2503_19103.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2503_19103/Defs.lean` | `HasPositiveArity`, `AscendingPath`, `generatedSet` ($g(X)$), semantic determination theorems, `IsGenClosed`, `frontier` ($\partial S$), `IsMinimalGeneratorFor`, `IsProperSubcircuitGenerator`, `generatorsOfSize` ($S_k(v)$), `generatorsOfSizeLe` ($S_{\le k}(v)$), `depDegree` ($dd(v, X)$), `maximalByGeneratedSet`, `InducesSubcircuit`, `subcircuitInputs`, `subcircuitOutputs`, `IsKSubcircuit`. |
| `Papers/arxiv_2503_19103/PrincipalSubcircuits.lean` | Lemma 3 (`mem_generatedSet_iff_forall_ascendingPath`), Lemma 4 (`exists_ascendingPath_inter_eq_singleton`), frontier submodularity (`frontier_inter_card_add_frontier_join_card_le`), `1`-dominator theory, and Theorem 1 (`exists_maximal_generator_two`). |
| `Papers/arxiv_2503_19103/PrincipalThree.lean` | Sharp repair of Theorem 2 over $S_{\le 3}(v)$ (`card_maximal_generatorsOfSizeLe_three_le_two`, `exists_two_maximal_generators_le_three`, `exists_le_two_or_two_maximal_generators_three`), linear $2n$ bound corollaries (`card_all_principal_le_three_le`, `card_internal_principal_le_three_le`), and structural decomposition of maximal pairs (`maximal_le_three_pair_structure`). |
| `Papers/arxiv_2503_19103/PrincipalThreeLemma.lean` | Existence of minimal $(3, 3)$-annotated wires (`exists_minimal_depDegree_three_gate`) and sharp repair of Lemma 5 (`parent_depDegrees_of_maximal_le_three`). |
| `Papers/arxiv_2503_19103/Formats.lean` | AIG (`AigOp`, `aigSignature`, `aigInterpretation`, `AigCircuit`) and BENCH (`BenchOp`, `benchSignature`, `benchInterpretation`, `BenchCircuit`) bases, database count $\binom{256}{3} = 2\,763\,520$, permutation and AIG negation symmetries reducing to Knuth normal functions (`IsNormalFun`, `exists_normal_aigCircuit_equiv`), acyclic local subcircuit replacement soundness (`exists_replace_subcircuit`), full adders (`fullAdder7`, `fullAdder5`), and BENCH miter equivalence checking (`miterBenchCircuit`, `miterBenchCircuit_unsat_iff`). |
| `Papers/arxiv_2503_19103/Counterexamples.lean` | Machine-checked disproofs of the literal unguarded statements of Theorem 2 (`not_thm_3_principal_literal`, `not_thm_3_principal_induced`), Lemma 5 (`not_lm_3_principal_lemma_literal`), the prose remark at `main.tex:628` (`exists_properSubcircuitGenerator_not_inducesSubcircuit`), and the non-acyclic induced-subcircuit witness (`exists_inducesSubcircuit_not_acyclic`), plus exact verifications of `fig:principal` and `fig:induced-subcircuits` and unconditional non-degenerate joint-hypothesis witnesses (`figPrincipal_S2_x8`, `figPrincipal_S3_x9_and_lemma5_sym`, `asymmetricLemma5_witness`, `figInduced_G1_and_G2`). |

## Main Results & Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2503_19103`) | Notes |
| :--- | :--- | :--- |
| §1.2, `fig:fa` (`288–336`) | `fullAdderSpec`, `fullAdderSpec_arith`, `fullAdder7`, `fullAdder7_computes`, `fullAdder5`, `fullAdder5_computes` | Both size-7 and size-5 BENCH full adders verified |
| §2, `section:formats` (`402–417`) | `AigCircuit`, `aig_hasPositiveArity`, `aig_fanInAtMost_two`, `BenchCircuit`, `bench_hasPositiveArity`, `bench_fanInAtMost_two` | Both bases satisfy positive arity and fan-in $\le 2$ |
| §3.1, Database & Symmetries (`426–440`) | `card_three_distinct_boolPred3`, `Circuit.computes_permuteInputsOutputs`, `AigCircuit.computes_permuteInputsOutputs`, `AigCircuit.eval_negateInputsOutputs`, `IsNormalFun`, `exists_normal_aigCircuit_equiv` | Exact count $2\,763\,520$ and reduction to normal functions |
| §3.2, Induced Subcircuits & Replacement (`562–607`) | `InducesSubcircuit`, `subcircuitInputs`, `subcircuitOutputs`, `IsKSubcircuit`, `IsAcyclicSubcircuit`, `exists_replace_subcircuit`, `figInduced_G1_and_G2` | Soundness for acyclic induced subcircuits; `fig:induced-subcircuits` verified |
| §3.3, Theorem 1 (`thm:2-principal`, `634–636`) | `exists_maximal_generator_two` | Holds for all positive-arity programs (arbitrary fan-in) |
| §3.3, Theorem 2 (`thm:3-principal`, `641–643`) | `card_maximal_generatorsOfSizeLe_three_le_two`, `exists_two_maximal_generators_le_three`, `exists_le_two_or_two_maximal_generators_three`, `not_thm_3_principal_literal`, `not_thm_3_principal_induced` | Sharp repair over $S_{\le 3}(v)$ + counterexamples to literal $S_3(v)$; see Formalization Notes |
| §3.3, Linear $2n$ Bound (`646`) | `card_all_principal_le_three_le`, `card_internal_principal_le_three_le` | At most $2(n + g)$ across all wires and $2g$ across internal gates |
| §3.3, `fig:principal` (`673–676`) | `figPrincipal_S2_x8`, `figPrincipal_S3_x9_and_lemma5_sym` | Exact verification + non-degenerate witnesses |
| §3.3, Lemma 3 (`lm:all-paths-go-through-X`, `683–685`) | `mem_generatedSet_iff_forall_ascendingPath` | Holds for all positive-arity programs |
| §3.3, Lemma 4 (`lm:paths-for-elements-of-X`, `691–693`) | `exists_ascendingPath_inter_eq_singleton` | Holds for all positive-arity programs |
| §3.3, Minimal $(3, 3)$ Gate (`708`) | `exists_minimal_depDegree_three_gate` | Well-founded induction on `Program.wellFounded_dag` |
| §3.3, Lemma 5 (`lm:3-principal-lemma`, `709–714`) | `parent_depDegrees_of_maximal_le_three`, `not_lm_3_principal_lemma_literal`, `asymmetricLemma5_witness` | Sharp repair for maximal pairs in $S_{\le 3}(v)$ + counterexample to literal $S_3(v)$; see Formalization Notes |
| §4.1, Miter Circuits (`781–782`) | `miterBenchCircuit`, `miterBenchCircuit_size`, `miterBenchCircuit_unsat_iff` | Unsatisfiable iff the two circuits compute the same function |

## Formalization Notes

During formalization of `arXiv:2503.19103`, we identified three subtle boundary conditions in
Section 3 of `main.tex` where the literal wording admits finite
counterexamples, together with sharp repairs that preserve the paper's algorithmic conclusions
(including the linear $2n$ bound on principal subcircuits). Every counterexample and repair is
proved unconditionally under standard Lean axioms.

1. **Theorem 2 (`thm:3-principal`, `main.tex:641–643`, `arXiv:2503.19103`)**:
   - *Boundary phenomenon*: Stated strictly for $S_3(v)$ alone, the two-generator covering property
     fails when $v$ admits a generator $M \in S_1(v) \cup S_2(v)$ whose generated set $g(M)$
     contains $g(Z)$ for all $Z \in S_3(v)$: inside $g(M)$, the family $S_3(v)$ can have three or
     more pairwise-incomparable maximal elements.
   - *Machine-checked counterexamples*:
     - `Papers.arxiv_2503_19103.not_thm_3_principal_literal` (and universal form
       `not_forall_thm_3_principal_literal`) exhibits a 7-gate strictly binary BENCH circuit
       `thm2Counterexample` (`2` inputs, `7` gates) in which every gate has two distinct parents,
       no two gates share an unordered parent pair (`thm2Counterexample_strictlyBinary`), and all
       `9` wires compute pairwise-distinct non-constant Boolean functions
       (`thm2Counterexample_distinctNonConstFuns`), yet $S_3(g_6)$ contains three
       pairwise-incomparable maximal elements $\{x_0, g_2, g_5\}$, $\{x_1, g_0, g_4\}$, and
       $\{g_1, g_2, g_3\}$.
     - `Papers.arxiv_2503_19103.not_thm_3_principal_induced` exhibits a 6-gate BENCH circuit
       `thm2InducedCounterexample` showing that the two-generator property still fails even if
       $S_3(v)$ is restricted to generators $X$ whose generated sets $g(X)$ literally satisfy
       `InducesSubcircuit` (`main.tex:562–571`).
   - *Sharp repair*: Replacing $S_3(v)$ with $S_{\le 3}(v) = S_1(v) \cup S_2(v) \cup S_3(v)$
     completely restores the theorem for all positive-arity programs (even of arbitrary fan-in):
     `card_maximal_generatorsOfSizeLe_three_le_two` proves that $S_{\le 3}(v)$ has at most two
     maximal elements under $g$-inclusion, `exists_two_maximal_generators_le_three` gives the
     two-element covering of $S_{\le 3}(v)$, and `exists_le_two_or_two_maximal_generators_three`
     gives the equivalent exact dichotomy for $S_3(v)$ (either a single $M \in S_{\le 2}(v)$
     dominates all of $S_3(v)$, or two elements of $S_3(v)$ do). This recovers the linear $2n$
     bound (`main.tex:646`) as `card_all_principal_le_three_le` ($\le 2(n + g)$) and
     `card_internal_principal_le_three_le` ($\le 2g$).

2. **Lemma 5 (`lm:3-principal-lemma`, `main.tex:709–714`, `arXiv:2503.19103`)**:
   - *Boundary phenomenon*: When $X, Y$ are assumed merely to be distinct maximal elements of
     $S_3(v)$ (rather than of $S_{\le 3}(v)$), both may still be dominated by a 2-element
     generator, allowing a minimal $(3, 3)$-annotated gate $w \in g(X) \cap g(Y)$ to have parent
     annotations outside $\{(2, 1), (1, 2)\}$, $\{(2, 1), (1, 3)\}$, $\{(1, 2), (3, 1)\}$.
   - *Machine-checked counterexample*: `Papers.arxiv_2503_19103.not_lm_3_principal_lemma_literal`
     exhibits a 5-gate strictly binary BENCH circuit `lemma5Counterexample` in which $S_3(g_4)$ has
     exact two distinct maximal elements $X = \{x_0, g_0, g_1\}$ and $Y = \{x_1, g_0, g_2\}$
     covering all of $S_3(g_4)$ (so the literal conclusion of Theorem 2 holds at $g_4$), and
     $w = g_4$ is a minimal $(3, 3)$-annotated gate in $g(X) \cap g(Y)$, yet its two predecessors
     have annotation set $\{(3, 2), (1, 2)\}$.
   - *Sharp repair*: `Papers.arxiv_2503_19103.parent_depDegrees_of_maximal_le_three` proves the
     exact conclusion of Lemma 5 whenever $X, Y$ are distinct maximal elements of $S_{\le 3}(v)$ in
     any positive-arity fan-in-$\le 2$ program. Unconditional non-degenerate witnesses cover both
     the symmetric case (`figPrincipal_S3_x9_and_lemma5_sym`) and the asymmetric cases
     (`asymmetricLemma5_witness`).

3. **Prose remark on induced subcircuits (`main.tex:628`) and acyclic replacement (`main.tex:603–607`, `arXiv:2503.19103`)**:
   - At `main.tex:628`, the text states informally that every proper subcircuit generator $X$
     induces a subcircuit on $g(X)$ with inputs $X$. When $X$ contains an internal gate $u$ having
     one parent in $g(X)$ and another outside $g(X)$, `g(X)` fails the all-or-none predecessor
     condition of `InducesSubcircuit` (`main.tex:565–567`). This is witnessed by the 2-gate BENCH
     circuit `proseRemarkCounterexample` in
     `Papers.arxiv_2503_19103.exists_properSubcircuitGenerator_not_inducesSubcircuit`.
   - In Section 3.2 (`main.tex:603–607`), an arbitrary induced subcircuit $G$ need not be acyclic
     with respect to external paths: in `nonAcyclicSubcircuitProg`, `G = {x_0, g_0, g_2}` satisfies
     `InducesSubcircuit` with `inputs(G) = {x_0, g_2}`, yet `g_0 → g_1 → g_2` connects an internal
     gate back to an input (`Papers.arxiv_2503_19103.exists_inducesSubcircuit_not_acyclic`), so
     replacing $G$ by an arbitrary equivalent circuit over `inputs(G)` would introduce a cycle.
     Under the explicit condition `IsAcyclicSubcircuit` (no directed path from
     $G \setminus \mathrm{inputs}(G)$ back to $\mathrm{inputs}(G)$), `exists_replace_subcircuit`
     constructs a semantically equivalent straight-line circuit of exact size
     $c.\mathrm{size} - |G \setminus \mathrm{inputs}(G)| + \mathrm{rep}.\mathrm{size}$. Both
     examples $G_1, G_2$ in `fig:induced-subcircuits` satisfy `IsAcyclicSubcircuit`
     (`figInduced_G1_and_G2`).
