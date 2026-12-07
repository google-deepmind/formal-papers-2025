# On the Smallest Size of Internal Collage Systems (`arxiv-2509.11602`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Smallest Size of Internal Collage Systems* by Soichiro Migita, Kyotaro Uehata, and Tomohiro I (`arXiv:2509.11602`).

Every compiled definition, proposition, example, lemma, and theorem of the source paper (`main.tex`) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2509_11602`, including explicit compiling counterexamples and sharp repairs for two boundary conditions in the Section 4 MAX-SAT formulation (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *On the Smallest Size of Internal Collage Systems*
- **Author(s)**: Soichiro Migita, Kyotaro Uehata, Tomohiro I
- **Copyright**: \Copyright{Soichiro Migita, Kyotaro Uehata and Tomohiro I}
- **Source**: https://arxiv.org/abs/2509.11602 (`arXiv:2509.11602v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream `Cslib` / `CslibFrontier` Reuse

- **Propositional CNF & Satisfiability (`Cslib.Logic.PL.CNF`)**: `Literal`, `Clause`, `CNF`, `CNF.eval`, `CNF.Satisfiable`, and `CNF.vars` are reused directly to formalize Partial MAX-SAT instances and prove Theorem 5.
- **NP-Hardness & Polynomial-Time Reductions (`Cslib.Complexity.VertexCover`, `CslibFrontier.Computability.Complexity.*`)**: `Graph`, `VertexCover`, `VertexCoverInstance`, `VertexCover_npHard`, `NPHard`, `PolyTimeReducible`, and the multi-tape Turing machine `ComputableInPolyTime` combinator library are reused directly to prove Theorem 1 unconditionally.

## Formalized Results (1:1 Correspondence with `main.tex`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2509_11602` | Module |
| :--- | :--- | :--- |
| Collage systems, acyclicity, expansion, `c(T)`, `ĉ(T)`, `b(T)` (§2.1–2.2, `174–204`) | `CollageRule`, `CollageSystem`, `CollageSystem.expand`, `CollageSystem.IsInternal`, `smallestCollageSize`, `smallestICSSize`, `BidirectionalScheme`, `smallestBidirectionalSize` | `Defs.lean` |
| Binary parse tree & grammar tree (§2.2, `189–227`) | `ParseTree`, `CollageSystem.binaryParseTree`, `CollageSystem.grammarTree`, `CollageSystem.icsFactorization`, `CollageSystem.isInternal_iff_mem_binaryParseTree` | `GrammarTree.lean` |
| **Proposition 1** (`prop:ics`, `228–234`) | `CollageSystem.prop_ics`, `CollageSystem.prop_ics_internal_nodes`, `CollageSystem.prop_ics_leaves` | `GrammarTree.lean` |
| **Example 1** & Fig. `fig:grammar_tree` (`236–245`, `380–382`) | `exampleICS`, `exampleICS_derives`, `exampleICS_isInternal`, `exampleICS_icsFactorization` | `GrammarTree.lean` |
| **Theorem 2** (`theo:cs2ics`, `295–365`) | `convertToICS`, `theo_cs2ics` (size `≤ 9m - 4m_tr ≤ 9m`, time `≤ 148 m²`), `nonInternalSample_witness` | `CS2ICSState.lean`–`CS2ICS.lean` |
| **Theorem 3** (`theo:ics_size`, `369–371`) | `smallestCollageSize_le_smallestICSSize`, `smallestICSSize_le_nine_mul`, `theo_ics_size` (`c(T) ≤ ĉ(T) ≤ 9c(T)` and `ĉ(T) = Θ(c(T))`) | `CS2ICS.lean` |
| **Lemma 4** (`lemma:ics_factorization_and_reference_structure`, `385–443`) | `FactorRef`, `ValidReferenceStructure`, `lemma_ics_factorization_and_reference_structure`, `smallestICSSize_eq_min_factorization_cost` | `FactorizationForward.lean`–`Factorization.lean` |
| Bidirectional bound `b(T) ≤ ĉ(T) ≤ 9c(T)` (`78`, `132`, `657`) | `bidirectionalScheme_of_validRefStructure`, `smallestBidirectionalSize_le_smallestICSSize`, `smallestBidirectionalSize_le_nine_mul` | `Factorization.lean` |
| **Theorem 5** (`616–652`, sharp repaired §4 MAX-SAT) | `PartialMaxSAT`, `ICSVar`, `icsMaxSAT`, `icsMaxSAT_totalSize_le` (`≤ 100 n⁴`), `icsMaxSAT_of_validRefStructure`, `validRefStructure_of_icsMaxSAT`, `theo_maxsat` | `MaxSATDefs.lean`, `MaxSATComplete.lean`, `MaxSAT.lean` |
| Section 4 literal-constraint witnesses (`551–558`, `581–612`) | `literalICSMaxSAT`, `literalMaxSAT_counterexample_endBoundary`, `literalMaxSAT_counterexample_depthBound` | `MaxSATCounterexamples.lean` |
| **Theorem 1** (`136–138`, NP-hardness of `ĉ(T)`) | `SmallestICSDecision`, `gadgetString`, `gadget_refStructure_lower`, `poljakGadgets`, `poljak_upper_of_vertexCover`, `vertexCoverToSmallestICS`, `vertexCoverToSmallestICS_mem_iff`, `computableInPolyTime_vertexCoverToSmallestICS`, `theo_ics_np_hard` | `NPHardnessLower.lean`–`NPHardness.lean` |

## Module Structure

- `Papers/arxiv_2509_11602.lean` — Root re-export module for all 20 submodules.
- `Defs.lean` — Core definitions of collage systems, expansion, internal reachability, `c(T)`, `ĉ(T)`, and bidirectional schemes `b(T)`.
- `GrammarTree.lean` — Binary parse trees, grammar trees, Proposition 1, and Example 1 (`T = "babbbabbaab"`).
- `CS2ICSState.lean`, `CS2ICSSteps.lean`, `CS2ICSCase3.lean`, `CS2ICSCase2.lean`, `CS2ICSLoops.lean`, `CS2ICS.lean` — Explicit `O(m²)`-time conversion algorithm (`Case 0`–`Case 3`), invariants, compaction, Theorem 2, Theorem 3, and a non-internal witness.
- `FactorizationForward.lean`, `FactorizationTree.lean`, `FactorizationBackward.lean`, `Factorization.lean` — Forward and backward directions of Lemma 4, laminar tree reconstruction, exact cost minimization identity, and the bidirectional scheme bound `b(T) ≤ ĉ(T) ≤ 9c(T)`.
- `MaxSATDefs.lean`, `MaxSATCounterexamples.lean`, `MaxSATComplete.lean`, `MaxSAT.lean` — Section 4 Partial MAX-SAT encoding (with Sinz sequential counters), two independent counterexamples to the literal equations, `O(n⁴)` size bound, completeness, soundness, and Theorem 5.
- `NPHardnessLower.lean`, `NPHardnessPoljak.lean`, `NPHardnessUpper.lean`, `NPHardness.lean` — Separated length-3 digram-gadget lower bound, Poljak 2-subdivision equivalence, truncation-free upper bound, polynomial-time computability, and Theorem 1.

## Formalization Notes

1. **Missing end-boundary constraint in Section 4, Equation (7) (`main.tex:551-558`, `arXiv:2509.11602`)**:
   In `main.tex:551-558`, Eq. (`eqn:litq_litp`) asserts only `q_{i',ℓ'} → p_{i'}` and omits the matching right-endpoint implication `q_{i',ℓ'} → p_{i'+ℓ'}`. Without `q_{i',ℓ'} → p_{i'+ℓ'}`, an interval `[i'..i'+ℓ')` marked in `I` can end strictly inside a multi-character factor, violating condition (i) of Lemma 4.
   - **Witness (standard Lean axioms)**: `Papers.arxiv_2509_11602.literalMaxSAT_counterexample_endBoundary` proves on `T₁ = "aaabaa"` (`smallestICSSize_aaabaa : ĉ("aaabaa") = 6`) that the literal constraints — even when strengthened with the depth upper bound `¬depth_{i,1,n}` — admit a satisfying assignment with soft cost `4`, giving `opt + σ(T₁) - 1 ≤ 5 < 6 = ĉ(T₁)`.
   - **Sharp repair**: `icsMaxSAT` includes `q_{i',ℓ'} → p_{i'+ℓ'}` alongside `q_{i',ℓ'} → p_{i'}` in `clausesEq7`, keeping size `O(n⁴)` and restoring exact equivalence in `theo_maxsat`.

2. **Missing depth upper-bound constraint in Section 4, Equations (10)–(14) (`main.tex:581-612`, `arXiv:2509.11602`)**:
   In `main.tex:581-612`, Eqs. (`eqn:litdepth_0`)–(`eqn:litdepth_dref`) enforce `depth_{i,1,0} = 1`, downward monotonicity `depth_{i,1,d} → depth_{i,1,d-1}`, within-factor equality, substring maximum, and `dref_{i',ℓ',i} → (¬depth_{i,1,d} → ¬depth_{i',ℓ',d-1})` for `d ∈ [1..n]`, without constraining `depth_{i,1,n} = 0`. Setting every `depth` variable to `true` trivially satisfies all five clause families even on a cyclic reference graph (which is reachable via Type-C rightward references).
   - **Witness (standard Lean axioms)**: `Papers.arxiv_2509_11602.literalMaxSAT_counterexample_depthBound` proves on `T₂ = "abcabc"` (`smallestICSSize_abcabc : ĉ("abcabc") = 6`) that the literal constraints — even when strengthened with `q_{i',ℓ'} → p_{i'+ℓ'}` — admit a satisfying assignment with a 2-cycle between `"abc"` factors and soft cost `3`, giving `opt + σ(T₂) - 1 ≤ 5 < 6 = ĉ(T₂)`.
   - **Sharp repair**: `icsMaxSAT` adds the unit clauses `¬depth_{i,1,n}` (`0 ≤ i < n`) in `clausesEq10`, ruling out all-`true` depth assignments and ensuring strict finite well-founded depths in `theo_maxsat`.

3. **Minor index-domain clarifications in Section 4 (`main.tex:467`, `469`, `532-536`, `arXiv:2509.11602`)**:
   - In `main.tex:467`, `i' ∈ [i - ℓ + 1 .. i - 1]` is clamped to `1 ≤ i'` (0-indexed `0 ≤ i'`) when `i < ℓ`.
   - In `main.tex:469`, `i, i' ∈ [1 .. n - 2]` (0-indexed `i, i' < n - 2`) would exclude a length-2 Type-C factor (or target) ending at position `n`; `isValidRefC` allows the full valid domain `i + ℓ ≤ n` and `i' + ℓ' ≤ n` (while `literalICSMaxSAT` uses `isLiteralRefC` matching the literal bound).
   - In `main.tex:532-536`, the `ref^A_{i',i,ℓ'}` disjunct in Eq. (5) is included only when `(i', i, ℓ')` is a valid Type-A subscript (`isValidRefA T i' i ℓ'`).

4. **Theorem 1 reduction (`main.tex:134-138`, `arXiv:2509.11602`)**:
   The paper cites Kawamoto et al. (DCC 2024) and notes that the same reduction applies to `ĉ(T)` because optimal solutions on the reduced instances use no truncation rules. To prove Theorem 1 unconditionally under standard Lean axioms without external axioms, `NPHardnessLower.lean`–`NPHardness.lean` formalize a complete polynomial-time many-one reduction from `Cslib.Complexity.VertexCover` via Poljak 2-subdivision separated length-3 digram gadgets, explicitly constructing truncation-free (`numTypeC = 0`) optimal reference structures in the upper bound.
