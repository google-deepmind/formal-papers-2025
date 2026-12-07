# Formalization of "On the Golden Ratio and Stable Self-Application" (`arXiv:2510.08934v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records statement-level clarifications identified while formalizing Milan Rosko, *On the Golden Ratio and Stable Self-Application* (`arXiv:2510.08934v3`, `content.tex`).

### 1. Trailing Zeros in Nonadjacent Fibonacci Binary Words

- **Location**: Section 2.4 (`content.tex:166–175`).
- **Source statement**:
  The paper defines finite binary words $\epsilon = (\epsilon_1, \dots, \epsilon_k)$ with evaluation $\langle \epsilon \rangle_F = \sum_{i=1}^k \epsilon_i F_i$ (empty word representing $0$), defines nonadjacency by $\epsilon_i \epsilon_{i+1} = 0$ for all $i < k$, and states: *"By Zeckendorf representation, every $n \in \mathbb{N}$ has a unique nonadjacent Fibonacci word representing it."*
- **Note**:
  Without an additional canonicality restriction forbidding trailing zero digits ($\epsilon_k = 0$ when $k > 0$), nonadjacent binary words representing a given $n \in \mathbb{N}$ are not unique: appending trailing `0` bits preserves nonadjacency and leaves $\langle \epsilon \rangle_F$ unchanged.
- **Verified counterexamples and disproof**:
  In [`Papers/arxiv_2510_08934/FibonacciNormalForm.lean`](Papers/arxiv_2510_08934/FibonacciNormalForm.lean), the theorem `Papers.arxiv_2510_08934.nonadjacent_trailing_zero_nonunique_witness` verifies:
  1. `[false] ≠ []`, both `IsNonadjacentFibWord [false]` and `IsNonadjacentFibWord []` hold, and `fibWordVal [false] = 0 = fibWordVal []`;
  2. `[true, false] ≠ [true]`, both `IsNonadjacentFibWord [true, false]` and `IsNonadjacentFibWord [true]` hold, and `fibWordVal [true, false] = 1 = fibWordVal [true]`.
  From this, `Papers.arxiv_2510_08934.not_unique_nonadjacentFibWord` proves `¬ ∀ n : ℕ, ∃! w : List Bool, IsNonadjacentFibWord w ∧ fibWordVal w = n` (and `Papers.arxiv_2510_08934.not_unique_nonadjacentFibWord_forall` proves `∀ n : ℕ, ¬ ∃! w : List Bool, IsNonadjacentFibWord w ∧ fibWordVal w = n`) under standard Lean axioms.
- **Resolution in formalization**:
  We define `IsCanonicalFibWord w` (`w = [] ∨ w.getLast? = some true`) and `IsZeckendorfWord w` (`IsNonadjacentFibWord w ∧ IsCanonicalFibWord w`), matching Zeckendorf's canonical representation (Zeckendorf 1972) with no trailing zero digits. Under `IsZeckendorfWord`, `unique_zeckendorfWord` and `zeckendorfWordEquiv` establish unique existence and the exact bijection `ℕ ≃ {w : List Bool // IsZeckendorfWord w}`, and both the canonical relation (`primrecRel_isZeckendorfRepOf`) and the unnormalized nonadjacent relation (`primrecRel_isNonadjacentRepOf`) are proved primitive recursive.

## Source & Attribution

- **Title**: *On the Golden Ratio and Stable Self-Application*
- **Author(s)**: Milan Rosko
- **Copyright**: Copyright © 2026 Milan Rosko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.08934 (`arXiv:2510.08934v3`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- **Formalized version**: `arXiv:2510.08934v3` (`content.tex`).
- **Axioms**: Every result in `Papers/arxiv_2510_08934/` and the companion reusable primitive-recursiveness library `PaperLib/Computability/Primrec/Zeckendorf.lean` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.
- **Namespace isolation**: All paper-specific declarations live inside `namespace Papers.arxiv_2510_08934`.
- **Formalization notes**: Section 2.4 (`content.tex:166–175`) states uniqueness of nonadjacent Fibonacci binary words without excluding trailing zero digits; `## Formalization Notes` documents the disproof (`not_unique_nonadjacentFibWord`, `not_unique_nonadjacentFibWord_forall`), concrete counterexamples (`nonadjacent_trailing_zero_nonunique_witness`), and the canonical no-trailing-zero condition (`IsCanonicalFibWord`) restoring uniqueness (`unique_zeckendorfWord`, `zeckendorfWordEquiv`).

## Module Architecture

| Module | Mathematical Content |
|:--- |:--- |
| [`Resonance.lean`](Papers/arxiv_2510_08934/Resonance.lean) | Proportional scaling, golden resonance uniqueness, reciprocal update `R(x) = 1 + 1/x`, all-ones continued fraction `[1; 1, 1, ...]`, Hurwitz extremality, and Figures 1–2 Fibonacci alignments |
| [`CarrylessPairing.lean`](Papers/arxiv_2510_08934/CarrylessPairing.lean) | Carryless bit-interleaving pairing `π_CL`, even/odd projections, `ℕ × ℕ ≃ ℕ` bijection, syntactic `Pair(c, a, b)` predicate, and `Primrec` proofs |
| [`FibonacciNormalForm.lean`](Papers/arxiv_2510_08934/FibonacciNormalForm.lean) | Shifted Fibonacci words, evaluation `⟨ε⟩_F`, nonadjacency, canonical Zeckendorf word uniqueness & bijection, `Primrec` normalization (`Arithmetical suitability`), and trailing-zero disproof & counterexamples |
| [`ProofChecker.lean`](Papers/arxiv_2510_08934/ProofChecker.lean) | Carryless Gödel coding over `PropForm ℕ`, line codes, `{K, S}` axiom-head checks, Modus Ponens alignment, bounded witness `W(φ, D)`, and `Primrec`/`PrimrecPred`/`PrimrecRel` proofs |
| [`VerificationScope.lean`](Papers/arxiv_2510_08934/VerificationScope.lean) | Local soundness (`line_local_soundness`, `local_soundness`, `code_local_soundness`), `HilbertDeriv` / Boolean tautology soundness, `SKK` identity witness, 3-valued Heyting separation (Peirce's law & DNE), and the Gödel/Löb arithmetic reflection boundary |

Upstream primitive-recursiveness lemmas for Fibonacci, Lucas, and Zeckendorf operations are provided in [`PaperLib/Computability/Primrec/Zeckendorf.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Computability/Primrec/Zeckendorf.lean).

## Source Correspondence

| Source Location (`content.tex`) | Mathematical Statement / Concept | Lean Declaration(s) |
|:--- |:--- |:--- |
| Figure 1 (`content.tex:24–29`), Figure 2 (`content.tex:263–272`) | Fibonacci partition & alignment checks | `fibonacci_alignment_add`, `fibonacci_alignment_sub`, `fibonacci_alignment_concrete_witnesses` |
| Section 2.1, Def. `Proportional resonance` (`content.tex:47–76`) | Proportional scaling, step `→_ρ`, resonance | `scalingMap`, `ProportionalStep`, `proportionalStep_iff_div_eq`, `proportionalStep_detachment`, `IsProportionalResonance` |
| Section 2.1, Prop. `Golden resonance` (`content.tex:78–87`) | Golden resonance (`ρ = Φ = (1 + √5)/2`) | `golden_resonance`, `golden_resonance_of_pos_magnitudes`, `isProportionalResonance_goldenRatio`, `exists_golden_resonance_witness` |
| Section 2.1, Rem. (`content.tex:116–122`) | Reciprocal update `R(x) = 1 + 1/x` & Fibonacci limit | `reciprocalUpdate`, `reciprocalUpdate_eq_self_iff`, `reciprocalUpdate_iterate_fib`, `tendsto_reciprocalUpdate_iterate` |
| Section 2.2, Rem. (`content.tex:130–136`) | Pure periodic `[1; 1, 1, ...]` & Hurwitz extremality | `goldenRatio_continuedFraction_purely_periodic`, `goldenRatio_cfPartQuot_eq_one`, `hurwitz_irrational_approx`, `goldenRatio_markovConstant`, `markovConstant_le_goldenRatio`, `goldenRatio_hurwitz_extremal` |
| Section 2.3, Def. `Carryless pairing` (`content.tex:140–154`) | Carryless pairing `π_CL`, injectivity, projections | `carrylessPair`, `evenBits`, `oddBits`, `carrylessPair_eq_sum_of_lt_two_pow`, `carrylessPair_injective`, `carrylessEquiv`, `primrec₂_carrylessPair`, `primrec_evenBits`, `primrec_oddBits` |
| Section 2.4 (`content.tex:160–175`) | Shifted Fibonacci, word value `⟨ε⟩_F`, nonadjacency, canonical uniqueness | `shiftedFib`, `fibWordVal`, `IsNonadjacentFibWord`, `IsCanonicalFibWord`, `IsZeckendorfWord`, `unique_zeckendorfWord`, `zeckendorfWordEquiv`, `nonadjacent_trailing_zero_nonunique_witness`, `not_unique_nonadjacentFibWord`, `not_unique_nonadjacentFibWord_forall` |
| Section 2.4, Prop. `Arithmetical suitability` (`content.tex:176–178`) | `Primrec` normalization & representation relations | `fibNormalize`, `fibWordNormalize`, `primrec_fibNormalize`, `primrec_fibWordNormalize`, `primrecRel_isZeckendorfRepOf`, `primrecRel_isNonadjacentRepOf` |
| Section 2.5, Def. `Pair predicate` (`content.tex:190–200`) | Syntactic predicate `Pair(c, a, b)` & `Primrec` | `CarrylessPairPred`, `carrylessPairPred_iff_eq`, `primrec_carrylessPairPred` |
| Section 3.1, Def. `Line code` (`content.tex:212–218`) | Proof line code `ℓ = π_CL(t, φ)` | `axiomTag`, `mpTag`, `encodeLineCode`, `lineTag`, `lineFormula` |
| Section 3.2, Def. `Axiom schema pattern` (`content.tex:232–239`) | Implicational `{K, S}` axiom-head recognition | `IsImplicational`, `encodePropForm`, `decodePropForm?`, `kSchema`, `sSchema`, `substSchema`, `isKHeadCode`, `isSHeadCode`, `isAxiomHeadCode` |
| Section 3.3, Def. `MP alignment` (`content.tex:251–257`) | Modus Ponens alignment | `IsMPAligned`, `IsAcceptedLine` |
| Section 3.4, Def. `Bounded witness` (`content.tex:276–282`) | Bounded witness `W(φ, D)` | `IsBoundedWitness` |
| Section 4.1, Prop. (`content.tex:298–300`) | Primitive recursiveness of syntactic checkers | `primrecPred_isImplFormCode`, `primrec_parseImpCode`, `primrecPred_isKHeadCode`, `primrecPred_isSHeadCode`, `primrecPred_isAxiomHeadCode`, `primrecRel_isMPAligned`, `primrecRel_isAcceptedLine`, `primrecRel_isBoundedWitness` |
| Section 4.2, Prop. `Local soundness` (`content.tex:312–314`) | Local soundness & Hilbert/Boolean instantiation | `line_local_soundness`, `local_soundness_all_lines`, `local_soundness`, `code_local_soundness`, `hilbertDeriv_of_isBoundedWitness`, `isTautology_of_isBoundedWitness`, `isBoundedWitness_identityDerivCode` |
| Section 3.2 (`content.tex:230`), Section 4.3 (`content.tex:326–328`) | Implicational incompleteness & no internal reflection | `heytingImp`, `heytingEval`, `not_isBoundedWitness_peirce_and_dne`, `arithmetic_reflection_boundary`, `not_models_peano_reflection_bot` |
