# Matroids are Equitable (`arXiv:2507.12100`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### Source & Attribution

- **Source Paper**: Hannaneh Akrami, Siyue Liu, Roshan Raj, László A. Végh, *Matroids are Equitable*, `arXiv:2507.12100` (https://arxiv.org/abs/2507.12100), Copyright © 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode; provided without warranties).
- **Adaptation Notice**: This formalization notes is part of an AI-generated Lean 4 adaptation of the source preprint; no endorsement by the original authors is implied.

---

### 1. Left-Associative Set Notation in the Fundamental-Circuit Identity (`prelim-journal.tex:253-258`)

### Paper Statement

In Footnote 2 (`prelim-journal.tex:38`), the paper defines the shorthand notation
`X - x + y := (X \ {x}) ∪ {y}` left-associatively. Later, in the unlabelled fundamental-circuit
lemma (`prelim-journal.tex:253-258`), for a basis `B` of `M = (E, ℐ)` and an element `e ∈ E \ B`,
the fundamental circuit `C(B, e)` is written as

```text
C(B, e) = {f ∈ B + e : B - f + e ∈ ℬ}.
```

### Discrepancy at `f = e`

Because `e ∈ E \ B` belongs to `C(B, e)`, evaluating the literal left-associative expression
`B - f + e = (B \ {f}) ∪ {e}` at `f = e` gives `(B \ {e}) ∪ {e} = B ∪ {e}`, which has cardinality
`|B| + 1` (for finite rank) and is dependent in `M` rather than a basis. By contrast, parenthesizing
addition before deletion (`(B ∪ {e}) \ {f}`) yields `(B ∪ {e}) \ {e} = B ∈ ℬ` at `f = e` and agrees
with `(B \ {f}) ∪ {e}` for every `f ∈ B`.

### Formal Counterexample and Repaired Characterization

Both the literal counterexample and the intended characterization are formalized under standard Lean
axioms in `Papers/arxiv_2507_12100/ErrataCounterexamples.lean`:

- **General failure of literal left-associative parenthesization**:
  `Papers.arxiv_2507_12100.fundCircuit_leftAssoc_fails` proves that for *every* matroid `M`,
  basis `B`, and element `e ∈ M.E \ B`, `insert e (B \ {e})` is not a basis of `M` and
  `{f ∈ insert e B | M.IsBase (insert e (B \ {f}))} ≠ M.fundCircuit e B`.
- **Concrete finite counterexample**:
  `Papers.arxiv_2507_12100.fundCircuit_leftAssoc_counterexample` instantiates this on the uniform
  matroid `U_{1,2}` (`unif 1 2` on `Fin 2`) with `B = {0}` and `e = 1`.
- **Amended characterizations**:
  `Papers.arxiv_2507_12100.fundCircuit_repaired_characterization` proves both equivalent sharp
  identities:
  - `M.fundCircuit e B = {f ∈ insert e B | M.IsBase (insert e B \ {f})}`, and
  - `M.fundCircuit e B = insert e {f ∈ B | M.IsBase (insert e (B \ {f}))}`.

All subsequent exchange-digraph definitions (`D(B)` has arcs `(f, e)` with `f ∈ B` and `e ∈ E \ B`,
where `f ≠ e` automatically) and all main theorems of the paper are unaffected.

## Source & Attribution

- **Title**: *Matroids are Equitable*
- **Author(s)**: Hannaneh Akrami, Siyue Liu, Roshan Raj, László A. Végh
- **Copyright**: Copyright © 2025 Hannaneh Akrami, Siyue Liu, Roshan Raj, László A. Végh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.12100 (`arXiv:2507.12100v2`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

Every theorem, lemma, corollary, claim, observation, conjecture statement, example, and polynomial-time independence-oracle algorithm in *Matroids are Equitable* (`arXiv:2507.12100`) is formalized in Lean 4 with zero `sorry`s and verified exclusively under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or `megatheorem` dependencies:

- **Unconditional results**: All main matroid equitability theorems (`thm:main-equitable`, `thm:exchangable`, `thm:two-equitable`, `cor:two-equitable`, `exm:tight`), their polynomial-time independence-oracle algorithms (`findExchangeableSetAlg`, `equitablePartitionAlg`) with explicit query and step complexity bounds, Schrijver's matching exchange theorem (`thm:matchingExchange` in `PaperLib.Combinatorics.Matroid.ExchangeDigraph`), and all unconditional fair division results (`lem:shift-vals`, `thm:tri-val-ef1`, `cor:EF1-two-agents`, `cor:mms-val`, `lem:reduction`, `thm:MMS`, and the mixed/negative marginal valuation extension) are proved unconditionally under standard Lean axioms.
- **Open conjectures and conditional Appendix A result**: The four open conjectures discussed in Section 1 (`prelim-journal.tex:48-51` bounded multi-set equitability, `\label{conj:white}` White's basis exchange conjecture, `\label{conj:gabow}` Gabow's cyclic basis conjecture, and `\label{conj:almost-fair}` the Aharoni–Berger–Kotlar–Ziv almost-fair representation conjecture) are formalized as explicit `Prop` predicates in `PaperLib.Combinatorics.Matroid.BasisConjectures`. Lemma `\label{lem:GabowImpliesEF1}` (`Appendix.tex:8-10`), which the paper states conditionally on Gabow's conjecture (`\ref{conj:gabow}`), is proved under the explicit hypothesis `(hGabow : M.GabowBasisConjectureOn)` (and `(hGabow : Matroid.GabowBasisConjecture)`).
- **Minor notation repair**: See `## Formalization Notes` for a minor left-associative notation discrepancy in the preliminary fundamental-circuit identity (`prelim-journal.tex:253-258`), together with its formal counterexample and repaired characterization in `ErrataCounterexamples.lean`.

## Module Layout

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2507_12100.lean` | Root umbrella module re-exporting all submodules |
| `Papers/arxiv_2507_12100/ErrataCounterexamples.lean` | Closure facts, `obs:span`, and counterexample/repair for left-associative `B - f + e` in `C(B, e)` |
| `Papers/arxiv_2507_12100/ExchangeableSets.lean` | Pairwise exchange digraph `D(B₁, B₂)`, chordless cycles, `(t, S)`-exchangeable sets, and polynomial-time oracle algorithm |
| `Papers/arxiv_2507_12100/Equitability.lean` | Main `k`-base equitability theorem + oracle algorithm, two-set near-equitability, `K₄` tightness witness, and conjecture specializations |
| `Papers/arxiv_2507_12100/FairDivisionEF1.lean` | Matroid-constrained feasible allocations, shift invariance, identical binary/tri-valued EF1, 2-agent EF1, and Appendix A (`lem:GabowImpliesEF1`) |
| `Papers/arxiv_2507_12100/FairDivisionMMS.lean` | Binary MMS floor formula (`cor:mms-val`), Hall matching reduction (`lem:reduction`), and heterogeneous bi-valued MMS (`thm:MMS`) |
| `PaperLib/Combinatorics/Matroid/ExchangeDigraph.lean` | Reusable basis-exchange digraph `D(B)` and Schrijver's unique-matching basis-exchange theorem (`thm:matchingExchange`) |
| `PaperLib/Combinatorics/Matroid/BasisConjectures.lean` | Reusable predicates for `ℓ`-equitability, bounded multi-set equitability, White's conjecture, Gabow's conjecture, and ABKZ almost-fair representations |
| `PaperLib/Optimization/GameTheory/FairDivision.lean` | Reusable discrete fair division theory (additive/binary/bi-valued/tri-valued valuations, EF1, `α`-MMS/MMS, shift & scale invariance) |

## Paper-to-Lean Correspondence

| Paper Item | Source Location | Lean Declaration(s) |
|:--- |:--- |:--- |
| Theorem `\label{thm:main-equitable}` (Equitability + polynomial-time oracle algorithm) | `prelim-journal.tex:13-19`, `main-journal.tex:181-189` | `Papers.arxiv_2507_12100.exists_equitable_isBasePartition`, `exists_equitable_isBasePartition_fin`, `isEquitable_of_exists_disjoint_isBase`, `equitablePartitionAlg`, `equitablePartitionAlg_spec`, `equitablePartitionAlg_queries_le`, `equitablePartitionAlg_steps_le` |
| Corollary `\label{cor:two-equitable}` (Two-base two-set near-equitability) | `prelim-journal.tex:23-30` | `Papers.arxiv_2507_12100.exists_two_equitable_two_bases` |
| Definition (Exchangeable set & `t`-exchangeable set) | `prelim-journal.tex:36-40` | `Papers.arxiv_2507_12100.IsExchangeableSet`, `Papers.arxiv_2507_12100.IsTExchangeableSet` |
| Theorem `\label{thm:exchangable}` (`(t, S)`-exchangeable set existence + oracle algorithm) | `prelim-journal.tex:42-44`, `main-journal.tex:109-160` | `Papers.arxiv_2507_12100.exists_isTExchangeableSet`, `findExchangeableSetAlg`, `findExchangeableSetAlg_spec`, `findExchangeableSetAlg_queries_le`, `findExchangeableSetAlg_steps_le` |
| Conjecture (Bounded multi-set equitability, plus `ℓ = 1, 2` cases) | `prelim-journal.tex:48-51` | `Matroid.BoundedEquitabilityConjecture`, `Matroid.HasBoundedMultiEquitability`, `Papers.arxiv_2507_12100.hasBoundedMultiEquitability_one`, `hasBoundedMultiEquitability_two` |
| Definition `\label{def:alloc}` (Feasible allocation) | `prelim-journal.tex:67-73` | `Papers.arxiv_2507_12100.IsFeasibleAllocation`, `Papers.arxiv_2507_12100.feasibleAllocations` |
| Definition `\label{def:ef1}` (EF1 allocation) | `prelim-journal.tex:76-78` | `GameTheory.IsEF1On`, `GameTheory.EF1EnviesOn` |
| Corollary of `thm:main-equitable` (Identical binary EF1) | `prelim-journal.tex:88-90` | `Papers.arxiv_2507_12100.exists_feasible_isEF1On_of_identical_binary` |
| Theorem `\label{thm:tri-val-ef1}` (Identical nonnegative tri-valued EF1) | `prelim-journal.tex:95-98`, `main-journal.tex:286-317` | `Papers.arxiv_2507_12100.exists_feasible_isEF1On_of_identical_triValued` |
| Definition (`α`-MMS and MMS) | `prelim-journal.tex:103-108` | `GameTheory.maximinShare`, `GameTheory.IsAlphaMMS`, `GameTheory.IsMMS` |
| Corollary `\label{cor:mms-val}` (Binary MMS floor formula) | `prelim-journal.tex:110-112` | `Papers.arxiv_2507_12100.maximinShare_feasibleAllocations_eq_floor_of_binary`, `maximinShare_feasibleAllocations_profile_eq_floor_of_binary` |
| Theorem `\label{thm:MMS}` & Remark (Heterogeneous bi-valued MMS, arbitrary signs) | `prelim-journal.tex:114-116`, `main-journal.tex:341-350` | `Papers.arxiv_2507_12100.exists_feasible_isMMS_of_isBiValued`, `exists_feasible_isMMS_of_isBinary` |
| Conjecture `\label{conj:white}` (White's conjecture) | `prelim-journal.tex:126-128` | `Matroid.WhiteBasisExchangeConjecture`, `Matroid.WhiteBasisExchangeConjectureOn` |
| Conjecture `\label{conj:gabow}` (Gabow's conjecture) | `prelim-journal.tex:131-133` | `Matroid.GabowBasisConjecture`, `Matroid.GabowBasisConjectureOn` |
| Conjecture `\label{conj:almost-fair}` (ABKZ conjecture, plus self-dual `3`-part case) | `prelim-journal.tex:176-184` | `Matroid.AlmostFairRepConjecture`, `Papers.arxiv_2507_12100.exists_dual_almostFairRep_three_parts` |
| Two-agent cut-and-choose (1 binary + 1 general nonnegative additive) | `prelim-journal.tex:204-206` | `Papers.arxiv_2507_12100.exists_feasible_isEF1On_two_agents_one_binary` |
| Fact `\label{fact:closure}` (Closure axioms) | `prelim-journal.tex:242-249` | `Papers.arxiv_2507_12100.fact_closure` |
| Lemma (Unique fundamental circuit in `B + e`) | `prelim-journal.tex:253-258` | `Papers.arxiv_2507_12100.fundCircuit_repaired_characterization` (and `fundCircuit_leftAssoc_counterexample`; see `## Formalization Notes`) |
| Observation `\label{obs:span}` (Closure of in-neighbors in `D(B)`) | `prelim-journal.tex:264-266` | `Papers.arxiv_2507_12100.mem_closure_inNeighbors`, `Matroid.IsBase.mem_closure_inNeighbors_exchangeDigraph` |
| Theorem `\label{thm:matchingExchange}` (Schrijver's matching exchange theorem) | `prelim-journal.tex:269-274` | `Matroid.IsBase.isBase_symmDiff_of_unique_exchangeMatching`, `Matroid.Indep.indep_of_unique_exchangeMatching` |
| Lemma `\label{lem:minimalCycleExchange}` (Chordless cycle exchangeability) | `main-journal.tex:85-90` | `Papers.arxiv_2507_12100.minimalCycle_isExchangeable` |
| Lemma `\label{lem:CycleImpliesExchangibility}` (Cycle implies exchangeable subset containing `t`) | `main-journal.tex:92-107` | `Papers.arxiv_2507_12100.cycle_exists_isExchangeable`, `minimalCycle_containing_isExchangeable` |
| Claim `\label{claim:1}` & Claim `\label{claim:2}` (Exchange digraph augmentation) | `main-journal.tex:123-134` | `Papers.arxiv_2507_12100.exists_inNeighbor_of_notMem_closure`, `exists_outNeighbor_of_ncard_inter_lt` |
| Theorem `\label{thm:two-equitable}` & Claim `\label{claim1}` (Two-set `k`-base near-equitability) | `main-journal.tex:169-237` | `Papers.arxiv_2507_12100.exists_two_equitable_isBasePartition`, `exists_two_equitable_isBasePartition_fin`, `lexMin_two_equitable_claim` |
| Example `\label{exm:tight}` (`M(K₄)` fails `2`-equitability) | `main-journal.tex:242-245` | `Papers.arxiv_2507_12100.k4_tight_example`, `k4CycleMatroid_isEquitable_and_not_two_equitable` |
| Lemma `\label{lem:shift-vals}` (Shift invariance of EF1 and MMS) | `main-journal.tex:256-283` | `Papers.arxiv_2507_12100.isEF1On_of_shifted_feasibleAllocation`, `isMMS_of_shifted_feasibleAllocation` |
| Corollary `\label{cor:EF1-two-agents}` (Two-agent heterogeneous tri-valued EF1) | `main-journal.tex:321-323` | `Papers.arxiv_2507_12100.exists_feasible_isEF1On_fin2_triValued`, `exists_feasible_isEF1On_two_agents_triValued` |
| Lemma `\label{lem:reduction}` (MMS reduction after removing matched bundles) | `main-journal.tex:325-339` | `Papers.arxiv_2507_12100.maximinShare_restrict_ge_of_binary` |
| Lemma `\label{lem:GabowImpliesEF1}` (Gabow's conjecture implies Lex-max EF1) | `Appendix.tex:8-30` | `Papers.arxiv_2507_12100.IsLexMaxFeasibleAllocation.isEF1On_of_gabowBasisConjectureOn`, `IsLexMaxFeasibleAllocation.isEF1On_of_gabowBasisConjecture` |
