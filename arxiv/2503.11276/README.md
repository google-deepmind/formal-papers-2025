# Permutation Equivariant Neural Networks for Symmetric Tensors (`arXiv:2503.11276v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Edward Pearce-Crump, *"Permutation Equivariant Neural Networks for
Symmetric Tensors"* (`arXiv:2503.11276v2`), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms. All declarations live
inside `namespace Papers.arxiv_2503_11276` on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`Sym[ℝ]^k(Fin n → ℝ)`, `Sym (Fin n) k`, `Representation.IntertwiningMap`,
`PiTensorProduct.symmetricSubspace`, `YoungDiagram.ofRowLensFin`, and
`Combinatorics.boundedWeakCompositions`).

## Formalization Notes

The notes below record four statement discrepancies identified while formalizing Edward Pearce-Crump,
*"Permutation Equivariant Neural Networks for Symmetric Tensors"* (`arXiv:2503.11276v2`,
`example_paper.tex`), together with the repaired Lean definitions
and compiling counterexamples.

---

### 1. Duplication Test & Enumeration $p_3(3, 2) = 12$ in Appendix B (`arXiv:2503.11276v2`)

- **Source reference**: `example_paper.tex`, Appendix B, Example (`L2409–2504`), specifically the
  $5 \times 6$ validity matrix (`L2474–2482`), the count $p_3(3, 2) = 13$ (`L2484`), and the
  diagram matrix (`L2495–2503`, diagrams `diagram31ex5` and `diagram31ex7`).
- **Note**: For $k = 3, l = 2, n = 3$ and the integer partition $\lambda = (2, 2, 1)$ of
  $k + l = 3 + 2 = 5$ (which has associated set partition $\{1, 2 \mid 3\}$ with repeated block
  size $2$ in positions $1$ and $2$), the weak composition $\mu = (0, 2, 0)$ of $\min(k, l) = 2$
  has subtuple $(0, 2)$ on the repeated block $\{1, 2\}$. Because $0 < 2$, $(0, 2)$ is not in
  non-increasing partition order, so $(\lambda, \mu) = ((2, 2, 1), (0, 2, 0))$ fails the
  Duplication Test (`L2389–2403`). Indeed, comparing the two columns $(2, 0, 0)$ (`diagram31ex5`:
  $\{[0, 2], [2, 0], [1, 0]\}$) and $(0, 2, 0)$ (`diagram31ex7`: $\{[2, 0], [0, 2], [1, 0]\}$)
  shows that they yield the exact same $(3, 2)$-bipartition $\{[0, 2], [2, 0], [1, 0]\}$, so
  counting both entries gives $13$ instead of the true number of $(3, 2)$-bipartitions with at most
  $3$ blocks, $p_3(3, 2) = 12$.
- **Formalized repair & counterexample**:
  - `PassesDuplicationTest` (`Generation.lean`) requires non-increasing order `mu.1 j ≤ mu.1 i`
    whenever `i ≤ j` and `lam.1 i = lam.1 j`.
  - `validPairEquivBipartition` (`Generation.lean`) establishes an exact bijection between pairs
    satisfying `IsValidPair k l lam mu`
    (`PassesSupportTest lam mu ∧ PassesDuplicationTest lam mu ∧ FitsInside mu lam`) and
    `{π : Bipartition k l // π.parts.card ≤ n}`.
  - `duplicationTest_example_two_two_one_zero_two_zero` (`Generation.lean`) proves that
    `((2, 2, 1), (0, 2, 0))` fails `PassesDuplicationTest` and yields the same leg-turning multiset
    as `((2, 2, 1), (2, 0, 0))`, and `pBounded_three_three_two` (`Generation.lean`) proves
    `pBounded 3 3 2 = 12`.

---

### 2. Automorphism-Group Multiplicity in the Direct Orbit Basis Construction (`arXiv:2503.11276v2`)

- **Source reference**: `example_paper.tex`, Section 4 Blue Box (`L928–950`), `L1002–1011`, and
  Appendix A (`L2002–2036`, Figure `\ref{orbitbasissummaryprocedure}`).
- **Note**: Summing matrix units $E_{I, J}$ over all injective maps
  $v : \{1, \dots, t\} \hookrightarrow \{1, \dots, n\}$ that assign distinct labels to the $t$
  connected components of a bipartition $\pi$ counts each basis matrix unit $E_{I, J}$ with
  multiplicity equal to the size $|\mathrm{Aut}(\pi)|$ of the block-permutation automorphism group
  of $\pi$, yielding $|\mathrm{Aut}(\pi)| \cdot X_\pi$ rather than $X_\pi$ whenever $\pi$ has
  identical blocks (for instance, $\pi_4 = \{[1, 0], [1, 0], [0, 1]\}$ has
  $|\mathrm{Aut}(\pi_4)| = 2$).
- **Formalized repair & counterexample**:
  - `tupleOrbitHom` (`OrbitBasis.lean`) sums over the *set* (range) of propagated index pairs
    `(I, J)` rather than indexing directly by injective tuples `v`, and
    `tupleOrbitHom_eq_orbitBasisHom` (`OrbitBasis.lean`) proves
    `tupleOrbitHom π f hf = orbitBasisHom n k l π`.
  - `rawTupleOrbitHom_eq_card_stabilizer_smul` (`OrbitBasis.lean`) proves that the unquotiented
    tuple sum equals `(Fintype.card {τ : Equiv.Perm (Fin t) // f ∘ τ = f}) • orbitBasisHom n k l π`.
  - `sec4_rawTupleOrbitHom_multiplicity` (`Examples.lean`) exhibits `bp21_4`
    ($\pi_4 = \{[1, 0], [1, 0], [0, 1]\}$ at $n = 3$), where `rawTupleOrbitHom` equals
    `(2 : ℝ) • orbitBasisHom 3 2 1 ⟨bp21_4, _⟩`.

---

### 3. Fiber Double-Counting in Proposition `\ref{diagbasisdirect}` (Orange Box, `arXiv:2503.11276v2`)

- **Source reference**: `example_paper.tex`, Section 5 Orange Box (`L1118–1161`,
  `diagrambasissummaryprocedure`), Proposition `\ref{diagbasisdirect}` (`L1344–1357`), and
  Appendix A (`L1964–1998`).
- **Note**: Assigning arbitrary (possibly equal) labels
  $v : \{1, \dots, t\} \to \{1, \dots, n\}$ to the $t$ spiders of $\pi$ and summing $E_{I, J}$ over
  all $n^t$ label tuples $v$ weights each matrix unit $E_{I, J}$ with $\pi \preceq \pi(I, J)$ by the
  fiber cardinality $|\{v \in [n]^t \mid \mathrm{propagate}(v) = (I, J)\}|$ rather than $1$, so the
  resulting map differs from $D_\pi$ whenever $\pi$ has repeated blocks or admits multiple fusion
  patterns producing the same $(I, J)$.
- **Formalized repair & counterexample**:
  - `tupleDiagramHom` (`DiagramBasis.lean`) sums over the image Finset of `propagateDiagramPair`,
    and `tupleDiagramHom_eq_diagramBasisHom` (`DiagramBasis.lean`) proves
    `tupleDiagramHom π f hf = diagramBasisHom n k l π`.
  - `toMatrix_rawTupleDiagramHom_eq_fiber_card` (`DiagramBasis.lean`) expresses each matrix entry
    of the unquotiented tuple sum `rawTupleDiagramHom` as the exact fiber cardinality.
  - `sec5_rawTupleDiagramHom_double_count` (`Examples.lean`) proves that for
    `bp21_4` ($\pi_4 = \{[1, 0], [1, 0], [0, 1]\}$ at $n = 3$), `rawTupleDiagramHom` has
    `(0, {1, 2})`-entry `2` whereas `diagramBasisHom` has entry `1`.

---

### 4. Spider-Sorting Order in Step 6 of Subprocedure I (`arXiv:2503.11276v2`)

- **Source reference**: `example_paper.tex`, Appendix D, Subprocedure I Step 6 (`L3395`) and
  corresponding steps at `L2990` and `L3210`, compared with Section 7 Definition (`L1592–1594`).
- **Note**: In Section 7 (`L1592–1594`), the spiders of a bipartition diagram are ordered in
  decreasing order of their numbers of output wires (and input wires) so that reading output wire
  labels from top to bottom yields a canonical grouped output. Step 6 of Subprocedure I (`L3395`)
  instead instructs reordering merged spiders *lexicographically by symbolic label*. When two fused
  spiders have different numbers of output wires, swapping the symbolic label names exchanges their
  lexicographical order and produces two distinct output tuples for the same grouped-output orbit.
- **Formalized repair & counterexample**:
  - `sortedSpiders` (`LabelledDiagrams.lean`) orders spiders in decreasing order of output-wire
    multiplicity (`spiderGe`), and `groupedPropagatedOutput` / `subprocedureI`
    (`LabelledDiagrams.lean`, `FullyLabelledDiagrams.lean`) propagate output labels along
    `sortedSpiders`, leading to `mapLabelProcedure_elem_correct` and `mapLabelProcedure_correct`
    (`MapLabelCorrectness.lean`).
  - `rawPropagatedOutput_swap_ne` and `rawStep6_splits_single_orbit` (`LabelledDiagrams.lean`)
    construct an explicit `(1, 8)`-bipartition `bipartitionOneEight`
    ($\{[0, 3], [1, 2], [0, 1], [0, 1], [0, 1]\}$) with grouped output partition $(5, 3)$ where
    lexicographical symbolic sorting yields `[0, 0, 0, 0, 0, 1, 1, 1]` under `(0, 1)` and
    `[0, 0, 0, 1, 1, 1, 1, 1]` under `(1, 0)`, splitting a single grouped-output orbit in two.

## Source & Attribution

- **Title**: *Permutation Equivariant Neural Networks for Symmetric Tensors*
- **Author(s)**: Edward Pearce-Crump
- **Copyright**: Copyright © 2025 Edward Pearce-Crump (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.11276 (`arXiv:2503.11276v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Guide

- [`Papers/arxiv_2503_11276.lean`](Papers/arxiv_2503_11276/): Top-level export module importing all
  thirteen formalization files.
- [`Bipartitions.lean`](Papers/arxiv_2503_11276/Bipartitions.lean): $(k, l)$-bipartitions (`Bipartition k l`), block-count
  enumerations $p_n(k, l)$ and $p(k, l)$, the coarsening partial order (`π ≤ θ`), block fusion
  (`fuseBipartition`), and the $S_n$-orbit quotient bijection `orbitQuotientEquivBipartition`
  (Proposition `\ref{orbitsdiags}`).
- [`SymRep.lean`](Papers/arxiv_2503_11276/SymRep.lean): Symmetric power representations `symPermRep` on
  `Sym[ℝ]^k(Fin n → ℝ)`, the standard basis `symStdBasis`, ascending-tuple stars-and-bars
  equivalence `symEquivAscendingTuple`, symmetric subspace identification `symToTensorRepEquiv`,
  and low-order characterizations for $S^0(\mathbb{R}^n)$ and $S^1(\mathbb{R}^n)$
  (Proposition `\ref{linearsymmchar}`, Appendix A).
- [`OrbitBasis.lean`](Papers/arxiv_2503_11276/OrbitBasis.lean): Orbit-sum basis `orbitBasisHom` ($X_\pi$,
  Proposition `\ref{basisorbits}`, Theorem `\ref{orbitbasisSn}`), dimension formula
  $\dim \Hom_{S_n}(S^k(\mathbb{R}^n), S^l(\mathbb{R}^n)) = p_n(k, l)$, and the repaired injective
  $t$-tuple construction `tupleOrbitHom` (Appendix A) together with the automorphism multiplicity
  identity `rawTupleOrbitHom_eq_card_stabilizer_smul`.
- [`Generation.lean`](Papers/arxiv_2503_11276/Generation.lean): Appendix B bipartition generation via bounded integer
  partitions (`BoundedPartition`), bounded weak compositions (`WeakComposition`), Young-diagram
  containment (`FitsInside`), Support and Duplication Tests (`PassesSupportTest`,
  `PassesDuplicationTest`), the bijection `validPairEquivBipartition`, verified values
  `table_pTotal_values` (Table `\ref{p(k,l)values}`, including $p(5, 5) = 339$), and the corrected
  count `pBounded_three_three_two` ($p_3(3, 2) = 12$).
- [`DiagramBasis.lean`](Papers/arxiv_2503_11276/DiagramBasis.lean): Spherical partition vector space $SP_k^l(n)$,
  surjective map $\Gamma_{k,n}^l$ (`gammaMap`, Definition `\ref{partmatrixmap}`), unitriangular
  basis $\{d_\pi\}$ (`diagramElemSP`, Lemma `\ref{Homdiagbasis}`, Appendix A), surjective map
  $\Theta_{k,n}^l$ (`thetaMap`, `surjective_thetaMap`, Definition `\ref{mapthetakl}`), diagram
  basis `diagramBasisHom` ($D_\pi$, Theorem `\ref{diagbasisSn}`), and the repaired spider-fusion
  construction `tupleDiagramHom` (Appendix A) together with the fiber-multiplicity formula
  `toMatrix_rawTupleDiagramHom_eq_fiber_card`.
- [`Unrolling.lean`](Papers/arxiv_2503_11276/Unrolling.lean): Tensor-power unrolling `unrollHom` into
  $\Hom_{S_n}((\mathbb{R}^n)^{\otimes k}, (\mathbb{R}^n)^{\otimes l})$, injectivity
  (`unrollHom_injective`), characterization of the image as bisymmetric equivariant maps
  (`unrollHomEquiv`), and explicit coordinate formulas (`unrollHom_orbitBasisHom_coord`).
- [`LabelledDiagrams.lean`](Papers/arxiv_2503_11276/LabelledDiagrams.lean): Section 7 & Appendix D output-spider sorting in
  decreasing output-wire order (`sortedSpiders`), output-labelled diagrams
  (`LabelledOutputDiagram`), grouped outputs (`GroupedOutput`), and the counterexample on the
  $(1, 8)$-bipartition `bipartitionOneEight` showing that lexicographical symbolic label sorting
  splits a single `(5, 3)` grouped-output orbit (`rawStep6_splits_single_orbit`).
- [`FullyLabelledDiagrams.lean`](Papers/arxiv_2503_11276/FullyLabelledDiagrams.lean): Section 7 & Appendix D partially
  labelled diagrams (`PartiallyLabelledDiagram`), Subprocedure I (`subprocedureI`,
  `mem_subprocedureI_iff`), fully labelled diagrams (`FullyLabelledDiagram`), and Subprocedure II
  (`subprocedureII`, `subprocedureIIForGrouped`, `mem_subprocedureIIForGrouped_iff`).
- [`MapLabels.lean`](Papers/arxiv_2503_11276/MapLabels.lean): Section 7 & Appendix D grouped map labels (`GroupedMapLabel`),
  free-symmetry group actions (`freeSymmetries`, `freeSym_acts_freely`), Subprocedure IV and
  left-grouped map labels (`subprocedureIV`, `LeftGroupedMapLabel`), output-symmetry group actions
  (`outSymmetries`, `outSym_acts_freely`), Subprocedure V (`subprocedureV`), and the full
  transformation map label procedure (`mapLabelProcedure`, `evalMapLabels`).
- [`MapLabelCorrectness.lean`](Papers/arxiv_2503_11276/MapLabelCorrectness.lean): Main correctness theorems
  `mapLabelProcedure_elem_correct` (for arbitrary $(k, l)$-bipartition $\pi$ against
  `diagramElemHom n k l π`) and `mapLabelProcedure_correct` (for $|\pi| \le n$ against
  `diagramBasisHom n k l π`) proving that `evalMapLabels n k l (mapLabelProcedure n π)` computes
  the exact coordinate action of $D_\pi$ on $(\mathbb{R}^n)^{\otimes k} \to (\mathbb{R}^n)^{\otimes l}$,
  together with $n$-uniformity for $n \ge k + l$ (`mapLabelProcedure_uniform_for_large_n`).
- [`Examples.lean`](Papers/arxiv_2503_11276/Examples.lean): Worked examples across Sections 3–6 and Appendices A & C
  (`bp21_1`–`bp21_4`, `bp11_1`–`bp11_2`, `sec3_stars_and_bars_dims`,
  `sec4_orbit_bipartition_same_orbit`, `sec4_propagateOrbitPair_example`,
  `sec4_orbitexample_matrices`, `sec5_fuseSpiders_example`, `sec5_diagramexample_matrices`,
  `sec5_deepsets_characterization`, `sec6_unrolled_orbitexample`) and compiling counterexamples for
  the Section 4 and Section 5 multiplicity discrepancies.
- [`MapLabelExamples.lean`](Papers/arxiv_2503_11276/MapLabelExamples.lean): Worked closed-form transformation map label
  calculations from Section 7 and Appendix D (`sec7_mainexmaplabels`, `appD_subIII32ex`,
  `appD_procIex23`).
- [`SubprocedureExamples.lean`](Papers/arxiv_2503_11276/SubprocedureExamples.lean): Worked Subprocedure I, II, and V
  calculations from Appendix D (`appD_procIex1`, `appD_procIex16`, `appD_subIII34ex`).

## Paper-to-Lean Correspondence

| Paper Reference (`example_paper.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Sec. 3, Defn. `\ref{equivariance}` (`L567–589`) | `IsPermEquivariant`, `SymEquivHom` (`SymRep.lean`) |
| Sec. 3, Prop. `\ref{linearsymmchar}` & App. A (`L594–602`, `L1892–1917`) | `symScalarEquivHom_quotientEquiv`, `symVectorEquivHom_quotientEquiv` (`SymRep.lean`) |
| Sec. 4, Prop. `\ref{basisorbits}` (`L646–670`) | `orbitSumEquivHomBasis` (`OrbitBasis.lean`) |
| Sec. 4, Defn. (`L816–824`) & Prop. `\ref{orbitsdiags}` (`L977–984`) | `Bipartition`, `orbitBipartition`, `orbitQuotientEquivBipartition` (`Bipartitions.lean`) |
| Sec. 4, Thm. `\ref{orbitbasisSn}` (`L989–1011`) & Cor. (`L1013–1021`) | `orbitBasisHom`, `finrank_symEquivHom`, `symEquivHom_eq_sum_orbitBasis` (`OrbitBasis.lean`) |
| Sec. 4, Blue Box & App. A (`L928–950`, `L2002–2036`) | `tupleOrbitHom`, `tupleOrbitHom_eq_orbitBasisHom`, `rawTupleOrbitHom_eq_card_stabilizer_smul` (`OrbitBasis.lean`) |
| Sec. 5, Defn. (`L1106–1116`) | `Bipartition.instPartialOrder` (`Bipartitions.lean`) |
| Sec. 5, Defn. `\ref{partmatrixmap}` (`L1164–1177`) | `SphericalPartitionSpace`, `gammaMap`, `gammaMap_orbitBasisSP_of_gt`, `surjective_gammaMap` (`DiagramBasis.lean`) |
| Sec. 5, Lemma `\ref{Homdiagbasis}` & App. A (`L1237–1249`, `L1919–1938`) | `diagramElemSP`, `diagramBasisSP`, `isUnit_diagramToOrbitMatrix` (`DiagramBasis.lean`) |
| Sec. 5, Defn. `\ref{mapthetakl}` (`L1252–1283`) | `diagramElemHom`, `thetaMap`, `thetaMap_eq_gammaMap` (`DiagramBasis.lean`) |
| Sec. 5, Thm. `\ref{diagbasisSn}` (`L1286–1325`) & Cor. (`L1327–1334`) | `diagramBasisHom`, `det_diagramToOrbitMatrixBounded`, `surjective_thetaMap`, `symEquivHom_eq_sum_diagramBasis` (`DiagramBasis.lean`) |
| Sec. 5, Prop. `\ref{diagbasisdirect}` & App. A (`L1118–1161`, `L1344–1357`, `L1964–1998`) | `tupleDiagramHom`, `tupleDiagramHom_eq_diagramBasisHom`, `toMatrix_rawTupleDiagramHom_eq_fiber_card` (`DiagramBasis.lean`) |
| Sec. 5 & App. C, Exs. `\ref{orbitexampleapp}`, `\ref{diagramexampleapp}`, `\ref{deepsetsexample}` (`L2550–2868`) | `sec4_orbitexample_matrices`, `sec5_diagramexample_matrices`, `sec5_deepsets_characterization` (`Examples.lean`) |
| Sec. 6, Unrolling (`L1420–1499`) | `unrollHom`, `unrollHom_injective`, `unrollHomEquiv`, `unrollHom_orbitBasisHom_coord`, `sec6_unrolled_orbitexample` (`Unrolling.lean`, `Examples.lean`) |
| Sec. 7 & App. D, Subprocedures I–V & Map Labels (`L1526–1747`, `L3263–4694`) | `subprocedureI`, `subprocedureII`, `subprocedureIV`, `subprocedureV`, `mapLabelProcedure`, `mapLabelProcedure_elem_correct`, `mapLabelProcedure_correct`, `mapLabelProcedure_uniform_for_large_n` (`LabelledDiagrams.lean`–`MapLabelCorrectness.lean`) |
| Sec. 7 & App. D, Worked Examples (`L1608–1685`, `L3021–4600`) | `sec7_mainexmaplabels`, `appD_procIex1`, `appD_procIex16`, `appD_subIII32ex`, `appD_subIII34ex`, `appD_procIex23` (`MapLabelExamples.lean`, `SubprocedureExamples.lean`) |
| App. B, Generation & Table `\ref{p(k,l)values}` (`L2045–2545`) | `IsValidPair`, `validPairEquivBipartition`, `computePTotal_eq_pTotal`, `table_pTotal_values`, `pBounded_three_three_two` (`Generation.lean`) |
