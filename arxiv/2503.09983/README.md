# On Tropical Knapsack-Type Problems (`arXiv:2503.09983`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of I. M. Buchinskiy, M. V. Kotov, and A. V. Treier, *On tropical
knapsack-type problems* (`arXiv:2503.09983`, DOI `10.1142/S021819672650027X`).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *On tropical knapsack-type problems*
- **Author(s)**: I. M. Buchinskiy, M. V. Kotov, A. V. Treier
- **Copyright**: Copyright © 2026 I. M. Buchinskiy, M. V. Kotov, A. V. Treier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.09983 (`arXiv:2503.09983v2`); DOI: https://doi.org/10.1142/S021819672650027X; Published (math.CO, DOI 10.1142/S021819672650027X)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, problem formulations, algorithms, remarks, lemmas (Lemmas 1–15), and main
theorems (Theorems 1–3) across Sections 1–6 of `arXiv:2503.09983` are formalized inside
`namespace Papers.arxiv_2503_09983` and verified under **standard Lean axioms** (`propext`,
`Classical.choice`, and `Quot.sound`), with no external megatheorems and no conditional conjecture
hypotheses. Questions 1–4 in Section 6 are open research questions posed by the authors for future
investigation; the extended integer tropical matrix structures $\mathcal{R}_{\max,+}^k$ and
$\mathcal{Q}_{\max,+}^k$ and the shifted knapsack decision language
$\mathbf{SKP}(\mathcal{R}_{\max,+}^k)$ introduced in Section 6 are formalized in
`ShiftedKnapsack.lean`.

Complexity statements are formulated on canonical Turing-machine complexity classes from
`PaperLib.Computability.Complexity` (`Computability.InP`, `Computability.InNP`,
`Computability.IsNPHard`, `Computability.IsNPComplete`, `Computability.PolyTimeManyOneReducible`,
and `Computability.ComputableInPolyTime`) over lossless binary and unary encodings of tropical
matrix instances (`encodeBinMaxPlusInst`, `encodeBinMaxTimesInst`, `encodeUnaryMaxPlusInst`,
`encodeUnaryMaxTimesInst`).

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `Defs.lean` | Tropical matrix semigroups $\mathcal{M}_{\max,+}^k$ (`MaxPlusMat k := Matrix (Fin k) (Fin k) ℕ`) and $\mathcal{M}_{\max,\times}^k$ (`MaxTimesMat k := Matrix (Fin k) (Fin k) ℕ+`), tropical addition/multiplication/powers, absence of identity matrices for $k \ge 2$, and Remarks 1–2 on tropical matrix power bounds (Section 2, Section 3). |
| `Languages.lean` | Instance carrier `TropInst`, nonempty subproduct evaluator `evalSubprod`, semigroup/group knapsack and subset-sum languages (`sspMaxPlus`, `kpMaxPlus`, `sspMaxTimes`, `kpMaxTimes`), Section 1 optimization and tropical discrete logarithm problems, and Lemma 1 (`mem_linSolMaxPlus_iff_principal`, `mem_linSolMaxTimes_iff_principal`) on principal solutions of $A \otimes X = B$ (Sections 1–2). |
| `Encodings.lean` | Binary/unary integer, matrix, and instance size functions (`size2Nat`, `size1Nat`, `size2InstMaxPlus`, `size2InstMaxTimes`, `size1InstMaxPlus`, `size1InstMaxTimes`), lossless encodings, `HasPseudoPolyTimeAlg`, `IsWeaklyNPComplete`, `Stratification`, `size2StratificationMaxTimes`, `HasAsymptoticDensity`, `IsGenericSet`, `IsNegligibleSet`, `IsPolyTimeGenericAlg`, and `IsDecidableGenericallyInPolyTime` (Section 2). |
| `BinaryStream.lean` | Stream parsers and multi-tape `FinTM2` binary arithmetic primitives supporting binary polynomial-time complexity proofs. |
| `BinaryPolyTime.lean` | Polynomial-time binary arithmetic, comparisons, $n$-th prime generation (`computableInPolyTime_nthPrime_bin`), and binary-to-unary runtime transfer. |
| `ScalarNP.lean` | Polynomial-time verifiers and $\mathrm{NP}$ membership for classical and nonempty-semigroup scalar subset-sum and knapsack languages. |
| `ScalarNPReductions.lean` | Polynomial-time Karp reductions from positive partition (`posPartitionLanguage`) to scalar subset-sum and knapsack languages. |
| `ScalarMulNP.lean` | Lemma 9 (`pnatMulKP_isNPComplete`, `pnatMulSemigroupKP_isNPComplete`, and multiplicative subset-sum $\mathrm{NP}$-completeness) via prime-power reduction from canonical exact 3-cover (`canonicalExactThreeCoverLanguage`, Section 3). |
| `TropicalInNP.lean` | Constant-matrix semigroup homomorphisms (`constMaxPlusMat`, `constMaxTimesMat`) and polynomial-time Karp reductions from scalar problems to tropical matrix problems (Section 3, Lemmas 6–8 & 10). |
| `TropicalNP.lean` | Binary certificate bounds (using Remarks 1–2) and stream parsing infrastructure for tropical matrix $\mathrm{NP}$ verifiers (Section 3, Lemmas 2–5). |
| `TropicalNP2.lean` | Clamped tropical matrix multiplication (`clampedMatMulBits`) and repeated-squaring power evaluation in polynomial time (Section 3, Lemmas 2–5). |
| `TropicalNPBase.lean` | Polynomial-time matrix entry extraction and target maximum-entry computation on encoded tropical instances (Section 3, Lemmas 2–5). |
| `TropicalNP3.lean` | Lemmas 2–5: unconditional $\mathrm{NP}$ membership (`sspMaxPlus_inNP`, `sspMaxTimes_inNP`, `kpMaxPlus_inNP`, `kpMaxTimes_inNP`) for all four tropical matrix problems (Section 3). |
| `TropicalDP.lean` | Recursive specifications (`solveSSPMaxPlus`, `solveSSPMaxTimes`, `solveKPMaxPlus`, `solveKPMaxTimes`) and bottom-up memoized dynamic-programming equivalence (`dpEvalKP`, `dpEval_eq_solve`) for Algorithms 1 and 2 (Section 4). |
| `PseudoPolynomial.lean` | Lemmas 11–12: polynomial-time execution of Algorithms 1 and 2 in unary size (`sspMaxPlus_hasPseudoPolyTimeAlg`, `sspMaxTimes_hasPseudoPolyTimeAlg`, `kpMaxPlus_hasPseudoPolyTimeAlg`, `kpMaxTimes_hasPseudoPolyTimeAlg`, Section 4). |
| `NPCompleteness.lean` | Lemmas 6–8 & 10 (`*_isNPHard`), Theorem 1 (`sspMaxPlus_isNPComplete`, `sspMaxTimes_isNPComplete`, `kpMaxPlus_isNPComplete`, `kpMaxTimes_isNPComplete`), Theorem 2 (`*_isWeaklyNPComplete`), slack witness `lemma9SlackInst`, and non-commuting $2 \times 2$ separation witnesses (Sections 3–4). |
| `GenericDensity.lean` | Stars-and-bars stratum count `ncard_matSize2Set`, Lemma 13 (`size2MatMaxTimes_add_le_mulMaxTimes`), Lemma 14 (`ncard_highFactorMatSet_le`), Lemma 15 (`ncard_highFactorInstSet_div_le`), and asymptotic negligibility of `badGenericSet k` (`isNegligibleSet_badGenericSet`, `isGenericSet_compl_badGenericSet`, Section 5). |
| `GenericBox.lean` | Principal-solution active-witness mask decomposition, exact box counting (`linSolCountMaxTimes_eq_ncard`), and canonical bijection `decodeGlobalMaxTimes_bijOn` for $\mathrm{V}(A \otimes X = B)$ over $\mathcal{M}_{\max,\times}^k$ (Sections 2 & 5). |
| `GenericSolver.lean` | Polynomial-time bounded bit-packed one-sided linear system solver `linSolPackBits` (`linSolPackBits_spec`, `computableInPolyTime_linSolPackBits`, Section 5). |
| `GenericMemo.lean` | Truncated memoized right-factor closure (`buildGenericTable`), Kleene dynamic-programming evaluator (`evalGenericDP`), generic decision algorithms `genericSolveSSPMaxTimes` and `genericSolveKPMaxTimes`, universal soundness, and completeness outside `badGenericSet k` (Section 5, Theorem 3). |
| `GenericPolyTime.lean` | Polynomial-time complexity of `genericSolveSSPMaxTimes` and `genericSolveKPMaxTimes`, Theorem 3 (`sspMaxTimes_isDecidableGenericallyInPolyTime`, `kpMaxTimes_isDecidableGenericallyInPolyTime`), and non-commuting $2 \times 2$ yes/no witnesses outside `badGenericSet 2` (Section 5). |
| `ShiftedKnapsack.lean` | Extended integer max-plus and min-plus matrix algebras $\mathcal{R}_{\max,+}^k$ (`MaxPlusIntMat k`) and $\mathcal{Q}_{\max,+}^k$ (`MinPlusIntMat k`), tropical negation equivalence, shifted knapsack language $\mathbf{SKP}(\mathcal{R}_{\max,+}^k)$ (`skpMaxPlusInt`), and $2 \times 2$ strict inclusion witnesses (Section 6). |
