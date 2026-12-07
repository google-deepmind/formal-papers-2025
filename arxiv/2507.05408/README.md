# Accessible Quantum Gates on Classical Stabilizer Codes (`arXiv:2507.05408`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Victor Barizien, Hugo Jacinto, and Nicolas Sangouard**,
*Accessible Quantum Gates on Classical Stabilizer Codes* (`arXiv:2507.05408v1`), proving the
no-go theorem (**Theorem 1**) for $r$-transversal layers and consecutive-gate circuits on
classical bit-flip stabilizer codes, its phase-flip and biased-noise quantum CSS extensions,
**End Matter A–C** (canonical encoding isometry, logical Pauli implementations, and
non-universality via the closed proper subgroup $G$ preserving $V_Z$), and concrete logical gate
examples and witnesses.

## Source & Attribution

- **Title**: *Accessible Quantum Gates on Classical Stabilizer Codes*
- **Author(s)**: Victor Barizien, Hugo Jacinto, Nicolas Sangouard
- **Copyright**: Copyright © 2025 Victor Barizien, Hugo Jacinto, Nicolas Sangouard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.05408v1 (`arXiv:2507.05408v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2507_05408.lean`](Papers/arxiv_2507_05408/): Root umbrella re-exporting all five
  submodules.
- [`PauliSupport.lean`](Papers/arxiv_2507_05408/PauliSupport.lean): Hermitian Pauli basis expansion, operator support
  `opSupport`, block decompositions, **Definitions 1–2** (`RTransversalPartition`,
  `IsRTransversal`), $h$-layer $r$-transversal and consecutive-gate circuits
  (`IsTransversalCircuit`, `IsConsecutiveCircuit`), and the support-spreading bounds (**Eqs. 2–4**
  and weight-$w$ generalizations).
- [`Encoding.lean`](Papers/arxiv_2507_05408/Encoding.lean): Stabilizer codespace projectors (`codeProj`), encoding
  isometries (`EncodingIsometry`), code-preserving and code-switching physical unitaries
  (`PreservesCode`, `MapsCode`, `logicalOp`, `logicalOpBetween`), classical bit-flip stabilizer
  codes (`classicalCSSCode`, `classicalStabilizerCode`, `blockClassicalCode`,
  `heteroClassicalCode`), **Eq. (1)** (`pauliX_subset_sandwich_eq_zero`), and **End Matter A–B**
  (`canonicalIsometry`, `encodingIsometry_changeOfBasis`, `canonicalIsometry_conj_pauliZ`,
  `canonicalIsometry_conj_singlePauliZ`, `canonicalIsometry_conj_logicalX`).
- [`NoGo.lean`](Papers/arxiv_2507_05408/NoGo.lean): Core Pauli-reduction lemmas, **Theorem 1**
  (`noGo_classicalStabilizerCode` and `noGo_classicalStabilizerCode_canonical`), heterogeneous
  code-switching (`noGo_hetero_codeSwitching`), direct consecutive-gate bound
  (`noGo_consecutiveCircuit_direct`), phase-flip (`Z`-error) dual (`noGo_phaseFlipStabilizerCode`),
  and the biased-noise quantum CSS stabilizer code extension (`noGo_biasedCSSCode`).
- [`NonUniversality.lean`](Papers/arxiv_2507_05408/NonUniversality.lean): **End Matter C** (**Lemmas 2–3**): logical
  $Z$-algebras `vzSubalgebra` / `vzRealSubalgebra`, operator norm `opNormMat` and perturbation
  estimate `opNormMat_conj_sub_le`, closed proper subgroup `vzPreservingSubgroup`
  (`isClosed_vzPreservingSubgroup`, `vzPreservingSubgroup_ne_top`,
  `not_dense_vzPreservingSubgroup`), and non-universality of all accessible logical gates under
  arbitrary encoding isometries (`not_dense_closure_accessible_gates`).
- [`Examples.lean`](Papers/arxiv_2507_05408/Examples.lean): Concrete logical gates `singlePauliY`, `logicalRootX`,
  `logicalSqrtX`, `logicalFourthRootX`, **Theorem 1** specializations (`noGo_logicalHadamard`,
  `noGo_logicalSqrtX`, `noGo_logicalFourthRootX`, `noGo_logicalRootX`), compiling counterexamples
  for `main.tex:223`, and joint non-vacuity witnesses (`witness_classical_noGo_twoBlocks_rep3`,
  `witness_biasedCSS_shor61`).

## Upstream Carriers Reused

- **`PaperLib`**: `PaperLib.InformationTheory.Coding.StabilizerCode.Defs` (`QubitHilbert`,
  `PauliOp`, `StabilizerCode`, `codeSubspace`, `numLogicalQubits`, `finrank_codeSubspace`) and
  `PaperLib.InformationTheory.Coding.StabilizerCode.Basic` (`CSSCode`, `CSSCode.toStabilizerCode`,
  `CSSCode.replicate`, `CSSCode.distX`, `CSSCode.distZ`).
- **`TauCeti`**: `TauCeti.InformationTheory.Coding.*` (`LinearCode`, `Matrix.checkedBy`,
  `Matrix.generatedBy`, `IsInformationSet`, `IsInformationSet.generatorMatrix`,
  `IsInformationSet.parityCheckMatrix`, `Set.hammingMinDist`, `TauCeti.repetitionCode`,
  `TauCeti.hammingMinDist_repetitionCode`).
- **`Mathlib`**: `Finpartition`, `Finset.noncommProd`, `Matrix.unitaryGroup`, `Subalgebra`,
  `Matrix.toEuclideanCLM`, and `Submodule.isClosed_of_finiteDimensional`.

> **Convention note on CSS distances:** In `PaperLib.InformationTheory.Coding.StabilizerCode.Basic`,
> `CSSCode.distX` denotes the minimum Hamming weight of a nontrivial logical $Z$ operator
> ($\ker H_X \setminus \mathrm{rowSpan}(H_Z)$, denoted $d_Z$ in `arXiv:2507.05408`), while
> `CSSCode.distZ` denotes the minimum Hamming weight of a nontrivial logical $X$ operator
> ($\ker H_Z \setminus \mathrm{rowSpan}(H_X)$, denoted $d_X$ in `arXiv:2507.05408`). Thus the
> paper's biased-noise bounds $d_Z c^{h-1} r^h < d_X$ and $(d_Z - 1) + h r < d_X$ read
> `C₀.distX * (Fintype.card β) ^ (h - 1) * r ^ h < C₀.distZ` and
> `(C₀.distX - 1) + h * r < C₀.distZ` in `noGo_biasedCSSCode`.

## Correspondence to `main.tex`

| Paper Item (`arXiv:2507.05408v1`) | `main.tex` | Lean Declaration (`Papers.arxiv_2507_05408.*`) |
| --- | --- | --- |
| Classical stabilizer codes & $k = n - \varsigma$ | L72–81 | `classicalCSSCode`, `classicalStabilizerCode`, `numLogicalQubits_classicalCSSCode_of_linearIndependent` |
| Encoding isometry & $U_L = S^\dagger U S$ | L86–88 | `EncodingIsometry`, `PreservesCode`, `logicalOp`, `conj_logicalOp` |
| Eq. (1) ($S^\dagger X_I S = 0_L$, $0 < \|I\| < d$) | L107 | `pauliX_subset_sandwich_eq_zero`, `pauli_sandwich_eq_zero_of_block_support_lt` |
| Core support-bound reduction to $\mathrm{span}_{\mathbb{R}}(Z_{L,\alpha})$ | L118–133 | `sandwich_hermitian_eq_realSpan_logicalPauliZ_block`, `sandwich_hermitian_eq_realSpan_logicalPauliZ_hetero` |
| Definition 1 ($r$-transversal partition) | L151–153 | `RTransversalPartition` |
| Definition 2 ($r$-transversal operation) | L154–156 | `IsRTransversal` |
| Eq. (2) (single $r$-transversal layer bound) | L163–167 | `card_opSupport_conj_rTransversal_le` |
| Eq. (3) ($h$ layers of $r$-transversal gates) | L171–180 | `IsTransversalCircuit`, `card_opSupport_conj_transversalCircuit_le` |
| Eq. (4) ($h$ consecutive gates of support $\le r$) | L185–190 | `IsConsecutiveCircuit`, `card_opSupport_conj_consecutiveCircuit_le`, `card_opSupport_conj_firstTransversal_consecutive_le` |
| **Theorem 1** (no-go for classical stabilizer codes) | L196–207 | `noGo_classicalStabilizerCode`, `noGo_classicalStabilizerCode_canonical` |
| Direct consecutive-gate bound on $U_L$ | L210 | `noGo_consecutiveCircuit_direct` |
| Heterogeneous codeblocks & code-switching | L131–132 | `noGo_hetero_codeSwitching` |
| Phase-flip ($Z$-error) dual theorem | L214 | `phaseFlipStabilizerCode`, `noGo_phaseFlipStabilizerCode` |
| Biased-noise CSS extension ($d_Z c^{h-1} r^h < d_X$, $(d_Z - 1) + h r < d_X$) | L218–219 | `css_hermPauli_sandwich_or_zero`, `exists_minWeight_logicalZ_replicate`, `noGo_biasedCSSCode` |
| Gate examples ($H$, $\sqrt{X}$, $\sqrt{\sqrt{X}}$, $\sqrt[q]{X}$ for $q > 1$) | L223 | `logicalHadamard`, `logicalRootX`, `noGo_logicalHadamard`, `noGo_logicalSqrtX`, `noGo_logicalFourthRootX`, `noGo_logicalRootX` |
| Non-universality of accessible gates | L227, L332 | `not_dense_closure_accessible_gates` |
| End Matter A (Eqs. 6–10, canonical isometry & basis change) | L249–309 | `generatorMatrix_mul_parityCheckMatrix_transpose`, `encodeWord`, `canonicalIsometry`, `exists_canonicalIsometry`, `encodingIsometry_changeOfBasis`, `encodingIsometry_eq_mul_unitary` |
| End Matter B (canonical logical $Z$ & $X$) | L311–329 | `canonicalIsometry_conj_pauliZ`, `canonicalIsometry_conj_singlePauliZ`, `canonicalIsometry_conj_singlePauliZ_physical`, `canonicalIsometry_exists_physical_pauliZ`, `canonicalIsometry_conj_logicalX` |
| End Matter C, Lemma 2 ($V_Z$ preservation) | L334–340 | `vzSubalgebra`, `vzRealSubalgebra`, `conj_singlePauliZ_mem_iff_conj_vzSubalgebra`, `conj_singlePauliZ_mem_iff_conj_vzRealSubalgebra` |
| End Matter C, Lemma 3 (closed subgroup $G$) | L342–362 | `opNormMat_conj_sub_le`, `vzPreservingSubgroup`, `isClosed_vzPreservingSubgroup`, `vzPreservingSubgroup_ne_top`, `not_dense_vzPreservingSubgroup` |
| Joint non-vacuity witnesses | — | `witness_classical_noGo_twoBlocks_rep3`, `witness_biasedCSS_shor61` |

## Formalization Notes

During formalization of `arXiv:2507.05408v1`, four minor discrepancies in the compiled preprint text
(`main.tex`) were identified and resolved with sharp repaired
statements and compiling witnesses under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); none affect the validity of
**Theorem 1**, its extensions, or the non-universality conclusion:

1. **Empty-subset edge case in Eq. (1)** (`main.tex:107`, `arXiv:2507.05408v1`): Eq. (1) states
   $S^\dagger (\bigotimes_{i \in I} X^{(i)}) S = 0_L$ for all $I \subset [n]$ with $|I| < d$,
   omitting the requirement $I \neq \emptyset$. When $I = \emptyset$, the product is the identity
   operator and $S^\dagger I S = I_L \neq 0_L$ (`Papers.arxiv_2507_05408.pauliX_empty_sandwich_ne_zero`).
   We prove the sharp statement for nonempty $I$ with $0 < |I| < d$
   (`Papers.arxiv_2507_05408.pauliX_subset_sandwich_eq_zero`), which is the exact case invoked in
   the proof of **Theorem 1** (where the non-identity $X$-component is guaranteed to be nonzero).
2. **Adjoint in End Matter A change-of-basis formula** (`main.tex:306`, `arXiv:2507.05408v1`): Given a
   codespace-preserving unitary $V$ and an encoding isometry $S W^\dagger$, the text defines
   $\tilde{W} := W \sum_{\epsilon,\epsilon'} V_{\epsilon\epsilon'} |\epsilon\rangle\langle\epsilon'|
   = W (S^\dagger V S)$ and asserts $S \tilde{W}^\dagger = V S W^\dagger$. Because
   $\tilde{W}^\dagger = (S^\dagger V^\dagger S) W^\dagger$, that formula yields
   $S \tilde{W}^\dagger = V^\dagger S W^\dagger$, which disagrees with $V S W^\dagger$ whenever
   $S^\dagger V S$ is non-Hermitian
   (`Papers.arxiv_2507_05408.changeOfBasis_missing_adjoint_counterexample`). Defining
   $\tilde{W} := W (S^\dagger V^\dagger S)$ yields $S \tilde{W}^\dagger = V S W^\dagger$ for every
   codespace-preserving unitary $V$ (`Papers.arxiv_2507_05408.encodingIsometry_changeOfBasis`).
3. **Range of $q$ for $\sqrt[q]{X}$** (`main.tex:223`, `arXiv:2507.05408v1`): The text states that
   every $\sqrt[q]{X}$ with $q \ge 1$ falls under **Theorem 1**. At $q = 1$, $\sqrt[1]{X} = X$
   satisfies $X Z X^\dagger = -Z \in V_Z$ (`Papers.arxiv_2507_05408.logicalRootX_one_mem_vzPreservingSubgroup`),
   and on the $[3, 1, 3]$ repetition code ($c = 1, d = 3$), the physical operator $X^{\otimes 3}$
   is a $1$-layer $1$-transversal circuit ($c^{h-1} r^h = 1 < 3 = d$) implementing logical
   $X = \sqrt[1]{X}$ (`Papers.arxiv_2507_05408.repetitionCode_three_logicalX_oneTransversal`).
   For every real $q > 1$ (in particular every integer $q \ge 2$), the principal root
   $\sqrt[q]{X} = e^{i\pi/(2q)} (\cos(\pi/(2q)) I - i \sin(\pi/(2q)) X)$ conjugates $Z$ to
   $\cos(\pi/q) Z - \sin(\pi/q) Y \notin V_Z$ and falls under **Theorem 1**
   (`Papers.arxiv_2507_05408.noGo_logicalRootX`).
4. **Conjugation identity for $\sqrt{\sqrt{X}}$** (`main.tex:223`, `arXiv:2507.05408v1`): The text
   writes $\sqrt{\sqrt{X}} Z \sqrt{\sqrt{X}}^\dagger = \cos(\pi/4) \mathrm{id} + i \sin(\pi/4) Y$.
   No unitary $U$ can satisfy $U Z U^\dagger = \cos(\pi/4) I + i \sin(\pi/4) Y$, since the
   left-hand side is traceless whereas the right-hand side has trace $2^k \cos(\pi/4) \neq 0$
   (`Papers.arxiv_2507_05408.fourthRootX_paper_formula_impossible`). The exact identity is
   $\sqrt{\sqrt{X}} Z \sqrt{\sqrt{X}}^\dagger = \cos(\pi/4) Z - \sin(\pi/4) Y$
   (`Papers.arxiv_2507_05408.logicalFourthRootX_conj_singlePauliZ`), which still lies outside
   $V_Z$, so **Theorem 1** applies to $\sqrt{\sqrt{X}}$ as claimed
   (`Papers.arxiv_2507_05408.noGo_logicalFourthRootX`).

Minor typographical conventions harmonized silently throughout: `main.tex:94,99,202` write
$S Z_\alpha S^\dagger$ where $S^\dagger Z_\alpha S$ matches the map orientation
$S : \mathcal{E} \to \mathcal{C}$ of `main.tex:87,107,118,123,132,314`; `main.tex:123` writes
"$2l \times 2l$" for $2^l \times 2^l$; and the perturbation bound at `main.tex:353–357` is
formalized for arbitrary operators $P_L$ as
$\|g P_L g^\dagger - U_L P_L U_L^\dagger\|_{\mathrm{op}} \le 2 \|P_L\|_{\mathrm{op}} \|U_L - g\|_{\mathrm{op}}$
(`opNormMat_conj_sub_le`), avoiding the implicit $\|P_L\|_{\mathrm{op}} \le 1$ normalization.
