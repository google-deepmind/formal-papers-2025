# The Radius Capture Number (`arXiv:2502.10136`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record compiled mathematical statement discrepancies identified during formalization of
Tanja Dravec, Vesna Iršič Chenoweth, and Andrej Taranenko, *The radius capture number*
(`arXiv:2502.10136`, staged from `main.tex`), together with verified
counterexamples and amended theorems in Lean 4.

### 1. Free parameter typo in Theorem 18 (`main.tex`, lines 465–471)

- **Compiled statement**: Theorem 18 (`main.tex:467`) states: *"If $n \ge 3$ is an integer, then $\mathrm{rc}(S(n, k)) = 3 \cdot 2^{n-2} - 1$."* The proof (`main.tex:471`) likewise writes $\mathrm{rc}(S(n, k)) \le 3 \cdot 2^{n-2} - 1$ before constructing the shadow map $\sigma$ specifically for $S(n, 3)$ (consistent with the label and Section 5.2 text, where $S(n, k)$ is defined for arbitrary $n \ge 0$ and $k \ge 1$).
- **Note**: Because $k \ge 1$ is unconstrained, the formula fails when $k \ne 3$ (and indeed later lines 482–486 explicitly pose $k \ge 4$ as open and note that $\mathrm{rc}(S(n, k)) = \mathrm{rad}(S(n, k)) - 1$ fails for $k \ge 4$). Additionally, the remark at `main.tex:480` asserting $\mathrm{rc}(S(n, 3)) = \mathrm{rad}(S(n, 3)) - 1$ for $n \in \{0, 1, 2\}$ holds for $n = 0$ ($S(0, 3) \cong K_1$ with $\mathrm{rad} = \mathrm{rc} = 0$) only under truncated natural-number subtraction (`0 = 0 - 1` in `ℕ∞`), whereas `rc + 1 ≠ rad` (`radiusCaptureNumber_sierpinskiK_zero_three_add_one_ne_radius`).
- **Verified counterexamples (`Papers/arxiv_2502_10136/Sierpinski.lean`)**:
  - `Papers.arxiv_2502_10136.radiusCaptureNumber_sierpinskiK_three_one_ne`: proves `radiusCaptureNumber (sierpinskiK 3 1) = 0 ≠ 5` (where $3 \cdot 2^{3-2} - 1 = 5$).
  - `Papers.arxiv_2502_10136.radiusCaptureNumber_sierpinskiK_three_two_ne`: proves `radiusCaptureNumber (sierpinskiK 3 2) = 0 ≠ 5` (since $S(3, 2) \cong P_8$).
  - `Papers.arxiv_2502_10136.radiusCaptureNumber_sierpinskiK_zero_three_add_one_ne_radius`: proves `radiusCaptureNumber (sierpinskiK 0 3) + 1 ≠ (sierpinskiK 0 3).radius` (`1 ≠ 0`).
- **Formalized statement**: `Papers.arxiv_2502_10136.radiusCaptureNumber_sierpinskiK_three` proves $\mathrm{rc}(S(n, 3)) = 3 \cdot 2^{n-2} - 1$ for all $n \ge 3$ (and small cases $n = 0, 1, 2$ are also formalized).

### 2. Missing nontriviality hypothesis in Lemma 23 (`main.tex`, lines 547–553)

- **Compiled statement**: Lemma 23 states: *"If $G$ is a connected graph with $\mathrm{rc}(G) = k$, then there exist sequences $(c_i)_{i \in \mathbb{N}}$ and $(r_i)_{i \in \mathbb{N}}$ of vertices in $G$, such that $c_i c_{i+1} \in E(G)$, $r_i r_{i+1} \in E(G)$, $d(c_i, r_i) \ge k + 1$ and $d(c_{i+1}, r_i) \ge k$ for any integer $i$."*
- **Note**: Under the paper's standing assumptions (Section 1 only restricts to connected graphs, and `main.tex:543` explicitly introduces *nontrivial* for $|V| \ge 2$ only for product factors), the single-vertex connected graph $K_1$ satisfies $\mathrm{rc}(K_1) = 0$, yet $K_1$ has no edges and no pair of vertices at distance $\ge 1$.
- **Verified counterexamples (`Papers/arxiv_2502_10136/ProductsCartesian.lean`)**:
  - `Papers.arxiv_2502_10136.not_exists_farEnough_sequences_top_fin_one`: proves both $(K_1).\mathrm{Connected}$ and $\mathrm{rc}(K_1) = 0$ while giving a counterexample to the existence of such sequences on $K_1$.
  - `Papers.arxiv_2502_10136.not_exists_evasion_invariant_top_fin_one`: shows the corresponding interactive evasion invariant also fails on $K_1$.
- **Amended theorems**: Under `[Nontrivial V]`, `Papers.arxiv_2502_10136.exists_farEnough_sequences_of_nontrivial` proves the strict-edge infinite sequences, and `Papers.arxiv_2502_10136.exists_evasion_invariant_of_nontrivial` proves the interactive evasion invariant required for Cartesian products.

### 3. Missing nontriviality hypotheses in Theorem 24 (ii) (`main.tex`, lines 555–568)

- **Compiled statement**: Theorem 24 states for arbitrary connected graphs $G$ and $H$ that $\mathrm{rc}(G \square H) \ge \mathrm{rc}(G) + \mathrm{rc}(H) + 1$ (unlike the lexicographic product theorem at line 602, which explicitly requires *"non-trivial connected graphs"*).
- **Note**: When either factor is $K_1$, the inequality fails because $K_1 \square H \cong H$ has $\mathrm{rc}(K_1) = 0$, giving $\mathrm{rc}(K_1 \square H) = \mathrm{rc}(H) < \mathrm{rc}(H) + 1$.
- **Counterexample (`Papers/arxiv_2502_10136/ProductsCartesian.lean`)**:
  - `Papers.arxiv_2502_10136.radiusCaptureNumber_boxProd_top_fin_one_lt`: proves $\mathrm{rc}(K_1 \square K_2) = 0 < 1 = \mathrm{rc}(K_1) + \mathrm{rc}(K_2) + 1$ for the connected graphs $K_1$ and $K_2$.
- **Formalized statement**: `Papers.arxiv_2502_10136.le_radiusCaptureNumber_boxProd` proves $\mathrm{rc}(G) + \mathrm{rc}(H) + 1 \le \mathrm{rc}(G \square H)$ for nontrivial connected graphs (`[Nontrivial V] [Nontrivial W]`).

### 4. Boundary case $q = 1, d \ge 2$ in Corollary 25 (`main.tex`, lines 572–574)

- **Compiled statement**: Immediately following Theorem 24, Corollary 25 (for Hamming graphs) states: *"If $d, q$ are arbitrary positive integers, then $\mathrm{rc}(H(d, q)) = d - 1$."*
- **Note**: When $q = 1$ and $d \ge 2$, the Hamming graph $H(d, 1) = K_1^{\square d}$ is a single-vertex graph with $\mathrm{rc}(H(d, 1)) = 0 \ne d - 1$ (reflecting the failure of Theorem 24 (ii) when one factor is $K_1$).
- **Counterexample (`Papers/arxiv_2502_10136/ProductsCartesian.lean`)**:
  - `Papers.arxiv_2502_10136.radiusCaptureNumber_uniformHammingGraph_two_one_ne`: proves $\mathrm{rc}(H(2, 1)) = 0 \ne 1 = 2 - 1$.
- **Amended corollary**: `Papers.arxiv_2502_10136.radiusCaptureNumber_uniformHammingGraph` proves $\mathrm{rc}(H(d, q)) = d - 1$ for $(1 \le d \land 2 \le q) \lor (d = 1 \land 1 \le q)$.

## Source & Attribution

- **Title**: *The radius capture number*
- **Author(s)**: Tanja Dravec, Vesna Iršič Chenoweth, Andrej Taranenko
- **Copyright**: Copyright © 2025 Tanja Dravec, Vesna Iršič Chenoweth, Andrej Taranenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.10136 (`arXiv:2502.10136v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, lemmas, propositions, theorems,
corollaries, and explicit graph constructions of *The radius capture number* (`arXiv:2502.10136`,
staged in `main.tex`), compiled with zero `sorry`s and verified
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations
live inside `namespace Papers.arxiv_2502_10136`.

**Scope notes**:
- All mathematical results across Sections 1–5 are formalized in full. Minor tacit finiteness or
  nontriviality hypotheses where the paper asserts `C` as a longest inner face (`main.tex:382`,
  meaning the graph is non-acyclic; finite trees are handled separately via
  `radiusCaptureNumber_of_isOuterplanar_of_isAcyclic`) or applies finite distances/cycles are stated
  explicitly; four differences from the source statements (Theorem 18, Lemma 23,
  Theorem 24 (ii), and Corollary 25 at `q = 1, d ≥ 2`) are refuted with compiling
  counterexamples and proved in amended form (see `## Formalization Notes`).
- Non-theorem items in the source—open problems and questions (Section 3 Problem 4,
  Section 4 Questions 14–15, Section 5.2 Question 19, and Section 6 Question 28)
  as well as the external census remark on *CubicVTgraph[56,12]*
  (`main.tex:357`) and the numerical mention of $S(4, 4)$ (`main.tex:482`)—are outside the proved
  theorem scope, while the concrete counterexamples `CubicVT[24,6]`,
  $S(3, 3)$, and $S(3, 4)$ are verified completely.

## Module Structure

| Module | Coverage (`main.tex`) | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2502_10136/Defs.lean` | Sec 1–2 (`L89–122`) | `CopTurnRadiusCaptures`, `IsRadiusCaptureWin`, `radiusCaptureNumber`, cop-win `rc = 0`, disconnected `rc = ⊤`, `IsRetractOf` |
| `Papers/arxiv_2502_10136/Bounds.lean` | Sec 3 (`L123–165`, excl. Corollary 5) | `radiusCaptureNumber_le_radius_sub_one`, sufficient `rc = rad - 1` condition (`L137`), `girth_div_two_sub_one_le_radiusCaptureNumber`, cycle sharpness |
| `Papers/arxiv_2502_10136/Complexity.lean` | Sec 3 (`L143–152`) | `inP_isRadiusCaptureWinLanguage`, `computableInPolyTime_radiusCaptureNumber`, explicit $O(n^6)$ op bound |
| `Papers/arxiv_2502_10136/ComplexityRAMCore.lean` | Sec 3 (`L143–152`) | RAM encodings (`encodeFinGraphRAM`, `encodeENatNat`), structured block combinators, `MemTable` invariants |
| `Papers/arxiv_2502_10136/ComplexityRAMBFS.lean` | Sec 3 (`L143–152`) | Unit-cost RAM blocks for $O(n)$ setup, $O(n^2)$ copy/init, $O(n^3)$ BFS step, $O(n^4)$ `reachTableBlock`/`isConnectedBlock` |
| `Papers/arxiv_2502_10136/ComplexityRAM.lean` | Sec 3 (`L143–152`) | Unit-cost RAM retro-analysis blocks (`robSafeBlock`, `copWinNextBlock`, `winStepBlock`) |
| `Papers/arxiv_2502_10136/ComplexityRAMMain.lean` | Sec 3 (`L143–152`) | $O(n^5)$ `winCheckBlock`, `decidesInTime_isRadiusCaptureWin_O_n5` ($O(n^5)$), `computesInTime_radiusCaptureNumber_O_n6` ($O(n^6)$), `radiusCaptureRAMProg_evalTime_le_radiusCaptureOps` |
| `Papers/arxiv_2502_10136/VertexTransitive.lean` | Sec 4 (`L166–355`) | `IsGenerouslyTransitive`, abelian Cayley, distance-transitive, Johnson, generalized Johnson & Kneser, `cubicVT24Six` |
| `Papers/arxiv_2502_10136/OuterplanarFaces.lean` | Sec 5.1 (`L375–394`) | `IsInnerFace`, `maxInnerFaceLen`, `exists_isInnerFace_card_eq_girth`, `maxInnerFaceLen_eq_zero_iff_isAcyclic`, `blockGate`, block isometry, noncrossing cycle embedding |
| `Papers/arxiv_2502_10136/OuterplanarShadows.lean` | Sec 5.1 (`L386–394`) | `dist_induce_isInnerFace_eq_dist`, `shadowSet`, `antipodalShadows`, Remark, lower bound `div_two_sub_one_le_radiusCaptureNumber_of_isInnerFace` |
| `Papers/arxiv_2502_10136/OuterplanarTreeDecomp.lean` | Sec 5.1 (`L395`) | `BoundedDiamTreeDecomp`, bridge tree gluing, `exists_boundedDiamTreeDecomp_of_isOuterplanar` |
| `Papers/arxiv_2502_10136/Outerplanar.lean` | Sec 5.1 (`L375–397`, `L164`) | `BoundedDiamTreeDecomp.isRadiusCaptureWin`, `radiusCaptureNumber_of_isOuterplanar_of_isAcyclic`, Dang (2011) `rc ≤ 1` characterization, uniform-face girth sharpness, concrete witnesses |
| `Papers/arxiv_2502_10136/Sierpinski.lean` | Sec 5.2 (`L398–489`) | Repaired Theorem 18 (`S(n, 3)`), $n \in \{0, 1, 2\}$, $S(3, 3)$, $S(3, 4)$, and `S(3, 1)`/`S(3, 2)`/`S(0, 3)` counterexamples |
| `Papers/arxiv_2502_10136/HarmonicEven.lean` | Sec 5.3 (`L490–514`) | `IsEvenGraph`, `IsHarmonicEvenGraph`, hypercubes $Q_n$ |
| `Papers/arxiv_2502_10136/ProductsCartesian.lean` | Sec 5.4 (`L516–576`) | Product inclusions, layer isos, `IsWeakRetractOf`, repaired Lemma 23, repaired Theorem 24 (ii), repaired Corollary 25, $K_1$ counterexamples |
| `Papers/arxiv_2502_10136/Products.lean` | Sec 5.4 (`L580–622`) | Strong product (`radiusCaptureNumber_strongProd`), lexicographic product (`radiusCaptureNumber_lexProd`), 10 product witnesses |
| `## Formalization Notes` | — | Statement discrepancies, counterexamples, and amended theorems |

## Verification

On a frozen commit containing these files, run:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2502_10136.ComplexityRAMMain Papers.arxiv_2502_10136.Products
lake exe axioms --module Papers.arxiv_2502_10136.ComplexityRAMMain
```
