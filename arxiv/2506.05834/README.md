# Regional, Lattice and Logical Representations of Neural Networks (`arXiv:2506.05834v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sandro Preto and Marcelo Finger, *Regional, Lattice and Logical Representations of Neural Networks*, `arXiv:2506.05834v1` (EPTCS 421, 2025, pp. 64–79), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor statement and boundary discrepancies encountered while formalizing Sandro Preto and Marcelo Finger, *Regional, Lattice and Logical Representations of Neural Networks* (`arXiv:2506.05834v1`, EPTCS 421, 2025, pp. 64–79, `latlognn.tex`). All counterexamples and amended statements are proved under standard Lean axioms inside `namespace Papers.arxiv_2506_05834`.

### 1. Rational Node Parameters in Theorem 1, Corollary 1, and Theorem 2

- **Source location**: `arXiv:2506.05834v1`, Section 2 (`latlognn.tex`, lines 89–109 and 165–179) and Section 3, Theorem 1 (lines 500–505), Corollary 1 (lines 507–509), and Theorem 2 (lines 550–552).
- **Note**: Section 2 (line 89) defines feedforward and ReLU–TId neural networks with arbitrary real affine-linear node maps $f_j^i : \mathbb{R}^{|L_{i-1}|} \to \mathbb{R}$ (and Section 4, line 556 samples real weights from $i + [0, 1)$), whereas Section 2 (lines 168 and 176) defines rational McNaughton functions and regional formats to have affine pieces $p_i(\mathbf{x}) = \gamma_{i0} + \gamma_{i1} x_1 + \cdots + \gamma_{in} x_n$ with rational coefficients $\gamma_{ij} \in \mathbb{Q}$. The proof of Theorem 1 (lines 503–505) deduces that each output $\Xi_k$ codifies a rational McNaughton function from continuity together with Lemmas 1 and 2, leaving implicit the requirement that the node maps $f_j^i$ have rational coefficients. If any active node weight or bias is irrational, the output function need not be covered on $[0, 1]^{|L_0|}$ by finitely many rational-coefficient affine polynomials.
- **Lean counterexample**: `Papers.arxiv_2506_05834.irrationalReluTIdNetwork` (`NeuralNetwork.lean`) constructs a depth-2 ReLU–TId neural network with widths $(1, 1, 1)$, hidden map $f_1^1(x_0) = \frac{\sqrt{2}}{2} x_0$, and output map $f_1^2(y_0) = y_0$. At $x = (1) \in [0, 1]^1$, it evaluates to $\frac{\sqrt{2}}{2} \notin \mathbb{Q}$, which cannot coincide with any rational-coefficient affine polynomial $\gamma_0 + \gamma_1 \cdot 1 \in \mathbb{Q}$ (`not_isRationalMcNaughton_irrationalReluTIdNetwork` and `not_isRationalMcNaughtonNetwork_irrationalReluTIdNetwork`).
- **Amended statements**:
  - Unconditional real regional correctness (no rationality assumption): Lemmas 1 and 2 (`nn2pwl_iUnion_eq_unitCube`, `nn2pwl_pairwise_disjoint_cubeInterior`, `nn2pwl_eval_eq_piece`) and real pre-closed regional / piecewise-affine correctness (`nn2pwl_isPreClosedRegionalSetFor`, `reluTIdNetwork_isPiecewiseAffineOnCube`, `nn2pwlOpt_isPreClosedRegionalSetFor`) hold for all real-parameter `ReluTIdNetwork`s.
  - Rational McNaughton correctness: under `ReluTIdNetwork.IsRationalNetwork` (rational weights and biases at every node), Theorem 1 (`nn2pwl_correct`), Corollary 1 (`isRationalMcNaughtonNetwork_of_isRationalNetwork`), and Theorem 2 (`nn2pwlOpt_correct`) hold in full.

### 2. Boundary Singleton in Example 2

- **Source location**: `arXiv:2506.05834v1`, Section 3, Example 2 (`latlognn.tex`, lines 400–402).
- **Note**: For the benchmark network $E$ from Example 1 under hidden symbol configuration $(\le, \ge)$ (cutting out $\frac{4}{3} x_1 - x_2 \le 0$ and $x_1 - x_2 + \frac{1}{2} \ge 0$ on $[0, 1]^2$, where the composed output pre-activation is $x_1 - x_2 + 1$), the final sentence of Example 2 states that associating $\lessgtr$ to $n_1^\Lambda$ is the only output branch whose resulting region $\Omega$ is nonempty. Because Algorithm 2 adds closed inequalities, associating $\ge$ adds $x_1 - x_2 + 1 \ge 1$ ($x_2 \le x_1$), which together with $0 \le \frac{4}{3} x_1 \le x_2$ is satisfied at the origin $(0, 0) \in [0, 1]^2$. Thus $\Omega_{\ge} = \{(0, 0)\}$ is a nonempty singleton with empty interior, while $\Omega_{\le} = \emptyset$ and $\Omega_{\lessgtr}$ is the unique output branch with nonempty interior.
- **Lean verification**: `Papers.arxiv_2506_05834.configPair_ex2_ge_eq_singleton_zero`, `cubeInterior_configPair_ex2_ge_eq_empty`, `configPair_ex2_le_eq_empty`, and `cubeInterior_configPair_ex2_between_nonempty` (`AlgorithmOptimization.lean`).

### 3. Boundary-Corner Hyperplanes in Section 3.1

- **Source location**: `arXiv:2506.05834v1`, Section 3.1 (`latlognn.tex`, lines 528, 546, and 548).
- **Note**: Line 528 illustrates the unit-cube sign-interval pruning method with the hyperplane $x_1 + x_2 - 2 = 0$, stating that it does not intercept $[0, 1]^2$ so adding $x_1 + x_2 - 2 \ge 0$ produces only empty regions, and line 548 states that combining nonemptiness conditioning (Method 1) with sign-interval pruning $\mathbf{I}_j$ (Method 2) computes the exact same pairs $\langle p, \Omega \rangle$ as the base algorithm except those with $\Omega = \emptyset$. On the closed square $[0, 1]^2$, $x_1 + x_2 - 2 = 0$ does not meet the open interior $(0, 1)^2$, but its half-space $x_1 + x_2 - 2 \ge 0$ intersects $[0, 1]^2$ at the boundary vertex $\{(1, 1)\} \neq \emptyset$ (where maximum $M = 0$ and minimum $m = -2$). Consequently, setting $\mathbf{I}_j = \{\le\}$ when $x_1 + x_2 - 2 \le 0$ holds across $[0, 1]^2$ can omit a nonempty boundary-singleton region $\Omega = \{(1, 1)\}$ that is retained by Method 1 alone; however, $(1, 1)$ is already covered by the $x_1 + x_2 - 2 \le 0$ branch, and every region of `nn2pwl` with nonempty interior is preserved, so Theorem 2 holds without change.
- **Lean counterexample and amended statements**:
  - `Papers.arxiv_2506_05834.unitCube_inter_boundaryHyperplaneExample_nonneg_eq` and `nn2pwlOpt_ssubset_nn2pwlNonempty_boundaryPrunedNetwork` (`AlgorithmOptimization.lean`) exhibit $x_1 + x_2 - 2$ on $[0, 1]^2$ and a rational 2-1-1 ReLU–TId network `boundaryPrunedNetwork` where `nn2pwlOpt` is a strict subset of `nn2pwlNonempty`.
  - `exists_mem_unitCube_eq_zero_iff` ($m \le 0 \le M$ characterizes intersecting $[0, 1]^n$), `exists_mem_interior_unitCube_eq_zero_iff` ($m < 0 < M \vee g = 0$ characterizes intersecting $(0, 1)^n$), `mem_nn2pwlOpt_of_cubeInterior_nonempty` (all nonempty-interior regions are retained), and Theorem 2 (`nn2pwlOpt_isPreClosedRegionalSetFor` and `nn2pwlOpt_correct`) establish sharp characterizations and full correctness of `nn2pwlOpt`.

## Source & Attribution

- **Title**: *Regional, Lattice and Logical Representations of Neural Networks*
- **Author(s)**: Sandro Preto, Marcelo Finger
- **Copyright**: Copyright © 2025 Sandro Preto, Marcelo Finger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.05834 (`arXiv:2506.05834`, formalized version `arXiv:2506.05834v1`); DOI: https://doi.org/10.4204/EPTCS.421.4; EPTCS 421, 2025, pp. 64-79
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Overview

All definitions, figure constructions, translation algorithms, lemmas, theorems, and corollaries in the compiled paper (`latlognn.tex`, Sections 2–4) are formalized under standard Lean axioms inside `namespace Papers.arxiv_2506_05834` (Section 4 consists of empirical benchmark plots on randomly sampled networks, whose regional complexity and lattice-violation count metrics are formalized directly):

- **Feedforward ReLU–TId neural networks**: modeled on `TauCeti.Neuromanifold.MLPSpec` with affine-linear node maps on `Fin d → ℝ`, hidden `relu` activations, and output truncated identity (`tid`) activations, together with the concrete 2-2-1 network $E$ from Example 1 and Figure 1 (`exampleNetworkE`).
- **Regional and min-max lattice representations**: polyhedral decompositions of `[0, 1]^n` (`CubePolyhedron`, `RegionalEncoding`, `RegionalSet`), subspace vs. ambient interior disjointness (`disjoint_cubeInterior_iff_disjoint_interior`), closed vs. pre-closed regional formats, the min-max lattice representation theorem (`RegionalEncoding.eq_sup'_regionMinFun_of_isClosedRegionalFor`), refinement of pre-closed encodings into closed encodings (`exists_isClosedRegionalFor_of_isPreClosedRegionalFor`), and the concrete Figure 2 and Figure 3 benchmarks (`fig2Encoding`, `fig3Encoding`).
- **Łukasiewicz infinitely-valued logic (`\text{\L}_\infty`) and `MODSAT`**: formula syntax (`LukFormula`), `[0, 1]`-valued valuations (`LukValuation`), derived connectives (`⊙`, `→`, `∨`, `∧`, `↔`), semantics modulo satisfiability (`ValMod`, `RepresentsModSat`), rational constant encodings (`representsModSat_invConst`, `representsModSat_ratConst`), and constructive finite-axiom `MODSAT` representations for all rational McNaughton functions (`exists_representsModSat_of_isRationalMcNaughton`).
- **Recursive regional translation (`nn2pwl`) and pruning (`nn2pwlOpt`)**: Algorithms 1 and 2 (`nn2pwl`, `nn2pwlRec`, `nn2pwlRecWithInit`), exact symbol-configuration counts (`card_configSpace`), Lemmas 1 and 2 (`nn2pwl_iUnion_eq_unitCube`, `nn2pwl_pairwise_disjoint_cubeInterior`, `nn2pwl_eval_eq_piece`), Theorem 1 and Corollary 1 (`nn2pwl_isPreClosedRegionalSetFor`, `nn2pwl_correct`, `isRationalMcNaughtonNetwork_of_isRationalNetwork`), nonemptiness and box-LP hyperplane pruning (`nn2pwlNonempty`, `cubeAffineMin`, `cubeAffineMax`, `activeSignSet`, `card_layerActiveSigns`), Theorem 2 (`nn2pwlOpt_isPreClosedRegionalSetFor`, `nn2pwlOpt_correct`), and end-to-end verification on `exampleNetworkE` (`exampleNetworkE_full_pipeline`).

Minor statement and boundary discrepancies (such as explicit node-parameter rationality `ReluTIdNetwork.IsRationalNetwork` for rational McNaughton conclusions) are documented with Lean counterexamples in `## Formalization Notes`.

## Module Structure

| Module | Paper sections | Key declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2506_05834/RegionalFormat.lean`](Papers/arxiv_2506_05834/RegionalFormat.lean) | Section 2 (lines 95–285), Section 4 (lines 556–559) | `relu`, `tid`, `IsRationalAffine`, `IsRationalMcNaughton`, `CubePolyhedron`, `cubeInterior`, `RegionalEncoding`, `RegionalSet`, `RegionalEncoding.eq_sup'_regionMinFun_of_isClosedRegionalFor`, `exists_isClosedRegionalFor_of_isPreClosedRegionalFor`, `fig2Encoding`, `fig3Encoding` |
| [`Papers/arxiv_2506_05834/LukasiewiczModSat.lean`](Papers/arxiv_2506_05834/LukasiewiczModSat.lean) | Section 2 (lines 287–318) | `LukFormula`, `LukValuation`, `ValMod`, `RepresentsModSat`, `invConstAx`, `representsModSat_invConst`, `representsModSat_ratConst`, `not_representsModSat_empty_half`, `exists_representsModSat_of_ratAffine_cover` |
| [`Papers/arxiv_2506_05834/NeuralNetwork.lean`](Papers/arxiv_2506_05834/NeuralNetwork.lean) | Section 2 (lines 89–170, 317), Section 3 (lines 336–510) | `ReluTIdNetwork`, `exampleNetworkE`, `nn2pwlRec`, `nn2pwl`, `card_configSpace`, `nn2pwl_iUnion_eq_unitCube`, `nn2pwl_pairwise_disjoint_cubeInterior`, `nn2pwl_eval_eq_piece`, `nn2pwl_isPreClosedRegionalSetFor`, `nn2pwl_correct`, `isRationalMcNaughtonNetwork_of_isRationalNetwork`, `irrationalReluTIdNetwork`, `exists_representsModSat_reluTIdNetwork` |
| [`Papers/arxiv_2506_05834/AlgorithmOptimization.lean`](Papers/arxiv_2506_05834/AlgorithmOptimization.lean) | Section 3 (lines 340–402), Section 3.1 (lines 511–553) | `exampleConfigEx2`, `exampleConfigEx3`, `nn2pwlNonempty`, `nn2pwlNonempty_eq_filter`, `cubeAffineMin`, `cubeAffineMax`, `activeSignSet`, `layerActiveSigns`, `card_layerActiveSigns`, `nn2pwlOpt`, `nn2pwlOpt_isPreClosedRegionalSetFor`, `nn2pwlOpt_correct`, `boundaryPrunedNetwork`, `exampleNetworkE_full_pipeline` |
| [`Papers/arxiv_2506_05834.lean`](Papers/arxiv_2506_05834/) | Umbrella export | Re-exports all four paper modules |
