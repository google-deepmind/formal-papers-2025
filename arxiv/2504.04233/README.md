# The Flood Polynomial of a Graph (`arXiv:2504.04233v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Karin R. Saoub, Michael Weselcouch, Trey Wilhoit, and Jackson Wills,
*"The Flood Polynomial of a Graph"* (`arXiv:2504.04233v1`, `main.tex`).

## Formalization Notes

All entries below reference the compiled source `main.tex` (`arXiv:2504.04233v1`, submitted `2025-04-05`). Both theorem statements listed here hold as stated in the source; the discrepancies occur only in intermediate proof-step invocations or notation.

### 1. Section 5.2: Leaf-Count Hypothesis in the Proof of Theorem 5.5 (`main.tex:2619`)

- **Source location**: `main.tex`, Lemma 5.1 (`2379–2382`) and proof of Theorem 5.5 (`2618–2619`), `arXiv:2504.04233v1`.
- **Note**: Lemma 5.1 requires a vertex $v$ of degree $2m + 2$ to have *exact* counts: *exactly* $m + 2$ neighbors that are leaves and $m$ neighbors that are not leaves. In the proof of Theorem 5.5, when $\ell(\alpha) > 1$, the induction applies Lemma 5.1 to spine vertex $v = v_{\alpha_1 + 1}$, which has degree $6 = 2(2) + 2$ (hence $m = 2$, so the lemma asks for $m + 2 = 4$ leaf neighbors and $2$ non-leaf neighbors). However, whenever $\alpha_1 = 1$, $v_{\alpha_1 + 1} = v_2$ is adjacent to the left spine endpoint $v_1$, which has degree $1$ in $\mathrm{CEN}_\alpha$ because $D(\alpha) \subseteq \{1, \dots, s - 1\}$ never attaches leaves to $v_1$. Consequently $v_2$ has at least $5$ leaf neighbors ($v_1$ together with the $4$ leaves attached at $v_2$) rather than $4$, and in $\mathrm{CEN}_{(1, 1)}$ it has $6$ leaf neighbors.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2504_04233.centipedeGraph_first_block_one_leafNeighbors_ge_five` ([`OpenQuestions.lean`](Papers/arxiv_2504_04233/OpenQuestions.lean)) proves for every composition $\alpha$ with $\ell(\alpha) \ge 2$ and $\alpha_1 = 1$ that `(centipedeGraph α).IsLeaf (.inl ⟨0, _⟩)`, `((centipedeGraph α).neighborSet (.inl ⟨1, _⟩)).ncard = 6`, and `5 ≤ ((centipedeGraph α).leafNeighbors (.inl ⟨1, _⟩)).ncard` (hence `≠ 4`).
  - Concrete instances are proved in `centipedeGraph_compOneOne_leafNeighbors_witness` ($\alpha = (1, 1)$: degree $6$, $6$ leaf neighbors) and `centipedeGraph_compOneTwo_leafNeighbors_witness` ($\alpha = (1, 2)$, where $\alpha_2 > 1$: degree $6$, $5$ leaf neighbors).
- **Amended proof**: The proof of Lemma 5.1 (`main.tex:2477–2501`) never uses the hypothesis that $\{g_1, \dots, g_m\}$ are non-leaves. Stating leaf reduction with `m + 2` distinct leaf neighbors `l` and `lp` and arbitrary remaining neighbors `g` (`floodPolynomial_leafReducedGraph` in [`LeafReduction.lean`](Papers/arxiv_2504_04233/LeafReduction.lean)) makes the inductive step `floodPolynomial_centipedeGraph_step` ([`Centipedes.lean`](Papers/arxiv_2504_04233/Centipedes.lean)) apply uniformly for all $\alpha$ with $\ell(\alpha) \ge 2$, proving Theorem 5.5 unconditionally.

### 2. Section 4.1.2: Notation and Condition Inversion in the Proof of Lemma 4.10 (`main.tex:2003, 2013–2017`)

- **Source location**: `main.tex`, Lemma 4.10 (`2002–2018`), `arXiv:2504.04233v1`.
- **Note**:
  1. Line `2003` writes $B_n(x) = \sum_{C \in \hat{\mathcal{P}}_n} x^{|C|}$ instead of $\tilde{\mathcal{P}}_n$.
  2. Lines `2013–2017` write $C \in \mathcal{P}_n$ and $C^* \in \mathcal{P}_{n-1}$ / $\mathcal{P}_{n-2}$ where the non-flooding families $\tilde{\mathcal{P}}_n$, $\tilde{\mathcal{P}}_{n-1}$, $\tilde{\mathcal{P}}_{n-2}$ are intended (for general $C \in \mathcal{P}_n$, $\hat{C} = \{v_{1,n}, v_{2,n}\}$ can occur), and state that the valid extension(s) $\hat{C}$ "will meet the requirements listed in Lemma 4.8," whereas Lemma 4.8 states the *flooding* condition and non-flooding extensions must *avoid* that condition.
- **Compiling Lean witness & verification**:
  - `Papers.arxiv_2504_04233.bFormula_extension_witness` ([`OpenQuestions.lean`](Papers/arxiv_2504_04233/OpenQuestions.lean)) verifies on `rectGridGraph 2 3` that extending `C₀ = {(0, 0), (0, 1)} ∈ nonFloodingParallelPathFinsets 2` by `(0, 2)` yields a non-flooding set in `nonFloodingParallelPathFinsets 3`, whereas extending by `(1, 2)` satisfies Lemma 4.8 and floods the grid.
  - The recurrence statement of Lemma 4.10 itself holds and is proved formally in [`ParallelPathsRecurrence.lean`](Papers/arxiv_2504_04233/ParallelPathsRecurrence.lean) (`parallelPathPolyB_one`, `parallelPathPolyB_two`, `parallelPathPolyB_add_two`).

## Source & Attribution

- **Title**: *The Flood Polynomial of a Graph*
- **Author(s)**: Karin R. Saoub, Michael Weselcouch, Trey Wilhoit, Jackson Wills
- **Copyright**: Copyright © 2025 Karin R. Saoub, Michael Weselcouch, Trey Wilhoit, Jackson Wills (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.04233 (`arXiv:2504.04233v1`, submitted `2025-04-05`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations live strictly inside `namespace Papers.arxiv_2504_04233`.
- **Coverage**: Formalizes every definition, proposition, lemma, theorem, corollary, and concrete example across Sections 2–5 of `arXiv:2504.04233v1` (up to `\end{document}` in `main.tex`), as well as the positive divisibility statement and $(m, n) = (3, 9)$ non-existence theorem in Section 6 (Question 6.2). Open research questions in Section 6 whose answers remain open in the source paper (Questions 6.1, general 6.2, 6.3, and 6.4) are left unformalized as open problems.
- **Domain guards**: Standard tacit finiteness/non-degeneracy hypotheses in the informal text are made explicit where needed (`1 ≤ n` for path evaluations, `3 ≤ n` for cycle graphs and tick graphs, `2 ≤ n` for the triangle-mosaic distance-4 characterization, and `1 ≤ s` for centipede graphs). Proof-step discrepancies in Section 4.1.2 (Lemma 4.10) and Section 5.2 (Theorem 5.5 when $\alpha_1 = 1$) are recorded with compiling witnesses in `## Formalization Notes`.

## Module Overview

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| [`Compositions.lean`](Papers/arxiv_2504_04233/Compositions.lean) | Sec. 2.1 | Descent sets `compDescentFinset`, `compOfSubsetIcc`, bijection `compDescentEquiv`, partition equivalence `CompHasPartition` |
| [`Basic.lean`](Papers/arxiv_2504_04233/Basic.lean) | Sec. 2.3 | `cascadeStep`, `cascadeSeq`, `cascadeClosure`, `IsFloodingCascadeSet`, `IsMinimalFloodingCascadeSet`, finite `2 × 4` and `K_6` examples |
| [`FloodPolynomial.lean`](Papers/arxiv_2504_04233/FloodPolynomial.lean) | Sec. 2.3–2.4 | `floodFinsets`, `floodPolynomial`, coefficient bounds, degree/monicity, `eval 1`, disjoint union `⊕g` and `sigmaGraph` multiplicativity, `O_4` & `P_5` examples |
| [`LeavesAndTriggers.lean`](Papers/arxiv_2504_04233/LeavesAndTriggers.lean) | Sec. 3, 3.1, 3.2 | Vertex & flood-set invariance, `P_2` vs `P_1 ⊕ P_1`, `P_8` vs `P_4 ⊕ O_4`, isolated/leaf count from $c_{n-1}$, `IsTrigger` count from $c_{n-2}$, `IsFreeVertex` & $(x + 1)^{|\mathcal{S}|} \mid F_G(x)$ |
| [`Paths.lean`](Papers/arxiv_2504_04233/Paths.lean) | Sec. 4.1, 4.1.1 | Parallel path property (`HasParallelPathProperty`), `P_n` characterization (`HasPathFloodProperty`), `floodFibPoly`, `Nat.fib` evaluation |
| [`ParallelPathsCore.lean`](Papers/arxiv_2504_04233/ParallelPathsCore.lean) | Sec. 4.1.2 | Flooding iff on `rectGridGraph 2 n`, `A_n(x)`, `B_n(x)`, $F_{P_{2, n}} = A_n - B_n$, recurrence for $A_n(x)$ |
| [`ParallelPathsRecurrence.lean`](Papers/arxiv_2504_04233/ParallelPathsRecurrence.lean) | Sec. 4.1.2 | Recurrence for $B_n(x)$, Jacobsthal identity $3 B_n(1) = 2(2^n - (-1)^n)$, `3 × 8` non-flooding counterexample |
| [`Cycles.lean`](Papers/arxiv_2504_04233/Cycles.lean) | Sec. 4.2 | Cycle triggers, complement-independence bijection, `O_n` recurrence, `floodLucasPoly`, `Nat.lucas`, `merrifieldSimmonsIndex` |
| [`TriangleMosaic.lean`](Papers/arxiv_2504_04233/TriangleMosaic.lean) | Ex. 2.11, Sec. 4.3 | `triangleMosaicGraph`, `diam T_n = n / 2`, distance-4 flooding iff, `COMP(n, 4)` polynomial formula |
| [`LeafReduction.lean`](Papers/arxiv_2504_04233/LeafReduction.lean) | Sec. 5, 5.1 | `leafReducedGraph`, Lemma 5.1 (general and exact-leaf-count forms), $F_{P_{2n}} = F_{P_n} F_{O_n}$, $f_{2n} = f_n L_n$ |
| [`Centipedes.lean`](Papers/arxiv_2504_04233/Centipedes.lean) | Sec. 5.2 | `centipedeGraph`, inductive leaf reduction, Theorem 5.5 (product and `sigmaGraph` forms), partition & Fibonacci corollaries |
| [`Ticks.lean`](Papers/arxiv_2504_04233/Ticks.lean) | Sec. 5.3 | `tickGraph`, reduction to `P_3 ⊕ CEN_α`, Theorem 5.8, partition, Fibonacci, and `P_3 · CEN_β` corollaries |
| [`OpenQuestions.lean`](Papers/arxiv_2504_04233/OpenQuestions.lean) | Sec. 6, Formalization notes | Path polynomial divisibility, $(m, n) = (3, 9)$ non-existence theorem, and compiling formalization notes witnesses for Sections 4.1.2 and 5.2 |
