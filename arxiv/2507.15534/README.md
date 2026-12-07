# Complete Classification of Directed Quantum Graphs on $M_2$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record localized mathematical discrepancies identified in the compiled LaTeX source of Nina Kiefer and Björn Schäfer, *"Complete Classification of Directed Quantum Graphs on $M_2$"* (`arXiv:2507.15534v2`), during formalization in Lean 4. Every item below is accompanied by a compiling Lean counterexample on genuine mathematical carriers satisfying all standing assumptions of the paper, together with a proved amended statement.

---

### 1. Missing Normalization Condition $\psi(1) = 1$ in Proposition 2.1

- **Source location**: `Chapter/2_preliminaries.tex`, Proposition 2.1 (`\label{pre::prop:delta_form_versus_mm*=Id}`, lines 23–35).
- **Compiled statement**: Following the definition on line 19 that a faithful positive functional $\psi$ on $B$ is a *$\delta$-form* if $\psi(1) = 1$ and $m m^\ast = \delta^2 \mathrm{Id}_B$ ($\delta \ge 0$), Proposition 2.1 states:
  > *"In particular, $\psi$ is a $\delta$-form if and only if we have $m m^\ast = \mathrm{Id}_n$ with respect to the faithful positive functional $\psi' := \delta^2 \psi$."*
- **Note**: Rescaling $\psi$ to $\psi' = \delta^2 \psi$ multiplies $m^\ast$ by $\delta^{-2}$ and hence turns $m m^\ast = \delta^2 \mathrm{Id}_n$ into $m m^\ast = \mathrm{Id}_n$, but it does not enforce the unitality condition $\psi(1) = 1$. For instance, on $M_2(\mathbb{C})$ with $\delta = 1$, the functional $\tau = 2 \mathrm{Tr}$ satisfies $m m^\ast = \mathrm{Id}_2$ (so $(M_2(\mathbb{C}), 1^2 \tau)$ is a quantum set), yet $\tau(\mathrm{I}_2) = 4 \neq 1$, so $\tau$ is not a $1$-form.
- **Lean counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2507_15534.not_isDeltaForm_tauM2_one` in [`M2QuantumSets.lean`](Papers/arxiv_2507_15534/M2QuantumSets.lean) proves `IsQuantumSet (((1 ^ 2 : ℝ) : ℂ) • tauM2)` while `¬ IsDeltaForm tauM2 tauM2_isFaithfulPosFunctional 1`.
  - Amended statement: `Papers.arxiv_2507_15534.isDeltaForm_iff_isQuantumSet_smul` in [`QuantumSetDefs.lean`](Papers/arxiv_2507_15534/QuantumSetDefs.lean) proves for all `δ : ℝ` that `IsDeltaForm ψ hψ δ` holds if and only if $\psi(1) = 1$, $0 \le \delta$, and $(M_n(\mathbb{C}), \delta^2 \psi)$ is a quantum set.

---

### 2. Opposite-Algebra Flip $\sigma$ Printed as Identity in Definition 2.11

- **Source location**: `Chapter/2_preliminaries.tex`, Definition 2.11 (`\label{pre::def:GNS-KMS-undirected_quantum_graphs}`, lines 377–399).
- **Compiled statement**: Item (2) of Definition 2.11 characterizes GNS-undirectedness by $\sigma(P) = P$ and $P = (\sigma_z \otimes \sigma_z)(P)$ for all $z \in \mathbb{C}$, and KMS-undirectedness by $\sigma(P) = P$, where $\sigma$ is defined on lines 383–385 by
  $$\sigma(x \otimes y) = x \otimes y \qquad (x, y \in M_n).$$
- **Note**: With $\sigma(x \otimes y) = x \otimes y$, $\sigma$ is the identity map on $M_n \otimes M_n^{\mathrm{op}}$, so $\sigma(P) = P$ holds for every quantum edge projection $P$. On $(M_2(\mathbb{C}), \tau)$ (where $\rho = 2 \mathrm{I}_2$ and $\sigma_z = \mathrm{Id}$), the directed one-edge quantum graph with edge space $S = \mathbb{C} e_{12}$ satisfies $\sigma(P) = P$ and $(\sigma_z \otimes \sigma_z)(P) = P$ for all $z \in \mathbb{C}$ under this formula, even though $S \neq S^\ast$. The intended map on $M_n \otimes M_n^{\mathrm{op}}$ is the $\mathbb{C}$-linear opposite-algebra tensor flip $\sigma(a \otimes b^{\mathrm{op}}) = b \otimes a^{\mathrm{op}}$ (`opFlipLinearEquiv`), which swaps the two tensor factors in Proposition 2.7 (`P_S ↦ P_{S^\ast}`) and agrees with $a \otimes b^{\mathrm{op}} \mapsto b^\ast \otimes (a^\ast)^{\mathrm{op}}$ on self-adjoint tensors $P^\ast = P$ while remaining $\mathbb{C}$-linear on all of $M_n \otimes_{\mathbb{C}} M_n^{\mathrm{op}}$.
- **Lean counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2507_15534.not_kmsUndirected_of_id_sigma_counterexample` in [`QuantumGraphProps.lean`](Papers/arxiv_2507_15534/QuantumGraphProps.lean) exhibits the quantum set $(M_2(\mathbb{C}), \tau)$ and $S = \mathrm{span}\{e_{01}\}$ where `LinearMap.id P = P` holds for the edge projection $P$ while `¬ IsKMSUndirectedEdgeSpace S`.
  - Amended statement: `Papers.arxiv_2507_15534.IsKMSUndirectedEdgeProj` and `Papers.arxiv_2507_15534.isKMSUndirectedEdgeSpace_iff_isKMSUndirectedEdgeProj` in [`QuantumGraphProps.lean`](Papers/arxiv_2507_15534/QuantumGraphProps.lean) use the $\mathbb{C}$-linear opposite-algebra tensor flip `opFlipLinearEquiv` ($a \otimes b^{\mathrm{op}} \mapsto b \otimes a^{\mathrm{op}}$) and prove the full three-way equivalence with $S = S^\ast$ and $A = A^{\ast_{\mathrm{KMS}}}$.

---

### 3. Omitted Loopfree/Reflexive Hypothesis in Remark 5.4

- **Source location**: `Chapter/5_tracial_1edge.tex`, Remark 5.4 (lines 432–444).
- **Compiled statement**:
  > *"As a special case we retain from Theorem \ref{t1e::thm:classification_of_1te_qgraphs} a classification of all undirected quantum graphs on $(M_2, \tau)$. Up to isomorphism there are exactly two (GNS-/KMS-)undirected quantum graphs on $(M_2, \tau)$: the trivial quantum graph $\mathcal{G}^{(1A)}$ and the quantum graph $\mathcal{G}^{(1B)}_{0,0}$..."*
- **Note**: Theorem 5.2 classifies *all* one-edge quantum graphs on $(M_2, \tau)$, without assuming reflexivity or loopfreeness. By Proposition 5.3, $\mathcal{G}^{(1B)}_{\alpha,\beta}$ is undirected whenever $\beta = 0$ and $\alpha \in \mathbb{R}$ (with canonical representative $\alpha \ge 0$), whereas loopfreeness additionally requires $\alpha = 0$. Consequently, for every $\alpha > 0$ (such as $\alpha = 1$), $\mathcal{G}^{(1B)}_{\alpha,0}$ is a non-loopfree, non-reflexive undirected one-edge quantum graph on $(M_2, \tau)$ that is not isomorphic to $\mathcal{G}^{(1A)}$ or $\mathcal{G}^{(1B)}_{0,0}$. The two-graph list (matching Matsuda [Theorem 3.1] and Gromada [Theorem 3.11], which work with reflexive or loopfree quantum graphs) holds once the quantum graph is restricted to be reflexive or loopfree.
- **Lean counterexample & amended theorems**:
  - Counterexample: `Papers.arxiv_2507_15534.edgeSpace1B_one_zero_undirected_not_iso_1A_or_zero` in [`TracialOneEdge.lean`](Papers/arxiv_2507_15534/TracialOneEdge.lean) proves that `edgeSpace1B 1 0` has $1$ quantum edge and is both KMS- and GNS-undirected, yet is isomorphic to neither `edgeSpace1A` nor `edgeSpace1B 0 0`.
  - Amended statements: `Papers.arxiv_2507_15534.classification_tracial_undirected_one_edge` (the infinite family $\mathcal{G}^{(1A)} \sqcup \{\mathcal{G}^{(1B)}_{r,0} : r \ge 0\}$) and `Papers.arxiv_2507_15534.classification_tracial_undirected_refl_or_loopfree_one_edge` (the two-graph classification $\{\mathcal{G}^{(1A)}, \mathcal{G}^{(1B)}_{0,0}\}$ under the reflexive-or-loopfree hypothesis) in [`TracialOneEdge.lean`](Papers/arxiv_2507_15534/TracialOneEdge.lean).

---

### 4. $\mathrm{SO}(2)$ vs. $\mathrm{SO}(3)$ Block and Phase Condition in $J^{(2)}$ in Lemma 6.1, Theorem 6.2, and Table 1

- **Source location**: `Chapter/6_tracial_2edges.tex`, Lemma 6.1 (`\label{t2e::lemma:classification_of_planes_V}`, lines 12–43) and Theorem 6.2 (`\label{t2e::thm:classification_of_t2e_qgraphs}`, lines 229–246); `Chapter/9_complete_classification.tex`, Table 1 (lines 80–89).
- **Compiled statement**:
  1. Line 30 of Lemma 6.1 writes `holds for some R \in \SO(2)` in the $3 \times 3$ lower-right block of $\mathrm{diag}(1, R) \in M_4(\mathbb{C})$.
  2. Display `\eqref{tra::eq:J^(2)}` (lines 34–35) and Table 1 (lines 80–89) define $J^{(2)}$ when $\beta = 0$ by:
     $$\beta = 0, \frac{\gamma}{\delta} \neq \pm i \implies \arg(\gamma) \in [0,\pi),\; \arg(\delta) = \arg(\gamma) + \pi,\; |\delta| \le |\gamma|,$$
     $$\beta = 0, \frac{\gamma}{\delta} = \pm i \implies \gamma \in [0,\infty),\; \arg(\delta) = \arg(\gamma) + \pi,\; |\delta| \le \gamma.$$
- **Note**:
  1. As used throughout the proof of Lemma 6.1 (lines 67, 100, 111, 182) and in Theorem 6.2 (line 258), $R$ acts on $\mathbb{C}^3$ and belongs to $\mathrm{SO}(3)$ rather than $\mathrm{SO}(2)$.
  2. In the $\beta = 0$ branch, the stabilizer in $\mathrm{SO}(3)$ of $(0, 1, 0, 0)^T$ acts on $(\gamma, \delta)^T \in \mathbb{C}^2$ via $Q \in \mathrm{O}(2)$ with $\det Q = \pm 1$. When $|\gamma| = |\delta| > 0$ and $\gamma / \delta = \pm i$ (for example $(\beta, \gamma, \delta) = (0, 1, i)$, giving $V^{(2)}_{0,1,i} = \mathrm{span}\{e_2, e_1 + e_3 + i e_4\}$), every $Q \in \mathrm{O}(2)$ maps $(1, i)^T$ to $e^{i\theta}(1, \pm i)^T$, whose components have argument difference $\pm \frac{\pi}{2}$ rather than $\pi$. Thus $\arg(\delta) = \arg(\gamma) + \pi$ can never be satisfied on the $\mathrm{O}(2)$-orbit of $(1, i)^T$. Moreover, at $\gamma = \delta = 0$ (which represents the reflexive undirected graph $\mathcal{G}^{(2)}_{0,0,0}$), $\gamma/\delta$ is undefined ($0/0$) and $\arg(0) = 0$ does not satisfy $\arg(\delta) = \arg(\gamma) + \pi$ under the standard convention $\arg(0) \in (-\pi, \pi]$.
- **Lean counterexamples & amended theorems**:
  - Counterexamples: `Papers.arxiv_2507_15534.not_exists_inPaperLiteralIndexSet2_pauliSpace2_zero_one_I` and `not_exists_inPaperLiteralIndexSet2_pauliSpace2_zero` in [`TracialPauliSpaces.lean`](Papers/arxiv_2507_15534/TracialPauliSpaces.lean), together with their quantum-graph lifts `not_exists_paperLiteralIndexSet2_iso_edgeSpace2_zero_one_I` and `not_exists_paperLiteralIndexSet2_iso_edgeSpace2_zero` in [`TracialTwoEdges.lean`](Papers/arxiv_2507_15534/TracialTwoEdges.lean), prove that neither $\mathcal{G}^{(2)}_{0,1,i}$ nor $\mathcal{G}^{(2)}_{0,0,0}$ is isomorphic to any $\mathcal{G}^{(2)}_{\beta,\gamma,\delta}$ in the literal printed index set.
  - Amended statements: `Papers.arxiv_2507_15534.InIndexSet2` and `classification_of_planes_C4_so3` in [`TracialPauliSpaces.lean`](Papers/arxiv_2507_15534/TracialPauliSpaces.lean), and `classification_tracial_nonloopfree_two_edges` in [`TracialTwoEdges.lean`](Papers/arxiv_2507_15534/TracialTwoEdges.lean), formulate the division-free $\beta = 0$ conditions: $\delta = 0$ with $\gamma = 0$ or $\arg(\gamma) \in [0,\pi)$; or $\delta \neq 0$ with either $|\delta| < |\gamma|$ and $\delta = -(|\delta|/|\gamma|)\gamma$ ($\arg(\gamma) \in [0,\pi)$), or $|\delta| = |\gamma|$ with $\delta = -\gamma$ ($\arg(\gamma) \in [0,\pi)$) or $\delta = i\gamma$ ($\gamma > 0$).

---

### 5. Off-Diagonal Entries of $A^{(2)}_{\beta,0,0}$ in Remark 6.4

- **Source location**: `Chapter/6_tracial_2edges.tex`, Remark 6.4 (lines 450–461).
- **Compiled statement**: For $\mathcal{G}^{(2)}_{\beta,0,0}$ with $\beta \in [0, 1]$, Remark 6.4 prints
  $$A_{\beta,0,0}^{(2)} = \begin{pmatrix} 1 & 0 & 0 & \frac{1+\beta}{1-\beta} \\ 0 & 1 & 1 & 0 \\ 0 & 1 & 1 & 0 \\ \frac{1-\beta}{1+\beta} & 0 & 0 & 1 \end{pmatrix}.$$
- **Note**: Substituting $\gamma = \delta = 0$ into Proposition 6.3 (lines 287–307) gives $c_1 = 1 + \beta^2$ and $c_2 = 1$, so the true quantum adjacency matrix is
  $$A_{\beta,0,0}^{(2)} = \begin{pmatrix} 1 & 0 & 0 & \frac{(1+\beta)^2}{1+\beta^2} \\ 0 & 1 & \frac{1-\beta^2}{1+\beta^2} & 0 \\ 0 & \frac{1-\beta^2}{1+\beta^2} & 1 & 0 \\ \frac{(1-\beta)^2}{1+\beta^2} & 0 & 0 & 1 \end{pmatrix}.$$
  The printed matrix omits the squares in the $(1,4)$ and $(4,1)$ numerators, replaces $1 + \beta^2$ by $1 \mp \beta$ (which also divides by zero at the endpoint $\beta = 1 \in [0, 1]$), and prints $1$ instead of $\frac{1-\beta^2}{1+\beta^2}$ in the $(2,3)$ and $(3,2)$ entries.
- **Lean counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2507_15534.adjMat2Explicit_half_ne_remark` in [`TracialTwoEdges.lean`](Papers/arxiv_2507_15534/TracialTwoEdges.lean) proves the matrix inequality `adjMat2Explicit (1/2) 0 0 ≠ <Remark 6.4 matrix>` via the `(1, 2)` entry ($\frac{3}{5} \neq 1$).
  - Amended formula: `Papers.arxiv_2507_15534.adjMat2Explicit_zero_zero` in [`TracialTwoEdges.lean`](Papers/arxiv_2507_15534/TracialTwoEdges.lean) establishes the exact matrix entries for all $\beta \in \mathbb{R}$ (which at $\beta = 1/2$ evaluate to $\frac{9}{5}$ in `(0, 3)`, $\frac{1}{5}$ in `(3, 0)`, and $\frac{3}{5}$ in `(1, 2)` and `(2, 1)`).

---

### 6. Spectral Scaling Factor $c^{-1}$ vs. $c$ in Proposition 7.3

- **Source location**: `Chapter/7_nontracial_1edge.tex`, Proposition 7.3 (`\label{ntg::prop:qgraph_G_alpha_on_(M2,psi_q)_with_one_edge}`, lines 146–179).
- **Compiled statement**: After writing $A_\alpha^{(q,1B)} = c^{-1} \mathrm{diag}(\dots)$ on line 158 where $c = \frac{1}{1+q^2}(q^2 |\alpha + q^{-2}|^2 + |\alpha - 1|^2) > 0$, line 171 states that the spectrum of $A_\alpha^{(q,1B)}$ is
  $$c \left\{ |\alpha+q^{-2}|^2,\; (\alpha+q^{-2})\overline{(\alpha-1)},\; \overline{(\alpha+q^{-2})}(\alpha-1),\; |\alpha-1|^2 \right\}.$$
- **Note**: Because $A_\alpha^{(q,1B)}$ is diagonal with prefactor $c^{-1}$, its eigenvalues are scaled by $c^{-1}$, not $c$. Whenever $c \neq 1$ (for example $q = 1/2$ and $\alpha = 0$, where $c = \frac{1}{1+(1/2)^2}((1/2)^2 \cdot 4^2 + 1) = 4$), $c |\alpha + q^{-2}|^2 = 64$ is not in the spectrum of $A_0^{(1/2, 1B)}$ (whose actual eigenvalues are $\{4, -1, 1/4\}$ rather than $\{64, -16, 4\}$).
- **Lean counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2507_15534.spectrum_edgeSpaceQ1B_ne_paper_c_smul` in [`NontracialOneEdge.lean`](Papers/arxiv_2507_15534/NontracialOneEdge.lean) proves that at $q = 1/2$ and $\alpha = 0$, the spectrum of `edgeSpaceToAdjMatrix` for `edgeSpaceQ1B` does not equal the $c$-scaled set.
  - Amended statement: `Papers.arxiv_2507_15534.spectrum_edgeSpaceQ1B` in [`NontracialOneEdge.lean`](Papers/arxiv_2507_15534/NontracialOneEdge.lean) proves the exact $c^{-1}$-scaled four-element spectrum for all $q > 0$ and $\alpha \in \mathbb{C}$.

---

### 7. Prefactor and Row-4 Exponents in Remark 7.5

- **Source location**: `Chapter/7_nontracial_1edge.tex`, Remark 7.5 (`\label{ntg::rmk:KMS-undirected_qgraphs_with_one_edge_on_(M2,psi_q)}`, lines 392–409).
- **Compiled statement**: Specializing $A^{(q,1C)}_{\alpha,\beta,\gamma}$ to $\alpha = 0$, $\beta = 0$, and $\gamma \ge 0$, Remark 7.5 prints:
  1. Line 396: `A_{0,0,\gamma}^{(q,1)} = c \begin{pmatrix} ... \end{pmatrix}` with prefactor $c$ instead of $c^{-1}$.
  2. Line 406: row 4 of the simplified matrix as `(q^{-1}, -q^{\frac{1}{2}}\gamma, -q^{\frac{1}{2}}\gamma, \gamma^2)`.
- **Note**: From Proposition 7.4 (`7_nontracial_1edge.tex`, lines 255 and 259) with $\alpha_+ = q^{-2}\gamma$, $\alpha_- = -\gamma$, $\beta_+ = \beta_- = 1$, and $c = \frac{1}{1+q^2}((q^{-2}+1)\gamma^2 + 2q)$, the overall prefactor is $c^{-1}$ (as printed on line 402), and entries $(4, 2)$ and $(4, 3)$ (0-indexed `(3, 1)` and `(3, 2)`) are $q^{-\frac{1}{2}} \beta_- \overline{\alpha_-} = -q^{-\frac{1}{2}}\gamma$ and $q^{-\frac{1}{2}} \beta_- \alpha_- = -q^{-\frac{1}{2}}\gamma$, not $-q^{\frac{1}{2}}\gamma$.
- **Lean counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2507_15534.adjKroneckerMatrix_edgeSpaceQ1C_zero_zero_ne_remark` in [`NontracialLoopfree.lean`](Papers/arxiv_2507_15534/NontracialLoopfree.lean) witnesses at $q = 1/4$ and $\gamma = 1$ (where $c = 280/17$) both discrepancies: entry `(0, 3)` is $\frac{17}{1120} \neq \frac{70}{17}$, and entries `(3, 1)` and `(3, 2)` equal $-\frac{17}{140} \neq -\frac{17}{560}$.
  - Amended statement: `Papers.arxiv_2507_15534.adjKroneckerMatrix_edgeSpaceQ1C_zero_zero` in [`NontracialLoopfree.lean`](Papers/arxiv_2507_15534/NontracialLoopfree.lean) establishes the exact simplified $4 \times 4$ matrix formula for all $q > 0$ and $\gamma \in \mathbb{R}$.

---

### 8. Parameter Conditions and $(3,1)$ Entry of $A^{(q,1C)}_{0,\beta,\gamma}$ in Theorem 1.2

- **Source location**: `Chapter/1_introduction.tex`, Theorem 1.2(1)(b) (lines 78–91).
- **Compiled statement**: For $\mathcal{G}^{(q,1C)}_{0,\beta,\gamma}$ with $\beta \in [-1, 1]$ and $\gamma \in \mathbb{C}$, Theorem 1.2(1)(b) states:
  1. Lines 80–81:
     $$|\beta| < 1 \implies \gamma \ge 0, \qquad |\beta| = 1 \implies \mathrm{arg}(\gamma) \in [0, \pi).$$
  2. Line 88: the $(3,1)$ entry of $A^{(q,1C)}_{0,\beta,\gamma}$ is printed as $c^{-1} q^{\frac{3}{2}} \beta_- \overline{\gamma}$.
- **Note**:
  1. The parameter conditions for $|\beta| < 1$ and $|\beta| = 1$ are transposed relative to Lemma 7.1 (`7_nontracial_1edge.tex`, lines 43–45) and Table 2 (`9_complete_classification.tex`, lines 144 and 146). When $|\beta| = 1$ (e.g. $\beta = 1$), the $\mathrm{SO}(2)$ stabilizer acts on $\gamma$ by the full circle $S^1$, so $\gamma$ can be rotated to $[0, \infty)$ (making $\mathcal{G}^{(q,1C)}_{0,1,i}$ isomorphic to $\mathcal{G}^{(q,1C)}_{0,1,1}$, violating uniqueness under $\arg(\gamma) \in [0,\pi)$). Conversely, when $|\beta| < 1$ (e.g. $\beta = 0$), the stabilizer is $\{\pm \mathrm{I}_2\}$, so $\gamma$ can only be normalized to $\arg(\gamma) \in [0, \pi)$ (and $\mathcal{G}^{(q,1C)}_{0,0,i}$ is not isomorphic to any $\mathcal{G}^{(q,1C)}_{0,\beta',\gamma'}$ with $\gamma' \ge 0$).
  2. In the Kronecker product $\rho_q^{-1/4} T \rho_q^{1/4} \otimes \overline{\rho_q^{-1/4} T \rho_q^{1/4}}$ computed in Proposition 7.4 (`7_nontracial_1edge.tex`, line 258), the $(3,1)$ entry is $c^{-1} q^{-\frac{5}{2}} \beta_- \overline{\gamma}$, not $c^{-1} q^{\frac{3}{2}} \beta_- \overline{\gamma}$.
- **Lean counterexamples & amended theorems**:
  - Counterexamples: `Papers.arxiv_2507_15534.iso_edgeSpaceQ1C_zero_one_one_I` and `not_exists_nonneg_iso_edgeSpaceQ1C_zero_zero_I` in [`NontracialLoopfree.lean`](Papers/arxiv_2507_15534/NontracialLoopfree.lean) disprove both directions of the swapped $|\beta| < 1$ / $|\beta| = 1$ condition; `adjKroneckerMatrix_span_genMatQ1C_zero_entry_two_zero_ne` proves at $q = 1/4, \beta = 0, \gamma = 1$ (where $c = 280/17$) that the `(2, 0)` entry (0-indexed) of the Kronecker adjacency matrix is $\frac{68}{35} \neq \frac{17}{2240}$.
  - Amended statements: `Papers.arxiv_2507_15534.adjMatQ1CExplicit_zero_apply_two_zero` and `Papers.arxiv_2507_15534.classification_loopfree_nontracial_M2` in [`NontracialLoopfree.lean`](Papers/arxiv_2507_15534/NontracialLoopfree.lean).

---

### 9. Omitted Degenerate Branch $e_4 \in V^{(q)}$ ($\sigma_3^{(q)} \in S$) in Lemma 8.1, Theorem 8.2, and Table 2

- **Source location**: `Chapter/8_nontracial_2edges.tex`, Lemma 8.1 (`\label{ntg::lemma:2edges_plane_classification}`, lines 9–41) and Theorem 8.2 (`\label{ntg::thm:classification_of_nontracial_qgraphs_with_two_edges}`, lines 180–193); `Chapter/9_complete_classification.tex`, Table 2 (lines 153–170).
- **Compiled statement**: Lemma 8.1 asserts that every plane $V \subset \mathbb{C}^4$ with $V \not\perp e_1$ can be transformed by $\mathrm{diag}(1, R, 1)$ ($R \in \mathrm{SO}(2)$) into
  $$V^{(q,2)}_{\alpha,\beta,\gamma,\delta} = \mathrm{span} \left\{ \begin{pmatrix} 0 \\ 1 \\ i\beta \\ \delta \end{pmatrix},\; \begin{pmatrix} 1 \\ i\alpha\beta - \gamma\overline{\delta} \\ \alpha \\ \gamma \end{pmatrix} \right\}$$
  for unique $(\alpha, \beta, \gamma, \delta) \in J^{(q,2)}$, and Theorem 8.2 / Table 2 state that every non-loopfree two-edge quantum graph on $(M_2, \psi_q)$ ($q \in (0, 1)$) is isomorphic to a unique $\mathcal{G}^{(q,2)}_{\alpha,\beta,\gamma,\delta}$.
- **Note**: In the proof of Lemma 8.1 (line 47), the unique line $V \cap e_1^\perp$ is written as $\mathrm{span}\{(0, v_1, v_2, v_3)^T\}$ and Lemma 4.2 is applied to $(v_1, v_2)^T$, which implicitly requires $(v_1, v_2) \neq (0, 0)$. When $(v_1, v_2) = (0, 0)$—that is, when $e_4 \in V$, or equivalently $\sigma_3^{(q)} \in S$—every $\mathrm{diag}(1, R, 1)$ ($R \in \mathrm{SO}(2)$) fixes $e_4$ and maps $\mathrm{span}\{e_2, e_3\}$ to itself, so no such plane lies in the $\mathrm{SO}(2)$-orbit of any $V^{(q,2)}_{\alpha,\beta,\gamma,\delta}$ (whose $e_1^\perp$-line always has nonzero $(e_2, e_3)$-projection $(1, i\beta)$). This omits two disjoint families of non-loopfree two-edge quantum graphs on $(M_2, \psi_q)$:
  1. The diagonal quantum graph $\mathcal{G}^{(q,2)}_{\mathrm{diag}}$ with $V^{(q,2)}_{\mathrm{diag}} = \mathrm{span}\{e_1, e_4\}$ and edge space $S^{(q,2)}_{\mathrm{diag}} = \mathrm{span}\{\mathrm{I}_2, \sigma_3^{(q)}\} = \mathrm{span}\{e_{11}, e_{22}\}$, which is both reflexive and GNS-undirected (in fact, it is the unique GNS-undirected non-loopfree two-edge quantum graph on $(M_2, \psi_q)$).
  2. The family $\mathcal{G}^{(q,2)}_{\mathrm{diagOff}}(\kappa, \beta)$ with canonical index domain `InIndexSetQ2DiagOff` ($\kappa \neq 0$, $\beta \in [-1, 1]$, where $\beta = \pm 1 \implies \kappa \in (0, \infty)$ and $\beta \in (-1, 1) \implies \arg(\kappa) \in [0, \pi)$), $V^{(q,2)}_{\mathrm{diagOff}}(\kappa, \beta) = \mathrm{span}\{e_4, e_1 + \kappa(e_2 + i\beta e_3)\}$, and edge space
     $$S^{(q,2)}_{\mathrm{diagOff}}(\kappa, \beta) = \mathrm{span}\left\{ \sigma_3^{(q)},\; \begin{pmatrix} 1 & \kappa(1+\beta) \\ \kappa(1-\beta) & 1 \end{pmatrix} \right\},$$
     which is neither reflexive nor GNS-undirected; for arbitrary $\kappa \neq 0$ and $\beta \in \mathbb{R}$, it is KMS-undirected if and only if $\beta = 0$ and $\kappa \in \mathbb{R} \setminus \{0\}$ (which on the canonical domain `InIndexSetQ2DiagOff` specializes to $\beta = 0$ and $\kappa > 0$).
- **Lean counterexamples & amended theorems**:
  - Counterexamples: `Papers.arxiv_2507_15534.not_exists_qPauliSpace2_for_qPauliSpace2Diag` in [`NontracialPauliSpaces.lean`](Papers/arxiv_2507_15534/NontracialPauliSpaces.lean) and `Papers.arxiv_2507_15534.not_exists_iso_edgeSpaceQ2_for_edgeSpaceQ2Diag` in [`NontracialTwoEdges.lean`](Papers/arxiv_2507_15534/NontracialTwoEdges.lean) prove that `edgeSpaceQ2Diag hq0` has $2$ quantum edges, is non-loopfree (and reflexive and GNS-undirected), and is not isomorphic to `edgeSpaceQ2 hq0 α β γ δ` for any $\alpha, \beta, \gamma, \delta \in \mathbb{C}$.
  - Amended statements: `Papers.arxiv_2507_15534.classification_of_planes_C4_so2_complete` in [`NontracialPauliSpaces.lean`](Papers/arxiv_2507_15534/NontracialPauliSpaces.lean), together with `classification_nontracial_nonloopfree_two_edges`, `classification_nontracial_reflexive_two_edges`, and `complete_classification_nontracial_M2` in [`NontracialTwoEdges.lean`](Papers/arxiv_2507_15534/NontracialTwoEdges.lean), establish the complete trichotomy ($\mathcal{G}^{(q,2)}_{\mathrm{diag}}$, $\mathcal{G}^{(q,2)}_{\mathrm{diagOff}}(\kappa, \beta)$, and $\mathcal{G}^{(q,2)}_{\alpha,\beta,\gamma,\delta}$) and characterize reflexivity, KMS-undirectedness, and GNS-undirectedness on every branch.

## Source & Attribution

- **Title**: *Complete Classification of Directed Quantum Graphs on $M_2$*
- **Author(s)**: Nina Kiefer, Björn Schäfer
- **Copyright**: Copyright © 2025 Nina Kiefer, Björn Schäfer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.15534 (`arXiv:2507.15534v2`); DOI: https://doi.org/10.1007/s11005-026-02052-0
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2507.15534v2`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

This directory contains a Lean 4 formalization of Nina Kiefer and Björn Schäfer's paper *"Complete Classification of Directed Quantum Graphs on $M_2$"* (`arXiv:2507.15534v2`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero external megatheorems, and zero conditional or open-conjecture hypotheses.

All declarations live inside `namespace Papers.arxiv_2507_15534` and are stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Matrix (Fin n) (Fin n) ℂ`, `(Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ`, `B ⊗[ℂ] B`, `B ⊗[ℂ] Bᵐᵒᵖ`, `IsStarProjection`, `Matrix.PosDef.rpow`, `Matrix.orthogonalGroup`, `Matrix.specialOrthogonalGroup`, `Matrix.unitaryGroup`, `TauCeti.pauli`, `TauCeti.pauliRotationHom`, `TauCeti.Algebra.CentralSimple.SkolemNoether`, `EuclideanSpace ℂ (Fin d)`, `OnePoint ℂ`, `Matrix.kroneckerMap`, and `spectrum ℂ`).

Every compiled definition, lemma, proposition, theorem, example, remark, and summary table in Sections 1–9 of `arXiv:2507.15534v2` is formalized. Nine localized statement discrepancies found in the preprint during formalization are proved false by explicit compiling Lean counterexamples on genuine carriers and repaired with sharp, fully proved statements; see `## Formalization Notes` for the complete list.

## Section-to-Module Mapping

| Paper Section / Results | Lean Module(s) | Key Formalized Declarations |
|:--- |:--- |:--- |
| **Section 2.2** — Quantum sets, GNS comultiplication, $\delta$-forms, quantum sets on $M_2$, automorphism groups (Props 2.1–2.3) | [`QuantumSetDefs.lean`](Papers/arxiv_2507_15534/QuantumSetDefs.lean), [`M2QuantumSets.lean`](Papers/arxiv_2507_15534/M2QuantumSets.lean) | `IsFaithfulPosFunctional`, `comul`, `IsQuantumSet`, `IsDeltaForm`, `isDeltaForm_iff_isQuantumSet_smul`, `psiQ`, `tauM2`, `existsUnique_psiQ_unitaryEquiv`, `pauliMat`, `quantumSetAutTauEquivSO3`, `quantumSetAutPsiQEquivSO2` |
| **Sections 2.3–2.4** — Quantum edge spaces, adjacency matrices, projections, reflexivity, loopfreeness, KMS/GNS-undirectedness (Def 2.4–2.13, Props 2.5–2.12) | [`QuantumEdgeCorrespondences.lean`](Papers/arxiv_2507_15534/QuantumEdgeCorrespondences.lean), [`QuantumGraphProps.lean`](Papers/arxiv_2507_15534/QuantumGraphProps.lean) | `IsBimoduleEdgeSpace`, `IsQuantumAdjMatrix`, `IsQuantumEdgeProj`, `numQuantumEdges`, `edgeSpaceEquivAdjMatrix`, `edgeSpaceEquivEdgeProj`, `adjKroneckerMatrix`, `spectrum_edgeSpaceToAdjMatrix_eq`, `IsReflexive*`, `IsLoopfree*`, `IsKMSUndirected*`, `IsGNSUndirected*` |
| **Section 3** — Quantum graph isomorphisms, Pauli & $q$-adjusted Pauli spaces, complements & loopfree complements (Def 3.1–3.8, Lemmas 3.4, 3.6, 3.10) | [`Isomorphism.lean`](Papers/arxiv_2507_15534/Isomorphism.lean) | `IsQuantumGraphIso*`, `IsIsomorphicEdgeSpace`, `pauliLinearEquiv`, `pauliSpace`, `isIsomorphicEdgeSpace_tauM2_iff`, `qPauliLinearEquiv`, `qPauliSpace`, `isIsomorphicEdgeSpace_psiQ_iff_qPauliSpace`, `complementEdgeSpace`, `loopfreeComplementEdgeSpace`, `complementIsoClassEquiv`, `loopfreeComplementIsoClassEquiv` |
| **Section 4** — Lines in $\mathbb{C}^2$ and $\mathbb{C}^3$ via Möbius transformations and orthogonal groups (Lemmas 4.1–4.4) | [`MoebiusLines.lean`](Papers/arxiv_2507_15534/MoebiusLines.lean), [`CanonLineStabilizers.lean`](Papers/arxiv_2507_15534/CanonLineStabilizers.lean) | `moebiusAct`, `c2CanonVec`, `c3CanonVec`, `existsUnique_so2_mem_span_c2CanonVec`, `existsUnique_o2_mem_span_c2CanonVec`, `exists_so3_smul_eq_c3CanonVec`, `exists_so2_smul_eq_c2CanonVec`, `smul_so3_c3CanonVec_eq_iff`, `smul_so2_c2CanonVec_eq_iff` |
| **Lemmas 5.1, 6.1, 7.1, 8.1** — Classification of lines and non-loopfree planes in $\mathbb{C}^4$ under $\mathrm{SO}(3)$ and $\mathrm{SO}(2)$ | [`TracialPauliSpaces.lean`](Papers/arxiv_2507_15534/TracialPauliSpaces.lean), [`NontracialPauliSpaces.lean`](Papers/arxiv_2507_15534/NontracialPauliSpaces.lean) | `InIndexSet1B`, `classification_of_lines_C4_so3`, `InIndexSet2`, `classification_of_planes_C4_so3`, `InIndexSetQ1C`, `classification_of_lines_C4_so2`, `InIndexSetQ2`, `InIndexSetQ2DiagOff`, `classification_of_planes_C4_so2_complete` |
| **Sections 1.1 & 5** — Tracial 1-edge quantum graphs and loopfree tracial classification (Thms 1.1, 5.2; Prop 5.3; Rem 5.4) | [`TracialOneEdge.lean`](Papers/arxiv_2507_15534/TracialOneEdge.lean) | `edgeSpace1A`, `edgeSpace1B`, `classification_tracial_one_edge`, `adjKroneckerMatrix_edgeSpace1B`, `spectrum_edgeSpace1B`, `isKMSUndirected_edgeSpace1B_iff`, `isLoopfree_edgeSpace1B_iff`, `classification_loopfree_tracial_M2` |
| **Section 6** — Non-loopfree tracial 2-edge quantum graphs (Thm 6.2; Prop 6.3; Rem 6.4) | [`TracialTwoEdges.lean`](Papers/arxiv_2507_15534/TracialTwoEdges.lean) | `edgeSpace2`, `classification_tracial_nonloopfree_two_edges`, `adjKroneckerMatrix_edgeSpace2`, `isKMSUndirected_edgeSpace2_iff`, `isReflexive_edgeSpace2_iff`, `classification_tracial_reflexive_two_edges` |
| **Sections 1.2 & 7** — Nontracial 1-edge quantum graphs, loopfree KMS-undirected matrix, Matsuda $\omega_q$ comparison, and loopfree nontracial classification (Thms 1.2, 7.2; Props 7.3–7.4; Rems 7.5–7.6) | [`NontracialOneEdge.lean`](Papers/arxiv_2507_15534/NontracialOneEdge.lean), [`NontracialLoopfree.lean`](Papers/arxiv_2507_15534/NontracialLoopfree.lean) | `edgeSpaceQ1A`, `edgeSpaceQ1B`, `edgeSpaceQ1C`, `classification_nontracial_one_edge`, `adjKroneckerMatrix_edgeSpaceQ1B`, `spectrum_edgeSpaceQ1B`, `adjKroneckerMatrix_edgeSpaceQ1C`, `spectrum_edgeSpaceQ1C`, `adjKroneckerMatrix_edgeSpaceQ1C_zero_zero`, `IsDeltaFormAdjMatrix`, `isQuantumAdjMatrix_psiQ_iff_powersState`, `isGNSUndirectedAdjMatrix_psiQ_iff_powersState`, `eq_edgeSpaceQ1B_zero_iff_loopfree_gnsUndirected_one_edge`, `classification_loopfree_nontracial_M2` |
| **Sections 8 & 9** — Non-loopfree nontracial 2-edge quantum graphs, 3-edge complements, and complete classification (Thm 8.2; Prop 8.3; Tables 1–2) | [`NontracialTwoEdges.lean`](Papers/arxiv_2507_15534/NontracialTwoEdges.lean) | `edgeSpaceQ2`, `edgeSpaceQ2Diag`, `edgeSpaceQ2DiagOff`, `classification_nontracial_nonloopfree_two_edges`, `isKMSUndirected_edgeSpaceQ2_iff`, `not_isGNSUndirected_edgeSpaceQ2`, `classification_nontracial_reflexive_two_edges`, `classification_tracial_three_edges`, `classification_nontracial_three_edges`, `complete_classification_tracial_M2`, `complete_classification_nontracial_M2` |
