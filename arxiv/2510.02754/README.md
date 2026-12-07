# Box Dimension of the Graphs of Recurrent Fractal Interpolation Functions (`arXiv:2510.02754`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Lai Jiang, Xiao-Hui Li, Zhen Liang, and
Huo-Jun Ruan, *Box dimension of the graphs of recurrent fractal interpolation functions*
(`arXiv:2510.02754`), housed strictly inside `namespace Papers.arxiv_2510_02754` and exported via
[Papers/arxiv_2510_02754.lean](Papers/arxiv_2510_02754/).

## Source & Attribution

- **Title**: *Box dimension of the graphs of recurrent fractal interpolation functions*
- **Author(s)**: Lai Jiang, Xiao-Hui Li, Zhen Liang, Huo-Jun Ruan
- **Copyright**: Copyright © 2025 Lai Jiang, Xiao-Hui Li, Zhen Liang, Huo-Jun Ruan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.02754 (`arXiv:2510.02754v1`); arXiv math.CA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and the Section 6 concrete example from the
compiled preprint `RFIF-JLLR-1002.tex` (Sections 1–6) are
formalized completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s, zero external megatheorem axioms, and zero conjecture axioms.

Four minor statement discrepancies in `RFIF-JLLR-1002.tex` under standing assumptions `(A1)`–`(A4)`
are documented in [Formalization Notes](#formalization-notes), each accompanied by a compiling counterexample theorem under
standard Lean axioms and its sharp repair:

1. Directed paths require positive length $t \ge 1$ (`L328`: `exampleRFIF_no_self_path_zero`).
2. $B_{r,k} \setminus \bigcup \mathcal{B}_{r,k}$ can be nonempty at isolated boundary points for
   $k \ge 2$, though always finite (`L349`: `isolatedBoundaryRFIF_point_mem_diff`, repaired by
   `finite_basicSet_diff_sUnion_basicIntervalSet`).
3. Section 6 has $S_6 = -1/2 < 0$, so theorems in Sections 2–5 are formalized in sharp
   nonvanishing ($S_n \ne 0$) generality alongside literal positivity ($S_n > 0$) corollaries
   (`L1821`: `exampleRFIF_S6_neg`).
4. Column `1` (`0`-indexed `0`) of $\underline{M}_{2,2}|_{\Theta_{2,2}}$ sums to $6/5$ rather than
   strictly $> 6/5$ (`L1855`: `exampleRFIF_lowerMatrix_col0_sum_eq`), repaired in Section 6 via a
   weighted column-sum growth inequality (`49 / 40 > 1`).

Additional minor source notes:
- `RFIF-JLLR-1002.tex:581` writes $1 \le \ell \le t - 1$ instead of $1 \le \ell \le t$ in recalling
  matrix irreducibility from Horn–Johnson; Lean uses canonical `Matrix.IsIrreducible`.
- `RFIF-JLLR-1002.tex:585` (`lem3.3`) omits `1 ≤ t` in the statement while its proof yields
  `1 ≤ t`; `GenAffineRFIF.exists_chain_thetaSet` establishes `1 ≤ t` directly.
- `RFIF-JLLR-1002.tex:1830-1835` (Figure 1, `Figure_2.eps`) is an illustrative plot of $f$
  on $[0, 1]$ with no definitions or proofs relying on the figure.
- `RFIF-JLLR-1002.tex:1916-1923` and Table 1 (`L1931-1944`) give floating-point approximations
  ($\rho_1 \approx 1.800$, $\rho_2 \approx 1.260$, $\dim_B \Gamma f \approx 1.535$; note
  $\log 5.400 / \log 3 = 1 + \log 1.800 / \log 3$). Lean proves the exact formula
  $\dim_B \Gamma f = 1 + \log \overline{\rho}_1 / \log 3$ (`exampleRFIF_boxDim_eq`) using rigorous
  spectral radius bounds `17/10 ≤ upperRho rOne` (`upperRho_rOne_ge`), `upperRho rTwo ≤ 13/10`
  (`upperRho_rTwo_le`), and `log(upperRho rTwo)/log 2 < log(upperRho rOne)/log 3`
  (`log_upperRho_rTwo_lt_rOne`).

## Module Map & Source Correspondence

| Module | Paper Coverage (`RFIF-JLLR-1002.tex`) | Key Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Sec. 1 & 2.1 (`L271-L356`) | `graph`, `RFIFData`, `rfifDigraph`, `HasPathIn`, `IsSCC`, `sccFinset`, `GenAffineRFIF` |
| `Existence.lean` | Sec. 1 (`thm:existence`, `L288-L293`), Sec. 4.2 (`eq:RFIF-Rec-Expression`) | `RFIFData.rfifFun`, `RFIFData.existsUnique_rfif`, `GenAffineRFIF.rfifFun_domainMap_eq`, `mkOfAffine` |
| `BasicSets.lean` | Sec. 2.1 (`L330-L359`, `eq:B-rk-RecRelation`) | `GenAffineRFIF.sccCard`, `sccElem`, `localHutchinson`, `basicSet`, `limitBasicSet`, `basicIntervalSet` |
| `GridStructure.lean` | Sec. 2.1–2.2 (`eq:Iri-def`, `eq:Irt-One`, `D_{r,i}^k`) | `GenAffineRFIF.gridCount`, `gridInterval`, `gridChild`, `gridDomain`, `gridDomain_succ_eq_sub_cell` |
| `ThetaSets.lean` | Sec. 2.1 & 3.1 (`lem:Theta-simple-facts`, `lem:equivalent-cr`) | `GenAffineRFIF.thetaSet`, `thetaTilde`, `finite_basicSet_diff_sUnion_basicIntervalSet`, `equivalent_cr_tfae` |
| `MatrixTheory.lean` | Sec. 2.2–2.3 & 3.2–3.3 (`lem3.3`, `thm:irr`, `lem:psm`, `lem:SptlRadIncr-Nonngtv`, `th:PF`, `lem:PFN`, `lem:new-eq`, `lem:3-rho-key-lem-1`, `thm:rho-up-sub`) | `upperMatrix`, `lowerMatrix`, `restrictedUpperMatrix`, `restrictedLowerMatrix`, `exists_chain_thetaSet`, `isIrreducible_restrictedMatrix_eventually_of_ne_zero`, `perronRoot_submatrixClass_upperStarMatrix_thetaTilde_eq`, `perronRoot_submatrixClass_upperMatrix_eq_omegaTilde`, `upperRho`, `tendsto_perronRoot_restrictedUpperMatrix`, `tendsto_perronRoot_restrictedLowerMatrix_of_ne_zero` |
| `Oscillation.lean` | Sec. 4.1 (`lem:VarOinfty`, `L946-L961`) | `oscillation`, `oscSum`, `oscSum_le_eVariationOn`, `tendsto_oscSum_eq_eVariationOn` |
| `BoxDimOscillation.lean` | Sec. 4.1 (`lem:box-dim-new-x1`, `lem:osci-box-dim`) | `one_le_lowerBoxDim_graph`, `lowerBoxDim_graph_eq`, `upperBoxDim_graph_eq`, `exists_oscSum_bounds_of_boxDim` |
| `BoxDimInvariance.lean` | Sec. 4.2–4.3 (`lem:3-osci-1`, `lem:box-pass`, `cor:box-pass`, `lem:box-up-eks`) | `oscSum_image_L_bounds`, `boxDim_graph_image_L_eq_of_ne_zero`, `upperLambda`, `upperBoxDim_graph_basicSet_one_sdiff_eq_upperLambda`, `upperLambda_eq_of_ne_zero` |
| `BoxDimUpperVec.lean` | Sec. 5.1 (`lem:2-3`, `eq:xiup`, `thm:vsm-pass-tmp`) | `gridOscVec`, `errorVec`, `complementOscVec`, `sum_errorVec_le`, `restrictedLowerMatrix_mulVec_le_gridOscVec_succ`, `gridOscVec_succ_le_restrictedUpperMatrix_mulVec` |
| `BoxDimBasicSet.lean` | Sec. 5.2 (`lem:box-def-3`) | `lowerBoxDim_graph_basicSet_eq`, `upperBoxDim_graph_basicSet_eq` |
| `BoxDimUpper.lean` | Sec. 5.2 (`lem:vsm-pass-tmp-2`, `eq:4.15`, `thm:box-dim-up-sc`) | `matrixRowInfNorm`, `tendsto_matrixRowInfNorm_pow_root`, `gridOscVec_succ_le_restrictedUpperMatrix_mulVec_add_const`, `upperBoxDim_graph_basicSet_one_le` |
| `BoxDimLower.lean` | Sec. 5.3 (`lem:var-infty`, `thm:box-low-con-1`) | `eVariationOn_gridInterval_eq_top_of_ne_zero`, `le_lowerBoxDim_graph_basicSet_one_of_ne_zero` |
| `BoxDimMain.lean` | Sec. 2.3 & 5.4 (`thm:box-up-final`, `eq:def-drstar`, `lem:6.1`, `thm:Main-Results-x1`) | `position`, `globalUpperDim`, `upperBoxDim_graph_le_globalUpperDim`, `kStar`, `drStar`, `boxDim_graph_basicSet_one_bounds_of_ne_zero`, `thm_main_upper`, `thm_main_exact_of_ne_zero`, `thm_main_exact_of_pos` |
| `ExampleSetup.lean` | Sec. 6 (`L1809-L1840`) & Errata witnesses | `ExampleRFIF.exampleRFIF`, `exampleRFIF_scc_decomposition`, `exampleRFIF_no_self_path_zero`, `isolatedBoundaryRFIF_point_mem_diff`, `exampleRFIF_S6_neg` |
| `ExampleMatrices.lean` | Sec. 6 (`L1842-L1855`, `L1915-L1924`) | `expLowerMat2`, `exampleRFIF_lowerMatrix_col0_sum_eq`, `upperRho_rOne_ge`, `upperRho_rTwo_le`, `log_upperRho_rTwo_lt_rOne` |
| `Example.lean` | Sec. 6 (`L1843-L1924`) | `exampleRFIF_eVariationOn_two_eq_top`, `exampleRFIF_eVariationOn_I4_eq_top`, `exampleRFIF_eVariationOn_I3_eq_top`, `exampleRFIF_boxDim_eq` |

## Upstream Dependencies

Built on `Mathlib` (bounded variation, real analysis, compact intervals), `TauCeti` (Perron–Frobenius
theory for nonnegative and irreducible matrices), and existing `PaperLib` carriers:
- `PaperLib.Combinatorics.Digraph.Basic`
- `PaperLib.Dynamics.IteratedFunctionSystem.WeightedSkewProd`
- `PaperLib.Topology.MetricSpace.{BoxDimension,LowerBoxDimension,DyadicBoxDimension}`
- `PaperLib.LinearAlgebra.Matrix.{NonnegCyclic,PerronReducible,SmallGain}`

## Formalization Notes

### Statement Clarifications and Errata (`arXiv:2510.02754`)

Formalization notes for *Box dimension of the graphs of recurrent fractal interpolation functions*
(Lai Jiang, Xiao-Hui Li, Zhen Liang, Huo-Jun Ruan, `arXiv:2510.02754`, compiled source
`RFIF-JLLR-1002.tex`).

Every item below documents a minor discrepancy in the compiled TeX under all standing assumptions
`(A1)`–`(A4)`, backed by a compiling counterexample theorem in `namespace Papers.arxiv_2510_02754`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with the sharp
repaired formulation used to prove all downstream results.

---

### 1. Zero-length paths in the definition of strongly connected components (`RFIF-JLLR-1002.tex:328`)

- **Compiled source excerpt (`RFIF-JLLR-1002.tex:328`)**:
  > "For any $i,j\in V$, a finite sequence $\{i_{\ell}\}_{\ell=0}^{t}$ is called a *path* in $V$
  > from $j$ to $i$, if $i_{0}=j$, $i_t=i$, $i_{\ell}\in V$ for all $0\leq \ell\leq t$, and there
  > is an edge from $i_{\ell-1}$ to $i_{\ell}$ for each $1\leq \ell\leq t$. The set $V$ is called
  > *strongly connected* if for any $i,j\in V$, there is a path in $V$ from $j$ to $i$."
- **Discrepancy**: Because $t = 0$ is not excluded in the edge condition $1 \le \ell \le t$, every
  singleton $\{v\}$ admits a trivial length-$0$ sequence $i_0 = v$ and would qualify as strongly
  connected even when vertex $v$ has no outgoing edge into itself. That would make $\{1\}$ a
  strongly connected component in Section 6 (`RFIF-JLLR-1002.tex:1839`, where only
  $\Lambda_1 = \{2,3,4\}$ and $\Lambda_2 = \{5,6\}$ are strongly connected components) and would
  violate $B_{r,1} \subset B_{r,0}$ (`RFIF-JLLR-1002.tex:342`).
- **Counterexample (`Papers.arxiv_2510_02754.ExampleRFIF.exampleRFIF_no_self_path_zero`)**:
  For the Section 6 example `exampleRFIF` (`ExampleSetup.lean`), vertex `0` (`1` in 1-indexed
  numbering) satisfies all standing assumptions `(A1)`–`(A4)`, has no positive-length self-path
  (`¬ HasPathIn exampleRFIF.toRFIFData Set.univ 0 0`), and belongs to no SCC.
- **Repair (`Papers.arxiv_2510_02754.HasPathIn`, `Defs.lean`)**:
  Directed paths require positive step count $t \ge 1$ (`Relation.TransGen`), matching lines 342,
  572, 1719, and Section 6 (`L1839`). All SCC existence, irreducibility, and dimension results hold
  under this definition.

---

### 2. Equality $B_{r,k} = \bigcup \mathcal{B}_{r,k}$ for $k \ge 2$ (`RFIF-JLLR-1002.tex:349`)

- **Compiled source excerpt (`RFIF-JLLR-1002.tex:349`)**:
  > "It is obvious that $B_{r,k}=\cup \mathcal{B}_{r,k}$ for all $r$ and $k$."
- **Discrepancy**: While $B_{r,0} = \bigcup \mathcal{B}_{r,0}$ and $B_{r,1} = \bigcup \mathcal{B}_{r,1}$
  hold, for $k \ge 2$ an isolated boundary point $x \in B_{r,k-1} \cap D_n$ can lie at an endpoint
  of $D_n$ shared with some $F \in \mathcal{B}_{r,k-1}$ such that $F \not\subset D_n$. Then
  $L_n(x) \in B_{r,k}$ need not lie in any basic interval $E \in \mathcal{B}_{r,k}$.
- **Counterexample (`Papers.arxiv_2510_02754.ExampleRFIF.isolatedBoundaryRFIF`, `Papers.arxiv_2510_02754.ExampleRFIF.isolatedBoundaryRFIF_point_mem_diff`)**:
  Constructs an explicit 4-subinterval generalized affine RFIF (`ExampleSetup.lean`) satisfying all
  standing assumptions `(A1)`–`(A4)` where `0 ∈ isolatedBoundaryRFIF.basicSet r 2` yet
  `0 ∉ ⋃₀ isolatedBoundaryRFIF.basicIntervalSet r 2`.
- **Repair (`Papers.arxiv_2510_02754.GenAffineRFIF.finite_basicSet_diff_sUnion_basicIntervalSet`, `ThetaSets.lean`)**:
  Proves that $B_{r,k} \setminus \bigcup \mathcal{B}_{r,k}$ is always finite for every $r$ and $k$,
  hence has upper box dimension `0`, and uses this decomposition in `boxDim_graph_basicSet_one_bounds_of_ne_zero`
  (`BoxDimMain.lean`) and `upperBoxDim_graph_basicSet_eq` (`BoxDimBasicSet.lean`) so all downstream
  results hold unchanged.

---

### 3. Positivity vs. nonvanishing of $S_n$ in Section 6 (`RFIF-JLLR-1002.tex:1821` vs. `L421, L443, L468, L1579, L1628, L1739, L1901, L1913, L1918`)

- **Compiled source excerpt (`RFIF-JLLR-1002.tex:1821`, `L468`)**:
  > "$L_6(x)=-\frac{1}{2}x+\frac{4}{3}, \quad S_6(x)=-\frac{1}{2}, \quad q_6(x)=-3x+\frac{7}{2}.$"
  > (`L468`) "If for all $1\leq r\leq m$ and all $n\in \Lambda_r$, the function $S_n$ is positive on
  > $D_n \cap K_r$, then $\dim_B \Gamma f = \max\{d_1^*, d_2^*,\ldots, d_m^*,1\}$."
- **Discrepancy**: In Section 6, $n = 6 \in \Lambda_2$ has constant vertical scaling factor
  $S_6(x) = -1/2 < 0$ on $D_6 = [2/3, 1]$, so $S_6$ is strictly negative rather than positive;
  nevertheless, Section 6 (`L1901`, `L1913`, `L1918`) applies `lem:var-infty` and `thm:Main-Results-x1`(2)
  to `exampleRFIF`. Every proof in Sections 3 and 5 uses only $|S_n(x)| > 0$ (equivalently
  $S_n(x) \ne 0$), never $S_n(x) > 0$.
- **Counterexample (`Papers.arxiv_2510_02754.ExampleRFIF.exampleRFIF_S6_neg`, `ExampleSetup.lean`)**:
  Proves both `∀ x ∈ exampleRFIF.domainInterval 5, exampleRFIF.S 5 x < 0` (disproving literal
  positivity on `exampleRFIF`) and `∀ n x ∈ exampleRFIF.domainInterval n, exampleRFIF.S n x ≠ 0`.
- **Repair**: All affected theorems (`thm:irr`, `thm:rho-up-sub`(2), `lem:box-pass`(2),
  `cor:box-pass`(2), `lem:box-up-eks`(2), `lem:var-infty`, `thm:box-low-con-1`, `lem:6.1`, and
  `thm:Main-Results-x1`(2)) are proved in sharp nonvanishing (`_of_ne_zero`) generality alongside
  literal positivity (`_of_pos`) corollaries; Section 6 (`Example.lean`, `exampleRFIF_boxDim_eq`)
  instantiates the sharp nonvanishing theorems directly on `exampleRFIF`.

---

### 4. Column sum of $\underline{M}_{2,2}|_{\Theta_{2,2}}$ (`RFIF-JLLR-1002.tex:1855`)

- **Compiled source excerpt (`RFIF-JLLR-1002.tex:1847-1855`)**:
  > $\underline{M}_{2,2}|_{\Theta_{2,2}} = \begin{pmatrix} 7/10 & 11/15 & 0 & 0 \\ 0 & 0 & 23/30 & 4/5 \\ 0 & 0 & 1/2 & 1/2 \\ 1/2 & 1/2 & 0 & 0 \end{pmatrix}$.
  > "We observe that every column sum of $\underline{M}_{2,2}$ is bigger than $6/5$."
- **Discrepancy**: Column `1` (`0`-indexed column `0`) has entries $7/10, 0, 0, 1/2$, whose exact sum
  is $7/10 + 1/2 = 6/5$, equal to $6/5$ rather than strictly greater than $6/5$ (while columns
  `2, 3, 4` sum to $37/30, 19/15, 13/10 > 6/5$).
- **Counterexample (`Papers.arxiv_2510_02754.ExampleRFIF.exampleRFIF_lowerMatrix_col0_sum_eq`, `ExampleMatrices.lean`)**:
  Proves `∃ j₀, (∑ i, exampleRFIF.restrictedLowerMatrix rTwo 1 i j₀) = 6 / 5 ∧ ∀ j, 6 / 5 ≤ ∑ i, exampleRFIF.restrictedLowerMatrix rTwo 1 i j`.
- **Repair (`Papers.arxiv_2510_02754.ExampleRFIF.exampleRFIF_eVariationOn_two_eq_top`, `Example.lean`)**:
  Because the column sum is $\ge 6/5$ with equality in column `0`, the literal unweighted inequality
  in `RFIF-JLLR-1002.tex:1898` with constant $6/5$ is replaced in `Example.lean` by the positive
  left-eigenvector weighting $w = (20, 20, 21, 21)$, whose column dot products with
  $\underline{M}_{2,2}|_{\Theta_{2,2}}$ satisfy $w^\top \underline{M}_{2,2}|_{\Theta_{2,2}} \ge (49/40)\, w^\top$
  ($49/40 = 1.225 > 1$, checking every column strictly: $24.5 \le 24.5$, $24.5 \le 151/6$,
  $25.725 \le 155/6$, $25.725 \le 53/2$) together with a finite exact integer computation at level
  `p = 6` (`recList 8`, `weighted_osc_step_gt`) showing growth above the error threshold and yielding
  $\mathrm{Var}(f, B_{2,1}) = \infty$.
