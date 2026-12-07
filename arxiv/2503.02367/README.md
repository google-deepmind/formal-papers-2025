# Formalization of `arXiv:2503.02367v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aida Abiad and Benjamin Jany, *"Eigenvalue bounds for the quantum chromatic number of graph powers"* (`arXiv:2503.02367v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer to the compiled text of `main.tex` (`arXiv:2503.02367v1`, Aida Abiad and Benjamin Jany, *Eigenvalue bounds for the quantum chromatic number of graph powers*).

### 1. Diagonal Terms in the Forward Pinching Theorem (Section 3, Theorem 8)

- **Source location**: `main.tex`, Section 3, Theorem 8 (item 1, line 457, and proof, line 470).
- **Note**: Item 1 states that the block-diagonal pinching operation $\mathcal{C}_{\mathcal{P}}$ associated to a quantum $k$-distance coloring $\{P_{v,s} : v \in V, s \in [c]\}$ annihilates $A^\ell \otimes I_d$ for all $1 \le \ell \le k$. In the proof (line 470), the condition $\mathrm{dist}(v, w) \le k$ is treated as implying $P_{v,s} P_{w,s} = 0$. For $\ell \ge 2$ and $v = w$, however, $\mathrm{dist}(v, v) = 0 \le k$ while $(A^\ell)_{vv}$ counts closed walks of length $\ell$ starting and ending at $v$ (which is positive whenever $\deg(v) \ge 1$ and $\ell$ is even) and $\sum_{s \in [c]} P_{v,s}^2 = \sum_{s \in [c]} P_{v,s} = I_d \ne 0$. Consequently,
  $$\mathcal{C}_{\mathcal{P}}(A^\ell \otimes I_d) = \mathrm{diag}(A^\ell) \otimes I_d,$$
  which coincides with $0$ for $\ell = 1$ (since $\mathrm{diag}(A) = 0$) but is nonzero in general for $\ell \ge 2$.
- **Compiling counterexample**: `Papers.arxiv_2503_02367.counterexample_pinching_adjMatrix_sq_ne_zero` in `Papers/arxiv_2503_02367/Pinching.lean` exhibits a $(2, 1, 2)$-quantum distance-$2$ coloring of the complete graph $K_2$ (`⊤ : SimpleGraph (Fin 2)`) for which $\mathcal{C}_{\mathcal{P}}(A^2 \otimes I_1) = I_2 \ne 0$.
- **Amended formalization**: `Papers.arxiv_2503_02367.pinching_adjMatrix_pow_sub_diag_eq_zero` proves $\mathcal{C}_{\mathcal{P}}((A^\ell - \mathrm{diag}(A^\ell)) \otimes I_d) = 0$ for all $\ell \le k$, `Papers.arxiv_2503_02367.pinching_adjMatrix_pow_kronecker_one` establishes the exact identity $\mathcal{C}_{\mathcal{P}}(A^\ell \otimes I_d) = \mathrm{diag}(A^\ell) \otimes I_d$, and `Papers.arxiv_2503_02367.exists_isQuantumDistColoring_of_pinching_sub_diag` / `exists_isQuantumDistColoring_of_pinching_pow` formalize both versions of the converse theorem (Theorem 9).

### 2. Trace-Sign Hypothesis in the Second Inertial-Type Bound (Section 2, Theorem 4 & Remark 5; Section 4.2, Theorem 12)

- **Source location**: `main.tex`, Section 2, Theorem 4 (lines 397–403), Remark 5 (lines 405–407), and Section 4.2, Theorem 12 (lines 546–596).
- **Note**: Theorem 4 and Theorem 12 state that for every $k$-partially walk-regular graph $G$ and every polynomial $p \in \mathbb{R}_k[x]$,
  $$\chi_{kq}(G) \ge 1 + \max\left(\frac{|\{j : p(\lambda_j) < 0\}|}{|\{j : p(\lambda_j) > 0\}|},\, \frac{|\{j : p(\lambda_j) > 0\}|}{|\{j : p(\lambda_j) < 0\}|}\right),$$
  and Remark 5 asserts that the trace constraint $\sum_{i=1}^n p(\lambda_i) = 0$ from `[acfns20, Theorem 4.2]` is redundant. On a $k$-partially walk-regular graph, $\mathrm{diag}(p(A)) = \alpha I_n$ with $\alpha = \frac{1}{n}\sum_{i=1}^n p(\lambda_i)$, so pinching $p(A) \otimes I_d$ leaves a scalar diagonal term:
  $$-(p(A) \otimes I_d) + (c\alpha) I_{nd} = \sum_{r=1}^{c-1} U^r (p(A) \otimes I_d) (U^r)^*.$$
  Passing to the positive-semidefiniteness inequality (lines 588–590) requires $c\alpha \ge 0$, i.e., $\sum_{i=1}^n p(\lambda_i) \ge 0$ (and $\sum_{i=1}^n p(\lambda_i) \le 0$ for the swapped ratio). When $\sum_{i=1}^n p(\lambda_i) < 0$, the ratio $1 + |\{j : p(\lambda_j) < 0\}| / |\{j : p(\lambda_j) > 0\}|$ can strictly exceed $\chi_{kq}(G)$ and $\chi_k(G)$.
- **Compiling counterexample**: `Papers.arxiv_2503_02367.remarkFive_counterexample_cycleGraph_four` in `Papers/arxiv_2503_02367/SecondInertialBound.lean` verifies on the $4$-cycle $G = C_4$ (`SimpleGraph.cycleGraph 4`, $k = 1$, $1$-partially walk-regular, spectrum $\{2, 0, 0, -2\}$) with $p(x) = 2x - 1 \in \mathbb{R}_1[x]$ that $\sum_{i=1}^4 p(\lambda_i) = -4 < 0$, $|\{j : p(\lambda_j) < 0\}| = 3$, $|\{j : p(\lambda_j) > 0\}| = 1$, and
  $$1 + \frac{|\{j : p(\lambda_j) < 0\}|}{|\{j : p(\lambda_j) > 0\}|} = 1 + \frac{3}{1} = 4 > 2 = \chi_{1q}(C_4) = \chi_1(C_4).$$
- **Amended formalization**: `Papers/arxiv_2503_02367/SecondInertialBound.lean` proves all sharp forms of the bound:
  - `secondInertial_neg_div_pos_le_quantumDistChromaticNumber` and `secondInertial_le_distChromaticNumber`: $1 + |\{j : p(\lambda_j) < 0\}| / |\{j : p(\lambda_j) > 0\}| \le \chi_{kq}(G) \le \chi_k(G)$ when $\sum_{i=1}^n p(\lambda_i) \ge 0$;
  - `secondInertial_pos_div_neg_le_quantumDistChromaticNumber`: $1 + |\{j : p(\lambda_j) > 0\}| / |\{j : p(\lambda_j) < 0\}| \le \chi_{kq}(G)$ when $\sum_{i=1}^n p(\lambda_i) \le 0$;
  - `secondInertial_max_le_quantumDistChromaticNumber_of_sum_eq_zero`: the symmetric `1 + max(...)` bound when $\sum_{i=1}^n p(\lambda_i) = 0$;
  - `secondInertial_min_le_quantumDistChromaticNumber`: the unconditional `1 + min(...)` bound for arbitrary $p \in \mathbb{R}_k[x]$;
  - `secondInertial_centered_max_le_quantumDistChromaticNumber`: the unconditional `1 + max(...)` bound for the trace-centered polynomial $p_0(x) = p(x) - \frac{1}{n}\sum_{i=1}^n p(\lambda_i)$.

### 3. Optimal Polynomial in Example 15 and Indicator Dimension in MILP `(13)` (Section 7)

- **Source location**: `main.tex`, Section 7.1, Example 15 (line 922), and Section 7.2, MILP `(13)` (line 949).
- **Discrepancies**:
  1. In Example 15 (line 922), for $G = C_6$ ($k = 2$, $\theta = (2, 1, -1, -2)$) and optimal binary assignment $\mathbf{b} = (1, 0, 0, 1)$, the text states that $\mathbf{a} = (0, \frac{1}{2}(M - \varepsilon), 0)$, i.e. $p_2(x) = \frac{1}{2}(M - \varepsilon)x$, satisfies all constraints of MILP `(12)`. However, at $j = 1$ ($\theta_1 = 1$, $b_1 = 0$), $p_2(1) - Mb_1 + \varepsilon = \frac{1}{2}(M - \varepsilon) + \varepsilon = \frac{1}{2}(M + \varepsilon) > 0$ for all $M, \varepsilon > 0$. Setting $\mathbf{a} = (-(M - \varepsilon), 0, \frac{1}{2}(M - \varepsilon))$, i.e. $p_2(x) = \frac{1}{2}(M - \varepsilon)(x^2 - 2)$, satisfies the trace constraint $6a_0 + 12a_2 = 0$ and all four big-$M$ inequalities whenever $M \ge 3\varepsilon > 0$, achieving the same optimal objective value $2$.
  2. In MILP `(13)` (line 949), the text writes $\mathbf{b} \in \{0, 1\}^{d+1}, \mathbf{c} \in \{0, 1\}^n$. The variables $c_j$ ($j = 0, \dots, d$) index the $d + 1$ distinct eigenvalues $\theta_0, \dots, \theta_d$ in lines 946–947 and enter $\mathbf{m}^\top \mathbf{c} = \ell$ in line 948 where $\mathbf{m} = (m_0, \dots, m_d) \in \mathbb{N}^{d+1}$ (and in Example 16, lines 985–994, $\mathbf{c} = (c_0, c_1, c_2, c_3) \in \{0, 1\}^4$ on $C_6$, where $d + 1 = 4 < 6 = n$). Thus the domain of $\mathbf{c}$ is $\{0, 1\}^{d+1}$ rather than $\{0, 1\}^n$.
- **Amended formalization**: `Papers.arxiv_2503_02367.example_firstInertialWalkRegMILP_cycleGraph_six` in `Papers/arxiv_2503_02367/Optimization.lean` verifies feasibility and exactness of $\mathbf{a} = (-(M - \varepsilon), 0, \frac{1}{2}(M - \varepsilon))$ on $C_6$, and `Papers.arxiv_2503_02367.IsSecondInertialMILPFeasible` types both indicator vectors over `Fin (d + 1) → Bool`, proved sound in `IsSecondInertialMILPFeasible.bound_le_quantumDistChromaticNumber` and instantiated on $C_6$ in `example_secondInertialMILP_cycleGraph_six`.

## Source & Attribution

- **Title**: *Eigenvalue bounds for the quantum chromatic number of graph powers*
- **Author(s)**: Aida Abiad, Benjamin Jany
- **Copyright**: Copyright © 2025 Aida Abiad, Benjamin Jany (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.02367 (`arXiv:2503.02367v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, theorems, corollaries, optimization formulations, and worked examples in `main.tex` (`arXiv:2503.02367v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Quantum $k$-distance colorings & pinching characterizations (Sections 1 & 3)**:
   - Projective-measurement definition of quantum $k$-distance $c$-colorings and the quantum $k$-distance chromatic number $\chi_{kq}(G) = \chi_q(G^k) \le \chi_k(G)$ (Definition 1).
   - Block-diagonal color projections $P_s = \sum_{v \in V} e_v e_v^\dagger \otimes P_{v,s}$ and matrix pinching $\mathcal{C}_{\mathcal{P}}(X) = \sum_{s \in [c]} P_s X P_s$ (Definition 7).
   - Forward pinching theorems (Theorem 8) for $(A^\ell - \mathrm{diag}(A^\ell)) \otimes I_d$ and $(p(A) - \mathrm{diag}(p(A))) \otimes I_d$ ($\deg p \le k$), diagonal invariance $\mathcal{C}_{\mathcal{P}}(E \otimes I_d) = E \otimes I_d$, necessity of diagonal subtraction for $k \ge 2$ (witnessed on $K_2$), and converse pinching reconstruction (Theorem 9).
2. **First inertial-type eigenvalue bound (Sections 2 & 4.1)**:
   - Wocjan–Elphick–Abiad quantum $k$-distance independence bound $\alpha_{kq}(G) \le \min\{|\{i : p(\lambda_i) \ge w(p)\}|, |\{i : p(\lambda_i) \le W(p)\}|\}$.
   - Tracial and infinite-dimensional von Neumann algebra bound (Section 4.1, Corollary 11), from which the finite-dimensional quantum bound $\chi_{kq}(G) \ge |V| / \min\{|\{i : p(\lambda_i) \ge w(p)\}|, |\{i : p(\lambda_i) \le W(p)\}|\}$ (Theorem 10), the classical bound on $\chi_k(G)$ (Theorem 2), and the $k = 1$ corollaries follow directly for all finite simple graphs.
3. **Second inertial-type eigenvalue bound (Sections 2 & 4.2)**:
   - Elphick–Wocjan Fourier unitary averaging with trace offset, spectral positive/negative decomposition, and positive-semidefinite rank inequalities for $k$-partially walk-regular graphs (Section 2, Theorems 4 & 6 and Remark 5; Section 4.2, Theorem 12).
   - Exact characterization of the trace-sign conditions (`∑_i p(λ_i) ≥ 0`, `∑_i p(λ_i) ≤ 0`, `∑_i p(λ_i) = 0`), unconditional `1 + min(...)` and trace-centered `1 + max(...)` bounds, a compiling counterexample on $C_4$ when $\sum_i p(\lambda_i) < 0$, and exact attainment on $C_4$ ($k = 1$) and the Petersen graph $\mathrm{GP}(5, 2)$ ($k = 2$).
4. **Hoffman ratio-type eigenvalue bound (Sections 2 & 5)**:
   - Mančinska–Roberson monotonicity $G \to_q H \implies \overline{\vartheta}(G) \le \overline{\vartheta}(H)$ (Theorem 13) and $\overline{\vartheta}(K_c) = c$.
   - Lovász-$\vartheta$, quantum, and classical Hoffman ratio-type bounds $(p(\lambda_1) - \lambda(p)) / (W(p) - \lambda(p)) \le \overline{\vartheta}(G^k) \le \chi_{kq}(G) \le \chi_k(G)$ (Section 2, Theorem 3; Section 5, Theorem 14), $k = 1$ specializations, and exact attainment on $K_3$ and $C_6$.
5. **MILP and LP optimization formulations (Section 7 / Appendix)**:
   - MILP formulations `(11)` and `(12)` for the first inertial-type bound (Section 7.1), equivalence of `(11)` and `(12)` on $k$-partially walk-regular graphs, soundness guarantees, and worked Example 15 on $C_6$.
   - MILP formulation `(13)` for the second inertial-type bound (Section 7.2), soundness guarantee, and worked Example 16 on $C_6$.
   - LP formulation `(14)` for the Hoffman ratio-type bound (Section 7.3), soundness guarantee, and exact attainment on $C_6$.

## Module Correspondence

| Source section (`arXiv:2503.02367v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2503_02367.lean` | Imports all paper modules below |
| Reusable matrix pinching & unitary averaging | `PaperLib/Combinatorics/SpectralGraph/QuantumColoring/Pinching.lean` | `Matrix.pinching`, `Matrix.elphickWocjanUnitary`, `Matrix.pinching_eq_zero_iff_neg_eq_sum_unitary` |
| Reusable quantum homomorphisms & distance-`k` colorings | `PaperLib/Combinatorics/SpectralGraph/QuantumColoring/Basic.lean` | `SimpleGraph.IsQuantumHom`, `SimpleGraph.IsQuantumHom.lovaszTheta_compl_le`, `SimpleGraph.IsQuantumDistColoring`, `SimpleGraph.quantumDistChromaticNumber` |
| Section 1 (Definition 1) & Section 3 (Definition 7, Theorems 8–9) | `Papers/arxiv_2503_02367/Pinching.lean` | `quantumDistChromaticNumber_eq_quantumChromaticNumber_graphPower`, `pinching_adjMatrix_pow_sub_diag_eq_zero`, `exists_isQuantumDistColoring_of_pinching_sub_diag` |
| Section 2 (Theorem 3) & Section 5 (Theorems 13–14) | `Papers/arxiv_2503_02367/HoffmanBound.lean` | `quantumHom_lovaszTheta_compl_le`, `hoffmanRatio_le_lovaszTheta_compl_graphPower`, `hoffmanRatio_le_quantumDistChromaticNumber`, `hoffmanRatio_le_distChromaticNumber` |
| Section 2 (Theorem 2) & Section 4.1 (`[WEA2022, Theorem 3.3]`) | `Papers/arxiv_2503_02367/FirstInertialBound.lean` | `inertialMinDiag`, `inertialUpperCount`, `inertialLowerCount`, `quantumIndepNum_graphPower_le_min_inertialCount` |
| Section 2 (Theorem 2) & Section 4.1 (Theorem 10, Corollary 11) | `Papers/arxiv_2503_02367/TracialFirstInertialBound.lean` | `firstInertial_le_tracialQuantumDistChromaticNumber`, `firstInertial_le_quantumDistChromaticNumber`, `firstInertial_le_distChromaticNumber`, `firstInertial_sharp_cycleGraph_six_two` |
| Section 2 (Theorems 4 & 6, Remark 5) & Section 4.2 (Theorem 12) | `Papers/arxiv_2503_02367/SecondInertialBound.lean` | `secondInertial_neg_div_pos_le_quantumDistChromaticNumber`, `secondInertial_max_le_quantumDistChromaticNumber_of_sum_eq_zero`, `secondInertial_le_distChromaticNumber`, `elphickWocjan_le_quantumChromaticNumber` |
| Section 7.1–7.3 (MILPs `(11)`–`(13)`, LP `(14)`, Examples 15–16) | `Papers/arxiv_2503_02367/Optimization.lean` | `IsFirstInertialMILPFeasible`, `IsFirstInertialWalkRegMILPFeasible`, `IsSecondInertialMILPFeasible`, `IsHoffmanRatioLPFeasible`, `example_firstInertialWalkRegMILP_cycleGraph_six`, `example_hoffmanRatioLP_cycleGraph_six` |
