# Formalization of *Flow-Through Tensors: A Unified Computational Graph Architecture for Multi-Layer Transportation Network Optimization*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:2507.02961v1`, `arXiv math.OC (2025)`). Only active compiled text prior to `\end{document}` (line 1384) is cited. All counterexamples and amended statements are formalized in [`ErrataCounterexamples.lean`](Papers/arxiv_2507_02961/ErrataCounterexamples.lean) (and supporting modules) under standard Lean axioms.

---

### 1. Section 2.2 (`B_{OD,P}` Row/Column Prose Swap, lines 322–323)

- **Compiled source**: In Section 2.2, item 2 gives the matrix dimension as $\mathbf{B}_{\mathrm{OD},\mathrm{P}} \in \mathbb{R}^{|OD| \times |P|}$ (line 322), whereas the immediately following sentence (line 323) reads: *"Each row of $\mathbf{B}_{\mathrm{OD},\mathrm{P}}$ represents a path $p$ and each column represents an OD pair $(o,d)$."*
- **Note**: The row/column roles in the prose sentence on line 323 are swapped relative to the stated shape $|OD| \times |P|$ (line 322), the indexing $b_{od,p}$ (line 323), Table 4 (lines 510–522), the explicit $4 \times 5$ matrix (`main.tex` line 525), Appendix A (Table 9, line 1222), and every matrix product in Section 2.5 ($\mathbf{f}_P = \mathbf{B}_{\mathrm{OD},\mathrm{P}}^\mathsf{T} \mathbf{f}_{OD}$ and $\mathbf{t}_{OD} = \mathbf{B}_{\mathrm{OD},\mathrm{P}} \mathbf{t}_P$).
- **Counterexample (`ErrataCounterexamples.lean`, `FTTNetwork.lean`)**:
  - `exampleNetwork_card_od_ne_card_path`: on the paper's 6-vertex Section 2.5 network, $|OD| = 4 \ne 5 = |P|$, so the $4 \times 5$ matrix `exampleB : Matrix (Fin 4) (Fin 5) ℝ` has 4 rows (OD pairs) and 5 columns (paths), not vice versa.
  - `exampleB_col_three_sum_ne_one`: column `3` (path $p_4$) sums to $0.3 \ne 1$, whereas every row sums to $1$ (`exampleB_isODPathProb`).
- **Amended reading**: Each row of $\mathbf{B}_{\mathrm{OD},\mathrm{P}}$ indexes an OD pair $(o,d) \in OD$ and each column indexes a path $p \in P$, enforced by `IsODPathProb` in `FTTNetwork.lean`.

---

### 2. Section 2.3 ($f_{od} = b_{od,p} f_p$, `main.tex` lines 345–349)

- **Compiled source**: Section 2.3, item 1 (*OD Flow to Path Flow*, line 348) writes:
  $$f_{od} = b_{od,p} f_p, \quad \forall (o,d) \in OD.$$
- **Note**: In the paper's forward FTT definition (Section 2.5, line 428, $\mathbf{f}_P = \mathbf{B}_{\mathrm{OD},\mathrm{P}}^\mathsf{T}\mathbf{f}_{OD}$), each path flow is a fraction of its OD demand ($f_p = b_{od,p} f_{od}$, not $f_{od} = b_{od,p} f_p$). Whenever an OD pair $(o,d)$ has positive demand $f_{od} > 0$ and a path $p \in P_{(o,d)}$ carries a non-degenerate choice probability $0 < b_{od,p} < 1$, one obtains $b_{od,p} f_p = b_{od,p}^2 f_{od} < f_{od}$.
- **Counterexample (`ErrataCounterexamples.lean`, `FTTNetwork.lean`)**:
  - General structural refutation `ftt_od_eq_prob_mul_pathFlow_false`: for every `TrafficNetwork`, every `IsODPathProb N.odOf B`, and any $(k, p)$ with $N.\mathrm{odOf}\,p = k$, $0 < f_{OD}(k)$, and $0 < B_{k,p} < 1$, we strictly have $B_{k,p} \cdot (\mathrm{fttPathFlow}\,B\,f_{OD})_p < f_{OD}(k)$.
  - Concrete Section 2.5 witness `example_od_eq_prob_mul_pathFlow_false` (using `example_scalarProduct_ne_demand` and `sum_pathsForOD_exampleB_mul_exampleFP_ne_demand`): for OD pair $(2,4)$ with $f_{(2,4)} = 2000$ and paths $p_4, p_5$ ($b_{(2,4),p_4} = 0.3$, $f_{p_4} = 600$, $b_{(2,4),p_5} = 0.7$, $f_{p_5} = 1400$), we have $b_{(2,4),p_4} f_{p_4} = 180 \ne 2000$, and even summed over $p \in P_{(2,4)}$, $0.3 \cdot 600 + 0.7 \cdot 1400 = 1160 \ne 2000$.
- **Formalized statement**: Forward relation $f_p = b_{od,p} f_{od}$ (`fttPathFlow_apply_of_isODPathProb`) together with OD flow conservation $\sum_{p \in P_{(o,d)}} f_p = f_{od}$ (`sum_fttPathFlow_eq_of_isODPathProb` and the third/fourth conjuncts of `example_od_eq_prob_mul_pathFlow_false`).

---

### 3. Section 3.1 (Theorem 1, line 841: *"corresponds to decreasing $PoA$"*)

- **Compiled source**: In Section 3.1, line 756 defines the Price of Anarchy as $\text{PoA} = \frac{t_{UE}}{t_{SO}}$, and Appendix C defines $t_{SO}(\beta, p) = \frac{p}{2} + (1 - \frac{p}{2})^{\beta + 1}$ (`(C.1)`, line 1346) and $t_{UE} = 1$ (`(C.2)`, line 1351). Theorem 1 (line 841) states: *"The tensor-based rotation with participation rate $p > 0$ and rotation $\alpha = 1/2$ yields a Pareto improvement over pure User Equilibrium for all $\beta \geq 1$, corresponds to decreasing $PoA$."*
- **Note**: While all users strictly benefit ($\overline{t}_P < 1$ and $\overline{t}_{NP} < 1$) and the system travel time decreases relative to UE ($t_{SO}(\beta, p) < t_{UE} = 1$) for all $\beta \ge 1$ and $p \in (0, 1]$, the ratio $\mathrm{PoA}(\beta, p) = t_{UE} / t_{SO}(\beta, p) = 1 / t_{SO}(\beta, p)$ moves in the *opposite* direction of $t_{SO}$: it strictly **increases** relative to pure UE ($1 = \mathrm{PoA}(\beta, 0) < \mathrm{PoA}(\beta, p)$) for all $\beta \ge 1$ and $p \in (0, 1]$. For $\beta = 1$, $\mathrm{PoA}(1, p)$ is strictly increasing (hence not antitone) on $[0, 1]$. Moreover, for $\beta = 2$, $t_{SO}(2, p)$ itself ceases to decrease near $p = 1$ (increasing for $p > 2 - 2/\sqrt{3} \approx 0.845$).
- **Counterexamples (`PigouRotation.lean`, `ErrataCounterexamples.lean`)**:
  - `pigouRotatedPoA_gt_zero_of_pareto`: for every $\beta \ge 1$ and $p \in (0, 1]$, `pigouRotatedPoA β 0 < pigouRotatedPoA β p`.
  - `pigouRotatedPoA_beta_one_half_lt_one` and `pigouRotatedPoA_not_antitoneOn`: $\mathrm{PoA}(1, 1/2) = 16/13 < 4/3 = \mathrm{PoA}(1, 1)$, so $p \mapsto \mathrm{PoA}(1, p)$ is not antitone on $(0, 1]$.
  - `pigou_systemCost_beta_two_increases_near_one` and `pigouRotatedPoA_beta_two_lt_near_one`: for $\beta = 2$, $t_{SO}(2, 4/5) = 77/125 < 5/8 = t_{SO}(2, 1)$ and $\mathrm{PoA}(2, 1) = 8/5 < 125/77 = \mathrm{PoA}(2, 4/5)$.
- **Formalized statement**: Pareto improvement holds for every $\beta \ge 1$ and $p \in (0, 1]$ (`pigou_pareto_improvement`), meaning $\overline{t}_P < 1$, $\overline{t}_{NP} < 1$, $t_{SO}(\beta, p) < t_{UE}$, and a strictly decreasing normalized system cost $t_{SO}(1, p) / t_{UE}$ on $[0, 1]$ (`pigou_normalizedSystemCost_beta_one_antitone`).

---

### 4. Appendix B (`(B.6)`–`(B.10)` Transpose, Sign, and Gradient-Label Discrepancies, lines 1291–1325)

- **Compiled source**: Taking the reduced FTT optimization problem `(B.5a)`–`(B.5f)` (lines 1274–1279) with path-to-link matrix $\mathbf{A} \in \mathbb{R}^{|P| \times |L|}$, forward link flows $\mathbf{f}_L = \mathbf{A}^\mathsf{T}\mathbf{f}_P$ (`(B.5d)`), and path travel times $\mathbf{t}_P = \mathbf{A}\mathbf{t}_L$ (`(B.5f)`), the compiled text writes:
  1. `(B.6)` (line 1293): $-\mathbf{p}_3^\mathsf{T}(\mathbf{t}_P - \mathbf{A}^\mathsf{T}\mathbf{t}_L)$ in place of $-\mathbf{p}_3^\mathsf{T}(\mathbf{t}_P - \mathbf{A}\mathbf{t}_L)$.
  2. `(B.7a)` (line 1298): $-\nabla_{\mathbf{f}_L}\phi(\mathbf{f}_L)^\mathsf{T}\mathbf{p}_2$ instead of $+\nabla_{\mathbf{f}_L}\phi(\mathbf{f}_L)^\mathsf{T}\mathbf{p}_2$.
  3. `(B.7b)` (line 1299): $-\mathbf{A}^\mathsf{T}\mathbf{p}_3$ instead of $+\mathbf{A}^\mathsf{T}\mathbf{p}_3$.
  4. `(B.8a)` (line 1308): $\mathbf{f}_L = \mathbf{A}\mathbf{f}_P$ instead of $\mathbf{f}_L = \mathbf{A}^\mathsf{T}\mathbf{f}_P$.
  5. `(B.9b)` (line 1316): $\mathbf{p}_2 = \nabla_{\mathbf{t}_L} Z + \mathbf{A}\mathbf{p}_3$ instead of $\mathbf{p}_2 = \nabla_{\mathbf{t}_L} Z + \mathbf{A}^\mathsf{T}\mathbf{p}_3$.
  6. `(B.10)` (line 1322): labels the right-hand side as $\nabla_{\mathbf{f}_P} Z = \mathbf{A}\mathbf{p}_1 - (\mathbf{B}^I)^\mathsf{T}\boldsymbol{\lambda} + \boldsymbol{\mu}$, which is the KKT Lagrangian stationarity condition $\nabla_{\mathbf{f}_P}\mathcal{L} = 0$ from `(B.7d)`, whereas the objective gradient in `(B.11)` is $\partial Z / \partial \mathbf{f}_P = \mathbf{A}\mathbf{p}_1$.
- **Note**: For a general $|P| \times |L|$ network, items 1, 4, and 5 fail to match dimensions when $|P| \ne |L|$ and give incorrect vectors even when $|P| = |L|$ and $\mathbf{A}$ is asymmetric; items 2 and 3 disagree with the derivative of the Lagrangian `(B.6)` and with `(B.9b)`–`(B.9c)` / `(B.11)`; and item 6 vanishes at interior KKT points where $\partial Z / \partial \mathbf{f}_P \ne 0$.
- **Counterexamples (`ErrataCounterexamples.lean`)**:
  - `squareErrataNetwork` (4-vertex simple directed `TrafficNetwork` with $|OD| = 1$, $|P| = |L| = 2$, and square non-symmetric incidence matrix $A = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$): proves `squareErrata_B8a_false` (counterexample to `(B.8a)` against `(B.5d)`), `squareErrata_B6_B5f_mismatch` (counterexample to `(B.6)` against `(B.5f)`), and `squareErrata_B9b_false` (counterexample to `(B.9b)` against `(B.11)`).
  - `errataKKT_isKKTPoint` (genuine strictly interior KKT point of `fttReducedNLP` on the Section 2.5 6-vertex network `exampleNetwork` with positive BPR parameters `errataT0 = ![10, 12, 15]`, `errataC = ![15, 30, 15]`, $\alpha = 1/2$, $\beta = 1$, objective `errataZ`, `x = WithLp.toLp 2 exampleFP`, multipliers $\boldsymbol{\lambda} = (4, 4, 2, 2)$, $\boldsymbol{\mu} = 0$): proves `errataKKT_B7a_wrong_sign_false` (compiled `(B.7a)` sign yields `![-2, -2, -2] ≠ 0`), `errataKKT_B7b_wrong_sign_false` (compiled `(B.7b)` sign yields `![-4, -8, -2] ≠ 0`), and `errataKKT_B10_label_swap_false` ($\nabla_{\mathbf{f}_P} \mathcal{L} = 0$ while the true objective gradient `errataKKT_hasFDerivAt_obj` satisfies $\mathbf{A}\mathbf{p}_1 = (4, 4, 2, 2, 2) \ne 0$).
- **Formalized statement**: Formalized in `BeckmannAndAD.lean` via `fttReducedNLP`, `fttAdjointP3`, `fttAdjointP2`, `fttAdjointP1`, `fttAdjointGradFP`, `fttKKT_stationarity_iff_adjoint`, `ftt_adjoint_chain_rule_eq`, `hasFDerivAt_fttReducedNLP_obj`, and `fttReducedNLP_isKKTPoint_iff`.

## Source & Attribution

- **Title**: *Flow-Through Tensors: A Unified Computational Graph Architecture for Multi-Layer Transportation Network Optimization*
- **Author(s)**: Xuesong Zhou, Taehooie Kim, Mostafa Ameli, Henan Zhu, Yudai Honma, Ram M. Pendyala
- **Copyright**: Copyright © 2025 Xuesong Zhou, Taehooie Kim, Mostafa Ameli, Henan Zhu, Yudai Honma, Ram M. Pendyala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.02961v2 (`arXiv:2507.02961v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Note: In the compiled LaTeX header of `main.tex`, the first and fourth authors are written `Xuesong (Simon) Zhou` and `Henan (Bety) Zhu`.)*

## Scope

All formalized definitions, examples, theorems, and counterexamples are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional custom axioms.

**Scope boundaries**:
- This formalization covers all formal mathematical definitions, algebraic/analytic identities, optimization programs, worked numerical networks, theorems, and proofs in **Sections 2.1–2.6, 3.1–3.2, 4.2–4.3, and Appendices A–C** of `main.tex` (`arXiv:2507.02961`).
- Non-theorem literature surveys, conceptual/architectural discussions, runtime benchmark tables, and open-source ecosystem descriptions (Sections 1, 2.7–2.8, 4.1, 4.4, 5, 6) contain no standalone formal theorems and are outside formal scope; the external graphic files referenced via `\includegraphics` in `main.tex` are not formalized directly, while all mathematical tables and equations depicted alongside them in `main.tex` are formalized.
- For ADMM decomposition (Section 4), formal ergodic $O(1/N)$ convergence is established in the convex two-block setting (`twoBlockADMM_ergodic_rate`), consistent with the paper's explicit remark in Section 4.3 that nonconvex ADMM convergence lies beyond the scope of the paper.
- Four mathematical statement discrepancies identified in the compiled preprint (`Sections 2.2, 2.3, 3.1`, and `Appendix B`) are documented, refuted with compiling Lean counterexamples on genuine carriers, and accompanied by amended theorems in `## Formalization Notes` and `ErrataCounterexamples.lean`.

## Module Overview & Source Correspondence

| Module | Paper Sections / Labels | Mathematical Content |
|:--- |:--- |:--- |
| [`Papers/arxiv_2507_02961/FTTNetwork.lean`](Papers/arxiv_2507_02961/FTTNetwork.lean) | Sections 2.1–2.5, Tables 2–4, Appendix A | Directed multigraph carrier `TrafficNetwork` over explicit arrow families; path-to-link matrix $A_{P,L}$, OD-to-path probability predicate $B_{OD,P}$, and incidence matrix $B^I_{OD,P}$; forward-backward FTT chain ($f_{OD} \to f_P \to f_L \to t_L \to t_P \to t_{OD}$); BPR travel time function; node flow conservation & path-to-link bridges; 6-node worked example. |
| [`Papers/arxiv_2507_02961/PigouRotation.lean`](Papers/arxiv_2507_02961/PigouRotation.lean) | Section 3.1 (Theorem 1), Tables 6–7, Appendix C (`(C.1)`–`(C.5)`) | Single-period Pigou UE/SO benchmark ($\mathrm{PoA} = 4/3$ for $\beta = 1$); two-day alternating rotation tensor and mode-averaged times $\overline{t}_P, \overline{t}_{NP}$; Pareto improvement for $p \in (0, 1]$, $\beta \ge 1$; Bernoulli linear bound, $O(p^2)$ Taylor remainder, and small-$p$ ratio limit; Price of Anarchy monotonicity and non-monotonicity witnesses. |
| [`Papers/arxiv_2507_02961/TensorScheduling.lean`](Papers/arxiv_2507_02961/TensorScheduling.lean) | Section 3.2 (Tensor Representation, CP, and Tucker Decompositions) | 8-mode `TrafficAxis` tensor isometry; CP synthesis, rank bounds, Frobenius error identity, and exact rank-3 morning-peak witness (`(0.50, 0.30, 0.20)`); factor-guided rotation schedules and 4-week (`D = 20`) school drop-off savings identity; Tucker synthesis, sequential mode products, and CP-to-orthogonal-Tucker conversion. |
| [`Papers/arxiv_2507_02961/BeckmannAndAD.lean`](Papers/arxiv_2507_02961/BeckmannAndAD.lean) | Section 2.3 (`main.tex` lines 398–400), Section 2.6 (`main.tex` lines 651–664, diagonal link-performance Jacobian), Appendix B (`(B.5)`–`(B.11)`) | Beckmann link-integral objective, BPR primitive, convexity/strict convexity, variational inequality & Wardrop equilibrium equivalence, existence (Hartman–Stampacchia), link-flow uniqueness; chain-rule Fréchet derivative $\partial \mathbf{t}_{OD}/\partial \mathbf{f}_{OD}$; reduced nonlinear program `(B.5)` KKT stationarity and adjoint recursion `(B.7)`–`(B.11)`. |
| [`Papers/arxiv_2507_02961/ADMMCoupling.lean`](Papers/arxiv_2507_02961/ADMMCoupling.lean) | Sections 4.2–4.3 (`main.tex` lines 931–977, 1015–1025) | Partitioned two-block `TwoBlockADMM` `(x_S, x_NS), (z_S, z_NS)` with coupling $C x_S + D z_S = b$, augmented Lagrangian, dual update, and $O(1/N)$ convex ergodic convergence; temporal sync and spatial resource coupling; passenger–vehicle constraint $F_L^P \le \omega \odot F_L^V$ with explicit BPR saddle-point and rate witnesses. |
| [`Papers/arxiv_2507_02961/NeuralBackprop.lean`](Papers/arxiv_2507_02961/NeuralBackprop.lean) | Appendix B (`(B.1)`–`(B.4c)`) | Layered Hilbert-space forward pass `nnForwardAt`, equivalence of unconstrained ERM `(B.1)` and constrained `(B.2)`, Lagrangian `(B.3)` Hilbert-space gradients `(B.4a)`–`(B.4c)`, backward adjoint recursion `nnAdjointBackward`, end-to-end sample/empirical loss gradients, and 2-layer nonlinear MSE witness. |
| [`Papers/arxiv_2507_02961/ErrataCounterexamples.lean`](Papers/arxiv_2507_02961/ErrataCounterexamples.lean) | Sections 2.2, 2.3, 3.1, Appendix B | Concrete counterexamples on genuine carriers and paired amended statements for the four compiled-source discrepancies detailed in `## Formalization Notes`. |
| [`Papers/arxiv_2507_02961.lean`](Papers/arxiv_2507_02961/) | Complete umbrella | Top-level module re-exporting all seven verified submodules. |

## Verification

Every submodule and the umbrella module compile cleanly with zero `sorry`s, pass `runLinter`, `module-system`, and axiom checks (`propext`, `Classical.choice`, `Quot.sound` only):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2507_02961
lake exe axioms --module Papers.arxiv_2507_02961
```
