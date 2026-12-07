# A Self-Adaptive Subgradient Extragradient Method with Conjugate Gradient-Type Direction for Pseudomonotone Variational Inequalities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of **arXiv:2505.03614v1**, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms or imported megatheorems.

## Formalization Notes

This file records seven statement and proof-hypothesis discrepancies identified while formalizing `arXiv:2505.03614v1` (`subgrad-extragrad-cg-draft1.tex`). For each item, the Lean formalization provides both a machine-checked counterexample to the literal unamended statement (on genuine Hilbert-space carriers satisfying the paper's standing assumptions) and the amended theorem matching the mathematical argument in the text.

---

### 1. Reversed Sign in Definition 2.1(iii) (Pseudomonotonicity)

- **Source location**: `subgrad-extragrad-cg-draft1.tex`, Section 2, Definition 2.1(iii), line 302 (`arXiv:2505.03614v1`).
- **Note**: Definition 2.1(iii) prints
  $$\langle x - y, B(x) \rangle \ge 0 \implies \langle x - y, B(y) \rangle \ge 0,$$
  whereas Karamardian's definition of pseudomonotonicity (which is the direction used in Lemma 3.2, line 412, and Theorem 3.4, line 568) is
  $$\langle B(x), y - x \rangle \ge 0 \implies \langle B(y), y - x \rangle \ge 0.$$
  With $x - y$ in place of $y - x$, even the identity operator $B = \mathrm{id}$ on $H = \mathbb{R}$ fails the printed implication at $x = 1, y = -1$: $(1 - (-1)) \cdot 1 = 2 \ge 0$, while $(1 - (-1)) \cdot (-1) = -2 < 0$.
- **Lean counterexample**: `Papers.arxiv_2505_03614.not_reversedSignPseudomonotone_id_real` in [`Preliminaries.lean`](Papers/arxiv_2505_03614/Preliminaries.lean).
- **Formalization**: `Papers.arxiv_2505_03614.IsPseudoMonotoneOperator` (`Preliminaries.lean`) and `GameTheory.IsPseudoMonotoneOperatorOn`.

---

### 2. Ambient Quantifier in Definition 2.2(iv) (Metric Projection Inequality)

- **Source location**: `subgrad-extragrad-cg-draft1.tex`, Section 2, Definition 2.2(iv), line 313 (`arXiv:2505.03614v1`).
- **Note**: Property (iv) prints $\|P_C(x) - y\|^2 \le \|x - y\|^2 - \|P_C(x) - x\|^2$ for all $y \in H$ rather than for all $y \in C$. On $H = \mathbb{R}$ with the nonempty closed convex set $C = [0, \infty)$ and $x = y = -1 \in H$, $P_C(-1) = 0$, giving $\|P_C(x) - y\|^2 = 1 > -1 = \|x - y\|^2 - \|P_C(x) - x\|^2$. (In Definition 2.2(ii), line 311 also swaps $x$ and $y$ in $\|x - P_C(y)\| = \inf \|x - y\|$, formalized in standard form as `Papers.arxiv_2505_03614.norm_sub_nearestPointProj_eq_infDist` and `Papers.arxiv_2505_03614.norm_sub_nearestPointProj_eq_iInf`.)
- **Lean counterexample**: `Papers.arxiv_2505_03614.exists_norm_nearestPointProj_sub_sq_gt_real` in [`Preliminaries.lean`](Papers/arxiv_2505_03614/Preliminaries.lean).
- **Formalization**: `Papers.arxiv_2505_03614.norm_nearestPointProj_sub_sq_le` (`Preliminaries.lean`), proved for all $y \in C$.

---

### 3. Sign Typo in Lemma 2.3(iii) (Affine Norm-Square Identity)

- **Source location**: `subgrad-extragrad-cg-draft1.tex`, Section 2, Lemma 2.3(iii), line 322 (`arXiv:2505.03614v1`).
- **Note**: Lemma 2.3(iii) writes $\|(1 - \alpha) x - \alpha y\|^2$ on the left-hand side of
  $$\|(1 - \alpha) x + \alpha y\|^2 = (1 - \alpha)\|x\|^2 + \alpha\|y\|^2 - \alpha(1 - \alpha)\|x - y\|^2.$$
  On $H = \mathbb{R}$ at $x = 1$, $y = 1$, and $\alpha = 1/2$, the printed left-hand side is $0$ whereas the right-hand side is $1$.
- **Lean counterexample**: `Papers.arxiv_2505_03614.exists_norm_one_sub_smul_sub_smul_sq_ne_real` in [`Preliminaries.lean`](Papers/arxiv_2505_03614/Preliminaries.lean).
- **Formalization**: `norm_one_sub_smul_add_smul_sq` and `Papers.arxiv_2505_03614.norm_smul_add_one_sub_smul_sq` (`Preliminaries.lean`).

---

### 4. Circular Half-Space Formula in Algorithm 1, Step 2

- **Source location**: `subgrad-extragrad-cg-draft1.tex`, Section 3, Algorithm 1, Step 2, lines 370–371 (`arXiv:2505.03614v1`).
- **Note**: Step 2 prints
  $$y_j = P_{T_j}(x_j - \lambda_j B(w_j)), \qquad T_j := \{z \in H : \langle x_j - \lambda_j B(w_j) - y_j, z - y_j \rangle \ge 0\}.$$
  Besides defining $T_j$ in terms of $y_j$, the point $u_j := x_j - \lambda_j B(w_j)$ always satisfies $\langle u_j - y_j, u_j - y_j \rangle = \|u_j - y_j\|^2 \ge 0$, so $u_j \in T_j$ for every $y_j \in H$; hence $y_j = P_{T_j}(u_j)$ forces $y_j = x_j - \lambda_j B(w_j)$ unconditionally (`Papers.arxiv_2505_03614.eq_of_eq_nearestPointProj_printedHalfSpace`), omitting the feasible set $C$ from the extragradient step. On $H = \mathbb{R}$, $C = [0, \infty)$, $B \equiv 1$ (monotone, $1$-Lipschitz, $\mathrm{VIP}(B, C) = \{0\}$), $\mu = 1/2$, $\psi = 1$, $\lambda_0 = 1$, $\alpha_j = 1/(j + 2)$, $\Gamma_j = 0$, and $x_0 = \rho = 0 \in C$, the resulting iterate sequence is $x_j = -j / 2 \to -\infty$, violating both Lemma 3.2 and Theorem 3.4. In the proof of Lemma 3.2 (`\eqref{TT01}`, lines 449–450), the paper uses the standard subgradient extragradient half-space
  $$T_j := \{z \in H : \langle x_j + \lambda_j d_{j+1} - w_j, z - w_j \rangle \le 0\}.$$
- **Lean counterexamples**: `Papers.arxiv_2505_03614.eq_of_eq_nearestPointProj_printedHalfSpace`, `Papers.arxiv_2505_03614.printedAlgoX_const_one_real_assumptions`, `Papers.arxiv_2505_03614.printedAlgoX_const_one_real_eq`, `Papers.arxiv_2505_03614.not_bddAbove_norm_printedAlgoX_const_one_real`, and `Papers.arxiv_2505_03614.not_tendsto_printedAlgoX_const_one_real` in [`Algorithm.lean`](Papers/arxiv_2505_03614/Algorithm.lean).
- **Formalization**: `Papers.arxiv_2505_03614.segmHalfSpace` (`Algorithm.lean`).

---

### 5. Initial Step-Size Threshold in Lemma 3.1

- **Source location**: `subgrad-extragrad-cg-draft1.tex`, Section 3, Lemma 3.1, line 394 (`arXiv:2505.03614v1`).
- **Note**: Lemma 3.1 states $\lambda_j \ge \mu / L$ unconditionally, whereas its proof (line 400) establishes the sharp lower bound $\lambda_j \ge \min\{\mu / L, \lambda_0\}$. When $0 < \lambda_0 < \mu / L$ (for example on $H = \mathbb{R}$, $C = \mathbb{R}$, $B = \mathrm{id}$ with $L = 1$, $\mu = 1/2$, and $\lambda_0 = 1/4$), $\lambda_0 = 1/4 < 1/2 = \mu / L$.
- **Lean counterexample**: `Papers.arxiv_2505_03614.exists_algoStepSize_lt_div_real` in [`Algorithm.lean`](Papers/arxiv_2505_03614/Algorithm.lean).
- **Lean repairs**: `Papers.arxiv_2505_03614.min_div_le_algoStepSize` ($\min\{\mu / L, \lambda_0\} \le \lambda_j$), `Papers.arxiv_2505_03614.exists_pos_tendsto_algoStepSize`, and `Papers.arxiv_2505_03614.div_le_algoStepSize_of_le` ($\mu / L \le \lambda_j$ under $\mu / L \le \lambda_0$) in [`Algorithm.lean`](Papers/arxiv_2505_03614/Algorithm.lean).

---

### 6. Eventual Nonnegativity of $q_j$ in Lemma 3.3 (`\eqref{strg1}`)

- **Source location**: `subgrad-extragrad-cg-draft1.tex`, Section 3, Lemma 3.3, equation `\eqref{strg1}`, line 498 (`arXiv:2505.03614v1`).
- **Note**: Inequality `\eqref{strg1}` ($\|x_{j+1} - z\|^2 \le (1 - \alpha_j)\|x_j - z\|^2 + \alpha_j V_j$) drops the term $-q_j(\|x_j - w_j\|^2 + \|w_j - y_j\|^2)$ from `\eqref{TT02}`, which requires $q_j \ge 0$ (established eventually for $j \ge \bar N$ in Lemma 3.2, line 465). At $j = 0$ with large $\lambda_0$ (for example $H = \mathbb{R}$, $C = \mathbb{R}$, $B = \mathrm{id}$, $z = \rho = 0$, $\Gamma \equiv 0$, $\mu = 1/2$, $\psi = 1$, $\lambda_0 = 10$, $\alpha_j = 1/(j + 2)$, and $x_0 = 1$), $q_0 < 0$ and $\|x_1 - z\|^2 = (91/2)^2 > 1/2 = (1 - \alpha_0)\|x_0 - z\|^2 + \alpha_0 V_0$. In addition, Lemma 3.2 (line 478) and Theorem 3.4 do not require $(\lambda_j / \alpha_j)\Gamma_j$ to be bounded; summability $\sum_j \Gamma_j < \infty$ from $(A_4)$ suffices directly via summable remainder tails.
- **Lean counterexample**: `Papers.arxiv_2505_03614.exists_norm_algoX_succ_sub_sq_gt_strg1_zero_real` in [`Algorithm.lean`](Papers/arxiv_2505_03614/Algorithm.lean).
- **Lean repairs**: `Papers.arxiv_2505_03614.norm_algoX_succ_sub_sq_le_one_sub_add_mul_V_of_algoQ_nonneg`, `Papers.arxiv_2505_03614.eventually_norm_algoX_succ_sub_sq_le_one_sub_add_mul_V`, and `Papers.arxiv_2505_03614.eventually_norm_algoX_succ_sub_sq_le_summable_add` in [`Algorithm.lean`](Papers/arxiv_2505_03614/Algorithm.lean), paired with `Papers.arxiv_2505_03614.he_yang_tendsto_zero_of_summable_add` in [`Preliminaries.lean`](Papers/arxiv_2505_03614/Preliminaries.lean).

---

### 7. Weak-Continuity Hypothesis in Theorem 3.4 and Infinite-Dimensional Behavior in Example 4.2

- **Compiled source locations**: `subgrad-extragrad-cg-draft1.tex`, Section 3, Assumption 1(A₃) (line 352) and Theorem 3.4 (lines 530–533, 556–579), together with Section 4, Example 4.2 (, lines 660–664) (`arXiv:2505.03614v1`).
- **Note**: Assumption 1($A_3$) assumes only that $B : H \to H$ is pseudomonotone and Lipschitz continuous, whereas line 570 of the proof of Theorem 3.4 invokes sequential weak continuity of $B$ on $C$ to ensure $\liminf_{i \to \infty} \|B(x_{j_i})\| > 0$ when $B(\tau) \ne 0$. Without a weak-closedness condition in infinite dimensions, the weak-cluster-point step (lines 556–579) fails on $H = \ell^2(\mathbb{N}, \mathbb{R})$ over $C = \overline B(0, 1)$: the globally pseudomonotone, $5$-Lipschitz operator `Papers.arxiv_2505_03614.erratum7Op` satisfies $(A_1)$–$(A_3)$ with $\mathrm{VIP}(B, C) = \{e_0\}$, while $u_n = e_{n+1} \in C$ satisfies $u_n \rightharpoonup 0 \in C$, $\|B(u_n)\| \to 0$, and $\langle B(u_n), s - u_n \rangle \to 0$ for all $s \in C$, yet $0 \notin \mathrm{VIP}(B, C)$. Conversely, in Example 4.2, the operator $\Phi(x) = (7 - \|x\|)x$ on $C = \overline B(0, 5) \subset \ell^2(\mathbb{N}, \mathbb{R})$ is pseudomonotone and $7$-Lipschitz (hence $11$-Lipschitz) on $C$, but fails sequential weak continuity on $C$ (`u_k = e_0 + e_{k+1} \rightharpoonup e_0`) and fails global pseudomonotonicity and global Lipschitz continuity outside $C$. Both Theorem 3.4 and Example 4.2 are reconciled under weak zero-closedness (`Papers.arxiv_2505_03614.IsWeaklyZeroClosedOn`), which is strictly weaker than sequential weak continuity on $C$ and holds for the radially clamped extension $\widetilde{\Phi}(x) = (7 - \min\{\|x\|, 5\})x$ on $\ell^2(\mathbb{N}, \mathbb{R})$.
- **Lean counterexamples**: `Papers.arxiv_2505_03614.erratum7_weak_cluster_counterexample` in [`Convergence.lean`](Papers/arxiv_2505_03614/Convergence.lean), together with `Papers.arxiv_2505_03614.not_isPseudoMonotoneOperator_ballPhi`, `Papers.arxiv_2505_03614.not_exists_lipschitzWith_ballPhi`, and `Papers.arxiv_2505_03614.not_isSeqWeakContinuousOn_ballFiveSet_ballPhi` in [`Examples.lean`](Papers/arxiv_2505_03614/Examples.lean).
- **Lean repairs**: `Papers.arxiv_2505_03614.tendsto_algoX_of_isWeaklyZeroClosedOn`, `Papers.arxiv_2505_03614.tendsto_algoX_of_isSeqWeakContinuousOn`, `Papers.arxiv_2505_03614.tendsto_algoX_of_isMonotoneOperatorOn`, `Papers.arxiv_2505_03614.tendsto_algoX_of_isMonotoneOperator`, and `Papers.arxiv_2505_03614.tendsto_algoX_of_finiteDimensional` in [`Convergence.lean`](Papers/arxiv_2505_03614/Convergence.lean), and `Papers.arxiv_2505_03614.tendsto_algoX_clampedBallPhi` in [`Examples.lean`](Papers/arxiv_2505_03614/Examples.lean).

## Source & Attribution

- **Title**: *A self-adaptive subgradient extragradient method with conjugate gradient-type direction for pseudomonotone variational inequalities*
- **Authors**: Ibrahim Arzuka, Parin Chaipunya, and Poom Kumam
- **Copyright**: Copyright © 2025 Ibrahim Arzuka, Parin Chaipunya, and Poom Kumam (retained under the Creative Commons license below)
- **Source**: https://arxiv.org/abs/2505.03614 (`arXiv:2505.03614v1`, submitted 6 May 2025; `math.OC`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed on an "as-is" and "as-available" basis without warranties or conditions of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2505_03614.lean` and `Papers/arxiv_2505_03614/*.lean`, together with `README.md`, constitute an AI-generated formalization adapted from `arXiv:2505.03614v1`, translating and formalizing its mathematical definitions, lemmas, theorems, examples, and statement repairs in Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

Given a real Hilbert space $H$, a nonempty closed convex feasible set $C \subseteq H$, and an operator $B : H \to H$, the variational inequality problem $\mathrm{VIP}(B, C)$ seeks $x^* \in C$ such that

$$\langle B(x^*), x - x^* \rangle \ge 0 \quad \text{for all } x \in C.$$

The paper introduces a Halpern-anchored self-adaptive subgradient extragradient method (`Papers.arxiv_2505_03614.algoX`) incorporating a safeguarded conjugate-gradient direction $d_{j+1} = -B(x_j) + \Theta_j d_j$ with $\Theta_j = \Gamma_j / \max\{\|d_j\|, \psi\}$, a single projection $w_j = P_C(x_j + \lambda_j d_{j+1})$ onto $C$, a closed-form projection $y_j = P_{T_j}(x_j - \lambda_j B(w_j))$ onto a separating half-space $T_j \supseteq C$, a Halpern convex combination $x_{j+1} = \alpha_j \rho + (1 - \alpha_j) y_j$, and a nonincreasing self-adaptive step-size rule $\lambda_{j+1}$ requiring no prior knowledge of the Lipschitz constant $L$ of $B$.

- **Formalized in full (under standard Lean axioms)**:
  - All definitions, metric-projection characterizations, half-space closed-form projections, Minty variational characterizations, norm-square identities, Opial's lemma, and the He–Yang / Maingé two-inequality scalar convergence lemma (Section 2).
  - Algorithm 1, Lemma 3.1 (antitonicity, positive lower bound, and positive limit of $\lambda_j$), Lemma 3.2 (one-step quasi-Fejér estimates and boundedness of $\{x_j\}$, $\{w_j\}$, and $\{y_j\}$ under $\sum_j \Gamma_j < \infty$), Lemma 3.3 (descent and Halpern–Xu inequalities), and Theorem 3.4 (strong convergence $x_j \to P_{\mathrm{VIP}(B, C)}(\rho)$ under weak zero-closedness, sequential weak continuity on $C$, operator monotonicity, or finite dimensionality, together with an infinite-dimensional joint non-vacuity witness on $\ell^2(\mathbb{N}, \mathbb{R})$) (Section 3).
  - Mathematical formulations and structural/convergence theorems for all three benchmark problems in Section 4: Sun's nonlinear variational inequality on $\mathbb{R}_+^d$ (3-strong monotonicity of the tridiagonal linear part, coercivity, nontrivial solution existence via Hartman–Stampacchia, and `Algo3` schedule properties), the infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ closed-ball problem $\Phi(x) = (7 - \|x\|)x$ and its radially clamped extension (closed-form ball projection, unique solution $\{0\}$, subset pseudomonotonicity, non-monotonicity, sharp $7$-Lipschitz bound, failure of sequential weak continuity, satisfaction of weak zero-closedness, and strong convergence $x_j \to 0$), and Nemirovski's Policeman–Burglar matrix game (skew-symmetric monotone variational operator, equivalence between saddle points and $\mathrm{VIP}$ solutions on product probability simplices, saddle-point existence, and strong convergence to the nearest equilibrium).
- **Out of scope**: Empirical MATLAB runtime measurements and numerical convergence plots in Figures 4.1–4.3 (`sun.eps`, `Mp.eps`, `pol.eps`) comparing `Algo1`–`Algo4`.
- **Statement discrepancies**: Seven minor typographical and hypothesis discrepancies in `arXiv:2505.03614v1` are documented with machine-checked counterexamples and amended statements in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper Section (`arXiv:2505.03614v1`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2505_03614`) |
|:--- |:--- |:--- |
| Section 2: Preliminaries (, Defs. 2.1–2.2, Lemmas 2.3–2.5) | [`Preliminaries.lean`](Papers/arxiv_2505_03614/Preliminaries.lean) | `vipSet`, `IsPseudoMonotoneOperator`, `IsSeqWeakContinuousOn`, `IsWeaklyZeroClosedOn`, `mem_vipSet_iff_minty`, `isClosed_vipSet`, `convex_vipSet`, `inner_sub_nearestPointProj_le_zero`, `norm_nearestPointProj_sub_sq_le`, `halfSpace`, `nearestPointProj_halfSpace`, `norm_smul_add_one_sub_smul_sq`, `he_yang_tendsto_zero`, `he_yang_tendsto_zero_of_summable_add` |
| Section 3: Algorithm & Boundedness (, Assumption 1, Algorithm 1, Lemmas 3.1–3.3) | [`Algorithm.lean`](Papers/arxiv_2505_03614/Algorithm.lean) | `algoX`, `algoDir`, `algoTheta`, `algoW`, `segmHalfSpace`, `algoY`, `algoStepSize`, `antitone_algoStepSize`, `min_div_le_algoStepSize`, `exists_pos_tendsto_algoStepSize`, `bddAbove_norm_algoX_sub`, `isBounded_range_algoX`, `norm_algoX_succ_sub_sq_le_sub_xi_add_phi`, `eventually_norm_algoX_succ_sub_sq_le_one_sub_add_mul_V` |
| Section 3: Strong Convergence (, Theorem 3.4) | [`Convergence.lean`](Papers/arxiv_2505_03614/Convergence.lean) | `tendsto_norm_algoX_sub_algoW_zero_of_tendsto_algoXi`, `mem_vipSet_of_tendsto_toWeakSpace_of_isWeaklyZeroClosedOn`, `tendsto_algoX_of_isWeaklyZeroClosedOn`, `tendsto_algoX_of_isSeqWeakContinuousOn`, `tendsto_algoX_of_isMonotoneOperator`, `tendsto_algoX_of_finiteDimensional`, `intended_domain_nonvacuity_ell2` |
| Section 4: Numerical Examples & Matrix Game (, Examples 4.1–4.3) | [`Examples.lean`](Papers/arxiv_2505_03614/Examples.lean) | `sunNonnegOrthant`, `sunPhi`, `isStronglyMonotoneOperator_three_sunB2`, `exists_ne_zero_mem_vipSet_sunPhi`, `algo3Alpha`, `algo3Gamma`, `ballFiveSet`, `nearestPointProj_ballFiveSet`, `ballPhi`, `clampedBallPhi`, `tendsto_algoX_clampedBallPhi`, `policemanBurglarMatrix`, `matrixGameOp`, `mem_vipSet_matrixGameOp_iff_isSaddlePointOn`, `tendsto_algoX_policemanBurglar` |
| Paper Umbrella | [`../arxiv-2505.03614.lean`](Papers/arxiv_2505_03614/) | Re-exports all four modules above |
