# Formalization of *From STLS to Projection-based Dictionary Selection in Sparse Regression for System Identification* (`arXiv:2512.14404v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, remarks, and
appendix derivations in:

> Hangjun Cho, Fabio V. G. Amaral, Andrei A. Klishin, Cassio M. Oishi, and Steven L. Brunton,
> *From STLS to Projection-based Dictionary Selection in Sparse Regression for System Identification*,
> `arXiv:2512.14404v1` (2025).

## Formalization Notes

Source: Hangjun Cho, Fabio V. G. Amaral, Andrei A. Klishin, Cassio M. Oishi, Steven L. Brunton,
*From STLS to Projection-based Dictionary Selection in Sparse Regression for System Identification*,
`arxiv_main.tex` (`arXiv:2512.14404v1`).

All items below concern compiled statements in `arxiv_main.tex` that do not hold as stated
even under all standing hypotheses of the paper (full column rank, unit-norm columns where assumed,
and nonzero target vector $y$). Each item is paired with a formal counterexample in
`Papers/arxiv_2512_14404/ErrataCounterexamples.lean` and a sharp amended theorem in the main
formalization modules, all proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

---

### 1. Swapped subspace inclusion in Lemma 4 (Szedmák Theorem 8)

- **Location**: `arxiv_main.tex:1201–1204` (Appendix C, Collection of Proofs).
- **Literal statement**: States that $\mathcal{P} = \mathcal{P}_{\mathcal{D}_1} - \mathcal{P}_{\mathcal{D}_2}$ is an orthogonal projection if and only if $\mathrm{span}(\mathcal{D}_1) \subset \mathrm{span}(\mathcal{D}_2)$.
- **Issue**: The inclusion is reversed. When $\mathrm{span}(\mathcal{D}_1) \subsetneq \mathrm{span}(\mathcal{D}_2)$, the operator $\mathcal{P}_{\mathcal{D}_1} - \mathcal{P}_{\mathcal{D}_2}$ equals $-\mathcal{P}_{\mathrm{span}(\mathcal{D}_2) \cap \mathrm{span}(\mathcal{D}_1)^\perp}$, which satisfies $\mathcal{P}^2 = -\mathcal{P} \neq \mathcal{P}$ and is therefore not idempotent.
- **Counterexample**: `Papers.arxiv_2512_14404.counterexample_szedmak_swapped_inclusion` in `ErrataCounterexamples.lean` (exhibiting $U = \mathbb{R} e_0 \subsetneq V = \mathbb{R}^2$ in $\mathbb{R}^2$).
- **Formalization**: `Papers.arxiv_2512_14404.starProjection_sub_isIdempotentElem_iff` and `Papers.arxiv_2512_14404.starProjection_sub_eq_inf_orthogonal` in `Projections.lean` prove the sharp equivalence `IsIdempotentElem (U.starProjection - V.starProjection) ↔ V ≤ U` and identify the difference with `(U ⊓ Vᗮ).starProjection`.

---

### 2. Strict inequality in score monotonicity, Equation (3.3)

- **Location**: `arxiv_main.tex:489–491` (Section 3.1, Equation (3.3)).
- **Literal statement**: $\mathrm{Score}(\mathbf{d}_i; D, y) < \mathrm{Score}(D_{\mathrm{sub}}; D, y)$ for all $d_i \in \mathcal{D}_{\mathrm{sub}}$.
- **Issue**: The inequality is non-strict (`≤`), not strict (`<`). Equality holds whenever $|\mathcal{D}_{\mathrm{sub}}| = 1$, and even for $|\mathcal{D}_{\mathrm{sub}}| \ge 2$ whenever the remaining items in $\mathcal{D}_{\mathrm{sub}} \setminus \{d_i\}$ contribute zero additional projection difference (for example, $y = e_0$, $D = I_2$, $\mathcal{D}_{\mathrm{sub}} = \{0, 1\}$, $i = 0$). Note that the proof of Proposition 2 (Appendix C.3, `arxiv_main.tex:1261`) itself uses the non-strict form `≤`.
- **Counterexample**: `Papers.arxiv_2512_14404.counterexample_score_strict_ineq` in `ErrataCounterexamples.lean` (on $D = I_2$, $y = e_0$, $S = \{0, 1\}$, $i = 0$).
- **Formalization**: `Papers.arxiv_2512_14404.itemScore_le_dictScore_of_mem` and `Papers.arxiv_2512_14404.dictScore_mono` in `ScoresAndGramSchmidt.lean`.

---

### 3. Missing column deletion on the right-hand side of the ideal-case erasure identity

- **Location**: `arxiv_main.tex:661–662` (Section 4.2).
- **Literal statement**: For $y = \sum_{j \in \mathcal{D}_{\mathrm{sub}}} c_j \mathbf{d}_j$ and $i_0 \in \mathcal{D}_{\mathrm{sub}}$, writes
  $$\|\mathcal{P}_D y - \mathcal{P}_{D_{\mathrm{sub}} \setminus d_{i_0}} y\|_2 = |c_{i_0}| \|(\mathcal{I} - \mathcal{P}_{D_{\mathrm{sub}}}) \mathbf{d}_{i_0}\|_2.$$
- **Issue**: Since $\mathbf{d}_{i_0} \in \mathrm{span}(D_{\mathrm{sub}})$, the projection $(\mathcal{I} - \mathcal{P}_{D_{\mathrm{sub}}}) \mathbf{d}_{i_0}$ is identically zero, whereas the left-hand side is strictly positive whenever $c_{i_0} \neq 0$ and $D$ has full column rank. The right-hand projection should be onto $D_{\mathrm{sub}} \setminus \{d_{i_0}\}$.
- **Counterexample**: `Papers.arxiv_2512_14404.counterexample_ideal_erase_rhs_typo` in `ErrataCounterexamples.lean` (on $D = I_2$, $S_{\mathrm{sub}} = \{0\}$, $c = (1, 0)$, $y = e_0$, where LHS $= 1$ and literal RHS $= 0$).
- **Formalization**: `Papers.arxiv_2512_14404.norm_projDiff_ideal_erase_one` in `Algorithms.lean` proves `‖(fullProj D - dictProj D (S_sub \ {i₀})) y‖ = |c i₀| * ‖colVec D i₀ - dictProj D (S_sub \ {i₀}) (colVec D i₀)‖`.

---

### 4. Missing square root on multiplicity `ℓ` in Proposition 3, Equation (4.3)

- **Location**: `arxiv_main.tex:689–702` (Section 4.3, Proposition 3, Equation (4.3)) and proof in Appendix C.4 at `arxiv_main.tex:1305–1306`.
- **Literal statement**: Assumes that for every $T \subset [n]$ with $|T| = n - k$ and $|T \cap S^0| = \ell \le k$,
  $$(2n - 2k - \ell)\lambda_2 + 2\varepsilon \le \ell \sqrt{R(G, \vec{c}_{T \cap S^0})}\,\lambda_1,$$
  and concludes $\mathcal{D}_{n-k} = S^0$.
- **Issue**: In the proof (Appendix C.4, `arxiv_main.tex:1305–1306`), the Euclidean norm of the $\ell$-dimensional vector $\vec{c}_{T \cap S^0}$ with entries $|c_i| \ge \lambda_1$ is bounded below by $\ell \lambda_1$ instead of $\sqrt{\ell}\,\lambda_1$. For $\ell \ge 2$, $\sqrt{\ell} < \ell$, so the literal condition (4.3) (even as a strict inequality) is too weak to guarantee that $[n] \setminus S^0$ minimizes the score among all $(n-k)$-subsets. In addition, the literal non-strict inequality `≤` does not rule out ties between $\mathcal{A}_{n-k} = [n] \setminus S^0$ and competing subsets $T$ (only strict `<` enforces uniqueness of $\mathcal{D}_{n-k} = S^0$).
- **Counterexample**: `Papers.arxiv_2512_14404.counterexample_prop3_literal` in `ErrataCounterexamples.lean` constructs an explicit $4 \times 4$ full-column-rank, unit-column dictionary (`prop3D`) with $n = 4$, $k = 2$, $S^0 = \{0, 1\}$, $c = (1, 1, 1/5, 1/5)$, $\lambda_1 = 1$, $\lambda_2 = 1/5$, $\varepsilon = 0$ satisfying the literal strict inequality (4.3) for every $T$ with $|T| = 2$ and $|T \cap S^0| \ge 1$, yet $\mathrm{Score}(D_{\{0,1\}}; D, y) < \mathrm{Score}(D_{[4] \setminus S^0}; D, y)$, so $[4] \setminus S^0$ is not an ESR minimizer and $\mathcal{D}_2 \neq S^0$.
- **Formalization**: `Papers.arxiv_2512_14404.isEsrRemovalSet_compl_of_rayleigh_le` (non-strict inequality with $\sqrt{\ell}$ implies $[n] \setminus S^0$ is an ESR minimizer) and `Papers.arxiv_2512_14404.esr_recovers_stls_support_unique` / `esr_recovers_stls_support_of_fullProj` (strict inequality with $\sqrt{\ell}$ implies $\mathcal{D}_{n-k} = S^0$ uniquely) in `Alignment.lean`.

---

### 5. Step count, gap coefficient, and terminal-set identification in Theorem 1 (Equation (4.4) and Remark)

- **Location**: `arxiv_main.tex:708–718` (Section 4.3, Theorem 1, Equation (4.4), and the following Remark) and proof in Appendix C.5 at `arxiv_main.tex:1313–1354`.
- **Literal statement**: Under the setting of Proposition 3 (`|S^0| = k < n`), assumes $\omega < \omega_i$ and
  $$(2k - 1)\lambda_2 + 2\varepsilon \le \lambda_1 \omega,$$
  and concludes $J^{k-1} = \mathcal{A}_{n-k}$, with the Remark claiming $\{j^0, \ldots, j^{k-1}\} = [n] \setminus S^0$ without Equation (4.3).
- **Issues**: Three interrelated indexing discrepancies occur because the number of surviving elements $k = |S^0|$ and the number of removed elements $r = n - k = |[n] \setminus S^0|$ are conflated, and the surviving GBSR set $J^{r-1}$ is equated to the removed ESR set $\mathcal{A}_{n-k}$ rather than the surviving ESR set $\mathcal{D}_{n-k} = [n] \setminus \mathcal{A}_{n-k} = S^0$:
  1. **Surviving vs. removed set (`J^{k-1} = \mathcal{A}_{n-k}`)**: Even when $k = n - k$ (e.g. $n = 2$, $k = 1$), $J^0 = S^0 = \{0\}$ and $\mathcal{A}_1 = [2] \setminus S^0 = \{1\}$ are disjoint.
  2. **Step count ($k$ vs. $n - k$)**: Removing all elements of $[n] \setminus S^0$ requires $n - k$ GBSR iterations ($m = 0, \ldots, n - k - 1$), not $k$ iterations. Whenever $k < n - k$, $\{j^0, \ldots, j^{k-1}\}$ has cardinality at most $k < n - k = |[n] \setminus S^0|$ and cannot equal $[n] \setminus S^0$.
  3. **Gap coefficient ($2k - 1$ vs. $2(n - k) - 1$)**: At iteration $m \le n - k - 1$, combining the upper bound $(m+1)\lambda_2 + \varepsilon$ on the score of removing an irrelevant item with the lower bound $\lambda_1 \omega - m\lambda_2 - \varepsilon$ on the score of removing an active support item (Appendix C.5) requires $(2m + 1)\lambda_2 + 2\varepsilon \le \lambda_1 \omega$, whose worst case over $m \le n - k - 1$ is $(2(n - k) - 1)\lambda_2 + 2\varepsilon \le \lambda_1 \omega$, not $(2k - 1)\lambda_2 + 2\varepsilon \le \lambda_1 \omega$.
- **Counterexamples** (in `ErrataCounterexamples.lean`):
  - `Papers.arxiv_2512_14404.counterexample_thm1_literal_disjoint_sets` ($n = 2$, $k = 1$, $D = I_2$: all hypotheses of amended Proposition 3 and literal Theorem 1 hold, yet $J^0 = S^0$ and $\mathcal{A}_1 = \{1\}$ are disjoint).
  - `Papers.arxiv_2512_14404.counterexample_thm1_literal_remark_and_stepcount` ($n = 3$, $k = 1$, $D = I_3$: even under amended Proposition 3 and repaired Equation (4.4), any $k$-step GBSR run satisfies $\{j^0\} \neq [3] \setminus S^0$, $J^0 \neq S^0$, and $J^0 \neq \mathcal{A}_2$).
  - `Papers.arxiv_2512_14404.counterexample_thm1_literal_2k_minus_1` ($n = 3$, $k = 1$, non-orthogonal unit-column $3 \times 3$ dictionary `thm1D` with $\lambda_1 = 1$, $\lambda_2 = 7/10$, $\varepsilon = 0$, $\omega = 3/4$: satisfies the literal $(2k - 1)\lambda_2 + 2\varepsilon \le \lambda_1\omega$, yet every $(n-k)$-step GBSR run removes $0 \in S^0$ at step $1$ and terminates at $J^1 = \{1\} \neq S^0$).
- **Formalization**: `Papers.arxiv_2512_14404.gbsr_removes_compl_support` (Remark without Equation (4.3): under $(2(n-k) - 1)\lambda_2 + 2\varepsilon \le \lambda_1\omega$, every $(n-k)$-step GBSR run removes exactly $[n] \setminus S^0$ and yields $J^{n-k-1} = S^0$) and `Papers.arxiv_2512_14404.gbsr_aligns_with_esr` (combined with amended Proposition 3, $J^{n-k-1} = [n] \setminus \mathcal{A}_{n-k} = \mathcal{D}_{n-k} = S^0$) in `Alignment.lean`, together with the joint non-orthogonal noisy witness `Papers.arxiv_2512_14404.exists_nonorthogonal_alignment_witness`.

---

### 6. Missing square root on Cauchy–Green Gram integral in Appendix B (Equation (B.1))

- **Location**: `arxiv_main.tex:1156–1157` (Appendix B, Equation (B.1)).
- **Literal statement**: Citing Kaszás–Haller (2020), asserts that for any $\delta > 0$, there exists $\varepsilon_0 > 0$ such that for $\varepsilon < \varepsilon_0$ and $t \ge t_0$,
  $$|x^\varepsilon(t) - x^0(t)| \le \varepsilon \left(\int_0^t \Lambda_s^t(x^0(s))\,ds + \delta\right) \|g(x^0(\cdot))\|_{L^2([t_0, t])},$$
  where $\Lambda_s^t(x^0(s)) = \lambda_{\max}(\Phi(t; s, x^0(s))^\top \Phi(t; s, x^0(s))) = \|\Phi(t; s, x^0(s))\|^2$.
- **Issue**: As noted in Footnote 1 (`arxiv_main.tex:1159`), the cited Kaszás–Haller (2020) bound uses the $L^1$-in-time integral $\int_{t_0}^t \sqrt{\Lambda_s^t(x^0(s))}\,ds = \int_{t_0}^t \|\Phi(t; s, x^0(s))\|\,ds$ paired with the $L^\infty([t_0, t])$ norm $\sup_{s \in [t_0, t]} \|g(x^0(s))\|$. Replacing $\|g\|_{L^\infty([t_0, t])}$ by $\|g\|_{L^2([t_0, t])}$ via Cauchy–Schwarz requires the $L^2$ factor $\sqrt{\int_{t_0}^t \Lambda_s^t(x^0(s))\,ds} = \sqrt{\int_{t_0}^t \|\Phi(t; s, x^0(s))\|^2\,ds}$ rather than the unsquared-root integral $\int_{t_0}^t \Lambda_s^t(x^0(s))\,ds$. Without the square root, for short time intervals $[0, t]$ with $t < 1$ (e.g., $t = 1/4$), $\int_0^t \Lambda_s^t\,ds$ scales as $t$ rather than $\sqrt{t}$, so the literal right-hand side is strictly smaller than $|x^\varepsilon(t) - x^0(t)|$ for every $\varepsilon > 0$. (In addition, the displayed integral writes lower limit $0$ instead of $t_0$.)
- **Counterexample**: `Papers.arxiv_2512_14404.counterexample_kaszas_haller_literal` in `ErrataCounterexamples.lean` exhibits $E = \mathbb{R}$, $f = 0$, $g(x) = e_0$, $t_0 = 0$, $t = 1/4$, $\delta = 1/8$, $x_0 = 0$, where for every $\varepsilon_0 > 0$ there exist $0 < \varepsilon < \varepsilon_0$ and exact trajectories $x^0, x^\varepsilon$ with $\|x^\varepsilon(1/4) - x^0(1/4)\| = \varepsilon/4$, strictly exceeding the literal bound $\varepsilon(\int_0^{1/4} 1\,ds + 1/8)\sqrt{\int_0^{1/4} 1\,ds} = \frac{3}{16}\varepsilon$.
- **Formalization**: `TrajectoryRecovery.lean` proves both the original Kaszás–Haller $L^\infty$ bound (`kaszas_haller_l_infty_bound`), the Cauchy–Schwarz-repaired $L^2$ asymptotic bound (`kaszas_haller_l2_bound`, plus its SINDy specialization `ode_trajectory_kaszas_haller_sindy_bound`), the exact non-asymptotic Alekseev $L^2$ flow-sensitivity bound (`ode_trajectory_flowSensitivity_l2_bound`), and the unconditional Grönwall perturbation bounds (`ode_trajectory_gronwall_bound`, `ode_trajectory_l2_perturbation_bound`, `ode_trajectory_l2_perturbation_bound_total`).

---

### 7. Minor notational typos in definitions and appendix formulas

For completeness, the following minor notational slips in `arxiv_main.tex` are harmonized in the formal definitions (without constituting separate mathematical discrepancies in the theorems):
- In Section 2.6 (`arxiv_main.tex:432–436`), the weak PDE-FIND display on line 434 omits the scalar weights $w_{(s-1)m+j}$ inside the sum and writes $L^2(\Omega)$ as shorthand for $L^2(\Omega \times (0, T))$ (`weak_pde_find_identity` and `weak_pde_find_linear_system` in `Applications.lean` integrate over the spatiotemporal domain $\Omega \times (0, T)$ and include the explicit coefficients $w_{s,j}$).
- In the (GBSR) recursion (Section 3.2.2, `arxiv_main.tex:547–548`), the index set uses $m$ in place of $n$ for the number of columns, writes $\ell \notin J^{i-1}$ instead of $\ell \in J^{i-1}$ for the remaining candidates, and omits $j^0$ from $\{j^1, \ldots, j^{i-1}\} \cup \{\ell\}$ (`IsGbsrRun` in `Defs.lean` uses the intended $n$-column recursion over $\ell \in J^{i-1}$ removing $\{j^0, \ldots, j^{i-1}, \ell\}$).
- In Equation (3.5) (Section 3.2.2, `arxiv_main.tex:553`), $b_i$ is written $\mathrm{Score}(J^i; D, y)$ rather than $\mathrm{Score}([n] \setminus J^i; D, y)$ (`gbsrScoreSeq` in `Defs.lean` measures the score of the removed set $[n] \setminus J^i$ so that $b_i$ is the greedy counterpart of $a_{i+1}$).
- In Equation (3.1) (Section 3.1, `arxiv_main.tex:476`), the left-hand side writes $\mathcal{P}_{D_{\mathrm{sub}}}$ instead of $\mathcal{P}_{D \setminus D_{\mathrm{sub}}}$ (`norm_sq_projDiff_eq_sum_gramSchmidt` in `ScoresAndGramSchmidt.lean` uses $\mathcal{P}_D - \mathcal{P}_{D \setminus D_{\mathrm{sub}}}$ matching the score definition and Equation (3.2)).
- In Appendix B (`arxiv_main.tex:1157, 1185`), Equation (B.1) writes lower limit $0$ instead of $t_0$, and the SINDy display on line 1185 omits the perturbation factor $\varepsilon$ (`kaszas_haller_l2_bound` and `ode_trajectory_kaszas_haller_sindy_bound` in `TrajectoryRecovery.lean` integrate over $[t_0, t]$ and retain $\varepsilon$).
- In Appendix D.1 (Z-SINDy free energy, `arxiv_main.tex:1382–1384`), the first line omits the square on the residual norm and writes $+\lambda |S|$ instead of $-\lambda |S|$ when converting $\min$ to $\max$ (`zSindy_tradeoff_sq_eq` in `ZSindyAndOmp.lean` proves the exact squared-norm identity).
- In the OMP coefficient identities of Appendix D.3 (`arxiv_main.tex:1428, 1433`), the notation $[P_{D_{S^k \cup \{i\}}} y]_{k+1}$ denotes the $(k+1)$-st pseudoinverse coefficient $[D_{S^k \cup \{i\}}^\dagger y]_{k+1}$, and the absolute value bars are swapped between those two displayed formulas (`constrainedPinvCoeffs_insert_eq` and `omp_abs_coeff_eq_score_div` in `ZSindyAndOmp.lean` state the exact signed and absolute identities).

## Source & Attribution

- **Title**: *From STLS to Projection-based Dictionary Selection in Sparse Regression for System Identification*
- **Author(s)**: Hangjun Cho, Fabio V. G. Amaral, Andrei A. Klishin, Cassio M. Oishi, Steven L. Brunton
- **Copyright**: Copyright © 2025 Hangjun Cho, Fabio V. G. Amaral, Andrei A. Klishin, Cassio M. Oishi, Steven L. Brunton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.14404 (`arXiv:2512.14404v1`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Zero `sorry`s and standard Lean axioms only**: Every declaration in `Papers.arxiv_2512_14404` is proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with no external megatheorem axioms or unproved hypotheses.
- **Canonical carriers**: Built on `Mathlib` finite-dimensional inner-product projections (`Submodule.starProjection`), Gram–Schmidt orthonormalization (`InnerProductSpace.gramSchmidtNormed`), Grönwall's inequality (`gronwallBound`), and shared `PaperLib` matrix, PDE, and ODE flow carriers (`Matrix.pinv`, `Matrix.colSubspace`, `Matrix.orthColProjMatrix`, `Matrix.pinvLsCoeffs`, `Matrix.IsLeastSquaresSol`, `Matrix.rayleighQuotient`, `MultiIndex`, `partialDerivVec`, `ODE.autFlow`, `ODE.flowSensitivity`).
- **Formalization notes and adjusted formulations**: Six literal mathematical statements in `arxiv_main.tex` (`arXiv:2512.14404v1`) — the subspace-inclusion direction in Lemma 4 (Appendix C, citing Szedmák Theorem 8, `arxiv_main.tex:1201–1204`), the strict inequality in Equation (3.3) (`arxiv_main.tex:490`), the right-hand projection in the ideal-case erasure formula (`arxiv_main.tex:661–662`), the multiplicity factor `ℓ` vs. `√ℓ` in Proposition 3 (Equation (4.3), `arxiv_main.tex:689–702`), the step count / gap coefficient / surviving-vs.-removed-set identification in Theorem 1 (Equation (4.4) and its Remark, `arxiv_main.tex:708–718`), and the missing square root on the Cauchy–Green Gram integral in Appendix B (Equation (B.1), `arxiv_main.tex:1156–1157`) — are formally refuted on genuine carriers in `ErrataCounterexamples.lean` and amended and proved in `Projections.lean`, `ScoresAndGramSchmidt.lean`, `Algorithms.lean`, `Alignment.lean`, and `TrajectoryRecovery.lean` (including the joint non-orthogonal noisy witness `exists_nonorthogonal_alignment_witness`). See [Formalization Notes](#formalization-notes) for full details.
- **Non-theorem content**: Section 5 (empirical ODE/PDE/POD numerical simulations and benchmark plots) and Section 6 (prose conclusion) contain no mathematical theorems; the Pareto score definition appearing in Section 5.1.1 is formalized in `Defs.lean`.

## Module Map

All declarations live in `namespace Papers.arxiv_2512_14404` inside [`Papers/arxiv_2512_14404/`](Papers/arxiv_2512_14404/).

| Module | Summary |
|---|---|
| `Defs.lean` | Dictionary columns (`colVec`), submatrices (`subDict`), full column rank (`FullColumnRank`), orthogonal column-space projections (`dictProj`, `fullProj`, `singleProj`), projected scores (`dictScore`, `itemScore`), Pareto and extra-sum-of-squares quantities (`paretoScore`, `ssRegTotal`, `ssRegSub`, `ssRegDiff`), `ℓ⁰` objective (`l0Norm`, `vecSupport`, `l0Obj`), constrained least squares (`IsConstrainedLsSol`), and iterative schemes (`stlsSeq`, `IsEsrRemovalSet`, `IsGbsrRun`, `IsGfsrRun`, `IsSsrRun`, `IsOmpRun`). |
| `Projections.lean` | Projection-difference characterization (repaired Lemma 4 / Szedmák Theorem 8), comparison-error identity (Equation (2.3)), extra-sum-of-squares identities, and Lemma 2 (Foucart–Rauhut Lemma 3.4) for support-constrained least squares. |
| `ScoresAndGramSchmidt.lean` | Lemma 1, Remark 1 (Equation (2.2)), Lemma 3, repaired non-strict score monotonicity (Equation (3.3)), stepwise score update, and Gram–Schmidt orthogonal telescoping decomposition (Equations (3.1)–(3.2)). |
| `Algorithms.lean` | Ideal-case ESR data pattern and mutual-incoherence lower bound (Section 4.2), 3-column GBSR suboptimality witness (Section 3.2.2), `ℓ⁰` monotonicity for STLS and GBSR (Proposition 1), and first-step STLS deletion (Proposition 2). |
| `Alignment.lean` | Projected Gram matrix (`projectedGram`) and Rayleigh-quotient lower bound, amended Proposition 3, amended Theorem 1 and its Remark without Equation (4.3), orthonormal specialization, GBSR run existence, and a joint non-orthogonal noisy witness. |
| `ZSindyAndOmp.lean` | Appendix D.1 Z-SINDy free-energy equivalence and sparsity-tradeoff identities, and Appendix D.3 OMP correlation, block-pseudoinverse, and score identities. |
| `TrajectoryRecovery.lean` | Appendix B trajectory-recovery results: fundamental matrix `Φ(t; s, x)` and Cauchy–Green Gram-eigenvalue spectral identity, Kaszás–Haller `L^∞` and repaired `L²` perturbation bounds, exact non-asymptotic Alekseev `L²` flow-sensitivity bound, SINDy specialization, and unconditional Grönwall trajectory bounds. |
| `Applications.lean` | Weak-SINDy ODE integration by parts and polynomial test functions (Section 2.5), and general `(1 + d)`-dimensional spatiotemporal multi-index PDE-FIND weak identity and multi-test linear system on open domains `Ω ⊆ ℝ^d` plus 1+1D specialization (Section 2.6). |
| `ErrataCounterexamples.lean` | Standard-Lean-axioms counterexamples refuting each of the six literal mathematical discrepancies documented in `## Formalization Notes`. |

## Paper-to-Lean Correspondence

| Paper Reference (`arxiv_main.tex`) | Lean Declaration(s) in `Papers.arxiv_2512_14404` |
|---|---|
| Sec. 2.1–2.2, 2.4, 3.1–3.2, 5.1.1, App. D.3, E (Core definitions & algorithms) | `colVec`, `subDict`, `FullColumnRank`, `dictProj`, `fullProj`, `dictScore`, `itemScore`, `paretoScore`, `ssRegTotal`, `ssRegSub`, `ssRegDiff`, `l0Norm`, `l0Obj`, `IsConstrainedLsSol`, `stlsSeq`, `IsEsrRemovalSet`, `IsGbsrRun`, `IsGfsrRun`, `IsSsrRun`, `IsOmpRun` (`Defs.lean`) |
| App. C, Lemma 4 (Szedmák Theorem 8, lines 1201–1204) | `starProjection_sub_eq_inf_orthogonal`, `starProjection_sub_isIdempotentElem_iff` (`Projections.lean`); `counterexample_szedmak_swapped_inclusion` (`ErrataCounterexamples.lean`) |
| Sec. 2.2, Eq. (2.3) (lines 348–350) | `norm_sq_sub_dictProj_eq` (`Projections.lean`) |
| Sec. 2.2, Lemma 2 (Foucart–Rauhut Lemma 3.4, lines 353–361) | `isConstrainedLsSol_iff_dictProj`, `IsConstrainedLsSol.normal_eq`, `isConstrainedLsSol_constrainedPinvCoeffs`, `IsConstrainedLsSol.eq_constrainedPinvCoeffs` (`Projections.lean`) |
| Sec. 2.2 & App. C.1, Lemma 1 (lines 329–334, 1208–1240) | `abs_constrainedPinvCoeffs_eq`, `abs_pinv_mulVec_eq` (`ScoresAndGramSchmidt.lean`) |
| Sec. 2.2, Remark 1, Eq. (2.2) (lines 335–340) | `stls_first_drop_iff`, `stls_first_drop_of_mem_colSubspace_erase` (`ScoresAndGramSchmidt.lean`) |
| Sec. 2.5, Weak-SINDy ODE weak form (lines 392–410) | `weakSindy_ode_ibp`, `weakSindyPolyTestFn`, `weakSindy_polyTestFn_vanish`, `hasDerivAt_weakSindyPolyTestFn` (`Applications.lean`) |
| Sec. 2.6, PDE-FIND weak form & multi-test linear system (lines 413–437) | `spatialCoords`, `timeCoord`, `spatiotemporalDomain`, `setIntegral_mul_partialDerivVec_eq`, `weak_pde_find_identity`, `weak_pde_find_linear_system`, `ibp_iteratedDeriv`, `weak_pde_find_identity_1d` (`Applications.lean`) |
| Sec. 3.1 & App. C.2, Lemma 3 (lines 464–470, 1242–1255) | `dictScore_nonneg`, `dictScore_le_one` (`ScoresAndGramSchmidt.lean`) |
| Sec. 3.1, Eqs. (3.1)–(3.2) (lines 472–487) | `norm_sq_projDiff_eq_sum_gramSchmidt`, `dictScore_sq_eq_sum_stepwise_itemScore` (`ScoresAndGramSchmidt.lean`) |
| Sec. 3.1, Eq. (3.3) (lines 488–491) | `dictScore_mono`, `itemScore_le_dictScore_of_mem` (`ScoresAndGramSchmidt.lean`); `counterexample_score_strict_ineq` (`ErrataCounterexamples.lean`) |
| Sec. 3.1, Extra-SS formulas (lines 493–509) | `ssRegTotal_eq_inner`, `ssRegTotal_eq_pinv_dotProduct`, `ssRegDiff_eq_norm_sq` (`Projections.lean`) |
| Sec. 3.2.2, GBSR suboptimality (lines 558–561) | `exists_gbsr_strictly_suboptimal` (`Algorithms.lean`) |
| Sec. 4.1, Proposition 1, Eq. (4.1) (lines 619–635) | `l0Obj_stlsSeq_succ_le`, `l0Obj_stlsSeq_antitone`, `l0_one_step_decrease_of_small_score`, `l0Obj_gbsr_step_le`, `l0Obj_gbsr_antitone` (`Algorithms.lean`) |
| Sec. 4.2, Ideal-case data pattern & incoherence bound (lines 639–668) | `dictScore_eq_zero_of_subset_compl`, `esrMinScore_ideal_eq_zero`, `isEsrRemovalSet_ideal_iff`, `esrMinScore_ideal_succ_pos`, `norm_projDiff_ideal_erase_one`, `norm_projDiff_ideal_erase_one_ge_of_incoherence` (`Algorithms.lean`); `counterexample_ideal_erase_rhs_typo` (`ErrataCounterexamples.lean`) |
| Sec. 4.3 & App. C.3, Proposition 2, Eq. (4.2) (lines 679–685, 1257–1268) | `fullColumnRank_of_colResidual_pos`, `stls_first_drop_of_dictScore_le`, `stls_first_drop_of_dictScore_lt` (`Algorithms.lean`) |
| Sec. 4.3 & App. C.4, Proposition 3, Eq. (4.3), Remark (lines 689–705, 1270–1310) | `projectedGram`, `norm_projDiff_ge_rayleigh`, `isEsrRemovalSet_compl_of_rayleigh_le`, `esr_recovers_stls_support_unique`, `esr_recovers_stls_support_of_fullProj`, `orthonormal_projectedGram_eq_one` (`Alignment.lean`); `counterexample_prop3_literal` (`ErrataCounterexamples.lean`) |
| Sec. 4.3 & App. C.5, Theorem 1, Eq. (4.4), Remark (lines 708–718, 1313–1354) | `gbsr_removes_compl_support`, `gbsr_aligns_with_esr`, `exists_isGbsrRun`, `exists_nonorthogonal_alignment_witness` (`Alignment.lean`); `counterexample_thm1_literal_disjoint_sets`, `counterexample_thm1_literal_remark_and_stepcount`, `counterexample_thm1_literal_2k_minus_1` (`ErrataCounterexamples.lean`) |
| App. B, Recovery of dynamics & Eq. (B.1) (lines 1149–1194) | `ode_trajectory_gronwall_bound`, `ode_trajectory_gronwall_bound_of_lipschitzWith`, `ode_trajectory_l2_perturbation_bound`, `ode_trajectory_l2_perturbation_bound_total`, `fundamentalMatrix`, `clmGramMatrix`, `gramMaxEigenvalue`, `gramMaxEigenvalue_eq_opNorm_sq`, `kaszas_haller_l_infty_bound`, `kaszas_haller_l2_bound`, `ode_trajectory_flowSensitivity_l2_bound`, `ode_trajectory_kaszas_haller_sindy_bound` (`TrajectoryRecovery.lean`); `counterexample_kaszas_haller_literal` (`ErrataCounterexamples.lean`) |
| App. D.1, Z-SINDy free energy (lines 1361–1391) | `ssRegSub_eq_gram_inv_quadForm`, `norm_sq_sub_dictProj_eq_sub_ssRegSub`, `zSindyFreeEnergy`, `zSindy_freeEnergy_eq_residual_form`, `zSindy_tradeoff_sq_eq` (`ZSindyAndOmp.lean`) |
| App. D.3, OMP identities (lines 1404–1435) | `omp_inner_residual_eq`, `constrainedPinvCoeffs_insert_eq`, `omp_abs_coeff_eq_score_div`, `omp_inner_residual_eq_norm_projDiff`, `omp_inner_residual_eq_score`, `IsOmpRun.residual_eq` (`ZSindyAndOmp.lean`) |
