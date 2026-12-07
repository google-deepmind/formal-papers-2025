# Formalization of `arXiv:2509.06676v2`: Convergence Rate of the Douglas–Rachford Splitting Algorithm

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of the compiled manuscript
`INFORMS-IJOC-Template.tex` (lines 1–819, stopping strictly at
`\end{document}` and excluding the uncompiled draft fragment after `\end{document}`), built on
`Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the convergence rate of the Douglas-Rachford splitting algorithm*
- **Author(s)**: Hadi Abbaszadehpeivasti, Moslem Zamani
- **Copyright**: Copyright © 2025 Hadi Abbaszadehpeivasti and Moslem Zamani (retained under the
  source license; no separate verbatim copyright command is present in the compiled LaTeX source).
- **Source**: [https://arxiv.org/abs/2509.06676](https://arxiv.org/abs/2509.06676)
  (`arXiv:2509.06676v2`, `math.OC`, preprint dated 2025-09-13; LaTeX source staged at
  `INFORMS-IJOC-Template.tex`, lines 1–819).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source preprint is provided without warranties of any kind;
  see Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 formalization modules
  (`Papers/arxiv_2509_06676.lean`, `Papers/arxiv_2509_06676/*.lean`) and companion documentation
  (`Papers/arxiv_2509_06676/README.md`) are an AI-generated adaptation from the source preprint,
  translating its definitions, algorithms, theorems, remarks, and conjectures into formal Lean 4
  statements and proofs. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Mathematical Scope

- **Proved results**: Every formal theorem, proposition, and lemma in compiled Sections 1–5.2 is
  proved unconditionally on `EuclideanSpace ℝ (Fin n)` (and at general real Hilbert space generality
  in the underlying `PaperLib` modules).
- **Conjecture 1 (`\label{Conjecture_1}`, lines 371–376)**: Formalized as
  `Papers.arxiv_2509_06676.Conjecture1` and **refuted** by
  `Papers.arxiv_2509_06676.not_conjecture1` using a smooth strongly convex quadratic 1D
  example (`g(x) = 100‖x‖²`, `B = 0`, `β = 1`, `γ = 1/2`, `λ = 3/2`, `N = 2`).
- **Remaining open conjectures**: `Papers.arxiv_2509_06676.Conjecture2` (`\label{Conjecture_2}`,
  lines 594–599), `Papers.arxiv_2509_06676.ConjectureSilverDRS` (second `\label{Conjecture_2}`,
  lines 742–748), and `Papers.arxiv_2509_06676.Conjecture4` (`\label{Conjecture_4}`, lines 780–785)
  are formalized as explicit `Prop` definitions accompanied by non-degenerate quadratic sanity
  witnesses on `EuclideanSpace ℝ (Fin 2)`.
- **Remark and proof-step notes**: Four mathematical points in unnumbered prose remarks and a
  displayed proof derivation (lines 355, 359–367, 428, and 513–520) are documented collegially
  under `## Formalization Notes` below, with compiling Lean counterexamples and sharp repaired
  statements in [`Errata.lean`](Papers/arxiv_2509_06676/Errata.lean).

## Module Structure & Source Correspondence

| Module | Compiled Source Scope (`INFORMS-IJOC-Template.tex`) | Key Declarations (`Papers.arxiv_2509_06676`) |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2509_06676/Defs.lean) | Sec. 1–2, Sec. 5 & 5.2 Algorithms (`DRS`, `assumption`, `sec:preliminaries`, `DRS_O`, `assumption2`, `ADRS_O`, lines 173–257, 548–592, 756–774) | `drsW`, `drsX`, `drsY`, `Assumption1`, `IsClosedProperConvex`, `isClosed_epigraph_iff_lowerSemicontinuous`, `IsLSmoothConvex`, `drsCompositeW`, `drsCompositeW_eq_drsW`, `Assumption2`, `adrsPair`, `adrsW`, `adrsU`, `adrsX`, `adrsY`, `exists_nontrivial_assumption1`, `exists_nontrivial_assumption2` |
| [`Sublinear.lean`](Papers/arxiv_2509_06676/Sublinear.lean) | Sec. 3 (`Sub_s`, `thm:main_rate`, `thm_Lower`, cocoercive tightness, `Conjecture_1`, lines 260–377) | `main_rate`, `main_rate_drs`, `lower_bound_exact_all_init`, `lower_bound_exact`, `lower_bound_exact_witness`, `lower_bound_exact_fin`, `lower_bound_cocoercive`, `lower_bound_cocoercive_unit_gamma`, `Conjecture1`, `not_conjecture1` |
| [`Linear.lean`](Papers/arxiv_2509_06676/Linear.lean) | Sec. 4 (`Lin_S`, `\eqref{ER}`, `Th.L`, `Th.LtoE`, `\eqref{Q_G_G_D}`, Prop. RSM, lines 378–545) | `drSublevel`, `linear_rate_of_errorBound`, `infDist_drsW_le_pow_mul_of_errorBound`, `sqrt_two_div_sub_one_le_of_hasErrorBoundOn`, `errorBound_of_linear_rate`, `errorBound_of_drsW_linear_rate`, `satisfiesErrorBoundOn_drSublevel_iff_exists_linear_rate`, `errorBound_of_restrictedStronglyMonotone`, `rate_restrictedStronglyMonotone_mem_Ioo`, `linear_rate_of_restrictedStronglyMonotone` |
| [`Composite.lean`](Papers/arxiv_2509_06676/Composite.lean) | Sec. 5, 5.1, 5.2 (`Comp_S`, `Conjecture_2`, `lemma`, Silver Stepsize Theorem, Huber tightness for all `k ≥ 1` and `n ≥ 1`, Silver DRS, `Conjecture_4`, lines 546–785) | `isMinOn_composite_iff_mem_zeroSet`, `composite_xStar_isMinOn_of_fixedPt`, `Conjecture2`, `conjecture2_quadratic_witness`, `silver_gd_lyapunov_nonneg`, `silver_gd_rate`, `silver_gd_rate_of_L_smooth`, `silver_gd_tight_huber`, `drsSilverW`, `ConjectureSilverDRS`, `conjectureSilverDRS_quadratic_witness`, `Conjecture4`, `conjecture4_quadratic_witness` |
| [`Errata.lean`](Papers/arxiv_2509_06676/Errata.lean) | Remark and proof-step counterexamples and sharp repairs (lines 355, 359–367, 428, 513–520) | `erratum1_distP_yN_ne`, `repaired1_distP_yN_eq`, `repaired1_norm_yN_sub_xN_eq`, `exists_unit_init_fe_mem_P`, `erratum2_mu_lt_two_div_lam_sub_one`, `repaired2_sqrt_two_div_sub_one_le`, `erratum3_prop_rsm_displayed_identity_ne`, `erratum3_prop_rsm_identity_eq_of_bxStar_zero`, `repaired3_prop_rsm_holds_shifted`, `erratum4_cocoercive_drOperator_ne`, `repaired4_cocoercive_rescaled`, `repaired4_cocoercive_opposite_drOperator_eq` |
| [`../arxiv-2509.06676.lean`](Papers/arxiv_2509_06676/) | Umbrella module | Re-exports `Defs`, `Sublinear`, `Linear`, `Composite`, `Errata` |

Reusable domain-agnostic foundations developed alongside this formalization reside in
`PaperLib.Optimization.FirstOrder.ProximalMoreau.Basic`
(`Optimization.ProxMoreau.IsClosedProperConvex`),
`PaperLib.Optimization.MonotoneOperator.DouglasRachford` (Peaceman–Rachford/Douglas–Rachford
operators, averagedness, cocoercive sums, exact $O(1/N)$ PEP proof, error-bound linear convergence
and restricted strong monotonicity SOS inequality), and
`PaperLib.Optimization.FirstOrder.SilverStepsize` (silver ratio, recursive schedule, inductive
Lyapunov proof, $L$-smooth rate, Huber regularization and sharpness).

## Formalization Notes

All formal theorem, proposition, and lemma statements in `INFORMS-IJOC-Template.tex` (lines 1–819, `arXiv:2509.06676v2`) hold as stated and are proved unconditionally in `Sublinear.lean`, `Linear.lean`, and `Composite.lean`. Four mathematical claims in unnumbered prose remarks and an intermediate displayed derivation are clarified below with compiling standard-Lean-axioms counterexamples and sharp repaired statements in [`Errata.lean`](Papers/arxiv_2509_06676/Errata.lean):

1. **Convex-feasibility distance to `P` when $w^N \in P$ (`INFORMS-IJOC-Template.tex:355`, `arXiv:2509.06676v2`)**:
   In the two-subspace feasibility construction $0 \in N_P(x) + N_Q(x)$ on $\mathbb{R}^2$ with $P = \{(x, 0) : x \in \mathbb{R}\}$ and $Q = \{(x, x / \sqrt{N - 1}) : x \in \mathbb{R}\}$, selecting a unit vector $w^1$ so that $w^N \in P$ gives $x^N = \Pi_P(w^N) = w^N$ and $y^N = \Pi_Q(2 x^N - w^N) = \Pi_Q(w^N)$. Because the orthogonal projection of $w^N$ onto $Q$ has second coordinate $\|w^N\| \cos\theta \sin\theta$ ($\cos\theta = \sqrt{(N - 1)/N}$, $\sin\theta = 1/\sqrt{N}$), the distance to $P$ is $\mathrm{D}_P(y^N) = \sqrt{(N - 1)^N / N^{N + 1}}$ rather than $\sqrt{(N - 1)^{N - 1} / N^N}$, whereas $\sqrt{(N - 1)^{N - 1} / N^N}$ equals $\|y^N - x^N\|$.
   - Counterexample: `Papers.arxiv_2509_06676.erratum1_distP_yN_ne` ($N = 2$, $\gamma = 1$, $\lambda = 1$, $w^1 = (1/\sqrt{2}, -1/\sqrt{2})$, where $\mathrm{dist}(y^2, P) = \sqrt{1/8} \neq \sqrt{1/4}$).
   - Sharp repairs: `Papers.arxiv_2509_06676.repaired1_distP_yN_eq`, `Papers.arxiv_2509_06676.repaired1_norm_yN_sub_xN_eq`, and `Papers.arxiv_2509_06676.exists_unit_init_fe_mem_P`.

2. **Lower bound on the error-bound modulus $\mu$ (`INFORMS-IJOC-Template.tex:428`, `arXiv:2509.06676v2`)**:
   The remark following Theorem `\ref{Th.L}` states that $\mu$ cannot take a value less than $\frac{2}{\lambda} - 1$. Nonnegativity of the radicand in $\sqrt{1 - \mu^{-2}(\frac{2}{\lambda} - 1)}$ instead requires $\mu^2 \ge \frac{2}{\lambda} - 1$, i.e., $\mu \ge \sqrt{\frac{2}{\lambda} - 1}$; whenever $\lambda \in (0, 1)$, one has $\sqrt{\frac{2}{\lambda} - 1} < \frac{2}{\lambda} - 1$, so values $\mu < \frac{2}{\lambda} - 1$ can satisfy the error-bound condition `\eqref{ER}` even when $w^1 \notin W^\star$.
   - Counterexamples: `Papers.arxiv_2509_06676.erratum2_mu_lt_two_div_lam_sub_one` and `Papers.arxiv_2509_06676.exists_counterexample_mu_lt_two_div_sub_one` ($A = N_{\{0\}}$, $B = 0$, $\gamma = 1$, $\lambda = 1/2$, $w^1 \notin W^\star = \{0\}$, where `HasErrorBoundOn T Set.univ 2` holds with $\mu = 2 < 3 = \frac{2}{1/2} - 1$).
   - Sharp repairs: `Papers.arxiv_2509_06676.repaired2_sqrt_two_div_sub_one_le` and `Papers.arxiv_2509_06676.sqrt_two_div_sub_one_le_of_hasErrorBoundOn`.

3. **$B(x^\star)$ shift in the displayed SOS identity for restricted strong monotonicity (`INFORMS-IJOC-Template.tex:513–520`, `arXiv:2509.06676v2`)**:
   In the proof of the restricted strong monotonicity proposition (after normalizing $\beta = 1$ and $x^\star = 0$ with $w^\star = x^\star + \gamma B(x^\star)$), the displayed algebraic identity writes unshifted $u_x = B x^k$ and $u_y = B y^k$ inside the subtracted sum-of-squares terms, which holds when $B(x^\star) = 0$ but fails when $B(x^\star) \neq 0$ (and the unexpanded $\frac{1}{\bar\mu_f - 1}$ quotient has a removable singularity at $\bar\mu_f = 1$). Shifting the auxiliary variables by $B(x^\star)$ yields an exact three-square identity establishing the proposition unconditionally for all $B(x^\star)$.
   - Counterexample & zero-shift check: `Papers.arxiv_2509_06676.erratum3_prop_rsm_displayed_identity_ne` ($A = N_{\{0\}}$, $B(x) = x + 1$, $\beta = \gamma = \lambda = 1$, $\mu_f = 1/2$, $x^\star = 0$, $w = 2$, giving `propRsmPaperLHS = 0 ≠ -20 = propRsmPaperDisplayedRHS`) and `Papers.arxiv_2509_06676.erratum3_prop_rsm_identity_eq_of_bxStar_zero`.
   - Sharp repair: `Papers.arxiv_2509_06676.repaired3_prop_rsm_holds_shifted` (and `Papers.arxiv_2509_06676.errorBound_of_restrictedStronglyMonotone`).

4. **Operator sign and $\gamma$-scaling in the cocoercivity tightness example (`INFORMS-IJOC-Template.tex:359–367`, `arXiv:2509.06676v2`)**:
   For $N \ge 2$, setting $B = 0$ and $Ax = \frac{1}{\sqrt{N - 1}}(-x_2, x_1)^T$ gives a DR operator $T_{\mathrm{coc}} = (I + \gamma A)^{-1}$ that at $\gamma = 1, \lambda = 1$ is the transpose rotation $T_{\mathrm{lower}}^T$ rather than $T_{\mathrm{lower}}$ pointwise (while preserving `\eqref{eq_b}` at $\gamma = 1$, formalized in `Papers.arxiv_2509_06676.lower_bound_cocoercive_unit_gamma`), and for $\gamma \neq 1$ requires $1/\gamma$ scaling on $A$ to attain `\eqref{eq_b}`.
   - Counterexample: `Papers.arxiv_2509_06676.erratum4_cocoercive_drOperator_ne` ($N = 2$, $w^1 = (1, 0)^T$: at $\gamma = 1$, $T_{\mathrm{lower}} w^1 = (1/2, 1/2)^T \neq (1/2, -1/2)^T = T_{\mathrm{coc}} w^1$; at $\gamma = 2$, $\|T_{\mathrm{coc}} w^2 - w^2\|^2 = 4/25 \neq 1/4$).
   - Sharp repairs: `Papers.arxiv_2509_06676.repaired4_cocoercive_rescaled` (matching `Papers.arxiv_2509_06676.lower_bound_cocoercive` for all $\gamma > 0$) and `Papers.arxiv_2509_06676.repaired4_cocoercive_opposite_drOperator_eq`.

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
```
