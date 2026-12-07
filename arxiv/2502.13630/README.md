# Formalization of *New Quantum Algorithm For Solving Linear System of Equations* (`arXiv:2502.13630`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Nhat A. Nghiem, *New Quantum Algorithm For Solving Linear
System of Equations* (`arXiv:2502.13630`), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *New Quantum Algorithm For Solving Linear System of Equations*
- **Author(s)**: Nhat A. Nghiem
- **Copyright**: Copyright © 2025 Nhat A. Nghiem (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.13630 (`arXiv:2502.13630v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Summary

This formalization covers every sound definition, preliminary lemma, algebraic/convexity result,
recurrence, and appendix identity in `main.tex` under standard
Lean axioms (including a complete, self-contained proof of Lemma 7 / Gilyén et al. 2019
Theorem 30 from real Fejér–Riesz complementation, QSP/QSVT, and binomial–Chebyshev
error-function approximation), and formally refutes the paper's headline **Theorem 1**
(`thm: newlinearsolver`, `main.tex:512-517`) together with five specific technical claims in
Sections 3–4 and Appendices C–D.

## Formalization Notes

All observations below refer to the compiled source `main.tex`
(`arXiv:2502.13630`), and each discrepancy is witnessed by a public zero-`sorry` theorem under
standard Lean axioms in `Papers/arxiv_2502_13630/Refutations.lean`:

1. **Theorem 1 (`thm: newlinearsolver`, `main.tex:512-517`, `arXiv:2502.13630`)**:
   On the $1$-sparse real symmetric positive-definite diagonal family
   `Papers.arxiv_2502_13630.hardDiagSystem`,
   $A^{(z)} = \mathrm{diag}(1/2, \ldots, 1/(10\sqrt{n}), \ldots, 1/2)$ ($z \in \mathrm{Fin}\,n$,
   $n \ge 2$) with fixed right-hand side $\mathbf{b} = \frac{1}{\sqrt{n}}\mathbf{1}$, every
   instance satisfies all standing hypotheses of Section 2 (with standing-hypothesis non-vacuity
   also witnessed by `Papers.arxiv_2502_13630.validLinearSystem_nonvacuous` via
   `Papers.arxiv_2502_13630.twoByTwoSystem`) and shares the identical diagonal
   sparsity pattern (so any sparse location oracle is $z$-independent). Because
   $\lvert (A^{(z)})^{-1}\mathbf{b}\rangle$ places squared weight at least $25/26$ on basis state
   $\lvert z\rangle$, Ambainis's adversary theorem
   (`Cslib.Quantum.one_sub_two_mul_sqrt_mul_sqrt_le_two_mul_mul_sqrt_value`) forces at least
   $\sqrt{n - 1}/8$ queries to the entry oracle
   (`Papers.arxiv_2502_13630.hardDiagSystem_query_lower_bound`), refuting any
   $\mathcal{O}(s^2 \delta^{-1}(\log n + s^2)\log^{3.5}(s/\delta))$ upper bound unconditionally
   (`Papers.arxiv_2502_13630.thm_newlinearsolver_refuted`,
   `Papers.arxiv_2502_13630.thm_newlinearsolver_tensor_refuted`). No numbered downstream
   theorems or corollaries depend on Theorem 1 (it is the sole main theorem of the paper).

2. **Section 3 regularized objective minimizer (`main.tex:224, 380`, `arXiv:2502.13630`)**:
   Minimizing $f(\mathbf{x}) = \frac{1}{2}\Vert\mathbf{x}\Vert^2 + \frac{1}{2}\Vert A\mathbf{x} - \mathbf{b}\Vert^2$
   yields the Ridge-regularized minimizer $\mathbf{x}^* = (I + A^\top A)^{-1} A^\top \mathbf{b}$
   (`Papers.arxiv_2502_13630.ridgeObjective_minimizer_unique`), which differs from
   $A^{-1}\mathbf{b}$ both unnormalized and as a normalized quantum state up to arbitrary global
   phase (`Papers.arxiv_2502_13630.ridgeMinimizer_ne_linearSolution`). Moreover, as the
   condition number $\kappa \to \infty$, $\lvert \mathbf{x}^*\rangle$ and
   $\lvert A^{-1}\mathbf{b}\rangle$ become asymptotically orthogonal
   (`Papers.arxiv_2502_13630.ridgeMinimizer_state_almost_orthogonal_as_kappa_large`).

3. **Section 4 step-size restriction $\alpha < 4 / (6T)$ (`main.tex:501-511`, `arXiv:2502.13630`)**:
   Choosing $\eta = \alpha / 8$ with $0 < \alpha < 4 / (6T)$ forces $3\eta T < 1/4$ uniformly in
   $T$, so the $T$-th gradient-descent iterate starting from
   $\mathbf{x}_0 = (1 - 3\alpha T / 8)\mathbf{b}$ cannot converge to $\mathbf{x}^*$
   (`Papers.arxiv_2502_13630.gdIter_fails_convergence_under_paper_alpha_bound`) nor, after
   normalization, to $\lvert A^{-1}\mathbf{b}\rangle$
   (`Papers.arxiv_2502_13630.gdIter_normalized_fails_linearSolution_under_paper_alpha_bound`).

4. **Appendix C sign recovery from $C\mathbf{x}\mathbf{x}^\dagger$ (`main.tex:589`, `arXiv:2502.13630`)**:
   The overlap identity $\langle \mathbf{0}, \mathbf{b} \vert U_x \vert \mathbf{0}, \mathbf{b}\rangle = C \langle\mathbf{b}, \mathbf{x}\rangle^2$
   (`main.tex:585-588`) is proved in `Papers.arxiv_2502_13630.evalInnerProduct_overlap`.
   However, because $(-\mathbf{x})(-\mathbf{x})^\top = \mathbf{x}\mathbf{x}^\top$, any unitary
   block encoding of $C\mathbf{x}\mathbf{x}^\top$ is identically a block encoding of
   $C(-\mathbf{x})(-\mathbf{x})^\top$, while $\langle\mathbf{b}, -\mathbf{x}\rangle = -\langle\mathbf{b}, \mathbf{x}\rangle$
   has the opposite sign (`Papers.arxiv_2502_13630.sign_unrecoverable_from_density_blockEncoding`).

5. **Appendix D lower bound without $3\eta T \le \langle\mathbf{b}, \mathbf{x}_0\rangle$ (`main.tex:494, 635, 647`, `arXiv:2502.13630`)**:
   Passing from $\langle\mathbf{b}, \mathbf{x}_t\rangle \ge \langle\mathbf{b}, \mathbf{x}_0\rangle - 3\eta T$
   to squared magnitudes requires $3\eta T \le \langle\mathbf{b}, \mathbf{x}_0\rangle$; without
   it, both lines 635 and 647 fail on a valid $1$-sparse instance
   (`Papers.arxiv_2502_13630.appendixD_bound_fails_without_inner_lower_bound`). With this
   hypothesis supplied, the lower bound and its Section 4 specialization (`main.tex:506-507`) are
   proved in `Papers.arxiv_2502_13630.successProb_lower_bound` and
   `Papers.arxiv_2502_13630.successProb_paper_choice_lower_bound`.

6. **Section 4 geometric-series denominator (`main.tex:474`) and asymptotic substitution (`main.tex:509-516`, `arXiv:2502.13630`)**:
   The geometric sum $\sum_{k=0}^{t-1} (9s^2)^k$ evaluates to $((9s^2)^t - 1)/(9s^2 - 1)$
   (`Papers.arxiv_2502_13630.complexityRecurrence_closed_form`), rather than having denominator
   $9 - 1$ when $s > 1$ (`Papers.arxiv_2502_13630.complexityRecurrence_paper_denominator_refuted`).
   Likewise, substituting $T = \lceil \log(1/\delta)\rceil$ into $24^{2T} s^{2T}$ yields at least
   $(1/\delta)^6$ growth even for $s = 1$, exceeding $\mathcal{O}(\delta^{-1}\log^{3.5}(1/\delta))$
   for every constant factor (`Papers.arxiv_2502_13630.section4_asymptotic_substitution_refuted`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2502_13630.lean` | Root export module re-exporting all seven submodules |
| `Papers/arxiv_2502_13630/BlockEncoding.lean` | Section 2 Hermitian embedding, Definition 1 (`def: blockencode`) and corollaries, Equation (`eqn: action`), Lemmas 1–6 |
| `Papers/arxiv_2502_13630/FejerRiesz.lean` | Self-contained proof of real Fejér–Riesz polynomial complementation |
| `Papers/arxiv_2502_13630/QSP.lean` | Self-contained proof of 2×2 QSP and single-ancilla odd-polynomial QSVT |
| `Papers/arxiv_2502_13630/ErfApprox.lean` | Binomial–Chebyshev polynomial approximation of the scaled error function |
| `Papers/arxiv_2502_13630/SingularValueAmplification.lean` | Uniform linear amplification polynomial and Lemma 7 (`lemma: amp_amp`, Gilyén et al. 2019 Theorem 30) |
| `Papers/arxiv_2502_13630/GradientDescent.lean` | Sections 3–4 objective, gradient, Appendix A smoothness/strong convexity, linear convergence, density-operator step, Appendices B–D identities/bounds, Section 4 recurrences |
| `Papers/arxiv_2502_13630/Refutations.lean` | `ValidLinearSystem`, non-vacuity witness, unconditional disproof of Theorem 1, and counterexamples to five technical claims |

## Upstream Declarations Reused

- **CslibFrontier**:
  - `Cslib.Quantum.pureState`, `Cslib.Quantum.partialTraceLeft`, `Cslib.Quantum.IsDensityMatrix`
    (`CslibFrontier.Foundations.Quantum.DensityMatrix`) — used in `BlockEncoding.lean` for Lemma 1.
  - `Cslib.Quantum.ValueState`, `Cslib.Quantum.runValue`, `Cslib.Quantum.measureProb`,
    `Cslib.Quantum.abs_measureProb_sub_le_norm_sub`,
    `Cslib.Quantum.one_sub_two_mul_sqrt_mul_sqrt_le_two_mul_mul_sqrt_value`
    (`CslibFrontier.Computability.QueryComplexity.Quantum.ValueAdversary`,
    `CslibFrontier.Foundations.Quantum.Measurement.Overlap`) — used in `Refutations.lean` to prove
    the $\Omega(\sqrt{n})$ quantum query lower bound refuting Theorem 1.
  - `Matrix.kronecker_mem_unitary` (`CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup`) —
    used in `BlockEncoding.lean`.
- **Mathlib**:
  - `Matrix.toEuclideanCLM`, `Matrix.unitaryGroup`, `Matrix.IsHermitian.eigenvectorBasis`,
    `Matrix.PosDef`, `StrongConvexOn`, `HasGradientAt`, `Polynomial.Chebyshev.T`,
    `InnerProductSpace.rankOne`.
