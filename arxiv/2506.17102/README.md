# On a necessary condition of convergence of spectral expansions corresponding to the Dirac operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander Makin, *"On a necessary condition of convergence of spectral
expansions corresponding to the Dirac operators"* (`arXiv:2506.17102v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Unweighted vs. $(1 + |\lambda|)^{-1}$-weighted $W_1^1[0, \pi]$ bound on asymptotic remainders in equations `(3)` and `(3^*)` (`Makin_arXiv-25.tex`, Section 2, lines 213–219 and 232–238)**:
   - **Compiled source statement**: For arbitrary potentials $P, Q \in L_1(0, \pi)$ and $r > 0$, the asymptotic fundamental solution matrices $Y_\pm(x, \lambda)$ of `(1)` and $Z_\mp(x, \lambda)$ of `(1^*)` in $\Omega_\pm = \{|\lambda| > \lambda_0,\ \pm\mathrm{Im}\,\lambda > -r\}$ are stated to have remainders $b_{\pm,jk}(x, \lambda) = o(1)$ and $\tilde{b}_{\mp,jk}(x, \bar{\lambda}) = o(1)$ uniformly in $x \in [0, \pi]$ as $|\lambda| \to \infty$ satisfying the unweighted Sobolev bound
     $$\|b_{\pm,jk}(\cdot, \lambda)\|_{W_1^1[0, \pi]} < c_0, \qquad \|\tilde{b}_{\mp,jk}(\cdot, \bar{\lambda})\|_{W_1^1[0, \pi]} < c_0$$
     for a constant $c_0$ independent of $\lambda \in \Omega_\pm$.
   - **Note**: For general $P, Q \in L_1(0, \pi)$ not of bounded variation, the off-diagonal remainder derivatives $\partial_x b_{\pm,jk}(x, \lambda)$ contain oscillatory terms of size $O(|\lambda| \cdot o(1))$ (from differentiating $e^{\pm 2 i \lambda x}$ in the Volterra representation), so $\|\partial_x b_{\pm,jk}(\cdot, \lambda)\|_{L_1(0, \pi)}$ need not remain bounded as $|\lambda| \to \infty$ (the correct bound carries the weight $(1 + |\lambda|)^{-1}$ on the derivative term, matching A. M. Savchuk and I. V. Sadovnichaya, *Differential Equations* **60**, Suppl. 2 (2024), Theorem 6.8).
   - **Formal counterexample (`Papers/arxiv_2506_17102/ErrataCounterexample.lean`)**: For the continuous potentials $P(x) = 0$ and $Q(x) = \sum_{k=0}^\infty 2^{-(k+1)} e^{-2 i \cdot 4^{k+1} x} \in L_1(0, \pi)$ (`errataPotP`, `errataPotQ`) evaluated along $\lambda_m = 4^{m+1}$, theorems `errata_unweighted_w11_bound_false`, `errata_unweighted_w11_bound_false_fundMat`, `errata_unweighted_w11_bound_false_omegaMinus`, and `errata_unweighted_w11_adjoint_bound_false` prove that for every $r > 0$, $\lambda_0 \in \mathbb{R}$, and $c_0 \in \mathbb{R}$, **no** fundamental solution matrix $Y_\pm(x, \lambda)$ of `(1)` (or $Z_\mp(x, \lambda)$ of `(1^*)`) with uniformly $o(1)$ remainders on $[0, \pi]$ satisfies $\|b_{\pm,jk}(\cdot, \lambda)\|_{W_1^1[0, \pi]} < c_0$ (or $\|\tilde{b}_{\mp,jk}(\cdot, \bar{\lambda})\|_{W_1^1[0, \pi]} < c_0$) across $\Omega_\pm$.
   - **Adjusted formulation (`Papers/arxiv_2506_17102/FundamentalMatrix.lean`)**: `DiracAsymptoticFundMat.rem_weighted_w11Norm_lt` proves that the canonical Volterra fixed-point fundamental matrices constructed in `exists_diracAsymptoticFundMat_plus`, `exists_diracAsymptoticFundMat_minus`, `exists_adjointDiracAsymptoticFundMat_plus`, and `exists_adjointDiracAsymptoticFundMat_minus` satisfy $b_{\pm,jk}(x, \lambda) = o(1)$ uniformly on $[0, \pi]$ together with the sharp weighted bound
     $$\int_0^\pi |b_{\pm,jk}(x, \lambda)|\,dx + \frac{1}{1 + |\lambda|} \int_0^\pi |\partial_x b_{\pm,jk}(x, \lambda)|\,dx < c_0$$
     for all $\lambda \in \Omega_\pm$. Because the proofs of Lemma 1 and Theorem 1 rely only on the uniform $o(1)$ decay of the remainders and never on the unweighted derivative bound, Lemma 1 and Theorem 1 hold unconditionally as stated.

## Source & Attribution

- **Title**: *On a necessary condition of convergence of spectral expansions corresponding to the Dirac operators*
- **Author(s)**: Alexander Makin
- **Copyright**: Copyright © 2025 Alexander Makin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.17102 (`arXiv:2506.17102v1`); arXiv math.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, constructions, intermediate asymptotic estimates,
results, and proofs in `Makin_arXiv-25.tex` (`arXiv:2506.17102v1`)
under standard Lean axioms:

- **Section 1 & Section 2 setup (`Operator.lean`)**: the Hilbert space
  $\mathbb{H} = L_2(0, \pi) \oplus L_2(0, \pi)$ (`DiracHilbert`), the Sobolev space
  $W_1^1[0, \pi]$ (`MemW11`) with endpoint traces (`traceZero`, `tracePi`), the $2 \times 2$ Dirac
  differential system `(1)` ($B \mathbf{y}' + V \mathbf{y} = \lambda \mathbf{y}$ with
  $P, Q \in L_1(0, \pi)$) and formal adjoint system `(1^*)`
  ($B \mathbf{z}' + V^* \mathbf{z} = \bar{\lambda} \mathbf{z}$), the maximal unbounded operator
  $\mathbb{L}$ (`diracMaximalOp`), its formal adjoint $\mathbb{L}^*$ (`diracFormalAdjointOp`),
  Lagrange's identity (`dirac_lagrange_identity`), and generalized eigenfunctions, associated
  functions, and root functions (`IsEigenfunction`, `IsAssociatedFunction`, `IsRootFunction`).
- **Asymptotic fundamental solution matrices (`FundamentalMatrix.lean`)**: the half-plane
  spectral domains $\Omega_\pm$ (`omegaPlus`, `omegaMinus`), a uniform Riemann–Lebesgue lemma on
  $[0, \pi]$ for $L_1$ potentials (`uniform_riemann_lebesgue_exp_two_mul_I`,
  `uniform_riemann_lebesgue_exp_neg_two_mul_I`), and contraction-mapping construction of the
  asymptotic fundamental solution matrices $Y_\pm(x, \lambda)$ `(2)`–`(3)` and $Z_\mp(x, \lambda)$
  `(2^*)`–`(3^*)` (`exists_diracAsymptoticFundMat_plus`, `exists_diracAsymptoticFundMat_minus`,
  `exists_adjointDiracAsymptoticFundMat_plus`, `exists_adjointDiracAsymptoticFundMat_minus`),
  including the sharp $(1 + |\lambda|)^{-1}$-weighted $W_1^1[0, \pi]$ bound on the remainders
  (`DiracAsymptoticFundMat.rem_weighted_w11Norm_lt`).
- **Biorthogonal systems, rank-one operators, and resonance (`BiorthogonalBasis.lean`)**:
  completeness (`IsCompleteSystem`), minimality (`IsMinimalSystem`), biorthogonality
  (`IsBiorthogonalSystem`), classical ordered Schauder bases (`IsSchauderBasis`, bridged to
  Mathlib's `SchauderBasis ℂ DiracHilbert`), the rank-one operator $\mathbf{y}\mathbf{z}$ `(27)`
  (`rankOneOp`) and its operator-norm lower bounds `(28)`–`(30)`
  (`rankOneOp_norm_ge_component_two`, `rankOneOp_norm_ge_component_one`,
  `rankOneOp_norm_ge_components`, `rankOneOp_norm_ge_mul_div_two_sqrt_two`), Banach–Steinhaus
  resonance divergence (`exists_unbounded_biorthogonal_term_of_frequently_ge`,
  `not_isSchauderBasis_of_biorthogonal_limsup_eq_top`), and an orthonormal trigonometric sharpness
  witness (`fourierBasisVec`).
- **Lemma 1 (`Lemma1.lean`)**: exponential $L_2(0, \pi)$ norm bounds `(4)`–`(5)`, column and
  entry asymptotic estimates `(6)`–`(11)` and `(10^*)`–`(11^*)`, linear-combination lower bounds
  `(12)`–`(19)` and `(18^*)`–`(19^*)`, cross-inner product bounds `(20)`–`(26)`, and **Lemma 1**
  (`lemma1_upper`, `lemma1_uniform`, `lemma1`: if $\langle \mathbf{y}, \mathbf{z} \rangle = 1$
  and $|\mathrm{Im}\,\lambda| \to \infty$, then $\|\mathbf{y}\|_{\mathbb{H}}
  \|\mathbf{z}\|_{\mathbb{H}} \to \infty$), together with a concrete non-vacuity witness
  (`lemma1_nonvacuous_witness`).
- **Theorem 1 and Remark 1 (`BoundaryExample.lean`, `BoundaryCompleteness.lean`, `MainResults.lean`)**:
  **Theorem 1** (`theorem1`, `theorem1_schauderBasis`, and the sharpened `theorem1_generalized`)
  showing that a root function system of $\mathbb{L}$ with biorthogonal adjoint root system,
  finitely many associated functions, and $\overline{\lim}_{n \to \infty} |\mathrm{Im}\,\lambda_n|
  = \infty$ cannot form a Schauder basis of $\mathbb{H}$, together with full spectral analysis
  and completeness of a concrete non-selfadjoint two-point Dirac boundary value problem `(31)`
  ($P = 0$, $Q = -i$, $y_2(0) = 0$, $2\pi y_1(0) - y_2(\pi) = 0$) satisfying all hypotheses of
  Theorem 1 (`exists_concrete_dirac_bvp_theorem1_hypotheses`, `bvpEigenvec_not_isSchauderBasis`).
- **Statement discrepancy (`ErrataCounterexample.lean`, `## Formalization Notes`)**: formal disproof of the
  unweighted $W_1^1[0, \pi]$ bound $\|b_{\pm,jk}(\cdot, \lambda)\|_{W_1^1[0, \pi]} < c_0$ in
  equations `(3)` and `(3^*)` for general $P, Q \in L_1(0, \pi)$, alongside the sharp
  $(1 + |\lambda|)^{-1}$-weighted bound used throughout the paper's proofs.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2506_17102.lean` | Public umbrella importing all paper modules |
| `Papers/arxiv_2506_17102/Operator.lean` | Spaces $\mathbb{H}$ and $W_1^1[0, \pi]$, systems `(1)`/`(1^*)`, $\mathbb{L}$, $\mathbb{L}^*$, Lagrange's identity, root functions |
| `Papers/arxiv_2506_17102/FundamentalMatrix.lean` | Domains $\Omega_\pm$, uniform Riemann–Lebesgue lemma, asymptotic fundamental matrices $Y_\pm$ and $Z_\mp$ |
| `Papers/arxiv_2506_17102/BiorthogonalBasis.lean` | Completeness, minimality, biorthogonality, Schauder bases, rank-one operators `(27)`–`(30)`, Banach–Steinhaus resonance |
| `Papers/arxiv_2506_17102/Lemma1.lean` | Asymptotic estimates `(4)`–`(26)`, Lemma 1 (`lemma1_uniform`, `lemma1`), and non-vacuity witness |
| `Papers/arxiv_2506_17102/BoundaryExample.lean` | Two-point boundary conditions `(31)` and spectral analysis of the concrete BVP ($P = 0$, $Q = -i$) |
| `Papers/arxiv_2506_17102/BoundaryCompleteness.lean` | Completeness in $\mathbb{H}$ and verification of all Theorem 1 hypotheses for the concrete BVP |
| `Papers/arxiv_2506_17102/MainResults.lean` | Theorem 1 (`theorem1`, `theorem1_schauderBasis`, `theorem1_generalized`) and Remark 1 BVP corollary |
| `Papers/arxiv_2506_17102/ErrataCounterexample.lean` | Compiling counterexamples to the unweighted $W_1^1[0, \pi]$ bound in `(3)` and `(3^*)` |
