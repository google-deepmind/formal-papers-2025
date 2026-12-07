# Sinusoidal Approximation Theorem for Kolmogorov-Arnold Networks (`arXiv:2508.00247v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results from *Sinusoidal Approximation Theorem for Kolmogorov-Arnold Networks* by Sergei Gleyzer, Hanh Nguyen, Dinesh P. Ramakrishnan, and Eric A. F. Reinhardt (`arXiv:2508.00247v1`).

## Source & Attribution

- **Title**: *Sinusoidal Approximation Theorem for Kolmogorov-Arnold Networks*
- **Author(s)**: Sergei Gleyzer, Hanh Nguyen, Dinesh P. Ramakrishnan, Eric A. F. Reinhardt
- **Copyright**: Copyright © 2025 Sergei Gleyzer, Hanh Nguyen, Dinesh P. Ramakrishnan, Eric A. F. Reinhardt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.00247 (`arXiv:2508.00247v1`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, and theorems in `Papers/arxiv_2508_00247/` live inside `namespace Papers.arxiv_2508_00247` (reusing the Kolmogorov–Arnold superposition operators and theorem in `PaperLib.Analysis.Approximation.KolmogorovSuperposition.{Defs,Superposition}`) and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 — One-Dimensional Sinusoidal Universal Approximation Theorem**:
  Every definition, intermediate lemma, and theorem in Section 2 is proved under standard Lean axioms:
  - Degree-$N$ sinusoidal Taylor polynomial $T_N(\omega, \alpha, x)$ (`sinTaylorPoly`, Eq. (3)).
  - Uniform Taylor remainder bound on $[0, 1]$ for $x \mapsto \sin(\omega x + \alpha)$ (`sin_sub_sinTaylorPoly_abs_le`, `sSup_abs_sin_sub_sinTaylorPoly_le`, Lemma 1).
  - Weighted Taylor remainder bound and uniform-amplitude asymptotic convergence on $[0, 1]$ (`sSup_abs_sum_sin_sub_sinTaylorPoly_le`, `exists_sSup_abs_sum_sin_sub_sinTaylorPoly_lt`, Lemma 2, Eq. (4)), together with counterexamples to the literal unbounded-amplitude quantifier ordering (`not_forall_unbounded_sum_sin_sub_sinTaylorPoly_lt_of_pos`, `not_forall_unbounded_sum_sin_sub_sinTaylorPoly_lt`).
  - Weierstrass approximation via Bernstein polynomials $B_N(f, x)$ on $[0, 1]$ (`bernsteinPoly`, `exists_sSup_abs_sub_bernsteinPoly_lt`, Lemma 3, Eq. (5)).
  - Invertibility of the $(N+1) \times (N+1)$ generalized sine-Vandermonde matrix $M_{l, k} = \omega_k^l \sin(\alpha_k + l\pi/2)$ and exact polynomial representation $p(x) = \sum_{k=0}^N A_k T_N(\omega_k, \alpha_k, x)$ (`sineVandermondeMatrix`, `exists_det_sineVandermondeMatrix_ne_zero`, `exists_eq_sum_sinTaylorPoly`, `exists_polynomial_eq_sum_sinTaylorPoly`, Lemma 4, Eqs. (6)–(7)).
  - One-dimensional Sinusoidal Universal Approximation Theorem on $[0, 1]$ with linearly spaced phases $\frac{k\alpha}{N+1}$ (`exists_sinusoidal_approx_unitInterval`, `exists_sinusoidal_approx_unitInterval_forall`, Theorem 1, Eq. (2)).
- **Section 3 & Section 4 — Two-Layer Sinusoidal Kolmogorov-Arnold Networks**:
  Every mathematical definition, theorem, and reduction in Section 3 is proved under standard Lean axioms:
  - Simultaneous 1D sinusoidal approximation for finite families of continuous functions on arbitrary compact intervals $[a, b] \subset \mathbb{R}$ (`exists_shared_sinusoidal_approx_Icc`).
  - Two-layer nested sinusoidal network (`nestedSineNetwork`, `twoLayerSineKAN_eq_nestedSineNetwork`, Eq. (10)) and two-layer sinusoidal KAN with outer width $2n + 1$ (`twoLayerSineKAN`, `twoLayerSineKAN_eq_kolmogorovEval`, Theorem 2, Eq. (11)).
  - Constructive proof (`exists_twoLayerSineKAN_approx_of_kolmogorovEval`, Eqs. (12)–(13)) for any function $f : (\mathrm{Fin}\ n \to \mathbb{R}) \to \mathbb{R}$ equal on $[0, 1]^n$ to a continuous Kolmogorov-Arnold superposition (`ContinuousMap.kolmogorovEval`, Eq. (1)).
  - Full multivariable Sinusoidal Approximation Theorem for Two-Layer Neural Networks (Theorem 2, Eq. (11)) for arbitrary dimension $n \in \mathbb{N}$ and any continuous function on $I^n = [0, 1]^n$ (`exists_twoLayerSineKAN_approx_linearPhase`, `exists_twoLayerSineKAN_approx`, `exists_twoLayerSineKAN_approx_unitCube`, `exists_nestedSineNetwork_approx`, and `exists_twoLayerSineKAN_approx_dim_one`), proved under standard Lean axioms via Kolmogorov's 1957 Superposition Theorem (`ContinuousMap.exists_kolmogorovEval_eq_on_unitCube` and `ContinuousMap.exists_kolmogorovSuperposition_one`).
  - Counterexamples in every dimension $n \ge 1$ showing that continuity of $f$ on $I^n$ cannot be omitted in Theorem 2 (`not_forall_discontinuous_twoLayerSineKAN_approx_of_pos`, `not_forall_discontinuous_twoLayerSineKAN_approx`, `not_forall_discontinuous_twoLayerSineKAN_approx_forall_eps`).
  - Two-layer SineKAN approximation theorems for the two-dimensional Gaussian-like (Eq. (23)) and Rosenbrock (Eq. (24)) benchmark surfaces from Section 4 (`exists_twoLayerSineKAN_approx_benchmark2DGaussian`, `exists_twoLayerSineKAN_approx_benchmark2DGaussian_paper`, `exists_twoLayerSineKAN_approx_benchmark2DRosenbrock`) and a three-dimensional non-separable witness (`exists_twoLayerSineKAN_approx_expMul3D`). Empirical least-squares training curves and runtime benchmarks in Section 4 (Figures 1–2) are numerical experiments outside the theorem scope.

## Section-to-Module Mapping

| Source section / result (`arXiv:2508.00247v1`) | Lean module | Main declarations |
| :--- | :--- | :--- |
| Section 1 & Section 3, Eq. (1) | `PaperLib.Analysis.Approximation.KolmogorovSuperposition.Defs`, `PaperLib.Analysis.Approximation.KolmogorovSuperposition.Superposition` | `ContinuousMap.kolmogorovInnerSum`, `ContinuousMap.kolmogorovSuperposition`, `ContinuousMap.kolmogorovEval`, `ContinuousMap.exists_kolmogorovSuperposition_one`, `ContinuousMap.exists_kolmogorovEval_eq_on_unitCube` |
| Section 2, Lemma 1 (Eq. (3)), Lemma 2 (Eq. (4)) | `Papers.arxiv_2508_00247.TaylorSine` | `sinTaylorPoly`, `iteratedDeriv_sinAffine`, `sinTaylorPoly_eq_taylorWithinEval`, `sin_sub_sinTaylorPoly_abs_le`, `sSup_abs_sin_sub_sinTaylorPoly_le`, `sSup_abs_sum_sin_sub_sinTaylorPoly_le`, `exists_sSup_abs_sum_sin_sub_sinTaylorPoly_lt`, `not_forall_unbounded_sum_sin_sub_sinTaylorPoly_lt_of_pos`, `not_forall_unbounded_sum_sin_sub_sinTaylorPoly_lt` |
| Section 2, Theorem 1 (Eq. (2)), Lemma 3 (Eq. (5)), Lemma 4 (Eqs. (6)–(7)) | `Papers.arxiv_2508_00247.PolynomialSine` | `bernsteinPoly`, `bernsteinRealPolynomial`, `exists_sSup_abs_sub_bernsteinPoly_lt`, `sineVandermondeMatrix`, `exists_det_sineVandermondeMatrix_ne_zero`, `exists_det_sineVandermondeMatrix_ne_zero_of_zero_first`, `exists_eq_sum_sinTaylorPoly`, `exists_polynomial_eq_sum_sinTaylorPoly`, `exists_shared_freq_sin_approx_poly_family`, `exists_sinusoidal_approx_unitInterval`, `exists_sinusoidal_approx_unitInterval_forall` |
| Section 3, Eq. (10), Theorem 2 (Eqs. (11)–(13)) & Section 4, Eqs. (23)–(24) | `Papers.arxiv_2508_00247.TwoLayerSineKAN` | `exists_shared_sinusoidal_approx_Icc`, `nestedSineNetwork`, `twoLayerSineKAN_eq_nestedSineNetwork`, `twoLayerSineKAN`, `twoLayerSineKAN_eq_kolmogorovEval`, `exists_twoLayerSineKAN_approx_of_kolmogorovEval`, `exists_twoLayerSineKAN_approx_linearPhase`, `exists_twoLayerSineKAN_approx`, `exists_twoLayerSineKAN_approx_unitCube`, `exists_nestedSineNetwork_approx`, `exists_twoLayerSineKAN_approx_dim_one`, `not_forall_discontinuous_twoLayerSineKAN_approx_of_pos`, `not_forall_discontinuous_twoLayerSineKAN_approx_forall_eps`, `benchmark2DGaussian`, `benchmark2DRosenbrock`, `exists_twoLayerSineKAN_approx_benchmark2DGaussian`, `exists_twoLayerSineKAN_approx_benchmark2DGaussian_paper`, `exists_twoLayerSineKAN_approx_benchmark2DRosenbrock`, `exists_twoLayerSineKAN_approx_expMul3D` |

## Formalization Notes

This section records minor statement discrepancies identified while formalizing the compiled source `sinusoidal_approximation.tex` of `arXiv:2508.00247v1` (*Sinusoidal Approximation Theorem for Kolmogorov-Arnold Networks* by Sergei Gleyzer, Hanh Nguyen, Dinesh P. Ramakrishnan, and Eric A. F. Reinhardt).

### 1. Lemma 2 (Eq. (4), `sinusoidal_approximation.tex:192–219`): Uniform Amplitude Bound

- **Compiled source location**: Section 2, Lemma 2 (Eq. (4), lines 192–199) and its proof (lines 201–220) in `arXiv:2508.00247v1`.
- **Discrepancy**: The statement of Lemma 2 writes:
  > "For every $\epsilon > 0$, there exists $N_0 \in \mathbb{N}$ such that for all $N > N_0$,
  > $$\sup_{0 \le x \le 1} \left|\sum_{k=0}^N A_k \sin(\omega_k x + \alpha_k) - \sum_{k=0}^N A_k T_N(\omega_k, \alpha_k, x)\right| < \epsilon$$
  > for all $\omega_k \in [0, 2\pi]$, $\alpha_k, A_k \in \mathbb{R}$, $0 \le k \le N$."

  In line 215 of the proof, the remainder is bounded by
  $$\sum_{k=0}^N \frac{(2\pi)^{N+1} |A_k|}{(N+1)!} \le \frac{(2\pi)^{N+1}}{N!} \max_k |A_k|.$$
  Because $\max_k |A_k|$ depends on the amplitudes $A_k$, the threshold $N_0$ cannot be chosen prior to an unrestricted family $A_k \in \mathbb{R}$: for any fixed $N > N_0$, choosing $\omega_0 = 1 \in [0, 2\pi]$ and $\alpha_0$ so that $\sin(1 + \alpha_0) \ne T_N(1, \alpha_0, 1)$ and scaling $A_0$ makes the supremum arbitrarily large.
- **Formalized counterexamples**: `Papers.arxiv_2508_00247.not_forall_unbounded_sum_sin_sub_sinTaylorPoly_lt_of_pos` and `Papers.arxiv_2508_00247.not_forall_unbounded_sum_sin_sub_sinTaylorPoly_lt` in `Papers/arxiv_2508_00247/TaylorSine.lean`.
- **Repaired statements and proof of Theorem 1**:
  - `Papers.arxiv_2508_00247.sSup_abs_sum_sin_sub_sinTaylorPoly_le` and `Papers.arxiv_2508_00247.sSup_abs_sum_sin_sub_sinTaylorPoly_le_of_abs_le` prove the quantitative estimate from lines 210–215 of the proof.
  - `Papers.arxiv_2508_00247.exists_sSup_abs_sum_sin_sub_sinTaylorPoly_lt` proves the asymptotic bound $< \epsilon$ for all $N > N_0$ under any uniform amplitude bound $|A_k| \le M$ fixed prior to $N_0$.
  - In the proof of Theorem 1 (Eq. (2), `sinusoidal_approximation.tex:280`), the linearly spaced phases $\alpha_k = \frac{k\alpha}{N+1}$ ($0 \le k \le N$) have $\alpha_0 = 0$ at the left boundary of $(0, \pi/2)$ while $\alpha_k \in (0, \pi/2)$ for $1 \le k \le N$, and the amplitudes $A_k$ depend on $N$ via the inverse of the matrix $M$ in Lemma 4. For every $N \ge 1$, `Papers.arxiv_2508_00247.exists_det_sineVandermondeMatrix_ne_zero_of_zero_first` shows that $M$ remains invertible with $\alpha_0 = 0$, and `Papers.arxiv_2508_00247.exists_shared_freq_sin_approx_poly_family` scales the frequencies $\omega_k = h t_k \in [0, 2\pi]$ with $h \in (0, 1]$ so that $|A_k(h)| = O(h^{-N})$ while the degree-$N$ Taylor remainder is $O(h^{N+1})$, making the total remainder $O(h) < \epsilon / 2$ for every $N > N_0$. Thus Theorem 1 (`Papers.arxiv_2508_00247.exists_sinusoidal_approx_unitInterval`) holds as stated in `arXiv:2508.00247v1`.

### 2. Theorem 2 (Eq. (11), `sinusoidal_approximation.tex:301–311`): Continuity of $f : I^n \to \mathbb{R}$

- **Compiled source location**: Section 3, Theorem 2 (Eq. (11), lines 301–311) and the first line of its proof (line 316) in `arXiv:2508.00247v1`.
- **Discrepancy**: Line 302 states "Let $f : I^n \to \mathbb{R}$ be a function", omitting the word *continuous*, whereas the section introduction (line 292: "approximate a continuous function on a compact domain") and the first sentence of the proof (line 316: "By Kolmogorov Theorem, any continuous function $f : I^n \to \mathbb{R}$ can be written as...") assume $f$ is continuous on $I^n$. Because every two-layer sinusoidal network is continuous on $\mathbb{R}^n$ (`Papers.arxiv_2508_00247.continuous_twoLayerSineKAN`), in every dimension $n \ge 1$ a discontinuous function on $I^n$ with jump $1$ cannot be uniformly approximated within $\varepsilon = 1/3$ (in the degenerate singleton case $n = 0$, every function on $I^0$ is continuous).
- **Formalized counterexamples**: `Papers.arxiv_2508_00247.not_forall_discontinuous_twoLayerSineKAN_approx_of_pos`, `Papers.arxiv_2508_00247.not_forall_discontinuous_twoLayerSineKAN_approx`, and `Papers.arxiv_2508_00247.not_forall_discontinuous_twoLayerSineKAN_approx_forall_eps` in `Papers/arxiv_2508_00247/TwoLayerSineKAN.lean`.
- **Repaired statements**: `Papers.arxiv_2508_00247.exists_twoLayerSineKAN_approx`, `Papers.arxiv_2508_00247.exists_twoLayerSineKAN_approx_unitCube`, `Papers.arxiv_2508_00247.exists_twoLayerSineKAN_approx_linearPhase`, and `Papers.arxiv_2508_00247.exists_twoLayerSineKAN_approx_of_kolmogorovEval` in `Papers/arxiv_2508_00247/TwoLayerSineKAN.lean` (proved under standard Lean axioms for all $n \in \mathbb{N}$ via `ContinuousMap.exists_kolmogorovEval_eq_on_unitCube`).
