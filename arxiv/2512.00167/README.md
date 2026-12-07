# Residual-Weighted Decomposition of Positive Operators (`arXiv:2512.00167v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of James Tian, *Residual-Weighted Decomposition of Positive Operators*, `arXiv:2512.00167v1` (`arXiv:2512.00167v1`, submitted 2025-11-28).

## Source & Attribution

- **Title**: *Residual-Weighted Decomposition of Positive Operators*
- **Author(s)**: James Tian
- **Copyright**: Copyright © 2025 James Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.00167 (`arXiv:2512.00167v1`, version `arXiv:2512.00167v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, remark, lemma, proposition, theorem, corollary, and example in `residual-1.tex` (`arXiv:2512.00167v1`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems, or conditional hypotheses. All operator-theoretic, trace-class, Moore–Penrose, frame-theoretic, and reproducing-kernel results are proved over an arbitrary `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`) on complete Hilbert spaces, generalizing the complex Hilbert-space setting of the paper while providing both real-part and `𝕜`-valued inner-product and trace identities. Two infinite-dimensional operator-domain and trace-class refinements (in the converse of Theorem 3.5 when $\mathrm{ran}(R_n)$ is not closed, and in Example 3.12 when $R_0 = I$ on an infinite-dimensional RKHS) are documented with compiling counterexamples and sharp repaired theorems in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper section (`residual-1.tex`) | Lean module | Main formalized results |
| :--- | :--- | :--- |
| Section 2: Definition 2.1, Remark 2.2, Lemma 2.3, and Section 3.0: Iteration `\eqref{eq:3-1}`, Proposition 3.1 | `Papers/arxiv_2512_00167/ResidualUpdate.lean` | Multiplicative congruence update `residualUpdate u R = R^{1/2} (I - \|u⟩⟨u\|) R^{1/2}`, rank-one difference `sub_residualUpdate_eq_rankOne`, range/rank bounds, cone invariance and Loewner bound `residualUpdate_nonneg_and_le`, iterates `residualSeq`, residual vectors `residualVec`, and strong operator limit `residualLimit` (`existsUnique_pos_limit_residualSeq`) |
| Section 3.0: Propositions 3.2–3.3 (`\label{prop:c-2}`–`\label{prop:c-3}`), Theorem 3.4 | `Papers/arxiv_2512_00167/ResidualDynamics.lean` | Telescoping energy and SOT series (`hasSum_norm_inner_residualVec_sq`, `tendsto_sum_rankOne_residualVec_sot`), trace-class scalar energy identity (`operatorTrace_sub_residualLimit_eq_tsum`), canonical dynamic decomposition and square-root uniqueness (`canonical_dynamic_decomposition`), unit-norm sharpness, and `ℓ²(ℕ, ℂ)` diagonal witnesses |
| Section 3.1: Theorem 3.5 (`\label{thm:c-5}`, `\eqref{eq:c-2}`) | `Papers/arxiv_2512_00167/InverseProblem.lean` | Unbounded Moore–Penrose pseudoinverse `moorePenrosePMap` instantiated from `LinearPMap.moorePenrose` and bridged to `ContinuousLinearMap.moorePenrose`, forward and converse inverse-problem characterizations in the unbounded, closed-range, finite-dimensional, and unconditional square-root pseudoinverse regimes |
| Section 3.1: Converse of Theorem 3.5 counterexample | `Papers/arxiv_2512_00167/InverseProblemCounterexample.lean` | Non-closed-range `ℓ²(ℕ, ℂ)` counterexample `exists_converse_thm_c5_notMem_moorePenrose_domain_l2` |
| Section 3.2: Proposition 3.6, Theorem 3.7, Remark 3.11 | `Papers/arxiv_2512_00167/FramesAndKernels.lean` | Analysis and frame operators (`residualAnalysisCLM`, `residualFrameCLM_eq_sub_residualLimit`), three-way complete-exhaustion equivalence (`complete_exhaustion_tfae`), and constructive Parsevalization (`isParsevalFrame_residualVec_of_one`) |
| Section 3.2: Proposition 3.8, Corollary 3.9, Remark 3.10 | `Papers/arxiv_2512_00167/ExhaustionCriteria.lean` | Trace-class sphere-dense and greedy exhaustion (`residualLimit_eq_zero_of_sphere_dense`, `tendsto_residualSeq_norm_zero_of_weak_greedy`, `tendsto_residualSeq_norm_zero_of_frequently_weak_greedy`) and `exists_weak_greedy_traceClass_witness` |
| Section 3.2: Example 3.12 | `Papers/arxiv_2512_00167/RKHSFeatureMaps.lean` | Kernel section continuity and totality (`continuous_kerFun_one_of_continuous_kernel`, `topologicalClosure_span_kerFun_of_denseRange`), iterative RKHS feature maps (`rkhs_feature_decomposition_of_exhaustion`, `rkhs_feature_decomposition_of_weak_greedy_finiteDimensional`), 2D RKHS witness, and infinite-dimensional counterexample (`exists_rkhs_weak_greedy_not_norm_tendsto_and_not_sphere_dense`) |
| Umbrella export | `Papers/arxiv_2512_00167.lean` | Re-exports all seven modules above |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2512_00167'
```

## Formalization Notes

Source version formalized: James Tian, *Residual-Weighted Decomposition of Positive Operators*, `arXiv:2512.00167v1` (`arXiv:2512.00167v1`, submitted 2025-11-28, `residual-1.tex`).

All items below concern infinite-dimensional operator-domain or trace-class hypotheses in `arXiv:2512.00167v1` and are accompanied by compiling counterexamples on complex Hilbert spaces together with sharp repaired statements.

---

### 1. Unbounded Moore–Penrose Domain in the Converse of Theorem 3.5 (`\label{thm:c-5}`, `residual-1.tex` lines 555–582)

- **Compiled source location (`arXiv:2512.00167v1`)**: Section 3.1, Theorem 3.5 (`\label{thm:c-5}`, `residual-1.tex` lines 555–563) and its proof (`residual-1.tex` lines 567–582).
- **Statement discrepancy**: The converse of Theorem 3.5 assumes $R_0 \in B(H)_+$ and a sequence of unit vectors $(u_n)_{n \ge 0} \subset H$ satisfying $u_n \in \mathrm{supp}(R_n)$, sets $R_{n+1} = \Phi_{u_n}(R_n)$ and $E_n = R_n^{1/2} u_n$, and concludes that the Moore–Penrose normalization $\langle E_n, R_n^\dagger E_n \rangle = 1$ (`\eqref{eq:c-2}`) holds for all $n \ge 0$. In the proof (lines 569–578), the restriction $R_n|_{s_n H}$ to the support subspace $s_n H = \overline{\mathrm{ran}(R_n)} = (\ker R_n)^\perp$ is treated as invertible on all of $s_n H$ with $R_n^\dagger x = (R_n|_{s_n H})^{-1} x$ for every $x \in s_n H$. On an infinite-dimensional Hilbert space, when $\mathrm{ran}(R_n)$ is not closed, the maximally defined closed Moore–Penrose pseudoinverse $R_n^\dagger$ is unbounded with dense domain $\mathrm{dom}(R_n^\dagger) = \mathrm{ran}(R_n) \oplus \mathrm{ran}(R_n)^\perp$, and its intersection with $s_n H$ is $\mathrm{ran}(R_n)$, which is strictly smaller than $\mathrm{ran}(R_n^{1/2}) \subset s_n H$. For $E_n = R_n^{1/2} u_n$ with $u_n \in s_n H$, membership $E_n \in \mathrm{dom}(R_n^\dagger)$ holds if and only if $u_n \in \mathrm{ran}(R_n^{1/2})$; when $u_n \in s_n H \setminus \mathrm{ran}(R_n^{1/2})$, $R_n^\dagger E_n$ is not defined as a vector in $H$.
- **Compiling counterexample**: `Papers.arxiv_2512_00167.exists_converse_thm_c5_notMem_moorePenrose_domain_l2` in `Papers/arxiv_2512_00167/InverseProblemCounterexample.lean` constructs an injective (`\ker R_0 = \{0\}`, `\mathrm{supp}(R_0) = H`), trace-class positive diagonal operator $R_0$ on the complex Hilbert space $H = \ell^2(\mathbb{N}, \mathbb{C})$ (with $R_0 e_{2k} = (k+1)^{-2} e_{2k}$ and $R_0 e_{2k+1} = 2^{-(k+1)} e_{2k+1}$) and a sequence of unit vectors $(u_n)_{n \ge 0}$ satisfying $R_n \ne 0$ and $u_n \in \mathrm{supp}(R_n)$ for all $n \ge 0$, while $E_0 = R_0^{1/2} u_0 \notin \mathrm{dom}(R_0^\dagger)$ (and $\mathrm{ran}(R_0)$ is not closed).
- **Repaired statements**: `Papers/arxiv_2512_00167/InverseProblem.lean` proves:
  1. **Closed-range and finite-dimensional regimes**: `inverse_problem_closedRange_forward`, `inverse_problem_closedRange_converse`, and `inverse_problem_finiteDimensional` establish both directions of Theorem 3.5 literally with $\langle E_n, R_n^\dagger E_n \rangle = 1$ whenever each $R_n$ has closed range (in particular whenever $\dim H < \infty$).
  2. **General unbounded Moore–Penrose operator regime**: `inverse_problem_forward_moorePenrosePMap` proves the forward direction for arbitrary $R_n \in B(H)_+$ whenever $E_n \in \mathrm{dom}(R_n^\dagger)$ and $\langle E_n, R_n^\dagger E_n \rangle = 1$; `inverse_problem_converse_moorePenrosePMap` proves $E_n \in \mathrm{dom}(R_n^\dagger) \iff u_n \in \mathrm{ran}(R_n^{1/2})$ and establishes $\langle E_n, R_n^\dagger E_n \rangle = 1$ whenever $E_n \in \mathrm{dom}(R_n^\dagger)$.
  3. **Unconditional infinite-dimensional form normalization**: `inverse_problem_posSqrt_forward` and `inverse_problem_posSqrt_converse` prove both directions unconditionally for arbitrary $R_n \in B(H)_+$ using the square-root pseudoinverse normalization $\|(R_n^{1/2})^\dagger E_n\| = 1$ (matching the quadratic-form step $\|(R_n^\dagger)^{1/2} E_n\|^2 = 1$ on line 598 of `residual-1.tex`), since $\mathrm{dom}((R_n^{1/2})^\dagger) = \mathrm{ran}(R_n^{1/2}) \oplus \ker(R_n)$ always contains $E_n$.

---

### 2. Trace-Class Norm Convergence and Sphere Density in Example 3.12 (`residual-1.tex` lines 827–861)

- **Compiled source location (`arXiv:2512.00167v1`)**: Section 3.2, Example 3.12 (*Iterative Kernel Feature Maps*, `residual-1.tex` lines 840–857).
- **Statement discrepancy**: On a reproducing kernel Hilbert space $H_K$ over a separable metric space $\Omega$ with continuous kernel $K$ and a dense sample sequence $\{x_n\}_{n \ge 0} \subset \Omega$, Example 3.12 remarks parenthetically (lines 841–842) that the normalized kernel sections $u_n = k_{x_n} / \|k_{x_n}\|$ are dense in the unit sphere of $H_K$, initializes the iteration at $R_0 = I \in B(H_K)_+$, and applies Corollary 3.9 under the weak greedy condition $\langle u_n, R_n u_n \rangle \ge c \|R_n\|$ ($c \in (0, 1]$) to conclude that $R_n \to 0$ in operator norm (lines 849–851). However, Corollary 3.9 requires $R_0$ to be trace-class, whereas $I \in B(H_K)$ is trace-class if and only if $H_K$ is finite-dimensional: on any infinite-dimensional Hilbert space initialized at $R_0 = I$, $I - R_n$ has rank at most $n$, so $\|R_n\| = 1$ for every $n \ge 0$ (`opNorm_residualSeq_one_eq_one_of_infiniteDimensional`) and $R_n$ cannot converge to $0$ in operator norm. Moreover, while $\{k_{x_n}\}$ has dense linear span in $H_K$, the normalized sections $\{u_n\}$ themselves need not be dense in the unit sphere of $H_K$.
- **Compiling counterexample**: `Papers.arxiv_2512_00167.exists_rkhs_weak_greedy_not_norm_tendsto_and_not_sphere_dense` in `Papers/arxiv_2512_00167/RKHSFeatureMaps.lean` equips an infinite-dimensional complex Hilbert space $H_K \cong \ell^2(\mathbb{N}, \mathbb{C})$ with its canonical reproducing kernel $K(i, j) = \delta_{i,j}$ over the countable discrete (hence separable) metric space $\Omega = \mathbb{N}$ and dense sample sequence $x_n = n$. Every local assumption of Example 3.12 holds — $K$ is continuous, $\{x_n\}$ is dense in $\Omega$, $\|u_n\| = 1$, and the weak greedy inequality holds with $c = 1$ at every step ($\langle u_n, R_n u_n \rangle = 1 = 1 \cdot \|R_n\|$) — yet $\|R_n\| = 1$ for all $n \ge 0$ ($R_n \not\to 0$ in operator norm) and $\{u_n\}$ is not dense in the unit sphere of $H_K$.
- **Repaired statements**: `Papers/arxiv_2512_00167/RKHSFeatureMaps.lean` proves:
  1. `topologicalClosure_span_kerFun_of_denseRange`: for any continuous kernel $K$ and dense sample sequence $\{x_n\} \subset \Omega$, the kernel sections $\{k_{x_n}\}$ are total in $H_K$.
  2. `rkhs_feature_decomposition_of_exhaustion`: on any RKHS $H_K$ (including infinite-dimensional spaces), whenever $R_0 = I$ satisfies strong operator exhaustion $R_\infty = 0$, the extracted functions $(E_n)_{n \ge 0}$ form a Parseval frame for $H_K$, the feature map $\psi(\omega) = (\overline{E_n(\omega)})_{n \ge 0} \in \ell^2(\mathbb{N})$ satisfies $\langle \psi(x), \psi(y) \rangle_{\ell^2} = K(x, y)$, and the pointwise kernel series $K(x, y) = \sum_{n=0}^\infty E_n(x) \overline{E_n(y)}$ holds for all $x, y \in \Omega$.
  3. `rkhs_feature_decomposition_of_weak_greedy_finiteDimensional`: when $\dim H_K < \infty$, $I \in B(H_K)$ is trace-class, so the weak greedy condition implies operator-norm convergence $R_n \to 0$, $R_\infty = 0$, the Parseval frame property, and the pointwise kernel expansion unconditionally.
