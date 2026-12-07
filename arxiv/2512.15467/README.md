# Regularity of Compressions and Diagonals of Operator Functions (`arXiv:2512.15467`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vladimir Müller and Yuri Tomilov, *On regularity of compressions and
diagonals of operator functions* (`continuous_parameter22.tex`,
compiled lines 1–2273 up to `\end{document}`), formalized on canonical carriers from `Mathlib`,
`TauCeti`, and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *On regularity of compressions and diagonals of operator functions*
- **Author(s)**: Vladimir Müller, Yuri Tomilov
- **Copyright**: Copyright © 2026 Vladimir Müller, Yuri Tomilov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.15467 (`arXiv:2512.15467v1`); DOI: https://doi.org/10.1112/jlms.70433; Journal of the London Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All mathematical theorems, propositions, lemmas, corollaries, and definitions in the compiled
  text (`continuous_parameter22.tex`, lines 1–2273) are formalized in Lean 4 under **standard Lean
  axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Two compiled statement discrepancies—the missing unit-norm condition in Section 5, Remark 5.1
  (`lines 1491–1501`) and the literal `θ` formula in the unlabeled Section 7
  refinement proposition (`lines 1993–2021`)—are proved false as stated via concrete infinite-
  dimensional counterexamples on `lp (fun _ : ℕ ↦ ℂ) 2` and repaired sharply in
  `AnalyticRigidity.lean` and `SelfAdjointCompression.lean` (see
  [Formalization Notes](#formalization-notes)).
- The Remark at `continuous_parameter22.tex:1503–1511` notes an operator-valued $C^r$-compression
  extension whose proof the authors explicitly defer ("its proof will be given elsewhere") and
  contains no proved statement in this paper; the trailing post-`\end{document}` lines (lines
  2274–2403) are excluded from the compiled document.

## Formalized Results & Module Map

Top-level umbrella: [`Papers/arxiv-2512.15467.lean`](Papers/arxiv_2512_15467/) (`Papers.arxiv_2512_15467`).

### Shared `PaperLib` Foundations Added

- `PaperLib.Analysis.InnerProductSpace.EssentialNumericalRange.Basic`: essential numerical
  range `ContinuousLinearMap.essentialNumericalRange`, Hausdorff stability, compactness, convexity,
  compact-perturbation invariance, finite-codimension characterization, 1-Lipschitz boundary
  distance, and the `quadCycleL2` witness.
- `PaperLib.Analysis.InnerProductSpace.EssentialNumericalRange.Spectral`: Fredholm essential
  spectrum inclusion in $W_e(T)$, self-adjoint identification
  $W_e(T) = [\mathrm{essentialInf}(T), \mathrm{essentialSup}(T)] = \mathrm{conv}(\sigma_e(T))$,
  exact finite-codimension interior realization, infinite-rank scalar compressions, two-scalar-block
  decompositions, and `altSignOp` witnesses.
- `PaperLib.Analysis.InnerProductSpace.OperatorCompression.Dilation`: unitary equivalence bridges
  for compressions (`ContinuousLinearMap.IsUnitarilyEquiv`), subspace/isometry compression
  equivalence, separable Hilbert-space isometric embeddings, finite $\ell^2$-direct sums
  (`piLpDirectSum`), Pokrzywa's convex-combination compression lemma, bilateral shifts of infinite
  multiplicity (`IsBilateralShiftOfInfiniteMultiplicity`, `bilateralShiftInfMult`), continuous
  Sz.-Nagy–Schäffer compression onto bilateral shifts, and continuous two-scalar-block
  self-adjoint compressions.
- `PaperLib.Analysis.InnerProductSpace.OperatorCompression.UnitaryDilation`: diagonal dilations
  of unitary operators into three-fold $\ell^2$-direct sums (`PiLp 2 (Fin 3 → Y)`) with norm at
  most $1 + \varepsilon$, and continuous isometric compression of compact families of strict
  contractions onto a single fixed diagonal operator on
  `PiLp 2 (fun _ : Fin 3 ↦ lp (fun _ : ℤ × ℕ ↦ ℂ) 2)`.
- `PaperLib.Analysis.InnerProductSpace.OperatorCompression.Bourin`: Bourin's compression theorem
  (inside arbitrary closed finite-codimension subspaces and ambient spaces) for operators whose
  essential numerical range contains an open disk $B(c, r)$ (including the open unit disk
  `Metric.ball (0 : ℂ) 1 ⊆ A.essentialNumericalRange`).
- `PaperLib.Analysis.Spectral.WeylVonNeumann`: bounded diagonal operators (`IsDiagonalOperator`)
  and the Weyl–von Neumann decomposition $T = D + K$ ($D$ diagonal, $K$ compact with $\|K\| < \varepsilon$)
  for bounded self-adjoint and unitary operators on separable complex Hilbert spaces.

### Paper Modules (`Papers/arxiv-2512.15467/`)

| Module | Sections / Labels | Key Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Sec. 2–4 (Lemmas 3.1, 3.2, Theorem 3.3, Lemmas 4.1, 4.7) | `closedSpanRange`, `closedSpanOpRange`, `HasLipBoundOn`, `unitIntervalLip`, `codim_a_iff`, `codim_b_unit_vector`, `comp_near_orthogonal`, `bourin_unit_disk`, `compression_ball_subset_essentialNumericalRange`, `pokrzywa_convex_comb` |
| `Modulus.lean` | Sec. 3 (`lines 581–590`) | `IsModulusOfContinuity`, `HasModulusOfContinuity`, `IsEquicontinuousWith`, `equicontinuous_iff_exists_isEquicontinuousWith`, `maxModulus`, `finsetMaxModulus` |
| `SmoothCompression.lean` | Sec. 1 & 5 (Theorem 1.3) | `smooth_scalar_compression`, `smooth_scalar_compression_quadCycleL2_witness` |
| `AnalyticRigidity.lean` | Sec. 5 (Remark 5.1) | `remark_analy_l2_counterexample`, `holomorphic_unit_inner_const`, `holomorphic_unit_inner_const_ball` |
| `SubspacePartition.lean` | Sec. 6 (Lemma 6.1) | `exists_orthogonal_subspaces_essentialNumericalRange_eq`, `exists_orthogonal_subspaces_realEssentialSpectrum_convexHull`, `exists_nat_partition_not_summable`, `mem_closed_of_not_summable_step_decay` |
| `BlaschkeDiagonal.lean` | Sec. 1 (Theorem 1.1) | `blaschke_diagonal`, `blaschke_diagonal_tsum`, `blaschke_operator_pinching`, `blaschke_operator_pinching_tsum` |
| `ApproxCompression.lean` | Sec. 4 (Lemma 4.2) | `l2LipBound`, `l2CompModulus`, `approx_finiteDim_compression_lip_of_modulus`, `approx_finiteDim_compression_lip` |
| `FiniteDimCompression.lean` | Sec. 4 (Proposition 4.3, Theorem 4.4) | `approx_finiteDim_compression_refine`, `t5Modulus`, `finiteDim_continuous_compression_of_modulus`, `finiteDim_continuous_compression` |
| `ContinuousCompression.lean` | Sec. 1 & 4 (Propositions 4.5, 4.6, 4.8, Theorem 1.2, Remark 4.9) | `stationary_diagonal_continuous_compression`, `bilateralShift_continuous_compression`, `unitary_diagonal_dilation`, `continuous_compression`, `continuous_compression_subspace_gap` |
| `DiagonalEngine.lean` | Sec. 6–7 engine | `twoVal`, `approx_unit_diagonal_of_realize`, `exact_unit_diagonal_of_realize`, `continuous_orthonormal_diagonal_of_local` |
| `ContinuousDiagonal.lean` | Sec. 1 & 6 (Proposition 6.2, Theorem 6.3, Theorem 1.4, Corollary 1.5) | `approx_unit_diagonal_perturbation`, `exact_unit_diagonal_perturbation`, `continuous_orthonormal_diagonal`, `continuous_lp_infty_orthonormal_diagonal` |
| `SelfAdjointApprox.lean` | Sec. 7 (Lemma 7.4, Lemma 7.1) | `selfAdjoint_const_continuous_compression`, `selfAdjoint_approx_finiteDim_compression_lip_of_modulus`, `selfAdjoint_approx_finiteDim_compression_lip` |
| `SelfAdjointCompression.lean` | Sec. 7 (`lines 1993–2021`, Proposition 7.2, self-adjoint Theorem 4.4) | `selfAdjoint_refinement_erratum_counterexample`, `selfAdjoint_approx_finiteDim_compression_refine`, `saT5Modulus`, `selfAdjoint_finiteDim_continuous_compression` |
| `SelfAdjointInfinite.lean` | Sec. 7 (Lemma 7.3, Theorem 7.5) | `twoScalarLpOp`, `selfAdjoint_twoScalarBlock_continuous_compression`, `selfAdjoint_continuous_compression`, `selfAdjoint_continuous_compression_altSignOp_witness` |
| `SelfAdjointDiagonal.lean` | Sec. 7 (Theorem 7.6) | `selfAdjoint_approx_unit_diagonal_perturbation`, `selfAdjoint_exact_unit_diagonal_perturbation`, `selfAdjoint_orthonormal_diagonal`, `selfAdjoint_orthonormal_diagonal_altSignOp_witness` |

## Formalization Notes

Source: Vladimir Müller and Yuri Tomilov, *On regularity of compressions and diagonals of operator
functions*, Journal of the London Mathematical Society (2026), DOI
`10.1112/jlms.70433`, `arXiv:2512.15467` (compiled LaTeX source
`continuous_parameter22.tex`, lines 1–2273 up to `\end{document}`).

The formalization identifies two statement discrepancies in the compiled source text, proves
concrete counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
and establishes repaired versions used to carry out all downstream proofs.

### 1. Section 5, Remark 5.1 (`continuous_parameter22.tex:1491-1501`)

- **Compiled statement**: Remark 5.1 states that if $A \in L(H)$ and
  $\langle A u(z), u(z) \rangle = d(z)$ for $z \in \mathbb{D}$ with $u$ and $d$ analytic in
  $\mathbb{D}$, differentiating gives $2\,\mathrm{Re}\,\langle A u'(z), u(z) \rangle = d'(z)$ for
  $z \in \mathbb{D}$, so $d'$ is constant and $d$ is linear.
- **Discrepancy**: As written, the remark omits the unit-norm condition $\|u(z)\| = 1$ from the
  preceding smooth-compression theorem (Theorem 1.3). Because the inner product is
  conjugate-linear in one argument and linear in the other, the map $z \mapsto \langle u(z), w
  \rangle$ (respectively $z \mapsto \langle w, u(z) \rangle$ under physics convention) is
  conjugate-analytic in $z$ for holomorphic $u$, rather than complex-analytic. Hence, without
  $\|u(z)\| = 1$, $\langle u(z), A u(z) \rangle$ need not be constant or affine even when both
  $u$ and $d$ are holomorphic and $d(\mathbb{D}) \subset \mathrm{Int}\,W_e(A)$, and the
  real-part derivative identity $2\,\mathrm{Re}\,\langle u(z), A u'(z) \rangle = d'(z)$ fails.
  When $\|u(z)\| = 1$ is retained, applying the maximum modulus principle to $z \mapsto \langle
  u(z_0), u(z) \rangle$ forces $u$ (and hence $d$) to be constant on any connected open domain,
  confirming the remark's qualitative point that smoothness cannot be replaced by complex
  analyticity for nonconstant targets.
- **Counterexample (`AnalyticRigidity.lean`)**:
  `Papers.arxiv_2512_15467.remark_analy_l2_counterexample` constructs a compact perturbation $A$
  of `ContinuousLinearMap.quadCycleL2` on `lp (fun _ : ℕ ↦ ℂ) 2` (`0 ∈ interior W_e(A)`),
  holomorphic $u(z) = e_0 + \frac{1}{2} z^2 e_1$, and $d(z) = \frac{1}{2} z^2$ such that
  $d(\mathbb{D}) \subset \mathrm{Int}\,W_e(A)$ and $\langle u(z), A u(z) \rangle = d(z)$ for
  all $z \in \mathbb{C}$, yet $2\,\mathrm{Re}\,\langle u(z), A u'(z) \rangle \neq d'(z)$ at
  $z = i/2$ and $d$ is not affine on $\mathbb{D}$.
- **Repair (`AnalyticRigidity.lean`)**:
  `Papers.arxiv_2512_15467.holomorphic_unit_inner_const` and
  `Papers.arxiv_2512_15467.holomorphic_unit_inner_const_ball` prove that adding the unit-norm
  hypothesis `∀ z ∈ Ω, ‖u z‖ = 1` forces both `u` and `d` to be constant on every open
  preconnected subset `Ω ⊆ ℂ` (in particular on `Metric.ball 0 1`).

### 2. Section 7, Unlabeled Refinement Proposition (Proposition 7.2, `continuous_parameter22.tex:1993-2021`)

- **Compiled statement**: For self-adjoint $A \in C([0, 1], L(H))$ and finite-dimensional
  self-adjoint $D \in C([0, 1], L(X))$ with $\sigma(D(t)) \subset [a, b] \subset
  \mathrm{Int}_{\mathbb R}\,\mathrm{conv}\,\sigma_e(A(t))$ ($a < b$), the proposition sets
  $$\theta = \min_{t \in [0, 1]} \min\{\|b - D(t)\|, \|D(t) - a\|\}$$
  and asserts that for all $\varepsilon, l, \varepsilon' > 0$ (without assuming $\varepsilon <
  \theta$), any continuous isometry-valued $\varepsilon$-approximate compression $V$ with $\Lip(V)
  \le l$ can be refined to $\tilde V$ with $\|\tilde V^*(t) A(t) \tilde V(t) - D(t)\| \le
  \varepsilon'$ and $\|\tilde V(t) - V(t)\| \le \sqrt{2\varepsilon / \theta}$.
- **Discrepancy**: The operator norms $\|b - D(t)\|$ and $\|D(t) - a\|$ measure the largest
  distance from $\sigma(D(t))$ to the endpoints $b$ and $a$ rather than a lower margin separating
  $[a, b]$ from the exterior of $\mathrm{Int}_{\mathbb R}\,\mathrm{conv}\,\sigma_e(A(t))$; in
  addition, $\varepsilon < \theta$ is required (matching Proposition 4.3). Even when $\varepsilon < \theta$ holds under the literal formula for $\theta$,
  $\sigma(D(t))$ can meet both $a$ and $b$ while $\sigma_e(A(t))$ ends arbitrarily close to
  $[a, b]$, preventing any continuous refinement within $\sqrt{2\varepsilon / \theta}$.
- **Counterexample (`SelfAdjointCompression.lean`)**:
  `Papers.arxiv_2512_15467.selfAdjoint_refinement_erratum_counterexample` constructs a constant
  self-adjoint diagonal operator $A = \mathrm{diag}(-101, 0, \tfrac{101}{100}, \dots)$ on
  `lp (fun _ : ℕ ↦ ℂ) 2` (so $[-100, 1] \subset \mathrm{Int}_{\mathbb R}\,\mathrm{conv}\,
  \sigma_e(A)$), $D = \mathrm{diag}(-100, 1)$ on `EuclideanSpace ℂ (Fin 2)` ($\theta = 101$),
  $\varepsilon = 1 < \theta$, $\varepsilon' = \tfrac{1}{2}$, and an isometric compression $V_0$
  with $\|A.\mathrm{compression}(V_0) - D\| \le 1$, proving that no continuous family $\tilde V$
  satisfies $\|A.\mathrm{compression}(\tilde V(t)) - D\| \le \tfrac{1}{2}$ and
  $\|\tilde V(t) - V_0\| \le \sqrt{2 / 101}$.
- **Sharp repair (`SelfAdjointCompression.lean`)**:
  `Papers.arxiv_2512_15467.selfAdjoint_approx_finiteDim_compression_refine_of_modulus` and
  `Papers.arxiv_2512_15467.selfAdjoint_approx_finiteDim_compression_refine` assume $a \le b$,
  $0 < \varepsilon < \theta$, and an exterior spectral margin
  $[a - \theta, b + \theta] \subset \mathrm{Int}_{\mathbb R}\,\mathrm{conv}\,\sigma_e(A(t))$,
  which matches the proof strategy of Section 4 (Proposition 4.3) and suffices for all downstream
  Section 7 finite-dimensional compression, infinite-dimensional compression, and diagonalization
  theorems (`selfAdjoint_finiteDim_continuous_compression`, `selfAdjoint_continuous_compression`,
  and `selfAdjoint_orthonormal_diagonal`).
