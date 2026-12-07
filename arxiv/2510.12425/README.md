# Tensor Completion via Monotone Inclusion: Generalized Low-Rank Priors Meet Deep Denoisers (`arXiv:2510.12425v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statements in `main.tex` (`arXiv:2510.12425v2`, *Tensor Completion via Monotone Inclusion: Generalized Low-Rank Priors Meet Deep Denoisers* by Peng Chen, Deliang Wei, Jiale Yao, and Fang Li) that do not hold as stated without an omitted hypothesis, together with compiling counterexamples in `Papers/arxiv_2510_12425/Counterexamples.lean` and the sharpened proved results in the main modules.

### 1. Monotonicity hypothesis in Lemma 3 (`main.tex`, L347–349)

- **Compiled statement**: Lemma 3 states that for any $\mu$-weakly convex function $f$ (with Definition 8, L327–336, assuming $f : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ is $\mu$-weakly convex with $\mu \ge 0$ as in Definition 3, L245–247, and $\mathrm{Prox}_{\eta f}$ non-decreasing for all $\eta > 0$), the GTCTV prior $\|\cdot\|_{\mathrm{GTCTV}}$ (Definition 9, L339–344, with $\gamma = |\Gamma|$ in Eq. (8)) is $4\mu$-weakly convex on $\mathbb{V}$.
- **Mathematical obstruction**: Spectral convexity of $M \mapsto \sum_j g(\sigma_j(M))$ via von Neumann / Ky Fan weak majorization requires $g(x) := f(x) + \frac{\mu}{2} x^2$ to be both convex **and non-decreasing** on $\mathbb{R}_{\ge 0}$. Non-decreasingness of $\mathrm{Prox}_{\eta f}$ does not imply non-decreasingness of $g$.
- **Counterexample (`counterexample_lem_mu0_gtctv` in `Counterexamples.lean`)**: On $\mathbb{V} = \mathbb{R}^{2 \times 1 \times 1}$ with the identity transform $\mathfrak{L}$ ($l = 1$), $\Gamma = \{1\}$, and $f(x) = \max(1 - x, 0)$ ($\mu = 0$): $f$ is nonnegative and convex on $\mathbb{R}_{\ge 0}$, and for every $\eta > 0$ its exact proximal map $\mathrm{Prox}_{\eta f}(t) = \min(t + \eta, 1)$ for $t \le 1$ and $t$ for $t > 1$ is non-decreasing on $\mathbb{R}_{\ge 0}$. Yet for $\mathcal{A} = (1, 0)^T$, $\nabla_1 \mathcal{A} = (-1, 1)^T$ has singular value $\sqrt{2} > 1$, so $\|\mathcal{A}\|_{\mathrm{GTCTV}} = \|-\mathcal{A}\|_{\mathrm{GTCTV}} = 0$, whereas $\|\frac{1}{2}\mathcal{A} + \frac{1}{2}(-\mathcal{A})\|_{\mathrm{GTCTV}} = \|\mathcal{O}\|_{\mathrm{GTCTV}} = f(0) = 1 > 0$. Thus $\|\cdot\|_{\mathrm{GTCTV}}$ is not $0$-weakly convex.
- **Formalization**: Assuming both `ConvexOn ℝ (Set.Ici 0) (fun x ↦ f x + (μ / 2) * x ^ 2)` and `MonotoneOn (fun x ↦ f x + (μ / 2) * x ^ 2) (Set.Ici 0)` (alongside $\mu \ge 0$ from Definition 3 and the non-zero-denominator guard $\Gamma \neq \emptyset$ for $\frac{1}{\gamma}$ in Definition 9), `isWeaklyConvex_gtctv` (`GTCTV.lean`) proves $4\mu$-weak convexity of $\|\cdot\|_{\mathrm{GTCTV}}$. Both penalties used in the paper — $f(x) = |x|$ ($\mu = 0$) and the SCAD penalty $f_{\varphi, \omega}$ ($\mu = (\omega - 1)^{-1}$) — satisfy this monotonicity condition (`isWeaklyConvex_gtctv_abs`, `isWeaklyConvex_gtctv_scad`).

### 2. Solution-existence hypothesis in Theorem 7 (`main.tex`, L555–561) and Corollary 8 (`main.tex`, L565–571)

- **Compiled statements**:
  - Theorem 7 asserts weak convergence of the DYS iterates $(z_t, x_t^B, x_t^A)$ to a fixed point of $T$ and a solution of Eq. (6) for any maximally monotone $A, B$ and $\beta$-cocoercive $C$ with $\tau \in (0, 4\beta)$, $\lambda_t \in [0, 1]$, $\sum \lambda_t = \infty$, and $\sum \lambda_t^2 < \infty$, without assuming $\mathrm{zer}(A + B + C) \neq \emptyset$.
  - Corollary 8 similarly asserts convergence of Algorithm 2 (`main.tex`, L516–550) to a fixed point of $T$ and a solution of Eq. (10) for any $k$-SPC denoiser $D_\sigma$ ($k \in (0, 1)$) and $\tau \in (0, \frac{2 - 2k}{\alpha})$, without assuming that Eq. (10) admits a solution.
- **Counterexamples (`counterexample_the_convergence` and `counterexample_coro_convergence` in `Counterexamples.lean`)**:
  - *General MIP (Theorem 7)*: On $V = \mathbb{R}$ with $A = B = 0$ (maximally monotone), $C(x) = 1$ ($1$-cocoercive), $\tau = 1 \in (0, 4)$, $\lambda_t = (t + 1)^{-1}$, and $z_0 = 0$, both $\mathrm{zer}(A + B + C)$ and $\mathrm{Fix}(T)$ are empty, and $z_n = -\sum_{t < n} (t + 1)^{-1} \to -\infty$ has no weak limit.
  - *Concrete GTCTV-DPC MIP (Corollary 8)*: On $\mathbb{V} = \mathbb{R}^{1 \times 1 \times 2}$ with the identity transform, $\Gamma = \{3\}$, $f(x) = |x|$ ($\mu = 0$), $\mathcal{Y} = \mathcal{O}$, partial observation mask $\Omega = \{(0, 0, 0)\}$, $\alpha = 1$, $k = 1/2$, $\tau = 1/2 \in (0, 1)$, and the translation denoiser $D_\sigma(\mathcal{X}) = \mathcal{X} - (0, 100)$ (an isometry, hence $1/2$-SPC), any $g_A \in \partial \delta_{\mathcal{Y}, \Omega}(\mathcal{X})$ satisfies $(g_A)_{0,0,1} = 0$ and any $g_B \in \partial \|\cdot\|_{\mathrm{GTCTV}}(\mathcal{X})$ satisfies $(g_B)_{0,0,1} \ge -2$, while $(C\mathcal{X})_{0,0,1} = 100$. Hence $\mathrm{zer}(A + B + C) = \emptyset$ and $\mathrm{Fix}(T) = \emptyset$, so no iterate sequence can converge to a fixed point or MIP solution.
- **Formalization**: Assuming `(zeroSet (opAdd A (opAdd B (ofFun C)))).Nonempty`, `dys_convergence` (`Convergence.lean`) proves weak convergence on arbitrary real Hilbert spaces and `gtctvDPC_convergence` (`MainTheorem.lean`) proves strong convergence of Algorithm 2 on $\mathbb{V}$.

### 3. Conjugate-symmetry hypothesis for real-valuedness in Theorem 1 (t-SVD, `main.tex`, L227–229) and Lemma 6 (`main.tex`, L494–500)

- **Compiled statements**:
  - Section 2.1 (L215–219) assumes only that each transform matrix $\mathbf{U}_{n_i} = l_{n_i} \mathbf{W}_{n_i}$ is a positive scalar multiple of a complex unitary matrix $\mathbf{W}_{n_i}$. Theorem 1 (t-SVD, L227–229) then asserts that every real tensor $\mathcal{A} \in \mathbb{V}$ admits a decomposition $\mathcal{A} = \mathcal{U} *_{\mathfrak{L}} \mathcal{S} *_{\mathfrak{L}} \mathcal{V}^*$ with **real** factors $\mathcal{U}, \mathcal{S}, \mathcal{V}$ obtained by slice-wise SVD in the transform domain and applying $\mathfrak{L}^{-1}$ (L231).
  - Lemma 6 (L494–500) likewise asserts that for any real $\mathcal{T} \in \mathbb{V}$, the transform-domain singular value shrinkage $\mathrm{t\text{-}SVF}_{\eta f}(\mathcal{T}) = \mathcal{U} *_{\mathfrak{L}} \mathcal{S}_{\eta f} *_{\mathfrak{L}} \mathcal{V}^*$ lies in $\mathbb{V}$ and solves the real proximal problem over $\mathbb{V}$.
- **Mathematical obstruction**: For a general complex unitary transform $\mathbf{U}_{n_i}$ without conjugate symmetry across paired transform slices, $\mathfrak{L}^{-1}$ does not map real-diagonal singular-value tensors or slice-wise shrinkages back into $\mathbb{R}^{n_1 \times \cdots \times n_N}$.
- **Counterexamples (`counterexample_real_tSVD_without_conjSymm` and `counterexample_real_tensor_f_shrinkage_without_conjSymm` in `Counterexamples.lean`)**: On $\mathbb{V} = \mathbb{R}^{1 \times 1 \times 2}$ with unitary mode-3 matrix $\mathbf{U}_3 = \frac{1}{\sqrt{5}} \begin{pmatrix} 2 & i \\ i & 2 \end{pmatrix}$ ($l = 1$) and real tensor $\mathcal{T} = (1, 0)$:
  - The transform slices are $(2/\sqrt{5}, i/\sqrt{5})$ with singular values $(2/\sqrt{5}, 1/\sqrt{5})$, whose inverse transform $\mathfrak{L}^{-1}(2/\sqrt{5}, 1/\sqrt{5})$ has $(0,0,0)$-entry $(4 - i)/5 \notin \mathbb{R}$, so no real tensor $\mathcal{S} \in \mathbb{R}^{1 \times 1 \times 2}$ realizes the transform-domain singular values.
  - For $f(x) = |x|$ ($\mu = 0$) and $\eta = (2\sqrt{5})^{-1}$, the unique complex minimizer $\mathcal{G}_* = \mathrm{t\text{-}SVF}_{\eta f}(\mathcal{T})$ has transform slices $(3/(2\sqrt{5}), i/(2\sqrt{5}))$ and $(0,0,1)$-entry with imaginary part $-1/10 \neq 0$, so $\mathrm{t\text{-}SVF}_{\eta f}(\mathcal{T}) \notin \mathbb{R}^{1 \times 1 \times 2}$.
- **Formalization**:
  - Over $\mathbb{C}$, both t-SVD (`exists_tSVD_complex` in `TensorAlgebra.lean`) and tensor $f$-shrinkage optimality (`tensor_f_shrinkage_complex_minimizes` in `MainTheorem.lean`) hold for **every** scaled-unitary transform $\mathfrak{L}$.
  - Over $\mathbb{R}$, both real t-SVD (`exists_tSVD_real` in `TensorAlgebra.lean`) and real tensor $f$-shrinkage optimality (`tensor_f_shrinkage_real_minimizes` in `MainTheorem.lean`) hold for **every** conjugate-symmetric scaled-unitary transform `IsConjSymmetric L`, which strictly includes all real scaled-orthogonal transforms (such as DCT and the identity) and the unnormalized DFT (`isConjSymmetric_realOrthogonalTransform`, `isConjSymmetric_unnormalizedDFTTransform`).

## Source & Attribution

- **Title**: *Tensor Completion via Monotone Inclusion: Generalized Low-Rank Priors Meet Deep Denoisers*
- **Author(s)**: Peng Chen, Deliang Wei, Jiale Yao, Fang Li
- **Copyright**: Copyright © 2025 Peng Chen, Deliang Wei, Jiale Yao, Fang Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.12425 (`arXiv:2510.12425v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **every mathematical definition, construction, lemma, proposition, remark, theorem, and corollary** in `main.tex` (`arXiv:2510.12425v2`). All declarations live inside `namespace Papers.arxiv_2510_12425` and are proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

Three compiled statements in `arXiv:2510.12425v2` omit a necessary mathematical hypothesis (non-decreasingness of $x \mapsto f(x) + \frac{\mu}{2} x^2$ on $\mathbb{R}_{\ge 0}$ in Lemma 3; existence of a solution $\mathrm{zer}(A + B + C) \neq \emptyset$ in Theorem 7 and Corollary 8; and conjugate-symmetry of $\mathfrak{L}$ for real-valuedness in Theorem 1 (t-SVD) and Lemma 6). Each sharpened statement is proved in full, and a compiling counterexample demonstrating necessity of each omitted condition on genuine domain objects is verified in `Counterexamples.lean` and documented in `## Formalization Notes`.

Empirical benchmarks, dataset evaluations (CAVE, YUV, Guangzhou, Seattle, PeMS), pretrained neural network weights, and PyTorch runtime measurements in Section 4 are non-mathematical experimental material outside the theorem formalization scope, while the mathematical properties of the Section 4 relaxation schedule ($\lambda_t = 1$ for $t < 100$, $\lambda_t = 100/t$ for $t \ge 100$), the Abs-TCTV and SCAD penalties, and the data-consistency normal cone formula are formally proved.

## Module Map

| Module | Contents | Paper Correspondence (`main.tex`, `arXiv:2510.12425v2`) |
| --- | --- | --- |
| `Papers.arxiv_2510_12425.Defs` | Order-$N$ ($N \ge 3$) tensor Hilbert spaces, face slices, face-wise product $\Delta$, mode unfolding/folding, circular difference matrix $\mathbf{D}_{n_d}$, mode gradient $\nabla_d$ ($\|\nabla_d \mathcal{A}\|_F^2 \le 4\|\mathcal{A}\|_F^2$), mask projections $\mathcal{P}_\Omega, \mathcal{P}_{\Omega^\perp}$, indicator $\delta_{\mathcal{Y},\Omega}$ | Section 1 (L88–94), Table 1 (L138–210), Section 3 (L314–321) |
| `Papers.arxiv_2510_12425.Operators` | $k$-PC and $k$-SPC operators, hierarchy (FNE $\implies$ NE $\implies$ PC), equivalence of $k$-PC and $\frac{1-k}{2}$-cocoercivity of $\mathrm{Id} - D$, cocoercivity scaling, maximal monotonicity & proximal resolvent of $\partial f$ | Section 2.2 (L238–298), Lemma 2, Lemma 4, Remark 5 |
| `Papers.arxiv_2510_12425.TensorAlgebra` | Scaled-unitary higher-mode transforms $\mathfrak{L}$, Parseval identities, conjugate-symmetric transforms (real orthogonal/DCT and unnormalized DFT instances), $\mathfrak{L}$-based tensor product $*_{\mathfrak{L}}$, conjugate transpose, orthogonality, f-diagonality, complex t-SVD (all $\mathfrak{L}$) and real t-SVD (conjugate-symmetric $\mathfrak{L}$) | Section 2.1 (L212–232), Definition 1 (tensor-tensor product), Theorem 1 (t-SVD) |
| `Papers.arxiv_2510_12425.Convergence` | DYS operator $T$ (Eq. (12)), Algorithm 1 (`main.tex` L424–436), strict pseudo-contractivity of $T$ on $\tau \in (0, 4\beta)$, strong convergence of $C(x_{t+1}^B)$, and weak convergence of $(z_t, x_{t+1}^B, x_{t+1}^A)$ on real Hilbert spaces | Section 3.4 (L414–436), Section 3.5 Theorem 7 (L552–561) |
| `Papers.arxiv_2510_12425.GTCTV` | Spectral convexity via Ky Fan weak majorization, tensor $f$-penalty, GTCTV, $4\mu$-weak convexity (Lemma 3), maximal monotonicity of $\partial(\|\cdot\|_{\mathrm{GTCTV}} + 2\mu\|\cdot\|_F^2)$, Abs-TCTV ($f(x)=|x|$) and SCAD ($f_{\varphi,\omega}$, $\frac{4}{\omega-1}$-weakly convex), slice-wise $k$-SPC extensions (Cases 1 & 2) | Section 3.1 (L324–350), Section 3.2 (L356–376), Section 4.2 (L608–627) |
| `Papers.arxiv_2510_12425.ResolventAndFFT` | Data-consistency normal cone & resolvent $\mathrm{J}_{\tau\partial\delta_{\mathcal{Y},\Omega}}(\mathcal{X}) = \mathcal{P}_\Omega(\mathcal{Y}) + \mathcal{P}_{\Omega^\perp}(\mathcal{X})$, ADMM $\mathcal{M}$-subproblem optimality system & multi-dimensional DFT closed form, complex von Neumann trace inequality, matrix $f$-shrinkage optimality | Section 3.4.1 (L440–446), Section 3.4.2 (L464–486), Section 4.3 (L694–702) |
| `Papers.arxiv_2510_12425.MainTheorem` | Complex & real tensor $f$-shrinkage (Lemma 6), augmented Lagrangian (Eq. (14)), $\mathcal{G}$-update (Eq. (18)), concrete MIP (Eq. (10)), Algorithm 2 (`main.tex` L516–550), strong convergence (Corollary 8), Section 4.2 $\lambda_t$ schedule, Abs-/SCAD-TCTV-DPC specializations, and joint non-vacuity witnesses | Section 3.3 (L392–403), Section 3.4.2–3.4.3 (L457–550), Section 3.5 Corollary 8 (L563–571), Section 4.2 (L606–627) |
| `Papers.arxiv_2510_12425.Counterexamples` | Compiling genuine-carrier counterexamples verifying necessity of the three hypotheses documented in `## Formalization Notes` | `## Formalization Notes` |

## Verification

Build and check all modules from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --root Papers
```
