# Hearing the Sides: Recovering a Planar Rectangle from Eigenvalues (`arXiv:2511.23047v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Eldar Sultanow and Andreas Hatziiliou, *Hearing the Sides: Recovering a Planar Rectangle from Eigenvalues* (`arXiv:2511.23047v2`, 2025-12-19).

## Formalization Notes

See [Formalization Notes](#formalization-notes) for three statement discrepancies in `arXiv:2511.23047v2` (degenerate-eigenvalue behavior of $N(\lambda_k)$, axial harmonics below $2b$ when $b > 2a$, and composite-aspect-ratio harmonic pairs satisfying area compatibility), each accompanied by a compiling counterexample and sharp amended theorems.

Source inspected: Eldar Sultanow and Andreas Hatziiliou, *Hearing the Sides: Recovering a Planar Rectangle from Eigenvalues*, `arXiv:2511.23047v2` (2025-12-19), `main.tex`.

Below we record three mathematical statement discrepancies identified in the compiled TeX text of `arXiv:2511.23047v2`, together with compiling Lean 4 counterexamples on genuine planar rectangles ($a, b > 0$) and the corresponding sharp amended statements.

---

### 1. Counting-Function Evaluation $N(\lambda_k) = k$ at Degenerate Eigenvalues

- **Source location (`arXiv:2511.23047v2`)**: Section 3 (*Recovering the Area*), `main.tex`, line 136:
  > *"Since $N(\lambda)$ is computed directly from the ordered eigenvalues via $N(\lambda_k) = k$, the quantity $ab$ can be recovered by fitting a linear model to the tail of the sequence $\{(\lambda_k, k)\}_{k\gg 1}$."*
- **Note**: For the non-strict counting function $N(\lambda) = \#\{j \ge 1 : \lambda_j \le \lambda\}$ defined in equation `(3)` (`eq:eigenvalue-counting-function`, line 114) on the nondecreasing spectrum $0 < \lambda_1 \le \lambda_2 \le \cdots$ (equation `(2)`, `eq:enumerated-eigenvalues`, line 104), the identity $N(\lambda_k) = k$ fails at any index $k$ whose eigenvalue has multiplicity $> 1$ with $\lambda_k = \lambda_{k+1}$, since $k + 1$ also contributes to $\{j \ge 1 : \lambda_j \le \lambda_k\}$. On the paper's working-example rectangle $\Omega_{1,3} = (0, 1) \times (0, 3)$ (Section 5, line 188), the third and fourth retained eigenvalues after skipping the first five coincide at $\lambda_8(\Omega_{1,3}) = \lambda_9(\Omega_{1,3}) = 5\pi^2 \approx 49.3480$ (arising from modes $(1, 6)$ and $(2, 3)$), giving $N(\lambda_8(\Omega_{1,3})) = 9 \neq 8$.
- **Lean counterexample**: `Papers.arxiv_2511_23047.dirichletCountingLe_rectDomain_one_three_eight_ne_eight` in `Papers/arxiv-2511.23047/AreaRecovery.lean`.
- **Sharp amended statements**:
  1. For all $a, b > 0$ and $k \ge 1$, $k \le N_{\Omega_{a,b}}(\lambda_k)$ (`Papers.arxiv_2511_23047.le_dirichletCountingLe_rectDomain_eigenvalue`), with equality $N_{\Omega_{a,b}}(\lambda_k) = k$ if and only if $\lambda_k < \lambda_{k+1}$ (`Papers.arxiv_2511_23047.dirichletCountingLe_rectDomain_eigenvalue_eq_iff`).
  2. Crucially, asymptotic area recovery from the discrete sequence $\{(\lambda_{k + k_0}, k)\}$ does **not** require $N(\lambda_k) = k$: for all $a, b > 0$ and every unknown offset $k_0 \in \mathbb{N}$, $\lim_{k \to \infty} k / \lambda_{k + k_0}(\Omega_{a,b}) = ab / (4\pi)$ and $4\pi \lim_{k \to \infty} k / \lambda_{k + k_0}(\Omega_{a,b}) = ab$ unconditionally (`Papers.arxiv_2511_23047.tendsto_div_dirichletVariationalEigenvalue_rectDomain_offset`, `Papers.arxiv_2511_23047.recoverAreaFromEigenvalueTail_rectDomain_offset`).

---

### 2. Shortest Periodic-Orbit Ordering vs. Axial Harmonics

- **Source location (`arXiv:2511.23047v2`)**: Section 4 (*Recovering the Side Lengths*), `main.tex`, line 151, and Appendix B (*Periodic-orbit length*), `main.tex`, lines 325–327:
  > *"For a rectangular domain $\Omega_{a,b}=(0,a)\times(0,b)$ the shortest periodic classical trajectories are the bouncing--ball orbits parallel to the two sides, with lengths $2a$ and $2b$."*
  > *"The fundamental orbits $(M_1,M_2) = (1,0)$ and $(0,1)$ therefore have lengths $2a$ and $2b$, respectively, and thus the shortest periodic trajectories in a rectangular billiard are of lengths $2a$ and $2b$."*
- **Note**: Across all nonzero periodic-orbit winding pairs $(M_1, M_2) \in \mathbb{N}^2 \setminus \{(0, 0)\}$ in formula `(10)` ($L_{M_1,M_2} = 2\sqrt{(M_1 a)^2 + (M_2 b)^2}$), whenever $b > 2a$, axial repetitions $(k, 0)$ ($2 \le k < b/a$) of the short-side bouncing-ball orbit have lengths $2ka < 2b$, strictly shorter than the fundamental long-side orbit $(0, 1)$ of length $2b$. In particular, on the working-example rectangle $\Omega_{1,3}$ ($a = 1, b = 3$), the second harmonic $(2, 0)$ has length $L_{2,0}(1, 3) = 4 < 6 = L_{0,1}(1, 3)$.
- **Lean counterexample**: `Papers.arxiv_2511_23047.rectOrbitLength_one_three_two_zero_lt_zero_one` in `Papers/arxiv-2511.23047/PeriodicOrbits.lean`.
- **Sharp amended statements**:
  1. Across all nonzero periodic orbits (`rectOrbitLengthSet a b`), the global minimum length is $2\min(a, b)$ (`Papers.arxiv_2511_23047.isLeast_rectOrbitLengthSet`), and for $0 < a \le b$ the long-side fundamental length $2b$ satisfies $2b \le L_{M_1,M_2}(a, b)$ for all $(M_1, M_2) \notin \{(0, 0), (1, 0)\}$ if and only if $b \le 2a$ (`Papers.arxiv_2511_23047.two_mul_le_other_rectOrbitLength_iff`).
  2. Restricting to **primitive** periodic orbits ($\gcd(M_1, M_2) = 1$, `rectPrimitiveOrbitLengthSet a b`, single-traversal closed trajectories) restores the statement unconditionally for all $a, b > 0$: every coprime pair $(M_1, M_2) \notin \{(1, 0), (0, 1)\}$ satisfies $L_{M_1,M_2}(a, b) \ge 2\sqrt{a^2 + b^2} > \max(2a, 2b)$ (`Papers.arxiv_2511_23047.two_mul_sqrt_add_sq_le_rectOrbitLength_of_coprime`, `Papers.arxiv_2511_23047.max_two_mul_lt_rectOrbitLength_of_coprime`).

---

### 3. Area-Compatibility Uniqueness Across Harmonic Periodic-Orbit Lengths

- **Source location (`arXiv:2511.23047v2`)**: Section 4 (*Recovering the Side Lengths*), `main.tex`, lines 162–166:
  > *"To resolve this ambiguity, we combine the Fourier data with the independently recovered area $ab$: among all peak candidates $\{L_i\}$ we select the pair $(L_1,L_2)$ for which $\frac{L_1}{2}\cdot\frac{L_2}{2}\approx ab$. This geometric compatibility criterion reliably isolates the true lengths $2a$ and $2b$, even when their peaks are not dominant."*
- **Note**: Because candidate periodic-orbit lengths in `main.tex` lines 159–161 explicitly include axial harmonics $2ka$ and $2\ell b$, whenever $0 < a \le b$ has a composite integer aspect ratio $b / a = m_1 m_2$ with integers $2 \le m_1 \le m_2$, the short-side harmonic pair $(L_{m_1,0}, L_{m_2,0}) = (2 m_1 a, 2 m_2 a)$ also satisfies exact area compatibility $\frac{L_1}{2}\cdot\frac{L_2}{2} = m_1 m_2 a^2 = ab$ while recovering $(m_1 a, m_2 a) \neq (a, b)$. On $\Omega_{1,6}$ ($a = 1, b = 6$), $(L_{2,0}, L_{3,0}) = (4, 6)$ belongs to `rectOrbitLengthSet 1 6` and satisfies $\frac{4}{2}\cdot\frac{6}{2} = 6 = 1 \cdot 6$, recovering $(2, 3) \neq (1, 6)$.
- **Lean counterexample**: `Papers.arxiv_2511_23047.exists_spurious_areaCompatibleOrbitPair_one_six` in `Papers/arxiv-2511.23047/PeriodicOrbits.lean`.
- **Sharp amended statements**:
  1. **Complete algebraic classification** (`Papers.arxiv_2511_23047.areaCompatibleOrbitPair_classification`): for $0 < a \le b$, every ordered pair $(L_1, L_2)$ in `rectOrbitLengthSet a b` satisfying $\frac{L_1}{2}\cdot\frac{L_2}{2} = ab$ is either $(2a, 2b)$ or a short-side harmonic pair $(2 m_1 a, 2 m_2 a)$ with $2 \le m_1 \le m_2$ and $b = m_1 m_2 a$.
  2. **Primitive orbits** (`Papers.arxiv_2511_23047.eq_two_mul_of_mem_rectPrimitiveOrbitLengthSet_of_isAreaCompatible`, `Papers.arxiv_2511_23047.recoverSideFromOrbit_eq_of_mem_rectPrimitiveOrbitLengthSet_of_isAreaCompatible`): among primitive periodic orbits (`rectPrimitiveOrbitLengthSet a b`), $(2a, 2b)$ is unconditionally the unique area-compatible pair for all $0 < a \le b$.
  3. **Exact criterion across all orbits** (`Papers.arxiv_2511_23047.unique_areaCompatibleOrbitPair_iff_not_composite_ratio`): across `rectOrbitLengthSet a b`, $(2a, 2b)$ is the unique area-compatible pair if and only if $b / a$ is not a composite product $m_1 m_2$ of integers $\ge 2$ (which holds in particular on $\Omega_{1,3}$).
  4. **Minimal-$L_1$ tie-breaker across all orbits** (`Papers.arxiv_2511_23047.isLeast_fst_areaCompatibleOrbitPair`, `Papers.arxiv_2511_23047.recoverSides_of_offset_eigenvalueTail_and_minOrbit`): selecting the area-compatible pair $(L_1, L_2)$ in `rectOrbitLengthSet a b` with minimal $L_1$ unconditionally isolates $(2a, 2b)$ and recovers $(a, b)$ for every $0 < a \le b$.

## Source & Attribution

- **Title**: *Hearing the Sides: Recovering a Planar Rectangle from Eigenvalues*
- **Authors / Creators**: Eldar Sultanow and Andreas Hatziiliou
- **Source**: https://arxiv.org/abs/2511.23047 (`arXiv:2511.23047v2`, 2025-12-19; `main.tex`)
- **Copyright**: Copyright © 2025 Eldar Sultanow, Andreas Hatziiliou (retained under CC BY 4.0; no separate copyright line is printed in the compiled TeX source).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2511.23047.lean` and `Papers/arxiv-2511.23047/*.lean`) and accompanying documentation (`README.md`) are an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies endorsement by the original authors or licensors.

## Mathematical Scope

All declarations live strictly in `namespace Papers.arxiv_2511_23047` with zero `sorry`s and zero conditional or open-conjecture assumptions.

- **Formalized mathematical content**:
  - **Direct Dirichlet spectral theory on Sobolev spaces** (`RectangleSpectrum.lean`): open planar rectangles $\Omega_{a,b} = (0, a) \times (0, b) \subset \mathbb{R}^2$ on `EuclideanSpace ℝ (Fin 2)` and `W1p0 volume Ω 2`, separation-of-variables sine modes $\sin(m\pi x_0/a)\sin(n\pi x_1/b)$, modal eigenvalues $\lambda_{m,n}(a, b) = (m\pi/a)^2 + (n\pi/b)^2$, complete weak and Courant–Fischer variational spectrum characterizations, smooth-plus-oscillatory decomposition $N(\lambda) = \frac{ab}{4\pi}\lambda + F(\lambda)$ with explicit Pólya and Gauss quarter-ellipse bounds $-\frac{a+b}{\pi}\sqrt{\lambda} \le F(\lambda) \le 0$ and $F(\lambda) = O(\sqrt{\lambda}) = o(\lambda)$, and the three-dimensional rectangular box spectrum on $\Omega_{a,b,c} = (0, a) \times (0, b) \times (0, c) \subset \mathbb{R}^3$.
  - **Semiclassical action & Fourier length spectrum** (`LengthSpectrum.lean`): classical action $S(L, E) = L\sqrt{E}$, conjugate-phase cosine identity, finite-window discrete Fourier power spectrum $S(L)$ and its real cosine/sine quadrature decomposition (matching Listing 3), reflection symmetry, zero-length evaluation, and uniform envelope bound.
  - **Periodic billiard orbits & side-length recovery** (`PeriodicOrbits.lean`): periodic-orbit length formula $L_{M_1,M_2}(a, b) = 2\sqrt{(M_1 a)^2 + (M_2 b)^2}$, shortest-orbit ordering theorems on nonzero and primitive periodic orbits, half-length side recovery $L/2$, and complete algebraic classification of area-compatible orbit pairs.
  - **Weyl asymptotics, offset-agnostic area recovery & inverse uniqueness** (`AreaRecovery.lean`, backed by general $d$-dimensional Courant Dirichlet–Neumann cube bracketing in `PaperLib.Analysis.Spectral.DirichletMaxMin.WeylLaw`): general $d$-dimensional Chavel (`eq:weyl-chavel`), planar, and rectangular Weyl laws, continuous area recovery $ab = 4\pi \lim_{\lambda \to \infty} N(\lambda)/\lambda$, unit-slope normalization uniqueness, offset-agnostic discrete eigenvalue-tail area recovery $ab = 4\pi \lim_{k \to \infty} k / \lambda_{k + k_0}(\Omega_{a,b})$ for every unknown index offset $k_0 \in \mathbb{N}$, exact closed-form evaluations of $\lambda_1(\Omega_{1,3}), \dots, \lambda_9(\Omega_{1,3})$ and offset-$5$ area recovery on the working-example rectangle $\Omega_{1,3}$, end-to-end offset-agnostic side-length recovery, direct inverse spectral uniqueness of planar rectangles from $\{\lambda_k\}_{k \ge 1}$, unconditional joint-hypothesis non-vacuity witnesses on $\Omega_{1,3}$, and 3D rectangular box Weyl volume recovery.
- **Empirical and heuristic passages outside formal theorem scope**:
  - The heuristic semiclassical Berry–Tabor / Poisson-summation motivation in Section 4 and Appendix B that finite-window discrete Fourier peaks of $S(L)$ empirically concentrate near classical periodic-orbit lengths;
  - The numerical floating-point Mathematica simulation over $10\,000$ eigenvalues (`LinearModelFit` regression estimate and Figure 1 peak plot) in Section 5;
  - The qualitative outlook discussion and open research questions on three-dimensional spheres and ellipsoids in Section 6 (lines 254–265).

## Section-to-Module Mapping

| Source section (`main.tex`) | Lean module(s) | Key declarations (in `Papers.arxiv_2511_23047`) |
|:--- |:--- |:--- |
| Section 1: *The Problem* (`eq:rect-spectrum`, `eq:enumerated-eigenvalues`) | [`RectangleSpectrum.lean`](Papers/arxiv_2511_23047/RectangleSpectrum.lean), [`AreaRecovery.lean`](Papers/arxiv_2511_23047/AreaRecovery.lean) | `rectDomain`, `rectModalEigenvalue`, `isDirichletEigenvalue_rectDomain_iff`, `isDirichletEigenvalue_rectDomain_iff_sum_intervalDomain`, `ncard_dirichletVariationalEigenvalue_rectDomain_eq`, `eq_of_dirichletVariationalEigenvalue_rectDomain_eq` |
| Section 2: *The Idea* (`eq:eigenvalue-counting-function`, `eq:decomposition-smooth-osc`) | [`RectangleSpectrum.lean`](Papers/arxiv_2511_23047/RectangleSpectrum.lean) | `rectSineMode`, `dirichletCountingLe_rectDomain_eq_ncard`, `rectSmoothWeyl`, `rectSpectralFluctuation`, `rectSmoothWeyl_add_rectSpectralFluctuation`, `abs_rectSpectralFluctuation_le`, `isLittleO_rectSpectralFluctuation_id` |
| Section 3 & Appendix A: *Recovering the Area* & *Weyl's Law* (`eq:rectangle-weyl`, `eq:area-limit`, `eq:weyl-chavel`) | [`AreaRecovery.lean`](Papers/arxiv_2511_23047/AreaRecovery.lean) | `isEquivalent_dirichletCountingLe_chavel`, `isEquivalent_dirichletCountingLe_planar`, `isEquivalent_dirichletCountingLe_rectDomain`, `tendsto_dirichletCountingLe_rectDomain_div`, `recoverAreaFromCounting_rectDomain`, `tendsto_counting_div_weyl_eq_one_iff`, `recoverAreaFromEigenvalueTail_rectDomain_offset` |
| Section 4 & Appendix B: *Recovering the Side Lengths* & *Periodic-orbit length* (`eq:side_length`, `eq:spectral-density`, `eq:periodic-orbit-length`) | [`LengthSpectrum.lean`](Papers/arxiv_2511_23047/LengthSpectrum.lean), [`PeriodicOrbits.lean`](Papers/arxiv_2511_23047/PeriodicOrbits.lean), [`AreaRecovery.lean`](Papers/arxiv_2511_23047/AreaRecovery.lean) | `semiclassicalOrbitAction`, `rectLengthSpectrum`, `rectOrbitLength`, `max_two_mul_lt_rectOrbitLength_of_coprime`, `IsAreaCompatibleOrbitPair`, `areaCompatibleOrbitPair_classification`, `recoverSides_of_offset_eigenvalueTail_and_primitiveOrbits`, `recoverSides_of_offset_eigenvalueTail_and_minOrbit` |
| Section 5: *Working Example* ($\Omega_{1,3}$, Listings 1–3) | [`LengthSpectrum.lean`](Papers/arxiv_2511_23047/LengthSpectrum.lean), [`AreaRecovery.lean`](Papers/arxiv_2511_23047/AreaRecovery.lean) | `rectLengthSpectrum_eq_cos_sq_add_sin_sq`, `dirichletVariationalEigenvalue_rectDomain_one_three_one` .. `_nine`, `recoverAreaFromEigenvalueTail_rectDomain_one_three_offset_five`, `nonvacuity_recoverSides_primitiveOrbits_one_three`, `nonvacuity_recoverSides_minOrbit_one_three` |
| Section 6: *Outlook and further Research* ($\Omega_{a,b,c}$) | [`RectangleSpectrum.lean`](Papers/arxiv_2511_23047/RectangleSpectrum.lean), [`AreaRecovery.lean`](Papers/arxiv_2511_23047/AreaRecovery.lean) | `box3DDomain`, `box3DModalEigenvalue`, `isDirichletEigenvalue_box3DDomain_iff`, `tendsto_dirichletCountingLe_box3DDomain_div_rpow`, `volume_box3DDomain_eq_six_pi_sq_mul_limUnder_offset` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2511_23047'
```
