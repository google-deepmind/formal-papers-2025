# On the Weak Uniform Diophantine Exponent of a Real Number (`arxiv-2507.03554`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the weak uniform Diophantine exponent of a real number* (Russian original: *О слабой равномерной диофантовой экспоненте вещественного числа*)
- **Author**: Oleg N. German
- **Copyright**: Copyright (c) 2025 Oleg N. German
- **Source**: <https://arxiv.org/abs/2507.03554> (`arXiv:2507.03554v1`, submitted 2025-07-04, `math.NT`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: In accordance with Section 5 of CC BY 4.0, the source work is provided "as-is" and without warranties of any kind.
- **Adaptation Notice**: This directory (`Papers/arxiv_2507_03554/`) and umbrella module (`Papers/arxiv_2507_03554.lean`) constitute an adapted work consisting of an autonomous AI-generated Lean 4 formalization and English mathematical documentation derived from the Russian-language preprint `arXiv:2507.03554v1` (`weak_exp_real_number.tex`).
- **Non-Endorsement**: Nothing in this formalization implies any endorsement by Oleg N. German or any licensor of the source work.

## Overview

This package formalizes Oleg N. German's paper *On the weak uniform Diophantine exponent of a real number* (`arXiv:2507.03554v1`, originally written in Russian) in Lean 4 using `Mathlib` and `TauCeti`.

For a real number $\theta \in \mathbb{R}$, the classical regular Diophantine exponent $\omega(\theta)$ controls best rational approximations, whereas the strong uniform exponent $\hat\omega(\theta)$ collapses identically to $1$ for every irrational $\theta$ by Dirichlet's theorem and growth of continued-fraction denominators. German introduces a weak uniform Diophantine exponent $\hat{\hat\omega}(\theta)$ requiring, for every sufficiently large $t$, a nonzero integer pair $(x, y) \in \mathbb{Z}^2 \setminus \{(0, 0)\}$ satisfying $|x| \le t$ and $|\theta x - y| \cdot |x + \theta y| \le t^{1 - \gamma}$. Translating the problem into the multiplicative Diophantine geometry of the planar orthogonal lattice

$$\Lambda_\theta = \begin{pmatrix} \theta & -1 \\ 1 & \theta \end{pmatrix} \mathbb{Z}^2 \subset \mathbb{R}^2$$

yields the identity $\hat{\hat\omega}(\theta) = 2\,\hat{\hat\omega}(\Lambda_\theta) + 1$, where $\hat{\hat\omega}(\Lambda)$ is the weak uniform lattice exponent attached to the geometric mean of coordinates $\Pi(\mathbf{z}) = (\prod_{i=1}^d |z_i|)^{1/d}$ and the $\ell^\infty$ norm $\|\mathbf{z}\|$.

Analyzing the interplay between Klein-sail relative minima (realized on $\Lambda_\theta$ by continued-fraction convergent vectors $\mathbf{v}_k = A_\theta (q_k, p_k)^\intercal$) and successive hyperbolic minima gives:
1. **Universal upper bound** (Corollary in Section 5.3, Equation (19)): for every $\theta \in \mathbb{R} \setminus \mathbb{Q}$, $\hat{\hat\omega}(\Lambda_\theta) \le \tfrac{1}{2}$ and $\hat{\hat\omega}(\theta) \le 2$ (via **Lemma 3**, Equation (15)).
2. **Convergent formula** (**Lemma 2** and Corollary in Section 5.2, Equation (14)): when $q_k |q_k \theta - p_k| > 3\,q_{k+1}|q_{k+1}\theta - p_{k+1}|$ eventually for $\theta \in (1, 2) \setminus \mathbb{Q}$, all sufficiently far convergent vectors $\mathbf{v}_k$ are successive hyperbolic minima, giving $\hat{\hat\omega}(\Lambda_\theta)$ directly from $(\mathbf{v}_k)$.
3. **Full spectrum theorems** (**Theorem 2** and **Theorem 1**): as $\theta$ ranges over $\mathbb{R} \setminus \mathbb{Q}$, $\hat{\hat\omega}(\Lambda_\theta)$ attains every value in the closed interval $[0, \tfrac{1}{2}]$ and $\hat{\hat\omega}(\theta)$ attains every value in $[1, 2]$, while rational $\theta \in \mathbb{Q}$ give $\hat{\hat\omega}(\Lambda_\theta) = \hat{\hat\omega}(\theta) = \top$.

All declarations in `Papers.arxiv_2507_03554` compile without `sorry` and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

| File | Description |
| :--- | :--- |
| `Papers/arxiv_2507_03554.lean` | Umbrella module re-exporting all nine leaf modules via `public import`. |
| `Papers/arxiv_2507_03554/Defs.lean` | Definitions 1–7: real exponents $\omega(\theta)$, $\hat\omega(\theta)$, $\hat{\hat\omega}(\theta)$; geometric mean $\Pi$, coordinate parallelepipeds $P(\boldsymbol\lambda)$, lattice exponents $\omega(\Lambda)$, $\hat\omega(\Lambda)$, $\hat{\hat\omega}(\Lambda)$; planar lattices $\Lambda_{\theta,\eta}$ and $\Lambda_\theta$, $90^\circ$ rotation `rot90`; relative minima, hyperbolic minima, successive hyperbolic minima sequences, and convergent lattice vectors $\mathbf{v}_k$. |
| `Papers/arxiv_2507_03554/Counterexamples.lean` | Shared-carrier boundary analysis for **Lemma 1**: counterexample at $\mathbf{z} = (2, 0) \in \mathbb{Z}^2$ where $\Pi(\mathbf{z}) = 0$, sharp condition $\Pi(\mathbf{z}) > 0$, unconditional proof on $\Lambda_\theta$ for irrational $\theta$, and concrete non-vacuity witness. |
| `Papers/arxiv_2507_03554/RealExponents.lean` | Properties of $\omega(\theta)$, $\hat\omega(\theta)$, $\hat{\hat\omega}(\theta)$: rational evaluation ($= \top$), Dirichlet lower bounds $\ge 1$, chain $1 \le \hat\omega(\theta) \le \hat{\hat\omega}(\theta) \le \omega(\theta)$, collapse $\hat\omega(\theta) = 1$ for irrational $\theta$, shift/sign symmetries, bridge to `TauCeti.irrationalityExponent`, continued-fraction limsup formula (Equation (3)), and bounded partial quotients ($\omega(\theta) = 1$). |
| `Papers/arxiv_2507_03554/LatticeExponents.lean` | General full-rank lattice theory in $\mathbb{R}^d$: pointwise `atTop` characterizations (Equation (7)), Minkowski's Convex Body Theorem lower bound $\hat\omega(\Lambda) \ge 0$, chain $0 \le \hat\omega(\Lambda) \le \hat{\hat\omega}(\Lambda) \le \omega(\Lambda)$ ($d \ge 2$), vanishing when $\Pi$ is bounded away from $0$, sign/inversion symmetries of $\Lambda_\theta$, and $\hat{\hat\omega}(\Lambda_\theta) = \omega(\Lambda_\theta) = \top$ for $\theta \in \mathbb{Q}$. |
| `Papers/arxiv_2507_03554/PlanarBridges.lean` | Planar exponent bridges in Sections 4.2–4.3: Equation (4) ($\omega(\Lambda_{\theta,\eta})$), Equations (5)–(6) ($\omega(\Lambda_\theta) = \tfrac{\omega(\theta)-1}{2}$), Remark in Section 4.2 (`rot90` invariance of $\Lambda_\theta$), and Equations (8)–(9) ($\hat{\hat\omega}(\Lambda_\theta) = \tfrac{\hat{\hat\omega}(\theta)-1}{2}$ and $\hat{\hat\omega}(\theta) = 2\,\hat{\hat\omega}(\Lambda_\theta) + 1$). |
| `Papers/arxiv_2507_03554/Minima.lean` | Section 5.1 theory of successive hyperbolic minima: discrete finite-set minimization, existence of infinite successive hyperbolic minima sequences when $\Pi > 0$ on $\Lambda \setminus \{\mathbf{0}\}$ with $\inf \Pi = 0$, Equation (10) ($\hat{\hat\omega}(\Lambda)$ via $(\mathbf{z}_k)$), and the companion formula for $\omega(\Lambda)$ via $(\mathbf{z}_k)$. |
| `Papers/arxiv_2507_03554/KleinUpperBound.lean` | Section 5.2 Klein-sail characterization Equation (12) (`IsKleinVertexThetaLattice` $\leftrightarrow$ `IsRelativeMinimum` on $\Lambda_\theta$ for $\theta > 1$), Section 5.3 **Lemma 3** (Equation (15): $\|\mathbf{z}_{k+1}\| > \tfrac{4}{3}\varphi^{k-2}\Pi(\mathbf{z}_k)^{-2}$ for $k \ge 2$), and the Section 5.3 Corollary (Equation (19): $\hat{\hat\omega}(\Lambda_\theta) \le \tfrac{1}{2}$ and $\hat{\hat\omega}(\theta) \le 2$ for all $\theta \notin \mathbb{Q}$). |
| `Papers/arxiv_2507_03554/RelativeHyperbolic.lean` | Section 5.2 **Lemma 2** (under $q_k |q_k\theta - p_k| > 3\,q_{k+1}|q_{k+1}\theta - p_{k+1}|$, all sufficiently far convergent vectors $\mathbf{v}_k$ are hyperbolic minima; includes Equation (13)) and the Section 5.2 Corollary (Equation (14): convergent formula for $\hat{\hat\omega}(\Lambda_\theta)$). |
| `Papers/arxiv_2507_03554/Spectrum.lean` | Section 6 continued-fraction constructions (`powerGrowthTheta γ` for $a_{k+1} = \lfloor q_k^\gamma \rfloor + 1$ with Equations (20)–(24), golden-ratio endpoint $0$, and `superExpGrowthTheta` for $a_{k+1} = q_k^k + 1$ in Equation (25) at endpoint $\tfrac{1}{2}$), proving **Theorem 2** and **Theorem 1**. |

## Source-to-Lean Correspondence

| Source Item (`weak_exp_real_number.tex`) | Paper Reference | Lean Declarations (`Papers.arxiv_2507_03554`) | Module |
| :--- | :--- | :--- | :--- |
| **Definition 1** (Определение 1) | Section 1, Equation (1) | `regularDiophantineExponent`, `uniformDiophantineExponent` | `Defs.lean` |
| Section 1 properties of $\omega(\theta), \hat\omega(\theta)$ | Section 1 | `regularDiophantineExponent_of_rat`, `uniformDiophantineExponent_of_rat`, `one_le_uniformDiophantineExponent`, `uniformDiophantineExponent_eq_one_of_irrational`, `regularDiophantineExponent_add_one_eq_irrationalityExponent` | `RealExponents.lean` |
| **Definition 2** (Определение 2) | Section 2 | `weakUniformDiophantineExponent` | `Defs.lean` |
| Section 2 properties of $\hat{\hat\omega}(\theta)$ | Section 2 | `weakUniformDiophantineExponent_of_rat`, `uniformDiophantineExponent_le_weakUniform`, `weakUniformDiophantineExponent_le_regular`, `weakUniformDiophantineExponent_neg`, `weakUniformDiophantineExponent_add_intCast` | `RealExponents.lean` |
| **Theorem 1** (Теорема 1) | Section 2 | `spectrum_of_the_weak_for_a_real_number`, `spectrum_of_the_weak_for_a_real_number_irrational`, `weakUniformDiophantineExponent_of_rat` | `Spectrum.lean`, `RealExponents.lean` |
| **Definition 3** (Определение 3) | Section 3, Equation (2) | `regularLatticeExponent`, `geomMeanAbs`, `coordParallelepiped` | `Defs.lean` |
| **Definition 4** (Определение 4) | Section 3 | `strongUniformLatticeExponent` | `Defs.lean` |
| **Definition 5** (Определение 5) | Section 3 | `weakUniformLatticeExponent` | `Defs.lean` |
| Section 3 Minkowski & lattice chain | Section 3, Equation (7) | `zero_le_strongUniformLatticeExponent`, `strongUniformLatticeExponent_le_weakUniform`, `weakUniformLatticeExponent_le_regular`, `regularLatticeExponent_eq_zero_of_geomMeanAbs_bddBelow_pos`, `weakUniformLatticeExponent_eq_pointwise` | `LatticeExponents.lean` |
| Equation (3) (continued fractions & $\omega(\theta)$) | Section 4.1, Equation (3) | `regularDiophantineExponent_eq_one_add_limsup`, `regularDiophantineExponent_eq_one_of_hasBoundedPartialQuotients` | `RealExponents.lean` |
| Equation (4) (planar lattice $\Lambda_{\theta,\eta}$) | Section 4.2, Equation (4) | `pairLattice`, `regularLatticeExponent_pairLattice` | `Defs.lean`, `PlanarBridges.lean` |
| Equations (5)–(6) & Remark (`rot90` on $\Lambda_\theta$) | Section 4.2, Equations (5)–(6) | `thetaLattice`, `rot90`, `rot90_mem_thetaLattice_iff`, `regularLatticeExponent_thetaLattice` | `Defs.lean`, `PlanarBridges.lean` |
| Equations (8)–(9) ($\hat{\hat\omega}(\Lambda_\theta)$ vs $\hat{\hat\omega}(\theta)$) | Section 4.3, Equations (8)–(9) | `weakUniformLatticeExponent_thetaLattice_eq`, `weakUniformLatticeExponent_thetaLattice_neg`, `weakUniformLatticeExponent_thetaLattice_inv`, `weakUniformLatticeExponent_thetaLattice_of_rat` | `PlanarBridges.lean`, `LatticeExponents.lean` |
| **Theorem 2** (Теорема 2) & Remark | Section 4.3 | `spectrum_of_the_weak_for_lattices`, `spectrum_of_the_weak_for_lattices_irrational`, `weakUniformLatticeExponent_thetaLattice_of_rat` | `Spectrum.lean`, `LatticeExponents.lean` |
| **Definition 6** (Определение 6) | Section 5 | `IsRelativeMinimum` | `Defs.lean` |
| **Definition 7** (Определение 7) | Section 5 | `IsHyperbolicMinimum`, `hyperbolicRegion` | `Defs.lean` |
| **Lemma 1** (Лемма 1) | Section 5 | `counterexample_hyperbolic_is_also_relative_coord_zero`, `not_forall_hyperbolic_is_also_relative_literal`, `IsHyperbolicMinimum.isRelativeMinimum_of_geomMeanAbs_pos`, `IsHyperbolicMinimum.isRelativeMinimum_thetaLattice` | `Counterexamples.lean` |
| Equation (10) & companion $\omega(\Lambda)$ formula (successive hyperbolic minima) | Section 5.1, Equation (10) | `IsSuccessiveHyperbolicMinimaSeq`, `exists_isSuccessiveHyperbolicMinimaSeq`, `regularLatticeExponent_eq_sSup_successiveHyperbolicMinima`, `weakUniformLatticeExponent_eq_sSup_successiveHyperbolicMinima` | `Defs.lean`, `Minima.lean` |
| Equations (11)–(12) (Klein sail vertices on $\Lambda_\theta$) | Section 5.2, Equations (11)–(12) | `convergentLatticeVec`, `IsKleinVertexThetaLattice`, `isRelativeMinimum_thetaLattice_iff` | `Defs.lean`, `KleinUpperBound.lean` |
| **Lemma 2** (Лемма 2) & Equation (13) | Section 5.2, Equation (13) | `geomMeanAbs_sq_convergentLatticeVec_decay`, `isHyperbolicMinimum_of_isRelativeMinimum_eventually` | `RelativeHyperbolic.lean` |
| **Corollary** (Следствие, Section 5.2) | Section 5.2, Equation (14) | `weakUniformLatticeExponent_thetaLattice_eq_sSup_convergents` | `RelativeHyperbolic.lean` |
| **Lemma 3** (Лемма 3) | Section 5.3, Equations (15)–(18) | `next_hyperbolic_minimum_gt` | `KleinUpperBound.lean` |
| **Corollary** (Следствие, Section 5.3) | Section 5.3, Equation (19) | `weakUniform_upper_bounds_of_one_lt`, `weakUniform_upper_bounds_of_irrational` | `KleinUpperBound.lean` |
| Section 6 constructions | Section 6, Equations (20)–(25) | `powerGrowthTheta`, `partialQuotient_powerGrowthTheta`, `powerGrowthTheta_den_and_err_bounds`, `weakUniformLatticeExponent_powerGrowthTheta`, `weakUniform_eq_zero_of_hasBoundedPartialQuotients`, `weakUniform_goldenRatio`, `superExpGrowthTheta`, `weakUniform_superExpGrowthTheta` | `Spectrum.lean` |

## Formalization Notes

### Coordinate-Hyperplane Boundary Case in Lemma 1

In Section 5 of `arXiv:2507.03554v1`, **Definition 7** defines a point $\mathbf{z} \in \Lambda$ to be a hyperbolic minimum when there exists no nonzero $\mathbf{w} \in \Lambda$ with $\|\mathbf{w}\| \le \|\mathbf{z}\|$ and $\Pi(\mathbf{w}) < \Pi(\mathbf{z})$, and **Lemma 1** states that every hyperbolic minimum of a full-rank lattice $\Lambda \subset \mathbb{R}^d$ is also a relative minimum (**Definition 6**).

The proof implicitly uses $\Pi(\mathbf{z}) > 0$ (matching the standing assumption in Section 5.1 that $\Lambda \setminus \{\mathbf{0}\}$ avoids coordinate hyperplanes). When $\Pi(\mathbf{z}) = 0$, strict decrease $\Pi(\mathbf{w}) < 0$ is impossible since $\Pi \ge 0$: on the full-rank lattice $\Lambda = \mathbb{Z}^2 \subset \mathbb{R}^2$, the nonzero point $\mathbf{z} = (2, 0)$ satisfies Definition 7 (`isHyperbolicMinimum_coordAxisWitnessVec`) while $\mathbf{w} = (1, 0) \in \mathbb{Z}^2 \setminus \{\mathbf{0}\}$ witnesses that $\mathbf{z}$ is not a relative minimum (`not_isRelativeMinimum_coordAxisWitnessVec`). `Papers/arxiv_2507_03554/Counterexamples.lean` records:
- Public shared-carrier counterexample theorems `Papers.arxiv_2507_03554.counterexample_hyperbolic_is_also_relative_coord_zero` and `Papers.arxiv_2507_03554.not_forall_hyperbolic_is_also_relative_literal`.
- The sharp general **Lemma 1** `Papers.arxiv_2507_03554.IsHyperbolicMinimum.isRelativeMinimum_of_geomMeanAbs_pos` for all $d \ge 1$ and all lattices $\Lambda \subset \mathbb{R}^d$ whenever $\Pi(\mathbf{z}) > 0$.
- The unconditional $\Lambda_\theta$ specialization `Papers.arxiv_2507_03554.IsHyperbolicMinimum.isRelativeMinimum_thetaLattice` for every irrational $\theta \in \mathbb{R}$ (since $\Pi(\mathbf{z}) > 0$ at every nonzero point of $\Lambda_\theta$), together with the joint non-vacuity theorem `Papers.arxiv_2507_03554.witness_hyperbolic_and_relative_minimum_thetaLattice` at $(-1, \sqrt{2}) \in \Lambda_{\sqrt{2}}$. All downstream results in Sections 5–6 hold as stated without extra hypotheses.

### Extended-Real Suprema and Planar Ambient Dimension

All six Diophantine exponents (`regularDiophantineExponent`, `uniformDiophantineExponent`, `weakUniformDiophantineExponent`, `regularLatticeExponent`, `strongUniformLatticeExponent`, `weakUniformLatticeExponent`) take values in `EReal` (`[-\infty, +\infty]`) via `sSup` over the exact exponent sets in Definitions 1–5, without artificial clamping at $0$ or $1$. Lower bounds $\hat\omega(\theta) \ge 1$ (`one_le_uniformDiophantineExponent`) and $\hat\omega(\Lambda) \ge 0$ (`zero_le_strongUniformLatticeExponent`, proved from Minkowski's Convex Body Theorem) are derived as theorems rather than baked into definitions, and rational evaluation yields $\top$ (`+\infty`). In `strongUniformLatticeExponent_le_weakUniform`, the ambient dimension condition $2 \le d$ reflects the asymmetric scaling $\lambda_1 = C_\Lambda t^{-(d-1)\gamma}$, $\lambda_2 = \cdots = \lambda_d = t^\gamma$ in Section 3 (for $d = 1$, $t^{-(d-1)\gamma} = 1$ does not grow with $t$).

### Index Range in the Proof of Lemma 3

In the proof of **Lemma 3** (Section 5.3, Equations (15)–(18)), the sequence of successive hyperbolic minima $(\mathbf{z}_k)_{k \ge 1}$ of $\Lambda_\theta$ ($\theta \in \mathbb{R} \setminus \mathbb{Q}$, $\theta > 1$) is embedded as a subsequence $\mathbf{z}_k = \mathbf{v}_{n(k)}$ of the convergent vectors $(\mathbf{v}_n)_{n \ge 0}$. For $k = 2$, $n(1) \ge 0$ may equal $0$ when $\mathbf{z}_1 = \mathbf{v}_0$, giving $n(2) \ge 1$ (and $n(2) - 1 \ge 0$) rather than $n(2) \ge 2$; because the three-term recurrence $q_{n+1} = a_{n+1} q_n + q_{n-1}$ and the determinant identity $|q_n p_{n-1} - p_n q_{n-1}| = 1$ already hold from $n = 1$ (`Real.convergent`), `next_hyperbolic_minimum_gt` in `KleinUpperBound.lean` proves Lemma 3 as stated for every $k \ge 2$.

### Source Language and Inline Diagrams

The source preprint `arXiv:2507.03554v1` (`weak_exp_real_number.tex`) is written in Russian; all Lean 4 declarations, docstrings, and documentation are written in English with explicit cross-references to the original theorem/equation numbers and Russian headings. The two inline TikZ figures (Figure 1 in Section 5.1 and Figure 2 in Section 5.2) illustrate successive hyperbolic regions $\hat{\mathcal{H}}(\mathbf{z}_k)$ and the covering of $\mathcal{H}(\mathbf{v}_{m+1})$; the corresponding covering and non-skipping arguments are formalized analytically in `Minima.lean` and `RelativeHyperbolic.lean`.
