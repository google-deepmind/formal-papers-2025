# More About Solutions of Quadratic Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Wolf-Dieter Richter, *More about solutions of quadratic equations*
(`arXiv:2506.20429v1`).

## Formalization Notes

This document records mathematical discrepancies between the compiled preprint
`QuadraticEquations.tex` (`arXiv:2506.20429v1`,
*More about solutions of quadratic equations* by Wolf-Dieter Richter) and the
verified Lean 4 statements in `Papers/arxiv_2506_20429/`.

## Source & Attribution

- **Title**: *More about solutions of quadratic equations*
- **Author(s)**: Wolf-Dieter Richter
- **Copyright**: Copyright © 2025 Wolf-Dieter Richter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.20429 (`arXiv:2506.20429v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, theorems, propositions, algebraic structures, and
remarks in `QuadraticEquations.tex` (`arXiv:2506.20429v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- All planar vectors and operations are modeled directly on the genuine Euclidean space
  `EuclideanSpace ℝ (Fin 2)` (aliased as `Papers.arxiv_2506_20429.Vec2`), with canonical basis
  vectors `unitVec = (1, 0)^T` and `imagVec = (0, 1)^T`.
- In Section 4 (generalized circles with respect to positively homogeneous star-shaped
  functionals), two statement discrepancies require explicit side conditions: (1) the real-axis
  quotient identity and real-axis root correspondence require unit normalization and negation
  symmetry along the first basis vector (`Φ unitVec = 1` and `Φ (-unitVec) = 1`), and (2) scalar
  homogeneity of the generalized product requires nonnegative scalars in general or central
  symmetry `∀ w, Φ (-w) = Φ w`. Both are documented with compiling Lean counterexamples (using
  genuine norms and a continuous, subadditive Randers asymmetric norm) and sharp amended theorems
  in `## Formalization Notes`.

## Section-to-Module Mapping

| Preprint Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: Ordinary observations | `Papers/arxiv_2506_20429/CircularVariables.lean` | `realQuadratic`, `realRootPos`, `realRootNeg`, `realQuadratic_pos_of_discrim_neg`, `realQuadratic_ne_zero_of_discrim_neg`, `realQuadratic_eq_zero_iff`, `realQuadratic_pos_outside_roots`, `realQuadratic_neg_between_roots` |
| Section 3: Circular accompanying variables | `Papers/arxiv_2506_20429/CircularVariables.lean` | `circularMul`, `circularSq`, `euclidCircle`, `euclidCircle_eq_sphere`, `circularMul_mem_euclidCircle`, `circularMul_mem_euclidCircle_one`, `circularQuadratic`, `circularRootPos`, `circularRootNeg`, `circularQuadratic_eq_zero_iff_of_discrim_neg`, `circularQuadratic_eq_zero_iff_of_discrim_nonneg`, `circularQuadratic_polar_iff`, `circularQuadratic_mem_euclidCircle` |
| Section 4: Generalized circles (`phs`-functionals) | `Papers/arxiv_2506_20429/GeneralizedCircles.lean` | `PhsFunctional`, `unitDisc`, `genUnitCircle`, `starConvex_unitDisc`, `euclideanPhsFunctional`, `weightedSupPhsFunctional`, `asymmetricEuclidPhsFunctional`, `asymmetricEuclidPhsFunctional_continuous`, `asymmetricEuclidPhsFunctional_add_le`, `genMul`, `exists_not_genMul_add`, `genMul_add_of_nonneg_smul`, `genMul_add_weak_distrib`, `genSq`, `quadRatio`, `genQuadratic`, `genQuadratic_sol_off_realAxis`, `quadRatio_gt_discrim_ratio_of_sol_off_realAxis`, `genQuadratic_sol_on_realAxis`, `polarNorm`, `polarQuadRatio`, `genQuadratic_polar`, `genQuadratic_polar_of_mem_Ico`, `genQuadratic_polar_euclideanPhsFunctional_full`, `exists_nonEuclidean_genQuadratic_off_realAxis_witness` |
| Section 5: Hyperbolically accompanying variable | `Papers/arxiv_2506_20429/HyperbolicAndAlgebra.lean` | `hyperbolicCone`, `hyperbolicMul`, `hyperbolicSq`, `hypHalfCircle`, `hypHalfCircle_subset_hyperbolicCone`, `hyperbolicMul_mem_hypHalfCircle`, `hyperbolicMul_mem_hypHalfCircle_one`, `hyperbolicQuadratic`, `hyperbolicRoot1`..`hyperbolicRoot4`, `hyperbolicQuadratic_ne_zero_of_discrim_neg`, `hyperbolicQuadratic_eq_zero_iff_of_discrim_nonneg`, `hyperbolicQuadratic_roots_mem_hyperbolicCone`, `hyperbolicQuadratic_roots_mem_hyperbolicCone_iff`, `hyperbolicQuadratic_roots_pairwise_ne` |
| Section 6: Comments & vector-space algebras | `Papers/arxiv_2506_20429/HyperbolicAndAlgebra.lean` | `CircularPlane`, `CircularPlane.I`, `circularPlane_imag_sq`, `circularPlaneAlgEquivComplex`, `circularPlane_algebraMap_not_surjective`, `realAlgEquivCircularPlaneRange`, `circularPlane_range_ne_top`, `HyperbolicPlane`, `HyperbolicPlane.J`, `hyperbolicPlane_imag_sq`, `hyperbolicPlane_zero_divisor`, `hyperbolicPlaneAlgEquivQuadratic`, `exists_joint_circular_and_hyperbolic_witnesses` |
| Umbrella export | `Papers/arxiv_2506_20429.lean` | Re-exports `CircularVariables`, `GeneralizedCircles`, `HyperbolicAndAlgebra` |

## 1. Real-Axis Normalization and Negation Symmetry in Generalized Circles (Section 4)

- **Source location**: `QuadraticEquations.tex`
  (`arXiv:2506.20429v1`), Section 4 (*Accompanying variables in generalized circles with respect to
  phs-functionals*), lines 324–393 (standing assumption $Q(z) \ge \frac{p^2}{4q}$, part (b) of the
  first theorem of Section 4, and the real-axis identity for $Q((x, 0)^T)$).
- **Note**:
  In Section 4 of `arXiv:2506.20429v1`, a phs-functional is defined as a positively homogeneous
  functional $\|\cdot\| \colon \mathbb{R}^2 \to [0, \infty)$ whose unit disc
  $B = \{z \in \mathbb{R}^2 : \|z\| \le 1\}$ is star-shaped with respect to the interior origin
  $\mathfrak{o}$, under the section standing assumption $Q(z) \ge \frac{p^2}{4q}$. In the proof of
  part (b) of the first theorem of Section 4, the text states that every phs-functional satisfies
  $$Q\left(\begin{pmatrix} x \\ 0 \end{pmatrix}\right)
    = \frac{\left\|\begin{pmatrix} x \\ 0 \end{pmatrix}\right\|^2}
           {\left\|\begin{pmatrix} x^2 \\ 0 \end{pmatrix}\right\|} = 1,$$
  and deduces that when $\frac{p^2}{4} - q \ge 0$, every solution $z = (x, y)^T$ of $f(z) = \mathfrak{o}$
  with $y = 0$ has $x$ solving $x^2 + p x + q = 0$.

  For a general positively homogeneous functional on $\mathbb{R}^2$, positive homogeneity gives
  $(x, 0)^T = x \cdot \mathbf{1}$ only for $x \ge 0$, whereas for $x < 0$ one has
  $(x, 0)^T = (-x) \cdot (-\mathbf{1})$ with $(-x) > 0$, while $(x^2, 0)^T = x^2 \cdot \mathbf{1}$
  has $x^2 > 0$ for every $x \neq 0$. Consequently, the exact quotient along the real axis is
  $$Q\left(\begin{pmatrix} x \\ 0 \end{pmatrix}\right) =
    \begin{cases}
      \|\mathbf{1}\| & \text{if } x > 0, \\
      \dfrac{\|-\mathbf{1}\|^2}{\|\mathbf{1}\|} & \text{if } x < 0,
    \end{cases}$$
  which equals $1$ for all $x \neq 0$ if and only if both $\|\mathbf{1}\| = 1$ (unit normalization
  along $\mathbf{1}$) and $\|-\mathbf{1}\| = 1$ (negation symmetry along $\mathbf{1}$). Without
  these two conditions, both the identity $Q((x, 0)^T) = 1$ and the real-axis root correspondence
  fail even under every standing assumption of Section 4 ($q \neq 0$, $Q(z) \ge \frac{p^2}{4q}$,
  and $\frac{p^2}{4} - q \ge 0$) and even for genuine norms and continuous positive-definite
  star-shaped functionals on $\mathbb{R}^2$:
  1. **Rescaled Euclidean norm ($\|\mathbf{1}\| = 4$)**: With $\Phi_4(z) = 4\|z\|_2$, $p = 4$,
     $q = 1$, and $z = (-\frac{1}{2}, 0)^T$, one has $q = 1 \neq 0$,
     $Q_{\Phi_4}(z) = 4 \ge \frac{p^2}{4q} = 4$, and $\frac{p^2}{4} - q = 3 \ge 0$, while
     $f_{\Phi_4}(z) = (4(-\frac{1}{2})^2 + 4(-\frac{1}{2}) + 1, 0)^T = \mathfrak{o}$, yet
     $(-\frac{1}{2})^2 + 4(-\frac{1}{2}) + 1 = -\frac{3}{4} \neq 0$.
  2. **Asymmetric unit-normalized Randers norm ($\|\mathbf{1}\| = 1$, $\|-\mathbf{1}\| = 2$)**: With
     $\Phi((x, y)^T) = \frac{3}{2}\sqrt{x^2 + y^2} - \frac{1}{2} x$, the functional is continuous
     (`asymmetricEuclidPhsFunctional_continuous`), subadditive
     (`asymmetricEuclidPhsFunctional_add_le`), positive definite, positively homogeneous,
     star-shaped (in fact convex) about the interior origin, and normalized so that $\mathbf{1}$
     lies on the generalized unit circle ($\Phi(\mathbf{1}) = 1$). Yet at $z = (-\frac{1}{2}, 0)^T$,
     $Q_{\Phi}(z) = 4$, which solves $f_{\Phi}(z) = \mathfrak{o}$ for $(p, q) = (4, 1)$ (boundary
     $Q(z) = 4 = \frac{p^2}{4q}$) and for $(p, q) = (0, -1)$ (strict interior
     $Q(z) = 4 > 0 = \frac{p^2}{4q}$), while $(-\frac{1}{2})^2 + p(-\frac{1}{2}) + q = -\frac{3}{4} \neq 0$
     in both cases.

- **Lean Counterexamples & Sharp Amended Formulation**:
  - `Papers.arxiv_2506_20429.quadRatio_smul_unitVec_pos` and
    `Papers.arxiv_2506_20429.quadRatio_smul_unitVec_neg`: exact real-axis scaling formulas for
    arbitrary `PhsFunctional`.
  - `Papers.arxiv_2506_20429.quadRatio_smul_unitVec_eq_one`: proof that
    `quadRatio Φ (x • unitVec) = 1` for all `x ≠ 0` under `Φ unitVec = 1` and `Φ (-unitVec) = 1`.
  - `Papers.arxiv_2506_20429.counterexample_quadRatio_realAxis_ne_one`,
    `Papers.arxiv_2506_20429.counterexample_genQuadratic_realAxis_unnormalized`, and
    `Papers.arxiv_2506_20429.counterexample_genQuadratic_realAxis_asymmetric`: compiling Lean
    counterexamples on genuine `PhsFunctional` instances on `EuclideanSpace ℝ (Fin 2)` satisfying
    every standing assumption of Section 4.
  - `Papers.arxiv_2506_20429.genQuadratic_sol_on_realAxis`: sharp repaired characterization
    showing that under `Φ unitVec = 1`, `Φ (-unitVec) = 1`, and `p ^ 2 / 4 - q ≥ 0`, every solution
    `z` with `z 1 = 0` satisfies
    `z = (realRootPos p q) • unitVec ∨ z = (realRootNeg p q) • unitVec`.

## 2. Homogeneity of the Generalized Product Under Negative Scalars (Section 4)

- **Source location**: `QuadraticEquations.tex`
  (`arXiv:2506.20429v1`), Section 4, lines 303–305.
- **Note**:
  The preprint states that for every phs-functional,
  $$(\lambda z_1) \circ_{\|\cdot\|} (\mu z_2) = (\lambda \mu) (z_1 \circ_{\|\cdot\|} z_2)$$
  for all $z_1, z_2 \in \mathbb{R}^2$ and all real numbers $\lambda, \mu \in \mathbb{R}$. Because
  positive homogeneity guarantees $\|c z\| = c \|z\|$ only for $c \ge 0$, negative scalars extract
  $\|-\mathbf{1}\|$ instead of $\|\mathbf{1}\|$ when the unit disc is not centrally symmetric. For
  the continuous, subadditive, positive-definite Randers asymmetric norm
  $\Phi((x, y)^T) = \frac{3}{2}\sqrt{x^2 + y^2} - \frac{1}{2} x$ above ($\Phi(\mathbf{1}) = 1$,
  $\Phi(-\mathbf{1}) = 2$), taking $\lambda = \mu = -1$ and $z_1 = z_2 = \mathbf{1}$ yields
  $$((-1) \cdot \mathbf{1}) \circ_{\Phi} ((-1) \cdot \mathbf{1}) = 4 \cdot \mathbf{1}
    \neq \mathbf{1} = ((-1)(-1)) \cdot (\mathbf{1} \circ_{\Phi} \mathbf{1}).$$
- **Lean Counterexample & Sharp Amended Formulations**:
  - `Papers.arxiv_2506_20429.counterexample_genMul_neg_smul`: compiling Lean counterexample on
    `asymmetricEuclidPhsFunctional`.
  - `Papers.arxiv_2506_20429.genMul_smul_nonneg`: unconditional homogeneity for nonnegative scalars
    `0 ≤ a`, `0 ≤ b` and arbitrary `PhsFunctional`.
  - `Papers.arxiv_2506_20429.genMul_smul_of_symmetric`: full homogeneity for arbitrary real
    scalars `a, b : ℝ` under central symmetry `∀ w, Φ (-w) = Φ w`.
