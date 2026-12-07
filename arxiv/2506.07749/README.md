# Controllability of Induced Bilinear Systems on the Sphere (`arXiv:2506.07749`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Controllability of induced bilinear systems on the sphere* by Marco A.
Colque-Choquecallata, Efrain Cruz-Mullisaca, and Victor H. Patty-Yujra (`arXiv:2506.07749`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
`paper_MColque_ECruz_VPatty_2025.tex` (`arXiv:2506.07749`,
*Controllability of induced bilinear systems on the sphere* by Marco A. Colque-Choquecallata,
Efrain Cruz-Mullisaca, and Victor H. Patty-Yujra) during formalization, together with their
formalized counterexamples and amended statements.

---

### 1. Omitted Nonzero Hypothesis in Skew-Symmetric Normal Form (Lemma 2.4, lines 299–321)

- **Compiled statement (lines 299–305)**:
  > If $A \in gl(3, \mathbb{R})$ is skew-symmetric, there exist $a > 0$ and $P \in gl(3, \mathbb{R})$
  > orthogonal such that
  > $$\mathcal{J}(A) := P^{-1} A P = \begin{pmatrix} 0 & a & 0 \\ -a & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}.$$
- **Note**:
  1. The hypothesis $A \neq 0$ is omitted from the theorem statement (though implicitly assumed at
     line 307 of the proof: *"We suppose that $A = \dots \neq 0$"*). When $A = 0$ (which is
     skew-symmetric), $P^{-1} 0 P = 0 \neq \mathcal{J}(a)$ for every $a > 0$ and $P \in O(3)$.
  2. In line 309 of the proof, when $a_2 = a_3 = 0$, taking $P = \mathrm{Id}$ yields $\mathcal{J}(a_1)$,
     which satisfies $a = a_1 > 0$ only when $a_1 > 0$; when $a_1 < 0$, an orientation-reversing
     orthogonal reflection such as $P = \mathrm{diag}(1, -1, 1)$ is required to obtain $a = -a_1 > 0$.
- **Counterexample & repair (`Papers/arxiv_2506_07749/LARC.lean`)**:
  - `Papers.arxiv_2506_07749.not_exists_orthogonal_conj_canonicalSkew_pos_of_zero` proves that no
    $a > 0$ and $P \in O(3)$ satisfy $P^{-1} 0 P = \mathcal{J}(a)$.
  - `Papers.arxiv_2506_07749.exists_orthogonal_conj_canonicalSkew_of_ne_zero` proves the sharp
    normal form under the added hypothesis $A \neq 0$, covering both $a_1 > 0$ and $a_1 < 0$ when
    $a_2 = a_3 = 0$.

### 2. Exponent Placement in Frequency Parameter $\beta$ (Section 3, line 420)

- **Compiled statement (line 420)**:
  > Writing $\beta := \sqrt{(a + u b_1)^2 + (u b_2^2) + (u b_3)^2}$, the characteristic polynomial of
  > $C = A + u B$ is $p(\lambda) = \lambda[\lambda^2 + \beta^2]$.
- **Note**:
  The middle term inside the square root is printed as $(u b_2^2)$ rather than $(u b_2)^2$. For
  $(a, b_1, b_2, b_3, u) = (1, 0, 1, 0, 2)$, the printed expression evaluates to $\sqrt{3}$, whereas
  the characteristic polynomial $\det(\lambda I - (A + u B)) = \lambda(\lambda^2 + (a + u b_1)^2 +
  (u b_2)^2 + (u b_3)^2)$ (line 423) and every downstream eigenvector, trajectory, and period formula
  require $\beta = \sqrt{(a + u b_1)^2 + (u b_2)^2 + (u b_3)^2} = \sqrt{5}$.
- **Counterexample & repair (`Papers/arxiv_2506_07749/Trajectories.lean`)**:
  - `Papers.arxiv_2506_07749.beta_typo_discrepancy` proves that the printed expression differs
    from $\sqrt{(a + u b_1)^2 + (u b_2)^2 + (u b_3)^2}$ at $(1, 0, 1, 0, 2)$.
  - `Papers.arxiv_2506_07749.beta` uses $(u b_2)^2$ and
    `Papers.arxiv_2506_07749.charpoly_canonicalPair` proves the characteristic polynomial identity.

### 3. Center Coordinate and Radius Formulas in Equatorial Circle Trajectory (Observation 3.2, lines 537–540)

- **Compiled statement (lines 537–540)**:
  > Finally, writing $P_0^{\top} = \left( \frac{a_0 u^2 \alpha}{\beta^2},\;
  > -\frac{a_0 b_2 u \alpha}{b_3 \beta^2},\; \frac{a_0 u \alpha (a + u b_1)}{b_3 \beta^2} \right)$,
  > we have $\|s(t; s_0, u) - P_0\| = \left| \frac{a_0 (a + u b_1)}{b_3 \beta} \right|$, i.e., the
  > trajectory $s(t; s_0, u)$ with initial condition $s_0 = (a_0, b_0, 0)$ is a circle on
  > $\mathbb{S}^2$ with center $P_0$.
- **Note**:
  1. In the second coordinate of $P_0$, the factor $u$ appears instead of $u^2$ (coming from
     $c_1 (-b_2 u) = -\frac{a_0 u \alpha}{b_3 \beta^2} b_2 u = -\frac{a_0 b_2 u^2 \alpha}{b_3 \beta^2}$
     in line 498). At $(a, b_1, b_2, b_3, u) = (1, 0, 1, 1, 2)$, the squared distances from
     $s(0; s_0, 2)$ and $s(\pi/\beta; s_0, 2)$ to the printed $P_0$ are $7/27$ and $13/81$,
     respectively, so $s(t; s_0, u)$ is not equidistant from the printed $P_0$.
  2. Even when $u = 1$ (where $u = u^2$ so the center coordinates agree), substituting
     $a_0 / b_3 = 1 / \sqrt{\alpha}$ into the printed radius gives
     $\left| \frac{a + u b_1}{\sqrt{\alpha}\,\beta} \right|$, missing a factor of $\sqrt{\alpha}$.
     The true radius is $\left| \frac{a + u b_1}{\beta} \right|$: at $(a, b_1, b_2, b_3, u) =
     (1, 0, 1, 1, 1)$ ($\alpha = 2$, $\beta = \sqrt{3}$), the true distance is $1/\sqrt{3}$ whereas
     the printed formula evaluates to $1/\sqrt{6}$.
- **Counterexamples & repair (`Papers/arxiv_2506_07749/Trajectories.lean`)**:
  - `Papers.arxiv_2506_07749.paper_center_not_equidistant` disproves equidistance to the printed
    $P_0$ at $(1, 0, 1, 1, 2)$.
  - `Papers.arxiv_2506_07749.paper_radius_false_of_alpha_ne_one` disproves the printed radius at
    $(1, 0, 1, 1, 1)$.
  - `Papers.arxiv_2506_07749.trajEquatorialCenter` and
    `Papers.arxiv_2506_07749.dist_trajEquatorial_center` establish the exact center and radius
    $\lvert (a + u b_1) / \beta \rvert$ for all $u \neq 0$ and $\alpha \neq 0$.

---

### Formalization Notes

- **Parameterization when $b_3 = 0$ (Observation 3.2 & Theorem 3.1, lines 527–566)**: The paper
  writes $a_0 = b_3 / \sqrt{\alpha}$ and divides by $b_3$ under only $\alpha = b_2^2 + b_3^2 \neq 0$.
  Simplifying $a_0 / b_3 = 1 / \sqrt{\alpha}$ algebraically eliminates $b_3$ from all denominators;
  `trajEquatorial` uses this $b_3$-free parameterization so that all results hold uniformly for
  every $(b_2, b_3) \neq (0, 0)$, including $b_3 = 0$.
- **All sign combinations in Theorem 3.1 (lines 581–759)**: The paper's proof explicitly writes
  three representative sign cases for $(\pi_3(\tilde{s}_0), \pi_3(\tilde{s}_1))$—namely $(0, 0)$,
  $(0, {>0})$, and $({<0}, {>0})$—and states the remaining cases hold analogously.
  `isControllableOnSphere_canonicalSkew` routes every $\tilde{s}_0 \in \mathbb{S}^2$ to an
  equatorial basepoint `Pnorth` and from `Pnorth` to every $\tilde{s}_1 \in \mathbb{S}^2$,
  covering all nine sign pairs uniformly.
- **Signs in Cases 2.2 and 2.3 of Theorem 2.2 (lines 389 and 396)**: When $s_1 = s_2 = 0$ (resp.
  $s_2 = s_3 = 0$) on $\mathbb{S}^2$, $s_3 = \pm 1$ (resp. $s_1 = \pm 1$) rather than only $+1$;
  `finrank_span_canonicalSkew_eq_two` handles both signs via $s_3^2 = 1$ (resp. $s_1^2 = 1$).

## Source & Attribution

- **Title**: *Controllability of induced bilinear systems on the sphere*
- **Author(s)**: Marco A. Colque-Choquecallata, Efrain Cruz-Mullisaca, Victor H. Patty-Yujra
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2506.07749 (`arXiv:2506.07749v1`); arXiv math.OC (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, proposition, observation, theorem, and worked example across Sections 1–3 of
`paper_MColque_ECruz_VPatty_2025.tex` (`arXiv:2506.07749`) is
formalized under standard Lean axioms.

For a bilinear control system $\dot{x} = A x + u B x$ on $\mathbb{R}^3 \setminus \{0\}$ with
$A, B \in \mathfrak{gl}(3, \mathbb{R})$, radial projection $s(t) = x(t)/\lVert x(t) \rVert \in
\mathbb{S}^2$ yields the induced spherical system $\dot{s} = h_A(s) + u h_B(s)$, where
$h_A(s) = A s - \langle A s, s \rangle s$. When $A$ and $B$ are skew-symmetric, $h_A(s) = A s$ and
$h_B(s) = B s$, and the formalization establishes both the Lie algebra rank condition (LARC) and
global positive-time piecewise-constant controllability on $\mathbb{S}^2$ if and only if
$[A, B] \neq 0$, via explicit circular trajectories.

## Module Map

- [`Papers/arxiv_2506_07749.lean`](Papers/arxiv_2506_07749/): Top-level module re-exporting all four
  formalization files.
- [`Papers/arxiv_2506_07749/InducedVectorField.lean`](Papers/arxiv_2506_07749/InducedVectorField.lean):
  - Induced vector field `inducedField` ($h_A(s) = A s - \langle A s, s \rangle s$) on
    `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, skew-symmetric simplification
    (`inducedField_of_skewSymmetric`), and radial projection of bilinear ODE trajectories
    (`hasDerivAt_radialProj_of_bilinear`, Section 1 `\label{sbi}`).
  - Zeros of $h_A$ on $\mathbb{S}^2$ as unit eigenvectors (`inducedField_eq_zero_iff_eigenvector`,
    Lemma 2.1 `\label{ceros}`).
  - Lie bracket compatibility `inducedField_lieBracket` and `inducedFieldLieHom_lie`
    (Lemma 2.2 `\label{clie}`) and the Lie algebra homomorphism
    `inducedFieldLieHom : Matrix (Fin 3) (Fin 3) ℝ →ₗ⁅ℝ⁆ SphereVF`
    (Proposition 2.1 `\label{liealgebra}`).
  - Linear independence equivalence between $\{x, A x, B x\}$ and $\{h_A(s), h_B(s)\}$
    (`linearIndependent_inducedField_iff`, Proposition 2.2 `\label{lineald}`) and eigenvector
    degeneracy (`not_linearIndependent_inducedField_of_eigenvector`,
    `inducedField_eq_zero_or_of_eigenvector`, Observation 2.1 `\label{ldepen1}`).
- [`Papers/arxiv_2506_07749/LARC.lean`](Papers/arxiv_2506_07749/LARC.lean):
  - Generated Lie subalgebra `larcSubalgebra`, evaluation fiber `larcSubspace`, and `SatisfiesLARC`
    (Section 2, Eq. (156)), generated by iterated Lie brackets (`larcSubspace_eq_span_lieSpan`,
    Lemma 2.3 `\label{ld0}`).
  - Rank-2 sufficient criterion (`satisfiesLARC_of_rank_larcMatrix_eq_two`) and failure when
    $[A, B] = 0$ (`not_satisfiesLARC_of_lie_eq_zero`, Theorem 2.1 `\label{thlarc}`), together with
    Examples 2.1 and 2.2 (`satisfiesLARC_exampleOne`, `not_satisfiesLARC_exampleTwo`).
  - Orthogonal normal form for nonzero skew-symmetric $3 \times 3$ matrices
    (`exists_orthogonal_conj_canonicalSkew_of_ne_zero`, Lemma 2.4 `\label{jordanA}`), counterexample
    for $A = 0$ (`not_exists_orthogonal_conj_canonicalSkew_pos_of_zero`), orthogonal invariance of
    LARC (`satisfiesLARC_conj_orthogonal_iff`, Observation 2.2 `\label{obcasosimetrico}`), and the
    complete skew-symmetric LARC characterization
    (`satisfiesLARC_canonicalSkew_of_lie_ne_zero`, `satisfiesLARC_iff_lie_ne_zero_of_skewSymmetric`,
    Theorem 2.2 `\label{thlarcant}`).
- [`Papers/arxiv_2506_07749/Trajectories.lean`](Papers/arxiv_2506_07749/Trajectories.lean):
  - Spectral parameters `alpha` and `beta`, characteristic polynomial `charpoly_canonicalPair`,
    real and complex eigenvectors (`eigenvecZero0`, `eigenvecZeroI`, `eigenvecNonzero0`,
    `eigenvecNonzeroI`), and ODE norm invariance / uniqueness (`eq_of_hasDerivAt_skewSymmetric`).
  - Horizontal-latitude circular trajectories for $u = 0$ (`trajZeroGeneral`,
    `hasDerivAt_trajZeroGeneral`, `trajZero`, `dist_trajZero_center`, `exists_pos_trajZero_eq`,
    Observation 3.1 `\label{solucion}`).
  - General and $b_3$-free equatorial circular trajectories for $u \neq 0$ (`trajNonzeroGeneral`,
    `trajEquatorial`, `dist_trajEquatorial_center`, Observation 3.2 `\label{solucion2}`),
    pole-reaching controls at $T = \pi / \beta$ (`trajEquatorial_pi_div_beta_case1`,
    `trajEquatorial_pi_div_beta_case2`, `exists_pole_reaching_traj`), and disproofs of the printed
    formula discrepancies (`beta_typo_discrepancy`, `paper_center_not_equidistant`,
    `paper_radius_false_of_alpha_ne_one`).
- [`Papers/arxiv_2506_07749/Controllability.lean`](Papers/arxiv_2506_07749/Controllability.lean):
  - Inductive piecewise-constant trajectory predicate `IsPiecewiseTrajectory` and positive-time
    spherical controllability `IsControllableOnSphere`.
  - Global controllability for canonical skew-symmetric systems
    (`isControllableOnSphere_canonicalSkew`, Theorem 3.1 `\label{teocontrol}`), orthogonal
    invariance (`isControllableOnSphere_of_conj_orthogonal`), general skew-symmetric
    controllability (`isControllableOnSphere_of_skewSymmetric`), and full equivalence
    `IsControllableOnSphere A B ↔ SatisfiesLARC A B`
    (`isControllableOnSphere_iff_satisfiesLARC_of_skewSymmetric`).
  - Worked system Example 3.1 (`exampleThreeTrajZero`, `isControllableOnSphere_exampleThree`,
    `exampleThreeTraj_pos_one_reach_and_circle`, `exampleThreeTraj_neg_one_reach_and_circle`, and
    the joint non-vacuity witness `controllability_nonvacuity_example`).
- `## Formalization Notes`: Verified mathematical discrepancies in the
  source preprint together with formalized counterexamples and repairs.
