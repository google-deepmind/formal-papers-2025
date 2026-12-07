# Parseval-Type Identities for Gowers Uniformity Norms in Finite Abelian Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Martin Niepel, *Parseval-type identities for Gowers uniformity norms in
finite abelian groups* (`arXiv:2508.08968v1`). All definitions, intermediate lemmas, propositions,
theorems, and corollaries across Sections 1–5 are formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Statement and proof-step discrepancies encountered while formalizing Martin Niepel, *Parseval-type
identities for Gowers uniformity norms in finite abelian groups* (`arXiv:2508.08968v1`, compiled
`main.tex`). Each item below is accompanied by a finite-group counterexample to the literal printed
formula and the corresponding amended statement proved under standard Lean axioms.

### 1. Corollary 3.5(v) Proof Base Case (`main.tex` line 453)

- **Printed text**: In the base step of the proof of Corollary 3.5(v) (`main.tex` line 453), for
  $F = (f)_{\omega'' \in \{0,1\}^{A'}}$ with $|A'| = k \ge 1$, the displayed equation writes
  $$\langle F \rangle_{A', 0} = \sum_{x \in G} |f(x)|^{2^k} = \|f\|_{L^{2^k}(G)}^{2^k}.$$
- **Note**: By Definition 3.2 (Equation (3.4), `main.tex` line 299), the primal inner product
  $\langle F \rangle_{A', 0}$ averages with respect to the uniform expectation
  $\mathbb{E}_{p \in \mathcal{P}^{A', 0}(G)}$ rather than the unnormalized sum $\sum_{x \in G}$, so
  the two expressions differ by a factor of $|G|^{-1}$ whenever $|G| > 1$.
- **Counterexample and formalization**:
  - Counterexample on $G = \mathbb{Z}/2\mathbb{Z}$, $A' = \mathrm{Fin}\,1$, $f \equiv 1$:
    `Papers.arxiv_2508_08968.cor_Fsplit_base_normalization_counterexample`
    (`Papers/arxiv_2508_08968/InnerProducts.lean`).
  - Repaired base identity $\langle (f)_{\omega} \rangle_{A', 0} = \mathbb{E}_{x \in G}
    |f(x)|^{2^{|A'|}}$ and Corollary 3.5(v) positive-definiteness:
    `Papers.arxiv_2508_08968.cubeInnerProd_diag_zero_eq_expect_norm_pow` and
    `Papers.arxiv_2508_08968.cubeInnerProd_diag_eq_zero_iff`
    (`Papers/arxiv_2508_08968/InnerProducts.lean`).

### 2. Degree Bound for Generalized $U^{A,l}$ Norms on Phase Polynomials (Remark 3.11, `main.tex` lines 541–542)

- **Printed text**: The second paragraph of Remark 3.11 (`main.tex` lines 541–542) states that
  $\|f\|_{U^{A,l}} = 1$ whenever $f$ is a phase polynomial of degree at most $d - l$ (where
  $d = |A|$).
- **Note**: Composing a polynomial map $P : G \to \mathbb{R}/\mathbb{Z}$ of degree at most
  $k$ with a degree-$l$ cube $p \in \mathcal{P}^{A,l}(G)$ produces a cube of degree at most
  $k \cdot l$ rather than $k + l$. For $l = 1$, $k \cdot 1 < d$ coincides with $k \le d - 1 = d - l$,
  whereas for $l \ge 2$ the additive bound $k \le d - l$ is too permissive: on
  $G = \mathbb{Z}/3\mathbb{Z}$, $A = \mathrm{Fin}\,4$ ($d = 4$), and $l = 2$, the quadratic phase
  polynomial $f(x) = e(x^2 / 3)$ has degree $k = 2 = d - l$ and $\|f\|_{U^3} = 1$, yet
  $\|f\|_{U^{\mathrm{Fin}\,4, 2}} < 1$.
- **Counterexample and formalization**:
  - Counterexample on $G = \mathbb{Z}/3\mathbb{Z}$, $A = \mathrm{Fin}\,4$, $l = 2$:
    `Papers.arxiv_2508_08968.remark_3_11_degree_bound_counterexample`
    (`Papers/arxiv_2508_08968/PhasePolynomials.lean`).
  - Sharp multiplicative degree bound $P \circ p \in \mathcal{P}^{A, k l}(H)$ and
    $\|f\|_{U^{A,l}} = 1$ whenever $0 \le l$ and $k \cdot l < |A|$:
    `Papers.arxiv_2508_08968.comp_isPolyMap_mem_higherDegreeCube` and
    `Papers.arxiv_2508_08968.uNorm_eq_one_of_isPhasePolynomial`
    (`Papers/arxiv_2508_08968/PhasePolynomials.lean`).

### 3. Coordinate Degree Drop in the Inductive Step of Lemma 4.3 (`main.tex` lines 653–656)

- **Printed text**: In the inductive step of Lemma 4.3 (the Orthogonality Lemma, `main.tex` lines
  653–656), for an $A$-cube of characters $P$ of exact degree $k$ and an arbitrary coordinate
  $i \in A$, the proof states that $\delta_i P$ has exact degree $k - 1$ and $P \circ s_i^0$ has
  exact degree $k$, and evaluates $\langle \delta_i P \rangle_{A \setminus \{i\}, l}$ via
  $(k - 1) + l < d - 1$.
- **Note**: Proposition 2.3 gives upper bounds
  $\delta_i P \in \mathcal{P}^{A \setminus \{i\}, k - 1}(\widehat{G})$ and
  $P \circ s_i^0 \in \mathcal{P}^{A \setminus \{i\}, k}(\widehat{G})$, so for a fixed coordinate
  $i \in A$ the exact degree of $\delta_i P$ can drop strictly below $k - 1$ (for instance, when
  $P$ does not depend on coordinate $i$: on $G = \mathbb{Z}/2\mathbb{Z}$, $A = \mathrm{Fin}\,2$,
  $P(\omega_0, \omega_1) = \omega_0 \chi$ with $\chi \neq 0$ has exact degree $k = 1$, while
  $\delta_1 P = 0$ has exact degree $-1 < 0$, so at $l = 0$ one has
  $\langle \delta_1 P \rangle_{A \setminus \{1\}, 0} = 1$ whereas $(k - 1) + l < d - 1$ fails).
- **Counterexample and formalization**:
  - Coordinate degree-drop witness on $G = \mathbb{Z}/2\mathbb{Z}$, $A = \mathrm{Fin}\,2$:
    `Papers.arxiv_2508_08968.lem_orth_step_degree_drop_example`
    (`Papers/arxiv_2508_08968/OrthogonalityIsometry.lean`).
  - Lemma 4.3 itself holds unchanged: inducting on subgroup membership
    $P \in \mathcal{P}^{A, |A| - l - 1}(\widehat{G})$ via
    $P \in \mathcal{P}^{A, m}(\widehat{G}) \iff \delta_i P \in \mathcal{P}^{A \setminus \{i\},
    m - 1}(\widehat{G}) \land P \circ s_i^0 \in \mathcal{P}^{A \setminus \{i\}, m}(\widehat{G})$
    establishes `Papers.arxiv_2508_08968.cubeInnerProd_charFnCube_of_mem`,
    `Papers.arxiv_2508_08968.cubeInnerProd_charFnCube_of_notMem`, and the unmodified
    `Papers.arxiv_2508_08968.orthogonality_lemma`
    (`Papers/arxiv_2508_08968/OrthogonalityIsometry.lean`).

### 4. Character Sign in the Corner-Convolution Identity (Equation (5.4), `main.tex` line 884)

- **Printed text**: From the inner-product chain
  $\langle \widehat{f}_0, \widehat{\overline{\dot{K}(F')}} \rangle_{1,0} =
  \langle \widehat{f}_0, \overline{\dot{K}(\widehat{F}')} \rangle_{1,0}$ (`main.tex` line 880),
  Equation (5.4) (`main.tex` line 884) concludes
  $$\widehat{\dot{K}(F')}(\chi_{0\dots 0}) = \dot{K}(\widehat{F}')(\chi_{0\dots 0}).$$
- **Note**: Line 880 yields $\widehat{\overline{\dot{K}(F')}}(\chi_0) =
  \overline{\dot{K}(\widehat{F}')(\chi_0)}$. Because $\widehat{\overline{g}}(\chi_0) =
  \overline{\widehat{g}(-\chi_0)}$, removing complex conjugation negates the character argument:
  $$\widehat{\dot{K}(F')}(-\chi_0) = \dot{K}(\widehat{F}')(\chi_0)
  \quad\Longleftrightarrow\quad
  \widehat{\dot{K}(F')}(\chi_0) = \dot{K}(\widehat{F}')(-\chi_0).$$
  Whenever $\widehat{G}$ has an element $\psi \neq -\psi$ (e.g. $G = \mathbb{Z}/3\mathbb{Z}$,
  $A = \mathrm{Fin}\,2$, $l = 1$, $F'_\omega = \psi$), $\widehat{\dot{K}_{2,1}(F')}(\psi) = 0$
  whereas $\dot{K}_{2,0}(\widehat{F}')(\psi) = 1$.
- **Counterexample and formalization**:
  - Counterexample on $G = \mathbb{Z}/3\mathbb{Z}$, $A = \mathrm{Fin}\,2$, $l = 1$:
    `Papers.arxiv_2508_08968.corner_eq_884_sign_counterexample`
    (`Papers/arxiv_2508_08968/CornerConvolutions.lean`).
  - Repaired Fourier identities for $0 \le l < |A|$ (including $l = 1$ and $l \ge 2$):
    `Papers.arxiv_2508_08968.fourierCoeff_conj_cornerConv`,
    `Papers.arxiv_2508_08968.fourierCoeff_cornerConv_neg`,
    `Papers.arxiv_2508_08968.fourierCoeff_cornerConv`, and
    `Papers.arxiv_2508_08968.fourierCoeff_cornerConv_fin_one`
    (`Papers/arxiv_2508_08968/CornerConvolutions.lean`).

### 5. Punctured Signed Dual Subgroup in the Affine Poisson Derivation (`main.tex` line 887)

- **Printed text**: `main.tex` line 887 remarks that in the affine Poisson summation derivation of
  the corner-convolution identity, the signed dual to $\dot{\mathcal{D}}_0\mathcal{P}^{d,1}(G)$
  inside $\dot{G}^{\{0,1\}^A}$ is $\dot{\mathcal{D}}_0\mathcal{P}^{d,d-2}(\widehat{G})$.
- **Note**: Inside $G^{\{0,1\}^A \setminus \{0\dots 0\}}$ (of size $|G|^{2^d - 1}$), the
  punctured subgroup $\dot{\mathcal{D}}_0\mathcal{P}^{d,1}(G)$ has size $|G|^d$, so its signed dual
  has size $|G|^{2^d - d - 1}$ and equals the full punctured higher-degree cube subgroup
  $\dot{\mathcal{P}}^{d,d-2}(\widehat{G})$ rather than the origin-vanishing subgroup
  $\dot{\mathcal{D}}_0\mathcal{P}^{d,d-2}(\widehat{G})$ of size $|G|^{2^d - d - 2}$. Decomposing
  $\mathcal{P}^{d,d-2}(\widehat{G}) \simeq \mathcal{P}^{d,0}(\widehat{G}) \times
  \mathcal{D}_0\mathcal{P}^{d,d-2}(\widehat{G})$ provides the constant-character variable
  $\chi_0 \in \widehat{G}$ in the Fourier-inversion expansion
  $\dot{K}_{d,1}(F')(x) = \sum_{\chi_0 \in \widehat{G}}
  \dot{K}_{d,d-2}(\widehat{F}')(\chi_0)\,(-\chi_0)(x)$.
- **Counterexample and formalization**:
  - Counterexample on $G = \mathbb{Z}/3\mathbb{Z}$, $A = \mathrm{Fin}\,2$, $l = 1$:
    `Papers.arxiv_2508_08968.line_887_punctured_dual_counterexample`
    (`Papers/arxiv_2508_08968/CornerConvolutions.lean`).
  - Repaired punctured signed-dual identity
    $(\dot{\mathcal{D}}_0\mathcal{P}^{A,l}(G))^{\perp_{\mathrm{sign}}} =
    \dot{\mathcal{P}}^{A, |A|-l-1}(\widehat{G})$ and affine Poisson derivation:
    `Papers.arxiv_2508_08968.signedDualSubgroup_puncturedCornerDefect`,
    `Papers.arxiv_2508_08968.cornerConv_eq_sum_dualCornerConv_mul_neg_char`, and
    `Papers.arxiv_2508_08968.fourierCoeff_cornerConv_via_affine_poisson`
    (`Papers/arxiv_2508_08968/CornerConvolutions.lean`).

## Source & Attribution

- **Title**: *Parseval-type identities for Gowers uniformity norms in finite abelian groups*
- **Author(s)**: Martin Niepel
- **Copyright**: Copyright © 2025 Martin Niepel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.08968 (`arXiv:2508.08968v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2508_08968` and build on finite abelian group
character theory (`AddChar G ℂ`), finite Fourier transforms (`AddChar.dft`), and canonical Gowers
box inner products and uniformity norms (`AddCommGroup.gowersBoxInner`, `AddCommGroup.gowersNorm`):

- **Section 2 — Higher-Degree Cubes (`CubeBasics.lean`, `HigherDegreeCubes.lean`)**:
  Binary cube projections and face inclusions, coordinate and subset boundary operators
  $\delta_i$ and $\delta_B$, Gray-code alternating sum formulas, the filtration of higher-degree
  cube subgroups $\mathcal{P}^{A,l}(G)$, face-restriction and boundary degree-shift identities
  (Proposition 2.3), the split short exact sequence
  $\mathcal{P}^{A,l}(G) \simeq_+ \mathcal{P}^{A\setminus\{i\},l}(G) \times
  \mathcal{P}^{A\setminus\{i\},l-1}(G)$, unique $l$-corner completion and cardinality formulas
  $|\mathcal{P}^{A,l}(G)| = |G|^{\sum_{j=0}^l \binom{|A|}{j}}$, corner-defect subgroups
  $\mathcal{D}_{l'}\mathcal{P}^{A,l}(G)$ (Remark 2.4), and the three-way corner-defect splitting.
- **Section 3 — $2^d$-ary Inner Products, $U^{A,l}$ Norms, and Phase Polynomials
  (`MultiplicativeDerivatives.lean`, `InnerProducts.lean`, `UniformityNorms.lean`,
  `PhasePolynomials.lean`)**:
  Translation operators, first-order and higher-order multiplicative discrete derivatives,
  splitting identities (Proposition 3.4), primal and dual $2^d$-ary inner products
  $\langle F \rangle_{A,l}$ and $\langle \widehat{F} \rangle_{A,l}$ (Definition 3.2 and Example
  3.3), inner-product splitting and positive-definiteness for $0 \le l < |A|$ (Corollary 3.5 and
  Remark 3.6), generalized uniformity norms $\|f\|_{U^{A,l}}$ (Definition 3.7), the
  Cauchy–Schwarz–Gowers inequality (Proposition 3.8), Minkowski's inequality and bundled
  `Seminorm` / `NormedSpace` structures (Proposition 3.9), face-restriction monotonicity
  (Proposition 3.10), and phase-polynomial characterizations (Remark 3.11).
- **Sections 1 & 4 — Character Orthogonality and Fourier Isometries (`OrthogonalityIsometry.lean`)**:
  Point-character derivative factorization (Proposition 4.1), character inner-product splitting
  (Corollary 4.2), the character-cube orthogonality lemma (Lemma 4.3), the Parseval-type identity
  $\langle F \rangle_{A,l} = \langle \widehat{F} \rangle_{A,|A|-l-1}$ (Theorem 4.5), the Fourier
  isometry between $(\mathbb{C}^G, \|\cdot\|_{U^{A,l}})$ and
  $(\mathbb{C}^{\widehat{G}}, \|\cdot\|_{U^{A,|A|-l-1}})$ (Corollary 4.6), specializations to
  classical Parseval ($d=1, l=0$), $U^2(G) = \ell_4(\widehat{G})$ ($d=2, l=1$), and
  $\|f\|_{U^3(G)} = \|\widehat{f}\|_{U^3(\widehat{G})}$ ($d=3, l=1$), and the dual $\ell^{2^d}$
  norm comparison $\|f\|_{U^{d+1,d}} \le \|f\|_{U^{d,d-1}}$ (Remark 4.7; the general inequality
  $\|f\|_{U^{d+1,l}} \le \|f\|_{U^{d,l-1}}$ for $1 \le l \le d-1$ noted in Remark 4.7 as appearing
  in a subsequent paper is outside the proved scope of `arXiv:2508.08968v1`).
- **Section 5 — Higher-Order Poisson Summation and Corner Convolutions
  (`FourierTools.lean`, `PoissonSummation.lean`, `CornerConvolutions.lean`)**:
  Expectation-normalized Fourier transforms and subgroup Poisson summation, signed dual subgroups
  $H^{\perp_{\mathrm{sign}}}$, duality for integer lattices $\Lambda \le \mathbb{Z}^B$ with unit
  Smith normal form (Proposition 5.1), the higher-order Poisson summation formula (Theorem 5.2),
  its lattice specialization (Corollary 5.3), non-positive-definiteness of the degenerate cubic
  product average (Remark 5.4), the affine coset version (Proposition 5.5), and primal and dual
  $U^{A,l}$-corner convolutions $\dot{K}_{A,l}(F')$ and $\dot{K}_{A,|A|-l-1}(\widehat{F}')$ together
  with their Fourier duality identities via both Parseval's identity and affine Poisson summation.

See `## Formalization Notes` for minor statement and proof-display discrepancies in
`arXiv:2508.08968v1` accompanied by finite-group counterexamples and amended statements.

## Module Map

- `Papers/arxiv_2508_08968.lean`: top-level re-export module (`Papers.arxiv_2508_08968`).
- `Papers/arxiv_2508_08968/CubeBasics.lean`: binary cubes, boundaries, Gray-code sums, and
  $\mathcal{P}^{A,l}(G)$ filtration.
- `Papers/arxiv_2508_08968/HigherDegreeCubes.lean`: Proposition 2.3, exact sequence and splittings,
  corner completion, and corner-vanishing subgroups.
- `Papers/arxiv_2508_08968/FourierTools.lean`: subgroup/coset expectations, expectation-normalized
  Fourier transform, Parseval identity, and standard subgroup Poisson summation.
- `Papers/arxiv_2508_08968/PoissonSummation.lean`: signed dual subgroups, unit-SNF lattice duality
  (Proposition 5.1), and higher-order / affine Poisson summation (Theorem 5.2, Corollary 5.3,
  Proposition 5.5).
- `Papers/arxiv_2508_08968/MultiplicativeDerivatives.lean`: translation operators, multiplicative
  discrete derivatives, and Proposition 3.4 splitting identities.
- `Papers/arxiv_2508_08968/InnerProducts.lean`: primal and dual $2^d$-ary inner products, Example
  3.3, Corollary 3.5, and Remark 3.6.
- `Papers/arxiv_2508_08968/UniformityNorms.lean`: $U^{A,l}$ uniformity norms, Cauchy–Schwarz–Gowers
  (Proposition 3.8), Minkowski and normed spaces (Proposition 3.9), and Proposition 3.10.
- `Papers/arxiv_2508_08968/PhasePolynomials.lean`: polynomial maps into $\mathbb{R}/\mathbb{Z}$ and
  phase-polynomial characterizations (Remark 3.11).
- `Papers/arxiv_2508_08968/OrthogonalityIsometry.lean`: character-cube orthogonality, Parseval-type
  identities, Fourier isometries, and $U^3$ self-duality (Sections 1 & 4).
- `Papers/arxiv_2508_08968/CornerConvolutions.lean`: Remark 5.4 degenerate cubic average, primal and
  dual corner convolutions, and their Fourier identities via Parseval and affine Poisson summation
  (Section 5).
