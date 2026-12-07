# Formalization of *"Invariant Differential Operators on the Heisenberg Group"* (`arXiv:2512.11806`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Source**: M. E. Egwe, *"Invariant Differential Operators on the Heisenberg Group"*, `arXiv:2512.11806v1` (`Invariant_DOP_Hn.tex`).

Every item below cites the exact compiled location in `Invariant_DOP_Hn.tex` (`arXiv:2512.11806v1`), summarizes the mathematical discrepancy, points to a formalized Lean 4 refutation theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and records the sharp corrected mathematical statement formalized in `Papers.arxiv_2512_11806`.

---

### 1. Complex commutator `[Z_j, \bar Z_k]` missing factor `i` (`Invariant_DOP_Hn.tex:94`, `arXiv:2512.11806`)

- **Source statement (`L94`)**:
  $$[Z_j, \bar Z_k] = -2 \delta_{jk} T.$$
- **Note**: With $Z_j = \frac{1}{2}(X_j - i Y_j)$, $\bar Z_k = \frac{1}{2}(X_k + i Y_k)$, and $[Y_j, X_k] = 4 \delta_{jk} T$ (`L84`), the commutator equals $-2 i \delta_{jk} T$, missing the imaginary unit $i$.
- **Counterexample and formalization**: `Papers.arxiv_2512_11806.pdoZ_mul_pdoZBar_sub_ne_neg_two_pdoT` (`Papers/arxiv_2512_11806/NonSolvability.lean:123`).
- **Sharp corrected identity**: `Papers.arxiv_2512_11806.pdoZ_mul_pdoZBar_sub` (`Papers/arxiv_2512_11806/PDOAlgebra.lean`), proving $Z_j \bar Z_k - \bar Z_k Z_j = (-2 i \delta_{jk}) T$.

### 2. Bargmann–Fock monomial normalization missing exponent `1/2` (`Invariant_DOP_Hn.tex:103`, `arXiv:2512.11806`)

- **Source statement (`L103`)**:
  $$\phi_n^\lambda(z) = (n!)^{-1/2} \left(\frac{2}{\pi}\right)^{r/2} (2 |\lambda| z)^n$$
  is stated to be an orthonormal basis for $\mathcal{H}^\lambda$.
- **Note**: Under the weighted norm in `L100` ($\int_{\mathbb{C}^r} e^{-2|\lambda||z|^2} |F(z)|^2\,dz = |\lambda|^{-r} \|F\|_{\mathcal{H}^\lambda}^2$), a degree-$n$ monomial must carry $(2|\lambda|)^{|n|/2} z^n$ rather than $(2|\lambda| z)^n$. When $2|\lambda| \neq 1$, $\phi_n^\lambda$ does not have unit norm.
- **Counterexample and formalization**: `Papers.arxiv_2512_11806.erratum_L103_fockMonomial_norm` (`Papers/arxiv_2512_11806/RepresentationsBargmann.lean:1476`).
- **Sharp corrected orthonormal system**: `Papers.arxiv_2512_11806.fockOrthonormalMonomial` and `orthonormal_fockOrthonormalMonomial` (`Papers/arxiv_2512_11806/RepresentationsBargmann.lean`), and full Hilbert basis `fockOrthonormalMonomialBasis` (`Papers/arxiv_2512_11806/Symmetries.lean`).

### 3. Negated Carnot dilation `\delta_{-\lambda}` is not a group automorphism (`Invariant_DOP_Hn.tex:115`, `arXiv:2512.11806`)

- **Source statement (`L115`)**: For $\lambda > 0$,
  $$\delta_{\pm \lambda}(z, t) = (\pm \lambda z, \pm \lambda^2 t)$$
  is stated to be a family of automorphisms of $\mathbb{H}_n$.
- **Note**: While $\delta_{+\lambda}(z, t) = (\lambda z, \lambda^2 t)$ is a Lie group automorphism, negating both coordinates gives $\delta_{-\lambda}(z, t) = (-\lambda z, -\lambda^2 t)$, which sends $(p q)_{\mathrm{vert}} = 2 \operatorname{Im}\langle z', z\rangle$ to $-2 \lambda^2 \operatorname{Im}\langle z', z\rangle$, whereas the vertical coordinate of $\delta_{-\lambda}(p)\delta_{-\lambda}(q)$ is $+2 \lambda^2 \operatorname{Im}\langle z', z\rangle$. (The genuine sign-reversing automorphism is $(z, t) \mapsto (\bar z, -t)$.)
- **Counterexample and formalization**: `Papers.arxiv_2512_11806.erratum_L115_negDilation_not_hom` (`Papers/arxiv_2512_11806/Representations.lean:289`).
- **Sharp corrected automorphisms**: `CRHeisenberg.dilationAut` in `PaperLib/Geometry/SubRiemannian/CayleyHeisenberg/Basic.lean` and `Papers.arxiv_2512_11806.unitaryRotationAut` (`Papers/arxiv_2512_11806/Representations.lean`).

### 4. Real-coefficient `Z_j, \bar Z_j` formulas and missing minus sign in `\mathcal{L}_\alpha` (`Invariant_DOP_Hn.tex:138–140`, `arXiv:2512.11806`)

- **Source statements (`L138` and `L140`)**:
  $$Z_j = \frac{1}{2}(X_j + Y_j), \quad \bar Z_j = \frac{1}{2}(X_j - Y_j), \qquad \mathcal{L}_\alpha = \frac{1}{4}\sum_{j=1}^n (X_j^2 + Y_j^2) + i\alpha T.$$
- **Note**: Line `138` omits the imaginary unit $i$ from $Z_j = \frac{1}{2}(X_j - i Y_j)$ and $\bar Z_j = \frac{1}{2}(X_j + i Y_j)$ (`L87–91`), and line `140` drops the overall minus sign from `L136`, which reads $\mathcal{L}_\alpha = -\frac{1}{2}\sum_j(Z_j\bar Z_j + \bar Z_j Z_j) + i\alpha T$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2512_11806.paperSubLaplacian_L138_ne_pdoZ` (`Papers/arxiv_2512_11806/NonSolvability.lean:135`),
  - `Papers.arxiv_2512_11806.paperSubLaplacian_L138_ne_pdoZBar` (`Papers/arxiv_2512_11806/NonSolvability.lean:146`),
  - `Papers.arxiv_2512_11806.paperSubLaplacian_L140_ne_subLaplacian` (`Papers/arxiv_2512_11806/NonSolvability.lean:295`).
- **Sharp corrected identity**: `Papers.arxiv_2512_11806.subLaplacian_eq` (`Papers/arxiv_2512_11806/PDOAlgebra.lean`), proving $\mathcal{L}_\alpha = -\frac{1}{4}\sum_{j=1}^n(X_j^2 + Y_j^2) + i\alpha T$.

### 5. Factorization `(3.3)` reverses `\pm 2ix` signs, omits `-4i T`, and `L161` misstates solvability (`Invariant_DOP_Hn.tex:154–161`, `arXiv:2512.11806`)

- **Source statement (`L154–161`, `(3.3)`)**: Claims $\Delta_{\mathbb{H}_n} = A A^\dagger$ with
  $$A = \left(\frac{\partial}{\partial x} - i \frac{\partial}{\partial y} + (2y - 2ix)\frac{\partial}{\partial t}\right), \qquad A^\dagger = \left(\frac{\partial}{\partial x} + i \frac{\partial}{\partial y} + (2y + 2ix)\frac{\partial}{\partial t}\right),$$
  and infers (`L161`) that $\Delta_{\mathbb{H}_n}$ is nowhere solvable.
- **Discrepancies**:
  1. For $n = 1$, $X = \partial_x + 2y\partial_t$ and $Y = \partial_y - 2x\partial_t$ give $X - i Y = \partial_x - i\partial_y + (2y + 2ix)\partial_t$ and $X + i Y = \partial_x + i\partial_y + (2y - 2ix)\partial_t$. Literal `(3.3)` swaps the signs of $\pm 2ix$ (so `literalA` and `literalADag` are not left-invariant, and their composition yields $+4x\partial_y\partial_t$ instead of $-4x\partial_y\partial_t$ alongside $-4i\partial_t$), and omits the coordinate index $j$ and $\sum_{j=1}^n$ for $n > 1$.
  2. Even after correcting the signs to $X_j \mp i Y_j$, because $[X_j, Y_j] = -4 T$, expanding $(X_j - i Y_j)(X_j + i Y_j)$ yields $X_j^2 + Y_j^2 - 4i T \neq X_j^2 + Y_j^2$.
  3. Contrary to `L161`, $\Delta_{\mathbb{H}_n} = -4\mathcal{L}_0$ is locally solvable everywhere on $\mathbb{H}_n$ for every $n \ge 1$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2512_11806.literalA_not_leftInvariant` (`Papers/arxiv_2512_11806/BasisAndErrata.lean`),
  - `Papers.arxiv_2512_11806.literalADag_not_leftInvariant` (`Papers/arxiv_2512_11806/BasisAndErrata.lean`),
  - `Papers.arxiv_2512_11806.literalA_literalADag_ne_heisenbergLaplacian` (`Papers/arxiv_2512_11806/BasisAndErrata.lean`),
  - `Papers.arxiv_2512_11806.lewyFactor_prod_ne_heisenbergLaplacian` (`Papers/arxiv_2512_11806/NonSolvability.lean:405`),
  - `Papers.arxiv_2512_11806.isLocallySolvableAt_heisenbergLaplacian` (`Papers/arxiv_2512_11806/Symmetries.lean:995`).
- **Sharp corrected identity**: `Papers.arxiv_2512_11806.lewyFactor_prod_eq` (`Papers/arxiv_2512_11806/NonSolvability.lean:384`), proving $(X_j - i Y_j)(X_j + i Y_j) = X_j^2 + Y_j^2 - 4i T$.

### 6. Literal Schrödinger representation formula `L167` fails homomorphism law (`Invariant_DOP_Hn.tex:167`, `arXiv:2512.11806`)

- **Source statement (`L167`)**:
  $$[\pi_\lambda(x, y, t)\phi](u) = e^{i\lambda(t + (u + x/2) y)} \phi(u + x).$$
- **Note**: For the group law $(z, t)(z', t') = (z + z', t + t' + 2\operatorname{Im}\langle z', z\rangle)$ (`L76`, corresponding to $[Y_j, X_k] = 4 \delta_{jk} T$ at `L84`), the exponent's spatial scaling and cross-term factor do not satisfy $\pi_\lambda(p q) = \pi_\lambda(p)\pi_\lambda(q)$ on `CRHeisenberg n`.
- **Counterexample and formalization**: `Papers.arxiv_2512_11806.erratum_L167_pi_not_hom` (`Papers/arxiv_2512_11806/Counterexample.lean:112`).
- **Sharp corrected representation**: `Papers.arxiv_2512_11806.schrodingerRep` (`Papers/arxiv_2512_11806/Representations.lean`), with $[\pi_\lambda(x,y,t)\phi](u) = \exp(i(\lambda t - 2\operatorname{sgn}(\lambda)\sqrt{|\lambda|}\langle u, y\rangle - 2\lambda\langle x, y\rangle))\phi(u + 2\sqrt{|\lambda|} x)$, which is proved to be a strongly continuous unitary representation (`isStronglyContinuousUnitary_schrodingerRep`) with infinitesimal generators $\pi_\lambda(X_j) = 2\sqrt{|\lambda|}\partial_{u_j}$, $\pi_\lambda(Y_j) = -2i\operatorname{sgn}(\lambda)\sqrt{|\lambda|} u_j$, $\pi_\lambda(T) = i\lambda$.

### 7. Literal infinitesimal operators `(3.7)` fail `[Y_j, X_k] = 4 \delta_{jk} T` (`Invariant_DOP_Hn.tex:185–186`, `arXiv:2512.11806`)

- **Source statement (`L185–186`, `(3.7)`)**:
  $$\pi_\lambda(X_j) = |\lambda|^{1/2} \frac{\partial}{\partial x_j}, \quad \pi_\lambda(Y_j) = i |\lambda|^{1/2} (\operatorname{sgn}\lambda) x_j, \quad \pi_\lambda(T) = i\lambda.$$
- **Note**: With these formulas, $[D_Y, D_X]\phi = -i\lambda \phi$, whereas `[Y_j, X_j] = 4 T` requires $[D_Y, D_X]\phi = 4 i \lambda \phi$.
- **Counterexample and formalization**: `Papers.arxiv_2512_11806.erratum_L185_commutator_mismatch` (`Papers/arxiv_2512_11806/Counterexample.lean:212`).
- **Sharp corrected formulas**: Proved for `schrodingerSchwartzOp` in `Papers/arxiv_2512_11806/Representations.lean` (`schrodingerSchwartzOp_pdoX`, `schrodingerSchwartzOp_pdoY`, `schrodingerSchwartzOp_pdoT`, and `pdoY_mul_pdoX_sub`).

### 8. Bounded left inverse for `\pi_\lambda(P)` does not imply local solvability (`Invariant_DOP_Hn.tex:188–191`, `arXiv:2512.11806`)

- **Source Theorem (`L188–191`)**: Asserts that a homogeneous left-invariant differential operator $P$ on $\mathbb{H}_n$ is locally solvable if $\pi_\lambda(P)$ admits a bounded left inverse on $L^2(\mathbb{R}^n)$ for every $\lambda \in \mathbb{R}^*$.
- **Note**: The hypothesis is inverted relative to Rothschild (1979): local solvability of $P$ requires a bounded **right** inverse for $\pi_\lambda(P)$ (equivalently, a bounded left inverse for the formal adjoint $\pi_\lambda(P^*)$), whereas a bounded left inverse for $\pi_\lambda(P)$ governs local solvability of $P^*$ and does **not** imply local solvability of $P$. For every $n \ge 1$, the homogeneous degree-2 Lewy-type operator `lewyFactorP n = -(X_1 - i Y_1) X_1` satisfies `‖π_λ(lewyFactorP n) φ‖_2 ≥ 2 |λ| ‖φ‖_2` for all $\lambda \neq 0$ and $\varphi \in \mathcal{S}(\mathbb{R}^n)$, hence admits a global bounded left inverse $B_\lambda$ on $L^2(\mathbb{R}^n)$ for every $\lambda \neq 0$, yet is not locally solvable at $1 \in \mathbb{H}_n$.
- **Counterexample and formalization**: `Papers.arxiv_2512_11806.egwe_literal_theorem_false` (`Papers/arxiv_2512_11806/Counterexample.lean:628`), combining:
  - `isHomogeneous_lewyFactorP` (`PDOAlgebra.lean`),
  - `hasSchrodingerBoundedLeftInverse_lewyFactorP` (`Counterexample.lean:611`),
  - `not_isLocallySolvableAt_lewyFactorP` (`NonSolvability.lean:1476`).
- **Sharp amended theorem and non-vacuity witnesses**:
  - `Papers.arxiv_2512_11806.rothschild_locallySolvable` and `rothschild_locallySolvable_of_formalAdjoint` (`Papers/arxiv_2512_11806/Solvability.lean`), proving that if $P$ is Carnot-homogeneous of degree $d$ and $\pi_\lambda(P)$ admits a bounded right inverse (`HasSchrodingerBoundedRightInverse`) for all $\lambda \neq 0$, then $P$ is locally solvable at every $g_0 \in \mathbb{H}_n$.
  - Non-vacuity witnesses: `isLocallySolvableAt_pdoT` (`pdoT n` for all $n \ge 0$) and `isLocallySolvableAt_subLaplacian_zero` (`subLaplacian n 0` for all $n \ge 1$).

### 9. Non-unitary and conjugate maps `\sigma : \mathbb{C} \to \mathbb{C}` do not induce automorphisms of `\mathbb{H}_n` (`Invariant_DOP_Hn.tex:116–117`, `arXiv:2512.11806`)

- **Source statement (`L116–117`)**: Claims that for *every* automorphism $\sigma : \mathbb{C} \to \mathbb{C}$, there exists an induced group automorphism $\widetilde{\sigma} \in \operatorname{Aut}(\mathbb{H}_n)$ satisfying $\widetilde{\sigma}(z, t) = (\sigma z, t)$.
- **Note**: Under the Heisenberg group law $(z, t)(z', t') = (z + z', t + t' + 2\operatorname{Im}\langle z', z\rangle)$ (`L76`), $(z, t) \mapsto (\sigma z, t)$ preserves multiplication for $n \ge 1$ only if $\sigma$ preserves $\operatorname{Im}\langle z', z\rangle$. Complex conjugation $\sigma(z) = \bar z$ (a ring/field automorphism of $\mathbb{C}$) negates $\operatorname{Im}\langle z', z\rangle$, and every $\mathbb{C}$-linear scaling $\sigma(z) = c z$ with $|c| \neq 1$ multiplies $\operatorname{Im}\langle z', z\rangle$ by $|c|^2 \neq 1$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2512_11806.erratum_L117_conj_not_hom` (`Papers/arxiv_2512_11806/BasisAndErrata.lean`),
  - `Papers.arxiv_2512_11806.erratum_L117_scale_not_hom` (`Papers/arxiv_2512_11806/BasisAndErrata.lean`).
- **Sharp repaired automorphism family**: `Papers.arxiv_2512_11806.unitaryRotationAut` (`Papers/arxiv_2512_11806/Representations.lean:307`), proving that every unitary linear isometry $U \in U(n)$ induces a group automorphism $(z, t) \mapsto (U z, t)$ of `CRHeisenberg n`.

### 10. Heisenberg Laplacian `\Delta_{\mathbb{H}_n}` differs from `\mathcal{L}_0` by factor `-4` (`Invariant_DOP_Hn.tex:145`, `arXiv:2512.11806`)

- **Source statement (`L145`)**: Identifies `"the Heisenberg Laplacian (i.e., \mathcal{L}_\alpha, \alpha = 0)"` with $\Delta_{\mathbb{H}_n} := \sum_{j=1}^n (X_j^2 + Y_j^2)$ (`L147`).
- **Note**: With $Z_j = \frac{1}{2}(X_j - i Y_j)$ and $\bar Z_j = \frac{1}{2}(X_j + i Y_j)$ (`L87–91`), equation `(3.1)` (`L136`) expands as $\mathcal{L}_0 = -\frac{1}{4}\sum_{j=1}^n (X_j^2 + Y_j^2) = -\frac{1}{4}\Delta_{\mathbb{H}_n}$, so $\Delta_{\mathbb{H}_n} = -4\mathcal{L}_0 \neq \mathcal{L}_0$ for every $n \ge 1$.
- **Counterexample and formalization**: `Papers.arxiv_2512_11806.heisenbergLaplacian_ne_subLaplacian_zero` (`Papers/arxiv_2512_11806/BasisAndErrata.lean`).
- **Sharp identity**: `Papers.arxiv_2512_11806.heisenbergLaplacian_eq_neg_four_subLaplacian_zero` (`Papers/arxiv_2512_11806/PDOAlgebra.lean:1063`).

## Source & Attribution

- **Title**: *Invariant Differential Operators on the Heisenberg Group*
- **Author(s)**: M. E. Egwe
- **Copyright**: Copyright © 2025 M. E. Egwe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.11806v1 (`arXiv:2512.11806v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes M. E. Egwe's paper *"Invariant Differential Operators on the Heisenberg Group"* (`arXiv:2512.11806v1`, `Invariant_DOP_Hn.tex`) inside `namespace Papers.arxiv_2512_11806` on canonical Cayley–Heisenberg, homogeneous group, Bargmann–Fock, Hermite, Schwartz, distribution, and trace-class operator infrastructure.

Every theorem and refutation in this formalization is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

### Summary of Formalized Content and Source Repairs

1. **Heisenberg Lie algebra, universal enveloping algebra, and distributions** (`VectorFields.lean`, `PDOAlgebra.lean`, `Distributions.lean`, `Symmetries.lean`, `BasisAndErrata.lean`):
   - Real and complex left-invariant vector fields $X_j, Y_j, T, Z_j, \bar Z_j$, linear independence of `{X_j, Y_j, T}` in `LeftInvariantPDO n` (`linearIndependent_heisenbergGenerators`, `L82`), pointwise Euclidean tangent spanning (`fderiv_coordPull_eq_generators`) and spanning of left-invariant coordinate directional derivatives (`leftInvariant_fderiv_eq_generators`), Carnot dilation homogeneity (`isHomogeneous_subLaplacian`, `L143`), unitary rotation invariance (`heisenbergLaplacian_apply_comp_unitaryRotationAut`, `subLaplacian_apply_comp_unitaryRotationAut`, `L143`), and the complete Heisenberg Lie algebra relations $[Y_j, X_k] = 4 \delta_{jk} T$, $[Z_j, \bar Z_k] = -2 i \delta_{jk} T$, and $[Z_j, Z_k] = [\bar Z_j, \bar Z_k] = [Z_j, T] = [\bar Z_j, T] = 0$ (`L94`).
   - Faithful `ℂ`-algebra `LeftInvariantPDO n` (quotient of `PDOExpr n`), canonical sublaplacian $\mathcal{L}_\alpha = -\frac{1}{4}\sum_j (X_j^2 + Y_j^2) + i\alpha T$, Heisenberg Laplacian $\Delta_{\mathbb{H}_n} = -4\mathcal{L}_0$ (`heisenbergLaplacian_ne_subLaplacian_zero`, `L145`), formal transpose $P^\tau$, formal adjoint $P^*$, distributional action `distribEval`, and `IsLocallySolvableAt` (`Invariant_DOP_Hn.tex` L145).
2. **Constructive Lewy non-solvability and coordinate expansions** (`NonSolvabilityBasics.lean`, `NonSolvability.lean`, `Symmetries.lean`, `BasisAndErrata.lean`):
   - Full second-order coordinate expansion `(3.2)` (`coordPull_heisenbergLaplacian`).
   - Constructive proof (`not_isLocallySolvableAt_lewyFactorP`) that for every $n \ge 1$, the homogeneous degree-2 Lewy factor `lewyFactorP n = -(X_1 - i Y_1) X_1` fails to be locally solvable at $1 \in \mathbb{H}_n$, contrasted with `isLocallySolvableAt_heisenbergLaplacian` showing that $\Delta_{\mathbb{H}_n} = -4\mathcal{L}_0$ itself is locally solvable everywhere (`L161` remark relies on `(3.3)`), as well as direct refutations of literal `(3.3)` (`literalA_not_leftInvariant`, `literalADag_not_leftInvariant`, `literalA_literalADag_ne_heisenbergLaplacian`).
3. **Bargmann–Fock, 1D characters, Schrödinger representations, and trace-class inverse** (`RepresentationsBargmann.lean`, `Representations.lean`, `Symmetries.lean`, `BasisAndErrata.lean`):
   - Weighted Bargmann–Fock spaces `FockSpace r lam`, isometric equivalence `fockSpaceEquiv` with `Complex.MultiBargmannFockSpace (2 * |lam|) r`, full orthonormal Hilbert basis `fockOrthonormalMonomialBasis` (`L103–104`), strongly continuous unitary representations `fockRepPos` / `fockRepNeg`, corrected orthonormal monomials `fockOrthonormalMonomial`, 1D characters `heisenbergChar` with infinitesimal generators `leftXC_heisenbergChar`, `leftYC_heisenbergChar`, `vertTC_heisenbergChar` (`L181–182`), unitary-rotation automorphisms `unitaryRotationAut` (along with refutations `erratum_L117_conj_not_hom` and `erratum_L117_scale_not_hom` for `L116–117`), and the corrected Schrödinger representation `schrodingerRep n lam` on $L^2(\mathbb{R}^n)$.
   - Infinitesimal Schwartz action `schrodingerSchwartzOp`, homogeneity scaling, harmonic-oscillator eigenvalues on `hermitePiBasis n`, and the trace-class inverse `invLaplacianPowOp` of $\pi_{\pm 1}((-\Delta_{\mathbb{H}_n})^{N'})$ for $N' > n$.
4. **Refutation of the literal bounded-left-inverse theorem** (`Counterexample.lean`):
   - `egwe_literal_theorem_false` provides a counterexample to the literal theorem stated at `Invariant_DOP_Hn.tex:188–191`: for every $n \ge 1$, `lewyFactorP n` is Carnot-homogeneous of degree `2` and admits a bounded left inverse in $\pi_\lambda$ for every $\lambda \neq 0$ (`hasSchrodingerBoundedLeftInverse_lewyFactorP`, via `2|\lambda|\|\varphi\|_2 \le \|\pi_\lambda(\mathtt{lewyFactorP}\;n)\varphi\|_2`), yet is not locally solvable at $1$.
   - Verified typographical and formula discrepancies in `Invariant_DOP_Hn.tex` (`L94`, `L103`, `L115`, `L116–117`, `L138`, `L140`, `L145`, `L154–161`, `L167`, `L185–186`, `L188–191`) are proved in Lean and documented in [Formalization Notes](#formalization-notes).
5. **Heisenberg inversion formula, Plancherel theorem, and right convolution** (`PlancherelOps.lean`, `RightConvolution.lean`, `PlancherelKernel.lean`, `Plancherel.lean`):
   - Integrated Schrödinger operator $\Pi_\lambda(f)$, explicit Hilbert–Schmidt integral kernel $K_f^\lambda(u, v)$, rapid $|\lambda|$ decay, Brislawn diagonal trace, exact Heisenberg Fourier inversion formula (`heisenberg_inversion`, `heisenberg_inversion_groupFourierTransform`), and exact Heisenberg Plancherel and Parseval theorems (`heisenberg_plancherel`, `heisenberg_parseval`, `heisenberg_plancherel_groupFourierTransform`) with exact constant $c_n = 2^{n-1}/\pi^{n+1}$.
   - Right-invariant differential action `rightEval`, intertwining `(D φ) * \tilde ν = φ * h`, and the $L^2$ right-convolution bound (`exists_haarConv_apply_pdo_flipHn`, `L271`).
6. **Repaired Rothschild (1979) local solvability theorem** (`SolvabilitySchwartz.lean`, `Solvability.lean`):
   - `rothschild_locallySolvable` and `rothschild_locallySolvable_of_formalAdjoint` prove the sharp amended criterion (`Invariant_DOP_Hn.tex:192–293`): if $P$ is homogeneous of degree $d$ and $\pi_\lambda(P)$ admits a bounded **right** inverse for every $\lambda \neq 0$ (`HasSchrodingerBoundedRightInverse`, equivalently a bounded left inverse for $\pi_\lambda(P^*)$), then $P$ is locally solvable at every $g_0 \in \mathbb{H}_n$ (`IsLocallySolvableAt P g₀`, constructing a distributional solution $u \in \mathcal{D}'(\Omega)$ per `L145` via the Plancherel inversion formula `(3.10)`).
   - Non-vacuity witnesses: `isLocallySolvableAt_pdoT` (`pdoT n` for all $n$) and `isLocallySolvableAt_subLaplacian_zero` (`subLaplacian n 0` for all $n \ge 1$).

## Scope and Formalization Notes

Relative to the prose of `Invariant_DOP_Hn.tex`:

1. **Representation irreducibility and Stone–von Neumann (`L112`, `L179–183`, `L190`)**: Irreducibility (`ContRepresentation.IsIrreducibleUnitary`), unitary equivalence between the Bargmann–Fock (`fockRepPos`/`fockRepNeg`) and Schrödinger (`schrodingerRep`) representations (`ContRepresentation.IsUnitarilyEquiv`), and Stone–von Neumann classification of irreducible unitary representations of $\mathbb{H}_n$ are not formalized. Accordingly, `egwe_literal_theorem_false` and `rothschild_locallySolvable` quantify explicitly over `{schrodingerRep n lam : lam ≠ 0}` (`HasSchrodingerBoundedLeftInverse` / `HasSchrodingerBoundedRightInverse`) rather than abstract `ContRepresentation.IsIrreducibleUnitary` (whereas the literal claim at `L190` invokes Stone–von Neumann to connect $\pi_\lambda$ to arbitrary infinite-dimensional irreducible unitary representations).
2. **Lie-algebra spanning and general Lie-group Definition 2.1 (`L82`, `L119–131`)**: `BasisAndErrata.lean` proves linear independence of `{X_j, Y_j, T}` inside `LeftInvariantPDO n` (`linearIndependent_heisenbergGenerators`), pointwise Euclidean tangent spanning (`fderiv_coordPull_eq_generators`), and constant-coefficient spanning among left-invariant first-order coordinate directional derivative fields (`leftInvariant_fderiv_eq_generators`). General manifold-derivation classification on smooth Lie groups and general Lie-group Definition 2.1 (`L119–131`, $K = \mathbb{R}$ or $\mathbb{C}$ with local charts) are specialized to the `ℂ`-algebra `LeftInvariantPDO n` on `CRHeisenberg n` in global Euclidean coordinates.
3. **Smoothness upgrade (`L194`, `L264–275`) and thesis remark (`L161`)**: `rothschild_locallySolvable` proves distributional local solvability `IsLocallySolvableAt P g₀` ($u \in \mathcal{D}'(\Omega)$ per `L145`) without formalizing the Sobolev-lemma upgrade to $u \in C^\infty(\mathbb{H}_n)$ (`L194`, `L264–275`). The remark at `L161` referencing a trivial group-invariant solution in `[Egwe10]` is not formalized (while `isLocallySolvableAt_heisenbergLaplacian` proves $\Delta_{\mathbb{H}_n}$ is locally solvable everywhere).

## Module Map

| Module | Role |
|---|---|
| `Papers/arxiv_2512_11806.lean` | Root entry module re-exporting all 16 submodules |
| `Papers/arxiv_2512_11806/VectorFields.lean` | Euclidean coordinates, `IsSmoothHn`, left-invariant vector fields $X_j, Y_j, T, Z_j, \bar Z_j$, Lie brackets |
| `Papers/arxiv_2512_11806/PDOAlgebra.lean` | `PDOExpr`, `LeftInvariantPDO`, `subLaplacian`, `heisenbergLaplacian`, `lewyFactorP`, `IsHomogeneous` |
| `Papers/arxiv_2512_11806/Distributions.lean` | `testPDOExpr`, `transposePDO`, `formalAdjointPDO`, `distribEval`, `ofHnFun`, `IsLocallySolvableAt` |
| `Papers/arxiv_2512_11806/NonSolvabilityBasics.lean` | Smooth compactly supported datum `lewyF0`, pullback operators, polar identity, distribution `lewyW` |
| `Papers/arxiv_2512_11806/NonSolvability.lean` | Formalization notes (`L94`, `L138–140`, `L154–161`), expansion `(3.2)`, Lewy unsolvability of `lewyFactorP` |
| `Papers/arxiv_2512_11806/RepresentationsBargmann.lean` | `FockSpace r lam`, `fockRepPos`/`fockRepNeg`, orthonormal monomials, `L103` formalization note |
| `Papers/arxiv_2512_11806/Representations.lean` | 1D characters, `L115` formalization note, `unitaryRotationAut`, `schrodingerRep`, infinitesimal action, `invLaplacianPowOp` |
| `Papers/arxiv_2512_11806/Counterexample.lean` | `L167` and `(3.7)` formalization notes, `lewyFactorP` lower bound & left inverse, `egwe_literal_theorem_false` |
| `Papers/arxiv_2512_11806/PlancherelOps.lean` | `hnSplitEquiv`, `flipHn`, `integratedSchrodinger`, intertwining & Laplacian-power factorization |
| `Papers/arxiv_2512_11806/RightConvolution.lean` | Right-invariant vector fields, `(D φ) * \tilde ν = φ * h`, $L^2$ right-convolution estimate (`L271`) |
| `Papers/arxiv_2512_11806/PlancherelKernel.lean` | Explicit integral kernel `schrodingerKernel`, Hilbert–Schmidt identification, $|\lambda|$ decay |
| `Papers/arxiv_2512_11806/Plancherel.lean` | Trace class, Brislawn diagonal trace, Heisenberg inversion, Plancherel, and Parseval theorems |
| `Papers/arxiv_2512_11806/SolvabilitySchwartz.lean` | `HasSchrodingerBoundedRightInverse`, Schwartz regularity of $\Pi_\lambda(h)$, vertical-derivative cutoffs |
| `Papers/arxiv_2512_11806/Solvability.lean` | Repaired Rothschild (1979) solvability theorem and non-vacuity witnesses (`pdoT`, `subLaplacian n 0`) |
| `Papers/arxiv_2512_11806/Symmetries.lean` | Complex brackets (`L94`), full Bargmann–Fock basis (`L103–104`), sublaplacian symmetries (`L143`), $\Delta_{\mathbb{H}_n}$ solvability (`L161`), 1D character action (`L181–182`) |
| `Papers/arxiv_2512_11806/BasisAndErrata.lean` | Generator linear independence & tangent spanning (`L82`), `L116–117`, `L145`, and literal `(3.3)` formalization notes refutations |
| `## Formalization Notes` | Formalization notes (`L94`–`L191`) with Lean refutation theorems and sharp corrected statements |
