# GeoHNNs: Geometric Hamiltonian Neural Networks (`arXiv:2507.15678v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical theory, definitions,
constructions, theorems, and proofs from *GeoHNNs: Geometric Hamiltonian Neural Networks*
(`arXiv:2507.15678v1`), verified strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *GeoHNNs: Geometric Hamiltonian Neural Networks*
- **Author(s)**: Amine Mohamed Aboussalah, Abdessalam Ed-dib
- **Copyright**: Copyright © 2025 Amine Mohamed Aboussalah, Abdessalam Ed-dib (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.15678 (`arXiv:2507.15678v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Clarifications

- **Mathematical coverage**: All mathematical definitions, examples, assumptions, lemmas, and
  theorems in Sections 2–3 and Appendices A–B (`Project/Sections/background.tex`,
  `Project/Sections/methodology.tex`, and `Project/Sections/mathematical_formalism.tex`), plus the
  Hamiltonian, Liouville, and Noether principles in `Project/Sections/introduction.tex`, are
  formalized on canonical topological/smooth manifold, tangent/cotangent bundle, differential form,
  symplectic, Riemannian, and symmetric positive definite (SPD) matrix carriers. Concrete
  configuration-space results cover $S^1$, $S^1\times S^1$, $\mathbb{R}^n$, and
  $\mathbb{T}^n = (S^1)^n$ as smooth manifolds, together with $\mathrm{SO}(3)$ formalized as an
  embedded $3$-dimensional smooth Lie group and $\mathrm{SE}(3) = \mathbb{R}^3 \rtimes
  \mathrm{SO}(3)$ formalized as a $6$-dimensional semidirect-product Lie group acting smoothly and
  isometrically on $\mathbb{R}^3$. Empirical PyTorch training loops, benchmark plots, and
  experimental metrics in `experiments.tex` and `mathematical_formalism.tex` Section `Additional
  Numerical Results` are non-theorem experimental benchmarks outside theorem scope.
- **Clarifications**: Three minor statement discrepancies in the source preprint (the
  linear POD tangent reduction typo, positive semidefiniteness / spectral threshold assumption for
  Euclidean matrix symmetrization, and symplectic smooth embedding vs. global symplectomorphism in
  Lemma 3.1) are documented with formal counterexamples and sharp theorems in
  [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents | Source correspondence |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2507_15678/Defs.lean) | Core definitions & `@[simp]`/`_def` APIs for atlases, velocities, Riemannian gradients, retractions, MOR/MPG/GMG, SPD inertia, GeoHNN, SMG, and biorthogonal autoencoders | `background.tex`, `methodology.tex`, `mathematical_formalism.tex` |
| [ManifoldMechanics.lean](Papers/arxiv_2507_15678/ManifoldMechanics.lean) | Topological manifolds, Hausdorff separation, $\sigma$-compactness & subordinate smooth partitions of unity, maximal smooth atlases, $S^1$/$S^1\times S^1$/$\mathbb{R}^n$/$\mathbb{T}^n$ configuration spaces, derivations & $\dim T_p M = n$, curve velocities, $TM$ ($2n$-dim), coordinate frames, manifold IVPs, Riemannian gradient & retraction descent | `background.tex:4--31`, `mathematical_formalism.tex:1--179, 278--315` |
| [LieConfigSpaces.lean](Papers/arxiv_2507_15678/LieConfigSpaces.lean) | Embedded $3$-dimensional smooth Lie group $\mathrm{SO}(3)$, $6$-dimensional semidirect-product Lie group $\mathrm{SE}(3) = \mathbb{R}^3 \rtimes \mathrm{SO}(3)$, and smooth isometric rigid-body action on $\mathbb{R}^3$ | `background.tex:8--9`, `mathematical_formalism.tex:54` (Example A.6) |
| [LagrangianHamiltonian.lean](Papers/arxiv_2507_15678/LagrangianHamiltonian.lean) | Principle of stationary action, autonomous & forced Euler--Lagrange equations, energy conservation, Christoffel geodesic & matrix mechanical acceleration ODEs, Legendre trajectory equivalence, hyperregular mechanical Legendre diffeomorphism & dual Hamiltonian, $\omega = -d\theta$, $\iota_{X_H}\omega = dH$, Hamiltonian IVP conservation, and canonical Hamilton's equations | `background.tex:32--179`, `mathematical_formalism.tex:180--274` |
| [SymplecticNoether.lean](Papers/arxiv_2507_15678/SymplecticNoether.lean) | General regular/hyperregular Lagrangians, Cartan $2$-form $\omega_L$, Example A.21 fiber-Hessian IVP & quartic anharmonic witness, Liouville's theorem on symplectic manifolds / $T^*Q$ / $S^2$ / oscillators, and Lagrangian & symplectic moment-map Noether conservation laws | `introduction.tex:3, 5`, `background.tex:105--130`, `mathematical_formalism.tex:180--238` |
| [ManifoldReduction.lean](Papers/arxiv_2507_15678/ManifoldReduction.lean) | Solution sets, approximation distance, reduction map splitting, Exact Reproduction Theorem, linear POD & typo counterexample, Manifold Galerkin Projection (MPG), Generalized Manifold Galerkin (GMG), smooth `(0, 2)`-tensor & Riemannian pullbacks, and curved dimension-reducing witness ($1 < 2$) | `background.tex:180--337`, `mathematical_formalism.tex:317--395` |
| [SPDInertia.lean](Papers/arxiv_2507_15678/SPDInertia.lean) | SPD Euclidean symmetrization spectral threshold (`-λ_min < ε`) & negative-definite counterexample, Cholesky positivity & swelling effect vs. unit-det AIM geodesic, AIM congruence/inversion invariance, SPD exponential map geodesic & initial tangent velocity, and GeoHNN inertia, smoothness, Riemannian metric & Legendre duality | `methodology.tex:4--52` |
| [GeoHNN.lean](Papers/arxiv_2507_15678/GeoHNN.lean) | Symplectic pullback lemma & $T^*\mathbb{R}^1 \hookrightarrow T^*\mathbb{R}^2$ counterexample, SMG--GMG identification, SMG-ROM Hamiltonian vector field theorem & Euclidean matrix coordinate formula, multi-layer biorthogonal autoencoders, and concrete nonlinear reduced-order GeoHNN instantiation | `methodology.tex:53--109`, `mathematical_formalism.tex:397--429` |
| [Formalization Notes](#formalization-notes) | Formal statement discrepancies, sharp formulations, and compiling counterexamples | `background.tex:284`, `methodology.tex:10--12, 58--62`, `mathematical_formalism.tex:397--399` |

## Formalization Notes

This section records mathematical statement discrepancies and scope clarifications observed
while formalizing Aboussalah and Ed-dib, *GeoHNNs: Geometric Hamiltonian Neural Networks*
(`arXiv:2507.15678v1`).

1. **Typographical basepoint error in the linear POD tangent reduction formula**
   (`Project/Sections/background.tex:284`, Example 2.5):
   * **Compiled statement**: In the linear proper orthogonal decomposition example on
     $\mathcal{H} = \mathbb{R}^{2n}$ and $\check{\mathcal{H}} = \mathbb{R}^{2r}$, the tangent
     reduction map is written as
     $$R|_h(v) := W^\top h$$
     instead of acting linearly on the tangent vector $v$ as $R|_h(v) := W^\top v$.
   * **Formal counterexample**: In `Papers.arxiv_2507_15678.pod_literalTypo_not_tangent_projection`
     (`Papers/arxiv_2507_15678/ManifoldReduction.lean`), with $n = r = 1$ and $V = W = I_2$
     (satisfying $W^\top V = I_2$), the literal formula yields $R|_{\varphi(0)}(d\varphi|_0(e_0))
     = W^\top (V \cdot 0) = 0 \neq e_0$, contradicting the tangent projection identity
     $R|_{\varphi(\hat{h})} \circ d\varphi|_{\hat{h}} = \mathrm{id}$.
   * **Sharp formulation**: With the intended tangent action $R|_h(v) := W^\top v$
     (`podTangentReduction`), `pod_tangent_projection_iff_biorthogonal` proves that the tangent
     projection identity holds if and only if $W^\top V = I_{2r}$.

2. **Symmetrization requires positive semidefiniteness or spectral shift bound for SPD**
   (`Project/Sections/methodology.tex:10--12`):
   * **Compiled statement**: Section 3.1 writes that for an unconstrained predicted matrix $M$,
     "The predicted matrix is symmetrized as $M = \tfrac{1}{2}(M + M^\top) + \varepsilon I$, where
     $\varepsilon > 0$ ensures positive definiteness. Although this guarantees an SPD matrix..."
   * **Formal counterexample**: In `Papers.arxiv_2507_15678.not_posDef_symmetrizedInertia_counterexample`
     (`Papers/arxiv_2507_15678/SPDInertia.lean`), taking $M = -4 I_2$ and $\varepsilon = 1 > 0$ yields
     $\tfrac{1}{2}(M + M^\top) + \varepsilon I_2 = -3 I_2$, which is negative definite rather than
     positive definite.
   * **Sharp formulation**: `posDef_symmetrizedInertia_iff_minEigenvalue` (with sufficiency form
     `posDef_symmetrizedInertia_of_minEigenvalue_lt`) proves the exact spectral criterion:
     $\tfrac{1}{2}(A + A^\top) + \varepsilon I$ is positive definite if and only if
     $\varepsilon > -\lambda_{\min}(\tfrac{1}{2}(A + A^\top))$, while
     `posDef_symmetrizedInertia_of_posSemidef` establishes sufficiency for all $\varepsilon > 0$ when
     $\tfrac{1}{2}(A + A^\top)$ is positive semidefinite.

3. **Symplectic pullback embedding vs. global symplectomorphism onto $\mathcal{H}$**
   (`Project/Sections/methodology.tex:58--62` and `Project/Sections/mathematical_formalism.tex:397--399`):
   * **Compiled statement**: Lemma 3.1 (repeated as Lemma B.6 in the Appendix) states that for a symplectic
     manifold $(\mathcal{H}, \omega)$, a smooth manifold $\check{\mathcal{H}}$, and a smooth
     embedding $\varphi \in C^\infty(\check{\mathcal{H}}, \mathcal{H})$ with nondegenerate
     pullback $\check{\omega} := \varphi^*\omega$, "$\check{\omega}$ is a symplectic form,
     $(\check{\mathcal{H}}, \check{\omega})$ is a symplectic manifold, and $\varphi$ is a
     symplectomorphism" (and line 62 glosses "a diffeomorphism that preserves the symplectic form").
   * **Formal counterexample**: In `Papers.arxiv_2507_15678.not_surjective_symplecticEmbedding_cotangent`
     (`Papers/arxiv_2507_15678/GeoHNN.lean`), the canonical coordinate-slice map $\varphi : T^*\mathbb{R}^1 \to
     T^*\mathbb{R}^2$ between canonical cotangent symplectic manifolds is a smooth embedding whose
     pullback $\varphi^*\omega_2 = \omega_1$ is nondegenerate (hence symplectic), yet $\varphi$ is
     not surjective and admits no diffeomorphism $T^*\mathbb{R}^1 \simeq_{C^\infty} T^*\mathbb{R}^2$.
   * **Sharp formulation**: `isSymplectic_mpullback_of_isNondegenerate` proves that $\check{\omega}
     = \varphi^*\omega$ is closed and nondegenerate (making $(\check{\mathcal{H}}, \check{\omega})$
     a symplectic manifold and $\varphi$ a symplectic smooth embedding preserving $\omega$ on tangent
     spaces, hence a symplectomorphism onto its embedded submanifold $\varphi(\check{\mathcal{H}})$),
     while `isSymplectic_mpullback_diffeomorph` and `isSymplectomorphism_diffeomorph_mpullback`
     establish the global symplectomorphism conclusion when $\varphi$ is a diffeomorphism.
