# Triangulated Categories Arising from $n$-Fold Matrix Factorizations (`arXiv:2511.21379v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yixia Zhang and Panyue Zhou, *"Triangulated categories arising from
$n$-fold matrix factorizations"* (`arXiv:2511.21379v1`).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Yixia Zhang and Panyue
Zhou, *"Triangulated categories arising from $n$-fold matrix factorizations"*
(`arXiv:2511.21379v1`, `ZZ1126.tex`) in Lean 4 under standard Lean
axioms, together with the corresponding counterexamples on genuine categorical carriers and the
amended statements proved in `Papers/arxiv-2511.21379/`.

### 1. Bottom-Right Entry of the Homotopy Cone-Isomorphism Matrices (Remark 3.6(2))

- **Source location**: Section 3, Remark 3.6(2) (`arXiv:2511.21379v1`, `ZZ1126.tex`,
  lines 774–801).
- **Note**: Given morphisms $f_1, f_2 : X \to Y$ in
  $\mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$ (for even $n \ge 2$) connected by a diagonal homotopy
  $s = (s^0, \dots, s^{n-1})$, Remark 3.6(2) displays the induced morphisms
  $\lambda : C_{f_1} \to C_{f_2}$ and $\lambda^{-1} : C_{f_2} \to C_{f_1}$ on
  $C_{f_i} = \Sigma X \oplus Y$ as componentwise $2 \times 2$ block matrices
  $\begin{bmatrix} 1 & 0 \\ s^j & 0 \end{bmatrix}$ and
  $\begin{bmatrix} 1 & 0 \\ -s^j & 0 \end{bmatrix}$, with $0$ in the bottom-right entry. With $0$
  in the bottom-right entry, $\lambda$ annihilates the $Y$ summand and therefore fails to define an
  isomorphism in $\mathrm{HFact}_{n}(\mathcal{A}, T, \omega)$ whenever $Y$ is non-contractible.
- **Counterexample in Lean**: `Papers.arxiv_2511_21379.NFoldFactorization.exists_remark36_printed_matrix_not_isIso`
  (`Papers/arxiv-2511.21379/RightTriangulated.lean`), constructed on
  $\mathcal{A} = \mathrm{ModuleCat}\,\mathbb{Q}$ with $T = \mathrm{Id}_{\mathcal{A}}$, $\omega = 0$,
  and $n = 2$.
- **Formalization**: Replacing the bottom-right entry with $1$
  ($\begin{bmatrix} 1 & 0 \\ \pm s^j & 1 \end{bmatrix}$) yields mutually inverse isomorphisms
  $C_{f_1} \cong C_{f_2}$ in $\mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$ and an isomorphism of
  mapping-cone sixtuples in $\mathrm{HFact}_{n}(\mathcal{A}, T, \omega)$, proved in
  `Papers.arxiv_2511_21379.NFoldFactorization.mappingConeIsoOfHomotopy`
  (`Papers/arxiv-2511.21379/MappingCone.lean`) and
  `Papers.arxiv_2511_21379.NFoldFactorization.standardConeRightTriangleIsoOfHomotopy`
  (`Papers/arxiv-2511.21379/RightTriangulated.lean`).

### 2. Number of $\theta^s$ Summands in Projective and Injective Characterizations for $n \ge 3$ (Lemmas 4.7 and 4.8)

- **Source location**: Section 4, Lemma 4.7 (`arXiv:2511.21379v1`,
  `ZZ1126.tex`, lines 1898–1905) and Lemma 4.8 (lines 1907–1915).
- **Note**: Lemma 4.7 states that an object $X \in \mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$
  is projective with respect to the componentwise exact structure $\tilde{\mathcal{E}}$ if and only
  if $X$ is a direct summand of $\theta^0(P^0) \oplus \theta^1(P^1)$ for projective objects
  $P^0, P^1 \in \mathcal{A}$, and Lemma 4.8 states the dual characterization for injective objects
  via $\theta^0(I^0) \oplus \theta^1(I^1)$. When $n = 2$, two summands suffice and the printed
  biconditionals hold (`componentwiseExact_isProjective_two_iff`,
  `componentwiseExact_isInjective_two_iff`). For $n \ge 3$, however, the differentials of
  $\theta^0(C_0) \oplus \theta^1(C_1)$ in degrees $1 \le j \le n - 2$ are isomorphisms, whereas
  general projective-injective objects in $\mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$ need not have
  invertible intermediate differentials.
- **Counterexample in Lean**: `Papers.arxiv_2511_21379.NFoldFactorization.exists_abelian_isFrobenius_not_retract_biprod`
  (`Papers/arxiv-2511.21379/Frobenius.lean`): on $\mathcal{A} = \mathrm{ModuleCat}\,\mathbb{Q}$ with
  its canonical abelian Frobenius exact structure, $T = \mathrm{Id}_{\mathcal{A}}$, $\omega = 0$,
  and $n = 3$, the object $\theta^2(\mathbb{Q})$ is both $\tilde{\mathcal{E}}$-projective and
  $\tilde{\mathcal{E}}$-injective yet is not a retract of $\theta^0(C_0) \oplus \theta^1(C_1)$ for
  any $C_0, C_1 \in \mathcal{A}$.
- **Formalization**: Extending $\theta^0, \theta^1$ to the full family of $n$ functors
  $\theta^s : \mathcal{A} \to \mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$ ($s \in \mathrm{Fin}\,n$,
  `Papers/arxiv-2511.21379/ShiftTheta.lean`) together with all $2n$ adjunctions
  $(\theta^s \dashv \mathrm{pr}^s)$, $(\mathrm{pr}^{n-1} \dashv \theta^0)$, and
  $(\mathrm{pr}^{s-1} \circ T \dashv \theta^s)$ (`Papers/arxiv-2511.21379/Adjunctions.lean`), we
  prove unconditional transfer of enough projectives and enough injectives
  (`enoughProjectives_componentwiseExact`, `enoughInjectives_componentwiseExact`) and characterize
  projective (resp. injective) objects for arbitrary $n \ge 1$ as retracts of
  $\bigoplus_{s \in \mathrm{Fin}\,n} \theta^s(P^s)$ (`componentwiseExact_isProjective_iff`,
  `componentwiseExact_isInjective_iff`, `componentwiseExact_isInjective_unconditional_iff`),
  specializing to $\theta^0 \oplus \theta^1$ at $n = 2$.

### 3. Exactness Compatibility of the Autoequivalence $T$ (Lemma 4.8, Theorem 4.9, and Corollary 4.10)

- **Source location**: Section 4, Lemma 4.8 (`arXiv:2511.21379v1`,
  `ZZ1126.tex`, lines 1907–1915), Theorem 4.9 (lines 1917–1927), and Corollary 4.10
  (lines 1929–1933).
- **Note**: Section 4 fixes an additive autoequivalence
  $T : \mathcal{A} \to \mathcal{A}$ (`ZZ1126.tex`, line 1427). Lemma 4.6 (line 1861)
  explicitly assumes that $T$ is an exact functor in order to deduce in Lemma 4.6(2) that
  $\theta^1(J)$ is $\tilde{\mathcal{E}}$-injective for $\mathcal{E}$-injective $J$. The statements
  of Lemma 4.8, Theorem 4.9, and Corollary 4.10 omit exactness of $T$ and $T^{-1}$ while invoking
  Lemma 4.6(2) in their proofs. On any Frobenius abelian category with its canonical exact
  structure, every additive autoequivalence is automatically conflation-exact, so no extra
  hypothesis is needed (`abelian_componentwiseExact_isFrobenius`,
  `abelian_componentwiseExact_stableIsTriangulated`). On general Quillen exact categories, however,
  an additive autoequivalence of the underlying additive category need not preserve the chosen exact
  structure $\mathcal{E}$ or its projective-injective objects.
- **Counterexample in Lean**: `Papers.arxiv_2511_21379.NFoldFactorization.exists_isFrobenius_not_isInjective_thetaOne`
  (`Papers/arxiv-2511.21379/Frobenius.lean`): on the product $H \times H$ of cochain-complex
  categories over $\mathrm{ModuleCat}\,\mathbb{Q}$ equipped with the product of the degreewise-split
  Frobenius exact structure and the split Frobenius exact structure under the coordinate-swap
  autoequivalence $T(X, Y) = (Y, X)$ with $\omega = 0$ and $n = 2$, the base exact category is
  Frobenius, yet there exists a projective-injective object $P$ for which $\theta^1(P)$ is not
  $\tilde{\mathcal{E}}$-injective and $(\mathrm{Fact}_2, \tilde{\mathcal{E}})$ is not Frobenius.
- **Formalization**: In `Papers/arxiv-2511.21379/Frobenius.lean`, we establish the sharp
  necessary-and-sufficient criterion `componentwiseExact_isFrobenius_iff` for $n \ge 2$ (Frobenius
  exactness holds if and only if both $T$ and $T^{-1}$ preserve $\mathcal{E}$-projective objects),
  the sufficient condition under conflation-exact $T$ and $T^{-1}$
  (`componentwiseExact_isFrobenius`, `componentwiseExact_stableIsTriangulated`,
  `componentwiseExact_stableIsTriangulated_of_exact`), and the unconditional abelian specialization
  (`abelian_componentwiseExact_isFrobenius`, `abelian_componentwiseExact_stableIsTriangulated`).

## Source & Attribution

- **Title**: *Triangulated categories arising from n-fold matrix factorizations*
- **Author(s)**: Yixia Zhang, Panyue Zhou
- **Copyright**: Copyright © 2025–2026 Yixia Zhang, Panyue Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.21379 (`arXiv:2511.21379`, formalized version `arXiv:2511.21379v1`); DOI: https://doi.org/10.1142/s0219498828500818; Journal of Algebra and Its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2511.21379v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, remark, lemma, theorem, and corollary of `arXiv:2511.21379v1`
(`ZZ1126.tex`) is formalized in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved
conjecture or preprint hypotheses.

- Reusable general theory of right triangulated categories in the sense of Beligiannis–Marmaridis
  (1994) and Assem–Beligiannis–Marmaridis (1998), including their equivalence with Mathlib's
  `Pretriangulated` / `IsTriangulated` when the suspension functor is an autoequivalence, is
  developed in `PaperLib/CategoryTheory/Triangulated/RightTriangulated.lean`.
- All paper-specific constructions, intermediate matrix homotopies, main theorems, counterexamples,
  and non-vacuity witnesses reside inside `namespace Papers.arxiv_2511_21379` under
  `Papers/arxiv-2511.21379/` and are exported via `Papers/arxiv-2511.21379.lean`.

## Module Map

| Module | Paper Coverage (`ZZ1126.tex`) | Highlights |
|:--- |:--- |:--- |
| `PaperLib/CategoryTheory/Triangulated/RightTriangulated.lean` | Sec. 3, Def. 3.4 | `CategoryTheory.RightTriangle`, `CategoryTheory.RightTriangulated`, axioms `(RTR1)`–`(RTR4)`, five-lemma, equivalence with `Pretriangulated` / `IsTriangulated` |
| `Papers/arxiv_2511_21379/Basic.lean` | Sec. 2, Def. 2.1, Rem. 2.2(1)–(3) | `NFoldFactorization`, additive category structure, componentwise isomorphisms, zero object, binary and finite biproducts |
| `Papers/arxiv_2511_21379/Homotopy.lean` | Sec. 2, Def. 2.3 | Diagonal homotopies `Homotopy`, `IsHomotopic`, `nullHomotopicIdeal`, homotopy category `NFoldHomotopyCategory` |
| `Papers/arxiv_2511_21379/Suspension.lean` | Sec. 3, Def. 3.1, Rem. 3.2(1)–(3) | Signed suspension `suspensionFunctor` and `homotopySuspensionFunctor` for even $n$ |
| `Papers/arxiv_2511_21379/MappingCone.lean` | Sec. 3, Def. 3.3, Rem. 3.6(2) | Mapping cone `mappingCone`, `coneInr`, `coneFst`, contractibility of $C_{\mathrm{Id}_X}$, `mappingConeIsoOfHomotopy` |
| `Papers/arxiv_2511_21379/RightTriangulated.lean` | Sec. 3, Def. 3.5, Rem. 3.6(1)–(2), Thm. 3.7 (label `the3.8`) | `Sixtuple`, `standardConeRightTriangle`, explicit rotation and $4 \times 4$ octahedral homotopies, `instRightTriangulatedNFoldHomotopyCategory` |
| `Papers/arxiv_2511_21379/RightRotation.lean` | Sec. 3, Cor. 3.8 (inverse suspension) | Right-rotation inverse suspension `invSuspensionFunctor`, `suspensionEquivalence`, `homotopySuspensionEquivalence` |
| `Papers/arxiv_2511_21379/Triangulated.lean` | Sec. 3, Rem. 3.2(3), Cor. 3.8 | Biproduct preservation, strict `Cat` automorphisms `homotopySuspensionCatIso`, `isTriangulated_nFoldHomotopyCategory`, curved Eisenbud $\mathbb{Q}[X]$ witness |
| `Papers/arxiv_2511_21379/ExactStructure.lean` | Sec. 4, Rem. 4.2, Lem. 4.3 (label `lem1`), Lem. 4.4 (label `lem2`) | Keller–Bühler `[E0']` characterization, componentwise kernels/cokernels, `instAbelian`, `componentwiseExact` |
| `Papers/arxiv_2511_21379/ShiftTheta.lean` | Sec. 4, Eqs. (4.1)–(4.6), $S$, $\theta^s$ | `omegaInv`, triangular and $\omega^{(-1)}$ identities, `shiftFunctor`, `thetaFunctor` for all $s \in \mathrm{Fin}\,n$ |
| `Papers/arxiv_2511_21379/Adjunctions.lean` | Sec. 4, Lem. 4.5 (label `lem3`) | Adjoint pairs `thetaAdjEval`, `evalLastAdjThetaZero`, `evalPrevCompFunctorAdjTheta`, `shiftCompEvalLastAdjThetaOne` |
| `Papers/arxiv_2511_21379/Frobenius.lean` | Sec. 4, Lem. 4.6–4.8, Thm. 4.9 (label `main2`), Cor. 4.10, Rem. 4.11(1)–(2) | Projectives/injectives in `componentwiseExact`, `componentwiseExact_isFrobenius`, `componentwiseExact_isFrobenius_iff`, `abelian_componentwiseExact_isFrobenius`, stable triangulated category, $S = \Sigma$ adjunction, counterexamples and curved witnesses |
