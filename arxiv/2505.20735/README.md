# Extended $\mathcal{O}$-operators, Novikov Yang–Baxter equations and post-Novikov algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, corollaries, and explicit examples of Jianfeng Yu and Yanyong Hong's preprint *Extended $\mathcal{O}$-operators, Novikov Yang-Baxter equations and post-Novikov algebras* (`arXiv:2505.20735v1`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During formalization of Jianfeng Yu and Yanyong Hong, *Extended $\mathcal{O}$-operators, Novikov Yang-Baxter equations and post-Novikov algebras* (`arXiv:2505.20735v1`, source file `Extended_O-operator-5-26-new.tex`), four statements were found to require minor corrections to hold as stated. Each item below cites the exact compiled location in `arXiv:2505.20735v1`, describes the discrepancy, identifies the compiling finite-dimensional $\mathbb{Q}$-counterexample satisfying all standing assumptions of the paper, and states the sharp amended theorem formalized in Lean 4.

---

### 1. Proposition 2.27 (Section 2.3, lines 1280–1295 of `arXiv:2505.20735v1`)

#### Note

The final equivalence of Proposition 2.27 states that for a balanced $A$-bimodule endomorphism $\beta : A \to A$, a linear map $T : A \to A$ is an extended $\mathcal{O}$-operator of weight $\lambda$ with extension $\beta$ of mass $(-1, 0)$ on $(A, \circ)$ associated to $(A, \circ, L_A, R_A)$ if and only if $T \pm \beta : A_\pm \to A$ are $\mathcal{O}$-operators of weight $1$ associated to $(A_\pm, \circ_\pm, L_A, R_A)$, where
$$x \circ_\pm y := \lambda x \circ y \mp 2 \beta(x) \circ y.$$
Expanding the weight-$1$ $\mathcal{O}$-operator equation for $T \pm \beta$ on $(A_\pm, \circ_\pm)$ produces an extra cross-term $\pm \lambda \beta(x \circ y)$:
$$(T \pm \beta)(x) \circ (T \pm \beta)(y) - (T \pm \beta)\bigl((T \pm \beta)(x) \circ y + x \circ (T \pm \beta)(y) + x \circ_\pm y\bigr) = 0$$
is equivalent to
$$T(x) \circ T(y) - T\bigl(T(x) \circ y + x \circ T(y) + \lambda x \circ y\bigr) = -\beta(x) \circ \beta(y) \pm \lambda \beta(x \circ y),$$
which is the extended $\mathcal{O}$-operator equation of mass $(-1, \pm \lambda)$ (matching Theorem 2.25(ii) directly above it), rather than mass $(-1, 0)$ when $\lambda \neq 0$.

#### Counterexample

In [`ExtendedOOperator.lean`](Papers/arxiv_2505_20735/ExtendedOOperator.lean) (`Papers.arxiv_2505_20735.counterexample_prop_cons_mass_neg_one_zero`), take the $1$-dimensional left Novikov algebra $A = \mathbb{Q}$ (ordinary rational multiplication), $\lambda = 1$, $\beta = \mathrm{id}$, and $T = 0$. All hypotheses of Proposition 2.27 hold, and $T + \beta = \mathrm{id}$ is a weight-$1$ $\mathcal{O}$-operator associated to $(A_+, \circ_+, L_A, R_A)$ (since $x \circ_+ y = x y - 2 x y = -x y$, giving $x y - (x y + x y - x y) = 0$), whereas the mass-$(-1, 0)$ equation fails at $x = y = 1$ ($0 \neq -1$).

#### Amended Statement

For any balanced $A$-bimodule endomorphism $\beta : A \to A$ and $\lambda \in R$:
- $T + \beta$ is a weight-$1$ $\mathcal{O}$-operator associated to $(A_+, \circ_+, L_A, R_A)$ if and only if $T$ is an extended $\mathcal{O}$-operator of weight $\lambda$ with extension $\beta$ of mass $(-1, \lambda)$ (`isExtendedOOperator_self_neg_one_pos_iff`).
- $T - \beta$ is a weight-$1$ $\mathcal{O}$-operator associated to $(A_-, \circ_-, L_A, R_A)$ if and only if $T$ is an extended $\mathcal{O}$-operator of weight $\lambda$ with extension $\beta$ of mass $(-1, -\lambda)$ (`isExtendedOOperator_self_neg_one_neg_iff`).

In particular, the literal mass-$(-1, 0)$ equivalence holds when $\lambda = 0$ (which is the case used in Corollary 2.29 and Section 3).

---

### 2. Proposition 3.13(ii), second bullet (Section 3.2, lines 2247–2251 of `arXiv:2505.20735v1`)

#### Note

In Proposition 3.13(ii), for a quadratic Novikov algebra $(A, \circ, \mathcal{B})$ with skew-adjoint $T : A \to A$ and self-adjoint balanced $A$-bimodule endomorphism $\beta : A \to A$, the main statement correctly establishes that $\check{\delta}_\pm = \check{\widetilde{T}} \pm \check{\widetilde{\beta}} \in A \otimes A$ satisfies the ENYBE of mass $\frac{\kappa + 1}{4}$ if and only if $T$ is an extended $\mathcal{O}$-operator of weight $0$ with extension $\beta$ of mass $(\kappa, 0)$.

However, the second bullet specializes this to $\kappa = 0$ and asserts that $\check{\delta}_\pm = \check{\widetilde{T}} \pm \check{\widetilde{\beta}}$ is a solution of the NYBE (mass $0$) if and only if $T$ is a Rota–Baxter operator of weight $0$. At $\kappa = 0$, the mass is $\frac{0 + 1}{4} = \frac{1}{4}$, not $0$, so $\check{\delta}_\pm$ satisfies the ENYBE of mass $\frac{1}{4}$ rather than the NYBE whenever the symmetric part $\check{\widetilde{\beta}}$ has a nonzero contribution to the ENYBE coboundary term. (To obtain a solution of the NYBE from a weight-$0$ Rota–Baxter operator $T$, one instead sets $\beta = 0$, giving the skew-symmetric tensor $\check{\widetilde{T}}$.)

#### Counterexample

In [`QuadraticENYBE.lean`](Papers/arxiv_2505_20735/QuadraticENYBE.lean) (`Papers.arxiv_2505_20735.counterexample_prop_dual_exo_kappa_zero_nybe`), take the $3$-dimensional quadratic left Novikov $\mathbb{Q}$-algebra `QuadNovikov3 ℚ` (`PaperLib.Algebra.NonAssociative.Novikov.Quadratic`) with its invariant nondegenerate symmetric bilinear form $\mathcal{B}$, $T = 0$ (skew-adjoint weight-$0$ Rota–Baxter operator), and $\beta = \mathrm{id}$ (self-adjoint balanced $A$-bimodule endomorphism). Both $\check{\widetilde{T}} \pm \check{\widetilde{\beta}} = \pm \check{\varphi^{-1}}$ satisfy the ENYBE of mass $\frac{1}{4}$, while neither satisfies the NYBE.

#### Amended Statement

Under the hypotheses of Proposition 3.13(ii):
- At $\kappa = 0$, $\check{\widetilde{T}} \pm \check{\widetilde{\beta}}$ is a solution of the ENYBE of mass $\frac{1}{4}$ if and only if $T$ is a Rota–Baxter operator of weight $0$ (`isENYBESolution_quarter_quadDualTensor_add_iff`, `isENYBESolution_quarter_quadDualTensor_sub_iff`).
- Setting $\beta = 0$, the skew-symmetric tensor $\check{\widetilde{T}}$ is a solution of the NYBE if and only if $T$ is a Rota–Baxter operator of weight $0$ (`isNYBESolution_quadDualTensor_iff_isRotaBaxter_zero`).

---

### 3. Corollary 3.17(ii)(b) (Section 3.3, line 2652 of `arXiv:2505.20735v1`)

#### Note

Corollary 3.17(ii)(b) asserts that a linear map $T : A \to A$ is a Rota–Baxter operator of weight $\lambda \neq 0$ if and only if both
$$r_+ = \frac{2}{\lambda}\bigl(\check{\mathcal{T}} - \tau(\check{\mathcal{T}})\bigr) + 2\check{\mathrm{id}} \qquad\text{and}\qquad r_-^{\text{lit}} = \frac{2}{\lambda}\bigl(\check{\mathcal{T}} - \tau(\check{\mathcal{T}})\bigr) - 2\check{\mathrm{id}}$$
are solutions of the NYBE in $\widetilde{A} = A \ltimes_{L_{A,\star}^*,-R_A^*} A^*$.

By Corollary 2.29, $T$ is a Rota–Baxter operator of weight $\lambda \neq 0$ if and only if $\alpha = \frac{2}{\lambda} T + \mathrm{id}$ is a Baxter operator (extended $\mathcal{O}$-operator of weight $0$, extension $\mathrm{id}$, mass $(-1, 0)$). Applying Corollary 3.17(ii)(a) to $\alpha$ yields the two NYBE solutions
$$\check{\widetilde{\alpha}}_- + \check{\mathrm{id}}_+ = \frac{2}{\lambda}\bigl(\check{\mathcal{T}} - \tau(\check{\mathcal{T}})\bigr) + 2\check{\mathrm{id}}, \qquad \check{\widetilde{\alpha}}_- - \check{\mathrm{id}}_+ = \frac{2}{\lambda}\bigl(\check{\mathcal{T}} - \tau(\check{\mathcal{T}})\bigr) - 2\tau(\check{\mathrm{id}}).$$
In the second tensor, $(\check{\mathrm{id}} - \tau(\check{\mathrm{id}})) - (\check{\mathrm{id}} + \tau(\check{\mathrm{id}})) = -2\tau(\check{\mathrm{id}})$, not $-2\check{\mathrm{id}}$. In fact, $r_-^{\text{lit}}$ is a solution of the NYBE if and only if $T$ is a Rota–Baxter operator of weight $-\lambda$ (rather than $\lambda$).

#### Counterexample

In [`SemidirectENYBE.lean`](Papers/arxiv_2505_20735/SemidirectENYBE.lean) (`Papers.arxiv_2505_20735.counterexample_cor_gN_minus_two_id`), take $A = \mathbb{Q}$, $\lambda = 1$, and $T = -\mathrm{id}$. Then $T$ is a Rota–Baxter operator of weight $1$ on $\mathbb{Q}$ (since $(-x)(-y) - (-((-x)y + x(-y) + xy)) = xy - xy = 0$), yet $\frac{2}{1}(\check{\mathcal{T}} - \tau(\check{\mathcal{T}})) - 2\check{\mathrm{id}} = -2\check{\mathrm{id}}$ fails to solve the NYBE in $\mathbb{Q} \ltimes_{L_{\mathbb{Q},\star}^*, -R_{\mathbb{Q}}^*} \mathbb{Q}^*$.

#### Amended Statement

For $\lambda \neq 0$ (over a field $K$ with $2 \neq 0$), a linear map $T : A \to A$ is a Rota–Baxter operator of weight $\lambda$ if and only if both
$$\frac{2}{\lambda}\bigl(\check{\mathcal{T}} - \tau(\check{\mathcal{T}})\bigr) + 2\check{\mathrm{id}} \qquad\text{and}\qquad \frac{2}{\lambda}\bigl(\check{\mathcal{T}} - \tau(\check{\mathcal{T}})\bigr) - 2\tau(\check{\mathrm{id}})$$
are solutions of the NYBE in $A \ltimes_{L_{A,\star}^*,-R_A^*} A^*$ (`isRotaBaxterOperator_iff_isNYBESolution_coadjoint_repaired`; individual equivalences in `isRotaBaxterOperator_iff_isNYBESolution_coadjoint_add_two_id` and `isRotaBaxterOperator_iff_isNYBESolution_coadjoint_sub_two_swap_id`; the literal second tensor is characterized as weight $-\lambda$ in `isRotaBaxterOperator_neg_iff_isNYBESolution_coadjoint_sub_two_id`).

---

### 4. Corollary 4.9(i) and (i)(a) (Section 4, lines 2988–3014 of `arXiv:2505.20735v1`)

#### Note

In Corollary 4.9(i), let $(M, \cdot, l_A, r_A)$ be an $A$-bimodule Novikov algebra and suppose $\alpha : M \to A$ is an extended $\mathcal{O}$-operator of weight $\lambda$ with extension $\beta : M \to A$ of mass $(\kappa, \mu)$. The corollary states that $\check{\widetilde{\alpha}}_- = \check{\widetilde{\alpha}} - \tau(\check{\widetilde{\alpha}})$ is a skew-symmetric solution of the GNYBE in $\widetilde{A} = A \ltimes_{l_{A,\star}^*,-r_A^*} M^*$ if and only if the six equations `\label{Goper cor-a1}`–`\label{Goper cor-a6}` (lines 2993–3008, involving only $\lambda$ and $\alpha$) hold, and concludes in (i)(a) that when $\lambda = 0$, $\check{\widetilde{\alpha}}_-$ is always a skew-symmetric solution of the GNYBE.

In Theorem 4.8, substituting $B_\alpha(u, v) = \lambda \alpha(u \cdot v) + \kappa \beta(u) \circ \beta(v) + \mu \beta(u \cdot v)$ into the six generalized $\mathcal{O}$-operator equations yields:
- all six equations vanish identically for $\kappa \beta(u) \circ \beta(v)$ (using balancedness and $A$-invariance of mass $\kappa$);
- the first, second, fourth, and sixth equations vanish identically for $\mu \beta(u \cdot v)$ (using balancedness and equivalence of mass $\mu$), **but** the third and fifth equations for $\mu \beta(u \cdot v)$ require $\beta$ to be $A$-invariant of mass $\mu$, i.e.,
$$\mu \beta(l_A(x) v) = \mu (x \circ \beta(v)) \qquad\text{and}\qquad \mu \beta(r_A(x) v) = \mu (\beta(v) \circ x) \qquad (x \in A, v \in M).$$

When $\kappa \neq 0$ (over a field), $A$-invariance of mass $\kappa$ implies that $\beta$ is an $A$-bimodule homomorphism, so $A$-invariance of mass $\mu$ holds automatically; it also holds trivially when $\mu = 0$. However, when $\kappa = 0$ and $\mu \neq 0$, Definition 2.19 only requires $A$-invariance of mass $\kappa = 0$ (which is vacuous), leaving the third and fifth GNYBE equations unsatisfied in general even at $\lambda = 0$.

#### Counterexample

In [`GeneralizedNYBE.lean`](Papers/arxiv_2505_20735/GeneralizedNYBE.lean) (`Papers.arxiv_2505_20735.counterexample_cor_goper_kappa_zero_mu_nonzero`), take $A = \mathbb{Q}$, $M = \mathbb{Q}$ (both with ordinary multiplication), zero bimodule actions $l_A = 0$ and $r_A = 0$, $\alpha = \beta = \mathrm{id}$, $\lambda = 0$, $\kappa = 0$, and $\mu = 1$. Then $(M, \cdot, 0, 0)$ is an $A$-bimodule Novikov algebra, $\beta$ is balanced, $A$-invariant of mass $\kappa = 0$, and equivalent of mass $\mu = 1$, and $\alpha$ satisfies the extended $\mathcal{O}$-operator equation of weight $0$ and mass $(0, 1)$ (since $xy - 0 = 0 + 0 + xy$), and all six equations for $\lambda = 0$ hold trivially. Yet $\beta$ is not $A$-invariant of mass $\mu = 1$, and $\check{\widetilde{\alpha}}_-$ fails to be a solution of the GNYBE in $\mathbb{Q} \ltimes_{0, 0} \mathbb{Q}^*$.

#### Amended Statement

Under the hypotheses of Corollary 4.9(i), assuming additionally that $\beta$ is $A$-invariant of mass $\mu$ (which holds automatically whenever $\kappa \neq 0$ or $\mu = 0$):
- $\check{\widetilde{\alpha}}_-$ is a skew-symmetric solution of the GNYBE in $A \ltimes_{l_{A,\star}^*,-r_A^*} M^*$ if and only if the six equations `\label{Goper cor-a1}`–`\label{Goper cor-a6}` hold (`isGNYBESolution_semidirectLiftSkewTensor_of_isExtendedOOperator_iff`; automatic $\kappa \neq 0 \lor \mu = 0$ version in `isGNYBESolution_semidirectLiftSkewTensor_of_isExtendedOOperator_iff_of_ne_zero_or_eq_zero`).
- When $\lambda = 0$ (and $\beta$ is $A$-invariant of mass $\mu$), $\check{\widetilde{\alpha}}_-$ is a skew-symmetric solution of the GNYBE (`isGNYBESolution_semidirectLiftSkewTensor_of_isExtendedOOperator_zero_weight`).
- Parts (i)(b), (ii), and (iii) hold verbatim without extra hypotheses (since $\beta = 0$ or $(\kappa, \mu) = (0, 0)$ in (i)(b), the product on $V$ is trivial in (ii), and $\beta = \mathrm{id}$ is an $A$-bimodule homomorphism in (iii)).

## Source & Attribution

- **Title**: *Extended $\mathcal{O}$-operators, Novikov Yang-Baxter equations and post-Novikov algebras*
- **Author(s)**: Jianfeng Yu, Yanyong Hong
- **Copyright**: Copyright © 2025 Jianfeng Yu, Yanyong Hong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.20735 (`arXiv:2505.20735v1`); arXiv math.RA (2025-05-27)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled mathematical results in Sections 2, 3, and 4 of `arXiv:2505.20735v1` (`Extended_O-operator-5-26-new.tex`, excluding `\delete{...}` / `\zhushi{...}` / commented-out draft passages) are formalized, including the cited Hong–Bai–Guo (2023) Lemma 3.21 duality theorem used in Section 4.
- **Generalizations**: Many algebraic identities in Sections 2–4 hold over an arbitrary commutative ring $R$ (or any field $K$ with $2 \neq 0$, and in several skew-symmetric results over an arbitrary field $K$ without characteristic restrictions), rather than requiring $\mathrm{char}(K) = 0$.
- **Discrepancies & Repairs**: Four statements in `arXiv:2505.20735v1` (Proposition 2.27, Proposition 3.13(ii), Corollary 3.17(ii)(b), and Corollary 4.9(i)/(i)(a)) admit finite-dimensional $\mathbb{Q}$-counterexamples as literally written. Each is documented with a compiling Lean counterexample and a sharp amended theorem in `## Formalization Notes`.

## Shared Carriers (`PaperLib`)

All paper definitions and theorems are stated on canonical shared left Novikov algebra carriers:

- `PaperLib.Algebra.NonAssoc.Novikov` — `LeftNovikovRing`, `LeftNovikovAlgebra`, `GelfandDorfman`.
- `PaperLib.Algebra.NonAssociative.Novikov.Bimodule` — bimodules (`IsBimodule`), bimodule homomorphisms (`IsBimoduleHom`), bimodule Novikov algebras (`IsBimoduleAlgebra`), semidirect products (`SemidirectAlg`, `BimoduleSemidirect`, `DualBimoduleSemidirect`, `CoadjointSemidirect`), dual representations (`dualRep`), $\mathcal{O}$-operators (`IsOOperator`, `IsBimoduleOOperator`), Rota–Baxter operators (`IsRotaBaxterOperator`), and descendant Novikov products (`OOperatorDescendant`) (covering Section 2.1 and Section 2.2 Definitions 2.1–2.11).
- `PaperLib.Algebra.NonAssociative.Novikov.Quadratic` — invariant and quadratic bilinear forms (`IsInvariantBilinForm`, `IsQuadraticBilinForm`, `IsUnimodularQuadraticBilinForm`), induced bimodule isomorphism `toDualEquiv`, self-/skew-adjoint endomorphisms (`IsSelfAdjointEnd`, `IsSkewAdjointEnd`), and a concrete 3-dimensional quadratic Novikov algebra `QuadNovikov3` (covering Section 3.2 Definition 3.11).
- `PaperLib.Algebra.NonAssociative.Novikov.YangBaxter` — $2$-tensor transposition (`tensorSwap`), symmetric/skew-symmetric tensors (`IsSymmTensor`, `IsSkewSymmTensor`), dual-hom correspondence (`tensorToHom`, `tensorEquivDualHom`), leg multiplications, the Novikov Yang–Baxter equation (`nybeTensor`, `IsNYBESolution`), invariant $2$-tensors (`novikovCoboundary`, `IsInvariantTensor`), the coboundary dual algebra (`coboundaryDualMul`, `CoboundaryDualAlg`), and the generalized Novikov Yang–Baxter equation (`gnybeTensor1`, `gnybeTensor2`, `IsGNYBESolution`) (covering Section 3.1 Definition 3.1 / Proposition 3.2 and Section 4 Definition 4.1).

## Section-to-Module Mapping

All paper-specific declarations are exported via [`Papers/arxiv_2505_20735.lean`](Papers/arxiv_2505_20735/) inside `namespace Papers.arxiv_2505_20735`.

| Paper Section (`arXiv:2505.20735v1`) | Source Results | Lean Module |
|:--- |:--- |:--- |
| Section 2.1 | Defs 2.1–2.3, Rmks 2.4, 2.6, 2.8, Props 2.5, 2.7 | `PaperLib.Algebra.NonAssociative.Novikov.Bimodule` |
| Section 2.2 | Defs 2.9–2.12, Rmks 2.10–2.11, 2.13, Lem 2.15, Thm 2.16, Cors 2.17–2.18 | [`PostNovikov.lean`](Papers/arxiv_2505_20735/PostNovikov.lean) |
| Section 2.2 & 2.3 | Props 2.14, 2.30 (commutative dendriform trialgebras with derivations; Baxter Novikov algebras $\to$ post-Novikov algebras) | [`PostNovikovTrialgebra.lean`](Papers/arxiv_2505_20735/PostNovikovTrialgebra.lean) |
| Section 2.3 | Def 2.19, Rmks 2.20, 2.22, Props 2.21, 2.27 (+ Note 1), Cors 2.23, 2.26, 2.29, Thms 2.24–2.25, Ex 2.28 (`BaiMeng2D`) | [`ExtendedOOperator.lean`](Papers/arxiv_2505_20735/ExtendedOOperator.lean) |
| Section 3.1 | Defs 3.1, 3.6, Prop 3.2, Rmks 3.7, 3.9, Lems 3.3–3.4, Thm 3.5, Cors 3.8, 3.10 | [`TensorENYBE.lean`](Papers/arxiv_2505_20735/TensorENYBE.lean) |
| Section 3.2 | Def 3.11, Lem 3.12, Prop 3.13 (+ Note 2), Cor 3.14 | [`QuadraticENYBE.lean`](Papers/arxiv_2505_20735/QuadraticENYBE.lean) |
| Section 3.3 | Dual semidirect-product embedding, Lem 3.15, Thm 3.16 | [`SemidirectEmbedding.lean`](Papers/arxiv_2505_20735/SemidirectEmbedding.lean) |
| Section 3.3 | Cor 3.17 (+ Note 3) & `BaiMeng2D` non-skew NYBE witness | [`SemidirectENYBE.lean`](Papers/arxiv_2505_20735/SemidirectENYBE.lean) |
| Section 4 (Rmk 4.2) | Def 4.1, Hong–Bai–Guo (2023) Lemma 3.21 (GNYBE $\iff$ coboundary dual left Novikov) | [`GNYBEDuality.lean`](Papers/arxiv_2505_20735/GNYBEDuality.lean) |
| Section 4 | Lem 4.3, Cors 4.4, 4.6, 4.9 (+ Note 4), Props 4.5, 4.7, Thm 4.8 | [`GeneralizedNYBE.lean`](Papers/arxiv_2505_20735/GeneralizedNYBE.lean) |

## Verification

Build the full formalization with:

```bash
lake build
```
