# Modules Determined by Their Newton Polytopes (`arXiv:2501.07310`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peigen Cao, *"Modules determined by their Newton polytopes"*
(`arXiv:2501.07310`), proving that indecomposable $\tau$-rigid modules and left finite bricks
over a finite-dimensional basic algebra $A$ over an arbitrary field $K$ are uniquely determined up
to isomorphism by the Newton polytopes spanned by the dimension vectors of their quotient modules.

## Formalization Notes

### 1. Unweighted $\delta$-Vector Semistability Over Non-Splitting Fields

- **Source location**: `main.tex`, Section 3, Lemma 3.1 (ii)
  (lines 386–387), `arXiv:2501.07310`.
- **Statement in source**: For a finite-dimensional basic algebra $A$ over an arbitrary field $K$,
  a basic $\tau$-tilting pair $(M, P)$ in $\mathrm{mod}\,A$, and $\delta = \delta_{(M,P)}$, the lemma
  states $\mathrm{Fac}\,M = \overline{\mathcal{T}}_\delta$, where
  $$\overline{\mathcal{T}}_\delta = \bigl\{\, N \in \mathrm{mod}\,A \;\big|\;
  \text{for any quotient module } X \text{ of } N,\; \langle \delta, \underline{\dim}(X) \rangle \ge 0 \,\bigr\}.$$
- **Note**: Over an arbitrary (possibly non-splitting) base field $K$, let
  $S_1, \dots, S_n$ be a complete irredundant set of simple right $A$-modules and set
  $d_i := \dim_K \mathrm{End}_A(S_i) \ge 1$. Asai's $\delta$-vector pairing formula
  (Proposition 3.11 of S. Asai, *Semibricks*, Int. Math. Res. Not. 2020, no. 16, 4993–5054) is
  $$\dim_K \mathrm{Hom}_A(M, X) - \dim_K \mathrm{Hom}_A(X, \tau M) - \dim_K \mathrm{Hom}_A(P, X)
  = \sum_{i=1}^n \delta_{(M,P), i}\, d_i\, [X : S_i],$$
  so $\mathrm{Fac}\,M$ equals the weighted semistable torsion class
  $$\overline{\mathcal{T}}_{\delta, d} = \bigl\{\, N \in \mathrm{mod}\,A \;\big|\;
  \text{for any quotient module } X \text{ of } N,\;
  \sum_{i=1}^n \delta_i\, d_i\, [X : S_i] \ge 0 \,\bigr\}.$$
  When $K$ is algebraically closed (or more generally whenever $d_1 = \cdots = d_n$), the scalar
  factor $d_i$ is independent of $i$ and $\overline{\mathcal{T}}_{\delta, d} = \overline{\mathcal{T}}_\delta$.
  Over a non-splitting field where the simple endomorphism dimensions $d_i$ differ, the unweighted
  equality $\mathrm{Fac}\,M = \overline{\mathcal{T}}_\delta$ need not hold.
- **Lean counterexample**: Formalized in `Papers/arxiv_2501_07310/ErrataAlgebra.lean` and
  `Papers/arxiv_2501_07310/ErrataCounterexample.lean` as
  `Papers.arxiv_2501_07310.not_facClass_eq_unweighted_semistable_of_nonSplit`. Take $K = \mathbb{R}$
  and the 5-dimensional upper-triangular basic $\mathbb{R}$-algebra
  $$A = \begin{pmatrix} \mathbb{R} & \mathbb{C} \\ 0 & \mathbb{C} \end{pmatrix}$$
  (`TriRealComplex`), which has two simple right modules $S_1 = \mathbb{R}$ ($d_1 = 1$) and
  $S_2 = \mathbb{C}$ ($d_2 = 2$) and indecomposable projectives $P_1, P_2$ fitting into
  $0 \to S_2 \to P_1 \to S_1 \to 0$ with $P_2 \cong S_2$. Let $U$ be the 4-dimensional brick
  given by the cokernel of the generic map $P_2 \to P_1^2$ and set $M = U \oplus S_1$. Then $(M, 0)$
  is a basic $\tau$-tilting pair with $\delta_{(M,0)} = (3, -2)$. Every morphism from $U$ or $S_1$
  into $P_1$ vanishes, so $P_1 \notin \mathrm{Fac}\,M$; however, the quotient modules of
  $P_1$ up to isomorphism are $P_1$ ($\underline{\dim} = (1, 1)$), $S_1$ ($\underline{\dim} = (1, 0)$),
  and $0$ ($\underline{\dim} = (0, 0)$), which have unweighted pairings
  $3 \cdot 1 + (-2) \cdot 1 = 1 \ge 0$, $3 \cdot 1 + (-2) \cdot 0 = 3 \ge 0$, and $0 \ge 0$,
  respectively.
- **Amended statement and downstream impact**: Both the general weighted equality
  $\mathrm{Fac}\,M = \overline{\mathcal{T}}_{\delta, d}$ over an arbitrary field $K$
  (`ModuleCat.facClass_eq_weightedSemistableTorsionClass`) and the unweighted equality
  $\mathrm{Fac}\,M = \overline{\mathcal{T}}_\delta$ when $d_1 = \cdots = d_n$ or $K$ is
  algebraically closed (`ModuleCat.facClass_eq_semistableTorsionClass_of_equal_endSimpleDim`,
  `ModuleCat.facClass_eq_semistableTorsionClass_of_isAlgClosed`) are proved in
  `PaperLib/RepresentationTheory/TauTilting/Stability.lean`. Theorem 3.2 (parts (i)–(v)) and
  Corollary 3.3 of `arXiv:2501.07310` hold unconditionally over any field $K$, since
  $\mathcal{N}(U) = \mathcal{N}(V)$ implies $U \in \overline{\mathcal{T}}_{\delta, d} \iff
  V \in \overline{\mathcal{T}}_{\delta, d}$ for every weight vector $d$.

## Source & Attribution

- **Title**: *Modules determined by their Newton polytopes*
- **Author(s)**: Peigen Cao
- **Copyright**: Copyright © 2026 Peigen Cao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.07310 (`arXiv:2501.07310v2`); DOI: https://doi.org/10.1016/j.jpaa.2026.108310; Journal of Pure and Applied Algebra
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) over an arbitrary field $K$ and a finite-dimensional basic $K$-algebra $A$ (with
finitely generated right $A$-modules modeled as finite-dimensional left $A^{\mathrm{op}}$-modules):

- **Main results (`Papers/arxiv_2501_07310/Main.lean`)**: Formalizes Theorem 1.6 / Theorem 3.2
  (parts (i)–(v)) and Corollary 1.7 / Corollary 3.3, together with the joint intended-domain
  witness on the preprojective algebra $\Pi_{\mathbb{Q}}(A_2)$.
- **Examples and Newton polytopes (`Papers/arxiv_2501_07310/Defs.lean`, `Examples.lean`)**:
  Formalizes Newton polytopes $\mathcal{N}(U) \subseteq \mathbb{R}^n$, recovery of dimension
  vectors from Newton polytopes, inner-product pairing transfer, and Example 1.2 for the
  preprojective algebra $\Pi_K(A_2)$.
- **Semistability discrepancy note (`Papers/arxiv_2501_07310/ErrataAlgebra.lean`,
  `ErrataCounterexample.lean`, [Formalization Notes](#formalization-notes))**: Over an arbitrary (possibly non-splitting) field $K$,
  Asai's identity identifies $\mathrm{Fac}\,M$ with the weighted semistable torsion class
  $\overline{\mathcal{T}}_{\delta, d}$ weighted by $d_i = \dim_K \mathrm{End}_A(S_i)$, which
  coincides with the unweighted class $\overline{\mathcal{T}}_\delta$ when $d_1 = \cdots = d_n$ (in
  particular when $K$ is algebraically closed). `ErrataCounterexample.lean` exhibits an explicit
  5-dimensional basic $\mathbb{R}$-algebra where unweighted $\mathrm{Fac}\,M = \overline{\mathcal{T}}_\delta$
  fails while Theorem 3.2 (i)–(v) and Corollary 3.3 continue to hold unconditionally.

## Paper-to-Lean Module Map

| Paper location (`arXiv:2501.07310`) | Mathematical content | Lean module |
|:--- |:--- |:--- |
| Section 1, Theorem 1.1 | Gabriel's theorem for path algebras of Dynkin quivers (background motivation) | *(omitted; background motivation not imported into `Papers/arxiv_2501_07310`)* |
| Section 1, Example 1.2 & p. 2 | Preprojective algebra $\Pi_K(A_2)$: $\underline{\dim}(P_1) = \underline{\dim}(P_2) = (1, 1)$, $P_1 \not\cong P_2$, $\mathcal{N}(P_1) \neq \mathcal{N}(P_2)$ | `Papers/arxiv_2501_07310/Examples.lean` |
| Section 1, Definitions 1.3, 1.5 & p. 2 | Newton polytope $\mathcal{N}(U)$, dimension-vector recovery, left finite modules | `Papers/arxiv_2501_07310/Defs.lean`, `PaperLib/RepresentationTheory/TauTilting/Basic.lean` |
| Section 2, Definition 2.1 & $\delta$-/$g$-vectors | $\tau$-rigid modules/pairs, $\tau$-tilting pairs, $\delta$-vectors, $g$-vectors | `PaperLib/RepresentationTheory/TauTilting/Basic.lean`, `Pair.lean` |
| Section 2, Theorem 2.2 | Adachi–Iyama–Reiten bijection between basic $\tau$-tilting pairs and functorially finite torsion classes | `PaperLib/RepresentationTheory/TauTilting/Bijection.lean` |
| Section 2, Proposition 2.3 | Bongartz completion and interval characterization $\mathrm{Fac}\,U \subseteq \mathrm{Fac}\,M \subseteq {}^\bot(\tau U) \cap Q^\bot$ | `PaperLib/RepresentationTheory/TauTilting/Bongartz.lean` |
| Section 2, Theorem 2.5 | Demonet–Iyama–Jasso brick–$\tau$-rigid correspondence | `PaperLib/RepresentationTheory/TauTilting/Correspondence.lean` |
| Section 2, Definition 2.6 & Theorem 2.7 | $\tau$-tilting finite algebras and Demonet–Iyama–Jasso Theorem 4.2 | `PaperLib/RepresentationTheory/TauTilting/Correspondence.lean` |
| Section 3, Lemma 3.1 (i)–(ii) | Semistable torsion classes $\overline{\mathcal{T}}_\delta$ and Asai's $\delta$-vector identity (weighted and splitting-field forms) | `PaperLib/RepresentationTheory/TauTilting/Stability.lean` |
| Section 3, Lemma 3.1 (ii) (non-splitting note) | 5-dimensional triangular $\mathbb{R}$-algebra counterexample to unweighted $\mathrm{Fac}\,M = \overline{\mathcal{T}}_\delta$ | `Papers/arxiv_2501_07310/ErrataAlgebra.lean`, `ErrataCounterexample.lean` |
| Section 3, Theorem 3.2 (i)–(v) & Corollary 3.3 | Main Newton polytope determination theorems and $\tau$-tilting finite corollary | `Papers/arxiv_2501_07310/Main.lean` |
