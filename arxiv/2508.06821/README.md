# On a Novel Approach to Nonexpansive Mappings (`arXiv:2508.06821v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of Anish Banerjee, Hiranmoy Garai, Pratikshan Mondal, and Lakshmi Kanta Dey, *On a novel approach
to nonexpansive mappings* (`arXiv:2508.06821v1`).

## Source & Attribution

- **Title**: *On a novel approach to nonexpansive mappings*
- **Author(s)**: Anish Banerjee, Hiranmoy Garai, Pratikshan Mondal, Lakshmi Kanta Dey
- **Copyright**: Copyright © 2025 Anish Banerjee, Hiranmoy Garai, Pratikshan Mondal, Lakshmi Kanta Dey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.06821 (`arXiv:2508.06821v1`); arXiv math.FA (2025), submitted 2025-08-09
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, recalled contraction theorem, concrete example, and main fixed-point theorem in
`Paper.tex` (`arXiv:2508.06821v1`) is formalized under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
For `\label{T34}` (`Paper.tex`, lines 288–308), the literal orbit-subsequence conclusion does not
hold under the stated hypotheses and is disproved via a concrete counterexample on the closed unit
disk in $\mathbb{C}$ (`Papers.arxiv_2508_06821.theorem_3_4_counterexample`,
`Papers.arxiv_2508_06821.theorem_3_4_disproof`), while the proof-aligned existential fixed-point
theorem (`Papers.arxiv_2508_06821.theorem_3_4_repaired_of_isClosed`,
`Papers.arxiv_2508_06821.theorem_3_4_repaired`) and all other results in Sections 1–3 are
proved in full (see `## Formalization Notes` below):

- **Section 1 (Introduction)**: Petrov's (2023) triangle-perimeter contractions and period-2
  fixed-point characterization, and Bey--Petrov--Salimov's (2025)
  Edelstein triangle-perimeter contractions and subsequence fixed-point theorem.
- **Section 2 (Perimetric nonexpansive mappings)**: Normed characterization and containment of
  nonexpansive mappings, the $(\mathbb{R}^2, \|\cdot\|_1)$ separating example
  showing perimetric nonexpansiveness strictly extends nonexpansive and quasi-nonexpansive
  mappings, the fixed-point-free translation on $\mathbb{R}$, and
  the reflection on $[0, 1]^2 \subseteq (\mathbb{R}^2, \|\cdot\|_1)$.
- **Section 3 (Main Results)**: Automatic continuity, closedness of the
  fixed-point locus, Banach-space compact-convex fixed-point existence without
  prime-period-2 points, counterexample, disproof, and repaired existence theorem on
  compact convex sets in normed spaces, and Hilbert-space fixed-point existence on
  nonempty closed bounded convex sets.

## Section-to-Module Mapping

| Source item | Description | Lean declaration(s) |
| :--- | :--- | :--- |
| `\label{D11}` | Petrov triangle-perimeter contraction | `IsPetrovTrianglePerimeterContraction`, `trianglePerimeterContraction_eq_horizon`, `isPetrovTrianglePerimeterContraction_half`, `not_isPetrovTrianglePerimeterContraction_id` |
| `\label{T12}` | Petrov fixed-point equivalence (`\lvert M\rvert \ge 3`) | `petrov_fixedPoint_iff`, `theorem_1_2`, `theorem_1_2_petrov`, `theorem_1_2_intended_witness` |
| `\label{D13}` | Edelstein triangle-perimeter contraction | `edelsteinTrianglePerimeterContraction_def` |
| `\label{T14}` | Bey--Petrov--Salimov fixed-point theorem | `theorem_1_4`, `theorem_1_4_intended_witness` |
| `\label{D21}` | Perimetric nonexpansive mappings | `isPerimetricNonexpansive_normed_iff`, `isPerimetricNonexpansive_of_nonexpansive` |
| `\label{E22}` | Separating example on $(\mathbb{R}^2, \lVert\cdot\rVert_1)$ | `ex22Set`, `ex22Map`, `isPerimetricNonexpansiveOn_ex22Set`, `not_isNonexpansiveOn_ex22Set`, `not_isQuasiNonexpansiveOn_ex22Set`, `infinite_fixedPointsOn_ex22Set` |
| `\label{E23}` | Fixed-point-free map $x \mapsto x + 1$ on $\mathbb{R}$ | `ex23Map`, `isPerimetricNonexpansive_ex23Map`, `fixedPoints_ex23Map_eq_empty` |
| `\label{E24}` | Unique fixed point on $[0, 1]^2 \subseteq (\mathbb{R}^2, \lVert\cdot\rVert_1)$ | `ex24Set`, `ex24Map`, `isPerimetricNonexpansiveOn_ex24Set`, `existsUnique_fixedPt_ex24Set` |
| `\label{T31}` | Continuity of perimetric nonexpansive maps | `theorem_3_1`, `theorem_3_1_on` |
| `\label{T32}` | Closedness of fixed-point set | `theorem_3_2`, `theorem_3_2_on` |
| `\label{T33}` | Compact convex Banach fixed-point theorem & witness | `theorem_3_3`, `theorem_3_3_rclike`, `theorem_3_3_intended_witness` |
| `\label{T34}` | Normed compact convex counterexample, disproof & repair | `theorem_3_4_counterexample`, `theorem_3_4_disproof`, `theorem_3_4_repaired_of_isClosed`, `isClosed_sub_image_of_isCompact`, `theorem_3_4_repaired`, `theorem_3_4_repaired_rclike` |
| `\label{T35}` | Hilbert-space fixed-point theorem & witness | `theorem_3_5`, `theorem_3_5_rclike`, `theorem_3_5_intended_witness`, `theorem_3_5_weak_norm_drop_counterexample` |

Reusable infrastructure underlying these results is developed in
`PaperLib.Topology.FixedPoint.PerimetricNonexpansive`.

## Formalization Notes

### 1. Orbit-subsequence conclusion on compact convex domains (`\label{T34}`, `Paper.tex:288-308`, `arXiv:2508.06821v1`)

In Section 3 (`\label{T34}`, `Paper.tex:288-290`), the theorem states:

> Let $(X, \|\cdot\|)$ be a normed linear space and $K$ be a compact convex subset of $X$
> containing the null vector $\theta$. Let $T : K \to K$ be a perimetric nonexpansive mapping and
> $(I - T)K$ be a closed subset of $X$. If $T$ does not possess periodic points of prime period $2$
> and if there exists an $x \in X$ such that the sequence $\{T^n x\}$ has a convergent subsequence
> which converges to $\xi \in X$, then $\xi$ is a fixed point of $T$.

- **Counterexample and disproof**: As stated, the conclusion that the specific subsequential limit
  $\xi$ is a fixed point of $T$ does not follow from the hypotheses. Taking $X = \mathbb{C}$,
  $K = \overline{B}(0, 1) = \{z \in \mathbb{C} : |z| \le 1\}$, and $T(z) = i z$, $K$ is compact,
  convex, and contains $0$; $T$ is a linear isometry mapping $K$ into $K$, so $T$ is perimetric
  nonexpansive and $(I - T)K$ is compact (hence closed); $T(T(w)) = -w = w \implies w = 0$, so $T$
  has no periodic points of prime period $2$; and for $x = 1 \in K$, the subsequence $T^{4k}(1) = 1$
  converges to $\xi = 1 \in K$, yet $T(1) = i \ne 1$. Formalized in Lean under standard Lean
  axioms as `Papers.arxiv_2508_06821.theorem_3_4_counterexample` and
  `Papers.arxiv_2508_06821.theorem_3_4_disproof`.
- **Proof-aligned repair and downstream scope**: The proof in `Paper.tex:292-308` instead applies
  the closedness of $(I - T)K$ to fixed points $x_n \in K$ of the perturbed maps $T_n(z) = t_n T(z)$
  to obtain $\theta \in (I - T)K$, establishing fixed-point existence `∃ ξ ∈ K, IsFixedPt T ξ`.
  This existential conclusion is formalized in
  `Papers.arxiv_2508_06821.theorem_3_4_repaired_of_isClosed`, together with automatic closedness
  of $(I - T)K$ (`Papers.arxiv_2508_06821.isClosed_sub_image_of_isCompact`), the sharp
  fixed-point existence theorems (`Papers.arxiv_2508_06821.theorem_3_4_repaired` and
  `Papers.arxiv_2508_06821.theorem_3_4_repaired_rclike`), and the standing-hypothesis joint
  non-vacuity witness `Papers.arxiv_2508_06821.theorem_3_3_intended_witness`. No downstream
  results in `Paper.tex` depend on the literal orbit-subsequence statement of `\label{T34}`.

### 2. Weak-to-strong norm step in the Hilbert-space proof (`\label{T35}`, `Paper.tex:311-351`, `arXiv:2508.06821v1`)

The statement of `\label{T35}` (`Paper.tex:311-313`) holds under the
standard tacit convention that $K$ is nonempty (used at `Paper.tex:317` when choosing $x_0 \in K$)
and is proved in full in `Papers.arxiv_2508_06821.theorem_3_5` and
`Papers.arxiv_2508_06821.theorem_3_5_rclike`, with an infinite-dimensional non-vacuity witness on
$\ell^2(\mathbb{N})$ in `Papers.arxiv_2508_06821.theorem_3_5_intended_witness`. Two steps in the
written proof (`Paper.tex:315-351`) require care:

1. At `Paper.tex:320`, existence of a fixed point $u_n$ for $U_n(x) = (1 - s_n) x_0 + s_n T x$ is
   inferred from triangle-perimeter contraction and closedness of $K$ without checking that $U_n$
   has no periodic points of prime period $2$.
2. At `Paper.tex:344-346`, from
   $$\|u_{n_k} - Tp\| \le \|u_{n_k} - T u_{n_k}\| + \|u_{n_k} - p\| + \|p - u_{n_{k+1}}\| + \|u_{n_{k+1}} - u_{n_k}\|,$$
   the text passes to $\lim_{k \to \infty} \|u_{n_k} - Tp\| \le \lim_{k \to \infty} \|u_{n_k} - T u_{n_k}\| = 0$
   by dropping $\|u_{n_k} - p\|$, $\|p - u_{n_{k+1}}\|$, and $\|u_{n_{k+1}} - u_{n_k}\|$. In an
   infinite-dimensional Hilbert space, weak convergence $u_{n_k} \rightharpoonup p$ does not imply
   strong norm convergence $\|u_{n_k} - p\| \to 0$ or $\|u_{n_{k+1}} - u_{n_k}\| \to 0$, as
   illustrated by the orthonormal basis sequence in $\ell^2(\mathbb{N})$ formalized in
   `Papers.arxiv_2508_06821.theorem_3_5_weak_norm_drop_counterexample`.

In our formalization, `\label{T35}` is proved completely via convexity collapse of perimetric
nonexpansiveness to nonexpansiveness on convex subsets of normed spaces, followed by the
Browder--Göhde--Kirk fixed-point theorem.

## Build & Verify

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2508_06821'
```
