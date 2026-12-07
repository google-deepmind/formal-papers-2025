# Characterization of Regularity via Variational Stability of Alternating Projection Sequences

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **F. Battistoni, A. Daniilidis, C. A. De Bernardi, and E. Miglierina**,
*"Characterization of regularity via variational stability of alternating projection sequences"*
(`arXiv:2511.07953`).

## Formalization Notes

The notes below record one mathematical refinement identified while formalizing F. Battistoni,
A. Daniilidis, C. A. De Bernardi, and E. Miglierina, *"Characterization of regularity via
variational stability of alternating projection sequences"*, `arXiv:2511.07953`
(`alternatingBDDM-arxivmay2026.tex`, dated 2026-05-04).

All other results in the paper — including **Corollary 1.3**,
**Fact 2.3**, **Fact 2.4**, **Fact 2.5**, **Theorem 2.7**,
**Lemma 3.1**, **Lemma 3.2**,
**Lemma 3.3**, **Theorem 3.4**, and
**Fact 3.6** — hold verbatim as stated.

---

### 1. Unbounded-Intersection Case when $0 \in \mathrm{int}(A - B)$ (`Theorem A` & `Theorem 3.7`)

- **Compiled source location (`arXiv:2511.07953`)**:
  `alternatingBDDM-arxivmay2026.tex`, **Theorem A** (lines 256–259) and
  **Theorem 3.7** (lines 866–890).
- **Statement note**:
  Theorem 3.7 asserts that for any closed convex subsets $A, B \subseteq \mathcal{H}$ with
  $A \cap B \neq \emptyset$, if $(A, B)$ is not regular in the global sense of Definition 2.6,
  then $(A, B)$ is not $d$-stable (Definition 1.1); Theorem A combines Theorem 3.4 ($A \cap B = \emptyset$) and
  Theorem 3.7 ($A \cap B \neq \emptyset$).

  In the proof of the Claim $0 \notin \mathrm{alg\,int\,}(A_1 - B_1)$ inside Theorem 3.7
  (line 889), Corollary 4.5 of H. H. Bauschke and J. M. Borwein, *Set-Valued Anal.* **1** (1993),
  185–212, is cited to conclude $0 \notin \mathrm{int}(A - B)$ from non-regularity of $(A, B)$.
  In Bauschke and Borwein (1993), however, $0 \in \mathrm{int}(A - B)$ guarantees *bounded linear
  regularity* (hence *bounded regularity*, where the modulus $\delta(\varepsilon, r) > 0$ depends on
  each radius $r > 0$), rather than uniform global regularity across all $x \in \mathcal{H}$ when
  $A \cap B$ is unbounded.

  When $\mathrm{int}(A \cap B) \neq \emptyset$ (a subcase of $0 \in \mathrm{int}(A - B)$) and
  $A \cap B$ is unbounded, Attouch–Wets convergence $A_n \to A$ and $B_n \to B$ forces every closed
  ball strictly inside $\mathrm{int}(A \cap B)$ to remain contained in $A_n \cap B_n$ for all
  sufficiently large $n$. Ball-Fejér monotonicity then implies $\sum_n \|a_n - a_{n+1}\| < \infty$,
  so every perturbed alternating projection sequence converges in norm to a point of $A \cap B$
  (`isDStablePair_of_interior_inter_nonempty` in `ForwardRegularity.lean`). If $A$ and $B$ also
  become asymptotically tangent at infinity, $(A, B)$ is $d$-stable and boundedly regular while
  failing global regularity.

- **Lean counterexample satisfying all standing assumptions**:
  In `Papers/arxiv_2511_07953/CounterexampleAndWitnesses.lean`
  (`exists_isDStablePair_inter_nonempty_and_not_isRegularPair`), we consider the real Hilbert space
  $\mathcal{H} = \mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`) with the nonempty closed convex sets
  $$A = \left\{(x, y, z) \in \mathbb{R}^3 : x + 1 \ge 0,\; z + 1 \ge 0,\; \sqrt{4y^2 + (x - z)^2} \le x + z + 2\right\},$$
  $$B = \left\{(x, y, z) \in \mathbb{R}^3 : z \le 0\right\}.$$
  Here:
  1. $A$ and $B$ are nonempty, closed, and convex (`lorentzConeSet_nonempty`,
     `isClosed_lorentzConeSet`, `convex_lorentzConeSet`, `lowerHalfSpaceR3_nonempty`,
     `isClosed_lowerHalfSpaceR3`, `convex_lowerHalfSpaceR3`);
  2. $E = F = A \cap B$ is nonempty — indeed $\mathbb{B}((0, 0, -1/2), 1/10) \subseteq A \cap B$, so
     $\mathrm{int}(A \cap B) \neq \emptyset$ and $0 \in \mathrm{int}(A - B)$
     (`interior_inter_lorentzConeSet_lowerHalfSpaceR3_nonempty`,
     `zero_mem_interior_sub_lorentzConeSet_lowerHalfSpaceR3`);
  3. $(A, B)$ is $d$-stable (`isDStablePair_lorentzConeSet_lowerHalfSpaceR3`);
  4. $(A, B)$ is not globally regular (`not_isRegularPair_lorentzConeSet_lowerHalfSpaceR3`), as
     witnessed along $w_n = (n, \sqrt{n + 1} + 1, 0) \in B$, for which
     $\mathrm{dist}(w_n, A) \le (2\sqrt{n + 1} + 1)/(n + 1) \to 0$ while
     $\mathrm{dist}(w_n, A \cap B) \ge 1/2$ for all $n \in \mathbb{N}$.

- **Formalized sharp statements**:
  In `Papers/arxiv_2511_07953/MainResults.lean`, we prove both sharp versions of Theorem 3.7 and
  Theorem A (and deduce Corollary 1.3 verbatim without change):
  1. **Unconditional bounded-regularity converse**
     (`not_isDStablePair_of_not_isBoundedlyRegularPair_of_inter_nonempty` and
     `isBoundedlyRegularPair_of_isDStablePair`): for arbitrary nonempty closed convex subsets
     $A, B \subseteq \mathcal{H}$ (without boundedness of $E$ or $F$), if $(A, B)$ is $d$-stable,
     then $(A, B)$ is boundedly regular (`IsBoundedlyRegularPair A B`).
  2. **Sharp global-regularity converse**
     (`not_isDStablePair_of_not_isRegularPair_of_zero_notMem_interior_sub`,
     `isRegularPair_of_isDStablePair_of_inter_eq_empty_or_zero_notMem_interior_sub`, and
     `isRegularPair_of_isDStablePair_of_isBounded`): if $(A, B)$ is $d$-stable and either
     $A \cap B = \emptyset$, $0 \notin \mathrm{int}(A - B)$, or $E$ is bounded, then $(A, B)$ is
     globally regular (`IsRegularPair A B`). In particular, **Theorem 3.4** ($A \cap B = \emptyset$)
     and **Corollary 1.3** (`isRegularPair_iff_isDStablePair_of_isBounded`, when $E$ and $F$ are
     bounded) hold verbatim as stated in `arXiv:2511.07953`.

## Source & Attribution

- **Title**: *Characterization of regularity via variational stability of alternating projection sequences*
- **Author(s)**: Francesco Battistoni, Aris Daniilidis, Carlo Alberto De Bernardi, Enrico Miglierina
- **Copyright**: Copyright © 2026 Francesco Battistoni, Aris Daniilidis, Carlo Alberto De Bernardi, Enrico Miglierina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.07953 (`arXiv:2511.07953v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

Every theorem in this directory is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. All definitions and
theorems are formulated on general real Hilbert spaces `H` (`[NormedAddCommGroup H]
[InnerProductSpace ℝ H] [CompleteSpace H]`) inside `namespace Papers.arxiv_2511_07953`.

- **Scope & statement refinement**: All formalizable definitions, preliminary facts, technical
  lemmas, theorems, and corollaries of Sections 1–3 of `arXiv:2511.07953`
  (`alternatingBDDM-arxivmay2026.tex`, dated 2026-05-04) are formalized, including self-contained
  proofs of the recalled forward convergence and stability theorems (Bauschke–Borwein 1993,
  Fact 1.1, Theorem 3.7, and Corollary 4.5; De Bernardi–Miglierina 2022, Theorem 4.9). Section 4 of
  the preprint consists of open problems and qualitative remarks without formal theorem statements.
  In Theorem 3.7 and Theorem A, when
  $A \cap B$ is unbounded and $0 \in \mathrm{int}(A - B)$, Bauschke–Borwein Corollary 4.5 yields
  *bounded regularity* rather than global regularity across all of $H$: we formalize both the
  unconditional implication from $d$-stability to bounded regularity
  (`isBoundedlyRegularPair_of_isDStablePair`), the global-regularity converse under
  $A \cap B = \emptyset$, $0 \notin \mathrm{int}(A - B)$, or bounded $E$
  (`isRegularPair_of_isDStablePair_of_inter_eq_empty_or_zero_notMem_interior_sub`,
  `isRegularPair_of_isDStablePair_of_isBounded`), the verbatim separated converse Theorem 3.4
  (`not_isDStablePair_of_not_isRegularPair_of_disjoint`), the verbatim bounded equivalence
  Corollary 1.3 (`isRegularPair_iff_isDStablePair_of_isBounded`), and a three-dimensional Hilbert
  counterexample in the unbounded interior-intersection regime (see `## Formalization Notes`).

## Module Structure & Source Correspondence

| Module | Source Sections & Labels | Principal Contents |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2511_07953/Preliminaries.lean) | §1 ((1.1), (1.2), (1.3), Definition 1.1), §2.1 (Definition 2.2, Fact 2.3), §2.2 (Fact 2.4, (2.1), Fact 2.5), §2.3 (Definition 2.6) | Set distance `setDist`, best approximation sets `bestApproxLeft` / `bestApproxRight`, extended Hausdorff & Attouch–Wets convergence (including uniform distance characterizations and intersection-ball criterion), metric projections `metricProj`, unperturbed and perturbed alternating projections, displacement vector `displacementVec`, Bauschke–Borwein fixed-point identities, weak-compact sum/difference closedness, `IsRegularPair`, `IsBoundedlyRegularPair`, and `IsDStablePair`. |
| [`ForwardRegularity.lean`](Papers/arxiv_2511_07953/ForwardRegularity.lean) | §2.3 (Theorem 2.7) | Norm convergence of alternating projections under regularity (`exists_tendsto_altProjSeq_of_isRegularPair`), uniform projection convergence on bounded sets under Attouch–Wets convergence, $d$-stability of regular pairs with bounded best approximation sets (`isDStablePair_of_isRegularPair_of_isBounded`, `regularPair_converges_and_isDStable_of_isBounded`), and norm convergence / $d$-stability when $\mathrm{int}(A \cap B) \neq \emptyset$ (`isDStablePair_of_interior_inter_nonempty`). |
| [`SteeringLemmas.lean`](Papers/arxiv_2511_07953/SteeringLemmas.lean) | §3 (Lemma 3.1, Figure 1, Lemma 3.2, Figure 2) | Two-dimensional affine/half-space iteration tracking (`altProj_two_dim_keeping`) and construction of $3\delta$-Hausdorff convex perturbations $(\widehat{A}, \widehat{B})$ steering alternating projections from $p$ into $w + \delta \mathbb{B}_{\mathcal{H}}$ (`exists_perturbed_sets_steering_iterations`). |
| [`MainResults.lean`](Papers/arxiv_2511_07953/MainResults.lean) | §1 (Theorem A, Corollary 1.3), §3 (Lemma 3.3, Theorem 3.4, Definition 3.5, Fact 3.6, Theorem 3.7) | Hyperplane separation and lack-of-regularity witness extraction (`exists_lack_of_regularity_seq_of_disjoint`), separated converse Theorem 3.4 (`not_isDStablePair_of_not_isRegularPair_of_disjoint`), algebraic interior `algInterior` and absorbing sets `IsAbsorbingSet`, Baire category (`exists_interior_nonempty_of_iUnion_isClosed_eq_univ`), Robinson–Ursescu bounded regularity (`isBoundedlyRegularPair_of_zero_mem_interior_sub`), intersecting converse Theorem 3.7, refined Theorem A, and verbatim Corollary 1.3 (`isRegularPair_iff_isDStablePair_of_isBounded`). |
| [`CounterexampleAndWitnesses.lean`](Papers/arxiv_2511_07953/CounterexampleAndWitnesses.lean) | §1 & §3 boundary examples and infinite-dimensional witnesses | Closed convex pair in `EuclideanSpace ℝ (Fin 3)` with $\mathrm{int}(A \cap B) \neq \emptyset$ that is $d$-stable yet not globally regular (`exists_isDStablePair_inter_nonempty_and_not_isRegularPair`), plus infinite-dimensional witnesses in $\ell_2(\mathbb{N}) = \mathrm{lp}\,(\lambda \_ : \mathbb{N} \mapsto \mathbb{R})\,2$ inhabiting regular/$d$-stable, separated non-regular, and intersecting non-regular regimes. |

Top-level umbrella module: [`Papers/arxiv_2511_07953.lean`](Papers/arxiv_2511_07953/).
