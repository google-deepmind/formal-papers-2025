# Characterizing Expansivity Through $C^*$-Algebras (`arXiv:2510.17255v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of S. Bautista, W. Jung, and C. A. Morales, *"Characterizing expansivity
through $C^*$-algebras"*, `arXiv:2510.17255v1`.

## Source & Attribution

- **Title**: *Characterizing expansivity through $C^*$-algebras*
- **Authors**: S. Bautista, W. Jung, and C. A. Morales
- **Copyright**: Copyright © 2025 S. Bautista, W. Jung, and C. A. Morales (retained under the
  license below).
- **Source**: https://arxiv.org/abs/2510.17255 — formalized version `arXiv:2510.17255v1` (posted
  2025-10-20).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical summary https://creativecommons.org/licenses/by/4.0/, full legal code
  https://creativecommons.org/licenses/by/4.0/legalcode.
- **Disclaimer of Warranties**: The original preprint is licensed "as-is" and "as-available"
  without representations or warranties of any kind, as set forth in Section 5 (Disclaimer of
  Warranties and Limitation of Liability) of the CC BY 4.0 legal code
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2510_17255.lean` and
  `Papers/arxiv_2510_17255/*.lean`) and this `README.md` (including `## Formalization Notes`)
  constitute an AI-generated Lean 4 formalization adapted from `arXiv:2510.17255v1`, translating
  the paper's mathematical definitions, theorems, corollaries, and proofs into machine-checked
  Lean 4 code (including the two-sided formulation and counterexample analysis for Section 2,
  Lemma 8 documented below). No endorsement by, or affiliation with, the original authors or
  copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None (Questions 1–4 in
  Section 1 are open motivating questions rather than assumed hypotheses).

## Mathematical Overview

All paper-specific declarations live inside `namespace Papers.arxiv_2510_17255`. Given a
self-homeomorphism $f : X \simeq_t X$ of a metric space $X$, continuous complex-valued functions
$\varphi \in C(X, \mathbb{C})$ act as observables via $\alpha_i(\varphi) = \varphi \circ f^{-i}$.
An observable $\varphi \in C(X, \mathbb{C})$ is *expansive* for $f$
(`Papers.arxiv_2510_17255.IsExpansiveObservable f φ`, $\varphi \in \mathrm{Exp}(f)$) if there
exists $\delta > 0$ such that $\sup_{i \in \mathbb{Z}} d(f^i(x), f^i(y)) \le \delta$ implies
$\varphi(x) = \varphi(y)$.

1. **Common-scale characterization & observable hierarchy (`Defs.lean`, `BasicProperties.lean`)**:
   Two-sided expansivity of $f$ is equivalent to every observable $\varphi \in C(X, \mathbb{C})$
   being expansive with a uniform constant $\delta > 0$
   (`Papers.arxiv_2510_17255.isTwoSidedExpansive_iff_exists_pos_forall_observable`,
   `Papers.arxiv_2510_17255.isTwoSidedExpansive_iff_exists_common_expansivity_constant`).
   Strongly expansive observables satisfy $\mathbb{C} \cdot \mathrm{SExp}(f) \subseteq
   \mathrm{SExp}(f)$, fail additive closure in general
   (`Papers.arxiv_2510_17255.exists_add_notMem_stronglyExpansiveObservables_nat`), and satisfy
   $\mathrm{SExp}(f) \subseteq \mathrm{Exp}(f)$ on compact metric spaces. Diagram implications
   `(1)`–`(6)` link two-sided expansivity, $\mathrm{Exp}(f) = C(X, \mathbb{C})$, pointwise
   expansivity, strong pseudoexpansivity, and pseudoexpansivity.
2. **Algebraic, Borel, conjugacy & plaque structure (`PreliminaryLemmas.lean`,
   `SubalgebraAndConjugacy.lean`, `MainResults.lean`)**: On compact metric spaces, $\mathrm{Exp}(f)$
   is an $F_\sigma$ (`Descriptive.IsBoldfaceSigma0 2`) $*$-subalgebra of $C(X, \mathbb{C})$
   containing $\mathrm{Const}(X)$, invariant under nonzero integer powers $\mathrm{Exp}(f^k) =
   \mathrm{Exp}(f)$ and under topological conjugacy, collapsing to $\mathrm{Const}(X)$ when $f$ is
   two-sided equicontinuous on a connected space, intersecting $\mathrm{Per}(f)$ in at most
   countably many level sets, and admitting distinct points $x \ne y$ with
   $\|\varphi(f^{[n]}(x)) - \varphi(f^{[n]}(y))\| \to 0$ when $X$ is infinite
   (`Papers.arxiv_2510_17255.expansiveObservables_properties`). Consequently, every expansive
   homeomorphism of a compact metric space has countably many periodic points
   (`Papers.arxiv_2510_17255.countable_periodicPts_of_isTwoSidedExpansive`), and every continuum
   admitting a simultaneously expansive and equicontinuous homeomorphism is a singleton
   (`Papers.arxiv_2510_17255.exists_singleton_univ_of_isTwoSidedExpansive_of_isTwoSidedEquicontinuous`).
3. **Wandering-locus local constancy & 1D non-pseudoexpansivity (`WanderingConstancy.lean`,
   `FinnedCatSpace.lean`, `FinnedCatCounterexample.lean`, `OneDimNonExpansivity.lean`)**: Under
   two-sided shrinking of disjoint connected open iterates (Property `(P)` for $f$ and $f^{-1}$),
   every $\varphi \in \mathrm{Exp}(f)$ is locally constant on $X \setminus \Omega(f)$
   (`Papers.arxiv_2510_17255.IsExpansiveObservable.isLocallyConstantOnSubspace_compl_nonwanderingSet`;
   see `## Formalization Notes` and `FinnedCatCounterexample.lean` for why one-sided `(P)` is
   insufficient). On $[0, 1]$, $\mathbb{R}/\mathbb{Z}$, and $S^1$, Property `(P)` holds
   unconditionally for every homeomorphism, and combining wandering-locus local constancy with
   Poincaré's rotation-conjugacy dichotomy shows that no self-homeomorphism of $[0, 1]$,
   $\mathbb{R}/\mathbb{Z}$, or $S^1$ is pseudoexpansive or two-sided expansive
   (`Papers.arxiv_2510_17255.not_isPseudoexpansive_unitInterval`,
   `Papers.arxiv_2510_17255.not_isPseudoexpansive_unitAddCircle`,
   `Papers.arxiv_2510_17255.not_isPseudoexpansive_circle`).

## Formalization Notes

1. **Two-sided vs. one-sided shrinking in Section 2, Lemma 8
   (`characterizing_expansivity_through_c_algebras_arxiv1.tex:672–694`, `arXiv:2510.17255v1`)**:
   On a compact locally connected metric space $X$, Lemma 8 introduces Property `(P)`
   ($\mathrm{diam}(f^n(O)) \to 0$ as $n \to +\infty$ for every open connected $O \subseteq X$ with
   pairwise disjoint positive iterates $\{f^k(O)\}_{k \ge 1}$) and states that under `(P)` every
   expansive observable $\varphi \in \mathrm{Exp}(f)$ is locally constant on $X \setminus \Omega(f)$.
   In the proof (lines 687–688), after obtaining a connected open neighborhood $O$ of
   $x \in X \setminus \Omega(f)$ with pairwise disjoint forward iterates and applying `(P)`, the
   argument passes to a uniform bound $\mathrm{diam}(f^n(O)) < \delta$ for all $n \in \mathbb{Z}$
   with $|n| \ge N$. Controlling the negative iterates $n \le -N$ also requires Property `(P)` for
   $f^{-1}$.
   - **Counterexample to the one-sided statement**
     (`Papers/arxiv_2510_17255/FinnedCatSpace.lean`,
     `Papers/arxiv_2510_17255/FinnedCatCounterexample.lean`):
     `Papers.arxiv_2510_17255.FinnedCatSpace` is an infinite, nonempty, compact, connected,
     locally connected metric subspace of `Dynamics.EuclideanTorus 2 × ℝ` built by attaching
     shrinking triangular fins over pairwise disjoint stable-eigenray arcs of Arnold's cat map.
     The lifted homeomorphism `Papers.arxiv_2510_17255.finnedCatHomeomorph` satisfies forward
     Property `(P)` (`Papers.arxiv_2510_17255.hasShrinkingDisjointConnectedIterates_finnedCatHomeomorph`)
     while its inverse fails Property `(P)`
     (`Papers.arxiv_2510_17255.not_hasShrinkingDisjointConnectedIterates_finnedCatHomeomorph_symm`),
     and the base-distance observable `Papers.arxiv_2510_17255.finnedCatObservable` lies in
     $\mathrm{Exp}(f)$ yet is not locally constant on $X \setminus \Omega(f)$
     (`Papers.arxiv_2510_17255.exists_counterexample_oneSided_shrinkingDisjointConnectedIterates`).
   - **Sharp repair & downstream results** (`Papers/arxiv_2510_17255/WanderingConstancy.lean`,
     `Papers/arxiv_2510_17255/OneDimNonExpansivity.lean`):
     Assuming `Papers.arxiv_2510_17255.HasShrinkingDisjointConnectedIterates` for both $f$ and
     $f^{-1}$ yields
     `Papers.arxiv_2510_17255.IsExpansiveObservable.isLocallyConstantOnSubspace_compl_nonwanderingSet`
     (matching line 688 of the paper's proof, witnessed non-vacuously by
     `Papers.arxiv_2510_17255.exists_twoSided_shrinkingDisjointConnectedIterates_nonempty_wandering`).
     Because every self-homeomorphism (and hence its inverse) on $[0, 1]$, $\mathbb{R}/\mathbb{Z}$,
     and $S^1$ satisfies Property `(P)` unconditionally
     (`Papers.arxiv_2510_17255.hasShrinkingDisjointConnectedIterates_unitInterval`,
     `Papers.arxiv_2510_17255.hasShrinkingDisjointConnectedIterates_unitAddCircle`,
     `Papers.arxiv_2510_17255.hasShrinkingDisjointConnectedIterates_circle`), Theorem 3 and all
     one-dimensional corollaries in Section 3 hold unconditionally as stated.

2. **Connectedness in the definition of a continuum for Section 1, Corollary 2
   (`characterizing_expansivity_through_c_algebras_arxiv1.tex:330–335, 795–797`,
   `arXiv:2510.17255v1`)**:
   Line 330 writes "A *continuum* is a nonempty compact metric space" (omitting "connected"), while
   the proof at line 796 invokes the connected equicontinuous case of Theorem 2(2). Without
   connectedness, the two-point compact metric space `Set.Icc (0 : ℤ) 1` with the identity
   homeomorphism is nontrivial yet simultaneously two-sided expansive and two-sided equicontinuous
   (`Papers.arxiv_2510_17255.exists_nontrivial_compact_isTwoSidedExpansive_and_isTwoSidedEquicontinuous`).
   Under the standard connected continuum hypothesis (`[ConnectedSpace X]`), Corollary 2 holds as
   `Papers.arxiv_2510_17255.exists_singleton_univ_of_isTwoSidedExpansive_of_isTwoSidedEquicontinuous`
   (and in `[PreconnectedSpace X]` subsingleton form as
   `Papers.arxiv_2510_17255.subsingleton_of_isTwoSidedExpansive_of_isTwoSidedEquicontinuous`).

## Module Layout & Source Mapping

| Module | Contents & `arXiv:2510.17255v1` Correspondence |
| :--- | :--- |
| `Papers/arxiv_2510_17255.lean` | Top-level umbrella re-exporting all modules of the formalization. |
| `Papers/arxiv_2510_17255/Defs.lean` | Core definitions and definitional API lemmas for Section 1 and Section 2 observable structures. |
| `Papers/arxiv_2510_17255/BasicProperties.lean` | Theorems 1 & 1(bis), Remark 1, Examples 1–3, diagram implications `(1)`–`(6)`, `SExp` non-additivity, intersection recovery of $W^s(x)$ and $W^u(x)$, and compact strong-expansivity witness. |
| `Papers/arxiv_2510_17255/PreliminaryLemmas.lean` | Section 2 Lemmas 1–5, Corollary 4, and Lemma 9. |
| `Papers/arxiv_2510_17255/SubalgebraAndConjugacy.lean` | Section 2 Lemma 6, Section 1 Stone–Weierstrass characterization of pseudoexpansivity, and Section 2 Lemma 7. |
| `Papers/arxiv_2510_17255/WanderingConstancy.lean` | Section 2 Property `(P)` and two-sided Lemma 8, Section 3 verification of Property `(P)` and wandering-locus local constancy on $[0, 1]$, $\mathbb{R}/\mathbb{Z}$, and $S^1$, and two-sided non-vacuity witness. |
| `Papers/arxiv_2510_17255/FinnedCatSpace.lean` | Compact, connected, locally connected, infinite metric space `Papers.arxiv_2510_17255.FinnedCatSpace` built from stable eigenray fins over Arnold's cat map. |
| `Papers/arxiv_2510_17255/FinnedCatCounterexample.lean` | Lifted homeomorphism, forward Property `(P)`, expansive observable, and counterexample refuting one-sided Lemma 8. |
| `Papers/arxiv_2510_17255/OneDimNonExpansivity.lean` | Section 1 & Section 3 Theorem 3, Reddy consequence $\mathrm{Exp}(f) \ne C(X)$, and 1D non-expansivity corollaries on $[0, 1]$, $\mathbb{R}/\mathbb{Z}$, and $S^1$. |
| `Papers/arxiv_2510_17255/MainResults.lean` | Section 1 & Section 3 Theorem 2, Corollary 1, Corollary 2, and concrete witnesses on Arnold's cat map (`EuclideanTorus 2`) and rigid rotations (`UnitAddCircle`). |
| `PaperLib/Dynamics/Topological/UtzFinite.lean` | General Utz–Schwartzman finiteness theorem for positively expansive homeomorphisms of compact metric spaces and Brin–Stuck Proposition 2.4.1 (`Dynamics.exists_ne_mem_localStableSet_of_infinite`). |
| `PaperLib/Dynamics/Circle/PoincareSemiconjugacy.lean` | Poincaré's explicit $\limsup$ semiconjugacy lift and topological conjugacy to rigid rotations for periodic-point-free circle homeomorphisms with $\Omega(f) = \mathbb{R}/\mathbb{Z}$. |
