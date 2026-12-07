# On Two Methods of Constructing Compactifications of Topological Groups (`arXiv:2507.10353v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of K. L. Kozlov and A. G. Leiderman, *"On two methods of constructing compactifications of topological groups"* (`versionArchivKozLiedII.tex`, `arXiv:2507.10353v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to `versionArchivKozLiedII.tex` (`arXiv:2507.10353v2`).

### 1. SIN-Group Equality $\mathbb{G}^{\leftrightarrow}(G) = \mathbb{G}(G)$

- **Source location**: `versionArchivKozLiedII.tex`, lines 501–505 (`\label{examp36}`, Remark 3.6, `arXiv:2507.10353v2`).
- **Note**: Remark `\label{examp36}` states that if $G$ is a SIN-group ($L = R$), then every $G$-compactification of $(G, G, \alpha)$ is also a $G$-compactification of $(G, G, \alpha^*)$, so $\mathbb{G}^{\leftrightarrow}(G) = \mathbb{G}(G)$ and $\forall bG \in \mathbb{G}(G),\ bG \le b_r G$. While the Roelcke upper bound $\forall bG \in \mathbb{G}(G),\ bG \le b_r G$ holds for every Hausdorff SIN-group (because $L = R = L \wedge R$), the equality $\mathbb{G}^{\leftrightarrow}(G) = \mathbb{G}(G)$ requires right-translation equivariance in addition to left-translation equivariance and fails in general for non-abelian discrete SIN-groups.
- **Lean counterexample**: `Papers.arxiv_2507_10353.not_isGBiCompactification_dihedralCollapse` in [`CompactificationClasses.lean`](Papers/arxiv_2507_10353/CompactificationClasses.lean) constructs a compactification `dihedralCollapseCompactification` of the infinite dihedral group `DihedralGroup 0` equipped with the discrete topology (which is a Hausdorff SIN topological group) by collapsing the Stone--Čech remainder $\beta(D_\infty) \setminus D_\infty$ along the sign of the integer index. Left multiplication shifts the index by a bounded amount and extends continuously, so `dihedralCollapseCompactification` is a $G$-compactification, whereas right multiplication by the reflection `(DihedralGroup.sr 0)⁻¹` negates the index and fails to extend continuously, so it is not a $G^{\leftrightarrow}$-compactification.
- **Sharp amended statements**:
  - For every Hausdorff SIN topological group $G$, every $G$-compactification satisfies $bG \le b_r G$ (`Papers.arxiv_2507_10353.le_roelcke_of_isGCompactification_of_isSINGroup` and `poset_le_roelcke_of_isSINGroup` in [`CompactificationClasses.lean`](Papers/arxiv_2507_10353/CompactificationClasses.lean)).
  - For every commutative topological group $G$, $\alpha^*(g, h) = h g^{-1} = g^{-1} h = \alpha(g^{-1}, h)$, so $\mathbb{G}^{\leftrightarrow}(G) = \mathbb{G}(G)$ holds unconditionally (`Papers.arxiv_2507_10353.isGBiCompactification_iff_isGCompactification_of_commGroup` and `isGBiCompactificationClass_iff_isGCompactificationClass_of_commGroup` in [`CompactificationClasses.lean`](Papers/arxiv_2507_10353/CompactificationClasses.lean)), and similarly for every Hausdorff precompact topological group $G$ (`subsingleton_gCompactificationPoset_of_isPrecompact` in [`SemigroupCompactifications.lean`](Papers/arxiv_2507_10353/SemigroupCompactifications.lean)).

### 2. Non-Multiplicativity of Hyperspace Relation Pushforwards

- **Source location**: `versionArchivKozLiedII.tex`, lines 956–970 (`\label{mapshyper}`(A), Proposition 5.4(A), `arXiv:2507.10353v2`).
- **Note**: Proposition `\label{mapshyper}`(A) states that for compact spaces $X, Y$ and a continuous surjection $\varphi : X \to Y$, the induced map $H_\Phi : 2^{X \times X} \to 2^{Y \times Y}$, $H_\Phi(R) = (\varphi \times \varphi)(R)$, is a homomorphism of monoids with involution. In the proof (line 969), the existence of $z_1, z_2 \in X$ with $(x, z_1) \in S$, $(z_2, y) \in R$, and $\varphi(z_1) = \varphi(z_2)$ does not imply $z_1 = z_2$ when $\varphi$ is not injective, so $H_\Phi(R S) \subseteq H_\Phi(R) H_\Phi(S)$ holds in general rather than equality $H_\Phi(R S) = H_\Phi(R) H_\Phi(S)$. (No downstream theorem in the paper relies on multiplicativity of $H_\Phi$, since the proof of Theorem `\label{thm2}` only uses $H_\Phi \circ \imath_\Gamma^{b'G} = \imath_\Gamma^{bG}$ and continuity/surjectivity of $H_\Phi$.)
- **Lean counterexample**: `Papers.arxiv_2507_10353.relProdMap_not_mul_counterexample` in [`ClosedRelationCompactifications.lean`](Papers/arxiv_2507_10353/ClosedRelationCompactifications.lean) takes the compact Hausdorff discrete spaces $X = \mathrm{Fin}\ 3$ and $Y = \mathrm{Fin}\ 2$, the continuous surjection $\varphi : \mathrm{Fin}\ 3 \to \mathrm{Fin}\ 2$ sending $0, 1 \mapsto 0$ and $2 \mapsto 1$, and the closed singleton relations $R = \{(1, 2)\}$ and $S = \{(2, 0)\}$ in `Compacts (Fin 3 × Fin 3)`. Then $R S = \emptyset$, so $H_\Phi(R S) = \emptyset$, whereas $H_\Phi(R) = \{(0, 1)\}$ and $H_\Phi(S) = \{(1, 0)\}$ compose to $H_\Phi(R) H_\Phi(S) = \{(1, 1)\} \neq \emptyset$.
- **Sharp amended statements**:
  - For every continuous surjection $\varphi : X \to Y$ between compact Hausdorff spaces, $H_\Phi$ is continuous, surjective, proper, commutes with relational swap involution, preserves the diagonal identity $\Delta$, and is submultiplicative: $H_\Phi(R S) \subseteq H_\Phi(R) H_\Phi(S)$ (`Papers.arxiv_2507_10353.relProdMap_properties` in [`ClosedRelationCompactifications.lean`](Papers/arxiv_2507_10353/ClosedRelationCompactifications.lean)).
  - When $\varphi$ is also injective, equality $H_\Phi(R S) = H_\Phi(R) H_\Phi(S)$ holds for all closed relations $R, S$ (`Papers.arxiv_2507_10353.relProdMap_relComp_of_injective` in [`ClosedRelationCompactifications.lean`](Papers/arxiv_2507_10353/ClosedRelationCompactifications.lean)).

### Minor Notation Slips (No Statement Repair Needed)

- **Proposition `\label{maphyperF}` (`versionArchivKozLiedII.tex`, lines 409–424, `arXiv:2507.10353v2`)**: The preamble writes $\varphi : Y \to X$, whereas parts (A)–(D) and their proofs (lines 427–435) evaluate $\varphi$ on subsets of $X$ with values in $Y$, commute $\varphi \circ s_X = s_Y \circ \varphi$, and define $H_\varphi : 2^X \to 2^Y$; in addition, part (D) writes $(G, 2^Y, (\theta_X^H)^*)$ for the target action where $(G, 2^Y, (\theta_Y^H)^*)$ is intended. These are formalized directly with $\varphi : X \to Y$ and target action $(\theta_Y^H)^*$ in `Papers.arxiv_2507_10353.compactsMap_surjective_and_isProperMap` through `compactsMap_invAction_smulMap_equivariant` ([`TopologicalGroups.lean`](Papers/arxiv_2507_10353/TopologicalGroups.lean)).

## Source & Attribution

- **Title**: *On two methods of constructing compactifications of topological groups*
- **Author(s)**: K. L. Kozlov, A. G. Leiderman
- **Copyright**: Copyright © 2025 K. L. Kozlov, A. G. Leiderman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.10353 (`arXiv:2507.10353v2`); arXiv math.GN (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, intermediate lemmas, propositions, theorems, corollaries, counterexamples, and intrinsic mathematical claims across Remarks and Examples in `versionArchivKozLiedII.tex` (`arXiv:2507.10353v2`) under standard Lean axioms:

- **Uniform, equivariant, function-space, and hyperspace preliminaries** (`TopologicalGroups`):
  - Characterization of pointwise continuity via entourage stars and star-refinement inclusion from dense subsets.
  - Inverse actions $\theta^*(g, x) = s(\theta(g, s(x)))$, equivariance of maps commuting with self-inverse maps, joint continuity from saturated bounded equiuniformities, dense $G$-extensions, and dual equiuniformities $\mathcal{U}^*_X$.
  - Uniform continuity with respect to the Roelcke uniformity $L \wedge R$.
  - Coincidence $\tau = \tau_{co} = \tau_p$ of the group topology, compact-open topology, and topology of pointwise convergence on every $G$-invariant subset $G \subseteq X \subseteq bG$ of a $G$-compactification $bG$.
  - Induced actions, self-inverse maps, $(\theta^H)^* = (\theta^*)^H$, and proper equivariant surjections on the Vietoris hyperspace `TopologicalSpace.Compacts X`.
- **Hierarchy, extrema, and morphisms of group compactifications** (`Defs`, `CompactificationClasses`, `SemigroupCompactifications`):
  - Equivalence-class posets $\mathbb{G}(G)$, $\mathbb{G}^{\leftrightarrow}(G)$, $\mathbb{G}^*(G)$, $\mathbb{E}(G)$, and the `lts`-, `sm`-, `sm*`-, and `sim`-compactification posets on `TopologicalSpace.CompactificationClass G`.
  - Equivariant and uniform inclusion hierarchy, maximality of the Roelcke compactification $b_r G$ in $\mathbb{G}^{\leftrightarrow}(G)$ and $\mathbb{G}^*(G)$, SIN and commutative group behavior, and closed-remainder Stone--Čech quotient separations on $\mathbb{Z}$ and `DihedralGroup 0`.
  - Semigroup, involution, and inverse-monoid compactifications via Lawson joint continuity, the ordered two-point compactification $b\mathbb{Z}$, extremal elements ($\beta_G G$, Raĭkov completion for precompact groups, Alexandroff one-point compactification $\alpha G$ for locally compact noncompact groups, and `piSup` suprema), and algebraic/equivariant preservation under compactification morphisms.
    (Note: in Remark 3.10(b), existence of a greatest `sm`-compactification in the nonempty poset is proved constructively via `HausdorffCompactification.piSup`, while the §1 function-algebra identification with $\mathrm{WAP}(G)$ is background prose; in Remark 3.16, items (a), (b), (d), and (e) are proved in full, while item (c) on $(\mathrm{Aut}([0, 1]), \tau_p)$ is an unproved external citation `[Megr2001]`.)
- **Ellis compactifications and the poset epimorphism $\mathfrak{E}$** (`EllisCompactifications`):
  - Tychonoff product maps $\Phi : (X')^{X'} \to X^X$, diagonal action $\theta_{\Delta X}$, and pointwise-topology topological group embedding $\imath_X : G \to X^X$.
  - Theorem `\label{thm1}` and Corollary `\label{idemcoin}`: the Ellis map $\mathfrak{E} : \mathbb{G}(G) \to \mathbb{E}(G)$, $\mathfrak{E}(bG) = \mathrm{cl}(\imath_{bG}(G))$, is an inflationary, idempotent, monotone poset epimorphism whose fixed points are precisely $\mathbb{E}(G)$, with greatest element $\beta_G G$.
- **Closed-relation hyperspaces and the graph map $\mathfrak{G}$** (`ClosedRelationCompactifications`, `ClosedRelationExamples`):
  - Hyperspace $2^{X \times X}$ (`Compacts (X × X)`) as a compact monoid with continuous relational swap involution, discontinuity of relation composition on $[0, 1]$, pushforward maps $H_\Phi$, and the graph topological group embedding $\imath_\Gamma : G \to 2^{X \times X}$.
  - Theorem `\label{thm2}`: the graph map $\mathfrak{G} : \mathbb{G}(G) \to \mathbb{G}^*(G)$, $\mathfrak{G}(bG) = \mathrm{cl}(\imath_\Gamma^{bG}(G))$, is a monotone poset map satisfying $bG \le \mathfrak{G}(bG)$ for $bG \in \mathbb{G}^{\leftrightarrow}(G)$, $\mathfrak{G}(bG) \le b_r G$ for all $bG \in \mathbb{G}(G)$, $\mathfrak{G}(bG) = b_r G$ whenever $b_r G \le bG$, and $\mathfrak{G}(bG) = bG \iff \text{Condition (F)}$ for $bG \in \mathbb{G}^{\leftrightarrow}(G)$.
  - Corollary `\label{propBcomp}` comparing $\mathfrak{G}$ and $\mathfrak{E}$, and Example 5.9 (1)–(2) proving $\mathfrak{G}(\alpha G) = \mathfrak{E}(\alpha G) = \alpha G$ and $\mathfrak{G}(b\mathbb{Z}) = \mathfrak{E}(b\mathbb{Z}) = b\mathbb{Z}$.

Two minor statement discrepancies in `arXiv:2507.10353v2` (in Remark `\label{examp36}` and Proposition `\label{mapshyper}`(A)) are documented with compiling Lean counterexamples and sharp amended statements in `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers/arxiv_2507_10353/`)

- [`Papers/arxiv_2507_10353.lean`](Papers/arxiv_2507_10353/): Public umbrella importing all seven paper modules.
- [`Defs.lean`](Papers/arxiv_2507_10353/Defs.lean): Self-inverse maps, group self-actions, semigroup anti-involutions, compactification classes on `HausdorffCompactification G`, uniqueness/equivalence invariance, and poset subtypes of `CompactificationClass G`.
- [`TopologicalGroups.lean`](Papers/arxiv_2507_10353/TopologicalGroups.lean): Uniform-space entourage criteria, inverse $G$-actions, Roelcke uniform continuity, $\tau = \tau_{co} = \tau_p$ coincidence, and Vietoris hyperspace operations (Introduction and Section 2).
- [`CompactificationClasses.lean`](Papers/arxiv_2507_10353/CompactificationClasses.lean): Equivariant/uniform/Roelcke hierarchy, SIN/commutative group theorems, and closed-remainder Stone--Čech quotient separations (Section 3.1).
- [`SemigroupCompactifications.lean`](Papers/arxiv_2507_10353/SemigroupCompactifications.lean): `lts`-, Ellis, `sm`-, `sm*`-, and `sim`-compactifications, Lawson joint continuity, two-point $\mathbb{Z}$ counterexample, extremal elements, and poset morphisms (Sections 3.2–3.3).
- [`EllisCompactifications.lean`](Papers/arxiv_2507_10353/EllisCompactifications.lean): Tychonoff self-map products, diagonal actions, pointwise embedding $\imath_X$, Ellis envelope $\mathfrak{E}$, Theorem `\label{thm1}`, and Corollary `\label{idemcoin}` (Section 4).
- [`ClosedRelationCompactifications.lean`](Papers/arxiv_2507_10353/ClosedRelationCompactifications.lean): Hyperspace $2^{X \times X}$ of closed binary relations, pushforwards $H_\Phi$, graph embedding $\imath_\Gamma$, graph compactification $\mathfrak{G}$, Theorem `\label{thm2}`, and Condition `(F)` (Sections 5.1–5.4).
- [`ClosedRelationExamples.lean`](Papers/arxiv_2507_10353/ClosedRelationExamples.lean): Order comparisons between $\mathfrak{G}$ and $\mathfrak{E}$ (Corollary `\label{propBcomp}`) and explicit calculations for $\alpha G$ and $b\mathbb{Z}$ (Section 5.5, Example 5.9).

### Shared `PaperLib` Foundations

- `PaperLib.Topology.Compactification.Samuel`: Precompact replicas and Samuel compactification of uniform spaces.
- `PaperLib.Topology.Compactification.Equivariant`: Equiuniformities, $G$-Tychonoff spaces, equivariant/$G^{\leftrightarrow}$-/$G^*$-compactifications, maximal $G$-compactification $\beta_G X$, and Roelcke compactification $b_r G$.
- `PaperLib.Topology.Algebra.LawsonJointContinuity`: Lawson's joint continuity theorem on compact semitopological semigroups.
- `PaperLib.Topology.Hyperspace.ClosedRelations`: Vietoris hyperspace `Compacts (X × X)` of closed binary relations, relational composition, swap involution, coordinate $G$-actions, and pushforward maps.
