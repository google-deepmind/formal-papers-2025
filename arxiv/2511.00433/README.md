# On Posets of Classes of Automorphic Subgroups of Finite Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Posets of Classes of Automorphic Subgroups of Finite Groups*
- **Author(s)**: Sachin Ballal, Tushar Halder
- **Copyright**: Copyright © 2025 Sachin Ballal, Tushar Halder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.00433 (`arXiv:2511.00433v1`); arXiv math.GR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Top-level Lean module**: `Papers.arxiv_2511_00433` (`Papers/arxiv_2511_00433.lean`)

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** The open conjecture of Section 4 (`Papers.arxiv_2511_00433.HeisAutClConjecture`) is formalized as a pure `Prop` definition rather than a kernel axiom.

## Mathematical Scope

This directory contains a complete, `sorry`-free formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of `arXiv:2511.00433` (`Sections 1–4`). Every definition, lemma, proposition, theorem, corollary, remark, and example in the compiled source (`main.tex`) is formalized unconditionally without custom axioms or `megatheorem`s; the open conjecture in Section 4 concerning the structure of $\mathrm{AutCl}(\mathrm{Heis}(\mathbb{Z}_p))$ for odd primes $p$ is formulated as a pure `Prop` predicate (`Papers.arxiv_2511_00433.HeisAutClConjecture`).

## Formalization Notes

None.

## Main Results

1. **Core Poset $\mathrm{AutCl}(G)$, Complemented-Lattice Transfer, Small Examples, and Birkhoff's Theorem (`Defs.lean`, `GeneralPoset.lean`)**:
   - Equivalence relation $H \equiv K$ modulo $\mathrm{Aut}(G)$, partial order $[H] \lesssim [K]$ on $\mathrm{AutCl}(G) = L(G)/{\equiv}$ (Lemma 2.1), bounded order structure, and isomorphism invariance (`AutCl.instPartialOrder`, `AutCl.orderIsoOfMulEquiv`).
   - Complemented-lattice transfer from $\mathrm{AutCl}(G)$ to $L(G)$ (Theorem 2.2) and counterexample to its converse on the Klein four group $K_4 \cong \mathbb{Z}_2 \times \mathbb{Z}_2$ (Remark 3), together with explicit order isomorphisms $\mathrm{AutCl}(\mathbb{Z}_n) \simeq_o L(\mathbb{Z}_n)$ (Example 1), $\mathrm{AutCl}(\mathbb{Z}_2 \times \mathbb{Z}_2) \simeq_o C_3$, and $\mathrm{AutCl}(Q_8) \simeq_o C_4$ (Example 2).
   - Birkhoff's characterization of distributive lattices as lattices containing no sublattice isomorphic to the pentagon $N_5$ or the diamond $M_3$ (Theorem 2.6: `isDistribLattice_iff_not_exists_sublattice`, `distribLatticeOfNoPentagonDiamond`), built on `PaperLib.Order.Lattice.BirkhoffSublattice`.

2. **Dihedral Groups $D_n$ (`DihedralSubgroups.lean`, `DihedralAutomorphisms.lean`, `Dihedral.lean`)**:
   - Complete disjoint classification and index formulas for Type (1) cyclic rotation subgroups $\langle r^d \rangle$ and Type (2) dihedral reflection subgroups $\langle r^d, r^i s \rangle$ of $D_n$ ($n \ge 1$, Theorem 1.1 & Remark 1), and the automorphism group isomorphism $\mathrm{Aut}(D_n) \cong \mathrm{Aff}(\mathbb{Z}_n)$ for $n \ge 3$ (Theorem 2.3).
   - Order isomorphism $\mathrm{AutCl}(D_n) \simeq_o T(n) \times \mathrm{Bool}$ for $n \ge 3$ using the shared divisor lattice carrier `Order.DivisorLattice n` (`PaperLib.Order.Lattice.DivisorLattice`), establishing that $\mathrm{AutCl}(D_n)$ is a lattice for all $n \ge 1$ with explicit meet and join formulas (Theorem 2.4).
   - Explicit lattice identifications for $D_{p^\alpha}$ ($C_3$ for $p=2, \alpha=1$; $M_2$ for odd $p, \alpha=1$; $T(p_1^\alpha p_2)$ of cardinality $2(\alpha+1)$ for $\alpha \ge 2$) and $D_{p_1 p_2} \cong \mathcal{P}(\{1, 2, 3\})$ for distinct primes $p_1 \ne p_2$ (Theorem 2.5).
   - Absence of $N_5$ and $M_3$ sublattices (Theorems 2.7 and 2.8) and collapse of Type (2) classes (Remark 4), proving that $\mathrm{AutCl}(D_n)$ is a distributive lattice and hence modular for all $n \ge 1$ (Corollary 2.8.1).

3. **Generalized Quaternion Groups $Q_{4m}$ (`QuaternionSubgroups.lean`, `QuaternionAutomorphisms.lean`, `Quaternion.lean`)**:
   - Complete disjoint classification and index formulas for Type (1) cyclic rotation subgroups $\langle x^d \rangle$ ($d \mid 2m$) and Type (2) dicyclic subgroups $\langle x^d, x^i y \rangle$ ($d \mid m, 0 \le i < d$) of $Q_{4m}$ ($m \ge 1$, Theorem 1.2), and the automorphism group isomorphism $\mathrm{Aut}(Q_{4m}) \cong \mathrm{Aff}(\mathbb{Z}_{2m})$ for $m \ge 3$ (Theorem 2.9).
   - Order isomorphism of $\mathrm{AutCl}(Q_{4m})$ ($m \ge 3$) onto the sublattice $\{(c, b) \in T(2m) \times \mathrm{Bool} \mid b = \mathrm{true} \implies 2 \mid c\}$ (`QuatAutClSublattice m`), proving that $\mathrm{AutCl}(Q_{4m})$ is a lattice for all $m \ge 1$ (Theorem 2.10), contains neither $N_5$ nor $M_3$ (Theorems 2.11 and 2.12), and is therefore a distributive and modular lattice for all $m \ge 1$.

4. **Finite Groups Whose Automorphic Classes Form a Chain and Section 4 Open Problems (`PGroupChainLemmas.lean`, `ChainCharacterization.lean`, `OpenProblems.lean`)**:
   - Equivalence for nontrivial finite $p$-groups between having only cyclic abelian subgroups, having a unique subgroup of order $p$, and being cyclic or a generalized quaternion group $Q_{2^n}$ ($n \ge 3$) (Theorem 3.1), together with Suzuki's quadratic bound $2n \le a(a+1)$ for maximal normal abelian subgroups (Theorem 3.2).
   - Complete characterization of finite groups $G$ for which $\mathrm{AutCl}(G)$ is a chain: $G$ is a cyclic $p$-group, an elementary abelian $p$-group, or the quaternion group $Q_8$ (Theorem 3.3: `AutCl.isLinearOrder_iff`, `AutCl.nonempty_linearOrder_iff`).
   - Formalization of the $5$-element poset of Figure 9 (`HeisFig9Poset`), the upper-unitriangular matrix realization of $\mathrm{Heis}(\mathbb{Z}_p)$, the open conjecture for $\mathrm{AutCl}(\mathrm{Heis}(\mathbb{Z}_p))$ ($p$ odd prime) as `HeisAutClConjecture : Prop` (Problem 4), the autoprojectivity quotient poset $\mathrm{AutCl}'(G)$ (Problem 3), and unconditional non-degenerate witnesses for all sections.

## Section-to-Module Mapping

| Paper Section | Informal Content | Lean Module |
| :--- | :--- | :--- |
| Section 1 (Theorems 1.1–1.2, Remark 1, Figure 1) | Subgroup classifications of $D_n$ and $Q_{4m}$; lattice $M_2$ | `Papers/arxiv_2511_00433/DihedralSubgroups.lean`, `Papers/arxiv_2511_00433/QuaternionSubgroups.lean` |
| Section 2 (Lemma 2.1, Theorems 2.2 & 2.6, Examples 1–2, Remarks 2–3) | Poset $\mathrm{AutCl}(G)$, complemented-lattice transfer, $\mathbb{Z}_n$, $K_4$, $Q_8$, Birkhoff's $M_3$–$N_5$ theorem | `Papers/arxiv_2511_00433/Defs.lean`, `Papers/arxiv_2511_00433/GeneralPoset.lean` |
| Section 2 (Theorems 2.3–2.5, 2.7–2.8, Remark 4, Corollary 2.8.1, Figures 2–4) | $\mathrm{Aut}(D_n)$, lattice structure, prime-power/semiprime cases, and distributivity/modularity of $\mathrm{AutCl}(D_n)$ | `Papers/arxiv_2511_00433/DihedralAutomorphisms.lean`, `Papers/arxiv_2511_00433/Dihedral.lean` |
| Section 2 (Theorems 2.9–2.12, Figures 5–8) | $\mathrm{Aut}(Q_{4m})$, lattice structure, and distributivity of $\mathrm{AutCl}(Q_{4m})$ | `Papers/arxiv_2511_00433/QuaternionAutomorphisms.lean`, `Papers/arxiv_2511_00433/Quaternion.lean` |
| Section 3 (Theorems 3.1–3.3) | Unique subgroup of order $p$, Suzuki bound, and chain characterization of $\mathrm{AutCl}(G)$ | `Papers/arxiv_2511_00433/PGroupChainLemmas.lean`, `Papers/arxiv_2511_00433/ChainCharacterization.lean` |
| Section 4 (Problems 1–4, Conjecture, Figure 9) | Open problems, $\mathrm{AutCl}'(G)$, and conjecture on $\mathrm{AutCl}(\mathrm{Heis}(\mathbb{Z}_p))$ | `Papers/arxiv_2511_00433/OpenProblems.lean` |
