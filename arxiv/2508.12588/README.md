# On transitive permutation groups with exponential graph growth (`arXiv:2508.12588`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On transitive permutation groups with exponential graph growth*
- **Author(s)**: Đorđe Mitrović, Gabriel Verret
- **Copyright**: Copyright © 2025 Đorđe Mitrović, Gabriel Verret (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.12588 (`arXiv:2508.12588v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all definitions, lemmas, intermediate claims, and main theorems of Đorđe Mitrović and Gabriel Verret, *On transitive permutation groups with exponential graph growth* (`arXiv:2508.12588`, 2025), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Introduction & Conjectures)**:
  - Exponential graph growth (`Equiv.Perm.HasExponentialGraphGrowth`, Definition 1.1) and graph-restrictiveness (`Equiv.Perm.IsGraphRestrictive`).
  - **Theorem 1.2** (`Papers.arxiv_2508_12588.exponentialGraphGrowth_of_fixingSubgroup_compl_ne_bot`): every finite transitive permutation group $L \le \mathrm{Perm}(\Omega)$ admitting a nontrivial block $B$ such that $L_{(\Omega \setminus B)} \ne 1$ (`fixingSubgroup L Bᶜ ≠ ⊥`) has exponential graph growth.
  - **Conjecture 1.3** (`Equiv.Perm.BlockKernelExponentialGrowthConjecture`): the block-kernel characterization conjecture, together with its $(\Leftarrow)$ implication under pointwise complement fixers (`hasBlockKernelFixedComplement_and_exponentialGraphGrowth_of_compl_fixer`) and conditional characterization (`hasExponentialGraphGrowth_iff_of_blockKernelConjecture`).
  - **Conjecture 1.5** (`Equiv.Perm.AlmostAllTransitiveGroupsExpGrowthConjecture`): the asymptotic density conjecture $\lim_{n \to \infty} \mathrm{Exp}(n) / \mathrm{Perm}(n) = 1$.
  - **Table 1 & Observation 1.4**: unconditional small-degree benchmarks, including the unique transitive group of degree $4$ with exponential graph growth ($D_8 = \mathrm{Sym}(2) \wr \mathrm{Sym}(2) \le S_4$, `hasExponentialGraphGrowth_dihedralFourPermGroup`) and the non-exponential growth of transitive groups of degree $\le 2$ (`Equiv.Perm.not_hasExponentialGraphGrowth_of_natCard_le_two`). The external MAGMA census counts in Table 1 (`3,302,368` transitive groups of degree $\le 47$) are empirical database statistics and are not re-enumerated computationally.
- **Section 2 (Covers of Complete Bipartite Graphs)**:
  - **Lemma 2.1** (`Papers.arxiv_2508_12588.exists_bipartiteCoverData_large`): for every $n \ge 2$ and transitive $L \le \mathrm{Perm}(\mathrm{Fin}\, n)$, construction of arbitrarily large finite connected $n$-regular bipartite locally-$L$ pairs $(\Gamma, G)$ equipped with a $G$-invariant $2n$-part partition $\{X_i, Y_i\}_{i \in \mathrm{Fin}\, n}$, bipartition-swapping involution $f \in G$, and bipartition-preserving kernel $S$ projecting onto $L \times L$, realized via homological $p$-covers of $K_{n,n}$ for large odd primes $p$.
- **Section 3 (Proof of Theorem 1.2, Phases I–VIII)**:
  - **Phase I**: imprimitive block-coordinate bijection $\mathrm{Fin}\, k \times \mathrm{Fin}\, n \simeq \Omega$, coherent coset transversal $\ell_i \in L$, wreath embedding into $S_k \wr S_n$, and conjugation identities (`BlockWreathEmbedding`, `exists_blockWreathEmbedding`).
  - **Phases II–III**: lexicographic product $\Lambda = \Gamma[\overline{K_k}]$ (`lexGraph`) and bubble automorphisms $\overline{g}$ (`liftGraphIso`), $[a]_u$ (`bubblePerm`), and $\chi(a, P)$ (`partBubblePerm`).
  - **Phases IV–V (Claims 1–5)**: compatible triples (`IsCompatibleTriple`), subgroup $N \le \mathrm{Aut}(\Lambda)$ (`subgroupN`), stabilizer and local action $N_{(0, w)}^{\Lambda(0, w)} \cong L$ (`isPermIso_localPermGroup_subgroupN`), and locally-$L$ subgroup $D = \langle N, \overline{f} \rangle$ (`subgroupD`, `isLocallyPerm_subgroupD`).
  - **Phases VI–VIII (Claims 6–9)**: bubble-stabilizer product $M = \prod_{v} M_v$ (`subgroupM`), normality of $M$ in $H = \langle M, D \rangle$ (`subgroupM_normal_subgroupH`), stabilizer factorization $H_{(0, w)} = M_{(0, w)} D_{(0, w)}$ (`mem_stabilizer_subgroupH_iff`), local inclusion $M_{(0, w)}^{\Lambda(0, w)} \le N_{(0, w)}^{\Lambda(0, w)}$ (`exists_subgroupN_stabilizer_agree_neighborSet`), and exponential lower bound $|H_{(0, w)}| \ge |L_{(\Omega \setminus B_0)}|^{|V(\Lambda)|/k - 1}$ (`card_stabilizer_subgroupH_ge`).

## Module Structure

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Covers of Complete Bipartite Graphs) | `Papers/arxiv-2508.12588/BipartiteCovers.lean` | `BipartiteCoverData`, `baseBipartiteCoverData`, `liftBipartiteCoverData`, `exists_bipartiteCoverData_large` |
| Section 3, Phases I–III | `Papers/arxiv-2508.12588/WreathSetup.lean` | `BlockWreathEmbedding`, `exists_blockWreathEmbedding`, `lexGraph`, `liftGraphIso`, `bubblePerm`, `partBubblePerm` |
| Section 3, Phases IV–V (Claims 1–5) | `Papers/arxiv-2508.12588/CompatibleSubgroups.lean` | `IsCompatibleTriple`, `tripleIso`, `exists_compatibleTriple`, `subgroupN`, `isPermIso_localPermGroup_subgroupN`, `subgroupD`, `isLocallyPerm_subgroupD` |
| Section 3, Phases VI–VIII & Section 1 | `Papers/arxiv-2508.12588/MainTheorem.lean` | `bubbleKernelPerm`, `subgroupMv`, `subgroupM`, `subgroupH`, `subgroupM_normal_subgroupH`, `mem_stabilizer_subgroupH_iff`, `isLocallyPerm_subgroupH`, `card_stabilizer_subgroupH_ge`, `exponentialGraphGrowth_of_fixingSubgroup_compl_ne_bot`, `hasExponentialGraphGrowth_dihedralFourPermGroup` |
| Umbrella entry point | `Papers/arxiv-2508.12588.lean` | Re-exports all modules above |
