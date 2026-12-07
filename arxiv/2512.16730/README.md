# Formalization of *A note on the triple product property for finite groups with abelian normal subgroups of prime index* (`arXiv:2512.16730v7`)

> This formalization is of v7 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor statement discrepancies encountered while formalizing Sandeep R. Murthy, *A note on the triple product property for finite groups with abelian normal subgroups of prime index* (`arXiv:2512.16730v7`, `subgroup-tpp-ratio-paper.tex`). Neither item affects the validity of the main prime-index theorems in Section 4 (Theorem 4.1 and Corollary 4.3).

---

### 1. Proposition 2.5(1) (`\label{PairSizes}`, lines 207–213, `arXiv:2512.16730v7`): $|X^{-1} Y| = |X||Y|$ vs. $|X Y| = |X||Y|$

- **Source location**: `subgroup-tpp-ratio-paper.tex`, Section 2, Proposition 2.5(1) (`\label{PairSizes}`, lines 207–213, `arXiv:2512.16730v7`), citing H. Cohn and C. Umans, *Proceedings of FOCS 2003*, Lemma 3.1.
- **Statement in manuscript**: For a basic TPP triple $(S, T, U)$ of a finite group $G$ and distinct members $X, Y \in \{S, T, U\}$, the map $(x, y) \mapsto x^{-1} y$ on $X \times Y \to G$ is injective, *"and $|XY| = |X||Y| \le |G|$, where the equality holds only if $Z = \{1\}$, where $Z \in \{S, T, U\} \setminus \{X, Y\}$."*
- **Mathematical note**: Injectivity of $(x, y) \mapsto x^{-1} y$ establishes $|X^{-1} Y| = |X||Y| \le |G|$ (as stated in Cohn and Umans, Lemma 3.1), rather than $|X Y| = |X||Y|$. While $X^{-1} = X$ holds whenever $X$ is a subgroup (which is the only case invoked later in Sections 3–4), for general subset basic TPP triples of non-abelian finite groups $|X Y|$ can be strictly smaller than $|X||Y|$ because $X^{-1} X$ need not coincide with the right quotient set $Q(X) = X X^{-1}$.
- **Counterexample and formalization**:
  - **Counterexample** (`Papers.arxiv_2512_16730.exists_basicTripleProduct_natCard_mul_eq_four_and_six` and `Papers.arxiv_2512_16730.exists_basicTripleProduct_natCard_mul_ne` in `Papers/arxiv_2512_16730/CosetDecomposition.lean`): In $G = S_3$ (`Equiv.Perm (Fin 3)`, order $6$), the subsets $S = \{1, (0\,1\,2), (0\,1)\}$, $T = \{1, (1\,2)\}$ (matching Lean's composition order, where $(0\,1)(1\,2) = (0\,1\,2)$ and $(0\,1\,2)(1\,2) = (0\,1)$), and $U = \{1\}$ form a basic TPP triple with $S \cap T \cap U = \{1\}$ and $S \neq T$, yet $|S T| = 4 \neq 6 = |S||T|$ while $|S^{-1} T| = 6 = |G|$.
  - **Amended statements** (`PaperLib/GroupTheory/TripleProduct/Capacity.lean`): `Set.IsTripleProduct.natCard_inv_mul_left_mid` proves $|S^{-1} T| = |S||T|$; `Set.IsTripleProduct.natCard_mul_of_inv_eq_self` and `Subgroup.IsTripleProduct.natCard_mul_left_mid` prove $|S T| = |S||T|$ when $S^{-1} = S$ (in particular for subgroups); and `Set.IsTripleProduct.natCard_mul_le` and `Set.IsBasicTripleProduct.right_eq_singleton_one_of_natCard_mul_eq` prove $|S||T| \le |G|$ with equality implying $U = \{1\}$.

---

### 2. Section 5 & Conjecture 5.1 (lines 416 and 418–420, `arXiv:2512.16730v7`): Smallest Prime Factor of $|G|$ vs. Smallest Prime Cyclic-Subgroup Index

- **Source location**: `subgroup-tpp-ratio-paper.tex`, Section 5, line 416 (*"Noting that subgroups of smallest prime index are always normal"*) and Conjecture 5.1 (lines 418–420, `arXiv:2512.16730v7`: *"If $G$ is a group with a cyclic normal subgroup of prime index $p$ ... $\rho(G) \le \frac{p^2}{2p - 1}$. For this bound to be as tight as possible $p$ can be taken to be the smallest such prime, in which case the cyclic subgroup of index $p$ will necessarily be normal."*).
- **Mathematical note**: A subgroup $H \le G$ of prime index $p$ is guaranteed to be normal in $G$ when $p$ equals the **smallest prime divisor of $|G|$** (`(Nat.card G).minFac`). However, if $p$ is merely the smallest prime for which $G$ possesses a cyclic subgroup of index $p$, a cyclic subgroup of index $p$ need not be normal in $G$.
- **Counterexample and formalization**:
  - **Counterexample** (`Papers.arxiv_2512_16730.exists_isCyclic_min_prime_index_not_normal` in `Papers/arxiv_2512_16730/ConcludingRemarks.lean`): In the finite affine group $G = \mathrm{AGL}_1(\mathbb{F}_5)$ (`TauCeti.AffineGroup (ZMod 5)`, order $20 = 2^2 \cdot 5$), every element satisfies $g^4 = 1$ or $g^5 = 1$, so $G$ has no element of order $10$ (hence no cyclic subgroup of index $2$) and no subgroup of index $3$. The linear stabilizer $H \cong (\mathbb{Z}/5\mathbb{Z})^\times \cong C_4$ is cyclic of prime index $p = 5$, which is therefore the smallest prime occurring as the index of a cyclic subgroup of $G$, yet $H$ is not normal in $G$.
  - **Sharp formalization** (`PaperLib/GroupTheory/TripleProduct/Conjectures.lean`): `Group.CyclicPrimeIndexTppConjecture` formalizes the main statement of Conjecture 5.1 with explicit `[H.Normal]`, `Group.strictMonoOn_primeIndexTppBound` proves that $p \mapsto \frac{p^2}{2p - 1}$ is strictly increasing on $[1, \infty)$, and `Group.CyclicPrimeIndexTppConjecture.tppRatio_le_of_index_eq_minFac_card` proves that `[H.Normal]` can be omitted whenever `H.index = (Nat.card G).minFac`.

## Source & Attribution

- **Title**: *A note on the triple product property for finite groups with abelian normal subgroups of prime index*
- **Author**: Sandeep R. Murthy
- **Source**: https://arxiv.org/abs/2512.16730 (`arXiv:2512.16730v7`, submitted `2026-01-09`, updated `2026-01-12`, manuscript dated `11 December 2025`; `subgroup-tpp-ratio-paper.tex`)
- **Copyright**: Copyright © 2025–2026 Sandeep R. Murthy, retained under the license below.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of `CC BY 4.0`, the original work is provided "as-is" and "as-available", without warranties or conditions of any kind.
- **Modifications & Adaptation**: These Lean 4 modules (`Papers/arxiv_2512_16730.lean` and `Papers/arxiv_2512_16730/*.lean`) together with `README.md` constitute an AI-generated mathematical formalization adapted from the `arXiv:2512.16730v7` LaTeX manuscript.
- **Non-Endorsement**: Nothing in this formalization or documentation implies endorsement, approval, or sponsorship by the original author or licensors.

---

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Group.CyclicIndexTwoTppConjecture` and `Group.CyclicPrimeIndexTppConjecture` (`PaperLib.GroupTheory.TripleProduct.Conjectures`) are formalized as `Prop` definitions, not axioms.

---

## Mathematical Scope

All proved theorems in `Papers.arxiv_2512_16730` and its supporting `PaperLib.GroupTheory.TripleProduct` modules are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and no megatheorems.

- **Proved results**: Every definition, observation, proposition, lemma, theorem, example, and corollary in Sections 1–5 of `subgroup-tpp-ratio-paper.tex` (`arXiv:2512.16730v7`) is formalized and proved under standard Lean axioms, including the main prime-index subgroup TPP ratio bound $\rho_0(G) \le \frac{p^2}{2p - 1}$ and its equality characterization witnessing the achieving subgroup TPP triple $(S, T, U)$ and proper subgroup $S_0 T_0 U_0 < H$ of index $2p - 1$ (Theorem 4.1), the dihedral equality illustration (Example 4.2), the $(2p - 1) \nmid |G|$ and finite $p$-group corollaries (Corollary 4.3), the dihedral bound $\rho_0(D_{2n}) \le \frac{4}{3}$ together with the exact dichotomy $\rho_0(D_{2n}) = \frac{4}{3}$ if $3 \mid n$ and $1$ otherwise, the order-$21$ metacyclic example $C_7 \rtimes C_3$ realizing a $(3, 3, 3)$ subgroup TPP triple, and the order-$32$ group $(C_2)^4 \rtimes C_2$ realizing a $(6, 4, 2)$ subset TPP triple with $\rho(G) \ge \frac{3}{2} > \frac{4}{3}$.
- **Open conjectures**: Conjecture 1.3 (Hedtke–Murthy 2012, Conjecture 7.6) and Conjecture 5.1 (the prime-index cyclic normal subgroup generalization) are formalized as `Prop` predicates (`Group.CyclicIndexTwoTppConjecture` and `Group.CyclicPrimeIndexTppConjecture`) in `PaperLib.GroupTheory.TripleProduct.Conjectures`, together with proved structural reductions showing that Conjecture 5.1 at $p = 2$ implies Conjecture 1.3, that $p \mapsto \frac{p^2}{2p - 1}$ is strictly increasing on $[1, \infty)$, and that normality holds automatically when $p$ equals the smallest prime factor of $|G|$.

---

## Section-to-Module Mapping

| Paper section (`subgroup-tpp-ratio-paper.tex`, `arXiv:2512.16730v7`) | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| **Section 1: Introduction** (Def. 1.1, eqs. (1.1)–(1.7), Obs. 1.2, Conj. 1.3) | `PaperLib.GroupTheory.TripleProduct.Basic`, `PaperLib.GroupTheory.TripleProduct.Capacity`, `PaperLib.GroupTheory.TripleProduct.Conjectures` | `Set.IsTripleProduct`, `Subgroup.IsTripleProduct`, `Subgroup.isTripleProduct_iff`, `Group.subgroupTppCapacity`, `Group.subgroupTppRatio`, `Group.tppCapacity`, `Group.tppRatio`, `Set.IsTripleProduct.natCard_mul_add_sub_one_le`, `Group.tppCapacity_le_neumannBound`, `Group.tppCapacity_lt_natCard_rpow_three_halves`, `Group.CyclicIndexTwoTppConjecture` |
| **Section 2: Elementary Properties of TPP Triples** (Def. 2.1 `\label{BasicTPPTriple}`, Thm. 2.2 `\label{HM}`, Obs. 2.3 `\label{Invariance}`, Obs. 2.4 `\label{SetClosureToSubgroups}`, Prop. 2.5 `\label{PairSizes}`) | `PaperLib.GroupTheory.TripleProduct.Basic`, `PaperLib.GroupTheory.TripleProduct.Capacity`, `Papers.arxiv_2512_16730.CosetDecomposition` | `Set.IsBasicTripleProduct`, `Set.isBasicTripleProduct_iff_one_mem`, `Set.rightQuotient`, `Set.quotientSet`, `Set.isTripleProduct_iff_quotientSet_inter`, `Subgroup.isTripleProduct_iff_coe_inter`, `Set.IsTripleProduct.perm`, `Set.IsTripleProduct.translate`, `Set.IsTripleProduct.toBasic`, `Set.IsBasicTripleProduct.preimage_subtypeVal`, `Set.IsTripleProduct.natCard_inv_mul_left_mid`, `Set.IsBasicTripleProduct.right_eq_singleton_one_of_natCard_mul_eq`, `Set.IsTripleProduct.natCard_triple_mul_le`, `Papers.arxiv_2512_16730.exists_basicTripleProduct_natCard_mul_ne` |
| **Section 3: Coset Decomposition of TPP Triples** (Def. 3.1 `\label{CosetDecomp}`, Obs. 3.2 `\label{CosetM}`, Lem. 3.3 `\label{DisjTPPSets}`) | `Papers.arxiv_2512_16730.CosetDecomposition` | `Papers.arxiv_2512_16730.cosetSlice`, `Papers.arxiv_2512_16730.cosetSupport`, `Papers.arxiv_2512_16730.quotientSubgroupOfEquivCosetSupport`, `Papers.arxiv_2512_16730.natCard_cosetSupport_eq_relIndex`, `Papers.arxiv_2512_16730.cosetSupportSubgroup`, `Papers.arxiv_2512_16730.natCard_triple_mul_le_relIndex_div_index_mul_natCard`, `Papers.arxiv_2512_16730.restrictionJoin`, `Papers.arxiv_2512_16730.leftCosetOfSupport`, `Papers.arxiv_2512_16730.disjoint_inv_cosetSlice_mul_of_ne_one`, `Papers.arxiv_2512_16730.disjoint_inv_cosetSlice_mul_of_ne`, `Papers.arxiv_2512_16730.disjoint_inv_cosetSlice_mul_cross_of_ne_one`, `Papers.arxiv_2512_16730.leftCosetOfSupport_ne_quotientEquivOfEq_of_ne_one` |
| **Section 4: The Main Result for Subgroup TPP Ratio** (Thm. 4.1 `\label{MABQuoPrime}`, Ex. 4.2 `\label{DihedralGroupExm}`, Cor. 4.3) | `Papers.arxiv_2512_16730.PrimeIndexBound` | `Papers.arxiv_2512_16730.subgroupTppRatio_le_of_isMulCommutative_normal_index_prime`, `Papers.arxiv_2512_16730.eq_primeIndexBound_imp_restrictionJoin`, `Papers.arxiv_2512_16730.dvd_and_exists_natCard_eq_of_subgroupTppRatio_eq`, `Papers.arxiv_2512_16730.subgroupTppRatio_le_half_prime_of_not_dvd`, `Papers.arxiv_2512_16730.subgroupTppRatio_eq_one_of_index_two_of_not_three_dvd`, `Papers.arxiv_2512_16730.three_le_of_one_lt_subgroupTppRatio_of_not_dvd`, `Papers.arxiv_2512_16730.subgroupTppRatio_eq_one_of_isPGroup_index_prime` |
| **Section 5: Concluding Remarks** (Dihedral dichotomy, $C_7 \rtimes C_3$, Conj. 5.1, $(C_2)^4 \rtimes C_2$, $\mathrm{AGL}_1(\mathbb{F}_5)$) | `Papers.arxiv_2512_16730.PrimeIndexBound`, `Papers.arxiv_2512_16730.ConcludingRemarks`, `PaperLib.GroupTheory.TripleProduct.Conjectures` | `Papers.arxiv_2512_16730.subgroupTppRatio_dihedralGroup_le_four_thirds`, `Papers.arxiv_2512_16730.subgroupTppRatio_dihedralGroup`, `Papers.arxiv_2512_16730.exists_isTripleProduct_three_three_three_metacyclicOrder21Subgroup`, `Group.CyclicPrimeIndexTppConjecture`, `Papers.arxiv_2512_16730.exists_abelian_normal_index_two_tppRatio_gt_four_thirds`, `Papers.arxiv_2512_16730.exists_isCyclic_min_prime_index_not_normal` |

---
