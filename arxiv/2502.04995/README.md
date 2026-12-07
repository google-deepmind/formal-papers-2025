# Formalization of `arXiv:2502.04995`: A Variant of the Bravyi–Terhal Bound for Arbitrary Boundary Conditions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of:

> François Arnault, Philippe Gaborit, Wouter Rozendaal, Nicolas Saussay, and Gilles Zémor,
> *A Variant of the Bravyi–Terhal Bound for Arbitrary Boundary Conditions*,
> [`arXiv:2502.04995`](https://arxiv.org/abs/2502.04995),
> DOI: [`10.1109/tit.2025.3629670`](https://doi.org/10.1109/tit.2025.3629670),
> *IEEE Transactions on Information Theory* (2026).

All formalized definitions, intermediate lemmas, main bounds, counterexamples, and non-vacuity witnesses compile with zero `sorry`s and are verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified during formalization of *A Variant of the Bravyi–Terhal Bound for Arbitrary Boundary Conditions* (`arXiv:2502.04995`, DOI: `10.1109/tit.2025.3629670`) against the compiled source `main.tex`.

### 1. Missing Both-Blocks-Nonzero Hypothesis in Lemma 4.2 (`main.tex:393-395`)

* **Statement in source**: Section 2.2 (`main.tex:172`) states that an Abelian 2BGA code defined by $\mathbf{A} = \sum_{g \in G} a_g \mathbb{B}(g)$ and $\mathbf{B} = \sum_{g \in G} b_g \mathbb{B}(g)$ is non-trivial *"whenever $\mathbf{A}$ or $\mathbf{B}$ is non-zero"*. Lemma 4.2 (`main.tex:393-395`) then asserts that any non-trivial Abelian 2BGA code is equivalent to an Abelian 2BGA code whose parity-check matrices $\tilde{\mathbf{H}}_X = [\tilde{\mathbf{A}} \mid \tilde{\mathbf{B}}]$ and $\tilde{\mathbf{H}}_Z = [\tilde{\mathbf{B}}^\top \mid \tilde{\mathbf{A}}^\top]$ satisfy $\tilde{a}_e = \tilde{b}_e = 1$.
* **Issue**: When one block vanishes (for instance $b = 0$ and $a \neq 0$), the step in the proof (`main.tex:399`) picking $g_b \in G$ with $b_{g_b} = 1$ cannot be executed, and the claim fails even when the code encodes logical qubits ($k > 0$). In any Abelian 2BGA code with $b = 0$, every physical qubit lies solely in the support of $X$-stabilizers (left block) or solely in the support of $Z$-stabilizers (right block), so each qubit sees at most $2$ local binary symplectic projections across the entire stabilizer group. By contrast, whenever $\tilde{a}_e = \tilde{b}_e = 1$, every qubit sees all $4$ values of $\mathbb{F}_2 \times \mathbb{F}_2$ in the stabilizer group.
* **Formalized counterexample**: `Papers.arxiv_2502_04995.lemma_4_2_counterexample` (`Papers/arxiv_2502_04995/AbelianTwoBlockDefs.lean`) and the cross-group refutation `Papers.arxiv_2502_04995.lemma_4_2_disproof` (`Papers/arxiv_2502_04995/AbelianTwoBlockBound.lean`), proved under standard Lean axioms using $G = \mathbb{Z}_2$ (`Multiplicative (ZMod 2)`), $a = \mathbf{1}_G$, and $b = 0$ (which has $a \neq 0$ and $k = 2$ logical qubits, yet is neither locally Clifford nor CSS equivalent to any Abelian 2BGA code with $a'_e = b'_e = 1$ over any finite abelian group $G'$).
* **Formalization**: Assuming both blocks are nonzero ($a \neq 0 \wedge b \neq 0$), `Papers.arxiv_2502_04995.abelian2BGA_equiv_one_mem_supp` establishes the claimed CSS equivalence unconditionally while preserving the block support cardinalities.

### 2. Clarifications in Section 4 (`main.tex:384-387` and `main.tex:416`)

* **Code length wording (`main.tex:386`)**: Theorem 4.1 writes *"code of length $n$"* whereas the total physical qubit count of an Abelian 2BGA code over a group $G$ of order $n = |G|$ is $2n$, matching the abstract (`main.tex:74`), Section 1.3 (`main.tex:110`), Section 2.2 (`main.tex:172`), and the proof of Theorem 4.1 (`main.tex:458`). The formalization states Theorem 4.1 with $n = |G|$ (code length $2|G|$).
* **Subgroup size threshold in coset reduction (`main.tex:386, 416`)**: Theorem 4.1 states the condition $n^{1/D} \ge 8\sqrt{\gamma_D}$, and passing from $G$ to $H = \mathrm{im}(\Psi)$ of order $n' = |H|$ leaves the intermediate regime $(n')^{1/D} < 8\sqrt{\gamma_D} \le n^{1/D}$ unaddressed by a direct call to Theorem 3.6 on $H$. In fact, whenever $(n')^{1/D} < 8\sqrt{\gamma_D}$ (for any $D \ge 1$), the CSS coset Singleton bound already yields $d \le \mathrm{rank}(\tilde{\mathbf{H}}_X) + 1 \le n' = (n')^{1/D}(n')^{(D-1)/D} < 8\sqrt{\gamma_D}\,n^{(D-1)/D} < 2\sqrt{\gamma_D}(\sqrt{D} + 4)n^{(D-1)/D}$ since $2(\sqrt{D} + 4) > 8$. Consequently, `Papers.arxiv_2502_04995.abelian2BGA_minDist_lt` establishes Theorem 4.1 unconditionally without requiring the superfluous threshold $n^{1/D} \ge 8\sqrt{\gamma_D}$ (while `toricCode_joint_witness` still verifies the paper's threshold explicitly on the $10 \times 10$ toric code).
* **Weight and single-block edge cases (`main.tex:386, 458`)**: The proof of Theorem 4.1 (`main.tex:458`) adds the requirement $w \ge 4$; indeed `Papers.arxiv_2502_04995.two_le_suppDim_of_one_mem_supp_of_pos_numLogicalQubits` shows that $a_e = b_e = 1$ and $k > 0$ already force $w \ge 4$ and $D = w - 2 \ge 2$. Moreover, `Papers.arxiv_2502_04995.abelian2BGA_minDist_lt_of_weight_ge_three` establishes that Theorem 4.1 continues to hold for all generator weights $w \ge 3$ ($D = w - 2 \ge 1$), even when $a = 0$, $b = 0$, or $k = 0$.

## Source & Attribution

- **Title**: *A Variant of the Bravyi–Terhal Bound for Arbitrary Boundary Conditions*
- **Author(s)**: François Arnault, Philippe Gaborit, Wouter Rozendaal, Nicolas Saussay, Gilles Zémor
- **Copyright**: Copyright © 2026 François Arnault, Philippe Gaborit, Wouter Rozendaal, Nicolas Saussay, Gilles Zémor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.04995 (`arXiv:2502.04995v2`); DOI: https://doi.org/10.1109/tit.2025.3629670; IEEE Transactions on Information Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

Every compiled mathematical definition, proposition, lemma, and theorem in `main.tex` (Sections 2–4) is formalized faithfully in Lean 4 on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. A missing non-vanishing hypothesis identified in Lemma 4.2 is resolved via formal counterexamples, an adjusted formulation, and full proofs of all downstream claims (see `## Formalization Notes`):

* **Lemma 4.2 (`main.tex:393-395`)**: Literally applied to any non-trivial Abelian 2BGA code ($a \neq 0 \vee b \neq 0$), the claim fails when one block vanishes: `Papers.arxiv_2502_04995.lemma_4_2_counterexample` and `Papers.arxiv_2502_04995.lemma_4_2_disproof` show that on $G = \mathbb{Z}_2$ with $a = \mathbf{1}_G$ and $b = 0$ ($k = 2$), no Abelian 2BGA code with $a'_1 = b'_1 = 1$ over any finite abelian group $G'$ is CSS or locally Clifford equivalent. Assuming $a \neq 0 \wedge b \neq 0$, `Papers.arxiv_2502_04995.abelian2BGA_equiv_one_mem_supp` establishes the claimed equivalence sharply.
* **Theorem 4.1 (`main.tex:384-387`)**: `Papers.arxiv_2502_04995.abelian2BGA_minDist_lt` proves the upper bound $d < 2\sqrt{\gamma_D}(\sqrt{D} + 4)\,|G|^{(D-1)/D}$ (with total code length $2|G|$) unconditionally without needing the redundant threshold $|G|^{1/D} \ge 8\sqrt{\gamma_D}$, which follows automatically on the sub-threshold subgroup $H = \mathrm{im}(\Psi)$ from the CSS coset Singleton bound. `Papers.arxiv_2502_04995.abelian2BGA_minDist_lt_of_weight_ge_three` further covers all generator weights $w \ge 3$ ($D = w - 2 \ge 1$), including single-block and $k = 0$ codes.
* **Joint Non-Vacuity Witness**: `Papers.arxiv_2502_04995.toricCode_joint_witness` constructs Kitaev's $10 \times 10$ toric code (`ToricGroup = Multiplicative (ZMod 10 × ZMod 10)`, length `200`, $w = 4$, $D = 2$, $k > 0$) and verifies all Theorem 4.1 hypotheses simultaneously—including the explicit $100^{1/2} \ge 8\sqrt{\gamma_2}$ threshold—under standard Lean axioms.

## Module Structure

All paper declarations live inside `namespace Papers.arxiv_2502_04995`, exported by [`Papers/arxiv_2502_04995.lean`](Papers/arxiv_2502_04995/):

* [`BravyiTerhalBound.lean`](Papers/arxiv_2502_04995/BravyiTerhalBound.lean) — Quotient lattice vertices $\mathbb{Z}^D / \Lambda$ and covolume (`latticeQuotientVertices`, `covolume_eq_natCard_latticeQuotientVertices`), Cleaning Lemma (`cleaning_lemma`, Lemma 3.7), minimal $(D-1)$-sublattice good basis (`exists_good_lattice_basis`, Lemma 3.8), final Gram–Schmidt norm bound (`norm_gramSchmidt_last_ge`, Lemma 3.9), parallelotope slice partition (`sliceRegion`, `sliceQubits`), cyclic-adjacency distance bound (`minDist_le_sliceQubits_card`, Lemma 3.10), integer lattice-point count (`ncard_zLattice_inter_sliceRegion_le`, Lemma 3.11), radius-$\rho$ cyclic adjacency (`cycAdj_of_ball_support`, Lemma 3.12), slice parameters $\mu, \lambda$ (`btMu_even_and_btLambda_lt`, Lemma 3.13), and the generalized Bravyi–Terhal bound (`bravyiTerhal_bound`, Theorem 3.6).
* [`AbelianTwoBlockDefs.lean`](Papers/arxiv_2502_04995/AbelianTwoBlockDefs.lean) — Left-multiplication permutation and group-algebra matrices (`groupPermMatrix`, `groupAlgMatrix`, `groupAlgMatrix_mul_comm`), Abelian 2BGA CSS codes (`abelian2BGACode`, `rank_hX_eq_rank_hZ_abelian2BGA`, `even_numLogicalQubits_abelian2BGA`, `distX_eq_distZ_abelian2BGA`), CSS and local Clifford code equivalences (`CSSCodeEquiv`, `LocalCliffordStabilizerEquiv`), Lemma 4.2 adjusted formulation (`abelian2BGA_equiv_one_mem_supp`) and counterexample (`lemma_4_2_counterexample`), homomorphism $\Psi : \mathbb{Z}^{r+s} \to G$ (`psiHom`, `psiSubgroup`), coset direct-sum reduction (`abelian2BGA_equiv_replicate_subgroup`, Lemma 4.3), kernel lattice $\ker \Psi \le \mathbb{Z}^D$, and radius-$1$ geometric locality (`abelian2BGA_subgroup_geometrically_local`, Lemma 4.4).
* [`AbelianTwoBlockBound.lean`](Papers/arxiv_2502_04995/AbelianTwoBlockBound.lean) — Hermite constant lower bound $1 \le \gamma_D$ (`one_le_latticeHermite`), main distance bound for Abelian 2BGA codes (`abelian2BGA_minDist_lt`, Theorem 4.1), extended $w \ge 3$ bound (`abelian2BGA_minDist_lt_of_weight_ge_three`), cross-group Lemma 4.2 refutation (`lemma_4_2_disproof`), and Kitaev $10 \times 10$ toric code witness (`toricCode_joint_witness`).

### Shared Upstream Library Foundations Used

* `PaperLib.InformationTheory.Coding.StabilizerCode.{Defs,Basic}` — Multi-qubit Pauli groups (`InformationTheory.Coding.PauliOp`), stabilizer codes (`InformationTheory.Coding.StabilizerCode`), Cleaning Lemma, multi-region separated correctability, CSS codes (`InformationTheory.Coding.CSSCode`), information-set coset Singleton bound, and replicated CSS codes (Section 2.1, Lemma 3.7, Lemma 4.3).
* `PaperLib.NumberTheory.GeometryOfNumbers.HermiteRankin.{Defs,Basic}` — Proper quotient lattice metric and coset attainment (`QuotientAddGroup.dist_mk_eq_sInf`, `QuotientAddGroup.exists_dist_mk_eq_norm_sub`), Minkowski convex body theorem and $\gamma_D \le 1 + D/4$, Hermite and Rankin invariants, Rankin duality $\gamma_{D,r} = \gamma_{D,D-r}$, and maximal final Gram–Schmidt vector existence (Sections 3.1–3.2, Lemmas 3.8–3.9).
* `PaperLib.MeasureTheory.Integral.PeriodicCube` — $\mathbb{Z}^D$ lattice (`MeasureTheory.zLattice`) and unit cube fundamental domain (`MeasureTheory.unitCubeIco`).

## Source Correspondence

| Paper Reference (`main.tex`) | Description | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 2.1 (`main.tex:131-164`) | Pauli group, stabilizer codes, CSS codes, $d = \min(d_X, d_Z)$ | `InformationTheory.Coding.{PauliOp, StabilizerCode, CSSCode}`, `InformationTheory.Coding.CSSCode.minDist_toStabilizerCode` |
| Section 2.2 (`main.tex:166-175`) | Group algebra matrices, Abelian 2BGA codes, $\mathrm{rank}\,\mathbf{H}_X = \mathrm{rank}\,\mathbf{H}_Z$, $k$ even, $d_X = d_Z$ | `groupPermMatrix`, `groupAlgMatrix`, `abelian2BGACode`, `rank_hX_eq_rank_hZ_abelian2BGA`, `even_numLogicalQubits_abelian2BGA`, `distX_eq_distZ_abelian2BGA` |
| Def 3.1 & Prop 3.2 (`main.tex:185-200`) | Lattices, covolume, fundamental domain, quotient metric and attainment | `IsZLattice`, `QuotientAddGroup.dist_mk_eq_sInf`, `QuotientAddGroup.exists_dist_mk_eq_norm_sub` |
| Def 3.3, Thm 3.4, Def 3.5 (`main.tex:207-230`) | Hermite constant, Minkowski theorem ($\gamma_D \le 1 + D/4$), Rankin constant & duality | `ZLattice.hermiteInvariant`, `ZLattice.latticeHermite`, `ZLattice.exists_nonzero_mem_of_convex_volume_gt`, `ZLattice.latticeHermite_le_one_add_div_four`, `ZLattice.rankinInvariant`, `ZLattice.latticeRankinConstant_duality` |
| Theorem 3.6 (`main.tex:236-245`) | Bravyi–Terhal bound on $\mathbb{Z}^D / \Lambda$ | `Papers.arxiv_2502_04995.bravyiTerhal_bound` |
| Lemma 3.7 (`main.tex:252-255`) | Cleaning Lemma | `Papers.arxiv_2502_04995.cleaning_lemma` |
| Lemma 3.8 (`main.tex:264-278`) | Good basis of $\Lambda$ via Rankin invariant | `Papers.arxiv_2502_04995.exists_good_lattice_basis` |
| Lemma 3.9 (`main.tex:288-291`) | Lower bound on $\|u_D^*\|$ | `Papers.arxiv_2502_04995.norm_gramSchmidt_last_ge` |
| Lemma 3.10 (`main.tex:307-310`) | Slice-localized logical operator & distance bound | `Papers.arxiv_2502_04995.minDist_le_sliceQubits_card` |
| Lemma 3.11 (`main.tex:322-325`) | Bound on integer lattice points in $T_k / \Lambda$ | `Papers.arxiv_2502_04995.ncard_zLattice_inter_sliceRegion_le` |
| Lemma 3.12 (`main.tex:342-345`) | $\lambda \ge 2\rho$ implies at most two adjacent slices | `Papers.arxiv_2502_04995.cycAdj_of_ball_support` |
| Lemma 3.13 (`main.tex:362-365`) | Even $\mu \ge 4$ and $2\rho \le \lambda < 4\rho$ | `Papers.arxiv_2502_04995.btMu_even_and_btLambda_lt` |
| Theorem 4.1 (`main.tex:384-387`) | Abelian 2BGA distance bound (plus $w \ge 3$ & toric witness) | `Papers.arxiv_2502_04995.abelian2BGA_minDist_lt`, `Papers.arxiv_2502_04995.abelian2BGA_minDist_lt_of_weight_ge_three`, `Papers.arxiv_2502_04995.toricCode_joint_witness` |
| Lemma 4.2 (`main.tex:393-395`) | Equivalence to $a_e = b_e = 1$ (repaired; counterexamples logged) | `Papers.arxiv_2502_04995.abelian2BGA_equiv_one_mem_supp`, `Papers.arxiv_2502_04995.lemma_4_2_counterexample`, `Papers.arxiv_2502_04995.lemma_4_2_disproof` |
| Lemma 4.3 (`main.tex:408-415`) | Coset direct-sum decomposition & surjectivity onto $H$ | `Papers.arxiv_2502_04995.abelian2BGA_equiv_replicate_subgroup`, `Papers.arxiv_2502_04995.psiHomSub_surjective` |
| Lemma 4.4 (`main.tex:428-431`) | Radius-$1$ geometric locality on $\mathbb{Z}^{r+s} / \ker\Psi$ | `Papers.arxiv_2502_04995.abelian2BGA_subgroup_geometrically_local` |
