# On Minkowski--Weyl Theorem and Gordan's Lemma up to Symmetry (`arXiv:2505.11786v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Dinh Van Le, *"On Minkowski--Weyl theorem and Gordan's lemma up to symmetry"*, `arXiv:2505.11786v1` (single version, submitted 2025-05-17; compiled TeX source `Minkowski-Weyl-and-Gordan_arXiv.tex`), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s.

## Formalization Notes

The notes below record minor statement discrepancies and typographical slips observed while formalizing Dinh Van Le, *"On Minkowski--Weyl theorem and Gordan's lemma up to symmetry"* (`arXiv:2505.11786v1`, single version submitted 2025-05-17; compiled source `Minkowski-Weyl-and-Gordan_arXiv.tex`). All main theorems of the paper hold as intended once the missing hypotheses below are made explicit.

### 1. Lemma 3.8 (`l:Fim`, `arXiv:2505.11786v1`, lines 593–615): Missing Ordered-Cone Hypothesis on $A$

- **Compiled source statement**:
  > Suppose $\mathbf{u} \in \operatorname{cone}(A)$ for some $A \subseteq \mathbb{R}^n$. Then for any $i \in [n-1]$ and $m > n$, it holds that
  > $$F_{i,m}(\mathbf{u}) \subseteq \operatorname{cone}\Big(\bigcup_{\mathbf{a} \in A} F_{i,m}(\mathbf{a})\Big).$$
- **Note**:
  The operators $F_{i,m}(\mathbf{a})$ are defined in Section 3.3 (lines 477–481) for non-decreasing vectors $\mathbf{a} \in \mathbb{O}(\mathbb{R}^n)$ via $I_{m-n}(a_i, a_{i+1}) \subseteq \mathbb{O}([a_i, a_{i+1}]^{m-n})$. When $A \not\subseteq \mathbb{O}(\mathbb{R}^n)$, a generator $\mathbf{a} \in A$ may satisfy $a_i > a_{i+1}$, in which case $I_{m-n}(a_i, a_{i+1}) = \emptyset$ and hence $F_{i,m}(\mathbf{a}) = \emptyset$, even though a nonnegative combination $\mathbf{u} \in \operatorname{cone}(A)$ can still lie in $\mathbb{O}(\mathbb{R}^n)$.
- **Counterexample**:
  Take $n = 2$, $m = 3$, $i = 1$, $A = \{(1, 0), (0, 1)\} \subseteq \mathbb{R}^2$, and $\mathbf{u} = (1, 1) = (1, 0) + (0, 1) \in \operatorname{cone}(A) \cap \mathbb{O}(\mathbb{R}^2)$. Then $F_{1,3}(1, 1) = \{(1, 1, 1)\}$, whereas $F_{1,3}(1, 0) = \emptyset$ (because $1 > 0$) and $F_{1,3}(0, 1) = \{(0, 0, 1), (0, 1, 1)\}$. Since every vector in $\operatorname{cone}\{(0, 0, 1), (0, 1, 1)\}$ has first coordinate $0$, $(1, 1, 1) \notin \operatorname{cone}\big(\bigcup_{\mathbf{a} \in A} F_{1,3}(\mathbf{a})\big)$.
- **Resolution in Lean 4**:
  In `Papers/arxiv_2505_11786/MinkowskiWeyl.lean`, `F_insertSet_subset_hull` includes the hypothesis `hA : A ⊆ orderedSet n` (which also ensures `u ∈ orderedSet n`, since `orderedCone n` is convex and contains `orderedSet n`), under which the inclusion holds. In Theorem 3.3 (`t:Minkowski-Weyl`), Lemma 3.8 is only applied to $A = F_{2r} \subseteq \mathbb{O}(\mathbb{R}^{2r})$, so the main theorem is unaffected. The counterexample above is formalized in `F_insertSet_not_subset_hull_without_ordered`.

### 2. Lemma 4.6 (`l:between-monoid`, `arXiv:2505.11786v1`, lines 1155–1158): Integer Ambient Space and $n \ge 2$

- **Compiled source statement**:
  > Let $M_n \subseteq \mathbb{R}^n$ be a $\operatorname{Sym}(n)$-invariant normal monoid. If $(u_1, \dots, u_n) \in M_n$ and $v_{n-1}, v_n$ lie in the interval with the endpoints $u_{n-1}$ and $u_n$ such that $v_{n-1} + v_n = u_{n-1} + u_n$, then $(u_1, \dots, u_{n-2}, v_{n-1}, v_n) \in M_n$.
- **Note**:
  1. Throughout Section 2.3 (lines 349–368), monoids are submonoids of $\mathbb{Z}^{(\mathbb{N})}$ (locally $M_n \subseteq \mathbb{Z}^n$). Writing $M_n \subseteq \mathbb{R}^n$ without specifying $v_{n-1}, v_n \in \mathbb{Z}$ allows non-integral real points $(v_{n-1}, v_n)$ in the real interval between $u_{n-1}$ and $u_n$, for which $(u_1, \dots, u_{n-2}, v_{n-1}, v_n)$ does not even lie in $\mathbb{Z}^n$.
  2. The statement omits $n \ge 2$, which is required for the $(n-1)$-st and $n$-th coordinates $u_{n-1}, u_n$ to exist as distinct entries of $(u_1, \dots, u_n)$.
- **Counterexample**:
  Take $n = 2$ and $M_2 = \mathbb{Z}_{\ge 0}^2 \subseteq \mathbb{Z}^2 \subseteq \mathbb{R}^2$, which is a $\operatorname{Sym}(2)$-invariant positive normal affine monoid. For $\mathbf{u} = (0, 1) \in M_2$ and $v_1 = v_2 = \frac{1}{2} \in [0, 1]$, we have $v_1 + v_2 = 1 = 0 + 1$, yet $(v_1, v_2) = (\frac{1}{2}, \frac{1}{2}) \notin \mathbb{Z}^2$ and hence $(v_1, v_2) \notin M_2$.
- **Resolution in Lean 4**:
  In `Papers/arxiv_2505_11786/LocalGlobalMonoids.lean`, `between_mem_of_localSymInvariantInt_normal` is stated for `2 ≤ n`, `M_n : AddSubmonoid (Fin n → ℤ)`, and integer endpoints `a b : ℤ` lying between `u ⟨n - 2, _⟩` and `u ⟨n - 1, _⟩` with `a + b = u ⟨n - 2, _⟩ + u ⟨n - 1, _⟩`. The real-valued counterexample on $M_2 = \mathbb{Z}_{\ge 0}^2$ is formalized in `between_mem_real_counterexample`.

### 3. Minor Typographical Slips in Remarks and Proofs (`arXiv:2505.11786v1`)

- **Remark 3.11 (`r:W-M-improved`, lines 712–716)**:
  In $t = \max\{j \in [r] \mid u_{r-j} < 0 \text{ for some } (u_1, \dots, u_r) \in G_r\}$, at $j = r$ the subscript $r - j = 0$ falls outside $[r] = \{1, \dots, r\}$; the intended 1-based index from the right is $u_{r+1-j}$ (giving $u_r$ at $j = 1$ and $u_1$ at $j = r$).
- **Proof of Theorem 4.1 (`t:finte-generation`, line 876)**:
  In $\langle \mathbf{u}, \tau(\widetilde{\mathbf{w}})\rangle = \langle \mathbf{u}, \sigma(\mathbf{w})\rangle + 0 \cdot w_s = \langle \mathbf{u}, \sigma(\mathbf{w})\rangle$, the subscript $w_s$ is a typographical slip for $w_r$ (matching $\tau(\widetilde{\mathbf{w}}) = (\sigma(\mathbf{w}), w_r)$ on line 870).

## Source & Attribution

- **Title**: *Minkowski-Weyl theorem and Gordan's lemma up to symmetry*
- **Author(s)**: Dinh Van Le
- **Copyright**: Copyright © 2025 Dinh Van Le (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.11786 (`arXiv:2505.11786v1`, single version submitted 2025-05-17); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every declaration across all modules uses strictly the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Conjecture 1.1 (`cj:equi-Gordan`, originally proposed in Le--Römer 2023) is proved unconditionally in Theorem 6.1 (`equivariant_gordan`).
- **Carriers**: Global spaces are modeled on `ℕ →₀ ℝ`, `ℕ →₀ ℤ`, and `ℕ → ℝ`; local spaces are modeled on `Fin n → ℝ` and `Fin n → ℤ`; symmetric group actions use `Equiv.Perm.finitary ℕ` and `Equiv.Perm (Fin n)`; cones and monoids use `PointedCone ℝ`, `AddSubmonoid`, `PointedCone.latticePoints`, `AddSubmonoid.NSMulSaturated`, and `AffineAddMonoid.hilbertBasis`.
- **Source Discrepancies**: Two minor missing hypotheses in auxiliary lemmas (`l:Fim` and `l:between-monoid`) are made explicit in the formalized statements and accompanied by compiling counterexamples in `## Formalization Notes`, which also notes the subscript typo in Remark 3.11 (`r:W-M-improved`, an informal proof-sketch remark refining `t:Minkowski-Weyl`).

## Module Overview

| Module | Source Section | Summary |
|:--- |:--- |:--- |
| [`Papers/arxiv_2505_11786/Defs.lean`](Papers/arxiv_2505_11786/Defs.lean) | Section 2.1 | Ambient spaces, embeddings, support sizes, $\ell^1$-norms, Hilbert basis vectors, and `Sym`/`Sym(n)` actions |
| [`Papers/arxiv_2505_11786/ChainDefs.lean`](Papers/arxiv_2505_11786/ChainDefs.lean) | Sections 2.2–2.3, 3.1 | Global orthants, equivariant finite generation, rational cones, dual cones, and cone/monoid chains |
| [`Papers/arxiv_2505_11786/OrderedDualDefs.lean`](Papers/arxiv_2505_11786/OrderedDualDefs.lean) | Sections 2.3, 3.3 | Ordered cones `OO(ℝ^n)`/`OO^-(ℝ^n)`, step splicing `F_{i,m}(u)`, and classical Minkowski--Weyl/Gordan bridges |
| [`Papers/arxiv_2505_11786/MinkowskiWeyl.lean`](Papers/arxiv_2505_11786/MinkowskiWeyl.lean) | Sections 3.2–3.3 | Global restricted duality (`p:global-W-M`), local equivariant Minkowski--Weyl (`t:Minkowski-Weyl`), and examples |
| [`Papers/arxiv_2505_11786/LocalGlobalCones.lean`](Papers/arxiv_2505_11786/LocalGlobalCones.lean) | Section 4.1 | Support-reduction lemma (`l:support-reduction`) and cone local-global principles (`t:finte-generation`, `t:stabilizing-cones`) |
| [`Papers/arxiv_2505_11786/LocalGlobalMonoids.lean`](Papers/arxiv_2505_11786/LocalGlobalMonoids.lean) | Section 4.2 | Interval interpolation (`l:between-monoid`) and positive normal monoid local-global equivalence (`c:finte-generation-monoid`) |
| [`Papers/arxiv_2505_11786/NonPointedCones.lean`](Papers/arxiv_2505_11786/NonPointedCones.lean) | Section 5.1 | Classification of non-pointed `Sym`- and `Sym(n)`-invariant cones (`t:non-pointed-cones`, `p:non-pointed-local-cones`) |
| [`Papers/arxiv_2505_11786/NonPositiveMonoids.lean`](Papers/arxiv_2505_11786/NonPositiveMonoids.lean) | Section 5.2 | Lineality-unit equality (`l:positive-pointed`) and classification of non-positive symmetric normal monoids |
| [`Papers/arxiv_2505_11786/GordanExample.lean`](Papers/arxiv_2505_11786/GordanExample.lean) | Section 6 (Ex. 6.4) | Explicit Hilbert bases `H_n`, stability index `a + 1`, and sharpness for `G = {(-1, a)}` (`a ≥ 2`, `a ≥ 11`) |
| [`Papers/arxiv_2505_11786/Gordan.lean`](Papers/arxiv_2505_11786/Gordan.lean) | Sections 1, 6 | Equivariant Gordan's lemma (`t:Gordan` / `cj:equi-Gordan`) and explicit Hilbert basis / stability-index bounds |
| [`Papers/arxiv_2505_11786.lean`](Papers/arxiv_2505_11786/) | All | Top-level entry point re-exporting all modules |

## Source-to-Lean Correspondence

| Source Label (Lines) | Result | Lean Declaration(s) |
|:--- |:--- |:--- |
| `cj:equi-Gordan` (L231–234) | Equivariant Gordan's lemma (conjecture) | `equivariant_gordan` (`Gordan.lean`) |
| `l:dual-orbit` (L419–427) | Orthant alignment under `Sym × Sym` pairing | `dual_orbit_sign` (`MinkowskiWeyl.lean`) |
| `p:global-W-M` (L410–415) | Classification of restricted dual `C^* ∩ ℝ^{(ℕ)}` | `global_minkowski_weyl` (`MinkowskiWeyl.lean`) |
| `t:Minkowski-Weyl` (L491–496) | Local equivariant Minkowski--Weyl theorem | `local_minkowski_weyl_of_stabilizes_at`, `equivariant_minkowski_weyl`, `finite_equivariant_dual_generators_of_stabilizes_at` (`MinkowskiWeyl.lean`) |
| `e:dual-cone` (L500–520) | Dual chain computation for `(-2,-1,4), (-3,1,3)` | `coneStabilityIndex_example`, `example_dualCone_gen`, `example_dualCone_gen_reduced` (`MinkowskiWeyl.lean`) |
| `r:M-W` (L522–533) | Orbit vs. ordered generation & FG of `OO(C_n^*)` | `localSymOrbit_orderedCone_eq`, `ordered_orbit_gen_not_ordered_gen`, `ordered_localDualCone_fg` (`MinkowskiWeyl.lean`) |
| `l:simplex` (L545–548) | Simplex representation of `OO([a,b]^n)` | `orderedBox_eq_convexHull_binaryOrderedSet` (`MinkowskiWeyl.lean`) |
| `l:convex-hull` (L566–573) | Convex hull representation of `OO_{i,m}(u)` | `orderedInsertSet_eq_convexHull` (`MinkowskiWeyl.lean`) |
| `l:Fim` (L593–600) | Conic monotonicity of `F_{i,m}` | `F_insertSet_subset_hull`, `F_insertSet_not_subset_hull_without_ordered` (`MinkowskiWeyl.lean`) |
| `l:padding` (L630–637) | Rearrangement padding inequality | `padding_dotProduct_nonneg` (`MinkowskiWeyl.lean`) |
| `l:dual-cone` (L656–659) | Coordinate deletion on dual cones | `dropCoord_mem_localDualCone`, `drop_middle_mem_localDualCone` (`MinkowskiWeyl.lean`) |
| `c:global-dual-cone` (L732–739) | Explicit elements of global dual cone `C^*` | `globalDualCone_concat_mem` (`MinkowskiWeyl.lean`) |
| Example 3.13 (L786–796) | Global dual cone elements for `e:dual-cone` | `example_globalDualCone_elements` (`MinkowskiWeyl.lean`) |
| `t:finte-generation` (L812–831) | Local-global equivariant FG of cone chains | `local_global_fg_cone_tfae`, `isSymEquivFG_chainConeLimit_iff` (`LocalGlobalCones.lean`) |
| `t:stabilizing-cones` (L922–955) | Five-way characterization of stabilizing cone chains | `stabilizing_cone_chain_tfae`, `stabilizesAt_of_equiv_fg_bound` (`LocalGlobalCones.lean`) |
| `l:support-reduction` (L961–1034) | Coordinate support-reduction (`n ≥ 3p²`) | `support_reduction_local` (`LocalGlobalCones.lean`) |
| `c:finte-generation-monoid` (L1110–1151) | Six-way local-global FG of positive normal monoids | `local_global_fg_positive_normal_monoid_tfae`, `isSymMonoidEquivFG_chainMonoidLimit_iff` (`LocalGlobalMonoids.lean`) |
| `l:between-monoid` (L1155–1158) | Interval interpolation in `Sym(n)`-invariant normal monoids | `between_mem_of_localSymInvariantInt_normal`, `between_mem_real_counterexample` (`LocalGlobalMonoids.lean`) |
| `l:big-cone`, `c:entire-cone` (L1262–1285) | Full-space criterion for `Sym`-invariant cones | `eq_top_iff_exists_pos_neg_coordSum`, `smul_onesGlobal_mem_of_coordSum_ne_zero` (`NonPointedCones.lean`) |
| `l:subspace`, `p:sym-space` (L1308–1311, L1255–1258) | Nonzero `Sym`-invariant subspaces of `ℝ^{(ℕ)}` | `globalC2Sub_le_of_exists_ne_coords`, `symInvariant_nonzero_submodule_iff` (`NonPointedCones.lean`) |
| `t:non-pointed-cones` (L1227–1239) | Four non-pointed `Sym`-invariant cones in `ℝ^{(ℕ)}` | `nonPointed_symInvariant_cone_iff`, `isSymEquivFG_of_nonPointed_symInvariant` (`NonPointedCones.lean`) |
| `l:local-big-cone`, `l:sym-space-local` (L1376–1397) | Full-space & invariant subspace criteria in `ℝ^n` (`n ≥ 2`) | `local_eq_top_iff_exists_pos_neg_localCoordSum`, `localSymInvariant_nonzero_submodule_iff` (`NonPointedCones.lean`) |
| `p:non-pointed-local-cones` (L1358–1372) | Five non-pointed `Sym(n)`-invariant cones in `ℝ^n` (`n ≥ 2`) | `nonPointed_localSymInvariant_cone_iff` (`NonPointedCones.lean`) |
| `l:positive-pointed` (L1421–1426) | Lineality space equals span of unit group | `lineal_hull_int_eq_span_units`, `subsingleton_addUnits_iff_salient_hull`, `lineal_hull_int_eq_span_units_local`, `local_subsingleton_addUnits_iff_salient_hull` (`NonPositiveMonoids.lean`) |
| `c:non-positve-monoids` (L1440–1452) | Four non-positive `Sym`-invariant normal monoids in `ℤ^{(ℕ)}` | `nonPositive_symInvariant_normal_monoid_iff`, `isSymMonoidEquivFG_of_nonPositive_symInvariant_normal` (`NonPositiveMonoids.lean`) |
| `c:non-positive-local-monoids` (L1461–1474) | Five non-positive `Sym(n)`-invariant normal monoids in `ℤ^n` (`n ≥ 2`) | `nonPositive_localSymInvariant_normal_monoid_iff` (`NonPositiveMonoids.lean`) |
| `t:Gordan` (L1491–1494) | Equivariant Gordan's lemma | `equivariant_gordan` (`Gordan.lean`) |
| `p:equi-gen-monoid` (L1510–1526) | Explicit `Sym`-equivariant Hilbert basis `H_q` | `explicit_equivariant_hilbert_basis` (`Gordan.lean`) |
| `c:stability-index-monoid` (L1541–1544) | Explicit bound `ind(M) ≤ max{3r², ‖H_{3r²}‖}` | `monoidStabilityIndex_le_explicit` (`Gordan.lean`) |
| Example 6.4 (L1548–1564) | Sharpness family `G = {(-1, a)}` (`a ≥ 2`, `a ≥ 11`) | `hilbertBasisVec_example64_eq`, `hilbertBasisNorm_example64`, `coneStabilityIndex_example64`, `monoidStabilityIndex_example64`, `example64_sharpness` (`GordanExample.lean`), `example64_satisfies_stability_bound_sharp` (`Gordan.lean`) |
