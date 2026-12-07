# Lean 4 Formalization of `arXiv:2505.02397v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title:** Frequently hypercyclic composition operators on the little Lipschitz space of a rooted tree  
**Author:** Antoni López-Martínez  
**Journal:** *Mediterranean Journal of Mathematics*, Vol. 23, article 87 (2026)  
**ePrint:** [`arXiv:2505.02397v2`](https://arxiv.org/abs/2505.02397)  
**DOI:** [`10.1007/s00009-026-03075-6`](https://doi.org/10.1007/s00009-026-03075-6)  
**Entrypoint:** `Papers/arxiv_2505_02397.lean` (`namespace Papers.arxiv_2505_02397`)

## Overview

This package formalizes all definitions, constructions, remarks, examples, theorems, corollaries, and open problem statements from Antoni López-Martínez's paper *Frequently hypercyclic composition operators on the little Lipschitz space of a rooted tree* (`2026_03_25_arXiv_Lipschitz_rooted_trees.tex`, `arXiv:2505.02397v2`).

The formalization establishes the isometric isomorphisms $D : (\mathcal{L}(T), \|\cdot\|_{\mathcal{L}}) \simeq \ell^\infty(T)$ and $D : (\mathcal{L}_0(T), \|\cdot\|_{\mathcal{L}}) \simeq c_0(T)$ on canonical `SimpleGraph` rooted trees, conjugates composition, multiplication, and backward shift operators to sequence spaces to obtain exact operator norms (improving earlier literature estimates), characterizes strictly increasing self-maps $\varphi : \mathbb{N}_0 \to \mathbb{N}_0$ ($\varphi(0) > 0$) whose composition operators $C_\varphi$ satisfy the Frequent Hypercyclicity Criterion on $\mathcal{L}_0(\mathbb{N}_0)$ (Theorem 3.1), analyzes the doubling shift $\varphi(j) = 2j + 1$ (Example 3.3), extends the isometric isomorphism framework to weighted Lipschitz spaces $\mathcal{L}_{\mathbf{w}}(T)$ and $\mathcal{L}_{\mathbf{w},0}(T)$, constructs the mixing composition operator on $\mathcal{L}_0(\mathbb{Z})$, proves the non-existence of hypercyclic subspaces for $\lambda C_\varphi$ ($\varphi(j) = j + 1$, $|\lambda| > 1$), and formalizes the four open problems of Section 4.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None (the four open questions from Section 4 are defined as standalone `Prop` definitions without assuming them in any theorem).

## Formalization Notes

Three local discrepancies in `2026_03_25_arXiv_Lipschitz_rooted_trees.tex` (`arXiv:2505.02397v2`) were identified during formalization; each is accompanied by a machine-checked counterexample and its sharp repaired statement under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Section 2.3, sum-norm multiplication norm display (`2026_03_25_arXiv_Lipschitz_rooted_trees.tex:446-450`, `arXiv:2505.02397v2`):**
   Following Corollary 2.6, the unnumbered display states that under the sum norm $\|f\| = |f(\mathfrak{o})| + \sup_{v \in T^*} |f(v) - f(v^-)|$,
   $$\|M_\psi\| = |\psi(\mathfrak{o})| + \sup_{v \in T^*} \bigl(|\psi(v)| + |v| \cdot |\psi(v) - \psi(v^-)|\bigr).$$
   On `(SimpleGraph.hasse ℕ, 0)` with $\psi \equiv 1$, $M_\psi = \mathrm{id}$ has operator norm $1$ on both $(\mathcal{L}(T), \|\cdot\|)$ and $(\mathcal{L}_0(T), \|\cdot\|)$, whereas the display evaluates to $2$ (`Papers.arxiv_2505_02397.erratum1_multSumNorm_false`). The sharp formula proved in `Papers.arxiv_2505_02397.opNorm_multLipPlusCLM` and `Papers.arxiv_2505_02397.opNorm_multLittlePlusCLM` is
   $$\|M_\psi\| = \max\Bigl(|\psi(\mathfrak{o})| + \sup_{v \in T^*} |\psi(v) - \psi(v^-)|,\; \sup_{v \in T^*} \bigl(|\psi(v)| + (|v| - 1)|\psi(v) - \psi(v^-)|\bigr)\Bigr).$$

2. **Section 3, Example 3.3 (`2026_03_25_arXiv_Lipschitz_rooted_trees.tex:705,707,721`, `arXiv:2505.02397v2`):**
   Lines 705, 707, and 721 write $\mathcal{L}(\mathbb{N}_0)$ where $\mathcal{L}_0(\mathbb{N}_0)$ is intended (while line 705 immediately refers to $f^{(\lambda)} \in \mathcal{L}_0(\mathbb{N}_0)$ and Theorem 3.1 / Remark 3.2(f) act on $\mathcal{L}_0(\mathbb{N}_0)$). All spectral and dynamical conclusions of Example 3.3 hold on `LittleLipschitzSpace isTree_hasse_nat 0` (`Papers.arxiv_2505_02397.pointSpectrum_doubleShiftCompLittleCLM`, `satisfiesFrequentHypercyclicityCriterion_doubleShiftCompLittle`, `dynamical_properties_doubleShiftCompLittle`). On the full space `LipschitzSpace isTree_hasse_nat 0`, $2$ is an eigenvalue via $j \mapsto j + 1$ (`erratum2_two_is_eigenvalue_doubleShiftCompLipCLM`), the point spectrum is `Metric.closedBall (0 : ℂ) 2` (`erratum2_pointSpectrum_doubleShiftCompLipCLM_eq_closedBall`), and `doubleShiftCompLipCLM` is not topologically transitive, mixing, Devaney chaotic, hypercyclic, or frequently hypercyclic (`erratum2_not_dynamical_doubleShiftCompLipCLM`).

3. **Section 4, preimage-finiteness biconditionals (`2026_03_25_arXiv_Lipschitz_rooted_trees.tex:823-826`, `arXiv:2505.02397v2`):**
   Lines 823–826 assert that whenever $\varphi : T \to T$ is injective, $\{n \in \mathbb{N} \mid \varphi^{-n}(\{v\}) \neq \emptyset\}$ is finite for all $v \in T$ iff $\bigcup_{n \in \mathbb{N}} \varphi^{-n}(\{v\})$ is finite for all $v \in T$, and $\bigcup_{n \in \mathbb{N}} \varphi^{-n}(\{v\})$ is infinite iff $\{n \in \mathbb{N} \mid \varphi^{-n}(\{v\}) \neq \emptyset\} = \mathbb{N}$. On `(SimpleGraph.hasse ℤ, 0)`, the involution $\varphi(k) = -k$ is injective and induces a bounded composition operator on `LittleLipschitzSpace`, yet every $v \in \mathbb{Z}$ has $\{n \ge 1 \mid \varphi^{-n}(\{v\}) \neq \emptyset\} = \mathbb{N}$ while $\bigcup_{n \ge 1} \varphi^{-n}(\{v\}) = \{v, -v\}$ is finite (`Papers.arxiv_2505_02397.erratum3_finite_preimage_iff_of_mapsTo_false`, `erratum3_infinite_preimage_iff_of_mapsTo_false`). Adding period-freeness (`∀ w m, 0 < m → φ^[m] w ≠ w`) makes both biconditionals hold (`finite_preimage_iff_of_injective_of_no_periodic`, `infinite_preimage_iff_of_injective_of_no_periodic`), and hypercyclicity of $\lambda C_\varphi$ implies period-freeness automatically (`no_periodicPts_of_isHypercyclic_smul_compLittle`, `finite_preimage_iff_of_isHypercyclic_smul_compLittle`, `infinite_preimage_iff_of_isHypercyclic_smul_compLittle`).

## Module Inventory

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Dynamics/LinearDynamics/FrequentHypercyclicity/Basic.lean` — positive-iterate orbit equivalences on perfect $T_1$ spaces and TVSs, Devaney chaos equivalences, hypercyclic subspaces (`IsHypercyclicSubspace`, `HasHypercyclicSubspace`), and topological/CLM conjugacy invariances (reusing `IsFrequentlyHypercyclicVector` and `IsFrequentlyHypercyclic` from `PaperLib.Dynamics.LinearDynamics.FrequentHypercyclicity`).
- `PaperLib/Dynamics/LinearDynamics/FrequentHypercyclicity/Unconditional.lean` — permutation characterization of unconditional series convergence (`summable_iff_forall_perm_tendsto_sum_nat`, `unconditional_summable_tfae`).
- `PaperLib/Dynamics/LinearDynamics/FrequentHypercyclicity/Criterion.lean` — `SatisfiesFrequentHypercyclicityCriterion`, ambient-map and permutation equivalences, conjugacy invariance, topological mixing, dense periodic points, Devaney chaos, and frequent hypercyclicity (via `isFrequentlyHypercyclic_of_criterion`).
- `PaperLib/Dynamics/LinearDynamics/FrequentHypercyclicity/RolewiczShift.lean` — `c0BackwardShift` on $C_0(\mathbb{N}, \mathbb{K})$, separability, Rolewicz shift dynamics ($1 < \|c\|$), contraction obstructions, and joint witness.

### Paper Modules (`Papers/arxiv_2505_02397/`)

- `Papers/arxiv_2505_02397/TreePaths.lean` — tree ancestry/path API, `IsPaperRootedTree`, `IsTreeLipschitzMap`, `treeLipschitzConst`, `(hasse ℕ, 0)` and `(hasse ℤ, 0)` instances.
- `Papers/arxiv_2505_02397/LipschitzSpace.lean` — `diffMap`, `antidiffMap`, `LipschitzSpace`, growth bound, isometric isomorphism `lipschitzEquivLp`, completeness, and non-separability for infinite trees.
- `Papers/arxiv_2505_02397/LittleLipschitzSpace.lean` — `LittleLipschitzSpace`, closedness in `LipschitzSpace`, isometric isomorphism `littleLipschitzEquivC0`, and separability.
- `Papers/arxiv_2505_02397/LipschitzPlusNorm.lean` — sum norm `lipPlusNorm`, spaces `LipschitzPlusSpace` and `LittleLipschitzPlusSpace`, strong dual identification `StrongDual ℂ (LittleLipschitzSpace hG o) ≃ₗᵢ[ℂ] ℓ¹(V)`, and bidual embedding.
- `Papers/arxiv_2505_02397/LipschitzBasis.lean` — sector/singleton indicators $\chi_{S_w}$, $\chi_{\{w\}}$, subspaces $c_{00}(T)$, $\Sigma_{00}(T)$, support height, and density of $\Sigma_{00}(T)$, $\mathrm{span}\{\chi_{S_w}\}$, and $\mathrm{span}\{\chi_{\{w\}}\}$.
- `Papers/arxiv_2505_02397/CompositionOperators.lean` — Closed Graph Theorem boundedness on $\mathcal{L}(T)$ and $\mathcal{L}_0(T)$, counterexample for bounded-on-$\mathcal{L}$ failing $\mathcal{L}_0$, conjugations $\hat{C}_\varphi$, Corollary 2.3 (`opNorm_compLipCLM`, `opNorm_compLittleCLM`), and Example 2.4 (`succShiftMatrix`, $P_0 + B$).
- `Papers/arxiv_2505_02397/BackwardShift.lean` — backward shift $B$, Remark 2.7 sector homogeneity equivalence (`backwardShift_tfae`) and conjugated formulas Eqs. (4)–(5), Corollary 2.8 (`opNorm_backwardShiftLipCLM`, `opNorm_backwardShiftLittleCLM`), and `(hasse ℕ, 0)` witness.
- `Papers/arxiv_2505_02397/MultiplicationOperators.lean` — Remark 2.5 (`IsMultSymbol`, `multOperator_tfae`), Corollary 2.6 (`opNorm_multLipCLM`, `opNorm_multLittleCLM`, conjugated formula Eq. (3)), sum-norm counterexample and sharp repair, and non-constant symbol witness.
- `Papers/arxiv_2505_02397/WeightedLipschitz.lean` — weighted spaces `WeightedLipschitzSpace`, `WeightedLittleLipschitzSpace`, sum-norm counterparts, isomorphisms to `WeightedLp ∞`, `WeightedC0`, `lp _ ∞`, and `C₀(V, ℂ)`, weighted basis images, and non-constant weight witness.
- `Papers/arxiv_2505_02397/AccumulativeShift.lean` — fixed-point and iterated-dilation obstructions, Theorem 3.1 five-way equivalence (`strictMono_compLittle_hasse_nat_tfae`), Remark 3.2(b)–(e) (`accumShiftMatrix`, `accumShiftLpCLM`, `not_isHypercyclic_accumShiftL1CLM`).
- `Papers/arxiv_2505_02397/DoubleShiftExample.lean` — Example 3.3 (`doubleShiftMap j = 2*j + 1`): norms, spectral radius, point spectrum $2\mathbb{D}$, spectrum $2\overline{\mathbb{D}}$, FHC/frequent hypercyclicity/chaos/mixing on `LittleLipschitzSpace`, and `LipschitzSpace` counterexamples.
- `Papers/arxiv_2505_02397/PreimagesAndIntExample.lean` — injectivity and period-freeness under hypercyclicity, preimage-finiteness counterexamples and sharp repairs, `|R_j| ≤ j` bound, and the $\mathbb{Z}$-tree mixing example (`1/2 < |λ| < 1`).
- `Papers/arxiv_2505_02397/SubspacesAndProblems.lean` — Remark (a) dynamical TFAE, infinite-dimensional kernel for infinite $T \setminus \varphi(T)$, absence of hypercyclic subspaces for $\lambda C_\varphi$ ($|\lambda| > 1$, $\varphi(j) = j + 1$), and formalizations of Problems 4.1, 4.3, 4.5, and 4.6.

## Paper-to-Lean Statement Mapping

| Paper Reference | Description | Lean Declaration(s) |
|---|---|---|
| §2 (`IsPaperRootedTree`) | Rooted tree, parent, children, sectors | `TreePaths.IsPaperRootedTree`, `isPaperRootedTree_iff_degree_ne_one` |
| §2 Eqs. (1)–(2) | $\mathcal{L}(T)$, $\mathcal{L}_0(T)$, norms | `LipschitzSpace`, `LittleLipschitzSpace`, `LipschitzPlusSpace`, `LittleLipschitzPlusSpace` |
| Remark 2.1 | Isometries $D : \mathcal{L}(T) \simeq \ell^\infty$, $\mathcal{L}_0(T) \simeq c_0$ | `LipschitzSpace.lipschitzEquivLp`, `LittleLipschitzSpace.littleLipschitzEquivC0` |
| §2 (ll. 246–287) | Bases, $c_{00}$, $\Sigma_{00}$, density, dual, non-separability | `dense_sigma00Submodule`, `dense_span_sectorIndicatorLip`, `dense_span_singletonIndicatorLip`, `littleLipschitzStrongDualEquivLp`, `not_separableSpace_lipschitzSpace` |
| §2.2, Remark 2.2 | $C_\varphi$ boundedness & conjugacy $\hat{C}_\varphi$ | `mapsTo_lipschitzSpace_iff_isTreeLipschitzMap`, `compLittleCLMOfTreeLipschitz`, `not_mapsTo_little_of_oscillating_lipschitz`, `compConjC0` |
| Corollary 2.3 | $\|C_\varphi\|_{\mathcal{L}} = \max(1 + |\varphi(\mathfrak{o})|, L_\varphi)$ | `opNorm_compLipCLM`, `opNorm_compLittleCLM` |
| Example 2.4 | Successor shift on $\mathbb{N}_0$, $P_0 + B$ | `compConjC0_succ_eq_proj_add_backwardShift`, `succShiftMatrix` |
| Remark 2.5 | Multiplication boundedness & $\hat{M}_\psi$ | `multOperator_tfae`, `multConjC0_apply_ne` |
| Corollary 2.6 | Exact norm of $M_\psi$ (`‖·‖_L` and `‖·‖_+`) | `opNorm_multLipCLM`, `opNorm_multLittleCLM`, `opNorm_multLipPlusCLM`, `opNorm_multLittlePlusCLM`, `erratum1_multSumNorm_false` |
| Remark 2.7 | Backward shift homogeneity & $\hat{B}$ (Eqs. (4)–(5)) | `backwardShift_tfae`, `diffMap_backwardShiftFun_antidiffMap_root`, `diffMap_backwardShiftFun_antidiffMap_ne` |
| Corollary 2.8 | $\|B\|_{\mathcal{L}} = \max(2\gamma(\mathfrak{o}), \Lambda(T))$ | `opNorm_backwardShiftLipCLM`, `opNorm_backwardShiftLittleCLM` |
| §3 (`[ColonnaMar2025, Prop. 5.1, 5.4]`) | Fixed-point & dilation obstructions | `not_isHypercyclic_smul_compLittle_of_fixed_pt`, `not_bddAbove_norm_pow_mul_dist_of_isHypercyclic` |
| Theorem 3.1 | 5-way FHC/hypercyclicity TFAE on $\mathbb{N}_0$ | `strictMono_compLittle_hasse_nat_tfae`, `dynamical_properties_of_satisfiesFrequentHypercyclicityCriterion_compLittle` |
| Remark 3.2 (b)–(e) | Necessity $\varphi(0)>0$, matrix, $\ell^p$, $\ell^1$ | `not_isHypercyclic_of_strictMono_root_fixed`, `accumShiftMatrix`, `accumShiftLpCLM`, `not_isHypercyclic_accumShiftL1CLM` |
| Example 3.3 | $\varphi(j) = 2j + 1$ spectrum & dynamics | `pointSpectrum_doubleShiftCompLittleCLM`, `spectrum_doubleShiftCompLittleCLM`, `dynamical_properties_doubleShiftCompLittle`, `erratum2_*` |
| §4 (ll. 747–785) | Weighted spaces & sequence isomorphisms | `WeightedLipschitzSpace`, `WeightedLittleLipschitzSpace`, `weightedLipschitzEquivWeightedLp`, `weightedLittleLipschitzEquivC0` |
| Problem 4.1 & Rem (a) | Mixing/chaos/FHC equivalence & problem | `strictMono_compLittle_hasse_nat_dynamical_tfae`, `ProblemMixChaosFreq` |
| Problem 4.3 & ll. 823–830 | Preimage finiteness, $|R_j| \le j$, repair | `injective_of_isHypercyclic_smul_compLittle`, `no_periodicPts_of_isHypercyclic_smul_compLittle`, `ncard_preimageTimes_le_of_strictMono`, `ProblemFinitePreimage`, `erratum3_*` |
| §4 Example (ll. 831–845) | $\mathbb{Z}$-tree mixing example ($\frac{1}{2} < |\lambda| < 1$) | `intShiftCompLittleCLM`, `isTopologicallyMixing_smul_intShiftCompLittleCLM`, `preimageTimes_intShiftMap_zero` |
| Problems 4.5–4.6 | Infinite-dim kernel, no hypercyclic subspace for $j+1$ | `not_finiteDimensional_ker_compLittle_of_infinite_compl`, `not_hasHypercyclicSubspace_smul_succShiftCompLittleCLM`, `ProblemInfiniteRangeCompl`, `ProblemHypercyclicSubspace` |

## Source & Attribution

- **Original work:** *Frequently hypercyclic composition operators on the little Lipschitz space of a rooted tree* by Antoni López-Martínez, copyright (c) 2026 the author(s).
- **Source:** [`arXiv:2505.02397v2`](https://arxiv.org/abs/2505.02397), published in *Mediterranean Journal of Mathematics*, Vol. 23, art. 87 (2026), DOI [`10.1007/s00009-026-03075-6`](https://doi.org/10.1007/s00009-026-03075-6).
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Warranty disclaimer (§5):** This adapted work is provided without warranties or representations of any kind, express or implied.
- **Adaptation notice:** Mathematical definitions, statements, and proofs were translated and formalized autonomously in Lean 4 by an AI system. No endorsement of this formalization by the original author or publisher is implied.
