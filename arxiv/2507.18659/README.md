# `arxiv-2507.18659` — Equi-bounded on Order Intervals Families of Semi-norms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete formalization in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

> Eduard Emelyanov, *Equi-bounded on order intervals families of semi-norms*, `arXiv:2507.18659v1` (23 July 2025), source `EBFSN-arXiv-23-07-2025.tex`.

All paper declarations live strictly inside `namespace Papers.arxiv_2507_18659`. The Banach-space cone-decomposition prerequisites (`IsGeneratingCone`, `exists_decomp_norm_le_of_isGeneratingCone`), the incompleteness of `c₀₀` under the supremum norm (`Finsupp.not_completeSpace_withLp_top_nat`), and the discrete partial order (`Order.discretePartialOrder`) are reused from `PaperLib.Analysis.Normed.BanachLattice.OrderedCone`, `PaperLib.Analysis.Normed.BanachLattice.AutomaticContinuity`, and `PaperLib.Order.Extension.SelectionComplexity`.

## Source & Attribution

- **Title**: *Equi-bounded on order intervals families of semi-norms*
- **Author(s)**: Eduard Emelyanov
- **Copyright**: Copyright © 2025 Eduard Emelyanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.18659 (`arXiv:2507.18659v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| File | Contents |
| :--- | :--- |
| [`Papers/arxiv_2507_18659.lean`](Papers/arxiv_2507_18659/) | Re-export umbrella for `Basic`, `Main`, `Examples`, and `Witnesses`. |
| [`Basic.lean`](Papers/arxiv_2507_18659/Basic.lean) | `EquiBoundedOn`, $\mathbf{S}_{eboi}(X)$ (`orderIntervalEquiBounded`), normed equicontinuity vs. unit-ball boundedness, collective order-to-norm and order-to-topology boundedness (`IsOrderToNormBounded`, `IsCollectivelyOrderToTopologyBounded`, `IsCollectivelyOrderToNormBounded`, `IsOperatorNormBounded`), and `kreinSmulian_closedBall_decomp`. |
| [`Main.lean`](Papers/arxiv_2507_18659/Main.lean) | Main Theorem, Operator Norm Boundedness Theorem, and Locally Convex Equicontinuity Theorem, including `UniformSpace`-free formulations via `IsTopologicalAddGroup.rightUniformSpace` and neighborhood gauges. |
| [`Examples.lean`](Papers/arxiv_2507_18659/Examples.lean) | The three Section 2 essentiality counterexamples (completeness on `c₀₀ = WithLp ⊤ (ℕ →₀ ℝ)`, trivial cone `X_+ = {0}` via `Order.discretePartialOrder`, and non-closed cone via `strictConeOrder`), and the formalization-note counterexample and repair for `coordSumLinearMap` vs. `absCoordSumSeminorm`. |
| [`Witnesses.lean`](Papers/arxiv_2507_18659/Witnesses.lean) | Joint intended-domain non-vacuity witnesses on the infinite-dimensional Banach lattice `C₀(ℕ, ℝ)` and locally convex product space `ℕ → ℝ` for all three main theorems. |

## Source Correspondence

All Lean declarations below live in `namespace Papers.arxiv_2507_18659`.

| Source item (`EBFSN-arXiv-23-07-2025.tex`, `arXiv:2507.18659v1`) | Lean declaration(s) (`Papers.arxiv_2507_18659.*`) | Notes |
| :--- | :--- | :--- |
| Section 1, order-bounded & collectively bounded operators (`lines 71–75`) | `IsOrderToNormBounded`, `IsCollectivelyOrderToTopologyBounded`, `IsCollectivelyOrderToNormBounded` | Exact formalization using `Bornology.IsBounded` and `Bornology.IsVonNBounded ℝ`. |
| Section 1, equi-boundedness, normed criterion, and $\mathbf{S}_{eboi}(X)$ (`lines 75–78`) | `EquiBoundedOn`, `equicontinuous_iff_equiBoundedOn_closedBall`, `orderIntervalEquiBounded` | Includes `UniformEquicontinuous`, `EquicontinuousAt 0`, and uniform Lipschitz norm-bound equivalences. |
| Section 2, Krein–Šmulian unit-ball decomposition (`line 91`) | `kreinSmulian_closedBall_decomp` | Derived from `exists_decomp_norm_le_of_isGeneratingCone` (Andô–Krein–Šmulian). |
| Section 2, Theorem `\label{main-1}` (`lines 85–97`) | `equicontinuous_of_mem_orderIntervalEquiBounded`, `uniformEquicontinuous_of_mem_orderIntervalEquiBounded`, `exists_le_mul_norm_of_mem_orderIntervalEquiBounded`, `equicontinuous_range_of_orderIntervalEquiBounded` | Generalized to `[Preorder X]` (`IsOrderedAddMonoid`, `PosSMulMono ℝ`); non-vacuity verified on `C₀(ℕ, ℝ)` via `equicontinuous_range_evalSeminorm` and `c0_satisfies_main_hypotheses`. |
| Section 2, essentiality of completeness (`lines 100–101`) | `isClosed_nonneg_withLp_top_nat`, `isGeneratingCone_withLp_top_nat`, `Finsupp.not_completeSpace_withLp_top_nat`, `absCoordSumSeminorm`, `singleton_absCoordSumSeminorm_mem_orderIntervalEquiBounded`, `not_equicontinuous_absCoordSumSeminorm`, `not_continuous_absCoordSumSeminorm`, `completeness_counterexample_c00` | Disproof of literal signed sum via `not_exists_seminorm_eq_coordSumLinearMap` and repair via `absCoordSumSeminorm` under `‖·‖_∞` (contrasted with `l1Seminorm`). See `## Formalization Notes` below. |
| Section 2, essentiality of generating cone (`lines 101–103`) | `singleton_mem_orderIntervalEquiBounded_discretePartialOrder`, `exists_trivialCone_orderIntervalEquiBounded_not_equicontinuous`, `trivialCone_witness_c0` | Reuses `Order.discretePartialOrder`; valid on every infinite-dimensional real normed (in particular Banach) space and instantiated on `C₀(ℕ, ℝ)`. |
| Section 2, essentiality of closed cone (`lines 103–105`, `[EEG2025, Example 2.12 b)]`) | `exists_unbounded_linearMap`, `strictConeOrder`, `exists_nonClosedCone_orderIntervalEquiBounded_not_equicontinuous`, `nonClosedCone_witness_c0` | Constructs `s(x) = ‖T x‖` (`T x = f x • u₁`) relative to `strictConeOrder f`, instantiated on `C₀(ℕ, ℝ)`. |
| Section 2, Theorem `\label{cor-1 to main-1}` (`lines 109–120`) | `isOperatorNormBounded_of_isCollectivelyOrderToNormBounded`, `exists_norm_apply_le_of_isCollectivelyOrderToNormBounded`, `equicontinuous_of_isCollectivelyOrderToNormBounded`, `uniformEquicontinuous_of_isCollectivelyOrderToNormBounded`, `continuous_of_isOrderToNormBounded` | Generalized to `[SeminormedAddCommGroup Y]`; non-vacuity verified via `isOperatorNormBounded_range_evalLinearMap`. |
| Section 2, Theorem `\label{cor-2 to main-1}` (`lines 125–138`) | `equicontinuous_rightUniformSpace_of_isCollectivelyOrderToTopologyBounded`, `uniformEquicontinuous_rightUniformSpace_of_isCollectivelyOrderToTopologyBounded`, `forall_nhds_zero_exists_delta_of_isCollectivelyOrderToTopologyBounded`, `forall_exists_delta_sub_mem_of_isCollectivelyOrderToTopologyBounded`, `continuous_of_mem_of_isCollectivelyOrderToTopologyBounded`, `equicontinuous_of_isCollectivelyOrderToTopologyBounded` | Proved via Minkowski gauges of `AbsConvexOpenSets ℝ Y` both without extra uniformity assumptions (`IsTopologicalAddGroup.rightUniformSpace Y`) and for any compatible uniform structure; non-vacuity verified on `C₀(ℕ, ℝ) →ₗ[ℝ] (ℕ → ℝ)` via `equicontinuous_range_shiftPiLinearMap`. |

## Formalization Notes

### Section 2 (`EBFSN-arXiv-23-07-2025.tex:100–101`, `arXiv:2507.18659v1`): Signed coordinate sum on $c_{00}$ described as a seminorm

- **Source statement**: In Section 2 (`EBFSN-arXiv-23-07-2025.tex:100–101`), the remark on the essentiality of norm completeness in Theorem `\ref{main-1}` writes: *"For example, a semi-norm $s$ on $c_{00}$ defined by $s(x)=\sum_{k=1}^\infty x_k$ is equi-bounded on order intervals of $c_{00}$, yet not equi-continuous."*
- **Mathematical note**: The expression $x \mapsto \sum_{k=1}^\infty x_k$ defines a linear functional on $c_{00}$ that takes negative values (for instance, $-1$ on $-e_0$) and therefore fails non-negativity and absolute homogeneity, so it is not a seminorm. Taking its absolute value, $s(x) = \left\lvert \sum_{k=1}^\infty x_k \right\rvert$, yields the intended seminorm exhibiting the essentiality of norm completeness on $(c_{00}, \|\cdot\|_\infty)$ (whereas relative to the $\ell^1$ seminorm it is $1$-bounded and continuous).
- **Lean counterexample (`Papers/arxiv_2507_18659/Examples.lean`)**:
  - `Papers.arxiv_2507_18659.coordSumLinearMap` defines $x \mapsto \sum_k x_k$ on the ordered normed Riesz space `WithLp ⊤ (ℕ →₀ ℝ)` (whose positive cone is closed and generating, and which is incomplete under $\|\cdot\|_\infty$ by `Papers.arxiv_2507_18659.isClosed_nonneg_withLp_top_nat`, `Papers.arxiv_2507_18659.isGeneratingCone_withLp_top_nat`, and `Finsupp.not_completeSpace_withLp_top_nat`).
  - `Papers.arxiv_2507_18659.coordSumLinearMap_neg_single_zero` proves `coordSumLinearMap (-WithLp.toLp ⊤ (Finsupp.single 0 (1 : ℝ))) = -1`.
  - `Papers.arxiv_2507_18659.not_exists_seminorm_eq_coordSumLinearMap` proves `¬ ∃ s : Seminorm ℝ (WithLp ⊤ (ℕ →₀ ℝ)), ∀ x, s x = coordSumLinearMap x` under standard Lean axioms.
- **Sharp repair (`Papers/arxiv_2507_18659/Examples.lean`)**:
  - `Papers.arxiv_2507_18659.orderIntervalBounded_coordSumLinearMap` shows the signed functional itself is order-interval bounded (`Papers.arxiv_2507_18659.IsOrderToNormBounded`).
  - `Papers.arxiv_2507_18659.absCoordSumSeminorm` defines the intended seminorm $x \mapsto \left\lvert \sum_k x_k \right\rvert$, `Papers.arxiv_2507_18659.singleton_absCoordSumSeminorm_mem_orderIntervalEquiBounded` proves `{absCoordSumSeminorm} ∈ orderIntervalEquiBounded (WithLp ⊤ (ℕ →₀ ℝ))`, and `Papers.arxiv_2507_18659.not_equicontinuous_absCoordSumSeminorm`, `Papers.arxiv_2507_18659.not_continuous_absCoordSumSeminorm`, and `Papers.arxiv_2507_18659.completeness_counterexample_c00` establish that `{absCoordSumSeminorm}` is neither equicontinuous nor continuous under $\|\cdot\|_\infty$ (contrasted with `Papers.arxiv_2507_18659.absCoordSumSeminorm_le_l1Seminorm`).
