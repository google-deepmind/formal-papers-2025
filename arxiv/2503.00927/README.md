# On Second-Order Karush–Kuhn–Tucker Optimality Conditions for $C^{1,1}$ Vector Optimization Problems (`arXiv:2503.00927v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Nguyen Van Tuyen, *"On second-order Karush--Kuhn--Tucker optimality conditions for $C^{1,1}$ vector optimization problems"* (`arXiv:2503.00927v1`, posted 2025-03-02). All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Missing First-Order Stationarity / No-Descent Hypothesis in Theorem 3.9

- **Source location**: `arXiv:2503.00927v1`, Section 3.2, Theorem 3.9 (lines 559–573, proof line 586).
- **Note**: In `arXiv:2503.00927v1`, Theorem 3.9 states that if $\bar{x} \in X$, the first-order Abadie constraint qualification `(ACQ)` holds at $\bar{x}$, and for every $u \in \mathcal{C}(\bar{x}) \setminus \{0\}$ there exist $(\lambda, \mu) \in \mathbb{R}^m_+ \times \mathbb{R}^p_+$ satisfying the strong second-order KKT conditions (3.17)–(3.21), then $\bar{x}$ is a local efficient solution of `(VOP)`. When $\mathcal{C}(\bar{x}) = \{0\}$ (so $\mathcal{C}(\bar{x}) \setminus \{0\} = \emptyset$), the universal quantifier over $u \in \mathcal{C}(\bar{x}) \setminus \{0\}$ holds vacuously even when $\bar{x}$ is not first-order stationary and admits feasible descent directions. In the proof (line 586), the text deduces from `(ACQ)` and Theorem 3.6 that $\langle \nabla f_l(\bar{x}), u \rangle = 0$ for at least one $l \in L$, which implicitly presupposes that $\bar{x}$ already satisfies the first-order necessary optimality condition (no feasible first-order strict objective descent direction at $\bar{x}$, or equivalently existence of first-order KKT multipliers under `(ACQ)`).
- **Counterexample**: Take $n = 1$, $m = 1$, $p = 1$, $f_0(x) = -x_0$, $g_0(x) = -x_0$, and $\bar{x} = 0$. Both $f_0$ and $g_0$ are smooth (hence $C^{1,1}$), $\bar{x} = 0 \in X$, and `(ACQ)` holds at $\bar{x} = 0$ (witnessed by $w = 1$ with $\langle \nabla g_0(0), w \rangle = -1 < 0$). Any $u \in \mathcal{C}(0)$ must satisfy $\langle \nabla f_0(0), u \rangle = -u_0 = 0$, so $\mathcal{C}(0) = \{0\}$ and $\mathcal{C}(0) \setminus \{0\} = \emptyset$, making the strong second-order KKT hypothesis over $\mathcal{C}(0) \setminus \{0\}$ vacuously true. However, for every $\delta > 0$, the point $x = \delta / 2 > 0$ lies in $B(0, \delta) \cap X$ with $f_0(x) = -\delta / 2 < 0 = f_0(0)$, so $\bar{x} = 0$ is not locally efficient. This counterexample is formalized and verified in `Papers.arxiv_2503_00927.counterexample_theorem_3_9_without_firstOrder` (`Papers/arxiv_2503_00927/OptimalityWitnesses.lean`).
- **Formalized statement**: Adding the explicit first-order no-descent hypothesis
  $$\neg \exists u \in \mathbb{R}^n,\ \bigl(\forall l \in L,\ \langle \nabla f_l(\bar{x}), u \rangle < 0\bigr) \land \bigl(\forall i \in I(\bar{x}),\ \langle \nabla g_i(\bar{x}), u \rangle \le 0\bigr)$$
  (which is equivalent to first-order KKT stationarity at $\bar{x}$ via Motzkin's alternative `exists_firstOrderKKT_of_not_exists_strictObj_dir`, and is what `main.tex:586` deduces from `(ACQ)` and Theorem 3.6) restores the validity of Theorem 3.9 and its proof. Because `(ACQ)` (`SatisfiesACQ g xBar`) is only used at `main.tex:586` to obtain this first-order condition, it is redundant once `hFirstOrder` is assumed and is omitted from `Papers.arxiv_2503_00927.isLocalEfficient_of_strongSecondOrderKKT` (`Papers/arxiv_2503_00927/SecondOrderSufficient.lean`), yielding a strictly sharper theorem; `nonC2_c11_multiobjective_witness` verifies that `(ACQ)`, `hFirstOrder`, `(ASCQ)`, and `IsStrongSecondOrderKKT` hold jointly.

## Source & Attribution

- **Title**: *On second-order Karush--Kuhn--Tucker optimality conditions for $C^{1,1}$ vector optimization problems*
- **Author(s)**: Nguyen Van Tuyen
- **Copyright**: Copyright © 2025 Nguyen Van Tuyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.00927 (`arXiv:2503.00927v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

The formalization models constrained $C^{1,1}$ multiobjective optimization problems on finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin n)` with objective map $f : \mathbb{R}^n \to \mathbb{R}^m$ and inequality constraint map $g : \mathbb{R}^n \to \mathbb{R}^p$:

$$\min_{\mathbb{R}^m_+} f(x) \quad \text{subject to} \quad g_i(x) \le 0 \quad (i = 1, \dots, p).$$

All definitions and theorems are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- First-order Bouligand tangent cones (`posTangentConeAt`) and contingent second-order tangent sets (`VariationalAnalysis.secondOrderTangentSet`).
- Fréchet and Mordukhovich limiting normal cones (`VariationalAnalysis.innerFrechetNormalCone`, `VariationalAnalysis.innerLimitingNormalCone`), limiting and Clarke subdifferentials (`VariationalAnalysis.innerLimitingSubdiff`, `VariationalAnalysis.clarkeGradSubdiff`), limiting coderivatives (`VariationalAnalysis.innerLimitingCoderivative`), and Mordukhovich limiting second-order subdifferentials (`VariationalAnalysis.innerSecondOrderSubdiff`).
- $C^{1,1}$ second-order subdifferential calculus and the Feng–Li $C^{1,1}$ second-order Taylor inequality (`PaperLib.Optimization.VariationalAnalysis.SecondOrderTaylor`).
- Homogeneous and affine Motzkin transposition alternatives (`PaperLib.Optimization.LinearProgramming.MotzkinAlternative`) and Farkas's lemma (`PaperLib.Optimization.IntegerProgramming.Basic`).

Theorem 3.9 (`isLocalEfficient_of_strongSecondOrderKKT`) formalizes the repaired strong second-order KKT sufficient condition including the explicit first-order no-descent hypothesis needed when $\mathcal{C}(\bar{x}) = \{0\}$ (and omitting the then-redundant `(ACQ)`); see `## Formalization Notes` for the exact source citation and compiling counterexample.

## Module Overview

| Source Section (`arXiv:2503.00927v1`) | Lean Module | Key Declarations (`Papers.arxiv_2503_00927`) |
|:--- |:--- |:--- |
| Section 2 (Definitions 2.1–2.7, Propositions 2.8–2.9, Feng–Li Taylor formula) | `Preliminaries.lean` | `VecLE`, `VecLtNe`, `VecStrictLt`, `pkLimsup`, `tangentCone_mono`, `secondOrderTangent_mono`, `frechetNormalCone_eq_limitingNormalCone_of_convex`, `innerClarkeSubdiff_eq_clarkeGradSubdiff`, `IsC11`, `secondOrderSubdiff_properties`, `secondOrderTaylor_inequality` |
| Section 3.1 (Proposition 3.1, Definition 3.2, Remark 3.3, Theorem 3.4) | `AbadieSecondOrderCQ.lean` | `lexLE`, `lexLT`, `feasibleSet`, `activeIndices`, `dirActiveIndices`, `maxSecondOrderInner`, `minSecondOrderInner`, `F2`, `G2`, `L2`, `L2Minus`, `secondOrderTangent_subset_L2Minus` (Prop. 3.1), `SatisfiesASOCQ` (Def. 3.2), `satisfiesASOCQ_zero_iff_satisfiesACQ` (Rem. 3.3), `satisfiesASOCQ_of_exists_strict_secondOrder_dir` (Thm. 3.4) |
| Section 3.2 (Definition 3.5, Theorems 3.6–3.7, Remarks 3.8 & 3.10) | `SecondOrderNecessary.lean` | `IsEfficient`, `IsWeakEfficient`, `IsLocalEfficient`, `IsLocalWeakEfficient` (Def. 3.5), `not_exists_strictObj_dir_of_isLocalWeakEfficient` (Thm. 3.6), `exists_firstOrderKKT_of_not_exists_strictObj_dir`, `criticalDirections`, `dirCriticalCone`, `IsWeakSecondOrderKKT`, `IsStrongSecondOrderKKT`, `exists_weakSecondOrderKKT_of_isLocalWeakEfficient` (Thm. 3.7) |
| Section 3.2 (Theorem 3.9, repaired) | `SecondOrderSufficient.lean` | `isLocalEfficient_of_strongSecondOrderKKT` (Thm. 3.9 with explicit first-order no-descent hypothesis) |
| Section 3.2 validation & formalization note counterexample | `OptimalityWitnesses.lean` | `nonC2_c11_multiobjective_witness`, `counterexample_theorem_3_9_without_firstOrder`, `firstOrderKKT_insufficient_without_secondOrder` |
| Root module | `Umbrella.lean` | Imports all five modules above for full-package builds |
