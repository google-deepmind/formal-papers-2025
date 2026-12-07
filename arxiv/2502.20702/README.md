# Formalization of *On common energies and sumsets II* (`arXiv:2502.20702`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below document two small-parameter statement discrepancies observed in the compiled
source manuscript `main.tex` (`arXiv:2502.20702`, staged in
`NOTICE` without an explicit `vN` version suffix; I.D. Shkredov,
*"On common energies and sumsets II"*), together with compiling Lean 4 counterexamples and repaired
theorems under standard Lean axioms.

### 1. Omitted multiplicative constant at $K = 1$ in Theorem 2

- **Location**: `main.tex`, Section 1,
  Theorem `\label{t:sh_pre_intr}` / display `\label{eq:intr}` (lines 211–228), `arXiv:2502.20702`.
- **Note**: For $K \ge 1$, the stated equivalence asserts
  $$|A + A| \ll K^{C_1} |A| \iff \forall X, Y \subseteq A,\, |X| \ge |A|/2 : \mathsf{E}(X, Y) \ge \frac{|X| |Y|^2}{K^{C_2}}.$$
  Because the left-hand side uses the Vinogradov symbol $\ll$ while the right-hand side writes a
  bare $\ge$ with no multiplicative constant, at $K = 1$ one has $K^{C_2} = 1$ for every exponent
  $C_2 \in \mathbb{R}$, so neither the factor $1/2$ coming from $|X| \ge |A|/2$ nor any implied
  constant on the left-hand side can be absorbed into $K^{C_2}$.
- **Lean counterexamples** (`Papers/arxiv_2502_20702/IntroCriteria.lean`):
  - `Papers.arxiv_2502_20702.erratum_sh_pre_intr_zmod3`: on $A = \mathbb{Z}/3\mathbb{Z}$ with
    $K = 1$ ($|A + A| = |A| = 3$), taking $X = Y = \{0, 1\} \subseteq A$ satisfies
    $|X| = 2 \ge |A|/2$ and $\mathsf{E}(X, Y) = 6 < 8 = |X| |Y|^2 / 1^{C_2}$ for all
    $C_1, C_2 \in \mathbb{R}$.
  - `Papers.arxiv_2502_20702.erratum_sh_pre_intr_pair_int`: on $A = \{0, 1\} \subset \mathbb{Z}$
    with $K = 1$ ($|A + A| = 3 \le 2 |A|$), taking $X = \{0\}$ and $Y = \{0, 1\}$ satisfies
    $|X| = 1 \ge |A|/2$ and $\mathsf{E}(X, Y) = 2 < 4 = |X| |Y|^2 / 1^{C_2}$ for all
    $C_1, C_2 \in \mathbb{R}$.
- **Amended statements** (`Papers/arxiv_2502_20702/IntroCriteria.lean`):
  `Papers.arxiv_2502_20702.card_add_self_to_subset_energy` includes the explicit constant
  $(2 c_1)^{-1}$ in the forward inequality,
  `Papers.arxiv_2502_20702.addCommonEnergyRatio_two_poly_equiv_addConst` gives the exact
  polynomial equivalence between $\mathcal{D}[A]$ and $\mathcal{E}_2[A]$, and
  `Papers.arxiv_2502_20702.shkredov_common_energy_criterion` states the uniform equivalence with
  explicit multiplicative constants on both sides.

### 2. Unshifted $\log^2$ factor at $\mathcal{E}_*[A] = 1$ / $K = 1$ in Theorems 3 and 6

- **Location**: `main.tex`, Section 1,
  Theorem `\label{t:main_intr}` / display `\label{f:main_intr_2}` (lines 248–266), and Section 3, Theorem `\label{t:main}` / display `\label{f:main}` (lines 523–530),
  `arXiv:2502.20702`.
- **Note**: Display `\label{f:main}` states
  $$\mathcal{D}[A] \le \exp\bigl(O(\mathcal{E}_*^{1/3}[A] \cdot \log^2 \mathcal{E}_*[A])\bigr)$$
  for an arbitrary finite subset $A \subseteq \mathbf{G}$, and display `\label{f:main_intr_2}`
  similarly states
  $$\frac{|A + A|}{|A|} \le \exp\bigl(O(K^{1/3} \log^2 K)\bigr)$$
  whenever $\mathsf{E}(X, Y) \ge |X|^2 |Y|^2 / (K |A|)$ for all disjoint unions $X \sqcup Y = A$.
  When $\mathcal{E}_*[A] = 1$ (respectively $K = 1$), the unshifted factor $\log^2 1 = 0$ collapses
  the right-hand side to $\exp(0) = 1$ for every absolute constant $C \in \mathbb{R}$, whereas
  non-subgroup sets with $\mathcal{E}_*[A] = 1$ satisfy $\mathcal{D}[A] > 1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2502_20702.erratum_main_sidon_four` (`Papers/arxiv_2502_20702/MainBound.lean`):
    for the $4$-element Sidon set $A = \{0, 1, 3, 7\} \subset \mathbb{Z}$, one has
    $\mathcal{E}_*[A] = 1$ and $\mathcal{D}[A] = 5/2 > 1 = \exp(C \cdot 1^{1/3} \cdot (\log 1)^2)$
    for every $C \in \mathbb{R}$.
  - `Papers.arxiv_2502_20702.erratum_main_intr_log_one`
    (`Papers/arxiv_2502_20702/Counterexample.lean`): the same set
    $A = \{0, 1, 3, 7\} \subset \mathbb{Z}$ satisfies `\label{f:main_intr_1}` at $K = 1 > 0$, yet
    $\mathcal{D}[A] = 5/2 > 1 = \exp(C \cdot 1^{1/3} \cdot (\log 1)^2)$ for every $C \in \mathbb{R}$.
- **Amended statements**:
  - `Papers.arxiv_2502_20702.addConst_le_exp_disjointAddCommonEnergyRatio` and
    `Papers.arxiv_2502_20702.addConst_le_exp_disjointAddCommonEnergyRatio_exists`
    (`MainBound.lean`), together with
    `Papers.arxiv_2502_20702.addConst_le_exp_of_forall_disjoint_addEnergy`,
    `Papers.arxiv_2502_20702.addConst_le_exp_of_forall_disjoint_addEnergy_exists`, and
    `Papers.arxiv_2502_20702.main_intr` (`Counterexample.lean`), replace $\log$ by
    $\max(1, \log(\cdot))$ so the bound holds for every finite subset $A$ (and every $K > 0$).
  - `Papers.arxiv_2502_20702.addConst_le_exp_disjointAddCommonEnergyRatio_of_exp_one_le`,
    `Papers.arxiv_2502_20702.addConst_le_exp_disjointAddCommonEnergyRatio_of_exp_one_le_exists`,
    `Papers.arxiv_2502_20702.addConst_le_exp_of_forall_disjoint_addEnergy_of_exp_one_le`, and
    `Papers.arxiv_2502_20702.addConst_le_exp_of_forall_disjoint_addEnergy_of_exp_one_le_exists`
    preserve the unshifted $(\log \cdot)^2$ factor whenever $\mathcal{E}_*[A] \ge e$ (respectively
    $K \ge e$).

## Source & Attribution

- **Title**: *On common energies and sumsets II*
- **Author(s)**: I.D. Shkredov
- **Copyright**: Copyright © 2026 I.D. Shkredov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.20702 (`arXiv:2502.20702v1`); DOI: https://doi.org/10.1016/j.disc.2026.115296; Discrete Mathematics (Rank #107)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of every compiled theorem, proposition, and lemma
from I.D. Shkredov, *"On common energies and sumsets II"* (`main.tex`,
`arXiv:2502.20702`; staged in `NOTICE` without an explicit `vN`
version suffix), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with no extra axioms and no `sorry`s.

All results are stated on canonical `Finset G` carriers over an additive commutative group
`[AddCommGroup G] [DecidableEq G]`, using `Finset.addEnergy` (`E[A, B]`), `Finset.addConst`
(`σ[A]`), and the common additive energy ratios `Finset.addCommonEnergyRatio` ($\mathcal{E}_T[A]$)
and `Finset.disjointAddCommonEnergyRatio` ($\mathcal{E}_*[A]$) defined in
`PaperLib.Combinatorics.Additive.CommonEnergy`.

Two statements in the source manuscript omit small-parameter adjustments at $K = 1$ or
$\mathcal{E}_*[A] = 1$ (an omitted multiplicative constant in `\label{t:sh_pre_intr}` and an
unshifted $\log^2$ factor in `\label{t:main}` / `\label{t:main_intr}`). Both are documented with
compiling Lean counterexamples and amended statements in `## Formalization Notes`. In addition,
the arithmetic regularity theorem holds verbatim as stated and is proved directly
by maximizing a convex piecewise $x^3 / x^{3/2}$ partition-energy functional so that no
$|A| / |A_i|$ loss arises in the component structure bound.

## Section-to-Module Mapping

| Paper section & label | Lean module | Main declarations (in `Papers.arxiv_2502_20702`) |
|:--- |:--- |:--- |
| Sec. 1–2, `\label{sec:def}` (energy ratio chain) | `IntroCriteria.lean` | `addCommonEnergyRatio_chain`, `addCommonEnergyRatio_chain_witness_int` |
| Sec. 1, `\label{t:BSzG_intr}` | `IntroCriteria.lean` | `balog_szemeredi_gowers_rpow_forward`, `balog_szemeredi_gowers_rpow_backward`, `balog_szemeredi_gowers_intr`, `balog_szemeredi_gowers_intr_witness_int` |
| Sec. 1–2, `\label{t:sh_pre_intr}` | `IntroCriteria.lean` | `card_add_self_to_subset_energy`, `addCommonEnergyRatio_two_le_of_card_add_self_le`, `card_add_self_to_ratio_energy`, `card_add_self_le_of_subset_energy`, `addConst_le_poly_addCommonEnergyRatio_two`, `addCommonEnergyRatio_two_poly_equiv_addConst`, `shkredov_common_energy_criterion`, `erratum_sh_pre_intr_zmod3`, `erratum_sh_pre_intr_pair_int` |
| Sec. 1, `\label{t:main_intr}` | `Counterexample.lean` | `addConst_le_exp_of_forall_disjoint_addEnergy`, `addConst_le_exp_of_forall_disjoint_addEnergy_of_exp_one_le`, `main_intr_lower_bound`, `main_intr`, `erratum_main_intr_log_one` |
| Sec. 3, `\label{l:E(A,B)_Schoen}` | `LargeSubset.lean` | `schoen_energy_covering_eq`, `schoen_energy_covering_empty_B_sharpness` |
| Sec. 3, `\label{p:A'_large}` | `LargeSubset.lean` | `card_add_self_le_of_subset_addConst`, `card_add_self_le_of_subset_addConst_singleton_sharpness`, `card_add_self_le_of_subset_addConst_witness_int` |
| Sec. 3, `\label{t:main}` | `MainBound.lean` | `addConst_le_exp_disjointAddCommonEnergyRatio`, `addConst_le_exp_disjointAddCommonEnergyRatio_exists`, `addConst_le_exp_disjointAddCommonEnergyRatio_of_exp_one_le`, `addConst_le_exp_disjointAddCommonEnergyRatio_of_exp_one_le_exists`, `erratum_main_sidon_four` |
| Sec. 4, `\label{t:constr}` | `BridgeConstruction.lean`, `Counterexample.lean` | `bridgeDim`, `bridgeLayer`, `bridgeSet`, `disjointAddCommonEnergyRatio_bridgeSet_le`, `bridgeSet_constr_bounds`, `exists_bridgeSet_constr`, `exists_bridgeSet_constr_min` |
| Sec. 5, `\label{t:str}` | `ArithmeticRegularity.lean` | `arithmetic_regularity`, `arithmetic_regularity_exists`, `arithmetic_regularity_witness_int` |

Shared reusable additive-combinatorics infrastructure extracted alongside this formalization lives
in `PaperLib/Combinatorics/Additive/CommonEnergy.lean` (common additive energy ratios
`Finset.addCommonEnergyRatio` and `Finset.disjointAddCommonEnergyRatio`, Ruzsa direct-sum
covering, and Schoen's greedy energy covering).

## Verification

Build the umbrella module and audit axioms under standard Lean axioms:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2502_20702'
```
