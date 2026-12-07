# Improved and Refined Bohr-Type Inequalities for Slice Regular Functions over Octonions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the main results, slice-algebraic preliminaries, and sharpness proofs of
Sabir Ahammed and Molla Basir Ahamed, *Improved and Refined Bohr-Type Inequalities for Slice Regular
Functions over Octonions* (`arXiv:2507.01981v1`), proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Sabir Ahammed and Molla Basir Ahamed, *Improved and Refined Bohr-Type Inequalities for
Slice Regular Functions over Octonions*, `arXiv:2507.01981v1`
(`P1-Octonion-Slice_-Aha-Aha-24-06-2025.tex`).

The three half-space Bohr inequalities in Section 1 (Theorems 1.5, 1.6, and 1.7) require the
constant term $a_0 = f(0)$ to be real and nonnegative ($a_0 \in [0, 1] \cdot 1$ for Theorem 1.5,
and $a_0 \in [0, 1) \cdot 1$ for Theorems 1.6 and 1.7). Below we record each compiled statement
discrepancy, the explicit compiled counterexample under all standing hypotheses of the paper, and
the sharp amended formulation proved in Lean 4 under standard Lean axioms.

### 1. Theorem 1.5 (`\label{Th-1.5}`, lines 427–442): missing real-nonnegative assumption on $f(0)$

- **Compiled statement**: Let $m \in (0, 1]$, $\lambda \ge 0$, $j \ge 1$, and let $f$ be slice
  regular in $\mathbb{B}$ with $f(\mathbb{B}) \subseteq \Pi = \{x \in \mathbb{O}: \mathrm{Re}(x)
  \le 1\}$. The statement asserts $\mathcal{A}_f(x) + \lambda |f(x) - f(0)|^j \le 1$ for
  $|x| \le R^*_{m, \lambda, j}$, where $\mathcal{A}_f(x) = |a_0|^m + \sum_{k=1}^\infty |x^k a_k|$.
- **Note**: The coefficient bound $|a_k| \le 2(1 - \mathrm{Re}(a_0))$ ($k \ge 1$) controls
  the tail by $1 - \mathrm{Re}(a_0)$, whereas $\mathcal{A}_f(x)$ contains $|a_0|^m$. Without
  requiring $a_0 = \mathrm{Re}(a_0) \cdot 1$ and $\mathrm{Re}(a_0) \ge 0$, $|a_0|$ can strictly
  exceed $\mathrm{Re}(a_0)$ (or exceed $1$).
- **Compiled counterexamples** (`Papers/arxiv_2507_01981/HalfSpaceCounterexamples.lean`):
  1. *Non-real $a_0$ with $\mathrm{Re}(a_0) = 0 \in [0, 1)$*:
     `nonRealHalfSpaceCounterex` defines $f(x) = \frac{1}{2}\mathbf{i} + g_0(x)$, a non-constant
     left slice regular function mapping $\mathbb{B}$ into $\Pi$ with $\mathrm{Re}(f(0)) = 0$ and
     $|f(0)| = \frac{1}{2}$. At $m = 1$, $\lambda = 1$, $j = 2$, and
     $x = (\sqrt{5} - 2) \cdot 1$ ($|x| = R^*_{1, 1, 2}$), `counterexample_theorem_1_5_verbatim`
     proves $\mathcal{B}_f(x) = \frac{3}{2} > 1$.
  2. *Negative real $a_0$*: the non-constant slice regular map $g_{-2}$
     (`sliceHalfSpaceExtremal (-2)`) maps $\mathbb{B}$ into $\Pi$ with real $g_{-2}(0) = -2 \cdot
     1$, yet `counterexample_theorem_1_5_neg_real` proves $\mathcal{B}_{g_{-2}}(0) = 2 > 1$.
- **Adjusted formulation** (`Papers/arxiv_2507_01981/HalfSpaceBohr.lean`):
  - `theorem_1_5_halfSpace_bohr_re` proves the real-part version with $\mathrm{Re}(f(0))^m$ in
    place of $|a_0|^m$ for all slice regular $f : \mathbb{B} \to \Pi$ satisfying
    $\mathrm{Re}(f(0)) \ge 0$ (no reality hypothesis on $f(0)$ needed), and
    `remark_1_3_recovers_theoremF` recovers Xu's half-space Bohr inequality at $m = 1, \lambda = 0$.
  - `theorem_1_5_halfSpace_bohr` and `theorem_1_5_special_case` prove the original functional
    $\mathcal{B}_f(x) \le 1$ under the sharp additional hypotheses
    $f(0) = \mathrm{Re}(f(0)) \cdot 1$ and $\mathrm{Re}(f(0)) \ge 0$ (so $f(0) \in [0, 1] \cdot 1$).

### 2. Theorem 1.6 (`\label{Thm-1.7}`, lines 447–451; proof lines 707–734): $a_0$ must be real in $[0, 1) \cdot 1$

- **Compiled statement**: Assumes $f$ is as in Theorem F with $\mathrm{Re}(a_0) \in [0, 1)$, writes
  $\frac{1}{1 + a_0}$ inside $\mathcal{E}_f(x)$, and in the proof (lines 708–714) sets
  $\alpha = 1 - a_0$, using both $|a_0| = 1 - \alpha$ and $1 - \mathrm{Re}(a_0) = \alpha$.
- **Note**: For a non-real octonion $a_0$ with $\mathrm{Re}(a_0) \in [0, 1)$, $a_0$ is not
  a real scalar, and even when $\frac{1}{1 + a_0}$ is interpreted as $\frac{1}{1 + \mathrm{Re}(a_0)}$
  (or $\frac{1}{1 + |a_0|}$), the strict excess $|a_0| > \mathrm{Re}(a_0)$ breaks the inequality
  $\mathcal{E}_f(x) \le 1$ on $|x| \le R_*$.
- **Compiled counterexample** (`Papers/arxiv_2507_01981/HalfSpaceCounterexamples.lean`):
  For `nonRealHalfSpaceCounterex` ($f(x) = \frac{1}{2}\mathbf{i} + g_0(x)$, non-constant, slice
  regular on $\mathbb{B}$, $f(\mathbb{B}) \subseteq \Pi$, $\mathrm{Re}(a_0) = 0 \in [0, 1)$) at
  $x = R_* \cdot 1$, `counterexample_theorem_1_6_verbatim` proves $\mathcal{E}_f(x) = \frac{3}{2}
  > 1$ (indeed, even the linear majorant sum alone already exceeds $1$ at $|x| = R_*$).
- **Adjusted formulation** (`Papers/arxiv_2507_01981/HalfSpaceBohr.lean`):
  `theorem_1_6_halfSpace_refined` proves $\mathcal{E}_f(x) \le 1$ for $|x| \le R_*$ under the
  condition $f(0) = \mathrm{Re}(f(0)) \cdot 1$ and $\mathrm{Re}(f(0)) \in [0, 1)$, and
  `theorem_1_6_sharp` proves that $R_*$ is best possible.

### 3. Theorem 1.7 (`\label{Theom-1.7}`, lines 453–457; proof lines 736–772): $a_0$ must be real in $[0, 1) \cdot 1$

- **Compiled statement**: Assumes $f$ is as in Theorem F with $\mathrm{Re}(a_0) \in [0, 1)$, writes
  both $\frac{1}{1 + a_0}$ and $R(a_0) = \frac{1}{5 - 2 a_0}$ treating $a_0$ as a real scalar, and
  substitutes $|a_0| = a_0$ and $\mathrm{Re}(a_0) = a_0$ in the proof (lines 740–746).
- **Note**: For a non-real $a_0$ with $\mathrm{Re}(a_0) \in [0, 1)$, the inequality fails
  even when $a_0$ in $\frac{1}{1 + a_0}$ and $R(a_0)$ is interpreted as $\mathrm{Re}(a_0)$ (and
  likewise if interpreted as $|a_0|$).
- **Compiled counterexample** (`Papers/arxiv_2507_01981/HalfSpaceCounterexamples.lean`):
  For `nonRealHalfSpaceCounterex` ($f(x) = \frac{1}{2}\mathbf{i} + g_0(x)$, $\mathrm{Re}(a_0) = 0
  \in [0, 1)$) at $x = R(0) \cdot 1 = \frac{1}{5} \cdot 1$, `counterexample_theorem_1_7_verbatim`
  proves $\mathcal{F}_{8/9, f}(x) = \frac{883}{648} > 1$.
- **Adjusted formulation** (`Papers/arxiv_2507_01981/HalfSpaceBohr.lean`):
  `theorem_1_7_halfSpace_area_of_le` and `theorem_1_7_halfSpace_area` prove
  $\mathcal{F}_{\beta, f}(x) \le 1$ for all $\beta \in [0, 8/9]$ and $|x| \le R(\mathrm{Re}(f(0)))$
  under the condition $f(0) = \mathrm{Re}(f(0)) \cdot 1$ and $\mathrm{Re}(f(0)) \in [0, 1)$ (giving
  a completely algebraic proof of $L(t) > 0$ on $[0, 1)$ and $G_{8/9}(t) \le 0$ on $[0, 1]$ without
  computer algebra), and `theorem_1_7_sharp` / `theorem_1_7_sharp_exists` prove that $\beta = 8/9$
  is best possible.

## Source & Attribution

- **Title**: *Improved and Refined Bohr-Type Inequalities for Slice Regular Functions over Octonions*
- **Author(s)**: Sabir Ahammed, Molla Basir Ahamed
- **Copyright**: Copyright © 2025 Sabir Ahammed, Molla Basir Ahamed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.01981 (`arXiv:2507.01981v1`); arXiv math.CV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Built directly on the real division octonions
  `TauCeti.DivisionOctonionReal` (`TauCeti.Algebra.CayleyDickson.Quaternion`), complex slice
  embeddings `PaperLib.Analysis.Octonion.Exponential`, and the octonionic slice-regular
  function theory in `PaperLib.Analysis.Octonion.SliceRegular.{Basic,Representation,PowerSeries}`
  (stem functions, Cullen left slice regularity, Representation Formula, Maclaurin expansion on
  $\mathbb{B}$, Xu's and Ren–Wang's coefficient bounds, and extremal Möbius and Carathéodory
  families).
- **Half-space statement clarifications**: Theorems 1.1–1.4, Remarks 1.1 and 1.3, Lemma 2.1,
  Definitions 2.1–2.5, and background Theorems B and F are formalized as stated. For the three
  half-space inequalities (Theorems 1.5, 1.6, and 1.7), the verbatim statements omit the condition
  that the constant term $a_0 = f(0)$ is real and nonnegative ($a_0 \in [0, 1] \cdot 1$ for
  Theorem 1.5; $a_0 \in [0, 1) \cdot 1$ for Theorems 1.6 and 1.7). We prove the sharp repaired
  theorems (plus a real-part-only variant for Theorem 1.5) and commit explicit compiled
  counterexamples to the verbatim versions; see `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2507_01981.lean` | Paper entry point re-exporting all six modules. |
| `Papers/arxiv_2507_01981/Defs.lean` | Domains $\mathbb{B}, \Pi$; functionals $\mathcal{A}_f, \mathcal{B}_f, \mathcal{C}_f, S_x^*, Q_N, \mathcal{D}_f, \mathcal{E}_f, \mathcal{F}_{\beta,f}$; constants $R_m, M_m, c_k, L(d_1,\dots,d_N), R(a_0)$; power-concavity and series majorants. |
| `Papers/arxiv_2507_01981/SliceAlgebra.lean` | Section 2: general Splitting Lemma (Lemma 2.1), stem recovery and uniqueness, slice product, slice-preserving functions, slice conjugate, normal function, zero set, slice reciprocal and cancellation identities (Definitions 2.1–2.5), extremal Möbius/Carathéodory slice-reciprocal identities, and background Theorems B and F. |
| `Papers/arxiv_2507_01981/UnitBallBohr.lean` | Theorems 1.1, 1.2, and 1.3; Remark 1.1; unique root $R_{m,\lambda,q}$ with $R_{1,1,2} = 2 - \sqrt{3}$; sharpness of $R_m = m/(2+m)$ for $\mathcal{A}_f$ and $\mathcal{C}_f$. |
| `Papers/arxiv_2507_01981/AreaBohr.lean` | Theorem 1.4 (planar-area polynomial improved Bohr inequality), sharpness of $R_m$, and intended-domain non-vacuity on a non-quaternionic octonionic map. |
| `Papers/arxiv_2507_01981/HalfSpaceBohr.lean` | Theorems 1.5, 1.6, and 1.7 (repaired with $f(0) \in [0,1]\cdot 1$ or $[0,1)\cdot 1$), real-part variant of Theorem 1.5, Remark 1.3, explicit roots $R^*_{1,1,2} = \sqrt{5}-2$ and $R_*$, algebraic proof replacing Mathematica in Theorem 1.7, and sharpness of $R_*$ and $\beta = 8/9$. |
| `Papers/arxiv_2507_01981/HalfSpaceCounterexamples.lean` | Explicit compiled counterexamples to the verbatim statements of Theorems 1.5, 1.6, and 1.7, together with a non-quaternionic intended-domain non-vacuity witness. |

## Formalized Results Summary

| Paper item (`arXiv:2507.01981v1`) | Key Lean declaration(s) (in `Papers.arxiv_2507_01981`) |
|:--- |:--- |
| Theorem B (Xu 2021) | `theoremB_bohr_octonion`, `theoremB_sharp` |
| Theorem 1.1 & Remark 1.1 | `theorem_1_1_bohr_rpow`, `theorem_1_1_sharp`, `theorem_1_1_sharp_exists`, `remark_1_1_recovers_theoremB` |
| Theorem 1.2 | `existsUnique_bohrRootB`, `bohrRadiusB`, `bohrRadiusB_one_one_two`, `theorem_1_2_bohr_remainder`, `theorem_1_2_special_case` |
| Theorem 1.3 | `theorem_1_3_bohr_refined`, `theorem_1_3_sharp`, `theorem_1_3_sharp_exists` |
| Theorem 1.4 | `theorem_1_4_area_bohr`, `theorem_1_4_sharp`, `theorem_1_4_sharp_exists`, `theorem_1_4_radius_optimal` |
| Theorem F (Xu 2021) | `frontier_halfSpacePi`, `infDist_frontier_halfSpacePi`, `theoremF_halfSpace_bohr` |
| Theorem 1.5 & Remark 1.3 | `existsUnique_bohrRootHalfSpace`, `bohrRadiusHalfSpace_one_one_two`, `theorem_1_5_halfSpace_bohr_re`, `theorem_1_5_halfSpace_bohr`, `theorem_1_5_special_case`, `remark_1_3_recovers_theoremF` |
| Theorem 1.6 | `existsUnique_cubicHalfSpace_root`, `bohrRadiusE_bounds`, `theorem_1_6_halfSpace_refined`, `theorem_1_6_sharp` |
| Theorem 1.7 | `theorem_1_7_halfSpace_area_of_le`, `theorem_1_7_halfSpace_area`, `theorem_1_7_sharp`, `theorem_1_7_sharp_exists` |
| Definitions 2.1–2.5 & Lemma 2.1 | `IsSplittingBasis`, `splitting_lemma`, `stemPair_unique_of_inducedSliceFun_eqOn`, `sliceProd`, `IsSlicePreservingStem`, `sliceConj`, `sliceNormal`, `sliceRecip` |
| Verbatim counterexamples & non-vacuity | `counterexample_theorem_1_5_verbatim`, `counterexample_theorem_1_5_neg_real`, `counterexample_theorem_1_6_verbatim`, `counterexample_theorem_1_7_verbatim`, `nonvacuity_unitBall_octonionic`, `halfSpace_theorems_nonvacuous` |
