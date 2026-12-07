# Assouad Dimension of the Takagi Function (`arXiv:2502.01140`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lai Jiang's preprint *Assouad dimension of the Takagi function* (compiled LaTeX title: *Assouad dimension of the graph for Takagi function*, `arXiv:2502.01140`, source dated `2025-03-14`).

## Formalization Notes

Verified against `Takagi-Assouad-0314.tex` (`arXiv:2502.01140`, dated `2025-03-14`, stopping strictly at `\end{document}` on line 849). Every item below identifies a statement discrepancy under the paper's standing assumptions together with its compiling Lean 4 counterexample and repaired formalization.

### 1. `etaLimsup` vs. `etaSup` in Lemmas 2.1, 2.3, and 2.5

Section 2 of `Takagi-Assouad-0314.tex` (line 317) defines

$$\eta := \max\Bigl\{1,\ \limsup_{k \to \infty} b^k |c_k|\Bigr\}$$

(`etaLimsup`). Under the standing growth assumption $\limsup_{k \to \infty} b^k |c_k| < \infty$ (`HasGrowthBound`), the global supremum $\sup_{k \in \mathbb{N}} b^k |c_k|$ is finite (`hasGrowthBound_iff_exists_bdd`), whereas early coefficients $c_k$ can satisfy $b^k |c_k| > \eta_{\limsup}$. The proofs of Lemmas 2.1, 2.3, and 2.5 apply the inequality $b^k |c_k| \le \eta$ for all $k \ge n$ or all $k \ge 0$, which requires replacing $\eta_{\limsup}$ by the global supremum constant

$$\eta_{\sup} := \max\Bigl\{1,\ \sup_{k \in \mathbb{N}} b^k |c_k|\Bigr\}$$

(`etaSup`). With `etaSup`, all three lemmas and the proof of Theorem 1.1 hold unconditionally under the stated hypothesis $\limsup_{k \to \infty} b^k |c_k| < \infty$.

#### 1a. Lemma 2.1 (`\label{lem:cover}`, lines 344–366)

- **Compiled statement**: $\mathcal{G} f_{\mathbf{c}, b} \subset S_n$ for every $n \in \mathbb{Z}^+$, where $S_n = \{(x, y) : x \in [0, 1],\, |H_n(x) - y| \le \eta b^{-n}\}$ with $\eta = \eta_{\limsup}$.
- **Note**: For any $k \ge n$ with $b^k |c_k| > \eta_{\limsup}$, the remainder $|f_{\mathbf{c}, b}(x) - H_n(x)|$ can exceed $\eta_{\limsup} b^{-n}$.
- **Lean counterexample**: `counterexample_lem_cover_etaLimsup` (`counterexample_lem_cover_etaLimsup_witness`) in [TakagiPartialSums.lean](Papers/arxiv_2502_01140/TakagiPartialSums.lean) takes $b = 2$, $c_1 = 10$, and $c_k = 0$ for $k \ne 1$. This satisfies all standing assumptions ($b \ge 2$ and $\limsup_{k \to \infty} 2^k |c_k| = 0 < \infty$, giving $\eta_{\limsup} = 1$), yet at $n = 1$ and $x = 1/4$, we have $H_1(1/4) = 0$ and $f_{\mathbf{c}, 2}(1/4) = 5 > 1 \cdot 2^{-1}$, so $(1/4, f_{\mathbf{c}, 2}(1/4)) \notin S_1$.
- **Amended statements**: `abs_takagiClass_sub_partialSum_le`, `takagiClass_graph_subset_stripSet`, `abs_blockSum_le_sub`, and `abs_blockSum_le` using `etaSup`.

#### 1b. Lemma 2.3 (`\label{lem:lips}`, lines 413–448)

- **Compiled statement**: $|H_n(x_1) - H_n(x_2)| \le n \eta |x_1 - x_2|$ and $|H_{n,m}(x_1) - H_{n,m}(x_2)| \le m \eta |x_1 - x_2|$ for all $n, m \in \mathbb{Z}^+$ and $x_1, x_2 \in [0, 1]$, with $\eta = \eta_{\limsup}$.
- **Note**: The proof bounds each term $|c_k (\phi(b^k x_1) - \phi(b^k x_2))|$ by $\eta_{\limsup} |x_1 - x_2|$, which fails if some index $k < n$ (or $n \le k < n + m$) satisfies $b^k |c_k| > \eta_{\limsup}$.
- **Lean counterexample**: `counterexample_lem_lips_etaLimsup` (`counterexample_lem_lips_etaLimsup_witness`) in [TakagiPartialSums.lean](Papers/arxiv_2502_01140/TakagiPartialSums.lean) uses the same valid sequence ($b = 2$, $c_1 = 10$, $c_k = 0$ for $k \ne 1$, $\eta_{\limsup} = 1$) at $x_1 = 0$, $x_2 = 1/4$: $|H_2(0) - H_2(1/4)| = 5 > 2 \cdot 1 \cdot (1/4) = 1/2$, and $|H_{1,1}(0) - H_{1,1}(1/4)| = 5 > 1 \cdot 1 \cdot (1/4) = 1/4$.
- **Amended statements**: `partialSum_lipschitz` and `blockSum_lipschitz` using `etaSup`.

#### 1c. Lemma 2.5 (`\label{lem:tkey-new}`, lines 479–580)

- **Compiled statement**: With $\eta = \eta_{\limsup}$, $\mathcal{N}_{b^{-n-m}}(S_{n+m} \cap ([\frac{i-1}{b^n}, \frac{i}{b^n}] \times [y - \eta b^{-n}, y + \eta b^{-n}])) \le (10\eta + m\eta + 4) b^m$ for all $n \ge 0$, $m \ge 1$, $1 \le i \le b^n$, and $y \in \mathbb{R}$.
- **Note**: The estimate relies on Lemmas 2.1 and 2.3 and can fail with $\eta = \eta_{\limsup}$ when a finite index $k$ satisfies $b^k |c_k| > \eta_{\limsup}$.
- **Lean counterexample**: `counterexample_lem_key_etaLimsup` in [MeshOscillationAndKeyLemma.lean](Papers/arxiv_2502_01140/MeshOscillationAndKeyLemma.lean) sets $b = 2$, $c_4 = 2$, and $c_k = 0$ for $k \ne 4$ (so $\limsup_{k \to \infty} 2^k |c_k| = 0$ and $\eta_{\limsup} = 1$). Taking $n = 0$, $m = 5$, $i = 1$, and $y = 1/2$, the stated right-hand side equals $(10 + 5 + 4)\cdot 2^5 = 608$, whereas $1024$ points of $S_5 \cap ([0, 1] \times [-1/2, 3/2])$ lie strictly in the interiors of $1024$ distinct $2^{-5}$-mesh squares (`608 < 1024`).
- **Amended statements**: `sum_osc_partialSum_inter_le` and `meshCoverNumber_stripSet_inter_le` using `etaSup` (generalized to all $i \in \mathbb{Z}$).

---

### 2. Unaligned Interval Covering Constant in Lemma 2.4 (`\label{lem:osci}`, lines 468–474)

- **Compiled statement**: For every $d \in \mathbb{R}$, $r > 0$, and continuous function $g$ on $[d, d + r]$, $\mathcal{N}_r(\mathcal{G} g) \le O(g, [d, d + r]) / r + 2$, where $\mathcal{N}_r$ is the least number of squares from the origin-anchored $r$-mesh $\{[m_1 r, (m_1 + 1) r] \times [m_2 r, (m_2 + 1) r] : m_1, m_2 \in \mathbb{Z}\}$ covering $\mathcal{G} g$.
- **Note**: When $[d, d + r]$ is not aligned to the $r$-mesh ($d \notin r\mathbb{Z}$), it intersects two consecutive vertical mesh columns $[k r, (k + 1) r]$ and $[(k + 1) r, (k + 2) r]$ rather than one, so covering $\mathcal{G} g$ by origin-anchored $r$-mesh squares can require up to twice the vertical-column count.
- **Lean counterexample**: `counterexample_lem_osci_unaligned` in [MeshOscillationAndKeyLemma.lean](Papers/arxiv_2502_01140/MeshOscillationAndKeyLemma.lean) takes $d = 1/2$, $r = 1$, and the continuous tent function $g(x) = 1/2 + 2(1 - |2x - 2|)$ on $[1/2, 3/2]$. Here $O(g, [1/2, 3/2]) = 2$ and $O(g, [1/2, 3/2]) / r + 2 = 4$, whereas $\mathcal{N}_1(\mathcal{G} g) \ge 6$ since $\mathcal{G} g$ contains six points strictly inside the interiors of the six distinct $1$-mesh squares $\{0, 1\} \times \{0, 1, 2\}$.
- **Amended statements**:
  - For any subset $E \subseteq [k r, (k + 1) r]$ of a mesh-aligned column ($k \in \mathbb{Z}$), the bound $\mathcal{N}_r(\mathcal{G}(g|_E)) \le O(g, E) / r + 2$ holds (`meshCoverNumber_funcGraph_aligned_le_of_bdd`, `meshCoverNumber_funcGraph_aligned_le`). Note that the subintervals $I_j$ to which Lemma 2.4 is applied in Lemma 2.5 are $b^{-n-m}$-mesh-aligned.
  - For an arbitrary unaligned interval $[d, d + r]$, splitting across the two intersecting mesh columns gives $\mathcal{N}_r(\mathcal{G}(g|_{[d, d+r]})) \le 2 (O(g, [d, d + r]) / r + 2)$ (`meshCoverNumber_funcGraph_Icc_le`).

---

### Minor Notational & Typographical Notes

- **Lemma 2.2 index typo (`\label{lem:linear}`, line 381)**: The upper bound on $i$ is printed as $1 \le i \le 2 r^n$ rather than $1 \le i \le 2 b^n$. In Lean, `partialSum_affine_on_halfGrid` establishes affinity on $[(i - 1)/(2b^n), i/(2b^n)]$ for all $n \in \mathbb{N}$ and all $i \in \mathbb{Z}$.
- **Index range in proof of Theorem 1.1 (lines 588–611)**: Lemma 2.5 is stated for $1 \le i \le b^n$, whereas the proof of Theorem 1.1 sums over $\ell \in \{i, i + 1, i + 2\}$ for $0 \le i \le b^n$, which touches $\ell = 0$ when $x_0 < b^{-n}$ and $\ell = b^n + 1, b^n + 2$ when $x_0 = 1$. `meshCoverNumber_stripSet_inter_le` is proved for all $i \in \mathbb{Z}$, covering these endpoint columns directly. Minor proof print slips at lines 510 ($I = [\frac{i-1}{b^n}, \frac{i-1}{b^n}]$ and $y \pm b^{-n}$), 554 ($H_n - H_{n-m}(x)$), 590 ($f_{\mathbf{c}}$), and 618 ($\mathcal{G} T_{a, b}$) do not affect the mathematical argument.
- **Corollary 1.3 parameter domain (`\label{cor:assouad}`, line 295)**: Stated as $\dim_{\mathrm{A}} \mathcal{G} T_{a, b} = 1 \iff 0 \le a \le b^{-1}$ under the Abstract's / Section 1.1's standing parameter regime $0 \le a < 1$ (`assouadDim_unitGraph_takagiTwoParam_eq_one_iff`, `assouadDim_unitGraph_takagiTwoParam_eq_one_iff_pos`); the backward direction also holds for negative $a$ with $|a| \le b^{-1}$ (`assouadDim_unitGraph_takagiTwoParam_eq_one_of_abs_le`).

## Source & Attribution

- **Title**: *Assouad dimension of the Takagi function* (LaTeX source title: *Assouad dimension of the graph for Takagi function*)
- **Author(s)**: Lai Jiang
- **Copyright**: Copyright © 2025 Lai Jiang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.01140 (`arXiv:2502.01140v2`, source `Takagi-Assouad-0314.tex`, submitted/updated `2025-03-14`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

For an integer base $b \ge 2$ and real coefficient sequence $\mathbf{c} = \{c_k\}_{k=0}^\infty$ satisfying $\sum_{k=0}^\infty |c_k| < \infty$, the generalized Takagi-class function is

$$f_{\mathbf{c}, b}(x) := \sum_{n=0}^\infty c_n\,\mathrm{dist}(b^n x, \mathbb{Z}), \qquad x \in [0, 1].$$

The main theorem establishes that whenever $\limsup_{k \to \infty} b^k |c_k| < \infty$, the unit graph $\mathcal{G} f_{\mathbf{c}, b} \subset \mathbb{R}^2$ has Assouad dimension (as well as Hausdorff and box-counting dimensions) equal to $1$. In particular:

- For every $b \ge 2$, the generalized Takagi–van der Waerden function $T_b$ and classical Takagi function $T = T_2$ satisfy $\dim_{\mathrm{A}}(\mathcal{G} T_b) = 1$.
- For the two-parameter Takagi function $T_{a, b}$ ($b \ge 2$, $0 \le a < 1$), $\dim_{\mathrm{A}}(\mathcal{G} T_{a, b}) = 1$ if and only if $a \le b^{-1}$; in the supercritical regime $b^{-1} < a < 1$, both the lower and upper box-counting dimensions equal $2 + \frac{\log a}{\log b} > 1$, forcing $\dim_{\mathrm{A}}(\mathcal{G} T_{a, b}) > 1$.
- Every signed Takagi function $f_{\mathbf{r}}$ with $r_n \in \{1, -1\}$ satisfies $\dim_{\mathrm{A}}(\mathcal{G} f_{\mathbf{r}}) = 1$, including the alternating case $r_n = (-1)^n$.

**Axioms & Scope**: Every formalizable compiled result in `Takagi-Assouad-0314.tex`—including the open-cover and base-$b$ mesh characterizations of Assouad dimension, the dimension hierarchy Eq. `(1.3)`, the supercritical box-counting dimension formula in Section 1.3, all Section 2 lemmas, Theorem 1.1, Corollaries 1.2–1.3, and the Section 2 signed Takagi example—is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Four compiled-statement discrepancies (replacing $\eta_{\limsup}$ with $\eta_{\sup}$ in Lemmas 2.1, 2.3, and 2.5, and mesh-aligned vs. general-interval constants in Lemma 2.4) are amended in the formalization and documented with formal Lean counterexamples in `## Formalization Notes`. Two illustrative `.png` plots referenced in `Takagi-Assouad-0314.tex` (`Figure_314_1.png`, `Figure_314_2.png`) are not present in the source archive and contain no mathematical definitions or theorem statements.

## Module Structure

| Module | Summary |
|:--- |:--- |
| [CoveringDimensions.lean](Papers/arxiv_2502_01140/CoveringDimensions.lean) | Bi-Lipschitz bridge between `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`; graph sets `funcGraph`, `unitGraph`; dimension hierarchy Eq. `(1.3)` and unit-graph lower bounds $\ge 1$; open-cover and base-$b$ mesh Assouad dimension equivalences (`openAssouadDim_eq_assouadDim`, `meshAssouadDim_eq_assouadDim`, `assouadDim_le_of_meshCover_bound`). |
| [TakagiPartialSums.lean](Papers/arxiv_2502_01140/TakagiPartialSums.lean) | Definitions of `takagiClass`, `takagiTwoParam`, `takagiGen`, `takagiClassical`, `signedTakagi`, `partialSum`, `blockSum`, `HasGrowthBound`, `etaLimsup`, `etaSup`, `stripSet`; amended Lemma 2.1 and Lemma 2.3 with `etaSup`, generalized half-grid affinity Lemma 2.2 (`partialSum_affine_on_halfGrid`), and `etaLimsup` counterexamples. |
| [MeshOscillationAndKeyLemma.lean](Papers/arxiv_2502_01140/MeshOscillationAndKeyLemma.lean) | Oscillation API (`osc`), amended Lemma 2.4 (`meshCoverNumber_funcGraph_aligned_le`, `meshCoverNumber_funcGraph_Icc_le`) and unaligned counterexample (`counterexample_lem_osci_unaligned`), and repaired/generalized key strip-covering Lemma 2.5 (`sum_osc_partialSum_inter_le`, `meshCoverNumber_stripSet_inter_le`, `counterexample_lem_key_etaLimsup`). |
| [BoxDimensionSupercritical.lean](Papers/arxiv_2502_01140/BoxDimensionSupercritical.lean) | Hölder continuity (`holder_takagiTwoParam`), upper box-counting bound (`upperBoxDim_unitGraph_takagiTwoParam_le`), second-difference packing lower bound (`le_lowerBoxDim_unitGraph_takagiTwoParam`), exact formula `2 + log a / log b` (`lowerBoxDim_unitGraph_takagiTwoParam`, `upperBoxDim_unitGraph_takagiTwoParam`), and strict inequality `1 < assouadDim` (`one_lt_assouadDim_unitGraph_takagiTwoParam`) for `b⁻¹ < a < 1`. |
| [MainTheorems.lean](Papers/arxiv_2502_01140/MainTheorems.lean) | Main results (`assouadDim_unitGraph_takagiClass_eq_one`, `dimH_unitGraph_takagiClass_eq_one`, `lowerBoxDim_unitGraph_takagiClass_eq_one`, `upperBoxDim_unitGraph_takagiClass_eq_one`), generalized/classical corollaries (`assouadDim_unitGraph_takagiGen_eq_one`, `assouadDim_unitGraph_takagiClassical_eq_one`), two-parameter equivalence (`assouadDim_unitGraph_takagiTwoParam_eq_one_iff`, `assouadDim_unitGraph_takagiTwoParam_eq_one_iff_pos`, `assouadDim_unitGraph_takagiTwoParam_eq_one_of_abs_le`), signed Takagi example, and concrete witnesses. |
| [../arxiv-2502.01140.lean](Papers/arxiv_2502_01140/) | Top-level umbrella module exporting `Papers.arxiv_2502_01140`. |

## Paper-to-Lean Correspondence

All paper-specific declarations live inside `namespace Papers.arxiv_2502_01140`.

| Compiled Source Reference (`Takagi-Assouad-0314.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1.1, Eqs. (1.1)–(1.2) (`eq:takagi-class`), `G f` | `takagiClassical`, `takagiGen`, `takagiTwoParam`, `takagiClass`, `funcGraph`, `unitGraph` |
| Section 1.2 (open $\delta$-cover $\dim_A$, mesh $\mathcal{N}_\delta$, mesh $\dim_A$) | `openAssouadDim_eq_assouadDim`, `meshCoverNumber`, `meshAssouadDim_eq_assouadDim` |
| Section 1.2, Eq. (1.3) (`eq:dim_H<B<F`) | `dimH_le_assouadDim`, `dim_hierarchy_of_isBounded` |
| Section 1.3 (unit graph $\ge 1$, $\dim_B \mathcal{G} T_b = \dim_H \mathcal{G} T_b = 1$) | `one_le_dimH_unitGraph`, `one_le_assouadDim_unitGraph`, `dimH_unitGraph_takagiGen_eq_one`, `lowerBoxDim_unitGraph_takagiGen_eq_one`, `upperBoxDim_unitGraph_takagiGen_eq_one` |
| Theorem 1.1 (`thm:assouad`) | `isBounded_unitGraph_takagiClass`, `assouadDim_unitGraph_takagiClass_eq_one` |
| Corollary 1.2 (`cor:assouad-old`) | `assouadDim_unitGraph_takagiGen_eq_one`, `assouadDim_unitGraph_takagiClassical_eq_one` |
| Section 1.3 (supercritical box-dimension display) | `lowerBoxDim_unitGraph_takagiTwoParam`, `upperBoxDim_unitGraph_takagiTwoParam`, `one_lt_assouadDim_unitGraph_takagiTwoParam` |
| Corollary 1.3 (`cor:assouad`) & Abstract | `assouadDim_unitGraph_takagiTwoParam_eq_one_iff`, `assouadDim_unitGraph_takagiTwoParam_eq_one_iff_pos`, `assouadDim_unitGraph_takagiTwoParam_eq_one_of_abs_le` |
| Section 2 definitions (`H_n`, `H_{n,m}`, `S_n`, growth bound) | `partialSum`, `blockSum`, `stripSet`, `HasGrowthBound`, `etaLimsup`, `etaSup` |
| Lemma 2.1 (`lem:cover`, repaired with `etaSup`) | `abs_takagiClass_sub_partialSum_le`, `takagiClass_graph_subset_stripSet`, `abs_blockSum_le_sub`, `abs_blockSum_le` |
| Lemma 2.2 (`lem:linear`, all `n : ℕ`, `i : ℤ`) | `partialSum_affine_on_halfGrid` |
| Lemma 2.3 (`lem:lips`, repaired with `etaSup`) | `partialSum_lipschitz`, `blockSum_lipschitz` |
| Lemma 2.4 (`lem:osci`, repaired) | `osc`, `meshCoverNumber_funcGraph_aligned_le`, `meshCoverNumber_funcGraph_Icc_le` |
| Lemma 2.5 (`lem:tkey-new`, repaired with `etaSup`, all `i : ℤ`) | `sum_osc_partialSum_inter_le`, `meshCoverNumber_stripSet_inter_le` |
| Section 2 Example (`exam`, signed Takagi) | `signedTakagi`, `assouadDim_unitGraph_signedTakagi_eq_one`, `alternatingSign_eta_and_assouadDim` |
| Concrete intended-domain witnesses | `witness_vanDerWaerden_assouadDim`, `witness_supercritical_takagiTwoParam`, `witness_critical_and_earlySpike` |

## Building

```bash
lake build
```
