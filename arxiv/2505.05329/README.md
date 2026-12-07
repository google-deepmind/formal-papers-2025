# Explicit sumset sizes in additive number theory (`arXiv:2505.05329v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source checked:
`Explicit_sumset_sizes_in_additive_number_theory.tex`
(`arXiv:2505.05329v5`, Melvyn B. Nathanson, *Explicit sumset sizes in additive number theory*,
dated October 28, 2025; Canadian Mathematical Bulletin 69 (2026), 865–876).

### 1. Boundary regime $a < b \le hc$ in the two-interval sumset size theorem

- **Location**: Section 3, Theorem 7, Eq. (9) (L658–675) and proof (L726–758).
- **Statement in source**: For integers $0 \le c < a < b$, $A = [0, a] \cup [b, b + c]$,
  $h \ge 2$, and $i_0 = \lfloor (ha - b) / (a - c) \rfloor$, the theorem states that whenever
  $a < b \le ha$,
  $$|hA| = (i_0 + 1)b + (h - i_0)(ha + 1) - \frac{(h + i_0 + 1)(h - i_0)(a - c)}{2}.$$
- **Note**: In the proof (L710–736), consecutive intervals $L_i$ and $L_{i + 1}$
  ($i \in [0, h - 1]$) are disjoint precisely when $i \in [i_0 + 1, h - 1]$. The next step
  forms $L_0^* = \bigcup_{i = 0}^{i_0 + 1} L_i$, which requires $i_0 + 1 \le h$, i.e.,
  $i_0 \le h - 1$, equivalently $b > hc$. Whenever $c \ge 1$ and $a < b \le hc$ (equivalently
  $i_0 \ge h$), every consecutive pair $L_i, L_{i + 1}$ ($0 \le i \le h - 1$) overlaps, so
  $hA = \bigcup_{i = 0}^h L_i = [0, h(b + c)]$ and $|hA| = h(b + c) + 1$, which strictly exceeds
  the stated formula (already off by $1$ when $b = hc$, i.e., $i_0 = h$).
- **Counterexamples** (proved in `Papers/arxiv_2505_05329/TwoIntervals.lean`):
  - `theorem_abc_counterexample`: $a = 4$, $b = 6$, $c = 3$, $h = 2$. Here $0 \le c < a < b \le ha$
    and $A = [0, 4] \cup [6, 9]$ has a gap at $5$, with $i_0 = \lfloor (8 - 6) / 1 \rfloor = 2$,
    $2A = [0, 18]$, and $|2A| = 19$, whereas Eq. (9) evaluates to
    $3 \cdot 6 + 0 - 0 = 18 \ne 19$.
  - `theorem_abc_counterexample_h3`: $a = 4$, $b = 6$, $c = 3$, $h = 3$. Here $i_0 = 6$ and
    $|3A| = 28$, whereas Eq. (9) evaluates to $18 \ne 28$.
- **Adjusted formulation** (proved in `Papers/arxiv_2505_05329/TwoIntervals.lean`):
  - For $hc < b \le ha$ (equivalently $0 \le i_0 \le h - 1$), Eq. (9)
    holds verbatim (`theorem_abc_le_of_gt_hc_int`, `theorem_abc_le_of_gt_hc`).
  - For $a < b \le hc$ (equivalently $i_0 \ge h$), $hA = [0, h(b + c)]$ and $|hA| = h(b + c) + 1$
    (`theorem_abc_le_hc`).
  - Equivalently, replacing $i_0$ with $m = \min(i_0, h - 1)$ in Eq. (9)
    yields a single unified formula valid for all $a < b \le ha$ (`theorem_abc_le_clamped`).
  - All subsequent corollaries (Corollary 4 through Corollary 7) specialize to $c = 0$, where $b > hc = 0$ holds automatically,
    so their statements are unaffected.

### 2. Proof-parameter boundary case $k = 3$ in Corollary 6

- **Location**: Section 3, proof of Corollary 6 (L832–836).
- **Note**: The statement $hk \in \mathcal{R}_{\mathbb{Z}}(h, k)$ for all $h \ge 2$ and $k \ge 3$
  holds verbatim, and the witness set $A = [0, k - 2] \cup \{k\}$ works in all cases. However,
  the proof's parameter choice $i_0 = h - 2$ and $r = k - 4$ in Corollary 4 requires $k \ge 4$ so that $r \in [0, k - 3]$. When $k = 3$,
  $A = \{0, 1, 3\}$ ($b = 3$) still satisfies $|hA| = 3h = hk$, falling under the $b > h(k - 2)$
  branch of Corollary 4 when $h = 2$, and under $i_0 = h - 3$,
  $r = 0$ when $h \ge 3$ (formalized in `TwoIntervals.lean`, `corollary_ak`).

## Source & Attribution

- **Title**: *Explicit sumset sizes in additive number theory*
- **Author(s)**: Melvyn B. Nathanson
- **Copyright**: Copyright © 2025 Melvyn B. Nathanson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.05329v5 (`arXiv:2505.05329v5`); DOI: https://doi.org/10.4153/S0008439525101549; Canadian Mathematical Bulletin 69 (2026), 865-876
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, lemmas, theorems, and corollaries in
`Explicit_sumset_sizes_in_additive_number_theory.tex`
(`arXiv:2505.05329v5`), including both the five cited background theorems of Section 1 and all ten
results of Sections 2 and 3. Every declaration is proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or
megatheorems.

One boundary discrepancy in the two-interval sumset cardinality formula of Section 3
(Theorem 7, Eq. (9), regime $a < b \le hc$) is documented with compiling
counterexamples and an adjusted formulation in `## Formalization Notes`; all corollaries in Section 3
take $c = 0$ and hold as stated.

## Module Map

- [`Papers/arxiv_2505_05329.lean`](Papers/arxiv_2505_05329/): umbrella module exporting the full
  formalization inside `namespace Papers.arxiv_2505_05329`.
- [`Basic.lean`](Papers/arxiv_2505_05329/Basic.lean): dilations, integer affine equivalence, $\mathcal{R}_{\mathbb{Z}}(h,
  k) = \mathcal{R}_{\mathbb{N}}(h, k)$, minimum and maximum sumset sizes, the minimal realizing
  bound $N(h, k)$, discrete simplices $\mathcal{X}_{h, k}$, dot products, the index sum set
  $\mathcal{I}_{h, k}$, and interval gap predicates.
- [`Background.lean`](Papers/arxiv_2505_05329/Background.lean): Section 1 background theorems and examples, including
  $\mathcal{R}_{\mathbb{Z}^n}(h, k) = \mathcal{R}_{\mathbb{Z}}(h, k)$, the exact $2$-fold range
  and $N(2, k) < 2^k$, the exponential bound $N(h, k) < 4(4h)^{k - 1}$ via vertex solutions and
  Cramer's rule, the concrete $h = k = 3$ examples, missing sumset sizes and Schinina's gap
  theorem, and the triangular-difference classification of $\mathcal{R}_{\mathbb{Z}}(h, 3)$.
- [`IntervalProgressions.lean`](Papers/arxiv_2505_05329/IntervalProgressions.lean): Section 2 index-sum identity
  $\mathcal{I}_{h, k} = [0, (k - 1) h]$, structure and piecewise cardinality of $h$-fold sumsets
  of arithmetic progressions of intervals $P + [0, a - 1]$, and the resulting explicit arithmetic
  progressions in $\mathcal{R}_{\mathbb{Z}}(h, k)$ and $\mathcal{R}_{\mathbb{Z}}(h, 4)$ and square
  sumset sizes for $k = a^2$.
- [`TwoIntervals.lean`](Papers/arxiv_2505_05329/TwoIntervals.lean): Section 3 affine reflection symmetry for
  $[0, a] \cup [b, b + c]$, interval decomposition of $hA$, counterexamples and sharp three-case /
  clamped repair for the two-interval sumset cardinality theorem, and all four corollaries for
  $[0, k - 2] \cup \{b\}$ yielding explicit arithmetic progressions and integer intervals in
  $\mathcal{R}_{\mathbb{Z}}(h, k)$ and $\mathcal{R}_{\mathbb{Z}}(h, 4)$.
