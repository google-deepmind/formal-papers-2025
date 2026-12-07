# Optimal Sets and Quantization Errors under Geometric Constraints for Discrete Distributions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Prabhat Tamrakar, Bismark Bimpong, S. K. Katiyar, Sayandip Pandit, and
Mrinal Kanti Roychowdhury, *"Optimal Sets and Quantization Errors under Geometric Constraints for
Discrete Distributions"* (`arXiv:2507.07923v2`, compiled source `Pbt.tex`, submitted 2025-09-16).

## Formalization Notes

All entries below refer exclusively to the compiled LaTeX source
`Pbt.tex` (`arXiv:2507.07923v2`, submitted 2025-09-16, text prior
to `\end{document}`). Each mathematical discrepancy is backed by a formal Lean 4 counterexample or
disproof verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`Papers.arxiv_2507_07923`.

---

### 1. Section 3.2 (`arXiv:2507.07923v2`, `Pbt.tex`, lines 555 and 579): Optimal-set counts for the 7-point uniform distribution on the triangle (`n = 5, 6`)

- **Source statement**:
  - Proposition at `Pbt.tex:555` (`n = 5`) states that there are `7` different constrained optimal
    5-point sets (with `Q_5 = 29/14`), after assuming without loss of generality that `3` points
    lie on `R₁` and `2` points lie on `R₂`.
  - Proposition at `Pbt.tex:579` (`n = 6`) states that there are `6` different constrained optimal
    6-point sets (with `Q_6 = 115/56`).
- **Note**:
  - For `n = 5`, each of the `7` optimal `(3, 2)` configurations on `(R₁, R₂)` has a distinct
    reflection across the vertical symmetry axis `x = 0` with `(2, 3)` points on `(R₁, R₂)`,
    yielding **`14`** distinct constrained optimal 5-point sets rather than `7`. (The quantization
    error `Q_5 = 29/14` and the exhibited optimal set are exact.)
  - For `n = 6`, in addition to the `6` optimal configurations placing `3` points on `R₁` and `3`
    points on `R₂` with `{0}` assigned to `R₁` (or its mirror subsets), the support point `0` may
    be grouped with either side symmetrically across the `(3, 3)` and `(4, 2)`/`(2, 4)` partitions
    achieving `Q_6 = 115/56`, yielding **`10`** distinct constrained optimal 6-point sets rather
    than `6`. (The quantization error `Q_6 = 115/56` and the exhibited optimal set are exact.)
- **Formal verification**:
  - `Papers.arxiv_2507_07923.uniformTri_card_five` proves
    `{β | IsConstrainedOptimalSet uniformMeasure triSet3 5 β}.ncard = 14 ∧ {β | IsConstrainedOptimalSet uniformMeasure triSet3 5 β}.ncard ≠ 7`.
  - `Papers.arxiv_2507_07923.uniformTri_card_six` proves
    `{β | IsConstrainedOptimalSet uniformMeasure triSet3 6 β}.ncard = 10 ∧ {β | IsConstrainedOptimalSet uniformMeasure triSet3 6 β}.ncard ≠ 6`.

---

### 2. Section 4.2 (`arXiv:2507.07923v2`, `Pbt.tex`, lines 636–658, Proposition 4.2.1(2)–(7)): Nonuniform 7-point distribution on the triangle

- **Source statement**: For the nonuniform 7-point distribution with weights
  `f(j) = 2^{-(4+j)}` (`j ∈ {-3, …, 2}`), `f(3) = 2^{-6}`, Proposition 4.2.1 states:
  - `(2)` `γ₂ = {(-45/16, 3√3/16), (21/8, 3√3/8)}`, `Q₂ = 259/1024`;
  - `(3)` `γ₃ = {(-23/8, √3/8), (-19/8, 5√3/8), (11/4, √3/4)}`, `Q₃ = 361/1536`;
  - `(4)` `γ₄ = {(-3, 0), (-21/8, 3√3/8), (19/8, 5√3/8), (23/8, √3/8)}`, `Q₄ = 117/512`;
  - `(5)` `8` optimal 5-point sets, including `γ₅`, with `Q₅ = 29/128`;
  - `(6)` `6` optimal 6-point sets, including `γ₆`, with `Q₆ = 115/512`;
  - `(7)` `2` optimal 7-point sets with `Q₇ = 57/256`.
- **Note**: Part `(1)` (`γ₁ = {(-705/256, 63√3/256)}`, `Q₁ = 41343/16384`) and the two
  optimal 7-point sets in `(7)` are exact, whereas the quantization errors in `(2)`–`(7)`, the
  exhibited optimal sets in `(2)`–`(6)`, and the counts in `(5)`–`(6)` do not match the stated
  nonuniform weights (the reported values `259/1024`, …, `57/256` appear to scale the uniform
  errors from §3.2 by `7/64` and retain uniform-weight midpoint averages). Exact optimization for
  `nonuniformMeasure` on `triSet3` yields:
  - `(2)` unique `γ₂ = {(-20/7, √3/7), (79/32, 17√3/32)}` with `Q₂ = 17785/14336`;
  - `(3)` unique `γ₃ = {(-3, 0), (-8/3, √3/3), (79/32, 17√3/32)}` with `Q₃ = 7037/6144`;
  - `(4)` unique `γ₄ = {(-3, 0), (-11/4, √3/4), (-29/12, 7√3/12), (43/16, 5√3/16)}` with `Q₄ = 3413/3072`;
  - `(5)` unique (`1`, not `8`) `γ₅ = {(-3, 0), (-11/4, √3/4), (-5/2, √3/2), (7/3, 2√3/3), (23/8, √3/8)}` with `Q₅ = 1685/1536`;
  - `(6)` exactly `2` (not `6`) optimal sets, differing only in placing `{0}` on `R₁` vs `R₂`, with `Q₆ = 559/512`;
  - `(7)` the same `2` optimal 7-point sets, with `Q₇ = 279/256`.
- **Formal verification**:
  - `Papers.arxiv_2507_07923.nonuniformTri_error_two` through `nonuniformTri_error_seven`,
    `nonuniformTri_opt_two` through `nonuniformTri_opt_seven`,
    `nonuniformTri_card_five` (`{β | IsConstrainedOptimalSet nonuniformMeasure triSet3 5 β}.ncard = 1 ∧ ... ≠ 8`),
    `nonuniformTri_card_six` (`{β | IsConstrainedOptimalSet nonuniformMeasure triSet3 6 β}.ncard = 2 ∧ ... ≠ 6`),
    and the explicit disproof bundle
    `Papers.arxiv_2507_07923.nonuniformTri_errata_counterexamples`.

---

### 3. Section 5.1 (`arXiv:2507.07923v2`, `Pbt.tex`, line 692): Typographical slip in semicircle equation

- **Source statement**: Line 691 introduces the upper semicircular arc of `(x - 1/2)^2 + y^2 = 1/4`,
  and line 694 parameterizes it as `((1 + cos θ)/2, (sin θ)/2)` for `0 ≤ θ ≤ π`, but the display
  equation on line 692 prints `(x - 1/2)^2 + y^2 = 1/2` in place of `1/4`.
- **Resolution & Formal verification**: Formalized using the intended circle `(x - 1/2)^2 + y^2 = 1/4`
  (`semicircleSet (1/2) (1/2)`), matching lines 691, 694, and every subsequent calculation in §5.1.
  `Papers.arxiv_2507_07923.harmSemicircle_paper_eq_typo` explicitly verifies that the
  parameterized endpoint `(1, 0) = ((1 + cos 0)/2, (sin 0)/2)` lies in `harmSemicircle` while
  `(1 - 1/2)^2 + 0^2 ≠ 1/2`.

---

### 4. Section 5.2 (`arXiv:2507.07923v2`, `Pbt.tex`, lines 769–773, Proposition `\label{propim}`): Missing side-alignment condition in the `↔` characterization

- **Source statement**: Proposition `\label{propim}` states that a set `γₙ ⊆ R₁⁽¹⁾ ∪ R₂⁽²⁾`
  with `k` elements on `R₁⁽¹⁾` and `m` elements on `R₂⁽²⁾` (printed `R₁⁽²⁾` on line 770) is a
  constrained optimal `n`-point set for `μ` *if and only if*
  `U₁⁻¹(γₙ ∩ R₁⁽¹⁾) ∪ U₂⁻¹(γₙ ∩ R₂⁽²⁾)` is an unconstrained optimal `n`-mean set for `μ`.
- **Note**: The forward direction (`⇒`) holds, but the reverse direction (`⇐`) fails
  without constraining which elements of the unconstrained optimal `n`-mean set are lifted to
  `R₁⁽¹⁾` versus `R₂⁽²⁾`, because lifting a point `x` to `R₁⁽¹⁾` incurs perpendicular-squared cost
  `(3/4) W (1 - x)²` whereas lifting `x` to `R₂⁽²⁾` incurs `(3/4) W x²`. In particular:
  - for `n = 1`, `γ₁ = {U₂(log 2)} ⊆ R₁⁽¹⁾ ∪ R₂⁽²⁾` pulls back to `{log 2}` (unconstrained
    optimal), but is not constrained optimal (the unique constrained optimum is `{U₁(log 2)}`);
  - for `n = 2`, `γ₂ = {U₁(1), U₁(2 log 2 - 1)} ⊆ R₁⁽¹⁾ ∪ R₂⁽²⁾` pulls back to `{1, 2 log 2 - 1}`
    (unconstrained optimal), but is not constrained optimal (the unique constrained optimum is
    `{U₁(1), U₂(2 log 2 - 1)}`).
- **Repair & Formal verification**:
  - `Papers.arxiv_2507_07923.HarmTriSideAligned` captures the exact side-alignment condition
    (`n = 1` on `R₁⁽¹⁾`; for `n ≥ 2`, `1` on `R₁⁽¹⁾`, elements `< 1/2` on `R₂⁽²⁾`, and for `n ≥ 3`,
    `1/2` allowed on either side).
  - `Papers.arxiv_2507_07923.harmPropim_iff` establishes the exact repaired `↔` equivalence.
  - `Papers.arxiv_2507_07923.harmPropim_paper_counterexample` provides a formal counterexample to the unconditional
    reverse implication at `n = 1` and `n = 2`.

---

### 5. Section 5.2 (`arXiv:2507.07923v2`, `Pbt.tex`, lines 1044–1055, Theorem `\label{theo1}`): Two slips in the closed-form constrained error formula (and extension to all `n ≥ 1`)

- **Source statement**: Theorem `\label{theo1}` gives for `1 ≤ n ≤ 5`:
  `Qₙ⁽ᶜ⁾(μ) = Er[n, ∞) + (3/4) ∑_{j=2}^{n-1} 2⁻ʲ (1/j)² + (3/4) ∑_{j=n}^∞ 2⁻ʲ (Av[n, ∞))²`,
  and for `6 ≤ n ≤ 2000`:
  `Qₙ⁽ᶜ⁾(μ) = Er[n+1, ∞) + Er[n-1, n] + (3/4) ∑_{j=2}^{n-2} 2⁻ʲ (1/j)² + (3/4) 2^{-(n-1)} (Av[n-1, n])² + (3/4) ∑_{j=n}^∞ 2⁻ʲ (Av[n, ∞))²`.
- **Discrepancies**:
  1. At `n = 1`, the single optimal point lies on `R₁` (`U₁(Av[1, ∞))`), so the perpendicular
     offset uses `(1 - Av[1, ∞))² = (1 - log 2)²` (consistent with Proposition `\label{propD1}`),
     whereas substituting `n = 1` into the `1 ≤ n ≤ 5` branch of Theorem `\label{theo1}` yields
     `(Av[1, ∞))² = (log 2)²`.
  2. For `n ≥ 6`, the cluster `[n - 1, n]` has total weight `2^{-(n-1)} + 2^{-n}` (the `2^{-n}`
     term is omitted in the paper formula) and the remaining tail is `[n + 1, ∞)` with offset
     `(3/4) W[n + 1, ∞) (Av[n + 1, ∞))²` (the paper prints `∑_{j=n}^∞ 2⁻ʲ (Av[n, ∞))²`). At
     `n = 6`, these two slips do not cancel: `W[6, ∞) Av[6, ∞)² < 2⁻⁶ Av[5, 6]² + W[7, ∞) Av[7, ∞)²`.
- **Repair, Extension & Formal verification**:
  - `Papers.arxiv_2507_07923.harmTri_theo1` proves the amended formula `harmTriErr n` and the
    exact unconstrained/constrained optimal sets for **all** `n ≥ 1` (also resolving the
    `n ≥ 2001` Open Problem at `Pbt.tex:1105–1107`).
  - `Papers.arxiv_2507_07923.harmTri_theo1_paper_counterexample` provides a formal counterexample to both literal
    formulas at `n = 1` and `n = 6`.

## Source & Attribution

- **Title**: *Optimal Sets and Quantization Errors under Geometric Constraints for Discrete Distributions*
- **Author(s)**: Prabhat Tamrakar, Bismark Bimpong, S. K. Katiyar, Sayandip Pandit, Mrinal Kanti Roychowdhury
- **Copyright**: Copyright © 2025 Prabhat Tamrakar, Bismark Bimpong, S. K. Katiyar, Sayandip Pandit, Mrinal Kanti Roychowdhury (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.07923 (`arXiv:2507.07923v2`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Carriers**: Stated directly on canonical Mathlib/TauCeti/PaperLib carriers
  (`EuclideanSpace ℝ (Fin 2)`, `MeasureTheory.Measure`, `Metric.voronoiCell`,
  `Metric.openVoronoiCell`, `VariationalAnalysis.canonicalVoronoiCell`, and
  `TauCeti.wassersteinQuantizationError`, with explicit 2D and 1D bridges
  `constrainedQuantizationError_univ_eq_wassersteinQuantizationError` and
  `unconstrainedQuantizationError_eq_wassersteinQuantizationError`).
- **Coverage & Repairs**: Formalizes every compiled definition, lemma, proposition, theorem, and
  remark in Sections 1–6 of `Pbt.tex` (up to `\end{document}`), resolves the Open Problem in §5.2
  for all `n ≥ 1` (extending Theorem `\label{theo1}` beyond `n ≤ 2000`), and repairs the verified
  arithmetic/statement discrepancies documented with compiling Lean counterexamples in
  `## Formalization Notes`.
- **arXiv Version Note**: Formalized from `arXiv:2507.07923v2` (submission dated 2025-09-16;
  compiled source `Pbt.tex`).

## Modules

| Module | Paper section(s) | Main contents |
|:--- |:--- |:--- |
| `Basic.lean` | §§1–2 | Constrained distortion & quantization errors, canonical `Metric.voronoiCell`/`Metric.openVoronoiCell` and `VariationalAnalysis.canonicalVoronoiCell`, canonical vectors, constrained quantization dimension/`ℝ≥0∞` coefficients, semicircle & triangle constraints, bridge to `TauCeti.wassersteinQuantizationError` |
| `RealQuantization.lean` | §§5.2, 6 | Unified 1D unconstrained distortion, quantization error, and `IsUnconstrainedOptimalSet` using canonical `Metric.openVoronoiCell`, plus bridge to `TauCeti.wassersteinQuantizationError` on `ℝ` |
| `FiniteTriangle.lean` | §§3.2, 4.2 | Partition-error geometry and midpoint/centroid optimality on the two-sided triangle constraint for 7-point distributions |
| `FiniteTriangleOpt.lean` | §§3.2, 4.2 | Exact dynamic-programming characterization of constrained optimal `n`-point sets and optimal-set counts on `triSet3` |
| `FiniteDistributions.lean` | §3 | 7-point uniform distribution on the semicircular arc (§3.1) and equilateral triangle (§3.2), including repaired `IsConstrainedOptimalSet` counts `uniformTri_card_five` (`14`) and `uniformTri_card_six` (`10`) |
| `FiniteNonuniform.lean` | §4 | 7-point nonuniform distribution on the semicircular arc (§4.1) and equilateral triangle (§4.2), including repaired sets/errors/counts and disproofs (`nonuniformTri_errata_counterexamples`) |
| `HarmonicInfinite.lean` | §§5.1–5.2 | Dyadic harmonic measure `∑ 2⁻ⁿ δ_{1/n}`: complete semicircle classification (§5.1) and triangle setup, cluster/tail averages and errors |
| `HarmonicInfiniteTail.lean` | §5.2 | Orthogonal distortion decomposition, `n = 1` optimal set & error, Remark `\label{rem11}`, and tail/cluster lower bounds |
| `HarmonicInfiniteCluster.lean` | §5.2 | Cluster/tail square-distance identities on `R₁`/`R₂` and unconstrained-error lower bounds |
| `HarmonicInfiniteOpt.lean` | §5.2 | Complete unconstrained optimal `n`-mean classification (`canonRealSet`, `canonRealErr`) for **all** `n ≥ 1` |
| `HarmonicInfiniteMain.lean` | §5.2 | Complete constrained optimal `n`-point classification (`harmTriSet1`, `harmTriSet2`, `harmTriErr`) for **all** `n ≥ 2` |
| `HarmonicInfiniteResults.lean` | §5.2 | User-facing §5.2 results: Note `\label{note11}`, amended Proposition `\label{propim}` & `\label{eqim}`, Propositions `\label{propD2}`/`\label{propD3}`, Lemmas `\label{lemma22}`/`\label{lemmaIm}`, Remark `\label{rem45}`, repaired universal Theorem `\label{theo1}` (resolving `n ≥ 2001`), and counterexamples |
| `GeometricInfinite.lean` | §6 | Geometric distribution `∑ 2⁻ⁿ δ_n` on affine line `y = m x + c`: projection bijection, distortion splitting, genuine `∑'` tail defs, and `n = 1` optimal sets |
| `GeometricInfiniteOpt.lean` | §6 | Exact constrained optimal sets and quantization errors (`\label{Theo2}`(2)–(4)), constrained quantization dimension `0`, and unconstrained limit |
