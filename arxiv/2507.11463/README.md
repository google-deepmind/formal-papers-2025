# The Marcinkiewicz-Zygmund Property for Riemann Differences with Geometric Nodes (`arXiv:2507.11463v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hajrudin Fejzić, *"The Marcinkiewicz-Zygmund Property for Riemann Differences with Geometric Nodes"* (`arXiv:2507.11463v2`, updated `2025-10-03`), compiled from `Th11.tex`.

All compiled definitions, intermediate lemmas, theorems, corollaries, Remark 12, and computational examples in Sections 1–5 of `Th11.tex` are formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with five minor statement discrepancies repaired sharply and accompanied by literal counterexamples (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *The Marcinkiewicz-Zygmund Property for Riemann Differences with Geometric Nodes*
- **Author(s)**: Hajrudin Fejzić
- **Copyright**: Copyright © 2025 Hajrudin Fejzić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.11463 (`arXiv:2507.11463v2`, updated `2025-10-03`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Dependencies

- **Axiom footprint**: Every declaration in `Papers.arxiv_2507_11463` depends strictly on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Canonical shared carriers**:
  - `PaperLib.Analysis.OrthogonalPolynomials.OrthogonalDerivative` (`Real.HasPeanoDerivAt` and Peano differentiability bridge lemmas).
  - `PaperLib.Analysis.Real.CauchyFunctional` (`Real.eq_mul_one_of_continuousAt`, `Real.eq_mul_one_of_aemeasurable`, `Real.eq_mul_one_of_bddAbove_nullMeasurableSet_volume_pos` for Section 2's Hamel-basis counterexample).
  - `Mathlib`: `Asymptotics.IsLittleO` on `𝓝[≠] 0`, `Lagrange` nodal weights and polynomial interpolation, `Polynomial` / Vieta / `MvPolynomial` Newton identities, `Real.log` / `Real.pi` bounds, and `ContractingWith.fixedPoint` (used to locate the complex root `2.8 < Re z ≤ 3` of `3^z - 3 * 2^z + 3 = 0` in Example 25).

## Module Overview

| Module | Lines | Summary of Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2507_11463/Defs.lean` | 1,079 | `o(h^n)` API along `𝓝[≠] 0`, Peano & Riemann derivatives, `diffOp`/`realDiffOp`, `IsDifferenceOfOrder`, `HasMZProperty`, `criticalAnnulus`, and geometric / symmetric-geometric operators. |
| `Papers/arxiv_2507_11463/RiemannDiff.lean` | 667 | Eq. (1) Lagrange moments, Peano → Riemann implication, Peano–Riemann MZ equivalence, Examples 1–2, and Lemma 4 rescaling invariance. |
| `Papers/arxiv_2507_11463/Recurrence.lean` | 649 | Theorems 5–7, Corollary 8 recurrence trichotomy (`|q| > 1` and `0 < |q| < 1`), and Theorem 9 dyadic continuity criterion + disproof. |
| `Papers/arxiv_2507_11463/GeometricClassification.lean` | 725 | Lemma 10 factorization + disproof, Theorem 11 + disproof, Remark 12, Corollary 13 symmetric classification, and Examples 14–15. |
| `Papers/arxiv_2507_11463/AlternatingRoots.lean` | 1,126 | Lemma 17, Example 18, Lemma 19 + disproof, Newton-identities uniqueness, Lemma 20 (`alternatingPoly`), and Lemma 21 (`MomentSymmetrySystem`). |
| `Papers/arxiv_2507_11463/MainTheorem.lean` | 977 | Lemma 22 root localization, Theorem 23 (`0 < q ≠ 1`) + disproof, Example 24, and Example 25. |

## Source Correspondence

Numbered items below follow the compiled global counters of `Th11.tex` (`arXiv:2507.11463v2`).

- **Section 1**:
  - Eq. (1): `riemannWeights_sum_eval_poly`, `riemannWeights_sum_pow_lt`, `riemannWeights_sum_pow_eq`, `riemann_isRealDifferenceOfOrder`, `riemann_isDifferenceOfOrder`.
  - Peano → Riemann: `hasRiemannDerivAt_of_hasPeanoDerivAt`, `riemannDeriv_eq_of_hasPeanoDerivAt`, `hasRiemannDerivAt_of_contDiffAt`.
  - Peano–Riemann MZ equivalence: `peanoDifferentiableAt_of_riemannDifferentiableAt_of_hasRealMZProperty`, `riemann_mz_iff`.
- **Section 2**:
  - Example 1: `example_2_1`.
  - Example 2: `example_2_2`.
  - Definition 3: `diffOp`, `realDiffOp`, `IsDifferenceOfOrder`, `IsRealDifferenceOfOrder`, `HasMZProperty`, `HasRealMZProperty`.
  - Lemma 4 (rescaling normalization): `diffOp_rescale_isDifferenceOfOrder_iff`, `diffOp_rescale_hasMZProperty_iff`, `realDiffOp_rescale_isRealDifferenceOfOrder_iff`, `realDiffOp_rescale_hasRealMZProperty_iff`.
- **Section 3**:
  - Theorem 5: `low_growth_decay`.
  - Theorem 6: `high_growth_decay`.
  - Theorem 7: `annulus_counterexample_of_one_lt_abs`.
  - Corollary 8: `recurrence_trichotomy_decay`, `exists_annulus_eigenfn`, `recurrence_trichotomy`.
  - Theorem 9: `dyadic_continuous_hasDerivAt_zero`, `dyadic_continuous_counterexample`, `dyadic_continuous_deriv_zero_iff`, `dyadic_continuous_literal_statement_false`.
- **Section 4**:
  - Lemma 10: `geoDiffOpNoZero_factor`, `geoDiffOp_factor`, `geoDiffOp_factor_of_apply_zero`, `lemma_4_1_literal_false`.
  - Theorem 11: `geoDiffOpNoZero_eval_eigenfn`, `geoDiffOp_eval_eigenfn`, `geoDiffOp_hasMZProperty_iff`, `theorem_4_2_literal_annulus_false`.
  - Remark 12: `geoDiffOpReal_hasRealMZProperty_iff`.
  - Corollary 13: `symmGeoDiffOp_add_neg`, `symmGeoDiffOp_sub_neg`, `symmGeoDiffOp_hasMZProperty_iff`, `symmGeoDiffOpReal_hasRealMZProperty_iff`.
  - Examples 14 & 15: `example_4_4`, `example_4_5`.
- **Section 5**:
  - Lemma 17: `geoDiffOp_isDifferenceOfOrder_iff`, `geoDiffOp_isDifferenceOfOrder_factor_iff`.
  - Example 18: `example_5_2`.
  - Lemma 19: `symmGeoDiffOp_even_roots`, `symmGeoDiffOp_odd_roots`, `symmGeoDiffOp_zero_node_root_iff`, `lemma_5_3_counterexample`, `lemma_5_3_literal_false`.
  - Lemma 20: `alternatingPoly`, `alternatingPoly_def`, `alternatingPoly_eval_node`, `alternatingPoly_natDegree`, `alternatingPoly_zeros`.
  - Lemma 21: `MomentSymmetrySystem`, `momentSymmetrySystem_def`, `momentSymmetrySystem_iff`, `momentSymmetry_exists_strictMono`, `momentSymmetry_complex_unique_multiset`, `momentSymmetry_unique_perm`.
  - Lemma 22: `symmetric_poly_remaining_roots`, `symmetric_poly_remaining_roots_swap`, `symmetric_poly_roots_mem_Icc`.
  - Theorem 23: `theorem_5_7`, `theorem_5_7_counterexample`, `theorem_5_7_literal_false`.
  - Example 24: `example_5_6`.
  - Example 25: `example_5_7`.

## Formalization Notes

Five minor statement discrepancies were identified while formalizing Hajrudin Fejzić, *"The Marcinkiewicz-Zygmund Property for Riemann Differences with Geometric Nodes"* (`arXiv:2507.11463v2`, updated `2025-10-03`, compiled source `Th11.tex`). In each case, the paper's underlying proof and intended theorem remain valid under a sharp missing guard or boundary term; we provide both a formal disproof of the literal compiled statement (under all standing and local hypotheses, using only standard Lean axioms) and a verified sharp repair:

1. **Theorem 9**: omits `|·|` in `A ∉ (1, 2]` — refuted at `A = -3 / 2` in `dyadic_continuous_literal_statement_false`; repaired with `|A| ∉ Set.Ioc (1 : ℝ) 2` in `dyadic_continuous_deriv_zero_iff`.
2. **Lemma 10**: omits the zero-node term `(-p(1)) * f(0)` — refuted in `lemma_4_1_literal_false`; repaired in `geoDiffOp_factor` and `geoDiffOp_factor_of_apply_zero`.
3. **Theorem 11 & Corollary 13**: state the single annulus `|q|^{n-1} < |z| ≤ |q|^n` for all `q ≠ 0, ±1` (empty when `0 < |q| < 1`) — refuted at `q = 1 / 2` in `theorem_4_2_literal_annulus_false`; repaired via the two-branched `criticalAnnulus q n`.
4. **Lemma 19**: includes `j = 0` in `r^+(q^{2j}) = 0` even when the zero-node coefficient `a = -(p^+(1) + p^-(1))` is nonzero — refuted on `{-1, 0, 1, 2, 4}` in `lemma_5_3_literal_false`; repaired with `0 < 2 * j` in `symmGeoDiffOp_even_roots` and characterized at `j = 0` by `symmGeoDiffOp_zero_node_root_iff`.
5. **Theorem 23**: omits `0 < q` — refuted at `q = -2`, `n = 3`, `l = 0`, `t = 2` on `{-1, 1, -2, 4}` in `theorem_5_7_literal_false`; repaired under `0 < q` and `q ≠ 1` in `theorem_5_7`.

---

### 1. Theorem 9 (`arXiv:2507.11463v2`, `Th11.tex`): omitted absolute value in `A ∉ (1, 2]`

- **Literal statement**: Theorem 9 assumes `f : ℝ → ℝ` is continuous at `0` with `f(0) = 0`, fixes `A ∈ ℝ`, assumes `lim_{h → 0} (f(2h) - A f(h)) / h = 0`, and concludes that `f'(0) = 0` exists if and only if `A ∉ (1, 2]`.
- **Discrepancy**: Theorem 9 invokes Corollary 8 with `q = 2` and `n = 1`, where the exclusion condition is `|A| ∉ (1, 2]` rather than `A ∉ (1, 2]`. For negative `A ∈ [-2, -1)`, `A ∉ (1, 2]` holds while `|A| ∈ (1, 2]`. Taking `A = -3 / 2` and `f(2^k) = A^k` (`0` elsewhere), `f` is continuous at `0` with `f(0) = 0` and satisfies `f(2h) - A f(h) = 0` identically, yet `f(2^k) / 2^k = (-3 / 4)^k` does not tend to `0` while `f(-1 / (m + 1)) = 0`, so `f` is not differentiable at `0`.
- **Formal disproof**: `Papers.arxiv_2507_11463.dyadic_continuous_literal_statement_false` (in `Papers/arxiv_2507_11463/Recurrence.lean`), built from `Papers.arxiv_2507_11463.dyadic_continuous_counterexample` at `A = -3 / 2`.
- **Sharp repair**: `Papers.arxiv_2507_11463.dyadic_continuous_hasDerivAt_zero` and `Papers.arxiv_2507_11463.dyadic_continuous_deriv_zero_iff` under `|A| ∉ Set.Ioc (1 : ℝ) 2`.

---

### 2. Lemma 10 (`arXiv:2507.11463v2`, `Th11.tex`): omitted zero-node term `(-p(1)) * f(0)`

- **Literal statement**: Section 4 defines `Df(h) := a f(0) + ∑_{k ≥ 0} a_k f(q^k h)` with `a = -p(1)`. Lemma 10 states that if `p(x) = (x - A) r(x)` and `R` is the operator without a `0`-node term `Rf(h) = ∑_{k ≥ 0} r_k f(q^k h)`, then `Df(h) = Rf(qh) - A Rf(h)`.
- **Discrepancy**: In the proof of Lemma 10, the `a f(0) = (-p(1)) f(0)` boundary term is omitted, so the literal identity holds only when `(-p(1)) * f(0) = 0`. For example, with `q = 2`, `p(x) = x - 2`, `r(x) = 1`, `A = 2`, `f ≡ 1`, and `h = 1`, we have `p(1) = -1` and `Df(1) = 0`, whereas `Rf(2) - 2 Rf(1) = 1 - 2 = -1`. In the proof of Theorem 11, the assumptions `f(h) = o(h^{n-1})` (`n ≥ 1`) and `Df(h) = o(h^n)` force `(-p(1)) * f(0) = 0` (`geoDiffOpNoZero_isLittleO_of_geoDiffOp`), so the downstream argument holds once this term is retained.
- **Formal disproof**: `Papers.arxiv_2507_11463.lemma_4_1_literal_false` (in `Papers/arxiv_2507_11463/GeometricClassification.lean`).
- **Sharp repair**: `Papers.arxiv_2507_11463.geoDiffOpNoZero_factor` (the homogeneous identity for `geoDiffOpNoZero`), `Papers.arxiv_2507_11463.geoDiffOp_factor` (retaining `(-p.eval 1) * f 0`), and `Papers.arxiv_2507_11463.geoDiffOp_factor_of_apply_zero` (under `f 0 = 0`).

---

### 3. Theorem 11 and Corollary 13 (`arXiv:2507.11463v2`, `Th11.tex`): critical annulus orientation when `0 < |q| < 1`

- **Literal statement**: Both Theorem 11 and Corollary 13 assume `q ∈ ℝ \ {0, ±1}` and state that the MZ property of order `n` holds if and only if the characteristic polynomial(s) have no roots in `{z ∈ ℂ : |q|^{n-1} < |z| ≤ |q|^n}`.
- **Discrepancy**: When `|q| > 1`, `{|q|^{n-1} < |z| ≤ |q|^n}` agrees with the critical annulus `𝒜_q` defined in Corollary 8, whereas for `0 < |q| < 1` we have `|q|^n < |q|^{n-1}` (since `n ≥ 1`), so `{|q|^{n-1} < |z| ≤ |q|^n}` is empty while `𝒜_q = {|q|^n ≤ |z| < |q|^{n-1}}`. Thus, for `q = 1 / 2`, `n = 2`, and `p(x) = x - 1 / 3`, `p` trivially has no roots in the empty set `{1 / 2 < |z| ≤ 1 / 4}`, yet `1 / 3 ∈ 𝒜_{1/2} = {1 / 4 ≤ |z| < 1 / 2}` and `D` fails the MZ property.
- **Formal disproof**: `Papers.arxiv_2507_11463.theorem_4_2_literal_annulus_false` (in `Papers/arxiv_2507_11463/GeometricClassification.lean`).
- **Sharp repair**: `Papers.arxiv_2507_11463.geoDiffOp_hasMZProperty_iff`, `Papers.arxiv_2507_11463.geoDiffOpReal_hasRealMZProperty_iff`, `Papers.arxiv_2507_11463.symmGeoDiffOp_hasMZProperty_iff`, and `Papers.arxiv_2507_11463.symmGeoDiffOpReal_hasRealMZProperty_iff` stated using the two-branched `Papers.arxiv_2507_11463.criticalAnnulus q n`.

---

### 4. Lemma 19 (`arXiv:2507.11463v2`, `Th11.tex`): `j = 0` in `r^+(q^{2j}) = 0`

- **Literal statement**: For a symmetric geometric difference `D` of order `n` with `r^+(x) = ∑ (a_k + a_{-k}) x^k` and `r^-(x) = ∑ (a_k - a_{-k}) x^k` monic of degree `< n`, Lemma 19 states that `q^{2j}` is a root of `r^+(x)` for all even `2j < n` (including `j = 0`) and `q^{2j+1}` is a root of `r^-(x)` for all odd `2j + 1 < n`.
- **Discrepancy**: In the proof of Lemma 19, `D(x^{2j})(h) + D(x^{2j})(-h) = 2 h^{2j} r^+(q^{2j})` omits the zero-node contribution `2 a f(0)` when `j = 0` (since `0^0 = 1`). Consequently, `D(1) = 0` gives `a + r^+(1) = 0` where `a = -(p^+(1) + p^-(1))`, so `r^+(1) = 0` holds if and only if `a = 0` (the case where `0` is absent or carries zero weight). When `a ≠ 0`, `r^+(1) = -a ≠ 0`. For instance, the order-`4` difference on `{-1, 0, 1, 2, 4}` (`q = 2`, `p^+(x) = x^2 - 10x + 20`, `p^-(x) = 4`, matching Example 15) satisfies all hypotheses including monicity of `r^+` and `r^-` and `max(deg p^+, deg p^-) = 2 < 4`, yet `r^+(1) = 15 ≠ 0`. Note that in Theorem 23, `1` is used as a root of `r^+` only when `0` is not among the nodes (`a = 0`), while when `0` is present the alternating chain starts at `c_1 = q` (`k ≥ 1`), so the proof of Theorem 23 is unaffected.
- **Formal disproof**: `Papers.arxiv_2507_11463.lemma_5_3_literal_false` (in `Papers/arxiv_2507_11463/AlternatingRoots.lean`), witnessed by `Papers.arxiv_2507_11463.lemma_5_3_counterexample`.
- **Sharp repair**: `Papers.arxiv_2507_11463.symmGeoDiffOp_even_roots` (for `0 < 2 * j` and `2 * j < n`), `Papers.arxiv_2507_11463.symmGeoDiffOp_odd_roots` (`2 * j + 1 < n`), and `Papers.arxiv_2507_11463.symmGeoDiffOp_zero_node_root_iff` (`(symmPlusPoly pPos pNeg).eval 1 = 0 ↔ -(pPos.eval 1 + pNeg.eval 1) = 0`).

---

### 5. Theorem 23 (`arXiv:2507.11463v2`, `Th11.tex`): omitted positivity hypothesis `0 < q`

- **Literal statement**: Theorem 23 considers an order-`n` Riemann difference `D` with `n + 1` nodes from `{-q^l, ..., -1, 0, 1, q, ..., q^t}` (`0 ≤ l < t`, with `l + t + 3 = n + 1` if `0` is a node and `l + t + 2 = n + 1` otherwise) under the standing assumption `q ∈ ℝ \ {0, ±1}`, without explicitly stating `0 < q`.
- **Discrepancy**: In the proof of Theorem 23, the known powers `q^k` (`k < n`) are arranged monotonically from `c_1 = 1` or `q` up to `q^{n-1}` so that Lemma 22 traps all remaining roots in `(c_1, q^{n-1})` outside the critical annulus. When `q < 0`, powers of `q` alternate in sign and need not avoid the critical annulus. Specifically, for `n = 3`, `l = 0`, `t = 2`, `q = -2`, and the four distinct nodes `{-1, 1, -2, 4}` (satisfying `0 < 2`, `q ≠ 0`, `|q| ≠ 1`, `l + t + 2 = 4 = n + 1`), the odd symbol polynomial `r^-(x) = (1 / 90) x^2 - (1 / 18) x - 7 / 45` has a root at `x = 7 ∈ (4, 8] = 𝒜_{-2}`, so the difference fails both the real and complex MZ properties.
- **Formal disproof**: `Papers.arxiv_2507_11463.theorem_5_7_literal_false` (in `Papers/arxiv_2507_11463/MainTheorem.lean`), built from `Papers.arxiv_2507_11463.theorem_5_7_counterexample`.
- **Sharp repair**: `Papers.arxiv_2507_11463.theorem_5_7` explicitly requiring `0 < q` and `q ≠ 1`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2507_11463
lake exe axioms \
  --module Papers.arxiv_2507_11463.Defs \
  --module Papers.arxiv_2507_11463.RiemannDiff \
  --module Papers.arxiv_2507_11463.Recurrence \
  --module Papers.arxiv_2507_11463.GeometricClassification \
  --module Papers.arxiv_2507_11463.AlternatingRoots \
  --module Papers.arxiv_2507_11463.MainTheorem
```
