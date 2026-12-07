# On the Redundancy of Function-Correcting Codes over Finite Fields (`arXiv:2504.14410v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled text of `ISTC.tex` (`arXiv:2504.14410v4`).

### 1. Domain Constraints for the Binary Upper Bound (Theorem 1)

- **Source location**: Section 3-A, Theorem 1 (`\label{theo:bound_binary}`, lines 263–268; proof lines 282–317) of `ISTC.tex` (`arXiv:2504.14410v4`).
- **Note**: Theorem 1 states that for any function $f : \mathbb{F}_2^k \to \mathrm{Im}(f)$ with $\lvert\mathrm{Im}(f)\rvert \ge 2$ and $k \ge 2$,
  $$2t \le r_f(k, t) < \frac{t \log_2(2k)}{1 - \frac{t}{k} \log_2 \mathrm{e}},$$
  without imposing $t \ge 1$ or $\frac{t}{k} \log_2 \mathrm{e} < 1$. In the proof (lines 303–316), dividing $r(1 - \frac{t \log_2 \mathrm{e}}{k}) \le t \log_2(k) + \frac{t \log_2 \mathrm{e}}{k}$ by $1 - \frac{t \log_2 \mathrm{e}}{k}$ requires $1 - \frac{t}{k} \log_2 \mathrm{e} > 0$, whereas line 316 checks only $\frac{\log_2 \mathrm{e}}{k} < 1$ (the $t = 1$ case).
  - When $t = 0$ (e.g., $k = 2, t = 0$, $f(u_0, u_1) = u_0$), $r_f(2, 0) = 0$ while the right-hand side evaluates to $0$, so the strict inequality $0 < 0$ does not hold.
  - Even for positive $t \ge 1$, whenever $\frac{t}{k} \log_2 \mathrm{e} > 1$ (e.g., $k = 2, t = 2$, $f(u_0, u_1) = u_0$), the denominator $1 - \frac{t}{k}\log_2 \mathrm{e} = 1 - \log_2 \mathrm{e} < 0$ while the numerator $t \log_2(2k) = 4 > 0$, making the right-hand side strictly negative whereas $r_f(2, 2) = 4 > 0$.
  - Note also that the intermediate BCH inequality $r \le \lfloor t \log_2(n + 1) \rfloor$ in line 284 does not hold at $k = 2, t = 1$ (where any binary code of size $4$ and minimum distance $3$ has length $n \ge 5$ and redundancy $r \ge 3 > 2 = \lfloor \log_2 6 \rfloor$); however, shortening a primitive narrow-sense binary BCH code of length $2^m - 1$ (choosing the smallest $m$ with $2^m - 1 - mt \ge k$) yields $r \le mt$ and directly establishes the exact target upper bound whenever $k \ge 2$, $t \ge 1$, and $\frac{t}{k} \log_2 \mathrm{e} < 1$.
- **Formalized counterexamples and amended theorem**:
  - `Papers.arxiv_2504_14410.errata_theorem1_counterexample_k2_t2` (in `Papers/arxiv_2504_14410/MainBounds.lean`): constructs $f : \mathbb{F}_2^2 \to \mathbb{F}_2$ via $f(u) = u_0$ ($\lvert\mathrm{Im}(f)\rvert = 2 \ge 2$, $k = 2 \ge 2$, $t = 2 \ge 1$), proves $r_f(2, 2) = 4$, and refutes the unguarded upper bound.
  - `Papers.arxiv_2504_14410.errata_theorem1_counterexample_k2_t0` (in `Papers/arxiv_2504_14410/MainBounds.lean`): proves $r_f(2, 0) = 0$ and refutes strict inequality at $t = 0$.
  - `Papers.arxiv_2504_14410.theorem1_binary_redundancy_bounds` (in `Papers/arxiv_2504_14410/MainBounds.lean`): proves the repaired two-sided bound under $2 \le k$, $1 \le t$, $\frac{t}{k} \log_2 \mathrm{e} < 1$, and $2 \le \lvert\mathrm{Im}(f)\rvert$.

### 2. Domain Constraints in Section 3-C and Conjecture 1

- **Source location**: Section 3-C, displayed comparison inequality (line 419) and Conjecture 1 (lines 426–434) of `ISTC.tex` (`arXiv:2504.14410v4`).
- **Note**: Line 419 states that for all $k \ge 2$,
  $$2t \le t \log_2(2k) < \frac{t \log_2(2k)}{1 - \frac{t}{k} \log_2 \mathrm{e}},$$
  and Conjecture 1 states the same upper bound for $q < k + 2t$ and for all finite fields $\mathbb{F}_q$ without assuming $k \ge 2$, $t \ge 1$, and $\frac{t}{k} \log_2 \mathrm{e} < 1$. At $k = 2, t = 2$, the right-hand side is strictly negative over every finite field $\mathbb{F}_q$ (including $q = 3 < 6 = k + 2t$ as well as $q = 7 \ge 6$), while $r_f(2, 2) \ge 4$.
- **Formalized counterexamples and amended statements**:
  - `Papers.arxiv_2504_14410.errata_conjecture1_counterexample_k2_t2_q3`, `Papers.arxiv_2504_14410.errata_conjecture1_counterexample_k2_t2_q7`, and `Papers.arxiv_2504_14410.errata_not_unconstrained_conjecture` (in `Papers/arxiv_2504_14410/MainBounds.lean`): refute the unguarded conjecture over $\mathbb{F}_3$ and $\mathbb{F}_7$ at $k = 2, t = 2$.
  - `Papers.arxiv_2504_14410.section3_log_ineq` and `Papers.arxiv_2504_14410.conjecture1_all_fields_of_moderate_fields` (in `Papers/arxiv_2504_14410/MainBounds.lean`, using `TauCeti.ModerateFieldFCCConjecture` from `PaperLib/InformationTheory/Coding/FunctionCorrecting.lean`): prove the comparison inequality and the moderate-to-all-fields implication under $2 \le k$, $1 \le t$, and $\frac{t}{k} \log_2 \mathrm{e} < 1$.

## Source & Attribution

- **Title**: *On the Redundancy of Function-Correcting Codes over Finite Fields*
- **Author(s)**: Hoang Ly, Emina Soljanin
- **Copyright**: Copyright © 2025 Hoang Ly, Emina Soljanin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.14410 (`arXiv:2504.14410v4`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled definitions, remarks, examples, propositions, theorems, and conditional conjecture reductions in `ISTC.tex` (`arXiv:2504.14410v4`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external axioms:

1. **System Model and Definitions (Section 2)**:
   - Systematic encoders $c : \mathbb{F}_q^k \to \mathbb{F}_q^{k+r}$, $(f, t)$-function-correcting codes (`IsFCC`), optimal FCC redundancy $r_f(k, t)$ (`optimalRedundancy`), and unambiguous channel decoding under at most $t$ symbol errors (`eq_of_add_error_of_hammingNorm_le`, `exists_decoder_of_isFCC`).
   - Comparisons with systematic and linear systematic error-correcting codes and constant functions (`remark1_le_ecc`, `remark1_le_linear_ecc`, `remark1_bijective_eq_ecc`, `remark1_constant_eq_zero`).
   - Binary multi-input $\mathsf{OR}$ construction achieving $r_f(k, t) = 2t$ for $k \ge 1$ (`example1_or_optimalRedundancy`), strict Hamming-bound separation $2t < r_f(k, t)$ for bijective binary functions when $k \ge 2$ and $t \ge 1$ (`example1_bijective_binary_gt`, `example1_linear_ecc_binary_gt`), and the general binary lower bound $2t \le r_f(k, t)$ (`proposition1_binary_lower_bound`).

2. **Main Redundancy Bounds and Conjecture Reduction (Section 3)**:
   - **Theorem 1** (`theorem1_binary_redundancy_bounds`): For any nonconstant $f : \mathbb{F}_2^k \to Y$, $2t \le r_f(k, t)$ holds unconditionally, and when $k \ge 2$, $t \ge 1$, and $\frac{t}{k} \log_2 \mathrm{e} < 1$, shortening a primitive narrow-sense binary BCH code yields
     $$2t \le r_f(k, t) < \frac{t \log_2(2k)}{1 - \frac{t}{k} \log_2 \mathrm{e}}.$$
   - **Theorem 2** (`theorem2_finite_field_bounds`): Over any finite field $\mathbb{F}_q$ and any nonconstant $f : \mathbb{F}_q^k \to Y$, $r_f(k, t) \ge 2t$, with equality $r_f(k, t) = 2t$ whenever $q \ge k + 2t$ via systematic Reed–Solomon MDS encoding.
   - **Section 3.3 & Conjecture 1** (`section3_log_ineq`, `conjecture1_all_fields_of_moderate_fields`): The moderate-field conjecture (`TauCeti.ModerateFieldFCCConjecture`, assumed as an explicit `Prop` hypothesis for $q < k + 2t$ under $k \ge 2$, $t \ge 1$, $\frac{t}{k} \log_2 \mathrm{e} < 1$) implies the upper bound across all finite fields $\mathbb{F}_q$.

See `## Formalization Notes` for statement-scope clarifications and explicit counterexamples on finite fields when the domain hypotheses $t \ge 1$ and $\frac{t}{k} \log_2 \mathrm{e} < 1$ are omitted.

## Module Map

| Source Section (`ISTC.tex`, `arXiv:2504.14410v4`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (System Model, Defs 1–2, Remark 1, Example 1, Proposition 1) | `Papers/arxiv_2504_14410/SystemModel.lean` | `IsFCC`, `optimalRedundancy`, `exists_decoder_of_isFCC`, `remark1_*`, `multiOr`, `example1_or_optimalRedundancy`, `example1_bijective_binary_gt`, `proposition1_binary_lower_bound` |
| Section 3 (Theorems 1–2, Section 3.3 Inequality, Conjecture 1, Counterexamples) | `Papers/arxiv_2504_14410/MainBounds.lean` | `theorem1_binary_redundancy_bounds`, `theorem2_finite_field_bounds`, `section3_log_ineq`, `conjecture1_all_fields_of_moderate_fields`, `errata_*` |
| Paper Umbrella | `Papers/arxiv_2504_14410.lean` | Re-exports `SystemModel` and `MainBounds` |
