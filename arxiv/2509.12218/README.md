# Parametric General Fractional Calculus (`arXiv:2509.12218v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vasily E. Tarasov, *Parametric General Fractional Calculus: Nonlocal Operators Acting on Function with Respect to Another Function*.

## Source & Attribution

- **Title**: *Parametric General Fractional Calculus: Nonlocal Operators Acting on Function with Respect to Another Function*
- **Author(s)**: Vasily E. Tarasov
- **Copyright**: Copyright © 2025 Vasily E. Tarasov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.12218 (`arXiv:2509.12218v1`); DOI: https://doi.org/10.1007/s40314-024-02725-3; Computational and Applied Mathematics. 2024. Vol.43. Article number: 183
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, proposition, theorem, special case, and economic identity in Vasily E. Tarasov's *Parametric General Fractional Calculus: Nonlocal Operators Acting on Function with Respect to Another Function* (`arXiv:2509.12218v1`) is formalized in `namespace Papers.arxiv_2509_12218` using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`MeasureTheory.IsPsiScale`, `MeasureTheory.psiRiemannLiouvilleIntegral`, `MeasureTheory.psiCaputoDeriv`, and the finite-interval Sonin–Luchko foundation in `PaperLib.Analysis.FractionalCalculus.SoninLuchko`).

All declarations compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or unproven assumptions.

Three repairable source discrepancies (in Section 2.2 Example 3, Section 3.5 Proposition 7, and the right-sided half of Section 4.2 Theorem 4), along with minor notational conventions in Sections 2.1, 3.2, and 5, are documented in [Formalization Notes](#formalization-notes); for each mathematical discrepancy, both a counterexample to the literal printed expression under all standing hypotheses and the sharp repaired theorem are proved.

## Module Map

- `Papers/arxiv_2509_12218/Defs.lean`: Section 2.1–2.3 and Section 3.1–3.2 — `IsParametricScale`, parametric Luchko spaces (`MemParamLuchkoLeft`, `MemParamLuchkoRight`, `MemParamLuchkoC1Left`, `MemParamLuchkoC1Right`), Luchko kernel pair examples (`temperedSoninM`, `temperedSoninK`, `isLuchkoPair_temperedSonin`, `mittagLefflerSoninM`, `mittagLefflerSoninK`, `isLuchkoPair_mittagLefflerSonin`, `mk_example_3_literal_counterexample`), substitution operators (`substOp`, `substInvOp`, Proposition 1 `paramDeriv_substOp_eq_substOp_deriv`), parametric GFIs and GFDs (Definitions 4–7), and special cases (identity scale, power-law kernels bridged to `MeasureTheory.psiRiemannLiouvilleIntegral` and `MeasureTheory.psiCaputoDeriv`, Hadamard logarithmic scale, and Erdélyi–Kober power scale with `erdelyiKoberLeftIntegral`, `erdelyiKoberLeftDeriv`, `erdelyiKoberLeftIntegral_eq_paramLeftGFI`, and `erdelyiKoberLeftDeriv_eq_paramLeftGFDRL`).
- `Papers/arxiv_2509_12218/Operators.lean`: Section 3.2 (Example B order-$1^-$ limits) and Section 3.3–3.5 — order limits (`tendsto_paramLeftGFDRL_powerKernel_nhdsLT_one`, `tendsto_paramRightGFDRL_powerKernel_nhdsLT_one`), Proposition 2 (`leftGFI_eq_substOp_leftGFI_zero`, `rightGFI_eq_substOp_leftGFI_zero`), Proposition 3 (`paramLeftGFI_eq_substOp_leftGFI`, `paramRightGFI_eq_substOp_rightGFI`), Proposition 4 (`paramLeftGFI_paramLeftGFI`, `paramRightGFI_paramRightGFI`), Propositions 5–6 (`paramLeftGFDRL_eq_substOp_leftGFDRL`, `paramRightGFDRL_eq_substOp_rightGFDRL`, `paramLeftGFDCaputo_eq_substOp_leftGFDCaputo`, `paramRightGFDCaputo_eq_substOp_rightGFDCaputo`), repaired Proposition 7 (`paramLeftGFDRL_eq_paramLeftGFDCaputo_add`, `paramRightGFDRL_eq_paramRightGFDCaputo_add`), and counterexamples (`rl_caputo_left_literal_counterexample`, `rl_caputo_right_literal_counterexample`).
- `Papers/arxiv_2509_12218/FundamentalTheorems.lean`: Section 4 — Theorem 1 (`first_fundamental_theorem_rl_left`, `first_fundamental_theorem_rl_right`), Theorem 2 (`first_fundamental_theorem_caputo_left`, `first_fundamental_theorem_caputo_right`), Theorem 3 (`second_fundamental_theorem_rl_left`, `second_fundamental_theorem_rl_right`), Theorem 4 (`second_fundamental_theorem_caputo_left`, repaired `second_fundamental_theorem_caputo_right`, counterexample `second_ft_caputo_right_literal_counterexample`), and a joint non-vacuity witness (`parametric_gfc_joint_witness`).
- `Papers/arxiv_2509_12218/Economic.lean`: Section 5 — Definition 8 (`standardMarginalValue`, `standardMarginalValue_comp`), Definition 9 (`fractionalMarginalValue`, general-order reductions `fractionalMarginalValue_id`, `fractionalMarginalValue_id_of_mem_Ioo`, `fractionalMarginalValue_id_natCast`, general-order power rules `fractionalMarginalValue_power_rule`, `fractionalMarginalValue_power_rule_of_ne_ceil`, `fractionalMarginalValue_self`, `normalizedFractionalMarginalValue`, `normalizedFractionalMarginalValue_self`), general fractional marginal values (`gfMarginalValue`, `normalizedGFMarginalValue`, `gfMarginalValue_powerKernel`, `normalizedGFMarginalValue_powerKernel`), and general fractional elasticity (`gfElasticity`, `isPsiScale_log_comp`).
- `PaperLib/Analysis/FractionalCalculus/SoninLuchko.lean`: reusable finite-interval Sonin–Luchko general fractional calculus (Luchko kernel sets, Laplace convolution, finite-interval GFIs/GFDs, semigroup law, RL–Caputo relation, and First and Second Fundamental Theorems).

## Formalization Notes

This section records mathematical discrepancies and minor conventions noted in `arXiv:2509.12218v1` (Vasily E. Tarasov, *Parametric General Fractional Calculus: Nonlocal Operators Acting on Function with Respect to Another Function*), together with formal counterexamples and sharp repairs proved under standard Lean axioms.

### 1. Proposition 7 (Section 3.5): Boundary evaluation $f(g(a)), f(g(b))$ vs. $f(a), f(b)$

- **Printed statement**: Proposition 7 states for $x \in (a, b)$ that
  $$(D^{(K)}_{a+,g} f)(x) = (D^{(K),*}_{a+,g} f)(x) + K(g(x) - g(a))\,f(g(a)),$$
  $$(D^{(K)}_{b-,g} f)(x) = (D^{(K),*}_{b-,g} f)(x) + K(g(b) - g(x))\,f(g(b)).$$
- **Source of discrepancy**: In the proof of Proposition 7, the constant factor $(Q_g^{-1} f)(g(a)) = f(g^{-1}(g(a))) = f(a)$ is inadvertently rewritten as $f(g(a))$ after applying $Q_g$ (and analogously $(Q_g^{-1} f)(g(b)) = f(b)$ is rewritten as $f(g(b))$).
- **Counterexamples**: Taking the Luchko kernel pair $M = K = h_{1/2}$, the positive increasing $C^1$ scale $g(x) = x + 1$ on $[0, 1]$, $f(x) = x$, and $x = 1/2 \in (0, 1)$ satisfies all standing hypotheses while violating both printed equations by the nonzero term $K(1/2) = (1/2)^{-1/2}/\Gamma(1/2) > 0$. Formalized in:
  - `Papers.arxiv_2509_12218.rl_caputo_left_literal_counterexample` (`Papers/arxiv_2509_12218/Operators.lean`)
  - `Papers.arxiv_2509_12218.rl_caputo_right_literal_counterexample` (`Papers/arxiv_2509_12218/Operators.lean`)
- **Sharp repair**: Replacing $f(g(a))$ with $f(a)$ and $f(g(b))$ with $f(b)$ yields the true identities proved in:
  - `Papers.arxiv_2509_12218.paramLeftGFDRL_eq_paramLeftGFDCaputo_add`
  - `Papers.arxiv_2509_12218.paramRightGFDRL_eq_paramRightGFDCaputo_add`

### 2. Theorem 4 (Section 4.2): Sign of the right-sided Caputo Second Fundamental Theorem

- **Printed statement**: The right-sided equality of Theorem 4 states for $f \in C^1_{-1,g}[a, b)$ that
  $$(I^{(M)}_{b-,g} D^{(K),*}_{b-,g} f)(x) = f(b) - f(x).$$
- **Source of discrepancy**: By Definition 7 (Section 3.1), the right-sided parametric Caputo derivative carries a leading minus sign:
  $$(D^{(K),*}_{b-,g} f)(x) = -\int_x^b K(g(u) - g(x)) f'(u)\,du.$$
  Applying $I^{(M)}_{b-,g}$ and the Sonin condition $(M * K)(t) = 1$ gives
  $$(I^{(M)}_{b-,g} D^{(K),*}_{b-,g} f)(x) = -\int_x^b f'(u)\,du = -(f(b) - f(x)) = f(x) - f(b),$$
  which is also forced by combining Theorem 3 (Section 4.2) with the repaired right-sided Proposition 7 since $(I^{(M)}_{b-,g} K(g(b) - g(\cdot)))(x) = (M * K)(g(b) - g(x)) = 1$.
- **Counterexample**: Taking $M = K = h_{1/2}$, $g(x) = x + 1$, $f(x) = x$ on $[0, 1]$, and $x = 1/2 \in (0, 1)$ satisfies all standing hypotheses while giving $(I^{(M)}_{1-,g} D^{(K),*}_{1-,g} f)(1/2) = -1/2 \ne 1/2 = f(1) - f(1/2)$. Formalized in:
  - `Papers.arxiv_2509_12218.second_ft_caputo_right_literal_counterexample` (`Papers/arxiv_2509_12218/FundamentalTheorems.lean`)
- **Sharp repair**: The corrected right-sided identity $(I^{(M)}_{b-,g} D^{(K),*}_{b-,g} f)(x) = f(x) - f(b)$ is proved in:
  - `Papers.arxiv_2509_12218.second_fundamental_theorem_caputo_right`

### 3. Section 2.2 (Examples 2–3) and Section 3.2 (Example D): Printed kernel typos

- **Printed statements**:
  - In Example 2 of Section 2.2, $M(x) = h_{\alpha,\lambda}(\lambda x)$ prints $e^{-\lambda t}$ in place of $e^{-\lambda x}$.
  - In Example 3 of Section 2.2, for $0 < \alpha \le \beta < 1$ and $\lambda > 0$, the partner kernel prints
    $$K_{\mathrm{printed}}(x) = \frac{\lambda(\lambda x)^{\alpha - \beta}}{\Gamma(\alpha - \beta + 1)} + \frac{\lambda(\lambda x)^{-\beta}}{\Gamma(1 - \beta + 1)}.$$
  - In Section 3.2 Example D, the exponent of $x$ inside ${}^{EK}D^{\alpha}_{a+,\sigma,\eta}$ prints `x^{\sigma(\alpha+\eta}` with a missing closing parenthesis.
- **Source of discrepancy & counterexample**: Using $\Gamma(1 - \beta + 1) = (1 - \beta)\Gamma(1 - \beta)$ in Example 3 gives an extra factor of $(1 - \beta)^{-1}$ on the second term; for $\alpha = \beta = 1/2$, $\lambda = 1$, $x = 1$, the Prabhakar convolution identity evaluates $(M * K_{\mathrm{printed}})(1) = 1 + E_{1/2, 1}(-1) > 1$, violating the Sonin condition $(M * K)(x) = 1$. Formalized in:
  - `Papers.arxiv_2509_12218.mk_example_3_literal_counterexample` (`Papers/arxiv_2509_12218/Defs.lean`)
- **Sharp repair**: Replacing $\Gamma(1 - \beta + 1)$ by $\Gamma(1 - \beta)$ in `Papers.arxiv_2509_12218.mittagLefflerSoninK` yields the valid Luchko pair proved in `Papers.arxiv_2509_12218.isLuchkoPair_mittagLefflerSonin` (with Example 2 in `isLuchkoPair_temperedSonin` and Example D in `erdelyiKoberLeftDeriv_eq_paramLeftGFDRL`).

### 4. Section 2.1: Endpoint regularity of parametric scales (`IsPsiScale`)

- **Regularity note**: Section 2.1 defines the scale classes $\mathcal{G}(a, b]$ and $\mathcal{G}[a, b)$ with $g$ positive and increasing on $(a, b)$, $g^{(1)}(x) \neq 0$ on $[a, b]$, and continuity of $g^{(1)}$ stated on the half-open interval $(a, b]$ or $[a, b)$. The formalization builds `Papers.arxiv_2509_12218.IsParametricScale` directly on canonical `PaperLib` `MeasureTheory.IsPsiScale`, which requires continuity and strict positivity of `deriv g` on the closed interval $[a, b]$ (and is in fact satisfied by every concrete scale in Section 3.2, including $g(x) = \ln(x / a)$ and $g(x) = x^\sigma$ for $0 < a < b$).

### 5. Section 5: Caputo superscript in general fractional marginal values and elasticity

- **Notational note**: In Section 5, the displayed definitions of the general fractional marginal values and general fractional elasticity omit the superscript $*$ on $D^{(K)}_{a+, X(t)}$ and $D^{(K)}_{a+, \ln X(t)}$, while the immediately following specialization at $K = h_{1-\alpha}$ identifies them with the Caputo fractional marginal value of Definition 9. In `Papers/arxiv_2509_12218/Economic.lean`, `Papers.arxiv_2509_12218.gfMarginalValue`, `Papers.arxiv_2509_12218.normalizedGFMarginalValue`, and `Papers.arxiv_2509_12218.gfElasticity` are accordingly formalized via `Papers.arxiv_2509_12218.paramLeftGFDCaputo`.
