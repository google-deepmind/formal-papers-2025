# Fixed Point Theory For Singh-Chatterjea Type Contractive Mappings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional Lean 4 formalization (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of `arXiv:2510.11975v1`.

## Formalization Notes

All main theorems of Zouaoui Bekri and Nicola Fabiano, *Fixed Point Theory For Singh-Chatterjea Type Contractive Mappings* (`arXiv:2510.11975v1`, `CS-NZ-preprint.tex`), hold unconditionally as stated. During formalization, four minor boundary and example discrepancies in auxiliary remarks, proof steps, and concrete examples were identified and resolved with compiling counterexamples and sharp characterizations.

---

### 1. Continuity of the Piecewise-Linear Example at $x = 1/2$ (Section 3.1, line 199)

- **Source location**: `CS-NZ-preprint.tex`, Section 3.1, line 199 (`arXiv:2510.11975v1`).
- **Source statement**: Following the definition of $T : [0, 1] \to [0, 1]$ by $T(x) = 1 - x$ for $0 \le x \le 1/2$ and $T(x) = 1/2$ for $1/2 < x \le 1$, line 199 notes: *"Note that $T$ is continuous except at $x = \frac{1}{2}$ (right-continuous), and maps $[0,1]$ into itself."*
- **Mathematical note**: At $x = 1/2$, the left-hand branch evaluates to $1 - 1/2 = 1/2$, which agrees with the constant value $1/2$ on $(1/2, 1]$; indeed $T(x) = \max(1/2, 1 - x)$ on $[0, 1]$. Thus $T$ has no jump at $x = 1/2$ and is globally $1$-Lipschitz and continuous on all of $[0, 1]$ (which makes its failure to be a Banach contraction an even stronger illustration, since non-Banachness is not caused by discontinuity).
- **Lean disproof & amended statement**:
  - `Papers.arxiv_2510_11975.continuousAt_nonBanachMap_half` and `Papers.arxiv_2510_11975.continuous_nonBanachMap` (`Papers/arxiv-2510.11975/NonBanachExample.lean`) prove that `nonBanachMap` is continuous at $1/2$ and globally continuous on `Set.Icc (0 : ℝ) 1` (with Lipschitz constant $1$ in `lipschitzWith_nonBanachMap`).

---

### 2. Boundary Case $c = 1/3$ and Transformed Parameter $\frac{c}{1 - c}$ in the Banach-to-Chatterjea Step (Section 3.2, Proof of Theorem 3.3, lines 309–317)

- **Source location**: `CS-NZ-preprint.tex`, Section 3.2, Proof of Theorem 3.3, lines 309–317 (`arXiv:2510.11975v1`).
- **Source statement**: In proving Theorem 3.3 (which itself holds verbatim as stated), lines 309–317 choose $p_{\min} \ge 1$ with $\lambda^{p_{\min}} \le 1/3$ and assert that any Banach contraction with constant $c \le 1/3$ is a Chatterjea contraction with the same constant $\alpha = c \le 1/3 < 1/2$.
- **Mathematical note**: From $d(Sx, Sy) \le c \, d(x, y)$ and the four-point triangle inequality $d(x, y) \le d(x, Sy) + d(Sx, Sy) + d(y, Sx)$, collecting $d(Sx, Sy)$ on the left gives $(1 - c) d(Sx, Sy) \le c \bigl(d(x, Sy) + d(y, Sx)\bigr)$, i.e., Chatterjea's inequality holds with parameter $\alpha = \frac{c}{1 - c}$ rather than $\alpha = c$. Requiring $\frac{c}{1 - c} < \frac{1}{2}$ corresponds to the strict inequality $c < 1/3$:
  1. At the boundary $c = 1/3$, the $1/3$-Banach contraction $S(x) = -\frac{1}{3} x$ on $\mathbb{R}$ satisfies $|S(1) - S(-1)| = \frac{2}{3}$ and $|1 - S(-1)| + |-1 - S(1)| = \frac{4}{3}$, forcing $\alpha \ge \frac{1}{2}$ and hence failing `IsChatterjeaContraction α` for every $\alpha < 1/2$.
  2. For every $c \in (0, 1/3)$, $S(x) = -c x$ on $\mathbb{R}$ satisfies $|S(1) - S(-1)| = 2c > 2c(1 - c) = c\bigl(|1 - S(-1)| + |-1 - S(1)|\bigr)$, so $\alpha = c$ does not suffice, whereas $\alpha = \frac{c}{1 - c} \in (0, 1/2)$ works for all $x, y$.
  Theorem 3.3 itself is completely unaffected because $\lambda \in [0, 1)$ satisfies $\lambda^p \to 0$, so choosing $p$ with $\lambda^p < 1/3$ yields $\alpha = \frac{\lambda^p}{1 - \lambda^p} \in [0, 1/2)$.
- **Lean counterexamples & amended statements**:
  - Counterexamples on $\mathbb{R}$: `Papers.arxiv_2510_11975.counterexample_banach_third_not_chatterjea` and `Papers.arxiv_2510_11975.counterexample_banach_chatterjea_same_const` (`Papers/arxiv-2510.11975/BanachTransfer.lean`).
  - Sharp repaired bridge & Theorem 3.3: `Papers.arxiv_2510_11975.banach_lt_third_isChatterjea`, `Papers.arxiv_2510_11975.banach_implies_eventually_singhChatterjea`, and `Papers.arxiv_2510_11975.banach_implies_eventually_pos_singhChatterjea` (`Papers/arxiv-2510.11975/BanachTransfer.lean`).

---

### 3. Exact-Root Boundary $\lambda^{p_0} = 1/3$ in the Minimal-$p$ Formula (Section 3.2, Remark 3.4, lines 320–326)

- **Source location**: `CS-NZ-preprint.tex`, Section 3.2, Remark 3.4 (`Minimal p`), lines 320–326 (`arXiv:2510.11975v1`).
- **Source statement**: Remark 3.4 states that for $\lambda \in (0, 1)$, the minimal $p \ge 1$ in Theorem 3.3 is given by $p_{\min} = \lceil \frac{\ln(1/3)}{\ln \lambda} \rceil = \lceil \frac{\ln 3}{-\ln \lambda} \rceil$, the smallest integer $p \ge 1$ for which $\lambda^p \le 1/3$.
- **Mathematical note**: For $\lambda \in (0, 1)$, $\lceil \frac{\ln 3}{-\ln \lambda} \rceil$ is indeed the exact least integer $p \ge 1$ satisfying $\lambda^p \le 1/3$. Whenever $\lambda$ is not an exact $p_0$-th root of $1/3$ (so $\lambda^{\lceil \ln 3 / (-\ln \lambda) \rceil} < 1/3$, as in Example 3.5 with $\lambda = 0.9$), this ceiling formula gives the sharp universal Singh–Chatterjea threshold. However, when $\lambda^{p_0} = 1/3$ holds with equality (for instance $\lambda = 1/3$, where $\lceil \frac{\ln 3}{-\ln(1/3)} \rceil = 1$), $T(x) = -\frac{1}{3} x$ fails the Singh–Chatterjea condition at $p = 1$ and requires $p = 2$. Across all $\lambda \in (0, 1)$, the least universal iterate order guaranteed to work for *every* $\lambda$-Banach contraction is $\lfloor \frac{\ln 3}{-\ln \lambda} \rfloor + 1$ (the least $p \ge 1$ with $\lambda^p < 1/3$).
- **Lean counterexample & amended statements**:
  - Exact characterization of $\lceil \frac{\ln 3}{-\ln c} \rceil$ for $c^p \le 1/3$: `Papers.arxiv_2510_11975.minIterPowLeThird_isLeast_pow_le_third` (`Papers/arxiv-2510.11975/BanachTransfer.lean`).
  - Boundary counterexample at $c = 1/3$: `Papers.arxiv_2510_11975.counterexample_ceil_formula_at_one_third` and `Papers.arxiv_2510_11975.isSinghChatterjeaContraction_neg_third_two` (`Papers/arxiv-2510.11975/BanachTransfer.lean`).
  - Agreement when $c^{p_{\min}} < 1/3$ and universal optimality of $\lfloor \frac{\ln 3}{-\ln c} \rfloor + 1$: `Papers.arxiv_2510_11975.minIterPowLeThird_eq_minIterPowLtThird_of_pow_lt`, `Papers.arxiv_2510_11975.isSinghChatterjea_at_minIterPowLeThird_of_pow_lt`, and `Papers.arxiv_2510_11975.minIterPowLtThird_universal_minimal` (`Papers/arxiv-2510.11975/BanachTransfer.lean`).

---

### 4. Positive vs. Signed Scalar Contraction at $\lambda = 0.9$, $p = 1$ (Section 3.2, Example 3.5, lines 344–349)

- **Source location**: `CS-NZ-preprint.tex`, Section 3.2, Example 3.5 (`Concrete case: \lambda = 0.9`), lines 344–349 (`arXiv:2510.11975v1`).
- **Source statement**: For $T : \mathbb{R} \to \mathbb{R}$ defined by $T(x) = 0.9 x$, lines 344–349 compute $|T(1) - T(0)| / (|1 - T(0)| + |0 - T(1)|) = 0.9 / 1.9 = 9/19 > 1/3$ and conclude: *"Note that for $p = 1$, $T$ is not a Chatterjea contraction ... and in fact, no $\alpha < \tfrac{1}{2}$ satisfies the Chatterjea condition for all $x, y$ when $\lambda = 0.9$."*
- **Mathematical note**: While the threshold calculation $p_{\min} = 11$ (from $0.9^{10} > 1/3 > 0.9^{11}$) and the test ratio $9/19 > 1/3$ at $(1, 0)$ are completely accurate, a *positive* scalar contraction $T(x) = c x$ ($0 \le c < 1$) on $\mathbb{R}$ satisfies
  $$|c x - c y| = \frac{c}{1 + c} |(x - c y) - (y - c x)| \le \frac{c}{1 + c} \bigl(|x - c y| + |y - c x|\bigr)$$
  for all $x, y \in \mathbb{R}$. Since $\frac{c}{1 + c} < \frac{1}{2}$ whenever $c < 1$, $T(x) = 0.9 x$ *does* satisfy Chatterjea's condition at $p = 1$ for every $\alpha \in [9/19, 1/2)$ (e.g., $\alpha = 19/39 < 1/2$). By contrast, introducing a sign flip gives $T_-(x) = -0.9 x$ on $\mathbb{R}$, which is a $0.9$-Banach contraction failing Chatterjea's condition at $p = 1$ (since $(x, y) = (1, -1)$ forces $1.8 \le 0.2 \alpha$, i.e., $\alpha \ge 9$), and a block-product of signed cyclic shifts gives a $0.9$-Banach contraction on a complete metric space whose exact minimal Singh–Chatterjea order is $p = 11$.
- **Lean counterexample & amended statements**:
  - Positive-scalar characterization & $\alpha = 19/39$ witness for $T(x) = 0.9 x$: `Papers.arxiv_2510_11975.isChatterjeaContraction_pos_mul_iff`, `Papers.arxiv_2510_11975.isChatterjeaContraction_nineTenthsMap_iff`, and `Papers.arxiv_2510_11975.isChatterjeaContraction_nineTenthsMap_half_witness` (`Papers/arxiv-2510.11975/BanachTransfer.lean`).
  - Repaired $0.9$-Banach examples failing at $p = 1$ and for all $1 \le p \le 10$ with exact minimal order $11$: `Papers.arxiv_2510_11975.not_isChatterjeaContraction_neg_nine_tenths` and `Papers.arxiv_2510_11975.exists_nine_tenths_banach_sharp_order_eleven` (`Papers/arxiv-2510.11975/BanachTransfer.lean`).

## Source & Attribution

- **Title**: Fixed Point Theory For Singh-Chatterjea Type Contractive Mappings
- **Authors**: Zouaoui Bekri and Nicola Fabiano
- **Copyright**: Copyright © 2025 Zouaoui Bekri and Nicola Fabiano (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2510.11975 (`arXiv:2510.11975v1`, 2025-10-13; `CS-NZ-preprint.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed https://creativecommons.org/licenses/by/4.0/, legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2510.11975/`, the umbrella `Papers/arxiv-2510.11975.lean`, and the companion documentation `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint `arXiv:2510.11975v1`. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every definition, theorem, proof estimate, remark, and concrete example in `arXiv:2510.11975v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero conditional conjecture hypotheses, and zero external megatheorems:

1. **Classical and Iterated Contractions (Section 2 & Reusable Foundations)**:
   - Formalizes Banach contractions (`IsBanachContraction` for $\alpha \in (0, 1)$ and `IsNonnegBanachContraction` for $c \in [0, 1)$) alongside bridges to `ContractingWith`, `IsKannanContraction`, `IsChatterjeaContraction`, `IsSinghContraction`, and `IsSinghChatterjeaContraction` in `PaperLib.Topology.FixedPoint.{ClassicalContraction,IteratedContraction}`.
2. **Main Singh–Chatterjea Fixed-Point Theorem (Section 3, Theorem 3.1)**:
   - Proves existence and uniqueness of the fixed point $x^\ast \in X$ and full Picard orbit convergence $\lim_{n \to \infty} T^{[n]}(x_0) = x^\ast$ for every $x_0 \in X$ on any nonempty complete metric space $(X, d)$ whenever $T^{[p]}$ ($p \ge 1$, and more generally arbitrary $p \in \mathbb{N}$) satisfies $d(T^{[p]} x, T^{[p]} y) \le \alpha \bigl(d(x, T^{[p]} y) + d(y, T^{[p]} x)\bigr)$ with $\alpha \in (0, 1/2)$ (or $\alpha \in [0, 1/2)$), together with the successive-step ratio $r = \frac{\alpha}{1 - \alpha} \in [0, 1)$ and geometric block-iterate convergence rate.
3. **Explicit Non-Banach Singh–Chatterjea Mapping on $[0, 1]$ (Section 3.1, Remark 3.2 & Figure 1)**:
   - Constructs `nonBanachMap` on the compact unit interval `Set.Icc (0 : ℝ) 1` ($T(x) = 1 - x$ on $[0, 1/2]$, $T(x) = 1/2$ on $(1/2, 1]$), proving $T^{[n]} \equiv 1/2$ for all $n \ge 2$, Singh–Chatterjea contractivity of order $p = 2$ for every $\alpha \in [0, 1/2)$, failure of the Banach, Kannan, and Chatterjea conditions at order $1$, exact Lipschitz constant $1$, unique fixed point $1/2$, and full-orbit convergence from every initial point.
4. **Eventual Singh–Chatterjea Property of Banach Contractions & Strict Universality (Section 3.2)**:
   - Proves Theorem 3.3 (`banach_implies_eventually_singhChatterjea` and `banach_implies_eventually_pos_singhChatterjea`): every Banach contraction with constant $c \in [0, 1)$ satisfies the Singh–Chatterjea condition at some iterate order $p \ge 1$.
   - Characterizes both the non-strict threshold `minIterPowLeThird c` $= \lceil \ln 3 / (-\ln c) \rceil$ ($c^p \le 1/3$, Remark 3.4) and the universally optimal strict threshold `minIterPowLtThird c` $= \lfloor \ln 3 / (-\ln c) \rfloor + 1$ ($c^p < 1/3$), proving their agreement in the generic case $c^{\mathrm{minIterPowLeThird}(c)} < 1/3$ (including $c = 9/10$ in Example 3.5, where both equal $11$) and proving universal sharpness via signed cyclic shifts.
   - Establishes the strict universality inclusion $\mathrm{Banach} \subsetneq \bigcup_{p \ge 1} \mathrm{SinghChatterjea}_p$ on $[0, 1]$ and on $\mathbb{R}$ (Remark 3.6).

See [Formalization Notes](#formalization-notes) for formalization notes on four minor boundary and example details in `arXiv:2510.11975v1`, each accompanied by a compiling counterexample and sharp amended theorem.

## Section-to-Module Mapping

| Paper Section (`arXiv:2510.11975v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Reusable iterated contraction infrastructure | `PaperLib.Topology.FixedPoint.IteratedContraction` | `IsSinghContraction`, `IsSinghChatterjeaContraction`, `minIterPowLeThird`, `minIterPowLtThird`, `cyclicNegCycleMap`, `lipschitzWith_cyclicNegCycleMap` |
| Section 2 (Definitions 2.1–2.4) | `Papers.arxiv_2510_11975.Preliminaries` | `IsBanachContraction`, `IsNonnegBanachContraction`, `isKannanContraction_of_open_interval`, `isChatterjeaContraction_of_open_interval`, `isSinghContraction_of_open_interval` |
| Section 3, Theorem 3.1 | `Papers.arxiv_2510_11975.MainTheorem` | `singhChatterjea_fixedPoint_theorem`, `singhChatterjea_fixedPoint_of_isSinghChatterjeaContraction`, `singhChatterjea_fixedPoint_any_nat`, `singhChatterjea_iterate_block_rate` |
| Section 3.1, Remark 3.2 & Figure 1 | `Papers.arxiv_2510_11975.NonBanachExample` | `nonBanachMap`, `isSinghChatterjeaContraction_nonBanachMap`, `not_banach_nonBanachMap`, `lipschitzWith_nonBanachMap`, `existsUnique_fixedPt_nonBanachMap`, `continuous_nonBanachMap` |
| Section 3.2 (Theorem 3.3, Remarks 3.4 & 3.6, Example 3.5) | `Papers.arxiv_2510_11975.BanachTransfer` | `banach_implies_eventually_singhChatterjea`, `minIterPowLeThird_isLeast_pow_le_third`, `minIterPowLtThird_universal_minimal`, `minIterPowLeThird_nine_tenths`, `isChatterjeaContraction_nineTenthsMap_iff`, `banach_ssubset_singhChatterjea_Icc` |
| Paper umbrella | `Papers.arxiv_2510_11975` | Re-exports all paper modules |
