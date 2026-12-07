# Non-reflexivity of the Banach space $\Lambda\mathrm{BV}^{(p)}$ (`arXiv:2504.19781v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Two intermediate proof steps in Section 2 of Batoul S. Mortazavi-Samarin and Mehdi Rostami, *"Non-reflexivity of the Banach space $\Lambda\mathrm{BV}^{(p)}$"* (`arXiv:2504.19781v4`), do not hold as stated; the main result (**Theorem 2.1**) remains valid and is proved unconditionally in `Papers/arxiv_2504_19781/NonReflexivity.lean`.

### 1. Section 2 (lines 278–281): Intermediate Norm Bound $\|f_l\|_{\Lambda, p} \le 6^{1/p}$

- **Compiled claim**: In the displayed estimate for $\|f_l\|_{\Lambda, p}$ (Section 2, lines 278–281 of `arXiv:2504.19781v4`), the paper writes
  $$\|f_l\|_{\Lambda, p} \le \left(\sum_{k=1}^3 \frac{|f(I'_k)|^p}{\lambda_k}\right)^{1/p} \le \left(\sum_{k=1}^3 \frac{|2|^p}{\lambda_k}\right)^{1/p} = \left(\sum_{k=1}^3 \frac{2 \times \lambda_1}{\lambda_k}\right)^{1/p} \le \left(\sum_{k=1}^3 \frac{2 \times \lambda_k}{\lambda_k}\right)^{1/p} = 6^{1/p}.$$
- **Why it fails**: Because $p > 1$ and $\lambda_1 = 1$, we have $|2|^p = 2^p > 2 = 2 \times \lambda_1$, so the equality $|2|^p = 2 \times \lambda_1$ and the resulting bound $\|f_l\|_{\Lambda, p} \le 6^{1/p}$ fail for every $p > 1$.
- **Counterexample**: Formalized on genuine carriers in `Papers.arxiv_2504_19781.eWatermanShibaVariation_tentBasisFun_counterexample` (`Papers/arxiv_2504_19781/BiorthogonalSystem.lean`): for $p = 3$, $\Lambda = (1, 1, \dots)$, $(n_k) = (k)$, and $l = 1$ (so $p_{(n_k)}(1) = -1$), the single subinterval $[r_3, 3/8 + 2^{-8}] \subseteq [0, 1]$ has $f_1(r_3) = 1$ and $f_1(3/8 + 2^{-8}) = -1$, giving $V_{\Lambda, 3}(f_1) \ge |(-1) - 1| = 2 > 6^{1/3}$.
- **Formalization**: Decomposing $f_l$ into its left tent slope, right tent slope, and jump on $J'$ and applying the triangle inequality for $V_{\Lambda, p}$ yields the uniform bound $\|f_l\|_{\Lambda, p} \le 3 \cdot 2^{1/p}$ for all $l \ge 0$ (`Papers.arxiv_2504_19781.norm_tentBasisElement_le`).

### 2. Section 2 (lines 252–321): Quantifier Order in the Weak-Compactness Contradiction

- **Compiled claim**: In Section 2 (lines 252–256 of `arXiv:2504.19781v4`), for each $l \ge 1$, the function $f_l$ is defined to take the constant value $p_{(n_k)}(l)$ on $J'$. Lines 287–321 then extract an arbitrary subsequence $(f_{n_s})$ and deduce that $L_{(n_k)}(f_{n_s}) > 1$ for odd $s$ and $L_{(n_k)}(f_{n_s}) < -1$ for even $s$, concluding via Megginson Corollary 2.8.9 that $(f_l)$ has no weakly convergent subsequence.
- **Why it fails**: In the Eberlein–Šmulian criterion (Megginson Corollary 2.8.9), the sequence $(f_l)_{l \ge 1}$ must be fixed *before* extracting a subsequence $(n_k)_{k \ge 1}$, whereas $p_{(n_k)}(l)$ depends on $(n_k)$. If $(f_l)_{l \ge 1}$ is fixed independently of $(n_k)$ as illustrated in Figure 1 (lines 257–272, where $f_l = 0$ on $J'$), then $(f_l)_{l \ge 1}$ consists of disjointly supported tents of height $1$, which is isomorphic to the standard unit vector basis of $\ell^p$ ($1 < p < \infty$) and therefore converges weakly to $0$ (every subsequence converges weakly).
- **Formalization**: Formalized in `Papers.arxiv_2504_19781.watermanShibaSpace_not_reflexive` (`Papers/arxiv_2504_19781/NonReflexivity.lean`): divergence of $\sum_{i=0}^\infty 1/\lambda_i$ implies that every $f \in \Lambda\mathrm{BV}^{(p)}$ admits a finite right-hand limit at $0$, defining a bounded linear functional $L_0(f) = \lim_{t \to 0^+} f(t)$ (`rightLimitFunctional`). Evaluating $L_0$ on the fixed, uniformly bounded step sequence $w_l = \mathbf{1}_{(0, 1/(l+1)]}$ (`rightStepElement`, $\|w_l\|_{\Lambda, p} \le (2/\lambda_0)^{1/p}$) gives $L_0(w_l) = 1$ for all $l$, while any weakly convergent subsequence $w_{\sigma(k)} \rightharpoonup x$ must satisfy $x(t) = \lim_{k \to \infty} w_{\sigma(k)}(t) = 0$ for all $t \in \mathbb{R}$, yielding the contradiction $1 = L_0(0) = 0$.

## Source & Attribution

- **Title**: *Non-reflexivity of the Banach space $\Lambda\mathrm{BV}^{(p)}$*
- **Author(s)**: Batoul S. Mortazavi-Samarin, Mehdi Rostami
- **Copyright**: Copyright © 2025 Batoul S. Mortazavi-Samarin, Mehdi Rostami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.19781 (`arXiv:2504.19781v4`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This folder contains a complete Lean 4 formalization of **Theorem 2.1** of Mortazavi-Samarin and Rostami (`arXiv:2504.19781v4`), proving that for every Waterman sequence $\Lambda = (\lambda_i)_{i \ge 0}$ ($\lambda_i > 0$, nondecreasing, $\sum_{i=0}^\infty 1/\lambda_i = \infty$) and every $1 < p < \infty$, the Waterman–Shiba Banach space $\Lambda\mathrm{BV}^{(p)}$ (`WatermanShiba.WatermanShibaSpace Λ p ℝ`) is not reflexive, i.e., the canonical evaluation map into the bidual `NormedSpace.inclusionInDoubleDual ℝ (WatermanShibaSpace Λ p ℝ)` is not surjective.

All theorems and constructions are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Module Map

- **`PaperLib.Analysis.BoundedVariation.WatermanShiba.Basic`**:
  Paper-independent Banach space carrier `WatermanShiba.WatermanShibaSpace Λ p E` of functions $f : \mathbb{R} \to E$ vanishing outside $[0, 1]$ with finite $p$-$\Lambda$-variation $V_{\Lambda, p}(f) < \infty$, equipped with the norm $\|f\|_{\Lambda, p} = \|f(0)\| + V_{\Lambda, p}(f)$, `NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace`, and normalization equivalence `rescaledEquiv`.
- **`Papers/arxiv_2504_19781/WitnessFunction.lean`**:
  Formalizes the dual witness function $h \in \Lambda\mathrm{BV}^{(q)}$ (`witnessFun`, $1/p + 1/q = 1$) built from dyadic blocks of length $2^{2n - 1} - 1$ (`witnessLayer`) with $V_{\Lambda, q}(h) \le 1$ (`eWatermanShibaVariation_witnessFun_le_one`), together with the strictly decreasing evaluation sequence $(r_i)_{i \ge 0}$ (`seqPt`) and block oscillation lower bounds (`abs_witnessFun_sub_seqPt_pos`).
- **`Papers/arxiv_2504_19781/BiorthogonalSystem.lean`**:
  Formalizes the bounded linear functionals $L_{(n_k)} \in (\Lambda\mathrm{BV}^{(p)})^*$ (`witnessFunctional`, proved well-defined via Hölder's inequality with $\|L_{(n_k)}\| \le 2$), the tent-plus-step sequence $(f_l)_{l \ge 0}$ (`tentBasisElement`, including the Figure 1 tent geometry), the sharp uniform norm bound $\|f_l\|_{\Lambda, p} \le 3 \cdot 2^{1/p}$ (`norm_tentBasisElement_le`), a genuine-carrier counterexample (`eWatermanShibaVariation_tentBasisFun_counterexample`) to the paper's intermediate $6^{1/p}$ bound, and the alternating pairing identities (`witnessFunctional_tentBasisElement_apply`, `witnessFunctional_tentBasisElement_even_gt_one`, `witnessFunctional_tentBasisElement_odd_lt_neg_one`).
- **`Papers/arxiv_2504_19781/NonReflexivity.lean`**:
  Formalizes **Theorem 2.1** (`watermanShibaSpace_not_reflexive`) via Eberlein–Šmulian weak compactness (`TauCeti.isCompact_closure_toWeakSpace` and `TauCeti.isCompact_closure_toWeakSpace_iff`, corresponding to Megginson Corollary 2.8.9), the bounded right-hand limit functional $L_0(f) = \lim_{t \to 0^+} f(t)$ (`rightLimitFunctional`), and the uniformly bounded shrinking step sequence $w_l = \mathbf{1}_{(0, 1/(l+1)]}$ (`rightStepElement`).
- **`Papers/arxiv_2504_19781.lean`**:
  Root export module importing all paper modules.

See `## Formalization Notes` for two mathematical slips in intermediate proof steps of Section 2 of `arXiv:2504.19781v4` and their verified repairs.
