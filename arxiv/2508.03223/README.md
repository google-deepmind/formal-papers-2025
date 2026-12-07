# Coefficient Estimates for the $q$-Starlike Class (`arXiv:2508.03223v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Coefficient estimates for the class of q-starlike functions* (TeX title: *Coefficient estimates for the $q$-starlike class*)
- **Author(s)**: Ming Li, Ao-Li Zhu
- **Copyright**: Copyright © 2025 Ming Li, Ao-Li Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.03223 (`arXiv:2508.03223v2`, submitted 2025-08-09); arXiv math.CV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and remarks in the compiled source `q_starlike_functions0809.tex` (`arXiv:2508.03223v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s.

All paper-specific declarations live inside `namespace Papers.arxiv_2508_03223` and are built directly on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`Complex.IsNormalizedAnalytic`, `Complex.taylorCoeffZero`, `Complex.IsSchwarzMap`, `Complex.IsNormalizedCaratheodory`, `Complex.IsStarlikeOfOrder`, `Complex.hadamardProd`, `QAnalogue.qInt`, `QCalculus.qDeriv`, `TauCeti.qPochhammerInf`, `Complex.ProkhorovSzynalD1`, `Complex.ohnoSugawaY`, `Complex.taylorSeqHankelDet`, and `Complex.taylorSeqSymmToeplitzDet`).

A key mathematical outcome of formalizing the full unit-disc theory is that Equation (12), proposed in Section 3 as an extremal function in $S_q^*$, actually has a simple pole at $z_0 = q/(2 - q) \in \mathbb{D}$, while the $q$-shift identity on $S_q^*$ forces the Cayley–Schwarz map $\omega$ of any $f \in S_q^*$ to omit $c = q/(2 - q) \in \mathbb{D}$. By Lindelöf's inequality and a Blaschke-factor Schwarz-lemma argument, every $f \in S_q^*$ satisfies $\lvert b_1 \rvert < 1$ and $\lvert b_2 \rvert < 1 - \lvert b_1 \rvert^2$, so all coefficient, Hankel, and Toeplitz upper bounds in Sections 3, 4, and Corollary 5.4 hold with strict inequality (`<`) on $S_q^*$ and are unattained in $S_q^*$. All verified statement discrepancies and their compiling Lean counterexamples and repairs are documented below under `## Formalization Notes`.

## Module Organization

| Source section | Lean module(s) | Key results formalized |
| :--- | :--- | :--- |
| Section 1 (Eqs (1)–(4), Def 1.1) | [Defs.lean](Papers/arxiv_2508_03223/Defs.lean) | Ruscheweyh convolution derivative identity, `zetaStarlikeKernel`, `zetaDeriv`, Jackson `qDeriv` equivalence & $q \to 1^-$ limit, `IsZetaStarlikeOfOrder`, `IsQStarlike`, `IsGeneralizedQStarlike` ($PS_q^* \subseteq S_q^*$), rotational/radial invariance |
| Cayley–Schwarz & omitted-value obstruction | [OmittedValue.lean](Papers/arxiv_2508_03223/OmittedValue.lean) | `zetaSchwarzMap`, $q$-shift relation on $S_q^*$, Lindelöf bound $\lvert \omega'(0) \rvert \le \frac{2c(-\log c)}{1 - c^2} < 1$, analytic $q$-Pochhammer inhabitants `qKoebeFun` ($a_2 \ne 0$) and `qOddStarlikeFun` ($a_2 = 0, a_3 \ne 0$) |
| Section 2 (Eqs (5)–(9), Lemmas 2.1–2.2, Remarks 1–2) & Section 3 (Thm 3.1, Remarks 3–4, Eqs (12)–(20)) | [RealBounds.lean](Papers/arxiv_2508_03223/RealBounds.lean) | Carathéodory–Schwarz Taylor relations, Libera–Złotkiewicz & Schur parameterizations, boundary extremals, Prokhorov–Szynal $D_1$ estimates, initial bounds $\lvert a_2 \rvert, \lvert a_3 \rvert, \lvert a_4 \rvert$, $q \to 1^-$ limits ($2, 3, 4$), `paperExtremalFun` recurrence & pole blowup at $q/(2 - q)$, non-attainment & non-extension |
| Section 2 (Eqs (10)–(11), Lemmas 2.3–2.4) & Section 4 (Thms 4.1–4.2, Remarks 5–7) | [Determinants.lean](Papers/arxiv_2508_03223/Determinants.lean) | Ohno–Sugawa supremum `ohnoSugawaY`, counterexample & repair of Eq (11) / Lemma 2.4, strict bound $\lvert b_2 \rvert < 1 - \lvert b_1 \rvert^2$, bounds on $\lvert a_2 a_3 - a_4 \rvert$, $\lvert H_1^{(2)} \rvert$, $\lvert H_2^{(2)} \rvert$ ($a_2 = 0$ and $a_2 \ne 0$), $h'(q) < 0$, and $q \to 1^-$ limits ($2, 1$) |
| Section 4 (Thms 4.3–4.5, Remarks 8–9) | [ToeplitzBounds.lean](Papers/arxiv_2508_03223/ToeplitzBounds.lean) | Bounds on $\lvert T_1^{(2)} \rvert, \lvert T_2^{(2)} \rvert, \lvert T_3^{(2)} \rvert$ (repaired $4/q^2$), $\lvert T_1^{(3)} \rvert, \lvert T_2^{(3)} \rvert$ (with sharper $a_2 = 0$ bound), strict non-attainment on $S_q^*$, and $q \to 1^-$ limits ($5, 13, 25, 24, 84$) |
| Section 5 (Thms 5.1–5.3, Cor 5.4, Remark 10) | [ComplexBounds.lean](Papers/arxiv_2508_03223/ComplexBounds.lean) | Unconditional & guarded Clunie recurrences on $S_\zeta^*(\alpha)$, $\zeta = 0$ and $\zeta = -1$ counterexamples, inductive sum & complex product bounds (with non-real witness $\zeta = i/4, \alpha = 1/4$), strict `<` specialization & non-attainment on $S_q^*$, and $q \to 1^-$ limit $n$ |
| Top-level export | [`Papers.arxiv_2508_03223`](Papers/arxiv_2508_03223/) | Public re-export of all six paper modules |

Supporting univalent-function prerequisites in `PaperLib/Analysis/UnivalentFunctions/`:
`ProkhorovSzynalD1.lean`, `OhnoSugawa.lean`, `ClunieMethod.lean`, and `HankelToeplitz.lean`.

## Formalization Notes

All references below are to the compiled source `q_starlike_functions0809.tex` (`arXiv:2508.03223v2`, submitted 2025-08-09). Every item includes compiling Lean 4 counterexamples and repaired statements on genuine unit-disc functions inside `namespace Papers.arxiv_2508_03223` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Pole of Equation (12) Inside $\mathbb{D}$ and Strict Non-Attainment in Sections 3–5

- **Source location**: Section 3, Theorem 3.1 (`q_starlike_functions0809.tex:227-234`), Equation (12) (`q_starlike_functions0809.tex:231-233`; repeated in Equation (19), `q_starlike_functions0809.tex:291-293`); also Corollary 5.4 / Remark 10 (`q_starlike_functions0809.tex:670-682`) and the sharpness claims in Theorems 4.1–4.5 (`q_starlike_functions0809.tex:350,389,470,507,558`).
- **Note**: For $q \in (0, 1)$, Equation (12) proposes
  $$f(z) = z \prod_{k=0}^{\infty} \frac{q - q^{k+1} z}{q - q^k (2 - q) z} = \frac{z (z; q)_\infty}{\left(\frac{2 - q}{q} z; q\right)_\infty}$$
  as a member of $S_q^*$ attaining the equality case $\omega(z) = z$. However, at $k = 0$ the denominator factor $q - (2 - q) z$ vanishes at $z_0 = \frac{q}{2 - q}$, which lies in the open unit disc $\mathbb{D}$ ($0 < \frac{q}{2 - q} < 1$ for every $q \in (0, 1)$). Thus $f$ has a simple pole at $z_0 \in \mathbb{D}$ (analytic only on $\lvert z \rvert < \frac{q}{2 - q}$) and does not belong to $\mathcal{H}$ or $S_q^*$. Furthermore, for any analytic $g \in S_q^*$ on $\mathbb{D}$, the $q$-shift relation $(1 - \omega(z)) q\,\mathrm{dslope}(g, 0)(qz) = (q - (2 - q)\omega(z))\,\mathrm{dslope}(g, 0)(z)$ and $\mathrm{dslope}(g, 0) \ne 0$ force $\omega(z) \ne \frac{q}{2 - q}$ throughout $\mathbb{D}$, whence Lindelöf's inequality implies $\lvert b_1 \rvert \le \frac{2 c (-\log c)}{1 - c^2} < 1$ ($c = \frac{q}{2 - q}$) and $\lvert b_2 \rvert < 1 - \lvert b_1 \rvert^2$. Consequently, every bound in Theorem 3.1, Theorems 4.1–4.5, and Corollary 5.4 holds with strict inequality (`<`) on $S_q^*$ and is unattained in $S_q^*$.
- **Lean counterexamples & repaired statements**:
  - `RealBounds.lean`: `paperExtremalFun`, `differentiableOn_paperExtremalFun`, `tendsto_norm_paperExtremalFun_atTop`, `not_continuousAt_paperExtremalFun_pole`, `not_differentiableOn_paperExtremalFun_ball`, `not_isQStarlike_paperExtremalFun`, `not_exists_isQStarlike_eqOn_paperExtremalFun`, strict `qStarlike_norm_taylorCoeffZero_{two,three,four}_lt`, and non-attainment `not_exists_isQStarlike_norm_taylorCoeffZero_{two,three,four}_eq`.
  - `OmittedValue.lean`: `IsQStarlike.zetaSchwarzMap_ne_q_div_two_sub`, `IsQStarlike.norm_deriv_zetaSchwarzMap_zero_lt_one`, and genuine analytic inhabitants `qKoebeFun` ($a_2 = 2/(2 - q) \ne 0$) and `qOddStarlikeFun` ($a_2 = 0, a_3 = 2/((2 - q)(1 + q)) \ne 0$).
  - `Determinants.lean`, `ToeplitzBounds.lean`, & `ComplexBounds.lean`: `norm_taylorCoeffZero_two_lt_one_sub_sq_of_omits`, strict `<` and `not_exists_*` non-attainment theorems across Section 4, and `IsQStarlike.norm_taylorCoeffZero_lt_prod` / `not_exists_isQStarlike_norm_taylorCoeffZero_eq_prod` for Corollary 5.4.

### 2. Factor $(1 + q)^2$ Placed in Numerator Instead of Denominator in Equation (11) / Lemma 2.4

- **Source location**: Section 2, Lemma 2.4 (`q_starlike_functions0809.tex:193-223`) and Equation (11) (`q_starlike_functions0809.tex:196`); repeated at Section 4, Theorem 4.2 proof (`q_starlike_functions0809.tex:423`).
- **Note**: Equation (11) states
  $$c = -b_1 - \frac{(1 + q + q^2)(1 - b_1^2)(1 + q)^2}{b_1}$$
  with $(1 + q)^2$ in the numerator, and claims $Y(a, b, c) = \frac{(1 - q) b_1}{(1 + q)(1 - b_1^2)} + \frac{1 + q + q^2}{b_1 (1 - b_1^2)(1 + q)^2}$. Evaluating $\lvert a + b z + c z^2 \rvert + 1 - \lvert z \rvert^2$ at $z = -1$ already yields $-a + b - c$, which strictly exceeds the stated right-hand side by $\frac{(1 + q + q^2)(1 - b_1^2)((1 + q)^4 - 1)}{b_1(1 + q)^2} > 0$ for every $q \in (0, 1)$ and $b_1 \in (0, 1)$. Moving $(1 + q)^2$ to the denominator,
  $$c = -b_1 - \frac{(1 + q + q^2)(1 - b_1^2)}{b_1 (1 + q)^2},$$
  matches the quadratic substitution from $H_2^{(2)}$ and recovers the stated formula for $Y(a, b, c)$. (In the same Theorem 4.2 proof, `q_starlike_functions0809.tex:396` writes $+2b_1^2$ for $-2b_1^2$, lines `418-419` omit the prefactor $\frac{4}{q^2(1 + q + q^2)}$ before factoring out $b_1(1 - b_1^2)$, and line `433` writes $4 b_1 (1 - q)$ in place of $4 b_1^2 (1 - q)$.)
- **Lean counterexamples & repaired statements**:
  - `Determinants.lean`: `not_ohnoSugawaY_eq_paper_lemmaY2`, concrete witness `not_ohnoSugawaY_paper_lemmaY2_half` ($q = 1/2, b_1 = 1/2$), repaired evaluation `ohnoSugawaY_qStarlike_hankel_eq`, and `qStarlike_norm_taylorSeqHankelDet_two_two_lt_of_coeff_two_ne_zero`.

### 3. Exponent Typo $4/q^4$ vs. Sharp $4/q^2$ for $\lvert T_2^{(2)} \rvert$ in Theorem 4.3

- **Source location**: Section 4, Theorem 4.3 (`q_starlike_functions0809.tex:467`) and proof Equation (23) (`q_starlike_functions0809.tex:482`).
- **Note**: Theorem 4.3 states
  $$\lvert T_2^{(2)} \rvert = \lvert a_2^2 - a_3^2 \rvert \le \frac{4}{q^4} + \frac{4(2 + q)^2}{q^4 (1 + q)^2}$$
  and asserts sharpness. Since Theorem 3.1 bounds $\lvert a_2 \rvert < \frac{2}{q}$, squaring gives $\lvert a_2 \rvert^2 < \frac{4}{q^2}$ rather than $\frac{4}{q^4}$. For every $q \in (0, 1)$, the strictly sharper bound $\frac{4}{q^2} + \frac{4(2 + q)^2}{q^4(1 + q)^2}$ holds (`<` on $S_q^*$) and is smaller than the stated right-hand side by $\frac{4(1 - q^2)}{q^4} > 0$, so the stated bound is valid as a strict upper bound but cannot be sharp.
- **Note on Theorem 4.5 ($a_2 = 0$)**: When $a_2 = 0$, $T_2^{(3)} = 2 a_4 a_3^2$ also satisfies the sharper estimate $\lvert T_2^{(3)} \rvert < \frac{16}{q^3 (1 + q)^2 (1 + q + q^2)}$ (`qStarlike_norm_toeplitz_two_three_sharp_of_coeff_two_eq_zero`), in addition to the triangle-inequality bound stated in Theorem 4.5.
- **Lean counterexamples & repaired statements**:
  - `ToeplitzBounds.lean`: `qStarlike_norm_taylorSeqSymmToeplitzDet_two_two_lt`, `qStarlike_toeplitz_two_two_gap`, `qStarlike_norm_taylorSeqSymmToeplitzDet_two_two_lt_paper`, and `not_exists_isQStarlike_norm_toeplitz_two_two_eq`.

### 4. Non-Vanishing Guard $[n]_\zeta \ne 1$, $\zeta \ne 0$, $|\zeta| \le 1$, and Modulus Bars in Section 5

- **Source location**: Section 5, Theorem 5.1 (`q_starlike_functions0809.tex:589-624`), Theorem 5.2 (`q_starlike_functions0809.tex:627-631`), and Theorem 5.3 (`q_starlike_functions0809.tex:661-666`).
- **Note**:
  1. Theorem 5.1 divides by $\lvert [n]_\zeta - 1 \rvert^2$ under only $\lvert \zeta \rvert \le 1$ and $\alpha \in [0, 1)$. However, $[n]_\zeta = 1$ occurs inside $\lvert \zeta \rvert \le 1$, both at $\zeta = 0$ (where $[n]_0 = 1$ for all $n \ge 1$) and at roots of unity such as $\zeta = -1$ (where $[3]_{-1} = 1$). For any $\alpha \in [0, 1)$ and $M > 0$, $f(z) = z \exp(M z) \in S_0^*(\alpha)$ ($n = 2$) and $f(z) = z \exp(M z^2) \in S_{-1}^*(\alpha)$ ($n = 3$) achieve $\lvert a_n \rvert = M$ while $[n]_\zeta = 1$, making the divided bound fail (in the denominator-cleared form `mul_norm_taylorCoeffZero_sq_le`, both sides vanish when $[n]_\zeta = 1$ for $n = 2$).
  2. Theorems 5.2 and 5.3 require explicit $\lvert \zeta \rvert \le 1$ (from $S_\zeta^*(\alpha)$) and $\zeta \ne 0$ hypotheses: at $\zeta = 0$, $\Re([k]_0) = 1 > \alpha$ holds for every $k \ge 1$ while $[n]_0 - 1 = 0$, so $z \exp(M z) \in S_0^*(\alpha)$ again gives arbitrarily large $\lvert a_2 \rvert = M$ while satisfying $\Re([k]_0) > \alpha$ for all $k \ge 1$. (Theorem 5.2 also holds for all $\alpha \in [0, 1)$, slightly generalizing the paper's $\alpha \in (0, 1)$.)
  3. Equation (36) in Theorem 5.3 writes $\lvert a_n \rvert \le \prod_{k=2}^n \frac{(1 - 2\alpha) + [k - 1]_\zeta}{[k]_\zeta - 1}$ without modulus bars around each complex factor; for non-real $\zeta$, modulus bars $\left\lvert \frac{(1 - 2\alpha) + [k - 1]_\zeta}{[k]_\zeta - 1} \right\rvert$ are required.
- **Lean counterexamples & repaired statements**:
  - `ComplexBounds.lean`: `IsZetaStarlikeOfOrder.mul_norm_taylorCoeffZero_sq_le` (unconditional cleared-denominator form), `IsZetaStarlikeOfOrder.norm_taylorCoeffZero_sq_le_div` (guarded with `QAnalogue.qInt ζ n ≠ 1`), `counterexample_clunie_div_zero`, `counterexample_clunie_div_neg_one`, `qInt_ne_one_of_re_gt`, `IsZetaStarlikeOfOrder.sum_zetaClunieWeight_div_le_prod`, and `IsZetaStarlikeOfOrder.norm_taylorCoeffZero_le_prod`.

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake env .lake/build/bin/module-system 'Papers.arxiv_2508_03223'`
