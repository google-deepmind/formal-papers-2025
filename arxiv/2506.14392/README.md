# Formalization of `arXiv:2506.14392v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ivan Gadjev, Parvan Parvanov, and Rumen Uluchev, *"Higher Order Approximation of Continuous Functions by a Modified Meyer-König and Zeller-Type Operator"* (`arXiv:2506.14392v1`).

## Source & Attribution

- **Title**: *Higher Order Approximation of Continuous Functions by a Modified Meyer-König and Zeller-Type Operator*
- **Author(s)**: Ivan Gadjev, Parvan Parvanov, Rumen Uluchev
- **Copyright**: Copyright © 2025 Ivan Gadjev, Parvan Parvanov, Rumen Uluchev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.14392 (`arXiv:2506.14392v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For bounded continuous functions $f \in C[0, 1)$, the paper studies the modified Meyer-König and Zeller genuine Durrmeyer-type operator $\widetilde{M}_n$, defined via $\widetilde{M}_n f = M_n f - \frac{1}{n} \widetilde{D} M_n f$, where $\widetilde{D} g(x) = x(1-x)^2 g''(x)$ is the second-order weighted differential operator. By transferring estimates to the modified Baskakov-type operator $\widetilde{V}_n$ on $[0, \infty)$ through the bijective transformation $(\mathcal{T} F)(x) = (1-x) F(x/(1-x))$, the authors establish direct and strong converse inequalities of type B characterizing the rate of uniform approximation $\|\widetilde{M}_n f - f\|$ in terms of the fourth-order K-functional

$$K(f, t) = \inf \bigl\{ \|f - g\| + t \|\widetilde{D}^2 g\| : g \in W^2_0(\varphi)[0, 1),\, \widetilde{D} g \in W^2(\varphi)[0, 1) \bigr\}.$$

## Module Structure

All public declarations live inside `namespace Papers.arxiv_2506_14392` across the ten modules below:

| Module | Contents |
|---|---|
| `Papers/arxiv_2506_14392/Defs.lean` | Carrier `CB01`, weights $\varphi, \psi, w$, differential operators $\widetilde{D}, \widetilde{\mathcal{D}}$, transform $\mathcal{T}$, Sobolev spaces $W^2(\varphi), W^2_0(\varphi), W^2(w\psi)$, K-functional $K(f, t)$, MKZ and Baskakov bases/operators, and sequences $\lambda(n), \theta(n)$. |
| `Papers/arxiv_2506_14392/Transform.lean` | Section 2 bijective equivalence of Sobolev spaces and intertwining of operators and norms under $\mathcal{T}$ (Propositions 2.1–2.5). |
| `Papers/arxiv_2506_14392/BaskakovBasisBasic.lean` | Section 4 Baskakov basis recurrences, derivatives, differential identities (Proposition 4.1(a)–(b), together with the $x = 0$ counterexample and $x \to 0^+$ limit), and moment vanishing identity (Proposition 4.2). |
| `Papers/arxiv_2506_14392/BaskakovBasis.lean` | Section 4/5/6 weighted $\ell^1$ kernel bounds for $\widetilde{\mathcal{P}}_{n,k}$ (eq. (5.4)) and $\widetilde{\mathcal{D}}\widetilde{\mathcal{P}}_{n,k}$ (eqs. (6.5)–(6.9)). |
| `Papers/arxiv_2506_14392/MKZBasic.lean` | Section 3 Durrmeyer coefficient moments and recurrences, MKZ basis identities and termwise differentiability, and Korovkin convergence $M_s g \to g$. |
| `Papers/arxiv_2506_14392/MKZSobolev.lean` | Section 3 polynomial growth of Durrmeyer coefficients, logarithmic growth and integrability in $W^2(\varphi)$, and integration by parts for $u_{n,m}(\widetilde{D} g)$. |
| `Papers/arxiv_2506_14392/MKZOperators.lean` | Section 3 Propositions 3.1(a)–(f) and 3.2(a)–(e), concavity preservation $M_n f \le f$, continuous linear maps `mkzGSCLM`, `modMKZGSCLM`, `wDMkzGSCLM`, `wDModMKZGSCLM`, and $W^2_0(\varphi)$ regularity of iterates. |
| `Papers/arxiv_2506_14392/DirectTheorem.lean` | Section 5 bounds on $\lambda(n)$ and $\theta(n)$, operator norm $\|\widetilde{M}_n\| \le \sqrt{6}$ (Lemma 5.1), Jackson-type estimate (Lemma 5.2), K-functional properties, and the direct inequality (Theorem 1.1). |
| `Papers/arxiv_2506_14392/ConverseCounterexample.lean` | Counterexample (`voronovskaya_counterexample_without_inW2Phi`) showing that Lemma 6.1 eq. (6.1) fails for every $n \ge 1$ if $\widetilde{D}^2 f \in W^2(\varphi)[0, 1)$ is omitted. |
| `Papers/arxiv_2506_14392/ConverseTheorem.lean` | Section 6 Voronovskaya-type inequality (Lemma 6.1), Bernstein-type inequality (Lemma 6.2), strong converse inequality (Theorem 1.2), K-functional equivalence (Remark 1.1), and non-vacuity witness `nonvacuity_witness_sq`. |

## Main Results & Source Correspondence

Source file: `2025-06-17-ArXiv-MKZ-GS-IG-PP-RU.tex` (`arXiv:2506.14392v1`).

| Paper Result | Lean Declaration (`Papers.arxiv_2506_14392.*`) | Module |
|---|---|---|
| Theorem 1.1 (Direct inequality) | `theorem_1_1` | `DirectTheorem.lean` |
| Theorem 1.2 (Strong converse inequality) | `theorem_1_2`, `theorem_1_2_explicit` | `ConverseTheorem.lean` |
| Remark 1.1 (K-functional equivalence) | `remark_1_1` | `ConverseTheorem.lean` |
| Proposition 2.1 ($\mathcal{T}$ bijection & isometry) | `transformTEquivW2_bijective`, `essSupIco_wD_transformT`, `essSupIci_weightW_wcD_transformTInv` | `Transform.lean` |
| Proposition 2.2 ($M_n^{[MKZ]} = \mathcal{T} \circ \mathcal{B}_n \circ \mathcal{T}^{-1}$) | `mkzOp_eq_transformT_baskakovOp`, `summable_mkzOp_iff_baskakovOp` | `Transform.lean` |
| Proposition 2.3 ($M_n = \mathcal{T} \circ V_n \circ \mathcal{T}^{-1}$) | `mkzGSOp_eq_transformT_baskakovGSOp`, `summable_mkzGSOp_iff_baskakovGSOp` | `Transform.lean` |
| Proposition 2.4 ($\widetilde{M}_n = \mathcal{T} \circ \widetilde{V}_n \circ \mathcal{T}^{-1}$) | `modMKZGSOp_eq_transformT_modBaskakovGSOp`, `summable_modMKZGSOp_iff_modBaskakovGSOp` | `Transform.lean` |
| Proposition 2.5 (Weighted norm identities) | `supNormIco_eq_supNormIci_weightW_transformTInv`, `supNormIco_modMKZGSOp_eq`, `supNormIco_wD_modMKZGSOp_eq` | `Transform.lean` |
| Proposition 3.1(a)–(f) & concavity | `mkzGSOp_sub_succ`, `wD_mkzGSOp_eq`, `mkzGSCLM_comm`, `norm_mkzGSCLM_eq_one`, `supNormIco_wD_mkzGSOp_le`, `essSupIco_wD_mkzGSOp_le`, `supNormIco_mkzGSOp_sub_le`, `mkzGSOp_le_of_concaveOn` | `MKZOperators.lean` |
| Proposition 3.2(a)–(e) | `modMKZGSOp_eq_mkzGSOp_sub`, `wD_modMKZGSOp_eq`, `mkzGSOp_modMKZGSOp_comm`, `modMKZGSOp_comm`, `tendsto_modMKZGSOp_sub_zero` | `MKZOperators.lean` |
| Proposition 4.1(a)–(b) | `wcD_baskakovBasis_eq`, `baskakovPhi_eq`, `hasSum_baskakovPhi`, `baskakovPhi_ne_at_zero`, `tendsto_baskakovPhi_nhdsGT_zero` | `BaskakovBasisBasic.lean` |
| Proposition 4.2 | `tsum_baskakovT_mul_sub_eq_zero` | `BaskakovBasisBasic.lean` |
| Lemma 5.1 ($\|\widetilde{M}_n\| \le \sqrt{6}$) | `abs_weightW_mul_modBaskakovGSOp_le`, `abs_modMKZGSOp_le`, `norm_modMKZGSCLM_le` | `DirectTheorem.lean` |
| Lemma 5.2 (Jackson inequality) | `abs_modMKZGSOp_sub_le_inv_sq`, `supNormIco_modMKZGSOp_sub_le`, `norm_modMKZGSCLM_sub_le` | `DirectTheorem.lean` |
| Lemma 6.1 (Voronovskaya inequality) | `abs_voronovskaya_le`, `supNormIco_voronovskaya_le`, `norm_voronovskaya_le` | `ConverseTheorem.lean` |
| Lemma 6.1 hypothesis necessity | `voronovskaya_counterexample_without_inW2Phi` | `ConverseCounterexample.lean` |
| Lemma 6.2 (Bernstein inequality) | `abs_wD_modMKZGSOp_le`, `norm_wDModMKZGSCLM_apply_le`, `norm_wDModMKZGSCLM_le` | `ConverseTheorem.lean` |
| Non-vacuity witness | `nonvacuity_witness_sq` | `ConverseTheorem.lean` |

## Scope & Non-Vacuity

- Every theorem, proposition, lemma, and remark in `arXiv:2506.14392v1` is formalized and proved without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The non-vacuity theorem `nonvacuity_witness_sq` exhibits a nontrivial function $f(x) = x^2 \in C[0, 1)$ with $\|f\| = 1$, $f, \widetilde{D} f \in W^2_0(\varphi)$, $\widetilde{D}^2 f \in W^2(\varphi)$, and $\widetilde{D}^2 f(1/2) = -1/4$, witnessing that all joint regularity hypotheses of Lemmas 5.2 and 6.1 and Theorems 1.1 and 1.2 are simultaneously satisfiable.
- See `## Formalization Notes` below for boundary repairs and implicit regularity conventions.

## Formalization Notes

- **Domain sharpening in Proposition 4.1(b) (`2025-06-17-ArXiv-MKZ-GS-IG-PP-RU.tex:576-594`)**: The source manuscript states Proposition 4.1 for all $x \in [0, \infty)$, while eq. (4.3) (`2025-06-17-ArXiv-MKZ-GS-IG-PP-RU.tex:563-566`) defines $T_{n,k}(x)$ with division by $x$ for $k \ge 2$ and $\mathcal{P}_{n,k}(0) = \delta_{k,0}$. Under any finite totalization at $x = 0$ with $T_{n,0}(0) = 0$, $\Phi_n(\alpha)(0) = \alpha^2$ (`baskakovPhi_at_zero`), whereas $\alpha^2 + 2 + 2/n > \alpha^2$ for every $n \ge 1$ (`baskakovPhi_ne_at_zero`, `not_forall_nonneg_baskakovPhi_eq`). Accordingly, `hasSum_baskakovPhi` and `baskakovPhi_eq` take `0 < x`, supplemented by the right-hand limit $\lim_{x \to 0^+} \Phi_n(\alpha)(x) = \alpha^2 + 2 + 2/n$ (`tendsto_baskakovPhi_nhdsGT_zero`). Meanwhile `wcD_baskakovBasis_eq` (Proposition 4.1(a)) and `tsum_baskakovT_mul_sub_eq_zero` (Proposition 4.2) hold on all of $0 \le x$, and downstream kernel and norm estimates (`BaskakovBasis.lean`, Lemmas 5.1 and 6.2) handle $x = 0$ separately by direct evaluation.
- **Explicit regularity hypothesis in Lemma 6.1 (`2025-06-17-ArXiv-MKZ-GS-IG-PP-RU.tex:757-784`)**: The source statement of Lemma 6.1 asks only for $f, \widetilde{D} f \in W^2_0(\varphi)[0, 1)$ and $\widetilde{D}^3 f \in L_\infty[0, 1)$, while its proof (`2025-06-17-ArXiv-MKZ-GS-IG-PP-RU.tex:778`) applies Proposition 3.1(f) to $\widetilde{D}^2 f$, which requires $\widetilde{D}^2 f \in W^2(\varphi)[0, 1)$. Without $\widetilde{D}^2 f \in W^2(\varphi)[0, 1)$, eq. (6.1) can fail for every $n \ge 1$ (`voronovskaya_counterexample_without_inW2Phi`, constructed via a piecewise constant $\widetilde{D}^2 f$ vanishing near $0$ and $1$ with a jump at $x = 1/4$ while preserving $f, \widetilde{D} f \in W^2_0(\varphi)[0, 1)$ and $\widetilde{D}^3 f = 0$ a.e.). Thus `abs_voronovskaya_le`, `supNormIco_voronovskaya_le`, and `norm_voronovskaya_le` include `InW2Phi (wD (wD f))` explicitly; Theorem 1.2 (`2025-06-17-ArXiv-MKZ-GS-IG-PP-RU.tex:254-262`, proof at `:953-1040`) is unaffected because it applies Lemma 6.1 to $\widetilde{M}_n^3 f$, for which $\widetilde{D}^2 \widetilde{M}_n^3 f \in W^2(\varphi)[0, 1)$ holds automatically.
- **Implicit regularity and index conventions**:
  - `InW2Phi` (`W^2(\varphi)[0, 1)`, `2025-06-17-ArXiv-MKZ-GS-IG-PP-RU.tex:218`) explicitly includes `ContinuousOn g (Set.Ico 0 1)` so that pointwise evaluation at `0` (used in `u_{n,0}(g) = g(0)` and `InW2WPsi` on `[0, \infty)`) is well-defined.
  - Positive-integer indices `n \in \mathbb{N}` in the paper are formalized explicitly as `1 ≤ n` (or `2 ≤ n`, and `17 ≤ n` in `remark_1_1`, matching `2025-06-17-ArXiv-MKZ-GS-IG-PP-RU.tex:264-270`, where Remark 1.1 follows from Theorem 1.2).
