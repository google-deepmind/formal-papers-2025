# Convexity of the Berezin range of operators on $\mathcal{H}_\gamma(\mathbb{D})$ (`arXiv:2505.24495v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This note logs discrepancies and tacit domain conventions identified in `main.tex`
(`arXiv:2505.24495v1`) together with verified disproofs and statement repairs in
`Papers.arxiv_2505_24495` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Theorem 3.4 — boundedness, compactness, and range cases (`main.tex:408-418`, `450`, `1033`)**:
   - For $0 < \gamma < 1$ and $a \in \mathbb{D} \setminus \{0\}$, the weight sequence
     $\beta_n(\gamma) = \frac{n!\,\Gamma(\gamma)}{\Gamma(n + \gamma)}$ diverges to $+\infty$
     (`tendsto_hγWeight_atTop_atTop`). Consequently, no bounded linear operator on
     $\mathcal{H}_\gamma(\mathbb{D})$ realizes the eigenvalues $|a|^2 \beta_n(\gamma)$ on $z^n$ or
     has Berezin range $[0, \infty)$ (`thm_3_4_unbounded_disproof`), even though the formal
     Berezin kernel $|a|^2 |\lambda|^2 (1 - |\lambda|^2)^{\gamma - 1}$ sweeps $[0, \infty)$
     (`thm_3_4_kernel_range`).
   - For $\gamma = 1$ and $a \ne 0$, the partial sums converge in the strong operator topology to
     the bounded self-adjoint operator $T_1(a) = |a|^2 (I - P_0)$ with Berezin range
     $[0, |a|^2)$, but $T_1(a)$ is not compact (`thm_3_4_gamma_one_not_compact`), contrary to the
     statement's assumption that $T$ is compact.
   - For $a = 0 \in \mathbb{D}$ and $\gamma \le 1$, the operator is $0$ with Berezin range $\{0\}$,
     disagreeing with $[0, 0) = \emptyset$ ($\gamma = 1$) and $[0, \infty)$ ($0 < \gamma < 1$)
     (`thm_3_4_zero_coeff_disproof`).
   - For $\gamma > 1$, $\sum_{n=1}^\infty \| \langle \cdot, a z^n \rangle a z^n \|$ diverges when
     $1 < \gamma \le 2$, yet the orthogonal partial sums converge in operator norm to the compact
     self-adjoint diagonal operator `T_gt1` with Berezin range
     $[0, |a|^2 (\gamma - 1)^{\gamma - 1} / \gamma^\gamma]$ (`thm_3_4_compact_op_of_one_lt`,
     repaired for $\gamma = 2$ in `remark_3_4_bergman`).
   - Typographical slips: `main.tex:450` writes $0 < \lambda < 1$ instead of $0 < \gamma < 1$,
     and Table 1 (`main.tex:1033`) writes $0 < \gamma \le 1$ instead of $0 < \gamma < 1$.

2. **Example 3.2 — normalization of orthogonal projection onto $\mathbb{C} z^k$ (`main.tex:671-686`)**:
   - The paper writes $P f = (k + 1)\langle f, z^k \rangle z^k$ and asserts $\|P\| = 1$ as a
     projection on $\mathcal{H}_\gamma(\mathbb{D})$. Since $\|z^k\|^2 = \beta_k(\gamma)$, this
     holds only for $\gamma = 2$ or $k = 0$; at $\gamma = 1, k = 1$, $\|P\| = 2 \ne 1$ and
     $P^2 \ne P$ (`example_3_2_disproof`). Its Berezin range remains convex
     (`example_3_2_paper_berezinRange`), and the true orthogonal projection is
     `trueOrthoProjMonomial γ k` $= \beta_k(\gamma)^{-1} \langle \cdot, z^k \rangle z^k$
     (`example_3_2_repaired`).

3. **Theorem 3.7, Case 2, Remark 3.9, and Example 3.3 — open vs. closed disc and conjugation (`main.tex:715-804`)**:
   - Throughout Section 3.2 (`main.tex:893, 900, 911`), $\mathbb{D}_r$ denotes the open disc of
     radius $r$. For $m \ne n$, Theorem 3.7 (`main.tex:719`), Remark 3.9 (`main.tex:786-787`), and
     Example 3.3 (`main.tex:803`) claim $\mathrm{Ber}(T) = \mathbb{D}_R$ where
     $R = \left(\frac{2\gamma}{m+n+2\gamma}\right)^\gamma \left(\frac{m+n}{m+n+2\gamma}\right)^{(m+n)/2}$.
     Because $R$ is attained at $|\lambda| = \sqrt{\frac{m+n}{m+n+2\gamma}} \in (0, 1)$, $R$
     belongs to $\mathrm{Ber}(T)$ (`thm_3_7_open_disc_disproof`, `example_L802_disproof`), and the
     exact range is the closed disc `Metric.closedBall 0 R` (`thm_3_7_ne`, `thm_3_7`,
     `remark_3_7_hardy_bergman`, `example_L802_repaired`). The proof at `main.tex:748` also
     overstates that every radius $0 \le \rho < 1$ occurs, whereas only $0 \le \rho \le R$ is
     attained.
   - In Case 2 ($m > n$, `main.tex:766`), $\widetilde{T}(\lambda)$ is written as
     $(1 - |\lambda|^2)^\gamma |\lambda|^{2n} \lambda^{m-n}$ instead of
     $(1 - |\lambda|^2)^\gamma |\lambda|^{2n} \overline{\lambda}^{m-n}$
     (`berezinTransform_rankOneOp_monomial_gt`, `thm_3_7_case2_formula_disproof`).

4. **Finite-rank remark for polynomial multipliers (`main.tex:854`)**:
   - `main.tex:854` asserts that if $\varphi(z) = a_0 + a_1 z + \dots + a_n z^n$ ($a_n \ne 0$),
     then $M_\varphi$ is a finite-rank operator. In fact, every nonzero polynomial multiplier
     $M_p$ is injective on $\mathcal{H}_\gamma(\mathbb{D})$ and has infinite-dimensional range
     (`not_finiteDimensional_range_monomial`, `not_finiteDimensional_range_polynomial`).

5. **Corollary 3.8 and minor formula/table typos (`main.tex:983-988`, `269`, `378`, `455`, `963`, `970`, `1058`)**:
   - Line 985 defines the disc automorphism $\phi(z) = \zeta \frac{\alpha - z}{1 - \overline{\alpha}z}$
     with $\alpha \in \mathbb{D}, \zeta \in \mathbb{D}$ (typo for $|\zeta| = 1$) and Corollary 3.8
     asserts $\mathrm{Ber}(M_\phi) = \mathbb{D}$. For $\zeta \in \mathbb{D}$ (for instance
     $\zeta = 1/2$), the range is $\mathbb{D}_{1/2} \ne \mathbb{D}$ (`cor_3_8_typo_disproof`); it
     is $\mathbb{D}$ when $|\zeta| = 1$ (`cor_3_8`) and $\mathbb{D}_{|\zeta|}$ for general
     $\zeta \ne 0$ (`remark_blaschke_scaled`).
   - Minor typos formalized with their intended mathematical formulas: `main.tex:269` omits $z$ in
     $\langle f, z \rangle z$; `main.tex:378` omits $a_i$ in Remark 3.5; `main.tex:455` omits
     $\sum_{n=1}^\infty$ in Remark 3.6; `main.tex:963` writes $\alpha_k \ne 0$ for $\alpha_k = 0$
     in Definition 3.1 (`finiteBlaschkeProductPaper`); `main.tex:970` writes $B(z) = 1$ for
     $|B(z)| = 1$ on $\mathbb{T}$; and Table 2 (`main.tex:1058`) writes $\mathbb{D}_\zeta$ for
     $\mathbb{D}_{|\zeta|}$.

6. **Implicit non-degeneracy and positivity conventions (Lemma 2.1, Theorem 3.2, Corollaries 3.4–3.6, and Theorem 3.9)**:
   - In Lemma 2.1 (`lemma_2_1`, `lemma_2_1_on`), normalizing the reproducing kernel $k_x$ requires
     the implicit non-vanishing hypothesis $k_x \ne 0$ for all $x$ in the domain.
   - In Theorem 3.2 (`thm_3_2`), the paper's convention $\mathbb{N} = \{1, 2, \dots\}$ is made
     explicit via $n \ge 1$; at $n = 0$, the Berezin range of $f \mapsto \langle f, 1 \rangle 1$ is
     $(0, 1]$ rather than $[0, 1]$ (`thm_3_2_zero`).
   - In Corollaries 3.4–3.6 (`cor_3_4`, `cor_3_5`, `cor_3_6`), the disc-range formulas
     $\mathrm{Ber}(M_{z^n}) = \mathbb{D}$, $\mathrm{Ber}(M_{A z^n}) = \mathbb{D}_{|A|}$, and
     $\mathrm{Ber}(M_{A z^n + B}) = B + \mathbb{D}_{|A|}$ hold under the tacit non-degeneracy
     hypotheses $n \ge 1$ and (for Corollaries 3.5–3.6) $A \ne 0$. When $n = 0$, the multipliers
     are constant and have singleton Berezin ranges $\{1\}$, $\{A\}$, and $\{A + B\}$
     (`cor_3_4_zero_disproof`); when $A = 0$, the Berezin ranges are $\{0\}$ and $\{B\}$ rather
     than the empty open disc $\mathbb{D}_0 = \emptyset$ (`cor_3_5_degenerate_disproof`,
     `cor_3_6_degenerate_disproof`).
   - In Theorem 3.9 (`thm_3_9`, `thm_3_9_paper`), surjectivity of a finite Blaschke product $B$
     onto $\mathbb{D}$—and hence $\mathrm{Ber}(M_B) = \mathbb{D}$—requires total degree $\ge 1$. A
     degree-$0$ Blaschke product is a unimodular constant $c$ with $|c| = 1$, whose multiplier has
     singleton Berezin range $\{c\} \ne \mathbb{D}$ (`thm_3_9_deg_zero_disproof`).

## Source & Attribution

- **Title**: *Convexity of the Berezin range of operators on $\mathcal{H}_\gamma(\mathbb{D})$*
- **Author(s)**: Sandip Kumar Maiti, Satyajit Sahoo, Gorachand Chakraborty
- **Copyright**: Copyright © 2025 Sandip Kumar Maiti, Satyajit Sahoo, Gorachand Chakraborty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.24495 (`arXiv:2505.24495v1`); arXiv `math.FA` (submitted 2025-05-30)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Canonical Carriers

This formalization covers `main.tex` (`arXiv:2505.24495v1`, original language: English) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture axioms. All declarations live inside `namespace Papers.arxiv_2505_24495` and build directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` types:

- Weighted Hardy space $\mathcal{H}_\gamma(\mathbb{D})$: `Complex.WeightedHardySpace (hγWeight γ)` with reproducing kernel `Complex.WeightedHardySpace.reproducingKernel` and `RKHS` instance `Complex.WeightedHardySpace.rkhs`.
- Classical Hardy ($\gamma = 1$) and Bergman ($\gamma = 2$) bridges: linear isometric equivalences `hγOneEquiv` to `TauCeti.HardySpace` (with conjugated Berezin range equality `berezinRange_hγOneEquiv_conj` to `TauCeti.HardySpace.berezinRange`) and `hγTwoEquiv` to `Complex.DiskBergmanSpace 2`.
- Multipliers and Blaschke products: `Complex.IsWeightedMultiplier`, `Complex.WeightedHardySpace.multiplierCLM`, `RKHS.IsMultiplier`, `RKHS.multiplierOp`, `Complex.blaschkeFactor`, and `Complex.blaschkeProduct`.

## Module Map

| File | Contents |
|:--- |:--- |
| [Papers/arxiv_2505_24495.lean](Papers/arxiv_2505_24495/) | Root export umbrella for all four modules |
| [Papers/arxiv_2505_24495/Defs.lean](Papers/arxiv_2505_24495/Defs.lean) | General RKHS Berezin calculus, Lemma 2.1, $\mathcal{H}_\gamma(\mathbb{D})$ weight/kernel, Hardy/Bergman bridges |
| [Papers/arxiv_2505_24495/RankOnePowers.lean](Papers/arxiv_2505_24495/RankOnePowers.lean) | Theorems 3.1, 3.2, 3.7; Corollaries 3.2–3.3; Examples 3.2–3.3; Remarks 3.1–3.4, 3.8–3.10; statement repairs |
| [Papers/arxiv_2505_24495/FiniteRankGeneral.lean](Papers/arxiv_2505_24495/FiniteRankGeneral.lean) | Theorems 3.3–3.6; Corollary 3.1; Example 3.1; Remarks 3.5–3.6; infinite-series disproofs & repairs |
| [Papers/arxiv_2505_24495/MultipliersBlaschke.lean](Papers/arxiv_2505_24495/MultipliersBlaschke.lean) | Theorem 3.8–3.9; Definition 3.1; Corollaries 3.4–3.8; Remarks 3.11–3.12; polynomial/Blaschke multipliers |
| [Formalization Notes](#formalization-notes) | Source discrepancies, disproofs, and sharp statement repairs |

## Paper-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| Berezin transform/range/radius (`118-130`) | `rkhsBerezinTransform`, `rkhsBerezinRangeOn`, `rkhsBerezinRadiusOn`, `berezinTransform`, `berezinRange`, `berezinRadius`, `berezinRange_subset_numericalRange`, `berezinRadius_le_numericalRadius`, `berezinRadius_le_opNorm` | In `Defs.lean`; both general RKHS and `WeightedHardySpace` |
| $\mathcal{H}_\gamma(\mathbb{D})$ kernel & norm (`144-157`) | `hγWeight`, `instIsDiscWeightHGamma`, `weightedKernelSeries_hγWeight`, `reproducingKernel_hγWeight_apply`, `norm_reproducingKernel_hγWeight_sq`, `hγOneEquiv`, `hγTwoEquiv` | Bridges $\gamma = 1$ to `TauCeti.HardySpace` and $\gamma = 2$ to `Complex.DiskBergmanSpace 2` |
| Lemma 2.1 (`213-215`, Cowen–Felder Prop. 3.2) | `lemma_2_1_on`, `lemma_2_1` | Proved on general scalar `RKHS` |
| Theorem 3.1 (`245-247`) | `berezinTransform_rankOneOp_monomial_one`, `thm_3_1` | Exact interval $[0, \gamma^\gamma/(1+\gamma)^{1+\gamma}]$ |
| Remarks 3.1–3.2 (`265-270`) | `remark_3_1_hardy_bergman`, `remark_3_1_monotone_and_limits` | $\gamma=1,2$, strict anti-monotonicity, limits $1$ and $0$ |
| Theorem 3.2 (`301-303`) | `berezinTransform_rankOneOp_monomial_same`, `thm_3_2`, `thm_3_2_zero` | Exact for $n \ge 1$; `thm_3_2_zero` covers $(0,1]$ at $n=0$ |
| Remarks 3.3–3.4 (`321-326`) | `remark_3_2_hardy_bergman`, `remark_3_2_monotone_and_limit` | $\gamma=1,2$, strict anti-monotonicity, $\gamma \to \infty$ limit |
| Theorem 3.3 (`356-358`) & Remark 3.5 (`377-379`) | `finiteMonomialSumOp`, `berezinTransform_finiteMonomialSumOp`, `thm_3_3`, `remark_3_3_hardy_bergman` | Interval $[0, M]$ and Hardy/Bergman cases |
| Theorem 3.4 (`408-418`) & Remark 3.6 (`454-456`) | `geomRankOneKernelBerezin`, `hasSum_berezinTransform_geomRankOne`, `thm_3_4_kernel_range`, `thm_3_4_unbounded_disproof`, `T₁`, `thm_3_4_gamma_one_not_compact`, `thm_3_4_zero_coeff_disproof`, `T_gt1`, `thm_3_4_compact_op_of_one_lt`, `remark_3_4_bergman` | Disproofs for $0 < \gamma < 1$ and non-compactness at $\gamma = 1$; operator-norm limit & repair for $\gamma > 1$ (see `## Formalization Notes`) |
| Theorem 3.5 (`486-488`) | `selfAdjointFiniteRankOp`, `berezinTransform_selfAdjointFiniteRankOp`, `thm_3_5` | Convexity for arbitrary finite sums $\sum \langle \cdot, g_i \rangle g_i$ |
| Theorem 3.6 (`535-537`) & Corollary 3.1 (`564-566`) | `generalFiniteRankOp`, `berezinTransform_generalFiniteRankOp_conj`, `thm_3_6`, `cor_3_1` | Real Taylor coefficients give conjugation symmetry and real-part membership |
| Example 3.1 (`574-611`) | `example_3_1_op`, `berezinTransform_example_3_1_op`, `example_3_1_not_convex` | Disproves convexity at $\gamma = 1/10$ |
| Remark 3.7 (`612-614`) & Figures 1–13 | — | Python numerical visualizations of Berezin ranges; non-convexity at $\gamma = 1/10$ is formally proved in `example_3_1_not_convex` |
| Example 3.2 (`671-686`) | `paperProjApprox`, `opNorm_paperProjApprox`, `example_3_2_disproof`, `example_3_2_paper_berezinRange`, `trueOrthoProjMonomial`, `example_3_2_repaired` | Disproves norm-1/projection claim outside $\gamma=2, k=0$ and repairs via $\beta_k(\gamma)^{-1}$ (see `## Formalization Notes`) |
| Theorem 3.7 (`715-724`) | `diffPowerRadius`, `berezinTransform_rankOneOp_monomial_lt`, `berezinTransform_rankOneOp_monomial_gt`, `thm_3_7_case2_formula_disproof`, `thm_3_7_open_disc_disproof`, `thm_3_7_ne`, `thm_3_7` | Disproves open-disc claim & conjugation sign typo; proves closed disc $\overline{B}(0, R)$ (see `## Formalization Notes`) |
| Remarks 3.8–3.10 (`782-789, 811-813`) | `remark_3_7_symmetry`, `remark_3_7_hardy_bergman`, `remark_L811_limit` | $(m,n)$-symmetry, closed-disc $\gamma=1,2$ cases, $\gamma \to \infty$ limit |
| Corollaries 3.2–3.3 (`790-801`) | `cor_3_2`, `cor_3_3` | Conjugation symmetry and $\mathrm{Re}(\widetilde{T}(\lambda)) \in \mathrm{Ber}(T)$ |
| Example 3.3 (`802-804`) | `example_L802_disproof`, `example_L802_repaired` | Closed disc of radius $25\sqrt{5}/216$ at $\gamma = 1/2, m=2, n=3$ |
| Polynomial finite-rank remark (`854`) | `not_finiteDimensional_range_monomial`, `not_finiteDimensional_range_polynomial` | Disproves finite-rank claim for all nonzero polynomials (see `## Formalization Notes`) |
| Theorem 3.8 (`855-857`) & Remark 3.11 (`878-880`) | `thm_3_8_isDiscWeight`, `thm_3_8`, `isWeightedMultiplier_to_rkhs`, `rkhs_multiplierOp_eq_multiplierCLM` | Multiplier range $\varphi(\mathbb{D})$ on all weighted Hardy spaces |
| Corollaries 3.4–3.6 (`881-912`) | `cor_3_4`, `cor_3_4_zero_disproof`, `cor_3_5`, `cor_3_5_degenerate_disproof`, `cor_3_6`, `cor_3_6_degenerate_disproof` | $M_{z^n}$, $M_{A z^n}$, $M_{A z^n + B}$ (for $n \ge 1, A \ne 0$) and degenerate cases |
| Remark 3.12 (`942-944`) & Corollary 3.7 (`945-947`) | `remark_nonconvex_real_poly`, `cor_3_7` | Real polynomial non-convexity ($z^2+2z+1$) and conjugation symmetry |
| Definition 3.1 (`959-964`), Theorem 3.9 (`966-979`), Corollary 3.8 (`983-989`) | `finiteBlaschkeProductPaper`, `finiteBlaschkeProductPaper_eq_blaschkeProduct`, `isWeightedMultiplier_finiteBlaschkeProductPaper`, `blaschkeProduct_image_ball`, `thm_3_9`, `thm_3_9_paper`, `thm_3_9_deg_zero_disproof`, `cor_3_8`, `cor_3_8_typo_disproof`, `remark_blaschke_scaled` | Proves all polynomials and finite Blaschke products are weighted multipliers on $\mathcal{H}_\gamma(\mathbb{D})$ for all $\gamma > 0$, plus FTA surjectivity and $\zeta$-typo repair |
| Tables 1–2 (`1021-1063`) | `table_1_scaled_monomial` (and collected results in `RankOnePowers.lean`, `FiniteRankGeneral.lean`, `MultipliersBlaschke.lean`) | Summary of all rank-one and multiplier Berezin ranges (typo repairs in `## Formalization Notes`) |

## Scope & Verification

All Lean 4 proofs in `Papers.arxiv_2505_24495` use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Figures 1–13 and the informal Python plot remarks (Remark 3.7 and caption heuristics) are numerical illustrations rather than formal claims, and the five statement discrepancies in `main.tex` are formally refuted and repaired as documented in [Formalization Notes](#formalization-notes).
