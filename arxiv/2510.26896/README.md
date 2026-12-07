# Admissible Perturbations of a Multivalued Picard Operator (`arXiv:2510.26896v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Admissible perturbations of a multivalued Picard operator: Ćirić contraction condition; fixed point and stability results*
- **Author(s)**: Cristina Gheorghe
- **Copyright**: Copyright © 2025 Cristina Gheorghe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.26896 (`arXiv:2510.26896v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, theorems, corollaries, remarks, and worked
examples in Cristina Gheorghe's preprint `arXiv:2510.26896v1` (`main.tex`),
verified under standard Lean axioms with zero `sorry`s and zero custom axioms, together with
compiling genuine-carrier counterexamples and sharp repairs for the mathematical notes documented
below.

## Module Map

- `Papers/arxiv_2510_26896.lean`: top-level umbrella importing all paper modules.
- `Papers/arxiv_2510_26896/Section1.lean`: Section 1 and Terminology & Notations — affine convex
  admissible perturbations, fixed-point and strict fixed-point invariance (`lema1`), operator
  graphs, excess and gap functionals, and the preliminary multivalued Ćirić fixed-point theorem
  (`th55`) and singleton estimate (`lemmaProof`).
- `Papers/arxiv_2510_26896/Section2.lean`: Section 2 — set-valued iterate recurrence, union
  Pompeiu–Hausdorff scaling lemmas (`l3`, `l4`), the admissible-perturbation Ćirić theorem
  (`th55tg_part1`, `th55tg_part2`, `th55tg_part3`), data dependence (`th_dde`, `thCondPicard`,
  `thCondPicard_exists`), Ulam–Hyers stability (`th_uh_explicit`, `th_uh`), well-posedness
  (`th_wp_of_iii`, `th_wp_of_ii`), Cauchy–Toeplitz convolution decay (`cauchyToeplitz_lemma`),
  Ostrowski stability (`th_ostrowski_of_ii`, `th_ostrowski_of_ii_iii`), and quasi-contraction,
  weak quasi-contraction, $\alpha$-contraction, and Ćirić–Reich–Rus specializations (`thstrongQC`,
  `remark_weakQC`, `remark_alpha_contraction`, `remark_ciric_reich_rus`,
  `remark_combined_ciric_reich_rus`).
- `Papers/arxiv_2510_26896/Section3.lean`: Section 3.1 and Remark 3.11 — Takahashi admissible
  perturbations on Takahashi convex metric spaces, specialization of the fixed-point,
  retraction–displacement, data-dependence, Ulam–Hyers stability, well-posedness, Ostrowski
  stability, and quasi-contraction theorems (`thTW_part1`–`thTW_part3`, `thTW_dde`,
  `thTW_condPicard`, `thTW_uh`, `thTW_wp`, `thTW_ostrowski`, `thTW_ostrowski_of_ii_iii`,
  `thTW_strongQC`), and an unconditional non-degenerate multivalued joint-hypothesis witness
  (`joint_condition_ii_witness`).
- `Papers/arxiv_2510_26896/Examples.lean`: worked examples from Sections 1, 2, and 3.2
  (Examples 1.8, 2.5, and 3.12) — the quadratic interval correspondence on $[-8/9, 8/9]$ (and its
  Ćirić restriction on $[-5/9, 5/9]$) and the piecewise square-root correspondence on $[1/4, 4]$
  under affine and Takahashi convex perturbations.
- `Papers/arxiv_2510_26896/Counterexamples.lean`: compiling genuine-carrier counterexamples for
  the source discrepancies documented under `## Formalization Notes` below.
- `PaperLib/Topology/FixedPoint/MultivaluedPicard.lean`: reusable library theory for
  set-valued iterates, Rus–Berinde and Takahashi admissible perturbations, extended Hausdorff
  singleton/union estimates, Cauchy–Toeplitz convolution decay, and multivalued Ćirić–Picard
  operators.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
|---|---|
| Definitions 1.1–1.2, Eq. (1.1) (`main.tex:75–88`) | `Function.IsAdmissiblePerturbMap`, `Function.admissiblePerturb` |
| Example 1.3 (affine convex perturbation, `main.tex:89–92`) | `Papers.arxiv_2510_26896.convex_affine_isAdmissiblePerturbMap`, `Papers.arxiv_2510_26896.convex_affine_admissiblePerturb_eq`, `Papers.arxiv_2510_26896.coe_image_convex_affine_admissiblePerturb` |
| Lemma 1.4 (`main.tex:93–122`) | `Papers.arxiv_2510_26896.lema1` |
| Terminology & Definitions 1.5–1.6 (`Fix`, `SFix`, `Graph`, `D`, `e`, `H`, MP, $\Psi$-MP; `main.tex:124–165`) | `Function.multivaluedFixedPoints`, `Function.strictMultivaluedFixedPoints`, `Papers.arxiv_2510_26896.operatorGraph`, `Metric.setInfDist`, `Papers.arxiv_2510_26896.excessEDist`, `Metric.IsMultivaluedPicard`, `Metric.IsPsiMultivaluedPicard` |
| Theorem 1.7 & Corollary 1.9 (`main.tex:166–188`, `main.tex:209–220`) | `Papers.arxiv_2510_26896.th55`, `Papers.arxiv_2510_26896.lemmaProof` |
| Example 1.8 (`main.tex:189–208`) | `Papers.arxiv_2510_26896.Example1Space`, `Papers.arxiv_2510_26896.example1Op`, `Papers.arxiv_2510_26896.example1Op_setValuedIter_eq`, `Papers.arxiv_2510_26896.example1Op_infDist_of_neg`, `Papers.arxiv_2510_26896.example1Op_infDist_of_nonneg`, `Papers.arxiv_2510_26896.example1Op_retraction_displacement`, `Papers.arxiv_2510_26896.example1Op_restricted_isCiric`, `Papers.arxiv_2510_26896.counterexample_example1_not_ciric` |
| Definition 2.1 & Lemmas 2.2–2.3 (`main.tex:222–264`) | `Papers.arxiv_2510_26896.setValuedIter_admissiblePerturb_succ`, `Papers.arxiv_2510_26896.l3`, `Papers.arxiv_2510_26896.l4` |
| Theorem 2.4 (`main.tex:266–327`) | `Papers.arxiv_2510_26896.th55tg_part1`, `Papers.arxiv_2510_26896.th55tg_part2`, `Papers.arxiv_2510_26896.th55tg_part3` |
| Example 2.5 (`main.tex:328–359`) | `Papers.arxiv_2510_26896.Example2Space`, `Papers.arxiv_2510_26896.example2Op`, `Papers.arxiv_2510_26896.example2Op_not_ciric`, `Papers.arxiv_2510_26896.example2PerturbMap`, `Papers.arxiv_2510_26896.example2Perturb_isCiric`, `Papers.arxiv_2510_26896.example2Op_gap_comparison`, `Papers.arxiv_2510_26896.example2Op_tendsto_setValuedIter`, `Papers.arxiv_2510_26896.counterexample_example2_no_singleton_hausdorff_ratio` |
| Definition 2.6 & Theorems 2.7–2.8 (data dependence; `main.tex:361–429`) | `Papers.arxiv_2510_26896.HasDataDependence`, `Papers.arxiv_2510_26896.th_dde`, `Papers.arxiv_2510_26896.thCondPicard`, `Papers.arxiv_2510_26896.thCondPicard_exists` |
| Definition 2.9 & Theorem 2.10 (Ulam–Hyers stability; `main.tex:431–466`) | `Papers.arxiv_2510_26896.IsUlamHyersStable`, `Papers.arxiv_2510_26896.th_uh_explicit`, `Papers.arxiv_2510_26896.th_uh` |
| Definition 2.11 & Theorem 2.12 (well-posedness; `main.tex:468–507`) | `Papers.arxiv_2510_26896.IsWellPosedStrictFixedPt`, `Papers.arxiv_2510_26896.th_wp_of_iii`, `Papers.arxiv_2510_26896.th_wp_of_ii` |
| Definition 2.13, Lemma 2.14 (Cauchy–Toeplitz), & Theorem 2.15 (Ostrowski stability; `main.tex:509–551`) | `Papers.arxiv_2510_26896.HasOstrowskiProperty`, `Papers.arxiv_2510_26896.cauchyToeplitz_lemma`, `Papers.arxiv_2510_26896.th_ostrowski_of_ii`, `Papers.arxiv_2510_26896.th_ostrowski_of_ii_iii`, `Papers.arxiv_2510_26896.counterexample_ostrowski_off_diagonal_gap` |
| Definitions 2.16 & 2.18, Theorem 2.17, & Remarks 2.19–2.22 (quasi-contractions & specializations; `main.tex:553–619`) | `Metric.IsMultivaluedQuasiContraction`, `Metric.IsWeakMultivaluedQuasiContraction`, `Papers.arxiv_2510_26896.thstrongQC`, `Papers.arxiv_2510_26896.remark_weakQC`, `Papers.arxiv_2510_26896.remark_alpha_contraction`, `Papers.arxiv_2510_26896.remark_ciric_reich_rus`, `Papers.arxiv_2510_26896.remark_combined_ciric_reich_rus`, `Papers.arxiv_2510_26896.counterexample_combined_ciric_reich_rus` |
| Definitions 3.1–3.2, Remark 3.3, Theorems 3.4–3.10, & Remark 3.11 (Takahashi perturbations; `main.tex:620–795`) | `Metric.TakahashiConvexStructure`, `Papers.arxiv_2510_26896.takahashiAdmissiblePerturb`, `Papers.arxiv_2510_26896.thTW_part1`–`Papers.arxiv_2510_26896.thTW_part3`, `Papers.arxiv_2510_26896.thTW_dde`, `Papers.arxiv_2510_26896.thTW_condPicard`, `Papers.arxiv_2510_26896.thTW_uh`, `Papers.arxiv_2510_26896.thTW_wp`, `Papers.arxiv_2510_26896.thTW_ostrowski`, `Papers.arxiv_2510_26896.thTW_ostrowski_of_ii_iii`, `Papers.arxiv_2510_26896.thTW_strongQC`, `Papers.arxiv_2510_26896.coe_image_takahashiAdmissiblePerturb_ofConvex`, `Papers.arxiv_2510_26896.counterexample_takahashi_quasiContraction_of_iii`, `Papers.arxiv_2510_26896.joint_condition_ii_witness` |
| Example 3.12 (`main.tex:796–827`) | `Papers.arxiv_2510_26896.example3Takahashi`, `Papers.arxiv_2510_26896.example3Perturb_eq`, `Papers.arxiv_2510_26896.example3Perturb_isCiric`, `Papers.arxiv_2510_26896.example3Op_gap_comparison`, `Papers.arxiv_2510_26896.counterexample_example3_no_singleton_hausdorff_ratio` |

## Formalization Notes

1. **Example 1.8 (`main.tex:190–202`, `arXiv:2510.26896v1`)**:
   - The operator $T(x) = [-x^2, x^2]$ on $X = [-8/9, 8/9]$ is not a multivalued Ćirić
     contraction for any $\alpha, \beta, \gamma \ge 0$ with $\alpha + \beta + \gamma < 1$: testing
     $(x, y) = (0, 8/9)$ gives $64/81 \le (8/9)(\alpha + \gamma)$ (i.e., $8/9 \le \alpha + \gamma$),
     and testing $(x, y) = (8/9, 7/9)$ gives $15/81 \le (1/9)\alpha + (23/81)\beta$, contradicting
     $\alpha + \beta + \gamma < 1$ (`Papers.arxiv_2510_26896.counterexample_example1_not_ciric`).
     Restricting $T$ to $[-5/9, 5/9]$ yields a genuine multivalued Ćirić contraction with
     $(\alpha, \beta, \gamma) = (3/4, 1/10, 1/10)$
     (`Papers.arxiv_2510_26896.example1Op_restricted_isCiric`,
     `Metric.isMultivaluedCiricWith_ciricSqWitnessMap`).
   - Item `(ii)` writes $T^n(x) = [-x^{2n}, x^{2n}]$ in place of the exact $n$-fold iterate
     $T^n(x) = [-x^{2^n}, x^{2^n}]$ (`Papers.arxiv_2510_26896.example1Op_setValuedIter_eq`).
   - Item `(iii)` states $D(x, T(x)) = |x - x^2|$ on $[-8/9, 0)$ and $|x + x^2|$ on $[0, 8/9]$; on
     $[-8/9, 0)$ we have $x < -x^2$ so $D(x, [-x^2, x^2]) = -x^2 - x = |x + x^2|$, whereas on
     $[0, 8/9]$ we have $x \ge x^2$ so $D(x, [-x^2, x^2]) = x - x^2 = |x - x^2|$
     (`Papers.arxiv_2510_26896.example1Op_infDist_of_neg`,
     `Papers.arxiv_2510_26896.example1Op_infDist_of_nonneg`).

2. **Examples 2.5 and 3.12 (`main.tex:350–352`, `main.tex:815–822`, `arXiv:2510.26896v1`)**:
   - In both examples (the piecewise square-root correspondence on $[1/4, 4]$ with affine parameter
     $\lambda = 3/4$ or Takahashi parameter $\lambda \in (1/2, 1)$), item `(ii)` asserts
     $H(T(x), \{1\}) \le l \, H(T_W(x), \{1\})$ for some $l \in (0, 1)$. At $x = 1/4$,
     $T(1/4) = [1, 2]$ so $H(T(1/4), \{1\}) = 1$, whereas
     $T_W(1/4) = [\frac{1}{4}\lambda + (1 - \lambda), \frac{1}{4}\lambda + 2(1 - \lambda)] =
     [1 - \frac{3}{4}\lambda, 2 - \frac{7}{4}\lambda]$ gives
     $H(T_W(1/4), \{1\}) = \frac{3}{4}\lambda \le \frac{3}{4}$ ($9/16$ when $\lambda = 3/4$), so no
     $l \in (0, 1)$ can satisfy the inequality
     (`Papers.arxiv_2510_26896.counterexample_example3_no_singleton_hausdorff_ratio`,
     `Papers.arxiv_2510_26896.counterexample_example2_no_singleton_hausdorff_ratio`). Direct
     computation shows $T^n(x) \xrightarrow{H} \{1\}$ for all $x \in [1/4, 4]$
     (`Papers.arxiv_2510_26896.example2Op_tendsto_setValuedIter`).
   - In Example 3.12 (`main.tex:815`), the condition $\alpha + \beta + \gamma < 0$ is a
     typographical slip for $\alpha + \beta + \gamma < 1$
     (`Papers.arxiv_2510_26896.example3Perturb_isCiric`).

3. **Ulam–Hyers stability (Definition 2.9, Theorem 2.10) and Ostrowski stability (Theorem 2.15) (`main.tex:431–466`, `main.tex:547`, `arXiv:2510.26896v1`)**:
   - In Definition 2.9 (`main.tex:431–436`), the inequality $d(y^*, x^*) \le \varepsilon$ omits
     the stability constant $c$ established in Theorem 2.10 (`main.tex:461–464`);
     `Papers.arxiv_2510_26896.IsUlamHyersStable` includes the existential constant $c > 0$.
   - In Theorem 2.10 (`main.tex:450`), condition `(iii)` reads
     "there exists $L > 0$ such that $D(x, T_G(x)) \le L \, D(x, T(x))$, for every $L > 0$";
     the trailing "for every $L > 0$" is a typographical slip for "for all $x \in X$" (matching
     Theorem 2.4(iii) and the proof at `main.tex:455–464`), and `Papers.arxiv_2510_26896.th_uh`
     and `Papers.arxiv_2510_26896.th_uh_explicit` formalize it for a fixed $L > 0$ and all
     $x \in X$.
   - In the proof of Theorem 2.15 (`main.tex:547`), the step
     $D(v_{n+1}, T_G(v_n)) \le L \, D(v_{n+1}, T(v_n))$ does not follow from
     $D(x, T_G(x)) \le L \, D(x, T(x))$ when $v_{n+1} \neq v_n$, as shown on $\mathbb{R}$ by
     $T(x) = \{0\}$ and $G(x, y) = \frac{1}{2}x + \frac{1}{2}y$ at $(y, x) = (0, 2)$, where
     $D(0, T_G(2)) = 1 \not\le 0 = 1 \cdot D(0, T(2))$
     (`Papers.arxiv_2510_26896.counterexample_ostrowski_off_diagonal_gap`). Nevertheless,
     Ostrowski stability holds directly from condition `(ii)` alone
     (`Papers.arxiv_2510_26896.th_ostrowski_of_ii`) as well as under both `(ii)` and `(iii)`
     (`Papers.arxiv_2510_26896.th_ostrowski_of_ii_iii`).

4. **Takahashi quasi-contraction theorem (Theorem 3.10, `main.tex:769–783`, `arXiv:2510.26896v1`)**:
   - Theorem 3.10 (`main.tex:769–783`) asserts that $T$ is a multivalued quasi-contraction under
     the hypotheses of Theorem 3.4 together with condition `(iii)`
     ($D(x, T_W(x)) \le L \, D(x, T(x))$). However, on $\mathbb{R}$ with the canonical affine
     Takahashi convex structure at $\lambda = 1/2$, the correspondence $T(x) = \{0, -2x\}$ has
     nonempty closed values, $\mathrm{SFix}(T) = \{0\}$, a $(1/2)$-contractive perturbation
     $T_W(x) = \{x/2, -x/2\}$, and satisfies condition `(iii)` with $L = 1$
     ($D(x, T_W(x)) = \frac{1}{2}|x| \le |x| \le D(x, T(x))$), yet $H(T(1), \{0\}) = 2 > l \cdot 1$
     for every $l \in (0, 1)$, so $T$ is not a multivalued quasi-contraction
     (`Papers.arxiv_2510_26896.counterexample_takahashi_quasiContraction_of_iii`). Replacing
     condition `(iii)` by condition `(ii)` ($H(T(x), \{x^*\}) \le l \, H(T_W(x), \{x^*\})$ for
     some $l \in (0, 1)$, matching Theorem 2.17 at `main.tex:557–580`) yields the repaired
     theorem `Papers.arxiv_2510_26896.thTW_strongQC`.

5. **Combined Ćirić–Reich–Rus remark (Remark 2.21, `main.tex:607–614`, `arXiv:2510.26896v1`)**:
   - In Remark 2.21 (`main.tex:607–614`), the condition $\alpha + 2\beta < 1$ omits $+ 2\gamma$: on
     $\mathbb{R}$ with $T(x) = \{x\}$, $G(x, y) = \frac{1}{2}x + \frac{1}{2}y$, and
     $(\alpha, \beta, \gamma) = (1/2, 1/8, 1/2)$, we have $\alpha + 2\beta = 3/4 < 1$ and
     $H(T_G(x), T_G(y)) = d(x, y) \le \frac{3}{2} d(x, y) = \alpha d(x, y) +
     \beta [D(x, T_G(x)) + D(y, T_G(y))] + \gamma [D(x, T_G(y)) + D(y, T_G(x))]$, yet
     $\mathrm{SFix}(T) = \mathbb{R}$ is not a singleton
     (`Papers.arxiv_2510_26896.counterexample_combined_ciric_reich_rus`). The repaired theorem
     `Papers.arxiv_2510_26896.remark_combined_ciric_reich_rus` assumes
     $\alpha + 2\beta + 2\gamma < 1$.

6. **Takahashi convexity structure codomain (Definitions 3.1–3.2, Theorems 3.4–3.10, `main.tex:622–783`, `arXiv:2510.26896v1`)**:
   - In Definitions 3.1–3.2 and Theorems 3.4, 3.5, and 3.7–3.10 (as well as the opening sentence of
     Subsection 3.2), `main.tex` writes $W : X \times X \times [0, 1] \to P_{\mathrm{cl}}(X)$,
     despite treating $W(x, y, \lambda)$ throughout as a single element of $X$ (writing
     $d(u, W(x, y, \lambda)) \le \lambda d(u, x) + (1 - \lambda) d(u, y)$, $W(x, x, \lambda) = x$,
     and $T_W(x) = \{W(x, y, \lambda) : y \in T(x)\}$, and writing the single-valued signature
     $W : X \times X \times [0, 1] \to X$ in Theorem 3.6). Following Takahashi (1970) and
     Theorem 3.6, the formalization models $W$ via the single-valued
     `Metric.TakahashiConvexStructure` and lifts it pointwise to sets via
     `Papers.arxiv_2510_26896.takahashiAdmissiblePerturb`.
