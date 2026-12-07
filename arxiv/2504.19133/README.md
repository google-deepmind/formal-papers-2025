# Formalization of `arXiv:2504.19133`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: *The Bohr's phenomenon involving multiple Schwarz functions*
**Authors**: Vasudevarao Allu, Raju Biswas, and Rajib Mandal (*J. Math. Anal. Appl.*, DOI: `10.1016/j.jmaa.2025.129965`)
**Source**: `P10_Allu-Biswas-Mandal.tex`
**Umbrella module**: `Papers/arxiv-2504.19133.lean` (`Papers.arxiv_2504_19133`)

## Formalization Notes

Paper: *The Bohr's phenomenon involving multiple Schwarz functions* (Vasudevarao Allu, Raju Biswas, Rajib Mandal)
Staged source: `P10_Allu-Biswas-Mandal.tex`

All six main theorems (Theorems 3.1–3.6), all three background theorems (Theorems A, B, C), and all three Section 2 lemmas (Lemmas 2.1, 2.2, 2.3) hold as stated under standard Lean axioms (following the paper's standard convention $\mathbb{N} = \{1, 2, \dots\}$ for Schwarz orders $m, p, k \in \mathbb{N}$ and truncation orders $N \in \mathbb{N}$). One mathematical error in **Remark 3.5(i)** is shown not to hold as stated by compiling Lean counterexamples and repaired sharply below, alongside two harmless cross-reference/notation typos in prose remarks.

---

### Note 1 — Remark 3.5(i): False Asymptotic Limit $R_{4,m,1} \to 1/2$ and False Truncated Majorant Bound at $r = 1/2$ for $N \ge 2$

1. **Exact source location**:
   `P10_Allu-Biswas-Mandal.tex`, Section 3, Remark 3.5(i), lines 495–497:
   > (i) Setting $k=1$, $m\to\infty$ with $\omega_m(z)=z^m$ in Theorem 3.5, we see that $R_{4,m,k}\to 1/2$. Hence, we have $\sum_{n=0}^N |a_n|z^n\leq 1$ for $r\leq 1/2$ and $N\geq 1$, which is the classical Rogosinski inequality.

2. **Mathematical analysis and counterexample**:
   In Theorem 3.5, for $N \ge 1$, $m \ge 1$, and $k = 1$, the sharp radius $R_{4,N,m,1} \in (0, 1)$ is the unique positive root in $(0, 1)$ of
   $$\sum_{n=1}^N \frac{r^n}{(1 - r^m)^{n-1}(1 - r^{2m})} = \frac{1}{2}.$$
   Letting $m \to \infty$ on $(0, 1)$ sends $r^m \to 0$, so the limiting equation is
   $$\sum_{n=1}^N r^n = \frac{1}{2} \iff 3r - 2r^{N+1} - 1 = 0,$$
   whose unique root $r_N^* \in (0, 1)$ (`Papers.arxiv_2504_19133.bohrRogosinskiCoeffRadius N`) equals $1/2$ **only when $N = 1$**. For $N = 2$, $r_2^* = (\sqrt{3} - 1)/2 \approx 0.366025 < 1/2$, and for every $N \ge 2$, $r_N^* \in (1/3, 1/2)$ because $\sum_{n=1}^N (1/2)^n = 1 - 2^{-N} \ge 3/4 > 1/2$.

   Moreover, taking $z = r \in [0, 1)$, $\omega_1(z) = z$, and $\omega_m(z) = z^m \to 0$ in Theorem 3.5 yields the **truncated Bohr majorant** $|a_0| + \sum_{n=1}^N |a_n| r^n = \sum_{n=0}^N |a_n| r^n \le 1$ (note also the minor notation typo `z^n` for `r^n` in lines 497–498), rather than Rogosinski's partial-sum modulus inequality $\left|\sum_{n=0}^{N-1} a_n z^n\right| < 1$. For every $N \ge 2$, the truncated majorant inequality $\sum_{n=0}^N |a_n| r^n \le 1$ is **false** at $r = 1/2$: taking the disk automorphism
   $$f(z) = \frac{2/3 - z}{1 - (2/3)z} \in \mathcal{B}, \qquad a_0 = \frac{2}{3}, \quad |a_1| = \frac{5}{9}, \quad |a_2| = \frac{10}{27},$$
   already the first three terms at $r = 1/2$ satisfy
   $$\sum_{n=0}^2 |a_n| \left(\frac{1}{2}\right)^n = \frac{2}{3} + \frac{5}{9}\cdot\frac{1}{2} + \frac{10}{27}\cdot\frac{1}{4} = \frac{28}{27} > 1.$$

3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2504_19133.not_tendsto_improvedRogosinskiRadius_one_half_of_two_le` (`Papers/arxiv_2504_19133/Roots.lean`): proves that for every $N \ge 2$, $R_{4,N,m,1}$ does **not** converge to $1/2$ as $m \to \infty$.
   - `Papers.arxiv_2504_19133.not_forall_isDiskSchur_sum_norm_taylorCoeffZero_le_one_at_one_half` (`Papers/arxiv_2504_19133/ImprovedBohr.lean`): proves via $f = \widetilde{m}_{2/3}$ that for every $N \ge 2$, $\neg \forall f \in \mathcal{B},\ \sum_{n=0}^N |a_n|(1/2)^n \le 1$.

4. **Sharp amended theorems**:
   - `Papers.arxiv_2504_19133.tendsto_improvedRogosinskiRadius_atTop_m` and `Papers.arxiv_2504_19133.tendsto_improvedRogosinskiRadius_one_atTop_m` (`Papers/arxiv_2504_19133/Roots.lean`): proves $\lim_{m \to \infty} R_{4,N,m,1} = r_N^*$ for all $N \ge 1$, with $r_1^* = 1/2$ and $r_2^* = (\sqrt{3} - 1)/2$.
   - `Papers.arxiv_2504_19133.sum_norm_taylorCoeffZero_le_one_of_le_bohrRogosinskiCoeffRadius`, `Papers.arxiv_2504_19133.sum_norm_taylorCoeffZero_one_le_one`, and `Papers.arxiv_2504_19133.exists_isDiskSchur_one_lt_sum_norm_taylorCoeffZero` (`Papers/arxiv_2504_19133/ImprovedBohr.lean`): deduces from the $m \to \infty$ limit of Theorem 3.5 that $\sum_{n=0}^N |a_n| r^n \le 1$ holds for all $f \in \mathcal{B}$ on $[0, r_N^*]$ (giving $[0, 1/2]$ at $N = 1$), and proves that $r_N^*$ is sharp for every $N \ge 1$.
   - The genuine classical Rogosinski inequality $\left|\sum_{n=0}^{N-1} a_n z^n\right| < 1$ on $|z| < 1/2$ (and sharpness of $1/2$) is proved unconditionally in `Complex.norm_taylorPartialSum_lt_one` (`PaperLib/Analysis/Complex/BohrPhenomenon/BohrRadius.lean`) and re-exported in `Papers.arxiv_2504_19133.classical_rogosinski_inequality` (`Papers/arxiv_2504_19133/Lemmas.lean`).

---

### Minor Prose Cross-Reference Notes (No Statement Changes Required)

- **Remark 3.2(iii) (`P10_Allu-Biswas-Mandal.tex`, line 280)**: writes `Theorem C` instead of `Theorem B` when specializing Theorem 3.2 at $m = p = k = 1$ and $\omega_1(z) = z$; formalized as `Papers.arxiv_2504_19133.theoB_refined_bohr_sq` (`Papers/arxiv_2504_19133/RefinedBohr.lean`).
- **Remark 3.6 (`P10_Allu-Biswas-Mandal.tex`, line 532)**: writes `Theorem 3.4` instead of `Theorem 3.6` when specializing Theorem 3.6 at $k = m = 1$ and $\omega_1(z) = z$; formalized as `Papers.arxiv_2504_19133.improved_bohr_sq_inequality_id` (`Papers/arxiv_2504_19133/ImprovedBohr.lean`).

## Source & Attribution

- **Title**: *The Bohr's Phenomenon involving multiple Schwarz functions*
- **Author(s)**: Vasudevarao Allu, Raju Biswas, Rajib Mandal
- **Copyright**: Copyright © 2025 Vasudevarao Allu, Raju Biswas, Rajib Mandal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.19133 (`arXiv:2504.19133v1`); DOI: https://doi.org/10.1016/j.jmaa.2025.129965; J. Math. Anal. Appl. 553 (2026), 129965
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Layer 3 (`PaperLib`) Infrastructure Added

- `PaperLib/Analysis/Complex/BohrPhenomenon` (Bohr phenomenon infrastructure)
- `PaperLib/Analysis/Complex/BohrPhenomenon.lean`
  - `PaperLib/Analysis/Complex/BohrPhenomenon/Basic.lean`: `Complex.IsDiskSchur`, bridge to `Complex.IsBoundedHolomorphicOn` and `Complex.BoundedHolomorphicAlg.supNorm`, strict maximum modulus dichotomy, `Complex.diskMoebiusAdd` and `Complex.diskMoebiusSub`, Pick's invariant Schwarz lemma, higher-order Schwarz lemma, Wiener's inequality, and Dai–Pan's higher-order Schwarz–Pick inequality.
  - `PaperLib/Analysis/Complex/BohrPhenomenon/CarlsonCoefficient.lean`: Schur's finite Toeplitz contraction, Carlson's odd and even coefficient inequalities with Möbius sharpness, and Liu–Liu–Ponnusamy's refined Bohr tail inequality.
  - `PaperLib/Analysis/Complex/BohrPhenomenon/BohrRadius.lean`: `Complex.bohrMajorantSum`, `Complex.taylorPartialSum`, `Complex.bohrRogosinskiSum`, `Complex.diskDirichletArea`, classical Bohr inequality (`1 / 3` sharp), Szegő–Rogosinski cosine kernel and classical Rogosinski inequality (`1 / 2` sharp), and planar Dirichlet area Parseval and univalent image-area identities.

## Layer 4 (`Papers/arxiv-2504.19133/`) Module Map

| Source section / item | Lean module | Key declarations (`Papers.arxiv_2504_19133`) |
|:--- |:--- |:--- |
| Section 1: $\mathcal{B}_m$ & witnesses | `Defs.lean` | `IsSchwarzOrder`, `isSchwarzOrder_monomial`, `schwarzBlaschke`, `isSchwarzOrder_schwarzBlaschke`, `not_exists_const_mul_pow_eqOn_schwarzBlaschke` |
| Section 1: Classical Bohr (1.1), Rogosinski, $R_N^f$, $S_r$ | `Lemmas.lean` | `classical_bohr_inequality`, `classical_bohr_sharp`, `strict_maximum_principle_unit_disk`, `classical_rogosinski_inequality`, `classical_rogosinski_sharp`, `norm_partialSum_le_bohrRogosinskiSum`, `planar_dirichlet_area_parseval_and_univalent` |
| Section 1: Theorems A, B, C | `RefinedBohr.lean`, `AreaBohr.lean` | `theoA_refined_bohr`, `theoA_refined_bohr_sharp`, `theoB_refined_bohr_sq`, `theoB_refined_bohr_sq_sharp`, `theoC_area_bohr`, `theoC_area_bohr_radius_sharp`, `theoC_area_bohr_weight_sharp` |
| Section 2: Lemmas 2.1, 2.2, 2.3 | `Lemmas.lean` | `pick_schwarz_lemma`, `dai_pan_and_wiener_lemma`, `liu_liu_ponnusamy_tail_lemma` |
| Section 3: Critical radii, auxiliary roots, Table 1–4 closed forms, Remark 3.5 limits | `Roots.lean` | `bohrAuxRootOne`, `refinedBohrRadius`, `bohrAuxRootTwo`, `refinedBohrSqRadius`, `areaBohrRadius`, `areaBohrWeight`, `improvedBohrRadius`, `improvedRogosinskiRadius`, `bohrRogosinskiCoeffRadius`, `improvedBohrSqRadius`, `tendsto_improvedRogosinskiRadius_atTop_m`, `not_tendsto_improvedRogosinskiRadius_one_half_of_two_le`, `tendsto_improvedRogosinskiRadius_prod_atTop` |
| Section 3: Theorem 3.1, Theorem 3.2, Remarks 3.1 & 3.2 | `RefinedBohr.lean` | `refined_bohr_inequality`, `refined_bohr_sharp`, `refined_bohr_inequality_pm_id`, `refined_bohr_inequality_one_id`, `refined_bohr_sq_inequality`, `refined_bohr_sq_sharp`, `refined_bohr_sq_inequality_pm_id`, `refined_bohr_sq_inequality_one_id` |
| Section 3: Theorem 3.3, Remark 3.3, Table 3, joint witness | `AreaBohr.lean` | `area_bohr_inequality`, `area_bohr_radius_sharp`, `area_bohr_weight_sharp`, `area_bohr_equal_order`, `area_bohr_table3_two_one`, `area_bohr_table3_one_two`, `area_bohr_table3_two_two`, `area_bohr_table3_one_three`, `area_bohr_table3_two_three`, `exists_joint_nondegenerate_witness` |
| Section 3: Theorem 3.4, Theorem 3.5, Theorem 3.6, Remarks 3.4–3.6 & Formalization notes | `ImprovedBohr.lean` | `improved_bohr_inequality`, `improved_bohr_sharp`, `improved_bohr_inequality_id`, `improved_rogosinski_inequality`, `improved_rogosinski_sharp`, `not_forall_isDiskSchur_sum_norm_taylorCoeffZero_le_one_at_one_half`, `sum_norm_taylorCoeffZero_le_one_of_le_bohrRogosinskiCoeffRadius`, `exists_isDiskSchur_one_lt_sum_norm_taylorCoeffZero`, `tsum_norm_taylorCoeffZero_le_one_of_le_one_third`, `improved_bohr_sq_inequality`, `improved_bohr_sq_sharp`, `improved_bohr_sq_inequality_id` |
