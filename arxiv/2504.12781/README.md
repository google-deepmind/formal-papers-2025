# Hexagonal and $k$-hexagonal graph's normalized Laplacian spectrum and applications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical and typographical discrepancies encountered in the compiled LaTeX source (`main.tex`) of Hao Li, Xinyi Chen, and Hao Liu, *"Hexagonal and $k$-hexagonal graph's normalized Laplacian spectrum and applications"* (`arXiv:2504.12781`), together with the repaired Lean statements and compiling counterexamples in [`NumericalAndErrata.lean`](Papers/arxiv_2504_12781/NumericalAndErrata.lean).

---

### 1. Missing Factor $k$ in the One-Step Recurrence of Theorem 3.5 (`main.tex:1149`)

- **Location**: Section 3.2, Theorem 3.5 (`main.tex:1149–1153`).
- **Printed statement**:
  $$Kf'(H_n^k(G)) = \frac{5(5k+1)^2}{k+5} Kf'(H_{n-1}^k(G)) - \frac{16k(5k+1)^n}{k+5} E_0^k N_0^k + \left[\frac{64}{5(k+5)}(5k+1)^n + \frac{16k(5k+21)}{5(k+5)}(5k+1)^{2n-1}\right](E_0^k)^2 + \frac{8(5k^2-23k)}{k+5}(5k+1)^{n-1}E_0^k.$$
- **Note**: The coefficient of $(5k+1)^n (E_0^k)^2$ omits a factor of $k$ in the numerator, printing $\frac{64}{5(k+5)}$ instead of $\frac{64k}{5(k+5)}$. At $k = 1$, $\frac{64}{5(1+5)} \cdot 6^n = \frac{32}{15} \cdot 6^n = \frac{64}{5} \cdot 6^{n-1}$ still matches Theorem 3.2 (`main.tex:953`), so the missing factor $k$ manifests for $k \ge 2$ and against the closed form in Eq. (3.8) (`main.tex:1158`), which contains the correct factor $64k\mu / (5(k+5))$.
- **Formalization & Counterexample**:
  - Repaired recurrence: `theo46_multiplicativeDegreeKirchhoff_rec` (`Applications.lean`).
  - Compiling counterexample: `erratum_theo46_top_fin_two_counterexample` (`NumericalAndErrata.lean`) evaluates $G = K_2 = (\top : \mathrm{SimpleGraph}\ (\mathrm{Fin}\ 2))$ at $k = 2, n = 1$, showing $Kf'(H^2_1(K_2)) = 2157/7$ whereas the printed recurrence produces $10081/35 \ne 2157/7$.

---

### 2. Duplicate Reciprocal Term in Eq. (3.1) (`main.tex:873`)

- **Location**: Section 3.1, Eq. (3.1) (`main.tex:872–874`).
- **Printed statement**:
  $$\frac{1}{f_1(\sigma)} + \frac{1}{f_2(\sigma)} + \frac{1}{f_2(\sigma)} = \frac{5+4\sigma}{\sigma}.$$
- **Note**: The third summand duplicates $\frac{1}{f_2(\sigma)}$ instead of $\frac{1}{f_3(\sigma)}$ for the three roots $0 < f_1(\sigma) < f_2(\sigma) < f_3(\sigma)$ of $4\lambda^3 - (10+2\sigma)\lambda^2 + (5+4\sigma)\lambda - \sigma = 0$. Because $0 < f_2(\sigma) < f_3(\sigma)$, replacing $f_3(\sigma)^{-1}$ by $f_2(\sigma)^{-1}$ strictly increases the sum for every $\sigma > 0$.
- **Formalization & Counterexample**:
  - Repaired Vieta identity: `vieta_fiberCubic` (`SpectrumPoly.lean`).
  - Compiling counterexample: `erratum_eq27_strict_lt_of_mem` and `erratum_eq27_cycleGraph_four_witness` (`NumericalAndErrata.lean`) instantiate the connected bipartite graph $C_4 = \mathrm{cycleGraph}\ 4$ at its normalized Laplacian eigenvalue $\sigma = 1$, proving $f_0^{-1} + f_1^{-1} + f_1^{-1} > (5 + 4 \cdot 1)/1 = 9$.

---

### 3. Omitted Factor $\lambda$ in the Proof-Step Formula for $\varphi(\lambda)$ (`main.tex:694`)

- **Location**: Section 2.2, Proof of Theorem 2.3, line `main.tex:694`.
- **Printed expression**:
  $$\varphi(\lambda) = (16k+16)\lambda^5 - (80k+64)\lambda^4 + (140k+84)\lambda^3 - (100k+40)\lambda^2 + (25k+5).$$
- **Note**: The linear variable $\lambda$ is omitted from the last term $(25k+5)\lambda$. Without $\lambda$, $\varphi(0) = 25k + 5 \ne 0$ for all $k \in \mathbb{N}$, contradicting $\sigma = \varphi(0)/(\mathrm{Det}(0) + k) = 0$ at $\lambda = 0$ (`main.tex:704`).
- **Formalization & Counterexample**:
  - Repaired polynomial definition: `phiPoly` (`SpectrumPoly.lean`).
  - Compiling counterexample: `erratum_phi_proof_step_typo` (`NumericalAndErrata.lean`) proves `(phiPoly k).eval 0 = 0` while the printed expression evaluates at $\lambda = 0$ to $25k + 5 \ne 0$ and $(25k + 5)/(k + 5) \ne 0$.

---

### 4. Numerical Discrepancies in Section 4 Tables 1–3 (`main.tex:1316–1366`)

- **Location**: Section 4, Table 1 (`main.tex:1321–1336`), Table 2 (`main.tex:1338–1353`), and Table 3 (`main.tex:1355–1366`) for $H_0 = H^2_0 = C_6$.
- **Note**:
  1. For the 6-cycle $C_6$ ($N_0 = 6, E_0 = 6$), the normalized Laplacian spectrum is $\{0, 1/2, 1/2, 3/2, 3/2, 2\}$, giving exact invariants
     $$K(C_6) = 2 + 2 + \frac{2}{3} + \frac{2}{3} + \frac{1}{2} = \frac{35}{6} \approx 5.8333, \qquad Kf'(C_6) = 12 \cdot \frac{35}{6} = 70, \qquad \tau(C_6) = 6.$$
     Tables 1 and 2 instead list $K(H_0) = K(H^2_0) = 0.89$ ($\approx 8/9$, which violates the Palacios–Renom lower bound $(N_0 - 1)^2 / N_0 = 25/6 \approx 4.1667 \le K(C_6)$) and $Kf'(H_0) = Kf'(H^2_0) = 10.67$ ($\approx 12 \cdot 8/9 = 32/3$), propagating the shifted base value through $n = 1, \dots, 8$:
     - $H_1(C_6)$: exact $K = 403/6 \approx 67.17$, $Kf' = 4836$ (Tables 1–2 list $42.44$ and $3056$).
     - $H_2(C_6)$: exact $K = 3491/6 \approx 581.83$, $Kf' = 251352$ (Tables 1–2 list $458.22$ and $197952$).
     - $H^2_1(C_6)$: exact $K = 58567/462 \approx 126.77$, $Kf' = 117134/7 \approx 16733.43$ (Tables 1–2 list $87.92$ and $11605.33$).
     - $H^2_2(C_6)$: exact $K = 6232753/3234 \approx 1927.26$, $Kf' = 137120566/49 \approx 2798378.90$ (Tables 1–2 list $1622.01$ and $2355164.95$).
  2. In Table 3 (`main.tex:1362–1363`), the exact spanning-tree counts for $C_6$ ($N_0 = 6, E_0 = 6, \tau(C_6) = 6$) are:
     - $\tau(H_1(C_6)) = 5^1 \cdot 6^5 \cdot 6 = 233280$ (Table 3 prints $241943$).
     - $\tau(H_2(C_6)) = 5^8 \cdot 6^{35} = 671512031151727574620569600000000 \approx 6.71512031151728 \times 10^{32}$ (Table 3 prints $6.71512031151729 \times 10^{32}$).
     - $\tau(H^2_1(C_6)) = 7^5 \cdot 5^7 \cdot 6 = 7878281250$ (Table 3 prints $8426691368$).
     - $\tau(H^2_2(C_6)) = 7^{58} \cdot 5^{86} \cdot 6 \approx 8.04003508846168 \times 10^{109}$ (Table 3 prints $8.04003508846179 \times 10^{109}$).
- **Formalization & Counterexample**:
  - Exact Section 4 values: `normLapSpectrum_cycleGraph_six`, `section4_base_cycleGraph_six`, `section4_hexagonal_one_values`, `section4_hexagonal_two_values`, `section4_two_hexagonal_one_values`, and `section4_two_hexagonal_two_values` (`NumericalAndErrata.lean`).
  - Compiling discrepancy witness: `erratum_section4_tables_discrepancies` (`NumericalAndErrata.lean`).

---

### 5. Minor Prose and Typographical Notes

- **Theorem 3.1 (`main.tex:912`)**: The introductory sentence reads *"The Kemeny's constant $K(H_{n-1}(G))$ of $H_n(G)$"* instead of $K(H_n(G))$; the displayed equations immediately below (`main.tex:915, 921`) state $K(H_n(G))$ properly.
- **Section 3.2 (`main.tex:1031`)**: The sentence reads *"Let $f_1(\sigma), f_2(\sigma), f_3(\sigma), f_4(\sigma)$, and $f_5(\sigma)$ be the three roots of Eq. (2.20)"* instead of *"the five roots"*.
- **Theorem 3.5 proof (`main.tex:1168`)**: Writes $Kf'(H_n^k(G)) = 2E_n \cdot K(H_n^k(G))$ omitting the superscript $k$ on $E_n^k$.
- **Standing nontriviality hypothesis (`main.tex:157`)**: The normalized Laplacian spectrum indexing $0 = \lambda_1 < \lambda_2 \le \cdots \le \lambda_N \le 2$ implicitly assumes $N \ge 2$ (`[Nontrivial V]`), since for $N = 1$ there is no second eigenvalue $\lambda_2$ and $E_0 = 0$.

## Source & Attribution

- **Title**: *Hexagonal and k-hexagonal graph's normalized Laplacian spectrum and applications*
- **Author(s)**: Hao Li, Xinyi Chen, Hao Liu
- **Copyright**: Copyright © 2025 Hao Li, Xinyi Chen, Hao Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.12781 (`arXiv:2504.12781v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all definitions, algebraic and spectral derivations, application formulas, and numerical checks in Sections 1–4 of `arXiv:2504.12781` (`main.tex`), proved completely without `sorry` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) over `Mathlib`, `TauCeti`, and `PaperLib` carriers (`SimpleGraph`, `SimpleGraph.normLapMatrix`, `SimpleGraph.kemenyConstant`, `SimpleGraph.multiplicativeDegreeKirchhoff`, `SimpleGraph.SpanningTree`, and `Polynomial`).

### Domain & Standing Hypotheses

- Throughout the paper (`main.tex:157`, `main.tex:222`), the base graph $G$ is a finite simple connected graph with normalized Laplacian spectrum $0 = \lambda_1 < \lambda_2 \le \cdots \le \lambda_N \le 2$, which requires at least two vertices (`[Nontrivial V]`, i.e., $N_0 \ge 2$ and $E_0 \ge 1$). This nontriviality hypothesis is stated explicitly in the spectral and spanning-tree theorems.
- The iterated normalized Laplacian spectral characterizations (`theo1_normLapSpectrum` and `theo2_normLapSpectrum`) hold for every iteration step $1 \le n$ (`hn : 1 ≤ n`).
- In the hexagonal case ($k = 1$, $n = 1$), when $G$ is a tree ($E_0 - N_0 + 1 = 0$) or a non-bipartite unicyclic graph ($E_0 - N_0 = 0$), the corresponding fixed eigenvalues $(5 \pm \sqrt{5})/4$ or $(3 \pm \sqrt{5})/4$ have multiplicity $0$ in the characteristic polynomial factorization; the multiset and multiplicity formulas hold unconditionally with multiplicity $0$.

## Module Structure

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv-2504.12781/Defs.lean`](Papers/arxiv_2504_12781/Defs.lean) | Section 2 (`main.tex:225–246`) | `hexGraph`, `hexagonalGraph`, `iterHexGraph`, `iterHexagonalGraph`, `degree_hexGraph_inl`, `degree_hexGraph_inr`, `hexEdgeEquiv`, `hexGraph_connected_iff`, `hexGraph_isBipartite_iff`, `iterHexGraph_connected_iff`, `iterHexGraph_isBipartite_iff` |
| [`Papers/arxiv-2504.12781/OrderSize.lean`](Papers/arxiv_2504_12781/OrderSize.lean) | Section 2 (`main.tex:241–246`), Section 3 (`main.tex:1009, 1275`) | `card_edgeFinset_iterHexGraph`, `five_mul_card_hexVertIter`, `card_hexVertIter_real`, `prod_degree_hexGraph`, `prod_degree_iterHexGraph_succ`, `card_sub_one_le_mul_card_edgeFinset_iterHexGraph`, `card_le_mul_card_edgeFinset_iterHexGraph_of_not_isBipartite` |
| [`Papers/arxiv-2504.12781/SpectrumPoly.lean`](Papers/arxiv_2504_12781/SpectrumPoly.lean) | Sections 2–3 (Eqs. (2.1), (2.20), (3.1), (3.6), (3.13)) | `detPoly`, `q5Poly`, `q3Poly`, `phiPoly`, `fiberPoly`, `fiberCubic`, `r0Poly`, `r2Poly`, `detPoly_eq`, `fiberPoly_one_eq`, `exists_roots_fiberCubic`, `exists_roots_fiberPoly`, `vieta_fiberCubic`, `vieta_fiberPoly` |
| [`Papers/arxiv-2504.12781/Spectrum.lean`](Papers/arxiv_2504_12781/Spectrum.lean) | Section 2 (Theorems 2.2–2.3), Section 3.3 (`k = 1` reduction) | `normLapSpectrum`, `normLapMult`, `charpoly_hexGraph_mul`, `normLapSpectrum_hexGraph`, `theo1_normLapSpectrum`, `theo2_normLapSpectrum`, `normLapSpectrum_iterHexGraph_one_succ_eq_theo1` |
| [`Papers/arxiv-2504.12781/Applications.lean`](Papers/arxiv_2504_12781/Applications.lean) | Section 3 (Theorems 3.1–3.6, Eqs. (3.2)–(3.3), (3.7)–(3.10)) | `kemenyConstant_hexGraph`, `multiplicativeDegreeKirchhoff_hexGraph`, `card_spanningTree_hexGraph_nat`, `theo43_kemenyConstant_rec`, `theo43_kemenyConstant_closed`, `theo42_multiplicativeDegreeKirchhoff_rec`, `eq29_multiplicativeDegreeKirchhoff_closed`, `thm404_card_spanningTree_rec_nat`, `thm404_card_spanningTree_closed`, `theo45_kemenyConstant_rec`, `theo45_kemenyConstant_closed`, `theo46_multiplicativeDegreeKirchhoff_rec`, `eq46_multiplicativeDegreeKirchhoff_closed`, `theo48_card_spanningTree_rec_nat`, `theo48_card_spanningTree_closed`, `applications_top_fin_two_witness`, `applications_top_fin_three_witness` |
| [`Papers/arxiv-2504.12781/NumericalAndErrata.lean`](Papers/arxiv_2504_12781/NumericalAndErrata.lean) | Eqs. (2.1), (2.20), (3.13), Section 4 (`C_6` experiment), and formalization notes counterexamples | `eq18_iff_fiberCubic_eval`, `eq19_iff_fiberPoly_eval`, `eq60_iff_fiberPoly_one_eval`, `cycleGraphSixIsoHexGraph`, `normLapSpectrum_cycleGraph_six`, `section4_base_cycleGraph_six`, `section4_hexagonal_one_values`, `section4_hexagonal_two_values`, `section4_two_hexagonal_one_values`, `section4_two_hexagonal_two_values`, `erratum_eq27_cycleGraph_four_witness`, `erratum_theo46_top_fin_two_counterexample`, `erratum_phi_proof_step_typo`, `erratum_section4_tables_discrepancies` |
| [`Papers/arxiv-2504.12781.lean`](Papers/arxiv_2504_12781/) | Umbrella module re-exporting all six submodules | — |
