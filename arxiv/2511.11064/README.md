# Differential Operators, Multiple Schwarz Functions, and the Bohr Radius of Stable Harmonic Maps (`arXiv:2511.11064`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sujoy Majumder, Nabadwip Sarkar, and Molla Basir Ahamed, *"Differential Operators, Multiple Schwarz Functions, and the Bohr Radius of Stable Harmonic Maps"* (`arXiv:2511.11064`, submitted 2025-11-14).

## Source & Attribution

- **Title**: *Differential Operators, Multiple Schwarz Functions, and the Bohr Radius of Stable Harmonic Maps*
- **Author(s)**: Sujoy Majumder, Nabadwip Sarkar, Molla Basir Ahamed
- **Copyright**: Copyright © 2025 Sujoy Majumder, Nabadwip Sarkar, Molla Basir Ahamed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.11064 (`arXiv:2511.11064v1`); arXiv math.CV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All formal definitions, lemmas, theorems, sharpness statements, and specialized remarks from Sections 2–5 of `Majumder.tex` are formalized in Lean 4 on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, together with source repairs and formal counterexamples documented in [Formalization Notes](#formalization-notes).

- **Repairs and Source Notes**:
  - Minor local statement discrepancies in Section 2 (Lemma 2.2 sharpness at $n = 0$), Tables 3.2 and 3.4 (printed decimals `0.386900` and `0.618300` vs. Figure 3.2 `0.286900` and Figure 3.4 `0.618000`), Section 4 (`Theorem 4.1` convex vs. univalent growth denominator, `Theorem 4.1`/`4.2` display typos for $F_\lambda^{\mathscr{D}}$, $D^2 f$ series sign, and `Theorems 4.3`–`4.4` tail index $N$ vs. $n = 2$ and omitted $\omega_p \in \mathcal{B}_p$), and Section 5 (sign of the Jacobian $J_{Df}$, $\mathcal{S}_H^0 \setminus \mathrm{SHU}$ via the harmonic Koebe map, and $k \ge 1$ finite polynomial $P_k$ vs. $\sum_{i=1}^\infty$) are refuted in [`Errata.lean`](Papers/arxiv_2511_11064/Errata.lean) and [`ErrataSec5.lean`](Papers/arxiv_2511_11064/ErrataSec5.lean) (see [Formalization Notes](#formalization-notes)) and proved in sharp repaired form in [`Section2.lean`](Papers/arxiv_2511_11064/Section2.lean), [`Section4.lean`](Papers/arxiv_2511_11064/Section4.lean), and [`Section5.lean`](Papers/arxiv_2511_11064/Section5.lean).
  - Section 1 (`Theorem A` of Bohr 1914 and `Theorem B` of Kayumov–Ponnusamy 2018) states classical background literature motivating the paper rather than new claims proved in `Majumder.tex`; existing Bohr-inequality infrastructure also resides in `PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy`.
  - Question 5.1 is answered affirmatively for stable harmonic univalent maps with finite $P_k$ ($k \ge 1$) by `theorem_5_1` and `theorem_5_1_sharpness` ([`Section5.lean`](Papers/arxiv_2511_11064/Section5.lean)), while [`ErrataSec5.lean`](Papers/arxiv_2511_11064/ErrataSec5.lean) records its literal failure over $\mathcal{S}_H^0$.
  - Throughout `Majumder.tex`, $\mathbb{N}$ denotes the positive integers $\mathbb{Z}_{\ge 1}$ (`1 ≤ m, p, q, s, k`), which matches `Complex.IsSchwarzMapOfOrder` and is recorded explicitly in Theorems 3.3–3.4 and 5.1 (`1 ≤ s`, `1 ≤ p`, `1 ≤ k`).
  - Tables 3.1–3.4 and Figures 3.1–3.4 (`pdf31.pdf`–`pdf34.pdf`) present numerical root-location approximations and plots for selected parameter tuples; the formalization establishes exact existence, uniqueness, and defining equations for every valid parameter tuple on $(0, 1)$ (`existsUnique_root_3_1`–`existsUnique_root_3_4`) and proves exact rational enclosures `erratum_table3_2_typo` and `erratum_table3_4_typo` confirming the Figure 3.2 and 3.4 values.

## Module Map

### Paper Modules (`Papers.arxiv_2511_11064`)

| Module | Contents | Source Correspondence |
| :--- | :--- | :--- |
| [`../arxiv-2511.11064.lean`](Papers/arxiv_2511_11064/) | Public umbrella module re-exporting all sections | Full paper |
| [`Defs.lean`](Papers/arxiv_2511_11064/Defs.lean) | Differential operators $D$, $\mathscr{D}$, $D^2$, $\mathscr{D}^2$, $F_\lambda^D$, $F_\lambda^{\mathscr{D}}$, `Complex.taylorCoeff` bridge, Bohr majorants, boundary distance, power-series sums, `uniqueRootIoo` | Section 1 (Eqs. (1.3)–(1.5)) & Section 4 |
| [`Section2.lean`](Papers/arxiv_2511_11064/Section2.lean) | Lemmas 2.1–2.3 and sharpness (including rotated half-plane/Koebe sharpness), `boundaryDist` covering bridges, operator norm bounds, monotonicity helpers, Koebe and half-plane evaluations | Section 2 (Lemmas 2.1–2.3, Eqs. (2.3)–(2.4)) |
| [`Section3.lean`](Papers/arxiv_2511_11064/Section3.lean) | Improved first-order and power-sum Bohr inequalities with multiple Schwarz functions and extremal sharpness | Section 3 (Theorems 3.1–3.4, Remarks 3.1–3.4) |
| [`Section4.lean`](Papers/arxiv_2511_11064/Section4.lean) | Linear-combination and second-order Bohr inequalities with repaired denominators and tail indices, tail-index generality (`1 ≤ N` and `N = 2`), and extremal sharpness | Section 4 (Theorems 4.1–4.4, Remarks 4.1–4.4) |
| [`Section5.lean`](Papers/arxiv_2511_11064/Section5.lean) | Radial-derivative disk-area ratio $S_r / \pi$, Parseval series, unconditional $|S_r/\pi|$ bound, area-polynomial Bohr inequality, sharpness, and specializations | Section 5 (Question 5.1, Theorem 5.1, Remark 5.1, Eq. (5.1)) |
| [`Errata.lean`](Papers/arxiv_2511_11064/Errata.lean) | Standard-Lean-axioms counterexamples for Lemma 2.2 ($n = 0$), Tables 3.2 and 3.4 numerical typos, Section 4 literal equations/$D^2 f$ sign/index mismatch, and $J_{Df} > 0$ | [Formalization Notes](#formalization-notes) |
| [`ErrataSec5.lean`](Papers/arxiv_2511_11064/ErrataSec5.lean) | Standard-Lean-axioms harmonic Koebe ($\mathcal{S}_H^0 \setminus \mathrm{SHU}$) refutations of literal Section 5 (Theorem 5.1, Remark 5.1(i)–(ii), Question 5.1) and divergent $\sum_{i=1}^\infty$ witness | [Formalization Notes](#formalization-notes) |

### Reusable `PaperLib` Prerequisites Used

- `PaperLib.Analysis.Complex.DiskTaylorL1`: canonical disk Taylor coefficients (`Complex.taylorCoeff`).
- `PaperLib.Analysis.Complex.UnivalentDistortion.{AreaTheorem,Koebe,KoebeRadius,DeBranges}`: univalent functions (`Complex.IsSchlicht`), Koebe function, $1/4$ theorem, and the de Branges coefficient megatheorem.
- `PaperLib.Analysis.UnivalentFunctions.{Subordination,SchwarzOrder,ConvexDistortion}`: Schwarz maps of order $n$ (`Complex.IsSchwarzMapOfOrder`), Noshiro–Warschawski univalence, convex analytic distortion and $1/2$ covering (`Complex.convexHalfPlaneFun`).
- `PaperLib.Analysis.HarmonicMapping.{Basic,RadoCovering,ShearTheorem,StableMapping,StableCoeffBounds,DiskAreaParseval}`: Wirtinger calculus, Radó covering, harmonic shear theorem, stable harmonic univalent/convex mappings (`Complex.IsStableHarmonicUnivalent`, `Complex.IsStableHarmonicConvex`), Hernández–Martín coefficient/growth theorems, and radial-derivative Parseval area identity.

## Formalization Notes

### Statement Notes and Discrepancies (`arXiv:2511.11064`)

This document records verified mathematical discrepancies in Sujoy Majumder, Nabadwip Sarkar, and Molla Basir Ahamed, *"Differential Operators, Multiple Schwarz Functions, and the Bohr Radius of Stable Harmonic Maps"* (`arXiv:2511.11064`, `Majumder.tex`), together with the corresponding Lean 4 counterexamples (proved strictly under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2511_11064/Errata.lean) and [`ErrataSec5.lean`](Papers/arxiv_2511_11064/ErrataSec5.lean)) and repaired formulations formalized in [`Defs.lean`](Papers/arxiv_2511_11064/Defs.lean), [`Section2.lean`](Papers/arxiv_2511_11064/Section2.lean), [`Section4.lean`](Papers/arxiv_2511_11064/Section4.lean), and [`Section5.lean`](Papers/arxiv_2511_11064/Section5.lean).

1. **Lemma 2.2 sharpness at $n = 0$ (`Majumder.tex:181-191`)**:
   - *Discrepancy*: Lemma 2.2 states that $|a_n| + |b_n| \le 1$ is sharp for *"all non-negative integers $n$"*, citing $\ell(z) = z / (1 - z)$. At $n = 0$, however, $\ell(0) = 0$ and every normalized harmonic map $f = h + \overline{g} \in \mathcal{H}_0$ satisfies $a_0 = b_0 = 0$, so $|a_0| + |b_0| = 0 < 1$.
   - *Counterexample*: Proved in `Papers.arxiv_2511_11064.erratum_lemma2_2_sharpness_zero` ([`Errata.lean`](Papers/arxiv_2511_11064/Errata.lean)).
   - *Repaired statement*: `lemma_2_2` holds for all `n : ℕ` (since $0 \le 1$), and `lemma_2_2_sharpness` ([`Section2.lean`](Papers/arxiv_2511_11064/Section2.lean)) records the sharp hypothesis `hn : 1 ≤ n`.

2. **Numerical printing discrepancies in Tables 3.2 and 3.4 (`Majumder.tex:395, 634`)**:
   - *Discrepancy*: Table 3.2 row `(m, p) = (2, 1)` prints `0.386900` whereas Figure 3.2 (`pdf32.pdf`) plots `0.286900`; Table 3.4 row `(s, m, p, q) = (3, 2, 5, 5)` prints `0.618300` whereas Figure 3.4 (`pdf34.pdf`) plots `0.618000`.
   - *Numerical verification*: `erratum_table3_2_typo` proves `bohrRadius3_2 2 1 ... ∈ (0.2868, 0.2870)` with `bohrEq3_2 2 1 (3869 / 10000) > 0`, and `erratum_table3_4_typo` proves `bohrRadius3_4 3 2 5 5 ... ∈ (0.6179, 0.6181)` with `bohrEq3_4 3 2 5 5 (6183 / 10000) > 0` ([`Errata.lean`](Papers/arxiv_2511_11064/Errata.lean)).

3. **Theorem 4.1 (Eq. (4.1), `Majumder.tex:761-797`)**:
   - *Discrepancy*: The stated radius equation (4.1) and proof estimate (`Majumder.tex:772, 784, 792-795`) bound $(1 - \lambda) |f(\omega_m(z))|$ by $(1 - \lambda) r^m / (1 - r^m)$ (the growth bound for stable harmonic *convex* maps from Lemma 2.3(ii)) rather than the stable harmonic *univalent* growth bound $(1 - \lambda) r^m / (1 - r^m)^2$ from Lemma 2.3(i).
   - *Counterexample*: For every $\lambda \in [0, 1)$ and $m \ge 1$, the analytic Koebe function `Complex.koebeFun` ($\in \mathcal{S}_H^0$ stable univalent) with $\omega_m(z) = z^m$ exceeds $d(k(0), \partial k(\mathbb{D})) = 1/4$ at the unique root $r \in (0, 1)$ of Eq. (4.1) (for instance, at $\lambda = 0$, $m = 1$, the literal equation yields $r = 1/5$ while $|F_0^D k(1/5)| = |k(1/5)| = 5/16 > 1/4$). Proved in `Papers.arxiv_2511_11064.erratum_thm4_1_concrete` and `Papers.arxiv_2511_11064.erratum_thm4_1_literal_false` ([`Errata.lean`](Papers/arxiv_2511_11064/Errata.lean)).
   - *Repaired statement*: Replaced $(1 - \lambda) r^m / (1 - r^m)$ with $(1 - \lambda) r^m / (1 - r^m)^2$ in `bohrEq4_1`, `bohrRadius4_1`, `theorem_4_1`, and `theorem_4_1_sharpness` ([`Section4.lean`](Papers/arxiv_2511_11064/Section4.lean)), which holds sharply for all $\lambda \in [0, 1]$ and $m \ge 1$.

4. **Series sign of $D^2 f$ (`Majumder.tex:746-751, 937, 1018`)**:
   - *Discrepancy*: From $Df = z h' - \overline{z g'}$, applying $D = z \partial_z - \overline{z} \partial_{\overline{z}}$ a second time reverses the anti-analytic minus sign:
     $$D^2 f(z) = z + \sum_{n=2}^{\infty} n^2 a_n z^n + \overline{\sum_{n=2}^{\infty} n^2 b_n z^n},$$
     whereas `Majumder.tex:750, 937, 1018` display a minus sign $-\overline{\sum_{n=2}^{\infty} n^2 b_n z^n}$.
   - *Counterexample*: Using the non-analytic stable harmonic univalent map `witnessMap z = z + (1/2) * conj (z^2)` (`witnessMap_isStableHarmonicUnivalent`), evaluation at $z = 1/2$ gives $D^2 f(1/2) = 1/2 + 2(1/2)^2 = 1$, whereas the displayed minus-sign series evaluates to $1/2 - 2(1/2)^2 = 0 \ne 1$. Proved in `Papers.arxiv_2511_11064.erratum_d2_sign_typo` ([`Errata.lean`](Papers/arxiv_2511_11064/Errata.lean)).
   - *Formalization note*: `harmonicD2_add_conj` ([`Defs.lean`](Papers/arxiv_2511_11064/Defs.lean)) establishes the exact $+$ sign directly from $D(Df)$, and Theorems 4.3–4.4 in [`Section4.lean`](Papers/arxiv_2511_11064/Section4.lean) use only the triangle-inequality upper bound on $|D^2 f|$.

5. **Tail starting index ($n = 2$ vs. $N$) and omitted $\omega_p \in \mathcal{B}_p$ in Theorems 4.3–4.4 (Eqs. (4.7)–(4.8), `Majumder.tex:915-928, 935-989, 996-1009, 1016-1065`)**:
   - *Discrepancy*: Both Theorem 4.3 (`Majumder.tex:918, 922`) and Theorem 4.4 (`Majumder.tex:999, 1003`) write $\sum_{n=2}^{\infty} (|a_n|+|b_n|)|\omega_p(z)|^n$ in the theorem statements (and Theorem 4.3 omits the premise $\omega_p \in \mathcal{B}_p$), whereas the defining radius equations (4.7)–(4.8) and the proofs sum from an unspecified parameter $N$ ($\sum_{n=N}^{\infty}$). For every $N \ge 3$ and $m, p \ge 1$, the $N$-equation root strictly exceeds the $N = 2$ root, so the literal $\sum_{n=2}^{\infty}$ inequality fails for `Complex.koebeFun` (Theorem 4.3) and `Complex.convexHalfPlaneFun` (Theorem 4.4) at $z = r_{7,m,p}$ and $z = r_{8,m,p}$. Moreover, at $N = 0$, equation (4.8) equals $\ge 1/2 > 0$ on $[0, 1)$ and has no root in $(0, 1)$.
   - *Counterexamples*: Proved in `Papers.arxiv_2511_11064.erratum_thm4_3_mismatch`, `Papers.arxiv_2511_11064.erratum_thm4_4_mismatch`, and `Papers.arxiv_2511_11064.erratum_thm4_4_no_root_zero` ([`Errata.lean`](Papers/arxiv_2511_11064/Errata.lean)).
   - *Repaired statement*: Restored explicit $\omega_p \in \mathcal{B}_p$ and proved both the general tail theorems for arbitrary $N \ge 1$ (`theorem_4_3_of_tail`, `theorem_4_4_of_tail`, with sharpness) and the matching $N = 2$ specializations (`theorem_4_3`, `theorem_4_4`, with sharpness) in [`Section4.lean`](Papers/arxiv_2511_11064/Section4.lean).

6. **Section 5 Jacobian sign claim for $f_d = Df$ (`Majumder.tex:1078-1081`)**:
   - *Discrepancy*: Section 5 states that for $f_d = Df$, *"Because $f_d$ is sense-preserving, we have $J_{f_d}(z) = |h_d'(z)|^2 - |g_d'(z)|^2 > 0$."* While $f = h + \overline{g} \in \mathcal{S}_H^0$ (stable harmonic univalent) is sense-preserving on $\mathbb{D}$, its radial derivative $Df$ need not be sense-preserving on $\mathbb{D}$, and $S_r / \pi$ can be negative.
   - *Counterexample*: For the stable harmonic univalent map `witnessMap z = z + (1/2) * conj (z^2)`, $J_{D(\mathrm{witnessMap})}(3/4) = 1 - 4(3/4)^2 = -5/4 < 0$ and $S_{4/5}/\pi = -112/625 < 0$. Proved in `Papers.arxiv_2511_11064.erratum_sec5_not_sensePreserving` ([`Errata.lean`](Papers/arxiv_2511_11064/Errata.lean)).
   - *Formalization note*: Theorem 5.1 (`theorem_5_1` in [`Section5.lean`](Papers/arxiv_2511_11064/Section5.lean)) and its sharpness (`theorem_5_1_sharpness`) remain unconditionally valid for all stable harmonic univalent maps without assuming $J_{Df} > 0$, because $|S_r / \pi|$ satisfies the sharp majorant bound (`abs_radialDerivAreaRatio_le`) and $x^i \le |x|^i$ for all $i \ge 1$ regardless of the sign of $x$ (`areaPoly_le_of_abs_le`).

7. **Section 5 class ($\mathcal{S}_H^0$ vs. stable harmonic univalent) and infinite series $P_k(t) = \sum_{i=1}^\infty a_i t^i$ (Question 5.1, Theorem 5.1, Remark 5.1, Eq. (5.1), `Majumder.tex:1083-1109`)**:
   - *Discrepancies*:
     1. The literal text of Question 5.1, Theorem 5.1, and Remark 5.1 writes $f = h + \overline{g} \in \mathcal{S}_H^0$ without repeating the restriction to *stable* harmonic univalent maps (although the Section 5 title `L1071`, introduction `L166`, and proof `L1121` invoke Lemma 2.1 for stable harmonic univalent mappings). For general $f \in \mathcal{S}_H^0$, neither $|a_n| + |b_n| \le n$ nor $d(0, \partial f(\mathbb{D})) \ge 1/4$ holds.
     2. Theorem 5.1 (`Majumder.tex:1087`) writes $P_k(t) = \sum_{i=1}^\infty a_i t^i$ with $a_i \ge 0$, whereas the proof (`L1133`) and Remark 5.1(ii) (`L1100`) use a finite polynomial $P_k(t) = \sum_{i=1}^k a_i t^i$ with $k \ge 1$. On general $a_i \ge 0$, $\sum_{i=1}^\infty a_i (S_r / \pi)^i$ can diverge even inside $(0, r_{m,k}]$.
   - *Counterexamples* (in [`ErrataSec5.lean`](Papers/arxiv_2511_11064/ErrataSec5.lean), strictly under standard Lean axioms):
     - The harmonic Koebe map `harmonicKoebe` satisfies `harmonicKoebe_isNormalizedHarmonic`, `harmonicKoebe_isSensePreservingOn`, and `harmonicKoebe_injOn` ($\in \mathcal{S}_H^0$, proved via `Complex.shearTheorem`), has $|a_2| + |b_2| = 3 > 2$ (`harmonicKoebe_not_isStableHarmonicUnivalent`) and `boundaryDist harmonicKoebe ≤ 1 / 6`, and exceeds the Section 5 majorant for `Complex.koebeFun` at every $r \in [0, 1)$, refuting literal Theorem 5.1, Remark 5.1(i)–(ii), and Question 5.1 over $\mathcal{S}_H^0$ (`erratum_thm5_1_sh0_false`, `erratum_remark5_1_i_sh0_false`, `erratum_remark5_1_ii_sh0_false`, `erratum_question5_1_sh0_false`).
     - `erratum_thm5_1_infinite_series_diverges` proves $S_{1/2}/\pi > 1$ for `Complex.koebeFun` (diverging for $a_i = 1$) and exhibits $a_0(1) = 1$, $a_0(i) = 200^i$ ($i \ge 2$) for which $r_0 = r_{1,1} > 1/12$ and $200 S_{r_0}/\pi > 1$, so $\sum_{i=1}^\infty a_0(i) (S_{r_0}/\pi)^i$ diverges at the exact Bohr radius $r_0$.
   - *Repaired statement*: `Section5.lean` (`theorem_5_1`, `theorem_5_1_sharpness`, `remark_5_1_i`, `remark_5_1_ii_of_schwarz`, `remark_5_1_ii`) restricts to `Complex.IsStableHarmonicUnivalent f`, requires `1 ≤ k`, and uses the finite polynomial `areaPoly k a t = ∑ i ∈ Finset.Icc 1 k, a i * t ^ i`.

8. **Minor typographical notes in `Majumder.tex` (repaired directly in statements)**:
   - `Majumder.tex:768, 842, 852`: the right-hand side defining $|F_\lambda^{\mathscr{D}}(\omega_m(z))|$ writes `D f` instead of `\mathscr{D} f`; formalized faithfully with `harmonicCombScriptD`.
   - `Majumder.tex:1099-1102`: Remark 5.1(ii) writes $M(|z|)$ for $M(|\omega_1(z)|)$ (`\omega_1 \in \mathcal{B}_1`); [`Section5.lean`](Papers/arxiv_2511_11064/Section5.lean) proves both the general order-$1$ statement (`remark_5_1_ii_of_schwarz`) and the $\omega_1 = \mathrm{id}$ statement (`remark_5_1_ii`, with sharpness `remark_5_1_ii_sharpness`).
   - Minor notation typos in Remarks 3.3–3.4 and 4.2 (`m = p = 1` / `\omega_p(z) = z` at `L506, L620, L860`), proof labels (`r_{m,p}`, `r_{2,s,m,p,q}`, `r_{6,m}`, `G_1`, `G_3`, `G_5`, `f_1`, `f_3` at `L329, L456, L577, L688, L886, L927, L985, L721`), `4p(r^{2p-1} - 3r^{3p-1})` (`L319`), `\frac{1}{2} + G_3` (`L603`), `369r^5` (`L1135`, coefficient is `396`), and `Lemma L1` for `Lemma L2` (`L657, L863, L1014`).
