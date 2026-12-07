# On fast Lyapunov spectra for Markov-Rényi maps (`arXiv:2506.16291v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On fast Lyapunov spectra for Markov-Rényi maps* by Lulu Fang, Carlos Gustavo Moreira, Zhichao Wang, and Yiwei Zhang (`arXiv:2506.16291v1`). All formalized theorems, sharp boundary repairs, and counterexamples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s (see `## Formalization Notes` for the two statement-level clarifications in Definition 1.1 / $\alpha = 0$ and Equation (5)).

## Source & Attribution

- **Title**: *On fast Lyapunov spectra for Markov-Rényi maps*
- **Author(s)**: Lulu Fang, Carlos Gustavo Moreira, Zhichao Wang, Yiwei Zhang
- **Copyright**: Copyright © 2025 Lulu Fang, Carlos Gustavo Moreira, Zhichao Wang, Yiwei Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.16291v1 (`arXiv:2506.16291v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, examples, counterexamples, propositions, lemmas, corollaries, main theorems, and appendix results in `MR_FMWZ.tex` (latest arXiv source `arXiv:2506.16291v1`):

- **Definitions & examples (Section 1.2)**: `MarkovRenyiMap` (Definition 1.1), `IsFullInterval`, `IsUniformlyExpanding`, `IsParabolicFixedPt` (together with `not_isParabolicFixedPt_of_isUniformlyExpanding`), the tempered distortion condition `HasTemperedDistortion` (Remark 1.2, Equation (4)), the geometric partition sum `geometricPartitionSum` and geometric pressure `geometricPressure`, the classical Lyapunov spectrum domain `lyapunovSpectrumDomain`, the Gauss map (`gaussMap`, Example 1.3, uniformly expanding, $\gamma = 2$, tempered distortion), and the Rényi map (`renyiMap`, Example 1.4, parabolic fixed point at $0$, $\gamma = 2$, tempered distortion).
- **Classical Lyapunov spectrum (Theorem 1.5, Equation (5), Proposition 1.6)**:
  - For every Markov-Rényi map with tempered distortion, `lyapunovSpectrumDomain` is a nonempty convex unbounded subinterval of $[0, \infty)$ containing an infinite ray $[\alpha_0, \infty)$ (`theorem_1_5_iommi_lyapunov_spectrum`), and for every $\alpha \in \mathrm{dom}(L)$ with $\alpha > 0$ (the natural nonzero-denominator domain of $\frac{1}{\alpha}$),
    $$L(\alpha) = \frac{1}{\alpha}\inf_{t \in \mathbb{R}}\{P(t) + t\alpha\}$$
    (`lyapunovSpectrum_eq_legendre_of_pos`, `EReal` form `lyapunovSpectrum_ereal_eq_legendre_of_pos`, and `lyapunovSpectrum_eq_legendre_of_isUniformlyExpanding` on all of $\mathrm{dom}(L)$ under uniform expansion, where $0 \notin \mathrm{dom}(L)$ via `pos_of_mem_lyapunovSpectrumDomain_of_isUniformlyExpanding`). Note that the paper cites Iommi [Theorem 4.1] as background for Theorem 1.5 without a standalone proof; this formalization proves all parts of Theorem 1.5 directly from first principles.
  - At $\alpha = 0$ (where $0 \in \mathrm{dom}(L_R)$ and $L_R(0) \ge 1/4 > 0$ for the Rényi map via `zero_mem_renyiMap_lyapunovSpectrumDomain` and `renyiMap_lyapunovSpectrum_zero_pos`), we prove the boundary upper bounds $L(0) \le \inf\{t : P(t) < 0\}$ (`lyapunovSpectrum_zero_le_sInf_lt`) and $L(0) \le \inf\{t : P(t) \le 0\}$ under uniform expansion (`lyapunovSpectrum_zero_le_sInf_of_isUniformlyExpanding`).
  - We also prove the lower bound in Equation (5) with $-t \log C$ (`geometricPressure_ge_log_tsum_rpow`), logarithmic blowup $P(t) \to \infty$ as $t \to (1/\gamma)^+$ (`tendsto_geometricPressure_nhdsWithin_atTop`), the limit $\lim_{\alpha \to \infty} L(\alpha) = 1/\gamma$ (`tendsto_lyapunovSpectrum_atTop`), $\mathrm{dom}(L_R) = [0, \infty)$ for the Rényi map (`renyiMap_lyapunovSpectrumDomain_eq`), and Proposition 1.6 ($L(\infty) = 1/\gamma$ for every Markov-Rényi map, `lyapunovSpectrum_top`).
- **Main Theorems A & B**:
  - For $\alpha = 0$, the Lebesgue measure formulas $\mathcal{L}(J_\psi(0)) = \mathcal{L}(\overline{J}_\psi(0)) = \mathcal{L}(\underline{J}_\psi(0)) = \sum_{n \in \mathbb N} |I_n|$ and full Hausdorff dimension $F_\psi(0) = \overline{F}_\psi(0) = \underline{F}_\psi(0) = 1$ are proved under the explicit full-interval coverage hypothesis `IsFullInterval` ($(0,1) \subseteq I^*$, equivalently $\sum_{n \in \mathbb N} |I_n| = 1$); see `## Formalization Notes` below for the counterexample `tenthMap`.
  - For $0 < \alpha < \infty$, $J_\psi(\alpha) \neq \emptyset$ if and only if $\psi$ is equivalent to a positive non-decreasing function, in which case $F_\psi(\alpha) = 1 / ((\gamma - 1)\beta_\psi + 1)$, unconditionally for every `MarkovRenyiMap`.
  - For $\alpha = \infty$, $F_\psi(\infty) = 1 / ((\gamma - 1)B_\psi + 1)$, unconditionally.
  - For $0 < \alpha \le \infty$, $\overline{F}_\psi(\alpha) = 1 / ((\gamma - 1)b_\psi + 1)$ and $\underline{F}_\psi(\alpha) = 1 / ((\gamma - 1)B_\psi + 1)$, unconditionally.
- **Qualitative properties & examples (Section 1.3)**: ordering $1 \le b_\psi \le B_\psi \le \beta_\psi$, discontinuity at $0$, continuity at $\infty$ iff $\beta_\psi = B_\psi$, the explicit scaling function `fswScaling` with $(b_\psi, B_\psi, \beta_\psi) = (3, 4, 5)$ separating all three fast spectra, and Examples 1.7–1.8 demonstrating necessity of the adjacency condition (Hypothesis (1) of Definition 1.1).
- **Symbolic codings, cylinder geometry, coding distributions, Łuczak-type results, and Appendix (Sections 2–5)**: Propositions 2.1, 2.2, 2.3, and 2.7, Falconer Lemmas 2.4 and 2.5, Corollaries 2.6, 3.4, and 3.5, Lemmas 3.1, 3.2, 3.3, 4.1, and 4.2, Corollary 4.3 (the Łuczak corollary), Lemmas 4.4 and 4.5, the sequence envelopes of Subsections 4.1.2 and 4.2.2, and the full Appendix (Section 5: Lemmas 5.7, 5.8, and 5.9, Key Lemmas 5.5 and 5.6, Propositions 5.2–5.4, and Theorem 5.1).

### Proof & Notation Conventions

- **Example 1.7 dyadic block indexing (`MR_FMWZ.tex:359-362`)**: For $2^{k-1} \le n < 2^k$, the interval denominators $\left(\frac{3j+1}{3^n}, \frac{3j+2}{3^n}\right)$ with $0 \le j \le 3^{n-1}-1$ correspond to the dyadic block index $k = \lfloor \log_2 n \rfloor + 1$ ($3^k$, matching $I_1 = (\tfrac{1}{3}, \tfrac{2}{3})$, $I_2 = (\tfrac{1}{9}, \tfrac{2}{9})$, $I_3 = (\tfrac{7}{9}, \tfrac{8}{9})$ and $\gamma = \log 3 / \log 2$); `cantorCompL`/`cantorCompR` in `AdjacencyCounterexamples.lean` use $3^k$.
- **Branch orientation in Proposition 2.3 (`MR_FMWZ.tex:643-648`)**: Separating distinct basic intervals via $I_{n+1}(\cdot, 1)$ depends on relative branch orientation; `CodingDistribution.lean` uses an orientation-independent Cantor-tree construction selecting every second integer digit in $(s_n, s_n + t_n]$, establishing the exact proposition without additional orientation assumptions.
- **Internal display symbols**: Intermediate display notation in `MR_FMWZ.tex` (`L1200-1208` $\sum a_k$ vs. $\sum \log a_k$, `L1683/1757/1800-1803` $t_n$ vs. $k_n$, `L1949-1967` $c_k$ vs. $d_k$, `L1924` $C \to \infty$ vs. $K \to \infty$) is rendered consistently in the corresponding Lean definitions and proofs.

## Formalization Notes

During formalization against `MR_FMWZ.tex` (`arXiv:2506.16291v1`), two compiled statement-level boundary/constant discrepancies were identified and formalized together with public standard-Lean-axioms counterexample theorems and sharp repairs:

1. **Missing full-interval coverage hypothesis for $\alpha = 0$** (Definition 1.1 at `MR_FMWZ.tex:123-136`, Section 2.1 repeller identity $\Lambda = I^* \setminus \mathcal{Q}$ at `MR_FMWZ.tex:449-452`, Lemma 3.1 at `MR_FMWZ.tex:848-853`, Theorem A(i) at `MR_FMWZ.tex:278`, Theorem B(i) at `MR_FMWZ.tex:315`):
   Definition 1.1 requires $\overline{T(I_n)} = [0, 1]$ (Condition (4)), so each open branch maps onto $(0, 1)$, while $I^* = \bigcup_{n \in \mathbb N} \overline{I}_n$ is only required to be a subinterval of $[0, 1]$ (implied by Condition (1)), without requiring $\sum_{n \in \mathbb N} |I_n| = 1$ (equivalently $(0, 1) \subseteq I^*$, or $\overline{I^*} = [0, 1]$). When $\sum_{n \in \mathbb N} |I_n| < 1$, points in each branch $I_n$ can escape $I^*$ after finitely many iterates, so $\Lambda$ can have Lebesgue measure $0$ and Hausdorff dimension strictly less than $1$. In `Examples.lean`, `tenthMap` ($I_n = (\frac{1}{10(n+1)}, \frac{1}{10n})$, $T_n(x) = 10n(n+1)x - n$, $\gamma = 2$, $C = 20$) satisfies every clause of Definition 1.1 with $\sum_{n=1}^{\infty} |I_n| = \frac{1}{10}$ (`tenthMap_tsum_len`), while proving under standard Lean axioms:
   - `tenthMap_not_isFullInterval`: $\neg \mathrm{tenthMap.IsFullInterval}$;
   - `tenthMap_dimH_repeller_le` and `tenthMap_dimH_repeller_lt_one`: $\dim_{\mathrm{H}}(\Lambda) \le \frac{3}{4} < 1$;
   - `tenthMap_volume_repeller_eq_zero`: $\mathcal{L}(\Lambda) = 0$;
   - `tenthMap_refutes_case0`: for every scaling function $\psi : \mathbb{N} \to \mathbb{R}$, $\mathcal{L}(J_\psi(0)) = 0 \neq \frac{1}{10} = \sum_{n=1}^{\infty} |I_n|$ and $F_\psi(0), \overline{F}_\psi(0), \underline{F}_\psi(0) < 1$.
   Adding the explicit hypothesis `IsFullInterval` (`(0, 1) ⊆ M.domain`, shown equivalent to $\sum_{n \in \mathbb N_+} |I_n| = 1$ in `isFullInterval_iff_tsum_len_eq_one` and proved for `gaussMap` and `renyiMap`) restores the exact $\alpha = 0$ identities: $\Lambda = I^* \setminus \mathcal{Q}$ (`repeller_eq_domain_sdiff_boundarySet`), Lemma 3.1 (`ae_domain_limsup_logCodingSum_div_lt_top`), Theorem A(i) (`volume_fastLyapunovLevelSet_zero`, `fastLyapunovSpectrum_zero`), and Theorem B(i) (`volume_upperFastLyapunovLevelSet_zero`, `volume_lowerFastLyapunovLevelSet_zero`, `upperFastLyapunovSpectrum_zero`, `lowerFastLyapunovSpectrum_zero`). All results on $\Lambda$ for $\alpha > 0$ (and the repeller form of Lemma 3.1, `volume_limsup_logCodingSum_div_top_eq_zero` and `volume_repeller_sdiff_fastLyapunovLevelSet_zero`) hold unconditionally without `IsFullInterval`.
2. **Additive constant $-t \log C$ in the geometric pressure lower bound (Equation (5))** (`MR_FMWZ.tex:211-213`):
   Equation (5) states $P(t) \ge \log \sum_{n=1}^{\infty} n^{-t\gamma}$ for $t > 1/\gamma$. Under Hypothesis (5) of Definition 1.1 ($C^{-1} n^\gamma \le |T_n'(x)| \le C n^\gamma$ with $C > 1$), the literal inequality omitting $-t \log C$ fails even for maps satisfying `IsFullInterval`, `IsUniformlyExpanding`, and `HasTemperedDistortion`: for `gaussMap` ($\gamma = 2$) at $t = 1 > 1/2$, $P(1) \le 0$ (`geometricPressure_le_one_nonpos`) while $\log \sum_{n=1}^{\infty} n^{-2} > 0$, formalized under standard Lean axioms by `gaussMap_refutes_PB` (`ClassicalLyapunovSpectrum.lean`). Including the $-t \log C$ term yields the sharp bound $P(t) \ge \log \sum_{n=1}^{\infty} n^{-t\gamma} - t \log C$ (`geometricPressure_ge_log_tsum_rpow` in `GeometricPressure.lean`), which suffices for the logarithmic blowup `tendsto_geometricPressure_nhdsWithin_atTop` as $t \to (1/\gamma)^+$ and the asymptote `tendsto_lyapunovSpectrum_atTop` ($\lim_{\alpha \to \infty} L(\alpha) = 1/\gamma$).

## Module Overview

All Lean declarations reside in `namespace Papers.arxiv_2506_16291` and are re-exported by `Papers/arxiv_2506_16291.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | `MarkovRenyiMap`, `IsFullInterval`, repeller, symbolic codings, cylinders, level sets, spectra, growth constants `betaPsi`, `bigBPsi`, `smallBPsi`, `spectrumVal`, ordering dichotomy, boundary countability |
| `Cylinders.lean` | Chain rule (Equation (8)) and Proposition 2.1, Proposition 2.2, cylinder separation and contiguous-union diameter estimates, Lyapunov-to-coding level-set identifications, uniform expansion vs. parabolic fixed points |
| `CodingDistribution.lean` | Falconer Lemmas 2.4 & 2.5, Proposition 2.3, Corollary 2.6, Proposition 2.7, Proposition 1.6 |
| `ClassicalSpectrumDefs.lean` | Tempered distortion (`HasTemperedDistortion`, Equation (4)), geometric partition sum (`geometricPartitionSum`), geometric pressure (`geometricPressure`), classical Lyapunov spectrum domain (`lyapunovSpectrumDomain`) |
| `GeometricPressure.lean` | Submultiplicativity, convergence, phase transition at $t = 1/\gamma$, antitonicity, convexity, lower bound (Equation (5)) & blowup as $t \to (1/\gamma)^+$, $P(1) \le 0$, diameter-sum characterization |
| `Examples.lean` | Gauss map (`gaussMap`, Example 1.3), Rényi map (`renyiMap`, Example 1.4), and the non-full-interval counterexample `tenthMap` (`tenthMap_refutes_case0`) |
| `ExamplesTempered.lean` | Tempered distortion proofs for `gaussMap` and `renyiMap`, and Cantor tree in `renyiMap.lyapunovLevelSet 0` giving `L_R(0) ≥ 1/4` (`renyiMap_lyapunovSpectrum_zero_pos`) |
| `LyapunovDomain.lean` | Fixed point in $I_2$, domain nonemptiness (`lyapunovSpectrumDomain_nonempty`), block concatenation with $(2,2)$ buffers, and convexity of `lyapunovSpectrumDomain` under tempered distortion |
| `LyapunovDomainRay.lean` | Existence of an unbounded ray $[\alpha_0, \infty) \subseteq \mathrm{dom}(L)$ and unboundedness (`unbounded_lyapunovSpectrumDomain`) under tempered distortion |
| `LyapunovUpperBound.lean` | Pressure inequality $P(t) + t\alpha \ge 0$, Legendre–Fenchel upper bound at $\alpha > 0$, and $\alpha = 0$ upper bounds `lyapunovSpectrum_zero_le_sInf_lt` / `lyapunovSpectrum_zero_le_sInf_of_isUniformlyExpanding` |
| `FiniteScaleBoltzmann.lean` | Convex-minimax extraction (`exists_good_cylinder_block`) of typical level-set cylinders at finite scale via Sion's minimax theorem |
| `LyapunovLowerBound.lean` | Legendre–Fenchel lower bound (`lyapunovSpectrum_ge_legendre_of_pos`) for $\alpha > 0$ via Cantor tree gap dimension bounds |
| `ClassicalLyapunovSpectrum.lean` | Theorem 1.5 (`theorem_1_5_iommi_lyapunov_spectrum`), Legendre–Fenchel formula (`lyapunovSpectrum_eq_legendre_of_pos` / `_ereal` / `_of_isUniformlyExpanding`), asymptote `tendsto_lyapunovSpectrum_atTop`, `renyiMap_lyapunovSpectrumDomain_eq`, concrete Gauss/Rényi instantiations, and `gaussMap_refutes_PB` |
| `FastSpectrumZero.lean` | Section 3.1: dyadic shell estimate (Equation (29)), Lemma 3.1, and $\alpha = 0$ clauses of Theorems A and B under `IsFullInterval` |
| `FastSpectrum.lean` | Sections 3.2–3.3: Lemma 3.2, `Γ_∞(β)` and Lemma 3.3, Theorem A(ii), Corollaries 3.4 and 3.5 |
| `ScalingEnvelopes.lean` | Subsections 4.1.2 & 4.2.2: `B_ψ ≤ β_ψ`, infimum envelope `g_ψ`, supremum envelope `h_ψ`, `ψ ↦ n · ψ(n)` invariance |
| `LuczakSpectrum.lean` | Section 4 & Section 3.3 ($\alpha = \infty$): Lemmas 4.1 & 4.2, Corollary 4.3, Lemmas 4.4 & 4.5, Theorem B(ii), Theorem A(iii) |
| `Appendix.lean` | Section 5: maximal L- and P-sequences (Lemmas 5.7, 5.8, and 5.9), Key Lemmas 5.5 & 5.6, Propositions 5.2–5.4, Theorem 5.1 |
| `AdjacencyCounterexamples.lean` | `PreMarkovRenyiMap` (Conditions (2)–(5) without Condition (1)), Examples 1.7 and 1.8 (`cantorCompMap`, `rtlCantorMap`) |
| `MainTheorems.lean` | Bundled Theorems A & B, qualitative spectrum comparisons, explicit `(3, 4, 5)` separating scaling function `fswScaling`, and concrete Gauss/Rényi instantiations |

## Verification

Build and verify the formalization with:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2506_16291'
```
