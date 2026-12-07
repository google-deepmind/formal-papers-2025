# Formalization of `arXiv:2506.04967v1` in Lean 4

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Existence and multiplicity of normalized solutions for the generalized Kadomtsev-Petviashvili equation in $\mathbb{R}^2$*
- **Author(s)**: Claudianor O. Alves, Rui Ding, Chao Ji
- **Copyright**: Copyright © 2025 Claudianor O. Alves, Rui Ding, Chao Ji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.04967 (`arXiv:2506.04967v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and proofs of the compiled text of `The_Normalized_solutions_for_GKP_equations.tex` (`arXiv:2506.04967v1`, up to `\end{document}` at line 1636) are formalized inside `namespace Papers.arxiv_2506_04967` on the canonical anisotropic planar Kadomtsev–Petviashvili energy Hilbert space `TauCeti.PlanarKPEnergy`, verified strictly under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`) with no extra axioms or conjecture hypotheses.

Three compiled-source discrepancies identified during formalization (a missing negative Lagrange-multiplier hypothesis in Lemma 4.8, an incorrect $t(n, \theta) \to 0$ step in the proof of Lemma 4.9, and the mass-threshold exponent in Lemma 5.1) are documented with genuine-carrier counterexamples in [Formalization Notes](#formalization-notes) and [Errata.lean](Papers/arxiv_2506_04967/Errata.lean), and sharply repaired in the formalization so every main theorem (**Theorems 1.1, 1.2, 1.3, and 1.5**) holds unconditionally for the target problem.

## Module Inventory

| Module | Contents & Source Correspondence |
| :--- | :--- |
| [Papers/arxiv_2506_04967.lean](Papers/arxiv_2506_04967/) | Top-level entry module importing all nine paper modules |
| [Defs.lean](Papers/arxiv_2506_04967/Defs.lean) | Section 2 functional setting (`homoNorm`, `sphere`, `powerNonlin`, `powerEnergy`, `combinedNonlin`, `combinedEnergy`, `IsWeakSolution`, `IsNormalizedSolution`, `IsNormalizedGroundState`, `sobolevConst`, `gnBeta`, `gnConst`) and **Lemma 2.1** (`gagliardo_nirenberg`) |
| [Subcritical.lean](Papers/arxiv_2506_04967/Subcritical.lean) | Section 3 $L^2$-subcritical analysis: `upsilon`, **Lemmas 3.1–3.4**, **Theorem 1.1** (`exists_normalized_ground_state_subcritical`), **Theorem 1.2** (`exists_mass_threshold_no_solution_critical`), and `subcritical_nonvacuity_witness` |
| [Supercritical.lean](Papers/arxiv_2506_04967/Supercritical.lean) | Section 4 Part 1 $L^2$-supercritical geometry: `tildePowerEnergy`, `powerPohozaev`, `pohozaevSet`, **Lemmas 4.1, 4.2, and 4.5**, `gammaLevel`, and `exists_jeanjean_ps_seq` |
| [SupercriticalGroundState.lean](Papers/arxiv_2506_04967/SupercriticalGroundState.lean) | Section 4 Part 2: **Lemmas 4.3, 4.4, 4.6, 4.7, 4.8 (repaired), and 4.9**, **Theorem 1.3** (`exists_normalized_ground_state_supercritical`), and `supercritical_nonvacuity_witness` |
| [CombinedDefs.lean](Papers/arxiv_2506_04967/CombinedDefs.lean) | Section 5 Part 1a: `combinedEnvelope`, `combinedK`, `combinedMassThreshold` ($a_0 = (2K)^{-3/4}$), `localBasin`, `localMinLevel`, `combinedPohozaevSet`, and **Lemmas 5.1 (repaired) and 5.2** |
| [CombinedBasin.lean](Papers/arxiv_2506_04967/CombinedBasin.lean) | Section 5 Part 1b: **Lemmas 5.3–5.6** (`localMinLevel_lt_zero_and_pos_sInf_boundary`, `mem_localBasin_of_isNormalizedGroundState`, `localMinLevel_subadd`, `continuousOn_localMinLevel`) |
| [CombinedLocal.lean](Papers/arxiv_2506_04967/CombinedLocal.lean) | Section 5 Part 1c: **Lemmas 5.7–5.8** and **Theorem 1.5 (Part 1)** (`exists_local_ground_state_combined`) |
| [CombinedMultiplicity.lean](Papers/arxiv_2506_04967/CombinedMultiplicity.lean) | Section 5 Part 2: `combinedMPPaths`, `combinedMPLevel`, **Lemma 5.9**, **Theorem 1.5** (`exists_normalized_solutions_combined`), and `combined_nonvacuity_witness` |
| [Errata.lean](Papers/arxiv_2506_04967/Errata.lean) | Genuine-carrier counterexamples `erratum_lemma_4_8_missing_neg_multiplier`, `erratum_lemma_4_9_scale_time_nonzero`, and `erratum_lemma_5_1_a0_exponent` |

## Formalization Notes

All statements below are verified against the compiled text of `The_Normalized_solutions_for_GKP_equations.tex` (`arXiv:2506.04967v1`, up to `\end{document}` at line 1636), with compiling counterexamples on `TauCeti.PlanarKPEnergy` in `Papers/arxiv_2506_04967/Errata.lean` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Lemma 4.8 (lines 872–893): Missing Negative-Multiplier Hypothesis

- **Compiled statement (`arXiv:2506.04967v1`)**: Lemma 4.8 states that any bounded Palais–Smale sequence $(u_n) \subset S(a)$ for $J|_{S(a)}$ admits a profile decomposition into $\ell + 1$ nonzero critical profiles $\widetilde{u}_i$ (with $a^2 = \sum_i |\widetilde{u}_i|_2^2$ and $\sum_i J(\widetilde{u}_i) = \lim_{n \to \infty} J(u_n)$). *(The displayed equation also omits index $i = 0$ in $\sum_{i=1}^{\ell} b_i^2$ with variable name $b_i$ instead of $a_i$.)*
- **Discrepancy**: Without an upper bound $\limsup_{n \to \infty} \lambda_n < 0$ on the associated Lagrange multipliers $\lambda_n = \langle J'(u_n), u_n \rangle / a^2$, a bounded Palais–Smale sequence $(u_n) \subset S(a)$ can vanish locally in $L^p$ via horizontal spreading while $J(u_n) \to 0$ and $\lambda_n \to 0$, leaving no nonzero weak-limit profile under any sequence of spatial translations.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2506_04967.erratum_lemma_4_8_missing_neg_multiplier` constructs, for every $q \in (10/3, 6)$ and $a > 0$, a norm-bounded constrained Palais–Smale sequence $(u_n) \subset S(a)$ for `powerEnergy q` at energy level $0$ with `sphereMultiplier (powerEnergy q) (u n) → 0` for which no subsequence admits a finite decomposition into nonzero profiles modulo diverging translations.
- **Sharp repair (`SupercriticalGroundState.lean`)**: Adding the negative-multiplier hypothesis `∃ η > 0, ∀ᶠ n in atTop, sphereMultiplier (powerEnergy q) (u n) ≤ -η` restores the profile decomposition (`profile_decomposition_supercritical`), which applies cleanly in the proof of Theorem 1.3 because Lemma 4.3 (`ps_seq_bounded_and_weak_limit`) proves $\lambda_n \to \lambda < 0$ for every Jeanjean Palais–Smale–Pohozaev sequence at level $\gamma(a) > 0$.

---

### 2. Proof of Lemma 4.9 (line 917): Non-Zero Limit of the Rescaled Pohozaev Time $t(n, \theta)$

- **Compiled proof step (`arXiv:2506.04967v1`, line 917)**: For $\theta > 1$ and $u_n \in S(a)$ satisfying $J(u_n) \to \gamma(a)$ and $P(u_n) \to 0$, the proof defines $t(n, \theta) \in \mathbb{R}$ as the unique scaling time such that $P(\mathcal{H}(\theta u_n, t(n, \theta))) = 0$, and then writes *"In addition, from (4.30), we have $t(n, \theta) \to 0$ as $n \to +\infty$."*
- **Discrepancy**: Since $\mathcal{H}(\theta u_n, t) = \theta \mathcal{H}(u_n, t)$ satisfies
  $$P(\mathcal{H}(\theta u_n, t)) = \frac{2}{3}\theta^2 e^{\frac{4}{3}t}\|u_n\|_0^2 - \frac{q-2}{q}\theta^q e^{(q-2)t}|u_n|_q^q = 0,$$
  we have
  $$e^{(q - \frac{10}{3}) t(n, \theta)} = \theta^{2 - q} \frac{\frac{2}{3}\|u_n\|_0^2}{\frac{q-2}{q}|u_n|_q^q}.$$
  As $P(u_n) \to 0$ and $\|u_n\|_0^2 \to \frac{6(q-2)}{3q-10}\gamma(a) > 0$, the ratio converges to $1$, so for $\theta > 1$ and $q \in (10/3, 6)$,
  $$t(n, \theta) \longrightarrow -\frac{q - 2}{q - 10/3}\ln \theta < 0$$
  rather than $0$.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2506_04967.erratum_lemma_4_9_scale_time_nonzero` proves that for every $q \in (10/3, 6)$, $a > 0$, $\theta > 1$, and every Jeanjean sequence $(u_n) \subset S(a)$ with $J(u_n) \to \gamma(a)$ and $P(u_n) \to 0$, the unique scaling times $t(n, \theta)$ converge to $-((q - 2) / (q - 10/3)) \ln \theta < 0$ and do not converge to $0$.
- **Sharp repair (`SupercriticalGroundState.lean`)**: The statement of Lemma 4.9 ($\gamma(\theta a) < \theta^2 \gamma(a)$) remains true and is proved validly in `gammaLevel_strict_mul` by combining the unshifted scaling time $t_n := t(u_n) \to 0$ (`J(H(u_n, t'_n)) ≤ J(H(u_n, t_n)) → γ(a)` by Lemma 4.6) with the strictly positive limit of $\int |\mathcal{H}(u_n, t'_n)|^q$ as $t'_n \to -((q - 2) / (q - 10/3)) \ln \theta$.

---

### 3. Lemma 5.1 (Eq. (5.4), lines 1009–1036 and 1082–1086): Mass-Threshold Exponent

- **Compiled statement (`arXiv:2506.04967v1`)**: Lemma 5.1 writes the maximum of $g_a(\rho) = h(a, \rho)$ on $(0, \infty)$ as $\frac{1}{2} - K a^2$ and sets $a_0 := \left(\frac{1}{2K}\right)^{1/2}$ in Eq. (5.4) so that $\max_{\rho > 0} g_{a_0}(\rho) = 0$.
- **Discrepancy**: In 2D anisotropic KP-II scaling ($\beta_r = \frac{3}{2} - \frac{3}{r}$, $(1 - \beta_r) r = \frac{6 - r}{2}$, $r \beta_r - 2 = \frac{3r - 10}{2}$), substituting the critical radius
  $$\rho_a = \left(-\frac{q\beta_q - 2}{p\beta_p - 2} \cdot \frac{p\mu}{q} \cdot \frac{C_q}{C_p}\right)^{\frac{1}{p\beta_p - q\beta_q}} a^{\frac{1}{3}}$$
  yields exponents $\frac{1}{3}(q\beta_q - 2) + (1 - \beta_q) q = \frac{4}{3}$ and $\frac{1}{3}(p\beta_p - 2) + (1 - \beta_p) p = \frac{4}{3}$. Hence the true global maximum is
  $$\max_{\rho > 0} g_a(\rho) = \frac{1}{2} - K a^{4/3},$$
  so at the printed value $a_{0,\text{printed}} = (2K)^{-1/2}$ one has $\max_{\rho > 0} g_{a_{0,\text{printed}}}(\rho) = \frac{1}{2}(1 - (2K)^{1/3}) \neq 0$ whenever $2K \neq 1$.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2506_04967.erratum_lemma_5_1_a0_exponent` proves, for every $2 < q < 10/3 < p < 6$, the existence of $\mu > 0$ with $2K \neq 1$ and evaluates the exact global maximum on $(0, \infty)$ at both $a_{0,\text{printed}} = (2K)^{-1/2}$ (nonzero) and $a_{0,\text{true}} = (2K)^{-3/4}$ (zero).
- **Sharp repair (`CombinedDefs.lean`)**: `combinedMassThreshold` sets $a_0 := (2K)^{-3/4}$, under which `combinedEnvelopeSlice_max` establishes $\max_{\rho > 0} g_a(\rho) > 0$ iff $a < a_0$, $\max_{\rho > 0} g_a(\rho) = 0$ iff $a = a_0$, and $\max_{\rho > 0} g_a(\rho) < 0$ iff $a > a_0$, preserving all subsequent results of Section 5 and Theorem 1.5.
