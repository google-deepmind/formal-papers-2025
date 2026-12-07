# Favorite sites of one-dimensional asymmetric simple random walk (`arXiv:2511.02316v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source paper: Guangshuo Zhou, Zechun Hu, and Renming Song, *Favorite sites of one-dimensional asymmetric simple random walk* (`arXiv:2511.02316v1`, 2025-11-04; `Hu-Song-Zhou-11-4.tex`).

### 1. Open right endpoint in $\widetilde{A}_m^k$ and Equations (2.6), (3.10), and (3.11)

- **Source location**: `Hu-Song-Zhou-11-4.tex:249` (definition of $\widetilde{A}_m^k$), `Hu-Song-Zhou-11-4.tex:267` (compiled Eq. (2.6): $C_m^k = B_m^k \cap \widetilde{B}_m^k$), `Hu-Song-Zhou-11-4.tex:547` (compiled Eq. (3.10): $B_m^k = A_m^1 \cap \cdots \cap A_m^k,\ \widetilde{B}_m^k = \widetilde{A}_m^2 \cap \cdots \cap \widetilde{A}_m^k,\ C_m^k = B_m^k \cap \widetilde{B}_m^k$), and `Hu-Song-Zhou-11-4.tex:551` (compiled Eq. (3.11): $C_m^k = C_m^{k-1} \cap A_m^k \cap \widetilde{A}_m^k$), in `arXiv:2511.02316v1`.
- **Note**: In `Hu-Song-Zhou-11-4.tex:249`, $\widetilde{A}_m^k$ is defined with the half-open time interval
  $$S_{[T_m^{k-1},\, (T_m^{k-1} + m / 2) \wedge T_m^k \wedge T_{m+1}^1)} \cap \{L_m^1, \ldots, L_m^{k-2}\} = \emptyset.$$
  When $T_{m+1}^1 < T_m^{k-1} + m / 2$ and $T_{m+1}^1 \le T_m^k$, the time instant $n = T_{m+1}^1$ is excluded from the half-open interval on the right, so the walk may revisit one of the earlier sites $\{L_m^1, \ldots, L_m^{k-2}\}$ at time $T_{m+1}^1$ (raising its local time from $m$ to $m + 1$) while still lying in both $A_m^k$ (which only checks sites $\{L_m^1, \ldots, L_m^{k-2}\}$ from time $T_m^{k-1} + m / 2$ onward) and $\widetilde{A}_m^k$. Consequently, the reverse inclusions $C_m^{k-1} \cap A_m^k \cap \widetilde{A}_m^k \subseteq C_m^k$ and $B_m^k \cap \widetilde{B}_m^k \subseteq C_m^k$ fail with strictly positive probability for every $p \in (1/2, 1)$ (already at $m = 4, k = 3$ on the cylinder path $0, 1, 0, 1, 0, 1, 0, 1, 0, 1$, where $T_4^1 = 7$, $T_4^2 = 8$, $T_5^1 = 9 < T_4^2 + 4/2 = 10$, and $S_9 = 1 = L_4^1$).
- **Formal disproof (standard Lean axioms)**:
  - `Papers.arxiv_2511_02316.prob_eventB_inter_eventBTilde_sdiff_eventC_pos` (`Papers/arxiv_2511_02316/LevelEvents.lean`): for every $p \in (1/2, 1)$, $\mathbf{P}((B_4^3 \cap \widetilde{B}_4^3) \setminus C_4^3) > 0$.
  - `Papers.arxiv_2511_02316.exists_not_mem_eventC_of_mem_eventB_inter_eventBTilde` (`Papers/arxiv_2511_02316/LevelEvents.lean`): explicit deterministic trajectory in $(C_4^2 \cap A_4^3 \cap \widetilde{A}_4^3 \cap B_4^3 \cap \widetilde{B}_4^3) \setminus C_4^3$.
- **Adjusted formulation and downstream impact**: Closing the right endpoint at $T_m^k \wedge T_{m+1}^1$ while keeping the upper bound $n < T_m^{k-1} + m / 2$ (`eventATildeClosed`, `eventBTildeClosed` in `Papers/arxiv_2511_02316/LevelEvents.lean`) restores the exact set identities:
  - `Papers.arxiv_2511_02316.mem_eventC_succ_iff` (sharp Eq. (3.11)): $C_m^{k+1} = C_m^k \cap A_m^{k+1} \cap \widetilde{A}_m^{k+1,\mathrm{cl}}$.
  - `Papers.arxiv_2511_02316.mem_eventC_iff_mem_eventB_and_eventBTildeClosed` (sharp Eqs. (2.6) and (3.10)): $C_m^k = B_m^k \cap \widetilde{B}_m^{k,\mathrm{cl}}$.
  With this minimal repair, Lemma 3.4 (`lem_3_4_eventually_eventC_iff_eventB_ae`) and Theorem 1.2 (`thm_1_2_limsup_favoriteSiteCount_div_log_log_eq_ae`) hold verbatim as stated in the paper.

### 2. Standing non-degeneracy hypothesis $p < 1$ ($q > 0$)

- **Source location**: `Hu-Song-Zhou-11-4.tex:72-78` (standing assumption $p \neq q$, $p > q$), `Hu-Song-Zhou-11-4.tex:103-113` (Theorems 1.1 and 1.2), and `Hu-Song-Zhou-11-4.tex:119-125` (compiled Eqs. (1.2)–(1.3)).
- **Note**: Section 1 (`Hu-Song-Zhou-11-4.tex:78`) writes only $p > q$ (which for $p \in [0, 1]$ allows $p = 1$, $q = 0$) without explicitly stating $p < 1$. However, Equations (1.2)–(1.3) ($\lambda = -1/\log(2q)$, $\theta = -1/\log(1 - 2q)$, $\delta$) and Theorems 1.1–1.2 tacitly assume the walk is non-degenerate ($q > 0$, i.e., $p < 1$). At $p = 1$, $S_n = n$ almost surely, so $\xi(n) = 1$, $\mathcal{K}(n) = \{1, \dots, n\}$, and $\#\mathcal{K}(n) = n$ for all $n \ge 1$. Thus for every integer $r \ge 1$, $\#\mathcal{K}(n) = r$ holds only at $n = r$ (not infinitely often), so Theorem 1.1 fails with probability $1$; likewise $\log(1 - 2q) = \log 1 = 0$ and $\log(2q) = \log 0$, while $\#\mathcal{K}(n) / \log \log n = n / \log \log n \to +\infty$ almost surely, so Theorem 1.2 fails as well.
- **Formal disproof (standard Lean axioms)**:
  - `Papers.arxiv_2511_02316.thm_1_1_false_at_one` (`Papers/arxiv_2511_02316/AsymptoticGrowth.lean`): at $p = 1$, $1/2 < p$, yet for every $r \ge 1$, $\mathbf{P}(\exists^\infty n,\, \#\mathcal{K}(n) = r) = 0$ (both under `walkLaw0 1` and on the canonical i.i.d. partial-sum realization `canonicalStepMeasure 1`).
  - `Papers.arxiv_2511_02316.thm_1_2_degenerate_at_one` (`Papers/arxiv_2511_02316/AsymptoticGrowth.lean`): at $p = 1$, $q = 0$, $\log(1 - 2q) = 0$, $\log(2q) = 0$, and $\#\mathcal{K}(n) / \log \log n \to +\infty$ almost surely under `walkLaw0 1`.
- **Adjusted formulation and non-vacuity**: All theorems requiring non-degeneracy explicitly include `(hp1 : (p : ℝ) < 1)` alongside `1 / 2 < (p : ℝ)`. Non-vacuity of the standing parameter domain $1/2 < p < 1$ is witnessed on `canonicalStepMeasure` at $p = 3/4$ in `Papers.arxiv_2511_02316.nonvacuity_main_theorems_witness` (`Papers/arxiv_2511_02316/AsymptoticGrowth.lean`).

## Source & Attribution

- **Title**: *Favorite sites of one-dimensional asymmetric simple random walk*
- **Author(s)**: Guangshuo Zhou, Zechun Hu, Renming Song
- **Copyright**: Copyright © 2025 Guangshuo Zhou, Zechun Hu, Renming Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.02316 (`arXiv:2511.02316v1`, 2025-11-04); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of all definitions, lemmas, propositions, and main theorems (Theorems 1.1 and 1.2) of Guangshuo Zhou, Zechun Hu, and Renming Song, *Favorite sites of one-dimensional asymmetric simple random walk* (`arXiv:2511.02316v1`, source file `Hu-Song-Zhou-11-4.tex`).

- **Canonical carriers**: Built directly on `TauCeti.Probability.integerWalk` and `TauCeti.Probability.markovChainLaw` (canonical Markov chain law $\mathbf{P}_x$), bridged to arbitrary i.i.d. partial-sum realizations `IsAsymmetricSimpleRandomWalk P p x X S` via `IsAsymmetricSimpleRandomWalk.hasLaw_walkLaw`.
- **Formalization summary**: Compiled Equations (2.6) (`Hu-Song-Zhou-11-4.tex:267`) and (3.11) (`Hu-Song-Zhou-11-4.tex:551`, following Eq. (3.10) at `Hu-Song-Zhou-11-4.tex:547`) rely on the literal half-open interval in $\widetilde{A}_m^k$ (`Hu-Song-Zhou-11-4.tex:249`), which omits the right endpoint $n = T_{m+1}^1$; we formally disprove the literal open-endpoint reverse inclusion under all standing hypotheses and prove the sharp closed-endpoint repair along with all downstream results (Lemma 3.4 and Theorem 1.2). Likewise, the tacit non-degeneracy hypothesis $p < 1$ ($q > 0$) is made explicit alongside $p > 1/2$ and backed by formal counterexamples at $p = 1$. See `## Formalization Notes`.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2511_02316/Defs.lean` | Canonical walk law `walkLaw`/`walkLaw0`, i.i.d. partial-sum realizations `IsAsymmetricSimpleRandomWalk`, parameters $\gamma, h, \lambda, \theta, \delta$ (`deltaParam_pos_iff`), local times $\xi(z, n)$, $\xi(n)$, $\xi(z, \infty)$, favorite site set $\mathcal{K}(n)$ and count $\#\mathcal{K}(n)$, and finite-horizon no-return probability $\gamma(n)$. |
| `Papers/arxiv_2511_02316/StoppingTimes.lean` | Level stopping times $T_m^k$ (`stoppingTimeT`, `timeT`), hitting sites $L_m^k$ (`locL`), level events $A_m^k, \widetilde{A}_m^k, B_m^k, \widetilde{B}_m^k, C_m^k, \widetilde{C}_m^k$, level maximum $\mathcal{G}_m$ (`maxFavAtLevel`), thick-point events $D_n^\epsilon, E_n^\epsilon, K_m$, thresholds $I_m, J_m$, and hitting offset $\mathrm{H}_A(n)$. |
| `Papers/arxiv_2511_02316/Preliminaries.lean` | Lemma 2.1 and Eq. (2.1), Lemma 2.2, Eq. (2.2), Lemma 2.3, and Proposition 2.5. |
| `Papers/arxiv_2511_02316/FavoriteSitesIO.lean` | Lemma 3.1, Lemma 3.2, Eqs. (3.1)–(3.2), and **Theorem 1.1** (`thm_1_1_favoriteSiteCount_eq_frequently_ae`, `thm_1_1_prob_infinite_favoriteSiteCount_eq_one`, `IsAsymmetricSimpleRandomWalk.thm_1_1_favoriteSiteCount_eq_frequently_ae`). |
| `Papers/arxiv_2511_02316/ThickPoints.lean` | **Lemma 2.4** (`lem_2_4_maxLocalTime_div_log_tendsto_ae`, `IsAsymmetricSimpleRandomWalk.lem_2_4_maxLocalTime_div_log_tendsto_ae`), Eqs. (3.3)–(3.9), and **Lemma 3.3** (`lem_3_3_prob_iUnion_compl_eventD_inter_eventE_le`, `lem_3_3_eventually_eventD_inter_eventE_ae`, `lem_3_3_prob_eventually_eventD_inter_eventE_eq_one`). |
| `Papers/arxiv_2511_02316/LevelEvents.lean` | Eq. (2.5) (`mem_eventC_iff_mem_eventCExists`), counterexamples (`prob_eventB_inter_eventBTilde_sdiff_eventC_pos`, `exists_not_mem_eventC_of_mem_eventB_inter_eventBTilde`) and sharp closed-endpoint repair (`mem_eventC_succ_iff`, `mem_eventC_iff_mem_eventB_and_eventBTildeClosed`) for Eqs. (2.6), (3.10), and (3.11), and **Lemma 3.4** (`lem_3_4_eventually_eventC_iff_eventB_ae`). |
| `Papers/arxiv_2511_02316/LevelBounds.lean` | Theorem 1.2 upper bound (Eq. (3.17), `prob_maxFavAtLevel_gt_inter_eventK_le`, `ae_eventually_maxFavAtLevel_le_upperThresholdI`) and lower bound (Eq. (3.18), Eq. (3.20), level filtration `levelFiltration`, `ae_frequently_eventC_lowerThresholdJ`, `ae_frequently_eventB_lowerThresholdJ`, `ae_frequently_lowerThresholdJ_le_maxFavAtLevel`). |
| `Papers/arxiv_2511_02316/AsymptoticGrowth.lean` | Eq. (3.16) (`limsup_maxFavAtLevel_div_log_eq_theta_ae`), **Theorem 1.2** (`thm_1_2_limsup_favoriteSiteCount_div_log_log_eq_ae`, `IsAsymmetricSimpleRandomWalk.thm_1_2_limsup_favoriteSiteCount_div_log_log_eq_ae`), $p = 1$ degeneracy disproofs (`thm_1_1_false_at_one`, `thm_1_2_degenerate_at_one`), and intended-domain non-vacuity witness (`nonvacuity_main_theorems_witness`). |

## Main Results Correspondence

| Paper Reference (`Hu-Song-Zhou-11-4.tex`) | Lean Declaration (`Papers.arxiv_2511_02316.*`) |
| --- | --- |
| Theorem 1.1 (`Hu-Song-Zhou-11-4.tex:103-105`) | `thm_1_1_favoriteSiteCount_eq_frequently_ae`, `thm_1_1_prob_infinite_favoriteSiteCount_eq_one`, `IsAsymmetricSimpleRandomWalk.thm_1_1_favoriteSiteCount_eq_frequently_ae` |
| Theorem 1.2 / Eq. (1.1) (`Hu-Song-Zhou-11-4.tex:108-113`) | `thm_1_2_limsup_favoriteSiteCount_div_log_log_eq_ae`, `IsAsymmetricSimpleRandomWalk.thm_1_2_limsup_favoriteSiteCount_div_log_log_eq_ae` |
| Eqs. (1.2)–(1.3) & $q < 1/2 \iff \delta > 0$ (`Hu-Song-Zhou-11-4.tex:119-127`) | `gammaParam`, `hParam`, `lambdaParam`, `thetaParam`, `deltaParam`, `deltaParam_pos_iff` |
| Lemma 2.1 & Eq. (2.1) (`Hu-Song-Zhou-11-4.tex:143-157`) | `prob_noReturnEver_eq_gammaParam`, `gammaSeq_one`, `gammaSeq_antitone_on_Ici`, `gammaParam_le_gammaSeq`, `gammaSeq_sub_gammaParam_isBigO` |
| Lemma 2.2 (`Hu-Song-Zhou-11-4.tex:161-166`) | `prob_walk_eq_of_even`, `prob_walk_eq_rpow_of_even` |
| Eq. (2.2) (`Hu-Song-Zhou-11-4.tex:168-172`) | `prob_return_after_half_le` |
| Lemma 2.3 (`Hu-Song-Zhou-11-4.tex:181-192`) | `prob_totalLocalTimeNat_eq` |
| Lemma 2.4 & Eq. (2.3) (`Hu-Song-Zhou-11-4.tex:197-202`) | `lem_2_4_maxLocalTime_div_log_tendsto_ae`, `IsAsymmetricSimpleRandomWalk.lem_2_4_maxLocalTime_div_log_tendsto_ae` |
| Proposition 2.5 (`Hu-Song-Zhou-11-4.tex:207-214`) | `prop_2_5_prob_totalLocalTimeNat_add_gt_le`, `prop_2_5_sup_prob_totalLocalTimeNat_add_gt_le` |
| Eq. (2.5) (`Hu-Song-Zhou-11-4.tex:258`) | `mem_eventC_iff_mem_eventCExists` |
| Eqs. (2.6), (3.10), (3.11) (`Hu-Song-Zhou-11-4.tex:249, 267, 547, 551`) | Disproofs `prob_eventB_inter_eventBTilde_sdiff_eventC_pos`, `exists_not_mem_eventC_of_mem_eventB_inter_eventBTilde`; adjusted formulations `mem_eventC_succ_iff`, `mem_eventC_iff_mem_eventB_and_eventBTildeClosed` (see `## Formalization Notes`) |
| Lemma 3.1 (`Hu-Song-Zhou-11-4.tex:275-283`) | `lem_3_1_prob_sum_indicator_gt_ge`, `lem_3_1_prob_card_filter_gt_ge` |
| Lemma 3.2 (`Hu-Song-Zhou-11-4.tex:298-303`) | `lem_3_2_prob_frequently_ge` |
| Lemma 3.3 (`Hu-Song-Zhou-11-4.tex:386-395`) | `lem_3_3_prob_iUnion_compl_eventD_inter_eventE_le`, `lem_3_3_eventually_eventD_inter_eventE_ae`, `lem_3_3_prob_eventually_eventD_inter_eventE_eq_one` |
| Lemma 3.4 (`Hu-Song-Zhou-11-4.tex:540-542`) | `eventually_mem_eventC_iff_mem_eventB_of_eventually_D_inter_E`, `lem_3_4_eventually_eventC_iff_eventB_ae` |
| Eq. (3.16) (`Hu-Song-Zhou-11-4.tex:597-603`) | `limsup_maxFavAtLevel_div_log_eq_theta_ae` |
| Degeneracy at $p = 1$ (`Hu-Song-Zhou-11-4.tex:72-78, 103-113`) | `thm_1_1_false_at_one`, `thm_1_2_degenerate_at_one` (see `## Formalization Notes`) |
| Non-vacuity witness | `canonicalRealization_isAsymmetricSimpleRandomWalk`, `nonvacuity_main_theorems_witness` |
