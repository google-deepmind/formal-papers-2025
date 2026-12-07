# A note on Pólya urns: the winner may lead all the time (`arXiv:2506.14859`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A note on Pólya urns: the winner may lead all the time*
- **Author(s)**: Svante Janson
- **Copyright**: Copyright © 2025 Svante Janson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.14859v1 (`arXiv:2506.14859v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical statements and proof ingredients in the compiled source `sjN17.tex` (`arXiv:2506.14859`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s:

1. **Introduction asymptotic claims (`sjN17.tex`, lines 624–639)**:
   - When a colour `i₀` has strictly maximal replacement weight `m i₀ > m j` for all `j ≠ i₀` and `0 < x₀ i₀`, the proportion `X_n i₀ / ∑ j, X_n j` converges to `1` almost surely (`polyaUrnLaw_ae_tendsto_proportion_eq_one`, `ae_tendsto_proportion_eq_one_of_hasLaw`).
   - When `m j ≤ m i₀` for all `j ≠ i₀` and at least one other initially present colour `j₀ ≠ i₀` ties `m j₀ = m i₀`, the proportion of colour `i₀` converges almost surely to a random limit in `(0, 1)` (`polyaUrnLaw_ae_tendsto_limitProportion`, `exists_ae_tendsto_proportion_mem_Ioo_of_hasLaw`), and eventual strict majority and eventual strict plurality both occur with probability strictly between `0` and `1` (`polyaUrnLaw_eventually_isMajority_pos_and_lt_one`, `polyaUrnLaw_eventually_isPlurality_pos_and_lt_one`, and their `HasLaw` variants).
2. **Main two-colour theorem (`sjN17.tex`, lines 646–656)**:
   - If `0 < mw ≤ mb` and `w₀ < b₀` (including `w₀ = 0`), then `B_n > W_n` for all `n ≥ 0` with positive probability (`twoColorPolyaLaw_forall_white_lt_black_pos`, `forall_white_lt_black_pos_of_hasLaw`).
3. **Multi-colour remark (`sjN17.tex`, lines 751–764)**:
   - For any finite colour set `ι` with `m j ≤ m i₀` for all `j ≠ i₀`, if colour `i₀` holds a strict majority (respectively strict plurality) at time `0`, then it holds a strict majority (respectively strict plurality) at all times `n ≥ 0` with positive probability (`polyaUrnLaw_forall_isMajority_pos`, `polyaUrnLaw_forall_isPlurality_pos`, and their `HasLaw` variants; the plurality theorem also handles the one-colour `[Subsingleton ι]` edge case).

Every result is formalized both on the canonical path-law measures (`polyaUrnLaw`, `twoColorPolyaLaw`) and for arbitrary random processes `(X)` / `(B, W)` on any probability space via `ProbabilityTheory.HasLaw`. The introduction asymptotic claims gently relax the standing positive-initial-count assumption on non-maximal colours to requiring positivity only for `i₀` (and a tying colour `j₀` in the tied-weight case).

## Proof Architecture & Module Mapping

| Source section (`sjN17.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Urn definition, two-colour specialization, Markov prefix reordering (`612–623`, `712–749`) | `Defs.lean` | `polyaAdd`, `polyaUrnKernel`, `polyaUrnLaw`, `twoColorPolyaLaw`, `polyaUrnLaw_map_pair_eq_twoColorPolyaLaw`, `IsMajority`, `IsPlurality`, `polyaUrnLaw_pos_forall_of_pos_eventually` |
| Single-colour pure-birth asymptotics `(1)–(2)` & tail positivity (`674–684`, `704–705`) | `PureBirth.lean` | `pbProb`, `pbWait`, `pbArrival`, `pbCount`, `pbLimit`, `ae_tendsto_pbCount`, `pbProb_lt_pbLimit_pos`, `pbProb_pbLimit_lt_pos`, `nullSingletonClass_map_pbArrival_succ` |
| Multi-colour clock race & ratio limits `(3)–(5)` (`667–703`) | `ClockUrn.lean` | `pbUrnMeasure`, `pbUrnCounts`, `pbUrnTime`, `pbUrnState`, `pbUrnWinner`, `ae_tendsto_exp_mul_pbUrnState`, `ae_tendsto_ratio_pbUrnState_of_lt`, `ae_tendsto_ratio_pbUrnState_of_eq`, `iIndepFun_pbLimit` |
| Distributional embedding `(B_n, W_n) = (\overline{B}_{\tau_n}, \overline{W}_{\tau_n})` (`659–672`) | `Embedding.lean` | `hasLaw_pbUrnState` |
| Asymptotic proportions, main theorem, and multi-colour remark (`624–656`, `751–764`) | `MainResults.lean` | `limitProportion`, `polyaUrnLaw_ae_tendsto_proportion_eq_one`, `polyaUrnLaw_ae_tendsto_limitProportion`, `polyaUrnLaw_eventually_isMajority_pos_and_lt_one`, `polyaUrnLaw_eventually_isPlurality_pos_and_lt_one`, `twoColorPolyaLaw_forall_white_lt_black_pos`, `polyaUrnLaw_forall_isMajority_pos`, `polyaUrnLaw_forall_isPlurality_pos` (plus `_of_hasLaw` forms) |
| Public umbrella export | `Papers/arxiv-2506.14859.lean` | Re-exports all five modules under `Papers.arxiv_2506_14859` |
