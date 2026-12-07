# Further results on $r$-Euler-Mahonian statistics (`arXiv:2501.12083v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kaimei Huang and Sherry H. F. Yan, *"Further results on $r$-Euler-Mahonian statistics"* (`arXiv:2501.12083v1`, `Advances in Applied Mathematics`, DOI `10.1016/j.aam.2025.102882`).

All formalized results in `Papers.arxiv_2501_12083` and the underlying `PaperLib` modules are verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Formalization Notes

This document records statement discrepancies and minor typographical notes observed while formalizing Kaimei Huang and Sherry H. F. Yan, *"Further results on $r$-Euler-Mahonian statistics"* (`arXiv:2501.12083v1`, DOI `10.1016/j.aam.2025.102882`), referring to line numbers in `main.tex`. All theorems and repairs in `Papers/arxiv_2501_12083/` are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Note

### 1. Missing lower bound $x + 1 \ge \ell$ in Lemma `\label{lemgamma2}` (`main.tex:980–1010`)

- **Source text (`main.tex:980–993, 1003`, `arXiv:2501.12083v1`)**: Lemma `\label{lemgamma2}` fixes $g, \ell \ge 1$ and $\tau \in \mathfrak{S}_n$ with $\tau_k = x \ge g$, $k \le x \le k + (g - 1)$, and $i \in g\mathrm{Excp}_\ell(\tau)$ for all $x - (g - 1) \le i < k$, and concludes Eqs. `\label{mainlem1}` and `\label{mainlem2}`:
  $$|\{i \mid \tau_i > x,\; \tau_i \notin g\mathrm{Excl}_\ell(\tau),\; i < k\}| = 0, \qquad |\{i \mid \tau_i < x,\; \tau_i \notin g\mathrm{Excl}_\ell(\tau),\; i > k\}| = p + g - 1.$$
  In the proof (`main.tex:1003`), the inference that any $y > x$ at position $z < x - (g - 1)$ belongs to $g\mathrm{Excl}_\ell(\tau)$ from $y > z + (g - 1)$ omits the level requirement $y \ge \ell$ (equivalently $x + 1 \ge \ell$, since $y \ge x + 1$).
- **Counterexample (`Papers.arxiv_2501_12083.exists_counterexample_nexc_count_without_level_bound`)**: On $\mathfrak{S}_5$ (`Perm (Fin 5)`) with $g = 1$, $\ell = 4$, $\tau = 32145$ (`Equiv.swap (0 : Fin 5) (2 : Fin 5)`), and $k = 2$ (0-indexed `1`, so $x = \tau_2 = 2$), all literal hypotheses of `\label{lemgamma2}` hold ($g = 1 \le 2 = x$, $k \le x \le k + (g - 1)$, and $[2, 2)$ is empty), yet position $i = 1$ has $\tau_1 = 3 > 2$ with $3 < 4 = \ell$ (so $3 \notin 1\mathrm{Excl}_4(\tau)$). Hence the first count is $|\{1\}| = 1 \neq 0$ and the second count is $|\{3\}| = 1 \neq 0 + 0$.
- **Repair (`Papers.arxiv_2501_12083.card_nexc_gt_lt_eq_zero`, `Papers.arxiv_2501_12083.card_nexc_lt_gt_eq_add`)**: Adding the sharp hypothesis $x + 1 \ge \ell$ (`ℓ ≤ (τ k).val + 2` in 0-indexed coordinates) makes both `\label{mainlem1}` and `\label{mainlem2}` true as stated. Every application of Lemma `\label{lemgamma2}` in the proof of Lemma `\label{lemgamma1}` satisfies $x + 1 \ge \ell$, so all downstream results hold unconditionally.

### 2. Strict vs. non-strict level inequality in Lemmas `\label{lemgamma3}` and `\label{lemgamma4}` (`main.tex:1216–1217, 1229, 1262`)

- **Source text (`main.tex:1216–1217, 1229, 1262`, `arXiv:2501.12083v1`)**: In the proofs of Lemma `\label{lemgamma3}` (`main.tex:1217`) and Lemma `\label{lemgamma4}` (`main.tex:1229, 1262`), the text writes $\sigma_x = \pi_x > \ell$, $\tau'_{r_k} > \ell$, and $\tau_{c_{k'}} > \ell$.
- **Boundary witness (`Papers.arxiv_2501_12083.gammaAt_level_eq_boundary_witness`)**: By the definition of improperness (`main.tex:492–493`) and $x \in \mathcal{C}(\pi)$, one has $\pi_x \ge \ell$ rather than $\pi_x > \ell$; when $g = 1$, $\ell \le \pi_x < g + \ell = \ell + 1$ forces equality $\pi_x = \ell$. Specifically, on $\mathfrak{S}_2$ (`Perm (Fin 2)`) with $g = 1$, $\ell = 2$, $\pi = 21$ (`Equiv.swap (0 : Fin 2) (1 : Fin 2)`), and $x = 1$ (0-indexed `0`), we have $x \in \mathcal{C}(\pi)$ with $\pi_x = 2 = \ell$, and $\tau' = \gamma_{2,1,2}(\pi, 0) = 321$ satisfies `¬ IsProperPerm 1 2 τ'` (`InPermSet3 1 2 _ τ'`) with $\tau'_{r_0} = 2 = \ell$.
- **Repair (`Papers.arxiv_2501_12083.gammaMap_mem_inPermSet3`, `Papers.arxiv_2501_12083.gammaMap_injOn`)**: Both lemmas are proved with the exact weak inequality $\ge \ell$ (`ℓ ≤ (τ L[j]).val + 1`) matching the definition of improper permutations.

### Minor Typographical Notes

These slips in `main.tex` (`arXiv:2501.12083v1`) do not affect any formalized theorem statement:

- `main.tex:379`: cites `Liu \cite{Han}` instead of `Liu \cite{Liujcta}` for the bijective proof of equidistribution of $(g\mathrm{exc}, g\mathrm{den})$ and $(g\mathrm{des}, g\mathrm{maj})$.
- `main.tex:831`: the final line of the proof of Lemma `\label{lembeta1}` prints $g\mathrm{den}_r(\pi) + c$ instead of $g\mathrm{den}_\ell(\pi) + c$.
- `main.tex:1211`: the proof of Lemma `\label{lemgamma3}` refers to Step 4 of $\gamma_{n,g,\ell}$ as replacing $e'_i$ with $e'_{i-1}$ for $2 < i \le m$, whereas the definition (`main.tex:934`) and inverse recovery (`main.tex:1226`) use $1 < i \le m$.
- `main.tex:1216`: writes $\tau'_{i_k} > \ell$ instead of $\tau'_{r_k} \ge \ell$ (cf. `main.tex:1205, 1217`).
- `main.tex:1647`: the proof of Theorem `\label{thden2}` writes "$g$-gap-$\ell$-level-den-labeling" where the construction (`main.tex:1656`) and Lemma `\label{lembeta*}` (`main.tex:1561`) use the $g$-gap-$(g+\ell)$-level-den-labeling for $x \in \mathcal{B}^*(\pi)$ (which agrees with the $g$-gap-$\ell$-level-den-labeling on $\mathcal{A}(\pi)$ and on indices $x \ge \ell$ by Remark `\label{re1}`).

## Source & Attribution

- **Title**: *Further results on $r$-Euler-Mahonian statistics*
- **Author(s)**: Kaimei Huang, Sherry H. F. Yan
- **Copyright**: Copyright © 2025 Kaimei Huang, Sherry H. F. Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.12083 (`arXiv:2501.12083v1`); DOI: https://doi.org/10.1016/j.aam.2025.102882; *Advances in Applied Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

The formalization covers every compiled definition, construction, intermediate lemma, theorem, remark, and concrete verification table in `main.tex` (`arXiv:2501.12083v1`), built on shared `0`-indexed permutation statistic carriers (`Equiv.Perm (Fin n)`) from `PaperLib.Combinatorics.Enumerative.EulerMahonian` and `PaperLib.Combinatorics.Mahonian.Basic`:

- **Main Equidistribution Theorems (`Papers/arxiv_2501_12083/MainResults.lean`)**:
  - **Conjecture 1.2 / Liu's Conjecture 2**: `Papers.arxiv_2501_12083.conjecture2` and `sum_pow_gapLevelExc_gapLevelDen_eq` prove that `(gGapLevelExcedanceCount · g ℓ, gGapLevelDenert · g ℓ)` is `(g + ℓ - 1)`-Euler-Mahonian for all `1 ≤ g` and `1 ≤ ℓ`.
  - **Conjecture 1.1 / Liu's Conjecture 1**: `Papers.arxiv_2501_12083.conjecture1` specializes `g = 1` to show `(gGapLevelExcedanceCount · 1 ℓ, gGapLevelDenert · 1 ℓ)` is `ℓ`-Euler-Mahonian for all `1 ≤ ℓ`.
  - **Theorem 1.3**: `Papers.arxiv_2501_12083.theorem1_3` and `sum_pow_gapLevelExc_gapLevelDen_add_eq` prove that `(gGapLevelExcedanceCount · g ℓ, gGapLevelDenert · g (g + ℓ))` is `(g + ℓ - 1)`-Euler-Mahonian for all `1 ≤ g` and `1 ≤ ℓ`.
  - **Bijections $\phi^{\den}_{n,g,\ell}$ and $\psi^{\den}_{n,g,\ell}$ (Theorems 3.1 and 4.5)**: `phiDenEquiv`, `gapLevelExc_phiDen`, `gapLevelDen_phiDen`, `psiDenEquiv`, `gapLevelExc_psiDen`, `gapLevelDen_add_psiDen`, and bivariate summation recurrences `sum_perm_succ_gapLevelExc_gapLevelDen` and `sum_perm_succ_gapLevelExc_gapLevelDen_add`.
  - **Classical Specializations and Insertion Lemmas**: `den_maj_equidistributed`, `sum_pow_den_eq_sum_pow_maj`, `sum_pow_inv_eq_sum_pow_maj_eq_qFactorial`, `rawlings_lemma`, `liu_lemma`, and `remark4_1_label_agreement`.
- **Table 1 Enumeration & Boundary Witness (`Papers/arxiv_2501_12083/Table1Witness.lean`)**:
  - `table1_all_rows` and `table1_bivariate_poly` verify all 24 rows and the bivariate generating polynomial for `(3des, 3maj)` and `(2exc_2, 2den_4)` on `Equiv.Perm (Fin 4)`.
  - `gammaAt_level_eq_boundary_witness` provides an explicit `g = 1, ℓ = 2` boundary witness on `Perm (Fin 2)` for Lemmas `\label{lemgamma3}` and `\label{lemgamma4}`.
- **Formalization notes & Statement Repairs (`## Formalization Notes`)**:
  - Lemma `\label{lemgamma2}` (`main.tex:980–1010`) requires the level lower bound $x + 1 \ge \ell$ (`ℓ ≤ (τ k).val + 2`); `exists_counterexample_nexc_count_without_level_bound` witnesses the failure on `Perm (Fin 5)` without this bound, while `card_nexc_gt_lt_eq_zero` and `card_nexc_lt_gt_eq_add` establish the amended identities.
  - The proofs of Lemmas `\label{lemgamma3}` and `\label{lemgamma4}` write strict `> \ell` where the definition of improperness uses `≥ \ell`; `gammaMap_mem_inPermSet3` and `gammaMap_injOn` use the exact `≥ \ell` definition, corroborated by `gammaAt_level_eq_boundary_witness`.
  - See `## Formalization Notes` for full details and minor typographical notes.

## Module Map

- `Papers/arxiv_2501_12083.lean` — Top-level entry point exporting all 17 leaf modules under `Papers.arxiv_2501_12083`.
- `Papers/arxiv_2501_12083/Defs.lean` — Prefix index sets (`prefixA`, `prefixB`, `prefixC`, `prefixBStar`) and codomain partition predicates (`InPermSet`, `InPermSet1`, `IsProperPerm`, `InPermSet2`, `InPermSet3`).
- `Papers/arxiv_2501_12083/DenLabel.lean` — The $g$-gap-$\ell$-level-den-labeling (`denLabel`) and threshold characterizations.
- `Papers/arxiv_2501_12083/DomainLabel.lean` — The $g$-gap-$(g+\ell)$-level-den-labeling (`addLevelDenLabel`), Remark 4.1 label-coincidence lemmas, and domain partitions (`InDomainX`, `InDomainY`, `InDomainZ`, `InDomainW`, `InDomainYStar`).
- `Papers/arxiv_2501_12083/Step1Counting.lean` — Common Step-1 cyclic value shift (`shiftAddLevelCycle`, `shiftAddLevelVal`, `minAddLevelLetter`), amended Lemma `\label{lemgamma2}`, and its `Perm (Fin 5)` counterexample.
- `Papers/arxiv_2501_12083/ListPermHelpers.lean` — Shared list-permutation transport (`permOfListPerm`, `moveIdxPerm`), subword inversion formulas, and left-rotation machinery (`rotDownPerm`).
- `Papers/arxiv_2501_12083/BetaGen.lean` — Parameterized Step 1–3 construction (`prefixPermMid`, `betaGen`) shared between $\beta_{n,g,\ell}$ and $\beta^*_{n,g,\ell}$.
- `Papers/arxiv_2501_12083/BetaGenDen.lean` — Unified Denert increment (`betaGen_gapLevelDen`) and inverse recovery (`betaGen_eq_imp_recover`) for `betaGen`.
- `Papers/arxiv_2501_12083/Beta.lean` — Instantiation $\beta_{n,g,\ell}$ (`betaMap`), Facts $1'$–$5'$, and Lemmas `\label{lembeta1}` and `\label{lembeta2}`.
- `Papers/arxiv_2501_12083/BetaStar.lean` — Instantiation $\beta^*_{n,g,\ell}$ (`betaStarMap`) and Lemma `\label{lembeta*}`.
- `Papers/arxiv_2501_12083/Alpha.lean` — Construction $\alpha_{n,g,\ell}$ (`alphaMap`), Facts 1–5, and Lemmas `\label{lemalpha1}`, and `\label{lemalpha*}`.
- `Papers/arxiv_2501_12083/Gamma.lean` — Four-step construction $\gamma_{n,g,\ell}$ (`gammaMap`), Facts $1''$–$5''$, and excedance preservation (`gapLevelExc_gammaMap`).
- `Papers/arxiv_2501_12083/GammaDenSteps.lean` — Step 1–2 label decomposition and counting identities (`sum_gapLevelExcp_gammaStep2`, `wordInvCount_nexc_gammaStep2`) for $\gamma_{n,g,\ell}$.
- `Papers/arxiv_2501_12083/GammaDen.lean` — Step 2–4 excedance-word inversion counts and Denert increment `gapLevelDen_gammaMap` (Lemma `\label{lemgamma1}`).
- `Papers/arxiv_2501_12083/GammaProofs.lean` — Codomain membership (`gammaMap_mem_inPermSet3`, Lemma `\label{lemgamma3}`) and injectivity (`gammaMap_injOn`, Lemma `\label{lemgamma4}`).
- `Papers/arxiv_2501_12083/Delta.lean` — Construction $\delta_{n,g,\ell}$ (`deltaMap`), identification with `gapLevelLiuInsert`, Facts A–C, Claim 1, and Lemmas `\label{lemdelta1}`, and `\label{lemdelta*}`.
- `Papers/arxiv_2501_12083/Table1Witness.lean` — Exhaustive verification of Table 1 on `Perm (Fin 4)` and the `g = 1, ℓ = 2` boundary witness.
- `Papers/arxiv_2501_12083/MainResults.lean` — Piecewise bijections `phiDenEquiv` and `psiDenEquiv`, `conjecture2`, `conjecture1`, `theorem1_3`, and specializations.

### Supporting `PaperLib` Modules

- `PaperLib.Combinatorics.Enumerative.EulerMahonian.ADenert`: subword inversion bridges, $(g, h)$-level excedance words, Han's $a$-Denert statistic and its specialization `aDenert_eq_gGapLevelDenert`, and generating-polynomial equivalences.
- `PaperLib.Combinatorics.Enumerative.EulerMahonian.RawlingsInsertion`: Rawlings's $r$-major insertion bijection (`rawlingsInsert`) and proof of Lemma `\label{Raw}`.
- `PaperLib.Combinatorics.Enumerative.EulerMahonian.LiuInsertion` and `LiuDenert`: Liu's $(g, h)$-level insertion bijection (`gapLevelLiuInsert`), proof of Lemma `\label{Liu}`, and proof that `gGapLevelDenert g ℓ` is Mahonian for all `1 ≤ g` and `1 ≤ ℓ` via Han's $a$-Denert theorem.
