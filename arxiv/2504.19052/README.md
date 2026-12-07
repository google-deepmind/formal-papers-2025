# Formalization of *"On the Largest Prime factor of the $k$-generalized Pell numbers"*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Herbert Batte, *"On the Largest Prime factor of the $k$-generalized Pell numbers"* (`arXiv:2504.19052v1`), proving both main theorems (Theorems 1.1 and 1.2), all intermediate lemmas, the Table 1.1 values, and the formalization note analysis for Lemma 2.2 under standard Lean axioms together with the `PaperLib` megatheorem `PaperLib.NumberField.matveev_reducedDegree_linearForm_log` (Matveev's lower bound for linear forms in logarithms, invoked via `PaperLib.Real.satisfiesMatveevBound_of_ne_zero`).

## Formalization Notes

Source paper: Herbert Batte, *"On the Largest Prime factor of the $k$-generalized Pell numbers"*, `arXiv:2504.19052` (v1), `main.tex`.

### 1. Floor-rounded approximation lattice vs. nearest-integer threshold in Lemma 2.2

- **Location**: `main.tex`, Section 2.3, lines 269–282 (Lemma 2.2, citing Lemma VI.1 of Smart 1998).
- **Note**: The approximation lattice matrix $\mathcal{A}$ (lines 269–275) and target vector $y = (0, \dots, 0, -\lfloor C \eta_0 \rfloor)$ (line 276) are defined with floor rounding $\lfloor C \eta_i \rfloor$, which introduces a one-sided rounding error bounded by $1$ per coordinate, yet Lemma 2.2 (line 278) uses the nearest-integer threshold $T := (1 + \sum_{i=1}^{k} X_i)/2$ (which assumes symmetric rounding error $\le 1/2$ per coordinate) and weak inequality $c_2^2 \ge T^2 + S$ (instead of the strict condition $c_2^2 > (2T)^2 + S$ for floor rounding, or nearest-integer rounding `round (C * η i)` with $c_2^2 > T^2 + S$). Under the literal floor-rounded statement with $T = (1 + \sum_{i=1}^{k} X_i)/2$, the bound fails even when all standing and local hypotheses hold (including $\mathbb{Q}$-linear independence of $\eta_0, \eta_1, \dots, \eta_k$ and an LLL-reduced basis $B$ of the floor lattice).
- **Formal counterexample (standard Lean axioms only)**: `Papers.arxiv_2504_19052.lemma_2_6_floor_counterexample` in `Papers/arxiv_2504_19052/SmartAndGuzman.lean`. In dimension $k = 2$, taking $C = 1$, $X = (1, 1)$, $x = (1, 1)$, $\eta_0 = 1 - \sqrt{2}/1000$, $\eta_1 = 3 - \sqrt{3}/1000$, $\eta_2 = -4 - \sqrt{5}/1000$, $c_3 = c_4 = 1$, and $H = 5$ satisfies every hypothesis (including $\mathbb{Q}$-linear independence, LLL-reducedness of the floor lattice basis, and $c_2^2 = 5 > 13/4 = T^2 + S$), while $x_1 = 1 \ne 0$ and $H = 5 > \log 2 = \frac{1}{c_4}(\log(C c_3) - \log(\sqrt{c_2^2 - S} - T))$.
- **Adjusted formulations proved** (standard Lean axioms only):
  - `Papers.arxiv_2504_19052.smart_lemma_vi_1_round` and `Papers.arxiv_2504_19052.smart_lemma_vi_1_round_of_lll`: using nearest-integer rounding `round (C * η i)` with $T = (1 + \sum_{i=1}^k X_i)/2$ and $S + T^2 < c_2^2$.
  - `Papers.arxiv_2504_19052.smart_lemma_vi_1_floor` and `Papers.arxiv_2504_19052.smart_lemma_vi_1_floor_of_lll`: retaining floor rounding $\lfloor C \eta_i \rfloor$ with threshold $2T = 1 + \sum_{i=1}^k X_i$ and $S + (2T)^2 < c_2^2$.
- **Impact on main theorems**: None. Both Theorem 1.1 and Theorem 1.2 remain true and are proved in `Papers/arxiv_2504_19052/MainResults.lean` (under standard Lean axioms together with the `PaperLib` megatheorem `PaperLib.NumberField.matveev_reducedDegree_linearForm_log`).

### 2. Minor typographical notes (non-substantive)

- **Unused variable in Theorem 1.2 statement (`main.tex` lines 93 and 570)**: The statement of Theorem 1.2 and the opening of Section 4 list non-negative integers "$n, k, a, b, c, d, e$" even though equation (1.1) is $P_n^{(k)} = 2^a \cdot 3^b \cdot 5^c \cdot 7^d$ with no variable $e$. Formalized without the unused variable $e$.
- **Matrix dimension typo in Section 4.2 display (`main.tex` lines 679–688 and 711–720)**: The displayed approximation matrices $\mathcal{A}$ in Section 4.2.1 and Section 4.2.2 print $7$ rows and $6$ columns with an extra all-zero sixth row $(0, 0, 0, 0, 0, 0)$ (and a $7$-entry vector $y = (0,0,0,0,0,0,0)$ in line 688 vs. a $6$-entry vector in line 720), whereas the general definition in Section 2.3 (lines 269–275) is a $k \times k$ matrix with $(k-1) \times (k-1)$ identity block above the scaled-logarithm row. In Lean, `smartApproxMatrix` in `SmartAndGuzman.lean` is an exact square $k \times k$ matrix, and the numerical reductions in `LargeKReduction.lean` and `SmallKReductionPart1.lean`–`SmallKReductionPart7.lean` are certified directly via `abs_inhomLinearForm_ge_of_mul_distInt` and pure-`Nat` fixed-point arithmetic (`FixedPointEngine.lean`, `LogCertConstants.lean`).

## Source & Attribution

- **Title**: *On the Largest Prime factor of the $k$-generalized Pell numbers*
- **Author(s)**: Herbert Batte
- **Copyright**: Copyright © 2025 Herbert Batte (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.19052 (`arXiv:2504.19052v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live in `namespace Papers.arxiv_2504_19052` under `Papers/arxiv_2504_19052/`, built on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` (including `Int.IsKPellSequence`, `Int.kPellStdSeq`, `Int.kPellCharPoly`, `Int.kPellRoot`, and `Int.kPellBinetCoeff` from `PaperLib.Data.Int.KPell` and `PaperLib.Data.Int.KPellBinet`).

| Paper Result (`main.tex`, `arXiv:2504.19052v1`) | Lean Declaration (`Papers.arxiv_2504_19052.*`) |
| --- | --- |
| Table 1.1 (lines 56–74) | `kPell_table_values` (`KPellIdentities.lean`) |
| Theorem 1.1 (lines 80–86) | `theorem_1_1`, `theorem_1_1_of_isKPellSequence` (`MainResults.lean`) |
| Theorem 1.2 and equation (1.1) (lines 88–97) | `theorem_1_2`, `theorem_1_2_iff`, `theorem_1_2_of_isKPellSequence`, `maxPrimeFacConv_kPellStdSeq_le_seven_iff` (`MainResults.lean`) |
| Theorem 2.1 (Matveev, Section 2.2, lines 202–209) | `log_abs_prod_zpow_sub_one_gt_of_mem` (`HeightsAndMatveev.lean`) |
| Lemma 2.1 (Section 2.3, lines 252–263) | `lllC2_le_latticeDist` (`LatticeAndLLL.lean`) |
| Lemma 2.2 (Section 2.3, lines 269–282) | `lemma_2_6_floor_counterexample` (disproof of literal floor statement), `smart_lemma_vi_1_round`, `smart_lemma_vi_1_floor`, `smart_lemma_vi_1_round_of_lll`, `smart_lemma_vi_1_floor_of_lll` (adjusted formulations; `SmartAndGuzman.lean`) |
| Lemma 2.3 (Section 2.3, lines 284–285) | `lt_two_pow_mul_log_pow_of_div_log_pow_lt`, `lt_two_mul_log_of_div_log_lt` (`SmartAndGuzman.lean`) |
| Lemma 3.1 (Section 3.1, lines 293–297) | `lemma_3_1` (`Section3Bounds.lean`) |
| Section 4.1 ($4 \le n \le k + 1$, lines 571–587) | `fib_eq_sevenSmooth_iff`, `kPellStdSeq_not_sevenSmooth_of_le_add_one`, `add_one_lt_of_kPellStdSeq_eq_sevenSmooth` (`SmoothFibonacci.lean`) |
| Lemma 4.1(a)–(b) (Section 4.2, lines 590–603) | `lemma_4_1_a`, `lemma_4_1_b` (`Section4Bounds.lean`) |
| Section 4.2.2 ($k > 2500$ and $k > 1100$, lines 696–726) | `le_8775_of_sevenSmooth_of_gt_2500`, `le_2500_of_sevenSmooth`, `le_1181_of_sevenSmooth`, `le_1100_of_sevenSmooth`, `no_sevenSmooth_of_gt_1100` (`LargeKReduction.lean`) |
| Section 4.2.1 ($2 \le k \le 1100$, lines 654–694) | `le_60_of_sevenSmooth_2_100`, `le_60_of_sevenSmooth_101_250`, `le_60_of_sevenSmooth_251_400`, `le_60_of_sevenSmooth_401_478`, `no_sevenSmooth_479_540`, `no_sevenSmooth_541_725`, `no_sevenSmooth_726_910`, `no_sevenSmooth_911_1100` (`SmallKReductionPart1.lean`–`SmallKReductionPart7.lean`) and `kPellStdSeq_eq_sevenSmooth_iff_of_le_sixty` (`FiniteSearch.lean`) |

## Module Map

- `Papers/arxiv_2504_19052/KPellIdentities.lean`: Section 1.1, Table 1.1, `maxPrimeFacConv`, Kiliç's Fibonacci identities, Perron irreducibility, subdominant root bounds, Binet coefficient non-integrality, and prime-exponent bounds.
- `Papers/arxiv_2504_19052/HeightsAndMatveev.lean`: Section 2.2 logarithmic Weil height bounds, Rosser–Schoenfeld prime bounds, irrationality of $\frac{5 - \sqrt{5}}{10} \varphi^{2n}$, and Matveev specializations (Theorem 2.1) for $\Gamma_1$ and $\Gamma_2$.
- `Papers/arxiv_2504_19052/LatticeAndLLL.lean`: Section 2.3 Euclidean column lattices, Gram–Schmidt orthogonalization, Lovász-reduced bases, $l(\mathcal{L}, y)$, and Lemma 2.1.
- `Papers/arxiv_2504_19052/SmartAndGuzman.lean`: Section 2.3 Lemma 2.2 (floor counterexample + nearest-integer and $2T$-floor repairs), inhomogeneous simultaneous-approximation multiplier inequality, and Guzmán–Sánchez–Luca Lemma 2.3.
- `Papers/arxiv_2504_19052/SmoothFibonacci.lean`: Section 4.1 Carmichael primitive divisor theorem for Fibonacci numbers, $\{2, 3, 5, 7\}$-smooth Fibonacci classification, and elimination of $4 \le n \le k + 1$.
- `Papers/arxiv_2504_19052/Section3Bounds.lean`: Section 3 Lemma 3.1, regime estimates ($k \le s$, $n \ge \varphi^{k/2}$, and $n < \varphi^{k/2}$ Cases I and II), sharp $\Gamma_2$ estimate, and conditional Theorem 1.1 under $2 < \mathcal{P}(P_n^{(k)})$.
- `Papers/arxiv_2504_19052/Section4Bounds.lean`: Section 4.2 sharp $O(\log k)$ Binet-coefficient height bound, Lemma 4.1(a)–(b), dyadic exponent-sum bucket bounds, and linear-form upper bounds for $\tau_1$ and $\tau_2$.
- `Papers/arxiv_2504_19052/FixedPointEngine.lean`: kernel-computable pure-`Nat` binary fixed-point arithmetic, binary exponentiation, `atanh` Taylor remainder bounds, and inhomogeneous simultaneous-approximation certificate checker.
- `Papers/arxiv_2504_19052/LogCertConstants.lean`: certified dyadic enclosures for $\log 2, \log 3, \log 5, \log 7, \log \varphi, \log(10/(5-\sqrt{5})), \varphi^{-2}$, Newton root bracketing for $\alpha(k)^{-1}$, and batch certificate checkers for $\tau_2 / \log \varphi$ and $\tau_1(k) / \log \alpha(k)$.
- `Papers/arxiv_2504_19052/LargeKReduction.lean`: four-round certified $\tau_2 / \log \varphi$ reduction eliminating all $k > 1100$.
- `Papers/arxiv_2504_19052/SmallKReductionBase.lean` and `SmallKReductionPart1.lean`–`SmallKReductionPart7.lean`: certified two-round $\tau_1(k) / \log \alpha(k)$ reductions for $2 \le k \le 1100$, reducing every solution to $n \le 60$.
- `Papers/arxiv_2504_19052/FiniteSearch.lean`: kernel-verified (`decide +kernel`) enumeration of $2 \le k \le 60$, $4 \le n \le 60$ and explicit witnesses for $P_4^{(2)} = 12$, $P_6^{(2)} = 70$, $P_6^{(3)} = 84$, and $P_{10}^{(5)} = 4116$.
- `Papers/arxiv_2504_19052/MainResults.lean`: Theorem 1.2, power-of-two elimination (`kPellStdSeq_ne_two_pow`, `two_lt_maxPrimeFacConv_kPellStdSeq`), and Theorem 1.1 (discharging the auxiliary $2 < \mathcal{P}(P_n^{(k)})$ assumption of `theorem_1_1_of_two_lt_maxPrimeFacConv` via Theorem 1.2).

## Scope

- **Self-contained elimination of external power-of-2 citation**: Rather than separately assuming Bachabi–Togbe (2024) in Section 3.1, `MainResults.lean` proves `kPellStdSeq_ne_two_pow` directly as a corollary of Theorem 1.2 (`theorem_1_2`) and uses it to discharge the $2 < \mathcal{P}(P_n^{(k)})$ hypothesis of `theorem_1_1_of_two_lt_maxPrimeFacConv`.
- **Formalization notes**: The floor-versus-round discrepancy in Lemma 2.2 (`main.tex` lines 269–282) is formally refuted (`lemma_2_6_floor_counterexample`) and amended (`smart_lemma_vi_1_round`, `smart_lemma_vi_1_floor`, `smart_lemma_vi_1_round_of_lll`, `smart_lemma_vi_1_floor_of_lll`). See [Formalization Notes](#formalization-notes).

## Axioms

This formalization uses the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the `PaperLib` megatheorem `PaperLib.NumberField.matveev_reducedDegree_linearForm_log` (Matveev 2000, *Izv. Math.* 64(6), Corollary 2.3), invoked through `PaperLib.Real.satisfiesMatveevBound_of_ne_zero` in `HeightsAndMatveev.lean`.
