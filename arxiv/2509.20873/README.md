# Explicit zero-free regions for automorphic $L$-functions (`arXiv:2509.20873v1`)

Lean 4 formalization of all compiled definitions, intermediate lemmas, propositions, and main theorems of Steven Creech, Alia Hamieh, Simran Khunger, Kaneenika Sinha, Jakob Streipel, and Kin Ming Tsang, *Explicit zero-free regions for automorphic $L$-functions* (`arXiv:2509.20873v1`, source file `ZFR-MF-Sept2025.tex`), placed strictly inside `namespace Papers.arxiv_2509_20873`.

## Formalization Notes

The notes below record three mathematical discrepancies encountered while formalizing Steven Creech, Alia Hamieh, Simran Khunger, Kaneenika Sinha, Jakob Streipel, and Kin Ming Tsang, *Explicit zero-free regions for automorphic $L$-functions* (`arXiv:2509.20873v1`, `ZFR-MF-Sept2025.tex`), together with the Lean repairs and explicit witnesses committed in `Papers/arxiv_2509_20873/`.

### 1. Lemma 5.2 (`t = 0`) and Theorem 1.1 at Simple Real Zeros

- **Source location**: `ZFR-MF-Sept2025.tex`, Lemma 5.2 (`\label{lem: j_f(sigma,t) bound}`, lines 875–910, proof at Eq. `\label{eqn:sum-zeros-jf(sigma,0)}` lines 977–981) and Theorem 1.1 (`\label{main-thm}`, lines 186–196).
- **Observation**: At `t = 0`, Eq. `(eqn:sum-zeros-jf(sigma,0))` estimates the zero sum by dropping both $\rho_0$ and $\overline{\rho_0}$:
  $$-\mathrm{Re}\!\left(\sum_\rho \frac{1}{\sigma - \rho} - \frac{1}{\sqrt{5}}\sum_\rho \frac{1}{\sigma_1 - \rho}\right) \le -\left(F(\sigma, \rho_0) - \frac{1}{\sqrt{5}}F(\sigma_1, \rho_0) + F(\sigma, \overline{\rho_0}) - \frac{1}{\sqrt{5}}F(\sigma_1, \overline{\rho_0})\right).$$
  This requires $\rho_0 \neq \overline{\rho_0}$ (that is, $\mathrm{Im}(\rho_0) \neq 0$) or a real zero of multiplicity $\ge 2$, because a simple real zero $\rho_0 = \overline{\rho_0} \in (1/2, 1)$ enters the sum only once with weight $1$. In the quadratic polynomial $u^2 j_0(\sigma, 0) + 2u j_f(\sigma, 0) + j_{f,2}(\sigma, 0)$ (Section 7), replacing $-2/(\sigma - \beta_0)$ by $-1/(\sigma - \beta_0)$ leaves zero weight $2u \le u^2 + 1$ (total pole weight), so no choice of $u$ can eliminate a simple real zero by the quadratic argument alone; more generally, any Stechkin differencing with a nonnegative symmetric-power polynomial at `t = 0` cannot prove `16.7053` at simple real zeros.
- **Witness**: In [AuxBoundsOdd.lean](Papers/arxiv_2509_20873/AuxBoundsOdd.lean), `simpleRealZeroLData` constructs a concrete entire, self-dual, growth-order $\le 1$ `TauCeti.LFunctions.AnalyticLFunctionData` record whose completed function `(s - 3 / 4) * (s - 1 / 4)` has a simple real zero at $\rho_0 = 3/4 \in (1/2, 1)$ (`simpleRealZeroLData_props`, `simpleRealZeroLData_completedZeroMult_three_fourths`), and `simpleRealZeroLData_stechkin_pair_step_false` proves under standard Lean axioms that the claimed `-2 / (\sigma - \beta_0) + 1.2` upper bound fails at $\sigma = 1.1$. **Scope note**: this witness refutes *only* the abstract conjugate-pair zero-sum proof step Eq. `(eqn:sum-zeros-jf(sigma,0))` on general self-dual order-$\le 1$ `AnalyticLFunctionData`; it does **not** disprove Lemma 5.2 or Theorem 1.1 on `HeckeRing.GL2.Newform N k` (where `16.7053` at simple real zeros is an unproved gap in the preprint's proof and is expected to hold under GRH).
- **Formalization & Repair**:
  1. `stechkinDiff_one_zero_bound` ([AuxBoundsOdd.lean](Papers/arxiv_2509_20873/AuxBoundsOdd.lean)) and `main_thm_of_im_ne_zero_or_mult_two` ([ZeroFreeSmallT.lean](Papers/arxiv_2509_20873/ZeroFreeSmallT.lean)) formalize the paper's exact `16.7053` / `16.9309` piecewise bound with the explicit condition `t ≠ 0 ∨ 2 ≤ (f.symmPowerLData 1).completedZeroMult (β + i t)`.
  2. To cover simple real zeros unconditionally without invoking Hoffstein–Ramakrishnan (1995) as an extra pillar, `zero_free_real_zero_unconditional` ([ZeroFreeSmallT.lean](Papers/arxiv_2509_20873/ZeroFreeSmallT.lean)) specializes the paper's own Section 4 quartic inequality directly at `t = 0` (`r_real = 0.08258`), yielding the explicit bound $\beta < 1 - \frac{1}{69.32 \log(k N)}$ on every zero $\beta \in (1/2, 1)$ at `t = 0` (already a $>6\times$ improvement over the prior published bound `445.994` of Hoey et al. 2023). `main_thm_unconditional` and `nonvanishing_region_unconditional` combine both regimes cleanly across all $s \in \mathbb{C}$.

### 2. Section 7 Very-Small-`t` Quadratic Formula and Weight `u = 1` Parameter

- **Source location**: `ZFR-MF-Sept2025.tex`, Section 7, lines 1515–1533.
- **Observation**: Solving the inequality $\frac{4(r_1 + c)}{(r_1 + c)^2 + \gamma^2} \le \frac{2}{r_1} + 3\kappa$ at weight $u = 1$ gives $(2 + 3\kappa r_1)(r_1 + c)^2 - 4 r_1 (r_1 + c) + (2 + 3\kappa r_1)\gamma^2 \le 0$. Its exact solution has $-3\kappa r_1^2 + \sqrt{4 r_1^2 - 4\gamma^2 - 12\kappa r_1 \gamma^2 - 9\kappa^2 r_1^2 \gamma^2}$ in the numerator rather than the displayed `-3 r_1 \kappa + \sqrt{4 r_1^2 - 4\gamma^2 - 12 r_1 \gamma^2 \kappa - 9 r_1^2 \gamma^2 \kappa}` (missing a factor of $r_1$ on $-3\kappa r_1$ and a factor of $\kappa$ on $-9 r_1^2 \gamma^2 \kappa$). Moreover, with $\gamma = 0.30992$, the $u = 1$ quadratic inequality achieves at most $c \approx 0.0598447 < 1/16.7053 \approx 0.0598612$ (at $r_1 \approx 0.6750$, corresponding to $1/c \approx 16.7099 > 16.7053$).
- **Formalization**: Using the weighted quadratic trigonometric polynomial $0 \le (u + \lambda_f(n))^2 = u^2 + 2u\lambda_f(n) + \lambda_{f,2}(n)$ (`quadratic_positivity_weighted` in [Defs.lean](Papers/arxiv_2509_20873/Defs.lean)) with $u = 1.189$ and $r_1 = 0.684$ yields $4 u x_1 / (x_1^2 + \gamma^2) > (u^2 + 1)/r_1 + (2 u + 1)\kappa$ at $x_1 = r_1 + 1/16.7053$, proving `zero_free_very_small_t` ([ZeroFreeSmallT.lean](Papers/arxiv_2509_20873/ZeroFreeSmallT.lean)) with the exact paper constant `16.7053`.

### 3. Section 7 Intermediate-`t` Parameter `r_2` Selection

- **Source location**: `ZFR-MF-Sept2025.tex`, Section 7, lines 1598–1609.
- **Observation**: Setting $r_2 = \frac{\sqrt{AB} - B}{C\kappa + \delta} \approx 0.11594$ with $\delta = 1.62622$ gives $\frac{A + B - 2\sqrt{AB}}{C\kappa + \delta} \approx 0.05906356 = 1/16.930915 < 1/16.9309$, because maximizing $f_\delta(r_2)$ ignores the variation of the $\gamma$-dependent terms in $r_2$.
- **Formalization**: Choosing $r_2 = 0.1133$ and checking the full Section 7 intermediate-$t$ inequality (`zero_free_intermed_t` in [ZeroFreeSmallT.lean](Papers/arxiv_2509_20873/ZeroFreeSmallT.lean)) achieves a clean positive margin (`> 0.045`), rigorously proving the paper's exact constant `16.9309`.

## Source & Attribution

- **Title**: *Explicit zero-free regions for automorphic $L$-functions*
- **Author(s)**: Steven Creech, Alia Hamieh, Simran Khunger, Kaneenika Sinha, Jakob Streipel, Kin Ming Tsang
- **Copyright**: Copyright © 2025 Steven Creech, Alia Hamieh, Simran Khunger, Kaneenika Sinha, Jakob Streipel, Kin Ming Tsang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.20873 (`arXiv:2509.20873v1`); arXiv math.NT (2025-09-25)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All objects are formalized on canonical shared carriers (`HeckeRing.GL2.Newform N k`, `TauCeti.discriminantNewform`, `TauCeti.LFunctions.AnalyticLFunctionData`, `riemannZeta`, `DirichletCharacter.LFunctionTrivChar N`, and `PaperLib` Stechkin/digamma utilities), with a global analytic equivalence between `PaperLib.LSeries.lFunction (f.symmPowerLData 1) s` and Mathlib/TauCeti's `ModularForm.L hk f.toCuspForm (s + (k - 1) / 2)`.

- **Results verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - The global `ModularForm.L` bridge `symmPowerLData_one_lFunction_eq_modularForm_L` and arithmetic lower bound `four_le_weight_mul_level` (`4 ≤ k * N`).
  - Bad-prime Atkin–Lehner unitary eigenvalue identities and `symmPowerLogDerivCoeff` reality (`Defs.lean`).
  - Section 3 Stechkin and McCurley differencing inequalities, Taylor exponential enclosure bounds on logarithms/square roots/$\kappa$, `AnalyticLFunctionData` zero-sum symmetrization/isolation (`StechkinLemmas.lean`).
  - Explicit Stechkin-difference upper bounds for the shifted half-digamma terms (`HalfDigammaBounds.lean`) and Riemann zeta function (`ZetaStechkinBounds.lean`), proving McCurley's Lemmas 3 and 7 from first principles without external axioms.
  - Lemma 5.1 (`stechkinDiff_zero_bound`), Lemma 5.2 (`stechkinDiff_one_ge_bound`, `stechkinDiff_one_lt_bound`, `stechkinDiff_one_zero_bound`), and the explicit self-dual entire order-`≤ 1` `AnalyticLFunctionData` counterexample `simpleRealZeroLData_stechkin_pair_step_false` showing that the abstract `t = 0` conjugate-pair step Eq. `(eqn:sum-zeros-jf(sigma,0))` requires non-realness or multiplicity `≥ 2`.
- **Main Theorem 1.1 & Simple Real Zeros**:
  - `main_thm_of_im_ne_zero_or_mult_two` (and `main_thm_of_im_ne_zero_or_mult_two_modularForm`, `nonvanishing_region_of_im_ne_zero_or_mult_two`) formalizes the exact `16.7053` / `16.9309` piecewise bound under the condition `t ≠ 0 ∨ 2 ≤ (f.symmPowerLData 1).completedZeroMult (β + i t)`.
  - `main_thm_unconditional` (and `main_thm_unconditional_modularForm`, `nonvanishing_region_unconditional`) removes that hypothesis completely by proving the unconditional bound `69.32` at simple real zeros (`zero_free_real_zero_unconditional`) via the Section 4 quartic inequality at `t = 0`.
  - `discriminantNewform_satisfies_main_thm_hypotheses` and `discriminantNewform_zero_free` verify joint satisfiability of all standing hypotheses and instantiate the unconditional zero-free region on the Ramanujan `Δ`-function (`TauCeti.discriminantNewform`).
  - See `## Formalization Notes` for detailed formalization notes on simple real zeros (`Lemma 5.2`) and the Section 7 parameters `u, r_1, r_2`.

## Axioms

Auditing all declarations under `Papers.arxiv_2509_20873` via `lake exe axioms --root Papers` confirms zero `sorry`, zero `admit`, zero custom axioms, and the exact canonical axiom set:

`["propext", "Classical.choice", "Quot.sound", "PaperLib.ModularForm.newform_symmPower_automorphy"]`

- **Foundational Lean axioms**: `propext`, `Classical.choice`, `Quot.sound`.
- **Published `PaperLib` `@[megatheorem]` pillar**:
  - `PaperLib.ModularForm.newform_symmPower_automorphy` (J. Newton and J. A. Thorne, *Symmetric power functoriality for holomorphic modular forms*, I & II, Publ. Math. IHES **134** (2021), 1–116 and 117–152; E. Hecke 1920; R. Godement and H. Jacquet 1972; H. Jacquet and J. A. Shalika 1981). In `PaperLib`, both the squarefree even-weight symmetric-power automorphy interface (`HeckeRing.GL2.Newform.newton_thorne_symmPower_automorphy`, invoked here for `m ∈ {2, 3, 4}`) and Deligne's Satake purity / Ramanujan–Petersson bound (`HeckeRing.GL2.Newform.hasPureSatakeParameters`, P. Deligne 1974, derived via R. P. Langlands 1970) are proved as `@[megatheorem_corollary]` consequences of this single canonical megatheorem.

## Module Architecture

| Module | Contents | Primary Axioms |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2509_20873/Defs.lean) | Auxiliary $L_{(m)}(s, f)$ ($0 \le m \le 4$), Lemma 2.1, $j_{f, n}(\sigma, t)$, ramified prime sums, Prop. 4.1, Lemma 7.1, `ModularForm.L` bridge | Standard + `newform_symmPower_automorphy` |
| [StechkinLemmas.lean](Papers/arxiv_2509_20873/StechkinLemmas.lean) | Section 3 Stechkin/McCurley/digamma lemmas, Taylor decimal enclosures, `AnalyticLFunctionData` zero isolation | Standard Lean axioms |
| [HalfDigammaBounds.lean](Papers/arxiv_2509_20873/HalfDigammaBounds.lean) | Shifted half-digamma Stechkin upper bounds (`m = 0, 2, 4`; `σ < φ` and `σ < 1.15`; `|t| < 1` and `1 ≤ |t|`) | Standard Lean axioms |
| [ZetaStechkinBounds.lean](Papers/arxiv_2509_20873/ZetaStechkinBounds.lean) | Explicit $\zeta(s)$ Stechkin upper bounds (`m = 0, 2, 4`; `σ < φ` and `σ < 1.15`; `|t| < 1` and `1 ≤ |t|`) | Standard Lean axioms |
| [AuxBoundsEven.lean](Papers/arxiv_2509_20873/AuxBoundsEven.lean) | Lemma 5.1 ($j_{f,0}$), Lemma 5.3 & Remark 5.4 ($j_{f,2}$), Lemma 5.7 ($j_{f,4}$) | Standard (Lemma 5.1) + `newform_symmPower_automorphy` |
| [AuxBoundsOdd.lean](Papers/arxiv_2509_20873/AuxBoundsOdd.lean) | Lemma 5.2 ($j_{f,1}$), simple real-zero counterexample (`simpleRealZeroLData_*`), Lemmas 5.5–5.6 ($j_{f,3}$) | Standard (Lemma 5.2 + counterexample) + `newform_symmPower_automorphy` |
| [ZeroFreeLargeT.lean](Papers/arxiv_2509_20873/ZeroFreeLargeT.lean) | Quartic coefficients, shared ramified sum bound (`≤ 40.64`), Section 6 `16.7053` bound (`|t| ≥ 1`) | Standard + `newform_symmPower_automorphy` |
| [ZeroFreeSmallT.lean](Papers/arxiv_2509_20873/ZeroFreeSmallT.lean) | Section 7 `|t| < 1` regimes (`16.7053`, `16.9309`, `69.32`), Theorem 1.1, nonvanishing regions, `discriminantNewform` witness | Standard + `newform_symmPower_automorphy` |

## Source Correspondence

| Compiled TeX Item (`ZFR-MF-Sept2025.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Theorem 1.1 (`\label{main-thm}`, L186–196) & Abstract (L82) | `main_thm_of_im_ne_zero_or_mult_two`, `main_thm_of_im_ne_zero_or_mult_two_modularForm`, `main_thm_unconditional`, `main_thm_unconditional_modularForm`, `nonvanishing_region_unconditional`, `nonvanishing_region_of_im_ne_zero_or_mult_two` |
| Lemma 2.1 (`\label{L_q-log-der,log-der-L_q}`, L420–425) | `neg_logDeriv_auxLFunction_eq_LSeries`, `stechkinDiff_eq_tsum` |
| Lemma 3.1 (`\label{lem:Stechkin}`, L538–550) | `stechkin_lemma_a`, `stechkin_lemma_b` |
| Lemma 3.2 (`\label{lem:eq22mccurley}`, L556–562) | `mccurley_eq22_lemma` |
| Lemma 3.3 (`\label{prop:stechkin with 3t}`, L579–585) | `stechkin_three_t_lemma` |
| Lemma 3.4 & Cor. 3.5 (`\label{lem:genLem1&2MC}`, `\label{cor: Gamma Bound with M and C Functions}`, L610–736) | `digamma_stechkin_diff_bound`, `digamma_stechkin_diff_le_main_add_const` |
| Proposition 4.1 (`\label{prop:positivity}`, L753–761) | `quartic_positivity` |
| Lemma 5.1 (`\label{lem: j_f0(sigma,0) bound}`, L829–842) | `stechkinDiff_zero_bound` |
| Lemma 5.2 (`\label{lem: j_f(sigma,t) bound}`, L875–910) | `stechkinDiff_one_ge_bound`, `stechkinDiff_one_lt_bound`, `stechkinDiff_one_zero_bound` |
| Lemma 5.3 & Remark 5.4 (`\label{lem: j_f2(sigma,mt) bound}`, `\label{eqn:jf2mt-bound-error-sigma-phi}`, L996–1105) | `stechkinDiff_two_zero_bound`, `stechkinDiff_two_two_lt_bound`, `stechkinDiff_two_two_ge_bound`, `stechkinDiff_two_zero_phi_bound` |
| Lemma 5.5 (`\label{lem: j_f3(sigma,t) bound}`, L1108–1136) | `stechkinDiff_three_ge_bound`, `stechkinDiff_three_lt_bound` |
| Lemma 5.6 (`\label{lem: j_f3(sigma,3t) bound}`, L1179–1204) | `stechkinDiff_three_three_mul_ge_bound`, `stechkinDiff_three_three_mul_lt_bound` |
| Lemma 5.7 (`\label{lem: j_f4(sigma,mt) bound}`, L1229–1270) | `stechkinDiff_four_zero_bound`, `stechkinDiff_four_two_lt_bound`, `stechkinDiff_four_two_ge_bound`, `stechkinDiff_four_four_lt_bound`, `stechkinDiff_four_four_ge_bound` |
| Section 6 (`\label{sec: ZFR for t large}`, L1374–1469) | `ramifiedCombined_le`, `zero_free_large_t_lt`, `zero_free_large_t` |
| Lemma 7.1 (`\label{lem:positivity-t-too-small}`, L1486–1491) | `quadratic_positivity`, `quadratic_positivity_weighted` |
| Section 7 (`\label{sec: ZFR for t small}`, L1480–1609) | `zero_free_very_small_t_lt`, `zero_free_very_small_t`, `zero_free_intermed_t_lt`, `zero_free_intermed_t`, `zero_free_real_zero_unconditional_lt`, `zero_free_real_zero_unconditional` |
