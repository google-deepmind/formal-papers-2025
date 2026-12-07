# On the extension of analytic solutions of first-order difference equations (`arXiv:2502.03955`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below document statements in `arXiv:2502.03955v1` (`HalburdKLM.tex`) that require adjustment or explicit clarification to hold as stated, together with compiling counterexamples on canonical carriers in [`Errata.lean`](Papers/arxiv_2502_03955/Errata.lean) and the amended theorems proved under standard Lean axioms.

---

### 1. Theorem 2.1 (Eq. (2.2)) and Section 3: Parabolic Multiplicity `m ≥ 2`

- **Source location**: `HalburdKLM.tex:172–185` (Theorem 2.1, Eq. (2.2)) and `HalburdKLM.tex:521–558` (Section 3).
- **Note**: For a finite parabolic fixed point `γ` of multiplicity `m ≥ 2` (`R(γ) = γ`, `R'(γ) = 1`, `R^{(j)}(γ) = 0` for `2 ≤ j ≤ m`, `R^{(m+1)}(γ) ≠ 0`), Eq. (2.2) writes
  $$-\frac{(m+1)!}{m R^{(m+1)}(\gamma)} \cdot \frac{1}{(y(z) - \gamma)^m} = z + \alpha + \beta z^{\frac{m-1}{m}} + W(z)$$
  with `|W(z)| ≤ |z|^{-1 + δ}` for `δ ∈ (0, 1)` (while Section 3, `HalburdKLM.tex:537–557`, takes `δ ∈ (0, 1/m)` and `|W(z)| ≤ |z|^{-1/m + δ}`). Even for `m = 2`, expanding $\widetilde{F}(\zeta) = \zeta + 1 + \sum_{j=m}^{\infty} c_j \zeta^{1 - (j+1)/m}$ produces a `j = 2m - 1` residue term $c_{2m-1} \zeta^{-1}$, which contributes a logarithmic shift $\beta_{\log} \log z$ (and for `m ≥ 3` intermediate fractional powers $z^{(m-r)/m}$ for `2 ≤ r ≤ m - 1`) before a remainder decaying as `O(|z|^{-1/m + δ})`. Without those terms, the remainder bound in Eq. (2.2) (and `HalburdKLM.tex:551–557`) cannot hold in general.
- **Lean counterexample** ([`Errata.lean`](Papers/arxiv_2502_03955/Errata.lean)): For `errataCubicRatFunc` (`R(w) = w + w^3` in `RatFunc ℂ`) at `γ = 0` (`m = 2`, `R(0) = 0`, `R'(0) = 1`, `R''(0) = 0`, `R'''(0) = 6`), `errata_th2_1_eq2_3_no_meromorphic_solution` and `errata_th2_1_eq2_3_counterexample` prove that no global meromorphic solution `y` in `TauCeti.RiemannSurface.MeromorphicFunction ℂ` satisfies `-(1/2) / y(z)^2 = z + β leftPow z (1/2) + W(z)` with `‖W(z)‖ ≤ ‖z‖^{-1 + 1/2}` on any left half-strip `negStrip ρ 1`.
- **Amended formalization**: `th2_1_m_ge_two` in [`AutonomousHigh.lean`](Papers/arxiv_2502_03955/AutonomousHigh.lean) (using `parabolicBeta`, `parabolicBetaLog`, and `parabolicModelPoly` from [`AutonomousHighModel.lean`](Papers/arxiv_2502_03955/AutonomousHighModel.lean)) proves existence, distinctness, and uniqueness of the `m` global meromorphic solutions with all `m - 1` fractional-power terms, the logarithmic term `β_log leftLog z`, and remainder `‖W z‖ ≤ ‖z‖^{-1/m + δ}` for `δ ∈ (0, 1/m)` (instantiated on `R(X) = X + X^3` in `th2_1_m_ge_two_example_cubic`).

---

### 2. Theorem 2.3, Section 5 (Eq. (5.4)), and Section 6: Domain, Telescoping Direction, and Coefficient Bound

- **Source location**: `HalburdKLM.tex:201–211` (Theorem 2.3), `HalburdKLM.tex:947` (Eq. (5.4) in Section 5, the proof of Theorem 2.2), and `HalburdKLM.tex:1093–1119` (Section 6, the proof of Theorem 2.3).
- **Discrepancies**:
  1. *Left vs. right half-strip domain*: Theorem 2.3 (`HalburdKLM.tex:204–210`) states coefficient decay on `D(ρ, σ) = {z : Re(z) < -ρ, |Im(z)| < σ}` and existence/uniqueness on `D(ρ, σ)` as `Re(z) → +∞`, whereas Section 6 (`HalburdKLM.tex:1097`) uses $\widehat{D}(\rho, \sigma) = \{z : \operatorname{Re}(z) > \rho, |\operatorname{Im}(z)| < \sigma\}$. In Lean, `stripPosFilter σ ⊓ 𝓟 (negStrip ρ σ) = ⊥` (`stripPosFilter_inf_principal_negStrip_eq_bot`), so a right-limit condition restricted to `D(ρ, σ)` gives vacuous non-uniqueness (`errata_th2_3_negStrip_limit_vacuous_nonunique`).
  2. *Fixed `ρ` vs. `α`-dependent threshold `ρ' ≥ ρ`*: Even on $\widehat{D}(\rho, \sigma)$ (`posStrip ρ σ`), fixing the solution domain threshold to the coefficient-decay threshold `ρ` in the theorem conclusion (`HalburdKLM.tex:207`) fails when `α` is arbitrary. With `λ = 1/2`, `ν = 1/4`, and the entire coefficient `b₁(z) = (1/10) exp(-2z)` (`errataPosStripCoeff`), which satisfies `‖b₁(z)‖ ≤ (1/4)^{‖z‖}` on all of `posStrip 1 1` (`errataPosStripCoeff_bound`), `errata_th2_3_posStrip_fixed_rho_counterexample` constructs `α ≠ 0` forcing `y(z)^{-1}` to vanish at `z = 2 ∈ posStrip 1 1`, precluding an analytic solution on `posStrip 1 1`.
  3. *Backward vs. forward telescoping series*: Line `1101` (`HalburdKLM.tex:1100–1102`) in Section 6 retains the backward sum `∑_{k=1}^∞ c_j(z - k) λ^{(j-1)(z-k)-1} w(z-k)^j` from Section 5; for `|λ| < 1`, the geometric factor diverges as `k → +∞` (`errata_sec5_backward_series_not_summable`). The contraction on `posStrip ρ' σ` uses the forward telescoping sum `z ↦ z + k` (`k ≥ 0`) instead.
  4. *Coefficient bound Eq. (5.4) in Section 5*: Note that this intermediate estimate compiles as Eq. (5.4) in Section 5 (the proof of Theorem 2.2), rather than in Theorem 2.3 or Section 6. Line `947` gives `|c_j(z)| ≤ |λ| 2^{j-1} ν^{(j-1)|z|}`, whereas `c_j(z)` contains single-factor terms such as `a_j(z)` decaying only at rate `ν^{|z|}` when `ν < 1`. At `λ = 2`, `ν = 1/2`, `j = 3`, and `a₃(z) = (1/4) exp(z)` (`errataEq2222Coeff`, with `a₂ = b₁ = 0`), `errata_eq2222_counterexample_negStrip` and `errata_eq2222_meromorphic_counterexample` show that `‖a₃(z)‖ ≤ (1/2)^{‖z‖}` holds on `negStrip (ρ σ) σ` for every `σ > 0` while `‖c₃(z)‖ > ‖λ‖ 2^{3-1} ν^{(3-1)‖z‖}` on arbitrarily far-left points.
- **Amended formalization**: `th2_3` (`NonAutonomous.lean`) establishes existence and uniqueness on `posStrip ρ' σ` for an `α`-dependent `ρ' ≥ ρ` via forward telescoping, and `th2_2` (`NonAutonomousBig.lean`) proves the `‖λ‖ > 1` contraction directly on `nonAutoStep` without using Eq. (5.4).

---

### 3. Section 4: Horizontal Mahler Strip Boundaries and Pre-Images of `r̂`

- **Source location**: `HalburdKLM.tex:619, 621, 900` (Section 4).
- **Discrepancies**:
  1. *Mahler strip logarithm scaling*: Line `619` describes `{z ∈ ℂ : ‖exp(-2^z)‖ < 1}` by `log₂((4n - 1)π / 2) < Im(z) < log₂((4n + 1)π / 2)` (with `n = 0` having negative argument `(4n - 1)π / 2 < 0`, `errata_mahler_strip_zero_arg_neg`). Because `Re(2^z) = exp(Re(z) log 2) cos(Im(z) log 2)`, the positivity region `cos(Im(z) log 2) > 0` scales inversely by `log 2`: `(4n - 1)π / (2 log 2) < Im(z) < (4n + 1)π / (2 log 2)`.
  2. *Pre-image period under `λ^z = r̂`*: Line `900` writes the pre-images of `r̂` under `w = λ^z` as `ln r̂ / ln λ + 2mπi`, `m ∈ ℤ` (and `ln w_n / ln λ + 2mπi` for `B`); since `λ^z = exp(z log λ)`, the imaginary period is `2πi / log λ`.
- **Lean counterexamples** ([`Errata.lean`](Papers/arxiv_2502_03955/Errata.lean)): `errata_mahler_strip_counterexample` evaluates `z = (29/10) i` inside `(log₂(3π/2), log₂(5π/2))` where `‖exp(-2^z)‖ > 1`, and `errata_rHat_preimage_counterexample` verifies `(1/2)^{log(1/4)/log(1/2) + 2πi} ≠ 1/4`.
- **Amended formalization**: `mahler_strip_im_iff` and `cpow_eq_rHat_iff` in [`BranchedSeries.lean`](Papers/arxiv_2502_03955/BranchedSeries.lean) (together with `errata_rHat_preimage_repaired` in [`Errata.lean`](Papers/arxiv_2502_03955/Errata.lean)).

---

### 4. Theorem 1.3: Non-Zero Multiplier Hypothesis (`0 < |R'(γ)| < 1`)

- **Source location**: `HalburdKLM.tex:122–133` (Theorem 1.3).
- **Note**: The sentence introducing Theorem 1.3 (`HalburdKLM.tex:122`) states `0 < |R'(γ)| < 1`, whereas the displayed statement of Theorem 1.3 (`HalburdKLM.tex:125`) writes only `|λ| < 1`. When `λ = 0`, the factor `λ^{-z}` in Eq. (1.6) is undefined (or vanishes under Lean's `0^{-z}` convention for `z ≠ 0`), so the asymptotic limit `(y(z) - γ) λ^{-z} → α` cannot hold for `α ≠ 0`.
- **Formalization**: `auto_lambdasmall` in [`NonAutonomous.lean`](Papers/arxiv_2502_03955/NonAutonomous.lean) explicitly includes the non-zero multiplier hypothesis `R'(γ) ≠ 0` (matching `0 < |R'(γ)| < 1` at `HalburdKLM.tex:122`), along with the finite-fixed-point convention `γ ∈ ℂ` with `R.denom.eval γ ≠ 0`.

## Source & Attribution

- **Title**: *On the extension of analytic solutions of first-order difference equations*
- **Author(s)**: Rod Halburd, Risto Korhonen, Yan Liu, Techheang Meng
- **Copyright**: Copyright © 2026 Rod Halburd, Risto Korhonen, Yan Liu, Techheang Meng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.03955 (`arXiv:2502.03955`); DOI: https://doi.org/10.1016/j.jmaa.2025.130336; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Summary

Formalized from `arXiv:2502.03955v1` (`HalburdKLM.tex`, together with `Picture4.png`, `Picture5.png`, and `Picture6.png`) inside `namespace Papers.arxiv_2502_03955`, aggregated by `Papers/arxiv_2502_03955.lean`, and supported by `PaperLib/Dynamics/LocalHolomorphicDynamics/RationalFixedPoint.lean` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Upfront Scope Disclosures

1. **Amended statements & explicit hypotheses vs. compiled TeX** (detailed with compiling counterexamples on canonical carriers in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2502_03955/Errata.lean)):
   - **Theorem 1.3 non-zero multiplier** (`auto_lambdasmall` in [`NonAutonomous.lean`](Papers/arxiv_2502_03955/NonAutonomous.lean)): includes the explicit non-zero multiplier hypothesis `R'(γ) ≠ 0` (matching `0 < |R'(γ)| < 1` at `HalburdKLM.tex:122` rather than the truncated `|λ| < 1` at `HalburdKLM.tex:125`), together with the finite-fixed-point convention `R.denom.eval γ ≠ 0`.
   - **Theorem 2.1 for `m ≥ 2`** (`th2_1_m_ge_two` in [`AutonomousHigh.lean`](Papers/arxiv_2502_03955/AutonomousHigh.lean)): formalized with the full `(m - 1)`-term fractional-power elimination polynomial `parabolicModelPoly` (powers `z^{(m-(r+1))/m}` for `0 ≤ r < m - 1` plus `β_log log z`) and remainder bound `‖W z‖ ≤ ‖z‖^{-1/m + δ}` (`δ ∈ (0, 1/m)`), because omitting the logarithmic/intermediate terms fails on `R(w) = w + w^3`.
   - **Theorem 2.3 and Eq. (5.4)** (`th2_3` in [`NonAutonomous.lean`](Papers/arxiv_2502_03955/NonAutonomous.lean), `th2_2` in [`NonAutonomousBig.lean`](Papers/arxiv_2502_03955/NonAutonomousBig.lean)): `th2_3` is formalized on the right half-strip `posStrip ρ' σ` (`D̂(ρ', σ)`) with an `α`-dependent threshold `ρ' ≥ ρ` and forward telescoping `z ↦ z + k` instead of backward summation on `D(ρ, σ)`, while `th2_2` estimates `nonAutoStep` directly without using the intermediate bound Eq. (5.4) in Section 5.
   - **Mahler strip boundaries & `rHat` pre-images** (`mahler_strip_im_iff`, `cpow_eq_rHat_iff` in [`BranchedSeries.lean`](Papers/arxiv_2502_03955/BranchedSeries.lean)): formalized with the exact `(4n ± 1)π / (2 log 2)` strip boundaries and `(log rHat + 2mπi) / log λ` pre-images.
2. **Normalization and background citations in Section 4**:
   - Following `HalburdKLM.tex:645`, the detailed slit-plane, binary-sheet, and monodromy construction is carried out for the normalized parameter `g₁ = -1` (general `g₁ ≠ 0` scaling and local-analytic series identification are proved in `gSeries_scale` and `auto_lambdasmall_riccati_eq_gSeries`, alongside `w^N` uniqueness `gSeries_pow_unique` for Eq. (4.29)).
   - The historical summary of Mahler's [16] natural-boundary theorems (`HalburdKLM.tex:605–624`) is background motivation rather than proved from Mahler's paper, aside from the explicit algebraic conjugation `mahler_conjugation` and the repaired strip characterization `mahler_strip_im_iff`.
   - All section and equation numbers in this document follow the compiled numbering of `HalburdKLM.tex` (Sections 1–6).

## Canonical Carriers Used

- Rational functions & evaluation: `RatFunc ℂ`, `ValueDistribution.evalRatFunc`.
- Global meromorphic functions & difference shift: `TauCeti.RiemannSurface.MeromorphicFunction ℂ`, `ratFuncEquiv`, `shiftAlgEquiv` (`PaperLib.Analysis.MeromorphicDifference.Shift`).
- Riemann sphere & holomorphic fixed-point index: `OnePoint ℂ`, `RatFunc.sphereDegree`, `Dynamics.sphereMultiplier`, `Dynamics.rationalFixedPtIndex`, `Dynamics.IsRepellingFixedPt`.
- Analytic function spaces & étale Riemann surfaces: `(U →ᵇ ℂ)` (`BoundedContinuousFunction`), `TendstoUniformlyOn.differentiableOn` (`TauCeti.Analysis.Complex.UniformLimit`), and `Complex.HolomorphicGermSpace ℂ` (`PaperLib.Analysis.Complex.HolomorphicGermSpace`).

## Section-to-Module Mapping

| Paper section / result | Source lines | Lean module(s) & main declarations |
|:--- |:--- |:--- |
| Global rational fixed-point index & Julia's Lemma (Lemma 1.1) | `HalburdKLM.tex:96–103` | `PaperLib/Dynamics/LocalHolomorphicDynamics/RationalFixedPoint.lean` (`sum_rationalFixedPtIndex_eq_one`, `exists_isRepellingFixedPt_or_multiplier_eq_one_of_ratFunc`); [`AutonomousOne.lean`](Papers/arxiv_2502_03955/AutonomousOne.lean) (`julialemma`, `julialemma_affine`) |
| Shared domains, `leftLog`/`leftPow`, Banach contraction (Thm. 3.1), meromorphic extension | `HalburdKLM.tex:89–93, 218–220` | [`StripBanach.lean`](Papers/arxiv_2502_03955/StripBanach.lean) (`negHalfPlane`, `negStrip`, `posStrip`, `stripNegFilter`, `stripPosFilter`, `leftLog`, `leftPow`, `th3_1`, `exists_meromorphicFunction_autonomous_of_halfPlane`, `exists_meromorphicFunction_nonautonomous_of_strips`) |
| Theorem 2.1 (`m = 1`), Section 3 contraction proof | `HalburdKLM.tex:172–177, 222–520` | [`AutonomousOne.lean`](Papers/arxiv_2502_03955/AutonomousOne.lean) (`th2_1_m_eq_one_halfPlane`, `th2_1_m_eq_one`, `th2_1_m_eq_one_witness_X_add_X_sq`) |
| Amended Theorem 2.1 (`m ≥ 2`), Section 3 high-multiplicity proof | `HalburdKLM.tex:178–185, 521–558` | [`AutonomousHighModel.lean`](Papers/arxiv_2502_03955/AutonomousHighModel.lean) (`rootsM`, `branchQ`, `branchH`, `parabolicBeta`, `parabolicBetaLog`, `parabolicModelPoly`); [`AutonomousHigh.lean`](Papers/arxiv_2502_03955/AutonomousHigh.lean) (`th2_1_m_ge_two`, `th2_1_m_ge_two_example_cubic`) |
| Theorem 2.2, Section 5 left-strip contraction (`\|λ\| > 1`) | `HalburdKLM.tex:189–199, 910–1092` | [`NonAutonomousBig.lean`](Papers/arxiv_2502_03955/NonAutonomousBig.lean) (`nonAuto_neg_eq_of_tendsto_strip`, `nonAuto_neg_existsUnique_of_bound`, `th2_2`) |
| Amended Theorem 2.3, Section 6 (`\|λ\| < 1`), Theorems 1.2 & 1.3 | `HalburdKLM.tex:115–133, 201–211, 1093–1119` | [`NonAutonomous.lean`](Papers/arxiv_2502_03955/NonAutonomous.lean) (`nonAuto_pos_existsUnique_of_bound`, `th2_3`, `auto_lambdabig`, `auto_lambdasmall`, `nonAuto_autonomous_nonvacuity`) |
| Section 4: Mahler conjugation, series `g`, `rHat`, Claim 1, pre-images, `w^N` uniqueness | `HalburdKLM.tex:559–687, 898–908` | [`BranchedSeries.lean`](Papers/arxiv_2502_03955/BranchedSeries.lean) (`mahler_conjugation`, `mahler_strip_im_iff`, `gSeries`, `tildeG`, `rHat`, `claim1_analytic_continuation_ne_rHat`, `claim1_branch_point_at_rHat`, `cpow_eq_rHat_iff`, `auto_lambdasmall_riccati_eq_gSeries`, `gSeries_pow_unique`) |
| Section 4: slit plane, `h₀`/`h₁`, Claims 2–4, binary `2^m` sheet tree, Eqs. (4.23)–(4.24) | `HalburdKLM.tex:688–870` | [`BranchedSlitCore.lean`](Papers/arxiv_2502_03955/BranchedSlitCore.lean) (`slitRight`, `hZero`, `hOne`, `claim3_iff_rHat_boundary`, `claim3_analyticContinuation_eq_imp_eq`, `branchSet`, `hZero_not_analytic_at_branchSet`); [`BranchedSheetsBase.lean`](Papers/arxiv_2502_03955/BranchedSheetsBase.lean) (`hZero_analytic_continuation_across_cut`, `claim3_ne_of_eqOn_slitRight`, `claim4_sheetZeroSeq_add_ne_zero`, `SheetTag`, `sheetDomain`, `sheetFn`, `sheetFn_zero_injective`, `card_sheetTag_lt_depth`, `h₁₀_functional_eq_tex`) |
| Section 4: `HolomorphicGermSpace` lift, infinite sheets, Figures 1–3 monodromy | `HalburdKLM.tex:675–899`, `Picture4.png`–`Picture6.png` | [`BranchedSheets.lean`](Papers/arxiv_2502_03955/BranchedSheets.lean) (`branchedSurfaceRoot`, `sheetGerm`, `IsGermAnalyticContinuation`, `mem_connectedComponent_sheetGerm`, `branchedSurface_infinite_fiber`, `monodromy_fig1_rHat`, `monodromy_fig2_rHat_div_lam`, `monodromy_fig3_rHat_div_lam_sq`, `monodromy_general_step`, `sec7_auto_lambdasmall_riemann_surface`) |
| Formalization notes counterexamples | `HalburdKLM.tex:172–211, 521–558, 619, 900, 947, 1093–1119` | [`Errata.lean`](Papers/arxiv_2502_03955/Errata.lean) & `## Formalization Notes` |
