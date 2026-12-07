# Ergodicity of the Hard-Core PCA with a Random Walk Method (`arXiv:2506.18632v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Ergodicity of the hard-core PCA with a random walk method* by Jérôme Casse, Irène Marcovici, and Maxence Poutrel (`arXiv:2506.18632v1`).

## Source & Attribution

- **Title**: *Ergodicity of the hard-core PCA with a random walk method*
- **Author(s)**: Jérôme Casse, Irène Marcovici, Maxence Poutrel
- **Copyright**: Copyright © 2025 Jérôme Casse, Irène Marcovici, Maxence Poutrel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.18632 (`arXiv:2506.18632v1`); arXiv math.PR (2025-06-23)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations reside strictly inside `namespace Papers.arxiv_2506_18632` and verify unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms or conjectures.

Every compiled mathematical definition, construction, lemma, and Theorem 1 of `arXiv:2506.18632v1` is formalized and proved:
- **Section 1 (Percolation games, envelope PCA $\tilde{H}_n$, hard-core PCA $H_n$, and Theorem 1)**: `Defs`, `WeakConvergence`, `PercolationGame`, and `MainTheorem` (`main_ergodicity_and_no_draw`, `isErgodicPCA_envelope_n2_n3`, `isErgodicPCA_hardCore_n2_n3`, `prob_isDraw_eq_zero_n2_n3`, plus zero-noise `prob_isDraw_eq_one_at_zero_noise`).
- **Section 2 (Decorrelated islands, symmetries, and Lemma 2)**: `MarkovMinMax` (`lemMinMax_of_translationInvariant`), `ErrataLemma2`, `Survival` (`ville_optional_twoStep_survival`), `IslandGeometry` (`twoSided_island_coupling`), and `IslandCoupling`.
- **Sections 3 & 4 (`n = 2` and `n = 3` boundary random walks and drift bounds)**: `NoiseCylinders`, `CaseN2`, `CaseN2Markov`, `CaseN2OneStep`, `CaseN2TwoStep`, `CaseN3Drifts`, `CaseN3Transitions`, `CaseN3Tail`, `CaseN3S1`, `CaseN3OneStep1000`, `CaseN3OneStep0000Parts`, `CaseN3OneStep0000`, `CaseN3TwoStep`, and `BoundaryWalks`.
- **Section 6 (Appendices 6.1–6.5)**: Bivariate polynomial inequalities certified unconditionally via exact rational Bernstein expansions in `Bernstein`, `CaseN2`, and `CaseN3Drifts`.

Section 5 (*Perspectives*, discussing open cases such as $n \ge 4$) and Section 7 / `Mathematica.tex` (auxiliary Python simulation and Mathematica algebraic scripts) contain no mathematical theorems; the algebraic inequalities checked in the Mathematica appendix are proved unconditionally in Lean. Three mathematical discrepancies identified in `arXiv:2506.18632v1` (with compiling counterexamples and repaired theorems) are documented in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`../arxiv-2506.18632.lean`](Papers/arxiv_2506_18632/) | Root export importing all formalization modules |
| [`Bernstein.lean`](Papers/arxiv_2506_18632/Bernstein.lean) | Computable 2D Bernstein positivity/nonnegativity certificates on `[0, 1/2]^2 \ {(0, 0)}` |
| [`Defs.lean`](Papers/arxiv_2506_18632/Defs.lean) | Alphabets `{0, 1, ?}` and `{0, 1}`, kernels `envelopeKernel`/`hardCoreKernel`, `IsErgodicPCA`, graphical processes, symmetries, boundary offsets |
| [`MarkovMinMax.lean`](Papers/arxiv_2506_18632/MarkovMinMax.lean) | Repaired Lemma 2 under genuine `ℤ`-translation invariance via Cesàro telescoping |
| [`ErrataLemma2.lean`](Papers/arxiv_2506_18632/ErrataLemma2.lean) | Compiling counterexamples for Lemma 2 (`errata_lemMinMax_literal_counterexample`, `errata_lemMinMax_proof_hatR_diverges`) |
| [`WeakConvergence.lean`](Papers/arxiv_2506_18632/WeakConvergence.lean) | Product noise laws, Markov chain equivalence, `r = 0` absorption, weak convergence criterion `P(X_0^{?^ℤ}(t) = ?) → 0 ⇒ IsErgodicPCA` |
| [`NoiseCylinders.lean`](Papers/arxiv_2506_18632/NoiseCylinders.lean) | First-open cylinder events `firstOpenSet`, partition integration bounds, and geometric tail helpers |
| [`PercolationGame.lean`](Papers/arxiv_2506_18632/PercolationGame.lean) | Percolation board, optimal alternating strategies, time-reversal coupling to $\tilde{H}_n(\varepsilon_1, \varepsilon_0)$, Erratum 1 counterexample, draw probability |
| [`CaseN2.lean`](Papers/arxiv_2506_18632/CaseN2.lean) | `n = 2` right-padded process, drift polynomials, Appendix 6.1 Bernstein positivity, Erratum 3 polynomial mismatch |
| [`CaseN2Markov.lean`](Papers/arxiv_2506_18632/CaseN2Markov.lean) | `n = 2` measurability, uniform second-moment bound `secondMomentBoundN2`, shift invariance, and cylinder bounds |
| [`CaseN2OneStep.lean`](Papers/arxiv_2506_18632/CaseN2OneStep.lean) | `n = 2` exact one-step drift on `S₁` and one-step lower bound from `(0, 0)` |
| [`CaseN2TwoStep.lean`](Papers/arxiv_2506_18632/CaseN2TwoStep.lean) | `n = 2` two-step drift lower bound and uniform positive drift gap `driftGapN2` |
| [`CaseN3Drifts.lean`](Papers/arxiv_2506_18632/CaseN3Drifts.lean) | `n = 3` one-step/two-step drift polynomials and Appendices 6.2–6.5 Bernstein positivity certificates |
| [`CaseN3Transitions.lean`](Papers/arxiv_2506_18632/CaseN3Transitions.lean) | `n = 3` right-padded boundary walk, uniform lower bound `-3 ≤ n3StepInc`, and second-moment integrability |
| [`CaseN3Tail.lean`](Papers/arxiv_2506_18632/CaseN3Tail.lean) | `n = 3` local window rules and `(m + 4)` geometric tail cylinder integrals |
| [`CaseN3S1.lean`](Papers/arxiv_2506_18632/CaseN3S1.lean) | `n = 3` exact one-step drift identity on `S₁` |
| [`CaseN3OneStep1000.lean`](Papers/arxiv_2506_18632/CaseN3OneStep1000.lean) | `n = 3` exact transition partition and one-step drift from `(1, 0, 0, 0)` |
| [`CaseN3OneStep0000Parts.lean`](Papers/arxiv_2506_18632/CaseN3OneStep0000Parts.lean) | `n = 3` local window rules and `k = 0, 1` partition bounds for `(0, 0, 0, 0)` |
| [`CaseN3OneStep0000.lean`](Papers/arxiv_2506_18632/CaseN3OneStep0000.lean) | `n = 3` one-step lower bound from `(0, 0, 0, 0)` and universal minimum bound |
| [`CaseN3TwoStep.lean`](Papers/arxiv_2506_18632/CaseN3TwoStep.lean) | `n = 3` two-step drift lower bounds and uniform positive drift gap `driftGapN3` |
| [`Survival.lean`](Papers/arxiv_2506_18632/Survival.lean) | Exponential MVT remainder bound and discrete 1-or-2-step supermartingale optional-stopping survival inequality |
| [`BoundaryWalks.lean`](Papers/arxiv_2506_18632/BoundaryWalks.lean) | Noise filtration `noiseFiltration`, future-slice independence, and all-time survival `> 1/2` for `n = 2` and `n = 3` |
| [`IslandGeometry.lean`](Papers/arxiv_2506_18632/IslandGeometry.lean) | Space-time shift monotonicity, deterministic two-sided island coupling `twoSided_island_coupling`, and survival events `goodAllSet`/`goodFiniteSet` |
| [`IslandCoupling.lean`](Papers/arxiv_2506_18632/IslandCoupling.lean) | Strict positivity `0 < P(goodAllSet)`, block independence, and convergence `P(X_0^{?^ℤ}(t) = ?) → 0` for `r > 0` |
| [`MainTheorem.lean`](Papers/arxiv_2506_18632/MainTheorem.lean) | Full Theorem 1 (`main_ergodicity_and_no_draw`), `r = 0` one-step absorption, ergodicity of $\tilde{H}_n$ and $H_n$, and zero draw probability |
| [Formalization Notes](#formalization-notes) | Documented errata in `arXiv:2506.18632v1`, compiling counterexamples, and repaired formalizations |

## Formalization Notes

This document records mathematical claims and proof steps in Jérôme Casse, Irène Marcovici, and Maxence Poutrel, *Ergodicity of the hard-core PCA with a random walk method* (`arXiv:2506.18632v1`), that are false as written under the paper's standing assumptions, together with compiling Lean counterexamples and repaired formalizations.

---

### 1. Percolation Game Coupling Noise Parameter Swap (`Ergodicity.tex:118-208, 252`)

- **Compiled location**: `Ergodicity.tex:118-123`, `Ergodicity.tex:180-208`, and `Ergodicity.tex:252` (Section 1, *Percolation games and PCA*).
- **Discrepancy**: `Ergodicity.tex:118-123` defines the random percolation board with trap probability $\varepsilon_1$, target probability $\varepsilon_0$, and open probability $r = 1 - \varepsilon_0 - \varepsilon_1$. At `Ergodicity.tex:180`, traps map to state $0$ and targets map to state $1$, yet `Ergodicity.tex:182-208` writes the transition rule of $\tilde{H}_n$ with forced $0$ probability $\varepsilon_0$ and forced $1$ probability $\varepsilon_1$, and `Ergodicity.tex:252` deduces zero draw probability from the ergodicity of $\tilde{H}_n(\varepsilon_0, \varepsilon_1)$ rather than $\tilde{H}_n(\varepsilon_1, \varepsilon_0)$.
- **Counterexample (`PercolationGame.lean`)**: `Papers.arxiv_2506_18632.errata1_unswapped_noise_mismatch` proves that for any `h : ValidNoiseParams ε₀ ε₁` with `ε₀ ≠ ε₁` and every finite horizon `N : ℕ`, the pushforward measure `(boardMeasure ε₀ ε₁ h).map (boardToNoiseGrid N)` is strictly unequal to `noiseGridMeasure ε₀ ε₁ h`.
- **Repair**: `boardMeasure_map_boardToNoiseGrid` (`PercolationGame.lean`) proves the exact pushforward equals `noiseGridMeasure ε₁ ε₀ (validNoiseParams_swap h)`, and `prob_isDraw_eq_zero_of_isErgodicPCA_envelope` / `prob_isDraw_eq_zero_n2_n3` derive zero draw probability from the swapped-parameter envelope PCA $\tilde{H}_n(\varepsilon_1, \varepsilon_0)$. Because $[0, 1/2]^2 \setminus \{(0, 0)\}$ is symmetric under $(\varepsilon_0, \varepsilon_1) \mapsto (\varepsilon_1, \varepsilon_0)$, Main Theorem 1 (`main_ergodicity_and_no_draw`) holds on the stated domain.

---

### 2. Lemma 2 Statement and Proof (`Ergodicity.tex:350-403`)

- **Compiled location**: `Ergodicity.tex:350-403` (Section 2.2, Lemma 2, `\label{LemMinMax}` and `(eq:rightminmax)`).
- **Discrepancies**:
  1. **Missing $\mathbb{Z}$-translation invariance in the statement (`Ergodicity.tex:350-355`)**: Lemma 2 only assumes that for all $f \in F$, $k \in \mathbb{Z}$, and $t \ge 0$, the conditional expected increment $\mathbb{E}[J_t \mid f_t = f, j_t = k] = \mathbb{E}[j_1 \mid f_0 = f, j_0 = 0]$ does not depend on $k$. It omits $k$-independence of the transition probabilities into $f_{t+1}$, so $(j_t, f_t)$ need not be $\mathbb{Z}$-translation-invariant and `(eq:rightminmax)` fails literally as stated.
  2. **Unjustified existence of $\hat{R}$ and limiting invariant distribution $\tau$ (`Ergodicity.tex:364-403`)**: Even for a genuinely $\mathbb{Z}$-translation-invariant Markov chain whose limit $R = \lim_{t \to \infty} \mathbb{E}[J_t]$ exists and is finite, the waiting-time walk $(\hat{j}_t, \hat{f}_t, w_t)$ defined at `Ergodicity.tex:364-369` can oscillate periodically, so $\hat{R} = \lim_{t \to \infty} \mathbb{E}[\hat{J}_t]$ and the limiting state-waiting distribution $\tau$ used at `Ergodicity.tex:379-385` need not exist without irreducibility and aperiodicity.
- **Counterexamples (`ErrataLemma2.lean`)**:
  - `Papers.arxiv_2506_18632.errata_lemMinMax_literal_counterexample` constructs a homogeneous Markov chain on $\mathbb{Z} \times \mathrm{Fin}\,2$ (`errataLiteralKernel`, `errataLiteralInit`) satisfying every literal hypothesis of Lemma 2 with $R = \lim_{t \to \infty} \mathbb{E}[J_t] = -2$, while the min-max expression at $t = 0$ evaluates to $1/2 > -2$.
  - `Papers.arxiv_2506_18632.errata_lemMinMax_proof_hatR_diverges` constructs a $\mathbb{Z}$-translation-invariant periodic Markov chain on $\mathbb{Z} \times \mathrm{Fin}\,4$ (`transInvStep errataHatStep`, `errataHatInit`) satisfying $\mathbb{E}[J_t] = 0$ for all $t$ ($R = 0$), while the paper's waiting-time increments satisfy $\mathbb{E}[\hat{J}_t] = (-1)^t / 2$ for every $t \ge 0$, so $\lim_{t \to \infty} \mathbb{E}[\hat{J}_t]$ does not exist.
- **Repair**: `lemMinMax_of_translationInvariant` (`MarkovMinMax.lean`) proves the min-max inequality under genuine $\mathbb{Z}$-translation invariance (`transInvStep η`) via direct Cesàro telescoping on $F_1 / F_2$ without assuming existence of $\hat{R}$ or $\tau$. Moreover, the main ergodicity proof bypasses both Lemma 2 and the informal drift-to-escape reduction (`Ergodicity.tex:338-346`) via a discrete 1-or-2-step exponential supermartingale optional-stopping inequality on the noise filtration (`ville_optional_twoStep_survival` in `Survival.lean`, applied in `BoundaryWalks.lean`).

---

### 3. Appendix 6.1 Polynomial Expansion Mismatch (`Ergodicity.tex:760-769`)

- **Compiled location**: `Ergodicity.tex:757-769` (Appendix 6.1).
- **Discrepancy**: Expanding the two-step drift lower bound displayed at `Ergodicity.tex:760-761` (`driftN2_2step00_lb`) does not match the expanded polynomial claimed at `Ergodicity.tex:766-769` (`appendix61DisplayedRhs`). Whenever $r = 1 - \varepsilon_0 - \varepsilon_1 \neq 0$, their difference is identically $-r(\varepsilon_0^2 - \varepsilon_1^2 / 2)$.
- **Counterexample (`CaseN2.lean`)**: `Papers.arxiv_2506_18632.errata_appendix61_poly_mismatch` proves the algebraic identity
  `driftN2_2step00_lb ε₀ ε₁ - appendix61DisplayedRhs ε₀ ε₁ = -rParam ε₀ ε₁ * (ε₀ ^ 2 - ε₁ ^ 2 / 2)`
  for all $r \neq 0$, together with the concrete rational evaluations `driftN2_2step00_lb (1/2) 0 = 3/16 ≠ 5/16 = appendix61DisplayedRhs (1/2) 0` and `driftN2_2step00_lb 0 (1/2) = 21/16 ≠ 5/4 = appendix61DisplayedRhs 0 (1/2)`.
- **Repair**: `driftN2_2step00_lb_gt_neg_one` (`CaseN2.lean`) proves `-1 < driftN2_2step00_lb ε₀ ε₁` directly for the true lower bound from `Ergodicity.tex:760-761` on all of $[0, 1/2]^2 \setminus \{(0, 0)\}$ with $r > 0$ using certified bivariate Bernstein positivity (`Bernstein.lean`).
