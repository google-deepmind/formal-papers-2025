# Formalization of *Noise-Robust Self-Testing: Detecting Non-Locality in Noisy Non-Local Inputs*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the compiled-source discrepancies identified while formalizing Romi Lifshitz, *"Noise-Robust Self-Testing: Detecting Non-Locality in Noisy Non-Local Inputs"* (`arXiv:2505.13537v1`, `main.tex`). All counterexamples below are constructed on genuine canonical carriers satisfying every standing assumption of the paper and verified in [`Errata.lean`](Papers/arxiv_2505_13537/Errata.lean), paired with the sharp amended statements in the main modules.

---

### 1. Unfiltered Summation in the MSG Score Operator

- **Source location**: Section II.D.3, Definition II.32, Eq. (12) (`main.tex:465–474`, `arXiv:2505.13537v1`).
- **Note**: The displayed score operator `S_MSG` sums uniformly with prefactor `1 / 18` over all combinations of Alice outcomes `(a_{x₁}, a_{x₂}, a_{x₃})` and Bob outcomes `(b_{x₁}, b_{x₂}, b_{x₃})` without restricting to parity-valid Alice triples (`a_{x₁} a_{x₂} a_{x₃} = c_x`) or matching Bob's outcome `b = a_{x_y}` to the `y`-th entry of Alice's triple. Under completeness of Alice's and Bob's POVMs (`∑ a A_a = 1`, `∑ b B_b = 1`), the triple-sum expression collapses to `4 • 1` (yielding score `4` on every state), and an independent per-cell marginal summation collapses to `1` (yielding score `1` on every state). In both interpretations, even the separable maximally mixed state exceeds the classical bound `17 / 18`.
- **Lean counterexample**: `erratum_msgScoreOperator_unfiltered` (together with `msgScoreOperatorUnfilteredTriple_eq` and `msgScoreOperatorUnfilteredMarginal_eq`) in [`Errata.lean`](Papers/arxiv_2505_13537/Errata.lean).
- **Amended formalization**: `msgScoreOperator` in [`MsgGrid.lean`](Papers/arxiv_2505_13537/MsgGrid.lean) restricts the summation to winning pairs (`parity` and `a y = b`), and `msgScoreOperator_closed_form`, `gameScore_msgOptCorrelation`, and `msg_depolarized_score` in [`MsgGame.lean`](Papers/arxiv_2505_13537/MsgGame.lean) establish `1 / 2` on the maximally mixed state and `1` on `msgOptState`.

---

### 2. Missing Directionality and Rounding-Equality Step in the Convincingness Bound

- **Source location**: Section III.B.3, Theorem III.4 (Convincingness Bound), Eqs. (20)–(21) (`main.tex:631–654`, `arXiv:2505.13537v1`).
- **Note**:
  1. Theorem III.4 assumes only `ω_{c_G} ≠ ω_{v_G}` and asserts exponential decay `C_G ~ exp(-n (ω_{v_G} - ω_{c_G})²)`. When `ω_{v_G} < ω_{c_G}`, the upper-tail binomial probability instead converges to `1` (for example on `chshGame` at visibility `η = 1 / 2`, where `ω_v = 1 / 2 + √2 / 16 < 3 / 4 = ω_c`), violating any exponentially decaying upper bound.
  2. The proof writes `exp(-2 n (round(n · ω_{v_G}) / n - ω_{c_G})²) = exp(-2 n (ω_{v_G} - ω_{c_G})²)` as an exact identity (`main.tex:646`), which does not hold before passing to the limit `n → ∞` (for example on `chshGame` at `η = 1`, `n = 4`).
- **Lean counterexample**: `erratum_convApprox` in [`Errata.lean`](Papers/arxiv_2505_13537/Errata.lean).
- **Amended formalization**: [`Convincingness.lean`](Papers/arxiv_2505_13537/Convincingness.lean) proves `convincingness_le_exp_neg_mul_sq` under the directional hypothesis `ω_c < ω_v` together with the explicit finite-`n` threshold `1 ≤ n` and `1 / (2 * n) ≤ (1 - 1 / √2) * (ω_v - ω_c)` (using monotonicity of `roundHalfUp` together with Hoeffding's inequality via `convincingness_le_hoeffding`, which absorbs the rounding error into the Hoeffding exponent), `tendsto_convincingness_zero_of_lt` when `ω_c < ω_v`, and `tendsto_convincingness_one_of_gt` when `ω_v < ω_c`.

---

### 3. Asymptotic Convincingness Limit at `η*`

- **Source location**: Section VI.B (`main.tex:1184`) and Appendix D, Lemma 3 (`main.tex:1429–1437`, `arXiv:2505.13537v1`).
- **Note**: Both passages state that at the noise-tolerance threshold `η_G*` (where `ω_{η_G*} = ω_{c_G}`), convincingness equals `1` in the asymptotic limit `N_res → ∞`. Whenever `ω_{c_G} ∈ (0, 1)`, the exact upper-tail binomial probability `Bin(n, ω_c).real (Ici (roundHalfUp (n * ω_c)))` instead converges to `1 / 2` as `n → ∞` (and equals `1 / 2` at every odd `n` when `ω_c = 1 / 2`), remaining strictly below `1` for every `n ≥ 1` on CHSH, 2-CHSH, and MSG.
- **Lean counterexample**: `erratum_noiseTolUnconvincing` in [`Errata.lean`](Papers/arxiv_2505_13537/Errata.lean).
- **Amended formalization**: `tendsto_convincingness_self_one_half` in [`NoiseRobustness.lean`](Papers/arxiv_2505_13537/NoiseRobustness.lean) proves `Tendsto (fun n ↦ convincingness n ω_c ω_c) atTop (𝓝 (1 / 2))` for every `ω_c ∈ (0, 1)`, and `one_half_lt_convincingness_at_eq` in [`Convincingness.lean`](Papers/arxiv_2505_13537/Convincingness.lean) establishes the strict finite-`n` lower bound `1 / 2 < convincingness n ω_c ω_c` whenever `n * ω_c ∈ ℕ`.

---

### 4. Missing Hypotheses for Gap Monotonicity

- **Source location**: Section VI.B, Lemma 2 (`main.tex:1201–1211`, `arXiv:2505.13537v1`).
- **Note**: The lemma states without explicit hypotheses in the statement that `Δ_G(η)` is strictly increasing in `η > 0` under 2-qubit and 4-qubit depolarizing noise, while its proof (`main.tex:1205–1210`) considers a game's winning strategy `(ρ_win, S_G)` (`main.tex:766`) and assumes `Tr(S_G · ρ_win) > Tr(S_G · I / 4)`. Two qualifications arise:
  1. For 2-qubit depolarizing noise, `erratum_strictlyIncGap_twoQubit` exhibits a non-violating reference state mismatched to `(chshOptAlice, chshOptBob)`: taking `singletState` (`|Ψ⁻⟩⟨Ψ⁻|`) gives `Tr(S_CHSH · singlet) = 1 / 2 - √2 / 4 < 1 / 2 < 3 / 4 = ω_c`, making the gap strictly decreasing on `[0, 1]`. By contrast, for every 2-qubit game `G` and every violating strategy `(ρ, M, N)` (so `ω_c < Tr(S_G · ρ)`), since `I / 4` is separable (`Tr(S_G · I / 4) ≤ ω_c`), the condition `Tr(S_G · I / 4) < Tr(S_G · ρ)` holds automatically and the 2-qubit depolarized gap is strictly increasing on `[0, 1]`.
  2. For 4-qubit depolarizing noise `η⁴ k_ideal + η² (1 - η²) k_part + (1 - η²)² k_mixed` (whose `η²` coefficient is `c₁ = k_part - 2 * k_mixed` by `fourQubitBernsteinPoly_sub_eq_depolarizingGapPoly`), even the natural ordering `k_mixed < ω_c < k_ideal` for a violating strategy does not prevent negative slope near `η = 0` when `k_part < 2 * k_mixed`: on the explicit 4-qubit bipartite game `nonMonoGapGame` with the violating (though suboptimal, not globally optimal) product strategy `(eprState ⊗ eprState, nonMonoAliceProd, nonMonoBobProd)`, we have `k_mixed = 1 / 2 < 199 / 240 = ω_c < 137 / 160 - √2 / 80 = k_ideal` and `k_part = 1 - √2 / 80 < 1 = 2 * k_mixed`, yielding `Δ(1 / 10) < Δ(1 / 20) < Δ(0)` (refuting the proof's claim at `main.tex:1209–1210` that `k_ideal > k_mixed` extends to 4-qubit monotonicity).
- **Lean counterexamples**: `erratum_strictlyIncGap_twoQubit` and `erratum_strictlyIncGap_fourQubit` in [`Errata.lean`](Papers/arxiv_2505_13537/Errata.lean).
- **Amended formalization**: [`NoiseRobustness.lean`](Papers/arxiv_2505_13537/NoiseRobustness.lean) characterizes 2-qubit strict monotonicity (`depolarizing2Qubit_gap_strictMono_iff`), proves general 4-qubit quartic monotonicity (`depolarizingGapPoly_strictMonoOn` under `0 ≤ c₁`, `0 ≤ c₁ + 2 * c₂`, and `0 < c₁ ∨ 0 < c₁ + 2 * c₂`; `fourQubitBernsteinPoly_strictMonoOn` under `2 * k_mixed ≤ k_part ≤ 2 * k_ideal` and `k_mixed < k_ideal`), and deduces `strictMonoOn_chshGap`, `strictMonoOn_twoChshGap`, and `strictMonoOn_msgGap`.

---

### 5. Finite-`n` Failures of Strict Crossing Separation `η* < η†`

- **Source location**: Section VI.B, Theorem VI.6 (`main.tex:1187–1199`, `arXiv:2505.13537v1`).
- **Note**: The theorem claims `η_G* < η_G†` holds for every `N_res ∈ ℕ`, relying in its proof on the asymptotic approximation Eq. (22) (`main.tex:649–650`) and Lemma 2 (`main.tex:1201–1211`). For small finite `n` on `chshGame`, the crossing set can be empty or its infimum `η_G†` on a nonempty crossing set can fall strictly below or equal `η_G*`:
  1. `(n = 1, α = 1 / 20)`: `convincingness ≡ 3 / 4 > 1 / 20` across `[0, 1]`, so `sigCrossingSet` is empty (no crossing `η† ∈ [0, 1]` exists).
  2. `(n = 1, α = 3 / 4)`: `sigCrossingSet = [0, 1]` is nonempty, giving `η† = 0 < η*`.
  3. `(n = 2, α = 9 / 16)`: `sigCrossingSet = [η*, 1]` is nonempty, giving equality `η† = η*`.
- **Lean counterexample**: `erratum_etastarLessEtadag` in [`Errata.lean`](Papers/arxiv_2505_13537/Errata.lean).
- **Amended formalization**: [`NoiseRobustness.lean`](Papers/arxiv_2505_13537/NoiseRobustness.lean) proves the exact finite-`n` theorem `etaStar_lt_sigCrossing` under continuity of `ωfn`, `α < convincingness n ω_c (ωfn η*)`, nonemptiness of `sigCrossingSet`, and `ωfn η ≤ ωfn η*` for `η ≤ η*`, together with the multiples-of-`4, 8, 18` corollaries (`etaStarCHSH_lt_sigCrossing_mul_four`, `etaStarTwoChsh_lt_sigCrossing_mul_eight`, `etaStarMSG_lt_sigCrossing_mul_eighteen`) for `α ≤ 1 / 2`, which drop only the `α < convincingness n ω_c (ωfn η*)` condition via `one_half_lt_convincingness_at_eq` while still requiring `k ≥ 1` and nonemptiness of `sigCrossingSet` (e.g., at `n = 4` (`k = 1`) and `α = 1 / 20`, CHSH has `sigCrossingSet = ∅`), and the asymptotic theorem `eventually_etaStar_lt_sigCrossing` for `α ∈ (0, 1 / 2)`.

---

### 6. Basis-Mismatch Equation and Table 2 Numerical Discrepancies

- **Source location**: Section V.A, `ω_{η_{2chsh, η'=1}}` display (`main.tex:899`), and Section VI.A, Table 2 (`main.tex:1102–1103, 1109`, `arXiv:2505.13537v1`).
- **Discrepancies**:
  1. **Bernstein vs. power-basis mismatch (`main.tex:899` vs. Tables 1 and 3)**: Table 3 (`main.tex:1353`) lists the Bernstein coefficients `(k_ideal, k_part, k_mixed) = (0.63748, 0.74686, 0.21875)`, whose polynomial expansion equals Table 1 (`main.tex:929`: `0.30936 η² + 0.10937 η⁴ + 0.21875`). The display at `main.tex:899` instead writes the power-basis coefficients `0.10937 η⁴ + 0.30936 η² (1 - η²) + 0.21875 (1 - η²)²`, which evaluates at `η = 1` to `0.10937 < 0.546875 = ω_c` rather than `≈ 0.63748`.
  2. **Table 2 MSG entries (`main.tex:1102–1103, 1109`)**: The exact constant in `Δ_MSG` is `1 / 2 - 17 / 18 = -4 / 9 ≈ -0.44444` rather than `-1.389`, and evaluating `κ_MSG = ((2 / 9 + 5 / 18) / (4 / 9))² · (N_res / (-ln α)) = (81 / 64) · (N_res / (-ln 0.05))` gives `κ_MSG ∈ (422, 423)` (`≈ 422.48`) at `N_res = 1000` and `κ_MSG ∈ (4224, 4225)` (`≈ 4224.76`) at `N_res = 10000`, whereas Table 2 prints `43.26` and `432.62`.
  3. **Table 2 `2-CHSH-OPT (η' = 0.90)` at `10K` (`main.tex:1103`)**: From the Table 1 constants `(0.25411, -0.00097, 0.36133, 0.546875)`, `κ` scales linearly in `N_res`, giving `κ(1K) ∈ (621, 622)` (`≈ 621.33`, matching Table 2's `1K` column) and `κ(10K) = 10 · κ(1K) ∈ (6213, 6214)` (`≈ 6213.27` directly from those 5-digit Table 1 entries, or `6213.30` from `10 · 621.33`), whereas Table 2 prints `6308.87`.
- **Lean counterexamples**: `erratum_eq899_vs_table1_table3` and `erratum_table2_discrepancies` in [`Errata.lean`](Papers/arxiv_2505_13537/Errata.lean).
- **Amended formalization**: [`GappedScore.lean`](Papers/arxiv_2505_13537/GappedScore.lean) proves the exact Bernstein-to-power conversion `fourQubitBernsteinPoly_sub_eq_depolarizingGapPoly`, the closed form `gappedScore_msg_eq`, and exact bounds `gappedScore_table2_1k_bounds` and `gappedScore_table2_10k_bounds`.

---

### 7. Adaptation of Bob's Input Set in `msgGame`

- **Source location**: Section II.D.3, Definition of the Magic Square Game (`main.tex:434–464`, `arXiv:2505.13537v1`).
- **Note**: The paper writes Bob's question alphabet as `Y = {1, 2, 3}` with uniform `π(x, y) = 1 / 18` and specifies Bob's measurement as `O_{x_y}^T` (depending on both Alice's line `x` and position `y`). Because a non-local game strategy requires Bob's local POVM to depend only on Bob's own question, `msgGame` in [`MsgGrid.lean`](Papers/arxiv_2505_13537/MsgGrid.lean) indexes Bob's questions directly by the `3 × 3` grid cell `z : Fin 9`, setting `pi x z = 1 / 18` when `z = msgLineCells x y` for some `y : Fin 3` and `0` otherwise, and checking `a y = b` at that cell. This preserves the uniform `1 / 18` distribution over the `18` line–cell pairs `(x, msgLineCells x y)`, as well as the classical bound `17 / 18` and quantum bound `1`.

## Source & Attribution

- **Title**: *Noise-Robust Self-Testing: Detecting Non-Locality in Noisy Non-Local Inputs*
- **Author(s)**: Romi Lifshitz
- **Copyright**: Copyright © 2025 Romi Lifshitz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.13537 (`arXiv:2505.13537v1`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Lean Namespace**: `Papers.arxiv_2505_13537` (modules under [`Papers/arxiv_2505_13537/`](Papers/arxiv_2505_13537/))
- **Axioms**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero unproven conjectures or external axioms.

## Scope and Fidelity

This formalization covers all mathematical definitions, bounds, concentration inequalities, algebraic score derivations, analytic rankings, resource-theoretic reductions, and appendix proofs from `arXiv:2505.13537v1`:

1. **Formalized from first principles under standard Lean axioms**:
   - Quantum channels, bipartite correlations, LHV vs. quantum realizations, Bell inequalities, and "non-locality implies entanglement" (`Sec. II.A`, `II.C`).
   - Exact classical bounds, quantum (Tsirelson/optimal) bounds, optimal strategies, and 2-/4-qubit depolarized score polynomials for **CHSH** (`Sec. II.D.1`, `V.A`), **2-CHSH** (`Sec. II.D.2`, `V.A`), and the **Magic Square Game (MSG)** (`Sec. II.D.3`, `V.A`).
   - **2-CHSH-OPT** (`Sec. IV.B.1–IV.B.2`, `App. A`, `App. C`): affine Bell-matrix normalization, score-operator duality, 4-qubit depolarizing decomposition, equivalence between the linear-program local bound and maximum deterministic score, and explicit analytical separation witness `twoChshLPWitness`.
   - **Noise-tolerance, convincingness, and 4-axis framework** (`Sec. III.A–III.B`, `IV.A`, `VI.B`, `App. D`): POVM/operator noise-tolerance equivalence, compatible CPTP channel extensions onto `Fin 4 × Fin 4`, `roundHalfUp` binomial convincingness, Pinsker/binary-KL/Hoeffding upper bounds, limit `0` for `ωc < ωv` and `1` for `ωv < ωc`, exact limit `1 / 2` at `η*`, and `GameConfiguration` single-axis variations.
   - **Gapped expressions, crossings, gapped scores, and rankings** (`Sec. V.A–V.C`, `VI.A–VI.B`, `VII`): 4-qubit Bernstein polynomials, significance crossings `η†`, lower-semicontinuity attainment, gapped scores `κ`, strict ranking `κ_MSG < κ_{2-CHSH} < κ_CHSH`, unequal-resource crossing inversion (`Obs. 2`), unique-root theorem for even quartic gap differences, and repaired strict gap-monotonicity (`Lemma 2`, `main.tex:1201–1211`) and crossing separation (`Theorem VI.6`, `main.tex:1187–1199`) theorems.
   - **Non-local reductions & DI-LOSR separation** (`Sec. XI.A`, `App. E`): preorder laws for `NonLocalReduction`, `StateLOSR` channels and Heisenberg-dual POVM pullbacks, separability preservation, Bell-violation monotonicity, realization of `tsirelsonBox` from the flattened optimal MSG state via state-level LOSR, and impossibility of converting `msgOptCorrelation` into `tsirelsonBox` via DI-LOSR wirings.
   - **Formalization notes verification**: concrete counterexamples for six compiled-source discrepancies are compiled in [`Errata.lean`](Papers/arxiv_2505_13537/Errata.lean) and documented in `## Formalization Notes`.
2. **Numerical computations and figures**:
   - The paper's Python/MATLAB/QuTiP Monte Carlo convincingness curves (`Sec. IV.A`, `VI.A`, Figs. 3–5) and numerical SDP/LP optimizations producing tabulated floating-point Bell matrices for `η' ∈ {0.83, …, 1}` (`Sec. IV.B`, Tables 1 and 3) are external numerical computations. Here, the general LP/polynomial framework and exact analytical LP witness `twoChshLPWitness` are proved directly, while the tabulated numerical polynomial coefficients from Tables 1–3 are analyzed algebraically on `fourQubitBernsteinPoly` and `depolarizingGapPoly`.

## Canonical Carriers and Reused Upstream Infrastructure

- `CStarMatrix`, `QuantumInformation.QuantumChannel`, `QuantumChannel.kronecker`, `QuantumChannel.replace`, and `QuantumInformation.QuantumObservable` (`TauCeti.Analysis.CStarAlgebra.*`, `PaperLib.InformationTheory.QuantumChannel.*`).
- Single-qubit Pauli matrices and Pauli-group relations (`PaperLib.LinearAlgebra.QuantumInformation.{Defs,PauliGroup}`).
- Binomial distributions, CDF/tail identities via regularized incomplete beta, sub-Gaussian/KL Chernoff bounds, and Lord's/Kaas–Buhrman binomial median theorems (`Mathlib.Probability.*`, `TauCeti.Probability.Distributions.Binomial.*`, `PaperLib.Probability.{Concentration.ChernoffKL,Distributions.BinomialMedian}`, `PaperLib.Statistics.Sequential.InformationBound`).

## Module Inventory and Section Mapping

| Module | Paper Sections | Key Declarations |
| --- | --- | --- |
| [`NonLocalGames.lean`](Papers/arxiv_2505_13537/NonLocalGames.lean) | Sec. II.A, II.C | `kron`, `maximallyMixed`, `eprState`, `depolarizing2Qubit`, `depolarizing4Qubit`, `Correlation`, `IsLHVCorrelation`, `NonLocalGame`, `classicalBound`, `quantumBound`, `nonlocality_implies_entanglement`, `BellExpression` |
| [`Convincingness.lean`](Papers/arxiv_2505_13537/Convincingness.lean) | Sec. III.A–III.B, IV.A | `scoreOperator`, `NoiseTolerant`, `noiseTolerant_iff_noiseTolerantOp`, `CompatibleNoiseChannels`, `CompareNoiseTolerance`, `roundHalfUp`, `convincingness`, `two_mul_sq_le_binaryKLDiv`, `convincingness_le_exp_neg_mul_sq`, `tendsto_convincingness_zero_of_lt`, `tendsto_convincingness_one_of_gt`, `GameConfiguration` |
| [`ChshGame.lean`](Papers/arxiv_2505_13537/ChshGame.lean) | Sec. II.D.1, IV.A, V.A | `signedObservable`, `observableOfInvolution`, `chshGame`, `chsh_classicalBound`, `chshBellOperator`, `chsh_tsirelson_bound`, `chshOptAlice`, `chshOptBob`, `chsh_quantumBound`, `chsh_depolarized_score` |
| [`MsgGrid.lean`](Papers/arxiv_2505_13537/MsgGrid.lean) | Sec. II.D.3 | `msgLineCells`, `msgLineSign`, `msgGame`, `msg_classicalBound`, `merminPeresGrid`, `msgAlicePOVM`, `msgBobPOVM`, `msgScoreOperator` |
| [`MsgGame.lean`](Papers/arxiv_2505_13537/MsgGame.lean) | Sec. II.D.3, V.A | `msgScoreOperator_closed_form`, `bipartiteQuantumCorrelation`, `msgOptState`, `msgOptCorrelation`, `msg_quantumBound`, `msgDepolarizedState`, `msg_depolarized_score` |
| [`TwoChshGame.lean`](Papers/arxiv_2505_13537/TwoChshGame.lean) | Sec. II.D.2, IV.A, V.A | `permute4Qubit`, `kronObservable`, `twoChshGame`, `twoChsh_classicalBound`, `twoChsh_tsirelson_bound`, `twoChshOptAlice`, `twoChshOptBob`, `twoChsh_quantumBound`, `twoChsh_depolarized_score_poly` |
| [`TwoChshOptGame.lean`](Papers/arxiv_2505_13537/TwoChshOptGame.lean) | Sec. IV.B.1–2, App. A, C | `twoChshOptAliceObs`, `twoChshOptBobObs`, `normalizeBellMatrix`, `twoChshOptLPObjective`, `twoChshOptLPFeasible`, `twoChshOpt_localBound_eq_max_det`, `twoChshOpt_score_epr`, `twoChshLPWitness`, `twoChshOpt_witness_localBound_lt_quantumScore` |
| [`NonConvertibility.lean`](Papers/arxiv_2505_13537/NonConvertibility.lean) | Sec. XI.A, App. E | `DetWiring`, `DILOSRWiring`, `tsirelsonBox`, `chsh_tsirelson_unique`, `msgOptCorrelation_rational`, `not_exists_diLosr_msg_to_tsirelson` |
| [`GappedScore.lean`](Papers/arxiv_2505_13537/GappedScore.lean) | Sec. V.A–V.C, VI.A, App. A | `fourQubitBernsteinPoly`, `depolarizingGapPoly`, `chshGap`, `twoChshGap`, `msgGap`, `twoChshOptGap`, `sigCrossing`, `convincingness_at_sigCrossing_le`, `gappedScore`, `gappedScore_msg_lt_twoChsh`, `gappedScore_twoChsh_lt_chsh`, `exists_sigCrossing_lt_of_unequal_resources`, `exists_unique_root_depolarizingDiffPoly`, `twoChshOpt1Diff_crossing` |
| [`NoiseRobustness.lean`](Papers/arxiv_2505_13537/NoiseRobustness.lean) | Sec. III.B.4, IV.A, IV.C, VI.B, App. D | `etaStarCHSH`, `etaStarTwoChsh`, `etaStarMSG`, `depolarizing2Qubit_gap_strictMono_iff`, `fourQubitBernsteinPoly_strictMonoOn`, `twoChshDepolarizedChannel`, `msgDepolarizedChannel`, `noiseTolerant_{chsh,twoChsh,msg}_iff`, `compareNoiseTolerance_*`, `tendsto_convincingness_self_one_half`, `etaStar_lt_sigCrossing`, `eventually_etaStar_lt_sigCrossing`, `chshConfig`, `twoChshConfig`, `msgConfig` |
| [`NonLocalReductions.lean`](Papers/arxiv_2505_13537/NonLocalReductions.lean) | Sec. VI.A–VI.B, VII, XI.A | `MoreNoiseRobustConv`, `MoreNoiseRobustGapped`, `twoChsh_moreNoiseRobustConv_chsh_of_unequal_resources`, `ViolatingStates`, `NonLocalReduction`, `StateLOSR`, `isSeparable_of_losrStateConvertible`, `stateViolatesGame_of_losrStateConvertible`, `msgOptFlatState_separates_state_and_di_losr` |
| [`Errata.lean`](Papers/arxiv_2505_13537/Errata.lean) | Formalization notes counterexamples | `erratum_msgScoreOperator_unfiltered`, `erratum_convApprox`, `erratum_noiseTolUnconvincing`, `erratum_strictlyIncGap_twoQubit`, `erratum_strictlyIncGap_fourQubit`, `erratum_etastarLessEtadag`, `erratum_eq899_vs_table1_table3`, `erratum_table2_discrepancies` |
