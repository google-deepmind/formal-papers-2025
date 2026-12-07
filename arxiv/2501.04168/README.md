# Quantum One-Time Memories from Stateless Hardware, Random Access Codes, and Simple Nonconvex Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lev Stambler, *"Quantum One-Time Memories from Stateless Hardware, Random
Access Codes, and Simple Nonconvex Optimization"* (`arXiv:2501.04168`).

All compiled definitions, propositions, claims, conjectures, corollaries, lemmas, and theorems in
`main.tex` are formalized and proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms. In
particular, Conjecture 3.2 (and hence Claim 3.1, Corollary 3.3, and Theorem 4.3) is proved
unconditionally. See [Formalization Notes](#formalization-notes) below for source discrepancies
documented with compiling counterexamples and repairs.

## Source & Attribution

- **Title**: *Quantum One-Time Memories from Stateless Hardware, Random Access Codes, and Simple Nonconvex Optimization*
- **Author(s)**: Lev Stambler
- **Copyright**: Copyright © 2025 Lev Stambler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.04168 (`arXiv:2501.04168v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2501_04168.lean`: Top-level umbrella module exporting all six submodules.
- `Papers/arxiv_2501_04168/Defs.lean`: Quantum preliminaries (`POVM`, Naimark dilation, trace
  distance, Helstrom distinguishing bound), $2 \mapsto 1$ QRAC constructions, `QuantumInstrument`,
  `OneTimeMemory`, and `OneQuerySimulator`.
- `Papers/arxiv_2501_04168/Disturbance.lean`: Section 3 disturbance tradeoff — unconditional proof
  of Conjecture 3.2 (`√(161 / 2500) < 0.3` with explicit attainment witness), Claim 3.1, and
  Corollary 3.3.
- `Papers/arxiv_2501_04168/TailBounds.lean`: Appendix A supermartingale tail bound (Lemma A.1),
  `n`-qubit tensor products, Protocol 1 (`FuzzyLock`, `OTMPrep`, `OTMRead`), Theorem 4.1
  (correctness + literal QRAC counterexample), and Lemma 4.2 (marginal counterexample +
  conditional repair).
- `Papers/arxiv_2501_04168/DualSDP.lean`: Exact rational `2 × 2` dual SDP certificate and
  tensorized two-stage quantum extraction bound `≤ (19 / 20)^n`.
- `Papers/arxiv_2501_04168/Adversary.lean`: Adaptive `q`-query quantum oracle adversary
  (`QuantumOracleAdversary`), trajectory semantics, dynamic at-most-one-query simulator
  (`otmSimulator`), and coupling bound (`dist_realExec_otmSimulator_le_bothAccepted`).
- `Papers/arxiv_2501_04168/Soundness.lean`: Pullback to two-stage extraction, Theorem 4.3
  (`otm_soundness_concrete`, `otm_soundness`, `otm_soundness_distinguisher`), and concrete
  non-degenerate joint non-vacuity witnesses (`honestAdversary`).

## Source-to-Lean Index

| Source item (`main.tex` line) | Lean declaration(s) (`Papers.arxiv_2501_04168.*`) | Notes |
| :--- | :--- | :--- |
| $2 \mapsto 1$ QRAC (§2.1, L378–400) | `QRAC2to1`, `optimalQRAC`, `optimalQRAC_prob0`, `optimalQRAC_prob1`, `qrac_single_qubit_opt_bound` | Repaired `10`/`11` angle swap; literal table in `literalQRAC` |
| Def. 2.2: POVM (L405–408) | `POVM` | Reuses `Cslib.Quantum.POVM` |
| Prop. 2.3: Measurement ops $\to$ POVM (L411–413) | `povmOfMeasurementOperators`, `povm_of_measurement_operators`, `povm_of_projective_measurement` | General & projective cases |
| Thm. 2.4: Naimark's dilation (L417–428) | `naimark_dilation`, `naimark_kraus_form` | Reuses `Cslib.Quantum.POVM.dilate` |
| Def. 2.5: Trace distance (L432–438) | `traceDistance` | Reuses `Cslib.Quantum.traceDistance` |
| Prop. 2.6: Helstrom distinguishing bound (L442–447) | `distinguish_prob_le`, `distinguish_prob_povm_le`, `distinguish_prob_attained` | Reuses `Cslib.Quantum.helstrom_success_le` |
| Def. 2.7: OTM correctness (L476–483) | `OneTimeMemory`, `OneTimeMemory.IsCorrect` | Reuses `Cslib.Crypto.Negligible` |
| Def. 2.8: OTM soundness (L485–494) | `OneQuerySimulator`, `OneQuerySimulator.run`, `idealOTMOracle` | Paired with `Cslib.Probability.PMF.StatisticallyClose` |
| Claim 3.1 (`claim:nonconv`, L535–542) | `claim_nonconv`, `claim_nonconv_cq` | Proved unconditionally for arbitrary quantum instruments |
| Conjecture 3.2 (`conj:nonconv`, L544–554) | `disturbanceObj`, `disturbanceObj_le_exact`, `exact_disturbance_at_pBad`, `conjecture_nonconv`, `disturbance_attained` | Proved unconditionally with exact bound `√(161/2500) < 0.3` |
| Corollary 3.3 (`cor:guess`, L611–622) | `corollary_guess` | Proved unconditionally (`≤ 0.65`) |
| Program 2 (`prog:fuzzy`, L643–655) | `fuzzyAccept`, `fuzzyLock` | Computably decidable `20 * hammingDist r' r ≤ 3 * n` |
| Protocol 1 (`fig:otm`, L657–674) | `qracState`, `OTMOracles`, `honestOTMPOVM`, `otmProtocol` | Built on `optimalQRAC` |
| Theorem 4.1 (`thm:otmCorrect`, L677–694) | `otm_correct_bound`, `otm_correct` | Plus counterexample `otm_correct_literal_alpha1_fails` |
| Lemma 4.2 (`lemma:accInp`, L697–737) | `lemma_first_accepting_input_repaired`, `lemma_first_accepting_input_marginal_counterexample` | Conditional repair + marginal counterexample |
| Theorem 4.3 (`thm:otmSound`, L741–844) | `QuantumOracleAdversary`, `realExec`, `otmSimulator`, `otm_soundness_concrete`, `otm_soundness`, `otm_soundness_distinguisher` | Proved unconditionally via `DualSDP` (`≤ q² (19/20)^n`) |
| Lemma A.1 (`lemma:superTail`, L890–932) | `supermartingale_tail_bound` | Reuses `Cslib.Probability.PMF.seqProcess_ge_le` |

## Upstream Libraries Reused

This formalization builds directly on canonical definitions and theorems from `Cslib`,
`CslibFrontier`, and `Mathlib`, including:

- `Cslib.Quantum`: `POVM`, `POVM.dilate`, `POVM.compress_dilate`, `POVM.densityProb`,
  `POVM.measureDensity`, `IsDensityMatrix`, `traceNorm`, `traceDistance`, `helstrom_success_le`,
  `helstromPOVM_success`, `pauliX`, `pauliZ`, `partialTraceLeft`.
- `Cslib.Probability.PMF`: `uniformOfFintype`, `pi`, `seqProcess_ge_le`, `StatisticallyClose`,
  `dist_map_le`, `dist_bind_le`.
- `Cslib.Crypto.Negligible` & `CslibFrontier.Crypto.Negligible.Basic`: `Negligible`,
  `negligible_geometric`, `not_negligible_const`, `Negligible.polynomiallyBounded_mul`.
- `CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure`: `PolynomiallyBounded.pow`,
  `PolynomiallyBounded.const`.
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace`: `Matrix.PosSemidef.trace_mul_nonneg`,
  `Matrix.PosSemidef.trace_nonneg`.

## Formalization Notes

1. **$2 \mapsto 1$ QRAC encoding angle swap (`main.tex:384-387`, `arXiv:2501.04168`)**:
   The angle table in `main.tex:384-387` assigns `00 ↦ π/8`, `01 ↦ -π/8`, `10 ↦ 5π/8`,
   `11 ↦ -5π/8` with `|ψ_θ⟩ = cos θ |0⟩ + sin θ |1⟩`, `μ₀ = Z`, and `μ₁ = X`. Because
   `|ψ_{5π/8}⟩ = -|ψ_{-3π/8}⟩` and `|ψ_{-5π/8}⟩ = -|ψ_{3π/8}⟩`, the `10` and `11` states have
   opposite `X`-basis projections: for `(1, b₁)`, measuring in `μ₁` recovers `b₁` with probability
   `sin²(π/8) = (2 - √2)/4 ≈ 0.1464 < 0.15` (`literalQRAC_prob1_true`) and uniform average `1/2`
   (`literalQRAC_avg_prob1`), causing correctness of Protocol 1 for `α = 1` to fail
   (`otm_correct_literal_alpha1_fails`). Replacing `10 ↦ 3π/8`, `11 ↦ -3π/8` (the standard
   Ambainis $2 \mapsto 1$ QRAC, `optimalQRAC`) restores decoding probability `cos²(π/8) ≈ 0.8536`
   for all `(b₀, b₁)` in both bases (`optimalQRAC_prob0`, `optimalQRAC_prob1`) and makes Protocol 1
   correct (`otm_correct`).

2. **Unconditional proof of Conjecture 3.2 (`conj:nonconv`, `main.tex:544-554`, `arXiv:2501.04168`)**:
   The paper states Program 1's upper bound `≤ 0.3` as Conjecture 3.2, noting numerical SciPy
   evidence of `≈ 0.253`. Using the `2 × 2` Hermitian trace-norm bound `‖√E X √E‖₁ ≤ √(4 E₀₀ E₁₁)`
   and AM–GM, we prove unconditionally that the exact supremum of Program 1 at threshold `0.83` is
   `√(161 / 2500) ≈ 0.25377155 < 0.3` (`disturbanceObj_le_exact`, `exact_disturbance_at_pBad`,
   `conjecture_nonconv`), and construct a diagonal POVM attaining `√(161 / 2500)` at recovery
   probability `0.83` (`disturbance_attained`). This makes Claim 3.1 (`claim_nonconv`,
   `claim_nonconv_cq`) and Corollary 3.3 (`corollary_guess`) unconditional as well.

3. **Marginal vs. conditional probabilities in Lemma 4.2 (`lemma:accInp`, `main.tex:697-737`, `arXiv:2501.04168`)**:
   Line 700 defines `p_i` as the unconditional marginal probability `Pr_{r₀, r₁, M}[x[i] = r_α[i]]`,
   while line 730 invokes Lemma A.1 (`supermartingale_tail_bound`), which requires a uniform upper
   bound on the conditional probability `Pr[x[i] = r_α[i] | x[1], ..., x[i-1]] ≤ p_i`. For the
   unconditional marginal definition, the `coinFlipPOVM` (an equal mixture of the honest
   measurement `μ_α^{⊗n}` and its bitwise negation) has `p_i = 1/2 < 0.83` on every coordinate yet
   is accepted by `FuzzyLock_{r_α}` with probability `≥ (1/2)(1 - negl(n))`, refuting the literal
   marginal statement (`lemma_first_accepting_input_marginal_counterexample`). Under the
   conditional supermartingale hypothesis, the exponential tail bound holds
   (`lemma_first_accepting_input_repaired`).

4. **Unconditional proof of Theorem 4.3 (`thm:otmSound`, `main.tex:741-844`, `arXiv:2501.04168`)**:
   The paper's proof sketches a simulator fixing a single index `α` before running the adversary
   (which does not simulate an adversary that chooses `α` adaptively or randomly) and relies on the
   marginal-to-supermartingale step of Lemma 4.2. Theorem 4.3 itself is unconditionally true: we
   construct a dynamic at-most-one-query simulator (`otmSimulator`) that answers `none` until the
   adversary's first accepting query `(α*, x*)`, makes one query to `g(α*)`, and locks out oracle
   `1 - α*` thereafter. The statistical distance between real and simulated executions is bounded
   by the probability of accepting queries to both oracles, which we bound by `q² · (19 / 20)^n`
   using an exact rational `2 × 2` dual SDP certificate (`dualY`, `dualY_sub_tau_posSemidef`) that
   tensorizes across `n` qubits (`twoStage_exp_moment_le`, `twoStage_win_prob_le_alpha`). This
   proves Theorem 4.3 unconditionally (`otm_soundness_concrete`, `otm_soundness`,
   `otm_soundness_distinguisher`).

5. **Naimark dilation phrasing (`main.tex:417-428`, `arXiv:2501.04168`)**:
   Lines 423–428 informally describe `U √M_i` as projectors. We formalize both the standard
   projective dilation on an ancilla-extended Hilbert space (`naimark_dilation`, reusing
   `Cslib.Quantum.POVM.dilate`) and the measurement-operator factorization
   `(U √M_i)† (U √M_i) = M_i` (`naimark_kraus_form`).
