# Approximate Quantum Fourier Transform in Logarithmic Depth on a Line (`arXiv:2504.20832`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Elisa Bäumer, David Sutter, and Stefan Woerner,
*"Approximate Quantum Fourier Transform in Logarithmic Depth on a Line"* (`arXiv:2504.20832`).

All definitions, intermediate constructions, main lemmas, main theorems, remarks, source-note
disproof witnesses, and non-vacuity certificates are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem
axioms, inside `namespace Papers.arxiv_2504_20832`.

## Source & Attribution

- **Title**: *Approximate Quantum Fourier Transform in Logarithmic Depth on a Line*
- **Author(s)**: Elisa Bäumer, David Sutter, Stefan Woerner
- **Copyright**: Copyright © 2025 Elisa Bäumer, David Sutter, Stefan Woerner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.20832 (`arXiv:2504.20832v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

This formalization builds directly on canonical upstream quantum-information and linear-algebra
carriers rather than duplicating them:

- **`Cslib`**: `Cslib.Quantum.Gate` (`unitaryGroup`, `Gate`, `place`, `Qubits`, `onFirst`,
  `onSecond`, `unitaryEquiv`), `Cslib.Quantum.Circuit`, `Cslib.Quantum.QFT` (`qft`,
  `qft_apply_eq_exp`, `ZMod.stdAddChar`), `Cslib.Quantum.DensityMatrix` (`IsDensityMatrix`,
  `pureState`, `isDensityMatrix_pureState`), `Cslib.Quantum.Hadamard` (`hadamardN`),
  `Cslib.BitString.Basic` (`equivFin`, `signVal`).
- **`CslibFrontier`**: `CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition`
  (`Matrix.traceNorm`, `Matrix.exists_unitary_polar`, `Matrix.traceNorm_eq_max_re_trace`,
  `Matrix.re_trace_conjTranspose_mul_le_traceNorm`),
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace` (`PosSemidef.trace_mul_nonneg`).
- **`Mathlib`**: `Matrix.l2_opNorm`, `EuclideanSpace`, `ZMod`, `AddChar`, `CFC.sqrt`, spectral
  decomposition for Hermitian matrices, and real/complex analysis bounds.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2504_20832.Defs` | Binary/Fourier encodings, 1D nearest-neighbor `LineCircuit` & `DynamicLineCircuit`, `diamondDist`, `stateDist`, `stateSetS`, `uniformStateSetS`, `uniformStateSetT`, `uniformStateSetTBar` |
| `Papers.arxiv_2504_20832.Distances` | Section 2.1 distance chain (`eq_distances`), fidelity-norm bound, `stateDist` API, exact `QFT`/`QFS`/`FPE`/`ADD`/backward `QFT†` algebraic identities |
| `Papers.arxiv_2504_20832.QFS` | **Lemma 2.1 (`lem_QFS`)** — `2n`-qubit 1D approximate QFS in depth `O(log(n / ε))` and exact adjoint bound |
| `Papers.arxiv_2504_20832.CircuitOps` | Parallel circuit merging, 1D swap-network routing, and exact wire-permutation utilities |
| `Papers.arxiv_2504_20832.ExactQFT1D` | Exact `m`-qubit 1D nearest-neighbor QFT and `QFT†` in depth `O(m)` |
| `Papers.arxiv_2504_20832.FPEBlock` | Parallel `3t`-qubit local Fourier phase estimation blocks, rounding analysis, and Fejér-kernel tail bounds |
| `Papers.arxiv_2504_20832.FPE` | **Lemma 2.2 (`lem_FPE`)**, polynomial-uniformity specialization, and conjugate `lemma_fpeBar` |
| `Papers.arxiv_2504_20832.DynamicCore` | Semantics and composition of 1D dynamic circuits (`ImplementsUnitary`, `PreservesAncZero`, `SupportedOnAncZero`) |
| `Papers.arxiv_2504_20832.LocalRouting` | Constant-depth 1D local routing primitives (`swapPairCircuit`, block-local permutations) |
| `Papers.arxiv_2504_20832.DynamicBusCnot` | Constant-depth measurement-based long-range CNOT / fanout bus on a 1D line |
| `Papers.arxiv_2504_20832.DynamicBlockCnot` | Parallel non-overlapping long-range CNOT layers on a 1D line |
| `Papers.arxiv_2504_20832.DynamicToffoli` | Constant-depth measurement-based long-range Toffoli layers on a 1D line |
| `Papers.arxiv_2504_20832.CarryTreeDefs` | Prefix carry-lookahead tree schedules (`P`, `G`, `C` rounds) and non-overlapping interval geometry |
| `Papers.arxiv_2504_20832.CarryTree` | Correctness and `O(log n)` depth of the 1D dynamic prefix carry tree |
| `Papers.arxiv_2504_20832.DynamicAdder` | **Lemma 2.3 (`lem_add`)** — `5n`-qubit 1D dynamic quantum carry-lookahead adder in depth `O(log n)` |
| `Papers.arxiv_2504_20832.ClassicalAdder` | `4n`-qubit 1D dynamic LSB- and MSB-ordered classical-constant adders reusing register `B` as ancilla (Remark 2) |
| `Papers.arxiv_2504_20832.UniformQFT` | **Lemma 1.1 (`lem_QFT_1D`)** (`lemma_aqft_uniform`, `_one`, `_poly`) and Section 3 backward AQFT (`lemma_aqft_backward`) |
| `Papers.arxiv_2504_20832.ChannelLift` | `2n → 4n` meshed 1D lifting, full CPTP trace-norm contractivity for `DynamicLineCircuit`, depth-1 classical phases, and exact 5-step decoding identity |
| `Papers.arxiv_2504_20832.MainResults` | **Theorem 1.2 (`thm_QFT_1D`)** (`theorem_aqft_general`, `aqftGeneral_mean_sq_err_le`) and **Remark 1 (`remark:randomstate`)** |
| `Papers.arxiv_2504_20832.Witnesses` | Compiling disproofs for `main.tex:431` and `main.tex:371,827` and non-degenerate joint non-vacuity certificates |

## Main Results

Every compiled mathematical claim in `main.tex` (`arXiv:2504.20832`,
890 lines) is accounted for below:

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Distance chain `eq_distances` (`main.tex:420-436`) | `diamondDist_le_phase_opNorm`, `diamondDist_le_opNorm`, `opNorm_kronecker_one`, `opNorm_eq_stateDist_unitSphere` (`Distances`) | Finite Hilbert spaces `ι`, `E` with `[Nonempty ι] [Nonempty E]`, arbitrary unitaries `U V : unitaryGroup ι ℂ`, phase `φ : ℝ`; matches source without narrowing. | `dist_◇(U, V) ≤ ‖e^{iφ} U - V‖_∞ ≤ ‖U - V‖_∞ = ‖(U - V) ⊗ I_E‖_∞ = dist_{S(H_{AE})}(U, V)`. | `diamondDist`, `unitaryChannel`, `Matrix.traceNorm`, `Matrix.l2_opNorm`, `stateDist` on `Cslib.Quantum` / `CslibFrontier`. | Exact `1/2` trace-norm prefactor; `Nonempty` guards vacuous `sSup ∅`; full finite `E` without dimension restriction. | `FAITHFUL` |
| Pure-state fidelity inequality (`main.tex:431`) | `sqrt_two_sub_two_norm_inner_le_norm_sub` (`Distances`), `fidelity_prose_ineq_counterexample` (`Witnesses`) | Arbitrary complex inner-product space `H` and unit vectors `‖ω‖ = 1`, `‖τ‖ = 1` (generalizes finite-dim `ℂ^d`). | Source reverses the inequality (`‖ω - τ‖₂ ≤ √(2 - 2\lvert⟨ω\mid τ⟩\rvert)`); disproved on `(\lvert 0⟩, -\lvert 0⟩)` and repaired to `√(2 - 2\lvert⟨ω\mid τ⟩\rvert) ≤ ‖ω - τ‖₂`. | `InnerProductSpace ℂ H`, `inner`, `Real.sqrt`, `ket`. | Counterexample satisfies all standing unit-state hypotheses under standard Lean axioms; repaired direction supports the fidelity implication in L432. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Exact `QFT` / `ADD` / backward `QFT†` identities (`main.tex:340-344,509-522,555-568`) | `qftAB_eq_comp_ket_zero`, `qftAB_eq_comp_on_stateSetS`, `addPair_fourier_basis`, `qftOnQubits_star_ket`, `backward_qft_identity` (`Distances`), `qftBackwardAB_eq_comp_on_stateSetS` (`UniformQFT`) | Arbitrary `n : ℕ`, computational/Fourier basis labels and states in `stateSetS n E`. | Exact equality of `SWAP · FPE · QFS · (I ⊗ H^{⊗ n})` with `QFT_AB`, Fourier-basis action of `ADD`, and `SWAP · FPĒ · QFS† · (I ⊗ H^{⊗ n}) = QFT†_AB`. | `qftAB`, `qfsAB`, `fpeAB`, `fpeBarAB`, `swapAB`, `hadamardOnB`, `addPair`, `fourierState` on `Cslib.Quantum.QFT`. | Exact bit-reversal convention on meshed registers `A` and `B`; verified on all `n` without toy truncation. | `FAITHFUL` |
| Lemma 2.1 `lem_QFS` & `eq:AQFS` (`main.tex:463-465,448`) | `lemma_qfs`, `approxQfsCircuit`, `opNorm_qfsAB_sub_approxQfsCircuit_le`, `opNorm_star_qfsAB_sub_adjoint_le` (`QFS`) | `1 ≤ n`, `0 < ε < 1` (generalizes `1 / poly(n) ≤ ε < 1` by dropping the lower polynomial cut-off); holds for all finite `E`. | Explicit `2n`-qubit 1D nearest-neighbor circuit `approxQfsCircuit n (qfsKMax n ε)` of depth `≤ 5 log(n / ε) + 12` (`≤ 23 log(n / ε)` for `n ≥ 2`) with `‖QFS_AB - C‖_∞ ≤ ε`, `dist_S ≤ ε`, and `dist_◇ ≤ ε`. | `LineCircuit (2 * n)`, `qfsAB`, `stateSetS`, `stateDist`, `diamondDist`. | Genuine nearest-neighbor `LineGate.adj` gates with explicit disjoint layers; no `1/poly(n)` weakening; adjoint bound proved identically. | `GENERALIZES` |
| Lemma 2.2 `lem_FPE` & `eq_AFPE` (`main.tex:495-498,487`) | `lemma_fpe`, `lemma_fpe_poly`, `lemma_fpeBar`, `approxFpeCircuit`, `approxFpeBarCircuit` (`FPE`) | `1 ≤ n`, `0 < ε < 1`, arbitrary `P ≥ 0` (plus `lemma_fpe_poly` for `P ≤ D n^d`, `n ≥ 2`, `D ≥ 1`); generalizes `1 / poly(n) ≤ ε < 1` and removes `dim E ≥ 2^{2n}` lower bound. | Explicit `2n`-qubit 1D nearest-neighbor circuit of depth `≤ 864 log(n max(P,1) / ε²) + 2600` (`≤ 4700 log(n max(P,1) / ε²)` for `n ≥ 2`, `O_{D,d}(log(n / ε²))` for poly `P`) with `dist_{T_uni^{(P)}}(FPE_AB, C) ≤ ε` (and conjugate `FPĒ_AB` on `T̄_uni^{(P)}`). | `LineCircuit (2 * n)`, `fpeAB`, `fpeBarAB`, `uniformStateSetT`, `uniformStateSetTBar`, `stateDist`. | Complete Fejér-kernel tail bound and disjoint `3t`-qubit block exact 1D QFTs; jointly inhabited on entangled `n = 2, E = Fin 4` in `Witnesses`. | `GENERALIZES` |
| Lemma 2.3 `lem_add` & `eq_ADD_def` (`main.tex:532-534,506`) | `lemma_add`, `qclaDynamicCircuit`, `qclaDynamicCircuit_depth_le`, `qclaDynamicCircuit_implementsUnitary` (`DynamicAdder`), `classicalAddDynamicCircuit`, `classicalAddMSBDynamicCircuit` (`ClassicalAdder`) | `1 ≤ n`; exact action on all density matrices supported on ancilla-zero subspace `addAncSet n` with arbitrary finite reference `E`. | Explicit `5n`-qubit 1D nearest-neighbor dynamic circuit `qclaDynamicCircuit n` implementing `qclaTargetUnitary n` (`\lvert a⟩\lvert b⟩ ↦ \lvert a+b⟩\lvert b⟩`) in depth `≤ 3736 log₂ n + 31 = O(log n)` (plus `4n`-qubit classical-constant LSB/MSB adders for Remark 2). | `DynamicLineCircuit (5 * n)`, `ImplementsUnitary`, `addAncSet`, `qclaTargetUnitary`. | Full measurement + classical feed-forward semantics (`DynamicLineCircuit.applyChannelExt`); `qclaTargetUnitary 2 ≠ 1` verified in `Witnesses`. | `FAITHFUL` |
| Lemma 1.1 `lem_QFT_1D` & `eq:AQFT_uni_def` (`main.tex:326-328,322-323`) | `lemma_aqft_uniform`, `lemma_aqft_uniform_one`, `lemma_aqft_uniform_poly`, `aqftUniformCircuit` (`UniformQFT`) | `1 ≤ n`, `0 < ε < 1`, `P ≥ 0` (specializations `P = 1` and `P ≤ D n^d`); generalizes `1 / poly(n) ≤ ε < 1` and works for every finite `E`. | Explicit `2n`-qubit 1D nearest-neighbor circuit `aqftUniformCircuit n ε P` of depth `≤ 869 log(n max(P,1) / ε²) + 2036` (`≤ 3820 log(...)` for `n ≥ 2`) with `dist_{S_uni^{(P)}}(QFT_AB, C) ≤ ε`. | `LineCircuit (2 * n)`, `qftAB`, `uniformStateSetS`, `stateDist`. | Wired directly through `lemma_qfs`, `lemma_fpe`, `qftAB_eq_comp_on_stateSetS`; non-degenerate `n = 2, E = Fin 4` witness and `qftAB 2 ≠ 1` in `Witnesses`. | `GENERALIZES` |
| Section 3 backward AQFT `eq:backwardqft` (`main.tex:555-568`) | `lemma_aqft_backward`, `aqftBackwardCircuit`, `qftBackwardAB` (`UniformQFT`) | `1 ≤ n`, `0 < ε < 1`, `P ≥ 0`, arbitrary finite `E`. | Explicit `2n`-qubit 1D nearest-neighbor circuit `aqftBackwardCircuit n ε P` of depth `≤ 869 log(n max(P,1) / ε²) + 2036` (`≤ 3820 log(...)` for `n ≥ 2`) achieving `dist_{S_uni^{(P)}}(QFT†_AB, C) ≤ ε`. | `LineCircuit (2 * n)`, `qftBackwardAB`, `uniformStateSetS`, `uniformStateSetTBar`. | Uses `(approxQfsCircuit)†` and `approxFpeBarCircuit` directly; jointly inhabited on `n = 2, E = Fin 4` in `Witnesses`. | `FAITHFUL` |
| Five-step decoding identity `eq:constr_generalinputs` / `eq:constr_generalinputs2` (`main.tex:371,822-829,851,856`) | `exact_five_step_cancellation_on_ancZero` (`ChannelLift`), `add_adjoint_phase_sign_counterexample` (`Witnesses`) | `n : ℕ`, `c₁ c₂ : ZMod (2 ^ n)`, ancilla-zero basis inputs `∀ a ∈ classicalAddAncSet n, x a = false`. | Source writes final step `ADD†_{A, C_1}`, leaving phase `ω_N^{2 j c_1}` (disproved on `n = 2, c₁ = 1, c₂ = 0` even up to any global phase `e^{iφ}`); repaired to `ADD_{A, C_1}` (`addConstLSBOn4n n c₁`), yielding exact cancellation `= QFT`. | `addConstLSBOn4n`, `addConstMSBOn4n`, `classicalPhaseLSBOn4n`, `classicalPhaseMSBOn4n`, `qftOn4n`, `classicalAddAncSet`. | Repair preserves exact `4n`-qubit width and `O(log n)` depth; disproof uses exact `4n`-qubit operators under standard Lean axioms. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Theorem 1.2 `thm_QFT_1D`, `eq:AQFT_def`, Remark 2 (`main.tex:355-357,818-882`) | `theorem_aqft_general`, `aqftGeneral_mean_sq_err_le`, `aqftGeneralCircuit`, `aqftGeneralChannel`, `uniformizedState_mem_uniformStateSetS` (`MainResults`) | `1 ≤ n`, `0 < ε < 1`, arbitrary finite `E`, arbitrary density matrix `ρ` (or pure unit `ψ`) supported on ancilla-zero subspace `classicalAddAncSet n` (`\lvert 0⟩_{BXw}`); generalizes `1 / poly(n) ≤ ε < 1`. | Explicit `4n`-qubit 1D nearest-neighbor dynamic circuit family `aqftGeneralCircuit n ε c₁ c₂` of worst-case depth `≤ 16917 log(n / ε²) + 18380` (`≤ 43555 log(n / ε²)` for `n ≥ 2`) whose randomized deferred-measurement CPTP channel satisfies `½ ‖Φ(ρ) - (QFT_{4n} ⊗ I_E)(ρ)‖₁ ≤ ε` and coherent mean-square error `≤ ε²`. | `DynamicLineCircuit (4 * n)`, `aqftGeneralChannel`, `qftOn4n`, `IsDensityMatrix`, `SupportedOnAncZero`, `Matrix.traceNorm`. | Uses sign-repaired final `ADD(+c₁)`, full CPTP trace-norm contractivity (`DynamicLineCircuit.traceNorm_applyChannelExt_le`) handling step-3 ancilla leakage onto register `B`, and non-degenerate `n = 2, E = Fin 4` witness (`qftOn4n 2 ≠ 1`). | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Remark 1 `remark:randomstate` (`main.tex:874-876`) | `remark_randomstate_markov` (`MainResults`) | `1 ≤ n`, `0 < ε < 1`, `0 < t`, arbitrary finite `E`, unit pure state `ψ` supported on `\lvert 0⟩_{BXw}`. | At most a `1 / t²` fraction of key pairs `(c₁, c₂) ∈ ZMod (2 ^ n)²` have approximation error `≥ t ε`. | `aqftGeneralUnitary`, `qftOn4n`, `classicalAddAncSet`, `Finset.filter`. | Follows directly from `aqftGeneral_mean_sq_err_le` via Markov's inequality; non-vacuity verified on `n = 2, E = Fin 4`. | `FAITHFUL` |

## Formalization Notes

During formalization of `arXiv:2504.20832` (`main.tex`), two local
discrepancies were identified in the compiled source and resolved with minimal, mathematically sharp
repairs while preserving all circuit-width and logarithmic-depth bounds:

1. **Direction of the pure-state fidelity–Euclidean-norm inequality (`main.tex:431`, `arXiv:2504.20832`)**:
   - *Source text*: Section 2.1 (`main.tex:431–432`) states that for any two pure states
     $\lvert\omega\rangle, \lvert\tau\rangle$,
     $\|\lvert\omega\rangle - \lvert\tau\rangle\|_2 \le \sqrt{2 - 2\lvert\langle\omega\mid\tau\rangle\rvert}$,
     to conclude that small $\ell_2$ distance implies high fidelity.
   - *Discrepancy & compiling witness*: Because
     $\|\lvert\omega\rangle - \lvert\tau\rangle\|_2^2 = 2 - 2\operatorname{Re}\langle\omega\mid\tau\rangle \ge 2 - 2\lvert\langle\omega\mid\tau\rangle\rvert$,
     the inequality runs in the opposite direction. `Papers.arxiv_2504_20832.fidelity_prose_ineq_counterexample`
     (in `Witnesses.lean`, under standard Lean axioms) refutes the written direction on the unit
     states $\lvert\omega\rangle = \lvert 0\rangle$, $\lvert\tau\rangle = -\lvert 0\rangle$, where
     $\sqrt{2 - 2\lvert\langle\omega\mid\tau\rangle\rvert} = 0 < 2 = \|\lvert\omega\rangle - \lvert\tau\rangle\|_2$.
   - *Sharp repair*: `Papers.arxiv_2504_20832.sqrt_two_sub_two_norm_inner_le_norm_sub` (in
     `Distances.lean`) proves the sharp inequality
     $\sqrt{2 - 2\lvert\langle\omega\mid\tau\rangle\rvert} \le \|\omega - \tau\|_2$ for all unit
     vectors in any complex inner-product space, which yields the fidelity consequence intended in
     `main.tex:432`.

2. **Sign of the final classical modular adder in the general-input AQFT decoding (`main.tex:371,827,851,856`, `arXiv:2504.20832`)**:
   - *Source text*: Equations (`eq:constr_generalinputs`, `main.tex:371`) and
     (`eq:constr_generalinputs2`, `main.tex:822–829`, repeated at `main.tex:851,856`) write the
     five-step decoding sequence on computational basis inputs $\lvert j\rangle_A\lvert 0\rangle_B$
     as $\mathrm{ADD}^\dagger_{A,C_1} \mathrm{QFS}^\dagger_{A,C_2} \mathrm{QFT}_{A,B} \mathrm{ADD}_{A,C_2} \mathrm{QFS}_{A,C_1}$.
   - *Discrepancy & compiling witness*: After the fourth step $\mathrm{QFS}^\dagger_{A,C_2}$, the
     state is
     $\omega_N^{j c_1}\lvert\phi(j)\rangle = N^{-1/2}\sum_{k=0}^{N-1}\omega_N^{j(k + c_1)}\lvert k\rangle = N^{-1/2}\sum_{k'=0}^{N-1}\omega_N^{j k'}\lvert k' - c_1\rangle$.
     Applying $\mathrm{ADD}^\dagger_{A,C_1}$ (`\lvert k\rangle ↦ \lvert k - c_1\rangle`) shifts
     $\lvert k' - c_1\rangle$ to $\lvert k' - 2 c_1\rangle$, leaving an uncancelled relative phase
     $\omega_N^{2 j c_1}$ rather than recovering $\lvert\phi(j)\rangle$.
     `Papers.arxiv_2504_20832.add_adjoint_phase_sign_counterexample` (in `Witnesses.lean`, under
     standard Lean axioms) refutes the `ADD†_{A, C_1}` five-step identity for $n = 2$, $c_1 = 1$,
     $c_2 = 0$ on ancilla-zero inputs even up to any global phase $e^{i\varphi}$.
   - *Sharp repair*: Replacing the final step $\mathrm{ADD}^\dagger_{A,C_1}$ by
     $\mathrm{ADD}_{A,C_1}$ (`\lvert k\rangle ↦ \lvert k + c_1\rangle`, `addConstLSBOn4n n c₁`,
     implemented by `classicalAddDynamicCircuit n c₁` with identical $4n$-qubit width and
     $O(\log n)$ 1D depth) cancels $\omega_N^{j c_1}$ identically, as proved in
     `Papers.arxiv_2504_20832.exact_five_step_cancellation_on_ancZero` (`ChannelLift.lean`) and
     used in `Papers.arxiv_2504_20832.theorem_aqft_general` (`MainResults.lean`).
