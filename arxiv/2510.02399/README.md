# Simple Quantum Algorithm for Approximate $k$-Mismatch Problem (`arXiv:2510.02399v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Ruhan Habib, *"Simple Quantum Algorithm for Approximate $k$-Mismatch Problem"* (`arXiv:2510.02399v1`, 2025).

All definitions, explicit gate-level quantum circuits, algorithms, theorems, and concrete non-vacuity witnesses in `main.tex` (`arXiv:2510.02399v1`) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms across 12 self-contained submodules under `namespace Papers.arxiv_2510_02399`.

## Source & Attribution

- **Title**: *Simple Quantum Algorithm for Approximate $k$-Mismatch Problem*
- **Author(s)**: Ruhan Habib
- **Year**: 2025
- **Copyright**: © 2025 Ruhan Habib
- **Source**: https://arxiv.org/abs/2510.02399v1 (`arXiv:2510.02399v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### 1. Weak Search Hypothesis & Ancilla Marginalization (`main.tex:462, 465-466`)

In the statement of **Theorem 4 (Weak Search)** (`main.tex:459-470`, line 462), the success guarantee on the input circuit $\mathcal{D}$ is written without squaring the amplitude modulus:
$$
\lvert \langle j, F(j), 0^x \mid \mathcal{D} \mid j, 0, 0^x \rangle \rvert \ge \frac{2}{3} \quad \text{whenever } F(j) \in \{0, 1\}.
$$
Under that literal unsquared inequality, no black-box circuit construction $\mathcal{B}(\mathcal{D})$ can satisfy the stated conclusion simultaneously for all compatible functions $F : [0..2^n - 1] \to \{0, 1, 2\}$. Concretely, because $(2/3)^2 + (\sqrt{5}/3)^2 = 1$ with $\sqrt{5}/3 > 2/3$, the single-qubit rotation
$$
R = \begin{pmatrix} \sqrt{5}/3 & -2/3 \\ 2/3 & \sqrt{5}/3 \end{pmatrix}
$$
applied to the output qubit (`Papers.arxiv_2510_02399.ambiguousDecider`) satisfies $\lvert \langle j, 0, 0^x \mid \mathcal{D} \mid j, 0, 0^x \rangle \rvert = \sqrt{5}/3 > 2/3$ and $\lvert \langle j, 1, 0^x \mid \mathcal{D} \mid j, 0, 0^x \rangle \rvert = 2/3$ simultaneously on every $j$, making it compatible with both $F \equiv 0$ and $F \equiv 1$ (`Papers.arxiv_2510_02399.ambiguousDecider_satisfies_literal_unsquared`). Consequently, no black-box circuit $\mathcal{B}(\mathcal{D})$ can have acceptance probability both $\le 1/3$ (required for $F \equiv 0$) and $\ge 2/3$ (required for $F \equiv 1$); this impossibility is formally proved under standard Lean axioms in `Papers.arxiv_2510_02399.weakSearch_literal_unsquared_counterexample`.

As confirmed by the surrounding prose (`main.tex:449-457`, *"with probability of at least $2/3$"*) and the downstream application to Algorithm 5 (`main.tex:854-857`, where `ApproxBoundedHammingDecider` leaves phase-estimation/comparison ancillas non-zero rather than resetting them to $0^x$), the intended specification marginalizes (traces out) the ancilla qubits in both the hypothesis on $\mathcal{D}$ and the measurement output of $\mathcal{B}$: for every $j$ with $F(j) \in \{0, 1\}$, measuring $\mathcal{D}\lvert j, 0, 0^x\rangle$ yields $(j, F(j))$ (summing probabilities over all ancilla basis states) with probability at least $2/3$, and $\mathcal{B}\lvert 0, 0, 0^y\rangle$ yields $(j, 1)$ marginalized over its $y$ ancilla qubits. Under this repaired specification, `Papers.arxiv_2510_02399.weakSearch` proves false-positive probability $\le 1/9 \le 1/3$, positive/neutral acceptance probability $\ge 7/9 \ge 2/3$ whenever $F^{-1}(\{1\}) \neq \emptyset$, and $\tilde{O}(\sqrt{N})$ oracle/circuit overhead, and `Papers.arxiv_2510_02399.approxKMismatch` carries it cleanly through Algorithm 5 and Theorem 6.

### 2. Query Complexity Accounting & Deferred-Measurement $\mathbf{QSearch}$

- **Formal circuit-wired query counts (`QueryOp`)**: Alongside explicit elementary gate counts (`Circuit.length` over `ElementaryGateSet`, where 1-, 2-, and 3-qubit gates have unit cost), Theorems 2–6 (`amplitudeAmplification`, `quantumCounting`, `weakSearch`, `approxBoundedHammingDecider`, `approxKMismatch`) each include an explicit `QueryOp` witness list wired directly to the theorem's compiled circuit (`QueryOp.toCircuit ops = C`) proving `QueryOp.AllElemOver ElementaryGateSet ops`, exact oracle/subroutine structural soundness (`QueryOp.AllCallsSat`), and the exact asymptotic oracle query count (`QueryOp.callCount` / `callCountPred`): $O(\sqrt{T})$ calls to $\mathcal{A}, \mathcal{A}^{-1}, \chi$ in Theorem 2, $2\cdot\mathrm{nextPow2}(M) \in [2M, 4M] = \Theta(M)$ calls to $f$ in Theorem 3, $\tilde{O}(\sqrt{N})$ calls to $\mathcal{D}/\mathcal{D}^{-1}$ in Theorem 4, $O(\epsilon^{-1}\sqrt{m/k})$ calls to $X, Y$ in Theorem 5, and $\tilde{O}(\epsilon^{-1}\sqrt{mn/k})$ calls to $T, P$ in Theorem 6.
- **Unitary $\mathbf{QSearch}$ realization**: Theorem 2 (`main.tex:406-420`) is existential (*"There exists a quantum algorithm $\mathbf{QSearch}$"*). In line with `main.tex:403` (*"The principle of deferred measurement is implicitly used throughout this paper"*), `qsearchCircuit` (`AmplitudeAmplification.lean`) realizes this existential circuit directly as a unitary deferred-measurement circuit consisting of 2 direct trials plus 4 coherently parameterized random-iteration Grover trials selected by `selectFirstCircuit` rather than Algorithm 1 ($\mathbf{QSearch}'$, `main.tex:493-518`)'s classical loop with mid-circuit measurements.

### 3. Interval Bounds & Pattern Length Guards (`main.tex:283, 383-389, 773`)

- Definition 1 (`main.tex:283`) defines integer intervals $[L..R]$ for $L \le R$; accordingly, $[0..2n-1]$ and $[0..n-m]$ in Theorems 1 and 6 (`main.tex:383-388, 814-819`) implicitly require $1 \le n$ and $m \le n$, which appear explicitly as `hn : 1 ≤ n` and `hmn : m ≤ n` in `approxKMismatch`.
- By contrast, the empty-pattern case $m = 0$ is handled unconditionally without requiring $1 \le m$: for any $m \le k$ (including $m = 0$ since $1 \le k$), `approxHammingDeciderCircuit` returns YES cleanly via a single `X` gate (`[placeNot ...]`) with $0$ oracle queries, `substringDeciderCircuit` sets its inner decision bit via `[placeNot ...]` with $0$ oracle queries (gated by $j \le n - m$), and `two_pow_matchSearchBits_le` establishes $2^{\mathrm{matchSearchBits}(n,m)} \le 2n$ from $1 \le n$ alone. Neither `approxBoundedHammingDecider` nor `approxKMismatch` assumes `1 ≤ m`.

### 4. Minor Typographical Slips in Source Proof Prose (`main.tex:696, 708, 758, 848-849`)

The formalization reconciles several minor typographical slips in the proof text without changing theorem statements:
- Line 6 of Algorithm 4 (`main.tex:696`) omits `1 +` inside $\sqrt{1 + \epsilon}$ in $\beta = \sqrt{1 + 3\epsilon/2} - \sqrt{1 + \epsilon}$; `main.tex:715, 718` give the intended expression formalized in `betaParam` and `countParam`.
- `main.tex:708` writes $t' \le (1 + \epsilon/2)k$ vs. strict `<` in Algorithm 4 (`main.tex:701`) and `main.tex:745`; `main.tex:758` writes $-\beta^2$ instead of $+\beta^2$ when subtracting $2\beta\sqrt{1+\epsilon} + \beta^2$; and `main.tex:848-849` writes $T[j..j+m-1]$ matching $T[j..j+m)$ (`main.tex:837`).

## Module Overview

- `Papers/arxiv_2510_02399/Defs.lean` — integer/real intervals, $0$-based substrings, Hamming distance (`hammingDistance` wrapping Mathlib's `hammingDist`), `IsRMismatch`, `HasKMismatch`, `HasRMismatch`, `nextPow2`, and `ElementaryGateSet` (arity $\le 3$ over `Cslib.Quantum.Gate`).
- `Papers/arxiv_2510_02399/CircuitPrimitives.lean` — placed elementary gates, exact circuit inversion (`circuitInv`), wire-map embedding (`embedKet`), multi-controlled-X/Z (`mcxCircuit`, `mczCircuit`), controlled reflection `ctrlReflectZero`, and orthonormal measurement-probability transfer lemmas.
- `Papers/arxiv_2510_02399/ReversibleGadgets.lean` — clean-ancilla Bennett compilation (`cleanReversible`) of `Cslib.Circuits` De Morgan Boolean circuits over `ElementaryGateSet`, reversible gadgets (`neqCircuit`, `ltConstCircuit`, `addModCircuit`, `majorityDeMorganCircuit`), and `QueryOp` oracle/subroutine call-counting infrastructure (`QueryOp.toCircuit`, `AllElemOver`, `AllCallsSat`, `callCount`, `callCountPred`).
- `Papers/arxiv_2510_02399/QFTCircuit.lean` — explicit $O(p^2)$-gate inverse Quantum Fourier Transform (`invQftCircuit`) and exact action matching `Cslib.Quantum.qft`.
- `Papers/arxiv_2510_02399/SelectFirst.lean` — clean-ancilla reversible first-marked-slot multiplexer (`selectFirstCircuit`) eliminating intermediate measurements across parallel trials.
- `Papers/arxiv_2510_02399/AmplitudeAmplificationCore.lean` — exact 2D invariant-subspace analysis of $\mathbf{Q}(\mathcal{A}, \chi) = -\mathcal{A}\mathbf{S}_0\mathcal{A}^{-1}\mathbf{S}_\chi$, sub-event scaling $\Pr_j[E] \le (2j+1)^2 \Pr_0[E]$, `binaryPowCircuit`, `ctrlGroverStep`, and the single random-iteration trial `qsearchTrialCircuit` ($\ge 7/16$ success).
- `Papers/arxiv_2510_02399/AmplitudeAmplification.lean` — deferred-measurement `qsearchCircuit` (2 direct + 4 amplified trials multiplexed via `selectFirstCircuit`) and Theorem 2 (Amplitude Amplification, `amplitudeAmplification`, success probability $> 8/9 \ge 2/3$ and explicit $O(\sqrt{T})$ `QueryOp` + gate bounds).
- `Papers/arxiv_2510_02399/QuantumCounting.lean` — Dirichlet-kernel phase-estimation tail analysis, `countCircuit`, `countCircuitOfXor`, and Theorem 3 (Counting, `quantumCounting`, error probability $< 1/(2(k - 1))$ for $k \ge 2$, $\Theta(M)$ `xorQuery` calls, and $O(Mn + \log^2 M)$ circuit size).
- `Papers/arxiv_2510_02399/WeakSearch.lean` — counterexample to the literal unsquared hypothesis at `main.tex:462` (`ambiguousDecider`, `weakSearch_literal_unsquared_counterexample`), finite-PMF Hoeffding amplification via `Cslib.Probability.PMF`, Algorithm 2 (`weakSearchAuxCircuit`), Algorithm 3 (`weakSearchCircuit`), and the repaired Theorem 4 (Weak Search, `weakSearch`, with $\tilde{O}(\sqrt{N})$ `QueryOp` calls and gate size).
- `Papers/arxiv_2510_02399/ApproxHammingDecider.lean` — algebraic parameter bounds ($\beta$, $\alpha$, $M$), reversible `sin²`-symmetry threshold comparator (`thresholdCheckCircuit`), reusable `approxDeciderCore`, coherent XOR mismatch oracle (`mismatchCtrlOracle`), Algorithm 4 (`approxHammingDeciderCircuit`), and Theorem 5 (`approxBoundedHammingDecider`, unconditional on `m`, with $O(\epsilon^{-1}\sqrt{m/k})$ `xorQuery` calls and $\tilde{O}(\epsilon^{-1}\sqrt{m/k})$ gates).
- `Papers/arxiv_2510_02399/ShiftedOracle.lean` — coherent shifted-index mismatch phase oracles (`shiftedMismatchInnerOracle` and `shiftedMismatchFullOracle` + `QueryOp` decomposition) computing $j + i$ reversibly via `cleanReversible (carryLookaheadAdd wAdd)` and querying `T'` and `P'` via `xorQuery`, with exact ket evaluation and explicit gate/query bounds.
- `Papers/arxiv_2510_02399/ApproxKMismatch.lean` — coherent substring decider (`substringDeciderCircuit`), Algorithm 5 (`approxKMismatchCircuit`), Theorem 6 / Theorem 1 (Section 3 Main Theorem, `approxKMismatch` for $1 \le n, m \le n$ with $\tilde{O}(\epsilon^{-1}\sqrt{mn/k})$ gates and `xorQuery` calls), and 4 concrete non-degenerate joint non-vacuity witnesses.

## Theorem, Definition & Algorithm Mapping

Every compiled definition, algorithm, and theorem in `main.tex` (`arXiv:2510.02399v1`) is mapped 1-to-1 below:

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2510_02399.*`) | Module |
| :--- | :--- | :--- |
| Definition 1 (Intervals, `L282`) | `intIcc`, `intIco`, `intIoc`, `intIoo`, `realIcc`, `realIco`, `realIoc`, `realIoo`, `intIco_eq_diff`..`realIoo_eq_diff` | `Defs.lean` |
| Definition 2 (Hamming Distance, `L330`) | `substring`, `hammingDistance`, `hammingDistance_eq_card_filter` | `Defs.lean` |
| Definition 3 ($k$-mismatch Problem, `L350`) | `IsRMismatch`, `HasKMismatch`, `HasRMismatch`, `hasKMismatch_iff`, `hasRMismatch_iff` | `Defs.lean` |
| Theorem 1 (Section 3 Main Theorem, `L376`) | `approxKMismatch` (`1 ≤ n, m ≤ n`; `QueryOp` + gate bounds) | `ApproxKMismatch.lean` |
| Theorem 2 (Amplitude Amplification, `L406`) | `amplitudeAmplification` (success, gate size, `QueryOp` calls to `A`/`A⁻¹`/`χ`) | `AmplitudeAmplification.lean` |
| Theorem 3 (Counting, `L422`) | `quantumCounting` (error tail, `QueryOp` `xorQuery` count `2 * M'`, gate size) | `QuantumCounting.lean` |
| Theorem 4 (Weak Search, `L459`) | `weakSearch` (repaired; `QueryOp` calls + gate size) + `weakSearch_literal_unsquared_counterexample` (`L462`) | `WeakSearch.lean` |
| Algorithm 1 (`QSearch'`, `L493`) | `qsearchCircuit` (deferred-measurement realization of Theorem 2) | `AmplitudeAmplification.lean` |
| Algorithm 2 (`Weak_Search_Auxiliary`, `L538`) | `weakSearchAuxCircuit` | `WeakSearch.lean` |
| Algorithm 3 (`Weak_Search`, `L566`) | `weakSearchCircuit` | `WeakSearch.lean` |
| Theorem 5 (Approximate Bounded Hamming Distance, `L671`) | `approxBoundedHammingDecider` (any `m : ℕ`; `QueryOp` + gate bounds) | `ApproxHammingDecider.lean` |
| Algorithm 4 (`ApproxBoundedHammingDecider`, `L688`) | `approxHammingDeciderCircuit` | `ApproxHammingDecider.lean` |
| Theorem 6 (Approximate $k$-Mismatch, `L806`) | `approxKMismatch` (`1 ≤ n, m ≤ n`; `QueryOp` + gate bounds) | `ApproxKMismatch.lean` |
| Algorithm 5 (`ApproxBoundedDistMatching`, `L828`) | `substringDeciderCircuit`, `approxKMismatchCircuit` | `ApproxKMismatch.lean` |

## Non-Vacuity Witnesses

Four concrete, non-degenerate joint witnesses in `Papers/arxiv_2510_02399/ApproxKMismatch.lean` inhabit all main theorem hypotheses simultaneously on intended-domain inputs:

- `Papers.arxiv_2510_02399.approxKMismatch_nonvacuity_yes` — $n = 6, m = 3, k = 1, \epsilon = 1/2$, `T = [false, true, false, true, true, false]`, `P = [true, false, true]` (exact match at alignment $j = 1$).
- `Papers.arxiv_2510_02399.approxKMismatch_nonvacuity_no` — $n = 6, m = 3, k = 1, \epsilon = 1/2$, `T = [false, false, false, false, false, false]`, `P = [true, true, true]` (every alignment has distance $3 > 3/2$).
- `Papers.arxiv_2510_02399.approxBoundedHammingDecider_nonvacuity` — $m = 4, k = 1, \epsilon = 1/2$, realizing both the YES case ($\delta_H(X, Y) = 1 \le 1$) and the NO case ($\delta_H(X, Z) = 4 > 3/2$).
- `Papers.arxiv_2510_02399.weakSearch_nonvacuity` — concrete 3-valued function $F : (\mathrm{Fin}\,2 \to \mathrm{Bool}) \to \mathrm{Fin}\,3$ attaining all three values $\{0, 1, 2\}$ with a single-`CNOT` decider circuit `D`.

## Upstream Declarations Reused

The formalization directly builds on canonical carriers and theorems from `Mathlib`, `Cslib`, and `CslibFrontier`:

- **Mathlib**: `hammingDist` (`Mathlib.InformationTheory.Hamming`), `Nat.clog` (`Mathlib.Data.Nat.Log`), `Set.Icc`/`Set.Ico`/`Set.Ioc`/`Set.Ioo`, `ENat` (`ℕ∞`), `Complex.exp`, `Real.sin`/`Real.arcsin`/`Real.sqrt`, and finite-sum / geometric-sum lemmas.
- **Cslib & CslibFrontier**:
  - Quantum circuits, gates, states, and oracles: `Cslib.Quantum.Circuit`, `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Qubits`, `Cslib.Quantum.ket`, `Cslib.Quantum.xorQuery`, `Cslib.Quantum.qft`, `Cslib.Quantum.GateCode` (`CslibFrontier.Computability.Circuit.Quantum.{Basic,Code,Oracle.Basic,Parallel,PhaseGates,Reversible,Reversible.Resources}`, `CslibFrontier.Foundations.Quantum.Fourier`, `CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch`).
  - Boolean circuits & bitstrings: `Cslib.Circuits.Boolean.leCircuit`, `Cslib.Circuits.Boolean.carryLookaheadAdd`, `Cslib.Circuits.Boolean.complexity_threshold_le`, `Cslib.majority`, `Cslib.BitString`, `Cslib.BitString.equivFin`, `Cslib.BitString.zeroExtend` (`CslibFrontier.Computability.Circuit.Boolean.{AtLeast,CarryLookahead,Comparison}`, `CslibFrontier.Foundations.Data.BitString.Basic`).
  - Finite-PMF concentration: `Cslib.Probability.PMF` Hoeffding bounds (`CslibFrontier.Probability.{Concentration,PMF.Event}`).
