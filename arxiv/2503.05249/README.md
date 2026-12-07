# Quantum dual extended Hamming code immune to collective coherent errors (`arXiv:2503.05249v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled LaTeX source `arxiv.tex` of `arXiv:2503.05249v5` (*"Quantum dual extended Hamming code immune to collective coherent errors"* by En-Jui Chang, Phys. Rev. A **112**, 052410 (2025)). Each discrepancy is accompanied by a compiling Lean 4 counterexample and a repaired formalization proved under standard Lean axioms.

### 1. Outer and Concatenated Parity-Check Index Bounds (Section II.B Eqs. (4b), (5b) and Section III Eq. (7b))

- **Source location**: `arXiv:2503.05249v5`, Section II.B Eqs. (4b) and (5b) (`arxiv.tex`, lines 273 and 280), and Section III Eq. (7b) (`arxiv.tex`, lines 301–302).
- **Note**: Eq. (4b) defines
  $$g_i^X = \bigotimes_{j=0}^{2^i - 1} \bigotimes_{k=0}^{2^{r-i} - 1} X_{j(2^{r-i}) + k}, \quad i \in \{1, \dots, r\},$$
  and Eqs. (5b) and (7b) use the same index loop. Because $(j, k) \mapsto j \cdot 2^{r-i} + k$ maps $\{0, \dots, 2^i - 1\} \times \{0, \dots, 2^{r-i} - 1\}$ surjectively onto $\{0, \dots, 2^r - 1\}$ whenever $i \le r$, the literal index bounds hit every physical qubit $0 \le q < 2^r$ for all $1 \le i \le r$. In particular, for all $r \ge 2$, the resulting operators $g_1^X, \dots, g_r^X$ collapse to the identical all-$X$ operator $X^{\otimes 2^r}$, failing linear independence and failing to yield $2^r - (r + 1)$ logical qubits.
- **Lean counterexamples (`Papers/arxiv_2503_05249/ExtendedHammingOuter.lean`)**:
  - `literalOuterXMask_eq_true`: proves `literalOuterXMask r i q = true` for every `i ≤ r` and every `q : Fin (2 ^ r)`.
  - `literalOuterXMask_degenerate`: proves `literalOuterXMask r 1 = literalOuterXMask r 2` for every `r ≥ 2`.
  - `literalOuterXMask_not_linearIndependent`: exhibits a nonzero `f : Fin (r + 1) → ZMod 2` whose linear combination of literal indicator vectors vanishes identically for `r ≥ 2`.
- **Formalized statement**: Restricting $j$ to $\{0, \dots, 2^{i-1} - 1\}$ and indexing qubit $2j \cdot 2^{r-i} + k$ (`outerXMask`, `outerZMask`, `outerXMask_succ_iff_doubleLoop`) restores the dyadic parity checks of the extended Hamming dual, reproduces Eqs. (8a)–(8c) at $r = 2$, and is linearly independent over $\mathbb{F}_2$ (`linearIndependent_outerXMaskBitVec_fun`, `dualCodeGen_linearIndependent`).

### 2. Parameter `r` for the Smallest `[[8, 1, 3]]` Instance (Section III.A, line 314)

- **Source location**: `arXiv:2503.05249v5`, Section III.A (`arxiv.tex`, line 314).
- **Note**: Line 314 states that the smallest `[[8, 1, 3]]` code corresponds to $r = 3$. With $N = 2^{r+1}$ physical qubits and $K = 2^r - (r + 1)$ logical qubits from Section III, the `[[8, 1, 3]]` instance requires $r = 2$ (as written in the outer/concatenated state definitions on lines 348–357 and Eq. (10)), whereas $r = 3$ yields a `[[16, 4, 3]]` code.
- **Lean witness (`Papers/arxiv_2503_05249/FidelityThreshold.lean`)**:
  - `erratum2_dualCode_two_vs_three`: proves `∀ r : ℕ, 2 ^ (r + 1) = 8 ↔ r = 2`, proves `Module.finrank ℂ (dualCode 2 _).codespace = 2` (`K = 1`) with `dualCodeRate 2 = 1 / 8`, and proves `dualCode 3 _` has `2 ^ (3 + 1) = 16`, `finrank = 16` (`K = 4`), `codeDistance = 3`, and `dualCodeRate 3 = 1 / 4`.
- **Formalized statement**: Set $r = 2$ for the `[[8, 1, 3]]` code (`code813 := dualCode 2`, matching Eqs. (8)–(10) and Table II).

### 3. Quadratic Coefficient and Threshold Estimate in Eqs. (11)–(13) (Section III.A, lines 382–399)

- **Source location**: `arXiv:2503.05249v5`, Section III.A, Eqs. (11)–(13) (`arxiv.tex`, lines 382–395).
- **Note**: Eqs. (11)–(13) write the weight-$\le 2$ binomial tail sum as
  $$\mathcal{F}(p) = (1 - p)^8 + \binom{8}{1} p (1 - p)^7 + \binom{8}{2} p^2 (1 - p)^6 + O(p^3) = 1 - 48 p^2 + O(p^3)$$
  and deduce from $\sum_{i=0}^{2} \binom{n}{i} p^i (1 - p)^{n-i} + O(p^3) \ge 1 - p$ that $p_{\text{th}} \le \frac{1}{n(n-2)}$ ($1/48$ at $n = 8$). In fact, including the $\binom{n}{2} p^2 (1 - p)^{n-2}$ term cancels the $p^2$ term completely:
  $$\sum_{i=0}^{2} \binom{n}{i} p^i (1 - p)^{n-i} = 1 - \binom{n}{3} p^3 + O(p^4),$$
  whose $p^2$-coefficient is $0$ rather than $-n(n - 2)$ (for $n = 8$, the exact polynomial is $1 - 56 p^3 + 210 p^4 - 336 p^5 + 280 p^6 - 120 p^7 + 21 p^8$). Moreover, because `code813` has distance $3$, its lookup recovery (`recoverOp813`) corrects all errors of weight $\le 1$ rather than arbitrary weight-$2$ errors.
- **Lean counterexamples (`Papers/arxiv_2503_05249/FidelityThreshold.lean`)**:
  - `fidelityTwo_eight_eq`: proves the exact polynomial identity for `fidelityTwo 8 p`.
  - `fidelityTwoPoly_coeff_le_two`: proves `(fidelityTwoPoly n).coeff 2 = 0` for all `n ≥ 3`.
  - `erratum3_fidelityTwo_counterexample`: proves `(fidelityTwoPoly n).coeff 2 ≠ -(n * (n - 2))` for all `n ≥ 3`, and at `n = 8, p = 1 / 20` proves `fidelityTwo 8 (1 / 20) ≥ 1 - 1 / 20` while `¬(1 / 20 ≤ 1 / 48)`.
- **Amended formulation (`Papers/arxiv_2503_05249/FidelityThreshold.lean`)**: Using the exact weight-$\le 1$ success probability `fidelityOne n p = (1 - p)^n + n p (1 - p)^{n-1}`:
  - `fidelityOnePoly_coeff_le_two`: proves `(fidelityOnePoly n).coeff 2 = -(n * (n - 1) / 2)` (`-28` at `n = 8`).
  - `fidelityOne_ge_one_sub_binom`: proves non-asymptotically for all `n ≥ 1` and `p ∈ [0, 1]` that `1 - (n * (n - 1) / 2) * p^2 ≤ fidelityOne n p`.
  - `fidelityOne_ge_one_sub` and `fidelityOne_eight_threshold`: prove `1 - p ≤ fidelityOne n p` whenever `0 ≤ p ≤ 2 / (n * (n - 1))` (`p ≤ 1 / 28` at `n = 8`, yielding improvement ratio `15 / 4 = 3.75` over the `n = 15` threshold `1 / 105` via `threshold_improvement_ratios`, vs. `65 / 16` from Eqs. (11)–(13)).

## Source & Attribution

- **Title**: *Quantum dual extended Hamming code immune to collective coherent errors*
- **Author(s)**: En-Jui Chang
- **Copyright**: Copyright © 2025 En-Jui Chang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.05249 (`arXiv:2503.05249v5`); DOI: https://doi.org/10.1103/qzd2-b2mx; Phys. Rev. A 112, 052410 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, lemmas, propositions, tables, and figures of `arXiv:2503.05249v5` completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero imported megatheorems or conditional hypotheses:

1. **Composite Error Model & Collective Coherent (CC) Immunity (Section II.A, Eqs. (1)–(3))**: Defines constant-excitation (CE) subspaces `ceSubspace n w` and CE density matrices `IsCEDensityMatrix` on `QuantumInformation.QubitSpace` and `CStarMatrix`, constructs the intrinsic Hamiltonian $\hat{H}_0$, the CC unitary/channel `ccChannel`, the $N$-qubit depolarizing channel `depolarizingChannel`, and the composite channel `compositeErrorChannel`, proves exact CC invariance on CE codewords, and proves `cc_comp_pauli_mem_span` / `ccChannel_depolarizingKraus_pureState_mem_span` showing post-CC weight-$\le 1$ Pauli error states remain inside $\mathrm{span}\{\psi, X_m \psi, Y_m \psi, Z_m \psi\}$.
2. **Outer Extended Hamming Code (Section II.B, Eqs. (4)–(6))**: Formalizes the $[[2^r, 2^r - (r+1), 2]]$ outer code `outerCode r hr` (`2 ≤ r`), links it via `finPowTwoEquivBitVec` and `outerXMaskBitVec` to the dual of `TauCeti.extendedBinaryHammingCode r`, proves its distance is `2` with weight-2 logical witness $X_{2^{r-1}-1}Z_{2^{r-1}}$, and exhibits the counterexample to the literal Eq. (4b) index bound alongside the repaired $j < 2^{i-1}$ mask.
3. **Quantum Dual Extended Hamming Family (Section III, Eqs. (7a)–(7c))**: Formalizes the inner `[[2, 1, 0]]` CDR code `cdrCode` and the concatenated `[[2^{r+1}, 2^r - (r+1), 3]]` family `dualCode r hr`, establishing stabilizer order $2^{r+1+2^r}$, codespace dimension $2^{2^r - (r+1)}$, half-filling CE containment, exact CC immunity, composite-error span containment, and exact Pauli distance `D = 3` (`dualCode_dist_eq_three`) for all $r \ge 2$.
4. **Smallest Code `[[8, 1, 3]]` (Section III.A, Eqs. (8)–(10), Fig. 1, Table II)**: Proves the `[[8, 1, 3]]` instance `code813 := dualCode 2`, exact generator identities (8a)–(8g), valid `IsLogicalPauliBasis` `(logX813, logZ813)` (9a)–(9b), stabilization, logical action, orthonormality, and normalization of the encoded states (Eq. (10)), exact correctness of the Figure 1 encoding circuit (`encodingCircuit813_eq_encodedLogicalState`), verification of all 24 Table II syndromes, `Z`-coset degeneracy `Z_q Z_{q+4} ∈ code813.phaseStabilizer`, single-error recovery (`code813_weight_le_one_recovery`), and pairwise syndrome orthogonality (`code813_syndrome_orthogonality`).
5. **Code Rates, Table I Comparisons & Thresholds (Section I Table I, Section III.A Eqs. (11)–(13))**: Proves the closed-form rate $\frac{1}{2} - \frac{r+1}{2^{r+1}} \in [\frac{1}{8}, \frac{1}{2})$, limit $\frac{1}{2}$, Table I comparisons against `[[15, 1, 4]]` and `w`-codes, the `r = 2` vs `r = 3` parameter check, exact polynomial counterexamples for Eqs. (11)–(13), and the repaired weight-$\le 1$ non-asymptotic lower bound $1 - \frac{n(n-1)}{2}p^2$ giving threshold $p \le \frac{2}{n(n-1)}$ ($\frac{1}{28}$ at $n = 8$).

Three statement discrepancies in `arXiv:2503.05249v5` (with compiling Lean counterexamples and amended formulations) are documented in `## Formalization Notes`.

## Module Map

| Source Section | Module | Summary |
|:--- |:--- |:--- |
| Sec. II (`Preliminary`) | `PauliAlgebra.lean` | Symplectic inner product, commutation/anticommutation, Pauli weight, ket action, unitarity |
| Sec. II (`Preliminary`) | `StabilizerBasic.lean` | `PauliStabilizerCode`, normalizer, codespace dimension formula, syndromes, distance, logical basis |
| Sec. II (`Preliminary`) | `StabilizerGenerators.lean` | `PauliStabilizerCode.ofGenerators` from commuting involutive independent generators |
| Sec. II.A, Eqs. (1)–(3) | `CompositeErrorModel.lean` | CE subspaces/density matrices, `ccChannel`, `depolarizingChannel`, CC immunity, span containment |
| Sec. II.B, Eqs. (4)–(6) | `ExtendedHammingOuter.lean` | Literal Eq. (4b) counterexample, repaired outer masks, `TauCeti` isomorphism, `[[2^r, 2^r-(r+1), 2]]` |
| Sec. III, Eqs. (7a)–(7c) | `DualExtendedHamming.lean` | Inner CDR code, `dualCode r hr`, stabilizer order, dimension, CE containment, CC immunity |
| Sec. III, lines 307–312 | `DualExtendedHammingDistance.lean` | Lower bound `3 ≤ wt E`, logical witness `dualWitnessErr`, `dualCode_dist_eq_three` |
| Sec. III.A, Eqs. (8)–(10) | `SmallestCode813.lean` | `code813`, Eqs. (8a)–(8g) generators, logical basis (9a)–(9b), state definitions (Eq. (10)) |
| Sec. III.A, Eqs. (8)–(10) | `SmallestCode813States.lean` | Stabilization, logical Pauli action, orthonormality, and normalization of encoded states |
| Sec. III.A, Fig. 1 | `SmallestCode813Circuit.lean` | Gate operators and exact circuit correctness `encodingCircuit813_eq_encodedLogicalState` |
| Sec. III.A, Table II | `SmallestCode813Syndrome.lean` | Table II 24 syndromes, `Z`-coset degeneracy, recovery `code813_weight_le_one_recovery`, orthogonality |
| Table I; Sec. III.A, Eqs. (11)–(13) | `FidelityThreshold.lean` | Code rates, Table I comparisons, `r = 2` vs `r = 3`, Eqs. (11)–(13) counterexamples, sharp weight-`≤ 1` bounds |
