# Dynamics of Matrix Product States in the Heisenberg Picture (`arXiv:2503.06546v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Abdessatar Souissi and Amenallah Andolsi, *Dynamics of Matrix Product
States in the Heisenberg Picture: Projectivity, Ergodicity, and Mixing* (`arXiv:2503.06546v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no
external megatheorems or unproven conjecture hypotheses.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
`arXiv:2503.06546v1` (*Dynamics of Matrix Product States in the Heisenberg Picture:
Projectivity, Ergodicity, and Mixing* by Abdessatar Souissi and Amenallah Andolsi). Each entry
refers to a compiled location in `main.tex` and is accompanied by a
compiling Lean counterexample on the genuine carriers of the paper.

1. **Partial-trace normalization contradiction (Eq. (3))** (`arXiv:2503.06546v1`,
   Section 2, `main.tex` lines 169–175):
   Eq. (3) defines $\mathrm{Tr}_{n]}(X_{[1,n]} \otimes X_{[n+1,n+k]}) =
   X_{[1,n]}\mathrm{Tr}(X_{[n+1,n+k]})$ and immediately states that "$\mathrm{Tr}$ denotes the
   normalized trace, defined as $\mathrm{Tr}(X) = \sum_i \langle i \mid X \mid i \rangle$", which
   is unnormalized and yields $\mathrm{Tr}_{n]}(\mathrm{id}) = |S|^k \mathrm{id} \ne \mathrm{id}$
   for $|S| \ge 2$ and $k \ge 1$ (`unnormalized_partialTrace_one_ne` in
   `Papers/arxiv_2503_06546/Defs.lean`). The normalized partial trace carries the prefactor
   $|S|^{-k}$ (`localPartialTrace_inclusion_mul_inclusion`).

2. **Separated-region observable transfer operator composition order** (`arXiv:2503.06546v1`,
   Section 3, `main.tex` line 270):
   For observables $X$ and $Y$ localized on consecutive intervals $[m, m+a)$ and $[m+a, m+a+b)$,
   the source displays $\hat{X} \circ \hat{Y} = \widehat{X \otimes Y}$. Because $\hat{X}(M) =
   \sum \langle I \mid X \mid J \rangle A_{i_n}^{[n]\dagger} \cdots A_{i_m}^{[m]\dagger} M
   A_{j_m}^{[m]} \cdots A_{j_n}^{[n]}$ places the left-interval matrices closest to $M$, the
   actual identity is $\widehat{X \otimes Y} = \hat{Y} \circ \hat{X}$ (`obsTransferOp_kron_eq_comp`
   in `Papers/arxiv_2503_06546/Defs.lean`), witnessed under the standing gauge condition
   Eq. (5) (`SatisfiesMPSGauge`) by `exists_separated_obsTransferOp_comp_ne`.

3. **Trailing-region index in Lemma 4.1** (`arXiv:2503.06546v1`, Section 4, Lemma 4.1,
   Eq. (10), `main.tex` lines 295 and 320):
   The right-hand side writes $A_{i_{n+1}}^{[n+1]} \cdots A_{i_{n+k}}^{[n+k]}$ using index sequence
   $i$ in place of $A_{j_{n+1}}^{[n+1]} \cdots A_{j_{n+k}}^{[n+k]}$ using index sequence $j$. The
   corrected identity is `conj_trace_mpsWord_mul_trace_mpsWord_eq_trace_kron` in
   `Papers/arxiv_2503_06546/ProjectiveMPS.lean`, with counterexample
   `exists_mpsWord_trace_kron_source_typo_ne` to the unamended formula.

4. **Non-degeneracy condition $\mathrm{Tr}(\Phi_1) \ne 0$ in Theorem 4.2** (`arXiv:2503.06546v1`,
   Section 4, Theorem 4.2, `main.tex` lines 339 and 405):
   Theorem 4.2 divides by $\mathrm{Tr}(\Phi_1)$ without assuming $\mathrm{Tr}(\Phi_1) \ne 0$
   (equivalently $\mathcal{N}(1) > 0$). Even when both the projective consistency condition
   Eq. (11) and the right-canonical gauge condition Eq. (5)
   hold, $\mathrm{Tr}(\Phi_1) = 0$ is possible, yielding $\mathcal{N}(n) = 0$ for all $n \ge 1$
   and no normalized state (`exists_projective_gauge_zero_norm_not_state` in
   `Papers/arxiv_2503_06546/ProjectiveMPS.lean`). Adding `superopTrace (siteCPMap A 0) ≠ 0`
   recovers all conclusions of Theorem 4.2 (`isProjectiveStateSeq_of_satisfiesMPSProjectiveCondition`,
   `isInfiniteVolumeMPS_of_satisfiesMPSProjectiveCondition`).

5. **Normalization factor in the GHZ tensor trace** (`arXiv:2503.06546v1`, Section 4.1,
   `main.tex` lines 450 and 455):
   For the diagonal projections $A_1 = |0\rangle\langle 0|$ and $A_2 = |1\rangle\langle 1|$ of
   Eq. (14), $\mathrm{Tr}(A_{i_1}^{[1]} \cdots A_{i_N}^{[N]} A_\ell^{[N+1]}) =
   \delta_{i_1,\dots,i_N,\ell}$ rather than $\frac{1}{\sqrt{2}}\delta_{i_1,\dots,i_N,\ell}$
   (and line 450 omits the $1/\mathrm{Tr}(\Phi_1) = 1/2$ normalization factor, which is restored
   in Eq. (15)). Formalized in `trace_mpsWord_ghzTensors_eq` and
   `ghzLimitState_prefixProductObs`, with counterexample `exists_ghzTensors_trace_ne_inv_sqrt_two`
   in `Papers/arxiv_2503_06546/ProjectiveMPS.lean`.

6. **Non-existence of greatest Loewner lower bounds in $\kappa_\Phi$** (`arXiv:2503.06546v1`,
   Section 5, Eq. (17) and Theorem 5.4, `main.tex` lines 521–546):
   By Kadison's anti-lattice theorem for the Loewner order on $D \times D$ Hermitian matrices
   ($D \ge 2$), $\{\Phi(\xi\xi^\dagger) : \|\xi\| = 1\}$ need not admit a greatest Hermitian or
   positive semidefinite lower bound (`exists_quantumChannel_not_exists_markovDobrushinOperatorInf`
   in `Papers/arxiv_2503_06546/MarkovDobrushin.lean`). Defining the Markov–Dobrushin constant via
   the canonical scalar supremum `markovDobrushinTrace` over all positive semidefinite lower
   bounds preserves Theorem 5.4 for arbitrary channels and agrees with
   $\mathrm{Re}\,\mathrm{Tr}(\kappa_\Phi)$ whenever an operator infimum exists
   (`IsMarkovDobrushinOperatorInf.re_trace_eq_markovDobrushinTrace`).

7. **Unit-trace boundary $\mathrm{Tr}(\kappa_\Phi) = 1$ in Theorem 5.4** (`arXiv:2503.06546v1`,
   Section 5, Theorem 5.4, Eq. (20), `main.tex` lines 538–545):
   When $\mathrm{Tr}(\kappa_\Phi) = 1$ (e.g. a replacement channel $\Phi(M) = \mathrm{Tr}(M)\rho_*$
   with $\rho_* > 0$), $\theta_\Phi = -\ln(1 - \mathrm{Tr}(\kappa_\Phi))$ is singular rather than
   strictly positive (`exists_quantumChannel_markovDobrushinTrace_eq_one` in
   `Papers/arxiv_2503_06546/MarkovDobrushin.lean`). The geometric contraction
   $\|\Phi^n(\rho) - \rho_*\|_{\mathrm{TV}} \le 2(1 - \mathrm{Tr}(\kappa_\Phi))^n$ holds for all
   $0 < \mathrm{Tr}(\kappa_\Phi) \le 1$, and strict positivity $\theta_\Phi > 0$ holds under
   $0 < \mathrm{Tr}(\kappa_\Phi) < 1$
   (`existsUnique_fixedPoint_and_exp_rate_of_markovDobrushinTrace_pos_lt_one`).

8. **Kraus adjoint order and Hilbert-space dimension in Eq. (21)**
   (`arXiv:2503.06546v1`, Section 5, `main.tex` lines 553–557 vs. Eq. (22), lines
   562–565):
   Lines 553–557 identify the translation-invariant maps $\Phi_n(M) = \sum_i A_i^\dagger M A_i$ on
   $\mathbb{M}_D(\mathbb{C})$ with $\Phi(M) = \sum_{i \in I} A_i M A_i^\dagger$ (with
   $K_i^{[k]} = A_i^{[k]*}$) on $\mathbb{M}_d(\mathbb{C}) = \mathcal{B}(\mathcal{H})$. Beyond
   swapping the physical dimension $d$ and bond dimension $D$, placing $A_i$ on the left rather
   than $A_i^\dagger$ disagrees with Eq. (22) for non-normal tensors and fails trace
   preservation under the gauge Eq. (5)
   (`exists_satisfiesMPSGauge_tiSiteCPMap_ne_krausChannel` in
   `Papers/arxiv_2503_06546/ErgodicMPS.lean`).

9. **Omitted mixing assumption in Lemma 5.5** (`arXiv:2503.06546v1`, Section 5, Lemma 5.5,
   `main.tex` lines 580–587):
   Convergence of $\Phi^n(M)$ to $\mathrm{Tr}(M)\rho_*$ fails for general quantum channels (e.g.
   the identity channel, `not_forall_quantumChannel_exists_tendsto_stationaryChannel`) and for
   ergodic non-mixing channels (e.g. the periodic qubit bit-flip channel,
   `exists_isErgodicChannel_not_isMixingChannel` in `Papers/arxiv_2503_06546/MarkovDobrushin.lean`).
   Requiring `IsMixingChannel Φ` matches its use in the proof of Theorem 5.6 (`main.tex` line 604)
   and yields `existsUnique_stationary_and_tendsto_pow_of_isMixingChannel`.

10. **Depolarizing operator infimum for $p > 3/4$ and mixing claim at $p = 0$**
    (`arXiv:2503.06546v1`, Section 6, proof of Theorem 6.1, `main.tex` lines 703 and 708):
    Line 703 asserts $\kappa_\Phi = \frac{2p}{3} I$ for all $p \in [0, 1]$, which fails to be a lower
    bound for $p \in (3/4, 1]$ (`exists_not_isMarkovDobrushinLowerBound_twoThirds_smul_one` in
    `Papers/arxiv_2503_06546/DepolarizingMPS.lean`); the actual operator infimum is
    $\min(\frac{2p}{3}, 1 - \frac{2p}{3}) I$ (`isMarkovDobrushinOperatorInf_depolarizingChannel`).
    Line 708 asserts that $\Phi$ is mixing for all $p \ne 3/4$, which fails at $p = 0$ where
    $\Phi = \mathrm{id}$ is neither ergodic nor mixing
    (`not_isErgodicChannel_depolarizingChannel_zero`); the weak-* limit formula of Eq. (26)
    nevertheless holds for all $p \in [0, 1]$ (`isInfiniteVolumeMPS_depolarizingLimitState`).

11. **Boundary cases of non-projectivity** (`arXiv:2503.06546v1`, Section 6.1, `main.tex` line
    753):
    Line 753 asserts $\varphi(|0\rangle\langle 0|) \ne \varphi_1(|0\rangle\langle 0|)$. Equality
    actually holds at $p \in \{0, 3/4, 1\}$, and $\{\varphi_n\}$ is projective iff
    $p \in \{0, 3/4\}$ (`isProjectiveStateSeq_depolarizingTensors_iff` in
    `Papers/arxiv_2503_06546/DepolarizingMPS.lean`), with non-projectivity at $p = 1$ witnessed
    at $n = 2$ on $|1,1\rangle\langle 1,1|$ (`not_projective_depolarizingTensors_one_two`).

## Source & Attribution

- **Title**: *Dynamics of Matrix Product States in the Heisenberg Picture: Projectivity, Ergodicity, and Mixing*
- **Author(s)**: Abdessatar Souissi, Amenallah Andolsi
- **Copyright**: Copyright © 2025 Abdessatar Souissi, Amenallah Andolsi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.06546 (`arXiv:2503.06546v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

All compiled definitions, intermediate lemmas, theorems, examples, and boundary analyses from
Sections 2–6 of `arXiv:2503.06546v1` are formalized inside `namespace Papers.arxiv_2503_06546`
on top of the canonical quasi-local spin $C^*$-algebra `CStarAlgebra.QuasiLocalSpin`
(`PaperLib/Analysis/CStarAlgebra/QuasiLocalSpin.lean`), finite-dimensional quantum channels
(`PaperLib/InformationTheory/QuantumEntropy/QuantumChannels.lean`), Hermitian Jordan
decompositions (`PaperLib/Analysis/Matrix/PosSemidefProjection.lean`), matrix trace norm
(`PaperLib/LinearAlgebra/TraceNorm/DaySo.lean`), and Pauli matrices
(`TauCeti/LinearAlgebra/Matrix/Pauli.lean`).

- `Papers/arxiv_2503_06546.lean`: top-level module importing all five paper modules.
- `Papers/arxiv_2503_06546/Defs.lean`: Section 2 and Section 3 foundations—spin-chain algebra
  $\mathcal{B}_{\mathbb{N}}$ (`spinChainAlgebra`), local prefix algebras
  (`prefixLocalAlgebra`), left shift $\alpha$ (`leftShiftMap`), superoperator trace
  (`superopTrace`), normalized partial trace $\mathrm{Tr}_{n]}$ (`localPartialTrace`,
  `localPartialTrace_inclusion_mul_inclusion`), projective state sequences (`IsProjectiveStateSeq`),
  Markov operator dual to a quantum channel (`markovOperator`, `markovOperator_krausChannel`),
  MPS state vectors (`mpsStateVec`), right-canonical gauge (`SatisfiesMPSGauge`), normalization
  constants $\mathcal{N}(n)$ (`mpsNormConst`), Heisenberg local states $\varphi_n$
  (`mpsHeisenbergState`), infinite-volume MPS limits (`IsInfiniteVolumeMPS`), site CP maps
  $\Phi_n$ (`siteCPMap`, `siteCPMap_eq_markovOperator`), and observable transfer operators $\hat{X}$
  (`obsTransferOp`), together with
  $\mathcal{N}(n) = \mathrm{Tr}(\Phi_{n-1} \circ \cdots \circ \Phi_0)$ and the local
  expectation trace formula.
- `Papers/arxiv_2503_06546/ProjectiveMPS.lean`: Section 4—Lemma 4.1 trace-Kronecker splitting
  identity (`conj_trace_mpsWord_mul_trace_mpsWord_eq_trace_kron`), Theorem 4.2 projective
  consistency criterion (`SatisfiesMPSProjectiveCondition`), existence and uniqueness of the
  infinite-volume MPS state (`isProjectiveStateSeq_of_satisfiesMPSProjectiveCondition`,
  `isInfiniteVolumeMPS_of_satisfiesMPSProjectiveCondition`,
  `eq_projectiveState_of_isInfiniteVolumeMPS`), and Subsection 4.1 GHZ state construction and
  product correlation formula (`ghzTensors`, `ghzLimitState`, `ghzLimitState_prefixProductObs`).
- `Papers/arxiv_2503_06546/MarkovDobrushin.lean`: Section 5 quantum-channel theory—ergodic and
  mixing channels (`IsErgodicChannel`, `IsMixingChannel`), Cartesian decomposition and quantum
  total variation norm (`matrixTVNorm`, `isRealNorm_matrixTVNorm`), Markov–Dobrushin Loewner
  lower bounds (`IsMarkovDobrushinLowerBound`, `IsMarkovDobrushinOperatorInf`,
  `markovDobrushinTrace`), Theorem 5.4 contraction and exponential convergence bounds
  (`matrixTVNorm_apply_sub_le_markovDobrushin`,
  `existsUnique_fixedPoint_and_exp_rate_of_markovDobrushinTrace_pos_lt_one`), and Lemma 5.5
  stationary replacement limit (`existsUnique_stationary_and_tendsto_pow_of_isMixingChannel`).
- `Papers/arxiv_2503_06546/ErgodicMPS.lean`: Section 5 MPS convergence—ergodic and mixing
  translation-invariant MPS (`IsErgodicMPS`, `IsMixingMPS`), Markov-operator duality and
  equivalence between channel trace-preservation and right-canonical gauge
  (`tiSiteCPMap_eq_markovOperator`, `isQuantumChannel_tiSiteCPMap_iff_satisfiesMPSGauge`),
  limiting projective state construction (`tiMPSLimitState`), and Theorem 5.6 normalization limit,
  weak-* convergence, uniqueness, and Hilbert-basis representation
  (`existsUnique_infiniteVolumeMPS_of_markovDobrushinTrace_pos`).
- `Papers/arxiv_2503_06546/DepolarizingMPS.lean`: Section 6 depolarizing MPS—Kraus tensors
  (`depolarizingTensors`) and qubit depolarizing channel (`depolarizingChannel`), exact
  Markov–Dobrushin operator infimum (`isMarkovDobrushinOperatorInf_depolarizingChannel`),
  Theorem 6.1 weak-* convergence and the explicit formula of Eq. (26) for all $p \in [0, 1]$
  (`isInfiniteVolumeMPS_depolarizingLimitState`, `tendsto_weakStar_depolarizingMPS`), and
  Subsection 6.1 non-projectivity computations plus the exact projectivity equivalence
  `isProjectiveStateSeq_depolarizingTensors_iff` ($p = 0 \lor p = 3/4$).

See `## Formalization Notes` for statement discrepancies found during formalization and
their compiling counterexamples.
