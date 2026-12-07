# `arXiv:2503.16230v1`: Modulated Phases in Ising Systems with Long-Range Antiferromagnetic and Short-Range Ferromagnetic Interactions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the mathematical statements in Andrea Braides and Fabrizio Caragiulo, *"Modulated phases in Ising systems with long-range antiferromagnetic and short-range ferromagnetic interactions"* (`arXiv:2503.16230v1`, compiled body lines `1–710` of `BraCar.tex`) that do not hold as stated under their written assumptions, together with formalized counterexamples and sharp amended formulations.

### 1. Missing factor of `2` in the decreasing-energy threshold of Lemma 2.1

- **Compiled Location**: `BraCar.tex`, Section 2.1, Lemma 2.1 (lines 250–257).
- **Stated Claim**: Defining $J_p \coloneqq \frac{1}{\Gamma(p)}\int_0^{+\infty}\frac{\alpha^{p-1}e^{-\alpha}}{(1-e^{-\alpha})^2}\,d\alpha$, Lemma 2.1 states that $e(h)$ attains its minimum on at most two consecutive integers $h^\star, h^\star + 1$ when $1 < p \le 2$ or $p > 2$ with $J < J_p$, and that *"If $p > 2$ and $J > J_p$ then $e$ is always decreasing."*
- **Issue**: Under the paper's periodic Hamiltonian normalization in equation `(1)` (which counts ordered pairs $(i,j)$ without a factor of $1/2$, so every nearest-neighbor bond contributes $-2J$ to $E_{2h}(h,h) - E_{\infty}$), we have
  $$e(h) = e_\infty + \frac{2}{h}\left(J - \frac{2}{\Gamma(p)}\int_0^{+\infty}\frac{\alpha^{p-1}e^{-\alpha}}{(1-e^{-\alpha})^2}\tanh\!\left(\frac{\alpha h}{2}\right)d\alpha\right).$$
  The asymptotic sign of $e(h) - e_\infty$ and monotonicity of $e(h)$ therefore change at $J = 2 J_p$, not at $J = J_p$. When $p > 2$ and $J_p < J < 2 J_p$, we still have $e(h) < e_\infty$ for large $h$, so $e$ is not decreasing.
- **Formalized Counterexample**: [`lemma_eh_counterexample`](Papers/arxiv_2503_16230/OptimalPeriod.lean) proves at $(p, J) = (3, 2)$ that $2 < 3$, $0 < 2$, `criticalFerroCoupling 3` ($= \pi^2/6 < 2$), and yet there exists $h > 1$ with `periodicEnergyPerSite 3 2 1 < periodicEnergyPerSite 3 2 h`, contradicting decreasing monotonicity.
- **Formalization**:
  - [`periodicEnergyPerSite_minimizers`](Papers/arxiv_2503_16230/OptimalPeriod.lean) proves the unimodal minimizer property on the sharp regime $1 < p \le 2$ or ($p > 2$ and $J < 2 J_p$), with [`periodicEnergyPerSite_minimizers_of_lt_critical`](Papers/arxiv_2503_16230/OptimalPeriod.lean) recovering the stated $J < J_p$ hypothesis as a corollary when $0 < J$.
  - [`periodicEnergyPerSite_strictAntiOn_of_ge`](Papers/arxiv_2503_16230/OptimalPeriod.lean) proves strict decreasing monotonicity on $\{h \in \mathbb{N} \mid h > 0\}$ under the sharp threshold $p > 2$ and $2 J_p \le J$.

### 2. Vanishing ground-state remainder requires $2 h^\star \mid N$, not $h^\star \mid N$

- **Compiled Location**: `BraCar.tex`, Section 1, text immediately following equation `(2)` (lines 186–189).
- **Stated Claim**: Following $\min E_N = N e(h^\star) + O(1)$, the text asserts *"the remainder being $0$ when $N$ is a multiple of $h^\star$."*
- **Issue**: Any periodic ground state alternating $+1$ and $-1$ blocks of equal length $h^\star$ on $\mathbb{Z}/N\mathbb{Z}$ must contain an even number of blocks (equal numbers of $+1$ and $-1$ runs), forcing $2 h^\star \mid N$. When $N$ is an odd multiple of $h^\star$, every spin configuration on $\mathbb{Z}/N\mathbb{Z}$ has a strictly positive uniform energy gap above $N e(h^\star)$ by Lemma 3.1.
- **Formalized Counterexample**: [`intro_odd_multiple_counterexample`](Papers/arxiv_2503_16230/GroundStates.lean) proves at $(p, J, h^\star, N) = (2, 2, 2, 2)$ that `(2 : ℕ) ∣ 2` holds while `0 < minRenormalizedEnergy 2 2 2 2`.
- **Formalization**:
  - [`groundState_unique_and_gap`](Papers/arxiv_2503_16230/GroundStates.lean) establishes exact vanishing `groundStateEnergy N p J = N * e(h*)` and periodic ground-state uniqueness for $N = 2 k h^\star$ ($k > 0$).
  - [`renormalizedEnergy_ge_of_not_dvd`](Papers/arxiv_2503_16230/GroundStates.lean) establishes the uniform lower bound `Δ / (2 * h*) ≤ renormalizedEnergy N p J h* σ` whenever `¬ (2 * h* ∣ N)`.

### 3. Twisted vs. literal `1`-periodicity in limit phase profiles for $j \not\equiv 0 \pmod{2h^\star}$

- **Compiled Location**: `BraCar.tex`, Section 1 (lines 197–200) and Section 3 (lines 349–353 and Theorem 3.8, lines 639–654, including equation `(36)`).
- **Stated Claim**: Limit phase profiles $r \colon \mathbb{T} = \mathbb{R}/\mathbb{Z} \to \mathbb{Z}/2h^\star\mathbb{Z}$ are defined as literally $1$-periodic piecewise-constant functions on $\mathbb{R}/\mathbb{Z}$, and Theorem 3.8 sets $F^j_\infty(r) = \sum_{x \in J(r)} \phi(\Delta r(x))$ when $\sum_{x \in J(r)} \Delta r(x) \equiv j \pmod{2h^\star}$ and $+\infty$ otherwise.
- **Issue**: For any literally $1$-periodic piecewise-constant function $r \colon \mathbb{R}/\mathbb{Z} \to \mathbb{Z}/2h^\star\mathbb{Z}$, the jumps around $\mathbb{R}/\mathbb{Z}$ telescope to $\sum_{x \in J(r)} \Delta r(x) = 0 \in \mathbb{Z}/2h^\star\mathbb{Z}$. Consequently, whenever $j \not\equiv 0 \pmod{2h^\star}$, no literal $1$-periodic piecewise-constant profile satisfies equation `(36)`, making $F^j_\infty \equiv +\infty$.
- **Formalized Counterexample**: [`periodic_jump_sum_eq_zero`](Papers/arxiv_2503_16230/PhaseConvergence.lean) and [`erratum3_no_periodic_profile_with_nonzero_jump_sum`](Papers/arxiv_2503_16230/PhaseConvergence.lean) prove that every literal `1`-periodic profile `r : TwistedStepProfile m 0` has total jump sum `0`, so for any `j ≠ 0` no such profile can satisfy `∑ x ∈ r.jumpPoints, r.jumpSize x = j`.
- **Formalization**: Following the paper's underlying $\Lambda_N = \mathbb{Z}/N\mathbb{Z}$ scaling identification $r^N(x) = \widehat r(N x)$ with $\sigma_{i + N} = \sigma_i$ and $N \equiv j \pmod{2h^\star}$, discrete phase profiles satisfy **twisted `1`-periodicity** $r(x + 1) = r(x) + j \in \mathbb{Z}/2h^\star\mathbb{Z}$. On `TwistedStepProfile (2 * h*) j`, [`twisted_jump_sum_eq`](Papers/arxiv_2503_16230/PhaseConvergence.lean) guarantees $\sum_{x \in J(r)} \Delta r(x) = j$, making the $\Gamma$-limit functional [`limitFunctional`](Papers/arxiv_2503_16230/GammaLiminf.lean) finite everywhere on `TwistedStepProfile (2 * h*) j` and restoring Theorem 3.8 in full ([`renormalizedProfileEnergy_tendstoGamma`](Papers/arxiv_2503_16230/GammaLimit.lean), [`tendsto_iInf_renormalizedProfileEnergy`](Papers/arxiv_2503_16230/GammaLimit.lean), [`gammaLimit_witness_p2_J2`](Papers/arxiv_2503_16230/GammaLimit.lean)).

## Source & Attribution

- **Title**: *Modulated phases in Ising systems with long-range antiferromagnetic and short-range ferromagnetic interactions*
- **Author(s)**: Andrea Braides, Fabrizio Caragiulo
- **Copyright**: Copyright © 2025 Andrea Braides, Fabrizio Caragiulo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.16230 (`arXiv:2503.16230v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Compiled Source**: `BraCar.tex` (`arXiv:2503.16230v1`, compiled body lines `1–710`, up to `\end{document}`; zero figures).
- **Namespace**: All declarations live inside `Papers.arxiv_2503_16230`, re-exported by [`Papers/arxiv_2503_16230.lean`](Papers/arxiv_2503_16230/).
- **Source Corrections**: Three formalization notes identified in `arXiv:2503.16230v1` (with explicit Lean counterexamples and sharp amended theorems) are documented in `## Formalization Notes`.

## Module Architecture (`Papers/arxiv_2503_16230/`)

| Module | Main Contents & Compiled Correspondence |
|:--- |:--- |
| [`Hamiltonian.lean`](Papers/arxiv_2503_16230/Hamiltonian.lean) | Periodic Hamiltonian `E_N = E_N^{fer} + E_N^{AF}`, spin-flip/translation/cast invariance, full-line equivalence, and periodic multiplicativity `E_{MN}(σ) = M E_N(σ)` (Eq. `(1)`, `(5)`). |
| [`BlockArrays.lean`](Papers/arxiv_2503_16230/BlockArrays.lean) | Equal-spin block arrays `stateOfBlocks`, closed-form `energyFer`, and minimal block-array decomposition `exists_minimalBlocks_of_state` (Sec. 2.1, even length when `M > 1`). |
| [`PeriodicBlocks.lean`](Papers/arxiv_2503_16230/PeriodicBlocks.lean) | `h`-periodic energy per site `e(h)` (`periodicEnergyPerSite`), block-replicated constancy, reflection and cyclic-rotation identities (Eq. `(6)`–`(7)`). |
| [`LaplaceKernel.lean`](Papers/arxiv_2503_16230/LaplaceKernel.lean) | Laplace integral representations of `x ^ (-p)`, arithmetic-progression `p`-series, and exact `tanh` kernel formula for `e(h)` (Eq. `(6)`–`(8)`). |
| [`OptimalPeriod.lean`](Papers/arxiv_2503_16230/OptimalPeriod.lean) | Critical ferromagnetic coupling `J_p`, constant-state energy `e_∞`, strict convexity of `e(h)` in `1/h`, Lemma 2.1, uniform gap, sharp decreasing regime `2 * J_p ≤ J`, counterexample `lemma_eh_counterexample` at `(3, 2)`, and unique minimizer `unique_minimizer_p2_J2` at `(2, 2, 2)`. |
| [`ReflectionPositivity.lean`](Papers/arxiv_2503_16230/ReflectionPositivity.lean) | Finite-ring Laplace representation, asymmetric reflection positivity `two_mul_energy_ge_reflection`, and exact chessboard lower bound `energy_ge_sum_blocks_periodicEnergyPerSite`. |
| [`ModulatedLaplace.lean`](Papers/arxiv_2503_16230/ModulatedLaplace.lean) | Constructors `modulatedBlocks` and `singleDefectBlocks`, forward/backward exponential sums `laplaceF`/`laplaceB`, open-chain quadratic form `openQ`, and total Laplace kernel representation. |
| [`DefectBounds.lean`](Papers/arxiv_2503_16230/DefectBounds.lean) | Periodic Laplace bounds `maxLaplace_modulatedPrefix_le`, two- and three-segment decoupling estimates, and `O(L^(-p))` Laplace integral decay. |
| [`Decoupling.lean`](Papers/arxiv_2503_16230/Decoupling.lean) | Lemma 3.3 defect decoupling `energy_decoupling_estimate` and Remark 3.4 iterative decoupling `iterated_decoupling_renormalized`. |
| [`DefectLocalization.lean`](Papers/arxiv_2503_16230/DefectLocalization.lean) | Lemma 3.5 `O(M^(-p))` last-block and single-defect localization `singleDefect_localization_renormalized_sharp`. |
| [`BlockDecomposition.lean`](Papers/arxiv_2503_16230/BlockDecomposition.lean) | Cyclic `modulatedBlocks` decomposition with `≤ K₀ + 1` defects and segment-offset coordinate arithmetic (`segmentOffset`). |
| [`GroundStates.lean`](Papers/arxiv_2503_16230/GroundStates.lean) | Ground-state energy `E_N*`, renormalized functional `F_N`, Theorem 2.2 (parts `(a)`–`(d)`), Eq. `(11)`, Lemma 3.1, witness `groundState_witness_p2_J2`, and line 189 odd-multiple counterexample `intro_odd_multiple_counterexample`. |
| [`Localization.lean`](Papers/arxiv_2503_16230/Localization.lean) | Anti-phase energy density `φ(j)` (Def. 3.6), Remark 3.7 (items `(i)`–`(iii)`), single-defect recovery approximation, and liminf lower bound. |
| [`PhaseConvergence.lean`](Papers/arxiv_2503_16230/PhaseConvergence.lean) | Left-continuous twisted `1`-periodic step profiles `TwistedStepProfile m j`, jump calculus, `twisted_jump_sum_eq`, `L^1`/`L^q` (`1 ≤ q`) metric equivalence, and Note #3 `erratum3_no_periodic_profile_with_nonzero_jump_sum`. |
| [`PhaseExtraction.lean`](Papers/arxiv_2503_16230/PhaseExtraction.lean) | Canonical spin phase profile `phaseProfile`, segment evaluation, Definition 3.2 convergence `ConvergesToPhaseProfile`, and bridge `tendsto_of_convergesToPhaseProfile` to `L^1`/`L^q` convergence. |
| [`DefectMerging.lean`](Papers/arxiv_2503_16230/DefectMerging.lean) | Longest-run cyclic rotation, diverging/bounded run dichotomy, and bounded-run merging `exists_subseq_merged_modulated_blocks`. |
| [`SubseqExtraction.lean`](Papers/arxiv_2503_16230/SubseqExtraction.lean) | Definition 3.2 Bolzano–Weierstrass compactness (`exists_subseq_convergesToPhaseProfile`) and Theorem 3.8 coalescing-defect extraction (`exists_subseq_modulatedBlocks_of_tendsto`). |
| [`GammaLiminf.lean`](Papers/arxiv_2503_16230/GammaLiminf.lean) | Continuum functional `F^j_∞` (`limitFunctional`), lifted discrete functional `renormalizedProfileEnergy`, and Theorem 3.8 `Γ`-liminf inequalities (`gamma_liminf_spinSeq`, `gamma_liminf_of_tendsto_Lp`, `renormalizedProfileEnergy_le_liminf`). |
| [`GammaRecovery.lean`](Papers/arxiv_2503_16230/GammaRecovery.lean) | Theorem 3.8 recovery sequence construction `gamma_recovery_spinSeq` and `renormalizedProfileEnergy_exists_recovery`. |
| [`GammaLimit.lean`](Papers/arxiv_2503_16230/GammaLimit.lean) | Theorem 3.8 `TauCeti.TendstoGamma` (`renormalizedProfileEnergy_tendstoGamma`), equicoercivity (`renormalizedProfileEnergy_equicoercive`), `⨅ F^j_∞ = φ(j)`, convergence of global minima (`tendsto_iInf_renormalizedProfileEnergy`), minimizer existence (`exists_isMinOn_limitFunctional`), and witness `gammaLimit_witness_p2_J2`. |

## Non-Vacuity & Joint Hypothesis Instantiation

The standing hypotheses across Lemma 2.1, Theorem 2.2, Lemma 3.1, Remark 3.7, and Theorem 3.8 (`1 < p`, `0 < J`, regime `p ≤ 2 ∨ (2 < p ∧ J < 2 * J_p)`, and unique optimal period `h*`) are jointly instantiated on the non-degenerate parameter triple `(p, J, h*) = (2, 2, 2)`:
- [`unique_minimizer_p2_J2`](Papers/arxiv_2503_16230/OptimalPeriod.lean): proves `h* = 2` is the unique positive minimizer of `periodicEnergyPerSite 2 2`.
- [`groundState_witness_p2_J2`](Papers/arxiv_2503_16230/GroundStates.lean): instantiates Theorem 2.2(d) uniqueness and positive energy gap `Δ > 0` for `N = 4k`.
- [`gammaLimit_witness_p2_J2`](Papers/arxiv_2503_16230/GammaLimit.lean): instantiates Theorem 3.8 `TauCeti.TendstoGamma`, `TauCeti.Equicoercive`, convergence of minima to `φ(j)`, continuum minimizer existence, and strict positivity `0 < φ(j)` (`j ≠ 0`) for every twist class `j : ZMod 4`.
