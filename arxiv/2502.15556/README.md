# Fixed-Point Quantum Continuous Search Algorithm with Optimal Query Complexity (`arXiv:2502.15556`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes Shan Jin, Yuhan Huang, Shaojun Wu, Guanyu Zhou, Chang-Ling Zou, Luyan Sun,
and Xiaoting Wang, *"Fixed-point quantum continuous search algorithm with optimal query complexity"*
(`arXiv:2502.15556v1`, DOI `10.1007/s11433-024-2629-1`), in Lean 4 (`v4.36.0`) under namespace
`Papers.arxiv_2502_15556`.

## Source & Attribution

- **Title**: *Fixed-point quantum continuous search algorithm with optimal query complexity*
- **Author(s)**: Shan Jin, Yuhan Huang, Shaojun Wu, Guanyu Zhou, Chang-Ling Zou, Luyan Sun, Xiaoting Wang
- **Copyright**: Copyright © 2025 Shan Jin, Yuhan Huang, Shaojun Wu, Guanyu Zhou, Chang-Ling Zou, Luyan Sun, Xiaoting Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.15556 (`arXiv:2502.15556v1`); DOI: https://doi.org/10.1007/s11433-024-2629-1
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

All mathematical definitions, theorems, lemmas, circuit realizations, optimization/noise analyses,
and continuous/discrete spectral applications in the source paper (`main.tex`, `arXiv:2502.15556v1`)
are formalized. Empirical CPU benchmark iteration counts reported in Table 1 and Figs. 3–4 are
classical numerical simulations rather than mathematical theorems; the analytical query complexity
bound Eq. (4), the Rosenbrock domain/gradient setup, and the exact depolarizing-channel evolution
Eq. (11) governing those simulations are formalized unconditionally.

Upstream libraries reused directly:

- `Mathlib`: $L^2$ Hilbert spaces (`MeasureTheory.Lp`, `L2.inner_def`, `indicatorConstLp`),
  Chebyshev polynomials (`Polynomial.Chebyshev.T`, `T_real_cos`, `T_real_cosh`, `T_complex_cosh`,
  `abs_eval_T_real_le_one`), hyperbolic inverse (`Real.arcosh`), Lebesgue ball volume
  (`EuclideanSpace.volume_closedBall_fin_two`), and Fréchet/1D calculus (`HasFDerivAt`,
  `HasDerivAt`).
- `TauCeti`: Atomless standard Borel measure partitioning
  (`Measure.exists_subset_measure_eq_of_nullSingleton`) and unitary measure-preserving pullbacks
  (`MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv`).
- `CslibFrontier`: Quantum density matrices and pure states (`Cslib.Quantum.IsDensityMatrix`,
  `Cslib.Quantum.pureState`, `isDensityMatrix_pureState`, `IsDensityMatrix.conj_unitary`).

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2502_15556.lean` | Thin umbrella re-exporting all package modules |
| `Papers/arxiv_2502_15556/Defs.lean` | $L^2(X, \mu; \mathbb{C})$ search states, 2D invariant subspace $\mathcal{T}$, $R_\varphi(\alpha)$, $R_t(\beta)$, $O_Q(\alpha)$ (Eqs. (1)–(3)) |
| `Papers/arxiv_2502_15556/ChebyshevMatrix.lean` | Cyclotomic $2 \times 2$ matrix trace identity, unimodular Cayley–Hamilton Chebyshev trace formula, and closed-form alternating product entries |
| `Papers/arxiv_2502_15556/FixedPoint.lean` | Fixed-point search exact fidelity $1 - \delta T_{2q+1}(\sqrt{1-\lambda}/\eta)^2$, Eq. (4) query complexity, Chebyshev extremum sharpness, and standard Grover special case |
| `Papers/arxiv_2502_15556/PiThirdSearch.lean` | Appendix A $\pi/3$ fixed-point continuous search exact failure decay $(1-\lambda)^{3^m}$ and $\Theta(1/\lambda)$ query bounds |
| `Papers/arxiv_2502_15556/LowerBound.lean` | Section 3 & Appendix B Lemmas 1–3, atomless partitioning, Theorem 1 ($\lceil 1/\lambda \rceil$ and $\lfloor 1/\lambda \rfloor$ forms), and exact-overlap $0$-query counterexample |
| `Papers/arxiv_2502_15556/CircuitAndApplications.lean` | Section 2.2 CV circuit $\tilde R_t(\beta) = Z(-\beta)OZ(\beta)$ ($L^2$ wavepacket limit, Eq. (5)), internal oracle $O = U_H^\dagger U_C U_H$ (Eqs. (6)–(7)), Section 4 gradient oracle, Rosenbrock benchmark, depolarizing noise (Eq. (11)), and Section 5 spectral oracle & cubic-phase unitary group (Eqs. (12)–(16)) |
| `Papers/arxiv_2502_15556/Witnesses.lean` | Non-degenerate intended-domain joint non-vacuity witnesses for all headline results |

## Theorem Map

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2502_15556.*`) |
| --- | --- |
| Sec. 2.1, Eq. (1) (`main.tex:134-157`) | `uniformState`, `targetOverlap`, `targetState`, `nonTargetState`, `initialState_decomp`, `targetOverlap_uniformState` |
| Sec. 2.1, Eqs. (2)–(3) (`main.tex:182-198`) | `phaseInversionEquiv`, `groverIter`, `groverSeq`, `matrix_phaseInversion_initialState`, `matrix_phaseInversion_targetState`, `groverSeq_fromTwoDimCoords` |
| Sec. 2.1, YLC fixed-point fidelity (`main.tex:200`) | `ylcParamU`, `ylcEta`, `ylcAlpha`, `ylcBeta`, `trace_matProdRight_add_rootOfUnity`, `fixedPointSearch_matrix_failProb`, `fixedPointSearch_successProb` |
| Sec. 2.1, Eq. (4) query complexity (`main.tex:201-204`) | `fixedPointSearch_query_complexity`, `fixedPointSearch_csp_query_complexity`, `fixedPointSearch_sharp_at_extremum` |
| Sec. 2.1, Grover $\alpha_j = \beta_j = \pi$ (`main.tex:200`) | `standardGrover_successProb` |
| Sec. 2.2, Eq. (5) (`main.tex:220-230`) | `positionPhaseShift`, `momentumTranslation`, `weyl_commutation`, `cvOracle`, `tildeRt`, `coeFn_tildeRt`, `tildeRt_wavepacket_error`, `tildeRt_wavepacket_tendsto` |
| Sec. 2.2, Eqs. (6)–(7) (`main.tex:246-258`) | `featureShift3`, `criterionShift3`, `internalOracle`, `coeFn_internalOracle` |
| Sec. 3, Theorem 1 (`t1`, `main.tex:270-277`) | `QueryAlgorithm`, `theorem1_lowerBound_partition`, `theorem1_lowerBound_ceil`, `theorem1_lowerBound_exact_overlap`, `theorem1_ceil_counterexample_exact_overlap` |
| Sec. 4, optimization & Rosenbrock (`main.tex:329-360`) | `gradTarget`, `gradOracle`, `rosenbrock`, `rosenbrockDomain`, `volume_rosenbrockDomain`, `rosenbrock_eq_zero_iff`, `hasFDerivAt_rosenbrock`, `volume_rosenbrockTarget_pos` |
| Sec. 4, Eq. (11) depolarizing channel (`main.tex:364-370`) | `depolarizingChannel`, `isDensityMatrix_depolarizingChannel`, `depolarizingChannel_conj_unitary`, `noisySearchState_eq`, `noisySearch_successProb`, `noisySearch_successProb_tendsto_half` |
| Sec. 5, Eq. (12) cubic-phase circuit (`main.tex:390-394`) | `cubicPhase_conjugation_deriv`, `cubicPhaseUnitary`, `ppCouplingUnitary`, `cubicBGroup`, `cubicBGroup_zero`, `cubicBGroup_add`, `cubicBGroup_infinitesimal_generator` |
| Sec. 5, Eqs. (13)–(16) spectral search (`main.tex:396-417`) | `spectralTarget`, `spectralOracle`, `coeFn_spectralOracle`, `spectralSearch_query_complexity`, `spectralSearch_discrete` |
| Appendix A, $\pi/3$ search (`main.tex:437-469`) | `piThirdUnitary`, `piThirdQueryCount`, `piThirdSearch_successProb`, `piThirdSearch_tendsto_one`, `piThirdSearch_query_iff`, `piThirdSearch_query_suff`, `piThirdSearch_query_lower` |
| Appendix B, Lemmas 1–3 (`main.tex:481-578`) | `lemma1_sum_le_sqrt`, `lemma1_eq_iff`, `lemma2_avgQueryDist_le`, `lemma3_avgQueryDist_ge`, `lemma3_avgQueryDist_ge_of_targetOverlap`, `exists_pairwise_disjoint_subsets_measure_eq` |

## Formalization Notes

1. **Theorem 1 (`t1`, `main.tex:270-277`, `arXiv:2502.15556`) — $\lceil 1/\lambda \rceil$ vs. $\lfloor 1/\lambda \rfloor$**:
   - In Appendix B (`main.tex:517`), the proof partitions $A$ into $n = \lceil 1/\lambda \rceil$
     disjoint regions of equal measure $\mu(A)/n$, each having relative measure
     $1/\lceil 1/\lambda \rceil \le \lambda$. When the algorithm is required to succeed with
     probability $\ge p$ on every measurable subregion $Q \subseteq A$ of relative measure
     $1/\lceil 1/\lambda \rceil$, Theorem 1 holds verbatim with $n = \lceil 1/\lambda \rceil$
     (`Papers.arxiv_2502_15556.theorem1_lowerBound_ceil`).
   - If instead an algorithm is only required to succeed on measurable subregions $Q \subseteq A$
     of *exact* relative measure $\mu(Q)/\mu(A) = \lambda$, then the bound with
     $n = \lceil 1/\lambda \rceil$ does not hold for all $\lambda \in (0, 1]$ with $1/\lambda \notin \mathbb{N}$.
     Specifically, `Papers.arxiv_2502_15556.theorem1_ceil_counterexample_exact_overlap` exhibits
     a $0$-query algorithm on $A = [0, 1] \subset \mathbb{R}$ with $\lambda = p = 24/25$
     ($n = \lceil 25/24 \rceil = 2$) whose uniform state achieves exact overlap $24/25 = p$ on
     every measurable $Q \subseteq [0, 1]$ of relative measure $24/25$, while the right-hand side
     of Theorem 1 with $n = 2$ is strictly positive ($> 0 = q$). Under the exact-overlap
     hypothesis, the sharp universal lower bound holds with $n = \lfloor 1/\lambda \rfloor$
     (`Papers.arxiv_2502_15556.theorem1_lowerBound_exact_overlap`).
2. **Appendix B Lemma 2 hybrid ordering (`main.tex:527, 541-545`) and Lemma 3 intermediate step (`main.tex:562`)**:
   - In `main.tex:527`, the hybrid state $|\psi_Q^{j,q}\rangle$ applies the oracle $O_Q$ on the
     first $j$ queries rather than the last $q - j$ queries, which leaves the intermediate state
     $|\psi_{Q_i}^j\rangle$ dependent on $Q_i$ when applying Cauchy–Schwarz across $i = 1, \dots, n$
     in `main.tex:544`. Reversing the hybrid order so that the oracle is omitted on the first $j$
     queries makes the intermediate state $|\psi^j\rangle$ independent of $i$ and proves Lemma 2
     unconditionally (`Papers.arxiv_2502_15556.lemma2_avgQueryDist_le`).
   - In `main.tex:562`, the intermediate algebraic line has a typographical sign and missing
     $1/\sqrt{2}$ factor (immediately corrected in `main.tex:563`); Lemma 3 itself holds as stated
     (`Papers.arxiv_2502_15556.lemma3_avgQueryDist_ge`).
3. **Eq. (4) (`main.tex:200-202`, `arXiv:2502.15556`) — non-strict $\ge 1 - \delta$ vs. strict $> 1 - \delta$**:
   - Under $q \ge \frac{1}{2}\big(\frac{\ln(2/\sqrt{\delta})}{\sqrt{\lambda}} - 1\big)$, the exact
     identity $|\langle t | U^{(q)} | \varphi \rangle|^2 = 1 - \delta T_{2q+1}(\sqrt{1-\lambda}/\eta)^2$
     yields $|\langle t | U^{(q)} | \varphi \rangle|^2 \ge 1 - \delta$ universally
     (`Papers.arxiv_2502_15556.fixedPointSearch_query_complexity`). Exact equality $= 1 - \delta$
     occurs at the Chebyshev extrema $\lambda = 1 - (\eta \cos(k\pi/(2q+1)))^2$;
     `Papers.arxiv_2502_15556.fixedPointSearch_sharp_at_extremum` gives a concrete witness for
     $q = 1, \delta = 1/4, k = 1$ satisfying Eq. (4) where the success probability is exactly
     $1 - \delta$.
