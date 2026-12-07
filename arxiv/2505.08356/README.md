# Lorentzian-Constrained Holographic Beamforming Optimization in Multi-user Networks with Dynamic Metasurface Antennas

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, semidefinite programming (SDP) relaxations,
rank-1 optimality theorems, dominant eigenpair approximation, Lorentzian-constrained holography
(LCH) mappings, and alternating optimization algorithms from Askin Altinoklu and Leila Musavian,
*"Lorentzian-Constrained Holographic Beamforming Optimization in Multi-user Networks with Dynamic
Metasurface Antennas"*, `arXiv:2505.08356v2`.

## Formalization Notes

The notes below record typographical and algorithmic discrepancies observed in the compiled LaTeX
source of Askin Altinoklu and Leila Musavian, *Lorentzian-Constrained Holographic Beamforming
Optimization in Multi-user Networks with Dynamic Metasurface Antennas*, `arXiv:2505.08356v2`
(`main.tex`), together with Lean 4 counterexamples and verified
repaired formalizations in `namespace Papers.arxiv_2505_08356`.

---

### 1. Section III-B, Equation (14) (`main.tex:298–304`): Omitted LHS $y_{k,m}$

#### Source Location and Statement (`arXiv:2505.08356v2`)

In Section III-B (*Optimizing the DMA Weights*), `main.tex:298–304` writes:

> *"Given the fact that $\mathbf{a}^T \mathbf{Q} \mathbf{b} = (\mathbf{b}^T \otimes \mathbf{a}^T)\mathrm{vec}(\mathbf{Q})$, $y_{k,m}$ given in (6) can be defined and reformulated as*
> $$= \mathbf{c}_{k,m}^H \mathbf{q}, \qquad (14)$$
> *"*

#### Discrepancy Explanation and Formalization

The printed display omits the left-hand side $y_{k,m} = \boldsymbol{\gamma}_k^H \mathbf{H} \mathbf{Q} \mathbf{w}_m$ before `=`. In `Papers/arxiv_2505_08356/SdrOptimization.lean`, `Papers.arxiv_2505_08356.channelInner_apertureVec_eq_fullChannelVecC` and `Papers.arxiv_2505_08356.channelInner_dmaWeight_eq_reducedChannelVecC` formalize the complete chain
$$\boldsymbol{\gamma}_k^H \mathbf{H} \mathbf{Q} \mathbf{w}_m = \mathbf{c}_{k,m}^H \mathbf{q} = \tilde{\mathbf{c}}_{k,m}^H \tilde{\mathbf{q}}.$$

---

### 2. Section III-B, Algorithm 1 Step 11 (`main.tex:352`): Consecutive-Iterate Check $P_{\mathrm{Tx}}^{(t)} \le P_{\mathrm{Tx}}^{(t-1)}$

#### Source Location and Statement (`arXiv:2505.08356v2`)

In Algorithm 1 (Section III-B), after initializing $\mathbf{Q}^{(0)}$, solving Substage 1 for $\mathbf{w}^{(0)}$ and $P_{\mathrm{Tx}}^{(0)}$ (without initializing $P_{\mathrm{Tx}}^{(f)}$ before the loop), Step 11 (`main.tex:352`) writes:

```latex
\If {$P_{\text{Tx}}^{(t)} \leq P_{\text{Tx}}^{(t-1)}$}
    \State $\left\{\mathbf{w}^{(f)}\right\}_{m=1}^{M} \leftarrow \left\{\mathbf{w}^{(t)}\right\}_{m=1}^{M}$; $\mathbf{Q}^{(f)} \leftarrow \mathbf{Q}^{(t)}$;
    \State $P_{\text{Tx}}^{(f)} \leftarrow P_{\text{Tx}}^{(t)}$;
\EndIf
```

#### Discrepancy Explanation

Because Step 7 projects the ideal Substage 2 weights onto the non-convex Lorentzian circle before Substage 1 restores SINR feasibility in Step 9, the current-iterate transmit power $P_{\mathrm{Tx}}^{(t)}$ is not guaranteed to be monotonically nonincreasing in $t$. Comparing $P_{\mathrm{Tx}}^{(t)} \le P_{\mathrm{Tx}}^{(t-1)}$ rather than against the incumbent minimum $P_{\mathrm{Tx}}^{(f)}$ can overwrite a strictly better earlier incumbent $P_{\mathrm{Tx}}^{(t_1)}$ after an upward spike $P_{\mathrm{Tx}}^{(t_2)} > P_{\mathrm{Tx}}^{(t_1)}$ followed by a partial drop $P_{\mathrm{Tx}}^{(t_1)} < P_{\mathrm{Tx}}^{(t_3)} \le P_{\mathrm{Tx}}^{(t_2)}$. (In addition, if $P_{\mathrm{Tx}}^{(t)} > P_{\mathrm{Tx}}^{(t-1)}$ for every $t = 1, \dots, T$, the uninitialized output $(\mathbf{w}^{(f)}, \mathbf{Q}^{(f)}, P_{\mathrm{Tx}}^{(f)})$ would not be assigned unless initialized to the $t = 0$ solution.)

#### Compiling Lean 4 Counterexample and Repair

In `Papers/arxiv_2505_08356/AlternatingOptimization.lean` and
`Papers/arxiv_2505_08356/AlternatingOptimizationCounterexample.lean`:

- `Papers.arxiv_2505_08356.aoStepPaper` and `Papers.arxiv_2505_08356.aoRunPaper` (`AlternatingOptimization.lean`) formalize Algorithm 1 with the verbatim Step 11 comparison `pNext ≤ s.pCurr` (initializing $P_{\mathrm{Tx}}^{(f)} := P_{\mathrm{Tx}}^{(0)}$ at $t = 0$).
- `Papers.arxiv_2505_08356.isFeasibleDmaBeamformer_aoRunPaper` (`AlternatingOptimization.lean`) verifies that even under the verbatim rule, both current and output iterates remain jointly SINR- and Lorentzian-feasible at every step $t \in \mathbb{N}$ (Section III-B, Algorithm 1 Step 9).
- `Papers.arxiv_2505_08356.aoStepPaper_incumbent_counterexample` (`AlternatingOptimizationCounterexample.lean`) proves on a concrete $2 \times 2$, $1$-user DMA system ($\mathbf{H} = \mathbf{I}$, $\sigma = 1$, $\delta = 1$) and valid Lorentzian mapping operator `mapOp` that `aoRunPaper` produces transmit power sequence $6/7\ (t=0) \to 1/2\ (t=1) \to 6/7\ (t=2) \to 3/4\ (t=3)$, causing `(trajPaper 3).pBest = 3/4 > 1/2 = (trajPaper 1).pBest`.
- `Papers.arxiv_2505_08356.aoRun` (`AlternatingOptimization.lean`) repairs Step 11 to check `pNext ≤ s.pBest` ($P_{\mathrm{Tx}}^{(t)} \le P_{\mathrm{Tx}}^{(f)}$), and `Papers.arxiv_2505_08356.aoRun_pBest_antitone` (`AlternatingOptimization.lean`) proves global monotonic nonincreasing incumbent power across all iterations $t_1 \le t_2$ alongside joint feasibility (`isFeasibleDmaBeamformer_aoRun_best`).

---

### 3. Section IV-A, Equation (20) (`main.tex:422–430`): Numerator Typo $\sin(x_{\mathrm{c}})$ in the GMLCH Projection Line $l_n(x)$

#### Source Location and Statement (`arXiv:2505.08356v2`)

In Section IV-A (*Generalized Method for Lorentzian-Constrained Holography*), Eq. (19) defines the unit-modulus ideal DMA weight of the $n$-th element as

$$\hat{q}_n^\star = e^{j\phi_n^\star} = \cos(\phi_n^\star) + j\sin(\phi_n^\star), \quad \forall n \in N,$$

and `main.tex:422–430` then states:

> *"Based on the given expression in (19), the equation of the line passing through the ideal weight of the $n$-th element $\hat{q}_n^\star$ and $(x_{\mathrm{c}}, y_{\mathrm{c}})$ can be defined by:*
> $$l_n(x) = x + j\left[\frac{\sin(x_{\mathrm{c}}) - y_{\mathrm{c}}}{\cos(\phi_n^\star) - x_{\mathrm{c}}} \cdot (x - x_{\mathrm{c}}) + y_{\mathrm{c}}\right], \quad \forall n \in N.\qquad (20)$$
> *"*

#### Discrepancy Explanation

The line in the complex plane passing through the mapping center $x_{\mathrm{c}} + j y_{\mathrm{c}}$ and the ideal weight $\hat{q}_n^\star = \cos(\phi_n^\star) + j\sin(\phi_n^\star)$ (with $\cos(\phi_n^\star) \neq x_{\mathrm{c}}$) has slope

$$\frac{\mathrm{Im}(\hat{q}_n^\star) - y_{\mathrm{c}}}{\mathrm{Re}(\hat{q}_n^\star) - x_{\mathrm{c}}} = \frac{\sin(\phi_n^\star) - y_{\mathrm{c}}}{\cos(\phi_n^\star) - x_{\mathrm{c}}}.$$

In Eq. (20), the numerator prints $\sin(x_{\mathrm{c}}) - y_{\mathrm{c}}$ rather than $\sin(\phi_n^\star) - y_{\mathrm{c}}$. Evaluating the printed formula at $x = \mathrm{Re}(\hat{q}_n^\star) = \cos(\phi_n^\star)$ yields $\cos(\phi_n^\star) + j\sin(x_{\mathrm{c}})$, which does not pass through $\hat{q}_n^\star = \cos(\phi_n^\star) + j\sin(\phi_n^\star)$ whenever $\sin(\phi_n^\star) \neq \sin(x_{\mathrm{c}})$. In particular, for all three canonical GMLCH mapping centers studied in Section IV-A — LCPH with $(x_{\mathrm{c}}, y_{\mathrm{c}}) = (0, 0)$, LCEH with $(x_{\mathrm{c}}, y_{\mathrm{c}}) = (0, 0.5)$, and LCUSH with $(x_{\mathrm{c}}, y_{\mathrm{c}}) = (0, 1.0)$ — we have $x_{\mathrm{c}} = 0$ and $\sin(x_{\mathrm{c}}) = 0$, so the printed line passes through $(\cos(\phi_n^\star), 0)$ on the real axis instead of $\hat{q}_n^\star = e^{j\phi_n^\star}$ for every non-horizontal phase $\phi_n^\star \notin \pi\mathbb{Z}$ (whereas Figure 2(a)–(d) and Eq. (28) in Section IV-B correctly use the imaginary part $y_n^\star = \sin(\phi_n^\star)$ of the ideal weight in the slope numerator).

#### Compiling Lean 4 Counterexample

In `Papers/arxiv_2505_08356/GmlchMapping.lean`:

- `Papers.arxiv_2505_08356.paperGmlchLine` formalizes the verbatim formula printed in Eq. (20).
- `Papers.arxiv_2505_08356.paperGmlchLine_at_cos` proves that for $\cos(\phi_n^\star) \neq x_{\mathrm{c}}$, `paperGmlchLine xc yc φStar (Real.cos φStar) = ↑(Real.cos φStar) + Complex.I * ↑(Real.sin xc)`.
- `Papers.arxiv_2505_08356.paperGmlchLine_ne_unitIdealWeight` proves that whenever $\cos(\phi_n^\star) \neq x_{\mathrm{c}}$ and $\sin(\phi_n^\star) \neq \sin(x_{\mathrm{c}})$, the printed line fails to pass through $\hat{q}_n^\star = e^{j\phi_n^\star}$.
- `Papers.arxiv_2505_08356.paperGmlchLine_counterexample` specializes this to the canonical GMLCH mapping axis $x_{\mathrm{c}} = 0$, arbitrary $y_{\mathrm{c}} \in \mathbb{R}$, and the unit-modulus ideal weight at $\phi_n^\star = \pi/4 \in [0, 2\pi]$ (with non-vertical denominator $\cos(\pi/4) = \sqrt{2}/2 \neq 0$ verified by `Papers.arxiv_2505_08356.cos_pi_div_four_ne_zero`), proving:
  ```lean
  theorem paperGmlchLine_counterexample (yc : ℝ) :
      paperGmlchLine 0 yc (Real.pi / 4) (unitIdealWeight (Real.pi / 4)).re ≠
        unitIdealWeight (Real.pi / 4)
  ```

#### Amended Statement in Lean 4

In `Papers/arxiv_2505_08356/GmlchMapping.lean`, `Papers.arxiv_2505_08356.gmlchLine` replaces $\sin(x_{\mathrm{c}})$ in the slope numerator with $\sin(\phi_n^\star)$:

```lean
noncomputable def gmlchLine (xc yc φStar x : ℝ) : ℂ :=
  (x : ℂ) + Complex.I * (((Real.sin φStar - yc) / (Real.cos φStar - xc) * (x - xc) + yc : ℝ) : ℂ)
```

The repaired line satisfies all geometric incidence properties stated in Section IV-A and depicted in Figure 2(a)–(d):

- `Papers.arxiv_2505_08356.gmlchLine_at_center`: `gmlchLine xc yc φStar xc = (xc : ℂ) + Complex.I * (yc : ℂ)` (passes through the mapping center $(x_{\mathrm{c}}, y_{\mathrm{c}})$).
- `Papers.arxiv_2505_08356.gmlchLine_at_ideal`: for $\cos(\phi_n^\star) \neq x_{\mathrm{c}}$, `gmlchLine xc yc φStar (Real.cos φStar) = unitIdealWeight φStar` (passes through the ideal weight $\hat{q}_n^\star = e^{j\phi_n^\star}$).
- `Papers.arxiv_2505_08356.gmlchLine_affine_combo` and the closed-form ray-intersection operator `Papers.arxiv_2505_08356.gmlchWeight` / `Papers.arxiv_2505_08356.gmlchPhase` (`Papers.arxiv_2505_08356.gmlchLineResidual_gmlchPhase_eq_zero`) yield exact zero line-to-circle residuals in Eq. (22) for general $(x_{\mathrm{c}}, y_{\mathrm{c}})$ in `Metric.closedBall (Complex.I / 2) (1 / 2)` as well as for LCPH (`Papers.arxiv_2505_08356.gmlchLineResidual_lcph_eq_zero`), LCEH (`Papers.arxiv_2505_08356.gmlchLineResidual_lceh_eq_zero`), and LCUSH (`Papers.arxiv_2505_08356.gmlchLineResidual_lcush_eq_zero`).

---

### 4. Section IV-B, Equation (29) (`main.tex:522–526`): Lowercase Variable Typo $d$ in $f(\phi, d)$

#### Source Location and Statement (`arXiv:2505.08356v2`)

In Section IV-B (*Adaptive Radius Lorentzian-Constrained Holography*), after fixing $D = D^*$ in Eq. (28), `main.tex:522–526` prints:

> *"...by searching for the intersection points with the solution of following one-dimensional optimization problem:*
> $$\phi_n = \min_{\phi} \left\| f(\phi, d) - l_n\left(\mathrm{Re}\left(f(\phi, d)\right)\right) \right\|, \quad \forall n \in N.\qquad (29)$$
> *"*

#### Discrepancy Explanation and Formalization

Here lowercase $d$ in $f(\phi, d)$ is a typographical slip for the fixed diameter $D^*$ from Eq. (28) and Algorithm 2 Step 6. In `Papers/arxiv_2505_08356/ArlchMapping.lean`, `Papers.arxiv_2505_08356.arlchLineResidual` and `Papers.arxiv_2505_08356.arlchOptimalPhase` formalize the intended diameter parameter $D$ consistently across Stage 2 and Algorithm 2 (`arlchRun`).

## Source & Attribution

- **Title**: Lorentzian-Constrained Holographic Beamforming Optimization in Multi-user Networks with Dynamic Metasurface Antennas
- **Authors**: Askin Altinoklu, Leila Musavian (School of Computer Science and Electronic Engineering, University of Essex, Colchester, United Kingdom)
- **Copyright**: Copyright © 2025 Askin Altinoklu, Leila Musavian. Retained under the Creative Commons Attribution 4.0 International license.
- **Source**: [https://arxiv.org/abs/2505.08356](https://arxiv.org/abs/2505.08356) (`arXiv:2505.08356v2`); published in *IEEE Transactions on Wireless Communications*, vol. 25, pp. 10225–10240, 2026, DOI: [10.1109/TWC.2026.3651852](https://doi.org/10.1109/TWC.2026.3651852).
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original work is provided by its authors "as-is" and "as-available" without representations or warranties of any kind, as set forth in Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2505_08356/`, `Papers/arxiv_2505_08356.lean`, and the accompanying documentation files `README.md` constitute an AI-generated formalization adapted from `arXiv:2505.08356v2` that translates the paper's mathematical definitions, optimization reformulations, geometric projection operators, and proofs into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2505_08356` across eight modules and are proved
with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero external megatheorems and zero open-conjecture hypotheses:

- **Formalized in full (under standard Lean axioms)**:
  - **Section II (`SystemModel`)**: DMA waveguide/microstrip propagation matrix $\mathbf{H}$
    (Eq. (1)), Lorentzian resonance circle
    $\mathbb{Q} = \{ (j + e^{j\Phi})/2 : \Phi \in [0, 2\pi] \} = S(j/2, 1/2)$
    (Eq. (2)), block-diagonal DMA weight matrix $\mathbf{Q}$ (Eq. (3)), stream-count bound
    $M = \min(K, N_{\mathrm{r}})$ (`dmaStreamCount` and
    `isFeasibleDmaBeamformer_dmaStreamCount_of_le`), element radiation pattern $G_{\mathrm{e}}(\psi)$
    (Eq. (4)), spherical-wave near-field channel vector $\boldsymbol{\gamma}_k$
    (Eq. (5)), received signal $y_k$ (Eq. (6)), and the
    SINR-constrained downlink transmit power minimization problem for both DMA and Fully Digital
    (FD) architectures (Eqs. (7a)–(7c)), together with array geometry
    $L_{\mathrm{DMA}}$ and Fraunhofer distance $d_{\mathrm{F}} = 2L^2/\lambda$ and element-wise
    received signal contribution vectors $\mathbf{y}$.
  - **Section III (`SdrOptimization`)**: Substage 1 digital precoder SDP relaxation
    (`substage1Sdp`, Eqs. (8)–(10)), full constructive proofs
    of SDP optimal attainment and rank-1 global optimality for both Substage 1 DMA precoders and
    FD precoders (`exists_substage1_rankOne_optimal`, `exists_fd_rankOne_optimal`), Substage 2
    Kronecker-product vectorization via `Matrix.vec` and `Matrix.kronecker_mulVec_vec`
    (`apertureVec_eq_fullKronecker_mulVec`), zero-removal reduction to $\tilde{\mathbf{q}} \in
    \mathbb{C}^N$ and $\tilde{\mathbf{A}}_m, \tilde{\mathbf{B}}_m, \tilde{\mathbf{C}}_{k,m} \in
    \mathbb{C}^{N \times N}$ (Eqs. (11)–(16)), and full
    constructive proofs of Substage 2 SDP optimal attainment and exact rank-1 recovery whenever
    $M \le 3$ (`exists_substage2_rankOne_optimal_of_card_le_three`).
  - **Section III & `[5447068]` (`RankOneApproximation`)**: Dominant eigenvalue–eigenvector pair
    extraction `dominantEigenVec` and rank-1 outer product `dominantRankOneApprox`, exact recovery
    when $\mathrm{rank}(\mathbf{W}) \le 1$ (`dominantRankOneApprox_eq_self_of_rank_le_one`), and
    complete Eckart–Young Frobenius optimality proof over all rank-$\le 1$ matrices
    (`matrixFrobNorm_dominantRankOneApprox_sub_le`, plus bridge to `Matrix.bestRankApprox 1`).
  - **Section IV-A (`GmlchMapping`)**: Generalized Method for Lorentzian-Constrained Holography
    (GMLCH) (Eqs. (18)–(23)), closed-form geometric intersection operator `gmlchWeight` / `gmlchPhase`
    / `gmlchOperator` on the Lorentzian circle (including vertical lines), nearer-intersection
    optimality along the GMLCH ray and line (`norm_unitIdealWeight_sub_gmlchWeight_le_of_ray_mem_lorentzianCircle`,
    `norm_unitIdealWeight_sub_gmlchWeight_le_opposite`,
    `norm_unitIdealWeight_sub_gmlchWeight_le_of_gmlchLineResidual_eq_zero`), compiling
    counterexample and repaired line equation for the Eq. (20) typo documented in
    `## Formalization Notes`, and exact characterizations of LCPH ($(0, 0)$), LCEH ($(0, 0.5)$), and LCUSH
    ($(0, 1.0)$).
  - **Section IV-B & Appendix (`ArlchMapping`)**: Adaptive Radius Lorentzian-Constrained Holography
    (ARLCH) variable-diameter circle $f(\phi, D) = D(j + e^{j\phi})/2$ (Eqs. (24)–(26)),
    **Lemma 1** (Eq. (27)) and its Appendix
    quadratic expansion and derivative proof (Eqs. (30)–(33)), Stage 2 radial line and optimal phase map
    `arlchOptimalPhase` (Eqs. (28)–(29), with the lowercase-$d$
    variable typo in Eq. (29) noted in `## Formalization Notes`) for arbitrary $D \in \mathbb{R}$ (including
    vertical axis and non-positive $D$), proof of distinct normalized unitary points for
    $D = 1.5 \neq 1$ (Figure 3(b)–(c)), and concrete $\mathbb{N}$-indexed Algorithm 2
    loop `arlchRun` with stopping guard, monotonic cost descent, and
    output membership in $\mathbb{Q}^N$.
  - **Section III & Algorithm 1 (`AlternatingOptimization`, `AlternatingOptimizationCounterexample`)**:
    Concrete $\mathbb{N}$-indexed Algorithm 1 trajectory
    `aoRun` over `AoIterate`, SINR restoration after Lorentzian mapping (including GMLCH and ARLCH
    specializations), invariant joint feasibility, monotonic incumbent power descent
    `aoRun_pBest_antitone`, and both a verbatim Step 11 loop `aoRunPaper` and a compiling
    counterexample (`aoStepPaper_incumbent_counterexample` in `AlternatingOptimizationCounterexample`,
    documented in `## Formalization Notes`) showing why comparing $P_{\mathrm{Tx}}^{(t)} \le
    P_{\mathrm{Tx}}^{(t-1)}$ instead of $P_{\mathrm{Tx}}^{(t)} \le P_{\mathrm{Tx}}^{(f)}$ can
    worsen the recorded incumbent, alongside the strict power-reduction witness
    `exists_ao_strict_power_reduction_fin_two`.
  - **Sections IV-B & VI-A (`FdEquivalence`)**: Reciprocal scaling invariance of unconstrained DMA
    weights and digital precoders, and exact equivalence between single-user ($K = 1$)
    unrestricted DMA beamforming and Fully Digital (FD) beamforming (both for $\mathbf{H} =
    \mathbf{I}$ as in Section VI-A and for arbitrary non-singular `microstripMatrix`, including
    closed-form matched-filter optimum $\delta_0 \sigma_0^2 / \|\boldsymbol{\gamma}_0\|^2$ and
    ratio $P_{\mathrm{Tx}}^{\mathrm{DMA\text{-}Unrestricted}} / P_{\mathrm{Tx}}^{\mathrm{FD}} = 1$).
- **Empirical simulations not applicable to formal proof**:
  - Numerical Monte Carlo curves (1000 random user realizations at $f = 28\text{ GHz}$), CVX
    interior-point solver runtime measurements, and empirical percentage comparisons in Section VI.

## Section-to-Module Mapping

| Paper Section / Equations | Lean Module | Key Declarations (`namespace Papers.arxiv_2505_08356`) |
|:--- |:--- |:--- |
| Section II (Eqs. (1)–(6), (7a)–(7c)) & Section VI geometry | `Papers/arxiv_2505_08356/SystemModel.lean` | `lorentzianMap`, `lorentzianCircle`, `lorentzianCircle_eq_sphere`, `lorentzianMap_eq_sin_mul_exp`, `dmaStreamCount`, `microstripMatrix`, `dmaWeightMatrix`, `IsLorentzianDmaWeights`, `apertureVec`, `transmittedSignal`, `elementRadiationPattern`, `nearFieldChannelEntry`, `nearFieldChannelVec`, `receivedSignal`, `totalTransmitPower`, `userSinr`, `IsFeasibleDmaBeamformer`, `isFeasibleDmaBeamformer_dmaStreamCount_of_le`, `fdTotalTransmitPower`, `fdUserSinr`, `effectiveDmaArraySize`, `fraunhoferDistance`, `exists_feasible_dma_system_fin_two` |
| Section III-A & III-B (Eqs. (8)–(16)) | `Papers/arxiv_2505_08356/SdrOptimization.lean` | `vecOuter`, `transmitCovMatrix`, `precoderGramMatrix`, `userChannelGramMatrix`, `substage1Sdp`, `exists_substage1_rankOne_optimal`, `fdSdp`, `exists_fd_rankOne_optimal`, `vecDmaMatrix_eq_vec`, `fullKroneckerMatrix`, `apertureVec_eq_fullKronecker_mulVec`, `reducedWeightMatrixA`, `reducedWeightMatrixB`, `reducedChannelMatrixC`, `substage2Sdp`, `exists_substage2_rankOne_optimal_of_card_le_three`, `exists_substage1_substage2_witness_fin_two` |
| Section III & `[5447068]` dominant eigenpair rank-1 approximation | `Papers/arxiv_2505_08356/RankOneApproximation.lean` | `dominantEigenIndex`, `dominantEigenVal`, `dominantEigenUnitVec`, `dominantEigenVec`, `dominantRankOneApprox`, `dominantRankOneApprox_eq_self_of_rank_le_one`, `matrixFrobNorm_dominantRankOneApprox_sub_sq`, `matrixFrobNorm_dominantRankOneApprox_sub_le`, `matrixFrobNorm_dominantRankOneApprox_sub_eq_bestRankApprox` |
| Section IV-A (Eqs. (18)–(23), LCPH, LCEH, LCUSH) | `Papers/arxiv_2505_08356/GmlchMapping.lean` | `polarIdealWeight`, `unitIdealWeight`, `paperGmlchLine`, `paperGmlchLine_counterexample`, `gmlchLine`, `gmlchLineResidual`, `gmlchWeight`, `gmlchPhase`, `gmlchOperator`, `norm_unitIdealWeight_sub_gmlchWeight_le_of_ray_mem_lorentzianCircle`, `norm_unitIdealWeight_sub_gmlchWeight_le_opposite`, `norm_unitIdealWeight_sub_gmlchWeight_le_of_gmlchLineResidual_eq_zero`, `lcphWeight`, `lcehProjection`, `lcehWeight`, `norm_unitIdealWeight_sub_lcehWeight_le`, `lcushWeight`, `lcushWeight_eq_midpoint`, `exists_gmlchOperator_witness_fin_two` |
| Section IV-B & Appendix (Eqs. (24)–(29), Lemma 1, Algorithm 2, Eqs. (30)–(33)) | `Papers/arxiv_2505_08356/ArlchMapping.lean` | `scaledLorentzianMap`, `unitaryLorentzianVec`, `scaledLorentzianVec`, `arlchDiameterCost`, `arlchCost`, `optimalLorentzianDiameter`, `arlchDiameterCost_optimal_le`, `arlchLine`, `arlchOptimalPhase`, `arlchNormalizedProjection_one_ne_three_halves`, `arlchCost_step_le`, `arlchRun`, `arlchRun_cost_le_init`, `arlchRun_mem_lorentzianCircle`, `exists_arlch_strict_descent_fin_two` |
| Section III & Algorithm 1 (Eqs. (10), (16), (17)) | `Papers/arxiv_2505_08356/AlternatingOptimization.lean` | `substage1_dominantEigenVec_optimal`, `isFeasibleDmaBeamformer_of_substage1_after_mapping`, `isFeasibleDmaBeamformer_of_substage1_after_gmlch`, `isFeasibleDmaBeamformer_of_substage1_after_arlch`, `substage1Precoder`, `substage2IdealDmaWeights`, `exists_substage2_dominantEigenVec_global_optimal_of_card_le_three`, `AoIterate`, `aoInit`, `aoStep`, `aoRun`, `isFeasibleDmaBeamformer_aoRun_curr`, `isFeasibleDmaBeamformer_aoRun_best`, `aoRun_pBest_antitone`, `aoStepPaper`, `aoRunPaper`, `isFeasibleDmaBeamformer_aoRunPaper`, `exists_aoRun_witness_fin_two` |
| Section III & Algorithm 1 Step 11 counterexample | `Papers/arxiv_2505_08356/AlternatingOptimizationCounterexample.lean` | `aoStepPaper_incumbent_counterexample`, `exists_ao_strict_power_reduction_fin_two` |
| Section IV-B scale invariance & Section VI-A FD equivalence | `Papers/arxiv_2505_08356/FdEquivalence.lean` | `apertureVec_scale_inv`, `totalTransmitPower_scale_inv`, `userSinr_scale_inv`, `satisfiesSinrConstraint_scale_inv`, `realize_fd_by_unrestricted_dma`, `singleUser_unrestrictedDma_achievablePowers_eq_fd`, `singleUser_unrestrictedDma_sInf_eq_fd`, `singleUser_fd_closed_form_optimal`, `singleUser_unrestrictedDma_sInf_div_fd_eq_one`, `realize_fd_by_unrestricted_dma_microstrip`, `singleUser_unrestrictedDma_achievablePowers_eq_fd_microstrip` |
| Paper Umbrella | `Papers/arxiv_2505_08356.lean` | Re-exports all eight modules |

## Verification

To build and verify the formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2505_08356
lake exe axioms --module Papers.arxiv_2505_08356
```
