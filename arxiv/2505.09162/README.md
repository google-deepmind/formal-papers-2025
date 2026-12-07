# Theoretical and Experimental Assessment of Large Beam Codebook at mmWave Devices: How Much is Enough? (`arXiv:2505.09162v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, angular-coverage derivations, and greedy
contiguous set-cover codebook refinement algorithms from `arXiv:2505.09162v1` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor mathematical inaccuracies and notation typos identified during the
formalization of `arXiv:2505.09162v1` (`How_much_V7_subm.tex`). All are repairable without
affecting the validity of Lemma 1, Remark 1, Lemma 2, or the codebook-refinement results in
Section IV.

### 1. Proof of Lemma 1: Derivative Typo and Nonzero Tangent Roots (`How_much_V7_subm.tex:294-305`)

* **Source claim (`arXiv:2505.09162v1`, `How_much_V7_subm.tex:294-305`)**: In the proof of Lemma 1
  for $f_\gamma(\alpha) = 1 - \cos(\alpha) - \frac{\alpha^2}{2\gamma}$ ($\gamma > 1$), although
  Eq. (18) (`How_much_V7_subm.tex:287-289`) states the correct first derivative
  $\sin(\alpha) - \frac{\alpha}{\gamma_{\mathrm{f}}}$, the critical-point system in Eq. (20)
  (`How_much_V7_subm.tex:295-300`) writes $\sin(\alpha) - \frac{\alpha}{2\gamma} = 0$ instead of
  $\sin(\alpha) - \frac{\alpha}{\gamma} = 0$ (leading to Eq. (21),
  $1 - \cos(\alpha) - 2\gamma\sin^2(\alpha) = 0$), and the ensuing argument states that at every
  nonzero root $\alpha_0 \ne 0$ of $f_\gamma$, the function cannot have a local extremum and
  therefore changes sign at every root.
* **Counterexample and analysis**: For any $\gamma > 1$, every nonzero critical root $\alpha \ne 0$
  satisfying $f_\gamma(\alpha) = 0$ and $f_\gamma'(\alpha) = 0$ satisfies
  $f_\gamma''(\alpha) = \frac{1}{\gamma} - 1 < 0$ (formalized in
  `Papers.arxiv_2505_09162.ulaAuxFunc_second_deriv_neg_of_nonzero_critical_root`), so such a root
  is a strict local maximum rather than a sign change. Moreover, there exists $\gamma > 1$ together
  with a root $\alpha \in (2\pi, 4\pi)$ such that $f_\gamma(\alpha) = 0$, $f_\gamma'(\alpha) = 0$,
  and $f_\gamma(x) \le 0$ for all $x \in [2\pi, 4\pi]$ (formalized under standard Lean axioms in
  `Papers.arxiv_2505_09162.exists_gamma_nonzero_local_max_root`).
* **Resolution**: The statements of **Lemma 1** and **Remark 1** remain completely valid.
  `Papers.arxiv_2505_09162.lemma1_ula_phase_coverage` proves Lemma 1 directly using the
  minimality of the smallest strictly positive root $\alpha^*(\gamma) \in (0, 2\pi)$ without
  invoking the sign-change step, and `Papers.arxiv_2505_09162.remark1_exact_three_roots_of_le_pi_sq`
  (with corollary `Papers.arxiv_2505_09162.remark1_exact_three_roots_of_dB_le_eight`) establishes
  that $f_\gamma$ has exactly three real roots $\{-\alpha^*, 0, \alpha^*\}$ for all
  $1 < \gamma \le \pi^2$ (covering the paper's "8 dB or less" regime $10^{8/10} \approx 6.31$).

### 2. Section III-B: Image of the Azimuth–Elevation Coordinate Map (`How_much_V7_subm.tex:448-452`)

* **Source claim (`arXiv:2505.09162v1`, `How_much_V7_subm.tex:448-452`)**: Section III-B (Eqs. (38)–(39))
  states that the relations $x = \sin(\theta_y) = \sin(\theta_2)\cos(\theta_1)$ and
  $y = \sin(\theta_x) = \sin(\theta_2)\sin(\theta_1)$ establish a one-to-one correspondence between
  azimuth–elevation pairs $(\theta_1, \theta_2)$ and rotation-angle pairs
  $(\theta_x, \theta_y) \in [-\pi/2, \pi/2]^2$.
* **Counterexample and exact characterization**: Every azimuth–elevation pair $(\theta_1, \theta_2)$
  maps into the closed unit disk $x^2 + y^2 = \sin^2(\theta_2) \le 1$
  (`Papers.arxiv_2505_09162.azElToDirCos_sq_add_sq`), whereas the corner
  $(\theta_x, \theta_y) = (\pi/2, \pi/2) \in [-\pi/2, \pi/2]^2$ satisfies
  $\sin^2(\theta_x) + \sin^2(\theta_y) = 2 > 1$ and admits no real preimage $(\theta_1, \theta_2)$
  (formalized under standard Lean axioms in
  `Papers.arxiv_2505_09162.not_exists_azEl_of_rotAngles_pi_div_two`).
* **Resolution**: `Papers.arxiv_2505_09162.exists_azEl_iff_sin_sq_add_sin_sq_le_one` proves the
  exact image characterization: $(\theta_x, \theta_y)$ corresponds to an azimuth–elevation pair
  $(\theta_1, \theta_2)$ if and only if $\sin^2(\theta_x) + \sin^2(\theta_y) \le 1$. Between
  rotation angles $(\theta_x, \theta_y) \in [-\pi/2, \pi/2]^2$ and Cartesian coordinates
  $(x, y) \in [-1, 1]^2$, the mapping is an exact bijection
  (`Papers.arxiv_2505_09162.dirCosToRotAngles_rotAnglesToDirCos`,
  `Papers.arxiv_2505_09162.rotAnglesToDirCos_dirCosToRotAngles`), and all downstream URA coverage
  bounds (Lemma 2 and Algorithm 2) hold on the full box $[-\pi/2, \pi/2]^2$ and hence on the
  physically realizable hemisphere $\sin^2(\theta_x) + \sin^2(\theta_y) \le 1$.

### 3. Section III-B: $\theta_1 \leftrightarrow \theta_2$ Swap in Eqs. (32)–(33) (`How_much_V7_subm.tex:426-428`)

* **Source typo**: Eqs. (28)–(29) define the horizontal and vertical URA component vectors
  $\mathbf{v}_1(\theta_1, \theta_2)$ and $\mathbf{v}_2(\theta_1, \theta_2)$ using direction cosines
  $\sin(\theta_2)\cos(\theta_1)$ and $\sin(\theta_2)\sin(\theta_1)$, respectively, whereas
  Eqs. (32)–(33) write $\sin(\theta_1 + \Delta_1)\cos(\theta_2 + \Delta_2) - \sin(\theta_1)\cos(\theta_2)$
  and $\sin(\theta_1 + \Delta_1)\sin(\theta_2 + \Delta_2) - \sin(\theta_1)\sin(\theta_2)$,
  swapping $\theta_1$ and $\theta_2$.
* **Resolution**: `Papers.arxiv_2505_09162.uraAzElPhaseDev₁` and
  `Papers.arxiv_2505_09162.uraAzElPhaseDev₂` use $\sin(\theta_2 + \Delta_2)\cos(\theta_1 + \Delta_1)
  - \sin(\theta_2)\cos(\theta_1)$ and $\sin(\theta_2 + \Delta_2)\sin(\theta_1 + \Delta_1)
  - \sin(\theta_2)\sin(\theta_1)$ consistent with Eqs. (28)–(29), yielding the exact derivation
  `Papers.arxiv_2505_09162.uraArrayGain_matched_div_eq_uraGainRatio`.

### 4. Section III-B: $\theta_x \leftrightarrow \theta_y$ Convention Between Eqs. (38)–(39) and Eqs. (40)–(41) (`How_much_V7_subm.tex:448-465`)

* **Source typo**: Eqs. (38)–(39) write $x = \sin(\theta_y)$ and $y = \sin(\theta_x)$, whereas
  Eqs. (40)–(44) place $\sin(\theta_x + \Delta_x)$ in the horizontal vector $\mathbf{v}_1$
  (with $d_1, N_1$) and $\sin(\theta_y + \Delta_y)$ in the vertical vector $\mathbf{v}_2$
  (with $d_2, N_2$).
* **Resolution**: `Papers.arxiv_2505_09162.URACoverage` reconciles both under the single consistent
  convention $(x, y) = (\sin\theta_x, \sin\theta_y)$ across `rotAnglesToDirCos`,
  `dirCosToRotAngles`, `uraRotHorizVec`, `uraRotVertVec`, `uraRotArrayGain_eq_uraArrayGain`, and
  `uraDeviationGainRatio`.

### 5. Section IV: Coverage-Interval Centering and Index Typos in Eqs. (52)–(54) and Algorithm 1 (`How_much_V7_subm.tex:558-615`)

* **Source typos**:
  * Just before Eq. (52), the continuous ULA coverage interval of steering vector $\mathbf{w}_m$
    is written as $V_{\mathbf{w}_m} = [-\mathrm{L}\Delta_{\phi_m}, \mathrm{U}\Delta_{\phi_m}]$
    (omitting the center shift $\phi_m$ and negating $\mathrm{L}\Delta_{\phi_m}$, which is
    already non-positive by Eq. (24)); similarly, before Eq. (54), $V_{\mathbf{w}_{i,j}}$ is
    written as $[\mathrm{L}\Delta_{\phi_{1,i}}, \mathrm{U}\Delta_{\phi_{1,i}}] \times
    [\mathrm{L}\Delta_{\phi_{2,j}}, \mathrm{U}\Delta_{\phi_{2,j}}]$ without the center shifts
    $\phi_{1,i}$ and $\phi_{2,j}$.
  * Eq. (53) writes $\sum_{m=1..M} a_m \tilde{V}_{\mathbf{w}_m} = \tilde{V}$ as a set-cover
    constraint rather than $\supseteq$ (cf. Eq. (55)).
  * In Algorithm 1 (`How_much_V7_subm.tex:592-596`), Line 9 computes $N_{m,i}$ without naming
    $\hat{m} = \arg\max_m N_{m,i}$ used on Line 10 ($\mathbf{w}_{\hat{m}}$), and Line 11 removes
    $\{\phi_j, \phi_{j+1}, \dots, \phi_{N_{\hat{m},i}}\}$ (writing $j$ for $i$ and using the
    cardinality $N_{\hat{m},i}$ as an upper index).
* **Resolution**: `Papers.arxiv_2505_09162.ulaCoverageInterval` and
  `Papers.arxiv_2505_09162.uraCoverageBox` center the intervals at $\phi_m$ and
  $(\phi_{1,i}, \phi_{2,j})$, respectively; `Papers.arxiv_2505_09162.IsDiscreteULACover`
  formalizes the union covering condition; and `Papers.arxiv_2505_09162.greedyULAChoice` /
  `Papers.arxiv_2505_09162.greedyULALoop` select $\hat{m}$ maximizing
  `|(contiguousCoveredFrom cov m i)|` and remove `insert i (contiguousCoveredFrom cov mHat i)`.

## Source & Attribution

- **Title**: *Theoretical and Experimental Assessment of Large Beam Codebook at mmWave Devices: How Much is Enough?*
- **Author(s)**: Bora Bozkurt, Hasan Atalay Gunel, Mohaned Chraiti, Ibrahim Hokelek, Ali Gorcin, Ali Ghrayeb
- **Copyright**: Copyright © 2025 Bora Bozkurt, Hasan Atalay Gunel, Mohaned Chraiti, Ibrahim Hokelek, Ali Gorcin, Ali Ghrayeb (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.09162 (`arXiv:2505.09162v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
inside `namespace Papers.arxiv_2505_09162`:

- **Section II (System Model)**: Discrete $M$-bit phase shifters
  $\mathcal{\Phi}_M = \{0, 2\pi/2^M, \dots, (2^M - 1)2\pi/2^M\}$, initial codebook cardinality
  $(2^M)^N$ ($1024^4$ for a 4-antenna ULA and $1024^{16}$ for a 16-antenna URA with 10-bit phase
  shifters), ULA array manifold $\mathbf{a}(\theta)$ (Eq. (1)), and unit-norm analog steering
  vectors $\mathbf{w}(\phi)$.
- **Section III-A (ULA Angular Coverage — Lemma 1, Remark 1, Remark 2)**:
  - ULA antenna array gain $G(\mathbf{w}, \theta + \Delta)$ (Eq. (3)), matched steering phases
    (Eqs. (4)–(5)), and the sharp upper bound $G(\mathbf{w}, \theta + \Delta) \le N |\beta|^2$ with
    equality at the matched steering vector (Eq. (6)).
  - Normalized array gain degradation ratio $D_\theta(\Delta)$ (Eqs. (7a)–(8)), uniqueness of the
    maximum gain ratio $D_\theta(\Delta) = 1 \iff \Delta = 0$ on $|z| < 2\pi$
    (`ulaDeviationGainRatio_eq_one_iff`) with end-fire grating-lobe sharpness
    (`ulaDeviationGainRatio_endfire_grating_lobe`), geometric-series and Fejér/Dirichlet kernel
    closed-form identities (Eq. (9)), and equivalence of $D_\theta(\Delta) \ge 1/\gamma_{\mathrm{f}}$
    with the cosine alignment inequality (Eq. (10)).
  - Auxiliary function $f_\gamma(\alpha) = 1 - \cos(\alpha) - \frac{\alpha^2}{2\gamma}$ (Eqs. (15)–(16)),
    its first and second derivatives (Eqs. (18)–(19)), existence and minimality of its smallest
    strictly positive root $\alpha^*(\gamma) \in (0, 2\pi)$, **Lemma 1**
    (`lemma1_ula_phase_coverage`, Eq. (11)), and **Remark 1** (`remark1_at_least_three_roots`,
    `remark1_exact_three_roots_of_le_pi_sq`, `remark1_exact_three_roots_of_le_two_pi`,
    `remark1_exact_three_roots_of_dB_le_eight`). See `## Formalization Notes` for a verified counterexample to
    an intermediate claim in the source proof of Lemma 1 (Eqs. (20)–(21),
    `exists_gamma_nonzero_local_max_root`).
  - Angular coverage bounds $[\mathrm{L}\Delta_\theta, \mathrm{U}\Delta_\theta]$ across the entire
    visibility range $[-\pi/2, \pi/2]$ including end-fire angles $\pm\pi/2$ (Eqs. (22)–(25)), the
    ULA coverage gain theorem (`ulaDeviationGainRatio_ge_of_mem_coverageInterval`), strict
    monotonicity of coverage width in $|\theta|$ (`ulaCoverageWidth_strictMonoOn_nonneg`), and
    **Remark 2** (`GratingLobeSpacingBound`, `no_grating_lobe_of_gratingLobeSpacingBound`, Eq. (26)).
- **Section III-B (URA Angular Coverage — Lemma 2)**:
  - $N_1 \times N_2$ URA array manifold $\mathbf{a}(\theta_1, \theta_2) =
    \beta \mathbf{v}_1(\theta_1, \theta_2) \otimes \mathbf{v}_2(\theta_1, \theta_2)$ (Eqs. (27)–(29)),
    URA array gain (Eq. (30)), maximum array gain $N_1 N_2 |\beta|^2$, exact derivation of the 2D
    URA degradation ratio (`uraArrayGain_matched_div_eq_uraGainRatio`,
    `uraRotArrayGain_matched_div_eq_uraDeviationGainRatio`), and factorization into 1D
    ULA/Dirichlet-kernel factors (Eqs. (31)–(35) and Eqs. (40)–(45)).
  - Bijection between direction cosines $(x, y) \in [-1, 1]^2$ and rotation angles
    $(\theta_x, \theta_y) \in [-\pi/2, \pi/2]^2$ (Eqs. (36)–(39)), together with the exact
    spherical-image characterization (`exists_azEl_iff_sin_sq_add_sin_sq_le_one`,
    `not_exists_azEl_of_rotAngles_pi_div_two`; see `## Formalization Notes`).
  - Strict anti-monotonicity of $\mathrm{sinc}(\alpha) = \sin(\alpha)/\alpha$ on $[0, \pi]$ (via
    `PaperLib.Analysis.SpecialFunctions.Sinc`), uniqueness of
    $\alpha^*_{\mathrm{URA}}(\gamma_{\mathrm{f}}) \in [0, \pi]$ solving
    $\frac{\sin(\alpha)}{\alpha} = \frac{1}{\sqrt[4]{\gamma_{\mathrm{f}}}}$, **Lemma 2**
    (`lemma2_ura_phase_coverage`, `lemma2_ura_phase_coverage_of_ne_zero`, Eq. (46)), and the
    full-visibility 2D URA angular coverage bounds (Eqs. (48)–(51),
    `uraDeviationGainRatio_ge_of_mem_coverageBox`).
- **Section IV (Codebook Refinement as a Set Cover Problem — Algorithms 1 and 2)**:
  - Continuous and discretized set cover formulations for ULA (Eqs. (52)–(53)) and URA
    (Eqs. (54)–(55)), 1D and 2D contiguous coverage properties (`ulaDiscreteCoverage_contiguous`,
    `uraDiscreteCoverage_contiguous`), **Algorithm 1** (`greedyULASetCover`) with exact global
    cardinality optimality for contiguous cover families (`greedyULASetCover_card_le_of_isDiscreteULACover`,
    `ula_greedyULASetCover_optimal`), **Algorithm 2** (`greedyURASetCover`), and end-to-end
    refined-codebook array gain guarantees over the full visibility range $[-\pi/2, \pi/2]$
    (`ula_refined_codebook_gain_guarantee`, `ura_refined_codebook_gain_guarantee`).
- **Section V (Experimental Results)**:
  - Concrete non-vacuity instantiation of the mathematical framework on the paper's 4-antenna ULA
    and $4 \times 4$ URA parameters (`d = 5.15 mm`, `f = 25.1 GHz`, 10-bit phase shifters,
    $\gamma = 3\text{ dB}$, including grating-lobe-free verification and full-visibility refined
    codebooks in `experimental_mmwave_setup_nonvacuous`); empirical anechoic-chamber and
    indoor-laboratory RF power measurements and CDF plots are experimental validation data outside
    the deductive scope.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II & III-A (System Model, Eqs. (1)–(10)) | `Papers/arxiv_2505_09162/SystemModel.lean` | `phaseShifterAngle`, `card_initialCodebookIndex`, `ulaManifoldVec`, `ulaSteeringVec`, `ulaArrayGain`, `ulaArrayGain_le_max`, `ulaArrayGain_matched`, `ulaDeviationGainRatio_eq_one_iff`, `ulaDeviationGainRatio_endfire_grating_lobe`, `ulaGainRatio_eq_one_sub_cos_div`, `ulaGainRatio_eq_sin_div_sin_sq`, `ulaPhaseIneq_nonneg_iff_ulaGainRatio_ge` |
| Section III-A (ULA Coverage, Lemma 1, Remarks 1–2, Eqs. (11)–(26)) | `Papers/arxiv_2505_09162/ULACoverage.lean` | `strictAntiOn_sinc_Icc`, `ulaAuxFunc`, `ulaAlphaStar`, `ulaAlphaStar_le_of_pos_root`, `ulaAuxFunc_second_deriv_neg_of_nonzero_critical_root`, `exists_gamma_nonzero_local_max_root`, `lemma1_ula_phase_coverage`, `ulaGainRatio_ge_of_mem_lemma1_interval`, `remark1_at_least_three_roots`, `remark1_exact_three_roots_of_le_pi_sq`, `remark1_exact_three_roots_of_dB_le_eight`, `ulaLowerDelta`, `ulaUpperDelta`, `ulaCoverageWidth_strictMonoOn_nonneg`, `ulaDeviationGainRatio_ge_of_mem_coverageInterval`, `GratingLobeSpacingBound`, `no_grating_lobe_of_gratingLobeSpacingBound` |
| Section III-B (URA Coverage, Lemma 2, Eqs. (27)–(51)) | `Papers/arxiv_2505_09162/URACoverage.lean` | `uraManifoldVec`, `uraArrayGain`, `uraArrayGain_le_max`, `uraArrayGain_matched`, `uraArrayGain_matched_div_eq_uraGainRatio`, `uraGainRatio_eq_mul`, `dirCosToRotAngles_rotAnglesToDirCos`, `exists_azEl_iff_sin_sq_add_sin_sq_le_one`, `not_exists_azEl_of_rotAngles_pi_div_two`, `uraRotArrayGain_matched_div_eq_uraDeviationGainRatio`, `uraAlphaStar`, `sinc_eq_fourthRoot_inv_iff`, `lemma2_ura_phase_coverage`, `lemma2_ura_phase_coverage_of_ne_zero`, `uraGainRatio_ge_of_mem_lemma2_box`, `uraLowerDelta`, `uraUpperDelta`, `uraDeviationGainRatio_ge_of_mem_coverageBox` |
| Section IV & V (Set Cover, Algorithms 1–2, Eqs. (52)–(55)) | `Papers/arxiv_2505_09162/CodebookRefinement.lean` | `IsContinuousULACover`, `ulaDiscreteCoverage_contiguous`, `greedyULASetCover`, `greedyULASetCover_isDiscreteULACover`, `ula_greedyULASetCover_optimal`, `ula_refined_codebook_gain_guarantee`, `IsContinuousURACover`, `uraDiscreteCoverage_contiguous`, `minUncoveredURA`, `minUncoveredURA_le_snd`, `greedyURASetCover`, `greedyURASetCover_isDiscreteURACover`, `ura_refined_codebook_gain_guarantee`, `experimental_mmwave_setup_nonvacuous` |
