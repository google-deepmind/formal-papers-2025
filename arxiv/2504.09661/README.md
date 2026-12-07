# Ising 100: Review of Solutions (`arXiv:2504.09661v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical derivations and theorems in *Ising 100: review of solutions* (`arXiv:2504.09661v1`), proving all seven two-dimensional Ising solution methods and both one-dimensional appendix methods under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2504_09661`.

## Formalization Notes

This section records verified mathematical discrepancies found in the compiled LaTeX source `main_ising.tex` of *Ising 100: review of solutions* (`arXiv:2504.09661v1`). Each entry cites the exact compiled location, states the discrepancy factually, references the compiling Lean 4 counterexample on genuine carriers, and cites the amended theorem formalized in `Papers.arxiv_2504_09661`.

---

### 1. Section 2, line 517: $4\times 4$ Kac–Ward square-lattice block determinant

- **Compiled source (`arXiv:2504.09661v1`)**: `main_ising.tex`, line 517.
- **Note**: For the $4\times 4$ Kac–Ward Fourier block with positive off-diagonal couplings $+x, +y$ (lines 512–515) and phases $\chi, \zeta \neq 0$, line 517 prints
  $$(1+x^2)(1+y^2) - y(1-x^2)(\chi + \chi^{-1}) - x(1-y^2)(\zeta + \zeta^{-1}),$$
  swapping the roles of $x$ and $y$ relative to the shift factors $\chi$ and $\zeta$, and printing minus signs on the linear terms whereas the determinant of the printed matrix with $+x, +y$ has $+x(1-y^2)(\chi+\chi^{-1}) + y(1-x^2)(\zeta+\zeta^{-1})$ (and even under negated couplings $-x, -y$, the true determinant is $(1+x^2)(1+y^2) - x(1-y^2)(\chi+\chi^{-1}) - y(1-x^2)(\zeta+\zeta^{-1})$, without the $x \leftrightarrow y$ swap).
- **Counterexamples**: `erratum_sec2_L517_kwSquareBlock_det` (at $x = 1/2, y = 1/3, \chi = \zeta = 1$, where the determinant is $25/9$ while the printed formula evaluates to $0$) and `erratum_sec2_L517_kwSquareBlock_swap` (at negated couplings $(-1/2, -1/3)$ and $\chi = i, \zeta = 1$, isolating the $x \leftrightarrow y$ swap: $8/9 \neq 1/2$) in `ErrataCounterexamples.lean`.
- **Formalized statement**: `det_kwSquareBlock` and `det_kwSquareBlock_neg_exp` in `CombinatorialApproach.lean`.

### 2. Section 2, line 585: Potts–Ward all-plus partition formula

- **Compiled source (`arXiv:2504.09661v1`)**: `main_ising.tex`, line 585 (equation `eq:Zmn`).
- **Note**: Line 585 prints the four-determinant identity $Z_{m,n} = \frac{1}{2}(\sqrt{P_1} + \sqrt{P_2} + \sqrt{P_3} + \sqrt{P_4})$ with $+1$ in front of $\sqrt{P_1}$ regardless of temperature. As Kaufman's exact expression shows, the sign of $\prod_{r=0}^{n-1} \sinh(m \gamma_{2r}/2)$ is governed by $\gamma_0 = 2(H' - H^*)$ (where $H^* = \operatorname{dualCoupling}(H)$), so in the high-temperature regime $H' < H^*$ the $\sqrt{P_1}$ term enters with sign $-1$: $Z_{m,n} = \frac{1}{2}(\operatorname{sgn}(H' - H^*)\sqrt{P_1} + \sqrt{P_2} + \sqrt{P_3} + \sqrt{P_4})$. Thus `kaufmanPartition_eq_pottsWard` requires non-negativity of $\gamma$, whereas `kaufmanPartition_eq_pottsWard_signed` and `torusPartition_eq_pottsWard` cover both sides of $T_c$ without sign assumptions.
- **Counterexample**: `erratum_sec2_L585_pottsWard_allPlus` (at positive isotropic high-temperature couplings $H' = H = 1/4$ on the $1 \times 1$ torus, where $H' < H^*$ and $P_1 = 4(1 - \sinh(1/2))^2 > 0$) in `ErrataCounterexamples.lean`.
- **Formalized & amended statements**: `kaufmanPartition_eq_pottsWard_signed`, `kaufmanPartition_eq_pottsWard`, and `torusPartition_eq_pottsWard` in `CombinatorialApproach.lean`.

### 3. Section 2, lines 750–759: $6\times 6$ triangular-lattice Potts–Ward matrix and determinant

- **Compiled source (`arXiv:2504.09661v1`)**: `main_ising.tex`, lines 750–759.
- **Note**: In the $6\times 6$ Fourier block printed at lines 750–757, entry $(2,4)$ (line 752) omits the factor $y$ (printing $\alpha \zeta$ instead of $\alpha y \zeta$) and entry $(6,3)$ (line 756) omits $\bar{\alpha}$ (printing $y \zeta^{-1}$ instead of $\bar{\alpha} y \zeta^{-1}$). In the expanded determinant at lines 758–759, the linear coefficients of $(\chi+\chi^{-1}), (\zeta+\zeta^{-1}), (\chi\zeta+\chi^{-1}\zeta^{-1})$ are printed with quadratic factors $y^2, x^2, z^2$ instead of linear factors $x, y, z$ (e.g. $x(1-y^2)(1-z^2)$ etc.).
- **Counterexamples**: `erratum_sec2_L750_kwTriangularBlock_matrix`, `erratum_sec2_L758_kwTriangularBlock_det`, and `erratum_sec2_L758_triangularIntegrandTanh` (at $x = 1/2, y = 1/3, z = 1/4, \chi = \zeta = 1$) in `ErrataCounterexamples.lean`.
- **Formalized statement**: `det_kwTriangularBlock` and `det_kwTriangularMatrix` in `CombinatorialApproach.lean`.

### 4. Section 3.5, line 1979: antiperiodic eigenvalues of $H_N^-$

- **Compiled source (`arXiv:2504.09661v1`)**: `main_ising.tex`, line 1979.
- **Note**: The eigenvalues of the $N\times N$ antiperiodic shift matrix $H_N^-$ (satisfying $(H_N^-)^N = -I$) are printed as $e^{2\pi i (n+1)/N}$ instead of $e^{i\pi (2n-1)/N}$ (the half-integer roots of $-1$, which are then used in line 2047). Every $e^{2\pi i(n+1)/N}$ has $N$-th power $+1 \neq -1$ and therefore cannot be an eigenvalue of $H_N^-$.
- **Counterexample**: `erratum_sec3_L1979_antiperiodic_eigenvalue` (proving for every $N \ge 1$ and $n \in \mathbb{Z}$ that the only eigenvector of $H_N^-$ with eigenvalue $e^{2\pi i(n+1)/N}$ is the zero vector) in `ErrataCounterexamples.lean`.
- **Formalized statement**: `kasteleynDFT_diag_shift` in `KasteleynEvaluation.lean`.

### 5. Section 4, line 2452: trigonometric `\cos(2 L_3)` printed for hyperbolic `\cosh(2 L_3)`

- **Compiled source (`arXiv:2504.09661v1`)**: `main_ising.tex`, line 2452 (equation `identity`).
- **Note**: The hyperbolic star–triangle identity prints $\cos(2 L_3)$ instead of $\cosh(2 L_3)$. Because $\cos(2 L_3) \le 1 < \cosh(2 L_3)$ whenever $L_3 \neq 0$, the printed identity fails for all positive couplings $L_1, L_2, L_3 > 0$.
- **Counterexample**: `erratum_sec4_L2452_starTriangle_cos` in `ErrataCounterexamples.lean`.
- **Formalized statement**: `starTriangle_cosh_sinh_identity` in `StarTriangle.lean`.

### 6. Section 4, lines 2599–2605: argument `2x` inside `\sinh^2` in Baxter–Enting integrals $A(K,k), B(K,k)$

- **Compiled source (`arXiv:2504.09661v1`)**: `main_ising.tex`, lines 2599–2605 (equation `integrals`).
- **Note**: The integral representations of $A(K, k)$ and $B(K, k)$ over $x \in [0, 2K]$ print $\sinh^2(2x)$ in the denominator radical $\sqrt{1 + k^2 \sinh^2(2x)}$ instead of $\sinh^2(x)$. Differentiating with respect to $K$ then produces $\sinh(4K)$ rather than the $\sinh(2K)$ required by eq. `fprime` (line 2591) and used in line 2859.
- **Counterexamples**: `erratum_sec4_L2601_baxterA_printed_deriv` and `erratum_sec4_L2604_baxterB_printed_deriv` (for all $K > 0, k \neq 0$) in `ErrataCounterexamples.lean`.
- **Amended statements**: `hasDerivAt_baxterA_K`, `hasDerivAt_baxterB_K`, `baxterA_eq_legendreF_lowTemp`, and `baxterB_eq_legendre_lowTemp` in `StarTriangleElliptic.lean`.

### 7. Section 4, line 2788: `a'(k)` printed for `a(k)` in the coupled ODE system

- **Compiled source (`arXiv:2504.09661v1`)**: `main_ising.tex`, line 2788.
- **Note**: Line 2788 prints $a'(k) = k b'(k) + (1+k^2) c(k)$ instead of $a(k) = k b'(k) + (1+k^2) c(k)$. On the low-temperature Baxter–Enting solution $a(k) = \frac{2}{\pi} E(k)$, $b(k) = \frac{2}{\pi}(1-k^2)K(k)$ for $k \in (0, 1)$, one has $a'(k) < 0 < a(k)$, so the printed equation fails on all of $(0, 1)$.
- **Counterexample**: `erratum_sec4_L2788_ode_a_prime` in `ErrataCounterexamples.lean`.
- **Amended statements**: `ode_elimination_legendre` and `ode_elimination_sturm_liouville` in `StarTriangleElliptic.lean`.

### 8. Section 5, lines 3686–3701: Samuel $4\times 4$ matrix entries and monomer sign

- **Compiled source (`arXiv:2504.09661v1`)**: `main_ising.tex`, lines 3686–3701.
- **Note**:
  1. The $4\times 4$ matrix printed at lines 3686–3691 has sign discrepancies relative to the skew-symmetric action, so its determinant disagrees both with the Berezin-integral determinant (line 3695, formalized identically for all corner weights $(a_1, a_2, a_3, a_4)$ as `det_samuelBipartiteMat`) and with `fermionicDet` (line 3701) at Ising weights ($a_i = -1$).
  2. Substituting $b_h = b_v = -1$ (as printed at lines 3639 and 3699) yields $h_s = -1 - z_h e^{i p_x}$ rather than $1 - z_h e^{i p_x}$ (line 3701), changing the sign of the cosine terms in the determinant.
- **Counterexamples**: `erratum_sec5_L3686_samuelPrintedMat_det`, `erratum_sec5_L3686_samuelPrintedMat_general`, and `erratum_sec5_L3699_samuel_ising_sign` in `ErrataCounterexamples.lean`.
- **Formalized & amended statements**: `grassmannInt_samuelMomentumAction`, `det_samuelBipartiteMat`, `det_samuelMat_ising_neg`, and `det_samuelBipartiteMat_ising_neg` in `FermionicFormulation.lean`.

### 9. Section 6, lines 4070–4084: conjugation order in spinor homomorphism (`homS`)

- **Compiled source (`arXiv:2504.09661v1`)**: `main_ising.tex`, lines 4070–4084 (equation `homS`).
- **Note**: Under the forward conjugation convention $\Gamma_k^* = S(O)\Gamma_k S(O)^{-1} = \sum_j O_{kj}\Gamma_j$ written at line 4070, composing two lifts gives $(S(O)S(O'))\Gamma_k(S(O)S(O'))^{-1} = \sum_i (O' O)_{ki}\Gamma_i$ (reversed order) rather than $(O O')_{ki}$ as written at lines 4074 and 4083–4084. Using Kaufman's inverse conjugation $S(O)^{-1}\Gamma_k S(O) = \sum_j O_{kj}\Gamma_j$ (as used in lines 4369–4380) yields the covariant composition $S(O)S(O') \propto S(O O')$.
- **Counterexample**: `erratum_sec6_L4074_spinLift_order_reversal` (on `QubitSpace 2` with two non-commuting $\pi/2$ plane rotations in $SO(4)$) in `ErrataCounterexamples.lean`.
- **Formalized statement**: `IsKaufmanSpinLift.mul` in `KaufmanSpinor.lean`.

### 10. Section 7, line 5165: factor `i/4` instead of `i` in `so(2n, ℂ)` commutator derivation

- **Compiled source (`arXiv:2504.09661v1`)**: `main_ising.tex`, line 5165.
- **Note**: In the derivation of $[J^\pm_{\alpha\beta}, J^\pm_{\gamma\delta}]$, line 5165 prints an overall factor of $\frac{i}{4}$ instead of $i$, contradicting the correct commutation relation stated at line 5123.
- **Counterexample**: `commutator_kastJProj_quarter_erratum` (concrete witness on `QubitSpace 2`) in `KasteningAlgebra.lean`.
- **Formalized statement**: `commutator_kastJProj` in `KasteningAlgebra.lean`.

### 11. Section 8, line 6113: commutator printed instead of anticommutator for fermionic CAR

- **Compiled source (`arXiv:2504.09661v1`)**: `main_ising.tex`, line 6113 (see also line 6108, which omits the normalization factor $1/\sqrt{2}$ in $c_k^\dagger = \frac{1}{\sqrt{2}} \sum_x \gamma_x v_x^{(k)}$).
- **Note**: Line 6113 prints the commutator $[c_k, c_{k'}^\dagger] = \delta_{kk'}$ instead of the canonical anticommutator $\{c_k, c_{k'}^\dagger\} = \delta_{kk'}$. In any finite-dimensional complex matrix algebra of positive dimension, $[A, B] = I$ is impossible because $\operatorname{Tr}([A, B]) = 0 \neq \operatorname{Tr}(I)$.
- **Counterexamples**: `erratum_sec8_L6113_fermion_commutator` and `erratum_sec8_L6113_matrix_commutator_ne_one` in `ErrataCounterexamples.lean`, and `fermion_commutator_counterexample` in `DiracAlgebraLimit.lean`.
- **Formalized statement**: `vergelesFermion_isCAR` in `DiracAlgebraLimit.lean`.

### 12. Section 8, lines 6331, 6353, and 6357: factorization of $\eta_{p,q}$ and compensating factors of $2$

- **Compiled source (`arXiv:2504.09661v1`)**: `main_ising.tex`, lines 6331, 6353, and 6357.
- **Note**:
  1. Line 6331 prints an extraneous $e^{-iq}$ factor in the numerator of $\beta_p = \frac{\sin(2\psi)}{2 - \sin(2\psi)e^{-ip}}$ (inconsistent with line 6329).
  2. Line 6353 prints $2 - 4\sin\psi\cos\psi(\cos p + \cos q)$ instead of $\eta_{p,q} + \overline{\eta_{p,q}} = 2 - 2\sin\psi\cos\psi(\cos p + \cos q)$ (line 6370), while line 6357 states $\sin(2\psi) = \sinh(2\theta)/\cosh^2(2\theta)$ omitting a factor of $2$ (the true identity is $\sin(2\psi) = 2\sinh(2\theta)/\cosh^2(2\theta)$). The two factor-of-$2$ errors cancel each other in line 6354, yielding the correct Onsager free energy.
- **Counterexamples**: `erratum_sec8_L6331_beta_factorization`, `erratum_sec8_L6357_sin_two_psi`, and `erratum_sec8_L6353_eta_add_conj` in `ErrataCounterexamples.lean`.
- **Amended statements**: `vergelesEta_factorization`, `sin_two_vergelesPsi`, `vergelesFreeEnergy_eq_onsagerFreeEnergy`, and `vergelesFreeEnergy_tanh_form` in `DiracAlgebra.lean` and `DiracAlgebraLimit.lean`.

### 13. Minor typographical and notational normalizations (Sections 2, 3, 5, 7, 8)

- **Section 2 (line 205, eq. 260)**: `main_ising.tex` prints $\tan H'$ at line 205 and $\sin 2H'$ in eq. 260 for $\tanh H'$ and $\sinh 2H'$; formalized with the hyperbolic functions in `onsagerCoshGamma` and `onsagerCoshGamma_eq_tanh` (`CombinatorialApproach.lean`).
- **Section 3 (line 885)**: `main_ising.tex` prints $p = (j-1)M + 1$ for $p = (j-1)M + i$ in the lattice site bijection; normalized in `gridIndexEquiv`.
- **Section 5 (lines 3075–3078, 3286/3361–3364, 3488/3500, 3533/3538–3539)**: minor typographical and sign/index normalizations in the Grassmann/Berezin Gaussian formulas (lines 3075–3078, `FermionicFormulationGrassmann.lean`), Plechko mirror-ordering and local vertex equations (lines 3286, 3361–3364, 3488, 3500, `FermionicFormulationPlechko.lean`), and 2D discrete Fourier orthogonality and horizontal Bloch-wall phase (lines 3533, 3538–3539, formalized in `fourierPhase_orthog_sub` and `fourier_blochHoriz` in `FermionicFormulation.lean`).
- **Section 7 (line 5198)**: `main_ising.tex` omits the factor $2b$ in the sector-projected formula; restored in `KasteningAlgebra.lean`.
- **Section 8 (lines 5815, 6108)**: eq. (5815) omits $\sum_{\{\sigma\}}$ and prints $(\cosh^2\theta)^{(M-1)(N-1)/2}$ instead of $(\cosh^2\theta)^{(M-1)(N-1)}$ (corrected by eq. 5848, formalized in `openLatticePartition_eq_cosh_sq_prod` in `DiracAlgebra.lean`), and line 6108 omits $1/\sqrt{2}$ in $c_k^\dagger = \frac{1}{\sqrt{2}} \sum_x \gamma_x v_x^{(k)}$ (restored in `vergelesFermionCreate` in `DiracAlgebraLimit.lean`).

## Source & Attribution

- **Title**: *Ising 100: review of solutions*
- **Author(s)**: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci, Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu, Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin, Yunus Emre Yıldırım, Reyhan Yumuşak
- **Copyright**: Copyright © 2025 Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci, Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu, Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin, Yunus Emre Yıldırım, Reyhan Yumuşak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.09661 (`arXiv:2504.09661v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Verification scope:** Every theorem in `Papers.arxiv_2504_09661` is proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- **Canonical carriers:** Built directly on `ProbabilityTheory.isingSpin` / `isingHamiltonian` / `isingPartition`, `Matrix.IsAlternating.pfaffian`, `TauCeti.PerfectMatching`, `TauCeti.Real.legendreK` / `legendreEc`, `CliffordAlgebra.berezinIntegral`, `QuantumInformation.QubitSpace` / Pauli operators, `NormedSpace.exp`, and `ProbabilityTheory.tendsto_riemannSum_rect_of_shift`.
- **Source discrepancies:** Compiled-source typographical and algebraic discrepancies found in `arXiv:2504.09661v1` are amended to the mathematically valid statements in the section modules and documented with compiling counterexamples in `## Formalization Notes` and `Papers/arxiv_2504_09661/ErrataCounterexamples.lean`.

## Section-to-Module Mapping

| Source Section (`main_ising.tex`, `arXiv:2504.09661v1`) | Lean 4 Module(s) | Key Formalized Results |
|---|---|---|
| Shared lattice foundations & Onsager integral identities | `LatticeIsing.lean`, `OnsagerIdentities.lean` | Open/closed 1D chains and 2D torus Ising partition functions (`chainClosedPartition_eq_isingPartition`, `torusPartition_eq_isingPartition`), van der Waerden high-temperature polygon expansion (`torusPartition_highTemp_expansion`), Kramers–Wannier duality (`dualCoupling`, `criticalCoupling`, `tanh_criticalCoupling`), Onsager free-energy integral equivalence (`onsagerFreeEnergy_eq_tanh`), Chebyshev products (`prod_cosh_sub_cos_even`, `prod_cosh_sub_cos_odd`). |
| **Section 2**: Combinatorial Approach (Kac–Ward, Potts–Ward, triangular lattice) | `CombinatorialApproach.lean` | Kaufman $2\times 2$ pair-matrix trace (`trace_prod_kaufmanPairMat_eq_spinSum`), Kac–Ward loop cancellation (`kwCycleV_cancel`, `kwCycleF_cancel`), $4\times 4$ square-lattice block determinant (`det_kwSquareBlock`), $4mn \times 4mn$ block-circulant determinant (`det_kwSquareMatrix`), Potts–Ward 4-sector identity matching Kaufman's partition function (`kaufmanPartition_eq_pottsWard_signed`, `kaufmanPartition_eq_pottsWard`, and signed both-sides-of-$T_c$ identity `torusPartition_eq_pottsWard`), $6\times 6$ triangular-lattice block determinant (`det_kwTriangularBlock`, `det_kwTriangularMatrix`), triangular thermodynamic limit (`tendsto_triangularFreeEnergy_det`). |
| **Section 3**: Kasteleyn's Dimer Method and Pfaffian Technique | `KasteleynTheorems.lean`, `KasteleynLattice.lean`, `KasteleynCrossings.lean`, `KasteleynSignFormula.lean`, `KasteleynPartition.lean`, `KasteleynEvaluation.lean`, `KasteleynCriticalLimit.lean`, `KasteleynIsingPartition.lean` | Hafnian/Pfaffian perfect-matching expansions (`pfaffian_eq_sum_perfectMatching`, `matchingSign_eq_neg_one_pow_crossings`), Kasteleyn Theorems A, A', B (`kasteleyn_theorem_B`, `kasteleyn_theorem_B_grid` on the planar grid interior `planarCycleInterior` from planar lattice-matching and transition-cycle hypotheses alone, plus `kasteleyn_theorem_B_nonvacuous` and `theoremb_odd_interior_not_transitionCycle`), C, D, E, unconditional lattice sign formula (`lattice_termSign_eq`), free/cylindrical/toroidal 4-Pfaffian Arf theorem (`freeDimerPartition_eq_pfaffian`, `cylDimerPartition_eq_pfaffian`, `toroidalDimer_eq_half_four_pfaffians`), free-BC sine diagonalization and dimer free energy (`det_kasteleynFreeMatrix`, `tendsto_freeDimerFreeEnergy`), Fisher 6-site to $4\times 4$ Schur reduction (`card_fisherInternalMatchings_of_isClosedPolygon`, `det_fisher6_eq_det_fisher4`), global Fisher 6-site Ising dimer bijection and Hafnian (`fisher6PolygonEquiv`, `torusPartition_eq_fisher6DimerPartition`, `torusPartition_eq_fisher6Hafnian`), exact four-determinant Pfaffian partition identity (`torusPartition_eq_kasteleyn_four_sqrt_det`), finite-torus squeeze bounds (`torusPartition_kasteleyn_bounds`), and unconditional toroidal Ising Onsager free-energy limit for all $K_1 \ge 0, K_2 > 0$ including criticality (`det_kasteleynIsingMat`, `tendsto_sector_freeEnergy_kaufman`, `tendsto_torusFreeEnergy_kasteleyn`, `tendsto_torusFreeEnergy_kasteleyn_tanh`). |
| **Section 4**: Solution via Star–Triangle Relation (Baxter–Enting) | `StarTriangle.lean`, `StarTriangleElliptic.lean` | Star–triangle relation (`starWeight_eq_triangleWeight`), honeycomb–triangular partition equivalence (`honeycombPartition_eq_triangularPartition`), Kagome Yang–Baxter relation (`kagome_yang_baxter`), local correlation identity (`baxter_enting_local_correlation`), Baxter–Enting functional equation (`baxter_enting_functional_eq`), elliptic integral ODE elimination (`ode_elimination_legendre`, `ode_elimination_sturm_liouville`), low- and high-temperature Legendre $K(k), E(k)$ solutions (`baxterA_eq_legendreF_lowTemp`, `baxterB_eq_legendre_lowTemp`, `baxterA_eq_legendreF_highTemp`, `baxterB_eq_legendre_highTemp`), Landen unification (`baxterAUnified_eq_low`, `baxterAUnified_eq_high`), and logarithmic criticality (`tendsto_baxterBUnified_singularity`). |
| **Section 5**: Fermionic Formulation (Grassmann, Plechko, Samuel) | `FermionicFormulationGrassmann.lean`, `FermionicFormulationPlechko.lean`, `FermionicFormulation.lean` | Grassmann/Berezin Gaussian integral (`grassmannInt_gaussian_eq_det`, `grassmannInt_pfaffian`), Plechko bond factorization and mirror ordering, 1D ring fermionization, Samuel local vertex Pfaffian (`grassmannInt_samuelLocalAction`), 2D Fourier decoupling (`fourier_blochHoriz`, `fourier_blochVert`), Samuel $4\times 4$ determinant (`det_samuelMat_ising_neg`, `det_samuelBipartiteMat_ising_neg`), and high- and low-temperature Onsager limits (`tendsto_fermionicFreeEnergy`, `tendsto_fermionicFreeEnergy_lowTemp`). |
| **Section 6**: Partition Function Evaluated by Spinor Analysis (Kaufman) | `KaufmanSpinor.lean`, `KaufmanSpinorBlocks.lean`, `KaufmanSpinorOrthog.lean`, `KaufmanSpinorSectors.lean`, `KaufmanSpinorSpectrum.lean` | Transfer matrix $V = V_b V_a$ (`trace_kaufmanTransfer_pow_eq_torusPartition`), Jordan–Wigner Clifford generators `kaufmanGamma` (`kaufmanGamma_anticomm`), spin representation and plane rotations (`IsKaufmanSpinLift`, `kaufmanPlaneRot`), $2n \times 2n$ orthogonal transfer blocks and sector diagonalization, $\det = 1$ spinor-lift characterization (`det_kaufmanOrthogParam`), exact finite-torus Kaufman partition function (`torusPartition_eq_kaufman`), critical point (`kaufmanGammaAngle_zero_eq_zero_iff`), and degeneracy ratio (`tendsto_kaufmanDegeneracyEta`). |
| **Section 7**: Simplifying Kaufman's Solution (Kastening) | `KasteningAlgebra.lean`, `KasteningBlocks.lean`, `KasteningSimplification.lean`, `KasteningDiagonalization.lean`, `KasteningPartition.lean` | Sector-projected `so(2n, ℂ) ⊕ so(2n, ℂ)` generators $J^\pm_{\alpha\beta}$ (`commutator_kastJProj`, `commutator_kastJProj_pos_neg`), fundamental $2n \times 2n$ representation `fundJ` and block-circulant matrices $\mathcal{V}^\pm$ (`kastCalV_block`, `isKaufmanSpinLift_kastVUnproj`), $2\times 2$ Hermitian block $M_k$ (`det_kastMk`, `trace_kastMk`), $\gamma_k$ derivative and ordering (`hasDerivAt_kastGammaCont`, `kastGamma_strict_ordering`), explicit $R_\pm$, $R_X$, real orthogonal $\mathcal{S}_\pm \in SO(2n, \mathbb{R})$ (`det_kastSParam`, `kastS_conj_kastCalV`), spinor diagonalization `exists_kastSpinDiag`, $R_Y$ transformation (`kastRY_conj_pauliXOp`), and exact 2D torus partition function (`torusPartition_eq_kastening`). |
| **Section 8**: Solution of the Ising Model via Dirac Algebra (Vergeles) | `DiracAlgebra.lean`, `DiracAlgebraLimit.lean` | Open-boundary 2D high-temperature expansion (`openLatticePartition_highTemp_expansion`), Clifford–Dirac 2- and 4-point traces (`trace_kaufmanGamma_mul`, `trace_kaufmanGamma_mul_four`), unit-plaquette and Fig. 3 loop contractions, exact finite-lattice trace theorem (`openLatticePartition_eq_trace_vergelesOrderedProd`), orthogonal rotation conjugation (`vergelesSpinGen_exp_conj`), all-orders fermionic trace formula (`trace_exp_fermion_log_rho`), single-row conjugation and unitary Fourier block (`vergelesRowBlock_unitary`), 2D eigenvalue $\rho_{p,q} = \eta_{p,q}/\overline{\eta_{p,q}}$ (`vergelesRho_eq_eta_div_conj`), vanishing of $\iint \ln|\eta_{p,q}|$ (`doubleIntegral_log_norm_vergelesEta_eq_zero`), reduction to Onsager free energy (`vergelesFreeEnergy_eq_onsagerFreeEnergy`, `vergelesFreeEnergy_tanh_form`), and critical temperature (`tanh_criticalCoupling_eq_vergeles`). |
| **Appendices 1 & 2**: One-Dimensional Ising Model (Marchi–Vila recursive & Wang et al. inductive) | `OneDimIsing.lean` | Recursive 1D chain partition function with external field (Marchi–Vila), inductive transfer-matrix construction (Wang et al.), closed-form eigenvalues, free energy, and zero-field / thermodynamic limits. |
| Formalization notes counterexamples | `ErrataCounterexamples.lean` | Compiling counterexamples on genuine carriers for each verified discrepancy in `arXiv:2504.09661v1`. |
