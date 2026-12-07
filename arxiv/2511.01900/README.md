# Dirac - von Neumann Axioms in the Setting of Continuous Model Theory

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Boris Zilber,
> *Dirac - von Neumann axioms in the setting of Continuous Model Theory*,
> `arXiv:2511.01900` (staged LaTeX source in `afterDaxioms.tex`).

## Formalization Notes

The notes below record compiled mathematical statement discrepancies found while formalizing
Boris Zilber, *Dirac - von Neumann axioms in the setting of Continuous Model Theory*,
`arXiv:2511.01900` (`afterDaxioms.tex`, compiled lines 1–1038).
Each item below identifies the exact compiled location, summarizes the mathematical discrepancy
under the source assumptions, and points to both a compiling counterexample and the corresponding
amended theorem in `Papers/arxiv_2511_01900/`.

1. **Norm identity in Axiom 1 (`afterDaxioms.tex`, Section 2, line 174)**
   - **Source statement**: Writes $||\psi|| = |\langle\psi|\psi\rangle|$ for a generic vector
     $|\psi\rangle \in \mathcal{H}$, omitting the exponent $2$ on $||\psi||$.
   - **Counterexample and formalization**: `Papers.arxiv_2511_01900.exists_norm_ne_norm_inner_self`
     (in `DiracCalculus.lean`) exhibits $\psi = 2 \in \mathbb{C}$ with $\|\psi\| = 2 \ne 4 =
     |\langle\psi|\psi\rangle|$, while `norm_sq_eq_norm_inner_self` proves
     $\|\psi\|^2 = |\langle\psi|\psi\rangle|$ (agreeing with $\|\psi\| = |\langle\psi|\psi\rangle|$
     for unit states in `norm_eq_norm_inner_self_of_isQuantumState`).

2. **Free-particle propagator exponent (`afterDaxioms.tex`, Section 3, lines 330–331)**
   - **Source statement**: Writes $\langle x | K^t | x_0 \rangle = \frac{1}{\sqrt{2\pi i t}}
     \exp\!\left(\frac{i(x - x_0^2)}{2t}\right)$ instead of
     $\frac{i(x - x_0)^2}{2t}$ (as obtained from completing the square on line 329).
   - **Counterexample and formalization**: `Papers.arxiv_2511_01900.freePropagatorKernel_ne_unparenthesized`
     (`DiracCalculus.lean`) proves that at $t = 1, x = 1, x_0 = 2$ the corrected kernel
     `freePropagatorKernel 1 1 2` (derived from `tendsto_freePropagator_integral`) differs from
     the unparenthesized expression with $1 - 2^2$.

3. **Fresnel phase signs and Gaussian completion exponent (`afterDaxioms.tex`, Section 3 `\label{GaussIntegral}` line 339; Section 5 `\label{GLemma}` lines 832 and 862)**
   - **Source statement**:
     - Line 339 writes
       $\int_{\mathbb{R}} e^{\pi i(a x^2 + 2 b x)}\,dx =
       e^{-\pi i / 4} \sqrt{\frac{1}{a}}\, e^{-\pi i b^2 / a}$ for $a > 0$, using $e^{-\pi i/4}$
       in place of $e^{+\pi i / 4}$.
     - Lines 832 and 862 write
       $\frac{1}{\sqrt{n}}\sum_{-n/(2a) \le k < n/(2a)} e^{-\pi i (a k^2 + 2 k b(\bar{p})) / n} =
       \sqrt{\frac{1}{a}}\, e^{\pi i / 4}\, e^{-\pi i b(\bar{p})^2 / (a n)}$, reversing the signs in
       both $e^{-\pi i / 4}$ and $e^{+\pi i b(\bar{p})^2 / (a n)}$ (for example, line 861 factors out
       $e^{+i\pi b(\bar{p})^2/(a n)}$ while line 862 prints $e^{-\pi i b(\bar{p})^2/(a n)}$ in the
       statement).
   - **Counterexample and formalization**:
     - `not_tendsto_fresnelGaussian_neg_phase` (`DiracCalculus.lean`) refutes the $e^{-\pi i / 4}$
       limit at $a = 1, b = 0$; `tendsto_fresnelGaussian_pos`, `tendsto_fresnelGaussian_neg_half`,
       and `tendsto_fresnelGaussian_ne_zero` give the exact improper limits.
     - `singlePeriodGaussSum_ne_pos_phase` (at $b = 0$) and `singlePeriodGaussSum_ne_neg_b_sq_phase`
       (at $A = 1, D = 1, n = 4, M = 2, B = 1$) in `GaussSummation.lean` refute the reversed
       signs in `\label{GLemma}`, repaired in `singlePeriodGaussSum_Ico_eq_of_dvd` and
       `singlePeriodGaussSum_Ioc_eq_of_dvd`.

4. **Time-evolution transition amplitude modulus (`afterDaxioms.tex`, Section 3, line 387)**
   - **Source statement**: States that the probability amplitude $\langle \phi_{t_0} | \phi_t \rangle$
     for $\phi_t = \exp(-i H (t - t_0)/\hbar)\phi_{t_0}$ is a complex number of modulus $1$.
   - **Counterexample and formalization**: `Papers.arxiv_2511_01900.exists_norm_inner_unitaryEvolution_ne_one`
     (`DiracCalculus.lean`) exhibits a rank-one self-adjoint Hamiltonian and unit state $\psi_0$ on
     $\mathbb{C}^2$ with $\langle \psi_0 | K^{\pi} \psi_0 \rangle = 0$ (modulus $0 \ne 1$);
     `norm_inner_unitaryEvolution_le_one` establishes the valid Cauchy–Schwarz bound $|\langle
     \psi_0 | K^t \psi_0 \rangle| \le 1$.

5. **Pointwise vs. $L^2$ injectivity of box-extended predicates (`afterDaxioms.tex`, Section 4, lines 524–541)**
   - **Source statement**: Defines $\Phi_n$ as finite linear combinations of zero-extended
     box-Lipschitz functions $\psi'$ and writes $\Phi_n \subset \mathcal{H} \subset \Phi_n^*$
     without quotienting almost everywhere or enforcing global continuity.
   - **Counterexample and formalization**: `Papers.arxiv_2511_01900.exists_zero_norm_nonzero_testSubmodule`
     (`RiggedHilbert.lean`) constructs $\mathbf{1}_{[0,1]} - \mathbf{1}_{[0,1/2]} -
     \mathbf{1}_{[1/2,1]} \in \mathrm{testSubmodule}\ 1$, which is $-1 \ne 0$ at $x = 1/2$ yet
     maps to $0 \in L^2(\mathbb{R})$. `injective_contTestToLp` (`Universe.lean`) proves
     injectivity on continuous compactly supported test functions `contTestSubmodule r`.

6. **Domain closure of generalized integral kernel operators (`afterDaxioms.tex`, Section 4, lines 624–627)**
   - **Source statement**: States that for any generalized continuous predicate
     $\kappa : \mathbb{U}^2 \to \mathbb{C}$ and any $\psi \in \Phi_n$, the integral transform
     $L_\kappa \psi(z, \bar{y}) = \mathrm{E}_x(\kappa(z, x)\psi(x, \bar{y}))$ maps $\Phi_n \to
     \Phi_n$.
   - **Counterexample and formalization**: `Papers.arxiv_2511_01900.exists_contKernelApply_not_mem_testSubmodule`
     (`Operators.lean`) takes the generalized predicate $\kappa \equiv 1$ and a nonnegative tent
     function $\psi \in \mathrm{contTestSubmodule}\ 1$: $L_1 \psi$ is a nonzero constant, hence not
     in $L^2(\mathbb{R})$ and outside $\mathrm{testSubmodule}\ 1$. `contKernelApply_mem_contTestSubmodule`
     proves closure when $\kappa$ itself has compactly supported Lipschitz profile.

7. **Weyl dual actions on momentum states and coprimality in discrete Fourier inversion (`afterDaxioms.tex`, Section 4, lines 662 and 671)**
   - **Source statements**:
     - Line 662 writes $\mathrm{V} : v[p] \mapsto e^{-i \nu p \mathbf{h}} v[p]$ and
       $\mathrm{U} : v[p] \mapsto v[p - 1]$ on both $\mathbb{U}(\infty)$ ($\nu = 1, \mathbf{h} =
       \hbar$) and $\mathbb{U}(\mathfrak{n})$ ($\nu = 2\pi/\mathfrak{n}, \mathbf{h} = h_\mathfrak{n}$),
       while `\label{FourierF}` (line 671) defines $\mathbf{v}[p](r) = \frac{1}{\sqrt{n}}
       e^{2\pi i h_n r p / n}$.
     - Line 671 asserts discrete Fourier inversion between $\mathbf{v}[p]$ and
       $\mathbf{u}[r]$ for arbitrary integer step parameter $h_n$ without assuming $\gcd(|h_n|, n) = 1$.
   - **Counterexamples & repairs** (`WeylOperators.lean`):
     - On $\mathbb{U}(\infty)$, `contWeylVFun_momentumPred` and `contWeylUFun_momentumPred` prove
       $\mathrm{V}_\hbar v[p] = e^{-i p} v[p]$ (not $e^{-i p \hbar} v[p]$) and $\mathrm{U} v[p] =
       v[p + \hbar]$ (not $v[p - 1]$), refuted by `exists_contWeylVFun_momentumPred_ne` ($\hbar = 2,
       p = \pi/2$) and `exists_contWeylUFun_momentumPred_ne` ($\hbar = 1, p = 0$).
     - On $\mathbb{U}(n)$ with $m = 1$, `discWeylU_discMomentumVec_ne_sub_one` refutes the $p - 1$
       shift at $n = 4, p = 0$, while `discWeylU_discMomentumVec` proves the $+1 \pmod n$ shift.
     - With `\label{FourierF}` scaling $m = h_n$, `discWeylV_discMomentumVec` yields phase
       $e^{-2\pi i h_n^2 p / n}$ rather than line 662's $e^{-2\pi i h_n p / n}$
       (`exists_discWeylV_discMomentumVec_ne_line662` at $n = 5, h_n = 2, p = 1$), and for
       $\gcd(|h_n|, n) = 1$, `discWeylU_discMomentumVec_coprime` shifts $p \mapsto p + h_n^{-1}
       \pmod n$ (`exists_discWeylU_discMomentumVec_ne_shift_one` at $n = 5, h_n = 2, p = 0$ shifts
       by $-2 \not\equiv \pm 1 \pmod 5$).
     - `not_disc_fourier_inversion_four_two` shows discrete Fourier inversion fails at $n = 4,
       h_n = 2$, while `disc_fourier_inversion` proves exact inversion whenever $\gcd(|h|, n) = 1$.

8. **Discrete Weyl $\mathrm{U}$ modulation parameter $\nu$ and ultraproduct scaling for $h_n$ (`afterDaxioms.tex`, Section 4, lines 636–649 and 749–780)**
   - **Source statements**:
     - Line 641 sets $\nu = 2\pi / \mathfrak{n}$ in $\mathrm{U}: \mathbf{u}[r] \mapsto e^{i r \nu}
       \mathbf{u}[r]$ (`discWeylU`) while claiming compatibility with $\mathrm{U} \psi(x) =
       e^{i x}\psi(x)$ in the ultraproduct limit (Theorem 1, lines 750 and 779).
     - Line 646 writes $\lim_{n \to \infty} h_n / \sqrt{n} = \hbar$, whereas the lattice metric step
       is $\mathrm{dx}_n = \sqrt{2\pi / n}$.
     - Line 749 writes $\lim_{n/\mathcal{D}} h_n / n = \mathbf{h}(\infty)$ instead of
       $\lim_{n/\mathcal{D}} \sqrt{2\pi / n}\, h_n = \mathbf{h}(\infty)$.
   - **Counterexamples & repairs** (`WeylOperators.lean`, `Ultraproduct.lean`, `ContinuousLogic.lean`):
     - Under $\mathrm{dx}_n k_n \to x_0$, $(2\pi/n) k_n = \mathrm{dx}_n (\mathrm{dx}_n k_n) \to 0$,
       so `discWeylU` converges pointwise to the identity operator rather than `contWeylUFun`
       (`tendsto_discWeylU_eq_id`, `exists_tendsto_discWeylU_ne_contWeylU`), and its commutation
       phase $e^{2\pi i h_n / n}$ tends to $1 \ne e^{i\hbar}$ (`tendsto_discWeyl_comm_phase_one`).
       Replacing $\nu$ with $\mathrm{dx}_n = \sqrt{2\pi / n}$ (`discCoordWeylU`) repairs
       Theorem 1 (`tendsto_discCoordWeylU`, `evalDisc` `.weylU`, `clSentence_ultraproduct_approx`)
       and satisfies interior Weyl commutation (`discCoordWeylU_discWeylV_comm_of_support`), while
       failing exact global commutation due to cyclic wraparound
       (`discCoordWeylU_discWeylV_ne_global_comm` on `DiscTestSpace 4`).
     - Under $h_n / \sqrt{n} \to \hbar$, `discWeylV` converges to `contWeylVFun (√(2π) * ħ)` rather
       than `contWeylVFun ħ` (`tendsto_discWeylV_of_div_sqrt_tendsto`,
       `exists_tendsto_div_sqrt_discWeylV_ne_contWeylV`).
     - Whenever $h_n / (n + 1) \to \hbar \in (0, 1/2)$, the cyclic displacement of $0$ diverges to
       $+\infty$ and `discWeylV` evaluates to $0$ on every compactly supported test function at $0$
       (`tendsto_dist_shift_atTop_of_div_tendsto_pos`, `eventually_discWeylV_zero_of_div_tendsto_pos`);
       under $\mathrm{dx}_n \cdot h_n \to \hbar$, `tendsto_discWeylV` and
       `clSentence_ultraproduct_approx` hold.

9. **Single-period vanishing outside $X_a$, linear delta periodicity window, and global quantifier prefactor (`afterDaxioms.tex`, Section 5, lines 833, 836, 866, 904)**
   - **Source statements**:
     - Lines 833 and 866 assert that the single-period Gauss sum over
       $-n/(2a) \le k < n/(2a)$ equals $0$ outside the $d$-dense subset $X_a$.
     - Line 836 asserts the Kronecker delta identity for all $p \in \mathbb{U}(n)$
       without restricting $|p| < n / b$.
     - Line 904 writes $\mathrm{E}^{\mathrm{glob}}_k \psi(k):= \mathrm{st}\!\left(\frac{1}{\sqrt{n}}
       \sum_{-n/(2P) < k \le n/(2P)} \psi(k)\right)$, omitting the factor $\sqrt{2\pi}$ present in
       $\mathrm{dx}_n = \sqrt{2\pi/n}$ (lines 724 and 889).
   - **Counterexample and formalization**:
     - `exists_odd_lattice_norm_singlePeriodGaussSum_ge` and `exists_not_mem_quadDivLocus_norm_ge`
       (`GaussSummation.lean`) prove via Parseval's identity that for $a = 2, n = 4M$, there always
       exists an odd parameter $p \notin X_2$ whose single-period Gauss sum has norm at least
       $1 / \sqrt{2}$; `fullLatticeGaussSum_eq_zero_of_not_dvd` proves vanishing for the full
       $n$-point lattice sum.
     - `linearPeriodSum_ne_zero_at_neg_half` (`GaussSummation.lean`) gives the boundary witness
       $B = 2, D = 1, n = 4, M = 1, p = -2 \ne 0$ where the sum equals $1 \ne 0$;
       `linearPeriodSum_eq_delta` proves the identity under $|p| < 2M = n/b$.
     - `unscaled_globalSum_ne_localQuantifier` (`GaussianQuantifiers.lean`) shows that at
       $\eta = 1, a = 1, b = 0, c = 0$, the $1/\sqrt{n}$-weighted sum yields $e^{-\pi i / 4}$
       rather than $\sqrt{2\pi}\, e^{-\pi i / 4}$; `globalQuantifier_eq_localQuantifier_on_dDense`
       proves equality using the $\mathrm{dx}_n = \sqrt{2\pi/n}$ normalization.

10. **Anharmonic oscillator factors, folding identity, phase sign, and scaling equivalence (`afterDaxioms.tex`, Section 5, lines 936–992)**
    - **Source statements**:
      - Line 936 writes $2\mathfrak{n}$ in the denominator of $\psi(k)$ instead of $\mathfrak{n}$
        (used in lines 947, 957, 969, 970, 975), and lines 967 and 970 contain stray $2\mathfrak{n}$
        / $H2$ factors.
      - Line 957 equates $\sqrt{1/n}\sum_{-n/(2H) \le k < n/(2H)} \psi(k)$ with
        $\sqrt{2/n}\sum_{0 \le k < n/(2H)} \psi(k)$, putting $2$ inside the square root and dropping
        the endpoint/origin term $(\psi(-M) - \psi(0))/\sqrt{n}$.
      - Lines 969–970 omit $\sqrt{2\pi}$ when writing $\mathbf{h}^{1/2}(T_0(\mathbf{h}) +
        T_\phi(\mathbf{h}))$, and line 985 drops norm bars on $T_\phi(\mathbf{h})$ and omits the
        constant prefactor $\pi^2 / 8$.
      - Line 988 asserts $\mathbf{h} \to 0 \iff n / H = O(1)$.
      - Line 992 writes $e^{+\pi i / 4}$ instead of $e^{-\pi i / 4}$ in the asymptotic formula.
    - **Counterexamples & repairs** (`PerturbedGaussian.lean`):
      - `not_anharmonicSum_eq_sqrt_two_div` refutes both $\sqrt{2/n}$ and $2/\sqrt{n}$ folding at
        $n = 4, H = 1, L = 8$, while `anharmonicSum_sub_two_div_sqrt` gives the exact identity.
      - `exists_tendsto_anharmonicPlanck_zero_ratio_atTop` refutes $\mathbf{h} \to 0 \iff
        n/H = O(1)$ via $H_k = k + 1, n_k = 2(k + 1)^2$.
      - `gaussianLeadingSum_ne_pos_phase` refutes $e^{+\pi i / 4}$ for all $n = 2HM$, while
        `gaussianLeadingSum_eq`, `norm_anharmonicRemainder_le`, `anharmonicSum_asymptotic_repr`, and
        `norm_anharmonicRelError_le` give the exact leading term, explicit bound, and asymptotic
        expansion.

11. **Section 3 heuristic Fourier/delta formulas and Etingof anharmonic integral illustration (`afterDaxioms.tex`, Section 3, `\label{Gpx}` line 342, `\label{beyond}` line 347, and `\label{intR}` line 432)**
    - **Source statements**:
      - Line 342 writes $\int_\mathbb{R} e^{-2\pi i b x}\,dx = \delta(b) =
        b^{-1}\delta(0)$.
      - Line 347 (`\label{beyond}`, citing Etingof §2) writes $\int_\mathbb{R}
        e^{i(x^2 + \lambda x^4)/h}\,dx = e^{\pi i / 4}\sqrt{2\pi h}(1 + i\lambda h +
        o(\lambda h))$, omitting the factor $1/2$ in $x^2 / (2h)$.
      - Line 432 writes $\int_\mathbb{R} e^{-2\pi b x}\delta_x:=
        \delta^{\mathrm{Kr}}_{0, b}$, omitting the imaginary unit $i$ in the exponent.
    - **Counterexamples & repairs** (`DiracCalculus.lean`, `Operators.lean`):
      - `not_tendsto_symmIntervalIntegral_exp_two_pi` and `not_tendsto_symmIntervalIntegral_one`
        prove that the symmetric improper integral $\int_{-R}^R e^{-2\pi i b x}\,dx$ diverges for
        every $b \in \mathbb{R}$, and `positionFunctional_ne_smul_zero` /
        `positionFunctional_ne_inv_smul_zero` refute $\langle b| = b^{-1}\langle 0|$ for $b \ne 0$,
        while regularized Fourier inversion holds distributionally on `contTestSubmodule 1`
        (`tendsto_cont_fourier_inversion_gauss`, `positionFunctional_eq_tendsto_sec3MomentumPred`).
      - `tendsto_symmIntervalIntegral_fresnel_one_div` and `fresnel_unperturbed_ne_line347` prove
        that for $h > 0$ at $\lambda = 0$ the line-347 integral evaluates to
        $e^{\pi i / 4}\sqrt{\pi h} \ne e^{\pi i / 4}\sqrt{2\pi h}$.
      - `not_tendsto_symmIntervalIntegral_exp_real` proves exponential divergence of
        $\int_{-R}^R e^{-2\pi b x}\,dx$ for every $b \in \mathbb{R}$ when $i$ is omitted.

12. **Section 5 linear-form `\label{glb}` typography and positive-definite scope of Theorem 2 (`afterDaxioms.tex`, Section 5, `\label{glb}` line 892 and `\label{Thm2}` line 913)**
    - **Source statements**:
      - Line 892 prints `-` in place of `=`, omits the free variable $p$ in the
        discrete exponent (present in `\label{21}`), uses $1/\sqrt{n}$ rather than $\mathrm{dx}_n$,
        and compares with $\int_\mathbb{R} e^{-2\pi i x b}\,dx$.
      - Line 913 states $\mathrm{E}^{\mathrm{glob}}_k \psi(k, \bar{p}) =
        \mathrm{E}^{\mathrm{loc}}_k \psi(k, \bar{p})$ for general Gaussian predicates without
        explicitly requiring positive definiteness ($a > 0$, cf. `\label{Gstates}`, line 789).
    - **Counterexamples & repairs** (`DiracCalculus.lean`, `GaussianQuantifiers.lean`):
      - `not_tendsto_symmIntervalIntegral_exp_two_pi` refutes convergence of the unrenormalized
        right-hand integral in line 892 for every $b \in \mathbb{R}$, while
        `planeWavePeriodSum_Ico_eq_kronecker` / `planeWavePeriodSum_Ioc_eq_kronecker` establish
        the repaired discrete Kronecker delta formula with variable $p$ under $|p| < 2M$.
      - `not_tendsto_contGaussianPred_zero_a` proves that for $a = 0, \eta \ne 0$, the local
        symmetric integral defining `localQuantifierVal` diverges at $y = 0$, while
        `globalQuantifier_eq_localQuantifier_on_dDense` proves Theorem 2 under $a = A / D > 0$.

## Source & Attribution

- **Title**: *Dirac - von Neumann axioms in the setting of Continuous Model Theory*
- **Author(s)**: Boris Zilber
- **Copyright**: Copyright © 2026 Boris Zilber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.01900 (`arXiv:2511.01900v3`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized theorems, propositions, lemmas, corollaries, constructions, and counterexamples in
`Papers/arxiv_2511_01900/` compile with zero `sorry`s under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no additional axioms or external megatheorems.

Scope and modeling notes:

- **Stone's theorem and time evolution (`Papers.arxiv_2511_01900.DiracCalculus`)**: The
  dynamical reformulation of Axiom 5 (`unitaryEvolution`, `eq_of_unitaryEvolution_eq`) is
  formalized for bounded continuous self-adjoint Hamiltonians on complex Hilbert spaces via
  operator exponentials and strong differentiation at `t = 0`, rather than unbounded self-adjoint
  operators on dense domains.
- **Manifold extension (`Papers.arxiv_2511_01900.RiggedHilbert`)**: The density of compactly
  supported Lipschitz test functions (`compactLipschitzLpSubmodule_topologicalClosure`), manifold
  quantifier (`manifoldQuantifierLM`), and Gelfand triple dual injection
  (`lpToCompactLipschitzDual`, `injective_lpToCompactLipschitzDual`) are proved at general
  metric-measure level for arbitrary locally compact Borel metric spaces equipped with a regular
  locally finite measure, subsuming both closed and open definable submanifolds of $\mathbb{R}^m$.
- **Discrete Weyl modulation in Theorem 1 (`Papers.arxiv_2511_01900.WeylOperators`,
  `Papers.arxiv_2511_01900.Ultraproduct`, `Papers.arxiv_2511_01900.ContinuousLogic`)**:
  Whereas `afterDaxioms.tex` line 641 sets $\nu = 2\pi/n$ (`discWeylU`, which converges to the
  identity in the ultraproduct limit), `evalDisc` interprets `.weylU` via the coordinate-scaled
  operator `discCoordWeylU` ($\nu = \mathrm{dx}_n = \sqrt{2\pi/n}$, satisfying interior Weyl
  commutation `discCoordWeylU_discWeylV_comm_of_support`) so Theorem 1 holds
  faithfully; both the identity limit of `discWeylU` and wraparound non-commutation of
  `discCoordWeylU` are documented in `## Formalization Notes`.
- **Background literature remarks**: Unproved external remarks in the manuscript (the Wightman
  axiom remark `\label{R3.4}`, Hörmander Vol. III Fourier integral operator remark for
  $\exp(iL)$, the harmonic-oscillator propagator remark in Section 4, and the Bender–Wu asymptotic
  series remark in Section 5) are external background commentary rather than proved paper claims;
  the unproved anharmonic integral illustration `\label{beyond}` (line 347, citing Etingof §2) is
  also recorded in `## Formalization Notes` for its omitted $1/2$ factor in
  $x^2/(2h)$.
- **Compiled statement discrepancies**: Twelve numbered groups of discrepancies in the compiled
  source are documented with compiling counterexamples and sharp amended formulations in
  `## Formalization Notes`.

Upstream reusable mathematical foundations imported from `PaperLib/`:

- `PaperLib.Probability.RandomWalk.TorusWalk` (`ProbabilityTheory.torusCoordDist` and its
  metric axioms, used to equip `FiniteLattice n` with the cyclic Lee distance in `Universe.lean`).
- `PaperLib.Analysis.SpecialFunctions.Mehler` (`Real.fresnelC`, `Real.fresnelS`, and their
  limits at $\pm\infty$, used to evaluate improper oscillatory Fresnel Gaussian integrals in
  `DiracCalculus.lean`).
- `PaperLib.NumberTheory.GaussSum.LandsbergSchaar` (`GaussSum.halfPeriodGaussSum_landsberg_schaar`
  and `GaussSum.conj_halfPeriodGaussSum`, used to evaluate exact discrete quadratic Gauss sums in
  `GaussSummation.lean` and `PerturbedGaussian.lean`).

## Module Overview

Entry point: `Papers.arxiv_2511_01900` (`Papers/arxiv_2511_01900.lean`).

| Module | Source Section | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2511_01900/Universe.lean` | Section 4 | Grid spacing `latticeStep`, cyclic lattice `FiniteLattice n` with `Fin`/`ZMod` equivalences and `torusCoordDist` Lee metric, `metricSegment_real_eq_Icc`, test spaces `testSubmodule r` and `contTestSubmodule r`, `L²` embedding `testToLp` (`injective_contTestToLp`), and discrete space `DiscTestSpace n`. |
| `Papers/arxiv_2511_01900/RiggedHilbert.lean` | Sections 3–4 | Finite-lattice Lipschitz interpolation (`exists_contTestSubmodule_restrict_eq`), locally compact Borel metric space `L²` density (`compactLipschitzLpSubmodule_topologicalClosure`), `manifoldQuantifierLM`, `lpToCompactLipschitzDual`, `lpToContTestDual`, unitary completion uniqueness (`riggedCompletionEquiv`), operator extension `extendTestOp`, finite-dimensional `discTestSpaceEquivEuclidean`, and boundary-kernel witness `exists_zero_norm_nonzero_testSubmodule`. |
| `Papers/arxiv_2511_01900/DiracCalculus.lean` | Sections 2–3 | Dirac–von Neumann Axioms 1–5 (`IsQuantumState`, `braFunctional`, `hilbertBasis_hasSum_repr`, self-adjoint real eigenvalues and orthogonality, spectral resolution, Born probability `bornProb`, `unitaryEvolution`), generator recovery `eq_of_unitaryEvolution_eq`, Fresnel Gaussian integrals (`tendsto_fresnelGaussian_pos`, `tendsto_fresnelGaussian_neg_half`, `tendsto_fresnelGaussian_ne_zero`), free propagator `tendsto_freePropagator_integral`, and Section 2–3 divergence/formalization notes witnesses. |
| `Papers/arxiv_2511_01900/Operators.lean` | Sections 3–4 | Continuous and discrete integration quantifiers, inner-product bridges, generalized predicates (`genPredToDual`), momentum and position imaginary sorts (`momentumPred`, `sec3MomentumPred`, `positionFunctional`, `discPositionKet`), continuous Fourier inversion and Plancherel (`cont_fourier_inversion`, `contTestFourierLp`), continuous `\label{uu}` reproducing pairing, integral kernel operators `contKernelApply`/`discKernelOp`, and `\label{Gpx}`/kernel counterexamples. |
| `Papers/arxiv_2511_01900/WeylOperators.lean` | Sections 3–4 | Continuous Weyl operators (`contWeylUFun`, `contWeylVFun`, `contWeylUOp`, `contWeylVOp`), actions on `positionFunctional` and `sec3MomentumPred`/`momentumPred`, exact continuous/discrete commutation (`contWeyl_comm`, `discWeyl_comm`), repaired ultraproduct operator `discCoordWeylU` (interior commutation and wraparound counterexample), coprime discrete Fourier inversion `disc_fourier_inversion`, and dual Weyl formalization notes witnesses. |
| `Papers/arxiv_2511_01900/Ultraproduct.lean` | Section 4 | Pointed metric ultraproduct `MetricUltraproduct 𝒟 nSeq ≃ᵢ ℝ`, quantitative Lipschitz Riemann-sum bound, uniform multidimensional quantifier convergence `tendsto_discWindowQuantifier_uniform`, preservation of inner products, integral kernels, and Weyl operators (`tendsto_discCoordWeylU`, `tendsto_discWeylV`), and line 641 / 646 / 749 scaling counterexamples. |
| `Papers/arxiv_2511_01900/ContinuousLogic.lean` | Section 4 | Continuous Logic syntax (`CLFormula` including `compactKernelOp`, `weylU`, `weylV`), continuous/discrete semantics (`evalCont`, `evalDisc`), box-uniform approximation `tendsto_evalDisc_uniform_on_boxes`, Theorem 1 sentence approximation `clSentence_ultraproduct_approx`, and joint non-vacuity witnesses (`nonvacuous_clSentence_ultraproduct`, `nonvacuous_kernel_clSentence_ultraproduct`). |
| `Papers/arxiv_2511_01900/GaussSummation.lean` | Section 5 | Split rational/real Gaussian predicates and periods, `IsHighlyDivisible` and `evenSqFactorialSeq`, `UltraZMod` and `IsDDense` divisibility locus `quadDivLocus`, `d`-dense standard-part approximation (`exists_mem_dDense_tendsto_latticeCoord`), single-period Gauss summation via Landsberg–Schaar reciprocity, full-lattice vanishing outside $X_a$, linear Kronecker delta evaluation, and Parseval/sign/boundary counterexamples. |
| `Papers/arxiv_2511_01900/GaussianQuantifiers.lean` | Section 5 | Discrete-to-Fresnel limit (`tendsto_globalGaussianSum_eq_fresnel_limit`), plane-wave Kronecker comparison, constant-predicate sums, Main Theorem 2 equality of global and local quantifiers on `d`-dense subsets (`globalQuantifier_eq_localQuantifier_on_dDense`), joint non-vacuity witness (`exists_highlyDivisible_dDense_global_eq_local`), and prefactor / $a = 0$ counterexamples. |
| `Papers/arxiv_2511_01900/PerturbedGaussian.lean` | Section 5 | Discrete anharmonic state, Planck and coupling parameters, continuum rescaling and parity, leading Gauss sum evaluation `gaussianLeadingSum_eq`, explicit quartic remainder bound `norm_anharmonicRemainder_le`, asymptotic representation `anharmonicSum_asymptotic_repr`, relative error bounds, and `\label{beyond}` formalization notes witnesses. |

## Source Correspondence

| Compiled Source Item (`afterDaxioms.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2, Axiom 1 & `\label{psi}` (lines 168–182) | `IsQuantumState`, `braFunctional`, `norm_sq_eq_norm_inner_self`, `norm_eq_norm_inner_self_of_isQuantumState`, `hilbertBasis_hasSum_repr`, `exists_norm_ne_norm_inner_self` |
| Section 2, Axioms 2–3 & `\label{f}` (lines 185–202) | `im_eigenvalue_eq_zero_of_isSelfAdjoint`, `inner_eq_zero_of_isSelfAdjoint_eigenvalues_ne`, `hasSum_spectral_resolution`, `hasSum_resolution_of_identity` |
| Section 2, Axiom 4 (lines 205–209) | `bornProb`, `bornProb_nonneg`, `bornProb_comm`, `bornProb_le_one`, `bornProb_self`, `hasSum_bornProb_hilbertBasis` |
| Section 2, Axiom 5 & Stone reformulation (lines 212–226) | `unitaryEvolution`, `unitaryEvolution_zero`, `unitaryEvolution_add`, `adjoint_unitaryEvolution`, `inner_unitaryEvolution`, `norm_unitaryEvolution`, `isQuantumState_unitaryEvolution`, `unitaryEvolution_apply_eigenstate`, `hasDerivAt_unitaryEvolution_zero`, `eq_of_unitaryEvolution_eq` |
| Section 3, Momentum/position states, Fourier inversion & Weyl propagator (`\label{p}`–`\label{p2t}`, lines 281–335) | `momentumPred`, `momentumPred_injective`, `sec3MomentumPred`, `sec3MomentumPred_injective`, `genPredToDual_sec3MomentumPred_eq_fourier`, `tendsto_cont_fourier_inversion_gauss`, `cont_fourier_inversion`, `positionFunctional`, `positionFunctional_injective`, `positionFunctional_eq_tendsto_sec3MomentumPred`, `contTestToRealLp`, `contTestFourierLp`, `inner_contTestFourierLp`, `contWeylUFun`, `contWeylVFun`, `contWeylUOp`, `contWeylVOp`, `positionFunctional_comp_contWeylUOp`, `positionFunctional_comp_contWeylVOp`, `contWeylVFun_sec3MomentumPred`, `tendsto_cont_fourier_shift_one`, `contWeyl_comm`, `contWeylVFun_momentumPred`, `contWeylUFun_momentumPred`, `freePropagatorKernel`, `tendsto_freePropagator_integral`, `freePropagatorKernel_ne_unparenthesized` |
| Section 3, Fresnel Gaussian & Dirac integration (`\label{GaussIntegral}`, lines 339–349, 415–433) | `tendsto_symmIntervalIntegral_of_integrable`, `tendsto_fresnelGaussian_pos`, `tendsto_fresnelGaussian_neg_half`, `tendsto_fresnelGaussian_ne_zero`, `not_tendsto_fresnelGaussian_neg_phase`, `not_tendsto_symmIntervalIntegral_one`, `not_tendsto_symmIntervalIntegral_exp_two_pi`, `not_tendsto_symmIntervalIntegral_exp_real`, `positionFunctional_ne_smul_zero`, `positionFunctional_ne_inv_smul_zero`, `tendsto_symmIntervalIntegral_fresnel_one_div`, `fresnel_unperturbed_ne_line347` |
| Section 3, Time-evolution amplitude (lines 386–388) | `norm_inner_unitaryEvolution_le_one`, `exists_norm_inner_unitaryEvolution_ne_one` |
| Section 3, Rigged Hilbert space (`\label{rigged}`, lines 435–461) | `lpToContTestDual`, `injective_lpToContTestDual` |
| Section 4, Universes & test spaces (`\label{defHstr}`, lines 501–541) | `latticeStep`, `FiniteLattice`, `finiteLatticeEquivFin`, `finiteLatticeEquivZMod`, `ProbabilityTheory.torusCoordDist`, `latticeCoord`, `metricSegment`, `metricSegment_real_eq_Icc`, `boxSet`, `testSubmodule`, `contTestSubmodule`, `testToLp`, `injective_contTestToLp`, `DiscTestSpace`, `restrictToDisc`, `exists_contTestSubmodule_restrict_eq`, `exists_zero_norm_nonzero_testSubmodule` |
| Section 4, Quantifiers, generalized predicates & imaginary sorts (`\label{innPhi}`–`\label{uu}`, lines 548–610) | `contWindowQuantifier`, `contQuantifier`, `discWindowQuantifier`, `discFullQuantifier`, `contQuantifierFun_mul_conj_eq_inner`, `discFullQuantifier_mul_conj_eq_inner`, `eq_of_eqOn_symmBoxes`, `genPredToDual`, `injective_genPredToDual`, `genPredToDual_eq_integral_positionFunctional`, `contQuantifier_positionFunctional_mul_conj`, `tendsto_contQuantifier_positionFunctional_gaussian`, `discPositionKet`, `discFullQuantifier_smul_discPositionKet` |
| Section 4, Kernel/Weyl operators & Fourier duality (`\label{Uuu}`, lines 624–681) | `contKernelApply`, `discKernelOp`, `contKernelApply_mem_contTestSubmodule`, `exists_contKernelApply_not_mem_testSubmodule`, `exists_contWeylVFun_momentumPred_ne`, `exists_contWeylUFun_momentumPred_ne`, `discWeylU`, `discWeylV`, `discWeyl_comm`, `discCoordWeylU`, `discCoordWeylU_discWeylV_comm_of_support`, `discCoordWeylU_discWeylV_ne_global_comm`, `discMomentumVec`, `disc_fourier_inversion`, `not_disc_fourier_inversion_four_two`, `discWeylV_discMomentumVec`, `exists_discWeylV_discMomentumVec_ne_line662`, `discWeylU_discMomentumVec_coprime`, `discWeylU_discMomentumVec`, `discWeylU_discMomentumVec_ne_sub_one`, `exists_discWeylU_discMomentumVec_ne_shift_one` |
| Section 4, Proposition 1 & manifold extension (`\label{Prop1}`, lines 687–702) | `dense_contTestLpSubmodule`, `dense_testLpSubmodule`, `riggedCompletionEquiv`, `riggedCompletionEquiv_unique`, `extendTestOp`, `riggedCompletionEquiv_conj_extendTestOp`, `discTestSpaceEquivEuclidean`, `finrank_discTestSpace`, `compactLipschitzToLp`, `compactLipschitzLpSubmodule_topologicalClosure`, `manifoldQuantifier`, `manifoldQuantifierLM`, `lpToCompactLipschitzDual`, `injective_lpToCompactLipschitzDual` |
| Section 4, Local quantifiers & Theorem 1 (`\label{local}`–`\label{Thm1}`, lines 720–783) | `MetricUltraproduct`, `metricUltraproductIsometryEquiv`, `image_metricUltraproduct_closedBall_eq_Icc`, `norm_discWindowQuantifier_sub_contWindowQuantifier_le`, `tendsto_discWindowQuantifier_uniform`, `tendsto_discInner_restrictToDisc`, `tendsto_discKernelOp_contTestSubmodule`, `tendsto_discCoordWeylU`, `tendsto_discWeylU_eq_id`, `tendsto_discWeyl_comm_phase_one`, `exists_tendsto_discWeylU_ne_contWeylU`, `tendsto_discWeylV`, `tendsto_discWeylV_of_div_sqrt_tendsto`, `exists_tendsto_div_sqrt_discWeylV_ne_contWeylV`, `CLFormula`, `CLSentence`, `evalCont`, `evalDisc`, `continuous_evalCont`, `tendsto_evalDisc_uniform_on_boxes`, `clSentence_ultraproduct_approx`, `nonvacuous_clSentence_ultraproduct`, `nonvacuous_kernel_clSentence_ultraproduct`, `tendsto_dist_shift_atTop_of_div_tendsto_pos`, `eventually_discWeylV_zero_of_div_tendsto_pos` |
| Section 5, Gaussian predicates & `d`-density (`\label{Gstates}`, lines 787–825, 875–881) | `discGaussianPred`, `contGaussianPred`, `discGaussianPred_eq_contGaussianPred`, `gaussianPeriod`, `IsHighlyDivisible`, `evenSqFactorialSeq`, `isHighlyDivisible_evenSqFactorialSeq`, `UltraZMod`, `IsDDense`, `quadDivLocus`, `isDDense_quadDivLocus`, `exists_mem_dDense_tendsto_latticeCoord` |
| Section 5, Gauss summation lemma (`\label{GLemma}`, lines 827–874) | `singlePeriodGaussSum_Ico_eq_of_dvd`, `singlePeriodGaussSum_Ioc_eq_of_dvd`, `fullLatticeGaussSum_eq_zero_of_not_dvd`, `linearPeriodSum_eq_delta`, `singlePeriodGaussSum_ne_pos_phase`, `singlePeriodGaussSum_ne_neg_b_sq_phase`, `exists_odd_lattice_norm_singlePeriodGaussSum_ge`, `exists_not_mem_quadDivLocus_norm_ge`, `linearPeriodSum_ne_zero_at_neg_half` |
| Section 5, Corollary & Theorem 2 (`\label{gl}`–`\label{Thm2}`, lines 882–919) | `tendsto_globalGaussianSum_Ico_eq_fresnel_limit`, `tendsto_globalGaussianSum_eq_fresnel_limit`, `planeWavePeriodSum_Ico_eq_kronecker`, `constantGaussianSum_Ico_eq`, `discFullQuantifier_const_one`, `globalQuantifier_eq_localQuantifier_on_dDense`, `globalQuantifier_eq_localQuantifier_evenSqFactorialSeq`, `exists_highlyDivisible_dDense_global_eq_local`, `unscaled_globalSum_ne_localQuantifier`, `not_tendsto_contGaussianPred_zero_a` |
| Section 5, Perturbed Gaussian / anharmonic oscillator (`\label{beyond}`, lines 929–996) | `anharmonicPlanck`, `anharmonicCoupling`, `anharmonicState`, `anharmonicSum`, `gaussianLeadingSum`, `anharmonicRemainder`, `anharmonicRelError`, `anharmonicState_eq_continuum`, `gaussianLeadingSum_eq`, `norm_anharmonicRemainder_le`, `anharmonicSum_asymptotic_repr`, `norm_anharmonicRelError_le`, `norm_anharmonicRelError_le_of_ratio_le`, `not_anharmonicSum_eq_sqrt_two_div`, `gaussianLeadingSum_ne_pos_phase`, `exists_tendsto_anharmonicPlanck_zero_ratio_atTop` |
