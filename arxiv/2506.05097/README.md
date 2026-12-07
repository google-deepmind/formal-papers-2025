# A Study on Heisenberg-Weyl Linear Maps (`arXiv:2506.05097v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"A study on Heisenberg-Weyl linear maps"* by Saikat Patra and Bihalan
Bhattacharya (`arXiv:2506.05097v1`).

## Source & Attribution

- **Title**: *A study on Heisenberg-Weyl linear maps*
- **Author(s)**: Saikat Patra, Bihalan Bhattacharya
- **Copyright**: Copyright © 2025 Saikat Patra, Bihalan Bhattacharya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.05097 (`arXiv:2506.05097v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, lemma, proposition, theorem, corollary, and mathematical remark in
`HW_observables.tex` (`arXiv:2506.05097v1`) is formalized in Lean 4
inside `namespace Papers.arxiv_2506_05097`. Five minor statement discrepancies in
`arXiv:2506.05097v1` (composite-dimension coprimality conditions in Section 3.2, per-summand vs.
outer sign exponent in Proposition 3.5, and transposed domain/codimension Bloch conventions in
Propositions 4.3–4.4) are documented with compiling counterexamples and sharp repaired theorems in
[Formalization Notes](#formalization-notes).

## Shared Mathematical Carriers

- Finite-dimensional operator algebras $B(\mathbb{C}^d)$: `Matrix (Fin d) (Fin d) ℂ`
- Quantum map predicates and Kraus/unitary constructors: `Matrix.PosSemidef`,
  `Matrix.IsPositiveMap`, `Matrix.IsCompletelyPositiveMap`, `Matrix.IsTracePreservingMap`,
  `Matrix.IsQuantumChannel`, `Matrix.IsStarPreservingMap`, `Matrix.idTensorMap`,
  `Matrix.krausChannel`, and `Matrix.unitaryChannel`
  (`PaperLib.InformationTheory.QuantumEntropy.QuantumChannels`)
- Complete systems of mutually unbiased bases on $\mathbb{C}^d$:
  `QuantumInformation.IsOrthonormalBasisSet`, `QuantumInformation.AreMutuallyUnbiased`, and
  `QuantumInformation.IsCompleteMUBSet`
  (`PaperLib.LinearAlgebra.QuantumInformation.MutuallyUnbiasedBases`)
- Operator spectrum $\sigma(A)$: `spectrum ℂ A` (`Mathlib.Algebra.Algebra.Spectrum.Basic`)
- Spectral / $\ell_2 \to \ell_2$ operator norm $\|\Delta\|_\infty$: `Matrix.l2OpNormedAlgebraReal`
  (`TauCeti.Analysis.Matrix.L2OpNorm`)
- Euclidean Bloch vectors: `EuclideanSpace ℝ (TracelessIdx d)`
  (`Mathlib.Analysis.InnerProductSpace.PiL2`)

## Module Map

- `Papers/arxiv-2506.05097.lean`: top-level umbrella module re-exporting all formalization leaves.
- `Papers/arxiv-2506.05097/Defs.lean`: shift/phase operators $X, Z$, Weyl operators $W_{k,l}$,
  displacement operators $D_{k,l}$, $k$-positivity, unitality, and isospectrality.
- `Papers/arxiv-2506.05097/Basic.lean`: Heisenberg-Weyl observables $Q_{k,l}$ (Definition 3.1),
  phase characterization from orthogonality, non-vanishing and Hilbert-Schmidt orthogonality, Weyl
  channels $\Lambda_W$, Heisenberg-Weyl maps $\Lambda$, paired maps $\tilde{\Phi}_{k,l}$, and the
  eigenvalue equation of Proposition 4.5.
- `Papers/arxiv-2506.05097/Observables.lean`: Section 2 Weyl ray commutation and non-Hermiticity for
  $d > 2$, Section 3.1 algebraic properties (Propositions 3.1–3.3 and Remark 3.1), and Section 3.2
  Lemma 3.1 ($(Z^k X^\ell)^d$).
- `Papers/arxiv-2506.05097/ObservablesSpectral.lean`: Section 3.2 spectral formulas and
  isospectrality for signed displacement operators and Heisenberg-Weyl observables (Proposition 3.4,
  Corollaries 3.1–3.2, and Proposition 3.5), plus counterexamples on $d = 4$, $d = 6$, and $d = 3$.
- `Papers/arxiv-2506.05097/MUBChannels.lean`: Section 2 mutually unbiased basis systems bridged
  bijectively to `QuantumInformation.IsCompleteMUBSet`, pinching/direction channels, and MUB
  generalized Pauli channels (Eq. (2.2), Eq. (2.3)).
- `Papers/arxiv-2506.05097/HWMapUnitality.lean`: Section 4.0 unitality (Proposition 4.1), exact
  $d = 4$ unitality characterization (Remark 4.1), commutativity of paired maps (Theorem 4.1), and
  Section 4.1 Heisenberg-Weyl channel definitions (Eqs. (4.7)–(4.10)).
- `Papers/arxiv-2506.05097/Channels.lean`: explicit prime-dimension MUB construction from
  simultaneous Weyl and Heisenberg-Weyl eigenbases, `QuantumInformation.IsCompleteMUBSet` witness,
  and equivalence of Heisenberg-Weyl and MUB generalized Pauli channels (Proposition 4.2).
- `Papers/arxiv-2506.05097/RefinedChannels.lean`: prime-dimension disjoint partition of the
  $d^2 - 1$ non-identity operators into $d + 1$ commuting rays of size $d - 1$, odd-dimension
  paired-direction refinement (Eq. (4.11)), and channel normalization of paired components.
- `Papers/arxiv-2506.05097/BlochMatrix.lean`: trace-adapted Hermitian orthonormal bases, Bloch
  matrix $R$ (Eq. (4.12)), and unitality / trace-preservation characterizations (Proposition 4.3
  and $d = 2$ transposition witness).
- `Papers/arxiv-2506.05097/BlochPositivity.lean`: sufficient Bloch norm bound for positivity of
  Hermiticity-preserving linear maps (Proposition 4.4, $(d_1, d_2) = (2, 3)$ swapped-dimension
  counterexample, and strictly rectangular $(2, 3)$ non-vacuity witness).
- `Papers/arxiv-2506.05097/HWMapDiagonal.lean`: Bloch symmetry ($t = s$), diagonalization of $R$ and
  $\Delta$ for negation-symmetric Heisenberg-Weyl maps (Corollary 4.1), and Choi characterization of
  complete positivity.
- `Papers/arxiv-2506.05097/QutritBloch.lean`: qutrit ($d = 3$) observables $Q_0, \dots, Q_8$, maps
  $\tilde{\Lambda}$ (Eq. (4.16)), exact Bloch formulas, Corollary 4.2, and Proposition 4.6.
- `Papers/arxiv-2506.05097/PositiveMaps.lean`: qutrit core eigenvalues (Eq. (4.17)),
  positivity criterion (Eq. (4.18)), Theorem 4.2 with sharpness witness, and Remark 4.3
  realization of the $d = 3$ reduction map $\mathcal{R}(X) = \frac{1}{2}(\mathrm{Tr}(X) I_3 - X)$.

## Formalization Notes

### Statement Notes & Discrepancies (`arXiv:2506.05097v1`)

This section records five compiled-statement discrepancies encountered while formalizing
`HW_observables.tex` (`arXiv:2506.05097v1`), together with their
formal counterexamples and repaired Lean statements inside `namespace Papers.arxiv_2506_05097`.

1. **Corollary 3.1 (`HW_observables.tex`, lines 442–448 of `arXiv:2506.05097v1`) — coprimality condition in composite dimension $d$.**
   - *Compiled statement*: States for arbitrary dimension $d$ and $(k, \ell)$ (with the standing
     non-identity / tracelessness exclusion $(k, \ell) \not\equiv (0, 0) \pmod d$) that the
     spectrum of $(-1)^{k\ell} D_{k,\ell}$ is $\{1, \omega, \omega^2, \dots, \omega^{d-1}\}$ where
     $\omega = \exp(2\pi i / d)$.
   - *Note*: While Lemma 3.1 (lines 334–390) establishes $((-1)^{k\ell} D_{k,\ell})^d = I_d$ for
     all $(k, \ell)$, obtaining the full $d$-element root-of-unity spectrum
     $\{1, \omega, \dots, \omega^{d-1}\}$ in Corollary 3.1 (lines 442–448) requires $(k, \ell)$ to
     have additive order $d$ modulo $d$, i.e. $\gcd(k, \ell, d) = 1$ (automatic for non-zero
     $(k, \ell) \bmod d$ when $d$ is prime, whereas in composite dimension $d$ an index pair with
     $\gcd(k, \ell, d) > 1$ has smaller multiplicative order dividing $d / \gcd(k, \ell, d)$).
   - *Counterexample & formalization*: `counterexample_cor31_composite_fin_four`
     (`ObservablesSpectral.lean`) shows on $d = 4$ that $(-1)^{2 \cdot 0} D_{2,0}$ is traceless and
     satisfies $((-1)^{2 \cdot 0} D_{2,0})^2 = I_4$, so $\omega_4 = i$ does not lie in its spectrum
     and it is not isospectral to $(-1)^{1 \cdot 0} D_{1,0}$. The sharp general spectrum and
     isospectrality theorems are proved under $\gcd(\gcd(|k|, |\ell|), d) = 1$ in
     `spectrum_signedDisplacementOp` and `isIsospectral_signedDisplacementOp`, with prime-dimension
     specializations `spectrum_signedDisplacementOp_of_prime` and
     `isIsospectral_signedDisplacementOp_of_prime`.

2. **Proposition 3.4 & Corollary 3.2 (`HW_observables.tex`, lines 329–331 and 450–452 of `arXiv:2506.05097v1`) — coprimality condition for signed Heisenberg-Weyl observables.**
   - *Compiled statement*: Proposition 3.4 states that for any $(k, \ell)$ the traceless operators
     $(-1)^{k\ell} Q_{k,\ell}$ are mutually isospectral, and Corollary 3.2 identifies their common
     spectrum with $\{\chi \omega^r + \overline{\chi} \omega^{-r} : 0 \le r \le d - 1\}$.
   - *Note*: By spectral mapping from Corollary 3.1, the full $d$-element cosine-shifted spectrum
     holds when $\gcd(k, \ell, d) = 1$ (and thus for all traceless $Q_{k,\ell}$ in prime dimension
     $d$), but need not hold in composite dimensions when $\gcd(k, \ell, d) > 1$. (Note that on
     $d = 4$ all traceless $(-1)^{k\ell} Q_{k,\ell}$ happen to have spectrum $\{1, -1\}$, whereas on
     $d = 6$ the spectra genuinely differ.)
   - *Counterexample & formalization*: `counterexample_prop34_composite_fin_six`
     (`ObservablesSpectral.lean`) shows on $d = 6$ with $\chi = (1 + i)/2$ that both
     $(-1)^{1 \cdot 0} Q_{1,0}$ and $(-1)^{3 \cdot 0} Q_{3,0}$ are traceless, yet
     $((-1)^{3 \cdot 0} Q_{3,0})^2 = I_6$ while $\chi \omega_6 + \overline{\chi} \omega_6^{-1}$ lies
     in the spectrum of $(-1)^{1 \cdot 0} Q_{1,0}$ and does not square to $1$. The sharp general and
     prime-dimension statements are formalized in `spectrum_signedHWObservable`,
     `isIsospectral_signedHWObservable`, `spectrum_signedHWObservable_of_prime`, and
     `isIsospectral_signedHWObservable_of_prime`.

3. **Proposition 3.5 (`HW_observables.tex`, lines 454–462 of `arXiv:2506.05097v1`) — per-summand sign exponent $(-1)^{n^2 k\ell}$ vs. outer factor $(-1)^{k\ell}$.**
   - *Compiled statement*: States that for prime $d$, all operators
     $\sum_{n=1}^{d-1} (-1)^{k\ell} Q_{nk, n\ell}$ are isospectral (for non-trivial rays
     $(k, \ell) \not\equiv (0, 0) \pmod d$).
   - *Note*: The proof on lines 460–462 applies Corollary 3.2 term-by-term to express the $n$-th
     summand via powers of the unitary $U = (-1)^{k\ell} D_{k,\ell}$. Since
     $U^n = (-1)^{n^2 k\ell} D_{nk, n\ell}$, the $n$-th spectral-mapping summand is the signed
     observable $(-1)^{(nk)(n\ell)} Q_{nk, n\ell} = (-1)^{n^2 k\ell} Q_{nk, n\ell}$, whose sign
     alternates with $n$ when $k\ell$ is odd rather than factoring out as a constant $(-1)^{k\ell}$.
     (This discrepancy persists even if the phase exponent $k\ell$ in $D_{k,\ell}$ is reduced
     modulo $d$, where the outer-sign sum already fails on prime dimension $d = 5$ for $(1, 0)$
     vs. $(1, 1)$; the unreduced integer-product convention matches Proposition 3.2 (line 280),
     Eq. (4.5) (lines 589–597), and the qutrit Bloch vector on line 1049.)
   - *Counterexample & formalization*: `counterexample_prop35_prime_fin_three`
     (`ObservablesSpectral.lean`) verifies on prime dimension $d = 3$ that for the literal outer
     factor $(-1)^{k\ell}$, the ray $(k, \ell) = (1, 0)$ yields eigenvalue $2$ whereas the ray
     $(k, \ell) = (1, 1)$ satisfies $S_{1,1}^3 = 3 S_{1,1}$ (spectrum $\{0, \pm\sqrt{3}\}$), so the
     two sums are not isospectral. Both the per-summand signed sum
     $\sum_{n=1}^{d-1} (-1)^{(nk)(n\ell)} Q_{nk, n\ell}$ (`spectrum_sum_signedHWObservable`,
     `isIsospectral_sum_signedHWObservable`, `isIsospectral_sum_signedHWObservable_of_prime`, which
     always has spectrum $\{d - 1, -1\}$) and the literal even-$k\ell$ case
     (`spectrum_sum_literal_hwObservable_of_even`,
     `isIsospectral_sum_literal_hwObservable_of_even`) are formalized.

4. **Proposition 4.3 (`HW_observables.tex`, lines 912–930 of `arXiv:2506.05097v1`, citing Jannesary–Karimipour–Chruściński 2025) — transposition of top row $t$ and left column $s$.**
   - *Compiled statement*: With Eq. (4.12) defining
     $\Phi(\Gamma_\alpha) = \sum_{\beta=0}^{d_2^2 - 1} R_{\beta\alpha} \Omega_\beta$ and block form
     $R = \begin{bmatrix} R_{00} & t \\ s & \Delta \end{bmatrix}$ (where $t$ is the top row
     $R_{0,\alpha}$ for $\alpha > 0$ and $s$ is the left column $R_{\beta,0}$ for $\beta > 0$),
     Proposition 4.3 states that $\Phi$ is unital iff $t = 0 \wedge R_{00} = \sqrt{d_2 / d_1}$, and
     trace-preserving iff $s = 0 \wedge R_{00} = \sqrt{d_1 / d_2}$. (Note also line 923 contains a
     minor display swap in the ambient dimensions of $t, s, \Delta$.)
   - *Note*: Under $\Phi(\Gamma_\alpha) = \sum_\beta R_{\beta\alpha} \Omega_\beta$, the image of the
     normalized identity $\Gamma_0 = I_{d_1}/\sqrt{d_1}$ is governed by the zeroth column
     $(R_{00}, s)$, whereas $\mathrm{Tr}(\Phi(\Gamma_\alpha)) = \sqrt{d_2}\,R_{0,\alpha}$ is governed
     by the zeroth row $(R_{00}, t)$. Thus unitality corresponds to
     $s = 0 \wedge R_{00} = \sqrt{d_2 / d_1}$, and trace preservation corresponds to
     $t = 0 \wedge R_{00} = \sqrt{d_1 / d_2}$. (For all real-weighted Heisenberg-Weyl maps in
     Section 4.2, $d_1 = d_2 = d$ and $R$ is symmetric so $t = s$, leaving Corollary 4.2 and all
     downstream results unaffected.)
   - *Counterexample & formalization*: `counterexample_prop43_fin_two` (`BlochMatrix.lean`) exhibits
     the Hermiticity-preserving map $\Phi(X) = \mathrm{Tr}(X)\,|0\rangle\langle 0|$ on $M_2(\mathbb{C})$,
     which satisfies $t = 0$ and $R_{00} = 1$ (and is trace-preserving) yet has $s \ne 0$ and
     $\Phi(I_2) = 2 |0\rangle\langle 0| \ne I_2$. The exact characterizations are proved in
     `isUnitalMap_iff_bloch` and `isTracePreservingMap_iff_bloch`, together with the symmetric
     specialization `isUnitalMap_iff_bloch_of_row_eq_col`.

5. **Proposition 4.4 (`HW_observables.tex`, lines 931–936 of `arXiv:2506.05097v1`, citing Jannesary–Karimipour–Chruściński 2025) — swapped dimension weights on $\|t\|$ and $\|s\|$.**
   - *Compiled statement*: States that if
     $\sqrt{d_2 - 1}\,\|t\| + \sqrt{d_1 - 1}\,\|s\| + \sqrt{(d_2 - 1)(d_1 - 1)}\,\|\Delta\|_\infty \le R_{00}$,
     then the (Hermiticity-preserving) linear map $\Phi : B(\mathbb{C}^{d_1}) \to B(\mathbb{C}^{d_2})$
     is positive.
   - *Note*: Matching the column/row convention of Eq. (4.12), a pure-state Bloch vector on
     $B(\mathbb{C}^{d_1})$ has Euclidean norm $\sqrt{(d_1 - 1)/d_1}$ (contracting against the top
     row $t \in \mathbb{R}^{d_1^2 - 1}$), while the output traceless Bloch vector on
     $B(\mathbb{C}^{d_2})$ is tested against $\sqrt{(d_2 - 1)/d_2}$ (multiplying the left column
     $s \in \mathbb{R}^{d_2^2 - 1}$). Consequently the sharp Cauchy-Schwarz bound weights $\|t\|$
     by $\sqrt{d_1 - 1}$ and $\|s\|$ by $\sqrt{d_2 - 1}$:
     $\sqrt{d_1 - 1}\,\|t\| + \sqrt{d_2 - 1}\,\|s\| + \sqrt{(d_1 - 1)(d_2 - 1)}\,\|\Delta\|_\infty \le R_{00}$
     (which coincides verbatim with the printed formula whenever $d_1 = d_2$, as in all Section 4.2
     applications).
   - *Counterexample & formalization*: `counterexample_prop44_swapped_dim` (`BlochPositivity.lean`)
     constructs on $(d_1, d_2) = (2, 3)$ the Hermiticity-preserving map
     $\Phi(X) = \mathrm{Tr}(\Gamma_0 X)(\Omega_0 + \Omega_1)$, which has $R_{00} = 1$, $t = 0$,
     $\Delta = 0$, and $\|s\| = 1$; it satisfies the printed unequal-dimension inequality
     $\sqrt{3 - 1}\cdot 0 + \sqrt{2 - 1}\cdot 1 + 0 \le 1$, yet $\Phi(I_2)$ has a strictly negative
     expectation value $-\frac{5\sqrt{2}}{\sqrt{3}} < 0$. The repaired general bound and its
     equal-dimension specialization are proved in `isPositiveMap_of_bloch_bound` and
     `isPositiveMap_of_bloch_bound_same_dim`.

### Conventions & Additional Notes

- **Integer phase exponents (`Defs.lean`)**: Integer phase exponents $k \cdot l$ in
  `displacementOp` follow the convention used throughout the calculations of `arXiv:2506.05097v1`
  (Eq. (2.1), Proposition 3.2, Eq. (4.5), and Section 4.2).
- **Qutrit complete positivity (`QutritBloch.lean`)**: In Proposition 4.6 (lines 1062–1070),
  unitality is the standing reduction of $\tilde{\Lambda}$ to the four parameters
  $p_1, p_3, p_4, p_5$ (`isCompletelyPositiveMap_qutritHWMap_iff_of_unital`), and the full
  9-parameter characterization without pre-assuming unitality is also provided in
  `isUnital_and_isCompletelyPositiveMap_qutritHWMap_iff`.
