# `arXiv:2504.04606v1` — *On the Deformed Algebras Applications to Quantum Physics*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Deformed Algebras Applications to Quantum Physics* (`arXiv:2504.04606v1`, `math-ph`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `sorry`s, and zero megatheorems. All paper-specific declarations live strictly inside `namespace Papers.arxiv_2504_04606`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source & Attribution

- **Title**: *On the Deformed Algebras Applications to Quantum Physics*
- **Author(s)**: Julio Cesar Jaramillo Quiceno, Plamen Neytchev Nechev
- **Copyright**: Copyright © 2025 Julio Cesar Jaramillo Quiceno, Plamen Neytchev Nechev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.04606 (`arXiv:2504.04606v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Fidelity Notes

- **Scope**: Formalizes all mathematical definitions, algebraic relations, calculus identities, rigged Hilbert space embeddings, Fock-space operator realizations, point-measure Jackson integrals, Figure 1 comparison counterexample (`grafica.png`), differential/integral equations, and discussion claims from Sections 2–7 of `Quantum-algebras.tex` (lines 1–274 up to `\end{document}`), entirely under standard Lean axioms.
- **Discrepancies & Repairs**: Six literal statements in `arXiv:2504.04606v1` fail as written under the paper's standing hypotheses; each is paired with a compiling genuine-carrier counterexample and a proved sharp repair documented in [Formalization Notes](#formalization-notes).
- **Canonical Infrastructure**: Reuses `Mathlib` Schwartz spaces and tempered distributions (`SchwartzMap`, `TemperedDistribution`), `TauCeti` Hermite Hilbert bases and Gelfand triples (`TauCeti.twoPiHermiteHilbertBasis`, `ContinuousLinearMap.gelfandDual`, `SchwartzMap.gaussian`), and the general symmetric $(q, q^{-1})$ Jackson calculus library `PaperLib.Analysis.QCalculus.Symmetric`.

## Module Map

| Module | Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`PaperLib/Analysis/QCalculus/Symmetric.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/QCalculus/Symmetric.lean) | Paper-independent symmetric $(q, q^{-1})$ $q$-calculus | `QCalculus.symmQInt`, `QCalculus.symmQFactorial`, `QCalculus.symmQDeriv`, `QCalculus.symmBaseJacksonIntegral`, `QCalculus.symmIntervalJacksonIntegral`, `QCalculus.symmImproperJacksonIntegral` |
| [`Papers/arxiv_2504_04606/AlgebraAndDerivative.lean`](Papers/arxiv_2504_04606/AlgebraAndDerivative.lean) | Secs. 2–3, Sec. 7 remark (`Quantum-algebras.tex` L36–98, L235) | `IsQHeisenbergPositionMomentum`, `HasRepairedQOscillatorRel`, `repairedQOscillator_poly_realization`, `symmQDerivComplex`, `posOp_momOp_comm_exact`, `qComm_not_comm_witness` |
| [`Papers/arxiv_2504_04606/EquippedSpaces.lean`](Papers/arxiv_2504_04606/EquippedSpaces.lean) | Sec. 4 (`Quantum-algebras.tex` L100–128) | `isometricEquiv_of_hilbertBasis`, `delta_notMem_range_lp_toTemperedDistributionCLM`, `no_nonzero_l2_vacuum_complex_ae`, `oscillatingVacuum`, `fockState`, `fockStateDist`, `symmNumberOpDist_fockStateDist` |
| [`Papers/arxiv_2504_04606/DeformedIntegrals.lean`](Papers/arxiv_2504_04606/DeformedIntegrals.lean) | Sec. 5 & Fig. 1 (`Quantum-algebras.tex` L130–180, `grafica.png`) | `symmBaseDistribution`, `symmHalfLineJacksonIntegral`, `literal_halfLine_integral_misses_neg_indices`, `symmImproperDistribution`, `fig1_intervalJackson_lt`, `not_exists_posMeasure_intervalJackson`, `symmJacksonLattice` |
| [`Papers/arxiv_2504_04606/IntegralEquations.lean`](Papers/arxiv_2504_04606/IntegralEquations.lean) | Sec. 6 (`Quantum-algebras.tex` L181–232) | `IsSymmQHarmonicSol`, `symmQCos`, `symmQSin`, `symmQExp`, `ftc1_repaired`, `ftc2_repaired`, `symmJacksonAntideriv`, `eq11_nonunique_for_fixed_q_b`, `eq11_unique_forall_b`, `eq11_unique_fixed_b_forall_q` |
| [`Papers/arxiv_2504_04606.lean`](Papers/arxiv_2504_04606/) | Umbrella re-export | Imports all four paper modules |

## Formalization Notes

All notes below concern compiled claims in `Quantum-algebras.tex` (`arXiv:2504.04606v1`) under the paper's standing assumptions. Each discrepancy is backed by a compiling counterexample and a proved repair in `Papers/arxiv_2504_04606/` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **$q$-Harmonic oscillator relations (`Quantum-algebras.tex`, Sec. 2, L49)**:
   - *Statement discrepancy*: The displayed relations include $[\hat{a}, \hat{a}^\dagger] = [\hat{a}^\dagger, \hat{a}^\dagger] = 0$ alongside $\hat{a}\hat{a}^\dagger - q\hat{a}^\dagger\hat{a} = q^{-\hat{N}}$. Under $[\hat{a}, \hat{a}^\dagger] = 0$, any state $v$ annihilated by $\hat{a}$ with $q^{-\hat{N}} v = v$ is forced to be $v = 0$.
   - *Counterexample & repair*: `Papers.arxiv_2504_04606.literal_qOscillatorRel_vacuum_zero` (in `AlgebraAndDerivative.lean`) proves this vacuum collapse. Replacing $[\hat{a}, \hat{a}^\dagger] = 0$ with $[\hat{a}, \hat{a}] = 0$ (`HasRepairedQOscillatorRel`, matching the cited Lavagno–Gervino relation) yields a nontrivial polynomial realization with nonzero vacuum $1 \in \mathbb{C}[X]$ for every $q \in (0, 1)$ (`repairedQOscillator_poly_realization`).

2. **Canonical position-momentum commutator for $q \in (0, 1)$ (`Quantum-algebras.tex`, Sec. 3, L94 & L97)**:
   - *Statement discrepancy*: Defining $\hat{x} = x$ and $\hat{p}_x = -i\hbar D^{(q)}_x$ for fixed $q \in (0, 1)$, the display at L94 writes $[\hat{x}, \hat{p}_x] = [\hat{y}, \hat{p}_y] = [\hat{z}, \hat{p}_z] = i\hbar$ identically. Because $D^{(q)}_x$ obeys the twisted Leibniz rule `(D2)` rather than the classical derivation rule, the exact commutator acquires a $q$-shift and an $O(q-1)$ correction whenever $q \in (0, 1)$ and $\hbar \neq 0$.
   - *Counterexample & repair*: `not_posOp_momOp_canonical_1d` and `not_posOp_momOp_canonical_3d` (in `AlgebraAndDerivative.lean`) construct Schwartz wavefunctions in $\mathcal{S}(\mathbb{R}, \mathbb{C})$ and $\mathcal{S}(\mathbb{R}^3, \mathbb{C})$ violating $[\hat{x}, \hat{p}_x]\psi = i\hbar\psi$ at $(1)$ and $(1,1,1)$. `posOp_momOp_comm_exact`, `posOp_momOp_comm_exact'`, and `posOp3D_momOp3D_comm_exact` prove the exact identity $[\hat{x}, \hat{p}_x]f(x) = i\hbar f(q^{-1}x) - (q - 1)x(\hat{p}_x f)(x)$, and `posOp_momOp_comm_tendsto_one` recovers $i\hbar f(x)$ in the classical limit $q \to 1^-$.

3. **Equipped Hilbert space inclusion and $L^2$ Fock vacuum (`Quantum-algebras.tex`, Sec. 4, L106 & L112–123)**:
   - *Statement discrepancy*: L106 writes $(\mathcal{S}^* \subset H_z^*, \mathcal{S})$ with the inclusion reversed; in fact $H_z^* \hookrightarrow \mathcal{S}^*$, whereas Dirac functionals $\delta_{x_0} \in \mathcal{S}'$ do not lie in $L^2(\mathbb{R})$. Furthermore, L112–116 constructs a nonzero Fock vacuum $\psi_0$ inside the separable Hilbert space $H_z \approx L^2(\mathbb{R}, \mathbb{C})$ from $D^{(q)}_x \psi_0 = 0$, and derives raising/lowering relations as if $D^{(q)}_x \psi_0 = 0$ forced $\psi_0$ to be $q$-invariant.
   - *Counterexample & repair*: `delta_notMem_range_lp_toTemperedDistributionCLM` (in `EquippedSpaces.lean`) proves $\delta_{x_0}$ is outside the range of $L^2(\mathbb{R}, \mathbb{C}) \hookrightarrow \mathcal{S}'(\mathbb{R}, \mathbb{C})$. `no_nonzero_l2_vacuum_real`, `no_nonzero_l2_vacuum_complex`, and `no_nonzero_l2_vacuum_complex_ae` prove that for $q \in (0, 1)$, any $\psi_0 \in L^2(\mathbb{R})$ with $D^{(q)}_x \psi_0 = 0$ a.e. must be $0$. Moreover, `exists_symmQDeriv_zero_not_fockLadder` (`oscillatingVacuum`) satisfies $D^{(q)}_x \psi_0(x) = 0$ for all $x \neq 0$ (being $q^2$-periodic and $q$-antiperiodic) while failing the Fock ladder relation; adding continuity at $0$ forces $\psi_0$ to be constant (`eq_const_of_symmQDerivComplex_eq_zero_of_continuousAt_zero`), and the full Fock ladder and number-operator eigenvalue equation $\hat{N}\psi_n = [n]_q \psi_n$ are realized in $\mathcal{S}'(\mathbb{R}, \mathbb{C})$ (`fockStateDist`, `smulLeftCLM_x_fockStateDist`, `symmQDerivComplex_fockStateDist_succ`, `symmNumberOpDist_fockStateDist`).

4. **Half-line deformed integral lower summation index (`Quantum-algebras.tex`, Sec. 5, L141)**:
   - *Statement discrepancy*: The display formula writes $\int_0^\infty f(x)\,d_q x = (q^{-1} - q)\sum_{n=0}^{\infty} q^{2n+1} f(q^{2n+1})$, omitting the negative indices $n < 0$ (sampling $q^{2n+1} > 1$, as noted later in L170, L176, and L236).
   - *Counterexample & repair*: `literal_halfLine_integral_misses_neg_indices` (in `DeformedIntegrals.lean`) produces a compactly supported smooth Schwartz function $\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{R})$ supported in $(1, \infty)$ for which the $n \ge 0$ sum vanishes while the full positive-ray sum `symmHalfLineJacksonIntegral q φ` equals $(q^{-1}-q)q^{-1} > 0$. `symmHalfLineJacksonIntegral`, `symmHalfLineJacksonC`, and `symmHalfLineJacksonIntegral_summable_schwartz` establish convergence of the full $\mathbb{Z}$-indexed sum on $\mathcal{S}(\mathbb{R}, \mathbb{C})$.

5. **Fundamental theorems of symmetric $q$-calculus (`Quantum-algebras.tex`, Sec. 6, L193 & L199)**:
   - *Statement discrepancy*: L193 writes $D_x^{(q)} \int_0^b f(t)_q\,dt = f(x)$ with a fixed upper endpoint $b$ rather than variable $x$; L199 writes $\int_0^b D_x^{(q)}[f(x)]_q\,dx = f(b)$, omitting the $-f(0)$ boundary term (flagged in L202).
   - *Counterexample & repair*: `literal_ftc1_fixed_upper_limit_false` and `literal_ftc1_fixed_upper_limit_gaussian_false` refute the fixed-$b$ derivative whenever $f(x) \neq 0$, while `literal_ftc2_without_f0_false` refutes the omitted-$f(0)$ integral on constants and `symmGaussian` (in `IntegralEquations.lean`). `ftc1_repaired` ($D_x^{(q)} \int_0^x f(t)\,d_q^{\mathrm{sym}} t = f(x)$) and `ftc2_repaired` ($\int_0^b D_x^{(q)} f(x)\,d_q^{\mathrm{sym}} x = f(b) - f(0)$) prove the exact identities.

6. **Parameter quantification in integral equation `\eqref{eq:11}` (`Quantum-algebras.tex`, Sec. 6, L212–229)**:
   - *Statement discrepancy*: Reading $\int_0^b h(x)\,d_q^{\mathrm{sym}} x = F(b)$ for a single fixed pair $(q, b)$ with $q \in (0, 1)$ and $b \neq 0$ does not determine $h$ uniquely at the sample nodes $b q^{2n+1}$; uniqueness requires quantifying over all $b \in \mathbb{R}$ (for fixed $q$) or over all $q \in (0, 1)$ (for fixed $b$, matching L223's phrase "for any allowed $q$").
   - *Counterexample & repair*: `eq11_nonunique_for_fixed_q_b` (in `IntegralEquations.lean`) constructs distinct Schwartz functions with identical symmetric Jackson integral at a fixed $(q, b)$ that differ at $b q$. `eq11_unique_forall_b` proves uniqueness on $\mathbb{R}\setminus\{0\}$ when equality holds for all $b \in \mathbb{R}$, and `eq11_unique_fixed_b_forall_q` (together with `eq11_unique_fixed_b_forall_q_nodes`) proves uniqueness on the open segment $(0, b)$ when equality holds for all $q \in (0, 1)$.
