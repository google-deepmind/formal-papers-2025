# Expected Values for SUSY Hierarchies of Jaynes-Cummings Hamiltonians (`arXiv:2512.12647v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Expected values for SUSY hierarchies of Jaynes-Cummings Hamiltonians* (`arXiv:2512.12647v3`) in namespace `Papers.arxiv_2512_12647`. All analytical definitions, excitation-number symmetry and spectral results, supersymmetric intertwining laws, unitary time-evolution formulas, atomic-inversion series and revival-time estimates, and field ladder / quadrature expectation identities in Sections 1–5 of `26_JCarxiv_revised2.tex` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms. Figures 1–11 in the source are numerical energy-level, time-evolution, expectation-value, and period plots rather than diagram-defined constructions; their parameter configurations and underlying closed-form equations are verified analytically, while the numerical plots themselves are not rendered.

## Source & Attribution

- **Title**: *Expected values for SUSY hierarchies of Jaynes-Cummings Hamiltonians*
- **Author(s)**: İsmail Burak Ateş, Şengül Kuru, Javier Negro, Ege Özkan
- **Copyright**: Copyright © 2026 İsmail Burak Ateş, Şengül Kuru, Javier Negro, Ege Özkan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.12647 (`arXiv:2512.12647v3`); DOI: https://doi.org/10.1088/1402-4896/ae6e2c; arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Resonant Fock-state evolution sign (Eq. (3.5), `26_JCarxiv_revised2.tex:376-383`, `arXiv:2512.12647v3`):** For $k = 0$ and $\delta = 0$, specializing Eq. (3.4) produces second spinor component $-i\,\mathrm{sgn}(\lambda)\sin(t\sqrt{\lambda^2(n+1)})\,\psi_{n+1} = -i\sin(\lambda\sqrt{n+1}\,t)\,\psi_{n+1}$. Writing $-i\sin(t\sqrt{\lambda^2(n+1)})\,\psi_{n+1}$ in Eq. (3.5) requires $\lambda \ge 0$ (counterexample at $\lambda = -1, n = 0, t = \pi/2$ in `Papers.arxiv_2512_12647.fockEvolution_resonant_sign_counterexample`). The formalization proves both the $\lambda \ge 0$ theorem `Papers.arxiv_2512_12647.fockEvolution_resonant` and the unrestricted theorem `Papers.arxiv_2512_12647.fockEvolution_resonant_real` valid for all $\lambda \in \mathbb{R}$; all atomic-inversion results hold for arbitrary $\lambda \in \mathbb{R}$.

## Module Map

| Module | Mathematical Content | Source Section / Equations |
| :--- | :--- | :--- |
| `Papers/arxiv_2512_12647.lean` | Public umbrella re-exporting all seven formalization modules | Full paper |
| `Papers/arxiv_2512_12647/Defs.lean` | Single-mode symmetric Fock basis, bosonic CCR $[a^-, a^+] = 1$, Glauber coherent states, spin-field operators on $\mathbb{C}^2 \otimes \mathcal{F}$, detuning, Jaynes-Cummings $H_{\mathrm{JC}}$, $k$-SUSY partner $H_{\mathrm{JC}}^{(k)}$, and excitation number $N_{\mathrm{e}}$ | Sec. 2 (Eqs. 2.1–2.6, 2.15) & Sec. 3 (Eq. 3.9) |
| `Papers/arxiv_2512_12647/SpectrumSUSY.lean` | Two-dimensional invariant subspaces $V_n$, dressed mixing coefficients and orthonormal Hilbert basis, unitary diagonalization, self-adjointness via `lpDiagonalOp`, partner spectral shift, and finite-hierarchy resonance termination | Sec. 2.1, Sec. 2.2 (Eqs. 2.7–2.10, 2.13–2.16) & Sec. 3 (Eqs. 3.1–3.2) |
| `Papers/arxiv_2512_12647/ExcitationSymmetry.lean` | Formal self-adjointness of $N_{\mathrm{e}}$, commutation symmetry $[N_{\mathrm{e}}, H_{\mathrm{JC}}] = 0$, spectrum $\mathbb{N}$ and eigenspace equivalence $V_n$, and subspace dimensions $\dim V_0 = 1$, $\dim V_n = 2$ ($n \neq 0$) | Sec. 2.1 (Eqs. 2.6–2.7) |
| `Papers/arxiv_2512_12647/SUSYIntertwining.lean` | First-order intertwining coupling $K$ and operator $L(\delta, \lambda)$, dense invariant finite-particle core, intertwining identity $L H_{\mathrm{JC}} = \tilde H_{\mathrm{JC}}^{(1)} L$ and partner step $L_k H_{\mathrm{JC}}^{(k)} = H_{\mathrm{JC}}^{(k+1)} L_k$, action on eigenstates, and exact kernel $\ker L = \mathrm{span}\{\Psi_0^-, \Psi_1^+\}$ | Sec. 2.2 (Eqs. 2.11–2.14) |
| `Papers/arxiv_2512_12647/TimeEvolution.lean` | Spectral-PVM unitary evolution $e^{-i t H_{\mathrm{JC}}}$ and $e^{-i t H_{\mathrm{JC}}^{(k)}}$, shift equivalence, Fock-state dressed expansion, invariance in $V_{n+1}$, block orthogonality, and coherent-state evolution series with domain preservation | Sec. 3 (Eqs. 3.1–3.3, 3.10–3.11) |
| `Papers/arxiv_2512_12647/AtomicInversion.lean` | Explicit Fock spinor evolution and resonant limits, generalized Rabi frequency $\Omega(n,\delta)$, Fock and coherent atomic inversion $W_n$ and $W_\alpha$, classical and revival times $t_{\mathrm{c}}, t_{\mathrm{r}}$, consecutive-partner bracket and quantitative difference bound, and Figs. 3–6 parameter admissibility | Sec. 3 & Sec. 3.1 (Eqs. 3.4–3.8, 3.12–3.15) |
| `Papers/arxiv_2512_12647/FieldQuadratures.lean` | Free radiation field coherent-state benchmark, diagonal ladder operators $a^\pm$ and Hermitian quadratures $x_1, x_2$ on `JCHilbert`, coherent expectation series and $t=0$ identities, four-mode Bohr frequency expansion of $\langle \Psi_m(t), a^- \Psi_{m+1}(t) \rangle$, field classical/revival periods $T_{\mathrm{cl}}, T_{\mathrm{rev}}$, and Figs. 7–11 parameter admissibility | Sec. 4 (Eqs. 4.1–4.2) |

## Verification

Build and audit the full formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2512_12647'
```
