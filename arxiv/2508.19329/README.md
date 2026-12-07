# No-go theorem for single time-reversal invariant symmetry-protected Dirac fermions in 3+1d

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2508.19329v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *No-go theorem for single time-reversal invariant symmetry-protected Dirac fermions in 3+1d*
- **Author(s)**: Lei Gioia, Anton A. Burkov, Taylor L. Hughes
- **Copyright**: Copyright © 2025 Lei Gioia, Anton A. Burkov, Taylor L. Hughes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.19329 (`arXiv:2508.19329v1`); arXiv cond-mat.str-el (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical sections, theorems, corollaries, tables, and
converse lattice models of `arXiv:2508.19329v1` under standard Lean axioms:

- **Renormalization-group symmetry map and IR Dirac algebra** (Sections 2, 3.1–3.2, Appendix A):
  RG group homomorphism from surjective operator maps, single-Weyl mass protection, Weyl-basis
  Dirac Clifford algebra, 6-dimensional Nambu Dirac mass completeness and single-mass gap
  identity, `Sym₂(ℂ)` mass actions, all 8 rows of Table 2 (`tab:symtomass`), and Lorentz-breaking
  momentum-shift terms (`eq:IRactionbroken`).
- **Symmetry quotients, Case 1 centralizer rigidity, and Case 2 normalizer** (Sections 3.3–3.5):
  `U(2) ≃* (U(1)_A × SU(2)) ⧸ ℤ₂`, `G_IR_bar = (U(2) ⋊ ℤ₄^T) ⧸ ℤ₂`, Case 1 centralizer
  `C_{U(2)}(U(1)_V)` and `Θ`-extended subgroup (`eq:prot`), time-reversal rigidity (`eq:nom`,
  `eq:centerIRgroup`), odd-order point-group obstruction (`ℤ₃`), Case 2 `Pin⁻(2)` normalizer
  (with the repaired anti-unitary coset in `arxiv.tex:805`), and finite-order vortex mass-plane
  rotations `M(α, β)`.
- **4+1d Chern–Simons anomaly differential forms and no-go theorems** (Sections 1–2, 3.4–3.5):
  bulk 4+1d Weyl and Dirac Chern–Simons 5-forms on smooth manifolds (`TauCeti.SmoothForm`),
  Stokes' theorem gauge invariance and UV–IR pullbacks (`eq:weylIRanomaly`, `eq:Omega`,
  `eq:OmegaUVinternal`, `eq:OmegaUVsimp`, `eq:OmegaUV`), time-reversal invariance on closed
  oriented 5-manifolds and `πℤ` matching quantization, disclination IQH and layer `θ`-term
  reductions, Higgsed Chern insulator pump reduction (`eq:Ahiggs`, `eq:phiIR`), concrete `ℝ⁴`/`ℝ⁵`
  non-vanishing witnesses, continuous `U(1)` winding classification (`eq:nontrivialwrapping`),
  Nielsen–Ninomiya in 3+1d, Corollaries 1–2 (`thm:nodirac`, `thm:noweyl`), and Theorem 1 (`thm:1`)
  together with a concrete non-vacuity witness on `(U(1)_V ⋊ ℤ₄^T) ⧸ ℤ₂`. As in the source paper,
  physical anomaly-free on-site gaugeability and Chern-pump quantization inputs appear explicitly
  as hypotheses of the anomaly-matching no-go theorems rather than being axiomatized globally; the
  free-fermion Bloch band theorems (`FreeFermionNoGo.lean`) are proved directly on
  continuous `2π`-periodic Hermitian Bloch Hamiltonians.
- **Converse lattice models and Appendices B–E** (Section 4, Table 1/`tab:results`, Appendices B–E):
  fine-tuned single-Weyl and single-Dirac models (`H_FT`), smooth cutoffs and almost-local BdG
  models (`H_8DSM`, `H_1DSM^BdG`, `S₁`, `S₂`, `C̃₂`), time-reversal-broken Weyl (`H_WSM`) and
  non-symmorphic screw-protected Dirac (`H_DSM`, LLL eigenspinors and screw-charge chiral anomaly)
  models, distorted Dirac spinel (space group 74), diamond-lattice Fu–Kane–Mele model (space
  group 227), time-reversal invariant 4-node Weyl semimetal (`H_TRSWSM`), bundled Table 1
  converse verification (`table1_converse_summary`), and Appendix E Kramers even-filling theorem.

## Section-to-Module Map

| Paper section / appendix | Lean module(s) |
| --- | --- |
| Sec. 1 (`thm:1`, `tab:results`) | `AnomalyMatching.lean`, `TRInvariantWeylAndTable1.lean` |
| Sec. 2 (`sec:NNthm`, Nielsen–Ninomiya, 5-Weyl cancellation, cubic Weyl example) | `IRDiracAlgebra.lean`, `AnomalyForms.lean`, `AnomalyWitnesses.lean`, `AnomalyMatching.lean`, `FineTunedModels.lean` |
| Sec. 3.1–3.2, App. A (`eq:weylbasis`, `eq:3dmasses`, `tab:symtomass`, `eq:IRactionbroken`) | `IRDiracAlgebra.lean` |
| Sec. 3.3–3.5 (`eq:GIRbar`, `eq:prot`, `eq:nom`, `Pin⁻(2)`, `M(α, β)`) | `SymmetryProtection.lean` |
| Sec. 3.4.2–3.4.5, Sec. 3.5.1 (`eq:Omega`, `eq:OmegaUVinternal`, `eq:OmegaUVsimp`, `eq:phiIR`, `thm:nodirac`, `thm:noweyl`) | `AnomalyForms.lean`, `AnomalyWitnesses.lean`, `AnomalyMatching.lean` |
| Sec. 4.1 (`sec:finetuned`) | `FineTunedModels.lean` |
| Sec. 4.2 (`sec:nononsiteU(1)`, Examples 1–3) | `SmoothCutoffs.lean`, `AlmostLocalModels.lean` |
| Sec. 4.3, App. B (`sec:TbrokenWeyl`, `sec:nonsymDirac`, LLL spinors) | `TRBrokenConverse.lean`, `TRBrokenLandauLevels.lean` |
| Sec. 4.4.1–4.4.2, App. C–D (distorted spinel, diamond FKM) | `SpinelAndFKMModels.lean` |
| Sec. 4.4.3 (`sec:TinvariantWeyl`, `tab:results`) | `TRInvariantWeylAndTable1.lean` |
| App. E (`sec:pottingsoil`, Kramers even filling & 2-band Bloch no-go) | `FreeFermionNoGo.lean` |
| Shared Pauli / Kronecker matrix utilities | `MatrixPauliTools.lean` |
| Umbrella re-export | `Papers/arxiv-2508.19329.lean` |

## Formalization Notes

All items below refer strictly to the compiled text of `arXiv:2508.19329v1`
(`arxiv.tex`). None affect the main physical conclusions of the
paper; each entry records the exact source location, a counterexample in Lean, and the repaired
statement proved in the formalization.

1. **Sign of the Weyl-basis charge-conjugation matrix (`eq:weylbasis`, `arxiv.tex:349, 354`)**:
   Line 349 defines $\hat{C} \equiv i\gamma^0\gamma^2$, while `eq:weylbasis` (line 354) sets
   $\gamma^0 = \sigma^x$, $\gamma^2 = i\sigma^y s^y$, and $\hat{C} = i\sigma^z s^y$. With those
   $\gamma$-matrices, $i\gamma^0\gamma^2 = i(\sigma^x)(i\sigma^y) \otimes s^y = -i\sigma^z s^y$,
   differing by an overall minus sign from $i\sigma^z s^y$. `IRDiracAlgebra.lean` proves
   `chargeConjTrue_eq_neg_paper` (`chargeConjTrue = -chargeConjPaper`),
   `chargeConjTrue_ne_paper` (`chargeConjTrue ≠ chargeConjPaper`), and `chargeConjTrue_conj_gamma`.

2. **Anti-unitary coset in the Case 2 normalizer (`arxiv.tex:805`)**:
   Line 805 writes $N_{\bar{G}_{\mathrm{IR}}}(U(1)_V) = (U(1)_A \times \mathrm{Pin}^-(2))/\mathbb{Z}_2$.
   In $\bar{G}_{\mathrm{IR}} = (U(2) \rtimes \mathbb{Z}_4^T)/\mathbb{Z}_2$, the anti-unitary
   time-reversal generator $\bar{\Theta}$ conjugates $e^{i\theta\tau^z} \mapsto e^{-i\theta\tau^z}$
   and therefore normalizes $U(1)_V$, yet does not lie in the unitary subgroup
   $(U(1)_A \times \mathrm{Pin}^-(2))/\mathbb{Z}_2 \subset U(2)$. The printed right-hand side is
   the unitary normalizer $N_{U(2)}(U(1)_V)$; the full normalizer in $\bar{G}_{\mathrm{IR}}$ includes
   the anti-unitary coset generated by $\bar{\Theta}$. `SymmetryProtection.lean` proves
   `eq805_thetaBar_mem_normalizer`, `eq805_thetaBar_notMem_unitaryNormalizer`, and the repaired
   identity `normalizer_u1V_in_GIRBar_pin2`.

3. **Prefactor $1/2$ in the Higgsed vortex gauge variation (`eq:vortexgaugenoninv`, `arxiv.tex:849–856`)**:
   `eq:phiIR` (line 849) gives
   $\Omega_{\mathrm{IR}} = \frac{1}{2}\int_{\partial\mathcal{M}} \frac{d\beta}{2\pi} \wedge A_V \wedge \frac{dA_V}{2\pi}$,
   and under $A_V \mapsto A_V + d\phi$, `eq:vortexgaugenoninv` (line 856) omits the prefactor
   $1/2$ in $\delta\Omega_{\mathrm{IR}}$. Since $d(A_V + d\phi) = dA_V$, the exact variation of
   the 4-form integrand retains the factor $1/2$. `AnomalyForms.lean` proves
   `vortexPumpBoundaryForm_gauge_variation` and the concrete $\mathbb{R}^4$ witness
   `vortexPump_eq856_factor_half_discrepancy` (`2 • δTrue = δPaper ∧ δTrue ≠ δPaper`).

4. **Sign of $\frac{1}{2}\sin k_z\,\sigma^x s^z$ in the non-symmorphic Dirac semimetal (`eq:nonsymdirac`, `arxiv.tex:1130`)**:
   `eq:nonsymdirac` (line 1130) writes $+\frac{1}{2}\sin k_z\,\sigma^x s^z$ alongside the
   screw-rotation symmetry $C_2^z(\mathbf{k}) = i \begin{pmatrix} 0 & 1 \\ e^{ik_z} & 0 \end{pmatrix}_\sigma s^z$
   (line 1140), which fails to preserve the Hamiltonian at $\mathbf{k} = (0, 0, \pi/2)$. Flipping
   the sign to $-\frac{1}{2}\sin k_z\,\sigma^x s^z$ restores exact $C_2^z(\mathbf{k})$ invariance
   everywhere in the Brillouin zone while preserving the unique Dirac node at $\mathbf{k} = 0$ and
   broken time-reversal symmetry. `TRBrokenConverse.lean` proves `hDSMPaper_fails_c2zScrew`,
   `hDSMRepaired_c2zScrew`, `hDSMRepaired_unique_node_Icc`, and `hDSMRepaired_breaks_tr`.

5. **Radicand sign and $C_{2z}^z$ eigenvalues of Appendix B lowest Landau levels (`arxiv.tex:1627–1640`)**:
   Lines 1627 and 1633 normalize $|u_1^-\rangle$ and $|u_2^-\rangle$ by $\frac{1}{2\sqrt{-2+\sqrt{2}}}$
   (where $-2 + \sqrt{2} < 0$ has no real square root; the unit normalization factor is
   $\frac{1}{2\sqrt{2 - \sqrt{2}}}$), and line 1640 omits the factor $i$ in the $C_{2z}^z$
   eigenvalues ($-i e^{ik_z/2}$ and $+i e^{ik_z/2}$ at $\tilde{a} = 1$). `TRBrokenLandauLevels.lean`
   proves `appB_radicand_neg`, `appB_no_real_sqrt`, `c2zScrew_u1Minus_ne_paper_eigenvalue`,
   `c2zScrew_u1Minus`, `c2zScrew_u2Minus`, and exact `hAxisMass` eigenvalues.

6. **Reciprocal lattice vector label for $T'$ in Appendix C (`arxiv.tex:1733`)**:
   Line 1733 writes $T' \equiv T' + \mathbf{g}_3 = (\pi, \pi, 2\pi)$ (with $a = b = c = 1$). With
   $T' = (\pi/a, -\pi/b, 0)$, $\mathbf{g}_2 = 2\pi(0, 1/b, 1/c)$, and
   $\mathbf{g}_3 = 2\pi(1/a, 0, 1/c)$ (`arxiv.tex:1182–1184`), it is $T' + \mathbf{g}_2 = (\pi/a, \pi/b, 2\pi/c)$
   that lies on the $k_x = \pi/a, k_y = \pi/b$ axis, whereas
   $T' + \mathbf{g}_3 = (3\pi/a, -\pi/b, 2\pi/c) \ne (\pi, \pi, 2\pi)$. `SpinelAndFKMModels.lean`
   proves `spinel_Tp_add_g2` and `spinel_Tp_add_g3_ne`.

7. **Dimensionless argument $k_z/(2a)$ vs $k_z a / 2$ and prefactor $a$ in Appendix D (`arxiv.tex:1935–1937`)**:
   Lines 1935–1937 write $-8\lambda_{\mathrm{SO}} a \sin\left(\frac{k_z}{2a}\right) s^z\sigma^z$
   and arguments $\frac{k_z}{2a}$, $\frac{k_z}{4a}$ in $H_{\mathrm{axis}}$ along the
   $k_x = 0, k_y = 2\pi/a$ axis from $X^y$ to $X^x + \mathbf{g}_1$. Replacing
   $k_z/(2a) \mapsto k_z a/2$, $k_z/(4a) \mapsto k_z a/4$, and
   $-8\lambda_{\mathrm{SO}} a \sin(\cdots) \mapsto -8\lambda_{\mathrm{SO}} \sin(k_z a/2)$ makes every
   argument dimensionless and matches both endpoints and first-order $k_z$-derivatives
   (`arxiv.tex:1236`) for all $a \ne 0$. `SpinelAndFKMModels.lean` proves `fkmHAxis_discrepancy`,
   `fkmHAxisFullRepaired_on_axis`, `fkmHAxisFullRepaired_endpoints`, and `fkmHAxisRepaired_hasDerivAt`.

8. **Time-reversal parity of $m\sigma^z$ vs $ms^z$ in Appendix D (`arxiv.tex:1955`)**:
   Line 1955 refers to $m\sigma^z$ as a "time-reversal breaking mass". Under $\Theta = -is^y\mathcal{K}$,
   $m\sigma^z$ is time-reversal even ($\Theta(m\sigma^z)\Theta^{-1} = +m\sigma^z$), whereas the
   spin-Zeeman term $ms^z$ (used in App. C, line 1849) is time-reversal odd. `SpinelAndFKMModels.lean`
   proves `fkm_sigmaZ_tr_even_vs_sZ_tr_odd`.
