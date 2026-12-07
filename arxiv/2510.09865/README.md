# Analyticity for Double Wall Carbon Nanotubes Modeled as Timoshenko Beams with Kelvin-Voigt and Intermediate Damping

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2510.09865v1` (*Analyticity for Double Wall Carbon Nanotubes Modeled as Timoshenko Beams with Kelvin-Voigt and Intermediate Damping*, by Fredy Maglorio Sobrado Suárez, Gilson Tumelero, Jackson Luchesi, Marieli Musial Tumelero, and Santos Richard Wieller Sanguino Bejarano).

All sound definitions, operator constructions, well-posedness theorems, uniform exponential stability theorems (for all $(\alpha, \beta) \in [0, 1]^2$), and single-Timoshenko stability theorems (for all $\alpha \in [0, 1]$) are formally proved under standard Lean axioms. For Section 5 (`Lemma 9` items (i)–(ii) and `Theorem AnaliticidadeS2`) and Section 6 (single-Timoshenko analyticity), the literal claim of analyticity over the full parameter square $[0, 1]^2$ (respectively $[0, 1]$) is formally refuted under all standing paper hypotheses whenever $\alpha \in [0, 1/2)$ or $\beta \in [0, 1/2)$, and sharply characterized as holding **if and only if** $(\alpha, \beta) \in [1/2, 1]^2$ (respectively $\alpha \in [1/2, 1]$).

## Formalization Notes

1. **Complex-conjugation sign error in `Lemma 9` (i)–(ii) (`NanoarXiv10102025.tex:910–922`, `NanoarXiv10102025.tex:935–939`, `arXiv:2510.09865v1`):**
   In the proof of `Lemma 9` (i), substituting equation `(eqIIlema09)` for $A_* v$ into the second slot of the sesquilinear inner product $\langle \tilde{v}, A_* v \rangle$ (which is linear in the first slot and conjugate-linear in the second slot, as defined in Section 2 at `NanoarXiv10102025.tex:383`) gives
   $$\left\langle \tilde{v}, -i\lambda \frac{\rho_2}{b_1}\tilde{v} \right\rangle = +i\lambda \frac{\rho_2}{b_1}\|\tilde{v}\|^2,$$
   rather than $-i\lambda \frac{\rho_2}{b_1}\|\tilde{v}\|^2$. Moving this term to the left-hand side therefore yields the equipartition identity with a **minus** sign:
   $$\lambda\left(\|A_*^{1/2} v\|^2 - \frac{\rho_2}{b_1}\|\tilde{v}\|^2\right) = \mathrm{Im}\{\cdots\},$$
   formalized as `dwcnt_equipartition_first`, `dwcnt_equipartition_second`, and `timoshenko_rotational_equipartition`. Because the two positive terms $\|A_*^{1/2} v\|^2$ and $\frac{\rho_2}{b_1}\|\tilde{v}\|^2$ cancel near the rotational resonance $\lambda_n = \sqrt{b_1/\rho_2}\,\sigma_n$ ($\sigma_n = n\pi/l$), the paper's estimate $|\lambda|(\|A_*^{1/2}v\|^2 + \|\tilde{v}\|^2) \le C_\delta \|F\|_{\mathcal{H}}\|U\|_{\mathcal{H}}$ fails under all standing positivity hypotheses (`NanotubeCoefficients`, `TimoshenkoCoefficients`) whenever $\alpha < 1/2$ (`Papers.arxiv_2510_09865.not_dwcnt_lemma9_i_of_lt_half`) and analogously for $(z, \tilde{z})$ whenever $\beta < 1/2$ (`Papers.arxiv_2510_09865.not_dwcnt_lemma9_ii_of_lt_half`). Along the high-frequency resonant eigenmode sequence at $\lambda_n = \sqrt{b_1/\rho_2}\,\sigma_n$, the resolvent satisfies $\|\lambda_n (i\lambda_n I - \mathbb{B})^{-1}\| \ge c\,\sigma_n^{1-2\alpha} \to \infty$ as $n \to \infty$, violating the Liu–Zheng necessary condition for analyticity (`LiuZAnalyticity`) and refuting `Theorem AnaliticidadeS2` (`NanoarXiv10102025.tex:1016–1018`; `Papers.arxiv_2510_09865.not_dwcnt_analyticity_on_unit_square`, `Papers.arxiv_2510_09865.not_dwcntSemigroup_isAnalytic_of_lt_half_left`, `Papers.arxiv_2510_09865.not_dwcntSemigroup_isAnalytic_of_lt_half_right`, and `Papers.arxiv_2510_09865.not_dwcntSemigroup_isAnalytic_of_not_mem_half_one`) as well as the Section 6 single-Timoshenko analyticity claim on $[0, 1/2)$ (`NanoarXiv10102025.tex:1068–1072`; `Papers.arxiv_2510_09865.not_timoshenko_analyticity_on_unit_interval`, `Papers.arxiv_2510_09865.not_timoshenkoSemigroup_isAnalytic_of_lt_half`, and `Papers.arxiv_2510_09865.not_timoshenkoSemigroup_isBoundedAnalytic_of_lt_half`). Conversely, when $\alpha \ge 1/2$ (respectively $\beta \ge 1/2$), the fractional dissipation bound $\|A_*^{\alpha/2} \tilde{v}\|^2 \le C \|F\|_{\mathcal{H}}\|U\|_{\mathcal{H}}$ supplies the missing control on $|\lambda|\|\tilde{v}\|^2$ (via interpolation with $A_*^{1/2} v$), establishing the sharp repairs and full `iff` characterizations on $[1/2, 1]^2$ (`Papers.arxiv_2510_09865.dwcnt_lemma9_i`, `Papers.arxiv_2510_09865.dwcnt_lemma9_ii`, `Papers.arxiv_2510_09865.dwcntSemigroup_isAnalytic_of_mem_Icc_half_one`, `Papers.arxiv_2510_09865.dwcntSemigroup_isBoundedAnalytic_of_mem_Icc_half_one`, `Papers.arxiv_2510_09865.dwcntSemigroup_isAnalytic_iff`, `Papers.arxiv_2510_09865.dwcntSemigroup_isBoundedAnalytic_iff`) and on $[1/2, 1]$ for the single Timoshenko system (`Papers.arxiv_2510_09865.timoshenkoSemigroup_isAnalytic_of_mem_Icc_half_one`, `Papers.arxiv_2510_09865.timoshenkoSemigroup_isBoundedAnalytic_of_mem_Icc_half_one`, `Papers.arxiv_2510_09865.timoshenkoSemigroup_isAnalytic_iff`, `Papers.arxiv_2510_09865.timoshenkoSemigroup_isBoundedAnalytic_iff`). Standing-hypothesis non-vacuity is formally witnessed on concrete physical coefficients by `Papers.arxiv_2510_09865.physical_dwcnt_wellPosedness_witness`, `Papers.arxiv_2510_09865.dwcntSemigroup_physical_analytic_witness`, `Papers.arxiv_2510_09865.dwcntSemigroup_physical_nonanalytic_witness`, and `Papers.arxiv_2510_09865.timoshenkoSemigroup_physical_analyticity_witness`. Downstream analyticity claims on $[0, 1]^2 \setminus [1/2, 1]^2$ (`Theorem AnaliticidadeS2`) and on $[0, 1/2)$ for the decoupled Timoshenko semigroup $S_1(t)$ (Section 6) depend on the `Lemma 9` (i)–(ii) bounds and are formally proved false above (with zero conditional wrappers), while their sharp valid domains $[1/2, 1]^2$ and $[1/2, 1]$ are proved in full.
2. **Independent validity of `Lemma 9` (iii)–(iv) and `Lemma 10` on all of $[0, 1]^2$:**
   Although the paper's proof of `Lemma 9` (iii)–(iv) (`NanoarXiv10102025.tex:952–980`) invokes item (i) to absorb $|\lambda|\|v_x\|^2$, testing the first and third beam equations directly against $\tilde{u}$ and $\tilde{y}$ using Kelvin–Voigt dissipation $\|\tilde{u}_x - \tilde{v}\|^2 \le C\|F\|\|U\|$ proves both `Lemma 9` (iii)–(iv) (`dwcnt_lemma9_iii`, `dwcnt_lemma9_iv`) and `Lemma 10` (`dwcnt_lemma10_first`, `dwcnt_lemma10_second`) across the entire square $[0, 1]^2$.

## Module Structure

All declarations live in `namespace Papers.arxiv_2510_09865` and are re-exported by `Papers/arxiv_2510_09865.lean`:

- `Papers/arxiv_2510_09865/Defs.lean`: Physical parameter record `NanotubeCoefficients`, 1D Dirichlet/Neumann fractional operators `A` and `A_*`, eigenbases, Parseval/IBP identities (`Eq09HC`, `E10HC`, `Eq11HC`), Section 2 auxiliary theorems (`THY`, `Lions-Landau-Kolmogorov`, `TLiuZ`), and phase-space carrier `EnergyPhaseSpace`.
- `Papers/arxiv_2510_09865/PhaseSpace.lean`: Complex energy inner product, norm, Hilbert completeness, total energy `totalEnergy` (`Energia01`), and component coercivity bounds.
- `Papers/arxiv_2510_09865/Operator.lean`: Coupled DWCNT operator `dwcntOperator` ($\mathbb{B}$) with exact domain `DOMINIOBcorr`, variational inner-product identities, density, and dissipativity (`disi`).
- `Papers/arxiv_2510_09865/WellPosedness.lean`: Variational Lax–Milgram proof of $0 \in \rho(\mathbb{B})$, contraction semigroup `dwcntSemigroup`, mild and classical Cauchy well-posedness, exact energy dissipation derivative (`Dissipa01`), iterated-domain $C^{k-j}$ regularity (Section 2 unnumbered theorem), and physical well-posedness witness.
- `Papers/arxiv_2510_09865/ExponentialStability.lean`: Section 4 spectral characterization (`LiuZExponential`), dissipation and velocity bounds (`dis-10`, `Estima01DExp`–`Estima05Dexp`), `Lemma 1`, `Lemma 2`, $i\mathbb{R} \subseteq \rho(\mathbb{B})$ (`EImaginary`), uniform exponential stability (`TDExponential`) on all of $[0, 1]^2$, and physical witness.
- `Papers/arxiv_2510_09865/Analyticity.lean`: Section 5 spectral characterization (`LiuZAnalyticity`), `Lemma 10` and `Lemma 9` (iii)–(iv) on $[0, 1]^2$, corrected equipartition identities, sharp `Lemma 9` (i)–(ii) on $[1/2, 1]$, analyticity and bounded analyticity on $[1/2, 1]^2$, Section 7 stability corollary, and physical witness.
- `Papers/arxiv_2510_09865/AnalyticitySharpness.lean`: High-frequency resonant eigenmode sequences refuting `Lemma 9` (i)–(ii) and `Theorem AnaliticidadeS2` on $[0, 1]^2 \setminus [1/2, 1]^2$, sharp `iff` characterizations (`dwcntSemigroup_isAnalytic_iff`, `dwcntSemigroup_isBoundedAnalytic_iff`), literal disproof `not_dwcnt_analyticity_on_unit_square`, and physical non-analyticity witness.
- `Papers/arxiv_2510_09865/SingleTimoshenkoDefs.lean`: Section 6 single Timoshenko system coefficients, operators, energy phase space $\mathcal{H}_1$, Hilbert completeness, and coercivity bounds.
- `Papers/arxiv_2510_09865/SingleTimoshenkoOperator.lean`: Section 6 generator $\mathbb{B}_1$, variational identities, density, and dissipativity.
- `Papers/arxiv_2510_09865/SingleTimoshenkoStability.lean`: Section 6 Lax–Milgram invertibility $0 \in \rho(\mathbb{B}_1)$, contraction semigroup $S_1(t)$, $i\mathbb{R} \subseteq \rho(\mathbb{B}_1)$, and uniform exponential stability for all $\alpha \in [0, 1]$.
- `Papers/arxiv_2510_09865/SingleTimoshenkoAnalyticity.lean`: Section 6 analyticity on $[1/2, 1]$, resonant eigenmode disproof on $[0, 1/2)$, literal disproof `not_timoshenko_analyticity_on_unit_interval`, sharp `iff` characterizations, and physical witness.

## Theorem Mapping

| Source Item (`NanoarXiv10102025.tex`) | Lean Declaration (`Papers.arxiv_2510_09865.*`) | Status |
| :--- | :--- | :--- |
| Section 2 (`Eq09HC`, `E10HC`, `Eq11HC`, L426–437) | `norm_dirichletRpow_add_half_eq`, `norm_neumannRpow_add_half_eq`, `inner_neumannRpow_dirichletDeriv_eq_neg` | Proved |
| Theorem `THY` (Hille–Yosida, L439–445) | `hille_yosida_contraction_iff` | Proved |
| Theorem `Lions-Landau-Kolmogorov` (`ILLK`, L453–458) | `lions_interpolation_dirichlet`, `lions_interpolation_neumann` | Proved |
| Theorem `TLiuZ` (Liu–Zheng 1.2.4, L459–461) | `liu_zheng_contraction_generation` | Proved |
| Theorem (weak/mild & $C^{k-j}$ regularity, L464–470) | `exists_unique_mildSolution_dwcnt`, `dwcntSemigroup_isClassicalSolution`, `dwcntSemigroup_iteratedDomain_contDiffOn` | Proved |
| Section 3 energy & dissipation (`Energia01`, `Dissipa01`, L515–523) | `totalEnergy`, `hasDerivWithinAt_totalEnergy_dwcntSemigroup`, `antitoneOn_totalEnergy_dwcntSemigroup` | Proved |
| Section 3 phase space, $\mathbb{B}$, dissipativity, $0 \in \rho(\mathbb{B})$ (L525–636) | `EnergyPhaseSpace`, `dwcntOperator`, `dense_dwcntOperator_domain`, `isDissipative_dwcntOperator`, `zero_mem_resolventSet_dwcntOperator`, `dwcntSemigroup` | Proved |
| Theorem `LiuZExponential` (L643–654) | `liu_zheng_exponential_stability_iff` | Proved |
| Remark `EqvExponencial` & `dis-10`–`Estima05Dexp` (L656–735) | `dissipation_bound_dwcnt`, `exists_dwcnt_imag_shift_bound` | Proved |
| Lemma `Lemma1` (`Estima02Dexp`, L698–704) | `dwcnt_lemma1` | Proved on $[0, 1]^2$ |
| Lemma `Lemma2` (`Item02Lemma2`, `Item03Lemma2`, L740–749) | `dwcnt_lemma2_first`, `dwcnt_lemma2_second` | Proved on $[0, 1]^2$ |
| Lemma `EImaginary` ($i\mathbb{R} \subset \rho(\mathbb{B})$, L851–857) | `imag_mem_resolventSet_dwcntOperator` | Proved on $[0, 1]^2$ |
| Theorem `TDExponential` (L875–877) | `dwcntSemigroup_isUniformlyExponentiallyStable` | Proved on $[0, 1]^2$ |
| Theorem `LiuZAnalyticity` (L893–905) | `liu_zheng_analytic_semigroup_iff`, `liu_zheng_bounded_analytic_semigroup_iff` | Proved |
| Lemma `Lemma9` (iii)–(iv) (L916–921) | `dwcnt_lemma9_iii`, `dwcnt_lemma9_iv` | Proved on $[0, 1]^2$ |
| Lemma `Lemma9` (i)–(ii) (L910–915) | `dwcnt_lemma9_i`, `dwcnt_lemma9_ii` ($[1/2, 1]$); `not_dwcnt_lemma9_i_of_lt_half`, `not_dwcnt_lemma9_ii_of_lt_half` ($[0, 1/2)$) | Refuted on $[0, 1/2)$, sharply repaired on $[1/2, 1]$ |
| Lemma `Lemma10` (L987–996) | `dwcnt_lemma10_first`, `dwcnt_lemma10_second` | Proved on $[0, 1]^2$ |
| Theorem `AnaliticidadeS2` (L1016–1018) | `not_dwcnt_analyticity_on_unit_square`, `dwcntSemigroup_isAnalytic_iff`, `dwcntSemigroup_isAnalytic_of_mem_Icc_half_one` | Refuted on $[0, 1]^2 \setminus [1/2, 1]^2$, sharply characterized iff $(\alpha, \beta) \in [1/2, 1]^2$ |
| Section 6 single Timoshenko system (L1028–1072) | `timoshenkoSemigroup`, `timoshenkoSemigroup_isUniformlyExponentiallyStable`, `not_timoshenko_analyticity_on_unit_interval`, `timoshenkoSemigroup_isAnalytic_iff` | Well-posed & exp. stable on $[0, 1]$; analyticity refuted on $[0, 1/2)$ & sharply characterized iff $\alpha \in [1/2, 1]$ |
| Section 7 analyticity $\Rightarrow$ exponential stability (L1074–1076) | `isUniformlyExponentiallyStable_of_imag_analytic_bound`, `dwcnt_isUniformlyExponentiallyStable_of_imag_analytic_bound` | Proved |

## Reusable Library Contributions

General, paper-independent infrastructure developed alongside this formalization:

- `PaperLib.Analysis.UnboundedOperator.SpectralInterpolation` (eigenbasis calculus for fractional powers, spectral-gap inequalities, and Lions' interpolation)
- `PaperLib.Analysis.PDE.IntervalLaplacian.{Basic,Spectrum,Derivatives,Sobolev}` (1D Dirichlet and zero-mean Neumann Laplacians, trigonometric Hilbert bases, weak derivatives, and Sobolev/boundary-value theory)
- `PaperLib.Analysis.SectorialCalculus.{IteratedOrbit,ImaginaryResolvent}` (iterated-domain $C^{k-j}$ regularity and complex Hille–Yosida / Liu–Zheng imaginary-axis resolvent characterization of bounded analytic semigroups)

## Source & Attribution

- **Title**: *Analyticity for Double Wall Carbon Nanotubes Modeled as Timoshenko Beams with Kelvin-Voigt and Intermediate Damping*
- **Author(s)**: Fredy Maglorio Sobrado Suárez, Gilson Tumelero, Jackson Luchesi, Marieli Musial Tumelero, Santos Richard Wieller Sanguino Bejarano
- **Copyright**: Copyright © 2025 Fredy Maglorio Sobrado Suárez, Gilson Tumelero, Jackson Luchesi, Marieli Musial Tumelero, Santos Richard Wieller Sanguino Bejarano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.09865 (`arXiv:2510.09865v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
