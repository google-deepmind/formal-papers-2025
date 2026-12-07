# The BCS-Bogoliubov Gap Equation with External Magnetic Field and the First-Order Phase Transition

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Author**: Shuji Watanabe
- **Title**: *The BCS-Bogoliubov gap equation with external magnetic field and the first-order phase transition*
- **Preprint / Publication**: `arXiv:2501.12609v1` (Journal of Physics A: Mathematical and Theoretical 58 (2025) 045203, DOI: https://doi.org/10.1088/1751-8121/ada743)

## Formalization Notes

Notes on compiled statements in Shuji Watanabe, *"The BCS-Bogoliubov gap equation with external magnetic field and the first-order phase transition"*, `arXiv:2501.12609v1` (Journal of Physics A: Mathematical and Theoretical 58 (2025) 045203).

---

### 1. Vanishing of $\partial_H F$, $\partial_H f$, and $\partial_H \Delta$ at $H = 0$

- **Compiled source location (`arXiv:2501.12609v1`)**:
  - Section 4, Remark 4.2 and Lemma 4.3(2): states $\frac{\partial F}{\partial H}(T, H, Y) < 0$ on the closed box $D = [T_0, \tau_1] \times [0, 1.24\,T_0 / \mu_B] \times [0, Y_0]$.
  - Section 4, Proposition 4.5(3), Remark 4.6, and Corollary 4.7(3): states $\frac{\partial f}{\partial H}(T, H) < 0$ on $\Omega$ and $\frac{\partial \Delta}{\partial H}(T, H) < 0$ on $\{(T, H) \in [T_0, \tau_1] \times [0, 1.24\,T_0/\mu_B] : 0 \le H < H_c(T)\}$, with Remark 4.6 noting that the proposition and corollary apply at $H = 0$.
- **Note**:
  On the symmetric integration interval $I = [-\hbar\omega_D, \hbar\omega_D]$, differentiating $F(T, H, Y)$ at $H = 0$ yields two contributions: the boundary-shift term $\frac{a}{T}\bigl(g(\hbar\omega_D) - g(-\hbar\omega_D)\bigr)$, which vanishes because $s \mapsto s^2 + Y$ is even, and the Zeeman term proportional to $\sinh(\mu_B H / T)$, which vanishes at $H = 0$. Consequently, $\frac{\partial F}{\partial H}(T, 0, Y) = 0$ identically, and by implicit differentiation $\frac{\partial f}{\partial H}(T, 0) = 0$ and $\frac{\partial \Delta}{\partial H}(T, 0) = 0$ for $T \in [T_0, \tau_1)$.
- **Counterexamples and amended statements**:
  - Counterexamples on positive `GapParams` (and specifically `sampleGapParams` at $T_0 = 1/2$): `partialHGapFun_at_zero`, `partialHSquaredGap_at_zero`, `hasDerivWithinAt_squaredGap_H_zero`, `partialHGapSol_at_zero`, `hasDerivWithinAt_gapSol_H_zero`, and `sampleGapParams_partialH_at_zero`.
  - Sharp amended statements: for $0 < H$ with $\mu_B H / T \le 1.245$, strict negativity holds (`partialHGapFun_neg_of_pos`, `partialHSquaredGap_neg_of_pos`, `partialHGapSol_neg_of_pos`, `deriv_H_gapSol_neg`), which still implies strict decreasingness in $H$ on the full closed interval $[0, 1.245\,T/\mu_B]$ and $[0, H_c(T)]$ (`strictAntiOn_gapFun_H`, `strictAntiOn_squaredGap_H`, `strictAntiOn_gapSol_H`).

---

### 2. Choice of Lower Temperature Bound $T_0$ in Lemma 4.4

- **Compiled source location (`arXiv:2501.12609v1`)**:
  - Section 4 (definition of $D$ in Eq. (4.6)) and Lemma 4.4: introduces $T_0$ as arbitrary in $(0, \tau_1)$, defines $D = [T_0, \tau_1] \times [0, 1.24\,T_0/\mu_B] \times [0, Y_0]$, and states in the first sentence of Lemma 4.4 that $F(T, H, 0) = 0$ defines a unique $H_c(T)$ for $(T, H, 0) \in D$ before adding the condition $H_c(T_0) \le 1.24\,T_0 / \mu_B$ in the last sentence.
- **Note**:
  As $T_0 \to 0^+$, the upper magnetic-field bound $1.24\,T_0 / \mu_B$ of the box $D$ tends to $0$ while the critical magnetic field approaches a positive zero-temperature value, so $F(T_0, H, 0)$ can remain strictly positive across the entire interval $H \in [0, 1.24\,T_0 / \mu_B]$ if $T_0 \in (0, \tau_1)$ is chosen too small.
- **Counterexamples and amended statements**:
  - Concrete counterexample on `sampleGapParams`: $T_0 = 1/20 \in (0, \tau_1)$ (`sampleGapParams_one_twentieth_lt_criticalTemp`) satisfies $F(1/20, H, 0) > 0$ for every $H \in [0, 1.24\,(1/20)/\mu_B]$ (`sampleGapParams_one_twentieth_maxH_pos`), so $F(1/20, H, 0) = 0$ has no root in the box slice at $T_0 = 1/20$.
  - Sharp amended statements: every positive parameter set admits $T_0 \in (0, \tau_1)$ with $F(T_0, 1.24\,T_0/\mu_B, 0) < 0$ (`exists_threshold_gapFun_maxH_neg`, instantiated at $T_0 = 1/2$ for `sampleGapParams` in `sampleGapParams_half_maxH_neg` and `sampleGapParams_criticalField_box`), and under $F(T_0, 1.24\,T_0/\mu_B, 0) \le 0$ there is a unique root $H_c(T) \in [0, 1.24\,T_0/\mu_B]$ for every $T \in [T_0, \tau_1]$ (`existsUnique_criticalField_box`).

---

### 3. Boundary Regularity and Left Slope of $H_c(T)$ at $T = \tau_1$

- **Compiled source location (`arXiv:2501.12609v1`)**:
  - Section 4, Lemma 4.4 and Eq. (4.7): states $H_c \in C^1[T_0, \tau_1]$ up to the right endpoint $\tau_1$ and displays a finite negative formula for $\frac{dH_c}{dT}(\tau_1)$.
- **Note**:
  At $(T, H) = (\tau_1, 0)$, $\frac{\partial F}{\partial H}(\tau_1, 0, 0) = 0$; more precisely, $\frac{\partial F}{\partial H}(T, H, 0) = H \cdot Q(T, H)$ where $Q$ is continuous (`continuousOn_partialHOverH`) with $Q(\tau_1, 0) < 0$ (`partialHOverH_at_zero_neg`), while $\frac{\partial F}{\partial T}(\tau_1, 0, 0) < 0$ (`partialTGapFun_neg`). Therefore $H_c(T) \sim c\sqrt{\tau_1 - T}$ as $T \to \tau_1^-$: the squared critical field $H_c(T)^2$ is $C^1$ up to $\tau_1$ with a finite negative left derivative, whereas $\frac{dH_c}{dT}(T) \to -\infty$ as $T \to \tau_1^-$ and $H_c$ is not left-differentiable at $\tau_1$.
- **Counterexamples and amended statements**:
  - Disproof of left-differentiability and of Eq. (4.7) at $\tau_1$: `not_differentiableWithinAt_criticalField_criticalTemp` and `not_hasDerivWithinAt_criticalField_paperSlope` (instantiated on `sampleGapParams` in `sampleGapParams_not_differentiableWithinAt_criticalField`).
  - Sharp amended statements: $H_c$ is continuous on $[T_0, \tau_1]$ (`continuousOn_criticalField`), $C^\infty$ on $[T_0, \tau_1)$ (`contDiffOn_criticalField`), satisfies $\frac{dH_c}{dT}(T) \to -\infty$ as $T \to \tau_1^-$ (`tendsto_deriv_criticalField_nhdsWithin_criticalTemp`), and $T \mapsto H_c(T)^2$ belongs to $C^1[T_0, \tau_1]$ (`contDiffOn_criticalField_sq`, `criticalField_sq_hasDerivWithinAt_criticalTemp`).

---

### 4. Endpoint $T_1 = \tau_1$ in the Magnetic-Field Derivative Blowup of Corollary 4.7(4)

- **Compiled source location (`arXiv:2501.12609v1`)**:
  - Section 4, Corollary 4.7(4): states that both $\frac{\partial \Delta}{\partial T}(T, H) \to -\infty$ and $\frac{\partial \Delta}{\partial H}(T, H) \to -\infty$ as $(T, H) \to (T_1, H_c(T_1))$ from the subcritical domain for every $T_1 \in [T_0, \tau_1]$.
- **Note**:
  While $\frac{\partial \Delta}{\partial T}(T, H) \to -\infty$ holds for all $T_1 \in [T_0, \tau_1]$, at the endpoint $T_1 = \tau_1$ we have $H_c(\tau_1) = 0$, and the path $(T, 0)$ with $T \to \tau_1^-$ lies inside the subcritical domain $\{(T, H) : 0 \le H < H_c(T)\}$. Along this path $\frac{\partial \Delta}{\partial H}(T, 0) = 0$ identically, so $\frac{\partial \Delta}{\partial H}(T, H)$ does not converge to $-\infty$ as $(T, H) \to (\tau_1, 0)$.
- **Counterexamples and amended statements**:
  - Counterexample at $T_1 = \tau_1$: `not_tendsto_partialHGapSol_atBot_criticalTemp` and `not_tendsto_derivWithin_H_gapSol_atBot_criticalTemp` (instantiated on `sampleGapParams` in `sampleGapParams_not_tendsto_partialH_criticalTemp`).
  - Sharp amended statements: $\frac{\partial \Delta}{\partial T}(T, H) \to -\infty$ for all $T_1 \in [T_0, \tau_1]$ (`tendsto_partialTGapSol_atBot`, `tendsto_deriv_T_gapSol_atBot`), and $\frac{\partial \Delta}{\partial H}(T, H) \to -\infty$ for all $T_1 \in [T_0, \tau_1)$ (`tendsto_partialHGapSol_atBot`, `tendsto_deriv_H_gapSol_atBot`).

## Source & Attribution

- **Title**: *The BCS-Bogoliubov gap equation with external magnetic field and the first-order phase transition*
- **Author(s)**: Shuji Watanabe
- **Copyright**: Copyright © 2025 Shuji Watanabe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.12609v1 (`arXiv:2501.12609v1`); DOI: https://doi.org/10.1088/1751-8121/ada743; Journal of Physics A: Mathematical and Theoretical 58 (2025) 045203
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, corollaries, and theorems of the paper are formalized inside `namespace Papers.arxiv_2501_12609` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems or open-conjecture hypotheses.

Boundary-case refinements — specifically the vanishing of $H$-derivatives at $H = 0$, the box-threshold condition on $T_0 \in (0, \tau_1)$, the square-root behavior of $H_c(T)$ as $T \to \tau_1^-$ (where $H_c(T)^2$ is $C^1$ up to $\tau_1$ while $H_c'(T) \to -\infty$), and the $T_1 < \tau_1$ condition for $\partial_H \Delta \to -\infty$ — are documented with concrete counterexamples on `sampleGapParams` and sharp amended theorems in `## Formalization Notes`. In Section 5, the entropy gap across the critical-field curve $(T, H_c(T))$ is formulated via the left temperature derivative approaching from the superconducting phase $t \le T$ under the sub-Debye Zeeman overlap condition $\mu_B H_c(T) < \hbar \omega_D$ depicted in Figure 1 (`1.24 T₀ < ħ ω_D` on the parameter box), and instantiated on both `sampleGPParams` and the 3D free-electron density of states `freeElectronGPParams`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Analytic prerequisites (Section 4) | `Papers/arxiv_2501_12609/EvenHyperbolic.lean` | Entire even hyperbolic power series `sinhDivSqrt`, `coshSqrt`, and `sinhDivSqrtDeriv`; global analyticity and $C^\infty$ smoothness; sharp `1.245` hyperbolic bounds; strict antitonicity and temperature-factor positivity for the BCS kernel |
| Sections 2 & 3 | `Papers/arxiv_2501_12609/Defs.lean` | Physical parameter structures `GapParams` and `GrandPotentialParams` (`sampleGapParams`, `sampleGPParams`); symmetric-gauge `vectorPotential` curl and Coulomb-gauge divergence; Bogoliubov coherence factors `bogoliubovU`, `bogoliubovV`; 4D single-mode fermionic Fock space CAR (`fermion_car`, `bogo_car`) and Hamiltonian diagonalization (`meanFieldBCSMode_eq_diagonal`); hyperbolic-to-Fermi-Dirac identity (`sinh_div_cosh_add_cosh_eq`); spin-split dispersions, FFLO-like shell bounds (`kFUpSq_lt_kFDownSq`, `kMinUpSq_lt_kDownSq`, `kUpSq_lt_kMaxDownSq`), and grand potential functionals (`grandPotentialEnergyForm_eq_grandPotential`, `grandPotentialDiff`) |
| Section 4 (Eqs. 4.4–4.6, Remark 4.2, Lemma 4.3) | `Papers/arxiv_2501_12609/GapFunctionProps.lean` | Smooth gap kernel `gapKernel` and gap equation function `gapFun`; $C^\infty$ smoothness (`contDiffOn_gapFun`) and uniform continuity on $D$ (`uniformContinuousOn_gapFun_box`); exact partial derivatives, Fréchet derivative, and sign/monotonicity theorems; smooth $H$-factorization `partialHOverH`; existence and uniqueness of the zero-field critical temperature `criticalTemp` ($\tau_1$) |
| Section 4 (Lemma 4.4, Eq. 4.7) | `Papers/arxiv_2501_12609/CriticalField.lean` | Critical magnetic field `criticalField` ($H_c(T)$): existence and uniqueness on the box (`existsUnique_criticalField_box`), threshold existence (`exists_threshold_gapFun_maxH_neg`), continuity on $[T_0, \tau_1]$ (`continuousOn_criticalField`), $C^\infty$ smoothness and negative derivative on $[T_0, \tau_1)$ (`contDiffOn_criticalField`, `deriv_criticalField_neg`), $C^1$ regularity of $H_c(T)^2$ on $[T_0, \tau_1]$ (`contDiffOn_criticalField_sq`), and slope blowup $H_c'(T) \to -\infty$ as $T \to \tau_1^-$ (`tendsto_deriv_criticalField_nhdsWithin_criticalTemp`) |
| Section 4 (Proposition 4.5, Remark 4.6, Corollary 4.7) | `Papers/arxiv_2501_12609/GapSolution.lean` | Implicit squared gap solution `squaredGap` ($Y = f(T, H)$) and gap function `gapSol` ($\Delta(T, H) = \sqrt{f(T, H)}$); box continuity (`continuousOn_gapSol_box`); $C^\infty$ smoothness on $\Omega$ (`contDiffOn_squaredGap_omega`) and on the subcritical interior (`contDiffOn_gapSol_interior`); strict monotonicity and derivative signs; boundary derivative blowup (`tendsto_partialTGapSol_atBot`, `tendsto_partialHGapSol_atBot`) |
| Section 5 (Theorem 5.1, Remark 5.2) | `Papers/arxiv_2501_12609/PhaseTransition.lean` | Continuity of $\Omega_N$, $\Omega_S$, and $\Psi$ across the critical curve (`continuousOn_psiSol_box`); boundary-strip integral identity and strict negativity (`stripIntegralDiff_eq_left_integral`, `stripIntegralDiff_neg`); one-sided derivatives of $\Psi(\cdot, H_c(T))$ (`hasDerivWithinAt_psiSol_Iic_criticalField`, `hasDerivWithinAt_psiSol_Ici_criticalField`); explicit entropy gap formula, strict negativity $\Delta S < 0$, and first-order phase transition (`entropyGap_eq_formula`, `entropyGap_neg`, `firstOrder_phase_transition_box`); zero-field vanishing $\Delta S(\tau_1) = 0$ (`entropyGap_at_criticalTemp`); joint witnesses `sampleGPParams_firstOrder_phase_transition` and `freeElectronGPParams_firstOrder_phase_transition` |
| Top-level export | `Papers/arxiv_2501_12609.lean` | Re-exports all modules of `Papers.arxiv_2501_12609` |
