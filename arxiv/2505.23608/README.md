# Integrated Design of System Structure and Delayed Resonator Towards Efficient Non-Collocated Vibration Absorption

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework and theorems in Adam Peichl, Matěj Kuře,
Wim Michiels, and Tomáš Vyhlídal, *"Integrated design of system structure and delayed resonator
towards efficient non-collocated vibration absorption"* (`arXiv:2505.23608v1`).

## Formalization Notes

All citations refer to the compiled LaTeX source `main_revised.tex`
(`arXiv:2505.23608v1`, published as *Journal of Sound and Vibration*, Vol. 612, 2025, 119101,
DOI `10.1016/j.jsv.2025.119101`). Every discrepancy below is documented alongside a compiling
counterexample on physically positive parameters satisfying all standing assumptions of the paper,
together with the corresponding amended Lean definitions and theorems inside
`namespace Papers.arxiv_2505_23608`.

### 1. Vibrating-Subsystem Extended Unit Vector Indexing (Section 2.2, Proposition 2)

- **Compiled location**: `main_revised.tex` line 450
  (`proposition:potential-elastic-energies-links`, Eq. (36)).
- **Note**: In Eq. (36), the paper defines the vibrating-subsystem vector
  $\vec{\mathbf{x}}_V = [\vec{x}_{s+1}, \dots, \vec{x}_d]^\mathrm{T} \in \mathbb{C}^{d-s}$
  (line 328) and sums vibrating links for $s + 1 \le j \le d + 1$ (line 448). However, line 450
  writes the unit vector for mass $m_j$ ($s + 1 \le j \le d$) as
  $\mathbf{e}_{v,j} = [\mathbf{o}_{s-j-1}^\mathrm{T}, 1, \mathbf{o}_{d-j}^\mathrm{T}]^\mathrm{T}$
  (whose leading zero length $s - j - 1$ is negative for $j \ge s + 1$) and writes the boundary
  zero vectors as $\mathbf{e}_{v,s} = \mathbf{e}_{v,d+1} = \mathbf{o}_{d-s-1}$ (which has length
  $d - s - 1$ rather than $d - s$).
- **Formalized repair & counterexample**: In `Defs.lean`, `vibratingExtendedBasis R s m` lives in
  `Fin (d - 1 - s.val) → R` (matching the $d - s$ masses in 0-based indexing where `s : Fin d`
  corresponds to $s - 1$) and places the unit entry at coordinate `j.val = m - (s.val + 2)`
  (equivalently, leading zero count `j - s - 1` in 1-based notation, and `0` at both boundary
  indices `m = s.val + 1` and `m = d + 1`). `linkEnergyMax_stopped_vibrating` and
  `linkEnergyMax_stopped_vibrating_of_isUnit` (`StructuralAnalysis.lean`) prove Eq. (36) using
  this corrected basis, and `vibratingExtendedBasis_errata_counterexample` (`PassiveAndThreeMass.lean`)
  constructs a physically positive `d = 4` (`p = 0, s = 1, ω = 1`) chain refuting both the
  truncated-`ℕ` `s - j - 1` formula on link `4` and the `(d - s - 1)` boundary length (alongside
  the negative signed length `(s : ℤ) - j - 1 < 0`).

### 2. DDAE Drift Matrix $\mathcal{A}_0$ Absorber Sign and Action-Reaction Coupling (Section 2.4 & Appendix A)

- **Compiled locations**: `main_revised.tex` lines 692–701 (`eq:stability:DDAE`, Eq. (72), matrix
  $\mathcal{A}_0$) and line 1321 (Appendix A, Eq. (A.3), passive dynamic stiffness matrix $\mathbf{P}(\omega)$).
- **Statement discrepancies**:
  1. In `eq:stability:DDAE` (lines 692–701), row 4 ($\dot{x}_a$) of $\mathcal{A}_0$ contains $-1$
     in the column corresponding to $f_a$, encoding $m_a \ddot{x}_a(t) = -f_a(t)$ rather than
     Newton's equation $m_a \ddot{x}_a(t) = +f_a(t)$ stated in Eq. (40) (line 491) and Eq. (68)
     (line 663). On any trajectory solving the literal matrix `ddaeA0Paper`,
     `ddaeA0Paper_absorber_sign_mismatch` (`StabilityAnalysis.lean`) shows
     $m_a \dot{v}_a(t) = -f_a(t) \neq +f_a(t)$ whenever $f_a(t) \neq 0$, and
     `ddaeA0Paper_passive_unstable_root` exhibits a physically positive two-mass chain and
     absorber (`m = [1, 1]`, `c = [1, 1, 1]`, `k = [2, 1, 2]`, `m_a = 16`, `c_a = 1`, `k_a = 3`)
     for which the literal passive ($g = 0$) DDAE has an unstable characteristic root
     $\lambda = 1 > 0$.
  2. In Eq. (3) (line 250), `eq:stability:DDAE` (line 696), and Appendix A Eq. (A.3) (line 1321),
     taking $f_a(t) = u(t) + k_a(x_p - x_a) + c_a(\dot{x}_p - \dot{x}_a)$ as the force acting in
     the positive direction on the absorber mass $m_a$ (`Eq. (40)`) while simultaneously applying
     $+\mathbf{B}_a f_a$ (rather than the Newtonian reaction $-\mathbf{B}_a f_a$) on the attachment
     mass $m_p$ makes the closed-loop passive system non-dissipative. Specifically,
     `ddaeA0_passive_unstable_root` (`StabilityAnalysis.lean`) exhibits a physically positive
     two-mass system (`m = [1, 1]`, `c = [1, 1, 1]`, `k = [2, 1, 2]`, `m_a = 8`, `c_a = 1`,
     `k_a = 15`) with an unstable passive ($g = 0$) eigenvalue $\lambda = 1 > 0$ even after fixing
     row 4 to $+1$, and `passiveDSM_not_isUnit_counterexample` (`PassiveAndThreeMass.lean`)
     exhibits a physically positive one-mass system (`m_1 = 3`, `c_1 = c_2 = 1/2`, `k_1 = k_2 = 1`,
     `m_a = c_a = k_a = 1`, $\omega = 1$) whose literal passive matrix $\mathbf{P}(\omega)$
     vanishes identically and fails to be invertible.
- **Formalization**: Both conventions are formalized side-by-side (`ddaeA0` / `drTransferQ` /
  `passiveDSM` for the equation-consistent $+1$ repair, and `ddaeA0ActionReaction` /
  `drTransferQActionReaction` / `passiveDSMActionReaction` for the Newtonian action-reaction
  sign $-\mathbf{B}_a f_a$ on $m_p$ and $+f_a$ on $m_a$). For the action-reaction formulation,
  `passive_actionReaction_re_neg` (`StabilityAnalysis.lean`) proves universal Hurwitz stability
  ($\operatorname{Re}(z) < 0$ for every root $z$ at $g = 0$) across all dimensions $d \ge 1$ and
  all physically positive parameters, and `passiveDSMActionReaction_isUnit`
  (`PassiveAndThreeMass.lean`) proves universal invertibility of $\mathbf{P}_{\mathrm{phys}}(\omega)$
  for all $\omega \neq 0$.

### 3. Link-Index Upper Bound in the Structural Fatigue Criterion (Section 3)

- **Compiled locations**: `main_revised.tex` lines 805 (`eq:optimization:criterion-maxW`, Eq. (75)),
  826 (`mini:multiobject-minimisation-problem`, Eq. (79a)), and 838
  (`mini:multiobject-minimisation-problem-transformed`, Eq. (80a)).
- **Note**: The three optimization displays write
  $\max\{W_{i,\max} : 1 \le i \le d\}$ (stopping at $i = d$ and omitting the right-base link
  $i = d + 1$), whereas Proposition 2 (line 448), Section 3 prose (line 787,
  "$c_i, k_i,\ i = 1, \dots, d + 1$"), Section 4 (line 950, noting that for $d = 3$ the maximum is
  attained at $i = 4$), and Section 5 (line 1057, "$i = 1, \dots, 6$" for $d = 5$) all take the
  maximum over all $d + 1$ links.
- **Formalized repair & counterexample**: `maxLinkEnergy` takes the supremum over `Fin (d + 1)`
  while `maxLinkEnergyPrefix` records the `Fin d` prefix (`IntegratedOptimization.lean`). On the
  paper's own nominal Section 4 three-mass setup (`sec4NominalChain`, `sec4NominalOmega`,
  `sec4NominalDisturbance`), `sec4NominalChain_maxLinkEnergy_at_last` proves that at the target
  stage (`xVec 1 = 0`) link $4$ (`3 : Fin 4`) strictly exceeds the 3-link prefix maximum
  (`maxLinkEnergyPrefix < linkEnergyMax _ _ 3`) and uniquely attains `maxLinkEnergy`.

### 4. Signs and Missing Factor in the Three-Mass Analytical Formulas (Section 4)

- **Compiled locations**: `main_revised.tex` lines 883 (Eq. (82), $\vec{x}_1$), 884 (Eq. (83),
  $\vec{x}_3$), and 905 (Eq. (89), $\vec{u}$).
- **Statement discrepancies**:
  1. Line 883 (Eq. (82)) prints $\vec{x}_1 = \frac{(-k_3 - c_3 \jmath\omega)}{(-k_2 - c_2 \jmath\omega)(-m_3 \omega^2 + k_3 + k_4 + (c_3 + c_4)\jmath\omega)} \vec{f}_d$,
     omitting the overall minus sign needed for $a_R \vec{x}_1 + a_V \vec{x}_3 = 0$; this sign
     cancels under $|\cdot|^2$ in Eqs. (84)–(85) (lines 892–893).
  2. Line 884 (Eq. (83)) prints $\vec{x}_3 = -\frac{1}{-m_3 \omega^2 + k_3 + k_4 + (c_3 + c_4)\jmath\omega} \vec{f}_d$
     with an extraneous minus sign against $A_V \vec{x}_3 = \vec{f}_d$; this sign likewise cancels
     under $|\cdot|^2$ in Eqs. (86)–(87) (lines 894–895).
  3. Line 905 (Eq. (89)) prints $\vec{u} = -m_a \omega^2 - (\jmath\omega c_a + k_a)(\vec{x}_p - \vec{x}_a)$,
     omitting the factor $\vec{x}_a$ multiplying $-m_a \omega^2$.
- **Formalized repairs & counterexamples**: `threeMass_targetStage_x1`, `threeMass_targetStage_x3`,
  and `threeMass_control_phasor` (`PassiveAndThreeMass.lean`) establish the exact repaired
  identities for all physically positive 3-mass chains (`ω ≠ 0`), while
  `sec4_errata_eq82_x1_counterexample`, `sec4_errata_eq83_x3_counterexample`, and
  `sec4_errata_eq89_control_counterexample` formally construct target-stage solutions on
  `sec4NominalChain` and `sec4NominalResonator` refuting each printed literal expression.

## Source & Attribution

- **Title**: *Integrated design of system structure and delayed resonator towards efficient
  non-collocated vibration absorption*
- **Author(s)**: Adam Peichl, Matěj Kuře, Wim Michiels, Tomáš Vyhlídal
- **Copyright**: Copyright © 2025 The Authors. Published by Elsevier Ltd. Supplied notice in
  `main_revised.tex`: `\copyright 2025 The Authors. Published by Elsevier Ltd. This is an open
  access article under the CC BY license (https://creativecommons.org/licenses/by/4.0/).`
- **Source**: https://arxiv.org/abs/2505.23608 (`arXiv:2505.23608v1`); DOI:
  https://doi.org/10.1016/j.jsv.2025.119101; *Journal of Sound and Vibration*, Vol. 612, 2025,
  119101
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Scope

All formalized definitions, propositions, theorems, corollaries, formalization notes counterexamples, and
constructive feasibility proofs in `Papers/arxiv_2505_23608/` are proved under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external
postulated theorems. Both the source's equation-consistent `+1` sign repair (`ddaeA0` /
`drTransferQ` / `passiveDSM`) and the physically dissipative Newtonian action-reaction formulation
(`ddaeA0ActionReaction` / `drTransferQActionReaction` / `passiveDSMActionReaction`) are formalized
in parallel; see `## Formalization Notes` for the compiled-source discrepancies, counterexamples,
and repairs.

**Boundary of numerical and experimental plots**: Sections 4–5 of `main_revised.tex` also report
MATLAB-Simulink (`ode45`), `TDS-CONTROL` (`tds_sa`/`tds_roots`), `GRANSO` BFGS-SQP runs, hardware
measurements on the LabVIEW/cRIO voice-coil testbed (Tables 1–4 and Figures 2–8), and a
heuristic remark comparing delay branches across frequency windows (lines 557, 791–792). Because
those empirical/numerical artifacts are not symbolic mathematical theorems, this formalization does
not re-run `GRANSO`, `ode45`, or laboratory measurements; instead, it rigorously proves the exact
full-to-reduced optimization equivalence (`sInf_fullDesignObjective_eq_reduced`,
`isMinOn_reduced_iff_full`), the Section 5 stacked box constraint characterization
(`sec5Nominal_mem_box`), and a constructive Lyapunov-certified joint non-vacuity witness
(`exists_feasible_noncollocated_three_mass_design`) under standard Lean axioms.

## Module Map

| Module | Contents & Main Declarations |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2505_23608/Defs.lean) | Core structures `MassSpringChain` and `DelayedResonator`, tridiagonal matrices (`chainTridiagonal`, `dynamicStiffness`), 3-block partition (`resonatingDSM`, `vibratingDSM`, `stoppedAbsorberForce`), link elastic energy and actuation power definitions, synthesis targets `drTransferQ` / `drTransferQActionReaction`, and `drMinDelayPair`. |
| [StructuralAnalysis.lean](Papers/arxiv_2505_23608/StructuralAnalysis.lean) | Symmetry and positive-damping invertibility (`dynamicStiffness_isUnit_of_pos_damping`, `resonatingTransfer_ne_zero_of_pos_damping`), time-to-phasor equivalence (`isChainTrajectory_harmonic_iff_isPhasorBalance`), Proposition 1 (`total_absorber_force`, undamped zero-transfer witness), link-energy `sSup` (`sSup_linkElasticEnergy_eq_max`), Proposition 2 (`linkEnergyMax_stopped_resonating`, `linkEnergyMax_stopped_vibrating`), Theorem 1 (`linkEnergyMax_stopped_indep`), Corollary 1 (`control_authority_cannot_redistribute_link_energies`), and Remark 1 (`network_stopped_rel_disp_indep`). |
| [DelayedResonator.lean](Papers/arxiv_2505_23608/DelayedResonator.lean) | Time-domain and phasor absorber equations (`IsAbsorberNewton`, `IsDelayedResonatorODE`), Proposition 3 (`dr_synthesis_characteristic_iff`, `dr_characteristic_eq_iff_branch`), minimum nonnegative delay uniqueness (`drMinDelayPair_spec`, `drMinDelayPair_unique`), absorber link energy `sSup` (`absorberLinkEnergy_sSup`), and actuation power peak formula (`actuationPowerMax_eq_amp_add_abs_mean`, `actuationPower_abs_sSup`). |
| [PassiveAndThreeMass.lean](Papers/arxiv_2505_23608/PassiveAndThreeMass.lean) | Appendix A passive regime (`passiveDSM`, `passiveDSMActionReaction_isUnit`, `passiveDSM_not_isUnit_counterexample`, `passive_linkEnergyMax_eq`, `passive_absorberLinkEnergyMax_eq`), Proposition 2 basis-indexing counterexample (`vibratingExtendedBasis_errata_counterexample`), and Section 4 analytical 3-mass model (`threeMass_stoppedAbsorberForce`, `threeMass_targetStage_x1`, `threeMass_targetStage_x3`, `threeMass_linkEnergyMax_zero`–`threeMass_linkEnergyMax_three`, `threeMass_linkEnergyMax_indep_m1_m2_ma`, `sec4_errata_eq82_x1_counterexample`, `sec4_errata_eq83_x3_counterexample`, `sec4_errata_eq89_control_counterexample`). |
| [StabilityAnalysis.lean](Papers/arxiv_2505_23608/StabilityAnalysis.lean) | Section 2.4 DDAE formulation (`ddaeE`, `ddaeA0Paper`, `ddaeA0`, `ddaeA0ActionReaction`, `ddaeA1`), `IsDdaeTrajectory` equivalences, positive-parameter formalization notes counterexamples (`ddaeA0Paper_passive_unstable_root`, `ddaeA0_passive_unstable_root`), universal passive Hurwitz stability (`passive_actionReaction_re_neg`), Schur-complement bridge to `ODE.delayCharQuasipoly`, totalization-free `ddaeSpectralAbscissa` characterization (`ddaeSpectralAbscissa_le_iff`), and end-to-end closed-loop suppression (`proposition_dr_parameters_closedLoop`, `proposition_dr_parameters_actionReaction_closedLoop`). |
| [ThreeMassStability.lean](Papers/arxiv_2505_23608/ThreeMassStability.lean) | Concrete `d = 3, p = 0, s = 1` setup (`feasibleThreeMassChain`, `feasibleThreeMassResonator`), exact `Q` & Pythagorean norm (`feasibleThreeMass_norm_drTransferQActionReaction`), sub-millisecond positive delay `0 < τ₀ < 1 / 1000`, IVT real root existence (`feasible_exists_charRoot`), and Cholesky Lyapunov certification (`lyapFactor`, `feasible_charRoot_re_le`, `feasibleThreeMass_spectralAbscissa_le`). |
| [IntegratedOptimization.lean](Papers/arxiv_2505_23608/IntegratedOptimization.lean) | Section 3 worst-case link energy (`maxLinkEnergy` vs `maxLinkEnergyPrefix`, `sec4NominalChain_maxLinkEnergy_at_last`), `integratedObjective`, closed-loop vs target-stage agreement (`closedLoop_quantities_eq_targetStage`), bijection and exact global-optimum equivalence (`fullToReducedEquiv`, `isMinOn_reduced_iff_full`, `sInf_fullDesignObjective_eq_reduced`), Section 5 box constraints (`stackedBox_mulVec_le_iff`, `sec5Nominal_mem_box`), and constructive joint feasibility (`exists_feasible_noncollocated_three_mass_design`). |
| [../arxiv-2505.23608.lean](Papers/arxiv_2505_23608/) | Public umbrella module re-exporting all submodules above. |
