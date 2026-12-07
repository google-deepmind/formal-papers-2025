# Formalization of `arXiv:2501.04029v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marlies Pirner, *"A consistent non-linear Fokker-Planck model for a gas
mixture of polyatomic molecules"* (`arXiv:2501.04029v1`, 2024-12-31), proved **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

## Formalization Notes

The notes below document mathematical discrepancies observed in the compiled source text of
Marlies Pirner, *"A consistent non-linear Fokker-Planck model for a gas mixture of polyatomic
molecules"*, `arXiv:2501.04029v1` (`2024-12-31`, `Fokker_Planck_mixtures_polyatomic__arXiv.tex`, lines 1–1656 up to `\end{document}`; `%`-commented draft lines are excluded). Each numbered section below has compiling Lean 4 counterexamples on strictly positive `KineticTheory.maxwellian` distributions in [`ErrataCounterexamples.lean`](Papers/arxiv_2501_04029/ErrataCounterexamples.lean) and amended theorems verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) (while sub-notes 1.1 and 5.2 address direct display-symbol substitutions `Λ ↔ Θ`).

---

### 1. Section 2: Operator Remark Prefixes, `\eqref{relax}` Factor `2`, and Consistency Factors

- **Source locations (`arXiv:2501.04029v1`)**:
  - Remark (`\eqref{BGK}`–`\eqref{Max_equ}` equivalences), `Fokker_Planck_mixtures_polyatomic__arXiv.tex:334, 338`.
  - Temperature relaxation equation `\eqref{relax}`, `Fokker_Planck_mixtures_polyatomic__arXiv.tex:350–356` (also `400`).
  - Inter-species momentum and internal-energy consistency display, `Fokker_Planck_mixtures_polyatomic__arXiv.tex:376–378`.
- **Discrepancies**:
  1. In the Remark at lines 334 and 338, the internal-energy operator prefixes on the left-hand sides print `\Lambda_k / m_k` and `\Lambda_{kj} / m_k` instead of `\Theta_k / m_k` and `\Theta_{kj} / m_k` (matching `\eqref{BGK}` at lines 246–249 and the right-hand sides at lines 334 and 338).
  2. Integrating `|\eta_{l_k}|^2` against `\eqref{kin_Temp}` (lines 293–299) yields an overall factor `2 * (l_k / m_k)` on the right-hand side (`\int |\eta|^2 fpEtaOp (\sigma) M = 2 l_k (n_k \sigma - n_k \Theta_k / m_k)`), so dividing `(l_k / m_k) \partial_t (n_k \Theta_k)` by `l_k / m_k` retains a factor of `2` missing in `\eqref{relax}` (line 353). The same factor `2` (together with `((d + l_k) / d)` on the intra-species `c_{kk}` relaxation rate) propagates into the space-homogeneous ODEs at lines 1094–1123.
  3. In the inter-species consistency statement at lines 376–378, the subscripts `(j, k)` are transposed (`u_{jk} - u_k` and `d \Lambda_{jk} + l_j \Theta_{jk} - (d \Lambda_j + l_j \Theta_j)`), an extraneous factor `1/2` appears in front of the energy exchange, and multiplying `\eqref{BGK}` / `\eqref{kin_Temp}` by `(m_k / 2)(|v|^2 + |\eta|^2)` also retains the bulk-kinetic inner product `m_k \langle u_k, u_{kj} - u_k \rangle`.
- **Counterexamples ([`ErrataCounterexamples.lean`](Papers/arxiv_2501_04029/ErrataCounterexamples.lean))**:
  - `counterexample_relax_missing_two`: on `d = 3, l = 2` with `M₁ = maxwellian 3 2 1 1 0 2 1` (`Λ₁ = 2, Θ₁ = 1, Λ₁₂ = Θ₁₂ = 1`), `(m₁ / l) ∫ ‖η‖² tempClosureRHS = 2`, whereas the printed `\eqref{relax}` right-hand side without `2` equals `1`.
  - `counterexample_consistency_half_factor`: on `d = 3, l = 2` with `f₁ = maxwellian 3 2 1 1 0 1 1` and `Λ₁₂ = Θ₁₂ = 2`, integrating `(m₁ / 2)(‖v‖² + ‖η‖²)` against both `fpCollisionTerm` and `tempClosureInter` equals `5`, whereas the `1/2`-prefactored expression equals `5 / 2`.
- **Repairs**:
  - [`MixtureModel.lean`](Papers/arxiv_2501_04029/MixtureModel.lean): `fpCollisionTerm_eq_advDiff`, `fpCollisionRHS_eq_advDiff`, `integral_eta_norm_sq_mul_tempClosureRHS`, `consistency_momentum_exchange`, `consistency_total_energy_exchange`.
  - [`SingleSpeciesH.lean`](Papers/arxiv_2501_04029/SingleSpeciesH.lean): `ode_diffLT_eq`, `ode_diffTrTt_duhamel`.

---

### 2. Section 3: `\eqref{flux_en_21}` Fragment and Remark After Theorem `\ref{consenergy}`

- **Source locations (`arXiv:2501.04029v1`)**:
  - Energy flux `\eqref{flux_en_21}`, `Fokker_Planck_mixtures_polyatomic__arXiv.tex:666–670`.
  - Remark characterizing vanishing energy flux, `Fokker_Planck_mixtures_polyatomic__arXiv.tex:744–747`.
- **Discrepancies**:
  1. Line 667 prints an unclosed editing fragment `+\frac{1}{2} c_{21} n_1 n_2 \big[ \varepsilon(1-\alpha) d(\Lambda_1 - \Lambda_2)` before `d c_{21} n_1 n_2 (\Lambda_{21} - \Lambda_2) + l_2 c_{21} n_1 n_2 (\Theta_{21} - \Theta_2)`.
  2. In the Remark at lines 744–747, the "if" direction (`u_1 = u_2` and `d \Lambda_1 + l_1 \Theta_1 = d \Lambda_2 + l_2 \Theta_2` imply `F_{E_{1,2}} = F_{E_{2,1}} = 0`) holds unconditionally, whereas the "only if" direction does not hold in general even under `α, δ < 1`, `γ > 0`, and positive temperatures because bulk-velocity work `m_1 (1 - δ) \langle u_1, u_2 - u_1 \rangle` and the thermal exchange `\gamma |u_1 - u_2|^2` in `F_{E_{1,2}}` can cancel with `u_1 ≠ u_2`.
- **Counterexample ([`ErrataCounterexamples.lean`](Papers/arxiv_2501_04029/ErrataCounterexamples.lean))**:
  - `counterexample_energyFlux_zero_not_eq_vel`: on `d = 3, l₁ = l₂ = 2` with `f₁ = maxwellian 3 2 1 1 (single 0 1) 1 1`, `f₂ = maxwellian 3 2 1 1 0 1 1`, `c₁₂ = c₂₁ = ε = 1`, `α = 0 < 1`, `δ = 0 < 1`, `γ = 1 > 0`, `T₁₂ = 6 / 5 > 0`, and `T₂₁ = 1 > 0`, both `energyFlux12` and `energyFlux21` vanish while `meanVelocity f₁ ≠ meanVelocity f₂`.
- **Repairs**: [`Conservation.lean`](Papers/arxiv_2501_04029/Conservation.lean) (`energyFlux21_eq`, `energyFlux_eq_zero_of_eq_vel_energy`).

---

### 3. Section 4 (`\label{sec4}`, Theorem `\label{gamma}`): Missing `0 ≤ α ≤ 1` and Initial Positivity of `(Λ_k, Θ_k)`

- **Source location (`arXiv:2501.04029v1`)**: Theorem `\label{gamma}`, `Fokker_Planck_mixtures_polyatomic__arXiv.tex:794–803` (and `\eqref{contemp}` at `630`).
- **Discrepancies**:
  1. `\eqref{contemp}` and Theorem `\label{gamma}` omit the convex-combination condition `0 ≤ α ≤ 1`. Whenever `α > 1` (or `α < 0`), `d \Lambda_{12} + l_1 \Theta_{12}` can be negative even though `f_1, f_2 > 0` and `0 ≤ γ ≤ m_1 (1 - δ)`.
  2. At a fixed time `t`, strict positivity `f_k > 0` yields `T_k^t, T_k^r > 0` and `d \Lambda_k + l_k \Theta_k > 0` via `\eqref{internal}`, whereas `\eqref{internal}` alone permits one of `\Lambda_k, \Theta_k` to be negative when the other exceeds `(d T_k^t + l_k T_k^r) / l_k`. Individual positivity `Λ_k(t), Θ_k(t) > 0` is instead propagated in time from positive initial values `Λ_k(0), Θ_k(0) > 0` by the space-homogeneous relaxation ODEs from `\eqref{kin_Temp}`.
- **Counterexamples ([`ErrataCounterexamples.lean`](Papers/arxiv_2501_04029/ErrataCounterexamples.lean))**:
  - `counterexample_gamma_alpha_gt_one`: on `d = 3, l₁ = l₂ = 2` with `f₁ = maxwellian 3 2 1 1 0 1 1`, `f₂ = maxwellian 3 2 1 1 0 4 4`, `δ = 1 / 2`, `γ = 1 / 4`, and `α = 2`, `interEnergy12 = -10 < 0`.
  - `counterexample_internal_balance_neg_lambda`: on `d = 3, l = 2` with `f₁ = maxwellian 3 2 1 1 0 2 2`, `Θ₁ = 6 > 0` and `Λ₁ = -2 / 3 < 0` satisfy `\eqref{internal}` at a fixed time while `Λ₁ < 0`.
- **Repairs**: [`Positivity.lean`](Papers/arxiv_2501_04029/Positivity.lean) (`speciesInternalEnergy_pos`, `ode_relaxation_pos`, `partialTemps_pos_along_ode`, `partialTemps_pos_of_coupled_balance`, `positivity_internal_energies`, `positivity_params_iff_forall_energies_vel`).

---

### 4. Section 5: Mixture H-Theorem, Assumption `\label{assump}`, and Monoatomic Remark

- **Source locations (`arXiv:2501.04029v1`)**:
  - Assumption `\label{assump}`, `Fokker_Planck_mixtures_polyatomic__arXiv.tex:946–960`.
  - Lemma `\label{one_species}`, `Fokker_Planck_mixtures_polyatomic__arXiv.tex:1046–1125`.
  - Theorem `\label{H-theorem}`, Remark, and Corollary, `Fokker_Planck_mixtures_polyatomic__arXiv.tex:1249–1334`.
- **Discrepancies**:
  1. *Omitted weights in Theorem `\label{H-theorem}` (lines 1255–1261)*: the stated functional `I` omits the collision prefactors `c_{12} n_2`, `c_{21} n_1`, and `z` (used inside the proof at lines 1271–1278 and needed in `\partial_t H`). Without these weights, the unweighted eight-integral sum can be positive under all hypotheses of Theorem `\label{H-theorem}` and Assumption `\label{assump}`.
  2. *Unequal internal degrees of freedom `l₁ ≠ l₂` under Section 3 closure (Theorem `\label{H-theorem}` and Remark at lines 1266–1268)*: under `\eqref{contemp}`–`\eqref{temp}` with `T_{12} = (d \Lambda_{12} + l_1 \Theta_{12})/(d + l_1)` and `T_{21} = (d \Lambda_{21} + l_2 \Theta_{21})/(d + l_2)`, equilibrium temperatures `T_k = (d \Lambda_k + l_k \Theta_k)/(d + l_k)` are scaled by `(d + l_k)/(d + l_j)` rather than convexly combined (note lines 1317–1318 write inconsistent `(d+l₂)/(d+l₁)` vs `(d+l₂)/(d-l₁)` expressions). Consequently, for `l₁ ≠ l₂`—including the monoatomic-polyatomic case `l₁ = 0` highlighted in the Remark at lines 1266–1268—both `interSpeciesDissipation` and `totalEntropyProduction` can be strictly positive under all of Assumption `\label{assump}`. Moreover, Corollary (lines 1328–1334) derives `\partial_t H(f_1, f_2)` via line 1325's truncated display `I_1 + I_2 + I` without listing the intra-species `+ z M_k` closure terms.
  3. *Missing strict inequalities `δ < 1`, `α < 1`, and Assumption `\label{assump}` items 4–5*:
     - In the compiled statements of Assumption `\label{assump}` (lines 946–960) and Theorem `\label{H-theorem}` (lines 1249–1264), the hypotheses allow `δ = 1` and `α = 1`; at `δ = 1` or `α = 1`, `I = 0` and `\partial_t H = 0` without forcing `u_1 = u_2` or `T_1 = T_2`.
     - In Assumption `\label{assump}` item 4 (line 955), the `δ` lower bound `δ ≥ max { 1/(1+ε), (1 + ε(1 - m₁/m₂))/(1+ε) }` does not guarantee `\tilde{γ}_2 ≤ 0` when `m₁ ≠ m₂`, and `α ≥ ε (l₁ + d)/(2d + l₁ + l₂)` reflects `l₁ = l₂` (`ε / (1 + ε)`).
     - In Assumption `\label{assump}` item 5 (line 958), `Z_2^r / Z_1^r = (d + l_1)/(d + l_2)` is the reciprocal of the ratio `(d + l_2)/(d + l_1)` required for `(1 / Z_k^r)((d + l_k) / d)` in `\eqref{H-funct}` (line 1181) to be independent of `k`.
     - In Lemma `\label{one_species}` (lines 1050–1125), minor proof-display typos include `d` as the upper summation index for `\eta_{l_k}` (lines 1068–1070), `\Theta_k / m_k` for `T_k / m_k` (line 1070), omitted `1/m_k` in line 1076, `=` for `≤` in `\eqref{I_k}` (line 1089), and `T_k^t - T_k^r` vs `T_k^r - T_k^t` in line 1093. Lemma `\label{one_species}` holds unconditionally without Assumption `\label{assump}` item 3.
- **Counterexamples ([`ErrataCounterexamples.lean`](Papers/arxiv_2501_04029/ErrataCounterexamples.lean))**:
  - `counterexample_htheorem_unweighted_pos`: unweighted eight-integral sum equals `+245 > 0` on `d = 3, l₁ = l₂ = 2` (`f₁ = M(1, 0, 1, 1)`, `f₂ = M(100, 0, 2, 2)`), while weighted `interSpeciesDissipation = -200`.
  - `counterexample_htheorem_unequal_dof_pos`: on `d = 3, l₁ = 1, l₂ = 2`, `interSpeciesDissipation = totalEntropyProduction = (1 + z) / 36 > 0` for all `z > 0`.
  - `counterexample_htheorem_monopoly_pos`: on `d = 3, l₁ = 0, l₂ = 2`, `interSpeciesDissipation = totalEntropyProduction = (3 / 28) * (1 + z) > 0` for all `z > 0`.
  - `counterexample_htheorem_delta_eq_one`, `counterexample_htheorem_alpha_eq_one`: dissipations vanish at `δ = 1` with `u₁ ≠ u₂` and at `α = 1` with `T₁^t ≠ T₂^t`.
  - `counterexample_assump_item4_5`: `tilde_γ₂ = 45 / 2 > 0` at `ε = 1, m₁ = 10, m₂ = 1, δ = 1 / 2, γ = 5 / 2`; `(1/Z₁)((d + l₁)/d) ≠ (1/Z₂)((d + l₂)/d)` under `Z₂ / Z₁ = (d + l₁)/(d + l₂)` for `d = 3, l₁ = 1, l₂ = 2`.
- **Repairs**:
  - [`SingleSpeciesH.lean`](Papers/arxiv_2501_04029/SingleSpeciesH.lean): unconditional `oneSpeciesDissipation_le_zero` and `oneSpeciesDissipation_eq_zero_iff`.
  - [`HTheorem.lean`](Papers/arxiv_2501_04029/HTheorem.lean): `commonRelaxationWeight_iff`, mean-velocity-centered Cramér–Rao + harmonic-mean thermal bound `pairDissipation_le_thermal` (requiring no lower bound on `δ` and full range `0 ≤ α ≤ 1` with `α < 1`, `ε (1 - α) (d + l₁) ≤ d + l₂`, and `0 ≤ γ ≤ m₁ (1 - δ)` with `δ < 1`), equal-DOF mixture H-theorem `hTheorem_equalDOF_le_zero` / `hTheorem_equalDOF_eq_zero_iff` under Section 3, and general-`(l₁, l₂)` H-theorem `hTheorem_tempClosure_le_zero` / `hTheorem_tempClosure_eq_zero_iff` + `totalEntropyProduction_eq_rhs_integral` + `totalEntropyProduction_*` under `tempClosureT12` / `tempClosureT21`.

---

### 5. Section 6: Missing `d` in `\eqref{contemp3}` and `\eqref{kin_TempESapp}` Moment

- **Source locations (`arXiv:2501.04029v1`)**:
  - `\eqref{kin_TempESapp}` and its `|\eta|^2` moment, `Fokker_Planck_mixtures_polyatomic__arXiv.tex:1503–1542`.
  - `\eqref{contemp3}`, `Fokker_Planck_mixtures_polyatomic__arXiv.tex:1550–1551` (compared with `\eqref{temp}` at line 1562).
- **Discrepancies**:
  1. Line 1550 prints `d \Lambda_{12} = \alpha T_1^t + (1 - \alpha)(d \Lambda_2 + l_2 \Theta_2) + \gamma |u_1 - u_2|^2` without the factor `d` in front of `T_1^t`, whereas line 1562 retains `d T_1^t` in `d \Lambda_{21} + l_2 \Theta_{21}`. Using literal line 1550 violates total energy conservation whenever `T_1^t ≠ 0` and `d ≠ 1`.
  2. Lines 1518 and 1540 specialize `l₂ = 2`, and line 1540 prints `\partial_t (\Lambda_2) = (c_{22} n_2 / Z_r^2) ((d+2)/d) (T_2 - \Lambda_2) + c_{21} n_1 (T_{21} - \Theta_2)` instead of the `n_2 \Theta_2` relaxation equation with `T_2 - \Theta_2` (equivalent to `Λ₂ - Θ₂` without the extra `(d + l₂)/d` factor).
- **Counterexample ([`ErrataCounterexamples.lean`](Papers/arxiv_2501_04029/ErrataCounterexamples.lean))**:
  - `counterexample_sec9_contemp3_energy_nonconservation`: on `d = 3, l₁ = 0, l₂ = 2` with `f₁ = maxwellian 3 0 1 1 0 2 1`, `f₂ = maxwellian 3 2 1 1 0 1 1`, `α = δ = 1 / 2`, and `γ = 0`, literal `\eqref{contemp3}` yields `energyFlux12 + energyFlux21 = -2 ≠ 0`.
- **Repairs**: [`MonoPolyMixture.lean`](Papers/arxiv_2501_04029/MonoPolyMixture.lean) (`monoPolyLambda12` retaining `d * T_1^t`, `monoPoly_conservation`, `monoPoly_positivity`, `monoPolyTempBGKRHS`, `integral_eta_norm_sq_mul_monoPolyTempBGKRHS`, `monoPoly_hTheorem_tempClosure_*`).

## Source & Attribution

- **Title**: *A consistent non-linear Fokker-Planck model for a gas mixture of polyatomic molecules*
- **Author(s)**: Marlies Pirner
- **Copyright**: Copyright © 2024 Marlies Pirner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.04029 (`arXiv:2501.04029v1`, submitted `2024-12-31`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2501.04029v1` (`Fokker_Planck_mixtures_polyatomic__arXiv.tex`, compiled lines 1–1656 up to `\end{document}`; `%`-commented draft lines are outside the compiled paper and excluded).
- **Namespace**: All declarations in `Papers/arxiv_2501_04029/` reside strictly inside `namespace Papers.arxiv_2501_04029`.
- **Two repaired H-theorem closures**: Because the Section 3 equal-temperature closure (`\eqref{contemp}`–`\eqref{temp}`) can yield positive entropy production when `l₁ ≠ l₂`, Section 5 formalizes both:
  1. `hTheorem_equalDOF_le_zero` / `hTheorem_equalDOF_eq_zero_iff` for equal internal degrees of freedom `l₁ = l₂ = l` (including `l = 0`) on the exact Section 3 closure (`interTemp12`, `interTemp21`), holding across `0 < ε ≤ 1`, `0 ≤ α ≤ 1` (`α < 1` for rigidity), and `0 ≤ γ ≤ m₁ (1 - δ)` (`δ < 1` for rigidity).
  2. `hTheorem_tempClosure_le_zero` / `hTheorem_tempClosure_eq_zero_iff` for arbitrary `l₁, l₂ : ℕ` (including `l₁ = 0` or `l₂ = 0`) using the energy-conserving equilibrium-temperature closure (`tempClosureT12`, `tempClosureT21`) under `0 ≤ α ≤ 1` (`α < 1`), `ε (1 - α) (d + l₁) ≤ d + l₂`, and `0 ≤ γ ≤ m₁ (1 - δ)` (`δ < 1`).
- **Source discrepancies & joint non-vacuity**: All compiled-source statement discrepancies are documented in `## Formalization Notes` with compiling counterexamples on strictly positive `KineticTheory.maxwellian` distributions and out-of-equilibrium joint non-vacuity witnesses in [`ErrataCounterexamples.lean`](Papers/arxiv_2501_04029/ErrataCounterexamples.lean).

## Canonical Carriers & Analytic Foundations

The formalization states all operators, moments, and entropy inequalities on shared phase-space and kinetic-theory carriers in [`PaperLib/Analysis/PDE/PolyatomicFokkerPlanck/`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PDE/PolyatomicFokkerPlanck/Basic.lean):

- `KineticTheory.PhaseSpace d l := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)`
- `KineticTheory.maxwellian`, `KineticTheory.shiftedGaussian`, `KineticTheory.etaGaussian` (built on `TauCeti.heatKernel`), with moment, regularity, and positivity lemmas in `Basic.lean`
- `KineticTheory.fpVelDivOp`, `KineticTheory.fpEtaDivOp`, `KineticTheory.fpVelOp`, `KineticTheory.fpEtaOp`, advection–diffusion equivalences, and moment identities in `Operator.lean`
- `KineticTheory.velFisherInfo`, `KineticTheory.etaFisherInfo`, logarithmic integration by parts, Fisher defects, shifted Cramér–Rao inequalities, Gaussian score rigidity, and the polyatomic one-species dissipation kernel (built on `TauCeti.MeasureTheory.Integral.Entropy`) in `Entropy.lean`

## Section-to-Module Mapping

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 (`\label{sec1}`, model & consistency) | [`MixtureModel.lean`](Papers/arxiv_2501_04029/MixtureModel.lean) | `numberDensity`, `meanVelocity`, `meanInternal`, `transTemp`, `rotTemp`, `totalTemp`, `internalEnergyBalance_iff`, `fpCollisionTerm`, `fpCollisionRHS`, `tempClosureIntra`, `tempClosureInter`, `tempClosureRHS`, `integral_fpCollisionTerm_intra_conserves`, `integral_eta_norm_sq_mul_tempClosureRHS`, `consistency_momentum_exchange`, `consistency_total_energy_exchange` |
| Section 3 (`\label{sec3}`, conservation) | [`Conservation.lean`](Papers/arxiv_2501_04029/Conservation.lean) | `interVel12`, `interVel21`, `interEnergy12`, `interEnergy21`, `interTemp12`, `interTemp21`, `conservation_mass_inter`, `conservation_momentum_inter`, `energyFlux12`, `energyFlux21`, `conservation_total_energy_inter`, `conservation_total_energy_rhs`, `energyFlux_eq_zero_of_eq_vel_energy`, `detpar_total_energy_conservation`, `nSpecies_fp_total_momentum_conservation`, `nSpecies_fp_total_energy_conservation` |
| Section 4 (`\label{sec4}`, positivity) | [`Positivity.lean`](Papers/arxiv_2501_04029/Positivity.lean) | `d_mul_transTemp_add_l_mul_rotTemp_pos`, `speciesInternalEnergy_pos`, `ode_relaxation_pos`, `partialTemps_pos_along_ode`, `partialTemps_pos_of_coupled_balance`, `interEnergy12_pos`, `interEnergy21_pos`, `positivity_internal_energies`, `positivity_params_iff_forall_energies_vel`, `nonneg_gamma_upper_bound_iff` |
| Section 5 part 1 (`\label{sec6}` / `\label{one_species}`, one-species H-theorem) | [`SingleSpeciesH.lean`](Papers/arxiv_2501_04029/SingleSpeciesH.lean) | `oneSpeciesDissipation`, `oneSpeciesDissipation_eq_advDiff`, `oneSpeciesDissipation_eq_fisher`, `oneSpeciesDissipation_le_zero`, `oneSpeciesDissipation_eq_zero_iff`, `ode_diffLT_eq`, `ode_diffLT_same_sign`, `ode_diffTrTt_duhamel`, `ode_diffTrTt_same_sign`, `oneSpeciesDissipation_le_zero_via_sign` |
| Section 5 part 2 (`\label{sec6}` / `\label{H-theorem}`, mixture H-theorem) | [`HTheorem.lean`](Papers/arxiv_2501_04029/HTheorem.lean) | `commonRelaxationWeight_iff`, `mixtureEntropy`, `pairDissipation`, `interSpeciesDissipation`, `pairDissipation_le_thermal`, `hTheorem_equalDOF_le_zero`, `hTheorem_equalDOF_eq_zero_iff`, `tempClosureT12`, `tempClosureT21`, `conservation_total_energy_tempClosure`, `hTheorem_tempClosure_le_zero`, `hTheorem_tempClosure_eq_zero_iff`, `totalEntropyProduction`, `totalEntropyProduction_eq_rhs_integral`, `totalEntropyProduction_equalDOF_*`, `totalEntropyProduction_tempClosure_*` |
| Section 6 (`\label{sec9}`, monoatomic–polyatomic mixture) | [`MonoPolyMixture.lean`](Papers/arxiv_2501_04029/MonoPolyMixture.lean) | `mono_maxwellian_eq`, `mono_fpCollisionTerm_eq_velOnly`, `mono_internalEnergyBalance`, `monoPolyTempBGKRHS`, `integral_eta_norm_sq_mul_monoPolyTempBGKRHS`, `monoPolyLambda12`, `monoPoly_conservation`, `monoPoly_positivity`, `monoPoly_hTheorem_tempClosure_le_zero`, `monoPoly_hTheorem_tempClosure_eq_zero_iff`, `monoMono_hTheorem_*` |
| Counterexamples & non-vacuity checks | [`ErrataCounterexamples.lean`](Papers/arxiv_2501_04029/ErrataCounterexamples.lean) | `counterexample_relax_missing_two`, `counterexample_consistency_half_factor`, `counterexample_energyFlux_zero_not_eq_vel`, `counterexample_gamma_alpha_gt_one`, `counterexample_internal_balance_neg_lambda`, `counterexample_htheorem_unweighted_pos`, `counterexample_htheorem_unequal_dof_pos`, `counterexample_htheorem_monopoly_pos`, `counterexample_htheorem_delta_eq_one`, `counterexample_htheorem_alpha_eq_one`, `counterexample_assump_item4_5`, `counterexample_sec9_contemp3_energy_nonconservation`, `nonvacuity_diatomic_mixture_out_of_equilibrium`, `nonvacuity_monopoly_tempClosure_out_of_equilibrium`, `nonvacuity_monopoly_assump4_1_out_of_equilibrium` |

## Verification

- Root umbrella: [`../arxiv-2501.04029.lean`](Papers/arxiv_2501_04029/) (`import Papers.arxiv_2501_04029`)
- All theorems check under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).
