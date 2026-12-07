# Residual Fertility and Delay in Sterile Insect Population Dynamics (`arXiv:2509.17519v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies encountered while formalizing
`arXiv:2509.17519v1` (*Residual fertility and delay in sterile insect population dynamics* by Ruqaya
Hussein, Sergey Kryzhevich, and Khosro Tajbakhsh, submitted 2025-09-22, updated 2025-09-23). For
each item below, both the amended statement on the exact delayed model and a compiling
counterexample on strictly positive parameters (`Parameters.IsPositive`) are verified in
`namespace Papers.arxiv_2509_17519` under standard Lean axioms.

---

### 1. Section 3: Bounding Box `Ω` Invariance and Attractivity When `a ≠ r` (lines 127–148)

- **Source statement (`arXiv:2509.17519v1`, Section 3, lines 127–148)**: Defines the compact box
  `Ω = {(w, g, s) ≥ 0 : w ≤ a / ξ₁, g ≤ √(b / ξ₂), s ≤ (r + √(r² + 4 ξ₃ c)) / (2 ξ₃)}`
  (`paperOmega`) and states that `Ω` is positively invariant and attracts all nonnegative solutions
  of system (2.1).
- **Note**: In the first equation of (2.1), the birth numerator is `a w(t) + r s(t - τ)`,
  which is bounded by `max(a, r) (w(t) + g(t) + s(t - τ))` rather than `a (w(t) + g(t) + s(t - τ))`
  when `r > a`; symmetrically, the third equation's numerator `r s(t) + a w(t - τ)` requires
  `max(a, r)` when `a > r`. Consequently, when `a ≠ r`, trajectories initialized in `paperOmega`
  can have strictly positive outward derivative on the upper `w`- or `s`-face, exit `paperOmega`,
  and converge to a positive equilibrium lying strictly outside `paperOmega`.
- **Counterexample and formalization**:
  - Outward drift and finite-time exit from `paperOmega`:
    `paperOmega_not_inward_w`, `paperOmega_exit_w`, `paperOmega_not_inward_s`, `paperOmega_exit_s`
    (`InvariantRegion.lean`).
  - Non-attractivity via constant positive-equilibrium DDE solutions outside `paperOmega`:
    `paperOmega_not_attracting_w` and `paperOmega_not_attracting_s` (`Equilibria.lean`).
  - Repaired box `repairedOmega` (replacing `a` and `r` in those two upper bounds by `max a r`):
    `repairedOmega_invariant_on`, `repairedOmega_invariant`, `repairedOmega_attracting`, and `a = r`
    specialization `paperOmega_invariant_on_of_a_eq_r` / `paperOmega_attracting_of_a_eq_r`
    (`InvariantRegion.lean`).

---

### 2. Section 3: Condition `(H1)` (`ξ₃ > ξ₁`) Necessity vs. Existence of a Positive Root of `H(N) = 0` (lines 166–196)

- **Source statement (`arXiv:2509.17519v1`, Section 3, condition `(H1)` and eq. (3.3), lines
  166–196)**: Parameterizes positive equilibria `(w^*, g^*, s^*)` via `α` and `H(N) = 0` in eq.
  (3.3) (`eqAlpha`, `eqWStar`, `eqGStar`, `eqSStar`, `eqH`) and notes at lines 193–196 that for any
  positive solution `N > 0` of `H(N) = 0`, positivity `w^*, g^*, s^* > 0` reduces to condition `(H1)`
  (`ξ₃ > ξ₁`).
- **Note**: While `(H1)` (`ξ₁ < ξ₃`) is indeed equivalent to `w^*, g^*, s^* > 0` at a given
  positive root `N > 0` of `H(N) = 0` (`eqWStar_pos_and_eqGStar_pos_and_eqSStar_pos_iff`) and is
  necessary for any positive equilibrium (`ξ₁_lt_ξ₃_of_isPositiveEq`), `(H1)` alone does not
  guarantee that `H(N) = 0` admits a positive root: summing the equilibrium equations also forces
  `ξ₁ < max(a, r)` (`ξ₁_lt_max_a_r_of_isPositiveEq`). When `max(a, r) ≤ ξ₁ < ξ₃`, `H(N) = 0` has no
  positive root and no positive equilibrium exists.
- **Counterexample and formalization**: `exists_H1_no_isPositiveEq` proves that positive parameters with
  `ξ₁ < ξ₃` and `max a r ≤ ξ₁` admit no positive equilibrium; `isPositiveEq_iff_eq33` and
  `isPositiveEq_of_eqH_eq_zero` give exact necessary and sufficient conditions for `IsPositiveEq`
  (`Equilibria.lean`).

---

### 3. Section 4: Truncated System (4.1) and Boundary Regimes (4.5)–(4.6) / Theorem 1 at `E⁰` (lines 202–296)

- **Source statement (`arXiv:2509.17519v1`, Section 4, eq. (4.1), (4.4)–(4.6),
  Theorem 1, lines 202–296)**: Expands the vector field around `(0, 0, 0)` to degree 4 in eq. (4.1)
  (with a missing `+` before `c w` at line 215), evaluates the Jacobian of that origin truncation at
  `E⁰ = (0, 0, (r - ξ₃) / ξ₃)` (`r > ξ₃`), and states Theorem 1 classifying `E⁰` as a source under
  (4.5), asymptotically stable under (4.6), and saddle otherwise.
- **Note**:
  1. Because `E⁰` lies at finite distance `(r - ξ₃) / ξ₃` from `(0, 0, 0)`, the degree-4 origin
     truncation `paperTruncatedField` does not vanish at `E⁰` (`paperTruncated_not_eq_zero_at_boundary`).
  2. Condition (4.5) algebraically implies `r < ξ₃` (`paperCond45_implies_r_lt_ξ₃`), contradicting
     positivity of `s⁰ = (r - ξ₃) / ξ₃`. For the exact model (2.1), `E⁰` (`r > ξ₃`) has two
     unconditionally negative eigenvalues `exactBoundaryEig2 < 0` and `exactBoundaryEig3 < 0`, so it
     is never a source or index-2 saddle (`boundary_never_source`, `boundary_never_saddle_index_two`).
  3. Condition (4.6) (`PaperCond46`) is neither sufficient nor necessary for stability of `E⁰` in
     the exact model (2.1); the exact delay-independent stability condition is `ξ₃ < ξ₁`.
- **Counterexample and formalization**:
  - `paperTruncated_not_eq_zero_at_boundary` and `paperCond45_implies_r_lt_ξ₃`
    (`BoundaryTruncated.lean`).
  - `paperCond46_unstable_for_exact_model` (positive parameters satisfying `ξ₃ < r` and
    `PaperCond46` for which `exactBoundaryEig1 = 3 / 2000 > 0` is an unstable characteristic root at
    every delay `τ`) and `paperCond46_not_necessary_for_exact_stability` (`BoundaryStability.lean`).
  - Amended Theorem 1 for the exact model: `boundary_spectrallyStable_iff`,
    `boundary_isHurwitzStable_iff`, `boundary_ode_localExpDecay`, `boundary_dde_localExpDecay`, and
    `boundary_saddle_index_one_iff` (`BoundaryStability.lean`).

---

### 4. Section 4: Printed Sextic (4.13)–(4.15), Lemmas 3–5, `(H3)`, and Critical Angle Quadrant (lines 389–452)

- **Source statement (`arXiv:2509.17519v1`, Section 4, eq. (4.13)–(4.15), Lemmas 3–5,
  and lines 432, 439)**: Eliminates `cos(τ ω)` and `sin(τ ω)` from eq. (4.11)–(4.12) to form a monic
  sextic `F(m) = 0` (`m = ω²`), states in Lemma 3 that `γ₆ < 0` gives a positive root, states in
  Lemma 4 that `γ₆ > 0` gives absolute stability and in Lemma 5 that `(H3)` is necessary for a
  positive root when `γ₆ > 0` (and at line 432 claims that if `F(m) = 0` has more than one positive
  root then it has six positive roots), and writes `τ_k^{(j)} = (1 / ω_k) (arccos(...) + 2 j π)` at
  line 439.
- **Note**:
  1. The printed coefficients `γ₁`–`γ₆` (`paperGamma1`–`paperGamma6`) expand
     `D(m)² + N_c(m)² - m N_{s,0}(m)²` rather than `D(m)² - N_c(m)² - m N_{s,0}(m)²`
     (`paperSextic_eq_add_sub`). In particular,
     `paperGamma6 = (δ₁² - δ₇²)² + δ₅² (δ₁ - δ₇)² ≥ 0` identically (`paperGamma6_nonneg`), making
     the hypothesis `γ₆ < 0` of printed Lemma 3 uninhabited (`not_paperGamma6_neg`).
  2. Even for the repaired sextic `repairedSextic = D(m)² - N_c(m)² - m N_{s,0}(m)²`, `repairedGamma6 > 0`
     (and `paperGamma6 > 0`) does not exclude positive roots under `(H1)` and `(H2)`, nor is `(H3)`
     necessary: genuine positive equilibria can have `γ₆ > 0` and `¬ PaperCondH3` while
     `repairedSextic` has exactly two positive roots, giving a counterexample to Lemmas 4–5 and the line 432
     six-positive-roots claim.
  3. Because `arccos` takes values in `[0, π]`, when `sin(τ ω) = N_s / D < 0` the critical angle in
     `[0, 2π)` is `2π - arccos(N_c / D)` rather than `arccos(N_c / D)`.
- **Counterexample and formalization**:
  - `paperSextic_eq_add_sub`, `paperGamma6_nonneg`, `not_paperGamma6_neg` (`PositiveStability.lean`).
  - `counterexampleLemma34_isPositive_eq`, `counterexampleLemma34_refutes_lemmas34`, and
    `counterexampleLemma34_exactly_two_pos_roots` (`PositiveStability.lean`).
  - Repaired sextic, quadrant-aware critical delays, amended Lemma 3, and delay-independent
    stability: `repairedSextic_eq_poly`, `criticalAngle`, `criticalDelay`,
    `posCharPoly_imag_criticalDelay_eq_zero`, `exists_pos_root_repairedSextic_of_neg`, and
    `forall_re_neg_of_no_pos_root_repairedSextic` (`PositiveStability.lean`).

---

### 5. Section 5: Transversality Theorem 6, Printed `ρ₁`–`ρ₃`, Line 510 Sum, and Closed Endpoint `τ = τ₀` in Theorem 7(i) (lines 464–535)

- **Source statement (`arXiv:2509.17519v1`, Section 5, Theorems 6 and 7, lines 464–535)**:
  1. Theorem 6 states `Re((dλ/dτ)⁻¹)|_{τ = τ_k^{(j)}} > 0` without listing `(H4)`
     in the theorem hypotheses (introducing `(H4): ρ₁ ρ₃ + ρ₂ ρ₄ > 0` inside the proof at lines
     512–515).
  2. Lines 502–505 print `ρ₁ = 2 δ₇ ω_k sin - 2 δ₆ ω_k² cos - δ₄ ω_k`,
     `ρ₂ = 2 δ₆ ω_k sin + 2 δ₇ ω_k cos + δ₇ ω_k`, and
     `ρ₃ = (δ₂ + 3 δ₆ - 3 ω_k²) cos - 2 δ₃ ω_k sin + δ₄`.
  3. Line 510 writes `δ₁ + δ₄ + δ₆ > 0` for the `λ = 0` exclusion condition from `(H2)`.
  4. Theorem 7(i) states asymptotic stability for the closed interval `τ ∈ [0, τ₀]`
     (whereas Section 7 line 635 writes the half-open interval `τ ∈ [0, τ₀)`).
- **Note**:
  1. Without `(H4)`, `Re((dλ/dτ)⁻¹)` can be strictly negative at a critical delay of a genuine
     positive equilibrium satisfying `IsPositive`, `(H1)`, and `(H2)`.
  2. Evaluating line 492 at `λ = i ω_k` gives exact expressions `exactRho1` (`-δ₄ ω_k²`),
     `exactRho2` (`2 δ₆ ω_k² sin` and `+ δ₅ ω_k`), and `exactRho3` (`δ₂ + δ₆ - 3 ω_k²`). The four
     exponent/index differences in printed `ρ₁, ρ₂, ρ₃` can reverse the sign of `ρ₁ ρ₃ + ρ₂ ρ₄`.
  3. At `λ = 0`, eq. (4.7) evaluates to `δ₁ + δ₅ + δ₇` (not `δ₁ + δ₄ + δ₆`), and `δ₁ + δ₄ + δ₆` can
     be strictly negative under `IsPositive`, `(H1)`, `IsPositiveEq`, and `(H2)`.
  4. At the upper endpoint `τ = τ₀`, `posCharPoly` vanishes at `± i ω₀` on the imaginary axis, so
     spectral stability fails and the linearized DDE admits non-decaying periodic solutions.
- **Counterexample and formalization**:
  - `counterexample_bigthm_unconditional_transversality` (`Re((dλ/dτ)⁻¹) < 0` without `CondH4`),
    `counterexample_paperCondH4_sign_reversal` (`CondH4` holds while `PaperCondH4` is `< 0`),
    `counterexample_delta146_neg_under_condH2` (`δ₁ + δ₄ + δ₆ = -257 / 1536 < 0` under `CondH2`),
    and `counterexample_mvt_at_critical_delay` (non-decaying periodic linearized solution at
    `τ = τ₀`) (`HopfBifurcation.lean`).
  - Amended Theorems 6 and 7 and concrete witness: `inv_deriv_root_re_eq`,
    `transversality_of_condH4`, `positiveEq_dde_localExpDecay_below_tau0` (on `[0, τ₀)`),
    `positiveEq_hopf_periodic_branch` (under `CondH2` and `CondH4`, without requiring an extra
    non-resonance hypothesis), and unconditional intended-domain instantiations
    `hopfWitness_dde_localExpDecay_below_tau0` and `hopfWitness_hopf_periodic_branch`
    (`HopfBifurcation.lean`).

## Source & Attribution

- **Title**: *Residual fertility and delay in sterile insect population dynamics*
- **Author(s)**: Ruqaya Hussein, Sergey Kryzhevich, Khosro Tajbakhsh
- **Copyright**: Copyright © 2025 Ruqaya Hussein, Sergey Kryzhevich, Khosro Tajbakhsh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.17519 (`arXiv:2509.17519v1`, submitted 2025-09-22, updated 2025-09-23); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (Apache-2.0) (see `formalization.yaml`).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, intermediate algebraic expansions, lemmas, theorems, and analytical
examples in Sections 2–6 and Appendix 1 of `arXiv:2509.17519v1` are formalized inside
`namespace Papers.arxiv_2509_17519` and verified **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external
megatheorems.

- **Formalized scope**:
  - Section 2 & Appendix 1: Full rational delayed sterile insect system (2.1), shifted fourth-order
    Taylor expansions (2.2) / Appendix 1 around arbitrary reference states, linearization (2.4), and
    quadratic local remainder bounds (`Defs.lean`, `Model.lean`).
  - Section 3: Nonnegative octant invariance, global bounding box and attractivity analysis,
    equilibrium classification (`(0, 0, 0)`, boundary equilibrium `E⁰`, positive equilibrium `E^*`),
    necessity of `(H1)` (`ξ₁ < ξ₃`) and `ξ₁ < max a r`, and equivalence with explicit
    parameterization (3.3) (`InvariantRegion.lean`, `Equilibria.lean`).
  - Section 4: Origin linearization (4.2)–(4.3), exact vs. fourth-order truncated boundary
    linearization (4.1)/(4.4)–(4.6) and amended Theorem 1 (nonlinear ODE and DDE local exponential
    stability of `E⁰`), positive-equilibrium characteristic quasipolynomial (4.7)–(4.8), Ruan–Wei
    right-half-plane zero-count invariance (Lemma 2), zero-delay Routh–Hurwitz criterion `(H2)`
    (4.9), purely imaginary root equations (4.10)–(4.12), repaired sextic frequency polynomial and
    critical delays `τ_k^{(j)}`, and amended Lemma 3 / delay-independent stability
    (`BoundaryTruncated.lean`, `BoundaryStability.lean`, `CharEquation.lean`,
    `PositiveStability.lean`).
  - Section 5: Implicit characteristic-root differentiation, repaired transversality criterion
    `(H4)` / `(H5)` and Theorem 6, nonlinear DDE exponential decay on `[0, τ₀)` and
    nonlinear periodic Hopf bifurcation branch in Theorem 7, and unconditional
    instantiation of both parts of Theorem 7 on a concrete rational positive equilibrium
    (`HopfBifurcation.lean`).
  - Section 6: Rigorous equilibrium enclosure and nonlinear local exponential asymptotic stability
    for Example 8 (`a = 18, b = 35, c = 0.19, r = 0.99, ξ₁ = 0.02, ξ₂ = 1.5, ξ₃ = 0.1`)
    (`ExampleVerification.lean`). The numerical simulation plots and qualitative bifurcation-diagram
    commentary in Section 6 (Figures 1–4) are empirical illustrations rather than mathematical
    theorem statements.
- **Statement discrepancies**: Where printed formulas or hypotheses in `arXiv:2509.17519v1` require
  algebraic or sign adjustments (detailed in `## Formalization Notes`), both the amended theorem on the paper's
  exact model and a compiling counterexample on genuine positive parameters satisfying all standing
  assumptions are proved.

## Module Structure

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2509_17519.lean` | Paper umbrella re-exporting all 10 leaf modules |
| `Papers/arxiv_2509_17519/Defs.lean` | `Parameters`, `sitField`, `sitRetardedField`, `sitOdeField`, Appendix 1 coefficients `coeffA1`–`coeffC12`, Jacobians `sitJac0`, `sitJac1` |
| `Papers/arxiv_2509_17519/Model.lean` | Fourth-order Taylor identities, Fréchet derivatives `hasFDerivAt_sitField` / `hasFDerivAt_sitOdeField`, `sitRem` quadratic bounds |
| `Papers/arxiv_2509_17519/InvariantRegion.lean` | `nonnegOctant` invariance, `repairedOmega` invariance & global attractivity, `paperOmega` `a = r` corollaries and `a ≠ r` exit counterexamples |
| `Papers/arxiv_2509_17519/Equilibria.lean` | `originEq`, `boundaryEq`, `IsPositiveEq`, `(H1)` analysis, eq. (3.3) equivalence `isPositiveEq_iff_eq33`, `hopfWitnessParameters`, `exampleParameters` root existence |
| `Papers/arxiv_2509_17519/BoundaryTruncated.lean` | Fourth-order truncated field `paperTruncatedField` (4.1), truncated boundary cubic (4.4), regimes `PaperCond45` / `PaperCond46` |
| `Papers/arxiv_2509_17519/BoundaryStability.lean` | Origin characteristic polynomial, exact boundary eigenvalues, nonlinear DDE stability `sitField_localExpDecay_of_spectrallyStable` & `boundary_dde_localExpDecay` |
| `Papers/arxiv_2509_17519/CharEquation.lean` | Characteristic quasipolynomial `posCharPoly` (4.7)–(4.8), Ruan–Wei Lemma 2 (`posCharPoly_ruanWei_rhpZeroCount_eq`), Routh–Hurwitz `CondH2` (4.9) |
| `Papers/arxiv_2509_17519/PositiveStability.lean` | Imaginary-root Cramer formulas (4.10)–(4.12), `repairedSextic`, `criticalAngle` / `criticalDelay`, amended Lemma 3, printed sextic & Lemmas 4–5 counterexamples |
| `Papers/arxiv_2509_17519/HopfBifurcation.lean` | Repaired `exactRho1`–`exactRho4` / `CondH4`, `transversality_of_condH4` (Theorem 6), `positiveEq_dde_localExpDecay_below_tau0` & `positiveEq_hopf_periodic_branch` (Theorem 7), `hopfWitness` branch, Section 5 counterexamples |
| `Papers/arxiv_2509_17519/ExampleVerification.lean` | Section 6 Example 8 coordinate bounds `e ∈ (898, 899) × (0, 1/30) × (0, 1/100)`, Hurwitz stability, and nonlinear ODE/DDE exponential decay |
