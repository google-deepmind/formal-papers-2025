# Limit Cycles Appearing from the Perturbation of a Cubic Isochronous Center (`arXiv:2503.09014`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jihua Yang and Qipeng Zhang, *Limit cycles appearing from the perturbation
of a cubic isochronous center* (`arXiv:2503.09014`, 2025-03-12).

## Source & Attribution

- **Title**: *Limit cycles appearing from the perturbation of a cubic isochronous center*
- **Author(s)**: Jihua Yang, Qipeng Zhang
- **Copyright**: Copyright © 2025 Jihua Yang, Qipeng Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.09014 (`arXiv:2503.09014v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, and theorems in this formalization are proved in `namespace Papers.arxiv_2503_09014` strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

Every compiled mathematical result of `arXiv:2503.09014` (`Lemma 2.1` and `Theorem 1.1`, together with the Section 1 center/annulus characterization and all Section 2 integral reductions) is formalized in full. Three minor local statement discrepancies in intermediate Section 2 equations (`Eq (2.3)`/`C_δ`, `Eq (2.10)`, and the unnumbered `dI₁/dh` equality at `main.tex:193–198` when `M = [(n + 1)/2] = 1`) are formally refuted by explicit counterexamples and proved in sharp repaired form in [Formalization Notes](#formalization-notes), under which `Theorem 1.1` (`4[(n + 1)/2] + 1`) holds unconditionally for all `n ≥ 1`. Section 3 (`Discussion`, `main.tex:201–210`) consists of prose commentary and open problems on $S_3^*$ and $S_4^*$ with no additional numbered claims.

## Module Structure

- [`Papers/arxiv_2503_09014.lean`](Papers/arxiv_2503_09014/) — Root umbrella module re-exporting all formalization submodules.
- [`Defs.lean`](Papers/arxiv_2503_09014/Defs.lean) — Vector fields `s2StarField` (`S₂*`, `main.tex:61`) and `perturbedS2StarField` `(1.3)`, first integral `firstIntegralH` `(1.4)`, integrating factor `integratingFactorMu`, period annulus characterization (`periodAnnulus_s2StarField_eq`, `isNonDegeneratePlanarCenter_s2StarField`), polar parameterization `(2.2)`, Abelian integral `abelianIntegral` `(1.5)`, auxiliary integrals (`iijIntegral`, `akIntegral`, `lkIntegral`, `cDelta`), and `IsPlanarLimitCycle`.
- [`ZeroBound.lean`](Papers/arxiv_2503_09014/ZeroBound.lean) — Vanishing order `HasVanishingOrderAt`, iterated Rolle theorems with multiplicity (`iteratedRolle_distinct_zeros`, `iteratedRolle_multiplicity_bound`), polynomial-radical zero bound `polynomial_radical_vanishing_order_sum_le`, and perturbation zero-count stability `perturbation_zero_count_le`.
- [`TrigReduction.lean`](Papers/arxiv_2503_09014/TrigReduction.lean) — Trigonometric symmetry and `Lemma 2.1` (`lemma_2_1_odd`, `lemma_2_1_even_uniform`, `lemma_2_1_even`), exact-degree reductions `(2.7)`–`(2.9)` for `L_k(h)`, and binomial identity `(2.11)` (`eq_2_11`).
- [`AbelianStructure.lean`](Papers/arxiv_2503_09014/AbelianStructure.lean) — Polar expansion `(2.1)`, repaired Green formula `(2.3)`–`(2.4)` (`abelianIntegral_eq_2_3_repaired`, `i1Fun_eq_2_4_repaired`) with counterexample `disprove_eq_2_3_cDelta`, formulas `(2.5)`–`(2.6)` and `N = 2` decomposition (`jNIntegral_two_decomp`), `A_k'(h)` repairs and disproofs (`disprove_eq_2_10_ak1`, `disprove_eq_2_10_ak2`), `(2.12)`, unnumbered `dI₁/dh` equality (`main.tex:193–198`) disproof at `M = 1` (`disprove_deriv_i1Fun_at_n_one`) and `M ≥ 2` repair (`deriv_i1Fun_repaired`), Abelian zero-sum bound `abelianIntegral_vanishing_order_sum_le`, and explicit witness `abelianIntegral_zero_X_one`.
- [`ReturnMap.lean`](Papers/arxiv_2503_09014/ReturnMap.lean) — Smoothness and orthogonality of `DH` with `S₂*`, compactness of `levelBand a b`, parametric ODE flow `ODE.parametricFlow`, implicit-function regularity of the first-return time, Poincaré return map monotonicity via `Dynamics.iterate_eq_iff_fix_of_strictMonoOn`, Melnikov expansion, and periodic-orbit reduction `returnMap_zero_set_reduction`.
- [`LimitCycles.lean`](Papers/arxiv_2503_09014/LimitCycles.lean) — Main upper bound `theorem_1_1_subannulus`, `theorem_1_1`, finiteness and `Nat.card` form `theorem_1_1_ncard`, and concrete non-vacuity witness `theorem_1_1_nonvacuity_witness`.
- [Formalization Notes](#formalization-notes) — Section 2 statement discrepancies, formal counterexamples, and sharp repairs.

## Formalization Notes

Three local statement discrepancies in Jihua Yang and Qipeng Zhang, *Limit cycles appearing from
the perturbation of a cubic isochronous center* (`arXiv:2503.09014`, 2025-03-12) were identified
and formally verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`Papers/arxiv_2503_09014/AbelianStructure.lean`. Each has a sharp repair under which all
downstream arguments—including the main upper bound `4[(n + 1)/2] + 1` of Theorem 1.1—hold for
every `n ≥ 1`.

1. **Inner boundary sign in Eq `(2.3)` and `C_δ` (`main.tex:103, 110–111`)**:
   - *Discrepancy*: Green's theorem on the annulus $D_{h,\delta}$ bounded externally by $\Gamma_h$
     and internally by $r = \delta$ gives $\iint_{D_{h,\delta}} = \oint_{\Gamma_h} - \oint_{r=\delta}$,
     so moving the inner boundary term to the right-hand side of `(2.3)` produces
     $+2h^2 \oint_{r=\delta}$ rather than $-2h^2 \oint_{r=\delta}$ (`main.tex:103`). With the
     printed signs (`cDelta` in `Defs.lean`), `C_\delta` depends on `\delta` and `(2.3)` fails
     for all `δ > 0`, including every sufficiently small radius `δ ∈ (0, 1/2)` satisfying
     `δ < r(θ)` on `Γ_{1/2}` (for instance, at `n = 1`, `f(x, y) = 0`, `g(x, y) = y`, `h = 1/2`,
     and `δ = 1/4 < 1/√3 ≤ r(θ)`, the left-hand side of `(2.3)` equals `-π` while the right-hand
     side evaluates to `15π`).
   - *Counterexample*: `Papers.arxiv_2503_09014.disprove_eq_2_3_cDelta`.
   - *Repair*: `Papers.arxiv_2503_09014.cDeltaRepaired` negates the two `\oint_{r=\delta}` terms
     in `C_\delta`, is independent of `δ > 0` (`cDeltaRepaired_independent_of_delta`), and satisfies
     exact `(2.3)` (`abelianIntegral_eq_2_3_repaired`) and `(2.4)` (`i1Fun_eq_2_4_repaired`).

2. **Formulas for `dA_1/dh` and `dA_2/dh` in Eq `(2.10)` (`main.tex:173`)**:
   - *Discrepancy*: On `h ∈ (0, 1)`, differentiating $A_k(h) = \int_{-\pi}^{\pi} \sin^k\theta \ln(1 - h\sin\theta)\,d\theta$
     and applying `(2.11)` yields
     $A_1'(h) = \frac{2\pi}{h^2} - \frac{2\pi}{h^2\sqrt{1 - h^2}}$ and
     $A_2'(h) = \frac{\pi}{h} + \frac{2\pi}{h^3} - \frac{2\pi}{h^3\sqrt{1 - h^2}}$.
     In `main.tex:173`, `dA_1/dh` omits the exponent `^2` on `h` in both denominators, and
     `dA_2/dh` prints `- 2\pi / h^3` instead of `+ 2\pi / h^3`.
   - *Counterexamples*: `Papers.arxiv_2503_09014.disprove_eq_2_10_ak1` and
     `Papers.arxiv_2503_09014.disprove_eq_2_10_ak2` (both witnessed at `h = 3/5`).
   - *Repairs*: `Papers.arxiv_2503_09014.hasDerivAt_akIntegral_one` and
     `Papers.arxiv_2503_09014.hasDerivAt_akIntegral_two`. Note that `h^3 \sqrt{1 - h^2}`
     is still the common denominator of `A_0'`, `A_1'`, and `A_2'`, so the structural degree bound for
     `dI_1/dh` when `M ≥ 2` is unaffected.

3. **Edge case `M = [(n + 1)/2] = 1` (`n ∈ {1, 2}`) in the unnumbered `dI_1/dh` equality (`main.tex:193–198`)**:
   - *Discrepancy*: The unnumbered `dI_1/dh` display (`main.tex:193–198`) states that for any
     `n ≥ 1` with `M = [(n + 1)/2]`,
     $I_1'(h) = h^{-3}(1 - h^2)^{3/2 - M}[\phi_{2M-1}(h) + \psi_{2M-1}(h)\sqrt{1 - h^2}]$
     for polynomials $\phi_{2M-1}, \psi_{2M-1}$ of degree at most $2M - 1$. When `M = 1`
     (`n ∈ {1, 2}`), `I_1(h) = J_1(h) - C_\delta = c_0 / h + c_1` has `I_1'(h) = -c_0 / h^2`,
     which is not divisible by `1 - h^2` when `c_0 ≠ 0`. For `n = 1`, `f = 0`, `g(x, y) = y`,
     we have `I_1'(h) = 2π / h^2` on `(0, 1)`, whereas any representation of this form at `M = 1`
     forces `1 - X^2` to divide `2π X` in `ℝ[X]`.
   - *Counterexample*: `Papers.arxiv_2503_09014.disprove_deriv_i1Fun_at_n_one`.
   - *Repair*: `Papers.arxiv_2503_09014.deriv_i1Fun_repaired` proves the `dI_1/dh` formula for
     all `M ≥ 2` (`n ≥ 3`). For `M = 1` (`n ∈ {1, 2}`), `I_1(h) = (c_1 h + c_0) / h` is handled
     directly in `abelianIntegral_vanishing_order_sum_le`, yielding at most `1 ≤ 5 = 4M + 1` zeros
     on `(0, 1)`.
