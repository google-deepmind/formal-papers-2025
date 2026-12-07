# Dose-Escalation Trial Protocols that Extend Naturally to Admit Titration

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David C. Norris's paper *Dose-Escalation Trial Protocols that Extend
Naturally to Admit Titration* (`arXiv:2507.01370v1`, dated July 1, 2025), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Dose-Escalation Trial Protocols that Extend Naturally to Admit Titration*
- **Author(s)**: David C. Norris
- **Copyright**: Copyright © 2025 David C. Norris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.01370 (`arXiv:2507.01370v1`); arXiv math.CT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, facts, theorems, corollaries, concrete
`3+3` algebraic and probabilistic calculations, and operational transition dynamics in Sections 2–5
and Appendices A–B of `arXiv:2507.01370v1` under standard Lean axioms:

- **Sections 2–3.1**: Continuous-time operational trial states, formal quotients
  $Q = \{t/n \mid t, n \in \mathbb{N},\; t \le n\}$, the symmetric monoidal preorder
  $(Q, \preceq, 0/0, +)$, the dose-monotone preorder $\preceq_0$, dose intensity and toxicity
  profile characterization $q \preceq_0 q' \iff U \le U' \land T \ge T'$, and the lattice
  structure on $\mathcal{Q}_0$.
- **Sections 3.2–3.4**: Therapeutic intent $\preceq_1$, the nested sequence of graded symmetric
  monoidal preorders $\mathcal{Q}_0 \hookrightarrow \mathcal{Q}_1 \hookrightarrow \mathcal{Q}_2
  \hookrightarrow \cdots$, the Grothendieck group $\Delta Q^D$ with unique basis coordinates
  $(\eta, \gamma) \in \mathbb{Z}^{2D}$, the main characterization theorem
  $q \preceq_r q' \iff [q' - q] = (\eta, \gamma) \in \mathbb{N}^{2D}$, cancellation, partial-order
  structure, conditional meet/join characterization (with concrete non-lattice witnesses in
  $\mathcal{Q}_1$), and homogeneous dosewise safety bounds.
- **Sections 3.5 & 4**: Executable `3+3` dose-escalation protocol semantics for arbitrary $D \ge 1$,
  sound and complete enumeration ($D = 2$: 46 paths and 42 accessible tallies; $D = 3$: 154 paths
  and 136 accessible tallies), proof of the general $D \ge 2$ non-monotonicity flaw
  $(\frac{1}{6}, \frac{1}{6}) \preceq_{\mathrm{exch}} (\frac{0}{6}, \frac{2}{6})$, monotone
  rectification, categorical pointwise right Kan extensions and maximal-element fiber cascades,
  lower Galois cascades (with `WithTop` adjunction and cautious level-set least-upper-bound
  approximation), and exact $D = 2$ rectification in $\mathcal{Q}_1$ and $\mathcal{Q}_2$.
- **Section 5 & Appendices A–B**: Concrete $D = 3$ fiber maximal elements (`FMColumn`), right
  adjoint (`Gs`), and strict safety hierarchy (`lower-Galois ≤ right Kan ≤ 3+3`) in $\mathcal{Q}_2$;
  the lognormal MTD population model with exact median $\mu$, Gaussian standardization, and strict
  toxicity-probability chain $0 < p_1 < p_2 < p_3 = 1/2 < 1$; the Appendix A rolling-enrollment
  titration DCG transition system with pessimistic-tally safety, toxicity invariance, and
  tolerated-outcome monotonicity; and the Appendix B exact `3+3` recommendation probabilities
  (conservation $\sum_{d=0}^D P_d(p) = 1$ for all $D \ge 1$ and verification of the tabulated $D = 3$
  values to within $10^{-6}$).

Empirical Monte Carlo frequencies tabulated in Section 5 (from 1000 pseudorandom realizations of
Poisson arrivals) are numerical simulation outputs rather than mathematical theorems and are not
formalized. Four minor statement discrepancies in the preprint are documented with repaired
formulations (and Lean counterexamples where applicable) in
[Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

All paper declarations live in `namespace Papers.arxiv_2507_01370` and are re-exported by
[`Papers/arxiv_2507_01370.lean`](Papers/arxiv_2507_01370/).

| Source Section | Lean Module | Key Results |
| :--- | :--- | :--- |
| Section 2, Section 3 (opening) | [`Papers/arxiv_2507_01370/Defs.lean`](Papers/arxiv_2507_01370/Defs.lean) | `Tally`, `TrialParticipant`, `enrolledState`, `Tally.le_iff_int_max`, `StepZero`, `leZero`, `TallyZero` |
| Section 3.1 | [`Papers/arxiv_2507_01370/DoseMonotone.lean`](Papers/arxiv_2507_01370/DoseMonotone.lean) | `doseIntensity`, `toxicityProfile`, `leZero_iff`, `sigmaEmbedding`, `TallyZero.instLattice` |
| Sections 3.2–3.3 | [`Papers/arxiv_2507_01370/Therapeutic.lean`](Papers/arxiv_2507_01370/Therapeutic.lean) | `StepTherapeutic`, `leOne`, `StepBal`, `leZero_or_balR_implies_bal1`, `TallySpace`, `leR_mono`, separation witnesses |
| Section 3.4 | [`Papers/arxiv_2507_01370/Characterization.lean`](Papers/arxiv_2507_01370/Characterization.lean) | `DiffTally`, `coordEquiv`, `leR_iff_coords_nonneg`, `leR_cancel_right`, `TallySpace.instPartialOrder`, `isGLB_of_coord_inf`, `isLUB_of_coord_sup`, `meet_proviso_invalid_Q1`, `join_proviso_invalid_Q1` |
| Section 3.5, Appendix B | [`Papers/arxiv_2507_01370/ThreePlusThree.lean`](Papers/arxiv_2507_01370/ThreePlusThree.lean) | `Exec33`, `terminalPaths33`, `accessibleTallies33`, `threePlusThree_nonmonotone_flaw`, `sum_recProb33_eq_one`, `recProb33_appendixB_approx` |
| Section 3.5 ($D = 2$ posets), Section 4, Section 5 ($D = 3$ cascades) | [`Papers/arxiv_2507_01370/Protocols.lean`](Papers/arxiv_2507_01370/Protocols.lean) | `IncrementalEnrollment`, `rectifyProtocol`, `rightKanProtocol`, `galoisEnrollment`, `not_exists_untopped_galoisEnrollment`, `exact_fiber_join_not_monotone_Q1`, `rectifyProtocol_two_Q1_lt_iff`, `threeDose_fiber_maximals_*`, `threeDoseG`, `galoisEnrollment_threeDoseG_le_rightKan` |
| Section 5 (MTD model), Appendix A | [`Papers/arxiv_2507_01370/RollingTrial.lean`](Papers/arxiv_2507_01370/RollingTrial.lean) | `lognormalMtdMeasure`, `lognormalMtdMeasure_median`, `cdf_lognormalMtdMeasure_simDoseScale`, `RollingStep`, `RollingExec`, `currentRec_le_realized`, `currentRec_toxicity_invariant`, `currentRec_ao_mono`, `currentRec_to_mono` |

## Reusable Library Support

The paper builds on general categorical and order-theoretic foundations in `PaperLib`:
- `PaperLib.CategoryTheory.Monoidal.Preorder` (symmetric monoidal categories and braided strong
  monoidal functors from ordered commutative monoids),
- `PaperLib.Order.Hom.RightKan` (monotone rectification and pointwise right Kan extensions on
  preorders),
- `PaperLib.Order.Hom.GaloisCascade` (finite-chain fiber cascades, lower Galois cascades,
  `WithTop` adjunctions, no-top obstructions, and cautious level-set LUB approximations),

as well as `TauCeti.Probability.Distributions.LogNormal.Quantile` for the lognormal MTD
distribution and Gaussian CDF identities.

## Formalization Notes

Source checked: `escatology.tex` (`arXiv:2507.01370v1`, dated July 1, 2025).

1. **Graded balance implication (Fact 3.18, Section 3.3)**
   - **Source statement**: For $r \in \mathbb{N}^+$, Fact 3.18 states
     $q \preceq_{\mathrm{bal}_r} q' \implies q \preceq_{\mathrm{bal}} q'$, where
     $\preceq_{\mathrm{bal}_r}$ is introduced in Notation 3.17 as the monoidal arrows generated by
     $\langle 1/(1 + r) \rangle_D \preceq_{\mathrm{bal}_r} \langle 0/0 \rangle$.
   - **Discrepancy**: The implication does not hold for the monoidal preorder generated solely by
     $\preceq_{\mathrm{bal}_r}$ without the dose-monotone arrows $\preceq_0$. Every
     $\preceq_{\mathrm{bal}_1}$ step leaves $n_d - 2 t_d$ invariant, so at $D = 1$ we have
     $\langle 1/3 \rangle_1 \preceq_{\mathrm{bal}_2} \langle 0/0 \rangle$ while
     $\langle 1/3 \rangle_1 \not\preceq_{\mathrm{bal}_1} \langle 0/0 \rangle$ ($3 - 2 \cdot 1 = 1 \ne 0$).
     The proof of Fact 3.18 itself applies $\preceq_{\mathrm{tol}_1}$ and
     $\preceq_{\mathrm{titro}_2}, \dots, \preceq_{\mathrm{titro}_D}$ from $\preceq_0$.
   - **Lean counterexample**: `Papers.arxiv_2507_01370.stepBal_two_not_implies_stepBal_one` in
     `Papers/arxiv_2507_01370/Therapeutic.lean`.
   - **Repaired statement**: `Papers.arxiv_2507_01370.leZero_or_balR_step_down` and
     `Papers.arxiv_2507_01370.leZero_or_balR_implies_bal1` in
     `Papers/arxiv_2507_01370/Therapeutic.lean`, proving that in the monoidal preorder generated by
     $\preceq_0 \cup \{\preceq_{\mathrm{bal}_r}\}$ ($r \ge 1$), the $\mathrm{bal}_1$ relation
     $b + \langle 1/2 \rangle_D \preceq b$ holds.

2. **Algebraic structure of $\Delta Q^D$ (Fact 3.23, Section 3.4)**
   - **Source statement**: Fact 3.23 states that $\Delta Q^D$ is an Abelian group with the
     operation $(+)$ inherited from $Q^D$, "and hence a commutative ring over $\mathbb{Z}$ with
     multiplication $(\cdot)$ defined in the natural way."
   - **Clarification**: An Abelian group canonically carries a $\mathbb{Z}$-module structure
     (integer scalar multiplication $(\cdot) : \mathbb{Z} \times \Delta Q^D \to \Delta Q^D$), which
     is all that is used in the integer linear combinations of Fact 3.31 and Theorem 3.33; it does
     not canonically determine an internal ring multiplication on $\Delta Q^D$.
   - **Formalized statement**: `Papers.arxiv_2507_01370.DiffTally` in
     `Papers/arxiv_2507_01370/Characterization.lean` is endowed with its canonical `AddCommGroup`
     instance (`Papers.arxiv_2507_01370.DiffTally.instAddCommGroup`, inducing the standard
     `Module ℤ` action) without introducing an extraneous ring multiplication.

3. **Lower Galois enrollment right adjoint codomain (Section 4, Eq. (10))**
   - **Source statement**: A lower Galois enrollment is defined as a monotone map
     $E : \mathcal{Q} \to \mathcal{D}$ admitting a right adjoint $G : \mathcal{D} \to \mathcal{Q}$
     satisfying $E(q) \le d \iff q \preceq G(d)$ for all $q \in \mathcal{Q}$ and
     $d \in \mathcal{D} = \{0, 1, \dots, D\}$.
   - **Discrepancy**: For every $D \ge 1$ and $r \ge 1$, the partial order
     $\mathcal{Q}_r = (Q^D, \preceq_r)$ has no greatest element (for any $q$, adding
     $\langle 0/1 \rangle_1$ yields a strictly safer tally $q \prec_r q + \langle 0/1 \rangle_1$).
     Since $D$ is the top element of $\mathcal{D}$, any Galois connection $E \dashv G$ into
     $\mathcal{Q}_r$ would force $q \preceq_r G(D)$ for all $q \in \mathcal{Q}_r$, which is
     impossible. Immediately afterward (Eq. (10)), the paper parameterizes a lower Galois
     enrollment by only the $D$ thresholds $g_0 \preceq \dots \preceq g_{D-1} \in \mathcal{Q}_r$
     and assigns $D$ on the complement $\mathcal{Q}_r \setminus \downarrow g_{D-1}$.
   - **Lean counterexample**: `Papers.arxiv_2507_01370.not_exists_untopped_galoisEnrollment` in
     `Papers/arxiv_2507_01370/Protocols.lean` (combining `TallySpace.no_greatest_element` with
     `OrderHom.not_exists_galoisConnection_finSucc_of_noTop`).
   - **Repaired statement**: `Papers.arxiv_2507_01370.galoisConnection_withTop_galoisEnrollment`
     in `Papers/arxiv_2507_01370/Protocols.lean`, which adjoins a formal top element $\top$
     (`WithTop (TallySpace D r)`) and maps $D \mapsto \top$ (`OrderHom.withTopLiftCascade`),
     yielding a genuine Galois connection whose restriction to $\mathcal{Q}_r$ is the exact
     $D$-threshold cascade of Eq. (10).

4. **Closest lower-Galois approximation threshold formula (Section 4, Eq. (11))**
   - **Source statement**: Eq. (11) writes $g_d = \bigvee F^{-1}(d)$ for the minimal thresholds
     satisfying the cautionary bound $F(q) \le d \implies q \preceq g_d$ and
     $g_0 \preceq \dots \preceq g_{D-1}$.
   - **Discrepancy**: For a general partial map $F : \mathcal{A} \to \mathcal{D}$ (even when $F$ is
     monotone and every exact-fiber join $\bigvee F^{-1}(d)$ exists in $\mathcal{Q}_r$), taking
     joins over the exact fibers $F^{-1}(d)$ rather than the downward-closed sublevel sets
     $F^{-1}(\downarrow d) = \{a \in \mathcal{A} \mid F(a) \le d\}$ (as written earlier in
     Section 4) can violate both monotonicity $g_0 \preceq g_1$ and the cautious-approximation
     bound $F(a) \le d \implies a \preceq g_d$. (Moreover, since $\mathcal{Q}_r$ is not a lattice
     by Corollary 3.36, existence of each join as a valid tally must be checked—which does hold,
     with $\bigvee F^{-1}(d) = \bigvee F^{-1}(\downarrow d)$, for the $D = 3$ 3+3 protocol in
     $\mathcal{Q}_2$.)
   - **Lean counterexample**: `Papers.arxiv_2507_01370.exact_fiber_join_not_monotone_Q1` in
     `Papers/arxiv_2507_01370/Protocols.lean`, on the 2-element antichain
     $\mathcal{A} = \{(0/2, 0/0), (0/0, 0/1)\} \subset \mathcal{Q}_1$ ($D = 2, r = 1$) with
     $F(0/2, 0/0) = 0$ and $F(0/0, 0/1) = 1$, where both exact-fiber least upper bounds exist in
     $\mathcal{Q}_1$ yet $g_0 \not\preceq_1 g_1$ and $(0/2, 0/0) \not\preceq_1 g_1$.
   - **Repaired statement**: `Papers.arxiv_2507_01370.cautious_galoisEnrollment_of_isLUB` in
     `Papers/arxiv_2507_01370/Protocols.lean`, taking $g_d$ to be a least upper bound of
     $F^{-1}(\downarrow d)$ for each $d < D$, which guarantees monotonicity, global cautiousness
     `galoisEnrollment g ≤ rightKanProtocol A F`, and minimality among all monotone cautious
     threshold families. (For the concrete $D = 3$ 3+3 design in $\mathcal{Q}_2$,
     `threeDoseG_isLUB_fiber` and `threeDoseG_isLUB_sublevel` verify that both coincide.)
