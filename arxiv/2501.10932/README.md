# Convergence Speed of the Pressure Function at Zero Temperature (`arXiv:2501.10932v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Renaud Leplaideur, *"On the speed of convergence of the pressure function at zero temperature"* (`arXiv:2501.10932v1`, 2025-01-18).

## Formalization Notes

During the formalization of Renaud Leplaideur, *"On the speed of convergence of the pressure
function at zero temperature"* (`arXiv:2501.10932v1`, submitted 2025-01-18, compiled lines
`1–1122` of `main.tex`), two repairable statement discrepancies
were identified under the paper's standing assumptions. Both are accompanied by formal
counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and
adjusted formulations that preserve every downstream theorem in full.

---

### 1. Finiteness of external transition costs (Lemma 11, `main.tex:595–605`, also `main.tex:337` and `main.tex:1120`)

- **Compiled statement**: Lemma 11 (`main.tex:597`) asserts unconditionally that
  for any irreducible components $\Omega_i, \Omega_j$ of the Aubry set $\Omega$, the external
  transition cost $S^{\mathrm{ext}}(j, i)$ (written $S^{\mathrm{ext}}(i, j)$ in Lemma 11)
  is a finite non-positive real number. Line `337` and line `1120` (after Theorem B) reiterate
  that $S^{\mathrm{ext}}(\Omega', \Omega')$ is a finite negative real number.
- **Note**: By Definition 3 (`main.tex:327–331`),
  $$S^{\mathrm{ext}}(j, i) := \inf_{x \in \Omega_i} \sup \{ S(y, z) + A(z) \mid \sigma(z) = x,\ z \notin \Omega_i,\ y \in \Omega_j \}.$$
  If a point $x \in \Omega_i$ has *all* of its 1-step $\sigma$-preimages $z \in \sigma^{-1}(x)$
  already inside $\Omega_i$, then the inner set $\{z \mid \sigma(z) = x,\ z \notin \Omega_i\}$
  is empty, so its supremum is $-\infty$ (`⊥ : WithBot ℝ`) and hence $S^{\mathrm{ext}}(j, i) = -\infty$.
  (In addition, the short proof sketch at `main.tex:601–604` swaps the indices $i$ and $j$
  relative to Definition 3 at `main.tex:330` and omits the $A(z)$ summand, though the
  counterexample already occurs for $j = i$ independently of indexing.)
- **Formal counterexample (`Papers.arxiv_2501_10932.counterexample_lem_finitcosts3`, `Papers/arxiv_2501_10932/ErrataExamples.lean`)**:
  Consider the primitive full 2-shift over `Fin 2` (`Dynamics.FullRel (Fin 2)`) with potential
  `goldenMeanPotential` ($A_{\mathrm{gm}}(x) = -1$ if $x_0 = x_1 = 1$, and $0$ otherwise).
  The theorem proves jointly that:
  1. the transition matrix is primitive, $A_{\mathrm{gm}}$ is $(1/2)$-Hölder, $A_{\mathrm{gm}} \le 0$,
     $m(A_{\mathrm{gm}}) = 0$, and $A_{\mathrm{gm}} \not\equiv 0$;
  2. the Aubry set equals `goldenMeanSubshift` ($K_{\mathrm{gm}}$, sequences avoiding `11`), which
     is the unique irreducible component of $\Omega$ and has positive entropy
     $h_{\mathrm{top}}(K_{\mathrm{gm}}) \ge \frac{1}{3}\log 2 > 0$;
  3. every 1-step preimage of $0^\infty \in K_{\mathrm{gm}}$ is either $0^\infty$ or
     $1 \cdot 0^\infty$, both of which lie in $K_{\mathrm{gm}}$; consequently,
     `externalCost (Dynamics.FullRel (Fin 2)) goldenMeanPotential goldenMeanSubshift goldenMeanSubshift = ⊥`.
- **Adjusted formulation & downstream proofs**:
  - `externalCost_nonpos` and `externalCost_self_lt_zero` (`Papers/arxiv_2501_10932/AubryComponents.lean`) hold
    unconditionally in `WithBot ℝ`.
  - `externalCost_ne_bot` (`Papers/arxiv_2501_10932/AubryComponents.lean`) establishes finiteness ($S^{\mathrm{ext}}(j, i) \ne \bot$)
    under the additional external-preimage hypothesis
    `hpre : ∀ x ∈ C_i, ∃ z, σ z = x ∧ z ∉ C_i`.
  - Modeling $S^{\mathrm{ext}}$ in `WithBot ℝ` leaves `prop_minoprincipale` (`Papers/arxiv_2501_10932/MainEstimate.lean`),
    `theoA`, and `theoB` (`Papers/arxiv_2501_10932/MainTheorems.lean`) completely unconditional in `WithBot ℝ`; whenever
    `hpre` holds (e.g., on the positive-entropy witness `nonvacuity_theoA_and_theoB_real` in
    `Papers/arxiv_2501_10932/ErrataExamples.lean`), `theoB_real` recovers $-\infty < S^{\mathrm{ext}}(\Omega', \Omega') < 0$
    as a finite negative real number. Notice that Claim 1 (`main.tex:1051–1054`) only
    guarantees a backward escape from $\Omega_i$ in at most $N_0 - 1$ steps rather than $1$ step,
    which suffices for Proposition 20 even when `hpre` fails at some $x \in \Omega_i$.

---

### 2. Real-valuedness and Lipschitz continuity of $y \mapsto S(x, y)$ (Lemma 5, item 2, `main.tex:472`, also `main.tex:294`)

- **Compiled statement**: Item 2 of Lemma 5 (`main.tex:472`, restated at
  `main.tex:294`) claims that *"for any fixed $x \in X$, the map $y \mapsto S(x, y)$ is Lipschitz
  continuous"* (implicitly real-valued).
- **Note**: For $x \in X \setminus \Omega$, $S(x, y)$ need neither be finite nor
  continuous in $y$. Indeed, every orbit starting sufficiently close to $x$ may accumulate
  arbitrarily negative Birkhoff sums before reaching $y$, driving $S^\varepsilon(x, y) \to -\infty$
  even though $S(x, x)$ can be finite.
- **Formal counterexample (`Papers.arxiv_2501_10932.counterexample_lemaManebon_item2`, `Papers/arxiv_2501_10932/ErrataExamples.lean`)**:
  On the same primitive full 2-shift with `goldenMeanPotential`, take $x = 1^\infty \notin \Omega$,
  $y = 0^\infty$, and $y_k = 1^k 0^\infty \to 1^\infty$. The theorem verifies that:
  1. $1^\infty \notin \Omega$;
  2. $S(1^\infty, 1^\infty) = -1$ (by item 4 since $\sigma(1^\infty) = 1^\infty$);
  3. $S(1^\infty, 0^\infty) = -\infty$ (`⊥ : WithBot ℝ`) and $S(1^\infty, y_k) = -\infty$ for all
     $k \in \mathbb{N}$ despite $y_k \to 1^\infty$;
  4. hence there is no real-valued function $f : X \to \mathbb{R}$ representing $y \mapsto S(1^\infty, y)$,
     nor is $y \mapsto S(1^\infty, y)$ continuous at $y = 1^\infty$.
- **Adjusted formulation & downstream proofs**:
  - `manePotential_ne_bot_of_mem_aubrySet`, `exists_lower_bound_manePotential_of_mem_aubrySet`, and
    `lipschitz_manePotential_of_mem_aubrySet` (`Papers/arxiv_2501_10932/ManePotential.lean`) prove that whenever $x \in \Omega$
    (`x ∈ aubrySet T A`), $S(x, y)$ is finite everywhere and $y \mapsto S(x, y)$ is Lipschitz
    continuous with respect to `sftDist` with a uniform Lipschitz constant across all $x \in \Omega$.
  - Every downstream proof in `main.tex` (Lemma 10, Lemma 11, Lemma 12,
    Proposition 20) only applies Lipschitz continuity of $S(x, \cdot)$ for $x \in \Omega$,
    so the restricted statement suffices for all subsequent results.

## Source & Attribution

- **Title**: *On the speed of convergence of the pressure function at zero temperature*
- **Author(s)**: Renaud Leplaideur
- **Copyright**: Copyright © 2025 Renaud Leplaideur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.10932v1 (`arXiv:2501.10932v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

- **Compiled TeX coverage**: Every formalizable definition, lemma, proposition, claim, corollary, and main theorem in the compiled body of `main.tex` (lines `1–1122`; lines `1123–3220` are `%`-commented draft notes outside the compiled document, and there are no external `.tex` includes or figures) is formalized and proved in full.
- **Axioms**: All proofs compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems.
- **Statement refinements & non-vacuity**: Two minor statement discrepancies in `main.tex` (Lemma 11 and Lemma 5, item 2) have formal counterexamples under standard Lean axioms in [`Papers/arxiv_2501_10932/ErrataExamples.lean`](Papers/arxiv_2501_10932/ErrataExamples.lean) and adjusted formulations preserving all downstream results; see [Formalization Notes](#formalization-notes). In addition, `nonvacuity_theoA_and_theoB_real` and `nonvacuity_theoA_coboundary` verify joint satisfiability of all hypotheses of Theorems A and B (including `hpre`) on a primitive 3-shift with positive ground-state entropy $h = \log 2 > 0$.

## Shared Mathematical Foundations Used

The formalization states all results on canonical `Mathlib` and `PaperLib` carriers rather than rebuilding local dynamical foundations:

- **One-sided symbolic spaces, Hölder potentials, and cylinders** (`PaperLib.Dynamics.HyperbolicMarkovCoding.HolderPotential`): `Dynamics.OneSidedMarkovSpace T`, `Dynamics.oneSidedMarkovShift T`, `Dynamics.IsOneSidedHolder (1 / 2) A`, `Dynamics.oneSidedSupNorm`, `Dynamics.oneSidedHolderSeminorm`, `Dynamics.oneSidedCylinder`, `Dynamics.oneSidedMarkovCons`, `Dynamics.FullRel`.
- **Transfer operator, Ruelle–Perron–Frobenius, and pressure** (`PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleGibbs`): `Dynamics.sftTransferOp`, `Dynamics.IsRuelleGibbsEquilibrium`, `Dynamics.ruelle_perronFrobenius_gibbs_of_isPrimitive`, `Dynamics.sftTopologicalPressure`, `Dynamics.maxErgodicAverage`, `Dynamics.measureFreeEnergy`.
- **Zero-temperature pressure convergence and Kolmogorov–Sinai entropy** (`PaperLib.Dynamics.ThermodynamicFormalism.ZeroTempGap.PrimitiveGap`): `Dynamics.groundStateEntropy`, `Dynamics.groundStateSet`, `Dynamics.tendsto_sftTopologicalPressure_calibrated_atTop`, `Dynamics.exists_exp_gap_calibrated_of_ne_univ`, `Dynamics.kolmogorovSinaiEntropy_oneSidedMarkovShift_eq_dynamical`.
- **Calibrated subactions and coboundary reduction** (`PaperLib.Dynamics.ThermodynamicFormalism.ZeroTempGap.CalibratedSubaction`): `Dynamics.calibratedPotential`, `Dynamics.exists_calibrated_subaction_of_isPrimitive`, `Dynamics.sftTopologicalPressure_smul_calibratedPotential`.
- **Inverse branches, occupation measures, and ergodic decomposition**: `PaperLib.Dynamics.ThermodynamicFormalism.ZeroTempGap.IrreducibleReduction`, `PaperLib.Dynamics.Ergodic.OccupationWeakConvergence`, and `PaperLib.Probability.Ergodic.ErgodicDecomposition`.

## Module Architecture

- [`Papers/arxiv_2501_10932.lean`](Papers/arxiv_2501_10932/) — root export importing all paper modules.
- [`Papers/arxiv_2501_10932/Defs.lean`](Papers/arxiv_2501_10932/Defs.lean) — symbolic ultrametric `sftDist` (`sftMetricSpace`), `manePotentialEps`, `manePotential`, `aubrySet`, `aubryRel`, `IsIrreducibleComponent`, `externalCost`, `maxPlusCycleMean`, `maxPlusEigenvalue`, `IsCalibratedSubaction`, `IsSubshiftWord`, `subshiftWordCount`, `subshiftEntropy`.
- [`Papers/arxiv_2501_10932/ManePotential.lean`](Papers/arxiv_2501_10932/ManePotential.lean) — monotonicity, Lemma 4, and Lemma 5 items 1–4 (with sharp `x ∈ aubrySet` repair for item 2).
- [`Papers/arxiv_2501_10932/AubryComponents.lean`](Papers/arxiv_2501_10932/AubryComponents.lean) — Lemma 8, Lemma 6, $\sigma$-invariance and nonemptiness of $\Omega$, Lemma 9, Lemma 10, Lemma 11 (with sharp `hpre` repair), and Lemma 12.
- [`Papers/arxiv_2501_10932/Neighborhoods.lean`](Papers/arxiv_2501_10932/Neighborhoods.lean) — Section 2.3 Laplace asymptotics (Lemma 16), neighborhoods `sftNbhd`, maximal invariant subshifts `maxInvNbhd`, entropy monotonicity/continuity, Lemma 17, Lemma 19, and `nbhdTransferOp`.
- [`Papers/arxiv_2501_10932/ZeroPotentialEigenmeasure.lean`](Papers/arxiv_2501_10932/ZeroPotentialEigenmeasure.lean) — Cesàro / Riesz–Markov–Kakutani construction of conformal eigenmeasures for the zero potential on a nonempty SFT.
- [`Papers/arxiv_2501_10932/ConformalEigenmeasure.lean`](Papers/arxiv_2501_10932/ConformalEigenmeasure.lean) — higher-block recoding constructing conformal probability eigenmeasures `ν_ε` on `maxInvNbhd T C ε` (Equation (1)).
- [`Papers/arxiv_2501_10932/Subactions.lean`](Papers/arxiv_2501_10932/Subactions.lean) — Arzelà–Ascoli uniform convergence of $\frac{1}{\beta_n} \log H_{\beta_n A}$ to a calibrated subaction and coboundary reduction (Section 2.2.1).
- [`Papers/arxiv_2501_10932/MatherMane.lean`](Papers/arxiv_2501_10932/MatherMane.lean) — maximizing measures, Mather set $\mathcal{M}_a \subseteq \Omega$, Mañé representation (Lemma 13), and constancy on irreducible components (Corollary 14).
- [`Papers/arxiv_2501_10932/EntropySemicontinuity.lean`](Papers/arxiv_2501_10932/EntropySemicontinuity.lean) — ergodic maximizing support confinement, upper semicontinuity of Kolmogorov–Sinai entropy, and variational bound $h_\mu(\sigma) \le h_{\mathrm{top}}(\mathrm{supp}(\mu))$.
- [`Papers/arxiv_2501_10932/MaxEntropyAubry.lean`](Papers/arxiv_2501_10932/MaxEntropyAubry.lean) — ergodic maximizing measure achieving $h$, equality $h_{\mathrm{top}}(\Omega) = h$, and existence of a maximal-entropy irreducible component $\Omega_i$.
- [`Papers/arxiv_2501_10932/MainEstimate.lean`](Papers/arxiv_2501_10932/MainEstimate.lean) — `sftNbhdTransferOp`, `exists_limitMeasure_ineq` (Equations (2)–(4)), `exists_escape_preimage_bound` (Claim 1), and `prop_minoprincipale` (Proposition 20).
- [`Papers/arxiv_2501_10932/MainTheorems.lean`](Papers/arxiv_2501_10932/MainTheorems.lean) — `theoA_of_tendsto_seq`, `pressure_gap_pos_of_exists_ne_zero`, `pressure_gap_rate_bounded`, `theoA`, `theoA_real`, `theoB`, `theoB_real`, `theoA_coboundary`.
- [`Papers/arxiv_2501_10932/ErrataExamples.lean`](Papers/arxiv_2501_10932/ErrataExamples.lean) — upper semicontinuity of $x \mapsto S(x, y)$, component separation, topological Lemma 4, formal counterexamples (`counterexample_lem_finitcosts3`, `counterexample_lemaManebon_item2`), and positive-entropy non-vacuity witnesses.
- [Formalization Notes](#formalization-notes) — detailed record of both statement discrepancies and their counterexamples/repairs.

## Source Correspondence (`main.tex` lines 233–1122)

| Source item (`main.tex`) | Lean declaration(s) | Module | Notes |
|:--- |:--- |:--- |:--- |
| Metric $d$, Lipschitz regularity (`L258–268`) | `sftDist`, `sftMetricSpace`, `isOneSidedHolder_half_of_lipschitzWith`, `abs_sub_le_oneSidedHolderSeminorm_mul_sftDist` | `Defs.lean` | $d(x,y) = 2^{-\min\{i \mid x_i \ne y_i\}}$ matches `(1/2)`-Hölder on `OneSidedMarkovSpace T` |
| Definition 1 (`L273–281`, `L422–424`) | `manePotentialEps`, `manePotential`, `aubrySet` | `Defs.lean` | Extended-real `WithBot ℝ` encodes empty / $-\infty$ values |
| $\mathcal{M}_{\max}(A), \mathcal{M}_a \subseteq \Omega$ (`L266–289`, `L361`) | `maximizingMeasures`, `matherSet`, `matherSet_nonempty`, `matherSet_subset_aubrySet`, `subshiftEntropy_aubrySet_eq_groundStateEntropy`, `exists_irreducibleComponent_entropy_eq` | `MatherMane.lean`, `MaxEntropyAubry.lean` | Full variational/ergodic-decomposition identification $h_{\mathrm{top}}(\Omega) = h$ |
| Definition 2 (`L303–306`, `L323`) | `aubryRel`, `IsIrreducibleComponent`, `disjoint_irreducibleComponents`, `exists_pos_dist_irreducibleComponents` | `Defs.lean`, `ErrataExamples.lean` | Pairwise disjoint compact equivalence classes at positive distance |
| Definition 3, max-plus $\lambda$ (`L327–358`) | `externalCost`, `maxPlusCycleMean`, `maxPlusEigenvalue` | `Defs.lean` | Finite-cycle max-plus eigenvalue in `WithBot ℝ` |
| Theorem A (`L365–368`, `L1096–1110`) | `theoA_of_tendsto_seq`, `pressure_gap_pos_of_exists_ne_zero`, `pressure_gap_rate_bounded`, `theoA_eigenvalue_le_liminf`, `theoA`, `theoA_real` | `MainTheorems.lean` | Includes tacit non-degeneracy `(hne : ∃ x, A x ≠ 0)` so $P(\beta A) - h > 0$ |
| Section 1.3 (`L373–396`) | — | — | Explanatory Sturmian shift discussion explaining finite-tuple supremum and inequality |
| Lemma 4 (`L426–430`) | `manePotential_ge_of_frequently`, `manePotential_ge_of_tendsto`, `manePotential_ge_of_tendsto_nhds` | `ManePotential.lean`, `ErrataExamples.lean` | Sequences in $\Sigma_T^+$ |
| Lemma 5, items 1–4 (`L469–476`, `L293–296`) | `manePotential_add_le`, `lipschitz_manePotential_of_mem_aubrySet`, `manePotential_eq_of_aubryRel`, `manePotential_eq_right_of_aubryRel`, `manePotential_eq_of_shift`, `upperSemicontinuous_manePotential_fst` | `ManePotential.lean`, `ErrataExamples.lean` | Item 2 repaired on `x ∈ aubrySet T A`; refuted off $\Omega$ by `counterexample_lemaManebon_item2` |
| Lemma 6, Notation 7 (`L501–527`) | `aubryRel_refl_of_mem_aubrySet`, `aubryRel_symm`, `aubryRel_trans`, `mapsTo_shift_irreducibleComponent`, `surjOn_shift_irreducibleComponent`, `aubrySet_nonempty` | `AubryComponents.lean` | Equivalence relation restricted to $\Omega$ (per `main.tex:506, 522`) |
| Lemma 8 (`L533–536`) | `potential_eq_zero_of_mem_aubrySet` | `AubryComponents.lean` | $A \equiv 0$ on $\Omega$ |
| Lemma 9 (`L545–548`) | `externalCost_self_lt_zero` | `AubryComponents.lean` | Strictly negative in `WithBot ℝ` |
| Lemma 10 (`L566–569`) | `isClosed_irreducibleComponent`, `isCompact_irreducibleComponent` | `AubryComponents.lean` | Closed and compact components |
| Lemma 11 (`L595–598`, `L337, 1120`) | `externalCost_nonpos`, `externalCost_ne_bot`, `counterexample_lem_finitcosts3` | `AubryComponents.lean`, `ErrataExamples.lean` | Finiteness repaired via external-preimage assumption `hpre` (see [Formalization Notes](#formalization-notes)) |
| Lemma 12 (`L608–616`) | `exists_seq_tendsto_manePotential` | `AubryComponents.lean` | Approximating orbit sequence from $y \in \Omega$ to $x \in X$ |
| Lemma 13, Corollary 14, Notation 15 (`L630–660`) | `IsCalibratedSubaction`, `exists_uniform_calibratedSubaction_of_tendsto`, `calibratedSubaction_eq_sSup_matherSet`, `calibratedSubaction_eq_sSup_aubrySet`, `calibratedSubaction_const_on_irreducibleComponent` | `Subactions.lean`, `MatherMane.lean` | Uniform subaction limit and Mañé representation |
| Section 2.2.1 (`L664–671`) | `calibratedPotential_nonpos_and_maxErgodicAverage_zero`, `theoA_coboundary` | `Subactions.lean`, `MainTheorems.lean` | Reduction from general $A_{\mathrm{gen}}$ via coboundary |
| Lemma 16 (`L676–681`) | `tendsto_one_div_mul_log_sum_exp`, `tendsto_inv_mul_log_sum_exp_atTop` | `Neighborhoods.lean` | Finite-sum Laplace asymptotics |
| Neighborhoods, Lemma 17, Lemma 19 (`L815–861`, `L911–947`) | `sftNbhd`, `maxInvNbhd`, `isClopen_sftNbhd`, `isClosed_maxInvNbhd`, `tendsto_subshiftEntropy_maxInvNbhd_nhdsWithin`, `support_mapClusterPt_conformal`, `support_clusterPt_conformal_seq`, `exists_escape_time_of_ssubset`, `exists_conformal_eigenmeasure_maxInvNbhd` | `Neighborhoods.lean`, `ConformalEigenmeasure.lean` | Neighborhood SFTs, zero-potential eigenmeasures $\nu_\varepsilon$, and escape time $N_0$ |
| Proposition 20, Equations (2)–(4), Claim 1 (`L874–1092`) | `exists_limitMeasure_ineq`, `exists_escape_preimage_bound`, `calibratedSubaction_ineq_of_pressure_le`, `prop_minoprincipale` | `MainEstimate.lean` | Claim 1 uses $k < N_0$ (i.e. $k \le N_0 - 1$ as in `L1058` vs. `"less than N₀ - 1"` at `L1053`) |
| Theorem B (`L1115–1120`) | `maxPlusEigenvalue_singleton`, `theoB`, `theoB_real` | `MainTheorems.lean` | Collapse to $S^{\mathrm{ext}}(\Omega', \Omega')$ and finite negative real form under `hpre` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2501_10932
lake exe axioms --module Papers.arxiv_2501_10932
```
