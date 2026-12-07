# Formalization of *Summable Orbits and the Minimal Caristi Potential* (`arXiv:2512.18153v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the compiled manuscript `summable_orbits.tex` of `arXiv:2512.18153v2` by
Roblêdo Mak's Miranda Sette. All definitions, lemmas, propositions, theorems, corollaries, examples,
and non-vacuity and sharpness witnesses across Sections 2–5 are formalized and proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Summable Orbits and the Minimal Caristi Potential*
- **Author(s)**: Roblêdo Mak's Miranda Sette (Universidade Federal da Grande Dourados — UFGD)
- **Copyright**: Copyright © 2026 Roblêdo Mak's Miranda Sette (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.18153 (`arXiv:2512.18153v2`); arXiv `math.FA` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are
  an AI-generated mathematical formalization adapted from the source preprint. No endorsement by
  or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Mathematical Scope

- **Section 2 (Preliminaries)**: Orbit gaps $d_f^n(x) = d(f^n(x), f^{n+1}(x))$, partial orbit
  sums, the extended nonnegative orbit potential $\varphi_f : M \to [0, +\infty]$ (Eq. (1)), the
  exact cocycle identity $\varphi_f(x) = d(x, f(x)) + \varphi_f(f(x))$ and shifted tail formula
  (Lemma 2.1, Eq. (2)), lower semicontinuity of $\varphi_f$ from lower semicontinuity of every
  $d_f^n$ (Lemma 2.2), and properness of extended-real potentials via `TauCeti.IsProper`.
- **Section 3 (The orbit-summability criterion)**: Summable forward orbits (Definition 3.1
  `HasSummableOrbit`), the Orbit-Summability Criterion on complete metric spaces under
  `LowerSemicontinuous (orbitPotential f)` together with strong convergence of any summable orbit to
  a fixed point (Theorem 3.1), the separating example on `separatorSet`
  ($\{0\} \cup \{1/n : n \ge 1\} \cup \{1/n + 4^{-n} : n \ge 1\} \cup \{2\}$) where $\varphi_f$ is
  continuous while $d_f^0$ fails to be lower semicontinuous at $0$ (Example 3.1), and positive
  discontinuous and sharpness witnesses on $\mathbb{R}$.
- **Section 4 (Relation to Caristi's theorem)**: Descent-form Caristi potentials
  `IsCaristiPotential` and Caristi maps `IsCaristiMap` (Definition 4.1, with Caristi's descent
  inequality given by displayed Eq. (3) inside Definition 4.1), Caristi's Fixed Point Theorem
  proved via Ekeland's variational principle on a closed sublevel set (Theorem 4.1), the orbit
  potential as a Caristi potential when $\varphi_f$ is lower semicontinuous and some orbit is
  summable (Proposition 4.1), global minimality $(\varphi_f(x) \le \varphi(x) - \inf_M \varphi)$
  for all $x \in M$ and summability on $\operatorname{dom} \varphi$ (Proposition 4.2, Eq. (4)), the
  full equivalence between summable orbits and Caristi maps together with minimality and fixed-point
  existence (Theorem 4.2), and non-contractive, separator, $\top$-attaining, and unbounded-below
  sharpness witnesses.
- **Section 5 (Application: summable comparison contractions)**: Summable comparison functions
  (Definition 5.1, matched identically with `IsCComparisonFunction` from
  `PaperLib.Topology.FixedPoint.ComparisonFunction`), uniqueness and global Picard convergence
  for Bianchini–Grandolfi contractions proved via Lemma 2.2 and Theorem 3.1 (Corollary 5.1,
  Eq. (5)), recovery of the Banach contraction principle (Corollary 5.2), and the boundary analysis
  of $\psi(t) = t / (1 + t)$ (`ratComparison`, Example 5.1) showing Boyd–Wong and Matkowski
  fixed-point solvability alongside divergence $\sum_{n \ge 0} \psi^n(t) = +\infty$ for every
  $t > 0$ and a complete ultrametric `ratComparison`-contraction (`BoundaryUltrametric`,
  `boundaryShift`) admitting a non-summable forward orbit.

## Section-to-Module Mapping

| Source section (`summable_orbits.tex`) | Module | Key Lean declarations (`namespace Papers.arxiv_2512_18153`) |
| :--- | :--- | :--- |
| Section 2 (Preliminaries, Lemma 2.1 and Eq. (2), Lemma 2.2) | `Papers/arxiv_2512_18153/OrbitSummability.lean` | `orbitGap`, `orbitPartialSum`, `orbitPotential`, `orbitPotential_eq_edist_add_apply`, `orbitPotential_iterate`, `lowerSemicontinuous_orbitPotential`, `lowerSemicontinuous_coe_ereal_orbitPotential`, `isProper_iff_lt_top` |
| Section 3 (Definition 3.1, Theorem 3.1, Example 3.1) | `Papers/arxiv_2512_18153/OrbitSummability.lean` | `HasSummableOrbit`, `exists_tendsto_iterate_and_isFixedPt_of_orbitPotential_lt_top`, `orbit_summability_fixed_point`, `orbit_summability_fixed_point_summable`, `separatorSet`, `separatorMap`, `continuous_orbitPotential_separatorMap`, `not_lowerSemicontinuous_orbitGap_separatorMap`, `exists_separator_lsc_orbitPotential_not_lsc_orbitGap`, `discontinuousOrbitWitness`, `nonLscOrbitWitness` |
| Section 4 (Definition 4.1 and displayed Eq. (3), Theorem 4.1, Propositions 4.1–4.2 and Eq. (4), Theorem 4.2) | `Papers/arxiv_2512_18153/Caristi.lean` | `IsBoundedBelow`, `IsCaristiPotential`, `IsCaristiMap`, `caristi_fixed_point`, `IsCaristiMap.exists_isFixedPt`, `isCaristiPotential_orbitPotential`, `orbitPotential_le_sub_iInf_of_caristi`, `coe_ereal_orbitPotential_le_of_nonneg_caristi`, `orbit_summability_iff_isCaristiMap`, `orbit_summability_equiv_caristi`, `exists_fixedPt_iff_exists_caristi_potential`, `exists_separator_caristi_witness`, `exists_top_attaining_caristi_witness` |
| Section 5 (Definition 5.1, Corollary 5.1 and Eq. (5), Corollary 5.2, Example 5.1) | `Papers/arxiv_2512_18153/ComparisonContractions.lean` | `isCComparisonFunction_iff_summableComparison`, `isCComparisonFunction_apply_lt_self`, `bianchini_grandolfi_contraction`, `bianchini_grandolfi_existsUnique_fixedPt`, `banach_contraction_principle`, `banach_contraction_principle_tendsto`, `isBoydWongFunction_ratComparison`, `existsUnique_fixedPt_of_dist_le_ratComparison`, `not_summable_ratComparison_iterate`, `exists_nonBanach_ratComparison_contraction_witness`, `BoundaryUltrametric`, `boundaryShift`, `orbitPotential_boundaryShift_term_zero` |
| Paper umbrella | `Papers/arxiv_2512_18153.lean` | Re-exports `OrbitSummability`, `Caristi`, and `ComparisonContractions` |
