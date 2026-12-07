# Formalization of `arXiv:2504.17285v1`: Liouville-Type Theorems for the 3D Steady Tropical Climate Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yanyan Dong and Zhibing Zhang, *"Some remarks on Liouville type theorems for the 3D steady tropical climate model"* (`arXiv:2504.17285v1`, `math.AP`), proving every definition, preliminary lemma, main theorem, remark, and corollary in the compiled LaTeX source (`main.tex`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Some remarks on Liouville type theorems for the 3D steady tropical climate model*
- **Author(s)**: Yanyan Dong, Zhibing Zhang
- **Copyright**: Copyright © 2025 Yanyan Dong, Zhibing Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.17285 (`arXiv:2504.17285v1`); arXiv `math.AP` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Inventory (`namespace Papers.arxiv_2504_17285`)

- `Papers/arxiv-2504.17285/Defs.lean`: Outer-product divergence `divOuterSelf`, steady tropical climate PDE predicate `IsSteadyTropicalClimateSolution` (system (1.1)) built on `TauCeti.PDE.divVec` and `TauCeti.PDE.directionalConvection`, shift invariance `.sub_const`, constant/non-trivial/negative witnesses, annular domains `annulusSet`, spatial average `thetaMean`, weighted annular norms `annularX`–`annularZPrime`, and global `MemLp` annular decay `tendsto_lpNorm_annulusSet_atTop`.
- `Papers/arxiv-2504.17285/Regimes.lean`: Hölder conjugate `conjExp`, parameter regimes `IsRegimeA1`–`IsRegimeA17`, `IsRegimeB1`–`IsRegimeB10`, `IsRegimeAPrime1`–`IsRegimeAPrime17`, `IsRegimeBPrime1`–`IsRegimeBPrime10`, Sobolev exponent transformations `IsRegimeAPrime1To9.to_isRegimeA1To9` and `IsRegimeAPrime10To17.to_isRegimeA10To17`, and joint parameter witnesses.
- `Papers/arxiv-2504.17285/Iteration.lean`: Iteration Lemma 2.3 and dyadic specializations `le_of_monotoneOn_iteration_three_halves_two_zero`.
- `Papers/arxiv-2504.17285/PoincareSobolev.lean`: $n$-dimensional Poincaré–Sobolev inequality (Lemma 2.2) on bounded connected Lipschitz domains with scale-invariant constants `poincareSobolevConst`, spherical-shell specializations on `TauCeti.PDE.sphericalShell`, `poincareSobolevShell3Const`, and mean-subtraction sharpness.
- `Papers/arxiv-2504.17285/BogovskiiStarLq.lean`: Vector Sobolev spaces `W1pVec`/`W1p0Vec`, zero-mean subspace `lpZeroMeanSubmodule`, test-function density in $L^q_0(\Omega)$, and bounded linear star-shaped Bogovskii right inverse `exists_bogovskii_starShaped_lq` ($1 < q < \infty$).
- `Papers/arxiv-2504.17285/BogovskiiLipschitz.lean`: Zero extension `w1p0VecExtendByZeroL`, two-domain gluing `exists_bogovskii_union_lq`, and finite star-shaped cover peeling `exists_bogovskii_isBoundedLipschitzDomain_lq` for arbitrary bounded connected Lipschitz domains in $\mathbb{R}^3$ ($1 < q < \infty$).
- `Papers/arxiv-2504.17285/BogovskiiOptimal.lean`: Optimal guarded Bogovskii constant `bogovskiiOptimalConst`, nonemptiness `bogovskiiConstSet_nonempty_of_isBoundedLipschitzDomain`, optimal realization, and exact positive-dilation invariance `bogovskiiOptimalConst_smul_eq` (`exists_bogovskii_boundedLipschitz_scaleInvariant`, Lemma 2.1).
- `Papers/arxiv-2504.17285/BogovskiiShell.lean`: Smooth spherical-shell Bogovskii specialization `exists_bogovskii_sphericalShell` and smooth radial shell cut-off and Bogovskii test fields (inequalities (2.1)–(2.2)).
- `Papers/arxiv-2504.17285/SobolevBogovskiiCutoff.lean`: Ball Sobolev `H^1(B_R) ↪ L^6(B_R)` cut-off bound (inequality (3.3)) and uniform Bogovskii cut-off field across all $1 < q < \infty$ (`exists_bogovskii_cutoff_field_all_q`).
- `Papers/arxiv-2504.17285/IntegralEstimates.lean` & `IntegralEstimatesJ5.lean`: Annular integral terms `termJ1`–`termJ5` and Hölder/interpolation/Young estimates (Lemmas 2.4–2.8).
- `Papers/arxiv-2504.17285/EnergyIdentity.lean` & `EnergyInequality.lean`: Integration-by-parts energy identities and radial absorption step inequality `exists_energyBall_step_bound` (inequalities (3.1)–(3.7)).
- `Papers/arxiv-2504.17285/EnergyLimits.lean`: Global `L^6`/`L^2` integrability and annular decay `memLp_and_tendsto_annulus_of_energyBall_bdd` (estimate (3.8)), solution vanishing `eq_zero_and_const_of_tendsto_energyBall_zero`, and Stage-1 bounds.
- `Papers/arxiv-2504.17285/MainTheorem1.lean`: Theorem 1.1 (`liouville_theorem_main1`) across all nine regimes `(A1)`–`(A9)`.
- `Papers/arxiv-2504.17285/MainTheorem2.lean`: Theorem 1.2 (`liouville_theorem_main2`) across all eight regimes `(A10)`–`(A17)`.
- `Papers/arxiv-2504.17285/Remark31Stage1.lean`, `Remark31Bounds.lean`, & `Remark31.lean`: Endpoint relaxations of Remark 3.1(i)–(iv) (`liouville_remark_3_1_i`–`liouville_remark_3_1_iv`).
- `Papers/arxiv-2504.17285/Corollaries.lean`: Corollaries 1.3, 1.4, and 1.5 (`corollary_1_3`, `corollary_1_4`, `corollary_1_5`).
- `Papers/arxiv-2504.17285.lean`: Root re-export umbrella module.

## Scope & Verification

All formal declarations in `Papers.arxiv_2504_17285` compile `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.PDE.divVec`, `TauCeti.PDE.directionalConvection`, `TauCeti.PDE.sphericalShell`, `TauCeti.W1p`, `TauCeti.W1p0`, and `IsBoundedLipschitzDomain`) on `EuclideanSpace ℝ (Fin 3)`. Lemmas 2.1–2.8, Theorem 1.1, Theorem 1.2, Remark 3.1(i)–(iv), and Corollaries 1.3–1.5 faithfully reproduce the paper's statements and proofs.
