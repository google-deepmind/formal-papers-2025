# On a Theorem of Mattila in the $p$-adic Setting (`arXiv:2502.05818`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Boqing Xue, Thang Pham, Le Q. Hung, Le Q. Ham, and
Nguyen D. Phuong, *On a theorem of Mattila in the p-adic setting* (`arXiv:2502.05818v1`,
2025-02-09).

## Formalization Notes

Source inspected: `main.tex` (compiled text of
Boqing Xue, Thang Pham, Le Q. Hung, Le Q. Ham, and Nguyen D. Phuong,
*On a theorem of Mattila in the p-adic setting*, `arXiv:2502.05818`, `2025-02-09`).

The main theorems (`thm:9.9`, `thm:9.10`), incidence estimates (`thm:9.5`, `thm:9.4`),
restriction-duality lemmas (`lem_Ehat_Vm`, `lem_Ehat_Vm1`), extension estimates (`restriction3`,
`restriction6`), and group/orbit lemmas (`lem_staborb`, `lem_staborb1`, `lem_Hensel`,
`lem_car_Gr1`) hold unconditionally as stated. Two auxiliary compiled statements require an
explicit hypothesis or exponent restoration as noted below.

### 1. Omitted Nonzero-Shift Condition in Appendix Lemma `energy4`

- **Source location**: `main.tex`, Appendix, Lemma `\label{energy4}`
  (lines 993–1000).
- **Note**: In the non-isotropic branch $\|\tilde{\mathbf{m}}\| \not\equiv 0 \pmod p$, the
  upper bound
  $$\#\{(\mathbf{x}, \mathbf{y}) \in \mathrm{orb}_r(\mathbf{m})^2 : \mathbf{x} - \mathbf{y} \equiv \mathbf{z} \pmod{p^r}\} \ll p^{r - v_{\mathbf{m}} - 1}$$
  is stated for every $\mathbf{z} \in (\mathbb{Z}/p^r\mathbb{Z})^2$, omitting the hypothesis
  $\mathbf{z} \not\equiv \mathbf{0} \pmod{p^r}$. When $\mathbf{z} = \mathbf{0}$, diagonal pairs
  $(\mathbf{x}, \mathbf{x})$ give cardinality $|\mathrm{orb}_r(\mathbf{m})| = p^{r - v_{\mathbf{m}} - 1}(p - 1)$
  by Lemma `lem_staborb1`, which grows linearly in $p$ relative to $p^{r - v_{\mathbf{m}} - 1}$. In
  the proof of Theorem `restriction6` (lines 1134–1143), the diagonal term
  $\boldsymbol{\zeta} \equiv \mathbf{0} \pmod{p^r}$ is estimated separately and Lemma `energy4` is
  invoked only for $\boldsymbol{\zeta} \not\equiv \mathbf{0} \pmod{p^r}$.
- **Lean counterexample**: `ZMod.erratum_energy4_zero_shift_counterexample` in
  `Papers/arxiv_2502_05818/Fourier.lean` constructs, for every $C \in \mathbb{R}$, a prime
  $p \equiv 1 \pmod 4$, $r = 1$, $\mathbf{m} = (1, 1) \in (\mathbb{Z}/p\mathbb{Z})^2$ (with unit
  coordinates modulo $p$ and $\|\tilde{\mathbf{m}}\| = 2 \not\equiv 0 \pmod p$), and
  $\mathbf{z} = \mathbf{0}$ such that `orbitDiffCount p 1 m 0 = p - 1 > C`.
- **Amended Lean theorem**: `ZMod.energy4_repaired` in `Papers/arxiv_2502_05818/Fourier.lean`
  proves both bounds under the additional nonzero-shift hypothesis `z ≠ 0` (with explicit
  constants $2$ and $1$).

### 2. Omitted Squares in Section 2 Corollary `keyy-2-d`

- **Source location**: `main.tex`, Section 2, Corollary
  `\label{keyy-2-d}` (lines 576–580).
- **Note**: The displayed inequality omits the exponent $2$ on $|\widehat{A}(\mathbf{m})|$
  and $|\widehat{B}(\mathbf{m}')|$, reading
  $$\sum_{\mathbf{m} \neq \mathbf{0}} \sum_{\mathbf{m}' \in V_{\mathbf{m}}} p^{v_{\mathbf{m}}} |\widehat{A}(\mathbf{m})| |\widehat{B}(\mathbf{m}')| \ll p^{-4r - 1/2} |A| |B|^{3/2},$$
  whereas the cited proof template from Corollary `key-2-d`, Lemma `lem_Ehat_Vm1`, and the
  downstream application in Theorem `thm:9.4` (2) (lines 676–677 and 695–697) all involve
  $|\widehat{A}(\mathbf{m})|^2 |\widehat{B}(\mathbf{m}')|^2$. Without the squares, each
  Fourier coefficient of a singleton set decays as $p^{-2r}$ while the number of pairs
  $(\mathbf{m}, \mathbf{m}')$ grows as $p^{3r}$, so the unsquared left-hand side has order
  $p^{-r - 1}$ while the right-hand side has order $p^{-4r - 1/2}$.
- **Lean counterexample**: `ZMod.erratum_corollary_keyy2d_without_sq_counterexample` in
  `Papers/arxiv_2502_05818/RestrictionDuality.lean` proves that for every $C \in \mathbb{R}$,
  taking $p = 5 \equiv 1 \pmod 4$, sufficiently large $r \ge 1$, and nonempty sets
  $A = B = \{\mathbf{0}\} \subseteq (\mathbb{Z}/5^r\mathbb{Z})^2$ makes the unsquared weighted sum
  strictly exceed $C \cdot 5^{-4r - 1/2} |A| |B|^{3/2}$.
- **Amended Lean theorem**: `ZMod.sum_so2Orbit_dftNorm_sq_le_of_mod_four_eq_one` in
  `Papers/arxiv_2502_05818/RestrictionDuality.lean` proves the inequality with the squared norms
  $|\widehat{A}(\mathbf{m})|^2 |\widehat{B}(\mathbf{m}')|^2$ and explicit constant $\sqrt{2}$.

## Source & Attribution

- **Title**: *On a theorem of Mattila in the p-adic setting*
- **Authors / Creators**: Boqing Xue, Thang Pham, Le Q. Hung, Le Q. Ham, and Nguyen D. Phuong
- **Copyright Notice**: Copyright © 2025 Boqing Xue, Thang Pham, Le Q. Hung, Le Q. Ham, and
  Nguyen D. Phuong (retained under CC BY 4.0)
- **Source Preprint**: [`arXiv:2502.05818`](https://arxiv.org/abs/2502.05818) (`2025-02-09`;
  local source metadata in `SOURCE_LICENSE.txt`)
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is provided without warranties under the terms
  of CC BY 4.0 (Section 5,
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation / Modification Notice**: This formalization—comprising `Papers/arxiv_2502_05818.lean`,
  the modules under `Papers/arxiv_2502_05818/`, this `README.md`—is an
  AI-generated Lean 4 adaptation derived from `arXiv:2502.05818`, translating and formalizing
  its mathematical definitions, examples, theorems, and proofs into Lean 4.
- **Non-Endorsement**: No endorsement by the original authors or licensors is implied.

## Scope

All results in Sections 1–4 and the Appendix of `main.tex` are
formalized in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s and no additional axioms.

- **Section 1 & Section 4 (`MainTheorems`)**: formalizes densities, rotated Minkowski difference
  sets $g A - B$, the coset sharpness example (`ex1.3`) and its $\gamma(p)$ sharpness corollary,
  both main theorems (`thm:9.9` for $p \equiv 3 \pmod 4$ and `thm:9.10` for
  $p \equiv 1 \pmod 4$) with explicit absolute proportions and constants as well as existential
  $\gg$ forms, the balanced circle-lift example, the density-condition comparisons, the open
  balanced conjecture (`ZMod.BalancedMattilaPadicConjecture : Prop`) with unconditional partial
  regimes, and concrete non-vacuous $r = 2$ witnesses.
- **Section 2 & Appendix (`Fourier`, `RestrictionDuality`)**: builds on the $p$-adic circle,
  Hensel lifting, orbit-stabilizer, and discrete $L^2$--$L^4$ extension modules in
  `PaperLib.NumberTheory.PadicCircle` and `PaperLib.Analysis.Fourier.DiscreteTorus` to
  formalize normalized discrete Fourier transforms, Plancherel and inversion identities, group
  order $|\mathrm{SO}_2(\mathbb{Z}/p^r\mathbb{Z})|$, stabilizer/orbit counts, extension
  estimates, restriction-duality bounds (`lem_Ehat_Vm`, `lem_Ehat_Vm1`), and weighted orbit
  Fourier sums (`key-2-d`, `keyy-2-d`). Two auxiliary compiled statement discrepancies (the
  missing $\mathbf{z} \neq \mathbf{0}$ hypothesis in `energy4` and the missing squares in
  `keyy-2-d`) are shown not to hold as stated via counterexample and proved in amended form; see
  `## Formalization Notes`.
- **Section 3 (`RigidMotionIncidences`)**: formalizes point-to-rigid-motion incidences
  $\mathcal{I}(P, R)$ over $(\mathbb{Z}/p^r\mathbb{Z})^2$, the universal Plancherel incidence
  bound (`thm:9.5`), both improved restriction-duality incidence bounds (`thm:9.4`), and the
  exact range-improvement characterizations $|B| < p^{2r}$ and $|B| < p^{2r - 1}$.

## Module Organization

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2502_05818.Fourier` | Section 2 & Appendix (`lem_Hensel`, `lem_car_Gr1`, `lem_staborb`, `lem_staborb1`, `restriction3`, `restriction6`, `energy4`) | `ZMod.dftNorm`, `ZMod.plancherel_dftNorm`, `ZMod.hensel_lift_bound_and_full_rank`, `ZMod.card_so2_of_mod_four_eq_one`, `ZMod.so2_stabilizer_and_orbit_of_mod_four_eq_*`, `ZMod.extension_mod_four_eq_*`, `ZMod.energy4_repaired`, `ZMod.erratum_energy4_zero_shift_counterexample` |
| `Papers.arxiv_2502_05818.RestrictionDuality` | Section 2 (`lem_Ehat_Vm`, `lem_Ehat_Vm1`, `key-2-d`, `keyy-2-d`) | `ZMod.sum_so2_mulVec_eq_card_so2Stabilizer_mul_sum_so2Orbit`, `ZMod.sum_norm_dftNorm_so2Orbit_sq_le_of_mod_four_eq_*`, `ZMod.sum_so2Orbit_dftNorm_sq_le_of_mod_four_eq_*`, `ZMod.erratum_corollary_keyy2d_without_sq_counterexample` |
| `Papers.arxiv_2502_05818.RigidMotionIncidences` | Section 3 (`thm:9.5`, `thm:9.4`, range remark) | `ZMod.rigidMotionIncidenceFinset`, `ZMod.rigidMotionIncidenceCount`, `ZMod.abs_rigidMotionIncidenceCount_sub_le_master`, `ZMod.abs_rigidMotionIncidenceCount_sub_le`, `ZMod.abs_rigidMotionIncidenceCount_sub_le_of_mod_four_eq_*`, `ZMod.incidence_range_comparison_mod_four_eq_*` |
| `Papers.arxiv_2502_05818.MainTheorems` | Section 1 & Section 4 (`ex1.3`, `thm:9.9`, `thm:9.10`, balanced conjecture & examples) | `ZMod.density`, `ZMod.rotImage`, `ZMod.disjointTranslateFinset`, `ZMod.card_sub_add_disjointTranslateCount`, `ZMod.example_one_three*`, `ZMod.mattila_padic_mod_four_eq_three*`, `ZMod.mattila_padic_mod_four_eq_one*`, `ZMod.balanced_circle_lift_example`, `ZMod.BalancedMattilaPadicConjecture`, `ZMod.balanced_mattila_of_sqrt_inv_le_density` |
| `Papers.arxiv_2502_05818` | Umbrella export | Re-exports all four paper modules |
