# Formalization of `arXiv:2511.01084`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Anton Gjokaj, David Kalaj, and Djordjije
Vujadinovic, *On generalized M. Riesz conjugate function theorem for harmonic mappings*
(`arXiv:2511.01084`). All declarations live in `namespace Papers.arxiv_2511_01084`, are exported
via `Papers/arxiv_2511_01084.lean`, and are proved solely under standard Lean axioms.

## Formalization Notes

This file logs verified minor, locally repairable mathematical discrepancies encountered while
formalizing Anton Gjokaj, David Kalaj, and Djordjije Vujadinovic, *On generalized M. Riesz
conjugate function theorem for harmonic mappings* (`arXiv:2511.01084`, source file
`KVGJ.tex`). Each item below is accompanied by a machine-checked
counterexample in `Papers/arxiv_2511_01084/Errata.lean` (proved under standard Lean axioms) and a
amended statement proved across the main formalization.

1. **Extension of $h_p(t)$ to $\pi \le |t| \le 2\pi$ for $2 \le p \le 4$ (`KVGJ.tex:335`, Lemma `medium`)**
   - *Source statement*: For $2 \le p \le 4$, the extension of $h_p$ to $\pi \le |t| \le 2\pi$ is
     written as $h(t) := h(|t| - \pi)$.
   - *Discrepancy*: Under this literal formula, Theorem `theo123` (eq. (1.16)) fails; for instance,
     at $p = 3$, $c = 1$, $r = 1$, and $t = 4\pi/3$, we have $h_{\mathrm{lit}}(4\pi/3) = 1$,
     giving a strictly negative left-hand side.
   - *Verified counterexample*: `Papers.arxiv_2511_01084.counterexample_medium_literal_extension`.
   - *Repair*: Extend by reflection $h_p(t) := h_p(2\pi - |t|)$ for $\pi \le |t| \le 2\pi$, matching
     the $p > 4$ case (`KVGJ.tex:353`) and the symmetry reduction used in the proof of
     Theorem `theo123` (`KVGJ.tex:482`). With this definition, Theorem `theo123` and Lemma `medium`
     hold on all of $[-2\pi, 2\pi]$ (`theorem_theo123`, `lemma_medium`).

2. **Missing exponent $p$ on $a_{p,c}$ in the two-variable pointwise inequality (`KVGJ.tex:323,362,410,412`, Lemma `medium` and Section 2.1)**
   - *Source statement*: Equation (1.13), Lemma `medium`, and the opening lines of the proof of
     Theorem `Kao` write $(|z|^2 + c|w|^2)^{p/2} \le a_{p,c} |z + \bar w|^p - b_{p,c}|zw|^{p/2} h_p(s + t)$
     with $a_{p,c}$ rather than $a_{p,c}^p$.
   - *Discrepancy*: For $p = 3$, $c = 1$, $z = e^{2\pi i / 3}$, and $w = 1$, one has
     $h_3(2\pi/3) = 0$, $|z + \bar w| = 1$, and $(|z|^2 + |w|^2)^{3/2} = 2^{3/2}$, while
     $a_{3,1} = 2^{1/2} < 2^{3/2}$.
   - *Verified counterexample*: `Papers.arxiv_2511_01084.counterexample_medium_missing_power`.
   - *Repair*: Replace the unpowered factor $a_{p,c}$ by $a_{p,c}^p$ (consistent with $A = 2^{-p/2} ((1 + c + S)\csc^2(\pi/p))^{p/2} = a_{p,c}^p$
     in Theorem `theo123`, `KVGJ.tex:379`, and with taking $p$-th roots in Theorem `Kao`,
     `KVGJ.tex:295`). This yields the sharp pointwise bound `lemma_medium` and the boundary
     inequality `theorem_kao_ineq`.

3. **Equality non-attainment at $p = 2$ (`KVGJ.tex:298`, Theorem `Kao`)**
   - *Source statement*: Theorem `Kao` states for all $p \in [2, \infty)$ and $c > 0$ that equality
     in (1.9) is never attained except for the zero function.
   - *Discrepancy*: At $p = 2$, $a_{2,c} = \sqrt{\max(1, c)}$, so for every $c > 0$ a nonzero
     constant harmonic mapping ($g \equiv 1, h \equiv 0$ when $c \le 1$; $g \equiv 0, h \equiv 1$
     when $c > 1$) lies in $\mathbf{h}^2$, satisfies $\Re(g(0)h(0)) = 0$, and attains exact
     equality on every circle $|z| = r$ and on $\mathbf{T}$.
   - *Verified counterexample*: `Papers.arxiv_2511_01084.counterexample_kao_equality_p_eq_two`.
   - *Repair*: Restrict equality non-attainment to $p > 2$, where strict non-attainment holds for
     all $c > 0$ (`theorem_kao_no_equality`).

4. **Second inequality for the difference quotient $h(v) = (g(u, v) - g(v, v))/(u - v)$ (`KVGJ.tex:725,747`, Lemma `lemapm`)**
   - *Source statement*: Lemma `lemapm` (`KVGJ.tex:725`) asserts that for $1 \le v \le (1 + \sec q)/2$
     and $u \ge v$, $h(v) \ge h(1) = \cos q (1 - \cos q)$, while line `KVGJ.tex:747` quotes the
     reversed bound $h(v) \le h(1) = \cos q (1 - \cos q)$.
   - *Discrepancy*: Neither inequality holds throughout the stated parameter domain:
     - At $p = 3$, $v = 5/4$, $u = 2$, we have $h(v) < \cos(\pi/3)(1 - \cos(\pi/3))$.
     - At $p = \pi / \arccos(1/4)$, $v = 2$, $u = 3$, we have $h(v) > \cos(\pi/p)(1 - \cos(\pi/p))$.
   - *Verified counterexamples*: `Papers.arxiv_2511_01084.counterexample_lemapm_second_claim` and
     `Papers.arxiv_2511_01084.counterexample_lemapm_reversed_claim`.
   - *Repair*: The first conclusion $g(u, v) \ge g(v, v) \ge 0$ of Lemma `lemapm` holds verbatim
     (`lemma_lemapm_ge`), and the discriminant inequality $a_1^2 - 4 a_0 a_2 \le 0$ for
     Theorem `theo123` is proved directly from the exact coefficient
     $a_0 = \cos q (\cosh(b - a) - 1)$ in `PointwiseDiscriminant.lean` and `PointwiseMain.lean`.

## Source & Attribution

- **Title**: *On generalized M. Riesz conjugate function theorem for harmonic mappings*
- **Author(s)**: Anton Gjokaj, David Kalaj, Djordjije Vujadinovic
- **Copyright**: Copyright © 2025 Anton Gjokaj, David Kalaj, Djordjije Vujadinovic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.01084 (`arXiv:2511.01084v1`); arXiv math.CV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- Every compiled definition, lemma, theorem, remark, sharpness construction, and corollary in
  `KVGJ.tex` is formalized on canonical shared carriers
  (`Complex.DiskHardySpace`, `TauCeti.SubharmonicOn`, `Complex.IsPlurisubharmonicOn`,
  `Complex.IsQuasiconformalHarmonicOn`, `PolydiscHardyCore.unitCircleMeasure`, and `fourierCoeff`).
- Four minor locally repairable discrepancies in the source preprint (the $\pi \le |t| \le 2\pi$
  extension of $h_p$ for $2 \le p \le 4$, the exponent $p$ on $a_{p,c}$ in the pointwise bound,
  equality attainment at the endpoint $p = 2$, and the auxiliary difference-quotient inequality in
  Lemma `lemapm`) are documented with machine-checked counterexamples and adjusted formulations in
  [Formalization Notes](#formalization-notes) and `Papers/arxiv_2511_01084/Errata.lean`.
- At the endpoint $p = 2$, the formula for $b_{p,c}$ in `KVGJ.tex:357,380` involves
  $\sec(\pi/2)^{p/2 - 1}$ and the formula for $R$ in `KVGJ.tex:365,384` has a $0/0$ removable
  singularity for $c \le 1$; `b_const` uses the continuous limit $b_{2,c} = 2 \max(1, c)$ (so
  Lemma `medium` and Theorem `theo123` hold for all $p \ge 2$), while equality attainment at
  $r = R$ is stated for $p > 2$.
- All theorems and lemmas are proved using only standard Lean axioms.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2511_01084.lean` | Umbrella module re-exporting all submodules |
| `Papers/arxiv_2511_01084/Defs.lean` | Constants (`S_const`, `a_const`, `b_const`, `A_const`, `B_const`, `R_const`), profiles `h_fn`, kernels `Phi`, `Psi`, `G_kernel`, `SatisfiesAngleCond`, `MemHarmonicHardySpace`, and algebraic identities |
| `Papers/arxiv_2511_01084/PointwiseLemmas.lean` | Lemmas `leka`, `lemaimpo`, `shtune`, `lemapm` (first inequality), and supporting calculus inequalities |
| `Papers/arxiv_2511_01084/PointwiseDiscriminant.lean` | Master one-variable discriminant inequalities (`master_discriminant_lt`, `master_discriminant_ineq`) |
| `Papers/arxiv_2511_01084/PointwiseMain.lean` | Theorem `theo123`, Lemma `medium`, and exact equality characterizations (`p > 2`) |
| `Papers/arxiv_2511_01084/Subharmonic.lean` | Lemmas `lemsub` and `lemsub2` (subharmonicity and plurisubharmonicity) and holomorphic composition sub-mean bounds |
| `Papers/arxiv_2511_01084/HardyBoundary.lean` | Boundary `L^p(T)` convergence, radial-limit sub-mean inequality, product mean-value identity, and negative Fourier coefficient vanishing |
| `Papers/arxiv_2511_01084/MainInequality.lean` | Theorem `Kao` (main inequality and equality non-attainment for `p > 2`), Remark `condit` (generalized angle condition, counterexample, Kalaj and Verbitsky corollaries), and Fourier projection formulation |
| `Papers/arxiv_2511_01084/Sharpness.lean` | Sharpness of `a_const p c`, minimizing Hardy-space family, and harmonicity, real-valuedness (`c = 1`), quasiconformality (`c ≠ 1`), and non-`h^p` membership of the limiting mapping |
| `Papers/arxiv_2511_01084/Errata.lean` | Machine-checked counterexamples to the four minor source discrepancies in `## Formalization Notes` |

## Mapping to `KVGJ.tex`

| Paper Reference | Formalized Declaration(s) |
|---|---|
| Theorem `Kao` (inequality, eq. (1.9), `KVGJ.tex:291-297`) | `theorem_kao_ineq`, `theorem_kao_ineq_diskHardy`, `theorem_kao_circle_of_angleCond` |
| Theorem `Kao` (Fourier projections, `KVGJ.tex:273-289`) | `theorem_kao_fourier_projections` |
| Theorem `Kao` (non-attainment for $p > 2$, `KVGJ.tex:298`) | `theorem_kao_no_equality` (and `counterexample_kao_equality_p_eq_two` at $p = 2$) |
| Theorem `Kao` (sharpness & limiting map, `KVGJ.tex:298,415-479`) | `tendsto_sharp_ratio`, `theorem_kao_sharpness`, `tendsto_sharpF_limitF`, `harmonicOnNhd_limitF`, `limitF_real_of_eq_one`, `limitF_quasiconformal_of_lt_one`, `limitF_conj_quasiconformal_of_gt_one`, `not_satisfiesHardyBound_limitF` |
| Remark `condit` / `condit1` (`KVGJ.tex:300-319`) | `SatisfiesAngleCond`, `theorem_kao_boundary_of_angleCond`, `remark_angleCond_counterexample`, `corollary_kalaj_c_eq_one`, `corollary_verbitsky_g_eq_h` |
| Lemma `medium` (`KVGJ.tex:328-366`) | `lemma_medium`, `lemma_medium_polar`, `lemma_medium_eq`, `lemma_medium_eq_iff` |
| Theorem `theo123` (`KVGJ.tex:372-386`) | `theorem_theo123`, `theorem_theo123_eq`, `theorem_theo123_eq_iff` |
| Lemma `lemsub` (`KVGJ.tex:387-393`) | `lemma_lemsub_subharmonic`, `lemma_lemsub_plurisubharmonic` |
| Lemma `lemsub2` (`KVGJ.tex:394-403`) | `lemma_lemsub2_subharmonic`, `lemma_lemsub2_plurisubharmonic` |
| Lemma `lemaimpo` (`KVGJ.tex:539-605`) | `lemma_lemaimpo` |
| Lemma `leka` (`KVGJ.tex:564-599`) | `lemma_leka` |
| Lemma `lemapm` (`KVGJ.tex:722-739`) | `lemma_lemapm_ge` (and `counterexample_lemapm_second_claim`, `counterexample_lemapm_reversed_claim`) |
| Lemma `shtune` (`KVGJ.tex:741-746`) | `lemma_shtune`, `lemma_shtune_limit` |
