# Bailey chain approach to 2d $\mathcal{N}=(0,2)$ dualities (`arXiv:2510.19713v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zehra Akbulut, Ilmar Gahramanov, Anıl Kahraman, Mustafa Mullahasanoglu,
and Yaren Yıldırım, *Bailey chain approach to 2d $\mathcal{N}=(0,2)$ dualities*
(`arXiv:2510.19713v1`), from the compiled text (`lines 1–364`) of
`main.tex`.

## Formalization Notes

All references are to the compiled text (`lines 1–364`) of
`main.tex` (`arXiv:2510.19713v1`). Post-`\end{document}` draft
lines (`365–414`) are outside the compiled document and are not covered here. Each item below is a
local typographical or indexing discrepancy repaired in the formalized theorems and accompanied by an
explicit counterexample theorem proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

### 1. Quiver $N$-integral Eq. (3) (`main.tex:131–141`)

- **Literal source statement**:
  $$\frac{(q;q)_\infty^{2N}}{2^N}
  \oint \frac{\prod_{i=1}^{N}\theta(s_i^2)}{\prod_{i=1}^{N}\theta(s_i z_{i-1}^{\pm 1} z_i^{\pm 1})}
  \prod_{i=1}^{N-1}\frac{\theta(z_i^{\pm 2})\,\mathrm{d}z_i}{2\pi i z_i}
  = \frac{\theta\bigl(q/\prod_{i=1}^{N} s_N^2\bigr)}{\theta\bigl(\prod_{i=1}^{N} s_i z_0^{\pm 1} z_N^{\pm 1}\bigr)}.$$
- **Formalization notes**:
  1. The quiver has $N - 1$ $SU(2)$ gauge nodes (`z_1, \dots, z_{N-1}`, `main.tex:121–123`), so
     there are $N - 1$ contour integrations and the overall Euler/Weyl prefactor is
     $\bigl((q;q)_\infty^2 / 2\bigr)^{N-1}$ rather than $\bigl((q;q)_\infty^2 / 2\bigr)^N$. At
     $N = 1$ there are zero integrations, so an extra factor $(q;q)_\infty^2 / 2$ alters the
     equality.
  2. In the right-hand side numerator, $\prod_{i=1}^N s_N^2 = s_N^{2N}$ should be
     $\prod_{i=1}^N s_i^2$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2510_19713.erratum_N_integral_literal_false`
    (`Papers/arxiv_2510_19713/Errata.lean`), giving a counterexample to the extra factor at $N = 1$
    (`q = 1 / 100`, `s = ![2]`, `z₀ = 1 / 2`, `z₁ = 1 / 3`) and the $\prod s_N^2$ numerator at
    $N = 2$ (`q = 1 / 100`, `s = ![3, 10]`).
  - Amended theorem: `Papers.arxiv_2510_19713.quiver_N_integral_repaired` (with non-vacuity
    witness `Papers.arxiv_2510_19713.quiver_N2_annulus_witness` in
    `Papers/arxiv_2510_19713/QuiverIntegral.lean`).

### 2. Bailey-lemma $\beta'$ update rule (Eqs. (6)–(7), `main.tex:176–177`)

- **Literal source statement**:
  `main.tex:176–177` writes
  $$\alpha'(x; ts) = I(s)\alpha(x; t), \qquad \beta'(x; ts) = I(s^{-1}) M(s)_{x;z} I(ts)\beta(z; t).$$
- **Formalization note**:
  Using $I(s^{-1})$ in `main.tex:177` cancels $I(s)$ rather than $I(t)$, yielding
  $I(t) M(ts) \alpha(t)$ instead of $M(ts) I(s)\alpha(t) = M(ts)\alpha'(x; ts)$. Later in the same
  section (`main.tex:246–248`, Eqs. (16)–(17)), the paper states the consistent update
  $$\beta(x; ts) = I(t^{-1}) M(s)_{x;z} I(st)\beta(z; t).$$
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2510_19713.erratum_bailey_line177_false`
    (`Papers/arxiv_2510_19713/Errata.lean`), exhibiting commuting operators `M t f z = t * f z` and
    `I s f z = s * f z` satisfying `OpCommutes M I` and `IsBaileyPair M α β t` at `t = 2`, `s = 3`,
    for which the literal `main.tex:177` formula fails to satisfy `IsBaileyPair` at `t * s`.
  - Amended theorem: `Papers.arxiv_2510_19713.bailey_lemma_of_line248`
    (`Papers/arxiv_2510_19713/BaileyChain.lean`).

### 3. $N$-fold iterated $M$-operator integral (Eq. (13), `main.tex:221–225`)

- **Literal source statement**:
  $$\frac{(q;q)_\infty^{2N}}{2^N}\oint
  \frac{\prod_{i=1}^{N}\theta(s_i^2)}{\prod_{i=1}^{N}\theta(s_i z_{i-1}^{\pm 1} z_i^{\pm 1})}
  \prod_{i=1}^{N}\frac{\theta(z_i^{\pm 2})\,\mathrm{d}z_i}{2\pi i z_i}
  = \oint
  \frac{\theta\bigl(q/\prod_{i=1}^{N} s_i^2\bigr)}{\theta\bigl(\prod_{i=1}^N s_i z_0^{\pm 1} z_N^{\pm 1}\bigr)}
  \frac{\theta(z_N^{\pm 2})\,\mathrm{d}z_N}{2\pi i z_N}.$$
- **Formalization note**:
  By the definition of $M(t)_{z; x}$ in Eq. (10) (`main.tex:195–198`), the collapsed
  operator $M\bigl(\prod_{i=1}^N s_i\bigr)_{z_0; z_N}$ on the right-hand side carries a factor of
  $(q;q)_\infty^2 / 2$, which is omitted on the right-hand side of `main.tex:223–225`.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2510_19713.erratum_Nfold_mOp_literal_false`
    (`Papers/arxiv_2510_19713/Errata.lean`) at $N = 1$ on `q = 1 / 100`, `s = ![1 / 2]`,
    `C = ![circleCycle (I / 2) (1 / 10)]`, `z₀ = I`, `f = fun _ ↦ 1`, where the right-hand side
    contour integral is proved nonzero by residue evaluation while $(q;q)_\infty^2 / 2 \ne 1$.
  - Amended theorem: `Papers.arxiv_2510_19713.iterMOp_kernel_integral_repaired`
    (`Papers/arxiv_2510_19713/QuiverIntegral.lean`).

### 4. Flipping integral transformation & parameter shift (Eqs. (28)–(29), `main.tex:308–317`)

- **Literal source statements**:
  1. `main.tex:310` (Eq. (28)) writes the right-hand side integration measure as $\frac{\mathrm{d}x}{2\pi i x}$
     while the integrand $\frac{\theta(z^{\pm 2})}{\prod_{i=1}^4 \theta(\tilde{a}_i z^{\pm 1})}$ is a
     function of $z$ (independent of $x$, so an annulus $x$-integral of a constant vanishes).
  2. `main.tex:315–316` (Eq. (29)) prints
     $\tilde{a}_{1,2} = a_{1,2} s$, $\tilde{a}_{3,4} = a_{3,4} s^{-1}$, swapping $s \leftrightarrow s^{-1}$
     relative to the actual change of variables Eq. (27) (`main.tex:299–303`),
     where $a_{1,2} = p^{-1} x^{\pm 1}$, $a_{3,4} = t^{-1} s^{-1} u^{\pm 1}$,
     $\tilde{a}_{1,2} = p^{-1} s^{-1} x^{\pm 1} = a_{1,2} s^{-1}$, and
     $\tilde{a}_{3,4} = t^{-1} u^{\pm 1} = a_{3,4} s$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2510_19713.erratum_flipping_dx_literal_false`
    (`Papers/arxiv_2510_19713/Errata.lean`), proving that the constant-$z$ integral over $x$
    along `annulusCycle (1 / 5) (4 / 5)` is $0$ while the left-hand side of
    Eq. (28) is nonzero, and that $(p^{-1} x) s \ne p^{-1} s^{-1} x$ on
    `s = 2`, `p = 3`, `x = 5`.
  - Amended theorems: `Papers.arxiv_2510_19713.flipping_equation`,
    `Papers.arxiv_2510_19713.flipping_equation_of_constraint`, and
    `Papers.arxiv_2510_19713.flipping_relation_of_seed` (with non-vacuity witness
    `Papers.arxiv_2510_19713.flipping_annulus_witness` in `Papers/arxiv_2510_19713/Flipping.lean`).

## Source & Attribution

- **Title**: *Bailey chain approach to 2d $\mathcal{N}=(0,2)$ dualities*
- **Author(s)**: Zehra Akbulut, Ilmar Gahramanov, Anıl Kahraman, Mustafa Mullahasanoglu, Yaren Yıldırım
- **Copyright**: Copyright © 2025 Zehra Akbulut, Ilmar Gahramanov, Anıl Kahraman, Mustafa Mullahasanoglu, Yaren Yıldırım (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.19713 (`arXiv:2510.19713v1`); arXiv hep-th (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, integral identities, Bailey-pair
constructions, $N$-fold quiver duality identities, and flipping transformations in
`main.tex` (`arXiv:2510.19713v1`, lines 1–364), strictly **under
standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
external megatheorem axioms:

- **Compiled scope**: Section 3 (`Conclusions`, lines 323–327) is prose commentary without
  additional mathematical claims; lines `365–414` lie after `\end{document}` and are excluded as
  uncompiled draft text.
- **Discrepancy repairs & counterexamples**: Four local typographical/indexing discrepancies in the
  compiled TeX (`main.tex:133–138`, `main.tex:177`, `main.tex:221–225`, and
  `main.tex:310, 315–316`) are amended in the main theorems and refuted on explicit parameters and
  contours by standard-Lean-axioms counterexample theorems in `Papers/arxiv_2510_19713/Errata.lean`
  (see [Formalization Notes](#formalization-notes)).

## Module Map

All declarations live in `namespace Papers.arxiv_2510_19713` and are re-exported by
[`Papers/arxiv_2510_19713.lean`](Papers/arxiv_2510_19713/):

| Module | Contents | Source lines (`main.tex`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2510_19713/Defs.lean` | $4\times 4$ Pfaffian (`pfaffian_fin4`), theta shorthands (`thetaPm`, `thetaShiftPm`, `thetaBipm`), normalized contour integrals (`eulerSqHalf`, `normContourInt`, `seedIntegrand`), separating contours (`IsPositivePoleCycleOn`, `IsPositivePoleCycle`), $SU(2)$ operator `mOp`, seed `mSeed`, `cauchyDirac`, `IsBaileyPair`, `OpCommutes` | 97, 101–111, 160–199, 234–243, 291–294 |
| `Papers/arxiv_2510_19713/Contours.lean` | Infinite-product bridge (`qPochhammerInf_eq_tprod_nat`, `qTheta_eq_paper_def`), local analyticity and simple-zero meromorphic orders, `annulusCycle`, `fourCircleCycle`, `isPositivePoleCycle_annulus`, `exists_fourCircleCycle_isPositivePoleCycle` | 101–110 |
| `Papers/arxiv_2510_19713/SeedIntegral.lean` | Four-term theta residue identity (`fourTerm_theta_residue_identity`) via elliptic nonexistence of a single simple pole and Liouville's theorem, residue evaluation (`residue_seedIntegrand_div`), and Eq. (1) (`decoration_equation`, `decoration_equation_of_constraint`) | 101–107 (Eq. (1)) |
| `Papers/arxiv_2510_19713/BaileyChain.lean` | Abstract Bailey lemma (`bailey_lemma_of_line248`, `bailey_lemma_id`), intertwining (`bailey_intertwine_of_commutes`, `bailey_tilde_pair_of_commutes`), $SU(2)$ operator composition (`mOp_comp_eq_of_swap`, `mOp_comp_two_flavor_seq`, `mOp_comp_annulus_witness`), Cauchy-kernel seed evaluation (`mOp_cauchyDirac_eq_mSeed`, `mOp_cauchyDirac_witness`), and `bailey_seed_identity`, `bailey_tilde_pair_id` | 160–210, 234–268 (Eqs. (4), (9)–(11), (18)) |
| `Papers/arxiv_2510_19713/QuiverIntegral.lean` | $N$-fold operator composition (`iterMOp`, `iterMOp_eq_mOp_prod`), repaired $N$-fold kernel integral (`iterKernelInt`, `iterMOp_kernel_integral_repaired`), and repaired quiver $N$-integral Eq. (3) (`quiverIntegral`, `quiverIntegral_eq_iterMOp`, `quiver_N_integral_repaired`, `quiver_N2_annulus_witness`) | 131–145 (Eq. (3)), 211–228 |
| `Papers/arxiv_2510_19713/Flipping.lean` | Repaired flipping integral transformation (`flipping_equation`, `flipping_equation_of_constraint`), seed and Bailey-pair flipping relations (`flipping_relation_of_seed`, `flipping_relation_of_bailey`), and `flipping_annulus_witness` | 270–318 (Eqs. (25), (27)–(29)) |
| `Papers/arxiv_2510_19713/Errata.lean` | Standard-Lean-axioms counterexamples (`erratum_N_integral_literal_false`, `erratum_Nfold_mOp_literal_false`, `erratum_bailey_line177_false`, `erratum_flipping_dx_literal_false`) | 133–138, 177, 221–225, 310, 315–316 |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2510_19713
lake exe axioms --module Papers.arxiv_2510_19713
```
